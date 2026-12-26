"""HX711 readout on the frozen streaming ISA, using protocol output 0 and raw input 0.

At a 4 MHz core clock, the program waits for DOUT, receives 24 MSB-first
bits and emits one, two or three additional clocks for the next conversion.
The channel and gain are selected by the total pulse count, never a TX bit.
"""
from pad_io import PadDrive
from streaming_compile import Cell
from streaming_ready_compile import Guard, Instruction, Pins, WaitLimit, lower
from streaming_ready_transport import ReadyHost
from streaming_rtl import QuadRTL
from streaming_transport import QuadTransport

NEXT_CONVERSION = {"A128": 1, "B32": 2, "A64": 3}


def hx711_image(next_conversion="A128", *, wait_limit=WaitLimit.unbounded()):
    """Drive PD_SCK low during the ready wait and between conversions."""
    if next_conversion not in NEXT_CONVERSION:
        raise ValueError("Choose A128, B32 or A64")
    wait = Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(mask=1, limit=wait_limit))
    # The ISA calls the first phase LOW. Invert its actual pin level so
    # the sensor shifts on the rising edge and the engine captures on falling.
    clock = dict(low_levels=1, high_levels=0, low_enabled=1, high_enabled=1)
    sample = Instruction("stream", Cell(**clock, low_cycles=5, high_cycles=4, receive=True))
    select = Instruction("pulse", Cell(**clock, low_cycles=6, high_cycles=4))
    # Returning to the first phase at the end of the last cell creates
    # another rising edge. Hold it high until DOUT has returned high, then
    # let HALT restore the low idle pin. Count this edge exactly once.
    finish = Instruction("drive_wait", pins=Pins(levels=1, enabled=1),
                         guard=Guard(mask=1, expected=1, limit=WaitLimit.misses(12)))
    suffix = [select] * (NEXT_CONVERSION[next_conversion] - 1) + [finish]
    return lower([wait, sample, *suffix, Instruction("halt")], idle_enabled=1)


def signed_conversion(bits):
    if len(bits) != 24 or any(type(b) is not bool for b in bits):
        raise ValueError("Expected exactly 24 chronological bits")
    raw = sum(int(bit) << (23 - i) for i, bit in enumerate(bits))
    return raw - (1 << 24) if raw & (1 << 23) else raw


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


class Sensor:
    """External digital peer observing only PD_SCK. The clock unit is 250 ns."""

    def __init__(self, value, ready_edge):
        if type(value) is not int or not -(1 << 23) <= value < (1 << 23):
            raise ValueError("Expected a signed 24-bit conversion")
        if type(ready_edge) is not int or ready_edge < 0:
            raise ValueError("Expected a nonnegative DOUT ready edge")
        self.raw = value & 0xffffff
        self.ready_edge = ready_edge
        self.rises, self.falls = [], []
        self.clock = 0
        self.data = 1

    def drive(self, cycle, pads, ui=0):
        if cycle >= self.ready_edge and not self.rises:
            self.data = 0
        if pads.enabled == 0:
            require(not self.rises, "PD_SCK released during conversion")
            # The engine may leave the clock undriven before START. Model
            # a low idle at the receiver and never count an undriven edge.
            return PadDrive(levels=self.data, enabled=1, pullups=0xfb)
        require(pads.enabled == 4, "Expected only PD_SCK to be driven")
        clock = pads.bit(2)
        if self.clock:
            require(cycle - self.rises[-1] <= 200, "PD_SCK remained high too long")
        if clock != self.clock:
            if clock:
                require(cycle > self.ready_edge, "PD_SCK before DOUT was ready")
                require(len(self.rises) < 27, "Extra clock after gain selection")
                if self.falls:
                    require(cycle - self.falls[-1] >= 1, "Short PD_SCK low")
                self.rises.append(cycle)
            else:
                require(1 <= cycle - self.rises[-1] <= 200, "PD_SCK high outside 0.2 to 50 us")
                self.falls.append(cycle)
            self.clock = clock
        # Quantize the 100 ns maximum clock-to-data delay up to a whole core tick.
        if self.rises and cycle == self.rises[-1] + 1:
            n = len(self.rises)
            self.data = ((self.raw >> (24 - n)) & 1) if n <= 24 else 1
        return PadDrive(levels=self.data, enabled=1)

    def check(self, expected_next):
        count = len(self.rises)
        # Table 3, independently of the prefix and suffix instruction generator.
        require({25: "A128", 26: "B32", 27: "A64"}.get(count) == expected_next,
                "Wrong total PD_SCK count for the next conversion")
        require(len(self.falls) == count and self.data == 1 and self.clock == 0, "Incomplete frame")
        return dict(pulses=count, ready_to_first=self.rises[0] - self.ready_edge,
                    high_cycles=[b - a for a, b in zip(self.rises, self.falls)],
                    low_cycles=[b - a for a, b in zip(self.falls, self.rises[1:])])


def demonstrate(vvp, executable):
    rows = []
    with QuadRTL(vvp, executable, record_limit=0) as rtl:
        host = ReadyHost(QuadTransport(rtl), depth=2)
        host.initialize()
        for setting, value, delay in (("A128", -8388608, 600), ("B32", 8388607, 740),
                                      ("A64", -123456, 905), ("A128", 0, 0)):
            loaded = host.load(hx711_image(setting))
            peer = Sensor(value, rtl.cycle + delay)
            rtl.device = peer
            pending = loaded.submit(bit_count=24)
            terminal = pending.wait(max_exchanges=32)
            require(not terminal.fault and signed_conversion(pending.rx_bits) == value, "HX711 sample mismatch")
            release = pending.release()
            require(not release.busy and not release.retained and release.tag == pending.tag, "Owner not released")
            rows.append(dict(next_conversion=setting, sample=value, generation=loaded.generation,
                             ready_at_submit=delay == 0, words=list(loaded.image.words), **peer.check(setting)))
            rtl.device = None

        # Regression: a plausible pulse prefix returns the correct data but
        # its parked pin adds a 26th edge, silently selecting B32 instead.
        image = hx711_image("A128")
        pulse = Instruction("pulse", Cell(low_cycles=6, high_cycles=4, low_levels=1,
                                          low_enabled=1, high_enabled=1))
        bad = lower([*image.source.instructions[:2], pulse, Instruction("halt")], idle_enabled=1)
        loaded = host.load(bad)
        peer = Sensor(-123456, rtl.cycle + 600)
        rtl.device = peer
        pending = loaded.submit(bit_count=24)
        terminal = pending.wait(max_exchanges=32)
        require(not terminal.fault and signed_conversion(pending.rx_bits) == -123456, "Control data changed")
        pending.release()
        peer.check("B32")
        wrong_count = len(peer.rises)
        rtl.device = None

        # With no sensor ready, a bounded image must fault before the first pulse.
        loaded = host.load(hx711_image(wait_limit=WaitLimit.misses(32)))
        peer = Sensor(0, rtl.cycle + 100000)
        rtl.device = peer
        pending = loaded.submit(bit_count=24)
        terminal = pending.wait(max_exchanges=16)
        require(terminal.fault and terminal.retained and not pending.rx_bits and not peer.rises,
                "Ready timeout did not retain an empty fault with the clock low")
        rtl.device = None
        pending.cancel()
    return dict(conversions=rows, wrong_gain_control_pulses=wrong_count, absent_sensor_fault=True)
