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
from streaming_transport import Opcode, QuadTransport

NEXT_CONVERSION = {"A128": 1, "B32": 2, "A64": 3}
PERIOD = 50_000  # 4 MHz / 80 samples per second


def hx711_image(next_conversion="A128", *, data_low_ticks=4, wait_limit=WaitLimit.unbounded()):
    """Set the low time of the 24 data pulses separately from the gain suffix."""
    if next_conversion not in NEXT_CONVERSION:
        raise ValueError("Choose A128, B32 or A64")
    wait = Instruction("drive_wait", pins=Pins(enabled=1), guard=Guard(mask=1, limit=wait_limit))
    # The ISA calls the first phase LOW. Invert its actual pin level so
    # the sensor shifts on the rising edge and the engine captures on falling.
    clock = dict(low_levels=1, high_levels=0, low_enabled=1, high_enabled=1)
    sample = Instruction("stream", Cell(**clock, low_cycles=5, high_cycles=data_low_ticks, receive=True))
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
        self.last_driven = None

    def drive(self, cycle, pads, ui=0):
        if cycle >= self.ready_edge and not self.rises:
            self.data = 0
        if pads.enabled == 0:
            require(not self.rises, "PD_SCK released during conversion")
            # The engine may leave the clock undriven before START. Model
            # a low idle at the receiver and never count an undriven edge.
            return PadDrive(levels=self.data, enabled=1, pullups=0xfb)
        require(pads.enabled == 4, "Expected only PD_SCK to be driven")
        self.last_driven = cycle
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
                    final_low_observed=self.last_driven - self.falls[-1],
                    high_cycles=[b - a for a, b in zip(self.rises, self.falls)],
                    low_cycles=[b - a for a, b in zip(self.falls, self.rises[1:])])


class TwoReadPeer:
    """Stay attached during reprogramming. Only pin edges select the next test value."""

    # Short, deterministic interval to exercise the digital interface. These
    # values are labels for three inputs, not a model of an amplifier or ADC.
    INTERVAL = 4096

    def __init__(self, first):
        self.first = first
        self.second = None

    def drive(self, cycle, pads, ui=0):
        first = self.first
        if self.second is None and len(first.falls) >= 25 and not first.clock:
            ready = first.falls[-1] + self.INTERVAL
            if cycle >= ready:
                value = {25: 128, 26: -32, 27: 64}[len(first.rises)]
                self.second = Sensor(value, ready)
            elif pads.enabled == 0:
                # Host reload can release PD_SCK. Its external pull-down
                # keeps it low while the converter is busy.
                return PadDrive(levels=1, enabled=1, pullups=0xfb)
        return (self.second or first).drive(cycle, pads, ui)


def pause_host(pending, transport, rtl, peer, start):
    """Exhaust a short polling budget, then leave the host pins idle for 12.5 ms."""
    polls = transport.transactions
    try:
        pending.wait(max_exchanges=32)
    except TimeoutError:
        # A transport timeout or a simulator failure must never pass as this control.
        require(transport.transactions - polls == 32 and transport.inflight is None
                and not rtl.closed and pending.last.busy and not peer.rises and not pending.rx_bits,
                "Expected 32 complete polls with the engine still waiting")
    else:
        raise RuntimeError("The short host budget unexpectedly completed the read")
    paused = rtl.cycle
    frames = transport.request_frames
    transport.idle(PERIOD)
    require(peer.rises and peer.falls, "No conversion during host pause")
    return dict(polls=32, paused=paused - start, resumed=rtl.cycle - start, ready=peer.ready_edge - start,
                first_rise=peer.rises[0] - start, last_fall=peer.falls[-1] - start,
                idle_requests=transport.request_frames - frames)


def check_paused(row):
    window = row["host_pause"]
    require(window["polls"] == 32 and window["starts"] == 1 and window["idle_requests"] == 0
            and window["resumed"] - window["paused"] == PERIOD and window["ready"] == PERIOD
            and 0 < window["paused"] < window["ready"] < window["first_rise"] < window["last_fall"]
            < window["resumed"] and window["first_rise"] - window["ready"] == row["ready_to_first"]
            and window["last_fall"] - window["first_rise"] == sum(row["high_cycles"]) + sum(row["low_cycles"])
            and row["final_low_observed"] >= window["resumed"] - window["last_fall"]
            and row["words"] == list(hx711_image().words) and row["ready_at_submit"] is False
            and row["sample"] == -144745 and row["next_conversion"] == "A128"
            and all(type(t) is int and 1 <= t <= 200 for t in row["high_cycles"] + row["low_cycles"])
            and row["pulses"] == len(row["high_cycles"]) == len(row["low_cycles"]) + 1 == 25,
            "Host did not leave one autonomous read intact")


def collect(pending):
    # Keep the same owner. A real converter can take much longer than 32 exchanges.
    terminal = pending.wait()
    sample = signed_conversion(pending.rx_bits)
    require(not terminal.fault, "Unexpected HX711 fault")
    release = pending.release()
    require(not release.busy and not release.retained and release.tag == pending.tag, "Owner not released")
    return sample


def read_sample(host, rtl, image, setting, value, delay, *, pause=False, follow=False):
    loaded = host.load(image)
    start = rtl.cycle
    starts = host.transport.opcode_counts[Opcode.START]
    peer = Sensor(value, start + delay)
    rtl.device = TwoReadPeer(peer) if follow else peer
    pending = loaded.submit(bit_count=24)
    window = pause_host(pending, host.transport, rtl, peer, start) if pause else None
    sample = collect(pending)
    require(sample == value, "HX711 sample mismatch")
    row = dict(next_conversion=setting, sample=sample, generation=loaded.generation,
               ready_at_submit=delay == 0, words=list(loaded.image.words), **peer.check(setting))
    if window is not None:
        row["host_pause"] = dict(window, starts=host.transport.opcode_counts[Opcode.START] - starts)
        check_paused(row)
    if follow:
        # Send the identical second program in both experiments. Do not
        # consult the selected mode until the host has received its payload.
        again = host.load(hx711_image())
        marker = collect(again.submit(bit_count=24))
        second = rtl.device.second
        require(second is not None and len(peer.rises) == row["pulses"], "Extra pulse during reload")
        row["following"] = dict(sample=marker, words=list(again.image.words),
                                elapsed=second.ready_edge - peer.falls[-1],
                                starts=host.transport.opcode_counts[Opcode.START] - starts,
                                **second.check("A128"))
    rtl.device = None
    return row


def try_program(vvp, executable, setting, data_low_ticks):
    """Load two programs on one instance. A fresh peer sees each pair of reads."""
    changed = hx711_image(setting, data_low_ticks=data_low_ticks)
    with QuadRTL(vvp, executable, record_limit=0) as rtl:
        host = ReadyHost(QuadTransport(rtl), depth=2)
        host.initialize()
        baseline = read_sample(host, rtl, hx711_image(), "A128", -123456, 600, follow=True)
        trial = read_sample(host, rtl, changed, setting, -123456, 600, follow=True)
    for row, ticks, mode in ((baseline, 4, "A128"), (trial, data_low_ticks, setting)):
        # Measure the 24 gaps after data clocks. Extra gain pulses have their own timing.
        require(row["low_cycles"][:24] == [ticks] * 24, "Unexpected data clock width")
        require(row["following"]["words"] == list(hx711_image().words)
                and row["following"]["sample"] == {"A128": 128, "B32": -32, "A64": 64}[mode],
                "Unexpected reading after the gain selection")
    return dict(baseline=baseline, trial=trial)


def check_pair(pair):
    """Isolate the third instruction. The same stimulus must give the same 24 data clocks."""
    good, bad = pair["corrected"], pair["control"]
    require(good["sample"] == bad["sample"] == -123456 and
            good["ready_to_first"] == bad["ready_to_first"], "Different gain experiment input")
    require(good["words"] == list(hx711_image().words) and len(bad["words"]) == 4 and
            bad["words"][2] == hx711_image("B32").words[2] and
            [i for i in range(4) if good["words"][i] != bad["words"][i]] == [2],
            "Expected just the third instruction to differ")
    for row, count, gain in ((good, 25, "A128"), (bad, 26, "B32")):
        require(row["pulses"] == len(row["high_cycles"]) == len(row["low_cycles"]) + 1 == count
                and row["next_conversion"] == gain, "Wrong final pulse count or gain")
        require(all(type(t) is int and 1 <= t <= 200 for t in row["high_cycles"] + row["low_cycles"]),
                "Invalid observed clock width")
        elapsed = sum(row["low_cycles"][21:]) + sum(row["high_cycles"][22:])
        require(elapsed < 40 <= elapsed + row["final_low_observed"], "Incomplete clock comparison window")
    for field in ("high_cycles", "low_cycles"):
        require(good[field][:24] == bad[field][:24], "The programs changed the data clocks")


def check_following(pair):
    check_pair(pair)
    for name, marker in (("corrected", 128), ("control", -32)):
        row = pair[name]["following"]
        require(row["starts"] == 2 and row["sample"] == marker and row["words"] == list(hx711_image().words)
                and row["elapsed"] == TwoReadPeer.INTERVAL and row["pulses"] == 25
                and row["ready_to_first"] == 4, "Wrong second conversion after gain selection")


def demonstrate(vvp, executable):
    rows = []
    with QuadRTL(vvp, executable, record_limit=0) as rtl:
        host = ReadyHost(QuadTransport(rtl), depth=2)
        host.initialize()
        for setting, value, delay in (("A128", -8388608, 600), ("B32", 8388607, 740),
                                      ("A64", -123456, 905), ("A128", 0, 0)):
            rows.append(read_sample(host, rtl, hx711_image(setting), setting, value, delay))

        # Regression: a plausible pulse prefix returns the correct data but
        # its parked pin adds a 26th edge, silently selecting B32 instead.
        image = hx711_image("A128")
        pulse = Instruction("pulse", Cell(low_cycles=6, high_cycles=4, low_levels=1,
                                          low_enabled=1, high_enabled=1))
        bad = lower([*image.source.instructions[:2], pulse, Instruction("halt")], idle_enabled=1)
        pair = dict(corrected=read_sample(host, rtl, image, "A128", -123456, 600, follow=True),
                    control=read_sample(host, rtl, bad, "B32", -123456, 600, follow=True))
        check_following(pair)

        # An already-running converter at 80 SPS can take 50,000 core ticks.
        # The sensor's readiness and the host's polling interval are independent.
        paused = read_sample(host, rtl, image, "A128", -144745, PERIOD, pause=True)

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
    return dict(conversions=rows, gain_pair=pair, paused=paused, wrong_gain_control_pulses=pair["control"]["pulses"],
                absent_sensor_fault=True)
