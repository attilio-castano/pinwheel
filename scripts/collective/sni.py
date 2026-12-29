"""A five-clock, transmit-only 10 Mbit/s SNI example.

Use the unmodified package. Align once to the PHY, add a fixed delay
and emit periodically. All offered data uses the sampled quad port.
"""
from dataclasses import dataclass

from pad_io import PadDrive
from streaming_8x4_ethernet import fixture_frame, phy_accepts
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_ready_ethernet import WIRE_BITS, serial_bits
from streaming_transport import Code, Opcode, StreamRejected, bits_left
from streaming_wire_cases import require

from .clocked import Port, boot, receive, transaction
from .programs import HALT
from .wires import IDLE

BIT = 5
FIRST = 25
PER_WORD = BIT * 64
PRELUDE = 245 + 248
LAST = FIRST + (WIRE_BITS-1)*BIT
STOP = LAST + 2
TAG = 65537


def image(shift=0):
    require(-2 <= shift <= 1, "Unsupported phase experiment")
    idle = Pins(enabled=3)
    sync = [Instruction("drive_wait", pins=idle, guard=g)
            for g in (Guard(2, 2), Guard(1, 1), Guard(1, 0), Guard(1, 1))]
    delay = Instruction("pulse", Cell(low_cycles=3, high_cycles=3+shift, low_enabled=3, high_enabled=3))
    data = Instruction("stream", Cell(low_cycles=2, high_cycles=2, low_levels=2, high_levels=2,
                                      low_enabled=3, high_enabled=3, transmit=True))
    return lower([*sync, delay, data, HALT], idle_enabled=3)


@dataclass(frozen=True)
class Case:
    label: str
    width: int = 1
    corrupt: bool = False
    delay: int = 0
    slip: int = 0
    sparse: bool = False
    shift: int = 0

    def raw(self, tick):
        """Indices relative to the arm edge. Width zero alternates one and two.

        A nonzero slip displaces all rises starting with bit 64.
        """
        t = tick - (self.slip if tick >= FIRST + PER_WORD else 0)
        width = self.width or 1 + ((t // BIT) & 1)
        return (2 if tick >= 0 else 0) | int(t % BIT < width)

    def input(self, tick):
        """A separate wire fault experiment. Keep the physical peer's
        own sampling clock independent of what reaches the engine."""
        original = self.raw(tick)
        if not self.sparse:
            return original
        if tick > 10:
            return 0
        keep = (2 if -403 <= tick <= 0 else 0) | int(tick in (2, 3, 4, 5, 7, 9, 10))
        return original ^ (3 ^ keep)

    def refill(self, index):
        """First pin of EXCHANGE64. The following burst must leave room for the response."""
        offset = self.delay if index == 1 else 56 if index == 2 and self.delay >= 72 else 0
        return FIRST + 113 + PER_WORD * (index - 1) + offset

    @property
    def stall(self):
        return max(0, self.delay-112-self.shift)


def expected_pins(bits, tick, stall=0):
    """Post-edge outputs. In the late case bit 64 waits at the boundary."""
    if tick < FIRST-4 or tick >= STOP+stall:
        return 0
    elapsed = tick - (FIRST-3)
    if elapsed < 0:
        return 2
    if elapsed >= PER_WORD:
        if elapsed < PER_WORD+stall:
            return 2
        elapsed -= stall
    index, phase = divmod(elapsed, BIT)
    return 2 | int(phase < 4 and bits[index])


def monitor(raw, levels):
    """A receiver only observes TX_CLK rises with TX_EN already asserted.

    Count complete post-edge observations of valid TX data before each
    such rise. This is a discrete aperture check, not analog qualification.
    """
    times, samples, stable = [], [], []
    for t in range(1, len(raw)):
        prior = levels[t-1]
        if raw[t] & 1 and not raw[t-1] & 1 and prior & 2:
            times.append(t)
            samples.append(bool(prior & 1))
            k = t-1
            while k >= 0 and levels[k] == prior:
                k -= 1
            stable.append(t-1-k)
    return times, samples, stable


def margin(bits, levels):
    """Bound the whole lock interval using observed stable runs.

    The latest possible setup path costs 4762 ps, hold credit at
    least 1181 ps. Count idle observations before and after as well.
    A negative margin rejects the uniform bound even when FCS passes.
    """
    windows = []
    for k in range(2, 580):
        t = 10 + BIT*k
        target = 0 if k in (2, 579) else 2 | int(bits[k-3])
        if levels[t-1] != target:
            return dict(wrong=k)
        first, end = t-1, t
        while first and levels[first-1] == target:
            first -= 1
        while end < len(levels) and levels[end] == target:
            end += 1
        front = (t-first)*20000 - 4762 - 24700 - 25 - 20634
        back = (end-t)*20000 + 1181 - 25 + 3278
        windows.append((front, back))
    front, back = map(min, zip(*windows))
    return dict(setup_ps=front, hold_ps=back)


def check_wire(case, bits, wire):
    raw = [case.raw(t) for t in range(len(wire))]
    levels = [s["levels"] for s in wire]
    times, samples, stable = monitor(raw, levels)
    accepted = phy_accepts(samples)
    require(accepted == (not case.corrupt and not case.slip and case.stall < 3 and case.shift != -2),
            f"Wrong FCS/length result for {case.label}")
    rises = [FIRST + i*BIT + (case.slip if i >= 64 else 0)
             for i in range(WIRE_BITS + int(case.stall >= 3))]
    if case.shift == -2:
        rises.insert(0, FIRST-BIT)
    require(times == rises, f"Unexpected PHY sampling edges for {case.label}")
    mismatch = next((i for i, (x, y) in enumerate(zip(samples, bits)) if x != y), None)
    if case.shift == -2:
        require(mismatch == 0, "Extra leading observation missed")
    elif case.stall >= 3 or case.slip == 2:
        require(mismatch == 65, f"Unexpected first damaged bit {mismatch}")
    else:
        require(mismatch is None and len(bits) == len(samples), "Bits changed")
    end = STOP + case.stall + case.shift
    for t, s in enumerate(wire):
        expected = expected_pins(bits, t-case.shift, case.stall)
        require(s["enabled"] == 3 and s["levels"] == expected and
                (s["wires"] >> 2) & 3 == expected and s["busy"] == (t < end),
                f"Unexpected post-edge pads or ownership at {t}, expected {expected}, got {s}")
    bounds = None
    if not case.stall and not case.slip:
        bounds = margin(bits, levels)
        if case.shift == -2:
            require(bounds == dict(wrong=2), "Lost the early-enable failure")
        else:
            require(min(stable) == 3-case.shift, "Unexpected setup interval")
            require(bounds == dict(setup_ps=9879-20000*case.shift, hold_ps=24434+20000*case.shift),
                    "Wrong ps window from the observed waveform")
            if case.shift >= 0:
                require(all(levels[t] == levels[t-1] for t in times), "Data changed on sampling edge")
    return dict(first=times[0], last=times[-1], count=len(times), accepted=accepted,
                stable_before=min(stable), halt=end, mismatch=mismatch,
                sampled="".join(str(int(b)) for b in samples), margin=bounds)


def run(runner, case):
    program = image(case.shift)
    frame = fixture_frame()
    if case.corrupt:
        frame = frame[:-1] + bytes([frame[-1] ^ 1])
    bits = serial_bits(frame)
    with runner("sni-" + case.label, 1, scripted=True) as (chips, _, report):
        chip = chips[0]
        port = Port(boot(chip, program))
        loaded = chip.cycle
        wire, replies = [], []

        def now():
            return chip.cycle - loaded - PRELUDE

        def drive(pins):
            t = now()
            raw = case.input(t)
            obs = chip.tick(**pins, drive=PadDrive(levels=raw, enabled=3))
            require(obs["edge_inputs"] == raw == (obs["wires"] & 3), "Bad external inputs")
            if t >= 0:
                wire.append(obs)
            return obs

        def idle_until(t):
            require(now() <= t, "Host requests overlap")
            while now() < t:
                drive(IDLE)

        def send(op, **fields):
            req = port.issue(op, **fields)
            start = now()
            samples = [drive(pins) for pins in transaction(req)]
            res = receive(req, samples)
            replies.append(dict(start=start, opcode=op.name, reply=f"{res.packet:052x}"))
            return res

        start = send(Opcode.START, expected_generation=1, bit_count=len(bits))
        require(start.busy and start.tag == TAG and not start.tx_accepted, "Bad START")
        for i in range(9):
            if i:
                idle_until(case.refill(i))
            offset = 64*i
            try:
                r = send(Opcode.EXCHANGE64, tag=TAG, tx_offset=offset,
                         data=bits_left(bits[offset:offset+64]))
            except StreamRejected as exc:
                # No data goes to a physical interface. End the isolated
                # rejected experiment with the owner still busy.
                r = exc.receipt
                require(case.delay == -46 and i == 1 and r.code == Code.REJECTED and
                        r.busy and r.tag == TAG and r.tx_accepted == 64, "Unexpected refusal")
                report.update(rejected=f"{r.packet:052x}", owner_busy=True)
                break
            require(r.busy and r.tag == TAG and r.tx_accepted == offset+64, "Wrong TX credit")
        else:
            require(case.delay != -46, "Early request admitted")
            idle_until(STOP + case.stall + 1)
            released = send(Opcode.RELEASE, tag=TAG)
            require(released.tag == TAG and not released.busy and not released.retained, "Bad release")
            report.update(phy=check_wire(case, bits, wire), owner_busy=False)
        report.update(program=program.words, boot=loaded, active=chip.cycle-loaded,
                      case=vars(case), replies=replies)
    return report


def sni(runner):
    return [run(runner, Case(f"width-{w}", w)) for w in (1, 2)]


def sni_controls(runner):
    tests = [Case("mixed", 0), Case("flipped", 2, corrupt=True), Case("clock-slip", slip=2),
             Case("sparse", sparse=True)]
    tests += [Case(f"offset{d:+d}", delay=d) for d in (-46, -45, 112, 113, 114, 115)]
    return [run(runner, c) for c in tests]


def sni_phase(runner):
    return [run(runner, Case(f"phase{i:+d}", shift=i)) for i in (-2, -1, 1)]
