"""One PD_SCK output, two listeners. The second never sees DOUT.

Both chips run from cold through release. The first is the existing HX711
example. A delayed copy of its actual clock pin goes to input 0 of the
second. No host frame depends on the reading, mode decoder or pulse times.
"""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from pad_io import PadDrive
from streaming_ready_compile import Cell, Guard, Instruction, Pins, lower
from streaming_ready_hx711 import Sensor, hx711_image
from streaming_wire_cases import require

from . import bank, clocked
from .cadence_pins import ACCEPT
from .lanes import TAG
from .slots import together


# Leave room for the largest upload, then use the same active host times.
COLD = 1 + 7*245
READ = 1240
WINDOW = 240


@dataclass(frozen=True)
class Reader:
    first: int = 4
    stride: int = 10
    samples: int = 3
    prefix: int = 0
    align: bool = False

    def __post_init__(self):
        require(type(self.align) is bool and
                all(type(k) is int for k in (self.first, self.stride, self.samples, self.prefix)) and
                3 <= self.first <= self.stride and self.stride <= 16 and
                1 <= self.samples <= 4 and self.prefix in (0, 24) and
                (not self.prefix or self.stride == 10 and not self.align), "Choose a realizable clock reader")

    @property
    def count(self):
        return self.prefix + self.samples

    @property
    def positions(self):
        return [self.first + i*self.stride for i in range(-self.prefix, self.samples)]

    def program(self):
        wait = Instruction("drive_wait", pins=Pins(), guard=Guard(1, 1))
        # A pulse with all enables clear costs LOW + HIGH + 2 clocks.
        delay = []
        if not self.prefix:
            # To wait again, aim the second poll inside the final low gap.
            spend = WINDOW-4 if self.align else WINDOW
            delay.append(Instruction("pulse", Cell(low_cycles=spend-3)))
            if self.align:
                delay.append(wait)
        cell = Cell(receive=True, low_cycles=self.first-2, high_cycles=self.stride-self.first+1)
        return lower([wait, *delay, Instruction("stream", cell), Instruction("halt")])

    def decode(self, bits):
        """Decode using nominal signatures only. Some errors give another legal code."""
        words = {}
        for label, spans in SHAPES.items():
            word = "".join("1" if any(a <= t < b for a, b in spans) else "0"
                           for t in self.positions[self.prefix:])
            words.setdefault(word, []).append(label)
        matches = words.get(bits[self.prefix:], [])
        return matches[0] if len(matches) == 1 else "ambiguous"


SHAPES = {
    "odd": ((0, 3),),
    "even": ((0, 5),),
    "B32": ((0, 8), (12, 15)),
    "A64": ((0, 8), (12, 20), (24, 27)),
}
READERS = {
    "three": Reader(),
    "four": Reader(4, 5, 4),
    "early": Reader(3, 11, 3),
    "full": Reader(prefix=24),
    "wait": Reader(align=True),
}


@dataclass(frozen=True)
class Trial:
    setting: str
    value: int
    reader: Reader
    extra: int = 0
    lag: int = 0
    ready: int = 600

    def __post_init__(self):
        require(self.setting in ("A128", "B32", "A64") and isinstance(self.reader, Reader) and
                all(type(k) is int for k in (self.value, self.extra, self.lag, self.ready)) and
                -(1 << 23) <= self.value < 1 << 23 and 0 <= self.lag <= 32 and
                0 <= self.extra <= 64 and 256 <= self.ready <= 840, "Outside the fixed host schedule")
        end = self.origin + self.reader.samples*self.reader.stride + 5
        require(end <= READ, "Listener would finish after the read deadline")

    @property
    def origin(self):
        return self.ready+4+WINDOW+self.lag+(self.extra if self.reader.align else 0)

    @property
    def label(self):
        if self.setting != "A128":
            return self.setting
        return "odd" if self.value & 1 else "even"

    def images(self):
        return hx711_image(self.setting), self.reader.program()

    def plans(self, images):
        plans = bank.plans(images)
        counts = (24, self.reader.count)
        bank.launch(plans, counts, 0)
        for plan, count in zip(plans, counts, strict=True):
            bank.close(plan, TAG, READ, count)
        return plans


class Link:
    """Snapshot PD_SCK before either chip takes the current edge."""

    def __init__(self, trial, chips):
        self.trial = trial
        self.source, self.tap = chips
        self.sensor = Sensor(trial.value, trial.ready)
        self.history = []
        self.changed = None

    def step(self, parallel):
        t = len(self.history)
        pads = self.source.observation
        level = pads.bit(2) if pads.enabled else 0  # Weak pull-down before START.
        self.history.append(level)
        drive = self.sensor.drive(t, pads)
        # Lengthen the path once, in the low gap after the 24th fall.
        if len(self.sensor.falls) == 24 and self.changed is None:
            self.changed = t+self.trial.lag+2
        delay = self.trial.lag
        if self.changed is not None and t >= self.changed:
            # Hold low for the added interval, then continue playing the input.
            delay += min(t-self.changed+1, self.trial.extra)
        received = self.history[t-delay] if t >= delay else 0
        return [self.source.tick(**parallel[0], drive=drive),
                self.tap.tick(**parallel[1], drive=PadDrive(levels=received, enabled=1))]


def traces(folder):
    return tuple(bank.Trace((folder / f"chip-{i}.bin").read_bytes(), COLD) for i in range(2))


def inspect(trial, records, bits):
    """Recover all observations from the two independent public ledgers."""
    sender, listener = records
    first = trial.ready+4
    begin = first+WINDOW
    n = sender.length
    require(listener.length == n == READ+741, "Wrong host horizon")
    clock = sender.column(15, True)
    enables = sender.column(16, True)
    require(enables == bytes(ACCEPT+1)+b"\1"*(n-ACCEPT-1) and not any(listener.column(16)),
            "Expected one PD_SCK output and a passive reader")
    tail = SHAPES[trial.label]
    ideal = bytearray(n)
    dout = bytearray([3])*trial.ready + bytearray([2])*(n-trial.ready)
    for i in range(24):
        rise = first+10*i
        ideal[rise:rise+6] = b"\1"*6
        data = (trial.value >> (23-i)) & 1
        dout[rise+1:rise+11] = bytes([2+data])*10
    dout[begin+1:] = b"\3"*(n-begin-1)
    for a, b in tail:
        ideal[begin+a:begin+b] = b"\1"*(b-a)
    require(clock == ideal and sender.column(19) == dout, "Clock or peer history differs")
    # A suffix delay lengthens only the gap preceding rise 25.
    at_tap = (bytes(trial.lag) + clock[:begin] + bytes(trial.extra) + clock[begin:])[:n]
    require(listener.column(19) == bytes(x+2 for x in at_tap), "Incorrect tap connection")
    times = [trial.origin+t for t in trial.reader.positions]
    require("".join(str(at_tap[t]) for t in times) == bits, "Wrong RX samples")
    deadline = times[-1]+trial.reader.stride-trial.reader.first+5
    finish = begin+tail[-1][1]
    for tr, when in zip(records, (finish, deadline), strict=True):
        require(tr.column(14) == bytes(ACCEPT)+b"\1"*(when-ACCEPT-1)+bytes(n-when+1),
                "Unexpected BUSY interval")
        require(all(tr.column(k)[245:READ] == bytes([v])*(READ-245)
                    for k, v in ((5, 1), (6, 0), (7, 0))), "Host active during measurement")
    return times, finish, deadline


def run(runner, name, trial):
    images = trial.images()
    plans = trial.plans(images)
    with runner(name, 2, scripted=True) as (chips, _, report):
        folder = Path(chips[0].record_sink.stream.name).parent
        for chip, image in zip(chips, images, strict=True):
            clocked.boot(chip, image, gap=COLD-bank.cold_size(image.words))
        link = Link(trial, chips)
        logs = together(link, plans)
        data = bank.receipt(logs[0], TAG, rx=24)
        require(int(data, 2) == trial.value & 0xffffff, "Sensor read changed")
        bits = bank.receipt(logs[1], TAG, rx=trial.reader.count)
        measurements = link.sensor.check(trial.setting)
    records = traces(folder)
    times, finish, deadline = inspect(trial, records, bits)
    host = b"".join(tr.records[k::bank.FIELDS] for tr in records for k in range(4, 8))
    setup = sum(len(im.words)+1 for im in images)
    view = vars(trial.reader).copy()
    if not trial.reader.align:
        view.pop("align")  # Preserve the original fixed-reader receipts.
    report.update(host=sha256(host).hexdigest(), setting=trial.setting, value=trial.value, reader=view,
                  ready=trial.ready, lag=trial.lag, extra=trial.extra, expected=trial.label,
                  images=[[f"{w:016x}" for w in im.words] for im in images],
                  bits=bits, observed=trial.reader.decode(bits), times=times, sender=finish, listener=deadline,
                  highs=measurements["high_cycles"], lows=measurements["low_cycles"],
                  commands=setup+8, service=245*setup+2*986, edges=2*(COLD+plans[0].end))
    return report


def sensor_clock(runner):
    """Hold the schedule fixed while changing just the last data bit."""
    rows = []
    for reader, extra, lag, ready in (
            ("three", 0, 0, 600), ("four", 0, 0, 600),
            ("early", 0, 0, 256), ("full", 0, 0, 600),
            ("three", 1, 0, 600), ("four", 1, 0, 600),
            ("four", 2, 0, 600), ("four", 1, 32, 840)):
        cases = (("A128", -123455), ("A128", -123456), ("B32", 0), ("A64", 1))
        for setting, value in cases:
            trial = Trial(setting, value, READERS[reader], extra, lag, ready)
            row = run(runner, f"watch-{len(rows):02d}", trial)
            expected = trial.label
            if reader == "three" and extra == 1 and expected == "A64":
                expected = "B32"
            if reader == "four" and extra == 2:
                expected = "ambiguous" if expected in ("A64", "B32") else "even"
            require(row["observed"] == expected and
                    row["bits"].startswith("1"*trial.reader.prefix),
                    f"{reader}, {trial.label}, +{extra}: {row['bits']} decoded as {row['observed']}")
            rows.append(row)
        odd, even = rows[-4:-2]
        require(odd["host"] == even["host"] and odd["images"] == even["images"],
                "Commands changed with the reading")
    return rows


def sensor_wait(runner):
    """Use one more word to acquire a new local origin at rise 25."""
    rows = []
    for setting, value in (("A128", -8388608), ("A128", 8388607), ("B32", 0), ("A64", 1)):
        prior = None
        for extra, lag, ready in ((0, 0, 600), (1, 0, 600), (2, 0, 600), (64, 32, 840)):
            trial = Trial(setting, value, READERS["wait"], extra, lag, ready)
            row = run(runner, f"align-{len(rows):02d}", trial)
            key = row["bits"], row["host"]
            require(row["observed"] == trial.label and (prior is None or prior == key),
                    "Unexpected realignment or changed commands")
            rows.append(row)
            prior = key
    return rows
