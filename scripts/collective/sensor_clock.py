"""One PD_SCK output, two listeners. The second never sees DOUT.

Both chips run from cold through release. The first is the existing HX711
example. A delayed copy of its actual clock pin goes to input 0 of the
second. No host frame depends on the reading, mode decoder or pulse times.
"""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from pad_io import PadDrive
from streaming_ready_hx711 import Sensor
from streaming_wire_cases import require

from . import bank, script_pins
from .contacts import Every, Hold, Script, Wait
from .protocols import hx711
from .slots import ACCEPT, TAG, boot, together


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
                all(type(k) is int for k in (self.first, self.stride, self.samples, self.prefix)),
                "Use integer times and counts and a boolean align option")
        require(3 <= self.first <= 258, "Choose a first sample from 3 to 258 ticks")
        require(0 <= self.stride-self.first <= 255, f"Choose a period from {self.first} to {self.first+255}")
        require(self.prefix in (0, 24) and (not self.prefix or self.stride == 10 and not self.align),
                "A full prefix requires period 10 and no second WAIT")
        require(1 <= self.samples <= 32-self.prefix, f"Choose 1 to {32-self.prefix} selection samples")

    @property
    def count(self):
        return self.prefix + self.samples

    @property
    def positions(self):
        return [self.first + i*self.stride for i in range(-self.prefix, self.samples)]

    @classmethod
    def fastest(cls, bound):
        """Earliest worst-case completion from the first rise, then fewest uploaded words."""
        require(type(bound) is int and bound >= 0, "Use a nonnegative integer slip bound")
        if bound == 1:
            return cls(4, 4, 4)
        return cls(3, 3, 5, align=bound > 1)

    def pattern(self, label, extra):
        """Predict the whole RX word for one setting and one common slip."""
        slip = 0 if self.align else extra

        def level(t):
            if t < 0:
                return t % 10 < 6
            return any(a <= t-slip < b for a, b in SHAPES[label])

        return "".join("1" if level(t) else "0" for t in self.positions)

    def collision(self):
        """Find the first undecodable delay, even allowing multiple words per setting."""
        seen = {}
        for delay in range(3):
            for label in SHAPES:
                word = self.pattern(label, delay)
                prior, lag = seen.setdefault(word, (label, delay))
                if prior != label:
                    return dict(a=prior, i=lag, b=label, j=delay, word=word)
        # Two ticks defeat every unaligned periodic row. The Lean proof
        # checks this inference separately from the three test delays.
        require(self.align, "A fixed-period reader appeared to tolerate two clocks")
        return None

    def read_code(self, bits):
        """Host operation on the retained bits. The nominal table is a separate decoder."""
        require(len(bits) == self.count and set(bits) <= set("01"), "Wrong reader word")
        size = 5 if self.stride == 3 else 4 if self.stride <= 5 else 3
        w = bits[self.prefix:self.prefix+size]
        return w if len(w) < 4 else w[0] + max(w[1:-1]) + w[-1]

    def rate(self, bits, extra):
        require(type(extra) is int and extra >= 0, "Use a nonnegative extra delay")
        c = self.collision()
        margin = "aligned" if c is None else ("blind", "nominal", "one")[c["j"]]
        key = self.read_code(bits)
        return dict(margin=margin, key=key, answer=CODES.get(key), boundary=c,
                    covered=c is None or extra < c["j"])

    def script(self):
        # Count from the first raw rise. A successful wait costs two
        # ticks. Re-arm inside the low gap to follow a late suffix.
        delay = ()
        if not self.prefix:
            spend = WINDOW-4 if self.align else WINDOW
            delay = (Hold(spend, change=(spend-2, "")),)
            if self.align:
                delay += (Wait("1"),)
        return Script(Wait("1"), *delay, Every(self.stride, at=self.first-2, sample=0))

    def program(self):
        return self.script().compile()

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
CODES = {"000": "odd", "100": "even", "110": "B32", "111": "A64"}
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
        require(end <= READ, f"Listener would finish at {end}, past the read deadline of {READ}")

    @property
    def origin(self):
        return self.ready+4+WINDOW+self.lag+(self.extra if self.reader.align else 0)

    @property
    def label(self):
        if self.setting != "A128":
            return self.setting
        return "odd" if self.value & 1 else "even"

    def scripts(self):
        return hx711(self.setting), self.reader.script()

    def images(self):
        return tuple(s.compile() for s in self.scripts())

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
            boot(chip, image, gap=COLD-bank.cold_size(image.words))
        link = Link(trial, chips)
        logs = together(link, plans)
        data = bank.receipt(logs[0], TAG, rx=24)
        require(int(data, 2) == trial.value & 0xffffff, "Sensor read changed")
        bits = bank.receipt(logs[1], TAG, rx=trial.reader.count)
        measurements = link.sensor.check(trial.setting)
    records = traces(folder)
    times, finish, deadline = inspect(trial, records, bits)
    for source, tr in zip(trial.scripts(), records, strict=True):
        script_pins.series(tr.records, [source])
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


def check_code(trial, row):
    """Decode the actual retained word. A concrete pass cannot establish the margin."""
    reader = trial.reader
    bits = row["bits"]
    require(bits == reader.pattern(trial.label, trial.extra), "Reader observed a different waveform")
    result = reader.rate(bits, trial.extra)
    require(not result["covered"] or result["answer"] == trial.label, "Lost a covered setting")
    return result


def sensor_fast(runner):
    """Measure the fastest three receivers and two full-chunk controls."""
    rows = []
    exact, one, aligned = (Reader.fastest(d) for d in (0, 1, 2))
    for reader, extra, ready in (
            (exact, 0, 840), (one, 0, 840), (one, 1, 840), (one, 2, 840),
            (aligned, 0, 840), (aligned, 64, 840),
            (Reader(4, 4, 32), 1, 831), (Reader(10, 10, 8, prefix=24), 1, 840)):
        for setting, value in (("A128", -17), ("A128", -18), ("B32", 8388607), ("A64", -8388608)):
            trial = Trial(setting, value, reader, extra, lag=32, ready=ready)
            row = run(runner, f"fast-{len(rows):02d}", trial)
            row["rating"] = check_code(trial, row)
            if reader == Reader.fastest(extra):
                require(row["listener"] == ready+244+trial.lag+extra+20,
                        "The fastest listener missed its bound")
            if reader.samples == 32:
                require(row["listener"] == READ, "Expected a full word at the deadline")
            rows.append(row)
        odd, even, b32, a64 = rows[-4:]
        require(odd["host"] == even["host"], "The data bit changed the host schedule")
        if reader == one and extra == 1:
            require([r["bits"] for r in (b32, a64)] == ["1100", "1101"] and
                    all(r["observed"] == "ambiguous" for r in (b32, a64)),
                    "Expected two unknown words in the nominal table")
        if reader == one and extra == 2:
            require(odd["bits"] == even["bits"] and b32["bits"] == a64["bits"],
                    "Expected two pairs of collisions")
        if reader == exact or reader == aligned or reader == one and extra == 1:
            require(a64["listener"]+4 == ready+244+trial.lag+extra+24,
                    "The word was not ready four ticks before rise 27")
    return rows
