"""One pulse, two starting times. A short ballot on the original two banks."""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, Pins, WaitLimit, lower
from streaming_transport import Flags, Opcode
from streaming_wire_cases import require

from . import bank, parallel
from .echo import pulse
from .seven import Election, PEERS
from .seven_pins import ACCEPT, TAG, contacts, decision, links, response


@dataclass(frozen=True)
class Window:
    """A no skips the pulse. Both enter the very same un-driven wait."""

    budget: int | None = 4
    high: int = 1
    low: int = 1

    @property
    def pulse(self):
        return self.low+3

    def first(self, yes):
        return self.pulse+self.high-1 if yes else 1

    def safe(self, early, late):
        """Each source has one delay shared across all destinations."""
        return (early >= self.high-1 and late-early < self.high and
                (self.budget is None or self.budget >= self.first(True)+late))

    def image(self):
        vote = Cell(low_cycles=self.low, high_cycles=self.high, high_enabled=1)
        test = Guard(3, 0, WaitLimit(self.budget))
        return lower([Instruction("stream", vote),
                      Instruction("drive_wait", guard=test, pins=Pins()),
                      Instruction("halt")])

    def inspect(self, raw, vote):
        """Find the raw hit and the pre-edge terminal state, if any."""
        first = self.first(vote)
        end = len(raw) if self.budget is None else first+self.budget
        hit = raw.find(0, first, end)
        if hit != -1:
            return True, hit, hit+4
        return False, None, None if self.budget is None else end+2


@dataclass(frozen=True)
class Job:
    rounds: tuple[Election, ...]
    window: Window
    plans: tuple
    images: tuple
    wires: tuple
    delays: tuple
    slip: tuple | None
    stride: int
    periods: tuple = (1,)*7

    @property
    def length(self):
        return self.stride*len(self.rounds)


def install(*rounds, window=Window(), lag=0, slip=None):
    """Repeated votes can share one upload only with a bounded guard."""
    image = window.image()
    count = len(rounds)
    require(1 <= count <= 32 and (count == 1 or window.budget is not None),
            "A permanent WAIT is not releasable")
    delays = (lag,)*7 if type(lag) is int else tuple(lag)
    require(len(delays) == 7 and all(type(d) is int and d >= 0 for d in delays),
            "Supply one lag or seven nonnegative delays")
    require(slip is None or (len(slip) == 2 and all(i in PEERS for i in slip)),
            "Slip one sender at one receiver")
    require(max(window.first(True)+(window.budget or 1)+3, window.pulse+window.high+max(delays)+4) <= 40,
            "Keep observation inside the quiet interval of START")
    fault = rounds[0].fault
    require(all(e.fault == fault and not e.probe and e.sample == window.pulse for e in rounds),
            "Fix the fault location and align the reference ballot with the pulse")
    images = (image,)*7
    plans = tuple(bank.plans(images))
    wave = bytearray()
    start = 0
    for j, e in enumerate(rounds):
        bank.launch(plans, [int(e.vote(i)) for i in PEERS], start)
        for p in plans:
            p.add(p.end, Opcode.EXCHANGE0, tag=TAG+j)
            p.add(p.end, Opcode.EXCHANGE0, tag=TAG+j)
            if window.budget is not None:
                p.add(p.end, Opcode.RELEASE, tag=TAG+j)
        stride = plans[0].end-start
        start += stride
        if fault is not None:
            wave.extend(e.act(t-ACCEPT) for t in range(stride))
    def tap(origin, receiver):
        k = origin.chip
        return bank.Tap(k, 0, (0 if k == fault else delays[k])+int(slip == (k, receiver)))

    wires = tuple(tuple(tuple(tap(t, i) for t in bus) for bus in pair)
                  for i, pair in enumerate(links(7, fault, 0)))
    job = Job(rounds, window, plans, images, wires, delays, slip, stride)
    return parallel.Run(job, fault, bytes(wave))


def inspect(run, traces):
    job, w = run.job, run.job.window
    contacts(run, traces, bytes(e.act(t-ACCEPT) for e in job.rounds for t in range(job.stride)))
    reports = []
    span = 3 if w.budget is None else 4
    for j, e in enumerate(job.rounds):
        start = j*job.stride
        part = slice(start, start+job.stride)
        good = [job.delays[i] for i in PEERS if i != e.fault]
        certified = not job.slip and w.safe(min(good), max(good))
        reference = traces[0].column(19)[part][ACCEPT:]
        if certified:
            expected = 0 in reference
            if not any(good):
                require(expected == e.check(), "Pulse lost")
            unanimous = {e.vote(i) for i in PEERS if i != e.fault}
            if len(unanimous) == 1:
                require(expected in unanimous, "Honest unanimity lost")
        decisions, hits, stops, flags = [], [], [], []
        for i, tr in enumerate(traces):
            vote = e.vote(i)
            raw = tr.column(19)[part][ACCEPT:]
            yes, hit, done = w.inspect(raw, vote)
            times = job.plans[i].frames[span*j:span*j+span]
            log = [response(tr, *frame) for frame in times]
            if w.budget is None:
                state = Flags.VALID | (Flags.RETAINED if yes else Flags.BUSY)
                require(all(q.tag == TAG and q.tx_free == 2 and
                            not (q.data or q.tx_accepted or q.rx_start or q.rx_valid or q.rx_queued)
                            for q in log) and log[0].flags == Flags.VALID | Flags.BUSY and
                        log[1].flags == log[2].flags == state, "Wrong persistent state")
            else:
                require(decision(log, TAG+j) == yes, f"Wrong retained answer on {i}")
            quiet = slice(start+ACCEPT, start+ACCEPT+40)
            require(all(tr.column(k)[quiet] == bytes([v])*40
                        for k, v in [(5, 1), (6, 0), (7, 0)]), "Host active during vote")
            busy = bytearray(job.stride)
            until = job.stride if done is None else ACCEPT+done-1
            busy[ACCEPT:until] = b"\1"*(until-ACCEPT)
            held = bytearray(job.stride)
            if vote:
                held[ACCEPT+w.pulse:ACCEPT+w.pulse+w.high] = b"\1"*w.high
            require(tr.column(14)[part] == busy and not any(tr.column(15)[part]),
                    f"Wrong deadline or levels on {i}")
            require(tr.column(16, True)[part] == held and not tr.column(16)[part][-1],
                    f"Wrong pulse on {i}")
            if certified and i != e.fault:
                require(yes == expected, "Answer differs from common interval")
            decisions.append(None if i == e.fault else yes)
            hits.append(hit)
            stops.append(done)
            flags.append(int(log[1].flags))
        reports.append(dict(decisions=decisions, hits=hits, retained=stops, flags=flags,
                            certified=certified))
    return dict(edges=sum(tr.start+tr.length for tr in traces),
                trace=parallel.identity(traces, job.periods), rounds=reports)


def examples():
    """Keep the fault on device 4, including when it copies the silent vote."""
    def ask(proposals, wave="0", t=4):
        return Election(proposals, 3, wave, t-1, False)

    help_once = ask(7, pulse(4))
    silent = ask(7)
    both = ask(17)
    no, yes = "000-000", "111-111"
    yield "repeat", install(help_once, silent, ask(0, "1"), both, ask(127)), [yes, no, no, yes, yes]
    yield "unbounded-no", install(silent, window=Window(None)), [no]
    yield "unbounded-yes", install(help_once, window=Window(None)), [yes]
    yield "short", install(both, window=Window(3)), ["100-100"]
    yield "wide", install(help_once, window=Window(4, 2)), ["000-111"]
    yield "wide-forever", install(help_once, window=Window(None, 2)), ["000-111"]
    yield "offset", install(ask(7, pulse(11), 11), window=Window(11, 1, 8)), [yes]


def disturbances():
    """Transport is uniform across receivers until the single tap change."""
    all_yes = Election(127, 3, "0", 3, False)
    mixed = Election(17, 3, "0", 3, False)
    yield "late", install(all_yes, mixed, lag=1), ["111-111", "100-100"]
    # Help a lone yes at each extreme of the staggered windows.
    def ask(proposals, wave="0"):
        return Election(proposals, 3, wave, 3, False)

    slow = (1, 1, 1, 0, 2, 2, 2)
    trials = (ask(127), ask(1, pulse(5)), ask(1, pulse(6)), ask(7, pulse(4)), ask(0, "1"))
    yield "protected", install(*trials, window=Window(7, 2), lag=slow), [
        "111-111", "111-111", "111-111", "000-000", "000-000"]
    yield "compacted", install(ask(7, pulse(4)), window=Window(7, 2),
                                lag=(0, 0, 0, 0, 1, 1, 1)), ["000-111"]
    yield "separated", install(ask(127), window=Window(8, 2),
                                lag=(1, 1, 1, 0, 3, 3, 3)), ["000-000"]
    yield "short-stop", install(Election(16, 0, pulse(7), 3, False), window=Window(6, 2),
                                lag=slow), ["-000100"]
    yield "one-slip", install(ask(1, pulse(5)), window=Window(7, 2),
                              lag=slow, slip=(0, 6)), ["111-110"]
