"""Three small experiments on the same public Pinwheel interface.

The compiler inputs below include no vacancy, crew or expected decision.
Run a connected network before calling the corresponding checks.
"""
from dataclasses import dataclass

from streaming_transport import Opcode
from streaming_wire_cases import require

from . import echo, flow_return_install, flow_return_pins, flow_return_raw, parallel, seven_pins
from .admissions import Jobs
from .flow_cover import Pair
from .flow_date_cases import forward, last
from .flow_return import Directory, query
from .seven import Election


# Job numbers, crews and mask bits all start at zero. Crew 3 is the fallback.
BOOK = Directory(3, (3, 0, 6, 7, 4, 2, 0))

# Hashes of the interleaved public records from language-dates-pins-01.
REPAIRS = {
    (0b110001, 0b111110, 0b0010): "e3dbb66b7dadaedb007593420351494b60fc958b18e7e5e2f2507f387015d8e6",
    (0b110101, 0b111110, 0b0010): "7795c5869e7c2d31f97a8f97dad203aa5f247b538c2620fc573508759db911c7",
}


SHORT = {
    (0b110001, 0b111110, 0b0010): "91ddfeaa0b9028b26750110d41576477b19c51b005456c8df2517632fa5508d1",
    (0b110101, 0b111110, 0b0010): "d0f80f79dc387d25734458022fce51b0d97e3e06324d50bb96878ebf6de0ab2e",
}


def providers(a, b):
    return Pair(Jobs((0, 0, 0, 0, 4, 16), a), Jobs((0, 1, 2, 4, 8, 16), b))


def repair(a, b, accept, book=BOOK, *, public=False):
    """The entire program. Use the maximum data and reply delays at both joins."""
    job = forward(providers(a, b))
    require(book.crews == 3 and len(book.eligible) == job.rows, "Need a 7 by 3 directory")
    if public:
        return flow_return_install.install(job, *query(7, book.specialize(accept)), last(job, 0))
    crew = book.choose(job)
    p, policy = query(4, accept)
    return flow_return_install.install(crew, p, policy, last(crew, 0))


def changes(reference, installed):
    """Allow only data edits. Return every affected port, time and TX word."""
    require(installed.budget() == reference.budget() and installed.wires == reference.wires
            and installed.periods == reference.periods and installed.images == reference.images,
            "Changed cost, wires or images")
    edits = []
    for i, (left, right) in enumerate(zip(reference.plans, installed.plans, strict=True)):
        for (t, r, n), (start, q, length) in zip(left.frames, right.frames, strict=True):
            require((t, n) == (start, length), "Changed host schedule")
            if q.packet != r.packet:
                require(q.opcode is Opcode.EXCHANGE64 and q.logical >> 64 == r.logical >> 64,
                        "Only the data of an EXCHANGE64 may change")
                edits.append(dict(port=i, at=t, before=r.bytes.hex(), after=q.bytes.hex(),
                                  payload_xor=f"{q.logical ^ r.logical:016x}"))
    return edits


def reference(a, b, accept, book=BOOK):
    """Independent greedy admission and an ordinary table lookup."""
    left, right = providers(a, b).reference()
    job = next(i for i in range(7) if not (left | right) >> i & 1)
    row = book.eligible[job]
    crew = next((i for i in range(3) if row >> i & 1), 3)
    return (left, right), (job, crew), accept >> crew & 1


def predict(masks, installed, book=BOOK):
    """Replay the timed guards separately. Check against the Flow and greedy results."""
    actual, contacts = flow_return_raw.run(installed)
    grants, indices, answer = reference(*masks, book)
    choices = indices[:1] if len(installed.blocks) == 2 else indices
    require(flow_return_raw.verify(installed, actual, contacts) == choices and
            actual[-1].answer == answer, "The chain differs from greedy selection")
    report = dict(grants=grants, choices=choices, answer=answer, crew=indices[1],
                  matches=[c.match for c in contacts],
                  sample=installed.blocks[-1].origin+actual[-1].sample)
    return actual, contacts, report


def check_repair(masks, installed, traces, book=BOOK, *, public=False):
    frames = [tr.responses(p) for tr, p in zip(traces, installed.plans, strict=True)]
    require(not any(r.fault for log in frames for r in log), "Faulted port")
    actual, contacts, report = predict(masks, installed, book)
    flow_return_pins.inspect(installed, actual, contacts, traces, frames)
    trace = parallel.identity(traces, installed.periods)
    previous = SHORT if public else REPAIRS
    if masks in previous and book == BOOK:
        require(previous[masks] == trace, "Trace differs from the earlier pin replay")
    base = repair(*next(iter(REPAIRS)), public=public)
    report.update(masks=masks, table=book.eligible, public=public, trace=trace, cost=installed.budget(),
                  changes=changes(base, installed))
    return report


@dataclass(frozen=True)
class Ballot:
    """Number devices 1–7 in the demo. Zero disconnects the fault injector."""
    proposals: int = 7
    fault: int = 4
    wave: str = "0011"
    low: int = 2
    style: str = "resident"
    lag: int = 0
    late: int = 0
    listen: bool = False

    def install(self):
        require(self.style in ("resident", "shortened", "simple"), "Unknown ballot")
        require(1 <= self.low <= 12 and 0 <= self.lag <= 12 and 0 <= self.late <= 7,
                "Use 1–12 low ticks, 0–12 honest delay and a known voter")
        fault = self.fault-1 if self.fault else None
        late = self.late-1 if self.late else None
        simple = self.style == "simple"
        e = Election(self.proposals, fault, self.wave, self.low, probe=simple)
        if simple:
            require(not self.listen, "The extra listener uses the resident ballot's second window")
            return seven_pins.install(e, lag=self.lag, late=late)
        return echo.install(e, lag=self.lag, late=late, tail=self.style == "resident", listen=self.listen)

    def check(self, run, traces):
        simple = self.style == "simple"
        if simple:
            info = seven_pins.inspect(run, traces)
            row = dict(decisions=info["decisions"], retained=info["retained"],
                       raw=[[x] for x in info["raw"]], certified=info["ordinary"])
        else:
            info = echo.inspect(run, traces)
            row, = info["rounds"]
        return dict(ballot=vars(self), trace=info["trace"], edges=info["edges"],
                    words=[[f"{w:016x}" for w in im.words] for im in run.job.images], **row)


def ballots():
    """One clock changes, with the identical faulty action sequence and inputs."""
    yield Ballot(wave=echo.pulse(9), low=8, style="simple"), "111-111"
    yield Ballot(), "111-111"
    yield Ballot(low=1), "111-000"
    yield Ballot(low=8, wave=echo.pulse(9), style="shortened"), "111-000"
    yield Ballot(listen=True), "111-1111"
    yield Ballot(low=1, listen=True), "111-0000"
