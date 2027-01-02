"""Read a simultaneous Flow transfer from its ordinary quad responses."""
from . import bank, parallel
from .checks import require
from .demo_checks import packed, words
from .script_pins import unserviced
from .slots import ACCEPT, FRAME, TAG
from .source_check import quote


def inspect(job, traces, *, evidence=None):
    """Require completion by the requested tick, even inside a long START frame."""
    returned, times, hits, samples = {}, {}, {}, {}
    for name, tr, plan, timing, script in zip(job.names, traces, job.plans, job.calendars,
                                              job.scripts, strict=True):
        require(bank.start(plan) == timing.count, f"{name} did not receive its START count")
        stops = tr.stops()
        require(len(stops) == 1, f"{name} did not stop exactly once")
        done = stops[0]+1-ACCEPT
        limit = timing.retained
        require(done <= job.deadline, f"{name} missed deadline +{job.deadline} at +{done}")
        require(limit.earliest <= done and (limit.latest is None or done <= limit.latest),
                f"{name} outside completion window {limit} at +{done}")
        require(plan.frames[1][0] == job.release, f"Wrong {name} readout time")
        if job.release > FRAME:
            tr.quiet(job.release)
        returned[name] = bank.receipt(tr.responses(plan), TAG, rx=timing.rx_bits)
        run = unserviced(name, script, tr, timing.count, returned[name])
        hits[name], samples[name] = list(run.hits), list(run.samples)
        require(run.retained == done, f"{name} differs from source timing")
        times[name] = done
    row = dict(rx=returned, retained=times, hits=hits, samples=samples,
               trace=parallel.identity(traces, job.periods),
               edges=sum(t.start+t.length for t in traces))
    if evidence is not None:
        _, report = evidence
        require(row["edges"] == report["edges"] and row["trace"] == report["reference_sha256"],
                "Cannot reconstruct the session")
        row.update(report)
    return row


def line(bus):
    return "[" + ", ".join(f"⟨⟨{a.chip}, by decide⟩, ⟨{a.pin}, by decide⟩, {a.delay}⟩" for a in bus) + "]"


def claim(job, traces, row):
    edges = slice(ACCEPT, ACCEPT+job.deadline+1)
    cards = []
    for name, source, image, tr, plan, pair in zip(job.names, job.scripts, job.images, traces,
                                                  job.plans, job.wires, strict=True):
        x, y = map(line, pair)
        inputs = packed(tr.column(19)[edges], 2)
        enables = packed(tr.column(16, True)[edges], 3)
        hits, samples = (sum(1 << t for t in row[key][name]) for key in ("hits", "samples"))
        result = ", ".join("true" if b == "1" else "false" for b in row["rx"][name])
        cards.append(f"""⟨{quote(source)},
      {words(image.words)}, {bank.start(plan)}, ⟨{x}, {y}⟩,
      {row['retained'][name]}, 0x{inputs:x}, 0x{enables:x}, 0x{hits:x}, 0x{samples:x}, [{result}]⟩""")
    n = len(cards)
    data = ",\n    ".join(cards)
    return f"""import Pinwheel.Collective.ReplayFlow
open Pinwheel.Collective.Replay.Fabric

-- Source, words, count, both input buses, first retained edge,
-- raw inputs, enables, successful poll times, sample times and returned bits.
def measured (i : Fin {n}) : Card {n} :=
  let rows : Vector (Card {n}) {n} := #v[{data}]
  rows.get i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
example : Checked measured {job.deadline} := by
  apply check <;> decide +kernel
"""
