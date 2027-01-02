"""Change a single START count. Can a listener recover the decision?

The fault location and every fault action stay fixed across both trials.
The search uses only the selected roles. No result is fed into the chips.
"""
from streaming_transport import Opcode, command
from streaming_wire_cases import require

from . import echo
from .echo import Roles
from .seven import BANKS, Election


def lowest(mask):
    return mask & -mask


def challenge(roles):
    """Produce a split, a lost handoff, or two correct opposite answers."""
    helpers = roles.pulse | roles.idle
    for side in BANKS:
        on = helpers & side
        if on.bit_count() < 2:
            # Remove the sole helper. On this bank all honest voters say
            # yes. On the other bank, add one yes to expose the split.
            bad = on or lowest(side)
            base, flip = side ^ bad, lowest(127 ^ side)
            wave = "0"
            break
    else:
        # Keep one bank low forever. A single yes on the other bank now
        # changes the first answer. Idle drive there can hide the change.
        flip = lowest(roles.idle) or 1
        bad = 8 if flip & 7 else 1
        base, wave = 0, "1"
    fault = bad.bit_length()-1
    return tuple(Election(mask, fault, wave, 8, False) for mask in (base, base | flip))


def install(roles):
    return echo.install(*challenge(roles), roles=roles, listen=True)


def repair(roles):
    """Nearest 18-word solution, changing the fewest voter roles."""
    pulse = 0
    for bank in BANKS:
        for _ in range(2):
            # Keep existing pulses. All idle roles must change anyway.
            free = bank & ~pulse
            pulse |= lowest((free & roles.pulse) or (free & roles.idle) or free)
    return Roles(pulse)


def counts(run, j):
    row = []
    for plan in run.job.plans:
        t, request, span = plan.frames[4*j]
        count = request.payload >> 96 & 65535
        require(t == j*run.job.stride and span == 245 and request == command(
            request.sequence, Opcode.START, expected_generation=1, bit_count=count), "Bad launch")
        row.append(count)
    return row


def inspect(run, traces):
    job, fault = run.job, run.fault
    require(len(job.images) == 8 and job.stride == 986 and job.lag == 0 and job.late is None,
            "Expected eight ports and ideal voting wires")
    require(job.rounds == challenge(job.roles) and fault == job.rounds[0].fault, "Changed challenge")
    require(all(tuple(tuple((t.chip, t.pin, t.delay) for t in line) for line in pair) ==
                (tuple((i, 0, 0) for i in range(3)), tuple((i, 0, 0) for i in range(3, 7)))
                for pair in job.wires), "Wrong taps")
    report = echo.inspect(run, traces)
    for j, (e, row) in enumerate(zip(job.rounds, report["rounds"], strict=True)):
        require(e.check() == bool(j), "The first vote must change")
        require(len({tuple(pair) for pair in row["raw"]}) == 1, "No common input")
        row.update(proposals=e.proposals, wave=e.wave, counts=counts(run, j))
    a, b = report["rounds"]
    require(sum(x != y for x, y in zip(a["counts"], b["counts"], strict=True)) == 1,
            "Expected one changed count")
    require(all(d is not True for d in a["decisions"][:7]), "First decision is no")
    agree = all(d is not False for d in b["decisions"][:7])
    same = a["raw"][7][1] == b["raw"][7][1]
    require(agree == job.roles.agrees, "The split prediction failed")
    if agree:
        require(b["decisions"][7] and a["decisions"][7] == same and
                same != job.roles.publishes, "The two listener observations do not witness the claim")
    report.update(pulse=job.roles.pulse, idle=job.roles.idle, agrees=agree,
                  publishes=job.roles.publishes, fault=fault+1, cold=run.cold,
                  words=[[f"{w:016x}" for w in im.words] for im in job.images])
    return report


def claim(run, report):
    """Check two votes across RELEASE on one installation at the Ready.step boundary."""
    roles = run.job.roles
    checks = [f"""import Pinwheel.Collective.SevenPair

open Pinwheel.Collective.Seven.Forward

def plan := layout {roles.pulse} {roles.idle}

-- These two claims are universal over proposals, fault and time.
example : {"" if roles.agrees else "¬"}Consistent plan := by
  rw [consensus,vote_iff]
  unfold Cover
  decide +kernel

example : {"" if roles.publishes else "¬"}(Ballots plan ∧ Handoff plan) := by
  rw [handoff_iff]
  unfold Cover
  decide +kernel

example : words plan = {sum(len(w) for w in report["words"][:7])} := by decide +kernel
"""]
    reports = []
    for j, (e, row) in enumerate(zip(run.job.rounds, report["rounds"], strict=True)):
        trial = "beforeEdit" if j == 0 else "afterEdit"
        loads = ",\n    ".join(
            f"[{im.idle_levels}, {im.idle_enabled}, {n}, " + ", ".join(f"0x{w}" for w in words) + "]"
            for im, n, words in zip(run.job.images, row["counts"], report["words"], strict=True))
        a, b = row["raw"][7]
        results = ", ".join(f"({str(v).lower()}, {t})" for v, t in
                            zip(row["decisions"], row["retained"], strict=True) if v is not None)
        checks.append(f"""-- Chip order, voter 1 first. Exclude the fault from the decisions.
def {trial} := ballot {e.fault} {e.proposals} {str(e.act(9)).lower()} {str(e.act(20)).lower()}

-- Each row gives idle levels, idle enables, START count and the image words.
example : loads plan {trial} =
    [{loads}] := by decide +kernel
""")
        reports.append(f"    ({a}, {b}) [{results}]")
    checks.append(f"""-- The samples at ticks 9 and 20, then each retained decision and its first tick.
-- Any release time from tick 36, any idle gap, sufficient transfer tags.
example : Consecutive plan beforeEdit afterEdit
{reports[0]}
{reports[1]} := by
  apply consecutive <;> decide +kernel
""")
    return "\n".join(checks)


def examples():
    # The last character is the passive listener. A dash marks the faulty device.
    for name, roles, records in (
        ("four", Roles(27), ["000-0000", "111-1111"]),
        ("idle", Roles(26, 1), ["000-0001", "111-1111"]),
        ("three", Roles(11), ["000-0000", "100-1110"]),
        ("other", Roles(25), ["-0000000", "-1110000"]),
        ("park", Roles(0, 127), ["000-0001", "111-1111"]),
    ):
        yield name, install(roles), records


def disturbances():
    return ()
