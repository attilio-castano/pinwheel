"""Combine input arrival profiles and independent wire choices on the 8×4.

The saved mixed graph includes zero macro minima and the earlier of zero
or the vacant input arrival with 100 ps advance. Undo that exact charge
before applying another profile. Keep the zero-minimum macro as a second
requirement and keep the 4 ns maximum for both. Times in graph units
except for launch parameters and borrowed samples, which are integer fs.
"""
import timing_budget as tb
import timing_closure as tc
import timing_graph as tg
import timing_mixed as mix
import timing_proof as proof
import timing_slots as slots
from streaming_8x4_tt_rehearsal import require

ADVANCE = 102000  # An extra 2 ps for the placement experiment.


def profile():
    return dict(slots=slots.SHA, same_row=True, advance_fs=ADVANCE, offset_fs=0)


def charge(samples, pvt, source):
    if source not in slots.PORTS:
        return 0
    return min(0, samples[slots.SELECTED][pvt, source][0] - 100000) * tg.FS


def shifts(samples, region, pvt, offset, jitter):
    """Additional early-mode cost compared with the original mixed class."""
    require(jitter >= 0 and pvt in tc.PVT, "Invalid input projection")
    result = {}
    for key in tb.COUNTS:
        src, _ = key
        delta = 0
        if src in slots.PORTS:
            (early, *_), (_, latest, *_) = region[pvt, src]
            require(latest + offset + jitter <= 4000000, "Late input would exceed 4 ns")
            delta = min(0, early + offset - jitter) * tg.FS - charge(samples, pvt, src)
        result[key] = delta, 0
    return result


def translate(records, samples, same_row, offset, jitter):
    """Move class minima and references by the same amount, preserving both witnesses."""
    region = slots.envelope(samples, same_row)
    changes = {p: shifts(samples, region, p, offset, jitter) for p in tc.PVT}
    result = {}
    for key, (bound, reference, pin, launch) in records.items():
        _, pvt, src, dst, i = key
        delta = changes[pvt][src, dst][i]
        result[key] = bound + delta, reference + delta, pin, launch
    return result


def screen(original, partitions, records):
    """Repeat the endpoint reduction before choosing a winning launch at each pin."""
    samples = slots.benchmark()
    region = slots.envelope(samples, True)
    classes = translate(records, samples, True, 0, ADVANCE)
    result = {}
    require(original.keys() == partitions.keys() == set(tc.PVT), "Missing mixed partition")
    for pvt in tc.PVT:
        table, old = partitions[pvt]
        delta = shifts(samples, region, pvt, 0, ADVANCE)
        require(all(inc <= 0 for inc, _ in delta.values()), "Input screen relaxed a launch")
        adjusted = {}
        for key, (h, s) in old.items():
            raw = tb.changes((20000, 250, 0, 4000, 0, 4000), key)
            require((h - charge(samples, pvt, key[0]), s) == raw, "Different vacant reference")
            adjusted[key] = h + delta[key][0], s
        rows = mix.scores(table, adjusted)
        require(rows.keys() == original[pvt].keys()
                and all(h <= original[pvt][pin][1] and s == original[pvt][pin][2]
                        for pin, (_, h, s) in rows.items()), "Input screen changed setup or improved hold")
        for i in (0, 1):
            expected = min(classes[5, pvt, src, dst, i][0] for src, dst in tb.COUNTS) // tg.FS
            require(min(value[1+i] for value in rows.values()) == expected, "Class and endpoint extrema differ")
        result[pvt] = rows
    return result


def inputs(records, samples, rate):
    """Separate the clock charge and undo the projected arrival in graph units."""
    macro = {}
    profiles = {key: (0, []) for key in samples[slots.SELECTED]}
    for pvt in tc.PVT:
        for src, dst in sorted(tb.COUNTS):
            key = rate, pvt, src, dst
            h, s = (records[key + (i,)][0] for i in (0, 1))
            hold = h - charge(samples, pvt, src) + 250 * tb.PS
            macro[pvt, src, dst] = hold, s - 19750 * tb.PS
            if src in slots.PORTS:
                profiles[pvt, src][1].append(hold)
    return macro, profiles


def limits(samples, same_row, macro, profiles, controls=()):
    region = slots.envelope(samples, same_row)
    minimum = min(hold for hold, _ in macro.values())
    cycle = max(-setup for _, setup in macro.values())
    lower = max(base - min(values) - region[k][0][0] * tg.FS for k, (base, values) in profiles.items())
    upper = min((4000000 - last[1]) * tg.FS for _, last in region.values())
    if controls:
        lower = max(lower, -min(h for h, _ in controls))
        upper = min(upper, min(s for _, s in controls))
    return minimum, cycle, lower, upper


def window(bounds, period=20000, uncertainty=250, guard=1, jitter=100):
    """Return the closed interval in graph units, or None if no common offset works."""
    require(min(uncertainty, guard, jitter) >= 0 and period > 0, "Invalid clock or launch constraints")
    peak, cycle, low, high = bounds
    total = (uncertainty + guard) * tb.PS
    first, last = low + total + jitter * tb.PS, high - jitter * tb.PS
    if total <= peak and cycle + total <= period * tb.PS and first <= last:
        return first, last
    return None


def program(samples, same_row, macro, profiles, bounds, controls=()):
    peak, cycle, low, high = bounds
    prefix = slots.channel_program(samples, profiles, same_row, low, high, tg.FS, controls)
    first, *rest = (f"⟨{h}, {s}⟩" for h, s in macro.values())
    return prefix + f"""
def chip : Margin := {first}
def chipTail : List Margin := [{', '.join(rest)}]

theorem measuredChip : joint 0 chip chipTail = ⟨{-peak}, {-cycle}⟩ := by decide +kernel

theorem projected (p : Int) (u g j : Nat) (d : Int) :
    ((∀ m ∈ chip :: chipTail, ∀ x, Effect.Covers ⟨-(↑u : Int) - g, (↑u : Int) + g - p⟩ m x →
        x.Meets 0) ∧ (∀ c ∈ channel0 :: others, c.fits d j (u + g))) ↔
    (↑u : Int) + g ≤ {peak} ∧ {cycle} + (↑u : Int) + g ≤ p ∧
      ({low} : Int) + u + g + j ≤ d ∧ d + j ≤ {high} := by
  rw [← joint_robust, measuredChip, Window.accepts_iff, slotWindow]
  dsimp only
  omega

#print axioms projected
"""

def certify(samples, same_row, macro, profiles, bounds, controls=()):
    def source(t):
        return program(samples, same_row, macro, profiles, t, controls)

    code, log = proof.kernel(source(bounds))
    approved = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in ("slotWindow", "projected")]
    require(code == 0 and log.strip().splitlines() == approved, "Unproved joint timing claim: " + log[:500])
    # Challenge each reduction separately at the finest graph resolution.
    peak, cycle, low, high = bounds
    for bad in ((peak + 1, cycle, low, high), (peak, cycle, low - 1, high)):
        stop = "theorem projected" if bad[0] != peak else "theorem slotWindow"
        code, log = proof.kernel(source(bad).split(stop, 1)[0])
        require(code != 0 and log.count("error:") == 1 and "Tactic `decide` proved" in log and "is false" in log,
                "Wrong result for overstated tolerance: " + log[:500])


def compare(name, samples, records, *, fast=False, period=20000, uncertainty=250, guard=1, jitter=100, offset=0):
    """Check the input window and every other measured path at the same time."""
    for rate in sorted({key[0] for key in records}):
        macro, profiles = inputs(records, samples, rate)
        for same_row in (True, False):
            b = limits(samples, same_row, macro, profiles)
            if not fast:
                certify(samples, same_row, macro, profiles, b)
            region = "same row" if same_row else "all rows"
            pair = window(b, period, uncertainty, guard, jitter)
            note = "no offset works"
            if pair:
                first, last = pair
                status = "in" if first <= offset * tb.PS <= last else "out"
                note = f"[{first / tb.PS:.8f}, {last / tb.PS:.8f}] ps  {status}"
            print(f"{name:9} {rate}%  {region:9} {note}")


if __name__ == "__main__":
    import argparse
    import timing_networks as networks

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", choices=networks.BENCHMARKS, required=True)
    parser.add_argument("--fast", action="store_true", help="Omit kernel checks and negative controls")
    args = parser.parse_args()
    print("Both extractions, independent arcs. Offset 0 ±100 ps with 1 ps reserve, U = 250 ps and P = 20 ns.")
    compare(args.benchmark, slots.benchmark(), mix.parse(networks.benchmark(args.benchmark)), fast=args.fast)
