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
