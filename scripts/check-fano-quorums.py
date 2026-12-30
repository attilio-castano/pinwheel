"""Exhaust the two ideal samples in docs/pinwheel-fabrics.md using only Python."""

from itertools import combinations, product

PEERS = set(range(1, 8))
OMITTED = ({1, 2, 3}, {1, 4, 5}, {1, 6, 7}, {2, 4, 6})
WIRES = tuple(PEERS - line for line in OMITTED)
EARLY, LATE, ABSTAIN = range(3)


def check():
    for line in OMITTED:
        a, b, c = sorted(line)
        if a ^ b != c:
            raise ValueError(f"Not a Fano line: {line}")
    for a, b in combinations(WIRES, 2):
        if len(a & b) != 2:
            raise ValueError(f"Unexpected quorum intersection: {a}, {b}")

    cases = unanimous = undecided = 0
    for faulty in sorted(PEERS):
        honest = sorted(PEERS - {faulty})
        pins = [i for i, drivers in enumerate(WIRES) if faulty in drivers]
        if not 1 <= len(pins) <= 3:
            raise ValueError(f"Invalid output count for device {faulty}")

        # Each faulty output may sink or release independently at each sample.
        sinks = [set(subset) for size in range(len(pins) + 1)
                 for subset in combinations(pins, size)]
        for votes in product((EARLY, LATE, ABSTAIN), repeat=len(honest)):
            # A wire is eligible only if all its honest drivers release it.
            eligible = []
            for window in (EARLY, LATE):
                releasing = {p for p, vote in zip(honest, votes) if vote == window}
                eligible.append({i for i, drivers in enumerate(WIRES)
                                 if drivers - {faulty} <= releasing})

            for early_sink, late_sink in product(sinks, repeat=2):
                high = (eligible[EARLY] - early_sink, eligible[LATE] - late_sink)
                cases += 1
                if all(high):
                    raise AssertionError(("conflict", faulty, votes, high))
                if votes[0] != ABSTAIN and len(set(votes)) == 1:
                    unanimous += 1
                    if not high[votes[0]]:
                        raise AssertionError(("blocked", faulty, votes, high))
                if not any(high):
                    undecided += 1

    totals = cases, unanimous, undecided
    if totals != (177876, 488, 156956):
        raise AssertionError(("unexpected coverage", totals))
    print(f"{cases} cases, {unanimous} unanimous, {undecided} undecided")
    print("No conflicting certificates or blocked unanimous votes.")


if __name__ == "__main__":
    check()
