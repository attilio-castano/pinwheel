"""Direct Catalan frame and wire checks, independent of the Lean proof."""
from itertools import combinations_with_replacement
import json
from math import comb

from streaming_wire_cases import require

from . import catalan, holds


def rules(k):
    for f in combinations_with_replacement(range(k), k):
        if all(y <= i for i, y in enumerate(f)):
            yield f


def interval_word(frame, f):
    """Compile all clamps literally, including repeated vetoes."""
    k, b = frame.k, frame.base
    held = [set() for _ in range(frame.size)]
    for i in range(k):
        for j in range(f[i], i):
            p = b+i-j
            left = j+1
            while left:
                if p % k in frame.wheel.waits:
                    left -= 1
                p += 1
            p -= 1
            for t in range(p-b-i, p-b-j):
                held[t].add(p % k)
    return tuple(map(frozenset, held))


def check(frame, all_rules, pairs):
    k = frame.k
    emitted, table = {}, {}
    require(len(frame.cells) == k*(k-1)//2, "Threshold count")
    for f in all_rules:
        word = frame.emit(f)
        require(word == interval_word(frame, f), "Lost a clamp")
        row = holds.replay(k, word)
        observed = tuple(frame.read(row, i) for i in range(k))
        require(observed == f, "Frame output")
        emitted[f] = sum(1 << (t*k+x) for t, day in enumerate(word) for x in day)
        table[f] = row
    require(len(set(emitted.values())) == len(all_rules), "Collapsed programs")
    if pairs:
        second = catalan.book_frame(k, frame.base+frame.size, k)
        following = {f: second.emit(f) for f in all_rules}
        for a, u in emitted.items():
            for b, v in emitted.items():
                lower = tuple(map(min, a, b))
                require(emitted[lower] == u | v, "Simultaneous vetoes")
                row = table[a]
                for day in following[b]:
                    row = holds.apply(row, day)
                finish = second.base+second.size
                got = tuple(holds.value(row, frame.base+i)-finish for i in range(k))
                require(catalan.then(a, b) == got, "Composition")


def survey(k, full=True):
    all_rules = tuple(rules(k))
    require(len(all_rules) == comb(2*k, k)//(k+1), "Wrong number of rules")
    cases, pairs, alignments = 0, 0, []
    if full:
        for mask in range(1, 1 << k):
            wheel = holds.Wheel(k, tuple(i for i in range(k) if mask >> i & 1))
            n = wheel.durations()[0]
            for base in range(k):
                check(catalan.Frame(wheel, base, n), all_rules, False)
                cases += len(all_rules)
    if k % 2:
        for b in range(k):
            frame = catalan.book_frame(k, b, k-1)
            try:
                _ = frame.cells
            except RuntimeError as error:
                require(str(error).startswith("Frame too short"), "Unexpected failure")
                frame = catalan.book_frame(k, b, k)
            else:
                alignments.append(b)
            joint = b == 0 and k <= 7
            check(frame, all_rules, joint)
            cases += len(all_rules)
            pairs += int(joint)*len(all_rules)**2
        require(alignments == [0, 1], "Wrong short origins")
    return dict(k=k, rules=len(all_rules), frames=cases, pairs=pairs, short=alignments)


def main():
    for k in (2, 3, 4, 5, 6, 7, 9):
        print(json.dumps(survey(k, full=k <= 6)), flush=True)


if __name__ == "__main__":
    main()
