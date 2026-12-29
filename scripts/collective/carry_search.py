"""Search for independent senders, one greedy guard and one fixed sum sample.

All masks have their earliest tick at the low bit. A sender transmits L
symbols per operand bit, each with K-1 data ticks and a release. The guard
accepts a high and then skips P-1 ticks. Its next eligible tick represents
the carry. A high pulse at the reader means sum=1.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations_with_replacement, product


def wave(code, length, slot):
    body = (1 << (slot-1))-1
    return sum(((body+1) | (body if code >> i & 1 else 0)) << (i*slot) for i in range(length))


def track(line, stride, ready):
    hits = 0
    while active := line >> ready:
        ready += (active & -active).bit_length()-1
        hits |= 1 << ready
        ready += stride
    return ready, hits


def groups(length, slot, stride):
    """Index a shared code by its action on early and late phases.

    If there are m hits, a late start y can reset to an early x
    only if y + m*stride <= period + x. Any histories that become
    identical cannot give opposite sums.
    """
    period = length*slot
    index = defaultdict(lambda: ([], [], []))
    for code in range(1 << length):
        line = wave(code, length, slot)
        states = [track(line, stride, i) for i in range(stride)]
        for x, (early, u) in enumerate(states):
            if early < period+x or states[x] != states[0]:
                continue
            m = u.bit_count()
            if m < 3:
                continue
            for y in range(x+1, min(stride, period+x-m*stride+1)):
                late, v = states[y]
                if u == v or v.bit_count() != m or late-period not in (x, y) or early-period not in (x, y):
                    continue
                action = (early == period+y) + (late == period+y)
                index[m, x, y][action].append((code, u, v))
    for key, actions in index.items():
        if all(actions):
            yield key, actions


def pulses(hits, stride, low):
    mask = 0
    for i in range(stride+1-low, stride+2):
        mask |= hits << i
    return mask


def taps(candidates, stride, low, period, same):
    """For 00 and 11 read the incoming carry, otherwise its complement."""
    usable = (1 << period) - (1 << (stride+1))
    for code, early, late in candidates:
        u, v = (pulses(h, stride, low) for h in (early, late))
        ok = ((v & ~u) if same else (u & ~v)) & usable
        if ok:
            yield code, ok


def combine(kill, propagate, generate):
    """A four-entry mask factors into independent ANDs iff both diagonal
    intersections agree. Then take the union of each row and column.
    """
    by_mask = defaultdict(list)
    for (a, u), (b, v) in combinations_with_replacement(propagate, 2):
        if u & v:
            by_mask[a & b].append((a, b, u & v))
    for (c, v), (d, w) in product(kill, generate):
        if v & w:
            for a, b, ok in by_mask.get(c & d, ()):
                if ok & v & w:
                    yield (c | b, a | d, c | a, b | d), ok & v & w


@dataclass(frozen=True)
class Design:
    length: int
    slot: int
    stride: int
    hits: int
    early: int
    late: int
    low: int
    codes: tuple
    samples: int


def designs(length, slot):
    period = length*slot
    for stride in range(4, (period-1)//3 + 1):
        for key, actions in groups(length, slot, stride):
            for low in range(1, stride-2):
                tables = [list(taps(group, stride, low, period, i != 1))
                          for i, group in enumerate(actions)]
                if all(tables):
                    for codes, samples in combine(*tables):
                        yield Design(length, slot, stride, *key, low, codes, samples)


def shortest(limit):
    """Report the first solutions at the shortest period up to the given limit."""
    for period in range(13, limit+1):
        results = [next(designs(period//k, k), None) for k in range(3, period+1)
                   if period % k == 0]
        if any(results):
            return [d for d in results if d]
    return []
