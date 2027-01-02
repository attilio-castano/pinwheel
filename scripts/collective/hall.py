"""Hall certificates, counterfactuals and the reverse interface.

Bit j of a mask denotes slot j. A request is (release, deadline, units).
Optimizing, checking a certificate and simulating returning times are
separate operations. No optimizing oracle is used to program a guard.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .allocation import Market
from .programs import binary


def interval(a, b):
    return (1 << b)-(1 << a)


def indices(x):
    require(type(x) is int and x >= 0, "Expected a finite mask")
    while x:
        first = x & -x
        yield first.bit_length()-1
        x -= first


def first(x, c):
    """Up to c earliest set bits."""
    left = x
    while left and c:
        left &= left-1
        c -= 1
    return x ^ left


def gamma(rows):
    """Look for the common column left of a private column of an earlier row."""
    for i, x in enumerate(rows):
        for y in rows[i+1:]:
            same = x & y
            if same and (same & -same) < (x & ~y):
                return False
    return True


def award(x, rows, caps):
    for y, c in zip(rows, caps, strict=True):
        used = first(x & y, c)
        yield used
        x ^= used


def matching(x, rows, caps):
    """Independent optimum via augmenting paths, expanding copies only as needed."""
    owner = {}

    def search(i, seen):
        for j in indices(x & rows[i]):
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or search(owner[j], seen):
                owner[j] = i
                return True
        return False

    for i, c in enumerate(caps):
        for _ in range(c):
            if not search(i, set()):
                break
    return len(owner)


def union(rows, pick):
    result = 0
    for i in indices(pick):
        result |= rows[i]
    return result


def excess(x, rows, caps, pick):
    return sum(caps[i] for i in indices(pick))-(x & union(rows, pick)).bit_count()


def certify(x, rows, caps, awards, loss, pick):
    """Check one primal and one dual certificate. No Γ or ordering assumption."""
    d = len(rows)
    require(len(awards) == len(caps) == d and type(pick) is int and 0 <= pick < 1 << d,
            "Certificate shape")
    left = x
    for a, r, c in zip(awards, rows, caps, strict=True):
        require(type(a) is int and a >= 0 and not a & ~(left & r) and a.bit_count() <= c,
                "Infeasible allocation")
        left ^= a
    require(sum(caps) == loss+(x ^ left).bit_count() and excess(x, rows, caps, pick) == loss,
            "Nonzero duality gap")


def cuts(x, rows, caps):
    """Full witness enumeration. Use only on small instances."""
    peak, low, high = 0, 0, 0
    for pick in range(1, 1 << len(rows)):
        score = excess(x, rows, caps, pick)
        if score > peak:
            peak, low, high = score, pick, pick
        elif score == peak:
            low &= pick
            high |= pick
    return peak, low, high


def sets(x, rows, caps):
    """No interval assumption. Walk back using unions of wishes."""
    steps = []
    for y, c in zip(rows, caps, strict=True):
        assigned = first(x & y, c)
        x ^= assigned
        steps.append((assigned, x & y))
    low = high = l = u = 0
    for i in reversed(range(len(rows))):
        used, missed = steps[i]
        if used.bit_count() < caps[i] or l & used:
            l |= rows[i]
            low |= 1 << i
        if not missed & ~u:
            u |= rows[i]
            high |= 1 << i
    return sum(caps)-sum(a.bit_count() for a, _ in steps), low, high


def returns(n, x, jobs, initial=(0, 0)):
    """A pure function of forward events and the next pair of dates."""
    answer = []
    for a, b, c in jobs:
        require(c > 0, "Positive requests needed for the last award")
        ready = x & interval(a, b)
        used = first(ready, c)
        x ^= used
        spare = ready ^ used
        last = used.bit_length()-1 if used.bit_count() == c else n
        denial = next(indices(spare), n)
        answer.append((n-a, n-last, n-denial))
    lo, hi = initial
    times = []
    for w, h, k in reversed(answer):
        if lo >= h:
            lo = max(w, lo)
        if hi >= k:
            hi = max(w, hi)
        times.append((lo, hi))
    return tuple(reversed(times))


def members(n, jobs, times):
    low = high = 0
    for i, ((a, _, _), (lo, hi)) in enumerate(zip(jobs, times, strict=True)):
        require(0 <= lo <= hi <= n, "Invalid return")
        if n-a <= lo:
            low |= 1 << i
        if n-a <= hi:
            high |= 1 << i
    return low, high


@dataclass(frozen=True)
class Day:
    """The time-only board has fixed positive quotas at most n."""
    n: int
    jobs: tuple[tuple[int, int, int], ...]
    shut: tuple[tuple[int, int], ...] = ()

    def __post_init__(self):
        require(type(self.n) is int and self.n > 0 and self.jobs, "Missing time or job")
        require(all(type(a) is type(b) is type(c) is int and 0 <= a <= b <= self.n
                    and 1 <= c <= self.n for a, b, c in self.jobs), "Invalid job")
        require(all(type(a) is type(b) is int and 0 <= a < b <= self.n
                    for a, b in self.shut), "Invalid blackout")

    @property
    def depth(self):
        return len(self.jobs)

    @property
    def caps(self):
        return tuple(c for _, _, c in self.jobs)

    @property
    def rows(self):
        return tuple(interval(a, b) for a, b, _ in self.jobs)

    @property
    def supply(self):
        x = interval(0, self.n)
        for a, b in self.shut:
            x &= ~interval(a, b)
        return x

    @property
    def ordered(self):
        return all(v[1] <= w[1] for v, w in zip(self.jobs, self.jobs[1:]))

    def market(self):
        def word(mask):
            return binary(mask >> j & 1 for j in range(self.n))

        grants = tuple(word(~interval(a, b)) for a, b in self.shut)
        return Market(grants or ("1"*self.n,), tuple(map(word, self.rows)), self.caps)


def predict_changes(n, x, rows, low, high):
    """Signed changes in optimal shortage, one change at a time."""
    l, u = union(rows, low), union(rows, high)
    demand = tuple((-(low >> i & 1), high >> i & 1) for i in range(len(rows)))
    supply = tuple((u >> j & 1) if x >> j & 1 else -(l >> j & 1) for j in range(n))
    return demand, supply


def verify_changes(n, x, rows, caps, report, *, solver=matching):
    """Repeat the solves in the test harness. Includes 0 and n+1 counterfactuals."""
    loss, low, high = report
    requests, supply = predict_changes(n, x, rows, low, high)
    total = sum(caps)
    require(loss == total-solver(x, rows, caps), "Nonoptimal schedule")
    for i, pair in enumerate(requests):
        for delta, effect in zip((-1, 1), pair, strict=True):
            if not caps[i] and delta < 0:
                continue
            new = caps[:i]+(caps[i]+delta,)+caps[i+1:]
            require(total+delta-solver(x, rows, new) == loss+effect, "Bad quantity prediction")
    for j, effect in enumerate(supply):
        require(total-solver(x ^ (1 << j), rows, caps) == loss+effect, "Bad supply prediction")
    return requests, supply


def greedy_size(x, rows, caps):
    return sum(a.bit_count() for a in award(x, rows, caps))
