"""Two tests for a passive receiver versus a team counter.

For counting, check the single-plan packing lemma against literal truth
tables. For existence use exact rational weights on live-role counts.
No execution of Pinwheel is needed for either lower bound.
"""
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, prod

from streaming_wire_cases import require


def signed(roles):
    """Every signed conjunction on two people per role plus contradiction."""
    yield 1, 1
    for signs in product((0, 1, -1), repeat=2*roles):
        yield tuple(sum(1 << i for i, x in enumerate(signs) if x == k) for k in (1, -1))


def local_words(q, h):
    """Enumerate assignments inside each restriction. All-on comes last."""
    require(1 <= h <= q <= 3, "Bounded local check")
    for chosen in product((0, 1), repeat=q):
        keys = [1 << (2*j+v) for j, v in enumerate(chosen)]
        for live in combinations(range(q), h):
            fixed = sum(key for j, key in enumerate(keys) if j not in live)
            yield tuple(fixed + sum(keys[j] for i, j in enumerate(live) if mask >> i & 1)
                        for mask in range(1 << h))


def columns(q, h):
    """Bit i of each column represents one local restriction."""
    words = list(local_words(q, h))
    require(len(words) == (1 << q)*comb(q, h), "Local enumeration")
    assignments = tuple(zip(*words, strict=True))
    for on, off in signed(q):
        yield tuple(sum(1 << i for i, w in enumerate(row)
                        if w & on == on and not w & off) for row in assignments)


def local(q, h):
    """Test C and not B directly, including all exceptional polarities."""
    cases = tuple(columns(q, h))
    split = forced = 0
    for c in cases:
        alive = 0
        for mask in c:
            alive |= mask
        for b in cases:
            if h == 1:
                # C separates or C is constant true and B separates.
                hit = (c[0] ^ c[1]) | (c[0] & c[1] & (b[0] ^ b[1]))
                split = max(split, hit.bit_count())
            # A local failure may be forced by C alone or by C and not B.
            mixed = 0
            for left, right in zip(c, b, strict=True):
                mixed |= left & ~right
            lose = (alive & ~c[-1]) | (mixed & ~(c[-1] & ~b[-1]))
            forced = max(forced, lose.bit_count())
    require(h != 1 or split == 1 << q, "Cut bound")
    require(forced == (1 << q)*comb(q-1, h-1), "Failure bound")
    return dict(q=q, h=h, pairs=len(cases)**2, cuts=split if h == 1 else None,
                failures=forced, restrictions=(1 << q)*comb(q, h))

def mass(row_sizes, roles, *, mixed):
    """Exchangeably permute the live-row sizes among the plans.

    Each positive success must pack a live row in M prescribed positive
    literals and at most one more position for the second input. Maximize
    over M, allowing more positions than there actually are in one row.
    Each term is nonincreasing past twice the largest live-row size.
    """
    p = len(row_sizes)
    require(p >= 3 and all(3 <= h <= roles for h in row_sizes), "Need three live rows and roles")
    extra = int(mixed)
    high, m = max(
        (sum(Fraction(comb(n, h), comb(roles, h)) for h in row_sizes) /
         (p*(1 << (n-extra))), n)
        for n in range(extra, 2*max(row_sizes)+1))
    low = prod(Fraction(h, roles) for h in row_sizes)
    return high, low, m-extra


def price(p, q, h, mixed=True):
    """Interpolate two adjacent profiles where the two constraints cross.

    Only use a common maximizing M for interpolation. Do not declare a
    profile optimal among all possible restriction distributions.
    """
    profiles = [mass([h]*(p-k)+[h+1]*k, q, mixed=mixed) for k in range(p+1)]
    answer = []
    for k, (a, b, m) in enumerate(profiles):
        answer.append((1/max(a, b), k, Fraction(0), m))
        if k:
            c, d, s = profiles[k-1]
            if c >= d and b > a and m == s:
                x = (c-d)/(c-d+b-a)
                cost = (1-x)*c+x*a
                require(cost == (1-x)*d+x*b, "Profile intersection")
                answer.append((1/cost, k-1, x, m))
    return max(answer)


def size(p, q, k):
    """Tests in a direct list applied adaptively to k groups of plans."""
    require(1 <= k <= p and q >= 1, "Bad grouping")
    a, b = divmod(p, k)
    widths = [a+1]*b+[a]*(k-b)
    return sum((q+1)**w-1 for w in widths)

def necessary(p, q, k, *, mixed=False):
    """Fewest tests that supply enough distinct histories, a lower bound."""
    require(p >= 3 and q >= 1 and k >= 1, "Bad tree size")
    if mixed and k == 1:
        return q**p
    needed = q**p if mixed else (q+1)**p

    def room(n):
        if not mixed:
            return sum(comb(n, j) for j in range(k+1))
        # On a path with 2*j < p at least one input must be positive.
        # Pack the first disjunction for free. Each additional inverted
        # wire can be sensitive at a matched point to only one free bit.
        return sum(comb(n, j)*min(q**p, (p+1)**(2*j-(2 if 2*j < p else 1)))
                   for j in range(1, k+1))

    left, right = 0, size(p, q, min(k, p))
    require(room(right) >= needed, "Grouping disproves lower bound")
    while left+1 < right:
        mid = (left+right)//2
        if room(mid) >= needed:
            right = mid
        else:
            left = mid
    return right


def main():
    for q in range(1, 4):
        for h in range(1, q+1):
            print(local(q, h), flush=True)
    p, q = 10, 24
    for mixed in (False, True):
        for h in (6, 7):
            high, low, m = mass([h]*p, q, mixed=mixed)
            print(dict(mixed=mixed, h=h, m=m, high=high, low=low, bound=ceil(1/max(high, low))))
        bound, k, x, m = price(p, q, 6, mixed)
        print(dict(mixed=mixed, m=m, k=k, x=x, reciprocal=bound, bound=ceil(bound)))
    for k in range(1, p+1):
        print(k, necessary(p, q, k, mixed=True), necessary(p, q, k), size(p, q, k))


if __name__ == "__main__":
    main()
