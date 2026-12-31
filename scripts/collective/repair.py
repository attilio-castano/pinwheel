"""Independent and simultaneous costs of closing additional open slots."""
from itertools import product
from math import gcd, lcm, prod

from streaming_wire_cases import require

from .stages import service


def loss(word, k):
    return word.count("0") - service(word, k)


def divisor(word):
    """Trailing blackouts after the final grant are unrestricted."""
    require(set(word) <= {"0", "1"}, "Nonbinary slot")
    return gcd(*(len(run) for run in word.split("0")[:-1]))


def block(size, grants):
    require(0 <= grants <= size, "Impossible block")
    return "1"*(size-grants)+"0"*grants


def grants(size, slots):
    out = ["1"]*size
    for t in slots:
        require(0 <= t < size and out[t] == "1", "Invalid slot")
        out[t] = "0"
    return "".join(out)


def split_pair(k, d, a, b):
    """Orient the larger allowance towards k. Incomparable periods only."""
    require(a >= b >= 0 and k > 0 and d > 0 and k % d and d % k, "Incomparable periods")
    g = gcd(k, d)
    u, r = divmod(a-b, g)
    # e = alpha*g, zero modulo d and g modulo k.
    e = d*pow(d//g, -1, k//g)
    return lcm(k, d), g, u, r, e


def maximum(k, d, a, b):
    require(min(k, d) > 0 and min(a, b) >= 0, "Invalid periods or allowances")
    if k == d:
        return 0 if k == 1 else min(a, b)
    if k % d == 0:
        return a
    if d % k == 0:
        return b
    if a < b:
        return maximum(d, k, b, a)
    period, _, u, r, e = split_pair(k, d, a, b)
    return (period+1)*b + e*u + r


def two_blocks(k, d):
    """Both lose one grant. One union of repair sets may lose every grant."""
    period, *_ = split_pair(k, d, 0, 0)
    return (grants(2*period, (1, *range(period, 2*period))),
            grants(2*period, (k, d, *range(period+1, 2*period))))


def extremal(k, d, a, b):
    """An optimum at minimum grant count for incomparable periods."""
    if a < b:
        return extremal(d, k, b, a)
    period, _, u, r, e = split_pair(k, d, a, b)
    return two_blocks(k, d)[1]*b + block(period, e)*u + ("1"*d+"0"*r if r else "")


def independent(periods, caps):
    """Witness the sharp weighted bound for pairwise coprime periods."""
    size = prod(periods)
    blocks = []
    for d, cap in zip(periods, caps, strict=True):
        common = size//d
        require(d > 1 and cap >= 0 and gcd(d, common) == 1, "Expect coprime periods")
        weight = common*pow(common, -1, d)
        blocks.append(block(size, weight)*cap)
    return "".join(blocks)


def solve(periods, caps):
    """Worst simultaneous price and a realizing word for arbitrary periods.

    At most one price and predecessor per separate loss vector. Residues
    here count preceding vetoes, the negative of z in the derivation.
    """
    require(len(periods) == len(caps) > 0 and min(periods) > 0 and min(caps) >= 0, "Bad grid")
    size = lcm(*periods)
    require(prod(b+1 for b in caps) <= 1_900_000, "Oversize search")
    origin = (0,)*len(caps)
    price = {origin: 0}
    parent, finish = {}, {}
    for loc in product(*(range(b+1) for b in caps)):
        if loc not in price:
            continue
        best = price[loc]
        for v in range(size):
            if all((v+a) % d == 0 for a, d in zip(loc, periods, strict=True)):
                # All ordinary observers hold here. The joint observer
                # can miss until it too reaches this residue, then stops.
                extra = (-best-v) % size
                finish[loc] = (v, extra)
                best += extra
                break
        price[loc] = best
        for v in range(size):
            nxt = tuple(a + ((v+a) % d != 0) for a, d in zip(loc, periods, strict=True))
            if nxt == loc or any(a > b for a, b in zip(nxt, caps, strict=True)):
                continue
            trial = best + ((v+best) % size != 0)
            if trial > price.get(nxt, -1):
                price[nxt] = trial
                parent[nxt] = (loc, v)
    loc = max(price, key=price.get)
    best = price[loc]
    history = []
    while loc != origin:
        if loc in finish:
            history.append(finish[loc])
        loc, v = parent[loc]
        history.append((v, 1))
    chunks = []
    last = 0
    for v, grants_here in reversed(history):
        if grants_here:
            chunks.append("1"*((v-last) % size) + "0"*grants_here)
            last = v
    return best, "".join(chunks)
