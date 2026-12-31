"""Short calendars at maximum joint loss. See collective-packing.md."""
from itertools import product
from math import gcd, prod

from streaming_wire_cases import require

from . import repair


def weights(periods):
    size = prod(periods)
    require(len(periods) >= 2 and min(periods) > 1, "Need at least two nonunit periods")
    out = []
    for d in periods:
        other = size//d
        require(gcd(other, d) == 1, "Need pairwise coprime periods")
        out.append(other*pow(other, -1, d))
    return tuple(out)


def bins(periods, caps):
    """Return lists of period labels. The cap per bin is strictly below L.

    For each submultiset minimize (bin count, load in last bin).
    A lighter last bin leaves more options at equal count. Even a
    full bin with one fewer bin used can open a lighter new one on
    the next placement. Every optimal packing can be listed in bin
    order, and taking a new bin only on overflow cannot hurt.
    """
    cost = weights(periods)
    require(len(periods) == len(caps) and min(caps) >= 0, "Bad allowances")
    require(prod(c+1 for c in caps) <= 1_900_000, "Oversize packing grid")
    size = prod(periods)
    empty = (0,)*len(caps)
    table = {empty: (0, 0, None)}
    for key in product(*(range(c+1) for c in caps)):
        if key == empty:
            continue
        trials = []
        for i, c in enumerate(key):
            if c:
                prev = key[:i]+(c-1,)+key[i+1:]
                count, load, _ = table[prev]
                start = count == 0 or load+cost[i] >= size
                trials.append((count+start, cost[i]+(0 if start else load), i))
        table[key] = min(trials)
    key = tuple(caps)
    result = [[] for _ in range(table[key][0])]
    while key != empty:
        count, _, i = table[key]
        result[count-1].append(periods[i])
        key = key[:i]+(key[i]-1,)+key[i+1:]
    return result


def emit(periods, caps):
    cost = dict(zip(periods, weights(periods), strict=True))
    return "".join(repair.block(prod(periods), sum(cost[d] for d in labels))
                   for labels in bins(periods, caps))


def pair(k, d, a, b):
    """Batch the unbalanced part when the periods share a factor."""
    if gcd(k, d) == 1:
        return emit((k, d), (a, b))
    if a < b:
        return pair(d, k, b, a)
    size, _, u, r, e = repair.split_pair(k, d, a, b)
    batch = (size-1)//e
    full, last = divmod(u, batch)
    return (repair.two_blocks(k, d)[1]*b + repair.block(size, batch*e)*full
            + (repair.block(size, last*e) if last else "")
            + ("1"*d+"0"*r if r else ""))
