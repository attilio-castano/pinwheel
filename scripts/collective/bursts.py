"""Read three properties of a joint bitmap using two terminal edges.

Each sender knows just its own row. Both feedback accumulators use the
unchanged five-state profiles. The debit in each profile counts matches
at the raw test. Decode requires the number of slots and a common clock.
"""
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import feedback
from .counting import width

WORDS = ("000001010", "001101010")
OFF, ON = feedback.PHASES[0], feedback.State(1, 6, 1, 0, 1, 0)
MAX_SLOTS = (MAX_BITS-len(feedback.PREFIX))//len(WORDS[0])


def encode(x):
    k = width((x,))
    require(k <= MAX_SLOTS, "Slots exceed TX budget")
    return feedback.PREFIX+"".join(WORDS[int(b)] for b in x)


def credits(k):
    require(type(k) is int and 1 <= k <= MAX_SLOTS, "Expected a supported length")
    return 3+6*k, 3+3*k


def statistics(joint):
    """The independent reference counts maximal runs of ones."""
    return joint.count("1"), sum(bool(x) for x in joint.split("0")), int(joint[-1])


def delays(n, runs, last):
    """Post-edge BUSY falls measured from the first raw test after the data."""
    return 5+6*(n+runs)-5*last, 21+12*runs-5*last+(n > runs)


def decode(k, dc, de):
    credits(k)
    require(type(dc) is type(de) is int and min(dc, de) >= 0, "Expected two integer delays")
    total, residue = divmod(dc, 6)
    last = int(residue == 0)
    runs = (de+5*last-21)//12
    n = total-runs
    require(0 <= n <= k and int(n > 0) <= runs <= min(n, k-n+last)
            and last <= n and (dc, de) == delays(n, runs, last), "Impossible pair of stops")
    return n, runs, last


def adjacent(c, e):
    """Count adjacent common pairs without a reference timestamp.

    Precondition: the two stamps share an epoch and each has at
    most one tick of reading error. No length or schedule needed.
    """
    require(type(c) is type(e) is int, "Expected integer timestamps")
    return max(0, c+19-e)//6


def observed(k, origin, c, e):
    """Exact consistency check with ±1 tick on all three stamps.

    An accepted answer has at least one explanation at this precision.
    The bound applies to reported timestamps only, not to wire faults.
    """
    require(type(origin) is int, "Expected integer reference")
    a = adjacent(c, e)
    u = e-origin-21-(a > 0)
    runs = max(0, u+7)//12
    answer = a+runs, runs, int(u < 12*runs-2)
    x, y = delays(*answer)
    errors = (0, c-origin-x, e-origin-y)
    require(max(errors)-min(errors) <= 2 and decode(k, x, y) == answer,
            "Inconsistent timestamps")
    return answer


def latest(k):
    """Exact maximum, attained by the first k bits of 101010…"""
    credits(k)
    return 6*k+21+k%2


def witnesses(k):
    """One joint word per feasible answer, using as few slots as possible."""
    credits(k)
    yield "0"*k
    for n in range(1, k+1):
        for runs in range(1, min(n, k+1-n)+1):
            block = "10"*(runs-1)+"1"*(n+1-runs)
            yield block.rjust(k, "0")
            if len(block) < k:
                yield block.ljust(k, "0")


def independent(length):
    """Exhaust the two-state search within one symbol length, at most nine.

    Bucket words by the ordered pair of starts both sent to the
    first member. The opposite bucket supplies the other word.
    """
    from itertools import product
    from .ring import Ring

    require(type(length) is int and 1 <= length <= 9, "Outside the bounded search")
    states, transitions = feedback.graph()
    matrix = tuple(tuple(Ring(1).counted(str(t), s)[2] for s in states) for t in range(2))
    buckets = [[[] for _ in states] for _ in states]
    for bits in product(range(2), repeat=length):
        destinations = list(range(len(states)))
        left = [0]*len(states)
        right = [0]*len(states)
        word = 0
        for bit in bits:
            word = word*2+bit
            for i, q in enumerate(destinations):
                a, b = matrix[bit][q]
                left[i] += a
                right[i] += b
                destinations[i] = transitions[bit][q]
        for j, i in enumerate(destinations):
            if i != j and destinations[i] == i:
                buckets[i][j].append((word, left[i], right[i], left[j], right[j]))

    for i, row in enumerate(buckets):
        for j, bucket in enumerate(row):
            for lo, a, b, c, d in bucket:
                for hi, e, f, g, h in buckets[j][i]:
                    if lo & hi != lo:
                        continue
                    # (a,b),(c,d),(e,f),(g,h) correspond to 00,10,11,01.
                    # Keep only nonsingular maps from (ones,runs) to hits.
                    det = (e-a)*(d+h-b-f)-(f-b)*(c+g-a-e)
                    if det:
                        yield i, j, f"{lo:0{length}b}", f"{hi:0{length}b}", det
