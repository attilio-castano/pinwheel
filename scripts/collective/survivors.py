"""Store a parity witness policy as one bounded integer per unordered pair.

The digits in combinations(range(n), 2) order count triples choosing each
pair to cancel. Only the identity of the survivors is encoded. See
Cancel.encoding, Cancel.recognition and Cancel.normalForm for the contracts.
"""

from collections import deque
from itertools import combinations, groupby
from math import comb

from streaming_wire_cases import require

from .cancellation import compress, group, members, priorities
from .duplex import duel


def normalize(n, word):
    """Preserve every first conflict and detector receipt, possibly changing pulses."""
    word = tuple(word)
    scores(n, word)  # Assumes parity on all inputs.
    return tuple(duel(op.a & op.e, op.b & op.d) for op in word)


def _graph(n):
    full = group(n)
    return [full ^ (1 << i) for i in range(n)]


def _remove(adj, i, j):
    adj[i] ^= 1 << j
    adj[j] ^= 1 << i


def scores(n, word):
    """Compute the counters directly from the slots without making a triple table."""
    times = priorities(n, word)
    adj = _graph(n)
    counts = {}
    # Simultaneous conflicts see the same unmodified graph.
    for _, layer in groupby(sorted(times, key=times.get), key=times.get):
        batch = list(layer)
        for i, j in batch:
            counts[i, j] = (adj[i] & adj[j]).bit_count()
        for i, j in batch:
            _remove(adj, i, j)
    # Every triangle pays once per minimum edge. A tie strictly increases the sum.
    require(sum(counts.values()) == comb(n, 3), "Tied first contact")
    return tuple(counts[edge] for edge in combinations(range(n), 2))


def pack(n, digits):
    """First pair is least significant, as in Cancel.numeral."""
    group(n)
    digits = tuple(digits)
    require(len(digits) == comb(n, 2), "Wrong number of scores")
    value = 0
    for x in reversed(digits):
        require(type(x) is int and 0 <= x < n-1, "Score outside range")
        value = (n-1)*value+x
    return value


def unpack(n, value):
    group(n)
    require(type(value) is int and value >= 0, "Need a nonnegative integer")
    digits = []
    for _ in range(comb(n, 2)):
        value, x = divmod(value, n-1)
        digits.append(x)
    require(value == 0, "Too many score digits")
    return tuple(digits)


def encode(n, word):
    return pack(n, scores(n, word))


def order(n, digits):
    """Recognize the vector while emitting an order of single-pair tests.

    At an edge ij, deficit is the current number of common neighbors less
    its requested score. Only zeroes can go next. Removing ij costs one
    update per triangle destroyed, even if many zeroes become ready together.
    """
    adj = _graph(n)
    digits = tuple(digits)
    require(len(digits) == comb(n, 2) and
            all(type(x) is int and 0 <= x < n-1 for x in digits), "Malformed scores")
    require(sum(digits) == comb(n, 3), "One minimum per triple required")
    deficit = [[0]*n for _ in range(n)]
    pending = deque()
    for (i, j), x in zip(combinations(range(n), 2), digits, strict=True):
        deficit[i][j] = n-2-x
        if not deficit[i][j]:
            pending.append((i, j))
    result = []
    while pending:
        i, j = pending.popleft()
        result.append((i, j))
        for k in members(adj[i] & adj[j]):
            for s in (i, j):
                a, b = (s, k) if s < k else (k, s)
                deficit[a][b] -= 1
                if deficit[a][b] < 0:
                    raise RuntimeError(f"Overlapping first claims at {i},{j},{k}")
                if not deficit[a][b]:
                    pending.append((a, b))
        _remove(adj, i, j)
    if len(result) != len(digits):
        i = next(k for k, mask in enumerate(adj) if mask)
        j = next(members(adj[i]))
        raise RuntimeError(f"Stalled after {len(result)} pairs, {i},{j} still needs {deficit[i][j]}")
    return tuple(result)


def decode(n, value):
    """Recover an equivalent word within the worst-case bound."""
    digits = unpack(n, value)
    word = compress(n, order(n, digits))
    require(scores(n, word) == digits, "Score check after compression")
    return word


def serial(rankings):
    """In roster order, each remaining member takes its favorite available partner.

    Supply one priority list for each member, including the last empty list.
    """
    n = len(rankings)
    group(n)
    sequence = []
    for i, row in enumerate(rankings):
        row = tuple(row)
        require(all(type(x) is int for x in row) and sorted(row) == list(range(i+1, n)),
                f"Row {i} must rank all later members")
        sequence.extend((i, j) for j in row)
    # Preserve the actual pairing order and its dates, including unsuccessful tests.
    return tuple(duel(1 << i, 1 << j) for i, j in sequence)
