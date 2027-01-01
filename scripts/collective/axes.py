"""Pool zero cases across two blocks of bits. Each label publishes locally.

The least significant data position is the common flag. Higher bits code
each positive block value in order. The compound key retains numeric order,
so the second address can itself be the result of a competition.
"""

from streaming_wire_cases import require

from .rectangles import Box, Group, Program, labels, split, where
from .standings import natural


def axes(b, d=None, *, corrected=True):
    n = labels(b)
    if d is None:
        d, _ = split(b, 2)
    require(natural(d) and 0 < d < b and type(corrected) is bool, "Expected two positive blocks")
    e = b-d
    mask = (1 << n)-1
    flag = where(n, lambda x: (x & ((1 << d)-1)) == 0 or x >> d == 0)
    columns = [flag]
    early = []
    late = []
    for shift, width in ((0, d), (d, e)):
        for v in range(1, 1 << width):
            row = where(n, lambda x: ((x >> shift) & ((1 << width)-1)) == v)
            odd = where(n, lambda y: ((y >> shift) & v).bit_count() % 2)
            columns.append(row)
            early.append(Box(row, odd))
            late.append(Box(row | flag, (mask ^ odd) | flag))
    if corrected and b == 2:
        late = [Box(flag, mask), Box(mask, flag)]
    return Program(b, tuple(columns), (Group(tuple(early), tuple(late), True),))
