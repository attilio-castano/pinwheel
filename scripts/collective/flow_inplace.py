"""Arbitrary n-bit maps at n+4 sites. See collective-inplace.md.

Use in_place(n, values) for the proved fixed-length lowering. Each update
is a four-bit table per site, after one OR. The choice of edits depends
only on the map and never on the initial register. The map must be
available to the offline compiler.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import natural
from .flow_logic import Update
from .flow_register import mask, rows, validate


@dataclass(frozen=True)
class Edit:
    a: int
    b: int
    merge: bool = False

    def __post_init__(self):
        require(natural(self.a) and natural(self.b) and type(self.merge) is bool, "Invalid edit")

    def apply(self, x):
        if x == self.a:
            return self.b
        return self.a if not self.merge and x == self.b else x

    def updates(self, n):
        """Conjugate an edit of the two words 0 and pivot by a change of coordinates."""
        require(natural(n) and n > 0 and max(self.a, self.b).bit_length() <= n, "Edit outside bank")
        delta = self.a ^ self.b
        if not delta:
            return ()
        pivot = delta & -delta
        shifted = bool(self.a & pivot)
        forward, center, back = [], [], []
        for j in range(n):
            site = 1 << j
            invert = bool(self.a & site)
            if delta & site and site != pivot:
                # XOR with pivot, optionally complemented.
                forward.append(9 if invert != shifted else 6)
                back.append(9 if invert else 6)
            else:
                forward.append(5 if invert else 10)
                back.append(5 if invert else 10)
            center.append((11 if self.merge else 9) if site == pivot else 10)
        return (Update(pivot, tuple(forward), allow_short=False),
                Update(mask(n) ^ pivot, tuple(center), allow_short=False),
                Update(pivot, tuple(back), allow_short=False))


def edits(n, values):
    """One pass over the table. Permute output labels lazily.

    label[old] is the current name of that output. original is its inverse.
    Collapses need no update because they only change the processed row.
    """
    require(natural(n) and n, "Invalid register")
    validate(n, values)
    label = list(range(len(values)))
    original = label.copy()
    pending = bytearray([1])*len(values)
    head, tail = [], []
    for a in rows(n):
        pending[a] = 0
        b = label[values[a]]
        if a == b:
            continue
        if pending[b]:
            i, j = original[a], original[b]
            label[i], label[j] = b, a
            original[a], original[b] = j, i
            tail.append(Edit(a, b))
        else:
            head.append(Edit(a, b, merge=True))
    return tuple(head+tail[::-1])


def in_place(n, values):
    return tuple(u for e in edits(n, values) for u in e.updates(n))
