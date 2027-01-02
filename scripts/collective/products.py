"""Build one-wire circuits by connecting fixed time intervals.

Matrices are row-major strings. The dimensions determine all uploaded
words, START counts and clocks. The query, rows and demand are ordinary
TX operands and may change at each launch.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .programs import binary, bits
from .rules import Circuit, Offer, Rule


def product(x, matrix):
    """Boolean row-vector product, by selecting rows and taking their union."""
    require(len(bits(x)) == len(matrix), "Row count")
    m = len(matrix[0])
    require(all(len(bits(s)) == m for s in matrix), "Column count")
    y = 0
    for b, row in zip(x, matrix, strict=True):
        if b == "1":
            y |= int(row, 2)
    return format(y, f"0{m}b")


def covers(x, matrix, y):
    """Each requested component must have some participating supplier."""
    require(len(bits(y)) == len(matrix[0]), "Demand width")
    return all(b == "0" or any(a == "1" and matrix[i][j] == "1" for i, a in enumerate(x))
               for j, b in enumerate(y))


@dataclass(frozen=True)
class Chain:
    dims: tuple[int, ...]
    period: int = 4
    cover: bool = False

    def __post_init__(self):
        require(len(self.dims) >= 2 and all(type(n) is int and n > 0 for n in self.dims),
                "Matrix dimensions")
        require(self.period in (4, 5), "Four clocks plus gaps, or five without gaps")
        require(type(self.cover) is bool and self.circuit.width <= 63, "Frame length")

    @property
    def blocks(self):
        start = 0
        blocks = []
        for n in self.dims:
            blocks.append(tuple(range(start, start+n)))
            start += n+(2 if self.period == 4 else 0)
        return blocks

    @property
    def circuit(self):
        blocks = self.blocks
        rules = [Rule((i,), out, live=True) for group, out in zip(blocks, blocks[1:])
                 for i in group]
        last = blocks[-1][-1]
        if self.cover:
            last += 2
            rules.append(Rule(blocks[-1], (last,)))
        return Circuit(last+1, tuple(rules), self.period)

    def offer(self, x, matrices, demand=None):
        require(len(bits(x)) == self.dims[0], "Input dimension")
        require(len(matrices)+1 == len(self.dims), "Product count")
        rows = []
        for n, m, layer in zip(self.dims[:-1], self.dims[1:], matrices, strict=True):
            require(len(layer) == n and all(len(bits(w)) == m for w in layer), "Matrix shape")
            rows.extend(layer)
        request = list(x.ljust(self.circuit.width, "0"))
        require(self.cover == (demand is not None), "Demand presence")
        if self.cover:
            require(len(bits(demand)) == self.dims[-1], "Demand width")
            for j, b in zip(self.blocks[-1], demand, strict=True):
                request[j] = str(int(b == "0"))
        return Offer("".join(request), tuple(rows))

    def answer(self, offer):
        """Independent specification including intermediate states and gap slots."""
        q, blocks = offer.request, self.blocks
        trace = ["0"]*self.circuit.width
        x = q[:self.dims[0]]
        trace[:len(x)] = x
        rows = iter(offer.rows)
        for i, out in enumerate(blocks[1:]):
            layer = tuple(next(rows) for _ in x)
            last = self.cover and i == len(blocks)-2
            if last:
                demand = binary(q[j] == "0" for j in out)
                trace[-1] = str(int(covers(x, layer, demand)))
            x = product(x, layer)
            for j, b in zip(out, x, strict=True):
                trace[j] = str(int(b == "1" or last and q[j] == "1"))
        return "".join(trace)
