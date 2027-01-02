"""Can a two-line decision tree compute parity on two plans?

DIMACS only, no solver library needed. Literal choices are independent
at every node, even allowing contradictions and tests of constant lines.
The leaf table encodes whatever decoding the observer wants.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from pathlib import Path

from streaming_wire_cases import require


CAP = 2_000_000


def rosters(width, holes):
    """At most one volunteer per role and at most holes vacancies in each plan."""
    rows = [sum(b << (2*j) for j, b in enumerate(row))
            for row in product((0, 1, 2), repeat=width) if row.count(0) <= holes]
    return [a | (b << (2*width)) for a, b in product(rows, repeat=2)]


def ambiguous(words, width):
    """Miss of a filled-role pair, one opening role in each plan."""
    return [w for w in words if not (w & 3 and (w >> (2*width)) & 3)]


def complete(word, width):
    return tuple(all(word & (3 << (2*(j+i*width))) for j in range(width)) for i in range(2))


@dataclass(frozen=True)
class Line:
    ones: int
    zeros: int
    invert: bool

    def holds(self, word):
        return self.invert != (word & self.ones == self.ones and not word & self.zeros)


@dataclass(frozen=True)
class Tree:
    questions: tuple[tuple[Line, Line], ...]
    leaves: tuple[bool, ...]

    def evaluate(self, word):
        i = 1
        while i < len(self.leaves):
            i = 2*i+int(all(line.holds(word) for line in self.questions[i-1]))
        return self.leaves[i-len(self.leaves)]

    def failures(self, width, cases):
        wrong = []
        for w in cases:
            a, b = complete(w, width)
            if self.evaluate(w) != (a != b):
                wrong.append(w)
        return wrong


class Formula:
    """Assign one Boolean variable per signed literal choice on each line."""

    def __init__(self, width, depth, cases):
        require(0 < depth <= 6 and 2 <= width <= 5, "Tree size")
        count = (1 << depth)-1
        bits = 4*width
        per_node = 2*(bits+1+4)+3
        cost = count*per_node + (1 << depth)
        require(0 < cost*len(cases) <= CAP, "Instance size")
        self.n = 0
        self.clauses = []
        self.bits = bits
        self.questions = tuple((self.line(), self.line()) for _ in range(count))
        self.leaves = tuple(self.variable() for _ in range(1 << depth))
        for word in cases:
            require(0 <= word < (1 << bits), "Unexpected bit outside roster")
            decisions = []
            for pair in self.questions:
                a, b = (self.active(x, word) for x in pair)
                hit = self.variable()
                self.clauses.extend(((-hit, a), (-hit, b), (hit, -a, -b)))
                decisions.append(hit)
            x, y = complete(word, width)
            for i, leaf in enumerate(self.leaves):
                # Forbid paths that reach a leaf with the wrong value.
                clause = [leaf if x != y else -leaf]
                node = 1
                for j in reversed(range(depth)):
                    bit = (i >> j) & 1
                    clause.append((-1 if bit else 1)*decisions[node-1])
                    node = 2*node+bit
                self.clauses.append(tuple(clause))
        require(len(self.clauses) == cost*len(cases) and self.n <= CAP, "Unexpected size")

    def variable(self):
        self.n += 1
        return self.n

    def line(self):
        # Pair i is (require one, require zero). Invert the resolved conjunction?
        return tuple((self.variable(), self.variable()) for _ in range(self.bits)), self.variable()

    def active(self, line, word):
        choices, inv = line
        violations = tuple(v[(word >> i) & 1] for i, v in enumerate(choices))
        bad = self.variable()
        self.clauses.append((-bad, *violations))
        self.clauses.extend((bad, -v) for v in violations)
        out = self.variable()
        # True if a high line has no violation, or a low line has some violation.
        self.clauses.extend(((-bad, -inv, out), (bad, inv, out),
                             (-bad, inv, -out), (bad, -inv, -out)))
        return out

    def decode(self, model):
        def restore(line):
            choices, inv = line
            masks = [sum(1 << i for i, v in enumerate(choices) if v[k] in model)
                     for k in range(2)]
            return Line(*masks, inv in model)
        return Tree(tuple(tuple(map(restore, pair)) for pair in self.questions),
                    tuple(v in model for v in self.leaves))

    def write(self, path):
        digest = sha256()
        with path.open("xb") as output:
            header = f"p cnf {self.n} {len(self.clauses)}\n".encode()
            digest.update(header)
            output.write(header)
            for clause in self.clauses:
                row = (" ".join(map(str, clause))+" 0\n").encode()
                digest.update(row)
                output.write(row)
        return digest.hexdigest()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--width", type=int, choices=(2, 3), default=3)
    parser.add_argument("--holes", type=int, choices=range(1, 4), default=3)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--miss", action="store_true",
                        help="Only the residual tree after the proved opening pair misses")
    parser.add_argument("--z3-model", type=Path)
    args = parser.parse_args()
    full = range(1 << (4*args.width))
    words = full if args.all else rosters(args.width, args.holes)
    if args.miss:
        words = ambiguous(words, args.width)
        full = ambiguous(full, args.width)
    cnf = Formula(args.width, args.width-int(args.miss), words)
    print(len(words), cnf.n, len(cnf.clauses))
    if args.z3_model is None:
        print(cnf.write(args.path))
        return
    rows = args.z3_model.read_text().splitlines()
    require("s SATISFIABLE" in rows, "Expected a SAT model")
    model = {int(x) for row in rows if row.startswith("v ") for x in row.split()[1:] if x != "0"}
    require(all(any(lit in model for lit in clause) for clause in cnf.clauses)
            and all(-v not in model for v in model), "Invalid model")
    tree = cnf.decode(model)
    require(not tree.failures(args.width, words), "Model does not compute parity")
    wrong = tree.failures(args.width, full)
    print(tree, "failures on full domain", len(wrong), wrong[:10])


if __name__ == "__main__":
    main()
