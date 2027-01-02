"""Compile a binary tree of collective questions. See collective-questions.md.

A node names a set of eligible owners. Each owner provides a private
yes/no answer per node ahead of time. Children are 2*j+1 and 2*j+2.
A yes from any eligible owner takes the right branch. Input positions
are little-endian. Leaf numbers read paths from the root, MSB first.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from .flow import A, Program, Slot, Vote, natural
from .flow_register import mask


def selected(word):
    while word:
        bit = word & -word
        yield bit.bit_length()-1
        word -= bit


def node(leaf, d, k):
    return (1 << k)-1 + (leaf >> (d-k))


@dataclass(frozen=True)
class Tree:
    owners: int
    sources: tuple[int, ...]

    def __post_init__(self):
        require(natural(self.owners) and self.owners and type(self.sources) is tuple and
                self.leaves.bit_count() == 1 and
                all(natural(w) and w.bit_length() <= self.owners for w in self.sources),
                "Invalid question tree")

    @property
    def leaves(self):
        return len(self.sources)+1

    @property
    def depth(self):
        return self.leaves.bit_length()-1

    def check_inputs(self, answers):
        require(len(answers) == self.owners and
                all(natural(a) and a.bit_length() <= len(self.sources) for a in answers),
                "One local answer vector per owner")

    def path(self, answers):
        self.check_inputs(answers)
        j = 0
        for _ in range(self.depth):
            take = any(answers[i] >> j & 1 for i in selected(self.sources[j]))
            j = 2*j+1+take
        return j-len(self.sources)

    def book(self):
        """Minimum number of copies for Enough. Reserve descendant requests first."""
        copies = []

        def visit(j):
            if j >= len(self.sources):
                return 0, [j-len(self.sources)]
            left, spare = visit(2*j+1)
            right, more = visit(2*j+2)
            spare.extend(more)
            below = left | right
            # Every copy below this node can answer for its owner here as well.
            for i in selected(self.sources[j] & ~below):
                leaf = spare.pop() if spare else self.first_leaf(j)
                copies.append((leaf, i))
            return below | self.sources[j], spare

        _, spare = visit(0)
        copies.extend((leaf, 0) for leaf in spare)
        return Book(self, tuple(sorted(copies)))

    def first_leaf(self, j):
        while j < len(self.sources):
            j = 2*j+1
        return j-len(self.sources)

    def full(self):
        """Dense upper bound. One copy per owner per sibling pair, covering both."""
        if not self.depth:
            return Book(self, ((0, 0),))
        return Book(self, tuple((2*k+(i == 1), i % self.owners)
                                for k in range(self.leaves//2) for i in range(max(self.owners, 2))))


@dataclass(frozen=True)
class Book:
    tree: Tree
    copies: tuple[tuple[int, int], ...]  # (predicted leaf, owner) per site

    def __post_init__(self):
        require(isinstance(self.tree, Tree) and type(self.copies) is tuple, "Invalid book")
        covered = [0]*len(self.tree.sources)
        leaves = set()
        for leaf, i in self.copies:
            require(natural(leaf) and leaf < self.tree.leaves and natural(i) and i < self.tree.owners,
                    "Invalid copy")
            leaves.add(leaf)
            for k in range(self.tree.depth):
                covered[node(leaf, self.tree.depth, k)] |= 1 << i
        require(len(leaves) == self.tree.leaves and all(not (a & ~c) for a, c in
                zip(self.tree.sources, covered, strict=True)), "Incomplete path coverage")

    @property
    def sites(self):
        return len(self.copies)

    def members(self, leaf):
        return sum(1 << j for j, (a, _) in enumerate(self.copies) if a == leaf)

    def search(self, answers):
        """Stop with exactly the copies carrying the winning label still ready."""
        self.tree.check_inputs(answers)
        d = self.tree.depth
        ops = []
        for k in range(d):
            yes = left = 0
            for j, (leaf, i) in enumerate(self.copies):
                p = node(leaf, d, k)
                if self.tree.sources[p] >> i & 1 and answers[i] >> p & 1:
                    yes |= 1 << j
                if not (leaf >> (d-1-k) & 1):
                    left |= 1 << j
            ops.append(Slot(a=Vote(yes, left)))
            ops.append(Slot(a=Vote(left, mask(self.sites) ^ left)))
        return Program(self.sites, tuple(ops))

    def resolve(self, answers, labels):
        """Public leaf labels. An endpoint may supply its own bit if it owns that leaf."""
        require(natural(labels) and labels.bit_length() <= self.tree.leaves, "Invalid labels")
        speakers = sum(1 << j for j, (leaf, _) in enumerate(self.copies) if labels >> leaf & 1)
        return self.search(answers)+Program(self.sites, (Slot(a=Vote(speakers), sample=A),))


def directory(k):
    """One endpoint in each leaf votes at its own ancestors only."""
    require(natural(k), "Invalid directory depth")
    sources = [0]*mask(k)
    copies = tuple((i, i) for i in range(1 << k))
    for leaf, i in copies:
        for j in range(k):
            sources[node(leaf, k, j)] |= 1 << i
    return Book(Tree(1 << k, tuple(sources)), copies)
