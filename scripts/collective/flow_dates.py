"""Build a network whose only operation is the first missing date.

    a, b = Date("oven", 3), Date("press", 3)
    step = first_free(a, b)
    answer = first_free(step, b, 0)
    plan = arrange(answer)
    assert plan.evaluate({"oven": 1, "press": 0})[-1] == 1

A number denotes a fixed date. Reuse a term to share it. Expressions do
not contain the runtime values. See FlowDateTerm through FlowDateWait.
"""
from collections import defaultdict
from dataclasses import dataclass, field

from streaming_wire_cases import require

from .checks import natural


@dataclass(frozen=True)
class Date:
    name: str
    latest: int

    def __post_init__(self):
        require(type(self.name) is str and self.name and natural(self.latest),
                "Expected a named input and its latest possible date")


def upper(term):
    if isinstance(term, (Date, Gap)):
        return term.latest
    require(natural(term), "A date must be a nonnegative integer, named input or gate")
    return term


def mex(labels):
    """Reference evaluator. Repeated occurrences count once."""
    present = set(labels)
    i = 0
    while i in present:
        i += 1
    return i


@dataclass(frozen=True, eq=False)
class Gap:
    sources: tuple
    latest: int = field(init=False)

    def __post_init__(self):
        require(type(self.sources) is tuple, "Use a tuple of earlier replies")
        # To cover 0 through k-1 with k distinct pulses, the i-th smallest
        # usable upper bound must be >= i. Ignore correlations for this bound.
        limits = [upper(t) for t in self.sources]
        require(len(set(self.sources)) == len(limits), "Duplicate tap")
        bound = 0
        for cap in sorted(limits):
            if cap >= bound:
                bound += 1
        object.__setattr__(self, "latest", bound)


def first_free(*terms):
    """Return the first date absent from the inputs. Repetition has no effect."""
    for t in terms:
        upper(t)
    return Gap(tuple(dict.fromkeys(terms)))


@dataclass(frozen=True)
class Unit:
    """One physical producer. Each input names a producer and a pad."""
    term: Date | int | Gap
    level: int
    inputs: tuple[tuple[int, int], ...]
    offsets: tuple[int, ...]  # one per output, in stages after the first pulse

    @property
    def outputs(self):
        return len(self.offsets)


@dataclass(frozen=True)
class Layout:
    units: tuple[Unit, ...]

    @property
    def depth(self):
        return self.units[-1].level

    @property
    def ports(self):
        return {u.term.name: u.term.latest for u in self.units if isinstance(u.term, Date)}

    @property
    def nets(self):
        # Copies listening to the same combination use the same physical net.
        return 1 + len({u.inputs for u in self.units if u.inputs})

    def evaluate(self, values):
        caps = self.ports
        require(values.keys() == caps.keys() and
                all(natural(v) and v <= caps[k] for k, v in values.items()),
                "Missing, extra or out-of-range date")
        read = []
        for u in self.units:
            match u.term:
                case Date(name, _):
                    value = values[name]
                case Gap():
                    value = mex(read[j] for j, _ in u.inputs)
                case int():
                    value = u.term
            require(value <= upper(u.term), "Inconsistent date bound")
            read.append(value)
        return tuple(read)

    def check(self):
        """Check assignments independently of the reverse traversal."""
        require(self.units and self.units[-1].outputs == 1, "Expected one output")
        taps = {}
        caps = self.ports
        for i, u in enumerate(self.units):
            require(1 <= u.outputs <= 3 and 0 <= u.level <= self.depth, "Bad physical width")
            require(u.offsets[0] == 0 and all(natural(t) for t in u.offsets)
                    and tuple(sorted(u.offsets)) == u.offsets, "Invalid send times")
            if isinstance(u.term, Date):
                require(u.term.latest == caps[u.term.name], "Conflicting date bounds")
            if isinstance(u.term, Gap):
                require(len(u.inputs) == len(u.term.sources), "Missing gate source")
                for edge, term in zip(u.inputs, u.term.sources, strict=True):
                    j, pad = edge
                    require(0 <= j < i and self.units[j].term == term and
                            0 <= pad < self.units[j].outputs and
                            self.units[j].level+self.units[j].offsets[pad]+1 == u.level,
                            "Unaligned or unavailable source")
                    require(taps.setdefault(edge, u.inputs) == u.inputs, "Shorted outputs")
            else:
                require(not u.inputs, "Leaf has incoming edges")
        require(len(taps)+1 == sum(u.outputs for u in self.units), "Undelivered pulse")


def _order(root):
    """Each child is visited once, after all its parents. Avoid a recursion limit."""
    found = set()
    post = []
    stack = [(root, False)]
    while stack:
        term, finish = stack.pop()
        if finish:
            post.append(term)
        elif term not in found:
            found.add(term)
            stack.append((term, True))
            if isinstance(term, Gap):
                stack.extend((child, False) for child in term.sources)
    return reversed(post)


def arrange(result, *, admit=None):
    """Work back from the receiver. By default share only simultaneous pulses.

    admit(offsets) may allow repeated sends at the listed layer offsets.
    Place three loads per producer when possible, using the earliest
    requested origin. The schedule includes every resulting copy.
    """
    upper(result)
    # A group consists of all copies of one term whose first output
    # must appear at the same distance from the receiver. The copies
    # can share all of their inputs, via a single physical net.
    demand = defaultdict(dict)
    demand[result][None] = 0
    links, units = {}, []
    for term in _order(result):
        ordered = sorted(demand[term].items(), key=lambda item: -item[1])
        j = 0
        while j < len(ordered):
            first = ordered[j][1]
            for width in range(min(3, len(ordered)-j), 0, -1):
                batch = ordered[j:j+width]
                offsets = tuple(first-d for parent, d in batch)
                if offsets[-1] == 0 or admit and admit(offsets):
                    break
            for pad, (parent, _) in enumerate(batch):
                links[parent, term] = len(units), pad
            units.append((first, term, offsets))
            if isinstance(term, Gap):
                for child in term.sources:
                    demand[child][first, term] = first+1
            j += width

    def incoming(distance, term):
        if not isinstance(term, Gap):
            return ()
        return tuple((len(units)-1-i, pad) for child in term.sources
                     for i, pad in (links[(distance, term), child],))

    depth = max(k for k, _, _ in units)
    layout = Layout(tuple(Unit(t, depth-d, incoming(d, t), offsets)
                          for d, t, offsets in reversed(units)))
    layout.check()
    return layout
