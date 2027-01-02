"""Compile a positive formula or ordered rule list to one timed arrival.

Words are masks of true inputs. Only the programs and connections are
compiled here. A sender may later activate its own interval, exactly once
per occurrence, with no access to the other inputs. See TimedFormula and
TimedMenu for the two structural recurrences.
"""
from dataclasses import dataclass
from functools import reduce

from streaming_wire_cases import require


def _tree(op, args):
    require(args, "Empty gate")
    return reduce(lambda a, b: (op, a, b), args)


def both(*args):
    return _tree("&", args)


def either(*args):
    return _tree("|", args)


def leaf(x):
    if type(x) is int:
        require(x >= 0, "Negative label")
        return True
    require(type(x) is tuple and len(x) == 3 and x[0] in ("&", "|"), "Invalid formula")
    return False


def truth(x, word):
    if leaf(x):
        return bool(word & (1 << x))
    op, a, b = x
    if op == "&":
        return truth(a, word) and truth(b, word)
    return truth(a, word) or truth(b, word)


def dual(x):
    if leaf(x):
        return x
    op, a, b = x
    return ("|" if op == "&" else "&", dual(a), dual(b))


def labels(x):
    if leaf(x):
        return (x,)
    return labels(x[1])+labels(x[2])


def winner(rules, word):
    """Highest priority first. Scores run from len(rules) down to 1."""
    return next((len(rules)-i for i, x in enumerate(rules) if truth(x, word)), 0)


@dataclass(frozen=True)
class Price:
    width: int       # internal dates, hence K = width+1 for a single rule
    guards: int
    clauses: int     # positive CNF if all slots share one passive net
    literals: int    # occurrences in that CNF, without interval compression


def price(x):
    if leaf(x):
        return Price(0, 1, 1, 1)
    op, left, right = x
    a, b = price(left), price(right)
    if op == "&":
        return Price(a.width+b.width+1, a.guards+b.guards-1,
                     a.clauses+b.clauses, a.literals+b.literals)
    return Price(a.width+b.width, a.guards+b.guards-int(not a.width or not b.width),
                 a.clauses*b.clauses, a.literals*b.clauses+a.clauses*b.literals)


@dataclass(frozen=True)
class Veto:
    owner: int
    lo: int
    hi: int


@dataclass(frozen=True)
class Plan:
    groups: tuple[tuple[Veto, ...], ...]
    limit: int
    width: int

    def __post_init__(self):
        require(type(self.width) is int and type(self.limit) is int
                and 0 <= self.width < self.limit, "Bad score range")
        require(self.groups and all(self.groups), "Empty chain or net")
        for v in self.sends:
            require(all(type(u) is int for u in (v.owner, v.lo, v.hi))
                    and v.owner >= 0 and 0 <= v.lo < v.hi <= self.limit, "Invalid interval")

    @property
    def sends(self):
        return tuple(v for net in self.groups for v in net)

    def trace(self, word, start=0):
        """Literal first-free search. No formula or priority information."""
        require(type(word) is int and word >= 0 and type(start) is int and start >= 0,
                "Negative word or start")
        i, times = start, []
        for group in self.groups:
            while any(v.lo <= i < v.hi and word & (1 << v.owner) for v in group):
                i += 1
            times.append(i)
        return tuple(times)

    def score(self, word):
        return max(0, self.trace(word)[-1]-self.width)


def join(a, b, share):
    if share:
        return a[:-1]+(a[-1]+b[0],)+b[1:]
    return a+b


def emit(x, lo, base, hi):
    """Allow every arrival in [lo,base], reserving hi for success."""
    if leaf(x):
        return ((Veto(x, lo, hi),),)
    op, a, b = x
    w = price(a).width
    if op == "&":
        cut = base+w+1
        return join(emit(a, lo, base, cut), emit(b, cut, cut, hi), True)
    return join(emit(a, lo, base, hi), emit(b, lo, base+w, hi),
                w == 0 or price(b).width == 0)


def menu(*rules):
    """Emit timed groups without consulting the input word."""
    require(rules, "No candidate")
    costs = tuple(map(price, rules))
    width = sum(c.width for c in costs)
    high = width+len(rules)
    groups = ()
    base = width
    for i in reversed(range(len(rules))):
        width_i = costs[i].width
        base -= width_i
        net = emit(rules[i], 0, base, high-i)
        groups = join(net, groups, width_i == 0) if groups else net
    plan = Plan(groups, high, width)
    require(tuple(v.owner for v in plan.sends) == tuple(v for x in rules for v in labels(x)),
            "Missing or duplicated occurrence")
    guards = sum(c.guards for c in costs if c.width)+int(costs[-1].width == 0)
    require(len(groups) == guards, "Wrong guard price")
    return plan
