"""Compile finite date specifications. See FlowDateMask and FlowDateWait.

Each row is a pair (input_tuple, output). Missing rows are don't-cares.
The result has the minimum whole-output shift for this date language.
This reference compiler trades devices for generality.
"""
from dataclasses import dataclass
from functools import cache
from itertools import combinations

from streaming_wire_cases import require

from .checks import natural
from .flow_dates import Date, Gap, arrange, first_free


def deficit(x, y):
    """Time to the first distinguishable input, less the first demanded answer."""
    a, p = x
    b, q = y
    if p == q:
        return 0
    changes = [min(i, j) for i, j in zip(a, b, strict=True) if i != j]
    require(changes, "Equal inputs cannot give distinct answers")
    return max(0, min(changes)-min(p, q))


@dataclass(frozen=True)
class Specification:
    inputs: tuple[Date, ...]
    rows: tuple[tuple[tuple[int, ...], int], ...]

    def __post_init__(self):
        require(type(self.inputs) is tuple and all(isinstance(i, Date) for i in self.inputs)
                and len({i.name for i in self.inputs}) == len(self.inputs),
                "Expected distinct input dates")
        require(type(self.rows) is tuple and self.rows, "Expected a nonempty specification")
        for values, label in self.rows:
            require(natural(label) and type(values) is tuple and len(values) == len(self.inputs)
                    and all(natural(v) and v <= d.latest
                            for v, d in zip(values, self.inputs, strict=True)), "Invalid example")

    def minimum(self):
        return max((deficit(x, y) for x, y in combinations(self.rows, 2)), default=0)

    def compile(self, delay=None):
        """Return a gate expression for the shifted result, without evaluating inputs."""
        least = self.minimum()
        if delay is None:
            delay = least
        require(natural(delay) and delay >= least, "Answer requested before a distinguishing input")
        last = max(y for _, y in self.rows) + delay

        @cache
        def ask(k, *signals):
            # At this date, true means exactly k and false means anything else.
            # The result may occupy later dates. Confine it before final assembly.
            if k in signals:
                return k+1
            active = tuple(s for s in signals if not natural(s))
            return first_free(*range(k), *active) if active else k

        @cache
        def raise_test(source, date, k):
            bit = source
            for t in range(date, k):
                # Need the exact k+1 result here, including when the test is true.
                bit = first_free(*range(t), bit)
            return bit

        def detect(k):
            wanted = frozenset(i for i, (_, y) in enumerate(self.rows) if y+delay == k)
            if not wanted:
                return k  # Always fill this date.
            if len(wanted) == len(self.rows):
                return last
            questions = [(j, t, frozenset(i for i, (r, _) in enumerate(self.rows) if r[j] == t))
                         for j, v in enumerate(self.inputs) for t in range(min(v.latest, k)+1)]

            def choose(group):
                if group <= wanted:
                    return k
                if group.isdisjoint(wanted):
                    return k+1
                j, t, hit = max(questions, key=lambda q: len(group & q[2])*len(group-q[2]))
                require(group & hit and group-hit, "Unexpected indistinguishable pair")
                bit = raise_test(self.inputs[j], t, k)
                yes, no = choose(group & hit), choose(group-hit)
                if yes == k and no == k+1:
                    return bit
                if yes == k+1 and no == k:
                    return ask(k, bit)
                left = ask(k, ask(k, bit), ask(k, yes))
                right = ask(k, bit, ask(k, no))
                return ask(k, ask(k, left, right))

            answer = choose(frozenset(range(len(self.rows))))
            return first_free(*(i for i in range(last) if i != k), answer)

        return first_free(*(detect(k) for k in range(last)))

    def verify(self, delay=None):
        if delay is None:
            delay = self.minimum()
        plan = arrange(self.compile(delay))
        width = max(y for _, y in self.rows)+delay+1
        require(all(not isinstance(u.term, Gap) or len(u.inputs) <= width for u in plan.units),
                "Fan-in bound")
        for row, expected in self.rows:
            data = {d.name: v for d, v in zip(self.inputs, row, strict=True) if d.name in plan.ports}
            require(plan.evaluate(data)[-1] == expected+delay, "Incorrect compilation")
        return plan
