"""Shared input families for cold replay and raw pulse experiments."""

from dataclasses import dataclass

from streaming_wire_cases import require

from .assignment import Count, Plan, encode
from .standings import Contest, Provider


@dataclass(frozen=True)
class Example:
    contest: Contest
    questions: tuple = ()

    def check(self, tape, raw, lag=0):
        winners, local, invoices = self.contest.check(tape, raw, lag)
        answers = tuple(q.read(b) for q, b in zip(self.questions, invoices, strict=True))
        require(answers == tuple(q.expect(winners) for q in self.questions), "Wrong costs")
        return dict(winners=winners, ranks=local, invoices=invoices, results=answers)


def monitored(d, k, suppliers, *questions):
    for q in questions:
        if isinstance(q, Count):
            require(q.grades+q.suffix == d, "Misaligned count")
        else:
            require(isinstance(q, Plan) and q.width == d and
                    all(p.key > 0 for p in suppliers), "Assignment reserves key zero")
    return Example(Contest(d, k, suppliers, tuple(q.queries for q in questions)), questions)


def small():
    empty = (Provider(0, False),)
    yield "empty", Example(Contest(0, 2, empty))
    yield "zero", Example(Contest(0, 2, (Provider(0),)))
    yield "load", Example(Contest(3, 0, (Provider(0), Provider(1, False))))
    yield "clipped", Example(Contest(3, 2, (
        Provider(7), Provider(6), Provider(4), Provider(4, prefix=2),
        Provider(5), Provider(6, truth="010"), Provider(0, truth="001"))))
    supply = (Provider(9), Provider(4), Provider(4), Provider(2, False))
    yield "missing", monitored(4, 4, supply, Plan(4, (1, 2, 3, 4)),
                               Count(3, 1, (0b100, 0b010, 0b111, 0b000)))


def trio(change="none"):
    require(change in ("none", "drive", "test"), "Unknown edit")
    providers = (Provider(2), Provider(32), Provider(8), Provider(3, False))
    # s = 1,3,5. All changes are at row 2, bit 3.
    p = Plan(6, (2, 3 if change == "drive" else 2, 4))
    lucky = Count(5, 1, (0b00001, 0b00100 if change == "test" else 0, 0b10001))
    return monitored(6, 3, providers, p, Plan(6, (1, 3, 4)), lucky)


def ranks64(enabled):
    suppliers = tuple(Provider(x, enabled or x < 63) for x in range(64))
    return Example(Contest(6, 64, suppliers, covered=False))


def market(enabled):
    d, k = 10, 32
    suppliers = tuple(Provider(encode(8, 2, 8-i//4, i % 4), enabled or i < k-1)
                      for i in range(k))
    # Ordered requirements include both flat and stepped plans.
    flat = [Plan(d, (p,)*k) for p in range(1, 9)]
    slopes = [Plan(d, tuple(min(d, 1+j//p) for j in range(k))) for p in range(1, 9)]
    counts = [Count(8, 2, tuple(1 << (7-j//4) if j//4 == i else 0 for j in range(k)))
              for i in range(8)]
    return monitored(d, k, suppliers, *(flat+slopes+counts))
