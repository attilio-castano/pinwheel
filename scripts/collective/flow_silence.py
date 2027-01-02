"""Let a first acceptable date write a register. See FlowBeginScan.lean.

    from collective.flow_choice import banks
    rule = banks(2, 2, 2)
    dates = Calendar(8, (Date(True, 1, 2), Date(True, 0, 4)))
    s = meeting(rule, 0xff, (), dates)
    # s.program.split("10") reports feasibility while leaving a new register.
    # Reuse the same helper by adding recover(8) before the next scan.

Job j has bit j. The helper is site n. Empty teams have no objections.
Every command is fixed in advance, even after a successful date.
"""
from dataclasses import dataclass
from itertools import combinations, pairwise
from math import comb

from streaming_wire_cases import require

from .flow import A, B, Holds, Program, Slot, Vote, natural
from .flow_register import mask
from .flow_stage import Register, Stage, direct, equip


def _check(n, *masks):
    require(natural(n) and all(natural(m) and m.bit_length() <= n for m in masks),
            "Unknown job or invalid mask")


def screen(n, fields):
    """Each field is (enabled, members). Only the helper knows the enables."""
    slots = []
    _check(n)
    for enabled, members in fields:
        _check(n, members)
        require(type(enabled) is bool, "Invalid enable")
        slots.append(Slot(a=Vote(int(enabled) << n, members)))
    jobs = Register(mask(n))
    return Stage(jobs, Program(n+1, tuple(slots)), jobs)


def load(n, x):
    _check(n, x)
    s = screen(n, [(True, mask(n) ^ x)])
    return Stage(Register(), s.program, s.finish)


def patch(n, keep, add):
    """Direct masked write. Return (x & keep) | add. No helper required."""
    _check(n, keep, add)
    u = mask(n)
    a = u ^ keep
    return direct(Program(n, (
        Slot(Vote(a, a), Vote(keep, keep), expire=B),
        Slot(a=Vote(u, u), expire=A),
        Slot(a=Vote(u, u ^ add), expire=B),
    )))


def recover(n):
    """Restore the helper, preserving all n job bits."""
    _check(n)
    p = patch(n+1, mask(n+1), 1 << n)
    return Stage(p.start, p.program, Register(mask(n)))


@dataclass(frozen=True)
class Date:
    enabled: bool
    objections: int
    retain: int


@dataclass(frozen=True)
class Calendar:
    n: int
    dates: tuple[Date, ...]
    fallback: int = 0

    def __post_init__(self):
        _check(self.n, self.fallback)
        require(type(self.dates) is tuple, "Use a fixed list of dates")
        for d in self.dates:
            require(isinstance(d, Date) and type(d.enabled) is bool, "Bad date")
            _check(self.n, d.objections, d.retain)

    def pick(self, x):
        """Reference first index, or the sentinel len(dates), and survivors."""
        _check(self.n, x)
        for j, d in enumerate(self.dates):
            if d.enabled and not x & d.objections:
                return j, x & d.retain
        return len(self.dates), x & self.fallback

    def scan(self):
        """Sample the fallback A pulse. Policy '10' exports success."""
        sentinel = Date(True, 0, self.fallback)
        stream = self.dates + (sentinel, sentinel)
        u, h = mask(self.n), 1 << self.n
        first = stream[0]
        arm = Slot(b=Vote(first.objections | (0 if first.enabled else h), h))
        body = tuple(Slot(a=Vote(h, h | (u ^ old.retain)), b=Vote(d.objections),
                          sample=A if k == len(self.dates) else 0, expire=B if d.enabled else 0)
                     for k, (old, d) in enumerate(pairwise(stream)))
        return Stage(Register(u), Program(self.n+1, (arm,)+body), Register(u, Holds(h)))


def meeting(rule, requests, fields, calendar):
    """Select a team. Only its members get to object."""
    n = rule.n
    return load(n, requests) + screen(n, fields) + equip(direct(rule.program())) + calendar.scan()


def addresses(fields, banks, size):
    """Descending layers, one weight per bank, one distinct code per job."""
    require(all(natural(i) and i for i in (fields, banks, size)), "Invalid address dimensions")
    out = []
    for weight in reversed(range(fields+1)):
        count = comb(fields, weight) // size
        layer = combinations(range(fields), weight)
        for _ in range(min(count, banks)):
            out.extend(sum(1 << j for j in next(layer)) for _ in range(size))
            banks -= 1
        if not banks:
            return tuple(out)
    raise ValueError("Too few complete banks in the layers")


def invite(fields, codes, key):
    """Invite a job iff its code is a subset of the key, before priority."""
    codes = tuple(codes)
    _check(fields, *codes, key)
    return tuple((not bool(key >> i & 1), sum((c >> i & 1) << j for j, c in enumerate(codes)))
                 for i in range(fields))
