"""Pairs of provider schedules. Every request and conflict mask is private."""
from collections import Counter
from itertools import product
import sys

from streaming_wire_cases import require

from .admissions import Jobs
from .duplex_raw import simulate
from .flow_cover import Pair, bidder, first_gap
from .flow_register import mask
from .flow_return import Handoff
from .flow_share import late, place


def providers(n):
    for rows in product(*(range(1 << j) for j in range(n))):
        for req in range(1 << n):
            yield Jobs(rows, req)


def raw(p, policy):
    tape = p.split(policy)
    r = simulate(tape)
    p.check(tape, r, policy)
    return r.answer


def compare(pair, *, clocks=False, plan=None):
    n = pair.n
    a, b = pair.reference()
    ready = a | (b << n)
    gaps = mask(n) ^ (a | b)
    index = next((j for j in range(n) if gaps >> j & 1), n)
    exact = a ^ b == mask(n)
    p = pair.proposals()
    x = p.report()
    wave = (3,)+tuple((a >> j & 1)+2*(b >> j & 1) for j in range(n))
    require(x.votes == wave and x.finish.ready(p.group) == ready and x.count == (a & b).bit_count(),
            "Wrong simultaneous grants")
    if plan is not None:
        require(p.report() == plan.report(), "Structural sharing differs from profile placement")

    for jobs, start in ((pair.left, 0), (pair.right, n)):
        r = bidder(jobs).report()
        require(r.holds == x.holds[start:start+n] and r.offers == x.offers[start:start+n],
                "Changed one side's credits")
    m = pair.missing()
    require(m.report().finish.ready(m.group) == ready | (gaps << (2*n)), "Wrong recorded jobs")
    for run in (pair.passive, pair.exclusive):
        program, policy = run()
        require((policy[program.report().count] == "1") == exact, "Bad policy")
        if clocks:
            require(raw(program, policy) == exact, "Bad wire-level decision")
    d = pair.exclusive()[0].report()
    require(d.finish.ready(p.group) == (a & ~b) | ((b & ~a) << n), "Wrong remaining grants")
    extra = (0,)+tuple(1 << (j-1) for j in range(1, n))
    z = pair.reassign(extra)
    expect = Jobs(extra, gaps).schedule()[0]
    require(z.report().finish.ready(z.group) == ready | (expect << (2*n)), "Bad alternate schedule")
    if clocks:
        raw(z, "0"+"1"*n)
    save = pair.remembered()
    scores = save.program.report().holds[-n-1:]
    require((sorted(scores) == list(range(n+1))) == exact, "Bad unnamed coverage")
    if clocks:
        s = save.schedule(first_gap(save), n+1)
        _, _, labels, _ = save.reference(s)
        require((s.layout.evaluate(labels)[-1] == n+1) == exact, "Bad gap")
    for keep in (False, True):
        src, offset = pair.gap(keep=keep)
        address = Handoff(src, n+1, skip=offset)
        r = src.program.report()
        require(address.select(r) == index, "Bad first uncovered position")
        if not keep:
            require(r.votes == wave and x.offers == r.offers and
                    not r.finish.ready(p.group), "Wrong self-retirements")
            occupied = {n-d for d in r.holds if d <= n}
            require(occupied == {j for j in range(n) if (a | b) >> j & 1}, "Wrong occupied dates")
    return int(exact), int(bool(gaps)), int(bool(a & b)), index, expect.bit_count()


def sweep(n, low):
    require(1 <= n <= 3 and 0 <= low < 1 << n, "One left request mask per partition")
    members = tuple(providers(n))
    family = tuple(map(bidder, members))
    layout = place(family, tuple(map(late, family)), fine=True)
    totals = Counter()
    worst = 0
    for i, a in enumerate(members):
        if a.requests != low:
            continue
        for j, b in enumerate(members):
            exact, hole, twice, _, retries = compare(Pair(a, b), clocks=True,
                                                        plan=layout.select(i, j))
            totals[exact, hole, twice] += 1
            worst = max(worst, retries)
    # Four raw traces per pair. Charge all fast components twice, even
    # for a virtual meter or table. No invocation of the packet bank.
    upper = sum(totals.values())*4*(4*(3*n+1)+9)*(28*(2*n+1)+36)
    require(upper <= 50_000_000, "Unexpected partition")
    print(n, low, len(members), dict(totals), worst, upper)


if __name__ == "__main__":
    sweep(*map(int, sys.argv[1:]))
