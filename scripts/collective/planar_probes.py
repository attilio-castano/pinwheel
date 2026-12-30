"""Diagnose all profiles by independent programs for the capped shifts.

Recover a shared comparator program from demonstrations, even if
their original encoders are unrelated. An omitted diagonal run can
be isolated by a concrete physical mask.
"""
from streaming_wire_cases import require
from . import holds, placements as pl, planar


def shifts(cap):
    require(pl.legal(cap), "Invalid cap")
    top = max(j-i for i, j in enumerate(cap))
    return tuple(tuple(min(i+d, j) for i, j in enumerate(cap)) for d in range(top+1))


def obligations(cap):
    require(pl.legal(cap), "Invalid cap")
    yield tuple((i, i) for i in range(len(cap)))
    yield from planar.runs(cap)


def covers(f, run):
    return all(f[i] == j for i, j in run)


def gap(cap, tests):
    """A concrete untested run, or None if the tests suffice for any layout."""
    tests = tuple(tests)
    require(all(pl.allowed(f, cap) for f in tests), "Test outside the cap")
    return next((r for r in obligations(cap) if not any(covers(f, r) for f in tests)), None)


def learn(problem, examples):
    """Validate (profile, word) pairs and freeze unanimous decisions.

    Each word is a tuple of sets of *held* residues. Unknown parts of
    a historical run, such as the switches on unreachable trajectories,
    still have to be specified consistently with the public mask.
    """
    states = [[set() for _ in range(problem.k)] for _ in problem.rows]
    tests = set()
    for f, word in examples:
        require(pl.allowed(f, problem.cap), "Example outside the cap")
        require(type(word) is tuple and len(word) == problem.n, "Example duration")
        for mask, values, fixed in zip(problem.rows, states, word, strict=True):
            require(type(fixed) in (set, frozenset) and
                    all(type(x) is int and 0 <= x < problem.k for x in fixed), "Example holds")
            for x, (c, seen) in enumerate(zip(mask, values, strict=True)):
                bit = "0" if x in fixed else "1"
                require(c in (bit, "?"), "Example changed a fixed site")
                seen.add(bit)
        end = holds.replay(problem.k, word)
        require(tuple(holds.value(end, x) for x in problem.src) ==
                tuple(problem.dst[j] for j in f), "Example gave the wrong answer")
        tests.add(f)
    require(gap(problem.cap, tests) is None, "Examples leave a run untested")
    mask = tuple("".join(next(iter(bits)) if len(bits) == 1 else "?" for bits in row)
                 for row in states)
    return planar.Problem(problem.k, problem.src, problem.dst, problem.cap, mask).compile()


def isolate(cap, run, *, even=True):
    """A width-h layout excluding exactly the profiles agreeing with run.

    Add one to logical positions after the first date. Normalized
    positions 0..h-1 then have residues 1..h-1,0. In the even
    implementation each logical date takes two physical dates.
    """
    require(run in obligations(cap), "Expected a maximal run")
    h = len(cap)
    a, x = run[0]
    _, y = run[-1]
    d = x-a
    free = "0"+"?"*(h-1)
    if d == 0:
        # The first column loses some adjacent pair but need not choose
        # that pair in advance.
        days = ("1"+"?"*(h-2)+"0",)+(free,)*(h-1)
    else:
        barrier = "0"+"?"*(y-1)+"0"+"?"*(h-y-1)
        days = (("1"*h,)+(free,)*(d-1)+(barrier,)*(h-1-d)+
                ("0"*(x+1)+"?"*(h-1-x),))
    if not even:
        return planar.Problem(h, tuple(range(h)), tuple(range(1, h+1)), cap, days)
    k = 2*h-1
    src = tuple(range(0, k, 2))
    dst = src[1:]+(k,)
    rows = tuple(mask for day in days for mask in ("1".join(day), "1".join("0"*h)))
    return planar.Problem(k, src, dst, cap, rows)
