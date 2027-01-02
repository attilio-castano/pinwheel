"""Realize all 121 profiles and exhaust the pairwise placement tests.

    PYTHONPATH=scripts python3.12 -B -m collective.flow_windows

The independent checker uses the scalar detector semantics on the actual
signals. FlowPrelude and FlowExhibit prove this family from cold.
"""
from dataclasses import replace
from itertools import product

from streaming_wire_cases import require

from .flow import A, B, BOTH, Program, Pulse, Vote
from .flow_share import ABSENT, ANY, HELD, LABELS, NO_VOTE, RENEW, WINDOWS, Port, combine, place, profile


PORTS = tuple(Port(v, True, w) for v in (False, True) for w in WINDOWS) + (
    Port(True, False, ANY),)


def witness(left, right, late):
    p = right if late else left
    asleep = p.allow not in (ANY, NO_VOTE)
    gauge = 0 if not asleep else 7 if late else 5 if p.allow == HELD else 4
    watch_a = not late and p.allow == NO_VOTE
    watch_b = late and p.allow in (NO_VOTE, RENEW)
    a = 2*left.may if late else int(not left.silent)
    b = int(not right.silent) if late else 2*right.may
    expire = int(left.allow == ABSENT) | 2*(right.allow == ABSENT)
    return Program(2, (
        Pulse(Vote(1, int(gauge == 5)), Vote(2, int(gauge == 7))),
        Pulse(),
        Pulse(Vote(2, int(gauge == 4))),
        Pulse(Vote(a, 2*watch_a), Vote(b, 2*watch_b), expire=expire)))


def project(phase, fine):
    return phase if fine else tuple(min(6, t) for t in phase)


def probe(p):
    tape = p.split("0")
    slots = tuple(tape.run())
    require(tuple(s.answer for s in slots[:3]) == (BOTH, 0, A), "Changed prelude")
    return tape.actions[3], slots[2].phase, slots[3]


def matches(t, votes, keep, fine):
    action, phase, expected = t
    changed = replace(action, keep=keep)
    got = tuple(changed.next_phase(i, old, votes & A, votes & B) for i, old in enumerate(phase))
    return project(got, fine) == project(expected.phase, fine)


def compare(fine):
    labels = list(product(PORTS, repeat=2))
    families = {k: tuple(witness(*k, v) for v in (False, True)) for k in labels}
    evidence = {}
    for k, f in families.items():
        require(profile(f, fine=fine)[-2:] == k, "Profile differs from requested witness")
        evidence[k] = tuple(map(probe, f))
    options = set()
    tests = valid = accepted = rows = 0
    answers = set()
    for x, y in product(labels, repeat=2):
        a = x[0].settings(y[0])
        b = x[1].settings(y[1])
        feasible = set()
        for m in range(4):
            agree = True
            for left, right in product(evidence[x], evidence[y]):
                f = left[2].answer | right[2].answer
                agree &= matches(left, f, m, fine) & matches(right, f, m, fine)
                tests += 1
            require(agree == bool(a & (1 << (m & 1)) and b & (1 << (m >> 1))),
                    f"Mismatch on {x} {y} at {m}")
            if agree:
                feasible.add(m)
                valid += 1
        try:
            layout = place(families[x], families[y], fine=fine)
        except RuntimeError as e:
            require(str(e).startswith("Conflict at slot 3 ") and not feasible, str(e))
            continue
        require(layout.markers[-1] in feasible and not layout.alignment, "Wrong marker choice")
        accepted += 1
        for i, j in product(range(2), repeat=2):
            p = layout.select(i, j)
            runs = tuple(p.split("0").run())
            for t, single in enumerate((families[x][i], families[y][j])):
                s = tuple(single.split("0").run())
                for before, after in zip(s[:-1], runs[:-1], strict=True):
                    require(project(before.phase, fine) == project(after.phase[2*t:2*t+2], fine),
                            "Intermediate state mismatch")
            rows += 1
    for left in PORTS:
        options.add(tuple(left.settings(p) for p in PORTS))
        answers.add(tuple(bool(left.settings(p)) for p in PORTS))
    require((len(options), len(answers)) == (11, 8), "Labels merged or separated")
    require({p.label() for p in PORTS} == set(range(len(LABELS))), "Unrealized label")
    for p, q in product(PORTS, repeat=2):
        label = combine(p.label(), q.label())
        require((label is not None) == bool(p.settings(q)), "Bad compact decision")
        if label is not None:
            silent = p.silent and q.silent
            joint = Port(p.may or q.may, silent, p.allow & q.allow if silent else ANY)
            require(label == joint.label(), "Bad compact product")
    return dict(fine=fine, witnesses=len(labels), tests=tests, valid=valid,
                accepted=accepted, rows=rows, classes=(len(options), len(answers)))


if __name__ == "__main__":
    for precision in (False, True):
        print(compare(precision))
