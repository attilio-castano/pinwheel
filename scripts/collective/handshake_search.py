"""Exact one-vote costs for the handshake, including initially live helpers.

Enumerate the joint live masks of the three or four input scenarios.
Revival.through justifies forgetting the early/late distinction. A reset
would identify all scenarios forever, so no successful word contains one.
"""

from collections import deque
from itertools import product

from streaming_wire_cases import require

from .inhibition import Mask, live, receive


def masks(full):
    """Collapse only identical actions on the entire powerset."""
    actions = {}
    for ask, drop in product(range(full+1), repeat=2):
        col = tuple(i & ~drop if i & ask else i for i in range(1, full+1))
        actions.setdefault((full,)+col, (ask, drop))
    return actions


def replay(bits, value, word):
    phase = tuple(0 if value >> i & 1 else 4 for i in range(bits))
    for ask, drop in word:
        a, b = Mask(ask, drop).votes(live(phase))
        phase = receive(phase, drop, bool(a), bool(a or b))
    return live(phase)


def minimum(helpers, *, omit_empty=False):
    require(type(helpers) is int and 0 <= helpers <= 2, "Too many live ports")
    width = helpers+2
    full = (1 << width)-1
    extra = full ^ 3
    inputs = tuple(range(int(omit_empty), 4))
    start = tuple(extra | x for x in inputs)
    goal = tuple(x if x in (1, 2) else 0 for x in inputs)
    actions = masks(full)
    words = {"discard": None, "return": None, "spent": None}
    parents = {start: None}
    fifo = deque([start])
    transitions = 0
    while fifo:
        state = fifo.popleft()
        if tuple(i & 3 for i in state) == goal:
            for name, mask in (("discard", None), ("return", extra), ("spent", 0)):
                if words[name] is not None or (mask is not None and
                                                any(i & extra != mask for i in state)):
                    continue
                path = []
                v = state
                while parents[v] is not None:
                    v, step = parents[v]
                    path.append(step)
                word = tuple(reversed(path))
                require(tuple(replay(width, i, word) for i in start) == state, "Phase mismatch")
                words[name] = (word, state)
        for col, step in actions.items():
            transitions += 1
            v = tuple(col[i] for i in state)
            if v not in parents:
                parents[v] = (state, step)
                fifo.append(v)
    return dict(helpers=helpers, start=start, actions=len(actions), states=len(parents),
                transitions=transitions, goals=words)


if __name__ == "__main__":
    for h, skip in product(range(3), (False, True)):
        print(minimum(h, omit_empty=skip))
