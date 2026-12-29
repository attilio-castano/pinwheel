"""Exhaustive search of three-clock cells, one flag and two reader samples.

At each raw clock X is the low bit of the symbol. The flag waits for 1
and eventually sinks X. The receiver waits for 2 and later samples X twice.
Inputs are successive pairs of private bits. No operand values are supplied
to either observer, the host decoder or the synthesized instructions.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product


UNSEEN, SAVED = -1, -2
START = (UNSEEN, UNSEEN, ())


def gap(mask):
    return int(not mask & 3) + 2 * int(not mask & 5)


@dataclass(frozen=True)
class Pulse:
    low: int
    high: int
    width: int
    height: int

    def levels(self):
        """A low phase has an extra tick on entry and one on exit."""
        return (self.low,) * (self.width + 1) + (self.high,) * self.height + (self.low,)


@dataclass(frozen=True)
class Body:
    low: int       # enables at the low phase and boundary
    high: int      # enables at the high phase (TX overwrites bit zero)
    flag: int      # duration of the flag's high phase
    read: int      # reader low duration
    between: int   # reader high duration

    def frame(self, symbol):
        return (symbol & ~(self.low >> 1), symbol & ~(self.high >> 1), gap(self.low))

    def advance(self, state, pair):
        c, d, answer = state
        if c == 0:
            pair &= 2
        if pair == 1 and c == UNSEEN:
            c = 4 + self.flag
        if pair == 2 and d == UNSEEN:
            d = 2 + self.read
        if d == 0:
            answer += (pair & 1,)
            d = SAVED if len(answer) == 2 else self.read + self.between + 1
        return c - (c > 0), d - (d > 0), answer

    def run(self, state, levels):
        for pair in levels:
            state = self.advance(state, pair)
        return state

    def states(self):
        """Close the reachable graph. Keep one shortest input to each state."""
        start = self.run(START, (0, 0, 0, 0, gap(self.low)))
        todo = deque([(start, 0, ())])
        seen = {}
        while todo:
            state, order, word = todo.popleft()
            for symbol in range(4):
                after = self.run(state, self.frame(symbol))
                relation = order or (symbol & 1) - (symbol >> 1)
                key = after, relation
                if key not in seen:
                    seen[key] = word + (symbol,)
                    todo.append((after, relation, seen[key]))
        return seen

    def end(self, state, levels):
        """Readout and a bound on the last halt, relative to the first closing tick.

        A capture before the pulse can finish no later than between+2.
        This bound cannot dominate the later tie case in the search.
        """
        c, d, answer = state
        stride = self.read + self.between + 1
        last = max(len(levels) - 1, c - 1, self.between + 2 if d == SAVED else -1)
        if d >= 0:
            last = max(last, d + (1 - len(answer)) * stride + self.between + 3)
        for i, pair in enumerate(levels):
            before, state = state, self.advance(state, pair)
            if before[0] == UNSEEN and state[0] >= 0:
                last = max(last, i + self.flag + 3)
            if before[1] == UNSEEN and state[1] >= 0:
                last = max(last, i + 2 + self.read + stride + self.between + 3)
        c, d, _ = state
        if c == UNSEEN or d == UNSEEN:
            return None
        while state[1] != SAVED:
            state = self.advance(state, 0)
        return last, state[2]

    def classify(self, states, levels):
        """Require one distinct two-bit reply for each of less, equal and greater."""
        table = {}
        worst = -1
        for state, order in states:
            result = self.end(state, levels)
            if result is None:
                return None
            last, answer = result
            if order in table:
                if answer != table[order]:
                    return None
            elif answer in table.values():
                return None
            table[order] = answer
            worst = max(worst, last)
        return tuple(table[i] for i in (-1, 0, 1)), worst


def search():
    """Find every fixed reply table finishing by closing edge + 12.

    The one-bit equal case must still be waiting at the closing pulse.
    Otherwise the same trigger in a longer common prefix finishes the
    reader or clamps X before the last bit can affect the result. See
    docs/research/collective-order.md for the duration bounds.
    """
    pulses = [Pulse(a, b, u, v)
              for a, b, u, v in product(range(4), range(4), range(1, 11), range(1, 11))
              if u + v <= 11]
    results = []
    readers = [(1, 1), (1, 2), (2, 1)]
    choices = product(range(8), range(0, 8, 2), range(1, 10), readers)
    for low, high, flag, (read, between) in choices:
        body = Body(low, high, flag, read, between)
        if any(body.run(START, (gap(low), *body.frame(s))) != START for s in (0, 3)):
            continue
        states = body.states()
        for pulse in pulses:
            levels = pulse.levels()
            result = body.classify(states, levels)
            if result is not None:
                profile, worst = result
                if worst <= 12:
                    results.append((worst, len(levels), profile, body, pulse))
    return results


if __name__ == "__main__":
    for result in sorted(search(), key=lambda row: row[:2]):
        print(*result)
