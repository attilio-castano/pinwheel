"""Read two optimizations from one calendar of private vetoes.

User calendars are in frame order. In frame i bit j describes task j
on date i+j. Zero permits the assignment. Only observers know strides.
"""
from dataclasses import dataclass

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .counting import width


def resolve(rows):
    width(rows)
    return "".join("1" if "1" in bits else "0" for bits in zip(*rows, strict=True))


def optimal(word, k):
    """Terminal dates of every reachable prefix. Independent of guard timing."""
    size = width([word])
    require(k > 0 and size % k == 0, "Incomplete frame")
    previous = [-1]
    for j in range(k):
        earliest = min(previous)
        previous = [i+j for i, bit in enumerate(word[j::k]) if bit == "0" and i+j > earliest]
        if not previous:
            return j
    return k


def service(word, k, phase=0):
    """Greedy subsequence oracle including restarts at job boundaries."""
    require(k > 0 and 0 <= phase < k and set(word) <= {"0", "1"}, "Invalid service request")
    served = 0
    for i, bit in enumerate(word):
        if bit == "0" and (i-served-phase) % k == 0:
            served += 1
    return served


@dataclass(frozen=True)
class Calendar:
    tasks: int
    frames: int
    pad: bool = False

    def __post_init__(self):
        require(type(self.tasks) is int and type(self.frames) is int and
                type(self.pad) is bool and self.tasks >= 1 and self.stride <= 64 and
                1 <= self.frames and self.size <= MAX_BITS, "Unencodable calendar")

    @property
    def stride(self):
        return self.tasks + self.pad

    @property
    def size(self):
        return self.frames*self.stride

    @property
    def rates(self):
        return (4, 4*self.stride)

    @property
    def credits(self):
        return (self.size, self.frames)

    def encode(self, word):
        k = self.tasks
        require(width([word]) == k*self.frames, "Incomplete task calendar")
        if not self.pad:
            return word
        return "".join(word[i:i+k]+"1" for i in range(0, len(word), k))

    def read(self, fast, slow):
        """Stops relative to the nominal end. Ignore the sender skew bit."""
        require(all(t >= 0 and t % 4 <= 1 for t in (fast, slow)), "Off grid")
        c, m = fast//4, slow//4
        require(m <= c <= self.tasks*self.frames and
                (not self.pad or m <= self.tasks), "Inconsistent service")
        return c, min(self.tasks, m), m

    def answer(self, rows):
        word = resolve(rows)
        score = optimal(word, self.tasks)
        m = service(self.encode(word), self.stride)
        require(score == min(self.tasks, m), "Calendar and periodic answers disagree")
        return word.count("0"), score, m


def classes(tasks, frames):
    """Distinct answers to all possible partners, observing the prefix alone.

    Choose the first permitted frame for the first task. Anything earlier
    is irrelevant to later tasks. A fully closed first task is a class.
    """
    require(tasks >= 0 and frames >= 0, "Negative dimension")
    sizes = [1]*(frames+1)
    for _ in range(tasks):
        next_sizes = [1]
        for i in range(1, frames+1):
            next_sizes.append(next_sizes[-1] + (sizes[i] << (i-1)))
        sizes = next_sizes
    return sizes[frames]


def support(word, k):
    """Which pairs can occur in some private prefix on this calendar?"""
    size = width([word])
    require(k > 0 and size % k == 0, "Incomplete frame")
    out = ["1"]*size
    start = 0
    for j in range(k):
        reachable = [i for i in range(start, size//k) if word[k*i+j] == "0"]
        if not reachable:
            break
        start = reachable[0]
        for i in reachable:
            out[k*i+j] = "0"
    return "".join(out)
