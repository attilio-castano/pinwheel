"""Listener programs and decoders for distinct supplies in a covered Contest.

Encode a level by one high bit and append the item ID. The best level
is 1. An empty row is charged the full comparison width plus one. The
assignment port interprets every position, including the ID suffix.
"""

from dataclasses import dataclass
from typing import NamedTuple

from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from .standings import Query, natural


def scale(d):
    require(natural(d) and 1 <= d <= MAX_BITS, "Expected a positive width")
    return (1 << d)-1


def encode(grades, suffix, level, label):
    scale(grades)
    require(natural(suffix) and grades+suffix <= MAX_BITS and
            natural(level) and 1 <= level <= grades and
            natural(label) and label < 1 << suffix, "Invalid grade or label")
    return (1 << (grades+suffix-level)) | label


class Costs(NamedTuple):
    shortage: int
    excess: int
    mismatch: int


@dataclass(frozen=True)
class Plan:
    width: int
    wants: tuple

    def __post_init__(self):
        scale(self.width)
        require(type(self.wants) is tuple and
                all(natural(x) and 1 <= x <= self.width for x in self.wants) and
                tuple(sorted(self.wants)) == self.wants, "Expected sorted requirements")

    @property
    def queries(self):
        all_bits = scale(self.width)
        return tuple(Query(all_bits, all_bits ^ ((1 << (self.width-p))-1)) for p in self.wants)

    def read(self, balance):
        shortage = balance.detector - balance.relay
        excess = sum(self.wants) + 1 - balance.relay
        require(min(shortage, excess) >= 0, "Unexpected assignment charges")
        return Costs(shortage, excess, shortage+excess)

    def expect(self, winners):
        supplied = [self.width+1-x.bit_length() for x in winners]
        supplied += [self.width+1]*(len(self.wants)-len(supplied))
        delta = [s-p for s, p in zip(supplied, self.wants, strict=True)]
        return Costs(sum(max(0, x) for x in delta), sum(max(0, -x) for x in delta),
                     sum(abs(x) for x in delta))


@dataclass(frozen=True)
class Count:
    """Each row specifies a subset of grades. Missing supply contributes zero.

    This uses the first suffix bit as a probe. Its value is immaterial.
    A high at a tested grade suppresses the probe. Subtract surviving
    probes from the number of rows.
    """
    grades: int
    suffix: int
    subsets: tuple

    def __post_init__(self):
        limit = scale(self.grades)
        require(natural(self.suffix) and self.suffix > 0 and self.grades+self.suffix <= MAX_BITS
                and type(self.subsets) is tuple and
                all(natural(x) and x <= limit for x in self.subsets), "Bad count query")

    @property
    def queries(self):
        return tuple(Query(x << self.suffix, 1 << (self.suffix-1)) for x in self.subsets)

    def read(self, balance):
        v = len(self.subsets)+1-balance.relay
        require(0 <= v <= len(self.subsets), "Unexpected probe count")
        return v

    def expect(self, winners):
        return sum(bool((y >> self.suffix) & self.subsets[j]) for j, y in enumerate(winners))


def parity_mask(grades, subset):
    """Drive where the question changes. Assumes one high, no suffix, no padding."""
    require(natural(subset) and subset <= scale(grades), "Invalid subset")
    return Query(scale(grades), subset ^ (subset >> 1))
