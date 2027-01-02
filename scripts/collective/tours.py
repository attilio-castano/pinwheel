"""Four inputs and five phase states. The same word runs five times.

A row index is the bitmap of *missing* roles A and B. The public data
voltage for several senders is the AND of their own words. Lengths here
exclude starting, finite-credit completion and host service.
"""
from dataclasses import dataclass

from streaming_wire_cases import require

from .charges import Effect, measure
from .five_sweep import LETTERS, ROOT, ROWS, action, expand, tour


@dataclass(frozen=True)
class Tour:
    pattern: str
    c: tuple
    e: int

    def send(self, supplied):
        """Bit 0 supplies A, bit 1 supplies B."""
        require(type(supplied) is int and supplied in ROWS, "Invalid role bitmap")
        return 5*expand(self.pattern, 3 ^ supplied)

    def check(self):
        require(self.pattern and set(self.pattern) <= set(LETTERS), "Unknown mask")
        require(len(self.c) == 4, "Expected one C charge per joint offer")
        for row in ROWS:
            w = expand(self.pattern, row)
            step = action(w)
            require(measure(w) == step and tour(step.f), "Need a complete cycle")
            c, e = self.c[row], self.e+int(row == 0)
            require((sum(step.c), sum(step.e)) == (c, e), "Incorrect totals")
            require(measure(self.send(3 ^ row)) == Effect(ROOT, (c,)*5, (e,)*5),
                    "Incorrect phase or individual fees after five repetitions")


OPEN = Tour("+001000111000a000a000a0001b0b100010001000110111000+000+000+000110111", (205, 200, 204, 197), 107)

BALANCED = Tour(
    "0+00++0001000100011011000100010001a0a100010001000110110001000100"
    "01a0a10001000100011011000100010001a0a100010001000110110001000100"
    "01a0a100010001000110111b00100011011000100010001a0a10001000100011"
    "0111a001000111000a000a000a0001b0b1000100010001a0a100010001000110"
    "11000100010001b0b10001000100011011000100010001b0b100010001000110"
    "111",
    (943,)*4, 519)
