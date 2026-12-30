"""One serialized binary text, with a resident pattern in complementary taps.

All times are raw clocks since the common runtime origin. The score
samples finish before drain. Budget and host traffic depend on length,
even for all-zero and all-one texts.
"""
from streaming_transport import MAX_BITS
from streaming_wire_cases import require

from . import alignment as al
from .alignment_pins import FIRST, STEP, released, tx_drive
from .programs import binary, bits


def plan(pattern, text, pad=None):
    bits(pattern)
    bits(text)
    extra = 2*len(pattern)+1
    require(len(text)+extra+1 <= MAX_BITS, "Length exceeds retimer budget")
    suffix = "0"*extra if pad is None else pad
    require(len(bits(suffix)) == extra, "Padding")
    return binary(letter == pattern[0] for letter in text+suffix)


def joint(pattern, texts):
    """Use the initial letter when every provider agrees on it."""
    require(texts and all(len(t) == len(texts[0]) for t in texts), "Text dimensions")
    return "".join(pattern[0] if all(b == pattern[0] for b in col)
                   else str(1-int(pattern[0])) for col in zip(*texts, strict=True))


def deadline(total, height):
    """After the last boundary, budget 17 clocks per hop plus a full drain."""
    return FIRST+STEP*total-2 + 17*height + 7*total+6


def delay(t, x, c, budget):
    """One strobe samples one of two complementary outputs from upstream.

    Before the first test the low phase already sinks pin 1. A successful
    test leads to a five-tick release of pin 0. On the final fetch pin 1
    sinks for one clock, followed by passive idle on both outputs.
    """
    samples = bytes(a & b for a, b in zip(x, c, strict=True))
    hits = []
    first = t
    for _ in range(budget):
        t = samples.index(1, t)
        hits.append(t)
        t += 7
    stop = hits[-1]+4
    require(stop < len(x), "Retimer missed deadline")
    en = bytearray(len(x))
    en[first-3:first+2] = bytes([2])*5
    en[first+2:stop] = bytes([1])*(stop-first-2)
    for k in hits[:-1]:
        en[k+4:k+9] = bytes([2])*5
    en[stop] = 2
    return en, hits


def tap(en, port):
    return bytes(1-((v >> port) & 1) for v in en)


def predict(pattern, text, word, length, *, swap=None):
    """Predict every pre-edge enable and decode the bottom row.

    All pulses come from first matches on the actual computed wires.
    The optimum and the prefix scores only enter as checks afterwards.
    """
    m, n, total = len(pattern), len(text), len(word)
    require(swap is None or 1 <= swap < m, "Missing predecessor")
    tx = tx_drive(FIRST, word, length)
    rows, waves, events = [], [tx], []
    data, c, v = tx, tap(tx, 1), bytes([1])*length
    for i in range(m):
        start = FIRST+STEP*(i+1)
        select = int(i > 0 and pattern[i-1] != pattern[i]) ^ int(i == swap)
        data, d = delay(start-4, tap(data, select), c, total+1)
        x = bytes(a & 1 for a in data)
        g, w = released(start, x, v, n+1)
        v, r = released(start+4, g, c, n+1)
        events.extend((d, w, r))
        waves.extend((data, bytes(1-b for b in g), bytes(1-b for b in v)))
        rises = binary(1-a for a in v[start+8:start+8+STEP*n:STEP])
        rows.append(rises)
        require(d[-1]+4 < deadline(total, m), "Late retimer")
        require(w[-1]+4 <= start+STEP*(n+i+1)+1 and r[-1]+4 <= start+STEP*(n+i+2),
                "Late alignment")
        require(r[-1] <= FIRST+STEP*(total-1)+4, "Need another strobe")
    answer = binary(v[FIRST+1:FIRST+1+STEP*total:STEP])
    require(rows[-1] == binary(b == "0" for b in answer[m+1:m+1+n]), "RX lag")
    return waves, events, tuple(rows), answer


def check(pattern, text, suffix=None):
    word = plan(pattern, text, suffix)
    _, _, observed, answer = predict(pattern, text, word, deadline(len(word), len(pattern)))
    rows = al.equality(pattern, text)
    require(al.scores(observed) == al.optimum(rows), "Wrong LCS")
    return answer
