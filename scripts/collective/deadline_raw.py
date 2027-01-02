"""Raw vetoes, oscillator pulses, winner and policy read. No score drives a clock."""
from dataclasses import dataclass

from streaming_wire_cases import require

from . import deadline_table, sample_line
from .deadlines import common
from .overlap import events


@dataclass(frozen=True)
class Prediction:
    offers: tuple
    counters: tuple
    reserve: int
    epoch: int
    length: int
    line: bytes
    pulses: tuple
    stamps: tuple
    triggers: bytes
    policy: bytes
    at: int
    answer: bool
    expected: bool
    key: tuple


def emission(counter, hits, length):
    m, q = counter.meter, counter.extra
    stop = m.wake(hits[-1])
    pins = m.enables(length, hits)
    if q:
        pins = pins[:stop]+bytes(q)+pins[stop:length-q]
    return stop+q, pins


def read(p, teams, lags, delays, vetoes, *, pulse=True, wrong=False):
    require(len(teams) == len(lags) and len(delays) == len(p.ranks) and
            all(x in (0, 1) for x in (*lags, *delays)), "Wrong tap count or delay")
    offers = tuple(p.send(row) for row in teams)
    dates = common(teams)
    n = len(dates)
    prepared = p.prepare(n, pulse=pulse)
    require(prepared, "No representable epoch")
    q, counters = prepared
    span = 4*n*p.width
    epoch = span+q
    # Enough for a match on every job, the reference marker and the RX.
    length = epoch + max(p.offset(i)+4*(p.base+i)*max(0, n-i) for i in p.ranks)+24
    line = deadline_table.combine((sample_line.drive(s, k, length)
                                  for s, k in zip(offers, lags, strict=True)), length)
    times, waves = [], []
    for i, c in enumerate(counters):
        hits = events(line, 1, c.meter.stride, c.meter.credits)
        require(sum(t < span for t in hits) == n+sum(x > i for x in dates),
                "One or two hits per option")
        t, pin = emission(c, hits, length)
        times.append(t)
        waves.append(pin)
    scores, key = p.locate(dates)
    require(all(y == epoch+min(lags)-score for y, score in zip(times, scores, strict=True)),
            "Counter origin or payload charge")
    trigger = deadline_table.combine((bytes(d)+bytes(x >> 1 for x in row[:length-d])
                                      for d, row in zip(delays, waves, strict=True)), length)
    sponsor = deadline_table.table(p, vetoes, epoch, length)
    at = trigger.index(1)
    answer = not sponsor[at]
    expected = all(key not in veto for veto in vetoes)
    require(at == min(t+1+d for t, d in zip(times, delays, strict=True)) and
            (answer != expected) == wrong and (p.gap < min(lags)+2) == wrong,
            "Wrong policy decision or missing negative control")
    return Prediction(offers, counters, q, epoch, length, line, tuple(waves),
                      tuple(times), trigger, sponsor, at, answer, expected, key)
