"""Pulse-level predictions for interacting Ready guards.

TX and unguarded waveforms are supplied by the calling experiment.
Compute each guard strictly from past hits and resolved enables. The
independent Lean, RTL and gate executions still receive only the host
script and the wires or the resulting pre-edge input bits.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Code
from streaming_wire_cases import require

from . import bank
from .feedback_pins import export
from .lanes import TAG, inspect
from .programs import HALT, binary


def stream(cell, guard=None):
    return lower([Instruction("stream", cell, guard), HALT])


@dataclass(frozen=True)
class Detector:
    """A waiting guard. f is the accepted command, indexed after upload."""
    f: int
    cells: int
    low: int = 1
    high: int = 1
    match: int = 2
    opens: bool = False

    @property
    def stride(self):
        return self.low+self.high+2

    @property
    def out(self):
        return self.high+3

    def __post_init__(self):
        require(self.match in (2, 3) and self.f >= 0 and self.cells > 0, "Detector type or launch")

    def port(self):
        cell = Cell(low_cycles=self.low, high_cycles=self.high,
                    low_enabled=0 if self.opens else 7, high_enabled=7 if self.opens else 0)
        return stream(cell, Guard(3, self.match))


def predict(wires, length, sources, cells, sinks, samples, period, symbols, last):
    tx = len(sources)
    waves, stops = list(sources), []
    require(tx == len(samples) and cells, "Missing clock or detector")
    ready, events = [], []
    for g in cells:
        ready.append(g.f+g.low+1)
        events.append([])
        w = bytearray(length)
        if g.opens:
            w[g.f+g.low+3:] = bytes([7])*(length-g.f-g.low-3)
        else:
            w[g.f+2:g.f+g.low+3] = bytes([7])*(g.low+1)
        waves.append(w)
    waves.extend(sinks)
    require(len(waves) == len(wires) and last < length, "Insufficient clocks or pins")

    def low(line, t):
        return any((waves[d.chip][t-d.delay] >> d.pin) & 1 for d in line)

    for t in range(min(ready), last+1):
        for j, g in enumerate(cells):
            if t < ready[j] or len(events[j]) >= g.cells:
                continue
            x, y = wires[tx+j]
            if low(y, t) or low(x, t) != (g.match == 2):
                continue
            events[j].append(t)
            ready[j] = t+g.stride
            s = t+g.out
            final = len(events[j]) == g.cells
            width = (length-s if g.opens else 1) if final else g.low+1
            waves[tx+j][s:s+width] = bytes([0 if g.opens else 7])*width
    for j, g in enumerate(cells):
        require(len(events[j]) == g.cells and events[j][-1]+g.out < length,
                f"Undrained detector {j}")
        stops.append(events[j][-1]+g.out)
    replies = tuple(None if offset is None else
                    binary(low(wires[i][0], offset+period*j) for j in range(symbols))
                    for i, offset in enumerate(samples))
    return waves, events, stops, replies


def check(runner, name, ports, wires, hosts, samples, period, symbols, waves, stops, replies,
          *, send_counts=None):
    """None marks a transmit-only source. Devices after the sources simply wait."""
    length = max(h.end for h in hosts)
    traces, logs, report = bank.execute(runner, name, ports, wires, hosts, length, joined=True)
    observed = []
    for i, (trace, log, wave, stop) in enumerate(zip(traces, logs, waves, stops, strict=True)):
        inspect(log)
        require(all(q.valid and q.code == Code.ACCEPTED for q in log), "Transaction failure")
        levels = trace.column(16, before=True)
        if levels != wave:
            t = next(j for j in range(length) if levels[j] != wave[j])
            raise RuntimeError(f"Chip {i} drive at {t} is {levels[t]}, predicted {wave[t]}")
        require(trace.stops() == [stop], f"Chip {i} completion {trace.stops()}, predicted {stop}")
        if i >= len(samples):
            bank.receipt(log, TAG)
            continue
        if samples[i] is None:
            require(send_counts is not None and send_counts[i] > 0, "Missing transmit count")
            bank.receipt(log, TAG, send_counts[i])
            observed.append(None)
            continue
        reply = export(log, symbols)
        require(reply == binary(b & 1 for b in trace.column(19)[samples[i]:samples[i]+period*symbols:period]),
                f"Chip {i} sample phase")
        observed.append(binary(b == "0" for b in reply))
    require(tuple(observed) == replies, "Different returned bits")
    report.update(stops=stops, live=observed, wall=length+max(report["boot"]),
                  commands=sum(1+len(im.words)+len(q) for im, q in zip(ports, logs, strict=True)))
    return report
