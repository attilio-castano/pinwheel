"""Ideal digital wires between independent Icarus processes at the public pin cut."""

from contextlib import ExitStack, contextmanager
from dataclasses import dataclass

from pad_io import PadDrive
from streaming_8x4_bringup import DEPTH
from streaming_ready_transport import ReadyHost
from streaming_rtl import QuadRTL
from streaming_transport import QuadTransport
from streaming_wire_cases import EdgeTrace, require

IDLE = dict(csn=1, sck=0, mosi=0)


def open_drain(pads, mask):
    """A set bit in mask selects a shared line with a pull-up."""
    levels = mask
    for pad in pads:
        require(not (pad.levels & pad.enabled & mask), "Strong high on open-drain line")
        levels &= ~pad.enabled
    return levels


def shared_pair(time, pads):
    return (open_drain(pads, 3),) * len(pads)


class Network:
    """At a time shared by multiple clocks, everyone samples the SAME pre-edge state.

    A resolver sees just outputs and enables, and supplies a two-bit input per
    chip. Time is an integer in common units. No intermediate Python order may
    cause a read of a freshly clocked neighbor. An isolated chip can be armed
    before connection. Its sampler history must be considered at the join.
    """

    def __init__(self, chips, resolve=shared_pair, *, periods=None, phases=None):
        self.chips = tuple(chips)
        n = len(self.chips)
        self.periods = (1,) * n if periods is None else tuple(periods)
        self.edges = [0] * n if phases is None else list(phases)
        require(n and len(self.edges) == len(self.periods) == n, "One clock per chip")
        require(all(type(p) is int and p > 0 for p in self.periods), "Invalid period")
        require(all(type(q) is int and q >= 0 for q in self.edges), "Invalid phase")
        self.resolve = resolve
        self.changes = []
        self.completions = []
        self.time = None

    def step(self, target=None, pins=None, *, parallel=None, per_clock=None):
        if parallel is not None:
            require(target is None and pins is None and len(parallel) == len(self.chips)
                    and len(set(self.edges)) == 1, "Parallel inputs require a common edge")
        if per_clock is not None:
            require(target is None and pins is None and parallel is None and
                    len(per_clock) == len(self.chips), "Choose one host mode")
        t = self.time = min(self.edges)
        before = tuple(c.snapshot for c in self.chips)
        inputs = tuple(self.resolve(t, before))
        require(len(inputs) == len(before) and all(type(x) is int and 0 <= x < 4 for x in inputs),
                "Every chip needs exactly two resolved input bits")
        if not self.changes or self.changes[-1][1] != inputs:
            self.changes.append((t, inputs))
        result = [None]*len(self.chips) if parallel is not None or per_clock is not None else None
        for i, chip in enumerate(self.chips):
            if t != self.edges[i]:
                continue
            host = pins if i == target else IDLE
            if parallel is not None:
                host = parallel[i]
            if per_clock is not None:
                host = per_clock[i]
            reply = chip.tick(**host, drive=PadDrive(levels=inputs[i], enabled=3))
            require(reply["edge_inputs"] == inputs[i], "Sampled pin mismatch")
            if before[i].busy and not chip.snapshot.busy:
                self.completions.append((t, i))
            self.edges[i] += self.periods[i]
            if i == target:
                result = reply
            elif parallel is not None or per_clock is not None:
                result[i] = reply
        return result

    def settle(self, limit):
        for _ in range(limit):
            self.step()
            if not any(c.snapshot.busy for c in self.chips):
                return self.time
        raise TimeoutError(f"Network still busy after {limit} events, last transitions {self.changes[-5:]}")

    @contextmanager
    def connect(self, hosts):
        """Run a transaction on any one host while all other chip clocks continue."""
        require(len(hosts) == len(self.chips) and
                all(h.transport.backend is c for h, c in zip(hosts, self.chips)), "Wrong host order")
        try:
            for i, h in enumerate(hosts):
                h.transport.backend = Port(self, i)
            yield
        finally:
            for h, chip in zip(hosts, self.chips):
                h.transport.backend = chip


@dataclass
class Port:
    bus: Network
    index: int

    @property
    def cycle(self):
        return self.bus.chips[self.index].cycle

    def tick(self, **pins):
        while True:
            reply = self.bus.step(self.index, pins)
            if reply is not None:
                return reply


@contextmanager
def instances(vvp, executable, out, count, *, scripted=False):
    """One public-port bridge, host session and unbroken binary trace per chip."""
    out.mkdir()
    with ExitStack() as files:
        traces = []
        with ExitStack() as runs:
            chips, hosts = [], []
            for i in range(count):
                trace = EdgeTrace(out / f"chip-{i}.bin")
                files.callback(trace.stream.close)
                traces.append(trace)
                chip = runs.enter_context(QuadRTL(vvp, executable, record_sink=trace))
                chips.append(chip)
                if not scripted:
                    host = ReadyHost(QuadTransport(chip), depth=DEPTH)
                    host.initialize()
                    hosts.append(host)
            report = {}
            yield chips, hosts, report
        report["traces"] = [trace.close() for trace in traces]
        if not scripted:
            report["transactions"] = [
                {op.name: num for op, num in h.transport.opcode_counts.items() if num} for h in hosts]


def finish(pending):
    """Demand a successful, completely drained host read and ordinary release."""
    result = pending.finish(max_exchanges=8)
    require(not result.terminal.fault and result.release is not None, "Owner did not release")
    return result.rx_bits
