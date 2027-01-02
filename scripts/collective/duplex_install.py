"""A fixed installation independent of guard answers and completion dates.

One script per host port, measured in its own clocks. Only the two
port families advance at different rates. See collective-language.md.
"""

from dataclasses import dataclass

from streaming_wire_cases import require

from . import bank
from .contacts import Every, Script
from .duplex import Tape
from .feedback_pins import START
from .slots import ACCEPT, TAG, Tap

ORIGIN = 350
OPEN = ((), ())


@dataclass(frozen=True)
class Installation:
    tape: Tape
    images: tuple
    wires: tuple
    plans: tuple
    periods: tuple
    length: int
    words: tuple
    times: tuple

    @property
    def table_start(self):
        return ORIGIN+self.tape.period+6

    @property
    def release(self):
        return ORIGIN+self.tape.close

    @property
    def frames(self):
        return [[(j, req.packet) for j, req, _ in p.frames] for p in self.plans]

    def price(self):
        """Legacy measurement names. Service sums local transaction clocks, excluding idle."""
        cold = {bank.cold_size(im.words) for im in self.images}
        require(cold == {736}, "Expected two words plus COMMIT")
        ports = len(self.plans)
        return dict(nets=self.tape.teams+5, rx_bits=1,
                    tx_bits=sum(map(len, self.words))+len(self.tape.table),
                    wall_fast=2*736+self.length, wall=736+self.length//2,
                    service=735*ports+sum(n for p in self.plans for _, _, n in p.frames),
                    commands=sum(3+len(p.frames) for p in self.plans))

    def budget(self):
        """Expose the split by clock domain, upload traffic and edge count before replay."""
        local = [735+sum(n for _, _, n in p.frames) for p in self.plans]
        domains = tuple(zip(local, self.periods, strict=True))
        return dict(self.price(), sites=self.tape.teams, active=self.tape.active,
                    devices=len(local), fast_ports=self.periods.count(1),
                    slow_ports=self.periods.count(2), words=sum(len(i.words) for i in self.images),
                    boot_commands=3*len(local), boot_service=735*len(local),
                    release=self.release, service_fast_ports=sum(n for n, k in domains if k == 1),
                    service_slow_ports=sum(n for n, k in domains if k == 2),
                    edges=sum(736+self.length//k for k in self.periods))


def detector():
    """A private hold ends at its first double sink. The next step
    may hold here again, or use the resulting date on a different pad.
    """
    return Every(12, at=10, drive=("0", ""), until="00")


def scripts(teams):
    """A TX port for each site and three strobes, followed by the listeners."""
    data = Every(4, at=1, send=0, drain=True)
    gate = Every(4, at=1, send=0, drain=True, drive=("0", "-0"))
    send = Script(data, idle="0")
    answer = Script(Every(4, at=2, drive=("0", ""), until="11"))
    measure = Script(Every(4, at=2, drive=("", "0"), until="11"), idle="-0")
    read = Script(Every(4, at=2, until="-0", sample=0))
    return ((send,)*teams + (Script(gate), send, Script(gate)) +
            (answer,)*teams + (Script(detector()),)*teams + (measure, Script(data), read))


def install(c, *, y_delay=0, x_delay=0, marker_lag=0, table_lag=0):
    """Compile a split tape to images, taps, fixed requests and the common end tick."""
    q, n, t = c.teams, c.active, c.period
    # Port order matters for checking a single edited data bit.
    words = [c.private(i) for i in range(q)]+[c.strobe, c.marker, c.measure]
    images = tuple(s.compile() for s in scripts(q))
    times = [2*ORIGIN+2*(i == q+1) for i in range(q+3)]
    lengths = list(map(len, words))
    base = len(words)
    meter = base+2*q
    lengths += [n+1]*(2*q+1)+[len(c.table), 1]
    periods = (1,)*base+(2,)*(2*q+3)
    bus = (Tap(q+1, 0),)+tuple(Tap(base+i, 0) for i in range(q))
    local = [(Tap(i, 0, y_delay), Tap(base+q+i, 0)) for i in range(q)]
    wires = [OPEN]*base+[(y, (Tap(q, 0),)) for y in local]+[(y, bus) for y in local]
    wires += [(bus, (Tap(q+2, 0, x_delay),)), OPEN,
              ((Tap(meter+1, 0, 2*table_lag),), (Tap(meter, 1, 2*marker_lag),))]
    plans = bank.plans(images)
    bank.launch(plans[:-1], lengths[:-1], 0)
    bank.launch(plans[-1:], [1], ORIGIN+1-ACCEPT)
    for plan, word, start in zip(plans[:base], words, times, strict=True):
        bank.supply(plan, TAG, 0, word, 4, skew=start-START)
    at = ORIGIN+t+6
    bank.supply(plans[-2], TAG, 0, c.table, 4, skew=at-START)
    release = ORIGIN+c.close
    for i, plan in enumerate(plans):
        bank.close(plan, TAG, 2*release//periods[i], int(i == len(plans)-1))
    length = max(p.end*k for p, k in zip(plans, periods, strict=True))
    length += length % 2
    return Installation(c, images, tuple(wires), tuple(plans), periods, length,
                        tuple(words), tuple(times))
