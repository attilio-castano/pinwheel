"""Write a network of first-free events and read one active-low equality bit.

    a, b = Date("a", 3), Date("b", 3)
    primary = first_free(a, b)
    backup = first_free(primary, a, b)
    program = probe(backup, at=3)
    job = program.load({"a": 2, "b": 0})

The images and all launch times are fixed before load. Inspect job.budget()
and nets(job.wires), then use collective.bench.observe(job) for connected RTL.
"""
from .flow_date_clock import Schedule, Timing
from .flow_date_install import compile_dates
from .flow_date_table import Specification
from .flow_dates import Date, first_free
from .slots import nets

__all__ = ["Date", "first_free", "probe", "nets", "Timing", "Specification"]


def probe(term, *, at, clock=Timing()):
    """Lower an equality test. All START frames finish before the first pulse."""
    return compile_dates(Schedule(clock.layout(term), at, clock, preload=True))
