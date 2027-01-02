"""Three lowerings of a Flow handoff. No choices are evaluated here.

    job = forward(providers(a, b))
    crew = Directory(3, rows).choose(job)
    program = crew, *query(4, q)
    network = install(*program, layout="quiet")

flow    uses both handoffs as given, with the usual fixed service
public  assumes the directory and query are available together
quiet   gives each requester a START count, each column its own image

The last two optimizations accept exactly the syntax below. Rebuild the
entire syntax tree to avoid silently discarding a listener, expiry, time
window, sentinel, policy, or prior handoff when specializing.
"""
from streaming_wire_cases import require

from . import flow_return_install, quiet
from .flow import Program, Pulse
from .flow_date_cases import forward, last
from .flow_return import Directory, Handoff, query
from .showcase import providers


def source(a, b, q, book):
    job = forward(providers(a, b))
    return book.choose(job), *query(4, q)


def unpack(crew, p, policy):
    require(isinstance(crew, Handoff) and isinstance(crew.prior, Handoff)
            and isinstance(p, Program), "Need two handoffs and a reader")
    bids = crew.prior.source.program.slots
    rows = crew.source.program.slots[:7]
    require(len(bids) == 7 and len(rows) == 7 and len(p.slots) == 4 and
            isinstance(bids[0], Pulse) and bids[0].a and bids[0].b and
            all(isinstance(op, Pulse) and op.b for op in rows) and
            all(isinstance(op, Pulse) and op.a for op in p.slots), "Expected the six-job layout")
    # Read the literals of the two loads, seven rows and final four slots.
    # This is a syntax match. Even the bits of unselected rows survive.
    a = 63 ^ (bids[0].a.listeners & 63)
    b = 63 ^ ((bids[0].b.listeners >> 6) & 63)
    book = Directory(3, tuple(7 ^ (op.b.listeners & 7) for op in rows))
    q = sum((op.a.speakers & 1) << i for i, op in enumerate(p.slots))
    require((crew, p, policy) == source(a, b, q, book),
            "Unrecognized handoff program. Keep this program on the general Flow installer.")
    return a, b, q, book


def install(crew, p, policy, layout="quiet", *, lag=None):
    require(layout in ("quiet", "flow", "public"), "Unknown repair layout")
    require(lag is None or layout == "quiet", "Tap overrides apply to the quiet layout")
    if layout == "flow":
        return flow_return_install.install(crew, p, policy, last(crew, 0))
    a, b, q, book = unpack(crew, p, policy)
    if layout == "public":
        job = crew.prior
        return flow_return_install.install(job, *query(7, book.specialize(q)), last(job, 0))
    return quiet.install(a, b, q, book, lag=2 if lag is None else lag)
