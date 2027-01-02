"""Compare date programs through real packet scripts, including wrong answers."""
from dataclasses import replace

from streaming_transport import Opcode, decode_request, decode_response
from streaming_wire_cases import require

from . import flow_date_cases as demos
from .flow_date_clock import Schedule
from .flow_date_pins import trial
from .flow_dates import Date, arrange, first_free
from .flow_return import Window, query
from .flow_return_install import Delays
from .flow_return_pins import trial as chain


def paired(a, b, field, mask, owner=None):
    """Check constant equipment, service, host timing and all except one request bit."""
    for key in ("programs", "boot", "commands", "service", "wall", "nets", "release",
                "tx_bits", "rx_bits", "rx_port", "periods", "shifts"):
        require(a[key] == b[key], f"Different {key}")
    changes = []
    for i, (u, v) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        for (t, x), (s, y) in zip(u, v, strict=True):
            require(t == s, "Data-dependent service")
            if x != y:
                left, right = map(decode_request, (x, y))
                require(left.opcode == right.opcode == field and left.logical ^ right.logical == mask,
                        f"Unexpected change on {i}")
                changes.append(i)
    require(len(changes) == 1 and (owner is None or changes == [owner]), f"Changed chips {changes}")
    replies = []
    for i, (u, v) in enumerate(zip(a["packets"], b["packets"], strict=True)):
        for j, (x, y) in enumerate(zip(u, v, strict=True)):
            if x != y:
                left, right = (decode_response(int(k, 16)) for k in (x, y))
                require(left.rx_valid == 1 and replace(left, data=1-left.data) == right,
                        "Unexpected returned information")
                replies.append((i, j))
    require(replies == [(a["rx_port"], 1)], f"Unexpected changed RX positions {replies}")


def date_sources(runner):
    out = []
    s = demos.permutation().quiet()
    a, b = [trial(runner, f"offer-{i}", s, demos.offers(i), demos.full(s)) for i in (0, 1)]
    paired(a, b, Opcode.START, 4 << 96)
    require([q["logical"][-1] for q in (a, b)] == [64, 2], "Missed duplicate")
    out.extend((a, b))
    s = demos.colors().quiet()
    a, b = [trial(runner, f"color-{i}", s, {"x": 0, "y": i}, demos.full(s)) for i in (1, 2)]
    paired(a, b, Opcode.START, 1 << 96)
    require([q["logical"][-1] for q in (a, b)] == [2, 1], "Wrong color")
    out.extend((a, b))
    require(all(q["tx_bits"] == 0 and q["last_start_end"] == 245 and
                min(q["starts"]) > 245 for q in out), "Host still running")

    d, s = demos.table()
    for (k,), y in d.rows:
        v = trial(runner, f"table-{k}", s, {"channel": k}, demos.full(s))
        require(v["logical"][-1] == y+d.minimum(), "Incorrect shifted table")
        out.append(v)
    return out


def date_exits(runner):
    out = []
    for y in (0, 1):
        for x in (0, 1):
            src, s = demos.equal(x, y)
            v = trial(runner, f"equal-{x}-{y}", s, {}, demos.full(s), source=src)
            require(v["answer"] == x ^ y, "Equality")
            out.append(v)
    for bit in (0, 1):
        src, s = demos.exact(bit)
        v = trial(runner, f"cover-{bit}", s, {}, demos.full(s), source=src)
        require(v["answer"] == 1-bit, "Coverage")
        out.append(v)
    paired(*out[-2:], Opcode.EXCHANGE64, 1 << 61, 2)
    return out


def date_controls(runner):
    a, b = Date("a", 1), Date("b", 1)
    s = Schedule(arrange(first_free(a, b)), 2)
    late = {k: 6 for k in s.edges if s.units[k[0]].term == b}
    out = [trial(runner, "seam", s, {"a": 0, "b": 1}, late, wrong=True)]
    s = Schedule(arrange(a), 1)
    out.append(trial(runner, "last", s, {"a": 0}, {(0, 0): 7}, wrong=True))
    s, late = demos.overlong()
    out.append(trial(runner, "climb", s, {"start": 0}, late, wrong=True))
    return out


def return_jobs(runner):
    out = []
    for keep in (False, True):
        pair = []
        for bit in (0, 1):
            crew, reader = demos.duty(bit, keep=keep)
            v = chain(runner, f"duty-{int(keep)}-{bit}", crew, reader,
                      demos.last(crew, int(keep)))
            require(v["choices"] == ((4, 2) if bit else (2, 1))
                    and v["answer"] == 1-bit, "Wrong job or crew")
            pair.append(v)
        paired(*pair, Opcode.EXCHANGE64, 1 << 61, 2)
        out.extend(pair)
    return out


def return_controls(runner):
    p, reader = demos.unused()
    out = [chain(runner, "covered", p, reader)]
    for name, shift in [("data", Delays((9, 0))), ("vote", Delays((), 0, 2))]:
        out.append(chain(runner, name, p, reader, (shift,), wrong=True))
    job = demos.forward(demos.shifts(0), window=Window(11, 17))
    lag = Delays((6,)*len(job.source.bindings))
    out.append(chain(runner, "wide", job, query(job.rows, 4), (lag,)))
    return out
