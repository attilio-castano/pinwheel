"""Cold hosts, stalls, one RX bit on every listener, and deliberate failures."""
from dataclasses import asdict
from hashlib import sha256

from streaming_transport import Code, Opcode
from streaming_wire_cases import require

from . import bank
from .bank import Tap
from .compatibility import Roles
from .final_pins import distributed, match
from .final_veto import word
from .vote import BOOT, CLOSE, Vote
from .window import Window
from .window_pins import staggered


def wiring(w):
    result = []
    for i, delays in enumerate(w.delays):
        d = tuple(Tap(3*j+a, a//2, delay) for j, delay in enumerate(delays) for a in (0, 2))
        y = (Tap(3*i, 2), Tap(3*i+1, 0), Tap(3*i+1, 2))
        result.extend([((), ()), ((), ()), (d, y)])
    return tuple(result)


def script(plans, base, tag, w, v, roles, premature):
    k = roles.width
    for i, row in enumerate(roles.items):
        start = base+w.phases[i]
        o, n, a = plans[3*i:3*i+3]
        bank.launch([o, n], [k, k], start)
        bank.launch([a], [1], start+v.launch)
        for p, digit in [(o, "2"), (n, "0")]:
            bank.supply(p, tag, start, word(row, digit), 4)
            bank.close(p, tag, start+v.sample(k)+4)
        a.add(start+v.credit(k)-92, Opcode.EXCHANGE64, tag=tag, data=1 << 63)
        bank.close(a, tag, a.end, 1, offset=1)
        if premature:
            # Recover the retained bit after the bad ACK and refused RELEASE.
            bank.close(a, tag, a.end, 1, offset=1)
    stop = max(p.end for p in plans)
    require(stop == base+max(w.phases)+v.elapsed(k)+int(premature)*CLOSE, "Host cost")
    return stop


def inspect(traces, logs, base, tag, roles, wave, expected, stop, premature):
    rx = []
    for i, (tr, log) in enumerate(zip(traces, logs, strict=True)):
        padding = stop-base-len(wave.drives[i])
        require(padding >= 0, "Unobserved suffix")
        match(i, "drive", tr.column(16, True)[base:stop], wave.drives[i]+bytes(padding))
        match(i, "input", tr.column(19)[base:stop], wave.raw[i]+bytes([3])*padding)
        done = [t-base for t in tr.stops() if base <= t < stop]
        require(done == [wave.stopped[i]], "Wrong stop time")
        replies = [q for q in log if q.tag == tag]
        if i%3 != 2:
            bank.receipt(replies, tag, roles.width)
            continue
        if premature:
            require(len(replies) == 8 and replies[2].code == Code.ACCEPTED
                    and replies[2].busy and not replies[2].rx_valid
                    and all(r.code == Code.REJECTED and r.retained for r in replies[3:5]),
                    "Missing premature read, refused ACK or refused RELEASE")
            replies = replies[:2]+replies[5:]
        rx.append(bank.receipt(replies, tag, 1, 1))
    require("".join(rx) == expected, "Wrong host result")
    return dict(items=roles.items, base=base, tag=tag, expected=roles.answer(),
                hits=wave.hits, stopped=wave.stopped, rx=rx, elapsed=stop-base,
                line_sha256=sha256(wave.line).hexdigest())


def run(runner, name, w, cases, v=Vote(), *, wrong=None, premature=False):
    plans = bank.plans(images := v.programs(w.r))
    require(not premature or len(cases) == 1, "Use a separate test for the refused ACK")
    jobs, base = [], 0
    for j, roles in enumerate(cases):
        tag = 65537+j
        pair = v.predict(w, roles) if wrong is None else v.ticks(w, roles)
        if wrong is not None:
            require(wrong == pair[1] != str(int(roles.answer()))*w.r, "Missed predicted failure")
        stop = script(plans, base, tag, w, v, roles, premature)
        jobs.append((base, tag, roles, *pair, stop, premature))
        base = stop
    refused = [(3*i+2, j) for i in range(w.r) for j in (3, 4)] if premature else []
    pts, logs, report = bank.execute(runner, name, images, wiring(w), plans, base,
                                     joined=True, refused=refused)
    require(set(report["boot"]) == {BOOT}, "Changed installation cost")
    report.update(cases=[inspect(pts, logs, *job) for job in jobs], vote=asdict(v),
                  window=asdict(w), wall=base+BOOT, premature=premature,
                  commands=sum(len(q)+4 for q in logs))
    return report


ALIGNED = Window(1, (0, 0), ((0, 0), (0, 0)))
LEAD = Window(1, (1, 0), ((0, 0), (0, 0)))
LAG = Window(1, (0, 0), ((0, 1), (0, 0)))


def votes(runner):
    cases = [Roles(items) for items in [("0", "2"), ("1", "0"), ("1", "1"), ("0", "0"),
                                       ("000", "122"), ("020", "202"), ("1"*64, "0"*64),
                                       ("2"*64+"1", "0"*65), ("2"*130, "0"*130)]]
    return [run(runner, "vote-duplex", ALIGNED, cases),
            run(runner, "vote-lag", LAG, cases),
            run(runner, "vote-lead", LEAD, cases[:4], Vote(1))]


def vote_controls(runner):
    clear = [Roles(("1", "1"))]
    return [run(runner, "vote-start", ALIGNED, clear, Vote(launch=1), wrong="00"),
            run(runner, "vote-strobe", LEAD, clear, Vote(1, strobe_extra=1), wrong="01"),
            run(runner, "vote-credit", LAG, [Roles(("1", "0"))], Vote(1, post_extra=1), wrong="10"),
            run(runner, "vote-ack", ALIGNED, [Roles(("1"*65, "1"*65))],
                Vote(121, post_extra=-1), premature=True)]


def vote_large(runner):
    report = run(runner, "vote-distributed", staggered(), [distributed()])
    require(report["wall"] == 18484 and report["commands"] == 4619
            and report["cases"][0]["rx"] == ["0"]*31, "Large vote budget or result")
    return [report]
