"""A record for future queries. Two contributors and an independent receiver
use identical installed words. All three keep the same products.
"""
from itertools import product

from streaming_ready_compile import Cell, Instruction, lower
from streaming_transport import bits_left, Code, Opcode
from streaming_wire_cases import require

from . import bank
from .counting import BOOT, BEGIN
from .final_pins import match
from .programs import bits, binary, HALT
from .triangles import literal, cyclic, count


def image(direct):
    # Direct samples the current bit. The short cell samples the previous one.
    cell = Cell(low_cycles=4 if direct else 1, transmit=True, receive=True, tx_enable_mode=True)
    return lower([Instruction("stream", cell), HALT])


def code(leg, role, direct):
    require(role in (1, 2) and 1 <= len(leg) <= 9 and all(len(m) == 4 for m in leg),
            "Supply one side of up to nine binary 2 by 2 products")
    enc = literal if direct else cyclic
    return "".join(enc(m, role) for m in leg)+("" if direct else "1")


def recover(record, direct):
    """Read off the four entries of BC from the unmasked record."""
    if direct:
        require(len(record) == 8, "Expected eight products")
        return binary(record[i] != record[i+1] for i in (0, 4, 2, 6))
    require(len(record) == 7, "Expected seven products")
    a, b, c, d, e, f, g = bits(record)
    x = d ^ g
    y, z = b ^ x, c ^ x
    return binary((a ^ g, z ^ f, y ^ e, y ^ c))


def ask(a, bc):
    """Read tr(A BC) over GF(2) without another message."""
    dual = bc[0]+bc[2]+bc[1]+bc[3]
    return sum(u == v == "1" for u, v in zip(a, dual, strict=True)) % 2


def schedule(plan, tag, start, word):
    """A 72-bit batch piggybacks the last offer on the first RX read."""
    n = len(word)
    bank.launch([plan], [n], start)
    plan.add(plan.end, Opcode.EXCHANGE64, tag=tag, data=bits_left(bits(word[:64])))
    for j in range(0, n, 32):
        if j == 0 and n > 64:
            plan.add(plan.end, Opcode.EXCHANGE32, tag=tag, tx_offset=64,
                     data=bits_left(bits(word[64:])))
        else:
            plan.add(plan.end, Opcode.EXCHANGE0, tag=tag, tx_offset=n, rx_ack=j)
    plan.add(plan.end, Opcode.EXCHANGE0, tag=tag, tx_offset=n, rx_ack=n)
    plan.add(plan.end, Opcode.RELEASE, tag=tag)
    return plan.end


def receipt(log, tag, n):
    if n <= 64:
        return bank.receipt(log, tag, n, n)
    require(n == 72 and len(log) == 7 and all(
        q.valid and q.code == Code.ACCEPTED and q.tag == tag for q in log), "Replies")
    require([q.tx_accepted for q in log[1:-1]] == [64, 72, 72, 72, 72] and
            [q.rx_valid for q in log[1:-1]] == [0, 32, 32, 8, 0] and
            [q.rx_start for q in log[2:-1]] == [0, 32, 64, 72], "Duplex split")
    require([q.busy for q in log] == [True]*3+[False]*4 and
            all(q.retained for q in log[3:-1]) and not log[-1].retained, "Release")
    return binary(b for q in log[2:-2] for b in q.rx_bits)


def inspect(pts, logs, tag, base, stop, pairs, words, direct, late):
    n, p = len(words[0]), 6 if direct else 3
    joint = binary("0" not in col for col in zip(*words, strict=True))
    expected = joint if direct else "1"+joint[:-1]
    answers = []
    for i, (pt, log, word) in enumerate(zip(pts, logs, words, strict=True)):
        active = bytes(int(bit == "0" and j != 0) for bit in word for j in range(p))
        match(i, "drive", pt.column(16, True)[base:stop],
              bytes(BEGIN)+active+bytes(stop-base-BEGIN-len(active)))
        require([j-base for j in pt.stops() if base <= j < stop] == [BEGIN+p*n],
                "Unexpected stall or early stop")
        raw = receipt([q for q in log if q.tag == tag], tag, n)
        require(raw == ("1"*n if late and i == 2 else expected), "Wrong record")
        width = 8 if direct else 7
        values = [recover(raw[j:j+width], direct) for j in range(int(not direct), n, width)]
        correct = all(ask(a, bc) == count((a, b, c)) % 2
                      for bc, (b, c) in zip(values, pairs, strict=True)
                      for a in ("".join(t) for t in product("01", repeat=4)))
        require(correct == (not late or i != 2), "Unexpected answer for a later query")
        answers.append(dict(raw=raw, products=values, correct=correct))
    return dict(pairs=pairs, answers=answers, elapsed=stop-base, stopped=BEGIN+p*n,
                tag=tag, n=n, words=words)


def run(runner, name, batches, *, direct=False, late=False):
    images = (image(direct),)*3
    plans = bank.plans(images)
    delays = ((0, 1, 0), (1, 0, 0), (2, 2, 0) if late else (1, 1, 0))
    wires = [(tuple(bank.Tap(j, 0, d) for j, d in enumerate(row)), ()) for row in delays]
    jobs, base = [], 0
    for j, pairs in enumerate(batches):
        tag = 65537+j
        b, c = zip(*pairs, strict=True)
        u, v = code(b, 1, direct), code(c, 2, direct)
        words = (u, v, "1"*len(u))
        ends = {schedule(p, tag, base, w) for p, w in zip(plans, words, strict=True)}
        require(len(ends) == 1, "Need synchronized hosts")
        stop = ends.pop()
        jobs.append((tag, base, stop, pairs, words, direct, late))
        base = stop
    pts, logs, report = bank.execute(runner, name, images, wires, plans, base, joined=True)
    require(set(report["boot"]) == {BOOT}, "Changed installation")
    report.update(cases=[inspect(pts, logs, *job) for job in jobs], delays=delays,
                  direct=direct, wall=BOOT+base, commands=sum(len(q)+3 for q in logs))
    return report


def matrix(runner):
    first = [("1001", "1001")]
    nine = [(f"{(i*5+1)%16:04b}", f"{(i*3+2)%16:04b}") for i in range(9)]
    cases = [first, nine[:4], nine]
    packed = run(runner, "product-seven", cases)
    direct = run(runner, "product-eight", cases, direct=True)
    for report, clocks in ((packed, 1482), (direct, 1730)):
        require([c["elapsed"] for c in report["cases"]] == [1234, 1234, clocks], "Host cost")
    return [packed, direct, run(runner, "product-late", [first], late=True)]
