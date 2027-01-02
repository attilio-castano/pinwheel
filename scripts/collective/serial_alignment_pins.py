"""One text source. The resident binary pattern is in the choice of taps."""
from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_transport import Code
from streaming_wire_cases import require

from . import alignment as al, alignment_pins as parallel, bank, serial_alignment as serial
from .alignment_pins import FIRST, STEP
from .booking_pins import script
from .feedback_pins import export
from .lanes import TAG, inspect
from .programs import HALT, binary


def images():
    source, relay = parallel.images()
    delay = Cell(low_cycles=4, high_cycles=1, low_enabled=2, high_enabled=1)
    worker = Cell(low_cycles=5, high_cycles=1, high_enabled=1)
    return source, lower([Instruction("stream", delay, Guard(3, 3)), HALT]), lower([
        Instruction("stream", worker, Guard(3, 2)), HALT]), relay


def network(pattern, count, words, swap):
    source, delay, worker, relay = images()
    m, total, r = len(pattern), len(words[0]), len(words)
    ports = [source]*r+[delay, worker, relay]*m
    plans = bank.plans(ports)
    bank.launch(plans[:r], [total]*r, 0)
    for k, word in enumerate(words):
        script(plans[k], word, STEP, True, overlap=True)
    pulse = (bank.Tap(0, 1),)
    bus = tuple(bank.Tap(k, 0) for k in range(r))
    wires = [((bank.Tap(len(ports)-1, 0),), ())]*r
    for i in range(m):
        d = r+3*i
        select = int(i > 0 and pattern[i-1] != pattern[i]) ^ int(swap == i)
        wires.extend([((bank.Tap(d-3, select),) if i else bus, pulse),
                      ((bank.Tap(d, 0),), (bank.Tap(d-1, 0),) if i else ()),
                      ((bank.Tap(d+1, 0),), pulse)])
        start = FIRST+STEP*(i+1)
        for j, offset in enumerate((-4, 0, 4)):
            host = plans[d+j]
            bank.launch([host], [total+1 if not j else count], start+offset-(96 if j else 95))
            end = serial.deadline(total, m) if not j else FIRST+STEP*total+8
            bank.close(host, TAG, end)
    return ports, plans, wires


def trial(runner, name, pattern, text, *, others=(), pad=None, swap=None):
    texts = (text, *others)
    m, n, r = len(pattern), len(text), len(texts)
    words = [serial.plan(pattern, x, pad) for x in texts]
    text = serial.joint(pattern, texts)
    word = serial.plan(pattern, text, pad)
    ports, hosts, wires = network(pattern, n+1, words, swap)
    length = max(host.end for host in hosts)
    waves, events, observed, predicted = serial.predict(pattern, text, word, length, swap=swap)
    waves[:1] = [parallel.tx_drive(FIRST, x, length) for x in words]
    traces, logs, result = bank.execute(runner, name, ports, wires, hosts, length, joined=True)
    total = len(word)
    stops = [FIRST+STEP*total-3]*r+[hits[-1]+4 for hits in events]
    for k, (tr, log, wave, stop) in enumerate(zip(traces, logs, waves, stops, strict=True)):
        inspect(log)
        require(all(r.valid and r.code == Code.ACCEPTED for r in log), "Bad transaction")
        if k >= r:
            bank.receipt(log, TAG)
        require(tr.stops() == [stop], f"Unexpected completion on chip {k}")
        actual = tr.column(16, before=True)
        if actual != wave:
            t = next(t for t, (a, b) in enumerate(zip(actual, wave, strict=True)) if a != b)
            raise RuntimeError(f"Chip {k} clock {t} enables {actual[t]}, expected {wave[t]}")
    reply = export(logs[0], total)
    require(reply == predicted and all(export(log, total) == reply for log in logs[:r]), "Wrong capture")
    rises = binary(x == "0" for x in reply[m+1:m+1+n])
    effective = pattern if swap is None else pattern[:swap]+binary(b == "0" for b in pattern[swap:])
    optimum = al.optimum(al.equality(effective, text))
    true_score = al.optimum(al.equality(pattern, text))[-1][-1]
    require(optimum == al.scores(observed), "Wrong prefix optimum")
    require((optimum[-1][-1] == true_score) == (swap is None), "Undetected wrong tap")
    require(rises == observed[-1], "RX does not give the prefix optima")
    require(observed == tuple(binary(raw & 1 for raw in
                                      tr.column(16, before=True)[FIRST+8*(i+2):FIRST+8*(i+2+n):8])
                              for i, tr in enumerate(traces[r+2::3])), "Wrong relay output")
    result.update(pattern=pattern, effective=effective, texts=texts, text=text, bits=total,
                  tx=words, rx=reply,
                  swap=swap, rises=rises, prefixes=optimum[-1], score=optimum[-1][-1],
                  intended=true_score, stop=stops, matches=events, first=FIRST+8*(m+1)+1,
                  sample=FIRST+8*(m+n)+1, wall=length+max(result["boot"]),
                  commands=sum(1+len(im.words)+len(q) for im, q in zip(ports, logs, strict=True)))
    return result

def serial_lcs(runner):
    party, left, right = "1010010110100101", "010010", "110001100"
    views = tuple(binary(x == "1" or j % 3 != k for j, x in enumerate(party)) for k in range(3))
    return [
        trial(runner, "serial-first", left, right),
        trial(runner, "serial-padding", left, right, pad="1"*13),
        trial(runner, "serial-cross", left, right, swap=2),
        trial(runner, "serial-opposite", "1"*8, "0"*64),
        trial(runner, "serial-straight", "1"*8, "1"*64),
        trial(runner, "serial-flips", "01"*5, "10"*21),
        trial(runner, "serial-joint", party, views[0], others=views[1:]),
    ]


def serial_long(runner):
    # Only the last few bits make the last two rises possible.
    return [trial(runner, "serial-long", "11100010", "1"*1019+"00010")]
