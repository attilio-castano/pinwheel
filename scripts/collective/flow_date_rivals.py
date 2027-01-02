"""One-bus comparator for the repair example, with the same private owners.

After observing all gaps, elect the first gap on A. Each crew can set its
own response to each possible address. No calculation of addresses during
installation. Elect the first remaining crew on A, including fallback.
Only the requested crew is sampled. Set narrow=True to stop there.
"""
from streaming_wire_cases import require

from .duplex_install import install
from .duplex_raw import simulate
from .flow import A, Program, Slot, Vote, natural
from .flow_register import mask
from .flow_return import Directory, query, Handoff
from .flow_return_install import install as join


def later(n, k):
    return mask(n) ^ mask(k+1)


def single(pair, book, index, *, narrow=False):
    require(natural(index) and index <= book.crews and len(book.eligible) == pair.n+1,
            "Unknown address or crew")
    first = pair.missing()
    jobs = pair.n+1
    crews = index+1 if narrow else book.crews+1
    base = first.sites-pair.n
    row = base+jobs
    slots = list(first.slots)
    for j, m in enumerate(book.eligible):
        turn = 1 << (base+j)
        absent = mask(crews) & ~(m | 1 << book.crews)
        listeners = (later(jobs, j) << base) | (absent << row)
        slots.append(Slot(Vote(turn, listeners)))
    for i in range(crews):
        slots.append(Slot(Vote(1 << (row+i), later(crews, i) << row), sample=A if i == index else 0))
    return Program(row+crews, tuple(slots)), "01"


def check(pair, book, index):
    source, skip = pair.gap()
    link = book.choose(Handoff(source, pair.n+1, skip))
    j, i = link.choices()
    for narrow in (False, True):
        p, policy = single(pair, book, index, narrow=narrow)
        t = p.split(policy)
        trace = simulate(t)
        r = p.check(t, trace, policy)
        votes = r.votes
        row = pair.n+1
        require(votes[row:2*row] == tuple(int(k == j) for k in range(row)) and
                votes[2*row:] == tuple(int(k == i) for k in range(len(votes)-2*row))
                and trace.answer == (index == i), "Joined and separate answers differ")
    return link


if __name__ == "__main__":
    from .flow_date_cases import shifts
    d = Directory(3, (3, 0, 6, 7, 4, 2, 0))
    for x in range(2):
        pair = shifts(x)
        link = check(pair, d, 1)
        print(x, "relay", join(link, *query(link.rows, 2)).budget())
        for short in (False, True):
            p, policy = single(pair, d, 1, narrow=short)
            print(x, "single", short, install(p.split(policy)).budget())
