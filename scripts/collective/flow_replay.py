"""Cross-check split TX tapes with Lean, then optionally replay all raw clocks.

Run from the root with PYTHONPATH=scripts python3.12 -B -m collective.flow_replay.
Requests contain just a compiler name, dimensions, input, output bit and
function table. Check entire strings, including all public padding.
"""
from collections import Counter
from dataclasses import asdict, dataclass
from hashlib import sha256
from itertools import product
import json
import os
from random import Random
import subprocess
import sys
from time import perf_counter

from streaming_wire_cases import require

from . import duplex_raw, flow_core, flow_four
from .correspondence import ROOT
from .flow import Holds, natural
from .flow_binary import Binary, Clock
from .flow_inplace import in_place
from .flow_logic import Bank
from .flow_register import Layout, mask, validate
from .flow_rows import DOUBLE, DUO, TRIO, Rows

ROWS = dict(trio=TRIO, duo=DUO, double=DOUBLE)
LOW = ("binary", "clock", "fixed")
FAMILIES = ("slice", "inplace", "core", "four", *ROWS, *LOW)
SHARED = ("strobe", "marker", "measure", "table")
SCRIPT = ROOT / "scripts/CollectiveFlow.lean"


@dataclass(frozen=True)
class Spec:
    family: str
    n: int
    k: int
    x: int
    bit: int
    values: tuple

    def __post_init__(self):
        require(self.family in FAMILIES and natural(self.n) and 1 <= self.n <= 8 and
                natural(self.k) and self.k <= self.n and natural(self.x) and
                self.x.bit_length() <= self.n and natural(self.bit) and self.bit < self.n,
                "Bad request")
        validate(self.n, self.values)

    def build(self):
        n, k, x, bit, v = self.n, self.k, self.x, self.bit, self.values
        fam = self.family
        if fam == "slice":
            return Layout(n, k).program(x, [v], bit)
        if fam == "inplace":
            return Bank(n).program(x, in_place(n, v), bit)
        if fam in ("core", "four"):
            compiler = flow_core if fam == "core" else flow_four
            return compiler.program(n, x, [v], bit)
        if fam in ROWS:
            bank = Rows(n, ROWS[fam])
        else:
            bank = Binary(n) if fam == "binary" else Clock(n)
        body = bank.table(v, frames=bank.limit) if fam == "fixed" else bank.table(v)
        return bank.load(x) + body + bank.observe(1 << bit)

    @property
    def policy(self):
        return "10" if self.family in LOW else "01"

    def check(self, p):
        q = p.report()
        y = self.values[self.x]
        require(q.finish == Holds(mask(self.n) ^ y), f"Register mismatch {q.finish} vs {y}")
        require(p.questions == 1 and int(self.policy[q.count]) == (y >> self.bit & 1),
                "Sample mismatch")
        return p.split(self.policy)


def compare(tape, source):
    require(source.keys() == {"active", "locals", *SHARED} and
            source["active"] == tape.active and len(source["locals"]) == tape.teams,
            "Layout mismatch")

    def check(name, a, b):
        require(len(a) == len(b), f"{name} length Lean {len(a)} vs Python {len(b)}")
        if a != b:
            i = next(i for i in range(len(a)) if a[i] != b[i])
            raise RuntimeError(f"{name} TX cell {i} Lean {a[i]} vs Python {b[i]}")
        return len(a)

    return (sum(check(f"site {i}", s, tape.private(i)) for i, s in enumerate(source["locals"])) +
            sum(check(k, source[k], getattr(tape, k)) for k in SHARED))


def _json(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"))


def verify(specs, *, raw=False, functional=False, request=asdict):
    """Build the imports, then stream one high-level request at a time."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    deps = [line.split()[1] for line in SCRIPT.read_text().splitlines()
            if line.startswith("import Pinwheel.")]
    subprocess.run(["lake", "--no-cache", "build", *deps], env=env, cwd=ROOT, check=True,
                   timeout=300)
    counts, public, digest = Counter(), {}, sha256()
    cells = slots = checks = clocks = port_ticks = 0
    args = ["lake", "--no-cache", "env", "lean", "--run", str(SCRIPT)]
    if functional:
        args.append("--functional")
    with subprocess.Popen(args, cwd=ROOT, env=env, text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as job:
        for spec in specs:
            s = _json(request(spec))
            started = perf_counter()
            try:
                p = spec.build()
                tape = spec.check(p)
                job.stdin.write(s+"\n")
                job.stdin.flush()
                line = job.stdout.readline()
                if not line:
                    raise RuntimeError(f"Lean emitter stopped with status {job.wait(timeout=30)}")
                source = json.loads(line)
                cells += compare(tape, source)
                digest.update((s+"\n"+_json(source)+"\n").encode())
                if spec.family == "fixed":
                    shared = tuple(source[k] for k in SHARED)
                    require(public.setdefault(spec.n, shared) == shared, "Shared TX changed")
                tapes = perf_counter()
                if raw:
                    port_ticks += tape.close * (3*tape.teams+6)
                    require(port_ticks <= 50_000_000, "Partition the raw run")
                    p.check(tape, duplex_raw.simulate(tape), spec.policy)
                    clocks += tape.close
                slots += tape.active
                checks += 1
                counts[spec.family] += 1
                elapsed = perf_counter()-started
                if elapsed > 0.5 or checks % 100 == 0:
                    print(f"case {checks} {spec.family} n={spec.n} slots={tape.active} "
                          f"compile+check={tapes-started:.3f}s total={elapsed:.3f}s",
                          file=sys.stderr, flush=True)
            except Exception as e:
                raise RuntimeError(f"Case {checks} {s}") from e
        job.stdin.close()
        require(not job.stdout.read() and job.wait(timeout=30) == 0, "Lean stream failed")
    require(checks, "No inputs")
    return dict(cases=checks, families=dict(counts), slots=slots, cells=cells, raw_clocks=clocks,
                port_ticks=port_ticks, functional=functional, fixed_widths=sorted(public), sha256=digest.hexdigest())


def cases(batch):
    """Two exhaustive partitions, deterministic wider tables and raw-clock samples."""
    if batch in ("first", "second"):
        families = FAMILIES[:5] if batch == "first" else FAMILIES[5:]
        for n in (1, 2):
            m = 1 << n
            for j, v in enumerate(product(range(m), repeat=m)):
                for fam in families:
                    yield Spec(fam, n, j % (n+1), j % m, (j // m) % n, v)
    elif batch in ("varied", "raw"):
        rng = Random(375)
        for n in range(1 if batch == "raw" else 3, 5):
            m = 1 << n
            vs = [tuple(reversed(range(m))), tuple((3*j+1) % m for j in range(m))]
            if batch == "varied":
                vs.extend(tuple(rng.randrange(m) for _ in range(m)) for _ in range(18))
            for j, v in enumerate(vs):
                for fam in FAMILIES:
                    yield Spec(fam, n, j % (n+1), (j*7+1) % m, j % n, v)
    elif batch == "byte":
        # Same functions as the longer eight-observation stress tests.
        yield Spec("trio", 8, 0, 110, 0, (1,)*256)
        yield Spec("duo", 8, 0, 110, 7, tuple(x ^ 1 for x in range(256)))
    else:
        raise ValueError(f"Unknown batch {batch}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batch", choices=("first", "second", "varied", "raw", "byte"))
    parser.add_argument("--functional", action="store_true", help="slow reference planner")
    args = parser.parse_args()
    print(_json(verify(cases(args.batch), raw=args.batch in ("raw", "byte"),
                       functional=args.functional)))
