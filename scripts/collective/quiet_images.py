"""Compare Lean's 22 installed programs with the Python launch and wiring.

    lake --no-cache build Pinwheel.Collective.FlowQuietTrace
    PYTHONPATH=scripts python3 -m collective.quiet_images

128 complete installations exercise every private column in each position.
"""
import json
from pathlib import Path
import subprocess

from streaming_wire_cases import require

from . import quiet, quiet_pins
from .showcase import Directory


ROOT = Path(__file__).resolve().parents[2]


def cards(net):
    return [[image.idle_levels, image.idle_enabled, quiet_pins.start(plan), *image.words]
            for image, plan in zip(net.images, net.plans, strict=True)]


def wires(net):
    return [[[[t.chip, t.pin, t.delay] for t in line] for line in pair] for pair in net.wires]


def check(lines):
    columns = [set() for _ in range(3)]
    requests = [set() for _ in range(2)]
    masks = set()
    for seed, row in zip(range(128), lines, strict=True):
        a, b, mask, *book = row["desk"]
        for i, values in enumerate(columns):
            values.add(tuple(v >> i & 1 for v in book))
        for values, bits in zip(requests, (a, b), strict=True):
            values.add(bits)
        masks.add(mask)
        jobs = Directory(3, tuple(book))
        net = quiet.install(a, b, mask, jobs, lag=lambda i, p, j: (seed+i+2*p+j) % 3)
        require(row["cards"] == cards(net), f"Different images or START counts in case {seed}")
        require(row["wires"] == wires(net), f"Different taps in case {seed}")
        _, _, found = quiet_pins.forecast(net, a, b, mask, jobs)
        match = [*found["observed"], found["vacancy"], found["sample"], found["answer"]]
        require(row["contacts"] == match, f"Different contacts in case {seed}")
    require(all(len(c) == 128 for c in columns), "Missing column")
    require(all(r == set(range(64)) for r in requests) and masks == set(range(16)), "Missing input")


def main():
    result = subprocess.run(["lake", "--no-cache", "env", "lean", "--run", "scripts/QuietImages.lean"],
                            cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE, timeout=120)
    check(map(json.loads, result.stdout.splitlines()))
    print("PASS  128 installations • all image words, START operands, taps, contacts and answers")


if __name__ == "__main__":
    main()
