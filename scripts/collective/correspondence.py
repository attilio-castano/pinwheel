"""Compare each public edge to the independently generated Lean session trace."""
import hashlib
import os
from pathlib import Path
import subprocess

from streaming_wire_cases import require

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/CollectiveTrace.lean"
COLD = (1471, 1471, 736, 981)
ACTIVE = 1234
TRACES = {
    "cold": [(f"cold-{mode}/chip-{i}.bin", boot + ACTIVE)
             for mode in ("lt", "eq", "le") for i, boot in enumerate(COLD)],
    "sni": [(f"sni-width-{width}/chip-0.bin", 1961 + 3641) for width in (1, 2)],
    "adder_cold": [(f"add-cold-{x}/chip-{i}.bin", 981 + 1581)
                   for x in (108, 255) for i in range(4)],
}
FIELDS = ("cycle0 cycle1 cycle2 cycle3 initialize csn sck mosi peerLevels peerEnabled links pullups "
          "preMiso postReady postBusy postLevels postEnabled postWires postKnown preRaw").split()


def stem(suite):
    return "source" if suite == "cold" else f"source-{suite}"


def emit(out, suite):
    """Keep the source output and logs even on failure. No remote cache."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    name = stem(suite)
    with (out / f"{name}-build.log").open("xb") as log:
        subprocess.run(["lake", "--no-cache", "build", "Pinwheel.Collective.Check",
                        "Pinwheel.Collective.Five", "Pinwheel.Collective.CarryBoot"], cwd=ROOT,
                       env=env, timeout=240, stdout=log, stderr=subprocess.STDOUT, check=True)
    path = out / f"{name}.bin"
    with path.open("xb") as data, (out / f"{name}-emit.log").open("xb") as log:
        subprocess.run(["lake", "--no-cache", "env", "lean", "--run", str(SCRIPT), suite],
                       cwd=ROOT, env=env, timeout=120, stdout=data, stderr=log, check=True)
    return path.read_bytes()


def compare(reference, measured, name):
    require(len(reference) == len(measured), f"{name} length {len(measured)} vs {len(reference)}")
    if reference != measured:
        k = next(i for i, (a, b) in enumerate(zip(reference, measured)) if a != b)
        row, column = divmod(k, len(FIELDS))
        raise RuntimeError(f"{name} edge {row + 1} {FIELDS[column]} "
                           f"source={reference[k]} simulator={measured[k]}")


def verify(reference, folder, suite):
    k = 0
    for name, count in TRACES[suite]:
        end = k + count * len(FIELDS)
        require(end <= len(reference), "Lean trace ended early")
        compare(reference[k:end], (folder / name).read_bytes(), name)
        k = end
    require(k == len(reference), "Unconsumed Lean edges")
    return dict(edges=k // len(FIELDS), sha256=hashlib.sha256(reference).hexdigest())
