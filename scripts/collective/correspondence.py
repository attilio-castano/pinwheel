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
FIELDS = ("cycle0 cycle1 cycle2 cycle3 initialize csn sck mosi peerLevels peerEnabled links pullups "
          "preMiso postReady postBusy postLevels postEnabled postWires postKnown preRaw").split()


def emit(out):
    """Keep the source output and logs even on failure. No remote cache."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with (out / "source-build.log").open("xb") as log:
        subprocess.run(["lake", "--no-cache", "build", "Pinwheel.Collective.Check"], cwd=ROOT,
                       env=env, timeout=240, stdout=log, stderr=subprocess.STDOUT, check=True)
    path = out / "source.bin"
    with path.open("xb") as data, (out / "source-emit.log").open("xb") as log:
        subprocess.run(["lake", "--no-cache", "env", "lean", "--run", str(SCRIPT)],
                       cwd=ROOT, env=env, timeout=120, stdout=data, stderr=log, check=True)
    return path.read_bytes()


def compare(reference, measured, name):
    require(len(reference) == len(measured), f"{name} length {len(measured)} vs {len(reference)}")
    if reference != measured:
        k = next(i for i, (a, b) in enumerate(zip(reference, measured)) if a != b)
        row, column = divmod(k, len(FIELDS))
        raise RuntimeError(f"{name} edge {row + 1} {FIELDS[column]} "
                           f"source={reference[k]} simulator={measured[k]}")


def verify(reference, folder):
    k = 0
    for mode in ("lt", "eq", "le"):
        for i, boot in enumerate(COLD):
            name = f"cold-{mode}/chip-{i}.bin"
            end = k + (boot + ACTIVE) * len(FIELDS)
            require(end <= len(reference), "Lean trace ended early")
            compare(reference[k:end], (folder / name).read_bytes(), name)
            k = end
    require(k == len(reference), "Unconsumed Lean edges")
    return dict(edges=k // len(FIELDS), sha256=hashlib.sha256(reference).hexdigest())
