"""Shared local builds, verified chip inputs and fresh replay directories."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from streaming_8x4_jane_street_behavior import PDK_MODELS, RTL, TOP
from streaming_8x4_tt_rehearsal import file_record, require
from submission_precheck import GUARD, ROOT, view_hashes


def tool(name):
    tools = os.environ.get("PINWHEEL_TOOLS")
    path = (Path(tools) / "oss-cad-suite/bin" / name if tools else
            Path(shutil.which(name) or ROOT / "build/tools/oss-cad-suite/bin" / name))
    require(path.is_file() and os.access(path, os.X_OK), f"Put {name} on PATH or set PINWHEEL_TOOLS")
    return path.resolve()


def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT, text=True).strip()


def save(path, data):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2, sort_keys=True)
        stream.write("\n")


def inputs(netlist, models):
    files = {"rtl": {ROOT / "src" / name: sha for name, sha in RTL.items()}}
    if netlist:
        files["gates"] = {models / name: sha for name, sha in PDK_MODELS.items()}
        files["gates"][netlist] = view_hashes(GUARD)[TOP + ".v"]
    for group in files.values():
        for path, sha in group.items():
            file_record(path.parent, path.name, sha)
    return files


def fresh(tag):
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", tag), "Invalid attempt name")
    out = ROOT / "build/collective" / tag
    require(out.resolve() == out and not out.exists(), "Need a fresh path under build/collective")
    out.mkdir(parents=True)
    return out
