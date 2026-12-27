"""Offline timing worker. The request and staged inputs are mounted read-only."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess


def check(path, expected):
    with Path(path).open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"Input changed: {path}")


def main():
    root = Path("/work")
    out = Path("/results")
    plan = json.loads((root / "plan.json").read_text())
    extraction = "openroad_sha256" in plan
    command = "openroad" if extraction else "sta"
    executable = Path(shutil.which(command) or ("/missing-" + command)).resolve(strict=True)
    check(executable, plan[command + "_sha256"])
    args = ["-no_init", "-no_splash", "-threads", "1", "-exit"] if extraction else ["-no_splash", "-exit"]
    for path, expected in plan["inputs"].items():
        check(path, expected)
    env = dict(PATH=os.environ["PATH"], HOME="/tmp", LC_ALL="C", _TCL_ENV_IN="/dev/null")
    for task in plan["tasks"]:
        name = task["name"]
        print(name, flush=True)
        result = subprocess.run([executable, *args, task["probe"]], cwd=root,
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=300 if extraction else 120,
                                env={**env, **task["env"]})
        with (out / (name + ".log")).open("xb") as log:
            log.write(result.stdout + result.stderr)
        result.check_returncode()


if __name__ == "__main__":
    main()
