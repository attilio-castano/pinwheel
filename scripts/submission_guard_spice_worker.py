"""Minimal isolated ngspice shared-library driver. One process per transient."""
import ctypes as c
from pathlib import Path
import re
import subprocess
import sys


def simulate(case):
    if not re.fullmatch(r"net[0-9]+-(?:ss|tt|ff)", case):
        raise ValueError("Invalid simulation case")
    folder = Path("/work") / case
    vectors = (folder / "vectors.txt").read_text().strip()
    if not re.fullmatch(r"v\([a-z0-9]+\)( v\([a-z0-9]+\))*", vectors):
        raise ValueError("Unexpected vector request")
    lib = c.CDLL("/assets/runtime/usr/lib/x86_64-linux-gnu/libngspice.so.0.0.9")
    exits = []

    @c.CFUNCTYPE(c.c_int, c.c_char_p, c.c_int, c.c_void_p)
    def emit(data, index, user):
        print(data.decode(errors="replace"), flush=True)
        return 0

    @c.CFUNCTYPE(c.c_int, c.c_char_p, c.c_int, c.c_void_p)
    def status(data, index, user):
        return 0

    @c.CFUNCTYPE(c.c_int, c.c_int, c.c_bool, c.c_bool, c.c_int, c.c_void_p)
    def finish(code, immediate, quit_requested, index, user):
        exits.append(code)
        return 0

    if lib.ngSpice_Init(emit, status, finish, None, None, None, None) != 0:
        raise RuntimeError("ngspice initialization failed")
    for command in ("set noaskquit", "set nomoremode", "set numdgt=15", "set wr_vecnames", "set wr_singlescale",
                    "osdi /assets/model-01/psp103.osdi", "osdi /assets/model-01/psp103_nqs.osdi",
                    f"source {folder}/circuit.cir", "run", f"wrdata {folder}/wave.txt {vectors}"):
        if lib.ngSpice_Command(command.encode()) != 0 or exits:
            raise RuntimeError(command)
    print("PINWHEEL_SPICE_COMPLETED", case)


if __name__ == "__main__":
    if len(sys.argv) == 2:
        simulate(sys.argv[1])
    else:
        for circuit in sorted(Path("/work").glob("net*-*/circuit.cir")):
            name = circuit.parent.name
            print(name, flush=True)
            with circuit.with_name("ngspice.log").open("x") as stream:
                subprocess.run([sys.executable, "-B", __file__, name], stdout=stream,
                               stderr=subprocess.STDOUT, timeout=240, check=True)
