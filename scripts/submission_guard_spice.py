"""Offline ngspice toolchain for the two guard-03 reset cases.

No installer or network calls. The package table gives the source and
expected digest of each local input. Model compilation and simulation
run under a fixed, existing image with only an attempt directory writable.
"""
import argparse
import fcntl
import hashlib
from pathlib import Path
import uuid

from streaming_8x4_signoff_execute import owned_native
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_guard_power import local
from submission_precheck import CURRENT, PDK, ROOT
from timing_closure import fresh

IMAGE = "sha256:482eb7f2423110010f3514073f29bb75cd1a93a0617006fa476398c276afd261"
UBUNTU = "https://archive.ubuntu.com/ubuntu/pool/"
PACKAGES = {
    "ngspice.deb": (
        UBUNTU + "universe/n/ngspice/libngspice0_42+ds-3build1_amd64.deb",
        "967d5c0c83ab264f344504fa40d8475b7bc4e80abac4395e43ac04fec1b0de98"),
    "gomp.deb": (
        UBUNTU + "main/g/gcc-14/libgomp1_14-20240412-0ubuntu1_amd64.deb",
        "cc2ca1193d2c11d7383bdb03dd333cc621d128237b82dafeb8d7f2bd8302f3dd"),
    "openvaf.tgz": (
        "https://fides.fe.uni-lj.si/openvaf/download/openvaf-reloaded-osdi_0.3-31-gf47d557-linux_x64.tar.gz",
        "9bc343d52e00529ddba452b90358cdd14da14ec7437d75dec2dbd621eda54bc8"),
    "binutils-x86-64-linux-gnu.deb": (
        UBUNTU + "main/b/binutils/binutils-x86-64-linux-gnu_2.42-4ubuntu2.12_amd64.deb",
        "bd898cf6c8a202568504ad00b8553c3ccc28fef3a3a3f6bad49c2c616566c79c"),
    "libbinutils.deb": (
        UBUNTU + "main/b/binutils/libbinutils_2.42-4ubuntu2.12_amd64.deb",
        "9681352d1e2e9ae04910f27179fcb0a9977dc6aca8100d819edbdfd0c8e51854"),
    "libsframe1.deb": (
        UBUNTU + "main/b/binutils/libsframe1_2.42-4ubuntu2.12_amd64.deb",
        "78361191154e26b78f83ebe2ca6c9eff1edd12ff1ce1a5ed048b6c6187d83c81"),
    "libctf0.deb": (
        UBUNTU + "main/b/binutils/libctf0_2.42-4ubuntu2.12_amd64.deb",
        "87efe5c972579f2b8a973a4c42abc4b45a190b044b5ecb941d12be89a08b48ba"),
    "libjansson4.deb": (
        UBUNTU + "main/j/jansson/libjansson4_2.14-2build2_amd64.deb",
        "0cf79113f5d193ce9af2be2ff4b2c3b30dd4e55a0b6c47f7d28f6c849ff3aa60"),
}
LIB = "runtime/usr/lib/x86_64-linux-gnu/"
RUNTIME = {
    "model-01/psp103.osdi": "65192026659ee56762ebdd700e1ed01d4c050c17308c68aed2ae6afd39e4020e",
    "model-01/psp103_nqs.osdi": "72eae11ba6e2ae1376b21747c61b8beffdfe600d251abf0cf363e2c5dcdba5f2",
    LIB + "libgomp.so.1.0.0": "3457cf9a58bbaf82643b138e497f4c39424b64fbb03ec57e53609668ffa86e49",
    LIB + "libngspice.so.0.0.9": "e69c2f217188e6ec8537b48983492950022e85a4c4adbd72a4faf4060445e3a2",
}
CELLS = "libs.ref/sg13cmos5l_stdcell/spice/sg13cmos5l_stdcell.spice"
CELL_HASH = "7dd7f87104bf1c539be47a7dc2510166bc82e060fc0139d97d8617cdf8f4c5da"
MODELS = {
    "ngspice/models": "73970b729c3050cb56cf62cdfdd85e3a903e71c9a2e9bebf23640f39dd67f471",
    "verilog-a/psp103": "663796b6e204e8b8ee69fd2a9a07443dab6d54af66692a9f8c7aaff7fcbe2b68",
}
WORKER = ROOT / "scripts/submission_guard_spice_worker.py"
PREPARE = """set -eu
cd /work
mkdir model-01
dpkg-deb -x /assets/ngspice.deb runtime
dpkg-deb -x /assets/gomp.deb runtime
tar --no-same-owner -xzf /assets/openvaf.tgz openvaf
for d in binutils-x86-64-linux-gnu libbinutils libsframe1 libctf0; do
    dpkg-deb -x /assets/$d.deb link
done
ln -s x86_64-linux-gnu-ld.bfd link/usr/bin/ld
dpkg-deb -x /assets/libjansson4.deb support
export LD_LIBRARY_PATH=/work/link/usr/lib/x86_64-linux-gnu:/work/support/usr/lib/x86_64-linux-gnu
export PATH=/work/link/usr/bin:$PATH
ld --version
for name in psp103 psp103_nqs; do
    /work/openvaf -D__NGSPICE__ --target_cpu generic -o /work/model-01/$name.osdi /pdk/verilog-a/psp103/$name.va
    sha256sum /work/model-01/$name.osdi
done
"""


def technology(deps):
    pdk = deps / "pdk" / PDK
    file_record(pdk, CELLS, CELL_HASH)
    for name, sha in MODELS.items():
        tree = pdk / "libs.tech" / name
        manifest = "".join(f"{digest(f)}  {f.relative_to(tree)}\n" for f in sorted(tree.rglob("*")) if f.is_file())
        require(hashlib.sha256(manifest.encode()).hexdigest() == sha, "Unexpected MOS model tree")
    return pdk


def run(out, deps, assets, build=False):
    pdk = technology(deps)
    owner = str(uuid.uuid4())
    command = ["docker", "run", "--rm", "--pull", "never", "--name", "pinwheel-spice-" + owner[:8],
               "--label", "org.pinwheel.streaming8_owner=" + owner, "--platform", "linux/amd64",
               "--network", "none", "--cpus", "1", "--memory", "2g", "--memory-swap", "2g",
               "--pids-limit", "96", "--read-only", "--tmpfs", "/tmp:rw,size=384m", "--cap-drop", "ALL",
               "--security-opt", "no-new-privileges", "--mount", f"type=bind,source={assets},target=/assets,readonly",
               "--mount", f"type=bind,source={pdk / 'libs.tech'},target=/pdk,readonly",
               "--mount", f"type=bind,source={out},target=/work"]
    if build:
        command += ["--entrypoint", "/bin/sh", IMAGE, "-c", PREPARE]
    else:
        command += ["--mount", f"type=bind,source={WORKER},target=/worker.py,readonly",
                    "--env", "LD_LIBRARY_PATH=/assets/" + LIB, "--workdir", "/pdk/ngspice/models",
                    "--entrypoint", "python3", IMAGE, "-B", "/worker.py"]
    with (deps / "heavy.lock").open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not (deps / "cleanup-unconfirmed.json").exists(), "Review prior cleanup")
        result = owned_native(command, out, owner, 1800)
    require(result["status"] == "completed" and result["exit_code"] == 0
            and result["container_termination"]["status"] == "absent", "Review " + str(out / "container.log"))
    technology(deps)


def runtime(folder):
    for name, sha in RUNTIME.items():
        file_record(folder, name, sha)
    # Use only the checked binaries. libgomp is resolved via its SONAME.
    require((folder / LIB / "libgomp.so.1").resolve(strict=True) == folder / LIB / "libgomp.so.1.0.0",
            "Wrong libgomp link")
    row = read_json(folder / "report.json")
    require(row == record(folder), "Model compilation record changed")
    return digest(folder / "report.json")


def record(folder):
    return dict(schema="pinwheel.guard-spice-tools.v1", image=IMAGE, pdk=CURRENT.pdk,
                packages={k: v[1] for k, v in PACKAGES.items()}, models=MODELS, runtime=RUNTIME,
                execution=digest(folder / "execution.json"), log=digest(folder / "container.log"))


def prepare(out, deps, packages):
    for filename, (_, sha) in PACKAGES.items():
        file_record(packages, filename, sha)
    run(out, deps, packages, True)
    for filename, (_, sha) in PACKAGES.items():
        file_record(packages, filename, sha)
    write(out / "report.json", record(out))
    print(out, runtime(out))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps", type=Path, required=True)
    parser.add_argument("--packages", required=True)
    parser.add_argument("--tag", required=True)
    args = parser.parse_args()
    prepare(fresh(args.tag), args.deps.resolve(strict=True), local(args.packages))
