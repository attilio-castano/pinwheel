"""Prepare a fresh local TTIHP27a resource directory. Downloads public dependencies only."""
import argparse
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_package import restore_views, source_inputs
from submission_precheck import CURRENT, FROZEN, PDK, ROOT, add_design, check_pdk, release
from submission_stock import STOCK
from submission_timing import BASE_SDC

DEB = "klayout_0.30.12-1_ubuntu24.04_amd64.deb"
LINT = "8db11704dc296f096216db4db65d86cd7f0ebfdf4c38453a1da276b137b88388"
REPOSITORIES = {
    "action": ("tt-gds-action", CURRENT.action),
    "support": ("tt-support-tools", CURRENT.support),
    "template": ("ttihp-verilog-template", STOCK.template),
}


def run(*argv, capture=False):
    return subprocess.run(list(map(str, argv)), check=True, stdin=subprocess.DEVNULL,
                          timeout=1800, stdout=subprocess.PIPE if capture else None).stdout


def checkout(dest, repo, revision):
    run("git", "init", "--quiet", dest)
    run("git", "-C", dest, "fetch", "--no-tags", "--depth=1",
        f"https://github.com/TinyTapeout/{repo}.git", revision)
    run("git", "-C", dest, "checkout", "--detach", "--quiet", revision)
    require(run("git", "-C", dest, "rev-parse", "HEAD", capture=True).decode().strip() == revision,
            "Wrong dependency commit")


def download(path, url):
    require(not path.exists(), "Preserve existing downloads")
    run("curl", "--fail", "--silent", "--show-error", "--location", "--proto", "=https",
        "--proto-redir", "=https", "--retry", "2", "--output", path, url)


def install_utilities(out):
    download(out / DEB, "https://github.com/TinyTapeout/klayout/releases/download/v0.30.12/" + DEB)
    file_record(out, DEB, release.UPSTREAM_DEB_SHA)
    archive = out / "actionlint.tar.gz"
    download(archive, "https://github.com/rhysd/actionlint/releases/download/v1.7.12/"
                      "actionlint_1.7.12_darwin_arm64.tar.gz")
    with tarfile.open(archive, "r:gz") as tar:
        item = tar.getmember("actionlint")
        require(item.isfile() and item.size <= 20_000_000, "Unexpected actionlint binary")
        with (out / "actionlint").open("xb") as f:
            shutil.copyfileobj(tar.extractfile(item), f)
    file_record(out, "actionlint", LINT)
    (out / "actionlint").chmod(0o755)
    run(out / "actionlint", "-version")


def prepare_parent(out):
    """Optional shuttle configuration dependencies, separate from the release tools."""
    from submission_parent import SOURCES

    require(out.is_relative_to(ROOT / "build") and not os.path.lexists(out),
            "Use a fresh directory under build/")
    out.mkdir(parents=True)
    os.environ.update(UV_CACHE_DIR=str(out / "uv-cache"), UV_PYTHON_INSTALL_DIR=str(out / "python"),
                      PYTHONDONTWRITEBYTECODE="1", GIT_LFS_SKIP_SMUDGE="1")
    for name, (repo, commit) in SOURCES.items():
        checkout(out / name, repo, commit)
    env = out / "parent-venv"
    run("uv", "venv", "--python", "3.11", env)
    run("uv", "pip", "install", "--python", env / "bin/python", "-r", out / "support/requirements.txt",
        "-r", out / "multiplexer/py/requirements.txt")
    run("uv", "pip", "check", "--python", env / "bin/python")
    write(out / "prepared.json", dict(schema="pinwheel.local-parent-resources.v1", sources=SOURCES))


def prepare(out, tools, lease, bundle, asset, design=FROZEN):
    source_inputs()
    require(platform.system() == "Darwin" and platform.machine() == "arm64",
            "Only the native macOS arm64 release toolchain is pinned here")
    require(out.is_relative_to(ROOT / "build") and not os.path.lexists(out)
            and not any(c.isspace() or c == "," for c in str(out)), "Use a fresh path under build/ without spaces or commas")
    pins = read_json(ROOT / "tools/hardware-toolchain.json")
    for package in pins["packages"].values():
        file_record(tools, package["archive"], package["sha256"])
    for name in ("firtool-1.159.0/bin/circt-opt", "oss-cad-suite/bin/iverilog", "oss-cad-suite/bin/vvp"):
        require(os.access(tools / name, os.X_OK), f"Missing {name}")
    require(lease.is_file() and not (lease.parent / "cleanup-unconfirmed.json").exists(),
            "Use the shared CAD lock after reviewing any interrupted run")
    out.mkdir(parents=True)
    (out / "tools").symlink_to(tools, target_is_directory=True)
    (out / "heavy.lock").symlink_to(lease)
    views = restore_views(out / "views", bundle=bundle, asset=asset, design=design)
    os.environ.update(UV_CACHE_DIR=str(out / "uv-cache"), UV_PYTHON_INSTALL_DIR=str(out / "python"),
                      PYTHONDONTWRITEBYTECODE="1")
    for name, (repo, commit) in REPOSITORIES.items():
        print("Checking out", repo, commit, flush=True)
        checkout(out / name, repo, commit)
    release.check_action(out / "action", CURRENT)
    install_utilities(out)
    for env, requirements, extra in (
        ("venv", "precheck/requirements.txt", ["klayout==0.30.8"]),
        ("tt-venv", "requirements.txt", []),
        ("ciel-venv", None, ["ciel==3.2.0"]),
    ):
        run("uv", "venv", "--python", "3.11", out / env)
        args = ["-r", out / "support" / requirements] if requirements else []
        run("uv", "pip", "install", "--python", out / env / "bin/python", *args, *extra)
    run(out / "ciel-venv/bin/ciel", "enable", "--pdk-root", out / "pdk", "--pdk", PDK, CURRENT.pdk)
    check_pdk(out / "pdk")
    # Use the same immutable release as the separate stock build.
    if subprocess.run(["docker", "image", "inspect", STOCK.image], stdout=subprocess.DEVNULL,
                      stderr=subprocess.DEVNULL, timeout=30).returncode != 0:
        run("docker", "pull", STOCK.image)
    sdc = run("docker", "run", "--rm", "--pull", "never", "--network", "none", "--read-only",
              "--tmpfs", "/tmp:rw,size=256m", "--cpus", "1", "--memory", "768m",
              "--entrypoint", "python3", STOCK.image, "-B", "-c",
              'import pathlib,librelane,sys; sys.stdout.buffer.write('
              '(pathlib.Path(librelane.__file__).resolve().parent/"scripts/base.sdc").read_bytes())',
              capture=True)
    (out / "librelane-base.sdc").write_bytes(sdc)
    file_record(out, "librelane-base.sdc", BASE_SDC)
    write(out / "prepared.json", dict(schema="pinwheel.submission-resources.v2", repositories=REPOSITORIES,
                                      design=design,
                                      views=views, pdk=CURRENT.pdk, stock_image=STOCK.image,
                                      actionlint=digest(out / "actionlint"), converter=digest(out / DEB),
                                      base_sdc=BASE_SDC))
    print("Local resources prepared at", out)
    print("See docs/submission.md for the two separate KLayout image checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--tools", type=Path, default=ROOT / "build/tools")
    parser.add_argument("--lease", type=Path, help="existing shared local CAD lock file for the release tools")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--bundle", type=Path)
    source.add_argument("--asset", type=Path)
    source.add_argument("--parent-only", action="store_true", help="prepare the optional offline placement check")
    add_design(parser)
    args = parser.parse_args()
    if args.design != FROZEN and not args.asset:
        parser.error("Use --asset for guard-03. The recovery bundle supplies only frozen views.")
    if args.parent_only:
        return prepare_parent(args.out.resolve())
    if args.lease is None:
        parser.error("The release tools require --lease")
    prepare(args.out.resolve(), args.tools.resolve(strict=True), args.lease.resolve(strict=True),
            args.bundle, args.asset, args.design)


if __name__ == "__main__":
    main()
