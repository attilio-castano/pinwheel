"""Pack, restore or recheck one settled timing derivative. No CAD or network."""
import argparse
import gzip
import io
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import zlib

import pack
import timing_selection as selection
from streaming_8x4_tt_rehearsal import (decode_json, digest, file_record, hash_string, local_path,
                                         relative_name, require, stat_identity)
from timing_staging import copy_input

SCHEMA = "pinwheel.timing-pack.v1"
LIMIT = 2 * 1024**3
METADATA = 4 * 1024**2
PAYLOAD = "objects/sha256"


def regular(path):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and path.resolve(strict=True) == path.absolute(),
            f"Expected a regular file without symbolic links: {path}")
    return info


def preflight(out, needed):
    parent = out.parent
    require(parent.is_dir(), f"Output parent unavailable, check the mounted volume: {parent}")
    require(parent.resolve() == parent.absolute() and not out.is_symlink(), f"Unsafe destination: {out}")
    if out.exists():
        raise FileExistsError(f"Use a fresh destination: {out}")
    require(shutil.disk_usage(parent).free >= needed + 2 * 1024**3, "Insufficient space for isolated operation")


def document(path, expected):
    require(hash_string(expected) and regular(path).st_size <= METADATA, f"Invalid metadata or SHA-256: {path}")
    data = path.read_bytes()
    require(pack.digest(data) == expected, f"Metadata SHA-256 mismatch: {path}")
    return decode_json(data)


def publish(out, seal):
    # This file is the completion marker. Interrupted attempts must get a new name.
    data = pack.encode(seal)
    require(len(data) <= METADATA, "Oversized seal")
    with (out / "seal.json").open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    return pack.digest(data)


def counts(paths, objects):
    require(isinstance(paths, dict) and isinstance(objects, dict)
            and 0 < len(paths) <= 512 and set(paths.values()) == set(objects), "Unexpected timing object inventory")
    for name in paths:
        relative_name(name)
    for sha, row in objects.items():
        require(hash_string(sha) and type(row["bytes"]) is int and 0 <= row["bytes"] <= LIMIT,
                "Invalid timing object")
    logical = sum(objects[sha]["bytes"] for sha in paths.values())
    require(logical <= LIMIT, "Timing selection exceeds the 2 GiB bound")
    return dict(files=len(paths), objects=len(objects), logical_bytes=logical,
                unique_bytes=sum(row["bytes"] for row in objects.values()))


def source_files(build, selector, expected):
    require(build.is_dir(), f"Source build unavailable, check the mounted volume: {build}")

    def origin(name):
        return selector if name == selection.SELECTION else local_path(build, name)

    paths, roots = selection.dependencies(lambda name, sha: document(origin(name), sha), expected)
    objects, sources = {}, {}
    for name, sha in paths.items():
        path = origin(name)
        info = regular(path)
        sources[name] = path, stat_identity(info)
        require(objects.setdefault(sha, {"bytes": info.st_size})["bytes"] == info.st_size,
                f"Inconsistent size for duplicated input: {name}")
    return paths, roots, sources, objects


def inflate(root, sha, row, output=None):
    path = local_path(root, f"{PAYLOAD}/{sha}.gz")
    before = regular(path)
    require(before.st_size == row["gzip_bytes"] and digest(path) == row["gzip_sha256"],
            f"Compressed object changed: {sha}")
    with gzip.open(path, "rb") as stream:
        pack.checked_stream(stream, sha, row["bytes"], sha, output)
    require(stat_identity(regular(path)) == stat_identity(before), f"Object changed while reading: {sha}")


def verify_payload(root, seal):
    paths, objects = seal["paths"], seal["objects"]
    summary = counts(paths, objects)
    folder = local_path(root, PAYLOAD)
    require(folder.is_dir(), f"Payload directory unavailable: {folder}")
    present = {p.name for p in folder.iterdir()}
    for name, sha in paths.items():
        require(sha + ".gz" in present, f"Missing compressed object {sha} for {name}")
    require(len(present) == len(objects), "Unexpected compressed object")
    for sha, row in objects.items():
        require(type(row["gzip_bytes"]) is int and 0 < row["gzip_bytes"] <= LIMIT and hash_string(row["gzip_sha256"]),
                "Malformed compressed identity")
        inflate(root, sha, row)

    def load(name, sha):
        require(paths.get(name) == sha and objects[sha]["bytes"] <= METADATA, f"Invalid metadata: {name}")
        data = io.BytesIO()
        inflate(root, sha, objects[sha], data)
        return decode_json(data.getvalue())

    declared, _ = selection.dependencies(load, seal["selection_sha256"])
    require(declared == paths, "Incomplete or extra timing dependencies")
    return dict(**summary, gzip_bytes=sum(row["gzip_bytes"] for row in objects.values()))


def collect(build, selector, expected, out=None):
    paths, roots, sources, objects = source_files(build, selector, expected)
    summary = counts(paths, objects)
    if out is None:
        return dict(status="stat_estimate_only", **summary)
    require(all(not out.absolute().is_relative_to((build / name).absolute()) for name in roots),
            "Keep the archive outside the selected experiments")
    preflight(out, summary["unique_bytes"])
    selection.replay(build, roots)
    out.mkdir(mode=0o700)
    folder = out / PAYLOAD
    folder.mkdir(parents=True)
    for name, sha in sorted(paths.items()):
        path, identity = sources[name]
        require(stat_identity(regular(path)) == identity, f"Source changed before packing: {name}")
        row = objects[sha]
        with path.open("rb") as src:
            if "gzip_bytes" in row:
                # Recheck every alias even when another file already supplied its bytes.
                pack.checked_stream(src, sha, row["bytes"], name)
            else:
                obj = folder / (sha + ".gz")
                with obj.open("xb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw,
                                                         compresslevel=6, mtime=0) as stream:
                    pack.checked_stream(src, sha, row["bytes"], name, stream)
                row.update(gzip_bytes=obj.stat().st_size, gzip_sha256=digest(obj))
    seal = dict(schema=SCHEMA, selection_sha256=expected, paths=paths, objects=objects,
                external_runtime_packed=False, physical_acceptance_claim=False)
    result = verify_payload(out, seal)
    for path, identity in sources.values():
        require(stat_identity(regular(path)) == identity, f"Source changed while packing: {path}")
    return dict(status="sealed", seal_sha256=publish(out, seal), **result)


def read_seal(root, expected):
    require(root.is_dir(), f"Unavailable directory, check the mounted volume: {root}")
    seal = document(root / "seal.json", expected)
    require(pack.digest(pack.encode(seal)) == expected, "Noncanonical timing seal")
    require(seal["schema"] == SCHEMA and seal["external_runtime_packed"] is False
            and seal["physical_acceptance_claim"] is False and hash_string(seal["selection_sha256"]),
            "Unsupported timing seal")
    return seal


def verify(root, expected, out=None):
    seal = read_seal(root, expected)
    result = verify_payload(root, seal)
    if out is None:
        return dict(status="verified_bytes", **result)
    require(not out.absolute().is_relative_to(root.absolute()), "Keep restored files outside the pack")
    preflight(out, result["logical_bytes"])
    out.mkdir(mode=0o700)
    build = out / "build"
    build.mkdir()
    copies = {}
    for name, sha in sorted(seal["paths"].items()):
        target = local_path(build, name)
        target.parent.mkdir(parents=True, exist_ok=True)
        if sha in copies:
            copy_input(copies[sha], target, sha)
        else:
            with target.open("xb") as stream:
                inflate(root, sha, seal["objects"][sha], stream)
            file_record(build, name, sha)
            copies[sha] = target
    require(publish(out, seal) == expected, "Restored seal differs")
    return dict(status="restored_bytes", **result)


def replay(workspace, expected):
    seal = read_seal(workspace, expected)
    build = workspace / "build"
    counts(seal["paths"], seal["objects"])
    paths, roots = selection.dependencies(lambda name, sha: document(local_path(build, name), sha),
                                          seal["selection_sha256"])
    require(paths == seal["paths"], "Changed restored dependencies")
    for name, sha in paths.items():
        info = regular(local_path(build, name))
        require(info.st_nlink == 1 and info.st_size == seal["objects"][sha]["bytes"], f"Changed file: {name}")
        file_record(build, name, sha)
    return dict(status="rechecked_measurement", **selection.replay(build, roots))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("plan", "collect", "verify", "restore", "replay"):
        child = sub.add_parser(name)
        if name in ("plan", "collect"):
            child.add_argument("--build", required=True, type=Path)
            child.add_argument("--selection", required=True, type=Path)
            child.add_argument("--selection-sha256", required=True)
        else:
            child.add_argument("--workspace" if name == "replay" else "--pack", required=True, type=Path)
            child.add_argument("--seal-sha256", required=True)
        if name in ("collect", "restore"):
            child.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    if args.command in ("plan", "collect"):
        result = collect(args.build, args.selection, args.selection_sha256, getattr(args, "out", None))
    elif args.command == "replay":
        result = replay(args.workspace, args.seal_sha256)
    else:
        result = verify(args.pack, args.seal_sha256, getattr(args, "out", None))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, EOFError, zlib.error) as error:
        print(json.dumps({"status": "rejected", "error": str(error)}), file=sys.stderr)
        raise SystemExit(1)
