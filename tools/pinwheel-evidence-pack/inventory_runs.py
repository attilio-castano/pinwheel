#!/usr/bin/env python3
"""Index idle run directories or compare a restored tree with a pinned index.

Writes only metadata under a fresh directory on record. No copies, removals,
path rewriting, execution of archived code or assumptions about run success.
"""
import argparse
import json
from pathlib import Path

import retain_build as files

SCHEMA = "pinwheel-run-index-v1"


def runs(entries):
    """One real directory per attempt, including empty directories."""
    groups = {}
    for path, item in entries.items():
        if path == ".":
            continue
        name, _, suffix = path.partition("/")
        if item["kind"] == "symlink" or (not suffix and item["kind"] != "directory"):
            raise ValueError(f"Expected self-contained directories without links: {path}")
        groups.setdefault(name, {})[suffix or "."] = item
    if not groups:
        raise ValueError("No attempts")
    return groups


def totals(groups):
    return {name: dict(files=sum(v["kind"] == "file" for v in group.values()),
                       bytes=sum(v.get("size", 0) for v in group.values()),
                       sha256=files.digest(files.json_bytes(group)))
            for name, group in groups.items()}


def record(root, out):
    target = out.parent.resolve(strict=True) / out.name
    if target.is_relative_to(root.resolve(strict=True)):
        raise ValueError("Store the index outside the source")
    target.mkdir(mode=0o700)
    before = files.inventory(root, progress=True)
    groups = runs(files.payload(before))
    files.compare(before, files.inventory(root, progress=True), "Source stability")
    summary = totals(groups)
    # The index contains the file map and the digest of the smaller table.
    table_sha = files.exclusive_json(target / "totals.json", summary)
    index = dict(schema=SCHEMA, source=str(root.resolve()), utc=files.utc(),
                 totals_sha256=table_sha, runs=groups)
    return files.exclusive_json(target / "index.json", index), summary


def check(root, path, pin, selected=()):
    raw = path.read_bytes()
    if files.digest(raw) != pin:
        raise ValueError("Index does not match the independent pin")
    index = json.loads(raw)
    if index["schema"] != SCHEMA or root.is_symlink():
        raise ValueError("Unexpected index or root")
    expected = index["runs"]
    if not selected:
        actual = runs(files.payload(files.inventory(root, progress=True)))
    else:
        names = set(selected)
        if not names <= expected.keys() or any(Path(n).name != n or n in ("", ".", "..") for n in names):
            raise ValueError("Unknown or invalid attempt")
        expected = {k: expected[k] for k in sorted(names)}
        actual = {k: files.payload(files.inventory(root / k, progress=True)) for k in expected}
    files.compare(expected, actual, "Run content or mode")
    return totals(actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    save = commands.add_parser("record")
    save.add_argument("root", type=Path)
    save.add_argument("--out", type=Path, required=True)
    read = commands.add_parser("check")
    read.add_argument("root", type=Path)
    read.add_argument("--index", type=Path, required=True)
    read.add_argument("--sha256", required=True)
    read.add_argument("--run", action="append", default=[], help="Check just this attempt. Repeatable.")
    args = parser.parse_args()
    if args.command == "record":
        pin, summary = record(args.root, args.out)
    else:
        pin = args.sha256
        summary = check(args.root, args.index, pin, args.run)
    print(json.dumps(dict(index_sha256=pin, runs=len(summary),
                          files=sum(v["files"] for v in summary.values()),
                          bytes=sum(v["bytes"] for v in summary.values())), sort_keys=True))


if __name__ == "__main__":
    main()
