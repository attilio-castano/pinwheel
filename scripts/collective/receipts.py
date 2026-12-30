"""Select earlier RTL results for a functional gate comparison.

The expected full digest comes from the prior study. A subset may be
replayed without giving that subset's local receipt any extra trust.
"""
from hashlib import sha256
import json
import re

from streaming_wire_cases import require


def identity(values):
    return sha256(json.dumps(values, sort_keys=True).encode()).hexdigest()


def previous(root, reference, suites, bridge, tools, rtl):
    tag, expected = reference
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", tag) and
            re.fullmatch(r"[0-9a-f]{64}", expected), "Expected an attempt name and RTL SHA-256")
    folder = root / tag

    def read(name):
        path = folder / name
        require(path.resolve() == path and path.is_file(), "Missing or indirect RTL receipt")
        return json.loads(path.read_bytes())

    receipt = read("passed.json")
    meta = read("inputs.json")
    require(meta == receipt["provenance"] and meta["changes"] == "" and
            meta["board_exercised"] is False and receipt["result_sha256"].get("rtl") == expected,
            "Need the stated successful RTL attempt at a clean revision")
    require(meta["bridge_sha256"] == bridge and meta["tools"] == tools and
            all(meta["sources"].get(str(path)) == h for path, h in rtl.items()),
            "Mismatched RTL, bridge or tools")
    names = meta["suites"]
    require(names and len(set(names)) == len(names) and set(suites) <= set(names) and
            all(re.fullmatch(r"[a-z0-9_]+", s) for s in names), "Invalid prior suite list")
    complete = {s: read(f"rtl/{s}.json") for s in names}
    require(identity(complete) == expected, "RTL results changed")
    selected = {s: complete[s] for s in suites}
    return (dict(tag=tag, head=meta["head"], result_sha256=expected,
                 subset_sha256=identity(selected)), selected)
