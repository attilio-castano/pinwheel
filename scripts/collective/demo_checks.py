"""Collect the independent Lean checks for all selected demonstrations."""
import re

from streaming_wire_cases import require


class Checks:
    def __init__(self):
        self.modules = set()
        self.cases = []

    def add(self, text):
        lines = text.strip().splitlines()
        while lines and lines[0].startswith("import "):
            module = lines.pop(0).split(" ", 1)[1]
            require(re.fullmatch(r"Pinwheel(?:\.[A-Za-z0-9_]+)+", module), "Invalid check import")
            self.modules.add(module)
        case = len(self.cases)+1
        body = "\n".join(lines).strip()
        self.cases.append(f"namespace Replay{case}\n\n{body}\n\nend Replay{case}\n")

    def write(self, out):
        require(self.modules and self.cases, "Missing checks")
        imports = "".join(f"import {m}\n" for m in sorted(self.modules))
        path = out / "Check.lean"
        with path.open("x", encoding="utf-8") as stream:
            stream.write(imports + "\n" + "\n".join(self.cases))
        return path
