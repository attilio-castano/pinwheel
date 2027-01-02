"""Keep the standalone date calculus, full studies and everyday library distinct."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import lean_libraries as libraries


class ResearchImports(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.libs, cls.modules = libraries.check_coverage(ROOT)

    def closure(self, *names):
        return set(dict(libraries.ordered_modules([("trial", names)], self.modules)))

    def test_default_and_foundation(self):
        research = {n for n in self.modules if n.startswith("Pinwheel.Collective.")}
        ordinary = self.closure("Pinwheel", "PinwheelHardwareLibrary")
        self.assertFalse(ordinary & (research | {"Pinwheel.Collective", "PinwheelCollective"}))
        self.assertIn(("PinwheelCollective", ["PinwheelCollective"]), libraries.gated(self.libs))
        self.assertLessEqual(research | {"Pinwheel.Collective"}, self.closure("PinwheelCollective"))
        self.assertNotIn("PinwheelWitness", self.closure("PinwheelCollective"))

    def test_private_owners_are_checked_in_the_right_gate(self):
        audit = libraries.audit_source((ROOT / "test/ProofAudit.lean").read_text(), libraries.gated(self.libs))
        for prefix in ("Pinwheel", "PinwheelCollective", "PinwheelHardwareLibrary"):
            self.assertIn(f'text.startsWith "_private.{prefix}."', audit)
        self.assertNotIn("PinwheelWitness", audit)

    def test_first_free_only_needs_init(self):
        core = self.closure("Pinwheel.Collective")
        self.assertIn("Pinwheel.Collective.FlowDateWait", core)
        self.assertIn("Pinwheel.Collective.FlowDateWire", core)
        for name in core:
            for child in libraries.IMPORT.findall(self.modules[name].read_text()):
                self.assertTrue(child == "Init" or child.startswith("Pinwheel.Collective."),
                                f"{name} imports {child}")
        self.assertNotIn("Pinwheel.Collective.FlowDateProbe", core)


if __name__ == "__main__":
    unittest.main()
