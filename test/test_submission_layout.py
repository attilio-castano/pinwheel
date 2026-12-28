"""Controls for the schematic-to-netlist bridge and current layout checks."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_connectivity as connectivity
import submission_layout as layout
from streaming_tt_cdl_context import modules


class LayoutTests(unittest.TestCase):
    schematic = f"""
.SUBCKT sg13cmos5l_inv_1 Y A VDD VSS
.ENDS
.SUBCKT {layout.TOP} src result VPWR VGND
Xload _unconnected_0 src VPWR VGND sg13cmos5l_inv_1
Xfirst bus[0] src VPWR VGND sg13cmos5l_inv_1
Xlast result bus[0] VPWR VGND sg13cmos5l_inv_1
.ENDS
"""

    def setUp(self):
        ports = dict(src=dict(bits=[2]), result=dict(bits=[4]))
        self.graph = dict(ports=ports, netnames={**ports, "bus": dict(bits=[3])}, cells={
            "first": dict(type="sg13cmos5l_inv_1", connections=dict(A=[2], Y=[3])),
            "last": dict(type="sg13cmos5l_inv_1", connections=dict(A=[3], Y=[4])),
            "load": dict(type="sg13cmos5l_inv_1", connections=dict(A=[2])),
        })

    def test_checks_all_named_signals_and_power_pins(self):
        compare = connectivity.compare
        matched = compare(self.graph, modules(self.schematic), {"bus"})
        self.assertEqual(matched, dict(instances=3, terminals=12, isolated=1, rails=6,
                                       signals=5, connected_nets=3, unused_ports=[]))
        for old, new in (("result bus[0]", "result src"), ("src VPWR VGND", "src VGND VPWR"),
                         ("Xfirst", "Xlast"), ("Xfirst", "Xextra"), ("src result", "clk result"),
                         ("_unconnected_0", "result"), ("Y A VDD", "A Y VDD"),
                         ("Xlast result bus[0] VPWR VGND sg13cmos5l_inv_1", "")):
            with self.subTest(change=(old, new)), self.assertRaises(ValueError):
                compare(self.graph, modules(self.schematic.replace(old, new)), {"bus"})
        with self.assertRaisesRegex(ValueError, "Wrong signal"):
            compare(self.graph, modules(self.schematic), set())

    def test_disconnected_outputs_must_be_isolated(self):
        self.graph["cells"]["last"]["connections"].pop("Y")
        shared = self.schematic.replace("Xlast result", "Xlast _unconnected_0")
        with self.assertRaisesRegex(ValueError, "open pin"):
            connectivity.compare(self.graph, modules(shared), {"bus"})

    def test_refuses_hidden_split_of_a_verilog_net(self):
        self.graph["netnames"]["alias"] = dict(bits=[3])
        split = self.schematic.replace("result bus[0]", "result alias")
        with self.assertRaisesRegex(ValueError, "splits"):
            connectivity.compare(self.graph, modules(split), {"bus"})

    def test_changed_schematic_stops_before_cad(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(layout, "owned_native") as job:
            root = Path(tmp)
            (root / "heavy.lock").touch()
            cdl = root / "incorrect.cdl"
            cdl.write_text(self.schematic)
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                layout.run(root / "attempt", root, cdl)
            with self.assertRaisesRegex(ValueError, "bundle"):
                connectivity.restore(cdl, root / "reference.cdl")
            job.assert_not_called()
            self.assertFalse((root / "attempt").exists())

    def test_guarded_schematic_and_layout_cannot_use_frozen_evidence(self):
        frozen = layout.request()
        guard = layout.request(layout.GUARD)
        self.assertNotEqual(frozen["source_odb_sha256"], guard["source_odb_sha256"])
        self.assertEqual({name for name, sha in frozen["input_sha256"].items()
                          if sha != guard["input_sha256"][name]}, {"/input/actual.gds", "/input/actual.cdl"})
        self.assertEqual(guard["input_sha256"]["/input/actual.gds"], layout.view_hashes(layout.GUARD)[layout.TOP + ".gds"])
        self.assertNotEqual(layout.GUARD_RESULTS["lvs"], layout.RESULTS["lvs"])
        self.assertEqual(layout.GUARD_RESULTS["antenna"], layout.RESULTS["antenna"])
        with self.assertRaises(ValueError):
            layout.request("other")

    def test_green_boolean_is_insufficient_without_circuit_inventory(self):
        reader = layout.WORKER["scripts/streaming_tt_layout.py"]
        for kind, mode in (("antenna", "geometry"), ("lvs", "lvs")):
            data = dict(kind=mode, reader_sha256=reader, result=dict(top=layout.TOP, passed=True))
            with self.assertRaisesRegex(ValueError, "Review"):
                layout.result(kind, data)

    def test_deck_journal_is_an_array_of_two_exact_invocations(self):
        root = "/work/pdk/ihp-sg13cmos5l/libs.tech/klayout/tech/"
        events = []
        for name, rule, ext in (("antenna", "drc/rule_decks/antenna.drc", "xml"),
                                ("lvs", "lvs/sg13cmos5l.lvs", "lvsdb")):
            argv = ["klayout", "-b", "-zz", "-r", root + rule, "-rd", "input=/input/actual.gds",
                    "-rd", "topcell=" + layout.TOP, "-rd", "run_mode=deep",
                    "-rd", f"report=/work/export/{name}.{ext}", "-rd", f"log=/work/export/{name}.native.log"]
            if name == "lvs":
                argv += ["-rd", "schematic=/input/actual.cdl", "-rd", "target_netlist=/work/export/lvs.extracted.spice"]
            events.append(dict(kind=name, argv=argv, executable_sha256=layout.KLAYOUT, exit_code=0))
        native = dict(schema="pinwheel.streaming-8x4-layout-native.v1", completed=True, inputs_unchanged=True,
                      source_odb_sha256=layout.release.ODB, qualified=False, physical_acceptance=False, events=events)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "journal.json"
            path.write_text(json.dumps(events))
            layout.journal(path, native)
            for changed in (events[:1], list(reversed(events)), {"events": events},
                            [events[0], dict(events[1], argv=events[1]["argv"] + ["-rd", "net_only=true"])]):
                path.write_text(json.dumps(changed))
                with self.assertRaises(ValueError):
                    layout.journal(path, dict(native, events=changed))


if __name__ == "__main__":
    unittest.main()
