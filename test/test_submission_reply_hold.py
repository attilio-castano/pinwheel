"""Check the conditions under which reply-path diagnostics apply."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_reply_hold as hold


def gate(kind, out, **pins):
    name = "Q" if kind == "dfrbpq" else "X"
    return dict(type=f"sg13cmos5l_{kind}_1", port_directions={name: "output", **dict.fromkeys(pins, "input")},
                connections={name: [out], **{k: [v] for k, v in pins.items()}})


class ReplyHoldTests(unittest.TestCase):
    def test_guard_proof_requires_all_four_distinguishing_witnesses(self):
        success = "SAT proof finished - no model found: SUCCESS!\n"
        counterexample = "SAT proof finished - model found: FAIL!\n"
        hold.verdict(success + counterexample * 4)
        for invalid in (counterexample * 5, success + counterexample * 3, success * 2 + counterexample * 3):
            with self.assertRaises(ValueError):
                hold.verdict(invalid)

    def setUp(self):
        self.cells = {
            "source": gate("dfrbpq", 10, D=4),
            "target": gate("dfrbpq", 11, D=12),
            "clamp": gate("nor2b", 12, A=13, B_N=14),
            "inactive": gate("nand2", 13, A=2, B=3),
            "mux": gate("mux2", 14, A0=11, A1=10, S=15),
            "sel": gate("and2", 15, A=16, B=4),
            "buf": gate("buf", 16, A=17),
            "qualify": gate("and2", 17, A=18, B=4),
            "active": gate("and2", 18, A=19, B=4),
        }
        self.m = dict(cells=self.cells, ports=dict(ena=dict(bits=[2]), rst_n=dict(bits=[3])))
        self.state = [dict(instance=k, gate_q=b, alias=[hold.FRONT + n, 0])
                      for k, n, b in (("source", "r_last_reply", 10), ("target", "r_response", 11),
                                      ("r_active", "r_active", 19), ("r_crc_count", "r_crc_count", 21))]

    def paths(self):
        return hold.connections(self.m, self.state, {("source", "target"): -0.05})

    def test_only_known_mux_branch_and_clamp(self):
        self.assertEqual(self.paths()[0]["blocker"], "r_active")
        for cell, pin, bit in (("active", "A", 20), ("inactive", "A", 3), ("mux", "A1", 11), ("buf", "A", 16)):
            ref = self.cells[cell]["connections"][pin]
            old = ref[0]
            ref[0] = bit
            with self.subTest(cell=cell), self.assertRaises(ValueError):
                self.paths()
            ref[0] = old

    def test_counter_bit_is_inverted_twice_before_select(self):
        self.state[0]["alias"][0] = hold.FRONT + "r_reply_logical"
        self.state[1]["alias"][0] = hold.FRONT + "r_last_reply"
        self.cells.update(qualify=gate("and2", 17, A=4, B=18), active=gate("nor3", 18, A=4, B=20, C=5),
                          count=gate("nand3", 20, A=4, B=21, C=5))
        self.assertEqual(self.paths()[0]["blocker"], "r_crc_count")
        self.cells["count"] = gate("and3", 20, A=4, B=21, C=5)
        with self.assertRaisesRegex(ValueError, "Unexpected cell"):
            self.paths()

    def test_reordered_state_bit_rejected_before_induction(self):
        state = []
        for n, w in (("r_phase", 3), ("r_active", 1), ("r_crc_count", 6),
                     ("r_reply_logical", 192), ("r_last_reply", 208)):
            for i in range(w):
                state.append(dict(alias=[hold.FRONT + n, i], index=len(state)))
        self.assertIn("invariant(next)", hold.wrapper(state))
        state[-1]["index"] += 1
        with self.assertRaisesRegex(ValueError, "register order"):
            hold.wrapper(state)
