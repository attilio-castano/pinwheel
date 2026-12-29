"""Check the HX711 example independently of the RTL simulator."""
import importlib
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from pad_io import PadObservation
from streaming_ready_compile import WaitLimit, decode
from streaming_ready_hx711 import (
    Sensor, TwoReadPeer, check_following, check_paused, hx711_image, pause_host, signed_conversion,
)
from submission_waveform import waveform


def clock(level, enabled=4):
    return PadObservation(0, level << 2, enabled, level << 2, 0xff)


class ConversionTests(unittest.TestCase):
    def test_delayed_conversion_finishes_entirely_during_the_host_pause(self):
        window = dict(polls=32, paused=8117, resumed=58117, ready=50000, first_rise=50004,
                      last_fall=50247, idle_requests=0, starts=1)
        row = dict(host_pause=window, sample=-144745, next_conversion="A128", ready_at_submit=False,
                   pulses=25, high_cycles=[6] * 24 + [3], low_cycles=[4] * 24, ready_to_first=4,
                   final_low_observed=8608, words=list(hx711_image().words))
        check_paused(row)
        for edit in (dict(starts=2), dict(idle_requests=1), dict(ready=0), dict(last_fall=50244),
                     dict(paused=1), dict(resumed=50100), dict(polls=1)):
            with self.assertRaises(RuntimeError):
                check_paused(dict(row, host_pause={**window, **edit}))
        for edit in (dict(sample=0), dict(final_low_observed=10), dict(words=[]), dict(ready_at_submit=True),
                     dict(high_cycles=[6] * 24 + [4]), dict(pulses=26)):
            with self.assertRaises(RuntimeError):
                check_paused({**row, **edit})

    def test_transport_timeout_is_not_the_intended_short_poll_control(self):
        from unittest.mock import Mock

        pending, transport = Mock(), Mock(transactions=0, inflight=object())
        pending.wait.side_effect = TimeoutError("No response on the wire")
        with self.assertRaisesRegex(RuntimeError, "32 complete polls"):
            pause_host(pending, transport, Mock(), Mock(), 0)
        transport.idle.assert_not_called()

    def test_unsupported_gate_model_never_becomes_a_reset_failure(self):
        demo = importlib.import_module("demo-entry")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            log = root / "gates-compile.log"
            log.write_text("warning: Timing checks are not supported\n")
            demo.check_gate_warnings(log)
            log.write_text('warning: Timing checks are not supported and delayed signal '
                           '"delayed_RESET_B" will not be driven.\n')
            with self.assertRaisesRegex(ValueError, "undriven"):
                demo.check_gate_warnings(log)
            for models, asset, netlist in ((root, root, root), (None, None, root),
                                            (root, None, None), (None, root, None)):
                with self.assertRaisesRegex(ValueError, "one gate source"):
                    demo.run(root, asset, models, netlist=netlist)

    def test_published_example_is_the_actual_program(self):
        entry = Path(__file__).resolve().parents[1] / "docs/jane-street-8x4-entry.md"
        words = re.findall(r"^\| `([0-9a-f]{16})` \|", entry.read_text(), re.M)
        self.assertEqual([int(word, 16) for word in words], list(hx711_image().words))

    def test_plot_requires_same_data_and_measured_clock_intervals(self):
        common = dict(sample=-123456, ready_to_first=4, final_low_observed=50)
        corrected = dict(**common, words=list(hx711_image().words), next_conversion="A128",
                         pulses=25, high_cycles=[6] * 24 + [5], low_cycles=[4] * 24)
        control = dict(**common, words=[*hx711_image("B32").words[:3], 2], next_conversion="B32",
                       pulses=26, high_cycles=[6] * 24 + [8, 1], low_cycles=[4] * 25)
        plot = waveform(dict(corrected=corrected, control=control))
        figure = Path(__file__).resolve().parents[1] / "docs/images/hx711-gain.svg"
        self.assertEqual(plot, figure.read_text(encoding="utf-8"))
        second = dict(words=corrected["words"], starts=2, elapsed=TwoReadPeer.INTERVAL,
                      pulses=25, ready_to_first=4)
        pair = dict(corrected=dict(corrected, following=dict(second, sample=128)),
                    control=dict(control, following=dict(second, sample=-32)))
        check_following(pair)
        for edit in (dict(sample=128), dict(starts=1), dict(words=control["words"]), dict(pulses=26)):
            changed = {**pair["control"]["following"], **edit}
            with self.assertRaisesRegex(RuntimeError, "Wrong second conversion"):
                check_following(dict(pair, control=dict(control, following=changed)))
        for edit in (dict(sample=-1), dict(ready_to_first=5), dict(final_low_observed=1),
                     dict(high_cycles=[5] + control["high_cycles"][1:]),
                     dict(low_cycles=[4] * 24), dict(words=corrected["words"])):
            with self.assertRaises(RuntimeError):
                waveform(dict(corrected=corrected, control={**control, **edit}))
        shifted = dict(control, high_cycles=control["high_cycles"][:-1] + [2])
        self.assertNotEqual(plot, waveform(dict(corrected=corrected, control=shifted)))

    def test_program_geometry_and_timeout(self):
        for channel, extra in (("A128", 0), ("B32", 1), ("A64", 2)):
            image = hx711_image(channel)
            rows = [decode(word) for word in image.words]
            self.assertEqual(tuple(rows), tuple(image.source.instructions))
            self.assertEqual([r.operation for r in rows], ["drive_wait", "stream"]
                             + ["pulse"] * extra + ["drive_wait", "halt"])
            self.assertEqual(rows[0].guard.limit, WaitLimit.unbounded())
            self.assertEqual(rows[-2].guard.limit, WaitLimit.misses(12))
            self.assertTrue(rows[1].cell.receive)
        self.assertEqual(decode(hx711_image(wait_limit=WaitLimit.misses(32)).words[0]).guard.limit.budget, 32)
        with self.assertRaises(ValueError):
            hx711_image("B64")
        with self.assertRaises(ValueError):
            hx711_image(wait_limit=0)

    def test_editing_data_time_preserves_gain_and_only_changes_stream_duration(self):
        for channel in ("A128", "B32", "A64"):
            default = hx711_image(channel)
            for ticks in (1, 4, 7, 256):
                image = hx711_image(channel, data_low_ticks=ticks)
                # PD_SCK is inverted. Its low interval occupies the second field.
                expected = list(default.words)
                expected[1] = (expected[1] & ~(255 << 11)) | ((ticks - 1) << 11)
                self.assertEqual(list(image.words), expected)
                self.assertEqual(decode(image.words[1]).cell.high_levels, 0)
        for ticks in (True, 0, 257, 3.5):
            with self.assertRaises(ValueError):
                hx711_image(data_low_ticks=ticks)

    def test_bad_experiment_cannot_fall_back_to_the_release_demo(self):
        from contextlib import redirect_stderr
        from io import StringIO
        from unittest.mock import patch
        demo = importlib.import_module("demo-entry")
        for args in (["--low-ticks", "3"], ["--try-hx711", "A128", "--low-ticks", "0"],
                     ["--try-hx711", "B32", "--low-ticks", "257"], ["--try-hx711", "B64"],
                     ["--sensor", "--try-hx711", "A64"]):
            with patch.object(sys, "argv", ["demo-entry.py", *args]), redirect_stderr(StringIO()):
                with self.assertRaises(SystemExit) as error:
                    demo.main()
                self.assertEqual(error.exception.code, 2)

    def test_signed_msb_first(self):
        for raw, expected in ((0x800000, -8388608), (0x7fffff, 8388607), (0xffffff, -1),
                              (0xfe1dc0, -123456), (0, 0), (1, 1)):
            self.assertEqual(signed_conversion([digit == "1" for digit in f"{raw:024b}"]), expected)
        for bits in ([False] * 23, [True] * 25, [0] * 24):
            with self.assertRaises(ValueError):
                signed_conversion(bits)
        for value in (-8388609, 8388608, True):
            with self.assertRaises(ValueError):
                Sensor(value, 0)
        with self.assertRaises(ValueError):
            Sensor(0, -1)

    def test_peer_counts_clocks_instead_of_trusting_image(self):
        for count, gain in ((25, "A128"), (26, "B32"), (27, "A64")):
            peer = Sensor(-123456, 2)
            self.assertEqual(peer.drive(0, clock(0, 0)).levels, 1)
            self.assertEqual(peer.drive(2, clock(0, 0)).levels, 0)
            self.assertEqual(peer.drive(3, clock(0)).levels, 0)
            data = []
            for i in range(count):
                tick = 4 + i * 3
                peer.drive(tick, clock(1))
                data.append(bool(peer.drive(tick + 1, clock(1)).levels))
                peer.drive(tick + 2, clock(0))
            self.assertEqual(signed_conversion(data[:24]), -123456)
            self.assertTrue(all(data[24:]))
            self.assertEqual(peer.check(gain)["pulses"], count)
            with self.assertRaisesRegex(RuntimeError, "Wrong total"):
                peer.check("A64" if count == 25 else "A128")
        with self.assertRaisesRegex(RuntimeError, "Extra clock"):
            peer.drive(4 + 27 * 3, clock(1))

    def test_bad_frame(self):
        peer = Sensor(-1, 10)
        with self.assertRaisesRegex(RuntimeError, "before DOUT"):
            peer.drive(10, clock(1))
        with self.assertRaisesRegex(RuntimeError, "only PD_SCK"):
            peer.drive(11, clock(1, 12))
        peer.drive(12, clock(1))
        with self.assertRaisesRegex(RuntimeError, "released"):
            peer.drive(13, clock(0, 0))
        with self.assertRaisesRegex(RuntimeError, "too long"):
            peer.drive(213, clock(0))
        with self.assertRaisesRegex(RuntimeError, "Wrong total"):
            peer.check("A128")

    def test_next_payload_comes_from_the_previous_edges_across_pin_release(self):
        for pulses, marker in ((25, 128), (26, -32), (27, 64)):
            peer = TwoReadPeer(Sensor(-1, 0))
            self.assertEqual(peer.drive(0, clock(0)).levels, 0)

            def read(start, count):
                data = []
                for tick in range(start, start + count * 3, 3):
                    peer.drive(tick, clock(1))
                    data.append(bool(peer.drive(tick + 1, clock(1)).levels))
                    peer.drive(tick + 2, clock(0))
                return signed_conversion(data[:24])

            self.assertEqual(read(1, pulses), -1)
            ready = pulses * 3 + TwoReadPeer.INTERVAL
            for tick in range(3 * pulses + 1, ready):
                self.assertEqual(peer.drive(tick, clock(0, 0)).levels, 1)
            self.assertIsNone(peer.second)
            self.assertEqual(peer.drive(ready, clock(0)).levels, 0)
            self.assertEqual(read(ready + 1, 25), marker)
            self.assertEqual(peer.second.check("A128")["pulses"], 25)


if __name__ == "__main__":
    unittest.main()
