"""Portable checks. scripts/check-collective.py drives the actual pin models."""
import itertools
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.clocked import Port, data, receive, transaction
from collective.correspondence import compare
from collective.dynamic import labelled, predict, select
from collective.equality import compare_bus, reference
from collective import carry, carry_search, cycle, feedback, feedback_pins, lanes, line, logic, parity, sni, solo, table
from collective.order import CLOSE, CODES, FAST, prediction, programs, pulse_mask
from collective.programs import (alice, binary, bob, complementary, composition, counter_image, intersection_image,
                                 compare_latch, compare_reader, compare_source, marker_image,
                                 observe_image, offer_image, subset_code, threshold, timed_image)
from collective.resident import event_bus
from collective.synthesis import Body, Pulse, START, gap, search
from collective.timing import observe, regular, safe
from collective.wires import Network, open_drain
from streaming_ready_compile import decode
from streaming_transport import Opcode, StreamProtocolError, command, decode_request


class Programs(unittest.TestCase):
    def test_event_programs(self):
        tx, rx = offer_image(), observe_image()
        self.assertEqual((tx.words, tx.idle_enabled), ((0x40140804a1c01819, 2), 1))
        self.assertEqual((rx.words, rx.idle_enabled), ((0x4028000800000001, 2), 0))
        self.assertEqual(decode(rx.words[0]).cell.rx_input, 0)
        full = observe_image(32)
        self.assertEqual(len(full.words), 64)
        self.assertEqual(full.words[-2:], rx.words)
        self.assertEqual([decode(w).guard.expected for w in full.words[:-2]], [2, 0] * 31)
        for k in (0, -1, 33, False):
            with self.assertRaises(RuntimeError):
                observe_image(k)

    def test_subsets(self):
        codes = [subset_code(i) for i in range(330)]
        self.assertEqual(codes, ["".join("1" if i in a else "0" for i in range(11))
                                 for a in itertools.combinations(range(11), 4)])
        for i in (-1, 330):
            with self.assertRaises(RuntimeError):
                subset_code(i)
        masks = [int(c, 2) for c in codes[:256]]
        for i, a in enumerate(masks):
            for j, b in enumerate(masks):
                self.assertEqual((a & b).bit_count() >= 4, i == j)

    def test_strobe(self):
        # Enabled low drivers on bits 1 and 2 share the same event line.
        def raw(*enabled):
            return event_bus(0, [SimpleNamespace(levels=0, enabled=e) for e in (*enabled, 0)])[0]
        self.assertEqual(raw(1, 1), 2)  # idle
        self.assertEqual(raw(7, 1), 0)  # arm
        self.assertEqual(raw(5, 0), 0)  # low phase, even with data one
        self.assertEqual(raw(2, 0), 1)  # slot misses
        self.assertEqual(raw(0, 0), 3)  # witness

    def test_wire_contract(self):
        image = intersection_image()
        self.assertEqual((image.words, image.idle_enabled), ((0x4014080e80401819, 2), 1))
        self.assertEqual(decode(image.words[0]).guard.limit.budget, None)
        a = timed_image(complementary("0"))
        b = timed_image(complementary("1"))
        self.assertEqual(len(a.words), 7)
        self.assertEqual([decode(i).cell.low_cycles for i in a.words[1:5:2]], [4, 12])
        self.assertEqual(a.words[1:3], b.words[3:5])
        self.assertEqual(threshold(2, 2), 46)
        self.assertEqual(marker_image(46).source.instructions[0].cell.low_cycles, 40)

    def test_encoding_limits(self):
        self.assertEqual(len(timed_image([31] * 30).words), 63)
        for values in ([], [32], [-1], [True], [0] * 31):
            with self.assertRaises((ValueError, RuntimeError)):
                timed_image(values)
        with self.assertRaises(ValueError):
            marker_image(6)

    def test_all_two_by_three_relations(self):
        for table in itertools.product((False, True), repeat=6):
            for x, y in itertools.product(range(2), range(3)):
                a, b = alice(x, 2), bob(table[y::3])
                predicted = sum(map(max, a, b)) == 2
                self.assertEqual(predicted, table[3 * x + y])

    def test_compositions(self):
        expected = [v for v in itertools.product(range(8), repeat=5) if sum(v) == 7]
        self.assertEqual(len(expected), 330)
        self.assertEqual(list(map(composition, range(330))), expected)
        for i in (-1, 330):
            with self.assertRaises(RuntimeError):
                composition(i)

    def test_all_byte_pairs(self):
        enc = list(map(composition, range(256)))
        for i, a in enumerate(enc):
            for j, b in enumerate(enc):
                cycles = 70 + 8 * sum(map(max, a, b))
                self.assertEqual(cycles, 126 + 4 * sum(abs(x - y) for x, y in zip(a, b)))
                self.assertEqual(cycles + 6 >= threshold(5, 8), i != j)


class Observer(unittest.TestCase):
    def test_counter(self):
        counter = counter_image()
        cell = decode(counter.words[0]).cell
        self.assertFalse(cell.transmit or cell.receive)
        self.assertEqual((counter.idle_enabled, cell.low_enabled, cell.high_enabled), (0, 1, 1))
        self.assertEqual(cell.low_cycles + cell.high_cycles + 2, 8)
        for word in itertools.product((False, True), repeat=8):
            for k in range(1, 10):
                out, read, hits = predict(regular(word, 7, 2), k, 8)
                self.assertEqual(out, sum(word) >= k)
                self.assertEqual(read, hits[-1] + 5)
                self.assertEqual(hits[:sum(word)], [i * 9 for i, b in enumerate(word) if b][:k])

    def test_counter_controls(self):
        self.assertEqual(predict(regular([True], 5, 2), 1, 8), (0, 5, [0]))
        self.assertEqual(predict(regular([True, False], 7, 2), 2, 4), (1, 9, [0, 4]))

    def test_label_wiring(self):
        def raw(*enabled):
            return labelled(0, [SimpleNamespace(levels=0, enabled=e) for e in enabled])
        self.assertEqual(raw(1, 3, 0, 0), (2, 2, 2, 2))  # quiet terminal, zero label
        self.assertEqual(raw(0, 7, 1, 0), (0, 0, 0, 0))  # missing label
        self.assertEqual(raw(0, 2, 0, 0), (3, 3, 3, 2))  # marked zero
        self.assertEqual(raw(2, 0, 1, 0), (1, 1, 1, 1))  # unmarked one
        self.assertEqual(raw(0, 0, 0), (3, 3, 3))  # no mask, select data one

    def test_selection(self):
        self.assertEqual(select("1010", "0010", 2), 1)
        self.assertEqual(select("0011", "0010", 2), 0)
        for a, b in itertools.product(range(16), repeat=2):
            mask, labels = f"{a:04b}", f"{b:04b}"
            wire = regular(map(int, mask), 7, 2)
            data = [(9 * i, int(bit)) for i, bit in enumerate(labels)] + [(35, 0)]
            for k in range(1, 6):
                bit = predict(wire, k, 8, data)[0]
                self.assertEqual(bit, select(mask, labels, k))

    def test_lost_fourth(self):
        hits = (True,) * 4
        missed = observe(regular(hits, 7, 5), 0, 3, 0, 4)
        self.assertEqual((missed.answer, missed.raw_time, missed.done), (0, 45, 57))
        self.assertEqual(missed.seen, ((0, 9), (15, 21), (27, 33)))
        fixed = observe(regular(hits, 7, 8), 0, 3, 0, 4)
        self.assertEqual((fixed.answer, fixed.raw_time, fixed.done), (1, 51, 63))

    def test_phase_boundary(self):
        # Consecutive hits give an exact negative witness when a phase is lost.
        for h, g, p, k in itertools.product(range(1, 12), range(1, 12), range(1, 8), (1, 2, 3, 4, 7, 32)):
            wire = regular((True,) * k, h, g)
            ok = all(observe(wire, 0, p, phase, k).answer for phase in range(p))
            self.assertEqual(safe(h, g, p, k), ok, (h, g, p, k))

    def test_arbitrary_small_words(self):
        for word in itertools.product((False, True), repeat=6):
            for h, g, period in [(7, 8, 3), (4, 2, 1), (4, 6, 2), (2, 10, 2)]:
                wire = regular(word, h, g)
                for k in range(1, 8):
                    self.assertTrue(safe(h, g, period, k))
                    for phase in range(period):
                        hit = observe(wire, 0, period, phase, k)
                        self.assertEqual(hit.answer, sum(word) >= k)


class Comparator(unittest.TestCase):
    def test_resident_words(self):
        images = [compare_source(1, 2, mode) for mode in ("eq", "le", "lt")]
        self.assertEqual([len(im.words) for im in images], [5] * 3)
        self.assertEqual(compare_latch().words, (0x401c000000000001, 2))
        self.assertEqual(compare_latch().idle_enabled, 1)
        self.assertEqual(len(compare_reader().words), 3)
        self.assertEqual([i for i in range(5) if images[0].words[i] != images[1].words[i]], [1])
        self.assertEqual([i for i in range(5) if images[1].words[i] != images[2].words[i]], [2])

    def test_clamp(self):
        def levels(*enabled):
            return compare_bus(0, [SimpleNamespace(enabled=e, levels=0) for e in enabled])
        self.assertEqual(levels(0, 0, 0, 1), (0, 0, 3, 3))
        self.assertEqual(levels(0, 0, 1, 1), (0, 0, 2, 2))
        self.assertEqual(levels(0, 7, 0, 0), (1, 1, 0, 0))
        self.assertEqual(levels(0, 1, 0, 0), (1, 1, 1, 1))
        self.assertEqual(reference("01", "11", 1, 1)[-1], 1)  # intentional failure

    def test_order_all_bytes(self):
        words = [format(x, "08b") for x in range(256)]
        for a, b in itertools.product(words, repeat=2):
            for mode, expected in (("eq", a == b), ("lt", a < b), ("le", a <= b)):
                self.assertEqual(reference(a, b, 1, 2, mode)[-1], expected, (a, b, mode))


class Logic(unittest.TestCase):
    def test_coverage(self):
        choices = logic.synthesize()
        self.assertEqual(set(choices), set(range(16)))
        reader = set()
        for code, shape in choices.items():
            self.assertLessEqual(shape.low + shape.high + 2, 5)
            a, b, c, d = logic.programs(shape)
            self.assertEqual([len(p.words) for p in (a, b, c, d)], [4, 4, 3, 3])
            reader.add(d.words)
            for x, y in itertools.product((0, 1), repeat=2):
                self.assertEqual(shape.value(x, y), (code >> (2*x+y)) & 1)
        self.assertEqual(len(reader), 1)

    def test_all_adjacent_symbols(self):
        for code, shape in logic.synthesize().items():
            for symbols in itertools.product(range(4), repeat=3):
                a = binary(s >> 1 for s in symbols)
                b = binary(s & 1 for s in symbols)
                levels, events, samples, done = logic.prediction(shape, a, b)
                self.assertEqual(binary(levels[t][0] for t in samples), logic.apply(code, a, b))
                self.assertEqual(events[-1], 27)
                self.assertLessEqual(max(done), 32)
                # Independently poll the raw high runs at the first eligible clock.
                for track, times, cursor, stride in ((1, events, 6, shape.low + shape.high + 2),
                                                     (2, samples, 13, 4)):
                    for target in times:
                        hit = next(i for i in range(cursor, len(levels)) if levels[i][track])
                        self.assertEqual(hit, target)
                        cursor = hit + stride

    def test_missing_terminal(self):
        self.assertEqual(logic.apply(6, "01001101", "00110101"), "01111000")
        self.assertEqual(logic.apply(6, "0", "0"), "0")
        wave, _, sample, _ = logic.prediction(logic.synthesize()[6], "0", "0", terminal=False)
        self.assertEqual(wave[sample[0]][0], 1)


class ChangingTable(unittest.TestCase):
    def test_payload(self):
        self.assertEqual([len(i.words) for i in table.programs()], [4, 4, 3, 3])
        self.assertEqual(table.payload([1, 2, 4, 8]), "0001010000101000")
        for invalid in ([], [-1], [True], [16]):
            with self.assertRaises(RuntimeError):
                table.payload(invalid)

    def test_every_adjacent_address_and_table(self):
        for p, q, phase in itertools.product(range(64), range(64), range(4)):
            a = binary(x & 32 for x in (p, q))
            b = binary(x & 16 for x in (p, q))
            ops = (p & 15, q & 15)
            wave, events, samples, ends = table.prediction(a, b, ops, phase)
            self.assertEqual(binary(wave[t][0] for t in samples),
                             binary((x >> (x >> 4)) & 1 for x in (p, q)))
            self.assertLessEqual(max(ends), 88)
            for track, active, stride, expected in ((1, 0, 5, events), (2, 1, 12, samples)):
                cursor = 10
                for target in expected:
                    hit = next(i for i in range(cursor, len(wave)) if wave[i][track] == active)
                    self.assertEqual(hit, target)
                    cursor = hit + stride

    def test_reading_the_boundary(self):
        wave, events, samples, _ = table.prediction("0", "0", [0], phase=1, shift=-1)
        self.assertEqual(samples, [events[2] + 5])
        self.assertEqual(wave[samples[0]][0], 1)
        self.assertEqual(table.output("0", "0", [0]), "0")


class Order(unittest.TestCase):
    def test_words_and_masks(self):
        a, b, c, d = programs()
        self.assertEqual(a.words, b.words)
        self.assertEqual(a.words, (0x4000001c00004, 0x80460000001, 0x40801800, 2))
        self.assertEqual(c.words, (0x401c000000000801, 2))
        self.assertEqual(d.words, (0x2c000000400004, 0x800000009, 2))
        self.assertEqual([gap(pulse_mask(j)) for j in range(4)], list(range(4)))
        self.assertEqual([FAST.frame(k) for k in range(4)], [(k, 0, 3) for k in range(4)])

    def test_reachable(self):
        states = FAST.states()
        self.assertEqual(len(states), 15)
        for (state, order), word in states.items():
            for s in range(4):
                o = order or (s & 1) - (s >> 1)
                self.assertIn((FAST.run(state, FAST.frame(s)), o), states)
            left = binary(x & 1 for x in word)
            right = binary(x >> 1 for x in word)
            result = prediction(left, right)[-1]
            self.assertEqual(result, CODES[order+1])
            self.assertEqual(binary(FAST.end(state, CLOSE.levels())[1]), result)
        self.assertIsNone(FAST.end(START, (0,)*6))

    def test_synthesis(self):
        solutions = search()
        expected = {(Body(0, 6, f, 2, 1), Pulse(2, 1, 1, h))
                    for f in (2, 3) for h in range(4, 11)}
        self.assertEqual({(b, p) for _, _, _, b, p in solutions}, expected)
        self.assertEqual(len(solutions), 14)
        for deadline, length, table, body, pulse in solutions:
            self.assertEqual(deadline, 12)
            self.assertEqual(length, pulse.height + 3)
            tie = (1, int(body.flag == 3 and pulse.height >= 7))
            self.assertEqual(table, ((0, 1), tie, (0, 0)))

    def test_both_timing_failures(self):
        self.assertEqual([prediction("01", "10", flag=k)[-1] for k in (1, 2, 3)],
                         ["00", "01", "01"])
        self.assertEqual([prediction("1", "0", flag=k)[-1] for k in (2, 3, 4)],
                         ["00", "00", "10"])

    def test_all_bytes(self):
        words = [format(i, "08b") for i in range(256)]
        for a, b in itertools.product(words, repeat=2):
            self.assertEqual(prediction(a, b)[-1], CODES[1 + (a > b) - (a < b)], (a, b))


class SerialTransmit(unittest.TestCase):
    def test_whole_clock_shifts(self):
        bits = sni.serial_bits(sni.fixture_frame())
        times = range(sni.STOP + 12)
        raw = [sni.Case("base").raw(t) for t in times]
        for shift in (-2, -1, 0, 1):
            with self.subTest(shift=shift):
                words = sni.image(shift).words
                self.assertEqual(words[:4] + words[5:], sni.image().words[:4] + sni.image().words[5:])
                levels = [sni.expected_pins(bits, t-shift) for t in times]
                _, seen, _ = sni.monitor(raw, levels)
                self.assertEqual(sni.phy_accepts(seen), shift >= -1)
                margin = sni.margin(bits, levels)
                if shift == -2:
                    self.assertEqual(margin, dict(wrong=2))
                else:
                    self.assertEqual(margin, dict(setup_ps=9879-20000*shift, hold_ps=24434+20000*shift))
        with self.assertRaises(RuntimeError):
            sni.image(-3)

    def test_input_dependence(self):
        altered = sni.Case("sparse", sparse=True)
        used = [t for t in range(-493, 11) if (altered.raw(t) ^ altered.input(t)) & 1 == 0]
        self.assertEqual(used, [2, 3, 4, 5, 7, 9, 10])
        self.assertEqual([altered.input(t) & 1 for t in used], [0, 0, 0, 1, 0, 0, 1])
        self.assertEqual({altered.input(t) for t in range(11, sni.STOP + 1)}, {0})

    def test_installed_words(self):
        self.assertEqual(sni.image().words, (11258999081009156, 5629499546796036,
                         1125899919425540, 5629499546796036, 817893392, 18065917961, 2))
        self.assertIsNone(decode(sni.image().words[5]).guard)
        self.assertEqual([sni.Case("base").refill(i) for i in range(1, 9)],
                         [138, 458, 778, 1098, 1418, 1738, 2058, 2378])

    def test_public_sampler(self):
        bits = sni.serial_bits(sni.fixture_frame())
        clocks = range(sni.STOP + 12)
        for width in (1, 2, 0):
            case = sni.Case("test", width)
            raw = [case.raw(t) for t in clocks]
            for slips in range(4):
                levels = [sni.expected_pins(bits, t, slips) for t in clocks]
                times, seen, stable = sni.monitor(raw, levels)
                self.assertEqual(times, list(range(25, 2901 + 5*int(slips == 3), 5)))
                self.assertEqual(sni.phy_accepts(seen), slips < 3)
                self.assertEqual(min(stable), max(1, 3-slips))
                if slips < 3:
                    self.assertEqual(tuple(seen), bits)
        moved = sni.Case("shift", slip=2)
        self.assertEqual([moved.raw(i) for i in range(344, 349)], [2, 2, 2, 3, 2])


class LaneSplit(unittest.TestCase):
    def test_aligned_marker_bounds(self):
        for p in range(2, 14):
            for r in range(1, 2*p+1):
                clocks = [line.Clock(r, phase) for phase in range(r)]
                self.assertEqual({c.age(p) for c in clocks}, set(range(1, r+1)))
                for c in clocks:
                    self.assertLessEqual(c.after(348*p)+2, c.after(352*p))
                    self.assertLessEqual(c.edge(c.after(352*p)), 354*p)
                for n in range(1, 8):
                    for jitter in range(3):
                        predicted = abs(r-p)*(4*n-int(r < p)) + jitter <= p
                        actual = all((354+4*i)*p+jitter < c.sample(p, i) <= (357+4*i)*p-jitter
                                     for c in clocks for i in range(n))
                        self.assertEqual(predicted, actual)

    def test_terminal_clock_slip(self):
        for p, d, margin in ((4100, 1, 0), (4099, 1, -1), (4099, -1, 0), (4098, -1, -1)):
            c = line.at_limit(p, d)
            self.assertEqual(c.age(p), p+d if d == 1 else 1)
            t = c.sample(p, 1024)
            self.assertEqual(min(t-(354+4096)*p-1, (357+4096)*p-t), margin)

    def test_wire_images(self):
        tx, even, odd = line.images()
        self.assertEqual(tx.words, (306192376, 17452500993, 2))
        self.assertEqual(even.words, (5629499534213124, 1125899906842628, 34359748609, 2))
        self.assertEqual(odd.words, (5629499534213124, 1125899906842628, 34359740449, 2))
        self.assertEqual(line.MAX_BITS, 65535)

    def test_wire_alignment(self):
        for n in (2, 31, 32, 33, 63, 64, 65, 128, 130, 1025):
            bits = line.fixture(n)
            self.assertEqual([t for t in range(354) if line.drive(bits, t, 0)], [348, 349, 350, 351])
            for lane in (0, 1):
                for shift in (-1, 0, 1):
                    # A receiver observes the level before its sampled edge.
                    chosen = [line.drive(bits, 355 + 4*i + shift, 0) for i in range(lane, n, 2)]
                    self.assertEqual(tuple(chosen), bits[lane::2])
            for delay in range(3):
                at_center = tuple(line.drive(bits, 355 + 4*i, delay) for i in range(n))
                self.assertEqual(at_center, bits if delay < 2 else bits[:64] + (False,)*max(0, n-64))

    def test_wire_credit(self):
        for n in (2, 64, 65, 70, 127, 128, 129, 1025):
            tx = line.tx_schedule(Port(4), line.fixture(n))
            self.assertEqual([t for t, _, _ in tx.frames[1:-1]], list(range(245, 245+4*n, 256)))
            for lane in (0, 1):
                count = (n+1-lane)//2
                rx = line.rx_schedule(Port(5), count)
                for j, (request, _, _) in enumerate(rx.frames[1:-2]):
                    full = 358+4*lane+8*(min(count, 32*(j+1))-1)
                    self.assertLess(full, request+90)
                    if count > 32*(j+1):
                        self.assertLess(request+91, full+256)

    def test_rx_only_framing(self):
        rx = command(0, Opcode.EXCHANGE0, tag=65537)
        full = transaction(rx)
        self.assertEqual(len(solo.short(rx)), 246)
        self.assertEqual([t for t in full if not t["csn"]],
                         [t for t in solo.short(rx) if not t["csn"]])
        self.assertEqual(solo.short(rx)[-1], full[0])
        with self.assertRaises(RuntimeError):
            solo.short(command(0, Opcode.START, expected_generation=1, bit_count=1))

    def test_lane_programs(self):
        for i, word in enumerate((34359752705, 34359742505)):
            self.assertEqual(lanes.receiver(i).words, (11258999068426244, word, 2))
            cell = decode(word).cell
            self.assertEqual((cell.low_cycles, cell.high_cycles), (1+5*i, 8-5*i))
            self.assertTrue(cell.receive and not cell.transmit)
        self.assertEqual(decode(solo.rx_image().words[1]).cell.high_cycles, 3)

    def test_parallel_host_scripts(self):
        bits = sni.serial_bits(sni.fixture_frame())
        tx = lanes.tx_script(Port(8), bits)
        rx = lanes.rx_script(Port(4))
        self.assertEqual((tx.end, rx.end), (3148, 3621))
        self.assertEqual([start for start, _, _ in rx.frames[1:-2]], list(range(320, 2881, 320)))
        self.assertEqual(sum(n for _, _, n in tx.frames), 2*245+9*248)
        self.assertEqual(sum(n for _, _, n in rx.frames), 2*245+10*248)
        with self.assertRaises(RuntimeError):
            rx.add(3620, Opcode.RELEASE, tag=65537)
        with self.assertRaises(RuntimeError):
            next(rx.play(0, []))


class Cycle(unittest.TestCase):
    def test_layers(self):
        self.assertFalse(cycle.oriented((1, 0, 2)))
        targets = {op for op in itertools.product(range(3), repeat=3) if cycle.oriented(op)}
        self.assertEqual(len(targets), 24)
        for gap in (False, True):
            layers = cycle.layers(gap)
            for _ in range(17+gap):
                self.assertTrue(set(next(layers)) < targets)
            self.assertEqual(set(next(layers)), targets)
            for op, word in cycle.library(gap).items():
                self.assertTrue(not gap or word.startswith("0"))
                for i in range(3):
                    q = 4*i
                    for v in word:
                        for tick in [v]*3 + ["1"]:
                            q = 8 if not q and tick == "1" else max(0, q-1)
                    self.assertEqual(q, 4*op[i])

    def test_tour(self):
        order = cycle.tour()
        orbit = list(cycle.transitions(order))
        self.assertEqual(len(orbit), 72)
        self.assertEqual({(a, f) for a, f, b in orbit},
                         set(itertools.product(range(3), cycle.library())))
        self.assertEqual(orbit[-1][-1], 0)

    def test_gaps(self):
        ops = cycle.tour()
        correct = [q for _, _, q in cycle.transitions(ops)]
        for lead, tail in itertools.product((False, True), repeat=2):
            period = 4*(17 + lead)
            budget = (len(ops)*period+8)//9 + 1
            table = cycle.library(lead)
            word = tuple(x == "1" for op in ops for x in table[op]) + (False,)*tail
            for shift in (-1, 0, 1, 2, 3):
                w, hits, taps, _ = cycle.predict(word, len(ops), budget, shift, period)
                self.assertEqual(len(hits), budget)
                result = [w[x][0] + 2*w[y][0] for x, y in zip(*taps, strict=True)]
                errors = [i for i, (a, b) in enumerate(zip(correct, result, strict=True)) if a != b]
                if shift in (-1, 3):
                    self.assertTrue(errors)
                else:
                    self.assertEqual(errors, ([] if lead else [41]) + ([] if tail else [71]) if shift else [])


class Parity(unittest.TestCase):
    def test_encoders(self):
        self.assertEqual(parity.encode("01"), "001111")
        a, b, c, d = parity.programs()
        self.assertEqual(a.words, b.words)
        self.assertEqual(a.words[1], 0x80400400801)
        self.assertEqual(c.words[1], 0x4004000010000011)
        self.assertEqual(d.words, (0x10400040, 0x800000049, 2))

    def test_events_and_completion(self):
        for n in range(1, 6):
            words = [f"{i:0{n}b}" for i in range(2**n)]
            for a, b in itertools.product(words, repeat=2):
                w, hits, taps, end = parity.predict(a, b)
                result, count = parity.reference(a, b)
                self.assertEqual(binary(w[t][0] for t in taps), result)
                self.assertEqual(len(hits), 2*n+1)
                self.assertEqual(sum(h >= 5+12*n for h in hits), 1+count//2)
                self.assertEqual(end[2], 10+12*n+3*count+count%2)

    def test_tail_and_skew(self):
        cases = [(0, 0, "00000001"), (0, 1, "00000000"), (1, 1, "00000000"),
                 (-1, 1, "11111111"), (2, 1, "11111111")]
        for shift, extra, value in cases:
            w, _, s, _ = parity.predict("0"*8, "1"*8, shift, extra)
            self.assertEqual(binary(w[t][0] for t in s), value)


class Carry(unittest.TestCase):
    def test_instructions(self):
        images = carry.programs()
        self.assertEqual(images[0], images[1])
        self.assertEqual([im.words for im in images[1:]], [
            (0x4000000400004, 0x80400000809, 2),
            (0x8000000000004, 0x4014000010001009, 2),
            (0x10400000, 0x8000018e9, 2)])
        self.assertEqual([im.idle_enabled for im in images], [1, 1, 0, 0])

    def test_rectangle(self):
        for entries in itertools.product(range(2), repeat=4):
            c, a, b, d = entries
            solutions = list(carry_search.combine([(c, 1)], [(a, 1), (b, 1)], [(d, 1)]))
            pairs = [codes for codes, _ in solutions
                     if sorted([codes[0] & codes[3], codes[1] & codes[2]]) == sorted([a, b])]
            self.assertEqual(bool(pairs), c & d == a & b)
            for p, q, r, s in pairs:
                self.assertEqual((p & r, q & s), (c, d))

    def test_synthesis(self):
        shortest, = carry_search.shortest(35)
        self.assertEqual((shortest.slot, shortest.length, shortest.hits, shortest.samples),
                         (3, 11, 6, 1 << 17))
        d = next(carry_search.designs(7, 5))
        self.assertEqual(d, carry_search.Design(7, 5, 7, 4, 1, 6, 2,
                         tuple(int(s[::-1], 2) for code in carry.CODES for s in code), 1 << 27))
        for design in [shortest, d]:
            n, k, p = design.length, design.slot, design.stride
            for a, b, c in itertools.product(range(2), repeat=3):
                mask = design.codes[a] & design.codes[2+b]
                inputs = [v for i in range(n) for v in [mask >> i & 1]*(k-1) + [1]]
                time = design.late if c else design.early
                events = []
                for tick, high in enumerate(inputs):
                    if high and tick >= time:
                        events.append(tick)
                        time = tick+p
                self.assertEqual(len(events), design.hits)
                self.assertEqual(time - n*k, design.late if a+b+c >= 2 else design.early)
                t = design.samples.bit_length()-1
                self.assertEqual(any(p+1-design.low <= t-s <= p+1 for s in events), (a+b+c) % 2)

    def test_words(self):
        for a, b in itertools.product(range(32), repeat=2):
            pins, hits, samples, _ = carry.predict(a, b, 6)
            self.assertEqual(len(hits), 24)
            self.assertEqual(sum(pins[t][0] << i for i, t in enumerate(samples)), a+b)

    def test_tight_sample(self):
        for shift, value in ((-1, 453), (0, 198), (1, 130)):
            pins, hits, samples, _ = carry.predict(108, 90, 9, shift)
            self.assertEqual(sum(pins[t][0] << i for i, t in enumerate(samples)), value)
            self.assertEqual([h - 5 - 35*i for i, h in enumerate(hits[3::4])],
                             [29, 29, 29, 34, 34, 34, 34, 29, 29])

    def test_long_scripts(self):
        for n in (9, 10, 31, 32, 33, 9362):
            p, q, c, d = carry.scripts([Port(4) for _ in range(4)], 65537, *carry.encode(0, 1, n), n)
            self.assertEqual(len(p.frames), len(q.frames))
            self.assertEqual(len(p.frames), (7*n+63)//64+2)
            self.assertEqual(len(c.frames), 2)
            self.assertEqual(len(d.frames), (n+31)//32+3)


class Feedback(unittest.TestCase):
    def test_exact_length(self):
        self.assertEqual(len(feedback.graph()[0]), 36)
        counts = []
        for layer in feedback.layers("0"*24):
            counts.append(len(layer))
            if len(counts) == 23:
                self.assertEqual(set(feedback.OPERATIONS)-set(layer), {(4, 0, 1, 2, 3)})
        self.assertLess(max(counts[:-1]), 3125)
        self.assertEqual(counts[-1], 3125)
        for i, s in enumerate(feedback.PHASES):
            self.assertEqual(feedback.symbol(s, 1), feedback.PHASES[(i+1) % 5])

    def test_conditional_library(self):
        first, _ = feedback.run(feedback.FIRST, feedback.PREFIX[1:])
        self.assertEqual(first, feedback.PHASES[0])
        book = feedback.library()
        self.assertEqual(set(book), set(feedback.OPERATIONS))
        self.assertEqual(book[feedback.IDENTITY], feedback.QUIET)
        quiet = int(feedback.QUIET, 2)
        for f, w in book.items():
            self.assertEqual(len(w), 32)
            self.assertEqual(int(w, 2) & quiet, quiet)
            for i, s in enumerate(feedback.PHASES):
                y, taps = feedback.run(s, w)
                self.assertEqual(y, feedback.PHASES[f[i]])
                self.assertEqual(taps[-4:], feedback.SIGNATURES[f[i]])

    def test_tour(self):
        seen = set()
        for ops in feedback.batches():
            send = feedback.offer(ops)
            choose = feedback.choose([True]*len(ops))
            n = len(send)
            self.assertLessEqual(n, 65535)
            budgets = tuple((4*n+p-1)//p+1 for p in (6, 11))
            (_, u, _), _ = feedback_pins.predict(send, choose, budgets, None, 1)
            expected = list(feedback.trace(ops, [True]*len(ops)))
            self.assertEqual(feedback.decode(binary(u[:4*n:4])), expected)
            seen.update(zip([0]+expected[:-1], ops, strict=True))
        self.assertEqual(len(seen), 5**6)

    def test_independent_hosts(self):
        ops = list(feedback.OPERATIONS[::43])
        for use in ([True]*len(ops), [False]*len(ops), [i % 3 == 0 for i in range(len(ops))]):
            left, right = feedback.offer(ops), feedback.choose(use)
            budgets = tuple((4*len(left)+p-1)//p+1 for p in (6, 11))
            (_, u, _), _ = feedback_pins.predict(left, right, budgets, None, 1)
            self.assertEqual(feedback.decode(binary(u[:4*len(left):4])), list(feedback.trace(ops, use)))

    def test_frozen_configuration(self):
        a, b, c, e = feedback_pins.programs()
        self.assertEqual(a.words, b.words)
        self.assertEqual([image.words for image in (a, c, e)],
                         [(8847636830225, 2), (5629499534213124, 4615063718416351249, 2),
                          (5629499534213124, 4624070917671106561, 2)])
        self.assertEqual([p.idle_enabled for p in (a, b, c, e)], [1, 1, 0, 1])


class Clocked(unittest.TestCase):
    def test_trace_comparison_identifies_edge_and_field(self):
        reference = bytes(60)
        compare(reference, reference, "clean")
        for field, column in (("preRaw", 19), ("postEnabled", 16), ("preMiso", 12)):
            altered = bytearray(reference)
            altered[20 + column] ^= 1
            with self.assertRaisesRegex(RuntimeError, f"reader edge 2 {field} source=0 simulator=1"):
                compare(reference, altered, "reader")
        with self.assertRaisesRegex(RuntimeError, "reader length"):
            compare(reference, reference[:-20], "reader")

    def test_framing(self):
        port = Port(6)
        start = port.issue(Opcode.START, expected_generation=1, bit_count=8)
        short = data(port, 65537, "10100101")
        full = data(port, 65537, "10" * 32)
        self.assertEqual([r.sequence for r in (start, short, full)], [6, 7, 8])
        self.assertEqual([short.opcode, full.opcode], [Opcode.EXCHANGE32, Opcode.EXCHANGE64])
        self.assertEqual(short.payload & (2**64-1), 0xa5 << 56)
        for request, duration in ((start, 245), (short, 248), (full, 248)):
            frame = transaction(request)
            self.assertEqual(len(frame), duration)
            nibbles = [p["mosi"] for p in frame[:90] if p["sck"]]
            self.assertEqual(len(nibbles), 44)
            self.assertEqual(int("".join(f"{x:x}" for x in nibbles), 16), request.packet)
            self.assertEqual(decode_request(request.packet), request)

    def test_response_at_exact_edges(self):
        request = command(5, Opcode.EXCHANGE0, tag=65537)
        samples = [dict(ready=False, miso=0) for _ in range(248)]
        samples[-106]["ready"] = True
        packet = "5a2000050000000000000000000100010000000002400a00864e"
        for q, digit in zip(samples[-104:-1:2], packet, strict=True):
            q["miso"] = int(digit, 16)
        self.assertEqual(receive(request, samples).rx_bits, (False,))
        samples[-2]["miso"] ^= 1
        with self.assertRaises(StreamProtocolError):
            receive(request, samples)
        samples[-106]["ready"] = False
        with self.assertRaises(RuntimeError):
            receive(request, samples)


class WireCut(unittest.TestCase):
    class Toggle:
        def __init__(self, enabled):
            self.snapshot = SimpleNamespace(enabled=enabled, levels=0, busy=True)

        def tick(self, *, drive, **pins):
            self.snapshot.enabled ^= 1
            return {"edge_inputs": drive.levels}

    def test_sampling_does_not_depend_on_python_order(self):
        nodes = [self.Toggle(1), self.Toggle(0)]
        net = Network(nodes, periods=(2, 3), phases=(0, 0))
        for _ in range(6):
            net.step()
        self.assertEqual(net.changes, [(0, (2, 2)), (6, (3, 3)), (8, (2, 2))])

    def test_strong_high_is_not_a_release(self):
        with self.assertRaises(RuntimeError):
            open_drain([SimpleNamespace(levels=1, enabled=1)], 1)

    def test_bounded_run_detects_unfinished_node(self):
        with self.assertRaises(TimeoutError):
            Network([self.Toggle(1)]).settle(3)

    def test_distinct_hosts_on_shared_edge(self):
        net = Network([self.Toggle(1), self.Toggle(0)], periods=(2, 3))
        self.assertEqual([r["edge_inputs"] for r in net.step(parallel=[{}, {}])], [2, 2])
        with self.assertRaises(RuntimeError):
            net.step(parallel=[{}, {}])

    def test_hosts_on_separate_clocks(self):
        net = Network([self.Toggle(1), self.Toggle(0)], periods=(2, 3))
        active = []
        for _ in range(5):
            obs = net.step(per_clock=[{}, {}])
            active.append([r is not None for r in obs])
        self.assertEqual(active, [[True, True], [True, False], [False, True],
                                  [True, False], [True, True]])
        with self.assertRaises(RuntimeError):
            net.step(target=0, per_clock=[{}, {}])


if __name__ == "__main__":
    unittest.main()
