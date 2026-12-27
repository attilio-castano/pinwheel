"""Host-only select preparation on a sequence of real frame shapes."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_select as sel


def packet_rows(words):
    # Isolate the relevant I²C write burst between four upload commits.
    p = sel.protocol
    n = len(words)
    data = [p.command(0, p.Opcode.COMMIT, count=1)]
    data.extend(p.command(i + 1, p.Opcode.WRITE, address=i, word=w) for i, w in enumerate(words))
    data.extend(p.command(n + i, p.Opcode.COMMIT, count=(n if i == 1 else 1)) for i in range(1, 4))
    stream = []
    for frame in data:
        for j in range(88):
            nibble = (frame.packet >> (172 - 4 * (j // 2))) & 15
            stream.append((len(stream) + 1, 0, 0, j % 2, nibble))
        stream.append((len(stream) + 1, 0, 1, 0, 0))
    stream.extend((i, 0, 1, 0, 0) for i in range(len(stream) + 1, 22324))
    return stream


def settled(index, preload=False):
    level = 4 if index == 15288 or (preload and (index == 5670 or 13006 <= index < 15288)) else 0
    return (index, *([0] * (sel.LEVEL - 1)), level, 4 if index >= 15288 else 0, 1, 1, 0)


class Select(unittest.TestCase):
    def test_only_second_commit_and_its_crc(self):
        words = sel.behavior.i2c_image().words
        a = packet_rows(words)
        b = sel.preload(a)
        self.assertEqual(sum(x != y for x, y in zip(a, b, strict=True)), 10)
        p = sel.protocol
        changes = [(x, y) for x, y in zip(sel.requests(a), sel.requests(b), strict=True) if x != y]
        n = len(words)
        (original, start), (updated, same) = changes[0]
        self.assertEqual((len(changes), start), (1, same))
        self.assertEqual(updated, p.command(n + 1, p.Opcode.COMMIT, count=n, idle_levels=4))
        self.assertEqual(original, p.command(n + 1, p.Opcode.COMMIT, count=n))
        with self.assertRaises(ValueError):
            sel.preload(b)
        with self.assertRaises(ValueError):
            sel.preload(packet_rows([words[0] ^ 1, *words[1:]]))
        with self.assertRaises(ValueError):
            sel.preload(a[:-1])

    def test_no_wire_difference_or_joint_transition(self):
        a = [settled(i) for i in range(1, 15290)]
        b = [settled(i, True) for i in range(1, 15290)]
        self.assertEqual(sel.compare(a, b)["lead_cycles"], 2282)
        for i, field in ((13006, sel.LEVEL), (15287, sel.ENABLE), (15288, sel.LEVEL),
                         (15289, sel.LEVEL), (2500, 5), (100, sel.ENABLE + 1)):
            bad = b.copy()
            row = list(bad[i - 1])
            row[field] ^= 4
            bad[i - 1] = tuple(row)
            with self.assertRaises(ValueError):
                sel.compare(a, bad)
