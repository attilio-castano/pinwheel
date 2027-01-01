import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex import Tape, rest
from collective.duplex_install import install
from collective.flow_register import Layout
from streaming_transport import Opcode, decode_request


class Planning(unittest.TestCase):
    def test_service_before_execution(self):
        for n in (0, 1, 4, 5, 6, 7, 8, 19, 63, 64, 65, 235):
            q = 3
            t = Tape(q, (rest(3),)*n, (0,)*n, "0"*(n+1))
            b = install(t).budget()
            # The five payload families, including padding in the streams.
            lengths = [8*n+13]*q+[6*n+6, 8*n+12, 6*n+7, n+1]
            devices = 3*q+6
            exchanges = 2+sum((k+63)//64 for k in lengths)
            wall = max(1983, 1863+28*n)
            self.assertEqual(b["devices"], devices)
            self.assertEqual(b["words"], 2*devices)
            self.assertEqual(b["nets"], q+5)
            self.assertEqual(b["tx_bits"], sum(lengths))
            self.assertEqual(b["commands"], 5*devices+exchanges)
            self.assertEqual(b["service"], 5*245*devices+248*exchanges)
            self.assertEqual(b["service_fast_ports"]+b["service_slow_ports"], b["service"])
            self.assertEqual(b["wall"], wall)
            self.assertEqual(b["edges"], (4*q+9)*wall-(q+3)*736)

    def test_one_bit_programming(self):
        b = Layout(3, 2)
        zeros = (0,)*8
        edit = zeros[:5]+(4,)+zeros[6:]
        plans = [install(b.program(5, [f], 2).split("01")) for f in (zeros, edit)]
        self.assertEqual(plans[0].budget(), plans[1].budget())
        self.assertEqual(plans[0].wires, plans[1].wires)
        self.assertEqual(plans[0].images, plans[1].images)
        changed = []
        for j, (u, v) in enumerate(zip(*(p.frames for p in plans), strict=True)):
            for (s, a), (t, c) in zip(u, v, strict=True):
                self.assertEqual(s, t)
                if a != c:
                    p, q = decode_request(a), decode_request(c)
                    self.assertEqual(p.opcode, Opcode.EXCHANGE64)
                    changed.append((j, p.logical ^ q.logical))
        site, step = b.coordinate(5, 2)
        self.assertEqual(changed, [(site, 1 << (63-(6*(step+1)+3) % 64))])


if __name__ == "__main__":
    unittest.main()
