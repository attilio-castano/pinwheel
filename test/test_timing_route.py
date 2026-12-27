"""Site and selection controls independent of OpenDB and retained evidence."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_route as route
from timing_route_worker import Sites, SITE, HEIGHT


class Placement(unittest.TestCase):
    def test_adjacent_sites_and_split(self):
        f = {"a": (0, 0, SITE * 3, "R0"), "b": (SITE * 3, 0, SITE * 2, "R0")}
        s = Sites(f, [])
        self.assertEqual(s.take((SITE * 3, HEIGHT // 2), SITE * 2), (SITE * 2, 0, "R0", 0))
        self.assertEqual(s.touched, {"a", "b"})
        self.assertEqual(s.take((SITE * 3, HEIGHT // 2), SITE * 2)[:2], (0, 0))
        with self.assertRaises(ValueError):
            s.take((0, 0), SITE * 2)
        self.assertEqual(len(s.used), 4)

    def test_blockage_hole_and_orientation(self):
        fill = {"f": (0, 0, SITE * 5, "MX")}
        with self.assertRaises(ValueError):
            Sites(fill, [(SITE * 2, 0, SITE * 3, HEIGHT)]).take((0, 0), SITE * 3)
        for origin, orient in [(SITE * 6, "MX"), (SITE * 5, "R0")]:
            with self.assertRaises(ValueError):
                Sites({**fill, "other": (origin, 0, SITE * 3, orient)}, []).take((0, 0), SITE * 6)
        with self.assertRaises(ValueError):
            Sites({**fill, "overlap": (0, 0, SITE, "R0")}, [])

    def test_unimplementable(self):
        for key, kind in [("x", "buf_1"), ("x/D", "none"), ("x/D", "keep"), ("x/D", "inv_1")]:
            with self.assertRaises(ValueError):
                route.select({}, {key: kind}, "all")
