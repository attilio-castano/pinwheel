"""Recompile the reference firmware from Flow and compare the entire image."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import protocols as p
from collective.contacts import Every
from collective.sensor_clock import Reader, Trial
from streaming_compile import jtag_image
from streaming_ready_compile import WaitLimit, i2c_image, spi_image
from streaming_ready_ethernet import ethernet_sni_image
from streaming_ready_hx711 import hx711_image
from streaming_uart_compile import uart_image
from streaming_uart_legacy_cases import ready_image


class Peripherals(unittest.TestCase):
    def test_hx711(self):
        for mode, low, limit in product(("A128", "B32", "A64"), (1, 4, 5, 256), (None, 1, 255)):
            self.assertEqual(p.hx711(mode, low=low, within=limit).compile(),
                             hx711_image(mode, data_low_ticks=low, wait_limit=WaitLimit(limit)))
        a, b = Trial("A64", -1, Reader()).scripts()
        self.assertEqual((a.inspect(24).rx_bits, b.inspect(3).rx_bits), (24, 3))
        self.assertEqual(b.inspect(3).questions[-1].first.earliest, 244)
        self.assertEqual(Reader(align=True).script().inspect(3).questions[1].first.earliest, 238)

    def test_uart(self):
        for q, pin in product(range(4, 129), range(2)):
            script = p.uart(q, pin=pin)
            self.assertEqual(script.compile(), uart_image(q, pin))
            idle, start, check, data, stop = script.inspect(8).questions
            t = start.first.earliest
            self.assertIsNone(idle.first.latest)
            self.assertEqual((check.first.earliest-t, data.first.earliest-t, stop.first.earliest-t),
                             (2*q, 6*q, 38*q))

    def test_duplex(self):
        self.assertEqual(p.jtag().compile(), ready_image("jtag"))
        self.assertEqual(p.spi().compile(), ready_image("spi"))
        for half in range(3, 257):
            for mode in (0, 2):
                self.assertEqual(p.spi(half, mode=mode).compile(), spi_image(half, mode=mode))
            actual, original = p.jtag(half).compile(), jtag_image(half)
            self.assertEqual((actual.words, actual.idle_levels, actual.idle_enabled),
                             (original.words, original.idle_levels, original.idle_enabled))

    def test_i2c(self):
        for low, high, wait in product((3, 4, 256), (3, 4, 256), (3, 31, 255)):
            source = p.i2c(low, high, within=wait, peer_tco=low-3, stretch=wait-3)
            reference = i2c_image(low, high, wait, peer_tco=low-3, stretch_bound=wait-3)
            self.assertEqual(source.compile(), reference)
        timing = p.i2c().inspect(585)
        self.assertEqual((timing.tx_bits, timing.rx_bits), (585, 585))
        self.assertEqual(timing.questions[1].first.latest, 77)

    def test_ethernet(self):
        # One image polls each bit. With the other, every subsequent
        # transition follows from the period and the refill schedule.
        self.assertEqual(p.sni(6).compile(), ethernet_sni_image())
        self.assertEqual(p.sni().steps[-1], Every(5, at=2, drive=("01", "01"), send=0))
        self.assertEqual(p.sni().compile().certificate.words_sha256,
                         "f46c98aa7dfa57c15ae2d391f5e2d3323e54db3a1d5977ab092006fc4dd835bc")
        self.assertEqual([p.sni(n).inspect(576).tx_bits for n in (5, 6)], [576, 576])

    def test_contracts(self):
        for bad in (lambda: p.spi(mode=1), lambda: p.jtag(2), lambda: p.uart(3),
                    lambda: p.hx711("B128"), lambda: p.hx711(within=0),
                    lambda: p.i2c(low=3), lambda: p.i2c(within=30),
                    lambda: p.sni(4), lambda: p.sni(6, shift=1)):
            with self.assertRaises(ValueError):
                bad().compile()
