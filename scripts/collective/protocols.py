"""Peripheral programs in Flow. Each returns editable source.

These specify the pins and timing. Bit order, transfer length, framing,
the peer and service of the host queues remain protocol contracts.
"""
from streaming_compile import integer

from .contacts import Every, Hold, Script, Wait


def hx711(mode="A128", *, low=4, within=None):
    """START 24. DOUT on input 0. PD_SCK on output 0, low at rest."""
    extra = {"A128": 0, "B32": 1, "A64": 2}
    if mode not in extra:
        raise ValueError("Choose A128, B32 or A64")
    integer(low, 1, 256, "Data low time")
    # The return to the initial drive already produces the 25th rise.
    select = Hold(12, "1", change=(7, "0"))
    return Script(Wait("0", drive="0", within=within),
                  Every(6+low, at=5, drive=("1", "0"), sample=0),
                  *(select,)*extra[mode],
                  Wait("1", drive="1", within=12), idle="0")


def uart(quarter=4, *, pin=0):
    """START 8. Poll for idle then start, test start and stop at their centers."""
    integer(quarter, 4, 128, "UART quarter bit")
    integer(pin, 0, 1, "RX input")
    high, low = "-"*pin+"1", "-"*pin+"0"
    half = Hold(2*quarter-2, change=(quarter-1, ""))
    return Script(Wait(high), Wait(low), half, Wait(low, within=1),
                  Hold(2*quarter-1, change=(quarter-1, "")),
                  Every(4*quarter, at=2*quarter-1, sample=pin),
                  half, Wait(high, within=1))


def spi(half=4, *, mode=0):
    """One duplex bit per count. MOSI, SCLK, CS on outputs 0..2. MISO on 0."""
    integer(half, 3, 256, "SPI half cycle")
    if type(mode) is not int or mode not in (0, 2):
        raise ValueError("Use SPI mode 0 or 2")
    lo, hi = ("000", "010") if mode == 0 else ("010", "000")
    select = Hold(2*half+2, lo, change=(half+1, lo))
    return Script(select, Every(2*half+1, at=half, drive=(lo, hi), send=0, sample=0),
                  select, idle=lo[:2]+"1")


def jtag(half=4):
    """Shift DR. TDI, TCK, TMS on outputs 0..2. TDO on input 0."""
    integer(half, 3, 256, "JTAG half cycle")

    def move(path):
        for bit in path:
            yield Hold(2*half+2, "00"+bit, change=(half+1, "01"+bit))

    shift = Every(2*half+1, at=half, drive=("000", "010"),
                  send=0, sample=0, last=("001", "011"))
    return Script(*move("111110100"), shift, *move("10"), idle="000")


def i2c(low=4, high=4, *, within=31, peer_tco=1, stretch=28):
    """SCL on 0, SDA on 1. Host supplies data and ACK roles. No NACK branch."""
    integer(low, 3, 256, "SCL low time")
    integer(high, 3, 256, "SCL high time")
    integer(within, 1, 255, "I²C polls")
    integer(peer_tco, 0, 253, "Target output delay")
    integer(stretch, 0, 252, "Target stretch")
    if low < peer_tco+3 or within < stretch+3:
        raise ValueError("Allow three clocks beyond the target delay and stretch bounds")
    setup = Hold(2*high+2, "-0", change=(high+1, "-0"))
    bits = Every(low+high+2, at=low+1, drive=("0", ""), send=1, drain=True,
                 until="1", within=within, sample=1)
    stop = Hold(low+high+2, "00", change=(low+1, "00"))
    return Script(Wait("11", within=within), setup, bits, stop,
                  Wait("1", drive="-0", within=within), setup)


def sni(clocks=5, *, shift=0):
    """TX only. Arm on 1, align to TX_CLK on 0. TXD and TX_EN on outputs 0,1.

    Five clocks per bit uses a fixed cadence. The earlier six-clock
    contract polls the PHY every bit. The two need different clocks.
    """
    integer(clocks, 5, 6, "Core clocks per bit")
    integer(shift, -2, 1, "Phase experiment")
    align = tuple(Wait(pattern, drive="00") for pattern in ("-1", "1", "0", "1"))
    data = ("01", "01")
    if clocks == 6:
        if shift:
            raise ValueError("Phase shift applies only to the periodic image")
        return Script(*align, Every(4, at=2, drive=data, send=0, until="1"), idle="00")
    return Script(*align, Hold(8+shift, "00", change=(4, "00")),
                  Every(5, at=2, drive=data, send=0), idle="00")
