"""Checks shared by interaction compilers and their independent pin replays."""
from dataclasses import replace

from streaming_transport import decode_request, decode_response


def require(value, message):
    if not value:
        raise RuntimeError(message)


def natural(i):
    return type(i) is int and i >= 0


def interval(t, n):
    return ((1 << n)-1) << t


def levels(bus, length):
    return bytes(sum(((x >> t) & 1) << b for b, x in enumerate(bus)) for t in range(length))


def match(i, field, actual, expected):
    """Locate the first disagreement on a full pre-edge trace."""
    if actual == expected:
        return
    for t, (x, y) in enumerate(zip(actual, expected)):
        if x != y:
            raise RuntimeError(f"Chip {i} at pre-edge {t}: {field} {x}, expected {y}")
    require(len(actual) == len(expected),
            f"Chip {i}: {field} length {len(actual)}, expected {len(expected)}")


def paired(a, b, field, mask, owner=None):
    """Check constant equipment, service, host timing and all except one request bit."""
    for key in ("programs", "boot", "commands", "service", "wall", "nets", "release",
                "tx_bits", "rx_bits", "rx_port", "periods", "shifts"):
        require(a[key] == b[key], f"Different {key}")
    changes = []
    for i, (u, v) in enumerate(zip(a["frames"], b["frames"], strict=True)):
        for (t, x), (s, y) in zip(u, v, strict=True):
            require(t == s, "Data-dependent service")
            if x != y:
                left, right = map(decode_request, (x, y))
                require(left.opcode == right.opcode == field and left.logical ^ right.logical == mask,
                        f"Unexpected change on {i}")
                changes.append(i)
    require(len(changes) == 1 and (owner is None or changes == [owner]), f"Changed chips {changes}")
    replies = []
    for i, (u, v) in enumerate(zip(a["packets"], b["packets"], strict=True)):
        for j, (x, y) in enumerate(zip(u, v, strict=True)):
            if x != y:
                left, right = (decode_response(int(k, 16)) for k in (x, y))
                require(left.rx_valid == 1 and replace(left, data=1-left.data) == right,
                        "Unexpected returned information")
                replies.append((i, j))
    require(replies == [(a["rx_port"], 1)], f"Unexpected changed RX positions {replies}")
