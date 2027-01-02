"""A deterministic serial comparator for group compatibility.

Adapt the prefix schedule of Kowshik and Kumar, section III-A
(https://arxiv.org/pdf/1105.1242#page=8), to report new supplies.
All messages are binary and self-delimiting, including empty cases.
The final veto bits are separate. No computation is charged.
"""
from streaming_wire_cases import require

from .programs import binary


def width(n):
    """Exact ceiling of log2 for positive n."""
    return (n-1).bit_length()


def extra(m):
    """No rounding allowance needed if the remaining radix is dyadic."""
    return int(bool(m & (m-1)))


def worst(r, k):
    require(r >= 2 and k >= 1, "Nonempty problem")
    return width((r+1)**k) + sum(map(extra, range(1, r+1))) + r


def intervals(m, u):
    """One interval per possible number of new supplies, shortest first.

    With m speakers and u unresolved items, every set of c fresh
    supplies leaves a budget of ceil(log2(m**(u-c))) for the next
    stage, before its own rounding allowances. There are C(u,c)
    such messages. The Kraft sum is at most one by the binomial
    theorem. Generate the canonical prefix code using integers.
    """
    require(m > 0 and u > 0, "Empty message")
    start = length = 0
    size = 1
    total = width((m+1)**u) + extra(m)
    remaining = m**u
    for c in range(u+1):
        n = total-width(remaining)
        require(n >= length, "Prefix order")
        start <<= n-length
        length = n
        require(start+size <= 1 << length, "Prefix capacity")
        yield c, length, start, size
        start += size
        remaining //= m
        size = size*(u-c)//(c+1)


def rank(bits, count, size):
    """Order fixed-weight words lexically with a one first."""
    index = 0
    for n, high in zip(range(len(bits), 0, -1), bits, strict=True):
        first = size*count//n
        if high:
            count -= 1
            size = first
        else:
            size -= first
            index += first
    require(size == 1 and count == 0, "Weight")
    return index


def unrank(u, count, size, index):
    word = []
    for n in range(u, 0, -1):
        first = size*count//n
        word.append(index < first)
        if index < first:
            count -= 1
            size = first
        else:
            index -= first
            size -= first
    require(index == 0 and count == 0, "Index")
    return tuple(word)


def pack(m, word):
    require(word and all(type(x) is bool for x in word), "Nonempty Boolean word")
    weight = sum(word)
    for c, length, start, size in intervals(m, len(word)):
        if c == weight:
            return format(start+rank(word, c, size), f"0{length}b")
    raise RuntimeError("No interval")


def unpack(m, u, stream):
    """Stop reading exactly when the next prefix is complete."""
    n = value = 0
    for c, length, start, size in intervals(m, u):
        while n < length:
            bit = next(stream, None)
            require(bit in ("0", "1"), "Truncated or invalid supply message")
            value = 2*value + int(bit)
            n += 1
        if start <= value < start+size:
            return unrank(u, c, size, value-start)
    raise RuntimeError("Unassigned prefix")


def pending(indices, word):
    return [j for j, sent in zip(indices, word, strict=True) if not sent]


def encode(roles):
    indices = list(range(roles.width))
    messages = []
    r = len(roles.items)
    for i, row in enumerate(roles.items):
        if not indices:
            break
        word = tuple(row[j] == "2" for j in indices)
        messages.append(pack(r-i, word))
        indices = pending(indices, word)
    if indices:
        messages.append(binary(any(row[j] == "0" for j in indices) for row in roles.items))
    return "".join(messages)


def decode(r, k, transcript):
    stream = iter(transcript)
    indices = list(range(k))
    for m in range(r, 0, -1):
        if not indices:
            break
        indices = pending(indices, unpack(m, len(indices), stream))
    accept = True
    if indices:
        for _ in range(r):
            v = next(stream, None)
            require(v in ("0", "1"), "Truncated or invalid veto")
            accept &= v == "0"
    require(next(stream, None) is None, "Unexpected suffix")
    missing = set(indices)
    return binary(i not in missing for i in range(k)), accept
