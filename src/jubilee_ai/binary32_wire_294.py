"""V3-A05. Raw unsigned binary32 words in, 37-byte big-endian states, raw word out.

The two high padding bits (uniform) or three (split) must be clear.
No leaf counter travels on the wire. Use reduce / send for count checks.
"""
from __future__ import annotations

from enum import Enum, auto
from typing import Iterable

B = 1 << 23
M = ((1 << 24) - 1) << 253
K = 65536
N = K // 2
SIGN = 1 << 31
INF = 255 << 23
NAN = INF | (1 << 22)


class Tag(Enum):
    MINUS_ZERO = auto()
    POS_INF = auto()
    NEG_INF = auto()
    NAN = auto()


def _unsigned(x: int, width: int) -> int:
    if type(x) is not int or x < 0 or x.bit_length() > width:
        raise ValueError(f"expected unsigned {width}-bit integer")
    return x


def lattice(word: int) -> int | Tag:
    """Decode a raw uint32 bit pattern. Preserve minus zero as a separate tag."""
    _unsigned(word, 32)
    exp, frac = (word >> 23) & 255, word & (B - 1)
    if exp == 255:
        if frac:
            return Tag.NAN
        return Tag.NEG_INF if word & SIGN else Tag.POS_INF
    if word == SIGN:
        return Tag.MINUS_ZERO
    z = (B + frac) << (exp - 1) if exp else frac
    return -z if word & SIGN else z


def round_to_binary32_rne(z: int, all_negative_zero: bool = False) -> int:
    """Single rounding from signed least-subnormal units."""
    if type(z) is not int or type(all_negative_zero) is not bool:
        raise TypeError("expected an integer and a bool")
    a = abs(z)
    if not a:
        return SIGN if all_negative_zero else 0
    shift = min(253, max(0, a.bit_length() - 24))
    d = 1 << shift
    q, r = divmod(a, d)
    if r + r > d or (r + r == d and q & 1):
        q += 1
    return (SIGN if z < 0 else 0) | min(INF, shift * B + q)


def decompose(magnitude: int, negative: bool = False) -> tuple[int, ...]:
    """Return twelve same-sign words including any zero digits."""
    if type(magnitude) is not int or not 0 <= magnitude <= M or type(negative) is not bool:
        raise ValueError("expected a magnitude in [0,M] and a Boolean sign")
    sign = SIGN if negative else 0
    out = []
    for s in range(0, 254, 23):
        digit = magnitude >> s
        if s < 253:
            digit &= B - 1
        a = digit << s
        if a < B:
            bits = a
        else:
            k = a.bit_length() - 24
            bits = ((k + 1) << 23) | ((a >> k) - B)
        out.append(sign | bits)
    return tuple(out)


def _add(x: int | Tag, y: int | Tag) -> int | Tag:
    if x is Tag.MINUS_ZERO:
        return y
    if y is Tag.MINUS_ZERO:
        return x
    if type(x) is int:
        return x + y if type(y) is int else y
    if type(y) is int or x is y:
        return x
    return Tag.NAN


def _finish(x: int | Tag) -> int:
    if type(x) is int:
        return round_to_binary32_rne(x)
    return {Tag.MINUS_ZERO: SIGN, Tag.POS_INF: INF,
            Tag.NEG_INF: SIGN | INF, Tag.NAN: NAN}[x]


class _Wire:
    BITS: int
    LIMIT: int
    BYTES = 37

    @classmethod
    def pack(cls, code: int) -> bytes:
        return _unsigned(code, cls.BITS).to_bytes(cls.BYTES, "big")

    @classmethod
    def unpack(cls, state: bytes) -> int:
        if type(state) is not bytes or len(state) != cls.BYTES:
            raise ValueError("expected exactly 37 bytes")
        return _unsigned(int.from_bytes(state, "big"), cls.BITS)

    @classmethod
    def _encode(cls, x: int | Tag) -> bytes:
        m = cls.LIMIT * M
        d = 2 * m + 1
        if type(x) is int:
            if abs(x) > m:
                raise OverflowError(f"wire state magnitude {abs(x)} exceeds LIMIT*M={m}")
            return cls.pack(1 + x % d)
        if x is Tag.MINUS_ZERO:
            return cls.pack(0)
        return cls.pack(d + (1 if x is Tag.POS_INF else 2 if x is Tag.NEG_INF else 3))

    @classmethod
    def decode(cls, state: bytes) -> int | Tag:
        code = cls.unpack(state)
        m = cls.LIMIT * M
        d = 2 * m + 1
        if code == 0:
            return Tag.MINUS_ZERO
        if code <= d:
            v = code - 1
            return v if v <= m else v - d
        if code == d + 1:
            return Tag.POS_INF
        if code == d + 2:
            return Tag.NEG_INF
        if code == d + 3:
            return Tag.NAN
        raise ValueError(f"unassigned wire code exceeds valid range [0, {d + 3}]")

    @classmethod
    def init(cls, word: int) -> bytes:
        return cls._encode(lattice(word))

    @classmethod
    def merge(cls, left: bytes, right: bytes) -> bytes:
        """Combine two local states. The declared leaf limit applies to their union."""
        return cls._encode(_add(cls.decode(left), cls.decode(right)))

    @classmethod
    def _accumulate(cls, words: Iterable[int], minimum: int) -> bytes:
        count = 0
        total = Tag.MINUS_ZERO
        for word in words:
            count += 1
            if count > cls.LIMIT:
                raise ValueError("too many leaves")
            total = _add(total, lattice(word))
        if count < minimum:
            raise ValueError("too few leaves")
        return cls._encode(total)


class Binary32Uniform294Codec(_Wire):
    BITS = 294
    LIMIT = K

    @classmethod
    def reduce(cls, words: Iterable[int]) -> bytes:
        return cls._accumulate(words, 1)

    @classmethod
    def finalize(cls, state: bytes) -> int:
        return _finish(cls.decode(state))


class Binary32EqualSplit293Codec(_Wire):
    """merge works within a sender. Use receive to combine two complete messages."""
    BITS = 293
    LIMIT = N

    @classmethod
    def send(cls, words: Iterable[int]) -> bytes:
        return cls._accumulate(words, N)

    @classmethod
    def receive(cls, left: bytes, right: bytes) -> int:
        return _finish(_add(cls.decode(left), cls.decode(right)))

    finalize = receive
