#!/usr/bin/env python3
"""Regenerates tests/data/mathf_reference.tsv: correctly rounded binary32 results of the
transcendental Mathf rows, computed with mpmath at 300 bits. The data is standard mathematics;
nothing in it comes from a Unity or VRChat run.

    python3 -m pip install mpmath
    python3 scripts/gen_reference.py > tests/data/mathf_reference.tsv

Columns: member, input bit patterns (hex, space separated), expected result bit pattern (hex).
Inputs whose result is not a normal binary32 are omitted: those calls stay unfolded.
The seed is an
arbitrary number that only makes the sampled inputs repeatable.
"""
import random
import struct

from mpmath import mp, mpf, sin, cos, tan, asin, acos, atan, atan2, exp, log, log10, pi

mp.prec = 300
rng = random.Random(1)


def f32(x):
    return struct.unpack("<f", struct.pack("<f", x))[0]


def bits(x):
    return "%08x" % struct.unpack("<I", struct.pack("<f", x))[0]


def rnd(v):
    """Round an mpf to binary32 (nearest even) without double rounding through binary64."""
    if v == 0:
        return 0.0
    m, e = mp.frexp(v)  # v = m * 2^e, 0.5 <= |m| < 1
    mant = int(mp.nint(abs(m) * 2**24))  # rint ties-to-even
    r = mpf(mant) * mpf(2) ** (e - 24)
    r = -r if v < 0 else r
    f = float(r)
    return f if abs(f) < 3.4028235677973366e38 and abs(f) >= 1.1754943508222875e-38 else None


def uniform(lo, hi):
    return f32(rng.uniform(lo, hi))


def logmag(lo_exp, hi_exp, signed=True):
    v = f32(2 ** rng.uniform(lo_exp, hi_exp))
    return -v if signed and rng.random() < 0.5 else v


rows = []


def add(name, fn, *args):
    try:
        v = fn(*[mpf(a) for a in args])
    except (ValueError, ZeroDivisionError):
        return
    r = rnd(v)
    if r is None:
        return
    rows.append((name, " ".join(bits(a) for a in args), bits(r)))


N = 120
for _ in range(N):
    for name, fn in (("Sin", sin), ("Cos", cos), ("Tan", tan)):
        add(name, fn, uniform(-10, 10))
        add(name, fn, logmag(-20, 16.6))
# arguments closest to multiples of pi/2: the hard case for argument reduction
for k in list(range(1, 200)) + [rng.randrange(200, 63000) for _ in range(100)]:
    x = f32(float(k * pi / 2))
    for name, fn in (("Sin", sin), ("Cos", cos), ("Tan", tan)):
        add(name, fn, x)
        add(name, fn, -x)
for _ in range(N):
    add("Asin", asin, uniform(-1, 1))
    add("Acos", acos, uniform(-1, 1))
    add("Asin", asin, logmag(-30, -0.0001))
    add("Acos", acos, logmag(-30, -0.0001))
    add("Atan", atan, logmag(-30, 30))
    add("Atan2", atan2, logmag(-20, 20), logmag(-20, 20))
    add("Atan2", atan2, uniform(-3, 3), uniform(-3, 3))
    add("Exp", exp, uniform(-87, 88))
    add("Exp", exp, uniform(-2, 2))
    add("Log", log, f32(2 ** rng.uniform(-125, 127)))
    add("Log", log, uniform(0.5, 2))
    add("Log10", log10, f32(2 ** rng.uniform(-125, 127)))
    add("Log10", log10, uniform(0.5, 2))
    add("Pow", lambda x, y: x**y, f32(2 ** rng.uniform(-10, 10)), uniform(-8, 8))
    add("Pow", lambda x, y: x**y, uniform(0.01, 4), uniform(-20, 20))
    add("LogBase", lambda v, b: log(v) / log(b), f32(2 ** rng.uniform(-30, 30)), f32(2 ** rng.uniform(-6, 6)))
for x in (1, 2, 4, 8, 10, 100, 1000, 0.5, 0.25):
    add("Log", log, x)
    add("Log10", log10, x)
for x, y in ((2, 3), (2, 10), (10, 2), (3, 4), (2, 0.5), (4, 0.5), (9, 0.5), (2, -1), (10, -3), (1, 5)):
    add("Pow", lambda a, b: a**b, f32(x), f32(y))
for v, b in ((8, 2), (1000, 10), (81, 3), (1, 5), (0.25, 2)):
    add("LogBase", lambda a, c: log(a) / log(c), f32(v), f32(b))

for r in rows:
    print("\t".join(r))
