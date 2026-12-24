"""Schemes for <4,4,4> in the cyclic convention used throughout this directory.

A scheme is a list of terms (a, b, c), each factor a list of 16 coefficients, with
    sum_t a_t[4i+j] * b_t[4j+k] * c_t[4k+i] = 1 for all i, j, k and every other coefficient 0,
i.e. C = AB with C[i][k] = sum_t (a_t . A)(b_t . B) c_t[4k+i]: the third factor indexes C transposed.

Exact coefficients are Fractions (field Q) or Gaussian rationals G (field Q(i)).
"""
import json
import re
import sys
from fractions import Fraction
from itertools import product

n = 4
D = n * n


class G:
    """Gaussian rational re + im*i with Fraction parts."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = Fraction(re), Fraction(im)

    def __add__(self, o):
        o = lift(o)
        return G(self.re + o.re, self.im + o.im)
    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-lift(o))

    def __mul__(self, o):
        o = lift(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def __eq__(self, o):
        o = lift(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __bool__(self):
        return bool(self.re or self.im)

    def __repr__(self):
        return f"G({self.re}, {self.im})"


def lift(x):
    return x if isinstance(x, G) else G(x)


def target(x, y, z):
    i, j = divmod(x, n)
    j2, k = divmod(y, n)
    k2, i2 = divmod(z, n)
    return int(j == j2 and k == k2 and i == i2)


def brent_errors(terms, mod=None):
    """Number of the 4096 Brent equations the scheme violates (exactly, or mod a prime)."""
    T = {}
    for a, b, c in terms:
        for x in range(D):
            if not a[x]:
                continue
            for y in range(D):
                if not b[y]:
                    continue
                ab = a[x] * b[y]
                for z in range(D):
                    if c[z]:
                        T[x, y, z] = T.get((x, y, z), 0) + ab * c[z]
    bad = 0
    for x, y, z in product(range(D), repeat=3):
        v = T.get((x, y, z), 0) - target(x, y, z)
        if mod is not None:
            v = v % mod if not isinstance(v, G) else None
        if v:
            bad += 1
    return bad


def parse_coeff(s):
    s = str(s).replace(" ", "")
    if "i" not in s:
        return Fraction(s)
    m = re.fullmatch(r"([+-]?[0-9/]+)?([+-][0-9/]*)i", s) or re.fullmatch(r"()([+-]?[0-9/]*)i", s)
    if not m:
        raise ValueError(f"bad coefficient {s!r}")
    re_, im = m.group(1) or "0", m.group(2)
    im = {"": "1", "+": "1", "-": "-1"}.get(im, im)
    return G(Fraction(re_), Fraction(im))


def fmt_coeff(v):
    if isinstance(v, G):
        if not v.im:
            return str(v.re)
        if not v.re:
            return f"{v.im}i"
        return f"{v.re}{'+' if v.im > 0 else '-'}{abs(v.im)}i"
    return str(v)


def load_json(path):
    d = json.load(open(path))
    terms = [tuple([parse_coeff(x) for x in f] for f in t) for t in d["terms"]]
    return d, terms


def save_json(path, terms, field, note=""):
    d = {
        "format": "<4,4,4> cyclic: sum_t a[4i+j] b[4j+k] c[4k+i] = 1",
        "field": field,
        "rank": len(terms),
        "note": note,
        "terms": [[[fmt_coeff(x) for x in f] for f in t] for t in terms],
    }
    with open(path, "w") as f:
        json.dump(d, f, indent=0)


def to_mod(v, p, sqrtm1=None):
    if isinstance(v, G):
        if v.im and sqrtm1 is None:
            raise ValueError("needs a square root of -1 mod p")
        return (to_mod(v.re, p) + (to_mod(v.im, p) * sqrtm1 if v.im else 0)) % p
    v = Fraction(v)
    return v.numerator % p * pow(v.denominator, -1, p) % p


def write_modp(path, schemes, p, mode="w"):
    with open(path, mode) as f:
        for terms in schemes:
            f.write(f"{p} {len(terms)}\n")
            for t in terms:
                f.write(" ".join(str(x) for fac in t for x in fac) + "\n")


def read_modp(path):
    out, cur, tags = [], None, []
    with open(path) as f:
        toks = []
        for line in f:
            if line.startswith("#"):
                tags.append(line[1:].strip())
                continue
            toks += line.split()
    i = 0
    while i < len(toks):
        p, r = int(toks[i]), int(toks[i + 1])
        i += 2
        terms = []
        for _ in range(r):
            v = [int(x) for x in toks[i:i + 48]]
            i += 48
            terms.append((v[:16], v[16:32], v[32:]))
        out.append((p, terms))
    return out


def standard():
    E = lambda q: [int(s == q) for s in range(D)]
    return [(E(n * i + j), E(n * j + k), E(n * k + i)) for i in range(n) for j in range(n) for k in range(n)]


def strassen2():
    """Strassen's 2x2 algorithm applied to 2x2 blocks: rank 49, coefficients in {-1, 0, 1}."""
    # Strassen in the cyclic convention for 2x2: (a, b, c) over indices 2i+j, 2j+k, 2k+i.
    s = [
        ([1, 0, 0, 1], [1, 0, 0, 1], [1, 0, 0, 1]),
        ([0, 0, 1, 1], [1, 0, 0, 0], [0, 1, 0, -1]),
        ([1, 0, 0, 0], [0, 1, 0, -1], [0, 0, 1, 1]),
        ([0, 0, 0, 1], [-1, 0, 1, 0], [1, 1, 0, 0]),
        ([1, 1, 0, 0], [0, 0, 0, 1], [-1, 0, 1, 0]),
        ([-1, 0, 1, 0], [1, 1, 0, 0], [0, 0, 0, 1]),
        ([0, 1, 0, -1], [0, 0, 1, 1], [1, 0, 0, 0]),
    ]
    assert check_small(s, 2) == 0, "strassen table wrong"

    def kron(u, v):
        # outer index (I, J) of the 2x2 block grid, inner (i, j): full index 4*(2I+i) + (2J+j)
        out = [0] * D
        for I, J, i, j in product(range(2), repeat=4):
            out[n * (2 * I + i) + 2 * J + j] = u[2 * I + J] * v[2 * i + j]
        return out
    return [tuple(kron(x[m], y[m]) for m in range(3)) for x in s for y in s]


def check_small(terms, m):
    bad = 0
    for x, y, z in product(range(m * m), repeat=3):
        i, j = divmod(x, m)
        j2, k = divmod(y, m)
        k2, i2 = divmod(z, m)
        want = int(j == j2 and k == k2 and i == i2)
        got = sum(a[x] * b[y] * c[z] for a, b, c in terms)
        bad += got != want
    return bad


def read_sms(path):
    rows = cols = None
    ent = []
    for line in open(path):
        s = line.split("#", 1)[0].split()
        if not s:
            continue
        if rows is None:
            rows, cols = int(s[0]), int(s[1])
            continue
        i, j = int(s[0]), int(s[1])
        if i == 0 and j == 0:
            break
        ent.append((i - 1, j - 1, Fraction(s[2])))
    return rows, cols, ent


def from_sms(prefix):
    """PLinOpt L (r x 16, A index 4i+j), R (r x 16, B index 4j+k), P (16 x r, C index 4i+k)."""
    _, _, L = read_sms(prefix + "_L.sms")
    _, _, R = read_sms(prefix + "_R.sms")
    _, _, Pm = read_sms(prefix + "_P.sms")
    r = 1 + max(t for t, _, _ in L)
    terms = [([Fraction(0)] * D, [Fraction(0)] * D, [Fraction(0)] * D) for _ in range(r)]
    for t, x, v in L:
        terms[t][0][x] = v
    for t, y, v in R:
        terms[t][1][y] = v
    for z, t, v in Pm:
        i, k = divmod(z, n)
        terms[t][2][n * k + i] = v
    return terms


def from_alphaevolve(nb_path):
    """decomposition_444 from AlphaEvolve's results notebook: three 16 x 48 arrays, entries in (1/2)Z[i]."""
    nb = json.load(open(nb_path))
    src = next("".join(c["source"]) for c in nb["cells"] if "decomposition_444 = " in "".join(c["source"]))
    arrays = re.findall(r"np\.array\((\[.*?\]\])", src, re.S)
    num = r"[+-]?\s*\d+\.?\d*(?:e[+-]?\d+)?"
    mats = []
    for a in arrays:
        rows = re.findall(r"\[([^\[\]]*)\]", a)
        mat = []
        for row in rows:
            vals = re.findall(rf"({num})\s*([+-])\s*(\d+\.?\d*)j", row)
            mat.append([G(Fraction(re_.replace(" ", "")).limit_denominator(4),
                          Fraction(sg + im).limit_denominator(4)) for re_, sg, im in vals])
        mats.append(mat)
    r = len(mats[0][0])
    return [tuple([mats[m][x][t] for x in range(D)] for m in range(3)) for t in range(r)]


if __name__ == "__main__":
    print("standard", len(standard()), brent_errors(standard()))
    s2 = strassen2()
    print("strassen2", len(s2), brent_errors(s2))
    sys.exit(0)
