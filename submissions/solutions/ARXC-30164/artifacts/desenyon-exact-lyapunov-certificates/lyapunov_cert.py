#!/usr/bin/env python3
"""
Exact certificate checker for GLOBAL Lyapunov functions (ARXC-30164).

Pure Python, exact rational arithmetic (fractions.Fraction), no floating point, no dependencies.

System:   x' = f(x), f polynomial with rational coefficients, f(0) = 0.
Candidate V(x) = P(x) + sum_i c_i * ln(1 + s_i(x)),   c_i > 0 rational, P and s_i polynomials.
(The log terms cover the classical case of polynomial systems with no polynomial Lyapunov
function, e.g. Ahmadi-Krstic-Parrilo x0' = -x0 + x0 x1, x1' = -x1.)

Every inequality is certified by an exact sum-of-squares (SOS) identity  q(x) = z(x)^T G z(x)
with a rational Gram matrix G that is checked positive semidefinite by exact LDL^T elimination.

Certificates required in the payload:
  P_nonneg       P = z^T G z                                        (P >= 0)
  s_nonneg[i]    s_i = z^T G z                                      (s_i >= 0, so ln(1+s_i) >= 0)
  V_lower        P + sum_i s_i - eps * sum_j x_j^(2 r_j) = z^T G z, eps > 0, r_j >= 1
  decrease       -N(x) - delta * sum_j x_j^(2 r'_j) = z^T G z,      delta >= 0
where M = prod_i (1 + s_i) and N = M * (grad P . f) + sum_i c_i * (M / (1 + s_i)) * (grad s_i . f),
so that dV/dt = N / M exactly and M >= 1.
(P_nonneg may be omitted when there are no log terms: V_lower then already implies P >= 0.)

What the certificates prove (argument printed in the report):
  * V(0) = 0, V(x) > 0 for x != 0:   every term of V is >= 0, and P + sum s_i >= eps*sum x_j^(2r_j) > 0
    forces P > 0 or some s_i > 0.
  * V radially unbounded: V >= max(P, c_i ln(1+s_i)) >= min(1, min c_i) * ln(1 + (P + sum s_i)/(m+1))
    >= min(1, min c_i) * ln(1 + eps*sum x_j^(2r_j)/(m+1)) -> infinity  (using P >= ln(1+P)).
  * dV/dt = N/M <= 0 everywhere (Lyapunov stability, global); if delta > 0 then dV/dt < 0 for
    x != 0, which with the two items above gives GLOBAL ASYMPTOTIC STABILITY (Lyapunov/Barbashin-Krasovskii).

Usage:  python lyapunov_cert.py payload.json      exit 0 = every certificate verified exactly
"""
from __future__ import annotations

import json
import re
import sys
from fractions import Fraction
from typing import Any

# ----------------------------------------------------------------------------- polynomials
# A polynomial is a dict {exponent tuple: Fraction}, zero coefficients removed.


def p_clean(p):
    return {m: c for m, c in p.items() if c != 0}


def p_add(a, b, s=1):
    r = dict(a)
    for m, c in b.items():
        r[m] = r.get(m, 0) + s * c
    return p_clean(r)


def p_mul(a, b):
    r: dict = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(x + y for x, y in zip(ma, mb))
            r[m] = r.get(m, 0) + ca * cb
    return p_clean(r)


def p_scale(a, s):
    return p_clean({m: c * s for m, c in a.items()})


def p_const(c, n):
    return p_clean({(0,) * n: Fraction(c)})


def p_var(i, n, e=1):
    return {tuple(e if j == i else 0 for j in range(n)): Fraction(1)}


def p_diff(a, i):
    r = {}
    for m, c in a.items():
        if m[i]:
            mm = list(m)
            mm[i] -= 1
            r[tuple(mm)] = c * m[i]
    return p_clean(r)


def p_pow(a, k, n):
    r = p_const(1, n)
    for _ in range(k):
        r = p_mul(r, a)
    return r


def p_eval0(a):
    return sum((c for m, c in a.items() if not any(m)), Fraction(0))


def p_str(a, names):
    if not a:
        return "0"
    parts = []
    for m in sorted(a, key=lambda t: (-sum(t), t)):
        mono = "*".join(f"{names[i]}^{e}" if e > 1 else names[i] for i, e in enumerate(m) if e)
        c = a[m]
        parts.append(f"{c}" + (f"*{mono}" if mono else "") if c != 1 or not mono else mono)
    return " + ".join(parts).replace("+ -", "- ")


# ----------------------------------------------------------------------------- parser
_TOKEN = re.compile(r"\s*(?:(\d+(?:\.\d+)?)|([A-Za-z_][A-Za-z_0-9]*)|(\*\*|[-+*/^()]))")


def parse_poly(text: str, names: list[str]):
    n = len(names)
    idx = {v: i for i, v in enumerate(names)}
    toks: list[tuple[str, str]] = []
    pos = 0
    text = text.strip()
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m or m.end() == pos:
            raise ValueError(f"cannot parse near {text[pos:pos + 15]!r}")
        pos = m.end()
        if m.group(1):
            toks.append(("num", m.group(1)))
        elif m.group(2):
            if m.group(2) not in idx:
                raise ValueError(f"unknown variable {m.group(2)!r}")
            toks.append(("var", m.group(2)))
        else:
            toks.append(("op", "^" if m.group(3) == "**" else m.group(3)))
    k = 0

    def peek():
        return toks[k] if k < len(toks) else ("end", "")

    def take():
        nonlocal k
        t = peek()
        k += 1
        return t

    def expr():
        r = term()
        while peek() in (("op", "+"), ("op", "-")):
            s = 1 if take()[1] == "+" else -1
            r = p_add(r, term(), s)
        return r

    def term():
        r = unary()
        while peek() in (("op", "*"), ("op", "/")):
            op = take()[1]
            rhs = unary()
            if op == "*":
                r = p_mul(r, rhs)
            else:
                if any(any(m) for m in rhs) or not rhs:
                    raise ValueError("division only by nonzero constants")
                r = p_scale(r, 1 / p_eval0(rhs))
        return r

    def unary():
        if peek() == ("op", "-"):
            take()
            return p_scale(unary(), -1)
        if peek() == ("op", "+"):
            take()
            return unary()
        return power()

    def power():
        b = atom()
        if peek() == ("op", "^"):
            take()
            t = take()
            if t[0] != "num" or "." in t[1]:
                raise ValueError("exponent must be a non-negative integer")
            b = p_pow(b, int(t[1]), n)
        return b

    def atom():
        t = take()
        if t[0] == "num":
            return p_const(Fraction(t[1]), n)
        if t[0] == "var":
            return p_var(idx[t[1]], n)
        if t == ("op", "("):
            r = expr()
            if take() != ("op", ")"):
                raise ValueError("missing ')'")
            return r
        raise ValueError(f"unexpected token {t}")

    r = expr()
    if k != len(toks):
        raise ValueError(f"trailing input at token {peek()}")
    return r


# ----------------------------------------------------------------------------- exact SOS check


def psd_exact(G: list[list[Fraction]]) -> tuple[bool, str]:
    """Exact PSD test of a symmetric rational matrix by symmetric Gaussian elimination."""
    n = len(G)
    A = [row[:] for row in G]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False, f"Gram matrix not symmetric at ({i},{j})"
    alive = list(range(n))
    while alive:
        k = alive.pop(0)
        d = A[k][k]
        if d < 0:
            return False, f"negative pivot {d} at index {k}"
        if d == 0:
            if any(A[k][j] != 0 for j in alive):
                return False, f"zero pivot with nonzero off-diagonal at index {k}"
            continue
        for i in alive:
            if A[i][k] == 0:
                continue
            f = A[i][k] / d
            for j in alive:
                A[i][j] -= f * A[k][j]
    return True, "PSD (exact LDL^T)"


def gram_poly(basis: list[tuple[int, ...]], G: list[list[Fraction]]):
    r: dict = {}
    for i, bi in enumerate(basis):
        for j, bj in enumerate(basis):
            if G[i][j]:
                m = tuple(x + y for x, y in zip(bi, bj))
                r[m] = r.get(m, 0) + G[i][j]
    return p_clean(r)


def check_sos(target, cert: dict, n: int, label: str) -> tuple[bool, dict]:
    basis = [tuple(int(e) for e in b) for b in cert["basis"]]
    if any(len(b) != n for b in basis):
        return False, {"certificate": label, "ok": False, "error": "basis monomial has wrong length"}
    G = [[Fraction(str(v)) for v in row] for row in cert["gram"]]
    if len(G) != len(basis) or any(len(r) != len(basis) for r in G):
        return False, {"certificate": label, "ok": False, "error": "Gram matrix size does not match basis"}
    ident = p_add(gram_poly(basis, G), target, -1) == {}
    psd, why = psd_exact(G)
    ok = ident and psd
    return ok, {"certificate": label, "ok": ok, "identity_exact": ident, "psd": why, "size": len(basis)}


def weighted_norm(eps: Fraction, powers: list[int], n: int):
    r: dict = {}
    for j, rj in enumerate(powers):
        if rj < 1:
            raise ValueError("powers r_j must be >= 1")
        r = p_add(r, p_var(j, n, 2 * rj))
    return p_scale(r, eps)


# ----------------------------------------------------------------------------- main check


def verify(payload: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    names = list(payload["variables"])
    n = len(names)
    f = [parse_poly(s, names) for s in payload["f"]]
    if len(f) != n:
        raise ValueError("f must have one component per variable")
    Vd = payload["V"]
    P = parse_poly(Vd.get("poly", "0"), names)
    logs = [(Fraction(str(t["c"])), parse_poly(t["s"], names)) for t in Vd.get("logs", [])]
    certs = payload["certificates"]
    report: dict[str, Any] = {"name": payload.get("name", "unnamed"), "variables": names, "checks": []}
    ok = True

    def note(cond, msg):
        nonlocal ok
        report["checks"].append({"check": msg, "ok": bool(cond)})
        ok = ok and bool(cond)

    note(all(p_eval0(fi) == 0 for fi in f), "f(0) = 0")
    note(p_eval0(P) == 0 and all(p_eval0(s) == 0 for _, s in logs), "V(0) = 0")
    note(all(c > 0 for c, _ in logs), "log coefficients c_i > 0")

    # nonnegativity of P and s_i
    if logs or "P_nonneg" in certs:
        good, r = check_sos(P, certs["P_nonneg"], n, "P >= 0")
        report["checks"].append(r)
        ok = ok and good
    for i, (_, s) in enumerate(logs):
        good, r = check_sos(s, certs["s_nonneg"][i], n, f"s_{i} >= 0")
        report["checks"].append(r)
        ok = ok and good

    # positive definiteness + radial unboundedness
    vl = certs["V_lower"]
    eps = Fraction(str(vl["eps"]))
    note(eps > 0, "V_lower eps > 0")
    lower = weighted_norm(eps, [int(v) for v in vl["powers"]], n)
    sum_ps = P
    for _, s in logs:
        sum_ps = p_add(sum_ps, s)
    good, r = check_sos(p_add(sum_ps, lower, -1), vl, n, "P + sum s_i - eps*sum x^(2r) >= 0")
    report["checks"].append(r)
    ok = ok and good

    # decrease
    M = p_const(1, n)
    for _, s in logs:
        M = p_mul(M, p_add(p_const(1, n), s))
    def grad_dot(q):
        acc: dict = {}
        for i in range(n):
            acc = p_add(acc, p_mul(p_diff(q, i), f[i]))
        return acc

    N =p_mul(M, grad_dot(P))
    for i, (c, s) in enumerate(logs):
        Mi = p_const(1, n)
        for j, (_, sj) in enumerate(logs):
            if j != i:
                Mi = p_mul(Mi, p_add(p_const(1, n), sj))
        N = p_add(N, p_scale(p_mul(Mi, grad_dot(s)), c))
    dc = certs["decrease"]
    delta = Fraction(str(dc.get("delta", 0)))
    note(delta >= 0, "decrease delta >= 0")
    target = p_scale(N, -1)
    if delta > 0:
        target = p_add(target, weighted_norm(delta, [int(v) for v in dc["powers"]], n), -1)
    good, r = check_sos(target, dc, n, "-N - delta*sum x^(2r) >= 0")
    report["checks"].append(r)
    ok = ok and good

    report["dVdt_numerator_N"] = p_str(N, names)
    report["dVdt_denominator_M"] = p_str(M, names)
    strict = delta > 0
    report["claim"] = payload.get("claim")
    report["proved"] = (("global asymptotic stability of x = 0 (strict global Lyapunov function)" if strict
                         else "global Lyapunov stability of x = 0 (dV/dt <= 0; asymptotic stability not certified)")
                        if ok else "nothing (a check failed)")
    if payload.get("claim") == "global_asymptotic_stability" and not strict:
        ok = False
        report["error"] = "claim is global asymptotic stability but decrease.delta = 0"
    report["verified"] = ok
    return ok, report


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    try:
        payload = json.load(open(sys.argv[1], encoding="utf-8"))
        ok, report = verify(payload)
    except (OSError, ValueError, KeyError, TypeError, ZeroDivisionError) as exc:
        print(json.dumps({"verified": False, "error": f"{type(exc).__name__}: {exc}"}))
        return 1
    print(json.dumps(report, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
