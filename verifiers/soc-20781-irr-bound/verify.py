#!/usr/bin/env python3
"""
Tier 1 verifier (exact rational) - SOC-20781: Cuthbert (2023) bound on the number of IRRs.

For a transaction a_0..a_n (a_0 < 0 < a_n) with Cuthbert partition into pure investments with
gross returns G_1 > ... > G_m (H = G_1, L = G_m), and r = number of positive roots beta of
sum_j a_j beta^-j (gross returns, with multiplicity), the claim of Section 6 is

    H/L >= (n/(n-r+1))^2 * mean(beta) * mean(1/beta) >= (n/(n-r+1))^2.

All arithmetic is fractions.Fraction. The checker
  1. validates the partition: block lengths add up to n+1, rates are positive and strictly
     decreasing, every block has all discounted prefix sums <= 0, total 0 and a positive last flow;
  2. counts r exactly (Yun squarefree decomposition + Sturm sequences), it never trusts a claimed r;
  3. checks the outer inequality H/L >= (n/(n-r+1))^2 exactly;
  4. certifies the middle term with rational isolating intervals.

This verifies one instance. It does not prove the theorem; see claim_type / spec_targets_not_checked.

Usage: python verifiers/soc-20781-irr-bound/verify.py verifiers/soc-20781-irr-bound/example_five_distinct_roots.json
"""
from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction as Q
from typing import Any

MAX_N = 200
Poly = list  # coefficients, highest degree first, no leading zeros


def to_frac(v: Any) -> Q:
    if isinstance(v, bool) or not isinstance(v, (int, str)):
        raise ValueError("numbers must be integers or strings such as \"1/2\"")
    return Q(v)


def _trim(p: Poly) -> Poly:
    i = 0
    while i < len(p) and p[i] == 0:
        i += 1
    return p[i:]


def _sub(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    a, b = [Q(0)] * (n - len(a)) + a, [Q(0)] * (n - len(b)) + b
    return _trim([x - y for x, y in zip(a, b)])


def _divmod(a: Poly, b: Poly) -> tuple[Poly, Poly]:
    a, quo = list(a), []
    for i in range(len(a) - len(b) + 1):
        c = a[i] / b[0]
        quo.append(c)
        for j, y in enumerate(b):
            a[i + j] -= c * y
    return quo, _trim(a[max(len(a) - len(b) + 1, 0):])


def _gcd(a: Poly, b: Poly) -> Poly:
    while b:
        a, b = b, _divmod(a, b)[1]
    return [c / a[0] for c in a]


def _deriv(p: Poly) -> Poly:
    n = len(p) - 1
    return _trim([c * (n - i) for i, c in enumerate(p[:-1])])


def _eval(p: Poly, x: Q) -> Q:
    acc = Q(0)
    for c in p:
        acc = acc * x + c
    return acc


def squarefree_parts(p: Poly) -> dict[int, Poly]:
    """Yun: p = const * prod g_k^k with g_k squarefree and pairwise coprime; returns {k: g_k}."""
    g = _gcd(p, _deriv(p))
    b = _divmod(p, g)[0]
    d = _sub(_divmod(_deriv(p), g)[0], _deriv(b))
    out: dict[int, Poly] = {}
    k = 1
    while len(b) > 1:
        a = _gcd(b, d)
        if len(a) > 1:
            out[k] = a
        b = _divmod(b, a)[0]
        d = _sub(_divmod(d, a)[0], _deriv(b))
        k += 1
    return out


def _sturm(p: Poly) -> list[Poly]:
    seq = [p, _deriv(p)]
    while seq[-1] and len(seq[-1]) > 1:
        rem = _divmod(seq[-2], seq[-1])[1]
        if not rem:
            break
        seq.append([-c for c in rem])
    return seq


def _changes(vals: list[Q]) -> int:
    s = [v > 0 for v in vals if v != 0]
    return sum(1 for x, y in zip(s, s[1:]) if x != y)


def roots_in(seq: list[Poly], lo: Q, hi: Q) -> int:
    """Distinct real roots of seq[0] in (lo, hi] (squarefree seq[0])."""
    return _changes([_eval(s, lo) for s in seq]) - _changes([_eval(s, hi) for s in seq])


def isolate(p: Poly) -> list[list[Q]]:
    """Disjoint rational intervals (lo, hi] each holding exactly one positive root of squarefree p."""
    seq = _sturm(p)
    bound = 1 + max(abs(c / p[0]) for c in p[1:]) if len(p) > 1 else Q(1)
    out: list[list[Q]] = []
    stack = [(Q(0), bound)]
    while stack:
        lo, hi = stack.pop()
        cnt = roots_in(seq, lo, hi)
        if cnt == 1:
            out.append([lo, hi])
        elif cnt > 1:
            mid = (lo + hi) / 2
            stack += [(lo, mid), (mid, hi)]
    return sorted(out)


def _simplest(lo: Q, hi: Q) -> Q:
    """Rational of smallest denominator in [lo, hi] (0 < lo <= hi)."""
    c = -((-lo.numerator) // lo.denominator)
    if c <= hi:
        return Q(c)
    f = lo.numerator // lo.denominator
    return f + 1 / _simplest(1 / (hi - f), 1 / (lo - f))


def refine(p: Poly, iv: list[Q]) -> list[Q]:
    """Halve the isolating interval (lo, hi]; collapse it when a rational root is found exactly."""
    lo, hi = iv
    mid = (lo + hi) / 2
    if roots_in(_sturm(p), lo, mid) == 1:
        hi = mid
    else:
        lo = mid
    if _eval(p, hi) == 0:
        return [hi, hi]
    if lo > 0:
        candidate = _simplest(lo, hi)
        if lo < candidate < hi and _eval(p, candidate) == 0:
            return [candidate, candidate]
    return [lo, hi]


def _fail(msg: str) -> tuple[bool, dict[str, Any]]:
    return False, {"problem_id": "SOC-20781", "error": msg, "exact_identity_verified": False}


def verify_irr_bound(payload: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    try:
        flows = payload["cashflows"]
        blocks = payload["blocks"]
        if not isinstance(flows, list) or not isinstance(blocks, list):
            raise ValueError("cashflows and blocks must be arrays")
        n = len(flows) - 1
        if not 1 <= n <= MAX_N:
            raise ValueError(f"need 2 <= number of cashflows <= {MAX_N + 1}")
        cash = [to_frac(v) for v in flows]
        lengths = [b["length"] for b in blocks]
        rates = [to_frac(b["rate"]) for b in blocks]
        claimed = payload.get("claimed_positive_roots")
        if claimed is not None and (isinstance(claimed, bool) or not isinstance(claimed, int)):
            raise ValueError("claimed_positive_roots must be an integer")
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        return _fail(f"malformed payload: {exc}")
    if not cash[0] < 0 < cash[-1]:
        return _fail("need a_0 < 0 < a_n")
    if not blocks or any(type(x) is not int or x < 1 for x in lengths) or sum(lengths) != n + 1:
        return _fail("block lengths must be positive integers and add up to the number of cashflows")
    if min(rates) <= 0 or any(x <= y for x, y in zip(rates, rates[1:])):
        return _fail("block rates must be positive and strictly decreasing")
    start = 0
    for i, (ln, g) in enumerate(zip(lengths, rates)):
        block, acc = cash[start:start + ln], Q(0)
        for j, x in enumerate(block):
            acc += x / g ** j
            if acc > 0:
                return _fail(f"block {i} is not a pure investment: discounted prefix {j} is positive")
        if acc != 0 or block[-1] <= 0:
            return _fail(f"block {i} is not a pure investment: it must discount to 0 and end positive")
        start += ln
    H, L = rates[0], rates[-1]

    # P(beta) = sum_j a_j beta^(n-j); positive roots of P are the gross returns of the IRRs.
    poly = _trim(list(cash))
    parts = squarefree_parts(poly)
    r, cls = 0, []
    for k, g in sorted(parts.items()):
        ivs = isolate(g)
        r += k * len(ivs)
        cls += [(k, g, iv) for iv in ivs]
    if r < 1:
        return _fail("no positive root found (impossible for a_0 < 0 < a_n: internal error)")
    if claimed is not None and claimed != r:
        return _fail(f"claimed_positive_roots={claimed} but the exact count is {r}")
    ratio = H / L
    bound = Q(n, n - r + 1) ** 2
    if ratio < bound:
        return _fail(f"H/L={ratio} is below (n/(n-r+1))^2={bound}")

    # Middle term: bracket sum(beta) and sum(1/beta) with isolating intervals, refining until decided.
    cls = [[k, g, iv] for k, g, iv in cls]
    scale = bound / r ** 2
    # If every gross root coincides, mean(beta) * mean(1/beta) is exactly one.
    status = "verified" if len(cls) == 1 else "inconclusive"
    for _ in range(80 if len(cls) > 1 else 0):
        if any(c[2][0] == 0 for c in cls):  # lo = 0 gives no bound on 1/beta: refine those first
            for c in cls:
                if c[2][0] == 0:
                    c[2] = refine(c[1], c[2])
            continue
        s_lo, s_hi = sum(c[0] * c[2][0] for c in cls), sum(c[0] * c[2][1] for c in cls)
        t_lo, t_hi = sum(c[0] / c[2][1] for c in cls), sum(c[0] / c[2][0] for c in cls)
        if scale * s_lo * t_lo > ratio:
            return _fail("H/L is below (n/(n-r+1))^2 * mean(beta) * mean(1/beta)")
        if scale * s_hi * t_hi <= ratio:
            status = "verified"
            break
        if all(c[2][0] == c[2][1] for c in cls):
            break
        for c in cls:
            c[2] = refine(c[1], c[2])
    report = {
        "problem_id": "SOC-20781",
        "adapter": "exact_numeric_verifier",
        "coefficient_field": "Q (exact rationals)",
        "n": n,
        "positive_roots_with_multiplicity": r,
        "H": str(H),
        "L": str(L),
        "H_over_L": str(ratio),
        "bound_n_over_n_minus_r_plus_1_squared": str(bound),
        "outer_bound_verified": True,
        "mean_product_bound": status,
        "exact_identity_verified": status == "verified",
        "claim_type": "single_instance",
        "spec_targets_not_checked": [
            "universality: this checks one transaction; the bound for all n and r needs a proof (see Lean/maintainer review)"
        ],
    }
    return status == "verified", report


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: python verify.py <submission.json>")
        return 2
    try:
        payload = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(json.dumps({"problem_id": "SOC-20781", "error": f"cannot read submission: {exc}"}))
        return 1
    if not isinstance(payload, dict):
        print(json.dumps({"problem_id": "SOC-20781", "error": "payload must be a JSON object"}))
        return 1
    ok, report = verify_irr_bound(payload)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
