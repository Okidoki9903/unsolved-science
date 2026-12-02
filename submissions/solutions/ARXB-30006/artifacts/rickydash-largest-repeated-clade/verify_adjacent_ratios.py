"""Independent enclosure of the fluctuation certificate at the unscaled probability level."""

import json
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from pathlib import Path

from check import tree_law
from verify_finite_maximum import GRID as CDF_GRID, independent_cdfs
from verify_occupation_poisson import Reference, negative_exp

M, N = 1024, 2048


def squared_power(ctx, number, p):
    while p > 1:
        number = ctx.multiply(number, number)
        p //= 2
    return number


def raw_powers(unordered):
    """Compute S_{n,p}/n^p with directed decimals at every required dyadic order."""
    base = 70
    lower_ctx = Context(prec=base, rounding=ROUND_FLOOR)
    upper_ctx = Context(prec=base, rounding=ROUND_CEILING)
    hlo, hhi = [D(0)], [D(0)]
    for j in range(1, N):
        hlo.append(lower_ctx.add(hlo[-1], lower_ctx.divide(D(1), D(j))))
        hhi.append(upper_ctx.add(hhi[-1], upper_ctx.divide(D(1), D(j))))
    levels = [(2, N)]
    if unordered:
        while levels[-1][1] > 1:
            order, limit = levels[-1]
            levels.append((order*2, limit//2))
    tables = {}
    for p, limit in reversed(levels):
        lo = Context(prec=base + p//3, rounding=ROUND_FLOOR)
        hi = Context(prec=base + p//3, rounding=ROUND_CEILING)
        a, b = [D(0), D(1)], [D(0), D(1)]
        for n in range(2, limit+1):
            x = y = D(0)
            for i in range(1, n):
                if unordered and i == n-i:
                    # Separate unlike shapes and like shapes; all three terms are nonnegative.
                    higher_lo, higher_hi = tables[2*p]
                    s, S = higher_lo[i], higher_hi[i]
                    diff_lo = max(D(0), lo.subtract(lo.multiply(a[i], a[i]), S))
                    diff_hi = max(D(0), hi.subtract(hi.multiply(b[i], b[i]), s))
                    small = D(2 ** (p-1))
                    v = lo.add(diff_lo, lo.divide(s, small))
                    V = hi.add(diff_hi, hi.divide(S, small))
                else:
                    v = lo.multiply(a[i], a[n-i])
                    V = hi.multiply(b[i], b[n-i])
                x, y = lo.add(x, v), hi.add(y, V)
            scalar = D(2 if unordered else 2 ** p)
            a.append(lo.divide(x, hi.multiply(scalar, squared_power(hi, hhi[n-1], p))))
            b.append(hi.divide(y, lo.multiply(scalar, squared_power(lo, hlo[n-1], p))))
            assert 0 < a[-1] <= b[-1]
        tables[p] = a, b
    return tables


def contained(pair, low, high):
    x, y = map(F, pair)
    assert x <= low <= high <= y, (pair, float(low), float(high))


def prefix(row, tables):
    r, t = F(row["r"]), F(row["t"])
    a, b = tables[2]
    # Convert each raw coefficient to a distinct, coarser grid with exact rationals.
    grid = 10 ** 36
    wlo, whi = [0], [0]
    inv = F(1)
    for i in range(1, N+1):
        inv /= r
        x, y = grid * inv * F(a[i]), grid * inv * F(b[i])
        wlo.append(x.numerator // x.denominator)
        whi.append(-(-y.numerator // y.denominator))
    contained(row["scaled_collision_at_1024"], F(wlo[M], grid), F(whi[M], grid))
    ds = [F(b[i+1]) / F(a[i]) for i in range(M, N)]
    ls = [F(a[i+1]) / F(b[i]) for i in range(M, N)]
    contained(row["min_R_on_prefix"], min(ls), min(ds))
    contained(row["max_iR_over_i_minus_2_on_prefix"],
              max(v * F(i, i-2) for i, v in enumerate(ls, M)),
              max(v * F(i, i-2) for i, v in enumerate(ds, M)))
    assert all(r <= l <= u <= t * (1-F(2, i)) for i, (l,u) in enumerate(zip(ls,ds), M))
    H = sum(F(1,i) for i in range(1, N))
    factor = F(2 if row["order"] == "unordered" else 1, 2*grid) / H**2
    d = e = F(0)
    for i in range(1,M):
        # Form the deficits directly from independent raw ratio bounds.
        rlo, rhi = F(a[i+1])/F(b[i]), F(b[i+1])/F(a[i])
        d += whi[i] * max(0, i*(1-rlo/r))
        e += whi[i] * max(0, 2-i*(1-rhi/t))
    d_up, e_up = map(F, row["lower_and_upper_deficit_budget_ceils"])
    assert d*factor <= d_up < F(3,5) and e*factor <= e_up < 1
    assert F(wlo[M],grid) >= F(1,100)
    return len(ds)


def envelope(row, kappa):
    r = F(row["r"])
    rho = list(map(F, row["rho_bracket"]))
    def value(x):
        # Decimal.ln and exp are correctly rounded to nearest; enlarge at each use.
        with localcontext() as c:
            c.prec = 64
            v = D(x.numerator)/D(x.denominator)
            assert F(v) == x
            z0, z1 = (-v.ln().next_plus())/(1-v), (-v.ln().next_minus())/(1-v)
            zl, zh = z0.next_minus(), z1.next_plus()
            return F(zl) * F((-zh).exp().next_minus()), F(zh) * F((-zl).exp().next_plus())
    low, _ = value(r)
    _, high = value(rho[1])
    contained(row["normalized_all_pair_tv_liminf"], F(kappa[0])*low, F(kappa[1])*high)
    t = F(row["t"])
    delta = max(t/rho[0], rho[1]/r)-1
    # Sum the positive-side geometric majorant in closed form starting at its crossover.
    cutoff = next(i for i in range(1,100) if t**i/r < F(3,8))
    geom = t**cutoff * (cutoff-(cutoff-1)*t)/(1-t)**2
    positive_sum = F(3,8)*sum(range(1,cutoff)) + geom/r
    negative_sum = F(11,20)*t/(1-t)**2
    assert delta*(positive_sum + negative_sum) <= F(row["discrete_gumbel"]["tv_limsup_upper"])
    biggest = max(F(11,20)*t, F(3,8)*(cutoff-1), cutoff*t**cutoff/r)
    assert delta*biggest <= F(row["discrete_gumbel"]["cdf_limsup_upper"])
    for window in row["uniform_windows"]:
        a, b = window["inclusive_offsets"]
        x, y = t**b, t**a
        low = negative_exp(x,x)[0] - negative_exp(y,y)[1]
        assert F(window["level"]) < F(window["liminf_coverage_lower"]) <= low


def finite(row, exact_laws):
    order = row["order"] == "unordered"
    q = sum(map(F,row["rho_bracket"]))/2
    ref = Reference(105)
    for case in row["finite_comparisons"]:
        n, c = case["leaves"], case["center"]
        left, right = (n*n*v for v in ref.cancelled_kernel(c, order))
        contained(case["phase"], left, right)
        assert left >= 1 and n*n*ref.cancelled_kernel(c+1, order)[1] < 1
        exact = exact_laws[n, order]
        # True-minus-model signed mass is positive only inside the true support.
        lo = hi = F(0)
        p, P = F(0), F(0)
        z, Z = negative_exp(left*q**(1-c), right*q**(1-c))
        for j in range(1,n//2+1):
            pn, Pn = ((F(v,CDF_GRID) for v in exact[j+1]) if j < n//2 else (F(1),F(1)))
            zn, Zn = negative_exp(left*q**(j+1-c), right*q**(j+1-c))
            lo += max(0, pn-P-Zn+z)
            hi += max(0, Pn-p-zn+Z)
            p,P,z,Z = pn,Pn,zn,Zn
        contained(case["true_tv_to_midpoint_gumbel"], lo, hi)


def report():
    root = Path(__file__).parent
    results = json.loads((root / "adjacent-ratios.json").read_text())
    sibling = json.loads((root / "sibling-expansion.json").read_text())["cases"]
    hosts = sorted({c["leaves"] for row in results["cases"] for c in row["finite_comparisons"]})
    exact_laws = independent_cdfs(hosts)
    counts = []
    for row in results["cases"]:
        unordered = row["order"] == "unordered"
        tables = raw_powers(unordered)
        small = 0
        for n in range(1, 10):
            weights = tree_law(n, unordered).values()
            for p in (2,4) if unordered else (2,):
                exact = sum(x**p for x in weights)/n**p
                a,b = tables[p]
                assert F(a[n]) <= exact <= F(b[n])
                small += 1
        inputs = next(a for a in sibling if a["order"]==row["order"])
        envelope(row, inputs["coefficients"][0]["kappa"])
        count = prefix(row,tables)
        finite(row, exact_laws)
        counts.append({"order":row["order"], "prefix_ratios":count,
                       "raw_dyadic_moment_coefficients":sum(len(a)-1 for a,b in tables.values()),
                       "enumerated_moments":small, "finite_full_distributions":len(row["finite_comparisons"])})
    return {"verified":counts}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
