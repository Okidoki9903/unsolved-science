#!/usr/bin/env python3
"""Fully automatic exact check of the rank-one bound i(A) <= D^2 - D + 1 in case B (gcd m >= 3) for one D.
Usage: python rank1_auto.py D [m ...]      (needs sympy)

For each m (default: every 3 <= m <= D not covered by Proposition 8):
 1. Normal form (Lemma 5): A1 = comp(c), x = e_0, A2 = e_0 e_{m-1}^T, f = z^m q(z)/chit(z) with
    q = 1 + c_{D-1} z + ... + c_m z^{D-m}; span shift => c_{D-m} = 0; weighted scaling c_k -> a^{D-k} c_k => charts
    'first nonzero of (c_{D-1}, c_{D-2}, ...) equals 1' (the all-zero point chi = t^D is graded, not normal).
 2. The conductor argument (Theorem 4: [N-2D+2, N] in G, N = D^2 - D) fails exactly on the union over minimal hitting
    sets S of {s_{g-1} = 0 : g in S}; each is solved in each chart with a lex Groebner basis.
 3. Every solution component is certified:
    - positive-dimensional: supp f in dZ IDENTICALLY in the parameters (progression test of Proposition 8 on the
      polynomial sequence) => not normal (Lemma 6); otherwise it is reported as UNRESOLVED;
    - points: graded => not normal; otherwise the full span S_n is computed exactly (over Q, or over Q[r]/(h) for
      algebraic points in shape position) and must reach M_D by n = D^2 - D + 1.
Prints 'RANK-ONE CASE B, D = ..: ALL STRATA SATISFY i <= ...: True/False'."""
import sys
import itertools
from fractions import Fraction as Fr
import sympy as sp

D = int(sys.argv[1])
NN = D * D - D; LO = NN - 2 * D + 2; NLEN = NN + 1
c = sp.symbols(f"c0:{D}"); r = sp.symbols("r")


def prop8_bound(m):
    K = D // m; cp = 0 if K <= 2 else (K - 1) ** 2
    return (m - 1) * (m * D - 1) + m * cp + 2 * D - m


def s_polys(m, fixed, L, pv):
    """s[g] = s_{g-1} = coefficient of z^g in f = N/chit, N = trunc_D(chit * sum_k pv[k-1] z^{km}) (case B normal form;
    pv = [p_1, ..., p_K], K = floor(D/m), symbols or values).  For K = 1 this is f = z^m q/chit."""
    chc = [sp.Integer(1)] + [fixed.get(c[D - i], c[D - i]) for i in range(1, D + 1)]
    inv = [sp.Integer(1)]
    for k in range(1, L + 1):
        inv.append(sp.expand(-sum(chc[i] * inv[k - i] for i in range(1, min(k, D) + 1))))
    Ncoef = [sp.Integer(0)] * (D + 1)
    for k, pk in enumerate(pv, start=1):
        for i in range(D + 1 - k * m):
            Ncoef[k * m + i] += pk * chc[i]
    Ncoef = [sp.expand(x) for x in Ncoef]
    s = {}
    for g in range(1, L + 1):
        s[g] = sp.expand(sum(Ncoef[i] * inv[g - i] for i in range(1, min(g, D) + 1)))
    return s          # s[g] = s_{g-1}


def minimize(fam):
    fam = sorted(set(fam), key=len); out = []
    for x in fam:
        if not any(o <= x for o in out):
            out.append(x)
    return out


def transversals(sets):
    fam = [frozenset()]
    for rr in sorted(sets, key=len):
        new = []
        for S in fam:
            if S & rr:
                new.append(S)
            else:
                new.extend(S | {g} for g in rr)
        fam = minimize(new)
    return fam


def failure_sets(s):
    nonzero_const = {g for g, e in s.items() if e != 0 and not e.free_symbols}
    memo = {}

    def go(t, mx):
        if t == 0:
            return {frozenset()}
        if (t, mx) in memo:
            return memo[(t, mx)]
        res = set()
        for g in range(min(t, mx), 0, -1):
            if s[g] == 0:
                continue
            add = frozenset() if g in nonzero_const else frozenset([g])
            for rest in go(t - g, g):
                res.add(rest | add)
        memo[(t, mx)] = res
        return res
    out = []
    for t in range(LO, NN + 1):
        reps = minimize(go(t, t))
        if any(len(x) == 0 for x in reps):
            continue
        out += transversals(reps)
    return minimize(out)


def graded(svals):
    """svals[b] = s_b (b >= 0), exact (sympy expr, possibly with parameters, or field elements reduced to 0 test).
    Proposition 8 progression test: d with all s_{beta + d k} = 0 (beta+1 not in dZ, k < D) => supp f in dZ."""
    for d in range(2, D + 1):
        if all(svals[beta + d * k] == 0 for beta in range(d) if (beta + 1) % d for k in range(D)):
            return d
    return None


def comp(cv):
    A = [[0] * D for _ in range(D)]
    for a in range(D - 1):
        A[a + 1][a] = 1
    for k in range(D):
        A[k][D - 1] = -cv[k]
    return A


# ---------- exact span over a field: elements are Fractions (h None) or sympy Polys in r reduced mod h -------------
class Field:
    def __init__(self, h=None):
        self.h = None if h is None else sp.Poly(h, r, domain="QQ")

    def el(self, e):
        if self.h is None:
            e = sp.nsimplify(e) if not isinstance(e, (int, Fr)) else e
            return Fr(int(sp.Rational(e).p), int(sp.Rational(e).q)) if not isinstance(e, Fr) else e
        return sp.Poly(e, r, domain="QQ").rem(self.h)

    def zero(self, x):
        return x == 0 if self.h is None else x.is_zero

    def mul(self, a, b):
        return a * b if self.h is None else (a * b).rem(self.h)

    def sub(self, a, b):
        return a - b if self.h is None else (a - b).rem(self.h)

    def add(self, a, b):
        return a + b if self.h is None else (a + b).rem(self.h)

    def inv(self, a):
        if self.h is None:
            return 1 / a
        return sp.Poly(sp.invert(a.as_expr(), self.h.as_expr(), r), r, domain="QQ")


def span_full(cv, yv, F, nmax):
    A1 = [[F.el(x) for x in row] for row in comp(cv)]
    A2 = [[(yv[j] if i == 0 else F.el(0)) for j in range(D)] for i in range(D)]
    Z = F.el(0)

    def reduce(vecs):
        basis, pivs = [], []
        for v in vecs:
            for b, pc in zip(basis, pivs):
                if not F.zero(v[pc]):
                    f = v[pc]; v = [F.sub(a, F.mul(f, bb)) for a, bb in zip(v, b)]
            pc = next((i for i, e in enumerate(v) if not F.zero(e)), None)
            if pc is None:
                continue
            iv = F.inv(v[pc]); v = [F.mul(e, iv) for e in v]
            for k, b in enumerate(basis):
                if not F.zero(b[pc]):
                    f = b[pc]; basis[k] = [F.sub(a, F.mul(f, bb)) for a, bb in zip(b, v)]
            basis.append(v); pivs.append(pc)
            if len(basis) == D * D:
                break
        return basis

    def mul(Bv, Am):
        out = []
        for i in range(D):
            for j in range(D):
                acc = Z
                for k in range(D):
                    x = Bv[i * D + k]
                    if not F.zero(x) and not F.zero(Am[k][j]):
                        acc = F.add(acc, F.mul(x, Am[k][j]))
                out.append(acc)
        return out
    basis = reduce([[A1[i][j] for i in range(D) for j in range(D)], [A2[i][j] for i in range(D) for j in range(D)]])
    for n in range(1, nmax + 1):
        if len(basis) == D * D:
            return n
        basis = reduce([mul(b, Am) for b in basis for Am in (A1, A2)])
    return None


def s_numeric(cv, m, F, L):
    A = comp(cv); u = [F.el(1)] + [F.el(0)] * (D - 1); out = []
    Af = [[F.el(x) for x in row] for row in A]
    for _ in range(L):
        out.append(u[m - 1])
        u = [sum((F.mul(Af[i][j], u[j]) for j in range(D)), F.el(0)) if F.h is None else
             sp.Poly(sum((F.mul(Af[i][j], u[j]).as_expr() for j in range(D)), sp.Integer(0)), r, domain="QQ").rem(F.h)
             for i in range(D)]
    return out


def solve_component(polys, vs):
    """Exhaustive decomposition of V(polys): if a Groebner generator g factors as prod f_i^e_i, then
    V(I) = union of V(I + f_i); recurse until every generator is irreducible. Linear systems are solved directly
    (parametric solution = a family), zero-dimensional ones by solve_zero; anything else is UNRESOLVED."""
    Gb = sp.groebner(polys, *vs, order="lex")
    ex = list(Gb.exprs)
    if ex == [1]:
        return [], Gb
    for g in ex:
        fl = sp.factor_list(g)[1]
        if len(fl) > 1 or (len(fl) == 1 and fl[0][1] > 1):
            out = []
            for f, _ in fl:
                out += solve_component(ex + [f], vs)[0]
            return out, Gb
    # graph components: every lex generator is  const * v - g(later variables)  with v its leading variable. Then
    # V(GB) is the graph of the map (later free variables) -> v, so the triangular solution is exhaustive.
    graph = {}
    for g in ex:
        lead = next(v for v in vs if v in g.free_symbols)
        P = sp.Poly(g, lead)
        if P.degree() != 1 or P.all_coeffs()[0].free_symbols:
            graph = None; break
        graph[lead] = sp.expand(-P.all_coeffs()[1] / P.all_coeffs()[0])
    if graph is not None and len(graph) == len(ex):
        sol = {}
        for v in reversed(vs):
            if v in graph:
                sol[v] = sp.expand(graph[v].subs(sol))
        assert all(sp.expand(g.subs(sol)) == 0 for g in ex)
        free_left = [v for v in vs if v not in sol]
        return [(sol, "family" if free_left else None)], Gb
    if Gb.is_zero_dimensional:
        return solve_zero(ex, vs), Gb
    print(f"    nonlinear positive-dimensional prime component {ex}", flush=True)
    return [({}, "UNRESOLVED-algebraic")], Gb


def solve_zero(polys, vs):
    """zero-dimensional system: recursive triangular solve. Rational values are substituted; the first irreducible
    factor of degree > 1 defines the field Q[r]/(h), and the remaining variables must then be in shape position."""
    Gb = sp.groebner(polys, *vs, order="lex")
    if list(Gb.exprs) == [1]:
        return []
    last = vs[-1]; rest = vs[:-1]
    uni = [g for g in Gb.exprs if g.free_symbols <= {last}]
    if not uni:
        return [({}, "UNRESOLVED-algebraic")]
    out = []
    for fac, _ in sp.factor_list(uni[0], last)[1]:
        if sp.Poly(fac, last).degree() == 1:
            val = sp.solve(fac, last)[0]
            sub = [x for x in (sp.expand(g.subs(last, val)) for g in Gb.exprs) if x != 0]
            if not rest:
                out.append(({last: val}, None)); continue
            if not sub:
                out.append(({}, "UNRESOLVED-algebraic")); continue
            for sol, h in solve_zero(sub, rest):
                sol = dict(sol); sol[last] = val; out.append((sol, h))
        else:
            G2 = sp.groebner(list(Gb.exprs) + [fac], *vs, order="lex")
            sol = {last: r}; ok = True
            for v in rest:
                lin = [g for g in G2.exprs if v in g.free_symbols and g.free_symbols <= {v, last}
                       and sp.Poly(g, v).degree() == 1]
                if not lin:
                    ok = False; break
                a1, a0 = sp.Poly(lin[0], v).all_coeffs()
                sol[v] = sp.rem(sp.expand((-a0 * sp.invert(a1, fac, last)).subs(last, r)), fac.subs(last, r), r)
            out.append((sol, fac.subs(last, r)) if ok else ({}, "UNRESOLVED-algebraic"))
    return out


def run_m(m, k0=1):
    """normal form with p_1 = ... = p_{k0-1} = 0, p_{k0} = 1 (scaling) and c_{D - k0 m} = 0 (span shift
    chit -> chit - tau N, the z^{k0 m} coefficient of N being p_{k0} = 1)."""
    K = D // m
    psym = list(sp.symbols(f"p{k0 + 1}:{K + 1}")) if K > k0 else []
    pv = [sp.Integer(0)] * (k0 - 1) + [sp.Integer(1)] + psym
    fixed = {c[D - k0 * m]: sp.Integer(0)}
    s = s_polys(m, fixed, NN, pv)
    free = [v for v in c if v not in fixed] + psym
    sets = failure_sets(s)
    order = [c[k] for k in range(D - 1, -1, -1) if c[k] not in fixed] + psym
    charts = [({w: sp.Integer(0) for w in order[:i]} | {v: sp.Integer(1)}) for i, v in enumerate(order)]
    print(f"m = {m}, K = {K}, normal form p_1..p_{k0} = {pv[:k0]}, free {free}: {len(sets)} minimal failure sets", flush=True)
    seen = set(); ok = True
    for S in sets:
        for sub in charts:
            polys = [sp.expand(s[g].subs(sub)) for g in S]
            if any(pp != 0 and not pp.free_symbols for pp in polys):
                continue
            polys = [pp for pp in polys if pp != 0]
            vs = [v for v in free if v not in sub]
            comps = [({}, None)] if not polys else solve_component(polys, vs)[0]
            for sol, kind in comps:
                if kind == "UNRESOLVED-algebraic":
                    print("  UNRESOLVED algebraic component", S, sub); ok = False; continue
                val = lambda v: sp.expand(sp.sympify(fixed.get(v, sub.get(v, sol.get(v, v)))))  # noqa: E731
                cv = [val(c[k]) for k in range(D)]
                pvals = [sp.Integer(0)] * (k0 - 1) + [sp.Integer(1)] + [val(x) for x in psym]
                key = (tuple(str(x) for x in cv + pvals), str(kind))
                if key in seen:
                    continue
                seen.add(key)
                params = set().union(*[x.free_symbols for x in cv + pvals]) - {r}
                chi = " + ".join([f"t^{D}"] + [f"({cv[k]}) t^{k}" for k in range(D - 1, -1, -1) if cv[k] != 0])
                if K > 1:
                    chi += f"; (p_1..p_K) = {tuple(pvals)}"
                sv = s_polys(m, {c[k]: cv[k] for k in range(D)}, D * D + D, pvals)
                svals = [sv[b + 1] for b in range(D * D + D - 1)]
                if params:
                    d = graded(svals)
                    if d:
                        print(f"  family chi = {chi}: supp f in {d}Z identically -> not normal", flush=True)
                    else:
                        print(f"  family chi = {chi}: NOT graded -> UNRESOLVED (needs a family check)", flush=True)
                        ok = False
                    continue
                h = kind if kind not in (None, "family") else None
                F = Field(h)
                sF = [F.el(x) for x in svals]
                d = graded([0 if F.zero(x) else 1 for x in sF])
                tag = f"  [over Q[r]/({h})]" if h is not None else ""
                if d:
                    print(f"  point chi = {chi}{tag}: graded ({d}Z) -> not normal", flush=True)
                    continue
                n = span_full(cv, sF[:D], F, NLEN)       # y = (s_0, ..., s_{D-1}) in the companion basis
                print(f"  point chi = {chi}{tag}: full span at n = {n}", flush=True)
                ok &= (n is not None and n <= NLEN)
    return ok


if __name__ == "__main__":
    ms = [int(x) for x in sys.argv[2:]] or [m for m in range(3, D + 1) if prop8_bound(m) > NLEN]
    print(f"D = {D}, bound {NLEN}; m values not covered by Proposition 8: {ms}", flush=True)
    res = [run_m(m, k0) for m in ms for k0 in range(1, D // m + 1)]
    print(f"RANK-ONE CASE B, D = {D}, m in {ms}: ALL STRATA SATISFY i <= {NLEN}: {all(res)}")
