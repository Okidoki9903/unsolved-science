"""NOTE: this script uses the normal form y = e_{m-1}, which is valid only when 2m > D (all m >= 3 for D = 5).
rank1_auto.py implements the general normal form N = trunc_D(chit * P(z^m)).
D = 5, rank-one case B with gcd m in {3, 4, 5}: compute the locus where the conductor argument
([N-2D+2, N] = [12, 20] in G, N = 20) fails.  Normal form (Lemma 5): A1 = comp(c), x = e_0, y = e_{m-1}, so
f = z^m q(z)/chit(z), q = 1 + c_{D-1} z + ... + c_m z^{D-m}, chit = 1 + c_{D-1} z + ... + c_0 z^D.
Span shift (f -> f/(1 - tau f)) changes chit by -tau z^m q: it lets us set c_{D-m} = 0 (for m = D: c_0 = 0).
Weighted scaling c_k -> a^{D-k} c_k: charts 'first nonzero of (c_{D-1}, c_{D-2}, ...) equals 1'."""
import itertools, sys, sympy as sp
D, NN, LO = 5, 20, 12
m = int(sys.argv[1])
c = sp.symbols(f"c0:{D}"); z = sp.symbols("z")
fixed = {c[D - m]: 0}
chit = 1 + sum(c[k] * z**(D - k) for k in range(D))
q = 1 + sum(c[k] * z**(D - k) for k in range(m, D))
ser = sp.series(z**m * q / chit, z, 0, NN + 1).removeO()
s = {g: sp.expand(ser.coeff(z, g).subs(fixed)) for g in range(1, NN + 1)}   # s_{g-1}
free = [v for v in c if v not in fixed]
print("m", m, "free params", free)
nonzero_const = {g for g, e in s.items() if e != 0 and not e.free_symbols}
def parts(t, maxpart):
    if t == 0: yield (); return
    for g in range(min(t, maxpart), 0, -1):
        if s[g] == 0: continue
        for rest in parts(t - g, g): yield (g,) + rest
allsets = set()
for t in range(LO, NN + 1):
    reps = [tuple(sorted(set(g for g in p if g not in nonzero_const))) for p in parts(t, t)]
    if any(len(r) == 0 for r in reps): continue
    picks = set(frozenset(pk) for pk in itertools.product(*[r for r in set(reps)]))
    allsets |= picks
allsets = [x for x in allsets if not any(o < x for o in allsets)]
print("minimal vanishing sets (g with s_{g-1} = 0):", sorted(sorted(x) for x in allsets))
order = [c[k] for k in range(D - 1, -1, -1) if c[k] not in fixed]
charts = []
for i, v in enumerate(order):
    charts.append(({w: 0 for w in order[:i]} | {v: 1}, f"{[str(w) for w in order[:i]]}=0,{v}=1"))
for x in sorted(allsets, key=lambda x: (len(x), sorted(x))):
    for sub, name in charts:
        polys = [sp.expand(s[g].subs(sub)) for g in x]
        if any(p != 0 and not p.free_symbols for p in polys): continue
        polys = [p for p in polys if p != 0]
        vs = [v for v in free if v not in sub]
        if not polys: print(" set", sorted(x), name, ": NO CONDITIONS (whole chart)"); continue
        Gb = sp.groebner(polys, *vs, order="lex")
        if list(Gb.exprs) == [1]: continue
        dim = "?"
        try: dim = "zero-dim" if Gb.is_zero_dimensional else "POSITIVE-DIM"
        except Exception: pass
        print(" set", sorted(x), name, dim, ":", str(list(Gb.exprs))[:300], flush=True)
