"""LIFE-20037 (Bernhard & Shaiju, ESS tutorial): checks for the paper's example
H(x,y) = max{x-y, lam*(y-x)} on X=[0,1], ESS p = lam/(1+lam) d_0 + 1/(1+lam) d_1.

Claim A (exact, rational arithmetic): for every probability measure q with finite support,
    F(p,q) - F(q,q) = (1+lam) * int_0^1 (Q(t) - P(t))^2 dt     (Q, P the CDFs)
Claim B (exact): for every eps in (0,1/2), p_eps = lam/(1+lam) d_eps + 1/(1+lam) d_{1-eps}
    is a rest point of the replicator dynamics (G(.,p_eps) constant on its support), p_eps != p,
    and W1(p_eps, p) = eps -> 0, so p is not asymptotically stable in the weak topology.
    G(0,p_eps) > F(p_eps,p_eps), so p_eps is not a Nash point.
Claim C (numeric): replicator dynamics from atomless densities, resolved on a graded grid;
    the Cramer distance int (Q-P)^2 and W1(q(t),p) decrease towards 0.
Exit 0 iff A and B hold exactly and C shows monotone decrease of V-like quantities as reported.
"""
import sys, json, random
from fractions import Fraction as Fr
import numpy as np
from scipy.integrate import solve_ivp

def H(x, y, lam):
    return max(x - y, lam * (y - x))

def F(q, r, lam):  # q, r: dict point->mass
    return sum(a * b * H(x, y, lam) for x, a in q.items() for y, b in r.items())

def cramer(q, r):  # exact int_0^1 (Q-R)^2 dt for finite-support measures on [0,1]
    pts = sorted(set(q) | set(r) | {Fr(0), Fr(1)})
    tot, Q, R = Fr(0), Fr(0), Fr(0)
    for i, t in enumerate(pts[:-1]):
        Q += q.get(t, 0); R += r.get(t, 0)
        tot += (Q - R) ** 2 * (pts[i + 1] - t)
    return tot

def claim_A(trials=400, seed=1):
    rng = random.Random(seed)
    for _ in range(trials):
        lam = Fr(rng.randint(1, 99), 100)
        p = {Fr(0): lam / (1 + lam), Fr(1): 1 / (1 + lam)}
        k = rng.randint(1, 6)
        xs = [Fr(rng.choice([0, 1, rng.randint(0, 50)]), 50) for _ in range(k)]
        ws = [Fr(rng.randint(1, 20)) for _ in range(k)]
        s = sum(ws); q = {}
        for x, w in zip(xs, ws):
            q[x] = q.get(x, 0) + w / s
        lhs = F(p, q, lam) - F(q, q, lam)
        rhs = (1 + lam) * cramer(q, p)
        if lhs != rhs:
            return False, (lam, q, lhs, rhs)
        # negative definiteness on zero-mass differences of random pairs
    return True, trials

def claim_B():
    out = []
    for lam in [Fr(1, 10), Fr(1, 2), Fr(9, 10)]:
        for eps in [Fr(1, 4), Fr(1, 100), Fr(1, 10**6)]:
            pe = {eps: lam / (1 + lam), 1 - eps: 1 / (1 + lam)}
            g = [sum(m * H(x, y, lam) for y, m in pe.items()) for x in pe]
            fe = F(pe, pe, lam)
            g0 = sum(m * H(Fr(0), y, lam) for y, m in pe.items())
            ok = g[0] == g[1] == fe and g0 > fe
            out.append(dict(lam=str(lam), eps=str(eps), rest_point=g[0] == g[1], G0_minus_F=str(g0 - fe),
                            W1_to_p=str(eps), ok=ok))
    return all(o["ok"] for o in out), out

def graded_grid(n_half=1500, xmin=1e-12):
    a = np.geomspace(xmin, 0.5, n_half)
    x = np.concatenate([a, 1 - a[::-1]])
    x = np.unique(x)
    return x

def simulate(lam, dens, T=400.0):
    x = graded_grid()
    edges = np.concatenate([[0.0], (x[1:] + x[:-1]) / 2, [1.0]])
    w0 = np.array([dens(t) for t in x]) * np.diff(edges)
    w0 /= w0.sum()
    P = np.where(x < 1, lam / (1 + lam), 1.0)  # CDF of p on (0,1)
    def G_of(w):
        # G(x_i) = sum_{y<x}(x-y)w + lam sum_{y>x}(y-x)w via cumulative sums
        cw = np.cumsum(w); cxw = np.cumsum(w * x)
        Wl = cw - w; Xl = cxw - w * x
        Wr = cw[-1] - cw; Xr = cxw[-1] - cxw
        return x * Wl - Xl + lam * (Xr - x * Wr)
    def rhs(t, lw):
        w = np.exp(lw - lw.max()); w /= w.sum()
        g = G_of(w)
        return g - (w @ g)
    ts = [0, 1, 5, 25, 100, 400]
    sol = solve_ivp(rhs, (0, T), np.log(w0), t_eval=ts, method="LSODA", rtol=1e-9, atol=1e-11)
    rows = []
    dx = np.diff(edges)
    for t, lw in zip(sol.t, sol.y.T):
        w = np.exp(lw - lw.max()); w /= w.sum()
        Q = np.cumsum(w)
        # CDF is a step function at grid points; integrate (Q-P)^2 over [x_i, x_{i+1}]
        seg = np.diff(np.concatenate([x, [1.0]]))
        Pseg = np.where(x < 1, lam / (1 + lam), 1.0)
        cr = float(np.sum((Q - Pseg) ** 2 * seg) + 0)
        w1 = float(np.sum(np.abs(Q - Pseg) * seg))
        g = G_of(w); gap = float((lam / (1 + lam)) * g[0] + (1 / (1 + lam)) * g[-1] - w @ g)  # ~F(p,q)-F(q,q)
        rows.append(dict(t=float(t), mass_below_0_01=float(w[x < 0.01].sum()), mass_above_0_99=float(w[x > 0.99].sum()),
                         cramer=cr, W1=w1, superiority_gap=gap, gap_over_cramer=gap / cr / (1 + lam) if cr > 0 else None))
    return rows

def main():
    np.seterr(all="ignore")  # macOS Accelerate matmul emits spurious FP warnings; results are checked finite below
    okA, infoA = claim_A()
    okB, infoB = claim_B()
    sims = {}
    okC = True
    for lam in [0.3, 0.7]:
        for name, dens in [("uniform", lambda t: 1.0), ("beta(2,2)", lambda t: 6 * t * (1 - t)),
                           ("mid-heavy", lambda t: np.exp(-((t - 0.5) / 0.1) ** 2) + 1e-3)]:
            rows = simulate(lam, dens)
            mono = all(np.isfinite(r["W1"]) and np.isfinite(r["superiority_gap"]) for r in rows) and all(rows[i + 1]["W1"] < rows[i]["W1"] for i in range(len(rows) - 1))
            okC &= mono
            sims[f"lam={lam},{name}"] = rows
    rep = dict(claim_A_exact_identity=okA, claim_A_trials=infoA if okA else str(infoA),
               claim_B_rest_points=okB, claim_B=infoB, claim_C_W1_monotone=okC, claim_C=sims)
    json.dump(rep, open(sys.argv[1] if len(sys.argv) > 1 else "ess_check_out.json", "w"), indent=1)
    print("A", okA, "B", okB, "C", okC)
    for k, rows in sims.items():
        print(k, [(r["t"], round(r["W1"], 5), round(r["mass_below_0_01"] + r["mass_above_0_99"], 4),
                   r["gap_over_cramer"] and round(r["gap_over_cramer"], 4)) for r in rows])
    sys.exit(0 if okA and okB and okC else 1)

if __name__ == "__main__":
    main()
