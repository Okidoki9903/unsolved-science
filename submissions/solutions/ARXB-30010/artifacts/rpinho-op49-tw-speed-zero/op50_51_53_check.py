"""ARXB-30010 Open Problems 50, 51, 53 (Wang & Salmaniw, arXiv:2201.09150v3).
1. Kernel reduction for (2.28) at c = 0: K(x) = int_0^inf G(s) Heat(d3 s, x) ds is even, has integral 1, and equals
   the Laplace kernel e^{-|x|/l}/(2l) (weak G) and (1+|x|/l) e^{-|x|/l}/(4l) (strong G), l = sqrt(d3 tau).
2. Front speeds of (2.20) with f(u) = u(1-u), d = 1, for |gamma| < d and tau in {0, 1, 5} (well-posed range),
   plus a grid refinement, and tau = 0 with strong repulsion gamma in {-3, -6} (pushed fronts).
Exit 0 iff the kernel identities hold to 1e-6 and every |gamma| < d speed is within 0.005 of the
pulled-front value 2 - (3/2) ln 2 / (T/2) = 1.9792 (T = 100) and the gamma = -6 front is faster than 2.1."""
import sys, json, math
import numpy as np
from scipy.integrate import quad
from front_speed import run

def kernels(d3=0.7, tau=1.3):
    l = math.sqrt(d3 * tau); out = []
    heat = lambda s, x: math.exp(-x * x / (4 * d3 * s)) / math.sqrt(4 * math.pi * d3 * s)
    Gw = lambda s: math.exp(-s / tau) / tau
    Gs = lambda s: s * math.exp(-s / tau) / tau ** 2
    for name, G, exact in [("weak", Gw, lambda x: math.exp(-abs(x) / l) / (2 * l)),
                           ("strong", Gs, lambda x: (1 + abs(x) / l) * math.exp(-abs(x) / l) / (4 * l))]:
        K = lambda x: quad(lambda s: G(s) * heat(s, x), 0, np.inf, limit=400)[0]
        err = max(abs(K(x) - exact(x)) for x in [0.05, 0.3, 1.0, 2.5, -1.0])
        mass = quad(exact, -np.inf, np.inf)[0]
        out.append(dict(kernel=name, max_abs_err=err, integral=mass, even=abs(K(0.7) - K(-0.7)) < 1e-12))
    return out

if __name__ == "__main__":
    ker = kernels(); print(ker)
    rows = []
    for g in [-0.9, -0.5, 0.0, 0.5, 0.9]:
        for t in [0.0, 1.0, 5.0]:
            r = run(g, t); rows.append(r); print(r, flush=True)
    ref = [dict(run(g, 5.0, h=0.05), h=0.05) for g in [-0.9, 0.9]]
    push = [run(g, 0.0, L=700.0) for g in [-3.0, -6.0]]
    print(ref, push)
    target = 2 - 1.5 * math.log(2) / 50
    ok = all(k["max_abs_err"] < 1e-6 and abs(k["integral"] - 1) < 1e-8 and k["even"] for k in ker) \
        and all(abs(r["speed"] - target) < 0.005 for r in rows + ref) and push[1]["speed"] > 2.1
    json.dump(dict(kernels=ker, pulled_target=target, speeds=rows, refinement=ref, strong_repulsion_tau0=push, ok=ok),
              open(sys.argv[1] if len(sys.argv) > 1 else "op50_51_53_results.json", "w"), indent=1)
    print("OK" if ok else "FAIL"); sys.exit(0 if ok else 1)
