"""Tests for exp_lyapunov_cert.py: all certificates verify; tampered ones fail; RK4 cross-check
that V(x(t)) = V(x(0)) e^{-2t} along trajectories of the 3-chain (float, sanity only)."""
import copy, json, math, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import exp_lyapunov_cert as X
D = pathlib.Path(__file__).parent / "certs_exp"
res = []
def expect(name, p, want):
    try: ok, _ = X.verify(p)
    except Exception as e: ok = False
    print(("PASS" if ok == want else "FAIL") + f": {name} -> verified={ok}"); res.append(ok == want)
for fp in sorted(D.glob("*.json")):
    expect(f"valid {fp.stem}", json.loads(fp.read_text()), True)
c3 = json.loads((D / "AKP_chain3.json").read_text())
p = copy.deepcopy(c3); p["aux"][1]["exp_num"] = "x1*E"; expect("Z exponent without -x1 (singular at x2=0)", p, False)
p = copy.deepcopy(c3); p["aux"][1]["rate"] = "-2*x1"; expect("wrong Z rate", p, False)
p = copy.deepcopy(c3); p["coords"] = ["x2", "x1*E", "x0*Z"]; expect("non-triangular coordinate order", p, False)
p = copy.deepcopy(c3); p["f"][1] = "-x1 + 2*x1*x2"; expect("different system, same certificate", p, False)
p = copy.deepcopy(c3); p["rate"] = "2"; expect("wrong decay rate", p, False)
p = copy.deepcopy(c3); p["coords"][1] = "x1"; expect("drop multiplier E", p, False)
p = copy.deepcopy(c3); p["coords"][0] = "x0*Z*Z"; expect("wrong power of Z", p, False)
# RK4 cross-check on the 3-chain
def f(x): return [x[0]*(x[1]-1), x[1]*(x[2]-1), -x[2]]
def F(a): return math.expm1(a)/a if a else 1.0
def V(x): return (x[0]*math.exp(x[1]*F(x[2])))**2 + (x[1]*math.exp(x[2]))**2 + x[2]**2
worst = 0.0
for x0 in ([1, 1, 3], [-2, 0.5, 2], [0.3, -4, 1.5], [5, 2, -1]):
    x = list(map(float, x0)); v0 = V(x); h = 1e-4; t = 0.0
    for _ in range(40000):
        k1 = f(x); k2 = f([a + h/2*b for a, b in zip(x, k1)]); k3 = f([a + h/2*b for a, b in zip(x, k2)]); k4 = f([a + h*b for a, b in zip(x, k3)])
        x = [a + h/6*(b + 2*c + 2*d + e) for a, b, c, d, e in zip(x, k1, k2, k3, k4)]; t += h
    worst = max(worst, abs(V(x) / (v0 * math.exp(-2*t)) - 1))
print(f"RK4: max relative deviation of V(x(t)) from V(x0)e^-2t over t in [0,4]: {worst:.2e}")
res.append(worst < 1e-6)
print("ALL PASS" if all(res) else "SOME FAILED"); sys.exit(0 if all(res) else 1)
