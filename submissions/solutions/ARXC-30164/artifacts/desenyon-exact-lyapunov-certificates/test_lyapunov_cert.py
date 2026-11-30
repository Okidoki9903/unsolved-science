"""Negative / tamper tests for lyapunov_cert.py (run: python3 test_lyapunov_cert.py)."""
import copy, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import lyapunov_cert as L
D = pathlib.Path(__file__).parent / "certs"
load = lambda n: json.loads((D / f"{n}.json").read_text())
def expect(name, payload, want):
    try:
        ok, rep = L.verify(payload)
    except Exception as e:
        ok, rep = False, {"error": str(e)}
    status = "PASS" if ok == want else "FAIL"
    print(f"{status}: {name} -> verified={ok}")
    return ok == want
res = []
for sub in ("certs", "certs_new"):
    for fp in sorted((pathlib.Path(__file__).parent / sub).glob("*.json")):
        res.append(expect(f"valid {sub}/{fp.stem}", json.loads(fp.read_text()), True))
p = load("fig2_A"); p["certificates"]["decrease"]["gram"][0][0] = str(L.Fraction(p["certificates"]["decrease"]["gram"][0][0]) + 1)
res.append(expect("tampered Gram entry (identity breaks)", p, False))
p = load("fig2_B_AKP"); g = p["certificates"]["decrease"]["gram"]; g[1][2] = g[2][1] = "-20"; g[1][1] = str(L.Fraction(g[1][1]) - 0)
res.append(expect("tampered off-diagonal (identity breaks)", p, False))
p = load("T14_4"); p["claim"] = "global_asymptotic_stability"
res.append(expect("T14_4 claimed GAS with delta=0", p, False))
p = load("fig2_A"); p["f"][1] = "7*x0^4 + 3*x1 - 2*x2"   # unstable x1 direction
res.append(expect("unstable system with old certificate", p, False))
p = load("fig2_B_AKP"); p["V"]["logs"][0]["c"] = "-1"
res.append(expect("negative log coefficient", p, False))
p = load("fig2_A"); p["certificates"]["V_lower"]["eps"] = "0"
res.append(expect("eps = 0 in V_lower", p, False))
p = load("fig2_A"); p["V"]["poly"] += " + 1"
res.append(expect("V(0) != 0", p, False))
# Gram matrix matching the identity but indefinite: f = -x + x^3 (equilibria at +-1), V = x^2/2,
# -N = x^2 - x^4 = [x, x^2] diag(1, -1) [x, x^2]^T  -> identity holds, PSD must fail.
res.append(expect("identity-matching indefinite Gram (f=-x+x^3)", {"variables":["x"],"f":["-x + x^3"],"V":{"poly":"x^2/2"},"certificates":{
  "V_lower":{"eps":"1/2","powers":[1],"basis":[[1]],"gram":[["0"]]},"decrease":{"delta":"0","basis":[[1],[2]],"gram":[["1","0"],["0","-1"]]}}}, False))
res.append(expect("psd_exact sanity", {"variables":["x"],"f":["-x"],"V":{"poly":"x^2"},"certificates":{
  "V_lower":{"eps":"1","powers":[1],"basis":[[1]],"gram":[["0"]]},"decrease":{"delta":"0","basis":[[1]],"gram":[["2"]]}}}, True))
print("ALL PASS" if all(res) else "SOME FAILED"); sys.exit(0 if all(res) else 1)
