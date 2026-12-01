import json, warnings
from fractions import Fraction as Fr
import hb_lyap_h as Hh, hb_cycles_nd as ND
warnings.filterwarnings("ignore")
g, b, mu = Fr(196, 625), Fr(24, 25), Fr(1, 100)
for h in (6, 8, 10):
    for rho in (Fr(999999, 1000000),):
        st, m = Hh.search_h(g, b, mu, Fr(1), h, rho)
        print(f"h={h} rho={rho}: margin {m}", flush=True)
        if m and m > 1e-9:
            c = Hh.certify_h(g, b, mu, Fr(1), h, rho)
            print("  exact cert:", c is not None, flush=True)
            if c:
                json.dump({"gamma": str(g), "beta": str(b), "mu": str(mu), "L": "1", "cert": c}, open("lyap_h_last_196_625_24_25.json", "w"), indent=1)
                raise SystemExit
for K in range(25, 41):
    c, m = ND.find_nd(K, g, b, mu, Fr(1))
    print(f"nd cycle K={K}: margin {m} {'CERT' if c else ''}", flush=True)
    if c: break
