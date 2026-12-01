import json, sys, warnings
from fractions import Fraction as Fr
import hb_lyap_h as Hh
warnings.filterwarnings("ignore")
g, b, mu, rho, h, out = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3]), Fr(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
c = Hh.certify_h(g, b, mu, Fr(1), h, rho)
if c is None:
    print("no exact certificate"); sys.exit(1)
ok, checks = Hh.verify_h(c, g, b, mu, Fr(1), h)
print("exact verification:", ok, checks)
json.dump({"gamma": str(g), "beta": str(b), "mu": str(mu), "L": "1", "cert": c}, open(out, "w"), indent=1)
