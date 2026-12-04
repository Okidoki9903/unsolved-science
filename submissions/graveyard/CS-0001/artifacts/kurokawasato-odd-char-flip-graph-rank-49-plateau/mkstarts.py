"""Build exact starting schemes and their images mod p.

usage: python3 -I mkstarts.py <plinopt-prefix-of-48> <alphaevolve-notebook> <outdir>
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from schemes import G, brent_errors, from_alphaevolve, from_sms, save_json, standard, strassen2, to_mod, write_modp

sms, nb, out = sys.argv[1:4]
exact = {
    "standard64": (standard(), "Q", "standard algorithm"),
    "strassen49": (strassen2(), "Q", "Strassen's 2x2 algorithm on 2x2 blocks"),
    "dps48": (from_sms(sms), "Q", "rank 48 over Z[1/2] (Dumas-Pernet-Sedoglavic class, t = 1/4 member), PLinOpt files"),
    "ae48": (from_alphaevolve(nb), "Q(i)", "AlphaEvolve rank 48 over Z[1/2, i]"),
}
for name, (terms, field, note) in exact.items():
    bad = brent_errors(terms)
    print(f"{name}: rank {len(terms)} over {field}, {bad} Brent equations violated")
    assert bad == 0
    save_json(os.path.join(out, f"{name}.json"), terms, field, note)

for p in (3, 5, 7, 11, 13):
    r = next((x for x in range(2, p) if x * x % p == p - 1), None)
    for name, (terms, field, _) in exact.items():
        if field == "Q(i)" and r is None:
            continue
        mod = [tuple([to_mod(v, p, r) for v in f] for f in t) for t in terms]
        bad = brent_errors(mod, p)
        assert bad == 0, (name, p, bad)
        write_modp(os.path.join(out, f"{name}.p{p}.txt"), [mod], p)
print("mod-p images written")
