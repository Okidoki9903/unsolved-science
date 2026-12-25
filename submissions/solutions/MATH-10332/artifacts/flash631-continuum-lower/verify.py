"""Offline exact replay of the source matrices and the signed-lag witnesses."""
import gzip
import hashlib
import json
import runpy
import tempfile
from fractions import Fraction as F
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "source"
CERT_HASH = "5e214152f7d97f1dd48aca96a68e698776ed63075869c243a573dd945d105cfb"
CHECKER_HASH = "9b2a6bd6463002530dfa675628f3bfe996a83dc9bdc6e1a7b09abe919ed1660c"
CAP = F(381, 1000)
TARGET = F("0.380635346125643403")
SHIFT = F(1835451035, 2**63)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_hash(data, digest):
    require(hashlib.sha256(data).hexdigest() == digest, "source hash mismatch")


def shifted_coefficient(original):
    value = F(original) - SHIFT
    encoded = float(value)
    require(F(encoded) == value, "shifted source coefficient is not exactly representable")
    return encoded


def strengthen_matrix(leaf, source):
    shifted = dict(leaf)
    for key in ("gamma0", "gamma2"):
        shifted[key] = shifted_coefficient(leaf[key])
    shifted["lam"] = [shifted_coefficient(v) for v in leaf["lam"]]
    result = source["verify_leaf_pure_h"](shifted, leaf_idx=0, check_claimed_lb=True)
    return shifted, result["cert_exact_fr"]


def check_leaf(leaf, row, matrix_gain=F(0)):
    n = leaf["n"]
    mu, lam = list(map(F, leaf["mu"])), list(map(F, leaf["lam"]))
    base = F(leaf.get("cert_lb_arb_lower", leaf.get("cert_lb_float64")))
    alpha = F(leaf["alpha"])
    norm = sum(max(v, 0) for v in mu) - (max(mu[0], 0) + max(mu[-1], 0)) / F(2)
    base += matrix_gain/(4*norm)
    q0 = 1 - 2*CAP - F(2, 3*n)
    require(n*q0 > 4 and min(lam) >= 0 and alpha >= 0, "moment hypotheses")
    gain = F(8, 15*n**3) * q0/(2+q0)
    theta = F(row["theta"])
    require(theta >= 0, "negative diagonal threshold")
    penalty = sum(max(theta-v, 0)*(F(1, 3) if i in (0, n) else 1)
                  for i, v in enumerate(lam))
    initial = n*theta/2 + max(0, -mu[n])
    residual = initial
    pairs = F(0)
    for key, value in row["pair_weights"].items():
        j, x = int(key), F(value)
        require(str(j) == key and 0 < j < n, "invalid lag index")
        require(0 <= x <= max(0, min(mu[n-j], mu[n+j])), "pair exceeds signed weights")
        pairs += x
        residual -= 6*j*x
    require(residual >= 0 and norm > 2*pairs, "invalid budget or denominator")
    conditional = (norm*base + (alpha*gain-penalty)/4 + residual/(3*n))/(norm-2*pairs)
    bound = max(base, min(CAP, conditional))
    expected = dict(n=n, base=base, cap=CAP, norm=norm, alpha=alpha, q0=q0,
                    min_lambda=min(lam), negative_mu0=max(0, -mu[n]), moment_gain=gain,
                    diagonal_penalty=penalty, initial_budget=initial, residual_budget=residual,
                    conditional_floor=conditional, bound=bound)
    require(set(row) == set(expected) | {"theta", "pair_weights"}, "unexpected witness fields")
    for field, value in expected.items():
        require(F(row[field]) == value, f"wrong {field}")
    return base, bound


def must_reject(operation, *args):
    try:
        operation(*args)
    except ValueError:
        return
    raise ValueError("altered input was accepted")


def main():
    checker = (SOURCE / "verify_lower.py").read_bytes()
    raw = gzip.decompress((SOURCE / "cert_global_pure_h_v3.json.gz").read_bytes())
    check_hash(checker, CHECKER_HASH)
    check_hash(raw, CERT_HASH)
    data = json.loads(raw)
    receipt = json.loads((HERE / "leaves.json").read_bytes())
    rows, leaves = receipt["leaves"], data["leaves"]
    require(receipt["source_sha256"] == CERT_HASH and len(rows) == len(leaves) == 17,
            "unmatched source or missing leaf")
    # Run the authenticated bytes in a new directory with no bytecode cache.
    with tempfile.TemporaryDirectory() as directory:
        source_path = Path(directory) / "verify_lower.py"
        source_path.write_bytes(checker)
        source = runpy.run_path(str(source_path))
        result = source["verify_global_pure_h"](data, check_claimed_lb=True)
        require(result["global_lb_floor35"] == "0.38063502505212322447470830770649724",
                "source floor mismatch")
        source["run_negative_controls_leaf"](leaves[result["bottleneck_idx"]])
        shifted, source_bound = strengthen_matrix(leaves[0], source)
    gain = SHIFT*(shifted["n"] + F(3, 4))
    base, first_bound = check_leaf(shifted, rows[0], gain)
    require(base <= source_bound, "shifted floor exceeds certified scalar")
    bounds = [first_bound] + [check_leaf(leaf, row)[1] for leaf, row in zip(leaves[1:], rows[1:])]
    exact = min(bounds)
    require(TARGET <= exact < TARGET + F(1, 10**18), "incorrect announced decimal floor")
    must_reject(check_hash, raw + b" ", CERT_HASH)
    must_reject(check_hash, checker + b" ", CHECKER_HASH)
    must_reject(check_leaf, shifted, dict(rows[0], pair_weights={"8": "1"}), gain)
    must_reject(check_leaf, shifted, dict(rows[0], conditional_floor="1"), gain)
    must_reject(check_leaf, shifted, dict(rows[0], diagonal_penalty="0"), gain)
    must_reject(check_leaf, shifted, rows[0], 2*gain)
    print("Source verified through 35 decimal places:", result["global_lb_floor35"])
    print("Verified 17 strengthened leaves; minimum at leaf", bounds.index(exact))
    print("Exact lower bound:", exact)
    print("18-decimal floor: 0.380635346125643403")
    print("Passed six altered-input controls, including a doubled matrix gain.")


if __name__ == "__main__":
    main()
