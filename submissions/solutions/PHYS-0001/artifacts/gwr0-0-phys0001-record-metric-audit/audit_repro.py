#!/usr/bin/env python3
"""Reproducible evidence for the PHYS-0001 spec audit (handle: gwr0-0).

Run from the repository root:   python3 <this file>
Standard library only. Recomputes every number quoted in the submission:

 1. The tracked record code [[144,12,12]] (Bravyi et al., Nature 627, 778 (2024))
    under the registered verifier: rate 0.0833 < spec_min_rate 0.15, so
    meets_spec_targets = false, and distance_status = upper_bound_only.
 2. The exact-distance verdict of the registered verifier is qubit-order
    dependent: the same [[132,24,7]] code is "exact 7" for 5 of 8 relabellings
    and "upper_bound_only 8" for 3 of 8.
 3. The exact-certification reach implied by EXACT_DISTANCE_MAX_N=20 and
    MITM_MAX_SUPPORTS=400000: d<=7 for n<=133, d<=8 for n<=56, d>=13 only n<=27.
 4. The merged M2 milestone's own protocol table: rounds=d -> 0.7832% (Z) /
    0.7662% (X), P(p_th>=0.8%) = 0.288/0.212; equal_rounds=6 -> 0.9112%/0.8868%.
"""
import json, math, pathlib, random, subprocess, sys

VERIFY_REL = "verifiers/phys-0001-qldpc/verify.py"
RECORD_ART = "submissions/solutions/PHYS-0001/artifacts/sanjog-p-phys-0001-132-24-7.json"
M2_ART = ("submissions/solutions/PHYS-0001/artifacts/"
          "brean0-bb-7tick-bposd-threshold-m2/phys0001_m2_full_report.json")
MITM_MAX_SUPPORTS = 400_000


def repo_root() -> pathlib.Path:
    for cand in [pathlib.Path.cwd(), *pathlib.Path(__file__).resolve().parents]:
        if (cand / VERIFY_REL).exists():
            return cand
    sys.exit("run from the unsolved-science repository root")


def run_verifier(payload: dict, tmp: pathlib.Path) -> dict:
    tmp.write_text(json.dumps(payload))
    out = subprocess.run([sys.executable, VERIFY_REL, str(tmp)],
                         capture_output=True, text=True).stdout
    return json.loads(out)


def bb_rows(l, m, A, B):
    """Bit-packed bivariate-bicycle checks: qubit (a,i,j) -> a*l*m + i*m + j."""
    N = l * m
    idx = lambda i, j: (i % l) * m + (j % m)
    HX, HZ = [], []
    for i in range(l):
        for j in range(m):
            r = 0
            for dx, dy in A: r |= 1 << idx(i + dx, j + dy)
            for dx, dy in B: r |= 1 << (N + idx(i + dx, j + dy))
            HX.append(r)
    for i in range(l):
        for j in range(m):
            r = 0
            for dx, dy in B: r |= 1 << idx(i - dx, j - dy)
            for dx, dy in A: r |= 1 << (N + idx(i - dx, j - dy))
            HZ.append(r)
    return HX, HZ, 2 * N


def to_lists(rows, n):
    return [[(r >> j) & 1 for j in range(n)] for r in rows]


def mitm_reach(u: int) -> int:
    """Largest n such that sum_{i<=ceil((u-1)/2)} C(n,i) <= MITM_MAX_SUPPORTS."""
    a = (u - 1 + 1) // 2
    n = 1
    while sum(math.comb(n, i) for i in range(a + 1)) <= MITM_MAX_SUPPORTS:
        n += 1
    return n - 1


def main() -> int:
    root = repo_root()
    tmp = pathlib.Path("/tmp/_phys0001_audit_tmp.json")
    out = {"problem_id": "PHYS-0001", "handle": "gwr0-0"}

    HX, HZ, n = bb_rows(12, 6, [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)])
    r = run_verifier({"name": "BB [[144,12,12]]", "max_weight_limit": 6,
                      "H_X": to_lists(HX, n), "H_Z": to_lists(HZ, n)}, tmp)
    out["1_record_code_verifier_report"] = {k: r.get(k) for k in (
        "n_physical_qubits", "k_logical_qubits", "rate_k_over_n", "max_generator_weight",
        "distance_status", "distance", "distance_upper_bound", "spec_min_rate",
        "meets_spec_targets", "verified")}

    d = json.loads((root / RECORD_ART).read_text())
    HXa, HZa, nn = d["H_X"], d["H_Z"], len(d["H_X"][0])
    rows = []
    for seed in range(8):
        rng = random.Random(seed)
        perm = list(range(nn))
        rng.shuffle(perm)
        rr = run_verifier({"name": f"[[132,24,7]] perm {seed}", "max_weight_limit": 6,
                           "H_X": [[row[perm[j]] for j in range(nn)] for row in HXa],
                           "H_Z": [[row[perm[j]] for j in range(nn)] for row in HZa]}, tmp)
        rows.append({"perm_seed": seed, "distance_status": rr["distance_status"],
                     "distance": rr["distance"],
                     "distance_upper_bound": rr["distance_upper_bound"],
                     "k_logical_qubits": rr["k_logical_qubits"]})
    out["2_relabelling_study"] = {
        "code": RECORD_ART,
        "rows": rows,
        "exact": sum(1 for x in rows if x["distance_status"] == "exact"),
        "upper_bound_only": sum(1 for x in rows if x["distance_status"] != "exact")}

    out["3_certification_reach"] = [
        {"d_target": u, "max_n_exactly_certifiable": mitm_reach(u)}
        for u in range(4, 15)]

    m2 = json.loads((root / M2_ART).read_text())["thresholds"]
    out["4_m2_protocol_table"] = {
        k: {"p_th_point": v["p_th_point"], "ci95": v["p_th_ci95"],
            "prob_above_0p8pct": v.get("prob_above_0p8pct")} for k, v in m2.items()}

    out["5_frontier_arithmetic"] = {
        "statement_rate_floor": 0.15,
        "beat_clause": "d > 12 at n <= 144, k >= 12",
        "rate_of_k12_at_n144": 12 / 144,
        "min_k_for_rate_floor_at_n144": math.ceil(0.15 * 144),
        "note": ("k=12 at n=144 is rate 1/12, below the statement's 0.15 floor; a statement-compliant "
                 "record attempt at n=144 needs k>=22 and d>=13.")}
    tmp.unlink(missing_ok=True)
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
