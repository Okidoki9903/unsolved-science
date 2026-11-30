#!/usr/bin/env python3
"""PHYS-0001 M2 spec audit: independent Stim threshold measurement.

Replays the vendored M2 sweep (m2_threshold_report.json, 15 points,
p = 0.002-0.010, 6 rounds, Z-memory, BP-OSD order 0) as machine-checked
fixtures, and re-derives the supporting combinatorics from the code
polynomials in pure stdlib Python (no numpy, no scipy, no Stim):

  * the three rate-qualified bivariate-bicycle codes [[18,4,4]],
    [[36,8,4]], [[72,12,6]] rebuilt from their monomials: exact GF(2)
    commutation, row/column weights, ranks, rates, exact distances
    (meet-in-the-middle, same method as the M1 verifier);
  * Wilson 95% CIs recomputed from fails/shots, LER/round recomputed
    from LER, finite-size crossings and the BB72 pseudo-threshold
    recomputed by log-log interpolation;
  * the schedule classification (live mode only): depth-7 exhaustive
    enumeration (936 valid pairs), hook-aware distances of the default
    schedules by exact meet-in-the-middle, depth-8 disjoint-pair count
    (2,674,944) with a random spot check that no sampled pair is valid.

Modes:
  --offline (default): replay the vendored snapshot only. Fast.
  --live --repo-root <dir>: additionally re-run the schedule
    classification from the polynomials, verify the tree entry equals
    the snapshot, and check the merged prior-art audit is present in
    the tree. Does NOT re-run the Stim sweep (hours); the sweep numbers
    are replayed, not re-measured.
  --self-test: git-backed checks of the tree-reading helpers.

What this script checks is the audit's own bookkeeping: that the
reported numbers follow from the recorded data and the polynomials.
It does not re-measure the threshold and it does not decide whether
the M2 bar itself is the right bar; the payload argues that.

Revision 1 (2026-11-30). Pinned catalog commit b85742e.
"""

import argparse
import itertools
import json
import math
import os
import random
import subprocess
import sys
from pathlib import Path

SCRIPT_REVISION = 1
PINNED_COMMIT = "b85742e2961a36d117d7f582c92b353e4e8127ad"
PROBLEM_ID = "PHYS-0001"
M2_BAR = 0.008  # p_th >= 0.8%

ARTIFACT_DIR = Path(__file__).resolve().parent
SNAPSHOT_CATALOG = ARTIFACT_DIR / "catalog-phys-0001-pinned-b85742e.json"
SNAPSHOT_REPORT = ARTIFACT_DIR / "m2_threshold_report.json"
SNAPSHOT_ALL720 = ARTIFACT_DIR / "all720_hook_distances.json"
SNAPSHOT_DEPTH7 = ARTIFACT_DIR / "depth7_classification.json"
SNAPSHOT_DEPTH8 = ARTIFACT_DIR / "depth8_schedules.json"
SNAPSHOT_CODES = ARTIFACT_DIR / "small_codes_verified.json"
SNAPSHOT_PRIOR = ARTIFACT_DIR / "ihatesas-m2-threshold-rate-bound.json"
SNAPSHOT_PRIOR2 = (ARTIFACT_DIR
                   / "rynkatze-spec-audit-weight-rate-threshold.json")

# ---------------------------------------------------------------------------
# GF(2) utilities (bit ints; same methods as the M1 verifier)
# ---------------------------------------------------------------------------

def echelon(vectors):
    basis = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def reduce_vec(v, basis):
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0


def rref(rows, n):
    mat = [x for x in rows if x]
    pivots, r = [], 0
    for c in range(n):
        piv = next((i for i in range(r, len(mat)) if (mat[i] >> c) & 1),
                   None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= mat[r]
        pivots.append(c)
        r += 1
        if r == len(mat):
            break
    return pivots, mat[:len(pivots)]


def rank_from_rows(rows, n):
    pivots, _ = rref(rows, n)
    return len(pivots)


def nullspace(rows, n):
    pivots, rr = rref(rows, n)
    pivset = set(pivots)
    basis = []
    for f in range(n):
        if f in pivset:
            continue
        x = 1 << f
        for c, row in zip(pivots, rr):
            if (row >> f) & 1:
                x |= 1 << c
        basis.append(x)
    return basis


def logical_basis(check_rows, stab_rows, n):
    """Basis of ker(check) modulo rowspan(stab), as bit ints."""
    ker = nullspace(check_rows, n)
    stab = echelon(stab_rows)
    out = []
    for v in ker:
        r = reduce_vec(v, stab)
        if r:
            out.append(r)
            lead = r.bit_length() - 1
            stab[lead] = r
    return out


def no_logical_below(check_rows, stab_rows, n, u):
    """True iff no logical (ker(check) \\ span(stab)) has 0 < weight < u.

    Meet-in-the-middle: split weight w = u-1 into a = (w+1)//2 and
    b = w//2; table all supports of size <= a by syndrome, then match
    supports of size <= b. Same method as the M1 verifier.
    """
    w = u - 1
    a, b = (w + 1) // 2, w // 2
    col = [sum(1 << r for r, row in enumerate(check_rows)
               if (row >> c) & 1) for c in range(n)]
    stab = echelon(stab_rows)
    table = {}
    for kk in range(a + 1):
        for support in itertools.combinations(range(n), kk):
            syn = x = 0
            for c in support:
                syn ^= col[c]
                x |= 1 << c
            table.setdefault(syn, []).append(x)
    for kk in range(b + 1):
        for support in itertools.combinations(range(n), kk):
            syn = y = 0
            for c in support:
                syn ^= col[c]
                y |= 1 << c
            for x in table.get(syn, ()):
                z = x ^ y
                if z and z.bit_count() <= w and reduce_vec(z, stab):
                    return False
    return True


# ---------------------------------------------------------------------------
# Bivariate-bicycle codes from monomials (pure Python)
# ---------------------------------------------------------------------------

def monomial_col(L, M, da, db, r):
    """Column index of the single 1 in row r of the (da, db) monomial."""
    a, b = divmod(r, M)
    return ((a + da) % L) * M + ((b + db) % M)


def monomial_row(L, M, da, db, c):
    """Row index of the single 1 in column c of the (da, db) monomial."""
    ca, cb = divmod(c, M)
    return ((ca - da) % L) * M + ((cb - db) % M)


def build_code(L, M, A_mons, B_mons):
    """Return (n, n2, HX_rows, HZ_rows, nbs) with rows as bit ints.

    H_X = [A | B], H_Z = [B^T | A^T]. nbs maps (sector, check, dir) to
    a data-qubit index; dirs 0..2 are the A (X) / B^T (Z) monomials,
    dirs 3..5 the B (X) / A^T (Z) monomials.
    """
    n2 = L * M
    n = 2 * n2
    HX, HZ = [], []
    for i in range(n2):
        row_x = 0
        for da, db in A_mons:
            row_x |= 1 << monomial_col(L, M, da, db, i)
        for da, db in B_mons:
            row_x |= 1 << (n2 + monomial_col(L, M, da, db, i))
        HX.append(row_x)
        row_z = 0
        for da, db in B_mons:
            row_z |= 1 << monomial_row(L, M, da, db, i)
        for da, db in A_mons:
            row_z |= 1 << (n2 + monomial_row(L, M, da, db, i))
        HZ.append(row_z)
    nbs = {}
    for i in range(n2):
        for d in range(3):
            nbs[("X", i, d)] = monomial_col(L, M, *A_mons[d], i)
            nbs[("X", i, d + 3)] = n2 + monomial_col(L, M, *B_mons[d], i)
            nbs[("Z", i, d)] = monomial_row(L, M, *B_mons[d], i)
            nbs[("Z", i, d + 3)] = n2 + monomial_row(L, M, *A_mons[d], i)
    return n, n2, HX, HZ, nbs


CODES = {
    # name: (L, M, A monomials, B monomials, claimed n, k, d)
    "BB18": (3, 3, [(0, 0), (1, 0), (0, 2)], [(0, 0), (0, 1), (2, 0)],
             18, 4, 4),
    "BB36": (6, 3, [(0, 0), (3, 1), (0, 2)], [(0, 0), (4, 1), (5, 2)],
             36, 8, 4),
    "BB72": (6, 6, [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)],
             72, 12, 6),
}


def code_facts(name):
    L, M, A_mons, B_mons, n_c, k_c, d_c = CODES[name]
    n, n2, HX, HZ, nbs = build_code(L, M, A_mons, B_mons)
    viol = sum(1 for a in HX for b in HZ if (a & b).bit_count() % 2)
    row_w = {r.bit_count() for r in HX} | {r.bit_count() for r in HZ}
    col_w = set()
    for c in range(n):
        col_w.add(sum(1 for r in HX if (r >> c) & 1))
        col_w.add(sum(1 for r in HZ if (r >> c) & 1))
    rx, rz = rank_from_rows(HX, n), rank_from_rows(HZ, n)
    k = n - rx - rz
    return {"n": n, "n2": n2, "HX": HX, "HZ": HZ, "nbs": nbs,
            "comm_violations": viol, "row_weights": row_w,
            "col_weights": col_w, "rank_HX": rx, "rank_HZ": rz,
            "k": k, "rate": k / n, "claimed": (n_c, k_c, d_c)}


# ---------------------------------------------------------------------------
# Sweep arithmetic: Wilson CIs, LER/round, crossings, pseudo-thresholds
# ---------------------------------------------------------------------------

def wilson(k, n, z=1.96):
    """Wilson score interval (no continuity correction), Newcombe method 10."""
    ph = k / n
    den = 1 + z * z / n
    c = (ph + z * z / (2 * n)) / den
    h = z * math.sqrt(ph * (1 - ph) / n + z * z / (4 * n * n)) / den
    return c - h, c + h


def ler_per_round(ler, rounds=6):
    return 1 - (1 - ler) ** (1 / rounds)


def crossing(c1, c2):
    """Finite-size crossing of two LER/round curves (log-log linear
    interpolation). Returns (p, lo, hi) with lo/hi from the Wilson CI
    bands, or None if the central curves do not cross in range."""
    ps = sorted({r["p"] for r in c1} & {r["p"] for r in c2})
    d = {}
    for p in ps:
        y1 = next(r for r in c1 if r["p"] == p)
        y2 = next(r for r in c2 if r["p"] == p)
        d[p] = (math.log(y1["ler_per_round"])
                - math.log(y2["ler_per_round"]),
                math.log(y1["ler_per_round_lo"])
                - math.log(y2["ler_per_round_hi"]),
                math.log(y1["ler_per_round_hi"])
                - math.log(y2["ler_per_round_lo"]))
    xs = [math.log(p) for p in ps]
    for i in range(len(ps) - 1):
        if d[ps[i]][0] * d[ps[i + 1]][0] < 0:
            x0, x1 = xs[i], xs[i + 1]
            y0, y1 = d[ps[i]][0], d[ps[i + 1]][0]
            xc = x0 + (0 - y0) * (x1 - x0) / (y1 - y0)

            def band(idx):
                ya0, ya1 = d[ps[i]][idx], d[ps[i + 1]][idx]
                if ya0 * ya1 < 0:
                    return math.exp(x0 + (0 - ya0) * (x1 - x0)
                                    / (ya1 - ya0))
                return None
            return math.exp(xc), band(1), band(2)
    return None


def pseudo_threshold(curve):
    """p where LER/round = p (log-log linear interpolation), or None."""
    for i in range(len(curve) - 1):
        a, b = curve[i], curve[i + 1]
        da = math.log(a["ler_per_round"]) - math.log(a["p"])
        db = math.log(b["ler_per_round"]) - math.log(b["p"])
        if da * db < 0:
            x0, x1 = math.log(a["p"]), math.log(b["p"])
            return math.exp(x0 + (0 - da) * (x1 - x0) / (db - da))
    return None


# ---------------------------------------------------------------------------
# Hook-aware distance (exact meet-in-the-middle, pure Python)
# ---------------------------------------------------------------------------

def hook_patterns(pi, nbs, n2, sector):
    """Distinct non-trivial single-fault patterns for direction order pi.

    72 singles plus, per ancilla, the suffixes of lengths 5,4,3,2 of
    its coupling order: 144 hooks, 216 patterns total.
    """
    n = 2 * n2
    pats = set()
    for q in range(n):
        pats.add(1 << q)
    n_singles = len(pats)
    for a in range(n2):
        ordered = [nbs[(sector, a, d)] for d in pi]
        for j in (1, 2, 3, 4):
            suf = 0
            for q in ordered[j:]:
                suf |= 1 << q
            pats.add(suf)
    return sorted(pats), n_singles, len(pats) - n_singles


def pattern_syn_ov(pi, nbs, n2, sector, check_rows, log_basis, n):
    """(syn, ov) int pairs for the 216 patterns of pi.

    syn = syndrome under the opposite check matrix (36-bit int);
    ov = overlap-parity vector with the 12 logical operators of the
    opposite type (12-bit int). A combination XORs to a nontrivial
    logical iff XOR-syn == 0 and XOR-ov != 0.
    """
    check_cols = [0] * n
    for r, crow in enumerate(check_rows):
        for q in range(n):
            if (crow >> q) & 1:
                check_cols[q] |= 1 << r
    log_cols = [0] * n
    for li, lvec in enumerate(log_basis):
        for q in range(n):
            if (lvec >> q) & 1:
                log_cols[q] |= 1 << li
    pats, _, _ = hook_patterns(pi, nbs, n2, sector)
    out = []
    for p in pats:
        syn = ov = 0
        q = 0
        pp = p
        while pp:
            if pp & 1:
                syn ^= check_cols[q]
                ov ^= log_cols[q]
            pp >>= 1
            q += 1
        out.append((syn, ov))
    return out, pats


def _check_k2(pats):
    by_syn = {}
    for idx, (s, o) in enumerate(pats):
        by_syn.setdefault(s, []).append((idx, o))
    for s, lst in by_syn.items():
        if len({o for _, o in lst}) > 1:
            a = lst[0][0]
            b = next(i for i, o in lst if o != lst[0][1])
            return [a, b]
    return None


def _check_k3(pats):
    singles_by_syn = {}
    for idx, (s, o) in enumerate(pats):
        singles_by_syn.setdefault(s, set()).add(o)
    n = len(pats)
    for i in range(n):
        si, oi = pats[i]
        for j in range(i + 1, n):
            sj, oj = pats[j]
            need = si ^ sj
            want_ov = oi ^ oj
            ovs = singles_by_syn.get(need)
            if ovs:
                for o in ovs:
                    if o != want_ov:
                        k = next(idx for idx, (s, oo) in enumerate(pats)
                                 if s == need and oo == o)
                        return [i, j, k]
    return None


def _pairs(pats):
    out = []
    n = len(pats)
    for i in range(n):
        si, oi = pats[i]
        for j in range(i + 1, n):
            sj, oj = pats[j]
            out.append((si ^ sj, oi ^ oj, i, j))
    return out


def _check_k4(pairs):
    by_syn = {}
    for s, o, i, j in pairs:
        by_syn.setdefault(s, []).append((o, i, j))
    for s, lst in by_syn.items():
        if len({o for o, _, _ in lst}) > 1:
            (o1, i1, j1) = lst[0]
            (o2, i2, j2) = next(x for x in lst if x[0] != o1)
            return [i1, j1, i2, j2]
    return None


def _check_k5(pats, pairs):
    """Triple (pair + single) + pair with equal syn, unequal ov."""
    ov_sets = {}
    for s, o, _, _ in pairs:
        ov_sets.setdefault(s, set()).add(o)
    for ii, (ps, po, i1, j1) in enumerate(pairs):
        for idx, (ss, os_) in enumerate(pats):
            need = ps ^ ss
            want = po ^ os_
            ovs = ov_sets.get(need)
            if ovs and any(o != want for o in ovs):
                o2 = next(o for o in ovs if o != want)
                j2 = next(k for k, (s, o, _, _) in enumerate(pairs)
                          if s == need and o == o2)
                _, _, i2, j2b = pairs[j2]
                return [i1, j1, idx, i2, j2b]
    return None


def hook_aware_distance_mitm(pi, sector, nbs, n2, check_rows, log_basis,
                             n):
    """Exact hook-aware distance (k = 1..5, else 6) + witness indices."""
    pats, _ = pattern_syn_ov(pi, nbs, n2, sector, check_rows, log_basis,
                              n)
    for idx, (s, o) in enumerate(pats):
        if s == 0 and o != 0:
            return 1, [idx]
    w = _check_k2(pats)
    if w is not None:
        return 2, w
    w = _check_k3(pats)
    if w is not None:
        return 3, w
    pairs = _pairs(pats)
    w = _check_k4(pairs)
    if w is not None:
        return 4, w
    w = _check_k5(pats, pairs)
    if w is not None:
        return 5, w
    return 6, None


# ---------------------------------------------------------------------------
# Schedule classification (depth 7 exhaustive, depth 8 disjoint count)
# ---------------------------------------------------------------------------

def half(d):
    return "L" if d in (0, 1, 2) else "R"


def disjoint_masks(sX, sZ):
    for a, b in zip(sX, sZ):
        if a == "idle" or b == "idle":
            continue
        if half(a) == half(b):
            return False
    return True


def cnot_lists(nbs, n2):
    """Per-direction CNOT lists: XCN[d] = [(Xanc, data)], ZCN[d]."""
    XCN, ZCN = [], []
    for d in range(6):
        XCN.append([(2 * n2 + i, nbs[("X", i, d)]) for i in range(n2)])
        ZCN.append([(nbs[("Z", i, d)], 3 * n2 + i) for i in range(n2)])
    return XCN, ZCN


def build_uv(sX, sZ, XCN, ZCN, n2):
    """Interleaved (U) vs sequential (V) CNOT-network row maps, bit ints.

    Qubit ids: data 0..2*n2-1, X-anc 2*n2..3*n2-1, Z-anc 3*n2..4*n2-1.
    U applies, per round, the Z CNOTs then the X CNOTs; V applies all
    X CNOTs (round order) then all Z CNOTs.
    """
    nq = 4 * n2
    U = [1 << q for q in range(nq)]
    for t in range(len(sX)):
        if sZ[t] != "idle":
            for c, tg in ZCN[sZ[t]]:
                U[tg] ^= U[c]
        if sX[t] != "idle":
            for c, tg in XCN[sX[t]]:
                U[tg] ^= U[c]
    V = [1 << q for q in range(nq)]
    for t in range(len(sX)):
        if sX[t] != "idle":
            for c, tg in XCN[sX[t]]:
                V[tg] ^= V[c]
    for t in range(len(sZ)):
        if sZ[t] != "idle":
            for c, tg in ZCN[sZ[t]]:
                V[tg] ^= V[c]
    return U, V


def schedule_masks(sched):
    """(mask_L, mask_R) over rounds for a schedule (idle sets neither)."""
    ml = mr = 0
    for t, d in enumerate(sched):
        if d == "idle":
            continue
        if d in (0, 1, 2):
            ml |= 1 << t
        else:
            mr |= 1 << t
    return ml, mr


def classify_depth7(XCN, ZCN, n2):
    """Exhaustive depth-7 classification. Returns the valid (sX, sZ)
    pairs, the disjoint count, and the split histograms."""
    valid = []
    n_disjoint = 0
    for perm_x in itertools.permutations(range(6)):
        sX = ["idle"] + list(perm_x)
        ml_x, mr_x = schedule_masks(sX)
        for perm_z in itertools.permutations(range(6)):
            sZ = list(perm_z) + ["idle"]
            ml_z, mr_z = schedule_masks(sZ)
            if (ml_x & ml_z) or (mr_x & mr_z):
                continue
            n_disjoint += 1
            U, V = build_uv(sX, sZ, XCN, ZCN, n2)
            if U == V:
                valid.append((tuple(sX), tuple(sZ)))
    return valid, n_disjoint


def depth8_disjoint_count(pi6):
    """Count disjoint depth-8 (sX, sZ) pairs over the d=6 pi sets.

    pi6: list of 144 d=6 direction orders. Idle placements C(8,2) = 28
    per sector, so 144*28 = 4032 schedules per sector; count pairs
    whose half-masks do not overlap. Pure mask arithmetic, no U==V.
    """
    idle_pairs = list(itertools.combinations(range(8), 2))
    scheds = []
    for pi in pi6:
        for ip in idle_pairs:
            sched = []
            it = iter(pi)
            idle = set(ip)
            for t in range(8):
                sched.append("idle" if t in idle else next(it))
            scheds.append(schedule_masks(sched))
    n_disj = 0
    for ml_x, mr_x in scheds:
        for ml_z, mr_z in scheds:
            if (ml_x & ml_z) or (mr_x & mr_z):
                continue
            n_disj += 1
    return n_disj


# ---------------------------------------------------------------------------
# Snapshots and repo-tree helpers
# ---------------------------------------------------------------------------

def load_json(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def load_snapshot():
    return {
        "catalog": load_json(SNAPSHOT_CATALOG),
        "report": load_json(SNAPSHOT_REPORT),
        "all720": load_json(SNAPSHOT_ALL720),
        "depth7": load_json(SNAPSHOT_DEPTH7),
        "depth8": load_json(SNAPSHOT_DEPTH8),
        "codes": load_json(SNAPSHOT_CODES),
        "prior": load_json(SNAPSHOT_PRIOR),
        "prior2": load_json(SNAPSHOT_PRIOR2),
    }


def _git_show(repo_root, commit, path):
    r = subprocess.run(["git", "-C", str(repo_root), "show",
                        f"{commit}:{path}"],
                       capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        return None
    return r.stdout


def _git_ls_tree(repo_root, commit, path):
    r = subprocess.run(["git", "-C", str(repo_root), "ls-tree", commit,
                        "--", path],
                       capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        return None
    return r.stdout.strip()


def verifier_present_in_tree(repo_root, commit=PINNED_COMMIT):
    """True if verifiers/phys-0001-qldpc exists at commit, False if the
    tree is readable but it is absent, None if the tree is unreadable."""
    out = _git_ls_tree(repo_root, commit, "verifiers/phys-0001-qldpc")
    if out is None:
        return None
    return bool(out)


def catalog_entry_in_tree(repo_root, commit=PINNED_COMMIT):
    """PHYS-0001 catalog entry as stored in the tree, or None."""
    raw = _git_show(repo_root, commit,
                    "web/data/shards/physical-sciences.json")
    if raw is None:
        return None
    try:
        data = json.loads(raw)
    except json.JSONDecodeError:
        return None
    entries = data if isinstance(data, list) else data.get(
        "problems", data.get("entries", []))
    for e in entries:
        if isinstance(e, dict) and e.get("id") == PROBLEM_ID:
            return e
    return None


def submission_in_tree(repo_root, commit=PINNED_COMMIT):
    """This audit's submission file in the tree, or None."""
    raw = _git_show(
        repo_root, commit,
        "submissions/solutions/PHYS-0001/"
        "cmcalebm-blip-spec-audit-20261130.json")
    if raw is None:
        return None
    try:
        return json.loads(raw)
    except json.JSONDecodeError:
        return None


# ---------------------------------------------------------------------------
# Fixtures
# ---------------------------------------------------------------------------

def run_fixture_tests():
    results = []

    def check(name, condition):
        results.append({"name": name, "pass": bool(condition)})
        return bool(condition)

    def check_raises(name, fn, exc_type, match=None):
        try:
            fn()
        except exc_type as exc:
            ok = True if match is None else (match in str(exc))
            results.append({"name": name, "pass": ok})
            return ok
        except Exception:
            results.append({"name": name, "pass": False})
            return False
        results.append({"name": name, "pass": False})
        return False

    snap = load_snapshot()
    cat = snap["catalog"]
    rep = snap["report"]
    all720 = snap["all720"]
    d7 = snap["depth7"]
    d8 = snap["depth8"]
    codes_rec = snap["codes"]
    prior = snap["prior"]
    prior2 = snap["prior2"]

    # --- T1: pinned catalog entry ---
    check("catalog_id_phys0001", cat.get("id") == PROBLEM_ID)
    check("catalog_title", cat.get("title") ==
          "Optimal fault-tolerance thresholds for low-connectivity "
          "quantum LDPC codes")
    stmt = cat.get("statement", "")
    check("catalog_statement_weight", "check weight <= 6" in stmt)
    check("catalog_statement_rate", "k/n >= 0.15" in stmt)
    check("catalog_statement_distance", "O(sqrt(n))" in stmt)
    check("catalog_spec_audit_verified", cat.get("spec_audit") ==
          "verified_spec")
    check("catalog_verifier_path", cat.get("verification", {}).get(
        "verifier_repo") == "verifiers/phys-0001-qldpc")
    check("catalog_tier", cat.get("verification", {}).get("tier") ==
          "tier1_formal")

    # --- T2: code parameters rebuilt from the polynomials ---
    facts = {}
    for name in ("BB18", "BB36", "BB72"):
        facts[name] = code_facts(name)
    for name, f in facts.items():
        n_c, k_c, d_c = f["claimed"]
        check(f"{name}_n", f["n"] == n_c)
        check(f"{name}_commutation_zero", f["comm_violations"] == 0)
        check(f"{name}_row_weights_6", f["row_weights"] == {6})
        check(f"{name}_col_weights_3", f["col_weights"] == {3})
        check(f"{name}_rank_hx", f["rank_HX"] == (f["n2"] - k_c // 2))
        check(f"{name}_rank_hz", f["rank_HZ"] == (f["n2"] - k_c // 2))
        check(f"{name}_k", f["k"] == k_c)
        check(f"{name}_rate_ge_015", f["rate"] >= 0.15)
        check(f"{name}_no_logical_below_d_X",
              no_logical_below(f["HZ"], f["HX"], f["n"], d_c))
        check(f"{name}_no_logical_below_d_Z",
              no_logical_below(f["HX"], f["HZ"], f["n"], d_c))
        # recorded weight-d witnesses are genuine logicals
        rec = codes_rec[name]
        for sector, key in (("X", "example_X"), ("Z", "example_Z")):
            w = rec[key]
            v = 0
            for q in w:
                v |= 1 << q
            check_rows = f["HZ"] if sector == "X" else f["HX"]
            stab_rows = f["HX"] if sector == "X" else f["HZ"]
            genuine = (len(w) == d_c
                       and all((v & r).bit_count() % 2 == 0
                               for r in check_rows)
                       and reduce_vec(v, echelon(stab_rows)) != 0)
            check(f"{name}_witness_{sector}_genuine_weight_{d_c}", genuine)
        check(f"{name}_recorded_params_match",
              rec["n"] == f["n"] and rec["k"] == f["k"]
              and abs(rec["rate"] - f["rate"]) < 1e-12
              and rec["comm_violations"] == 0
              and rec["d_X"] == d_c and rec["d_Z"] == d_c)

    # --- T3: sweep points ---
    check("report_15_points", len(rep["points"]) == 15)
    check("report_rounds_6", rep["rounds"] == 6)
    check("report_osd_order_0", rep["osd_order"] == 0)
    check("report_memory_Z", rep["memory"] == "Z")
    for pt in rep["points"]:
        tag = f"{pt['code']}_p{pt['p']}"
        check(f"{tag}_ler_eq_fails_over_shots",
              abs(pt["ler"] - pt["fails"] / pt["shots"]) < 1e-12)
        lo, hi = wilson(pt["fails"], pt["shots"])
        check(f"{tag}_wilson_ci",
              abs(lo - pt["ler_lo"]) < 1e-9
              and abs(hi - pt["ler_hi"]) < 1e-9)
        check(f"{tag}_ler_per_round",
              abs(ler_per_round(pt["ler"]) - pt["ler_per_round"])
              < 1e-12)
        check(f"{tag}_ler_per_round_ci",
              abs(ler_per_round(pt["ler_lo"])
                  - pt["ler_per_round_lo"]) < 1e-12
              and abs(ler_per_round(pt["ler_hi"])
                      - pt["ler_per_round_hi"]) < 1e-12)

    # --- T4: crossings and pseudo-thresholds ---
    curves = {}
    for pt in rep["points"]:
        curves.setdefault(pt["code"], []).append(pt)
    for c in curves:
        curves[c].sort(key=lambda r: r["p"])
    for a, b in (("BB18", "BB36"), ("BB18", "BB72"), ("BB36", "BB72")):
        got = crossing(curves[a], curves[b])
        want = rep["analysis"]["crossings"][f"{a}_x_{b}"]
        check(f"crossing_{a}_x_{b}_p",
              got is not None
              and abs(got[0] - want["p"]) / want["p"] < 1e-9)
        check(f"crossing_{a}_x_{b}_ci_lo",
              (got[1] is None and want["lo"] is None)
              or (got[1] is not None and want["lo"] is not None
                  and abs(got[1] - want["lo"]) / want["lo"] < 1e-9))
        check(f"crossing_{a}_x_{b}_ci_hi",
              (got[2] is None and want["hi"] is None)
              or (got[2] is not None and want["hi"] is not None
                  and abs(got[2] - want["hi"]) / want["hi"] < 1e-9))
    for code in ("BB18", "BB36", "BB72"):
        got = pseudo_threshold(curves[code])
        want = rep["analysis"]["pseudo_thresholds"][code]
        check(f"pseudo_threshold_{code}",
              (got is None and want is None)
              or (got is not None and want is not None
                  and abs(got - want) / want < 1e-9))

    # --- T5: 12-round spot check ---
    spot = rep["spot_checks"]["BB72_p0.002_12rounds_order0"]
    check("spot_12round_ler_per_round",
          abs(ler_per_round(spot["ler"], 12)
              - spot["ler_per_round"]) < 1e-12)
    lo, hi = wilson(spot["fails"], spot["shots"])
    # the report prints the CI truncated to 5 decimals
    import math as _math
    check("spot_12round_wilson_ci_trunc5",
          _math.floor(ler_per_round(lo, 12) * 1e5) / 1e5 == 0.00091
          and _math.floor(ler_per_round(hi, 12) * 1e5) / 1e5 == 0.00184)
    check("spot_6round_within_12round_ci",
          ler_per_round(lo, 12)
          <= ler_per_round(0.0106) <= ler_per_round(hi, 12))
    check("spot_12round_below_6round",
          spot["ler_per_round"] < ler_per_round(0.0106))

    # --- T6: schedule counts (recorded) ---
    check("depth7_n_pairs", d7["n_pairs"] == 518400)
    check("depth7_n_disjoint", d7["n_disjoint"] == 25920)
    check("depth7_n_valid_936", d7["n_valid"] == 936)
    check("depth7_distinct_pi_144",
          d7["distinct_pi_x"] == 144 and d7["distinct_pi_z"] == 144)
    check("depth7_x_splits_18x52",
          len(d7["x_splits"]) == 18
          and all(v == 52 for v in d7["x_splits"].values()))
    check("depth7_z_splits_18x52",
          len(d7["z_splits"]) == 18
          and all(v == 52 for v in d7["z_splits"].values()))
    check("depth7_missing_split_012_345",
          "0,1,2" not in d7["x_splits"]
          and "3,4,5" not in d7["x_splits"]
          and "0,1,2" not in d7["z_splits"]
          and "3,4,5" not in d7["z_splits"])
    check("depth7_max_hook_5",
          d7["max_dx"] == 5 and d7["max_dz"] == 5)
    check("depth7_hook_distributions",
          d7["dx_distribution"] == {"3": 60, "4": 12, "5": 72}
          and d7["dz_distribution"] == {"3": 60, "4": 12, "5": 72})
    check("depth8_n_disjoint", d8["n_disjoint"] == 2674944)
    check("depth8_n_valid_0", d8["n_valid"] == 0)
    check("all720_distributions",
          _dist(all720["X"]) == {3: 240, 4: 48, 5: 288, 6: 144}
          and _dist(all720["Z"]) == {3: 240, 4: 48, 5: 288, 6: 144})
    check("all720_d6_count_144",
          sum(1 for v in all720["X"].values() if v["d"] == 6) == 144
          and sum(1 for v in all720["Z"].values() if v["d"] == 6)
          == 144)
    check("all720_left_first_all_d6",
          all(all720["X"][k]["d"] == 6
              for k in all720["X"]
              if set(map(int, k.split(",")[:3])) == {0, 1, 2}))
    # default-schedule hook witnesses are genuine weight-5 logicals
    f72 = facts["BB72"]
    lx = logical_basis(f72["HZ"], f72["HX"], f72["n"])
    lz = logical_basis(f72["HX"], f72["HZ"], f72["n"])
    for sector, pi, check_rows, log_basis, stab_rows in (
            ("X", [1, 4, 3, 5, 0, 2], f72["HZ"], lz, f72["HX"]),
            ("Z", [3, 5, 0, 1, 2, 4], f72["HX"], lx, f72["HZ"])):
        key = ",".join(map(str, pi))
        entry = all720[sector][key]
        check(f"all720_default_pi_{sector}_d5", entry["d"] == 5)
        pats, _, _ = hook_patterns(pi, f72["nbs"], f72["n2"], sector)
        w = entry["witness"]
        v = 0
        for idx in w:
            v ^= pats[idx]
        # The witness is 5 PATTERNS whose XOR is a nontrivial logical;
        # the resulting vector's weight need not be 5 (patterns overlap).
        genuine = (len(w) == 5 and v != 0
                   and all((v & r).bit_count() % 2 == 0
                           for r in check_rows)
                   and reduce_vec(v, echelon(stab_rows)) != 0)
        check(f"all720_default_pi_{sector}_witness_genuine_5patterns",
              genuine)

    # --- T7: prior art (merged audit PHYS-0001/ihatesas-...) ---
    check("prior_is_spec_audit",
          prior.get("contribution_type") == "spec_audit"
          and prior.get("problem_id") == PROBLEM_ID)
    loop = prior.get("spec_issue", {}).get("loophole", "")
    check("prior_breakeven_0382", "0.382%" in loop)
    check("prior_breakeven_0433", "0.433%" in loop)
    check("prior_dem_15840", "15840" in loop)
    check("prior_dem_differs_from_ours",
          rep["points"][-1]["num_errors"] == 16164
          and 16164 != 15840)
    check("prior_pseudo_differs_numerically",
          abs(rep["analysis"]["pseudo_thresholds"]["BB72"] - 0.00382)
          > 1e-4)

    # --- T7b: second merged prior audit (different loophole) ---
    check("prior2_is_spec_audit",
          prior2.get("contribution_type") == "spec_audit"
          and prior2.get("problem_id") == PROBLEM_ID)
    loop2 = prior2.get("spec_issue", {}).get("loophole", "")
    check("prior2_max_weight_limit", "max_weight_limit" in loop2)
    check("prior2_weight8_4096",
          "weight-8" in loop2 and "4096" in loop2)
    check("prior2_fix_hardcodes_6",
          "Hard-code the check-weight limit at 6"
          in prior2.get("spec_issue", {}).get("proposed_fix", ""))

    # --- T8: verdict ---
    check("verdict_bar_not_met", rep["verdict"]["bar_met"] is False)
    check("verdict_all_crossings_below_bar",
          all(rep["analysis"]["crossings"][k]["p"] < M2_BAR
              for k in rep["analysis"]["crossings"]))
    check("verdict_pseudo_below_bar",
          rep["analysis"]["pseudo_thresholds"]["BB72"] < M2_BAR)
    check("verdict_range_string",
          rep["verdict"]["measured_threshold_range"] ==
          "crossings 0.51-0.56%; BB18xBB72 CI [0.48%, 0.59%]")

    return results


def _dist(table):
    out = {}
    for v in table.values():
        out[v["d"]] = out.get(v["d"], 0) + 1
    return out


# ---------------------------------------------------------------------------
# Live mode: re-derive the schedule classification from the polynomials
# ---------------------------------------------------------------------------

def run_live_checks(repo_root, fixtures, tree_commit=PINNED_COMMIT):
    """Append live fixtures; return a dict of live results."""
    snap = load_snapshot()
    f72 = code_facts("BB72")
    XCN, ZCN = cnot_lists(f72["nbs"], f72["n2"])
    live = {}

    def check(name, condition):
        fixtures.append({"name": f"live:{name}", "pass": bool(condition)})
        return bool(condition)

    # L1: depth-7 classification re-run
    valid, n_disjoint = classify_depth7(XCN, ZCN, f72["n2"])
    d7 = snap["depth7"]
    check("depth7_rerun_n_valid_936", len(valid) == 936)
    check("depth7_rerun_n_disjoint", n_disjoint == 25920)
    recorded_norm = {
        (tuple("idle" if x == "idle" else int(x) for x in a),
         tuple("idle" if x == "idle" else int(x) for x in b))
        for a, b in d7["valid_schedules"]}
    check("depth7_rerun_valid_set_matches_recorded",
          set(valid) == recorded_norm)
    xs = {}
    zs = {}
    for sX, sZ in valid:
        xs.setdefault(frozenset(sX[4:7]), 0)
        xs[frozenset(sX[4:7])] += 1
        zs.setdefault(frozenset(sZ[3:6]), 0)
        zs[frozenset(sZ[3:6])] += 1
    check("depth7_rerun_splits",
          len(xs) == 18 and all(v == 52 for v in xs.values())
          and len(zs) == 18 and all(v == 52 for v in zs.values()))
    check("depth7_rerun_missing_split",
          frozenset({0, 1, 2}) not in xs
          and frozenset({3, 4, 5}) not in xs)
    pi_x = {tuple(sX[1:7]) for sX, _ in valid}
    pi_z = {tuple(sZ[0:6]) for _, sZ in valid}
    check("depth7_rerun_distinct_pi_144",
          len(pi_x) == 144 and len(pi_z) == 144)
    all720 = snap["all720"]
    dx = {pi: all720["X"][",".join(map(str, pi))]["d"] for pi in pi_x}
    dz = {pi: all720["Z"][",".join(map(str, pi))]["d"] for pi in pi_z}
    check("depth7_rerun_max_hook_5",
          max(dx.values()) == 5 and max(dz.values()) == 5)
    check("depth7_rerun_no_d6_pair",
          not any(dx[pi] == 6 and dz[pz] == 6
                  for pi, pz in zip(
                      (tuple(sX[1:7]) for sX, _ in valid),
                      (tuple(sZ[0:6]) for _, sZ in valid))))
    live["depth7_valid"] = len(valid)

    # L2: hook-aware distance of the default schedules by MITM
    lx = logical_basis(f72["HZ"], f72["HX"], f72["n"])
    lz = logical_basis(f72["HX"], f72["HZ"], f72["n"])
    for sector, pi, check_rows, log_basis, stab_rows in (
            ("X", [1, 4, 3, 5, 0, 2], f72["HZ"], lz, f72["HX"]),
            ("Z", [3, 5, 0, 1, 2, 4], f72["HX"], lx, f72["HZ"])):
        d, w = hook_aware_distance_mitm(pi, sector, f72["nbs"],
                                        f72["n2"], check_rows,
                                        log_basis, f72["n"])
        check(f"mitm_default_pi_{sector}_d5", d == 5)
        key = ",".join(map(str, pi))
        # witness identity is not canonical (search order); compare as sets
        check(f"mitm_default_pi_{sector}_witness_matches_table",
              sorted(w) == sorted(all720[sector][key]["witness"]))
        pats, _, _ = hook_patterns(pi, f72["nbs"], f72["n2"], sector)
        v = 0
        for idx in w:
            v ^= pats[idx]
        check(f"mitm_default_pi_{sector}_witness_genuine_5patterns",
              len(w) == 5 and v != 0
              and all((v & r).bit_count() % 2 == 0 for r in check_rows)
              and reduce_vec(v, echelon(stab_rows)) != 0)
    live["mitm_default"] = True

    # L3: depth-8 disjoint count + spot check
    pi6_x = [tuple(map(int, k.split(","))) for k, v in
             all720["X"].items() if v["d"] == 6]
    pi6_z = [tuple(map(int, k.split(","))) for k, v in
             all720["Z"].items() if v["d"] == 6]
    check("depth8_pi6_counts", len(pi6_x) == 144 and len(pi6_z) == 144)
    n_disj8 = depth8_disjoint_count(pi6_x)
    check("depth8_disjoint_count", n_disj8 == 2674944)
    live["depth8_disjoint"] = n_disj8
    # spot check: 200 random disjoint depth-8 pairs must all be invalid
    rng = random.Random(20261130)
    idle_pairs = list(itertools.combinations(range(8), 2))

    def sched_from(pi, ip):
        sched, it, idle = [], iter(pi), set(ip)
        for t in range(8):
            sched.append("idle" if t in idle else next(it))
        return sched

    sampled = 0
    bad = 0
    while sampled < 200:
        pi_x = rng.choice(pi6_x)
        pi_z = rng.choice(pi6_z)
        sX = sched_from(pi_x, rng.choice(idle_pairs))
        sZ = sched_from(pi_z, rng.choice(idle_pairs))
        if not disjoint_masks(sX, sZ):
            continue
        sampled += 1
        U, V = build_uv(sX, sZ, XCN, ZCN, f72["n2"])
        if U == V:
            bad += 1
    check("depth8_spotcheck_200_disjoint_all_invalid", bad == 0)
    live["depth8_spotcheck"] = sampled

    # L4: tree checks (at tree_commit; defaults to the pinned commit)
    verif = verifier_present_in_tree(repo_root, commit=tree_commit)
    check("tree_verifier_present", verif is True)
    live["verifier_present_in_tree"] = verif
    entry = catalog_entry_in_tree(repo_root, commit=tree_commit)
    check("tree_entry_equals_snapshot", entry == snap["catalog"])
    live["tree_entry_equals_snapshot"] = entry == snap["catalog"]
    raw = _git_show(repo_root, tree_commit,
                    "submissions/solutions/PHYS-0001/"
                    "ihatesas-m2-threshold-rate-bound.json")
    check("tree_prior_audit_present", raw is not None)
    if raw is not None:
        tree_prior = json.loads(raw)
        check("tree_prior_breakeven_matches",
              tree_prior["spec_issue"]["loophole"]
              == snap["prior"]["spec_issue"]["loophole"])
    sub = submission_in_tree(repo_root, commit=tree_commit)
    if sub is not None:
        check("tree_solution_proposed_fix_identical",
              sub["spec_issue"]["proposed_fix"]
              == sub["payload"]["loophole_free_spec"]["proposed_fix"])
        check("tree_solution_loophole_identical",
              sub["spec_issue"]["loophole"]
              == sub["payload"]["loophole"])
        check("tree_solution_acknowledges_ihatesas",
              "PHYS-0001/ihatesas-m2-threshold-rate-bound"
              in sub.get("acknowledges", []))
        check("tree_solution_acknowledges_rynkatze",
              "PHYS-0001/rynkatze-spec-audit-weight-rate-threshold"
              in sub.get("acknowledges", []))
    live["submission_in_tree"] = sub is not None
    return live


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

def self_test():
    """Git-backed self-test: build a temp repo, commit a verifier dir,
    and confirm verifier_present_in_tree flips False -> True; also
    confirm a bogus commit and a non-repo dir return None, and that a
    catalog entry round-trips through the tree reader."""
    import shutil
    import tempfile
    tmp = tempfile.mkdtemp(prefix="phys-0001-m2-selftest-")
    try:
        subprocess.run(["git", "init", "-q", tmp], check=True,
                       timeout=30)
        subprocess.run(["git", "-C", tmp, "config", "user.name",
                        "selftest"], check=True, timeout=30)
        subprocess.run(["git", "-C", tmp, "config", "user.email",
                        "t@t"], check=True, timeout=30)
        open(os.path.join(tmp, "README.md"), "w").write("x\n")
        subprocess.run(["git", "-C", tmp, "add", "."], check=True,
                       timeout=30)
        subprocess.run(["git", "-C", tmp, "commit", "-qm", "base"],
                       check=True, timeout=30)
        base = subprocess.run(
            ["git", "-C", tmp, "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True,
            timeout=30).stdout.strip()
        absent = verifier_present_in_tree(tmp, commit=base)
        os.makedirs(os.path.join(tmp, "verifiers", "phys-0001-qldpc"),
                    exist_ok=True)
        open(os.path.join(tmp, "verifiers", "phys-0001-qldpc",
                          "verify.py"), "w").write("# stub\n")
        shard = os.path.join(tmp, "web", "data", "shards")
        os.makedirs(shard, exist_ok=True)
        entry = {"id": PROBLEM_ID, "title": "t"}
        with open(os.path.join(shard, "physical-sciences.json"),
                  "w") as f:
            json.dump([entry], f)
        subprocess.run(["git", "-C", tmp, "add", "."], check=True,
                       timeout=30)
        subprocess.run(["git", "-C", tmp, "commit", "-qm",
                        "add verifier"], check=True, timeout=30)
        head = subprocess.run(
            ["git", "-C", tmp, "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True,
            timeout=30).stdout.strip()
        present = verifier_present_in_tree(tmp, commit=head)
        bogus = verifier_present_in_tree(tmp, commit="0" * 40)
        no_git = verifier_present_in_tree("/tmp", commit=base)
        got = catalog_entry_in_tree(tmp, commit=head)
        return {"absent_before": absent is False,
                "present_after": present is True,
                "bogus_commit_none": bogus is None,
                "no_git_dir_none": no_git is None,
                "catalog_entry_roundtrip": got == entry}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv=None):
    parser = argparse.ArgumentParser(description="PHYS-0001 M2 spec audit")
    parser.add_argument("--offline", action="store_true", default=True)
    parser.add_argument("--live", action="store_true")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument("--commit", default=PINNED_COMMIT,
                        help="tree commit for the live tree checks")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)

    if args.self_test:
        res = self_test()
        ok = all(res.values())
        print(json.dumps({"mode": "self-test", "results": res,
                          "pass": ok}, indent=2))
        return 0 if ok else 1

    fixtures = run_fixture_tests()
    live = {}
    if args.live:
        try:
            live = run_live_checks(args.repo_root, fixtures,
                                   tree_commit=args.commit)
        except Exception as exc:  # noqa: BLE001 - live is best-effort
            print(json.dumps({
                "script_revision": SCRIPT_REVISION,
                "pinned_commit": PINNED_COMMIT,
                "mode": "live",
                "fixtures_total": len(fixtures),
                "fixtures_passed": sum(1 for f in fixtures if f["pass"]),
                "fixtures": fixtures,
                "live": "UNAVAILABLE",
                "error": str(exc)}, indent=2))
            return 2

    failed = [f for f in fixtures if not f["pass"]]
    report = {
        "script_revision": SCRIPT_REVISION,
        "pinned_commit": PINNED_COMMIT,
        "mode": "live" if args.live else "offline",
        "fixtures_total": len(fixtures),
        "fixtures_passed": len(fixtures) - len(failed),
        "fixtures": fixtures,
    }
    if live:
        report["live"] = live
    print(json.dumps(report, indent=2))
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
