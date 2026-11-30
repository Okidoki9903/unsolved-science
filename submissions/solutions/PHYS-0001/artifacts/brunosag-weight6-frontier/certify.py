#!/usr/bin/env python3
"""Independent exact-distance certificate for a sparse CSS code (pure standard-library Python).

Usage: certify.py payload.json [--mitm]

Input: a verify.py payload (dense H_X, H_Z, claimed_distance = d). The script uses no symmetry and
shares no code with the C search engine. It proves d exactly, per sector:

  upper bound  a weight-d vector in ker(check) outside rowspace(stab) is exhibited;
  lower bound  exhaustive enumeration shows no such vector of weight < d.

Lower-bound method (default): connected-support enumeration. A minimum-weight nontrivial logical x
is a circuit of ker(check) (if a proper nonempty subset y of its support were in the kernel, y or
x+y would be a lighter nontrivial logical). Take the lowest-index qubit q0 of x. Grow S from {q0}
inside supp(x): while S has a violated check c, x holds another qubit of c (x has even overlap with
c, S odd), so branching over the qubits of c - with earlier siblings forbidden in later branches,
and qubits below q0 forbidden - reaches every such x exactly once. A branch is cut when the number
of violated checks exceeds (max qubit degree) * (remaining weight), since each new qubit repairs at
most that many. Every kernel vector reached is tested against the stabilizer row space.

--mitm additionally runs the meet-in-the-middle routine of the repository verifier
(verifiers/phys-0001-qldpc/verify.py, no_logical_below) with its CI support cap lifted.
"""
import json, sys, time, os


def echelon(rows):
    basis = {}
    for v in rows:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def in_span(v, basis):
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return False
        v ^= basis[lead]
    return True


def lightest_logical(check, stab, n, wmax):
    """(weight, support) of a minimum-weight x with check.x = 0, x not in span(stab), weight <= wmax;
    (None, None) if there is none. Also returns the number of search nodes."""
    m = len(check)
    chk_q = [[q for q in range(n) if (row >> q) & 1] for row in check]
    q_chk = [[] for _ in range(n)]
    for c, qs in enumerate(chk_q):
        for q in qs:
            q_chk[q].append(c)
    cmax = max(len(x) for x in q_chk)
    basis = echelon(stab)
    best = [None, None]
    limit = [wmax]
    nodes = [0]
    banned = [0] * n
    inS = [False] * n
    viol = set()

    def flip(q):
        for c in q_chk[q]:
            if c in viol:
                viol.discard(c)
            else:
                viol.add(c)

    def rec(S):
        nodes[0] += 1
        if not viol:
            v = 0
            for q in S:
                v |= 1 << q
            if not in_span(v, basis):
                best[0], best[1] = len(S), sorted(S)
                limit[0] = len(S) - 1
            return
        rem = limit[0] - len(S)
        if rem <= 0 or len(viol) > cmax * rem:
            return
        c = min(viol)
        cand = [q for q in chk_q[c] if not inS[q] and not banned[q]]
        for q in cand:
            inS[q] = True
            flip(q)
            S.append(q)
            rec(S)
            S.pop()
            flip(q)
            inS[q] = False
            banned[q] += 1
        for q in cand:
            banned[q] -= 1

    for q0 in range(n):
        if not q_chk[q0]:
            if not in_span(1 << q0, basis) and limit[0] >= 1:
                best[0], best[1] = 1, [q0]
                limit[0] = 0
            banned[q0] += 1
            continue
        inS[q0] = True
        flip(q0)
        rec([q0])
        flip(q0)
        inS[q0] = False
        banned[q0] += 1  # every logical through q0 has now been examined
    return best[0], best[1], nodes[0]


def main():
    path = sys.argv[1]
    p = json.load(open(path))
    HX = [sum(1 << i for i, v in enumerate(r) if v) for r in p["H_X"]]
    HZ = [sum(1 << i for i, v in enumerate(r) if v) for r in p["H_Z"]]
    n = len(p["H_X"][0])
    d = int(p["claimed_distance"])
    viol = sum(1 for a in HX for b in HZ if bin(a & b).count("1") % 2)
    rx, rz = len(echelon(HX)), len(echelon(HZ))
    k = n - rx - rz
    wt = max(bin(r).count("1") for r in HX + HZ)
    rep = {"file": os.path.basename(path), "n": n, "k": k, "rate": round(k / n, 4), "rank_HX": rx, "rank_HZ": rz,
           "commutation_violations": viol, "max_check_weight": wt, "claimed_distance": d}
    ok = viol == 0 and wt <= 6 and k / n >= 0.15
    for name, check, stab in (("X", HZ, HX), ("Z", HX, HZ)):
        t = time.time()
        # search one weight beyond d-1 so the true minimum is found when it equals d
        w, sup, nodes = lightest_logical(check, stab, n, d)
        rep[f"d_{name}"] = w if w is not None else f">{d}"
        rep[f"d_{name}_witness"] = sup
        rep[f"d_{name}_nodes"] = nodes
        rep[f"d_{name}_seconds"] = round(time.time() - t, 1)
        if w is not None and w < d:
            ok = False
    dx, dz = rep["d_X"], rep["d_Z"]
    exact = min(x for x in (dx, dz) if isinstance(x, int)) if any(isinstance(x, int) for x in (dx, dz)) else None
    rep["distance_exact"] = exact
    ok = ok and exact == d
    if "--mitm" in sys.argv:
        repo = os.environ.get("UNSOLVED_REPO", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "unsolved-science"))
        sys.path.insert(0, os.path.join(repo, "verifiers", "phys-0001-qldpc"))
        import verify as V
        V.MITM_MAX_SUPPORTS = 10 ** 12
        t = time.time()
        mx = V.no_logical_below(HZ, HX, n, d)
        mz = V.no_logical_below(HX, HZ, n, d)
        rep["mitm_no_X_logical_below_d"] = mx
        rep["mitm_no_Z_logical_below_d"] = mz
        rep["mitm_seconds"] = round(time.time() - t, 1)
        ok = ok and mx is True and mz is True
    rep["certified"] = bool(ok)
    print(json.dumps(rep, indent=1))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    sys.exit(main())
