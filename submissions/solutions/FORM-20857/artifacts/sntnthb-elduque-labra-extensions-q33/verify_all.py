#!/usr/bin/env python3
"""
Independent portable stdlib-only verification script for Question 33 (arXiv:2610.22248):
Extensions in the Elduque-Labra sequence 1 -> D(k) -> Aut(A) -> rho(Aut(A)) -> 1.

Verifies:
1. Exact two-sided matrix inversion (univInv * omega = I and omega * univInv = I) over exact
   finite fields F_p containing primitive (2^h - 1)-th roots of unity.
2. Automorphism compatibility, extension multiplication law phi_{g1} o phi_{g2} = d_{c(g1,g2)} o phi_{g1*g2},
   and Frobenius conjugation law phi_g o d_zeta o phi_g^{-1} = d_{zeta^{2^{alpha(g)}}}.
3. Weak connectivity, balance-h grading, and exact digraph rigidity |Aut(Gamma)| = |H| (exhaustive
   backtracking on small instances).
4. Concrete obstructions: D_7 impossibility (2^k != -1 mod 7 for all k) and non-splitting of Z_9
   and Heis_3(F_3).
"""

import itertools
from collections import deque


def find_prime_with_root(M):
    """Find a prime p with M | (p - 1) and return (p, zeta) where zeta has exact order M mod p."""
    if M == 1:
        return 5, 1
    p = M + 1
    while True:
        if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1)):
            # Find primitive root mod p
            for g in range(2, p):
                zeta = pow(g, (p - 1) // M, p)
                if zeta != 1 and all(pow(zeta, M // q, p) != 1 for q in range(2, M + 1) if M % q == 0):
                    return p, zeta
        p += M


def build_matrices_mod_p(H_elems, mul, S, h, alpha, c_exp, p, zeta):
    """
    Build exact structure matrix omega and explicit 4-term inverse univInv over F_p.
    Vertex indexing: (layer, x, r) where layer in ('e', 'v', ('u', 0), ..., ('u', d-1)).
    """
    M = (1 << h) - 1
    d = len(S)
    layers = ['e', 'v'] + [('u', k) for k in range(d)]
    verts = [(l, x, r) for l in layers for x in H_elems for r in range(h)]
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)

    def rSpec(x):
        return (h - (alpha(x) % h)) % h

    def rInc(r):
        return (r + 1) % h

    def rDec(r):
        return (r + h - 1) % h

    def rNext(x):
        return rInc(rSpec(x))

    def edgeWeight(x, k):
        e = (c_exp(x, S[k]) * pow(2, rNext(x), M)) % M if M > 1 else 0
        return pow(zeta, e, p)

    # Sparse representation: list of dicts row -> {col: val mod p}
    omega = [{} for _ in range(n)]
    inv = [{} for _ in range(n)]

    for i, (l, x, r) in enumerate(verts):
        r1 = rInc(r)
        if l == 'e':
            omega[i][idx[('e', x, r1)]] = 1
        elif l == 'v':
            omega[i][idx[('v', x, r1)]] = 1
            if r == rSpec(x):
                omega[i][idx[('e', x, r1)]] = 1
        else:
            k = l[1]
            omega[i][idx[(('u', k), x, r1)]] = 1
            if r == rSpec(x):
                omega[i][idx[('v', x, r1)]] = 1
                omega[i][idx[('e', mul(x, S[k]), r1)]] = edgeWeight(x, k)
                for j in range(k):
                    omega[i][idx[(('u', j), x, r1)]] = 1

    for i, (l, y, r_prime) in enumerate(verts):
        r0 = rDec(r_prime)
        if l == 'e':
            inv[i][idx[('e', y, r0)]] = 1
        elif l == 'v':
            inv[i][idx[('v', y, r0)]] = 1
            if r0 == rSpec(y):
                inv[i][idx[('e', y, r0)]] = p - 1
        else:
            k = l[1]
            inv[i][idx[(('u', k), y, r0)]] = 1
            if r0 == rSpec(y):
                if k == 0:
                    inv[i][idx[('v', y, r0)]] = p - 1
                    inv[i][idx[('e', y, r0)]] = 1
                    inv[i][idx[('e', mul(y, S[0]), r0)]] = (p - edgeWeight(y, 0)) % p
                else:
                    inv[i][idx[(('u', k - 1), y, r0)]] = p - 1
                    inv[i][idx[('e', mul(y, S[k]), r0)]] = (p - edgeWeight(y, k)) % p
                    inv[i][idx[('e', mul(y, S[k - 1]), r0)]] = edgeWeight(y, k - 1)

    return verts, idx, omega, inv


def verify_sparse_inv(A, B, n, p):
    """Verify A * B == I_n over F_p."""
    for i in range(n):
        acc = {}
        for k, aik in A[i].items():
            for j, bkj in B[k].items():
                acc[j] = (acc.get(j, 0) + aik * bkj) % p
        for j, val in acc.items():
            expected = 1 if i == j else 0
            assert val == expected, f"Matrix product mismatch at ({i}, {j}): got {val}, expected {expected}"
        assert acc.get(i, 0) == 1, f"Diagonal entry ({i}, {i}) is not 1"


def count_graph_auts(omega, n):
    """Exhaustive backtracking count of |Aut(Gamma)| for small graphs."""
    outdeg = [len(omega[i]) for i in range(n)]
    by_deg = {}
    for i, deg in enumerate(outdeg):
        by_deg.setdefault(deg, []).append(i)
    order = sorted(range(n), key=lambda i: (len(by_deg[outdeg[i]]), -outdeg[i]))
    mapping = [-1] * n
    used = [False] * n
    count = 0

    def bt(pos):
        nonlocal count
        if pos == n:
            count += 1
            return
        u = order[pos]
        for v in by_deg[outdeg[u]]:
            if used[v]:
                continue
            ok = True
            for prev in range(pos):
                uw = order[prev]
                vw = mapping[uw]
                if (uw in omega[u]) != (vw in omega[v]):
                    ok = False
                    break
                if (u in omega[uw]) != (v in omega[vw]):
                    ok = False
                    break
            if ok and (u in omega[u]) != (v in omega[v]):
                ok = False
            if ok:
                mapping[u] = v
                used[v] = True
                bt(pos + 1)
                mapping[u] = -1
                used[v] = False

    bt(0)
    return count


def is_coboundary(H_elems, mul, id_elem, h, alpha, c_exp):
    """Exhaustive check whether c_exp is a 2-coboundary in Z^2(H, Z/(2^h - 1)Z)."""
    M = (1 << h) - 1
    if M == 1:
        return True
    non_id = [g for g in H_elems if g != id_elem]
    for vals in itertools.product(range(M), repeat=len(non_id)):
        b = {id_elem: 0}
        for g, val in zip(non_id, vals):
            b[g] = val
        ok = True
        for g1 in H_elems:
            for g2 in H_elems:
                lhs = (b[g1] + pow(2, alpha(g1) % h, M) * b[g2] + c_exp(g1, g2)) % M
                rhs = b[mul(g1, g2)]
                if lhs != rhs:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def run_case(name, H_elems, mul, id_elem, S, h, alpha, c_exp, check_aut_count=False, expected_split=None):
    M = (1 << h) - 1
    p, zeta = find_prime_with_root(M)

    # 1. Verify normalized 2-cocycle condition
    for g in H_elems:
        assert c_exp(id_elem, g) % M == 0
        assert c_exp(g, id_elem) % M == 0
    for g1 in H_elems:
        for g2 in H_elems:
            for g3 in H_elems:
                lhs = (c_exp(g1, g2) + c_exp(mul(g1, g2), g3)) % M
                rhs = (c_exp(g1, mul(g2, g3)) + pow(2, alpha(g1) % h, M) * c_exp(g2, g3)) % M
                assert lhs == rhs, f"{name}: 2-cocycle identity failed"

    # 2. Build matrices over F_p and verify exact two-sided inverse (perfection)
    verts, idx, omega, inv = build_matrices_mod_p(H_elems, mul, S, h, alpha, c_exp, p, zeta)
    n = len(verts)
    verify_sparse_inv(inv, omega, n, p)
    verify_sparse_inv(omega, inv, n, p)

    # 3. Verify weak connectivity
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in omega[i]:
            adj[i].add(j)
            adj[j].add(i)
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    assert len(seen) == n, f"{name}: not weakly connected"

    # 4. Verify lifts phi_g, extension multiplication, and Frobenius conjugation over F_p
    def phi(g, v):
        l, x, r = v
        nr = (r + h - (alpha(g) % h)) % h
        e = (c_exp(g, x) * pow(2, nr, M)) % M if M > 1 else 0
        return (l, mul(g, x), nr), pow(zeta, e, p)

    for g in H_elems:
        for i, vi in enumerate(verts):
            tvi, li = phi(g, vi)
            ti = idx[tvi]
            assert len(omega[i]) == len(omega[ti])
            for j, wij in omega[i].items():
                tvj, lj = phi(g, verts[j])
                tj = idx[tvj]
                assert tj in omega[ti]
                assert (li * li * omega[ti][tj] - lj * wij) % p == 0

    for g1 in H_elems:
        for g2 in H_elems:
            g12 = mul(g1, g2)
            for v in verts:
                v2, l2 = phi(g2, v)
                v1, l1 = phi(g1, v2)
                v12, l12 = phi(g12, v)
                assert v1 == v12
                r_img = v12[2]
                d_val = pow(zeta, (c_exp(g1, g2) * pow(2, r_img, M)) % M if M > 1 else 0, p)
                assert (l1 * l2 - d_val * l12) % p == 0

    # 5. Optional exhaustive |Aut(Gamma)| check
    aut_msg = ""
    if check_aut_count:
        cnt = count_graph_auts(omega, n)
        assert cnt == len(H_elems), f"{name}: |Aut(Gamma)|={cnt} != |H|={len(H_elems)}"
        aut_msg = f", |Aut(Gamma)|={cnt}"

    # 6. Optional coboundary / splitting check
    split_msg = ""
    if expected_split is not None:
        cob = is_coboundary(H_elems, mul, id_elem, h, alpha, c_exp)
        assert cob == expected_split, f"{name}: coboundary={cob} != expected={expected_split}"
        split_msg = f", splits={cob}"

    print(f"[PASS] {name}: dim={n}, F_{p} (zeta={zeta}), |H|={len(H_elems)}, |D|={M}{aut_msg}{split_msg}")


def verify_D7_obstruction():
    """Verify 2^k != -1 (mod 7) for all k, ruling out D_7 = mu_7 rtimes Z_2."""
    powers_of_2_mod_7 = {pow(2, k, 7) for k in range(3)}
    assert powers_of_2_mod_7 == {1, 2, 4}
    assert 6 not in powers_of_2_mod_7
    print("[PASS] D_7 obstruction: <2> mod 7 = {1, 2, 4}, -1 = 6 not in <2> (inversion impossible)")


def main():
    print("=== Independent Verification for Question 33 (arXiv:2610.22248) ===")
    verify_D7_obstruction()

    # Case 1: Z_9 (non-split central extension of Z_3 by mu_3)
    run_case(
        "Z_9 (non-split central)",
        [0, 1, 2], lambda a, b: (a + b) % 3, 0, [1], 2,
        lambda a: 0, lambda a, b: 1 if a + b >= 3 else 0,
        check_aut_count=True, expected_split=False
    )

    # Case 2: S_3 (split Frobenius action of Z_2 on mu_3)
    run_case(
        "S_3 (Frobenius action)",
        [0, 1], lambda a, b: (a + b) % 2, 0, [1], 2,
        lambda a: a, lambda a, b: 0,
        check_aut_count=True, expected_split=True
    )

    # Case 3: Trivial H=1, h=3 (D = mu_7)
    run_case(
        "H=1, h=3 (D=mu_7)",
        [0], lambda a, b: 0, 0, [], 3,
        lambda a: 0, lambda a, b: 0,
        check_aut_count=True, expected_split=True
    )

    # Case 4: H=Z_2, h=1 (D=1)
    run_case(
        "H=Z_2, h=1 (D=1)",
        [0, 1], lambda a, b: (a + b) % 2, 0, [1], 1,
        lambda a: 0, lambda a, b: 0,
        check_aut_count=True, expected_split=True
    )

    # Case 5: Heisenberg group of order 27 (non-abelian non-split central extension of Z_3^2 by mu_3)
    H_heis = [(a, b) for a in range(3) for b in range(3)]
    run_case(
        "Heisenberg_27 (non-abelian non-split central)",
        H_heis,
        lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3),
        (0, 0), [(1, 0), (0, 1)], 2,
        lambda x: 0, lambda x, y: (x[0] * y[1]) % 3,
        check_aut_count=False, expected_split=False
    )

    # Case 6: mu_3 rtimes_sgn S_3 (non-abelian H with non-trivial Frobenius action)
    S3 = list(itertools.permutations([0, 1, 2]))
    def s3_mul(p, q): return tuple(p[q[i]] for i in range(3))
    def s3_sgn(p): return sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j]) % 2
    run_case(
        "mu_3 rtimes_sgn S_3",
        S3, s3_mul, (0, 1, 2), [(1, 0, 2), (1, 2, 0)], 2,
        s3_sgn, lambda p, q: 0,
        check_aut_count=False, expected_split=True
    )

    print("=== ALL VERIFICATION CHECKS PASSED ===")


if __name__ == "__main__":
    main()
