#!/usr/bin/env python3
"""Independent verification of Cvetkovic-Rowlinson-Simic (2007) Conjecture 26:
For every connected simple graph G of order n >= 4 with independence number alpha,
    q_1(G) + q_n(G) + 2 * alpha <= 3 * n - 2,
with equality if and only if G is a complete split graph CS(n, n - alpha).
"""

import itertools
import math
import random
import sys


def is_connected(n, adj):
    visited = [False] * n
    stack = [0]
    visited[0] = True
    count = 1
    while stack:
        u = stack.pop()
        for v in range(n):
            if adj[u][v] and not visited[v]:
                visited[v] = True
                count += 1
                stack.append(v)
    return count == n


def independence_number(n, adj):
    # Exact backtracking / bitmask search for small n
    masks = [0] * n
    for i in range(n):
        m = 0
        for j in range(n):
            if adj[i][j]:
                m |= 1 << j
        masks[i] = m

    best = 1

    def dfs(idx, cur_size, avail):
        nonlocal best
        if cur_size > best:
            best = cur_size
        if cur_size + bin(avail).count("1") <= best:
            return
        while avail:
            lsb = avail & -avail
            v = lsb.bit_length() - 1
            avail ^= lsb
            dfs(v + 1, cur_size + 1, avail & ~masks[v])

    dfs(0, 0, (1 << n) - 1)
    return best


def is_complete_split(n, adj, alpha):
    # Check if there exists an independent set I of size alpha such that
    # V \ I is a clique and every vertex in V \ I is adjacent to every vertex in I.
    # Equivalently: degrees are {n - 1} (n - alpha times) and {n - alpha} (alpha times),
    # and the alpha vertices of degree n - alpha form an independent set.
    k = n - alpha
    if alpha == 1:
        # K_n
        return all(sum(adj[i]) == n - 1 for i in range(n))
    degs = [sum(adj[i]) for i in range(n)]
    ind_verts = [i for i in range(n) if degs[i] == k]
    cliq_verts = [i for i in range(n) if degs[i] == n - 1]
    if len(ind_verts) != alpha or len(cliq_verts) != k:
        return False
    for u in ind_verts:
        for v in ind_verts:
            if adj[u][v]:
                return False
    return True


def signless_laplacian(n, adj):
    Q = [[0.0] * n for _ in range(n)]
    for i in range(n):
        d = 0
        for j in range(n):
            if adj[i][j]:
                Q[i][j] = 1.0
                d += 1
        Q[i][i] = float(d)
    return Q


def jacobi_eigenvalues(M, tol=1e-13, max_iter=5000):
    """Pure-stdlib Jacobi eigenvalue algorithm for real symmetric matrices."""
    n = len(M)
    A = [row[:] for row in M]
    for _ in range(max_iter):
        p, q = 0, 1
        max_val = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(A[i][j])
                if val > max_val:
                    max_val = val
                    p, q = i, j
        if max_val < tol:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, app - aqq)
        c = math.cos(theta)
        s = math.sin(theta)
        for i in range(n):
            if i != p and i != q:
                aip, aiq = A[i][p], A[i][q]
                A[i][p] = A[p][i] = c * aip + s * aiq
                A[i][q] = A[q][i] = -s * aip + c * aiq
        A[p][p] = c * c * app + 2.0 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app - 2.0 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
    return sorted([A[i][i] for i in range(n)], reverse=True)


def cs_extreme_eigs(n, alpha):
    k = n - alpha
    T = 3 * n - 2 * alpha - 2
    disc = (n - 2) ** 2 + 4 * k * alpha
    s = math.sqrt(disc)
    return 0.5 * (T + s), 0.5 * (T - s)


def test_all_graphs_of_order(n):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m_max = len(edges)
    checked = 0
    eq_count = 0
    max_lhs_minus_rhs = -1e9
    for mask in range(1 << m_max):
        adj = [[0] * n for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u][v] = adj[v][u] = 1
        if not is_connected(n, adj):
            continue
        checked += 1
        alpha = independence_number(n, adj)
        Q = signless_laplacian(n, adj)
        eigs = jacobi_eigenvalues(Q)
        q1, qn = eigs[0], eigs[-1]
        lam_p, lam_m = cs_extreme_eigs(n, alpha)
        assert q1 <= lam_p + 1e-9, f"q1 bound failed: {q1} > {lam_p}"
        assert qn <= lam_m + 1e-9, f"qn bound failed: {qn} > {lam_m}"
        lhs = q1 + qn + 2 * alpha
        rhs = 3 * n - 2
        diff = lhs - rhs
        if diff > max_lhs_minus_rhs:
            max_lhs_minus_rhs = diff
        assert diff <= 1e-9, f"Conjecture 26 failed for n={n}, mask={mask}: {lhs} > {rhs}"
        cs = is_complete_split(n, adj, alpha)
        if cs:
            assert abs(diff) < 1e-9, f"Equality failed on CS graph: {lhs} != {rhs}"
            eq_count += 1
        else:
            assert diff < -1e-7, f"Strict inequality failed on non-CS graph: diff={diff}"
    print(f"n={n}: checked {checked} connected graphs, {eq_count} complete split equality cases, max(LHS-RHS)={max_lhs_minus_rhs:.3e}")


def test_random_graphs(n, trials=300):
    rng = random.Random(20261212 + n)
    checked = 0
    eq_count = 0
    for t in range(trials):
        p = rng.uniform(0.15, 0.95)
        adj = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    adj[i][j] = adj[j][i] = 1
        if not is_connected(n, adj):
            continue
        checked += 1
        alpha = independence_number(n, adj)
        Q = signless_laplacian(n, adj)
        eigs = jacobi_eigenvalues(Q)
        q1, qn = eigs[0], eigs[-1]
        lam_p, lam_m = cs_extreme_eigs(n, alpha)
        assert q1 <= lam_p + 1e-9
        assert qn <= lam_m + 1e-9
        lhs = q1 + qn + 2 * alpha
        rhs = 3 * n - 2
        assert lhs <= rhs + 1e-9
        cs = is_complete_split(n, adj, alpha)
        if cs:
            assert abs(lhs - rhs) < 1e-9
            eq_count += 1
        else:
            assert lhs < rhs - 1e-7
    print(f"n={n} (random): checked {checked} connected graphs, {eq_count} CS equality cases, ALL PASSED")


def test_all_cs_graphs(max_n=14):
    for n in range(4, max_n + 1):
        for alpha in range(1, n):
            k = n - alpha
            adj = [[0] * n for _ in range(n)]
            for i in range(k):
                for j in range(i + 1, n):
                    adj[i][j] = adj[j][i] = 1
            Q = signless_laplacian(n, adj)
            eigs = jacobi_eigenvalues(Q)
            q1, qn = eigs[0], eigs[-1]
            lam_p, lam_m = cs_extreme_eigs(n, alpha)
            assert abs(q1 - lam_p) < 1e-9
            assert abs(qn - lam_m) < 1e-9
            assert abs((q1 + qn + 2 * alpha) - (3 * n - 2)) < 1e-9
    print(f"CS(n, n-alpha) exact spectrum verified for all 4 <= n <= {max_n}, 1 <= alpha <= n-1")


if __name__ == "__main__":
    for n in (4, 5, 6):
        test_all_graphs_of_order(n)
    for n in (7, 8, 9, 10):
        test_random_graphs(n, trials=250)
    test_all_cs_graphs(14)
    print("ALL VERIFICATION CHECKS PASSED.")
