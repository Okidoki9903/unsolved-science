#!/usr/bin/env python3
"""
Exact verification for ARXP-30056 (hyper-Zagreb index, HM(G) = sum_{uv in E} (d_u + d_v)^2).

Target (open problem stated in the conclusion of arXiv:2605.00044v1):
    minimum HM among connected graphs of order n with vertex-connectivity k
    (resp. edge-connectivity k), with the extremal graphs.

Claim checked here (proved in the accompanying write-up):
    k = 1, n >= 3      : min = 16n - 30, attained only by the path P_n
    k >= 2, n*k even   : min = 2*n*k^3, attained exactly by the k-regular graphs of connectivity k
    k >= 3, n*k odd    : min = 2*n*k^3 + (2k+1)(3k+1), attained exactly by the graphs of
                         connectivity k with degree sequence (k+1, k, ..., k)
    (same statement for vertex- and for edge-connectivity)

What the script does (Python >= 3.10, standard library only, integers only):
  A. generates every graph on n <= N vertices up to isomorphism (counts are checked against
     OEIS A000088), computes kappa, lambda, HM exactly and checks the claim for every (n, k),
     including the "exactly by" part;
  B. checks the two inequalities used in the proof on every enumerated graph;
  C. builds the Harary graphs H_{k,n} for 2 <= k < n <= M, checks kappa = lambda = k exactly
     and that HM equals the claimed minimum (attainment beyond the exhaustive range);
  D. checks the master inequality on random graphs of larger order;
  E. supplementary: compares the five maximum theorems of arXiv:2605.00044v1 with the
     exhaustive data and reports every (n, parameter) where the statement fails.

Usage:  python hm_min_connectivity_verify.py [--max-n 8] [--harary-n 16] [--procs 0] [--json out.json]
"""
from __future__ import annotations
import argparse, itertools, json, random, sys, time
from math import comb
from multiprocessing import Pool

A000088 = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668}

# ---------------------------------------------------------------- canonical form
def _refine(adj, n, col):
    ncls = len(set(col))
    while True:
        sig = []
        for v in range(n):
            a = adj[v]; nb = []
            while a:
                b = a & -a; nb.append(col[b.bit_length() - 1]); a ^= b
            nb.sort()
            sig.append((col[v], tuple(nb)))
        order = sorted(set(sig))
        rank = {s: i for i, s in enumerate(order)}
        col = [rank[s] for s in sig]
        if len(order) == ncls:
            return col, ncls
        ncls = len(order)

def canon(adj, n):
    """Canonical certificate (int) of the graph given by adjacency bitmasks."""
    best = [None]
    def rec(col):
        col, ncls = _refine(adj, n, col)
        if ncls == n:
            cert = 0
            for v in range(n):
                a = adj[v]; row = 0
                while a:
                    b = a & -a; row |= 1 << col[b.bit_length() - 1]; a ^= b
                cert |= row << (col[v] * n)
            if best[0] is None or cert < best[0]:
                best[0] = cert
            return
        cnt = [0] * ncls
        for c in col: cnt[c] += 1
        target = next(c for c in range(ncls) if cnt[c] > 1)
        cell = [v for v in range(n) if col[v] == target]
        reps = []
        for v in cell:              # twins (swap is an automorphism) need only one branch
            for u in reps:
                if adj[u] & ~(1 << v) == adj[v] & ~(1 << u):
                    break
            else:
                reps.append(v)
        for v in reps:
            c2 = [2 * c + 1 for c in col]; c2[v] = 2 * col[v]
            rec(c2)
    rec([a.bit_count() for a in adj])
    return best[0]

def decode(cert, n):
    mask = (1 << n) - 1
    return [(cert >> (i * n)) & mask for i in range(n)]

def from_edges(n, edges):
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v; adj[v] |= 1 << u
    return adj

# ---------------------------------------------------------------- generation
def _extend_chunk(args):
    parents, n = args
    m = n - 1
    out = set()
    for cert in parents:
        adj = decode(cert, m)
        deg = [a.bit_count() for a in adj]
        dmax = max(deg) if deg else 0
        for S in range(1 << m):
            ds = S.bit_count()
            if ds < dmax: continue
            ok = True
            for u in range(m):          # new vertex must have maximum degree
                if deg[u] + ((S >> u) & 1) > ds: ok = False; break
            if not ok: continue
            nadj = [adj[u] | (((S >> u) & 1) << m) for u in range(m)]; nadj.append(S)
            out.add(canon(nadj, n))
    return out

def chunks(lst, k):
    k = max(1, k)
    size = max(1, (len(lst) + k - 1) // k)
    return [lst[i:i + size] for i in range(0, len(lst), size)]

# ---------------------------------------------------------------- invariants
def hm_index(adj, n):
    deg = [a.bit_count() for a in adj]
    s = 0
    for u in range(n):
        a = adj[u] >> (u + 1); v = u + 1
        while a:
            if a & 1: s += (deg[u] + deg[v]) ** 2
            a >>= 1; v += 1
    return s

def _connected_within(adj, rem):
    if rem == 0: return True
    reach = rem & -rem; front = reach
    while front:
        nb = 0; f = front
        while f:
            b = f & -f; nb |= adj[b.bit_length() - 1]; f ^= b
        front = nb & rem & ~reach; reach |= front
    return reach == rem

_SUBSETS = {}
def subsets_by_size(n):
    if n not in _SUBSETS:
        by = [[] for _ in range(n + 1)]
        for S in range(1 << n): by[S.bit_count()].append(S)
        _SUBSETS[n] = by
    return _SUBSETS[n]

def vertex_connectivity(adj, n):
    full = (1 << n) - 1
    deg = [a.bit_count() for a in adj]
    if all(d == n - 1 for d in deg): return n - 1
    by = subsets_by_size(n)
    for s in range(0, min(deg)):
        for S in by[s]:
            if not _connected_within(adj, full & ~S): return s
    return min(deg)

def edge_connectivity(adj, n):
    full = (1 << n) - 1
    if n == 1: return 0
    best = min(a.bit_count() for a in adj)
    by = subsets_by_size(n)
    for s in range(2, n // 2 + 1):
        for A in by[s]:
            c = 0; a = A; nA = full & ~A
            while a:
                b = a & -a; c += (adj[b.bit_length() - 1] & nA).bit_count(); a ^= b
                if c >= best: break
            if c < best: best = c
    return best

def independence_number(adj, mask):
    if mask == 0: return 0
    b = mask & -mask; v = b.bit_length() - 1
    rest = mask & ~b
    if adj[v] & mask == 0: return 1 + independence_number(adj, rest)
    return max(independence_number(adj, rest), 1 + independence_number(adj, rest & ~adj[v]))

def chromatic_number(adj, n):
    if n == 0: return 0
    order = sorted(range(n), key=lambda v: -adj[v].bit_count())
    def colourable(r):
        cls = [0] * r
        def rec(i, used):
            if i == n: return True
            v = order[i]
            for c in range(min(used + 1, r)):
                if cls[c] & adj[v] == 0:
                    cls[c] |= 1 << v
                    if rec(i + 1, max(used, c + 1)): return True
                    cls[c] &= ~(1 << v)
            return False
        return rec(0, 0)
    r = 1
    while not colourable(r): r += 1
    return r

# ---------------------------------------------------------------- claimed formulas
def claimed_min(n, k):
    """Claimed minimum of HM over connected graphs of order n with connectivity k (n >= k+1, n >= 2)."""
    if k == 1:
        return 4 if n == 2 else 16 * n - 30
    if (n * k) % 2 == 0:
        return 2 * n * k ** 3
    return 2 * n * k ** 3 + (2 * k + 1) * (3 * k + 1)

def is_claimed_extremal_degseq(n, k, deg):
    d = sorted(deg)
    if k == 1:
        return d == ([1, 1] if n == 2 else [1, 1] + [2] * (n - 2))
    if (n * k) % 2 == 0:
        return d == [k] * n
    return d == [k] * (n - 1) + [k + 1]

# paper's upper bounds (arXiv:2605.00044v1)
def ub_indep(n, b):  return 2 * (n - b) * (n - b - 1) * (n - 1) ** 2 + b * (n - b) * (2 * n - b - 1) ** 2
def ub_chrom(n, r):
    f = n // r; t = n - r * f; c = f + (1 if t else 0)
    return (t * (r - t) * f * c * (2 * n - c - f) ** 2 + 4 * comb(r - t, 2) * f * f * (n - f) ** 2
            + 4 * comb(t, 2) * c * c * (n - c) ** 2)
def ub_leaves(n, p): return (n - p - 1) * (2 * n - p - 2) ** 2 + 4 * comb(n - p - 1, 2) * (n - p - 1) ** 2 + p * n * n
def ub_conn(n, k):   return (4 * comb(k, 2) * (n - 1) ** 2 + 4 * comb(n - k - 1, 2) * (n - 2) ** 2
                             + k * (n - k - 1) * (2 * n - 3) ** 2 + k * (n + k - 1) ** 2)

def g_split(n, b):      # SP(n, beta): clique on n-b vertices joined to b independent vertices
    return from_edges(n, [(u, v) for u in range(n) for v in range(u + 1, n) if u < n - b])
def g_turan(n, r):
    return from_edges(n, [(u, v) for u in range(n) for v in range(u + 1, n) if u % r != v % r])
def g_pineapple(n, p):  # K_{n-p} on vertices 0..n-p-1, p pendant vertices at vertex 0
    e = [(u, v) for u in range(n - p) for v in range(u + 1, n - p)] + [(0, v) for v in range(n - p, n)]
    return from_edges(n, e)
def g_conn(n, k):       # (K_1 u K_{n-k-1}) v K_k : vertex n-1 is the K_1
    e = [(u, v) for u in range(n - 1) for v in range(u + 1, n - 1)] + [(u, n - 1) for u in range(k)]
    return from_edges(n, e)

# ---------------------------------------------------------------- per-graph worker
def _analyse_chunk(args):
    certs, n = args
    full = (1 << n) - 1
    res = {"mn": {}, "pat": {}, "mx": {}, "ineq_fail": 0, "ineq_checked": 0, "path_ineq_fail": 0,
           "path_ineq_checked": 0, "connected": 0}
    def upd_max(key, hm, cert):
        cur = res["mx"].get(key)
        if cur is None or hm > cur[0]: res["mx"][key] = [hm, [cert]]
        elif hm == cur[0] and len(cur[1]) < 6: cur[1].append(cert)
    for cert in certs:
        adj = decode(cert, n)
        deg = [a.bit_count() for a in adj]
        m = sum(deg) // 2
        hm = hm_index(adj, n)
        conn = _connected_within(adj, full)
        kap = vertex_connectivity(adj, n) if conn else 0
        lam = edge_connectivity(adj, n) if conn else 0
        p = sum(1 for d in deg if d == 1)
        # --- B: master inequality HM >= 2 n k^3 + (6k^2+5k+1)(2m - nk) for every 1 <= k <= delta
        dmin = min(deg)
        for k in range(1, dmin + 1):
            res["ineq_checked"] += 1
            if hm < 2 * n * k ** 3 + (6 * k * k + 5 * k + 1) * (2 * m - n * k): res["ineq_fail"] += 1
        if conn and n >= 3:
            res["path_ineq_checked"] += 1
            if hm < 58 * m - 42 * n + 14 * p: res["path_ineq_fail"] += 1
        # --- A: minimum problem
        if conn and n >= 2:
            res["connected"] += 1
            for tag, k in (("V", kap), ("E", lam)):
                key = (tag, n, k)
                pat = is_claimed_extremal_degseq(n, k, deg)
                if pat: res["pat"][key] = res["pat"].get(key, 0) + 1
                cur = res["mn"].get(key)
                if cur is None or hm < cur[0]: res["mn"][key] = [hm, 1, 1 if pat else 0]
                elif hm == cur[0]: cur[1] += 1; cur[2] += 1 if pat else 0
        # --- E: paper's maximum theorems
        upd_max(("kappa", n, kap), hm, cert)
        upd_max(("lambda", n, lam), hm, cert)
        upd_max(("leaves_all", n, p), hm, cert)
        if conn: upd_max(("leaves_connected", n, p), hm, cert)
        upd_max(("indep", n, independence_number(adj, full)), hm, cert)
        upd_max(("chrom", n, chromatic_number(adj, n)), hm, cert)
    return res

def merge(total, part):
    for key, v in part["mn"].items():
        cur = total["mn"].get(key)
        if cur is None or v[0] < cur[0]: total["mn"][key] = list(v)
        elif v[0] == cur[0]: cur[1] += v[1]; cur[2] += v[2]
    for key, v in part["pat"].items(): total["pat"][key] = total["pat"].get(key, 0) + v
    for key, v in part["mx"].items():
        cur = total["mx"].get(key)
        if cur is None or v[0] > cur[0]: total["mx"][key] = [v[0], list(v[1])]
        elif v[0] == cur[0]: cur[1] = sorted(set(cur[1]) | set(v[1]))[:6]
    for f in ("ineq_fail", "ineq_checked", "path_ineq_fail", "path_ineq_checked", "connected"):
        total[f] += part[f]

# ---------------------------------------------------------------- Harary graphs (part C)
def harary(k, n):
    r = k // 2
    e = [(i, (i + j) % n) for i in range(n) for j in range(1, r + 1)]
    if k % 2:
        if n % 2 == 0: e += [(i, (i + n // 2) % n) for i in range(n // 2)]
        else:          e += [(i, (i + (n + 1) // 2) % n) for i in range((n - 1) // 2 + 1)]
    return from_edges(n, e)

def kappa_at_least(adj, n, k):
    """True iff no set of k-1 vertices disconnects the graph (n >= k+1); equivalent to kappa >= k."""
    full = (1 << n) - 1
    for S in itertools.combinations(range(n), k - 1):
        mask = 0
        for v in S: mask |= 1 << v
        if not _connected_within(adj, full & ~mask): return False
    return True

def max_flow_unit(adj, n, s, t):
    cap = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1: cap[u][v] = 1
    flow = 0
    while True:
        par = [-1] * n; par[s] = s; q = [s]
        for u in q:
            for v in range(n):
                if par[v] < 0 and cap[u][v] > 0: par[v] = u; q.append(v)
        if par[t] < 0: return flow
        v = t
        while v != s:
            u = par[v]; cap[u][v] -= 1; cap[v][u] += 1; v = u
        flow += 1

def lambda_exact(adj, n):
    return min(max_flow_unit(adj, n, 0, t) for t in range(1, n))

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=8)
    ap.add_argument("--harary-n", type=int, default=16)
    ap.add_argument("--procs", type=int, default=0, help="0 = number of CPUs")
    ap.add_argument("--random-trials", type=int, default=20000)
    ap.add_argument("--json", default="")
    a = ap.parse_args()
    if a.max_n > 9: sys.exit("--max-n is limited to 9 (pure-Python enumeration)")
    import os
    procs = a.procs or (os.cpu_count() or 1)
    t0 = time.time(); ok = True; report = {"max_n": a.max_n}
    pool = None
    if procs > 1:
        try:
            pool = Pool(procs)
        except OSError as exc:          # e.g. sandboxes that forbid pipes: fall back to one process
            print(f"[info] process pool unavailable ({exc.__class__.__name__}); running single-process", flush=True)
    def pmap(fn, jobs):
        return pool.imap_unordered(fn, jobs) if pool else map(fn, jobs)

    # ---- A/B/E: exhaustive enumeration
    total = {"mn": {}, "pat": {}, "mx": {}, "ineq_fail": 0, "ineq_checked": 0, "path_ineq_fail": 0,
             "path_ineq_checked": 0, "connected": 0}
    level = [0]                                   # the single graph on 1 vertex
    counts = {}
    for n in range(1, a.max_n + 1):
        if n > 1:
            new = set()
            for part in pmap(_extend_chunk, [(c, n) for c in chunks(level, procs * 8)]): new |= part
            level = sorted(new)
        counts[n] = len(level)
        good = counts[n] == A000088[n]; ok &= good
        print(f"[gen] n={n}: {counts[n]} graphs up to isomorphism (A000088: {A000088[n]}) "
              f"{'OK' if good else 'MISMATCH'}  t={time.time()-t0:.1f}s", flush=True)
        for part in pmap(_analyse_chunk, [(c, n) for c in chunks(level, procs * 8)]): merge(total, part)
    report["graph_counts"] = counts
    report["connected_graphs_checked"] = total["connected"]

    print("\n[A] minimum HM among connected graphs of order n with connectivity k")
    print("    type n k | min_found claimed | #minimisers #minimisers_with_claimed_degseq #graphs_with_claimed_degseq")
    rowsA = []
    for key in sorted(total["mn"]):
        tag, n, k = key
        mn, cnt, cntpat = total["mn"][key]
        npat = total["pat"].get(key, 0)
        cl = claimed_min(n, k)
        good = (mn == cl) and (cnt == cntpat == npat) and cnt >= 1
        ok &= good
        rowsA.append({"type": "vertex" if tag == "V" else "edge", "n": n, "k": k, "min_found": mn,
                      "claimed": cl, "minimisers": cnt, "claimed_class_size": npat, "ok": good})
        print(f"    {tag} {n} {k} | {mn} {cl} | {cnt} {cntpat} {npat}  {'OK' if good else 'FAIL'}")
    report["min_problem"] = rowsA
    print(f"    -> {sum(r['ok'] for r in rowsA)}/{len(rowsA)} (type,n,k) cases agree with the claim")

    print("\n[B] inequalities used in the proof, on every enumerated graph")
    print(f"    HM >= 2nk^3 + (6k^2+5k+1)(2m-nk), 1<=k<=delta : {total['ineq_checked']} checks, "
          f"{total['ineq_fail']} failures")
    print(f"    HM >= 58m - 42n + 14p (connected, n>=3)        : {total['path_ineq_checked']} checks, "
          f"{total['path_ineq_fail']} failures")
    ok &= total["ineq_fail"] == 0 and total["path_ineq_fail"] == 0
    report["inequality_checks"] = {"master_checked": total["ineq_checked"], "master_failures": total["ineq_fail"],
                                   "path_checked": total["path_ineq_checked"], "path_failures": total["path_ineq_fail"]}

    # ---- C: Harary graphs
    print(f"\n[C] Harary graphs H_(k,n), 2 <= k < n <= {a.harary_n}: kappa = lambda = k and HM = claimed minimum")
    nC = 0; badC = 0
    for n in range(3, a.harary_n + 1):
        for k in range(2, n):
            adj = harary(k, n); deg = [x.bit_count() for x in adj]
            good = (is_claimed_extremal_degseq(n, k, deg) and kappa_at_least(adj, n, k)
                    and lambda_exact(adj, n) == k and hm_index(adj, n) == claimed_min(n, k))
            nC += 1; badC += 0 if good else 1
            if not good: print(f"    FAIL k={k} n={n}")
    print(f"    {nC} graphs checked, {badC} failures")
    ok &= badC == 0
    report["harary"] = {"max_n": a.harary_n, "checked": nC, "failures": badC}

    # ---- D: random graphs, master inequality
    rng = random.Random(30056); nD = 0; badD = 0
    for _ in range(a.random_trials):
        n = rng.randint(10, 40); pr = rng.random()
        adj = from_edges(n, [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < pr])
        deg = [x.bit_count() for x in adj]; m = sum(deg) // 2; hm = hm_index(adj, n)
        for k in range(1, min(deg) + 1):
            nD += 1
            if hm < 2 * n * k ** 3 + (6 * k * k + 5 * k + 1) * (2 * m - n * k): badD += 1
            if hm < claimed_min(n, k) and k >= 2: badD += 1
    print(f"\n[D] random graphs (10 <= n <= 40): {nD} (graph,k) checks of the master inequality, {badD} failures")
    ok &= badD == 0
    report["random"] = {"checks": nD, "failures": badD}

    # ---- E: paper's maximum theorems (supplementary; discrepancies are reported, not counted as failure)
    print("\n[E] supplementary: maximum theorems of arXiv:2605.00044v1 against exhaustive data")
    disc = []
    spec = [("indep", ub_indep, g_split, "Thm (independence number): SP(n,beta)"),
            ("chrom", ub_chrom, g_turan, "Thm (chromatic number): Turan T(n,r)"),
            ("leaves_all", ub_leaves, g_pineapple, "Thm (p leaves, all graphs): pineapple K_(n,p)"),
            ("leaves_connected", ub_leaves, g_pineapple, "Thm (p leaves, connected graphs): pineapple K_(n,p)"),
            ("kappa", ub_conn, g_conn, "Thm (vertex connectivity): (K_1 u K_(n-k-1)) v K_k"),
            ("lambda", ub_conn, g_conn, "Thm (edge connectivity): (K_1 u K_(n-k-1)) v K_k")]
    for name, ub, build, label in spec:
        nchk = 0; nbad = 0
        for key in sorted(k for k in total["mx"] if k[0] == name):
            _, n, par = key
            if name.startswith("leaves") and par > n - 2: continue      # theorem assumes p <= n-2
            if name in ("kappa", "lambda") and par > n - 1: continue
            if n < 2: continue
            mx, certs = total["mx"][key]
            bound = ub(n, par)
            same = len(certs) == 1 and certs[0] == canon(build(n, par), n)
            nchk += 1
            if not (mx == bound and same):
                nbad += 1
                disc.append({"theorem": name, "n": n, "parameter": par, "true_max": mx, "paper_bound": bound,
                             "bound_holds": mx <= bound, "bound_attained": mx == bound,
                             "maximisers": len(certs), "claimed_graph_is_unique_maximiser": same})
        print(f"    {label}: {nchk} (n,parameter) cases, {nbad} discrepancies")
    for d in disc: print("      discrepancy:", d)
    report["paper_max_theorems_discrepancies"] = disc
    if pool: pool.close(); pool.join()
    report["all_checks_passed"] = bool(ok); report["seconds"] = round(time.time() - t0, 1)
    print(f"\nRESULT: {'ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED'}  ({report['seconds']} s)")
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f: json.dump(report, f, indent=1)
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
