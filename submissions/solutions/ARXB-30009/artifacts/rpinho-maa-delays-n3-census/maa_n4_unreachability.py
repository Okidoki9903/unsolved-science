"""ARXB-30009, N = 4 follow-up to maa_delays_n3.py: the Appendix A.3 hypothesis
"unreachability only occurs for m = 1" (arXiv:2410.03976v1) is false at N = 4.

Part 1 (sample, numba): 4,000,000 random 4-variable networks (splitmix64 from fixed seeds). For each network
with exactly one MAA it computes m, d and, for every single-edge delay, whether it fails and whether it is
blocked by unreachability (same definitions as maa_delays_n3.py: a memory copy of an MAA state, unreachable
from the canonical copies, reaches a terminal SCC lying over the trap space).
Part 2 (independent check, plain Python, brute force over all 81 subspaces, BFS reachability, no shared code):
the network 4282468880228148744 (truth tables below) has one MAA with d = 4 and m = 2; all 16 single delays
fail, the delay on x0 -> x1 is blocked by unreachability, and two delays clear it.
Run: python maa_n4_unreachability.py   (about 1 minute; writes results_n4.json)
"""
import numpy as np
from numba import njit, prange, uint64, int64

@njit(cache=True)
def bit(m, x):
    return (m >> uint64(x)) & uint64(1)

@njit(cache=True)
def reach_sets(F, n):
    N = 1 << n
    R = np.zeros(N, dtype=np.uint64)
    for x in range(N):
        R[x] = uint64(1) << uint64(x)
    changed = True
    while changed:
        changed = False
        for x in range(N):
            r = R[x]
            for i in range(n):
                if bit(F[i], x) != uint64((x >> i) & 1):
                    r |= R[x ^ (1 << i)]
            if r != R[x]:
                R[x] = r
                changed = True
    return R

@njit(cache=True)
def trap_closure(F, n, A):
    """Smallest trap space containing the state set A (bitmask). Returns (fixmask, vals, statemask)."""
    N = 1 << n
    # smallest subspace containing A
    and_ = (1 << n) - 1
    or_ = 0
    for x in range(N):
        if bit(A, x):
            and_ &= x
            or_ |= x
    fix = (and_ | (~or_)) & ((1 << n) - 1)
    vals = and_ & fix
    while True:
        S = uint64(0)
        for x in range(N):
            if (x & fix) == vals:
                S |= uint64(1) << uint64(x)
        bad = -1
        for i in range(n):
            if (fix >> i) & 1:
                v = (vals >> i) & 1
                Fi = F[i] & S
                if (v == 1 and Fi != S) or (v == 0 and Fi != uint64(0)):
                    bad = i
                    break
        if bad < 0:
            return fix, vals, S
        fix &= ~(1 << bad)
        vals &= ~(1 << bad)

@njit(cache=True)
def attractors(F, n):
    N = 1 << n
    R = reach_sets(F, n)
    out = np.zeros(N, dtype=np.uint64)
    k = 0
    for x in range(N):
        r = R[x]
        ok = True
        for y in range(N):
            if bit(r, y) and R[y] != r:
                ok = False
                break
        if ok:
            new = True
            for j in range(k):
                if out[j] == r:
                    new = False
                    break
            if new:
                out[k] = r
                k += 1
    return out[:k]

@njit(cache=True)
def count_maa(F, n):
    """Number of motif-avoidant attractors."""
    att = attractors(F, n)
    k = att.shape[0]
    cl = np.zeros(k, dtype=np.uint64)
    for a in range(k):
        cl[a] = trap_closure(F, n, att[a])[2]
    c = 0
    for a in range(k):
        T = cl[a]
        maa = False
        for b in range(k):
            if (att[b] & T) == att[b] and cl[b] != T:   # attractor b inside T with a smaller closure
                maa = True
                break
        if maa:
            c += 1
    return c

@njit(cache=True)
def depends(F, n, i, j):
    N = 1 << n
    for x in range(N):
        if bit(F[i], x) != bit(F[i], x ^ (1 << j)):
            return True
    return False

@njit(cache=True)
def extend(F, n, j, i):
    """Linear extension of edge j -> i. Returns truth tables of the (n+1)-variable network."""
    N2 = 1 << (n + 1)
    G = np.zeros(n + 1, dtype=np.uint64)
    d = n
    lowmask = (1 << n) - 1
    for x in range(N2):
        xl = x & lowmask
        for k in range(n):
            if k == i:
                # read x_d in place of x_j
                y = (xl & ~(1 << j)) | (((x >> d) & 1) << j)
                v = bit(F[k], y)
            else:
                v = bit(F[k], xl)
            if v:
                G[k] |= uint64(1) << uint64(x)
        if (x >> j) & 1:
            G[d] |= uint64(1) << uint64(x)
    return G

@njit(cache=True)
def min_delays(F, n, maxk):
    """Smallest k <= maxk such that extending some k distinct edges leaves no MAA; -1 if none.
    Also returns how many k-subsets work at that k, and the number of edges."""
    ej = np.zeros(n * n, dtype=np.int64)
    ei = np.zeros(n * n, dtype=np.int64)
    m = 0
    for i in range(n):
        for j in range(n):
            if depends(F, n, i, j):
                ej[m] = j
                ei[m] = i
                m += 1
    # k = 1
    good = 0
    for a in range(m):
        G = extend(F, n, ej[a], ei[a])
        if count_maa(G, n + 1) == 0:
            good += 1
    if good > 0:
        return 1, good, m
    if maxk < 2:
        return -1, 0, m
    for a in range(m):
        G1 = extend(F, n, ej[a], ei[a])
        for b in range(a + 1, m):
            G2 = extend(G1, n + 1, ej[b], ei[b])
            if count_maa(G2, n + 2) == 0:
                good += 1
    if good > 0:
        return 2, good, m
    if maxk < 3:
        return -1, 0, m
    for a in range(m):
        G1 = extend(F, n, ej[a], ei[a])
        for b in range(a + 1, m):
            G2 = extend(G1, n + 1, ej[b], ei[b])
            for c in range(b + 1, m):
                G3 = extend(G2, n + 2, ej[c], ei[c])
                if count_maa(G3, n + 3) == 0:
                    good += 1
    if good > 0:
        return 3, good, m
    return -1, 0, m

@njit(cache=True)
def decode3(code):
    F = np.zeros(3, dtype=np.uint64)
    for i in range(3):
        F[i] = uint64((code >> (8 * i)) & 0xFF)
    return F

@njit(parallel=True, cache=True)
def scan3(lo, hi):
    out = np.zeros(hi - lo, dtype=np.int8)
    for t in prange(hi - lo):
        F = decode3(lo + t)
        out[t] = count_maa(F, 3)
    return out

@njit(parallel=True, cache=True)
def delays_all(codes):
    K = np.zeros(len(codes), dtype=np.int8)
    G = np.zeros(len(codes), dtype=np.int16)
    M = np.zeros(len(codes), dtype=np.int8)
    for t in prange(len(codes)):
        k, g, m = min_delays(decode3(codes[t]), 3, 3)
        K[t] = k; G[t] = g; M[t] = m
    return K, G, M

@njit(cache=True)
def conj3(code, perm, flip):
    """Network conjugated by y = phi(x), y_{perm[i]} = x_i ^ flip_i. Returns the new code."""
    F = decode3(code)
    out = 0
    for y in range(8):
        x = 0
        for i in range(3):
            xi = ((y >> perm[i]) & 1) ^ ((flip >> i) & 1)
            x |= xi << i
        for i in range(3):
            v = int(bit(F[i], x)) ^ ((flip >> i) & 1)
            if v:
                out |= 1 << (8 * perm[i] + y)
    return out

@njit(parallel=True, cache=True)
def canon_all(codes, perms):
    out = np.zeros(len(codes), dtype=np.int64)
    for t in prange(len(codes)):
        best = codes[t]
        for p in range(perms.shape[0]):
            for f in range(8):
                c = conj3(codes[t], perms[p], f)
                if c < best:
                    best = c
        out[t] = best
    return out

@njit(cache=True)
def analyze(code):
    """Unreachability analysis (paper, Appendix A.3) for a 3-variable network with exactly one MAA.
    m: minimal disagreement, over MAA states and minimal trap spaces inside the MAA's trap closure,
       counted on the MAA's oscillating nodes only; d: number of oscillating nodes.
    For every single-edge delay j -> i: 'fail' = the canonical copies of the MAA states (delay node equal
    to its parent) cannot reach the lifted trap space; 'blocked' = it fails AND some memory copy of an MAA
    state (delay node different from its parent) that is unreachable from the canonical copies can reach a
    terminal SCC of the extended network lying over the trap space. Returns (m, d, edges, fail, blocked, success)."""
    n = 3
    F = decode3(code)
    att = attractors(F, n)
    k = att.shape[0]
    cl = np.zeros(k, dtype=np.uint64)
    for a in range(k):
        cl[a] = trap_closure(F, n, att[a])[2]
    ia = -1
    for a in range(k):
        for b in range(k):
            if (att[b] & cl[a]) == att[b] and cl[b] != cl[a]:
                ia = a
    if ia < 0:
        return -1, 0, 0, 0, 0, 0
    A = att[ia]; SA = cl[ia]
    # minimal trap spaces inside SA: closures of attractors inside SA that are minimal (no smaller closure inside)
    Tset = uint64(0)
    Tfix = np.zeros(k, dtype=np.int64); Tval = np.zeros(k, dtype=np.int64); nt = 0
    for b in range(k):
        if (att[b] & SA) == att[b] and cl[b] != SA:
            minimal = True
            for c in range(k):
                if (cl[c] & cl[b]) == cl[c] and cl[c] != cl[b] and (att[c] & SA) == att[c]:
                    minimal = False
            if minimal:
                Tset |= cl[b]
                fx, vl, S = trap_closure(F, n, att[b])
                Tfix[nt] = fx; Tval[nt] = vl; nt += 1
    # oscillating nodes of A
    andA = 7; orA = 0
    for x in range(8):
        if bit(A, x):
            andA &= x; orA |= x
    osc = orA & ~andA & 7
    d = 0
    for i in range(3):
        d += (osc >> i) & 1
    m = 99
    for x in range(8):
        if bit(A, x):
            for t in range(nt):
                dis = 0
                for i in range(3):
                    if (osc >> i) & 1 and (Tfix[t] >> i) & 1 and ((x >> i) & 1) != ((Tval[t] >> i) & 1):
                        dis += 1
                if dis < m:
                    m = dis
    nfail = 0; nblk = 0; nsucc = 0; ne = 0
    for i in range(3):
        for j in range(3):
            if not depends(F, n, i, j):
                continue
            ne += 1
            G = extend(F, n, j, i)
            if count_maa(G, 4) == 0:
                nsucc += 1
            R = reach_sets(G, 4)
            # canonical lift of A: bit3 == bit j
            S = uint64(0); Mem = uint64(0); LT = uint64(0)
            for x in range(16):
                xl = x & 7
                if bit(A, xl):
                    if ((x >> 3) & 1) == ((x >> j) & 1):
                        S |= uint64(1) << uint64(x)
                    else:
                        Mem |= uint64(1) << uint64(x)
                if bit(Tset, xl):
                    LT |= uint64(1) << uint64(x)
            Rch = uint64(0)
            for x in range(16):
                if bit(S, x):
                    Rch |= R[x]
            persists = (Rch & LT) == uint64(0)
            if persists:
                nfail += 1
                blk = False
                # terminal-SCC states of G lying over the trap space(s)
                TT = uint64(0)
                for y in range(16):
                    if bit(LT, y):
                        term = True
                        for w in range(16):
                            if bit(R[y], w) and R[w] != R[y]:
                                term = False
                                break
                        if term:
                            TT |= uint64(1) << uint64(y)
                for x in range(16):
                    if bit(Mem, x) and not bit(Rch, x) and (R[x] & TT) != uint64(0):
                        blk = True
                if blk:
                    nblk += 1
    return m, d, ne, nfail, nblk, nsucc

@njit(parallel=True, cache=True)
def unreach_all(codes):
    out = np.zeros((len(codes), 6), dtype=np.int64)
    for t in prange(len(codes)):
        r = analyze(codes[t])
        for q in range(6):
            out[t, q] = r[q]
    return out


@njit(cache=True)
def analyze_n(F, n):
    """General-n version of the A.3 analysis (single MAA networks; n+1 <= 6).
    Returns (n_maa, m, d, edges, fail, blocked, success)."""
    N = 1 << n
    full = (1 << n) - 1
    att = attractors(F, n)
    k = att.shape[0]
    cl = np.zeros(k, dtype=np.uint64)
    for a in range(k):
        cl[a] = trap_closure(F, n, att[a])[2]
    nmaa = 0; ia = -1
    for a in range(k):
        for b in range(k):
            if (att[b] & cl[a]) == att[b] and cl[b] != cl[a]:
                nmaa += 1; ia = a
                break
    if nmaa != 1:
        return nmaa, -1, 0, 0, 0, 0, 0
    A = att[ia]; SA = cl[ia]
    Tset = uint64(0)
    Tfix = np.zeros(k, dtype=np.int64); Tval = np.zeros(k, dtype=np.int64); nt = 0
    for b in range(k):
        if (att[b] & SA) == att[b] and cl[b] != SA:
            minimal = True
            for c in range(k):
                if (cl[c] & cl[b]) == cl[c] and cl[c] != cl[b] and (att[c] & SA) == att[c]:
                    minimal = False
            if minimal:
                Tset |= cl[b]
                fx, vl, S = trap_closure(F, n, att[b])
                Tfix[nt] = fx; Tval[nt] = vl; nt += 1
    andA = full; orA = 0
    for x in range(N):
        if bit(A, x):
            andA &= x; orA |= x
    osc = orA & ~andA & full
    d = 0
    for i in range(n):
        d += (osc >> i) & 1
    m = 99
    for x in range(N):
        if bit(A, x):
            for t in range(nt):
                dis = 0
                for i in range(n):
                    if (osc >> i) & 1 and (Tfix[t] >> i) & 1 and ((x >> i) & 1) != ((Tval[t] >> i) & 1):
                        dis += 1
                if dis < m:
                    m = dis
    n2 = n + 1; N2 = 1 << n2
    nfail = 0; nblk = 0; nsucc = 0; ne = 0
    for i in range(n):
        for j in range(n):
            if not depends(F, n, i, j):
                continue
            ne += 1
            G = extend(F, n, j, i)
            if count_maa(G, n2) == 0:
                nsucc += 1
            R = reach_sets(G, n2)
            S = uint64(0); Mem = uint64(0); LT = uint64(0)
            for x in range(N2):
                xl = x & full
                if bit(A, xl):
                    if ((x >> n) & 1) == ((x >> j) & 1):
                        S |= uint64(1) << uint64(x)
                    else:
                        Mem |= uint64(1) << uint64(x)
                if bit(Tset, xl):
                    LT |= uint64(1) << uint64(x)
            Rch = uint64(0)
            for x in range(N2):
                if bit(S, x):
                    Rch |= R[x]
            if (Rch & LT) == uint64(0):
                nfail += 1
                TT = uint64(0)
                for y in range(N2):
                    if bit(LT, y):
                        term = True
                        for w in range(N2):
                            if bit(R[y], w) and R[w] != R[y]:
                                term = False
                                break
                        if term:
                            TT |= uint64(1) << uint64(y)
                blk = False
                for x in range(N2):
                    if bit(Mem, x) and not bit(Rch, x) and (R[x] & TT) != uint64(0):
                        blk = True
                if blk:
                    nblk += 1
    return nmaa, m, d, ne, nfail, nblk, nsucc

@njit(parallel=True, cache=True)
def sample4(seed, count):
    out = np.zeros((count, 7), dtype=np.int64)
    codes = np.zeros(count, dtype=np.uint64)
    for t in prange(count):
        # splitmix64 per index
        z = np.uint64(seed) + np.uint64(t) * np.uint64(0x9E3779B97F4A7C15)
        z = (z ^ (z >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
        z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
        z = z ^ (z >> np.uint64(31))
        codes[t] = z
        F = np.zeros(4, dtype=np.uint64)
        for i in range(4):
            F[i] = (z >> np.uint64(16 * i)) & np.uint64(0xFFFF)
        if count_maa(F, 4) == 0:
            continue
        r = analyze_n(F, 4)
        for q in range(7):
            out[t, q] = r[q]
    return codes, out


# ---------------- Part 2: independent brute-force check (plain Python) ----------------
import itertools

def _succ(FF, n, x):
    return [x ^ (1 << i) for i in range(n) if ((FF[i] >> x) & 1) != ((x >> i) & 1)]

def _reach(FF, n, srcs):
    seen = set(srcs); st = list(srcs)
    while st:
        x = st.pop()
        for y in _succ(FF, n, x):
            if y not in seen:
                seen.add(y); st.append(y)
    return seen

def _attractors(FF, n):
    R = {x: frozenset(_reach(FF, n, [x])) for x in range(1 << n)}
    return {R[x] for x in R if all(R[y] == R[x] for y in R[x])}

def _states(spec):
    return {x for x in range(1 << len(spec)) if all(v is None or ((x >> i) & 1) == v for i, v in enumerate(spec))}

def _min_traps(FF, n):
    T = []
    for spec in itertools.product((0, 1, None), repeat=n):
        S = _states(spec)
        if all(((FF[i] >> x) & 1) == v for x in S for i, v in enumerate(spec) if v is not None):
            T.append((spec, S))
    return [(s, S) for s, S in T if not any(S2 < S for _, S2 in T)]

def _maas(FF, n):
    mt = _min_traps(FF, n)
    return [A for A in _attractors(FF, n) if not any(A <= S for _, S in mt)], mt

def _extend(FF, n, j, i):
    G = [0] * (n + 1)
    for x in range(1 << (n + 1)):
        xl = x & ((1 << n) - 1)
        for k in range(n):
            y = (xl & ~(1 << j)) | (((x >> n) & 1) << j) if k == i else xl
            if (FF[k] >> y) & 1:
                G[k] |= 1 << x
        if (x >> j) & 1:
            G[n] |= 1 << x
    return G

def independent_check(code):
    n = 4
    F = [(code >> (16 * i)) & 0xFFFF for i in range(n)]
    maa, MT = _maas(F, n)
    assert len(maa) == 1
    A = maa[0]
    osc = [i for i in range(n) if len({(x >> i) & 1 for x in A}) == 2]
    m = min(sum(1 for i in osc if s[i] is not None and ((x >> i) & 1) != s[i]) for x in A for s, _ in MT)
    Tst = set().union(*[S for _, S in MT])
    edges = [(j, i) for i in range(n) for j in range(n)
             if any(((F[i] >> x) & 1) != ((F[i] >> (x ^ (1 << j))) & 1) for x in range(16))]
    fails, blocked = 0, []
    for (j, i) in edges:
        G = _extend(F, n, j, i)
        S = [x for x in range(32) if (x & 15) in A and ((x >> 4) & 1) == ((x >> j) & 1)]
        Mem = [x for x in range(32) if (x & 15) in A and ((x >> 4) & 1) != ((x >> j) & 1)]
        Rch = _reach(G, n + 1, S)
        LT = {x for x in range(32) if (x & 15) in Tst}
        if Rch & LT:
            continue
        fails += 1
        term = set()
        for B in _attractors(G, n + 1):
            if B <= LT:
                term |= B
        blk = [x for x in Mem if x not in Rch and _reach(G, n + 1, [x]) & term]
        if blk:
            blocked.append({"edge": f"x{j} -> x{i}",
                            "unreachable_memory_states_reaching_trap_space":
                                ["".join(str((x >> k) & 1) for k in range(4)) + f"|delay={x >> 4}" for x in blk]})
    clears = lambda G, nn: not _maas(G, nn)[0]
    single_ok = sum(clears(_extend(F, n, *e), n + 1) for e in edges)
    pair_ok = any(clears(_extend(_extend(F, n, *a), n + 1, *b), n + 2) for a, b in itertools.combinations(edges, 2))
    return {"code": code,
            "truth_tables_x0..x15": ["".join(str((F[i] >> x) & 1) for x in range(16)) for i in range(n)],
            "state_format": "bits x0 x1 x2 x3 (x0 first)",
            "minimal_trap_spaces": ["".join("*" if v is None else str(v) for v in s) for s, _ in MT],
            "MAA_states": sorted("".join(str((x >> k) & 1) for k in range(4)) for x in A),
            "d": len(osc), "m": m, "edges": len(edges), "single_delays_failing": fails,
            "single_delays_clearing": single_ok, "blocked": blocked, "some_pair_clears": pair_ok}

def main():
    import json, time
    t0 = time.time()
    agg = {}; hits = 0; hits_need2 = []
    for seed in (12345, 12345 + 10 ** 9):
        codes, out = sample4(seed, 2_000_000)
        nm, m, d, ne, nf, nb, ns = out.T
        s1 = nm == 1
        for mm in np.unique(m[s1]):
            ss = s1 & (m == mm)
            a = agg.setdefault(f"m={int(mm)}", {"networks": 0, "single_delays_failed": 0,
                                                "blocked_by_unreachability": 0, "networks_with_a_block": 0})
            a["networks"] += int(ss.sum()); a["single_delays_failed"] += int(nf[ss].sum())
            a["blocked_by_unreachability"] += int(nb[ss].sum()); a["networks_with_a_block"] += int((ss & (nb > 0)).sum())
        h = np.nonzero(s1 & (m >= 2) & (nb > 0))[0]
        hits += len(h)
        for i in h:
            if ns[i] == 0:      # no single delay clears it
                hits_need2.append(int(codes[i]))
    ex = 4282468880228148744
    chk = independent_check(ex)
    assert chk["m"] == 2 and chk["d"] == 4 and chk["blocked"] and chk["single_delays_clearing"] == 0 and chk["some_pair_clears"]
    res = {"sample": "4,000,000 random 4-variable networks (splitmix64, seeds 12345 and 12345+1e9)",
           "single_MAA_networks_by_m": agg,
           "m>=2_networks_with_a_single_delay_blocked_by_unreachability": hits,
           "of_which_no_single_delay_clears": len(hits_need2),
           "example_independent_check": chk,
           "runtime_seconds": round(time.time() - t0, 1)}
    json.dump(res, open("results_n4.json", "w"), indent=1)
    print(json.dumps(res, indent=1))
    print("PASS: at N = 4 unreachability blocks single delays with m = 2;", hits, "such networks in the sample")
    return 0

if __name__ == "__main__":
    import sys
    sys.exit(main())
