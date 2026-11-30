"""Exhaustive census of motif-avoidant attractors (MAAs) in asynchronous Boolean networks
and of the minimum number of linear edge extensions (delays) that removes them.

Definitions (Pastva, Park, Huvar, Rozum, Albert, arXiv:2410.03976):
- n Boolean variables; f_i given as a truth table. State x in {0,1}^n is an integer, bit i = x_i.
  F[i] is a bitmask over the 2^n states: bit x of F[i] is f_i(x).
- Asynchronous dynamics: x -> x with bit i flipped whenever f_i(x) != x_i.
- Attractor: terminal strongly connected component of that state transition graph.
- Trap space: subspace (some variables fixed) closed under the dynamics, i.e. for every fixed
  variable i with value v, f_i(x) = v for every x in the subspace. Minimal trap space: inclusion-minimal.
- MAA: attractor not contained in any minimal trap space.
- Linear extension (delay) of an edge j -> i: add a variable d with f_d(x) = x_j and let f_i read
  x_d instead of x_j. Self-edges i -> i are allowed (f_d = x_i, f_i reads x_d).
A network is "cleared" by a set of extended edges if the extended network has no MAA at all.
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


def tt(n, fn):
    m = 0
    for x in range(1 << n):
        if fn(*[(x >> k) & 1 for k in range(n)]):
            m |= 1 << x
    return m

def net(n, fns):
    return np.array([tt(n, f) for f in fns], dtype=np.uint64)

def validate():
    """Reproduce the paper's worked examples (arXiv:2410.03976v1, Sections 3-7)."""
    rows = {}
    E2 = net(2, [lambda A, B: (not A and not B) or (A and B)] * 2)
    rows["Example 2"] = (count_maa(E2, 2), min_delays(E2, 2, 3))
    n2 = sum(count_maa(np.array([a, b], dtype=np.uint64), 2) > 0 for a in range(16) for b in range(16))
    E3 = net(3, [lambda A, B, C: (not A and not B) or C] * 2 + [lambda A, B, C: A and B])
    rows["Example 3"] = (count_maa(E3, 3), min_delays(E3, 3, 3))
    E4 = net(3, [lambda A, B, C: (not C) or (A and B), lambda A, B, C: (not A) or (B and C),
                 lambda A, B, C: (not B) or (A and C)])
    rows["Example 4"] = (count_maa(E4, 3), min_delays(E4, 3, 3))
    E5 = net(3, [lambda A, B, C: (not A and not B and not C) or (A and C) or (A and B),
                 lambda A, B, C: (A and not B and not C) or (A and B and C) or (not A and B and not C),
                 lambda A, B, C: (B and C) or (not A and B)])
    rows["Example 5"] = (count_maa(E5, 3), min_delays(E5, 3, 3))
    E6 = net(3, [lambda A, B, C: (not A and B and not C) or (A and not B) or (A and C),
                 lambda A, B, C: (not A and B and not C) or (A and not B) or (not B and C) or (A and C),
                 lambda A, B, C: (not A and not B and not C) or (B and C) or (A and C)])
    rows["Example 6"] = (count_maa(E6, 3), min_delays(E6, 3, 3))
    star = lambda *x: all(v == 0 for v in x) or all(v == 1 for v in x)
    S3 = net(3, [star] * 3)
    rows["Example 10, N=3 (star)"] = (count_maa(S3, 3), min_delays(S3, 3, 3))
    # Paper: Ex2 any of its 4 edges; Ex3 any of 4 edges; Ex4 any of the 3 self-edges only;
    # Ex5 only A->C; Ex6 has two MAAs; star N=3 needs exactly 2 delays.
    expect = {"Example 2": (1, 1, 4), "Example 3": (1, 1, 4), "Example 4": (1, 1, 3),
              "Example 5": (1, 1, 1), "Example 6": (2, None, None), "Example 10, N=3 (star)": (1, 2, None)}
    for k, (maa, (kk, good, m)) in rows.items():
        e = expect[k]
        assert maa == e[0], (k, maa)
        if e[1] is not None:
            assert kk == e[1], (k, kk)
        if e[2] is not None:
            assert good == e[2], (k, good)
    assert n2 == 4   # the paper's "sole" 2-variable MAA network, up to the 4 parity changes
    # Example 4 (Appendix A.3, Fig. A1): 6 of 9 single delays fail, 3 of them blocked by unreachability
    # (C->A and its rotations); the 3 self-edges clear it. m = 1, d = 3.
    code4 = int(E4[0]) | (int(E4[1]) << 8) | (int(E4[2]) << 16)
    assert tuple(int(v) for v in analyze(code4)) == (1, 3, 9, 6, 3, 3)
    return {k: {"maa": int(v[0]), "min_delays": int(v[1][0]), "working_edge_sets": int(v[1][1]),
                "edges": int(v[1][2])} for k, v in rows.items()} | {"two_variable_networks_with_MAA": int(n2)}

def main():
    import json, itertools, time
    t0 = time.time()
    out = {"validation_against_paper_examples": validate()}
    TOT = 1 << 24
    cnt = np.zeros(TOT, dtype=np.int8)
    step = 1 << 20
    for lo in range(0, TOT, step):
        cnt[lo:lo + step] = scan3(lo, lo + step)
    idx = np.nonzero(cnt)[0].astype(np.int64)
    out["three_variable_networks_total"] = TOT
    out["three_variable_networks_with_MAA"] = int(len(idx))
    out["by_number_of_MAAs"] = {str(k): int(v) for k, v in enumerate(np.bincount(cnt[idx])) if v}
    K, G, M = delays_all(idx)
    assert (K > 0).all(), "some network not cleared by <= 3 delays"
    out["min_delays_distribution"] = {str(k): int((K == k).sum()) for k in (1, 2, 3)}
    out["min_delays_by_number_of_MAAs"] = {str(a): {str(k): int(((K == k) & (cnt[idx] == a)).sum()) for k in (1, 2, 3)}
                                            for a in (1, 2)}
    out["max_min_delays_N3"] = int(K.max())
    perms = np.array(list(itertools.permutations(range(3))), dtype=np.int64)
    can = canon_all(idx, perms)
    cls, inv = np.unique(can, return_inverse=True)
    # min_delays must be constant on each symmetry class (consistency check)
    kmin = np.full(len(cls), 99); kmax = np.full(len(cls), -1)
    np.minimum.at(kmin, inv, K); np.maximum.at(kmax, inv, K)
    assert (kmin == kmax).all()
    out["symmetry"] = "48 = 3! variable permutations x 2^3 parity changes"
    out["classes_with_MAA"] = int(len(cls))
    out["classes_by_min_delays"] = {str(k): int((kmin == k).sum()) for k in (1, 2, 3)}
    two = cls[kmin == 2]
    single = [int(c) for c in two if count_maa(decode3(c), 3) == 1]
    out["classes_needing_2_delays_with_a_single_MAA"] = len(single)
    def show(c):
        F = decode3(c)
        return ["".join(str(int(bit(F[i], x))) for x in range(8)) for i in range(3)]
    out["example_truth_tables_needing_2_delays"] = {
        "format": "f_i(x) for x = 0..7, bit k of x = variable k",
        "single_MAA": [show(c) for c in single[:5]]}
    # Appendix A.3: does unreachability only block elimination when m = 1?
    single = idx[cnt[idx] == 1]
    Ks = K[cnt[idx] == 1]
    U = unreach_all(single)
    m_, d_, ne_, nf_, nb_, ns_ = U.T
    assert ((nf_ + ns_) == ne_).all()          # every single delay either fails or clears the network
    ua = {}
    for dd in (2, 3):
        for mm in (0, 1, 2):
            s = (d_ == dd) & (m_ == mm)
            if s.sum():
                ua[f"d={dd},m={mm}"] = {"networks": int(s.sum()),
                                        "need_1_delay": int(((Ks == 1) & s).sum()),
                                        "need_2_delays": int(((Ks == 2) & s).sum()),
                                        "single_delays_failed": int(nf_[s].sum()),
                                        "single_delays_blocked_by_unreachability": int(nb_[s].sum()),
                                        "networks_with_a_blocked_single_delay": int((nb_[s] > 0).sum()),
                                        "need_2_and_some_single_delay_blocked": int(((Ks == 2) & (nb_ > 0) & s).sum())}
    # paper's theorem check: N = d and m = 1 => one delay suffices
    assert ua["d=3,m=1"]["need_2_delays"] == 0
    assert ua["d=3,m=2"]["single_delays_blocked_by_unreachability"] == 0
    out["unreachability_single_MAA_networks"] = ua
    ex = 1197630   # A=1 fixed, B, C oscillate; MAA {100,110,101}; trap space 000; m = 0
    Fx = decode3(ex)
    assert count_maa(Fx, 3) == 1 and min_delays(Fx, 3, 3)[0] == 2 and analyze(ex)[4] >= 1
    out["example_m0_self_edge_blocked"] = {
        "truth_tables": show(ex),
        "A": "(A & ~B) | (B & ~C) | (C & ~B)", "B": "(B & ~A) | (A & ~B & ~C)", "C": "(A & ~B & ~C) | (C & ~A & ~B)",
        "MAA_states_ABC": ["100", "110", "101"], "trap_space": "000", "m": 0, "d": 2, "min_delays": 2,
        "note": "Delay on the self-edge A->A: memory states with delay = 0 over the MAA reach 000, but A is constant (1) on the MAA, so the delay node never holds 0 there and these states are unreachable. Every single delay fails; 2 delays clear it."}
    out["runtime_seconds"] = round(time.time() - t0, 1)
    with open("results.json", "w") as fh:
        json.dump(out, fh, indent=1)
    print(json.dumps(out, indent=1))
    print("PASS: every 3-variable network with a motif-avoidant attractor is cleared by at most",
          out["max_min_delays_N3"], "linear edge extensions")
    print("PASS: unreachability never blocks a single delay when m = 2; it does when m = 0 (d = 2),",
          "and there it is why", ua["d=2,m=0"]["need_2_and_some_single_delay_blocked"], "networks need 2 delays")
    return 0

if __name__ == "__main__":
    import sys
    sys.exit(main())
