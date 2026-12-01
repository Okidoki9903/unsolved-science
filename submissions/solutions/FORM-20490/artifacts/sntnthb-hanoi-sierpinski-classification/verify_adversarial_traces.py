#!/usr/bin/env python3
"""Adversarial trace verifier for FORM-20490 (Hanoi / Sierpinski graphs).

Independent brute-force cross-checks of every computational claim formalised in Proof.lean.
Standard library only. Exit code 0 iff every criterion passes.
States are tuples s[0..n-1]; s[0] = smallest disc.
"""
import itertools, json, pathlib, re, sys

def states(p, n):
    return list(itertools.product(range(p), repeat=n))

def hanoi_adj(u, v):
    diff = [i for i in range(len(u)) if u[i] != v[i]]
    if len(diff) != 1:
        return False
    d = diff[0]
    return all(u[j] != u[d] and u[j] != v[d] for j in range(d))

def sier_adj(u, v):
    n = len(u)
    for h in range(n):
        if u[h] != v[h] and all(u[i] == v[i] for i in range(h + 1, n)) and \
           all(u[j] == v[h] and v[j] == u[h] for j in range(h)):
            return True
    return False

def closed_nbhds(p, n, adj):
    V = states(p, n)
    idx = {s: i for i, s in enumerate(V)}
    N = [frozenset([i] + [idx[w] for w in V if adj(V[i], w)]) for i in range(len(V))]
    return V, N

def has_perfect_code(p, n, adj):
    V, N = closed_nbhds(p, n, adj)
    covered = [False] * len(V)
    def search():
        try:
            v = covered.index(False)
        except ValueError:
            return True
        for c in N[v]:  # codeword c must cover v; N symmetric
            if all(not covered[w] for w in N[c]):
                for w in N[c]: covered[w] = True
                if search(): return True
                for w in N[c]: covered[w] = False
        return False
    return search()

def is_perfect(code, p, n, adj):
    V, N = closed_nbhds(p, n, adj)
    idx = {s: i for i, s in enumerate(V)}
    C = {idx[c] for c in code}
    return all(len(N[v] & C) == 1 for v in range(len(V)))

def sier_code(p, n, z=0):
    def scan(u):
        s = None if n % 2 == 0 else z
        for x in reversed(u):  # largest disc first
            s = x if s is None else (None if x == s else s)
        return s
    return [u for u in states(p, n) if scan(u) is None]

def dominates(L, p, n, adj):
    V, N = closed_nbhds(p, n, adj)
    idx = {s: i for i, s in enumerate(V)}
    cov = set()
    for c in L: cov |= N[idx[c]]
    return len(cov) == len(V)

def addm(k, i, j): return i + j if i + j < k else i + j - k
def sv(x): return 1 if x == 0 else 0

def two_block_triples(p):
    k = p // 2; e = p - 2 * k
    T = []
    T += [(k + addm(k, i, j), i, j) for i in range(k) for j in range(k)]
    T += [(addm(k, i, j), k + i, k + j) for i in range(k) for j in range(k)]
    T += [(x, x, sv(x)) for x in range(p)]
    T += [(x, sv(x), x) for x in range(p)]
    T += [(k + addm(k, i, i), i, sv(i)) for i in range(k)]
    T += [(addm(k, i, i), k + i, k + sv(i)) for i in range(k)]
    T += [(0, 2 * k + r, c) for r in range(e) for c in range(p)]
    T += [(0, c, 2 * k + r) for r in range(e) for c in range(p)]
    T += [(2 * k + r, b, sv(b)) for r in range(e) for b in range(p)]
    return T

def F(p):
    k = p // 2
    return 2 * k * k + 2 * p + 2 * k + 3 * ((p - 2 * k) * p)

def main():
    res = {}
    # 1. Hanoi perfect-code classification on small instances.
    hc = {}
    for p in range(1, 6):
        for n in range(1, 4):
            if p ** n > 130: continue
            got = has_perfect_code(p, n, hanoi_adj)
            hc[f"{p},{n}"] = got == (p <= 3 or n <= 2)
    res["hanoi_perfect_code_iff"] = all(hc.values())
    # 2. Sierpinski explicit code sierCode is perfect.
    sc = {}
    for p in range(1, 6):
        for n in range(1, 5):
            if p ** n > 700: continue
            sc[f"{p},{n}"] = is_perfect(sier_code(p, n), p, n, sier_adj)
    res["sierpinski_sierCode_perfect"] = all(sc.values())
    # 3. gamma(H_p^2) = p (extremes dominate; no smaller dominating set).
    g2 = {}
    for p in range(1, 6):
        ext = [(a, a) for a in range(p)]
        ok = dominates(ext, p, 2, hanoi_adj)
        V = states(p, 2)
        ok = ok and not any(dominates(list(S), p, 2, hanoi_adj)
                            for S in itertools.combinations(V, p - 1)) if p > 1 else ok
        g2[p] = ok
    res["domination_H2_exact"] = all(g2.values())
    # 4. Two-block list dominates H_p^3 and has length F(p).
    tb = {}
    for p in range(4, 17):
        T = two_block_triples(p)
        tb[p] = len(T) == F(p) and all(max(t) < p for t in T) and dominates(T, p, 3, hanoi_adj)
    res["two_block_dominates_H3"] = all(tb.values())
    # 5. Size inequality (p+1)F(p) < p^3 for p in {8,10} and all 12 <= p <= 500; fails at 9, 11.
    res["size_inequality"] = all((p + 1) * F(p) < p ** 3 for p in [8, 10] + list(range(12, 501))) \
        and not ((9 + 1) * F(9) < 9 ** 3) and not ((11 + 1) * F(11) < 11 ** 3)
    # 6. Sierpinski sphere-packing bound against the perfect code sizes.
    res["sierpinski_lower_bound_consistent"] = all(
        p ** n <= len(sier_code(p, n)) * (p + 1) for p in range(1, 6) for n in range(1, 5) if p ** n <= 700)
    # 7. Static audit of Proof.lean.
    src = pathlib.Path(__file__).with_name("Proof.lean").read_text(encoding="utf-8")
    body = re.sub(r"/-.*?-/", "", src, flags=re.S)
    body = re.sub(r"--[^\n]*", "", body)
    bad = [t for t in ["sorry", "admit", "axiom", "native_decide", "implemented_by", "extern",
                       "unsafe", "debug.skipKernelTC", "import "] if re.search(r"\b" + re.escape(t.strip()) + r"\b", body)]
    res["proof_static_audit"] = not bad
    for name in ["exists_perfectCode_hanoi_iff", "no_perfectCode_hanoi_of_ge_four_ge_three",
                 "exists_perfectCode_sierpinski", "perfectCode_dichotomy_hanoi_vs_sierpinski",
                 "sierpinski_dom_lower_bound", "domination_H2_exact", "hanoi_H3_two_block_dom",
                 "twoBlockDom_isDom", "domination_strict_separation_all_p_ge_twelve",
                 "domination_strict_separation_p8", "domination_strict_separation_p10"]:
        res["proof_static_audit"] = res["proof_static_audit"] and f"theorem {name}" in body
    out = {"criteria": res, "details": {"hanoi": hc, "sierpinski": sc, "gamma_H2": g2, "two_block": tb},
           "forbidden_tokens_found": bad, "all_criteria_passed": all(res.values())}
    print(json.dumps(out, indent=2, default=str))
    return 0 if out["all_criteria_passed"] else 1

if __name__ == "__main__":
    sys.exit(main())
