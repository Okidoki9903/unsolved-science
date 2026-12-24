# Independent re-derivation of branch2's hitting lemma tests.
# test(u,v): exists qubit set Q, |Q|<=u, and subspace V of class space, dim V<=v, such that every weight<=6
# logical word of the sector meets Q or has class in V.
import sys, time
from jlib import *
sys.setrecursionlimit(100000)
def test(words, n, u, v, limit=5*10**7):
    # words: list of (mask, class)
    nodes = 0
    qw = [0]*n  # bitmask over word indices containing qubit q
    for i, (m, c) in enumerate(words):
        for q in range(n):
            if m >> q & 1: qw[q] |= 1 << i
    N = len(words)
    cls = [c for m, c in words]
    def rec(alive, forb, V, dimV, ul):
        # alive: bitmask of words not hit and class not in span V ; forb: qubits that may not be chosen
        nonlocal nodes
        nodes += 1
        if nodes > limit: raise RuntimeError("limit")
        if alive == 0: return True
        # words with no free qubit must go into V; pick the alive word with fewest free qubits
        best = None; bf = 99
        x = alive; cnt = 0
        degmax = 0
        while x:
            i = (x & -x).bit_length() - 1; x &= x - 1; cnt += 1
            f = bin(words[i][0] & ~forb).count("1")
            if f < bf: bf = f; best = i
        # bound: each chosen qubit removes at most D alive words; V of dim v holds at most 2^v-1 classes,
        # span(V) currently holds none of the alive classes; adding (v-dimV) dims adds at most 2^v-2^dimV classes
        if ul > 0:
            degs = sorted((bin(qw[q] & alive).count("1") for q in range(n) if not forb >> q & 1), reverse=True)
            cap = sum(degs[:ul])
        else: cap = 0
        # multiplicity of words per class
        if cnt - cap > maxper * ((1 << v) - (1 << dimV)): return False
        i = best
        # option A: put class i into V
        if dimV < v:
            V2 = dict(V); r = red(V2, cls[i]); V2[r.bit_length() - 1] = r
            al = alive; x = alive
            while x:
                j = (x & -x).bit_length() - 1; x &= x - 1
                if red(V2, cls[j]) == 0: al &= ~(1 << j)
            if rec(al, forb, V2, dimV + 1, ul): return True
        # option B: hit word i by a free qubit
        if ul > 0:
            f = forb; m = words[i][0]
            for q in range(n):
                if m >> q & 1 and not forb >> q & 1:
                    if rec(alive & ~qw[q], f, V, dimV, ul - 1): return True
                    f |= 1 << q
        return False
    from collections import Counter
    maxper = max(Counter(cls).values())
    r = rec((1 << N) - 1, 0, {}, 0, u)
    return r, nodes
if __name__ == "__main__":
    path, tag = sys.argv[1], sys.argv[2]
    HX, HZ, n = load(path)
    K, CZ, CX = classes(HX, HZ, n)
    for spec in sys.argv[3:]:
        lab, u, v = spec.split(","); u = int(u); v = int(v)
        C = CZ if lab == "Z" else CX
        words = [(w, c) for c, ws in C.items() for w in ws]
        t = time.time()
        try:
            r, nd = test(words, n, u, v)
            print(tag, lab, "K", K, "words", len(words), "classes", len(C), "span", rank(list(C)), "u", u, "v", v, "feasible", r, "nodes", nd, "sec %.0f" % (time.time() - t), flush=True)
        except RuntimeError:
            print(tag, lab, u, v, "LIMIT", flush=True)
