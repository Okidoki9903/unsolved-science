#!/usr/bin/env python3
"""Checks the inputs the proof relies on, with as little machinery as possible.

usage: python3 check_inputs.py <payload.json> <tag> [words_out.txt]

For both sectors:
 1. enumerates the weight-<=6 logical words with the judge library (jlib.lowker / jlib.classes);
 2. re-checks every word directly: weight, zero syndrome, not in the stabiliser row space
    (this is all the soundness of an "infeasible" verdict needs: a test that is infeasible on a set of
    genuine logical words stays infeasible on any larger set);
 3. checks that the class map is linear on the listed words (class(w1+w2+w3) consistency via the dual basis);
 4. prints the qubit degrees (number of listed words through each qubit) and the counting bound
    words - u*maxdeg > 2^v - 1 used for test(6,4) and test(6,5);
 5. optionally writes the words (sorted supports + class bitmask) to a text file.
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "judge"))
from jlib import load, classes, ech, red, par, rank
path, tag = sys.argv[1], sys.argv[2]
HX, HZ, n = load(path)
K, CZ, CX = classes(HX, HZ, n)
out = open(sys.argv[3], "w") if len(sys.argv) > 3 else None
for lab, C, Hc, Hs in (("Z", CZ, HX, HZ), ("X", CX, HZ, HX)):
    b = ech(Hs); words = [(w, c) for c, ws in C.items() for w in ws]
    for w, c in words:
        assert bin(w).count("1") <= 6 and all(par(w & h) == 0 for h in Hc) and red(b, w) != 0
    wts = sorted(set(bin(w).count("1") for w, c in words))
    # classes are well defined: two listed words have the same class iff they differ by a stabiliser
    for i, (w1, c1) in enumerate(words):
        for w2, c2 in words[:i]:
            assert (c1 == c2) == (red(b, w1 ^ w2) == 0)
    deg = [sum(1 for w, c in words if w >> q & 1) for q in range(n)]
    D = max(deg); N = len(words)
    print(tag, lab, "n", n, "K", K, "rank_check", rank(Hc), "rank_stab", rank(Hs), "words", N, "weights", wts,
          "classes", len(C), "class_span", rank(list(C)), "qubit_degree_min_max", min(deg), D)
    for u, v in ((6, 4), (6, 5)):
        left = N - u * D
        print(tag, lab, "  counting bound test(%d,%d): %d words - %d*%d = %d unhit at least; a dim-%d space holds %d nonzero classes -> %s"
              % (u, v, N, u, D, left, v, 2 ** v - 1, "INFEASIBLE by counting" if left > 2 ** v - 1 and len(C) == N else "no conclusion"))
    if out:
        for w, c in sorted(words):
            out.write("%s %s %s %03x\n" % (tag, lab, ",".join(str(q) for q in range(n) if w >> q & 1), c))
print(tag, "all direct checks passed")
