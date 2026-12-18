"""Why delta(G) >= 2 is essential: without it the open cases become trivial.

Builds
  * cor(K5), cor(K7)  (corona: K_n plus a pendant leaf at each vertex)
  * the Wang-Xu-Yang-Wang (arXiv:1103.2415) 3-gt-critical graphs G_{4m} (Delta=4m-3)
    and G_{4m+2} (Delta=4m-1) for m=3, i.e. Delta = 9 and Delta = 11, delta >= 2
  * disjoint unions with K2 components
and checks them with verify2.check_critical (leaves allowed, connectivity not required).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify2 as V


def corona_complete(n):
    E = [(i, j) for i in range(n) for j in range(i + 1, n)] + [(i, n + i) for i in range(n)]
    return E


def wxyw_4m2(m):
    # Definition 2.1: x=0, y=1, z=2, y_i = 2+i (1..2m-1), z_j = 2+(2m-1)+j (1..2m)
    x, y, z = 0, 1, 2
    Y = lambda i: 2 + i
    Z = lambda j: 2 + (2 * m - 1) + j
    E = set()
    E.add((y, z))
    for i in range(1, 2 * m):
        E |= {(x, Y(i)), (y, Y(i))}
        t = 1 + (i + m - 2) % (2 * m - 1)
        if t != i:
            E.add(tuple(sorted((Y(i), Y(t)))))
        for j in range(1, 2 * m + 1):
            if j != i and j != i + 1:
                E.add((Y(i), Z(j)))
    for j in range(1, 2 * m + 1):
        E |= {(x, Z(j)), (z, Z(j))}
        for jj in range(j + 1, 2 * m + 1):
            if jj != j + m:
                E.add((Z(j), Z(jj)))
    return sorted(E)


def wxyw_4m(m):
    # Definition 2.2: y_i (1..2m-2), z_j (1..2m-1)
    x, y, z = 0, 1, 2
    Y = lambda i: 2 + i
    Z = lambda j: 2 + (2 * m - 2) + j
    E = set()
    E.add((y, z))
    for i in range(1, 2 * m - 1):
        E |= {(x, Y(i)), (y, Y(i))}
        for ii in range(i + 1, 2 * m - 1):
            if ii != i + m - 1:
                E.add((Y(i), Y(ii)))
        for j in range(1, 2 * m):
            if j != i and j != i + 1:
                E.add((Y(i), Z(j)))
    for j in range(1, 2 * m):
        E |= {(x, Z(j)), (z, Z(j))}
        t = 1 + (j + m - 2) % (2 * m - 1)
        if t != j:
            E.add(tuple(sorted((Z(j), Z(t)))))
    E.add((Y(1), Z(2)))
    return sorted(E)


def plus_K2(E, copies=1):
    n = max(max(e) for e in E) + 1
    E = list(E)
    for c in range(copies):
        E.append((n + 2 * c, n + 2 * c + 1))
    return E


def run(name, E, k, delta2):
    G = V.from_edges(E, name)
    ok, rep = V.check_critical(G, k, require_delta2=delta2, verbose=False, lemma9=False,
                               require_connected=delta2)
    print("%-48s k=%d n=%2d Delta=%2d delta=%d connected=%s gamma_t=%s : %s"
          % (name, k, rep["n"], rep["Delta"], rep["delta"], rep["connected"], rep["gamma_t"],
             "PASS" if ok else "FAIL " + str(rep.get("reasons", ""))))
    return ok


allok = True
W12 = wxyw_4m(3)     # Delta = 9, order 12
W14 = wxyw_4m2(3)    # Delta = 11, order 14
allok &= run("WXYW G_12 (3-critical, Delta=9)", W12, 3, True)
allok &= run("WXYW G_14 (3-critical, Delta=11)", W14, 3, True)
print("-- leaves allowed, connectivity not required (the literal GHHM definition):")
allok &= run("cor(K5)                      -> (k,Delta)=(5,5)", corona_complete(5), 5, False)
allok &= run("cor(K7)                      -> (k,Delta)=(7,7)", corona_complete(7), 7, False)
allok &= run("WXYW G_12 + K2               -> (k,Delta)=(5,9)", plus_K2(W12, 1), 5, False)
allok &= run("WXYW G_14 + 2K2              -> (k,Delta)=(7,11)", plus_K2(W14, 2), 7, False)
allok &= run("C5 + K2  (contradicts Sohn Thm 2(1) w/o delta>=2)", plus_K2(V.cycle(5).edges if hasattr(V.cycle(5), 'edges') else [(i, (i + 1) % 5) for i in range(5)], 1), 5, False)
print("ALL TRIVIAL-CASE CHECKS PASSED" if allok else "SOME CHECK FAILED")
