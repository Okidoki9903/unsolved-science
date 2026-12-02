"""Check that every labelled (k=5, Delta=7) solution printed by the independent C search
(sols57.txt, produced with ALL=1 ./ss 5 7 | grep '^sol') is isomorphic to G12.  Plain backtracking."""
import sys

G12 = [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,7),(1,11),(2,6),(2,8),(3,5),(3,6),(3,9),
       (4,5),(4,8),(5,10),(6,11),(7,9),(8,9),(10,11)]


def adj(E, n):
    A = [set() for _ in range(n)]
    for a, b in E:
        A[a].add(b); A[b].add(a)
    return A


def isomorphic(E1, E2, n):
    A, B = adj(E1, n), adj(E2, n)
    if sorted(map(len, A)) != sorted(map(len, B)):
        return False
    inv = lambda X, v: (len(X[v]), tuple(sorted(len(X[u]) for u in X[v])))
    ia = [inv(A, v) for v in range(n)]
    ib = [inv(B, v) for v in range(n)]
    order = sorted(range(n), key=lambda v: -len(A[v]))
    f, used = {}, set()

    def rec(i):
        if i == n:
            return True
        v = order[i]
        for w in range(n):
            if w in used or ia[v] != ib[w]:
                continue
            if all((u in A[v]) == (f[u] in B[w]) for u in f):
                f[v] = w; used.add(w)
                if rec(i + 1):
                    return True
                del f[v]; used.discard(w)
        return False
    return rec(0)


sols = []
for line in open(sys.argv[1]):
    if line.startswith("sol"):
        E = [tuple(map(int, t.split("-"))) for t in line.split("edges:")[1].split()]
        sols.append(E)
res = [isomorphic(E, G12, 12) for E in sols]
print("labelled solutions read:", len(sols), " isomorphic to G12:", sum(res))
