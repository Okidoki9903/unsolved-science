"""Reduce the 27 possible integral frames to three small tensors."""

from itertools import product

from component import (BASE, I, TRI, annihilators, determinant, frame,
                       inverse, read_point, simple, target, thirty_two)
import numpy as np


def signs():
    for a,b,c,d,e in product((-1,1), repeat=5):
        P = np.array([[0,1,1,1], [1,0,1,a], [1,b,0,c], [1,d,e,0]])
        if abs(determinant(P)) == 1 and np.array_equal(abs(inverse(P)), 1-I):
            yield P


CHOICES = tuple(signs())
REPRESENTATIVES = ((0,0,0), (0,2,2), (0,1,2))
# Each row lists three permutations of the eight labels, one per index of TRI.
GENERATORS = (("20136457", "20136457", "20136457"),
              ("10235467", "02134657", "21036547"))


def same_lines(M, N):
    return all(np.array_equal(a, b) or np.array_equal(a, -b) for a,b in zip(M,N,strict=True))


def identify(P, p, q):
    L, H = frame(P)
    X, Y = L[p], H[q]
    first = inverse(X[:4])
    for i, choice in enumerate(CHOICES):
        L1, H1 = frame(choice)
        for tail in product((-1,1), repeat=3):
            U = first * np.array((1, *tail))
            if same_lines(X @ U, L1) and same_lines(Y @ inverse(U).T, H1):
                return i
    raise AssertionError("no integral frame transformation")


def orbits():
    assert len(CHOICES) == 3
    atlas = range(8)
    assert tuple(identify(P, list(atlas), list(atlas)) for P in BASE) == (0,2,2)
    actions = []
    for words in GENERATORS:
        perms = [list(map(int, s)) for s in words]
        assert all(sorted(p) == list(atlas) for p in perms)
        assert {(perms[0][x],perms[1][z],perms[2][y]) for x,z,y in TRI} == set(TRI)
        actions.append([[identify(P, p, perms[(i+1)%3]) for P in CHOICES]
                        for i,p in enumerate(perms)])
    seen = set()
    for seed in REPRESENTATIVES:
        orbit, todo = set(), [seed]
        while todo:
            item = todo.pop()
            if item in orbit:
                continue
            orbit.add(item)
            todo.append(item[1:] + item[:1])
            for act in actions:
                todo.append(tuple(a[b] for a,b in zip(act, item, strict=True)))
        print("representative", seed, "covers", len(orbit), "labelled cases")
        assert not (orbit & seen)
        seen.update(orbit)
    assert seen == set(product(range(3), repeat=3))


PIVOTS = ([0,1,2,3,4,5,9,15], [0,1,2,3,4,5,9,15], [0,1,2,3,5,6,8,15])


def core_of(seed):
    P = [CHOICES[j] for j in seed]
    R = target() - sum(simple(*row) for row in thirty_two(P))
    free, lifts = [], []
    for A, J in zip(annihilators(P), PIVOTS, strict=True):
        K = sorted(set(range(16))-set(J))
        C = A[:, J]
        assert abs(determinant(C)) == 1
        # Solve A[:,J] B = -A[:,K] by integer row operations.
        M = np.column_stack((C, -A[:, K]))
        for i in range(8):
            j = next(j for j in range(i, 8) if abs(M[j,i]) == 1)
            M[[i,j]] = M[[j,i]]
            M[i] *= M[i,i]
            for r in range(8):
                if r != i:
                    M[r] -= M[r,i] * M[i]
        B = np.zeros((16,8), dtype=np.int64)
        B[K] = np.eye(8,dtype=np.int64)
        B[J] = M[:,8:]
        assert not np.any(A @ B)
        free.append(K)
        lifts.append(B)
    F = R[np.ix_(*free)]
    assert np.array_equal(np.einsum("ip,jq,kr,pqr->ijk", *lifts, F, optimize=True), R)
    return F, lifts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    orbits()
    tensors = [core_of(s)[0] for s in REPRESENTATIVES]
    assert all(np.array_equal(t % 2, tensors[0] % 2) for t in tensors)
    # Same binary tensor as the reduction in PR 555, in different coordinates.
    _, E = read_point()
    free = [sorted(set(range(16))-set(J)) for J in PIVOTS]
    assert all(abs(determinant(B[K])) == 1 for B,K in zip(E,free,strict=True))
    old = target() - sum(simple(*t) for t in thirty_two(BASE))
    assert np.array_equal(old[np.ix_(*free)] % 2, tensors[0] % 2)
    print("Verified integral embeddings, projections and common reduction modulo two.")
