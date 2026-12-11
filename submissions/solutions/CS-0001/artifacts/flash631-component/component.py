"""Exact checks for the 32 distinguished summands of the 48-product scheme."""

import json
from itertools import product
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "aghilliotti-integral-rank48-residual-reduction"
I = np.eye(4, dtype=np.int64)
LINK = [6, 4, 5, 3, 2, 0, 1, 7]
TRI = [tuple(map(int, x)) for x in (
    "000 111 222 444 631 752 243 316 741 324 527 333 607 777 021 654 "
    "174 076 465 102 555 163 432 275 666 760 305 053 210 530 546 417").split()]


def skew(s):
    a, b, c, d, e, f = s
    return np.array([[0,a,b,c], [-a,0,d,e], [-b,-d,0,f], [-c,-e,-f,0]], dtype=np.int64)


BASE = [skew(s) for s in ((1,-1,-1,1,-1,1), (1,-1,-1,1,1,-1), (1,-1,1,1,-1,1))]


def determinant(M):
    n = len(M)
    if n == 1:
        return int(M[0, 0])
    return sum((-1)**j * int(v) * determinant(np.delete(M[1:], j, axis=1))
               for j, v in enumerate(M[0]) if v)


def inverse(M):
    d = determinant(M)
    assert abs(d) == 1
    result = np.array([[d * (-1)**(i+j) * determinant(np.delete(np.delete(M, j, 0), i, 1))
                        for j in range(4)] for i in range(4)])
    assert np.array_equal(M @ result, I)
    return result


def frame(P):
    return np.vstack((I, P)), np.vstack((I, inverse(P).T))[LINK]


def outer(u, v):
    return np.outer(u, v).ravel()


def simple(a, b, c):
    return np.einsum("i,j,k->ijk", a, b, c)


def target():
    T = np.zeros((16, 16, 16), dtype=np.int64)
    for i, j, k in product(range(4), repeat=3):
        T[4*i+j, 4*j+k, 4*i+k] = 1
    return T


def thirty_two(P):
    (a, f), (c, b), (e, d) = map(frame, P)
    for x, z, y in TRI:
        t = (a[x] @ f[z]) * (c[z] @ b[y]) * (e[y] @ d[x])
        assert abs(t) == 1
        yield t*outer(a[x], b[y]), outer(c[z], d[x]), outer(f[z], e[y])


def annihilators(P):
    (a, f), (c, b), (e, d) = map(frame, P)
    return [np.stack([outer(L[i], H[i]) for i in range(8)])
            for L, H in ((f, c), (b, e), (a, d))]


def check_graph():
    A, B = frame(BASE[0])
    G = A @ B.T != 0
    assert len(TRI) == len(set(TRI)) == int(G.sum()) == 32
    assert set(TRI) == {(x,z,y) for x,z,y in product(range(8), repeat=3)
                        if G[x,z] and G[z,y] and G[y,x]}
    assert {(x,z) for x,z,y in TRI} == set(zip(*np.nonzero(G)))
    assert all((z,y,x) in TRI for x,z,y in TRI)
    for z in range(8):
        links = [(x,y) for x,j,y in TRI if j == z]
        assert len(links) == 4
        assert all(G[y,x] == (u == v) for u,(x,_) in enumerate(links)
                   for v,(_,y) in enumerate(links))


def read_point():
    data = json.loads((PRIOR / "residual_8x8x8.json").read_text(encoding="utf-8"))
    E = np.array(data["embeddings"], dtype=np.int64)
    J = np.array(data["projections"], dtype=np.int64)
    assert np.all(J @ E == np.eye(8, dtype=int))
    cov = annihilators(BASE)
    assert not np.any(cov @ E)
    for i, A in enumerate(cov):
        piv = [0,1,2,3,4,5,9,15] if i < 2 else [0,1,2,3,5,6,8,15]
        assert abs(determinant(A[:, piv])) == 1
    F = np.zeros((8, 8, 8), dtype=np.int64)
    for i, j, k, v in data["core_entries"]:
        F[i, j, k] = 4*v
    rows = {}
    for line in (HERE / "omitted.txt").read_text(encoding="ascii").splitlines():
        position, sign, *values = map(int, line.split())
        x, y, z = np.array(values, dtype=np.int64).reshape(3, 8)
        assert abs(sign) == 1 and position not in rows and 1 <= position <= 48
        F -= simple(sign*x, y, z)
        rows[position] = (4, (E[0] @ (sign*x), E[1] @ y, E[2] @ z))
    assert len(rows) == 16 and not np.any(F)
    kept = iter(thirty_two(BASE))
    for i in range(1, 49):
        if i not in rows:
            rows[i] = (1, next(kept))
    assert np.array_equal(sum((4//d)*simple(*t) for d,t in rows.values()), 4*target())
    return [rows[i] for i in range(1, 49)], E


def compare_source(rows, directory):
    import sys
    sys.path.insert(0, str(PRIOR))
    from verify_reduction import read_canonical
    for (den, factors), source in zip(rows, zip(*read_canonical(directory)), strict=True):
        for v, w in zip(factors, source, strict=True):
            j = next(i for i,x in enumerate(v) if x)
            assert w[j] and all(int(x)*w[j] == y*int(v[j]) for x,y in zip(v,w,strict=True))
        idx = [next(i for i,x in enumerate(v) if x) for v in factors]
        i, j, k = idx
        assert int(simple(*factors)[i,j,k]) == den*source[0][i]*source[1][j]*source[2][k]

def packed(v):
    w = v.ravel(order="F") % 3
    return tuple(int.from_bytes(np.packbits(w == s, bitorder="little").tobytes(), "little")
                 for s in (1, 2))


def augmented(rows, E):
    # Omitting the factor 1/4 in the first vector makes no change modulo three.
    for den, vectors in rows:
        assert den % 3 == 1
        for d in range(3):
            others = list(vectors)
            others[d] = np.eye(16, dtype=int)[0]
            a, b = packed(simple(*others))
            for i in range(16):
                yield a << (i * 16**d), b << (i * 16**d)
    for i,j,k in product(range(8), repeat=3):
        yield packed(simple(E[0,:,i], E[1,:,j], E[2,:,k]))


def rank3(columns):
    # Two bit sets mark the entries 1 and 2. Store negative normalized pivots.
    pivots = {}
    for a,b in columns:
        while a | b:
            i = (a | b).bit_length() - 1
            if b >> i:
                a,b = b,a
            if i not in pivots:
                pivots[i] = b,a
                break
            u,v = pivots[i]
            z,w = ~(a | b), ~(u | v)
            a,b = (a & w) | (z & u) | (b & v), (b & w) | (z & v) | (a & u)
    return len(pivots)


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise RuntimeError("Run without optimization")
    check_graph()
    rows, E = read_point()
    print("Checked the triangles, all 4096 entries, and the three embedded spaces.")
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python -B component.py [pinned-data-directory]")
    if len(sys.argv) == 2:
        compare_source(rows, Path(sys.argv[1]))
        print("All 48 individual summands agree with the three pinned source files.")
    rank = rank3(augmented(rows, E))
    assert rank == 2317
    print("Augmented derivative rank modulo three", rank, "quotient rank", rank - 512)
