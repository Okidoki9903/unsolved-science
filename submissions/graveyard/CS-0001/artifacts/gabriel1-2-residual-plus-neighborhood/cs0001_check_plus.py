#!/usr/bin/env python3
"""Exhaustive barrier for one-step plus-flips on the 8x8x8 residual.

The residual is the explicit tensor F in
submissions/solutions/CS-0001/artifacts/aghilliotti-integral-rank48-residual-reduction/.
An integral rank-16 decomposition of F would complete the 32 integral canonical
summands to an integral 4x4 scheme of rank 48. This script uses only the
standard library. It checks:

1. The supplied 17-term integer scheme equals F.
2. Those 17 tensors are linearly independent over GF(2), so no subset cancels.
3. No two factors are proportional over GF(2), GF(3), or GF(5): the scheme is
   an isolated vertex of the flip graph over each of those fields.
4. Every one-step plus transition over GF(2) (split one factor so it matches
   another term, then flip that pair: 17*16*3*2 = 1632 of them) reduces to
   rank 18, and every flip of each such intermediate reduces only to rank 17
   or 18. Every reduced scheme is re-checked against F over GF(2).
"""
from __future__ import annotations

import json
import sys
from collections import defaultdict
from pathlib import Path

N = 8
ROOT = Path(__file__).resolve()
while not (ROOT / "tools" / "unsolved.py").is_file() and ROOT != ROOT.parent:
    ROOT = ROOT.parent
DATA = (
    ROOT
    / "submissions"
    / "solutions"
    / "CS-0001"
    / "artifacts"
    / "aghilliotti-integral-rank48-residual-reduction"
)


def load():
    core = json.loads((DATA / "residual_8x8x8.json").read_text(encoding="utf-8"))["core_entries"]
    terms = json.loads((DATA / "integer17.json").read_text(encoding="utf-8"))
    T = [[[0] * N for _ in range(N)] for _ in range(N)]
    for a, b, c, v in core:
        T[a][b][c] = int(v)
    return T, terms


def integer_ok(T, terms):
    bad = 0
    for a in range(N):
        for b in range(N):
            for c in range(N):
                s = sum(u[a] * v[b] * w[c] for u, v, w in terms)
                if s != T[a][b][c]:
                    bad += 1
    return bad == 0


def bits(xs):
    m = 0
    for i, x in enumerate(xs):
        if abs(int(x)) % 2:
            m |= 1 << i
    return m


def scheme_mask(terms):
    acc = 0
    for u, v, w in terms:
        uu = u
        while uu:
            a = (uu & -uu).bit_length() - 1
            uu &= uu - 1
            vv = v
            while vv:
                b = (vv & -vv).bit_length() - 1
                vv &= vv - 1
                ww = w
                while ww:
                    c = (ww & -ww).bit_length() - 1
                    ww &= ww - 1
                    acc ^= 1 << ((a * N + b) * N + c)
    return acc


def target_mask(T):
    acc = 0
    for a in range(N):
        for b in range(N):
            for c in range(N):
                if T[a][b][c] % 2:
                    acc |= 1 << ((a * N + b) * N + c)
    return acc


def term_masks(terms):
    out = []
    for u, v, w in terms:
        mask = 0
        for a in range(N):
            if (u >> a) & 1 == 0:
                continue
            for b in range(N):
                if (v >> b) & 1 == 0:
                    continue
                for c in range(N):
                    if (w >> c) & 1:
                        mask |= 1 << ((a * N + b) * N + c)
        out.append(mask)
    return out


def gf2_rank(vecs):
    A = vecs[:]
    rank = 0
    for bit in range(N ** 3):
        sel = None
        for i in range(rank, len(A)):
            if (A[i] >> bit) & 1:
                sel = i
                break
        if sel is None:
            continue
        A[rank], A[sel] = A[sel], A[rank]
        piv = A[rank]
        for i in range(len(A)):
            if i != rank and ((A[i] >> bit) & 1):
                A[i] ^= piv
        rank += 1
    return rank


def proportional(p, a, b):
    if all(x % p == 0 for x in a) or all(x % p == 0 for x in b):
        return False
    for s in range(1, p):
        if all((s * x - y) % p == 0 for x, y in zip(a, b)):
            return True
    return False


def proportional_pairs(terms, p):
    count = 0
    n = len(terms)
    for mode in range(3):
        for i in range(n):
            for j in range(i + 1, n):
                if proportional(p, terms[i][mode], terms[j][mode]):
                    count += 1
    return count


def bitmask_pairs(mod2):
    """Over GF(2) the only nonzero scalar is 1, so proportional means equal."""
    count = 0
    n = len(mod2)
    for mode in range(3):
        for i in range(n):
            vi = mod2[i][mode]
            if vi == 0:
                continue
            for j in range(i + 1, n):
                if mod2[j][mode] == vi:
                    count += 1
    return count


def mat_from_pairs(pairs):
    rows = [0] * N
    for b, c in pairs:
        bb = b
        while bb:
            i = (bb & -bb).bit_length() - 1
            rows[i] ^= c
            bb &= bb - 1
    return rows


def factor_rows(rows):
    R = rows[:]
    E = [1 << i for i in range(N)]
    used = [False] * N
    for col in range(N):
        sel = None
        for i in range(N):
            if not used[i] and ((R[i] >> col) & 1):
                sel = i
                break
        if sel is None:
            continue
        used[sel] = True
        for i in range(N):
            if i != sel and ((R[i] >> col) & 1):
                R[i] ^= R[sel]
                E[i] ^= E[sel]
    A = E[:]
    Inv = [1 << i for i in range(N)]
    for col in range(N):
        sel = None
        for i in range(col, N):
            if (A[i] >> col) & 1:
                sel = i
                break
        if sel is None:
            raise RuntimeError("row operations were singular")
        if sel != col:
            A[col], A[sel] = A[sel], A[col]
            Inv[col], Inv[sel] = Inv[sel], Inv[col]
        for i in range(N):
            if i != col and ((A[i] >> col) & 1):
                A[i] ^= A[col]
                Inv[i] ^= Inv[col]
    factors = []
    for j in range(N):
        if R[j] == 0:
            continue
        u = 0
        for i in range(N):
            if (Inv[i] >> j) & 1:
                u |= 1 << i
        factors.append((u, R[j]))
    if mat_from_pairs(factors) != list(rows):
        raise RuntimeError("factorization did not rebuild the matrix")
    return factors


def full_reduce(terms):
    terms = {t for t in terms if t[0] and t[1] and t[2]}
    changed = True
    while changed:
        changed = False
        for mode in range(3):
            groups = defaultdict(list)
            for t in terms:
                groups[t[mode]].append(t)
            new = []
            others = [i for i in range(3) if i != mode]
            for key, grp in groups.items():
                if len(grp) == 1:
                    new.append(grp[0])
                    continue
                pairs = [(t[others[0]], t[others[1]]) for t in grp]
                fac = factor_rows(mat_from_pairs(pairs))
                if len(fac) < len(grp):
                    changed = True
                    for u, v in fac:
                        if u == 0 or v == 0:
                            continue
                        trip = [0, 0, 0]
                        trip[mode] = key
                        trip[others[0]] = u
                        trip[others[1]] = v
                        new.append(tuple(trip))
                else:
                    new.extend(grp)
            acc = set()
            for t in new:
                if not all(t):
                    continue
                if t in acc:
                    acc.remove(t)
                else:
                    acc.add(t)
            terms = acc
    return terms


def plus_neighbors(terms):
    terms = list(terms)
    n = len(terms)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            for mode in range(3):
                others = [k for k in range(3) if k != mode]
                ti0, tj0 = terms[i], terms[j]
                for kind in (0, 1):
                    ti = list(ti0)
                    tj = list(tj0)
                    extra = list(ti0)
                    extra[mode] = tj0[mode]
                    ti[mode] = ti0[mode] ^ tj0[mode]
                    if kind == 0:
                        extra[others[0]] ^= tj[others[0]]
                        tj[others[1]] ^= extra[others[1]]
                    else:
                        extra[others[1]] ^= tj[others[1]]
                        tj[others[0]] ^= extra[others[0]]
                    acc = set()
                    for k, t in enumerate(terms):
                        nts = (tuple(ti), tuple(extra)) if k == i else (tuple(tj),) if k == j else (t,)
                        for nt in nts:
                            if not all(nt):
                                continue
                            if nt in acc:
                                acc.remove(nt)
                            else:
                                acc.add(nt)
                    yield acc


def all_flips(terms):
    terms = list(terms)
    by = [defaultdict(list) for _ in range(3)]
    for i, t in enumerate(terms):
        for mode in range(3):
            by[mode][t[mode]].append(i)
    for mode in range(3):
        others = [k for k in range(3) if k != mode]
        for ids in by[mode].values():
            if len(ids) < 2:
                continue
            for a in range(len(ids)):
                for b in range(a + 1, len(ids)):
                    i, j = ids[a], ids[b]
                    for kind in (0, 1):
                        ti = list(terms[i])
                        tj = list(terms[j])
                        if kind == 0:
                            ti[others[0]] ^= tj[others[0]]
                            tj[others[1]] ^= ti[others[1]]
                        else:
                            ti[others[1]] ^= tj[others[1]]
                            tj[others[0]] ^= ti[others[0]]
                        acc = set()
                        for k, t in enumerate(terms):
                            nt = tuple(ti) if k == i else tuple(tj) if k == j else t
                            if not all(nt):
                                continue
                            if nt in acc:
                                acc.remove(nt)
                            else:
                                acc.add(nt)
                        yield acc


def main():
    global DATA
    if len(sys.argv) > 1:
        DATA = Path(sys.argv[1])
    T, terms = load()
    if len(terms) != 17:
        raise SystemExit(f"expected 17 terms, got {len(terms)}")
    if not integer_ok(T, terms):
        raise SystemExit("17-term integer scheme does not equal F")
    mod2 = [(bits(u), bits(v), bits(w)) for u, v, w in terms]
    if any(0 in t for t in mod2):
        raise SystemExit("a factor vanished mod 2")
    tgt = target_mask(T)
    if scheme_mask(mod2) != tgt:
        raise SystemExit("mod-2 reduction does not equal F")
    indep = gf2_rank(term_masks(mod2))
    if indep != 17:
        raise SystemExit(f"expected 17 independent tensors, got {indep}")
    pairs2 = bitmask_pairs(mod2)
    print(f"proportional pairs mod 2: {pairs2}")
    if pairs2 != 0:
        raise SystemExit("unexpected proportional pair mod 2")
    for p in (3, 5):
        pairs = proportional_pairs(terms, p)
        print(f"proportional pairs mod {p}: {pairs}")
        if pairs != 0:
            raise SystemExit(f"unexpected proportional pair mod {p}")
    plus_ranks = {}
    flip_ranks = {}
    n_plus = 0
    n_flip = 0
    mod2_set = set(mod2)
    for raw in plus_neighbors(mod2_set):
        n_plus += 1
        if scheme_mask(raw) != tgt:
            raise SystemExit("a plus transition changed F")
        red = full_reduce(raw)
        if scheme_mask(red) != tgt:
            raise SystemExit("a reduction changed F")
        plus_ranks[len(red)] = plus_ranks.get(len(red), 0) + 1
        for fr in all_flips(raw):
            n_flip += 1
            rr = full_reduce(fr)
            if scheme_mask(rr) != tgt:
                raise SystemExit("a flip changed F")
            flip_ranks[len(rr)] = flip_ranks.get(len(rr), 0) + 1
            if len(rr) < 17:
                raise SystemExit(f"found rank {len(rr)}")
    print(f"plus transitions: {n_plus} ranks {plus_ranks}")
    print(f"flips of those intermediates: {n_flip} ranks {flip_ranks}")
    if n_plus != 17 * 16 * 3 * 2 or plus_ranks != {18: n_plus}:
        raise SystemExit("plus neighborhood is not uniformly rank 18")
    if set(flip_ranks) - {17, 18}:
        raise SystemExit(f"unexpected flip ranks {flip_ranks}")
    print("CONFIRMED: one-step plus-flip neighborhood stays at rank 17 or 18.")


if __name__ == "__main__":
    main()
