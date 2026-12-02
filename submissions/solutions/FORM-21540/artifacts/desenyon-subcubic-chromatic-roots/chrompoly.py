#!/usr/bin/env python3
"""Exact chromatic polynomials (integer coefficients, low degree first) by deletion-contraction with memoization."""
from functools import lru_cache


def _canon(n, edges):
    # relabel vertices 0..k-1 in order of first appearance after sorting by degree (cheap, not a true canonical form)
    return tuple(sorted(edges))


def padd(a, b, s=1):
    r = [0] * max(len(a), len(b))
    for i, c in enumerate(a):
        r[i] += c
    for i, c in enumerate(b):
        r[i] += s * c
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def components(n, edges):
    par = list(range(n))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for u, v in edges:
        par[f(u)] = f(v)
    return len({f(x) for x in range(n)})


@lru_cache(maxsize=None)
def _P(n, edges):
    """edges: sorted tuple of (u<v) on vertex set 0..n-1 (simple graph). Returns coefficient tuple."""
    if not edges:
        r = [0] * (n + 1); r[n] = 1
        return tuple(r)
    # tree / forest shortcut: P = q^c (q-1)^(n-c) when m = n - c
    c = components(n, edges)
    if len(edges) == n - c:
        r = [1]
        for _ in range(n - c):
            r = padd([0] + r, r, -1)
        r = [0] * c + r
        return tuple(r)
    # pick edge at a max-degree vertex
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1; deg[v] += 1
    x = max(range(n), key=lambda i: deg[i])
    e = next(ed for ed in edges if x in ed)
    rest = tuple(ed for ed in edges if ed != e)
    a = _P(n, rest)
    u, v = e                                    # contract v into u, relabel n-1 -> v
    ce = set()
    for (p, q) in rest:
        p = u if p == v else p; q = u if q == v else q
        if p == q:
            continue
        p = v if p == n - 1 else p; q = v if q == n - 1 else q
        ce.add((min(p, q), max(p, q)))
    b = _P(n - 1, tuple(sorted(ce)))
    return tuple(padd(list(a), list(b), -1))


def chromatic(n, edges):
    E = tuple(sorted({(min(u, v), max(u, v)) for u, v in edges if u != v}))
    return list(_P(n, E))
