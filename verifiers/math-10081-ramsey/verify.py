#!/usr/bin/env python3
"""
Tier 1 verifier (exact) - MATH-10081: Ramsey numbers, lower-bound witnesses for R(k,k), above all R(5,5).

A payload is a 2-colouring of the edges of the complete graph K_n. The verifier counts every monochromatic K_k in
each colour exactly, by walking increasing vertex chains through bitset neighbourhoods (Python integers), so no
k-subset is sampled or skipped. A colouring with no monochromatic K_k proves R(k,k) > n. Standard library only.

Payload (JSON object):
  n               number of vertices, 2 to 64
  k               clique size, 3 to 6 (default 5)
  upper_triangle  a 0/1 string of length n(n-1)/2 in row order: (0,1), (0,2), ..., (0,n-1), (1,2), ..., (n-2,n-1)
  adjacency       or n rows, each a 0/1 string or a list of 0/1 integers, symmetric, zero diagonal
Entry 1 is colour 1, entry 0 is colour 0.

record_status compares n with the largest n for which a valid colouring is known:
  k = 5: R(5,5) >= 43 (Exoo 1989), so n = 42 is the best known; R(5,5) <= 46 (Angeltveit and McKay 2024).
         new_record          valid with n >= 43, a proof that R(5,5) >= 44
         matches_best_known  valid with n = 42
         baseline_valid      valid with n < 42
  k = 3, 4: R(3,3) = 6 and R(4,4) = 18 are known exactly; n = R - 1 matches the best known, smaller n is a baseline.
  k = 6: no_benchmark_on_file.
Exit code 0 means the colouring has no monochromatic K_k. Otherwise the report gives the counts and one witness
clique per colour.

Usage:
  python verifiers/math-10081-ramsey/verify.py verifiers/math-10081-ramsey/example_paley_17.json
"""
from __future__ import annotations

import json
import pathlib
import sys
from typing import Any

BEST_KNOWN_N: dict[int, dict[str, Any]] = {
    3: {"n": 5, "exact_value": 6, "source": "R(3,3) = 6 (classical)"},
    4: {"n": 17, "exact_value": 18, "source": "R(4,4) = 18 (Greenwood and Gleason 1955)"},
    5: {"n": 42, "exact_value": None,
        "source": "R(5,5) >= 43 (Exoo 1989); R(5,5) <= 46 (Angeltveit and McKay 2024, arXiv:2409.15709)"},
}
MAX_N = 64
K_RANGE = range(3, 7)


def parse(payload: dict[str, Any]) -> tuple[int, int, list[int]]:
    """Return (n, k, rows) with rows[v] the colour-1 neighbourhood of v as a bitmask. Raises ValueError."""
    n = payload.get("n")
    k = payload.get("k", 5)
    if type(n) is not int or not 2 <= n <= MAX_N:
        raise ValueError(f"n must be an integer from 2 to {MAX_N}")
    if type(k) is not int or k not in K_RANGE:
        raise ValueError(f"k must be an integer from {K_RANGE.start} to {K_RANGE.stop - 1}")
    has_tri, has_adj = "upper_triangle" in payload, "adjacency" in payload
    if has_tri == has_adj:
        raise ValueError("give exactly one of upper_triangle or adjacency")
    rows = [0] * n
    if has_tri:
        s = payload["upper_triangle"]
        if not isinstance(s, str) or len(s) != n * (n - 1) // 2 or set(s) - {"0", "1"}:
            raise ValueError(f"upper_triangle must be a 0/1 string of length n(n-1)/2 = {n * (n - 1) // 2}")
        p = 0
        for i in range(n):
            for j in range(i + 1, n):
                if s[p] == "1":
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
                p += 1
        return n, k, rows
    adj = payload["adjacency"]
    if not isinstance(adj, list) or len(adj) != n:
        raise ValueError("adjacency must have n rows")
    bits = []
    for r in adj:
        row = list(r) if isinstance(r, str) else r
        if not isinstance(row, list) or len(row) != n or any(v not in ("0", "1", 0, 1) or isinstance(v, bool) for v in row):
            raise ValueError("each adjacency row must hold n entries, each 0 or 1")
        bits.append([int(v) for v in row])
    for i in range(n):
        if bits[i][i]:
            raise ValueError("adjacency diagonal must be 0")
        for j in range(i + 1, n):
            if bits[i][j] != bits[j][i]:
                raise ValueError(f"adjacency is not symmetric at ({i}, {j})")
            if bits[i][j]:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return n, k, rows


def count_cliques(rows: list[int], n: int, k: int) -> int:
    """Exact number of k-cliques of the graph whose neighbourhoods are rows."""
    up = [rows[v] & ~((2 << v) - 1) for v in range(n)]

    def rec(cand: int, r: int) -> int:
        if r == 1:
            return bin(cand).count("1")
        if r == 2:
            total = 0
            while cand:
                low = cand & -cand
                cand ^= low
                total += bin(cand & up[low.bit_length() - 1]).count("1")
            return total
        total = 0
        while cand:
            low = cand & -cand
            cand ^= low
            total += rec(cand & up[low.bit_length() - 1], r - 1)
        return total

    return rec((1 << n) - 1, k)


def find_clique(rows: list[int], n: int, k: int) -> list[int] | None:
    def rec(cand: int, chosen: list[int]) -> list[int] | None:
        if len(chosen) == k:
            return chosen
        while cand:
            low = cand & -cand
            cand ^= low
            v = low.bit_length() - 1
            got = rec(cand & rows[v], chosen + [v])
            if got:
                return got
        return None

    return rec((1 << n) - 1, [])


def complement(rows: list[int], n: int) -> list[int]:
    full = (1 << n) - 1
    return [full & ~rows[v] & ~(1 << v) for v in range(n)]


def verify(payload: dict[str, Any]) -> tuple[bool, dict[str, Any]]:
    try:
        n, k, rows = parse(payload)
    except (TypeError, ValueError) as exc:
        return False, {"problem_id": "MATH-10081", "error": f"malformed payload: {exc}", "exact_count_verified": False}

    colours = {0: complement(rows, n), 1: rows}
    counts = {c: count_cliques(g, n, k) for c, g in colours.items()}
    ok = counts[0] == 0 and counts[1] == 0
    best = BEST_KNOWN_N.get(k)
    if not ok:
        status = "invalid"
    elif best is None:
        status = "no_benchmark_on_file"
    elif n > best["n"]:
        status = "new_record"
    elif n == best["n"]:
        status = "matches_best_known"
    else:
        status = "baseline_valid"

    report: dict[str, Any] = {
        "problem_id": "MATH-10081",
        "adapter": "exact_numeric_verifier",
        "n": n,
        "k": k,
        "monochromatic_cliques": {"colour_0": counts[0], "colour_1": counts[1]},
        "certifies": f"R({k},{k}) > {n}" if ok else None,
        "best_known_valid_n": best["n"] if best else None,
        "best_known_source": best["source"] if best else None,
        "record_status": status,
        "exact_count_verified": ok,
    }
    if not ok:
        report["witnesses"] = {f"colour_{c}": find_clique(g, n, k) for c, g in colours.items() if counts[c]}
    return ok, report


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: python verify.py <submission.json>")
        return 2
    try:
        payload = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(json.dumps({"problem_id": "MATH-10081", "error": f"cannot read submission: {exc}"}))
        return 1
    if not isinstance(payload, dict):
        print(json.dumps({"problem_id": "MATH-10081", "error": "payload must be a JSON object"}))
        return 1
    ok, report = verify(payload)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
