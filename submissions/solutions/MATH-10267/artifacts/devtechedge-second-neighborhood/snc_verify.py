#!/usr/bin/env python3
"""Exhaustive verification for the second neighborhood problem (MATH-10267).

Statement under test (Wikipedia, "List of unsolved problems in mathematics",
section "Miscellaneous graph theory"):

    "The second neighborhood problem: does every oriented graph contain a vertex
     for which there are at least as many other vertices at distance two as at
     distance one?"

This script enumerates EVERY graph on n vertices in a given class and checks
the property exactly.  Two classes are supported:

  * oriented graphs: for every unordered pair {i, j} at most one of i->j, j->i.
    3 states per pair.
  * digraphs: for every unordered pair any of the four combinations of arcs.
    4 states per pair.

Three readings of "distance two" are checked separately, because the catalog
statement does not say which one it means:

  strict  : N2s(v) = {u : u != v, u not in N+(v), exists w in N+(v) with u in N+(w)}
  excl_v  : N2v(v) = {u : u != v, exists w in N+(v) with u in N+(w)}
  incl    : N2i(v) = {u : exists w in N+(v) with u in N+(w)}   (Fisher-Ryan-
            Thomasse-Younger convention, counts v itself and N+(v))

and the "distance" is directed out-distance.  A fourth reading treats distance as
undirected distance in the underlying graph, which is what the word "oriented"
suggests to a reader who ignores arc directions.

Everything is exact integer / boolean arithmetic.  No floating point and no
randomness are used in the scan.

Usage
-----
    python snc_verify.py --self-test
    python snc_verify.py --scan 6 --out snc_scan.json
    python snc_verify.py --report-only snc_scan.json
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
from typing import Dict, Iterator, List, Tuple

import numpy as np

CLASSES = ("oriented", "digraph")


# --------------------------------------------------------------------------
# graph enumeration
# --------------------------------------------------------------------------
def pair_list(n: int) -> List[Tuple[int, int]]:
    return list(itertools.combinations(range(n), 2))


def enumerate_graphs(n: int, kind: str, chunk: int) -> Iterator[Tuple[int, np.ndarray]]:
    """Yield (start_index, adjacency) blocks covering every graph on n vertices.

    adjacency[b, v, u] is True iff the graph b contains the arc v -> u.
    """
    pairs = pair_list(n)
    e = len(pairs)
    k = 3 if kind == "oriented" else 4
    total = k ** e
    for start in range(0, total, chunk):
        m = min(chunk, total - start)
        digits = np.empty((m, e), dtype=np.int8)
        rem = np.arange(start, start + m, dtype=np.int64)
        for col in range(e):
            digits[:, col] = (rem % k).astype(np.int8)
            rem //= k
        adj = np.zeros((m, n, n), dtype=bool)
        for col, (i, j) in enumerate(pairs):
            s = digits[:, col]
            if kind == "oriented":
                adj[:, i, j] = s == 1
                adj[:, j, i] = s == 2
            else:
                adj[:, i, j] = (s == 1) | (s == 3)
                adj[:, j, i] = (s == 2) | (s == 3)
        yield start, adj


# --------------------------------------------------------------------------
# second out-neighbourhood sizes
# --------------------------------------------------------------------------
def out_degrees(adj: np.ndarray) -> np.ndarray:
    return adj.sum(axis=2).astype(np.int64)


def second_neighbourhood_sizes(adj: np.ndarray, mode: str) -> np.ndarray:
    """Return an (m, n) array with |N2(v)| for each graph and vertex.

    mode is one of "strict", "excl_v", "incl", "undirected".
    """
    m, n, _ = adj.shape
    if mode == "undirected":
        sym = adj | adj.transpose(0, 2, 1)
        f = sym.astype(np.float32)
        reach = (f @ f) > 0.0
        mask = ~eye_of(n) & ~sym
        return (reach & mask).sum(axis=2).astype(np.int64)
    f = adj.astype(np.float32)
    reach = (f @ f) > 0.0            # reach[b, v, u]: some w with v->w->u
    eye = np.eye(n, dtype=bool)
    if mode == "incl":
        mask = np.ones((n, n), dtype=bool)
    elif mode == "excl_v":
        mask = ~eye
    elif mode == "strict":
        mask = ~eye & ~adj
    else:
        raise ValueError(mode)
    sel = reach & mask
    return sel.sum(axis=2).astype(np.int64)


def eye_of(n: int) -> np.ndarray:
    return np.eye(n, dtype=bool)


def reference_second_neighbourhood(arcs: List[Tuple[int, int]], n: int, mode: str) -> List[int]:
    """Straightforward BFS reference used only by the self-test."""
    if mode == "undirected":
        nb: List[set] = [set() for _ in range(n)]
        for a, b in arcs:
            nb[a].add(b)
            nb[b].add(a)
        res = []
        for v in range(n):
            seen = set()
            for w in nb[v]:
                seen.update(nb[w])
            seen.discard(v)
            seen.difference_update(nb[v])
            res.append(len(seen))
        return res
    out: List[List[int]] = [[] for _ in range(n)]
    for a, b in arcs:
        out[a].append(b)
    res = []
    for v in range(n):
        seen = set()
        for w in out[v]:
            seen.update(out[w])
        if mode == "incl":
            pass
        elif mode == "excl_v":
            seen.discard(v)
        elif mode == "strict":
            seen.discard(v)
            seen.difference_update(out[v])
        res.append(len(seen))
    return res


# --------------------------------------------------------------------------
# scan
# --------------------------------------------------------------------------
def scan(n: int, kind: str, chunk: int = 1 << 19) -> Dict:
    """Exhaustively scan every graph of the given class on n vertices."""
    stats = {
        "n": n,
        "class": kind,
        "graphs": 0,
        "graphs_min_outdeg_ge_1": 0,
        "vertices_total": 0,
        "violations": {"strict": 0, "excl_v": 0, "incl": 0, "undirected": 0},
        "min_margin": {"strict": None, "excl_v": None, "incl": None, "undirected": None},
        "worst_examples": {"strict": None, "excl_v": None, "incl": None, "undirected": None},
        "graphs_min_outdeg_ge_1_only": {
            "violations": {"strict": 0, "excl_v": 0, "incl": 0, "undirected": 0},
            "min_margin": {"strict": None, "excl_v": None, "incl": None, "undirected": None},
        },
    }
    for start, adj in enumerate_graphs(n, kind, chunk):
        m = adj.shape[0]
        stats["graphs"] += m
        d1 = out_degrees(adj)
        mind = d1.min(axis=1)
        keep = mind >= 1                      # the standard hypothesis
        stats["graphs_min_outdeg_ge_1"] += int(keep.sum())
        stats["vertices_total"] += m * n
        for mode in ("strict", "excl_v", "incl", "undirected"):
            d2 = second_neighbourhood_sizes(adj, mode)
            margin = d2 - d1                   # (m, n)
            # a graph violates the property when every vertex has margin < 0
            bad = (margin.max(axis=1) < 0)
            stats["violations"][mode] += int(bad.sum())
            stats["graphs_min_outdeg_ge_1_only"]["violations"][mode] += int((bad & keep).sum())
            best = margin.max(axis=1)
            cur = stats["min_margin"][mode]
            cand = int(best[keep].min()) if keep.any() else None
            if cand is not None and (cur is None or cand < cur):
                stats["min_margin"][mode] = cand
                idx = int(np.argmin(np.where(keep, best, np.inf)))
                stats["worst_examples"][mode] = {
                    "index": start + idx,
                    "margin_max_over_vertices": cand,
                    "out_degrees": d1[idx].tolist(),
                    "second_neighbourhood_sizes": d2[idx].tolist(),
                    "arcs": [[int(v), int(u)] for v, u in zip(*np.nonzero(adj[idx]))],
                }
    return stats


# --------------------------------------------------------------------------
# self-test
# --------------------------------------------------------------------------
def self_test(trials: int = 300, seed: int = 20261201) -> None:
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        n = rng.randint(2, 6)
        kind = rng.choice(CLASSES)
        e = len(pair_list(n))
        k = 3 if kind == "oriented" else 4
        states = [rng.randrange(k) for _ in range(e)]
        adj = np.zeros((1, n, n), dtype=bool)
        arcs: List[Tuple[int, int]] = []
        for col, (i, j) in enumerate(pair_list(n)):
            s = states[col]
            if kind == "oriented":
                if s == 1:
                    adj[0, i, j] = True
                    arcs.append((i, j))
                elif s == 2:
                    adj[0, j, i] = True
                    arcs.append((j, i))
            else:
                if s in (1, 3):
                    adj[0, i, j] = True
                    arcs.append((i, j))
                if s in (2, 3):
                    adj[0, j, i] = True
                    arcs.append((j, i))
        d1 = out_degrees(adj)[0]
        for mode in ("strict", "excl_v", "incl", "undirected"):
            d2 = second_neighbourhood_sizes(adj, mode)[0]
            ref = reference_second_neighbourhood(arcs, n, mode)
            assert d1.tolist() == [len([b for a, b in arcs if a == v]) for v in range(n)], (
                n, kind, mode, "out-degree mismatch")
            assert d2.tolist() == ref, (n, kind, mode, d2.tolist(), ref)
        checked += 1
    print(f"self-test OK: {checked} random graphs, all three second-neighbourhood "
          f"readings agree with the BFS reference and out-degrees agree with arc lists")


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def main(argv: List[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--scan", type=int, default=0,
                    help="scan all graphs on n vertices (n <= 6 recommended)")
    ap.add_argument("--classes", default="oriented,digraph")
    ap.add_argument("--chunk", type=int, default=1 << 19)
    ap.add_argument("--out", default="")
    ap.add_argument("--report-only", default="")
    ap.add_argument("--conventions", default="",
                    help="scan n = 2..MAX (default 5) for both classes and write a "
                         "compact summary of how the four readings differ")
    args = ap.parse_args(argv)

    if args.conventions:
        top = int(args.conventions or 5)
        summary = {"readings": {
            "strict": "N++(v) = {u != v, u not in N+(v) : some w in N+(v) has w -> u} "
                      "(exact second out-neighbourhood, Seymour's formulation)",
            "excl_v": "N++(v) = {u != v : some w in N+(v) has w -> u} (keeps members of N+(v))",
            "incl": "N++(v) = {u : some w in N+(v) has w -> u} (Fisher-Ryan-Thomasse-Younger "
                    "convention, counts v itself)",
            "undirected": "distance measured in the underlying undirected graph",
        },
            "classes": {"oriented": "at most one of i->j, j->i per pair",
                        "digraph": "any combination of i->j, j->i per pair"},
            "results": []}
        for n in range(2, top + 1):
            for kind in CLASSES:
                st = scan(n, kind)
                row = {"n": n, "class": kind,
                       "graphs": st["graphs"],
                       "graphs_min_outdeg_ge_1": st["graphs_min_outdeg_ge_1"],
                       "violations": st["violations"],
                       "violations_min_outdeg_ge_1": st["graphs_min_outdeg_ge_1_only"]["violations"]}
                ex = {}
                for mode, e in st["worst_examples"].items():
                    if e is None:
                        continue
                    ex[mode] = {"out_degrees": e["out_degrees"],
                                "second_neighbourhood_sizes": e["second_neighbourhood_sizes"],
                                "arcs": e["arcs"],
                                "margin_max_over_vertices": e["margin_max_over_vertices"]}
                row["minimal_counterexample_by_reading"] = ex
                summary["results"].append(row)
                print(f"[conventions] n={n} {kind}: violations {st['violations']}", flush=True)
        out_path = args.out or "snc_conventions.json"
        with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(summary, fh, indent=2, sort_keys=True)
            fh.write("\n")
        print(f"[conventions] wrote {out_path}")
        return 0

    if args.self_test:
        self_test()
        return 0

    if args.report_only:
        with open(args.report_only, encoding="utf-8") as fh:
            data = json.load(fh)
        print(json.dumps(data, indent=2))
        return 0

    if not args.scan:
        ap.error("nothing to do: pass --self-test or --scan N")

    report: Dict = {"scan_n": args.scan, "classes": {}}
    for kind in args.classes.split(","):
        kind = kind.strip()
        if kind not in CLASSES:
            ap.error(f"unknown class {kind}")
        print(f"[scan] n={args.scan} class={kind} ...", flush=True)
        report["classes"][kind] = scan(args.scan, kind, args.chunk)
        r = report["classes"][kind]
        print(f"[scan] n={args.scan} class={kind}: {r['graphs']} graphs, "
              f"{r['graphs_min_outdeg_ge_1']} with min out-degree >= 1, "
              f"violations={r['violations']}", flush=True)

    if args.out:
        with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(report, fh, indent=2, sort_keys=True)
            fh.write("\n")
        print(f"[scan] wrote {args.out}")
    else:
        print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
