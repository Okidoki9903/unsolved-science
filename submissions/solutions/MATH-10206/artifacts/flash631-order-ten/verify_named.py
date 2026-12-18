"""Check reported opening outcomes with direct named-color minimax."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from time import process_time

import networkx as nx

HERE = Path(__file__).resolve().parent
EXPECTED = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668}


def named_openings(graph, palette):
    neighbors = tuple(tuple(graph.neighbors(v)) for v in range(len(graph)))
    n = len(neighbors)

    @cache
    def visit(board):
        blank = [v for v, color in enumerate(board) if color == -1]
        if not blank:
            return True
        alice_to_move = (n - len(blank)) % 2 == 0
        any_legal = False
        for vertex in blank:
            forbidden = {board[v] for v in neighbors[vertex]}
            for color in range(palette):
                if color in forbidden:
                    continue
                any_legal = True
                child = board[:vertex] + (color,) + board[vertex + 1:]
                if visit(child) == alice_to_move:
                    return alice_to_move
        return not alice_to_move if any_legal else False

    # If blocking is impossible by degree, every legal game fills the board.
    if all(len(row) < palette for row in neighbors):
        return "A" * n, 0
    outcomes = []
    for vertex in range(n):
        board = (-1,) * vertex + (0,) + (-1,) * (n - vertex - 1)
        outcomes.append("A" if visit(board) else "B")
    return "".join(outcomes), visit.cache_info().currsize


def verify_reports(inputs):
    start = process_time()
    checked = Counter()
    totals = Counter()
    state_count = 0
    sample_cases = []
    capped_unknown = 0
    full_orders = set()
    atlas_disconnected = Counter(len(g) for g in nx.graph_atlas_g() if len(g) and not nx.is_connected(g))
    hashes = {}

    for report_path in inputs:
        raw = report_path.read_bytes()
        hashes[report_path.name] = sha256(raw).hexdigest()
        report = json.loads(raw)
        assert report["source_sha256"] == sha256((HERE / "OpeningSweep.cs").read_bytes()).hexdigest()
        assert report["runner_sha256"] == sha256((HERE / "run.ps1").read_bytes()).hexdigest()
        for case in report["cases"]:
            result = case["result"]
            n = result["Order"]
            assert result["CatalogueGraphs"] == EXPECTED[n]
            if n > 1:
                assert case["catalogue_sha256"] == sha256((HERE / "data" / f"graph{n}.g6").read_bytes()).hexdigest()
            assert sum(result["Outcomes"].values()) == result["OpeningsChecked"]
            assert all(len(pair) == 2 and not set(pair) - set("AB?") for pair in result["Outcomes"])
            assert result["OpeningsChecked"] == result["GraphsChecked"] * n
            assert sum(k for pair, k in result["Outcomes"].items() if "?" in pair) == result["UnknownOpenings"]

            rows = result["ControlRows"]
            if not result["PerGraphPaletteStateCap"] and result["Stride"] == 1:
                assert n not in full_orders and result["GraphsChecked"] == EXPECTED[n]
                if n <= 7:
                    assert result["DisconnectedChecked"] == atlas_disconnected[n]
                full_orders.add(n)
                totals.update(result["Outcomes"])
                rows = rows + result["Reversals"]

            for row in {r["Index"]: r for r in rows}.values():
                graph = nx.from_graph6_bytes(row["Graph6"].encode("ascii"))
                assert len(graph) == n
                for palette, column in ((3, "Low"), (4, "High")):
                    expected, states = named_openings(graph, palette)
                    known = row[column]
                    assert len(expected) == len(known)
                    assert all(a == b or b == "?" for a, b in zip(expected, known)), (row, palette, expected)
                    if result["PerGraphPaletteStateCap"]:
                        capped_unknown += known.count("?")
                    state_count += states
                    checked[column] += len(known)
                sample_cases.append({"report": report_path.name, "n": n, "index": row["Index"],
                                     "graph6": row["Graph6"], "low": row["Low"], "high": row["High"]})

    if any(path.stem == "capped" for path in inputs):
        assert capped_unknown > 0
    return {"full_orders": sorted(full_orders), "full_outcomes": totals,
            "named_decisions_checked": checked, "named_states": state_count,
            "unknown_decisions_in_capped_controls": capped_unknown, "networkx": nx.__version__,
            "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
            "report_sha256": hashes, "controls": sample_cases,
            "cpu_seconds": round(process_time() - start, 6)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", nargs="+", type=Path)
    parser.add_argument("--output", type=Path, default=HERE / "named.json")
    args = parser.parse_args()
    report = verify_reports(args.reports)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({k: v for k, v in report.items() if k != "controls"}, indent=2), flush=True)


if __name__ == "__main__":
    main()
