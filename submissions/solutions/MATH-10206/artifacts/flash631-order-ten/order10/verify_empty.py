"""Verify the order-ten empty-board inventory and independent named controls."""

from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from time import process_time

import networkx as nx

HERE = Path(__file__).resolve().parent
N = 10
ROWS = 12005168
PALETTES = tuple(range(4, 11))
MAX_CONTROL_STATES = 200_000


def check_count(count):
    graphs = count["Graphs"]
    assert count["Unknown"] == 0
    for i in range(len(PALETTES)):
        assert count["Alice"][i] + count["Bob"][i] + count["NotRun"][i] == graphs
        assert count["ByMarking"][i] + count["ByDegree"][i] <= count["Alice"][i]
        assert count["ByStaticNonColorable"][i] <= count["Bob"][i]
    for i in range(len(PALETTES) - 1):
        losses = count["PairsByLowerBob"][i]
        wins = count["PairsByUpperAlice"][i]
        reversals = count["Reversals"][i]
        assert losses + wins + reversals == graphs
        assert losses <= count["Bob"][i] and wins <= count["Alice"][i + 1]
        assert reversals <= min(count["Alice"][i], count["Bob"][i + 1])
    assert count["Alice"][-1] == graphs


def sum_counts(total, counts):
    for key, value in counts.items():
        if isinstance(value, list):
            total[key] = [a + b for a, b in zip(total.get(key, [0] * len(value)), value, strict=True)]
        else:
            total[key] = total.get(key, 0) + value


def named_empty(graph, palette, max_states):
    """Literal named assignments with no game-position symmetry reduction."""
    neighbors = [tuple(graph.neighbors(v)) for v in range(N)]
    if max(map(len, neighbors)) < palette:
        return "A", 0
    states = 0

    class StateLimitReached(Exception):
        pass

    @cache
    def visit(board):
        nonlocal states
        if states >= max_states:
            raise StateLimitReached
        states += 1
        blank = [v for v, color in enumerate(board) if color < 0]
        if not blank:
            return True
        alice = (N - len(blank)) % 2 == 0
        plays = []
        for vertex in blank:
            forbidden = {board[w] for w in neighbors[vertex]}
            legal = [color for color in range(palette) if color not in forbidden]
            if not legal:
                return False
            plays.append((vertex, legal))
        for vertex, legal in plays:
            for color in legal:
                if visit(board[:vertex] + (color,) + board[vertex + 1:]) == alice:
                    return alice
        return not alice

    # Every first color is equivalent, but the first vertex is a free choice.
    try:
        result = any(visit((-1,) * v + (0,) + (-1,) * (N - v - 1)) for v in range(N))
        return "A" if result else "B", states
    except StateLimitReached:
        return "UNKNOWN", states
    finally:
        visit.cache_clear()


def check_cases(samples):
    results = []
    for row in samples:
        graph = nx.from_graph6_bytes(row["Graph6"].encode("ascii"))
        assert len(graph) == N
        expected = row["Reference"] or row["Outcomes"]
        reversal_positions = [i for i in range(len(expected) - 1) if expected[i:i + 2] == "AB"]
        palettes = {4, 5, 6, *(4 + i for i in reversal_positions), *(5 + i for i in reversal_positions)}
        graph_results = []
        for palette in sorted(palettes):
            observed, states = named_empty(graph, palette, MAX_CONTROL_STATES)
            actual = expected[palette - PALETTES[0]]
            assert observed == actual or observed == "UNKNOWN", (row, palette, observed)
            graph_results.append({"palette": palette, "observed": observed, "expected": actual, "states": states})
        results.append({"index": row["Index"], "graph6": row["Graph6"], "checks": graph_results})
    return results


def main():
    start = process_time()
    names = ("full.json", "pair-upper-pilot.json", "pair-upper-mark-pilot.json", "pair-lower-mark-pilot.json",
             "empty-full.json", "empty-full.checkpoints.jsonl")
    raw = {name: (HERE / name).read_bytes() for name in names}
    parsed = [json.loads(raw[name]) for name in names[:-1]]
    designated, selected, marking_upper, marking_lower, full = parsed
    selected_run = selected["result"]
    full_run = full["result"]
    current_source = sha256((HERE / "EmptyTen.cs").read_bytes()).hexdigest()
    current_runner = sha256((HERE / "empty.ps1").read_bytes()).hexdigest()
    for report in parsed[1:]:
        assert report["source_sha256"] == current_source
        assert report["runner_sha256"] == current_runner
        assert report["designated_report_sha256"] == sha256(raw["full.json"]).hexdigest()
        run = report["result"]
        assert run["InputSha256"] == designated["result"]["InputSha256"]
        assert run["CatalogueRows"] == ROWS and run["InputBytes"] == 31112164
        check_count(run["Counts"])

    for pilot in (marking_upper["result"], marking_lower["result"]):
        assert pilot["SampleIndexSha256"] == selected_run["SampleIndexSha256"]
        assert [r["Reference"] for r in pilot["Controls"]] == [r["Reference"] for r in selected_run["Controls"]]
        assert pilot["Counts"]["Reversals"] == selected_run["Counts"]["Reversals"]
    assert full_run["Strategy"] == selected_run["Strategy"] and full_run["Marking"] == selected_run["Marking"]
    assert full_run["Counts"]["Graphs"] == ROWS and full_run["Counts"]["Disconnected"] == 288597

    cursor, aggregate = 0, {}
    reversal_rows = []
    journal = [json.loads(line) for line in raw[names[-1]].splitlines()]
    assert len(journal) == full_run["Checkpoints"]
    for item in journal:
        assert item["Start"] == cursor and item["EndExclusive"] > cursor
        assert item["EndExclusive"] - cursor == item["Counts"]["Graphs"]
        assert len(bytes.fromhex(item["OutcomeSha256"])) == 32
        cursor = item["EndExclusive"]
        check_count(item["Counts"])
        sum_counts(aggregate, item["Counts"])
        reversal_rows.extend(item["ReversalRows"])
    assert cursor == ROWS and aggregate == full_run["Counts"] and reversal_rows == full_run["ReversalRows"]

    controls = check_cases(selected_run["Controls"] + reversal_rows)
    outcomes = [c for row in controls for c in row["checks"]]
    resolved = [c for c in outcomes if c["observed"] != "UNKNOWN"]
    assert resolved
    verification = {"verified": True, "catalogue_rows": cursor, "checkpoints": len(journal),
                    "pairs_per_graph": len(PALETTES) - 1, "selected_mode": full_run["Strategy"],
                    "marking": full_run["Marking"], "count": aggregate, "named_controls": controls,
                    "name_control_state_limit": MAX_CONTROL_STATES,
                    "name_controls_resolved": len(resolved), "name_controls_unknown": len(outcomes) - len(resolved),
                    "cpu_seconds": round(process_time() - start, 6),
                    "evidence_sha256": {name: sha256(data).hexdigest() for name, data in raw.items()},
                    "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
    (HERE / "empty-verified.json").write_text(json.dumps(verification, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({key: value for key, value in verification.items() if key != "named_controls"}, indent=2))


if __name__ == "__main__":
    main()
