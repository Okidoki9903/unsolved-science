"""Audit the order-ten Bob-start results and independently check named moves."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from time import process_time

import networkx as nx

HERE = Path(__file__).resolve().parent
GRAPHS = 12005168
DISCONNECTED = 288597
INPUT_SHA256 = "a16f47a95e3e174f4b08042fec95dce8b67712b0e465b5097ffd9334dde2faf8"
STATE_CAP = 220_000


def named(code, palette):
    graph = nx.from_graph6_bytes(code.encode("ascii"))
    assert len(graph) == 10
    neighbors = tuple(tuple(sorted(graph[v])) for v in range(len(graph))) + ((),)
    if max(map(len, neighbors)) < palette:
        return "A", 0
    states = 0

    class StateBudget(Exception):
        pass

    @cache
    def visit(board):
        nonlocal states
        if states >= STATE_CAP:
            raise StateBudget
        states += 1
        blank = [v for v, color in enumerate(board) if color < 0]
        if not blank:
            return True
        alice = (len(board) - len(blank)) % 2 == 0
        plays = []
        for vertex in blank:
            forbidden = {board[w] for w in neighbors[vertex]}
            colors = [color for color in range(palette) if color not in forbidden]
            if not colors:
                return False
            plays.append((vertex, colors))
        for vertex, colors in plays:
            for color in colors:
                if visit(board[:vertex] + (color,) + board[vertex + 1:]) == alice:
                    return alice
        return not alice

    try:
        # Alice's previously colored isolated root determines who moves now.
        value = visit((-1,) * 10 + (0,))
        return "A" if value else "B", states
    except StateBudget:
        return "UNKNOWN", states
    finally:
        visit.cache_clear()


def check_counts(counts):
    assert counts["Graphs"] == sum(counts[key] for key in ("LowerBob", "BothAlice", "Reversals", "Unknown"))
    assert counts["LowerBob"] == counts["UpperNotRun"]
    assert counts["NonThreeColorable"] <= counts["LowerBob"]
    assert counts["Disconnected"] <= counts["Graphs"]
    assert counts["Unknown"] == 0


def audit(directory, prefix):
    clock = process_time()
    names = ("pilot.json", "full.json", "full.checkpoints.jsonl")
    raw = {name: (directory / (prefix + name)).read_bytes() for name in names}
    pilot_record, full_record = (json.loads(raw[name]) for name in names[:2])
    expected_source = sha256((HERE / "BobFirstTen.cs").read_bytes()).hexdigest()
    assert pilot_record["source_sha256"] == full_record["source_sha256"] == expected_source
    assert pilot_record["runner_sha256"] == full_record["runner_sha256"]
    pilot, exact = pilot_record["result"], full_record["result"]
    for report in (pilot, exact):
        assert report["InputSha256"] == INPUT_SHA256 and report["InputBytes"] == 31112164
        assert report["CatalogueRows"] == GRAPHS
        check_counts(report["Counts"])
    assert pilot["Mode"] == "PILOT" and pilot["Counts"]["Graphs"] == pilot["SampleSize"]
    assert exact["Mode"] == "FULL" and exact["Counts"]["Graphs"] == GRAPHS
    assert exact["Counts"]["Disconnected"] == DISCONNECTED

    aggregates = Counter()
    cursor = 0
    reversals = []
    chunks = [json.loads(line) for line in raw[names[2]].splitlines()]
    assert len(chunks) == exact["Checkpoints"]
    for chunk in chunks:
        assert chunk["Start"] == cursor < chunk["EndExclusive"]
        assert chunk["Counts"]["Graphs"] == chunk["EndExclusive"] - cursor
        cursor = chunk["EndExclusive"]
        check_counts(chunk["Counts"])
        assert len(bytes.fromhex(chunk["OutcomeSha256"])) == 32
        aggregates.update(chunk["Counts"])
        reversals.extend(chunk["Reversals"])
    assert cursor == GRAPHS and dict(aggregates) == exact["Counts"]
    assert reversals == exact["Reversals"]

    controls = []
    for case in pilot["Controls"] + exact["Reversals"]:
        for palette, expect in ((3, case["Low"]), (4, case["BaselineHigh"] or case["High"])):
            answer, states = named(case["Code"], palette)
            assert answer == expect or answer == "UNKNOWN", (case, palette, answer)
            controls.append({"index": case["Index"], "graph6": case["Code"], "palette": palette,
                             "expected": expect, "named": answer, "states": states})
    unknown = sum(c["named"] == "UNKNOWN" for c in controls)
    assert unknown < len(controls)
    return {"verified": True, "counts": exact["Counts"], "checkpoints_checked": len(chunks),
            "named_controls_matched": len(controls) - unknown, "named_controls_unknown": unknown,
            "named_state_cap": STATE_CAP, "named_controls": controls, "networkx": nx.__version__,
            "evidence_sha256": {prefix + name: sha256(data).hexdigest() for name, data in raw.items()},
            "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
            "cpu_seconds": round(process_time() - clock, 6)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, default=HERE)
    parser.add_argument("--prefix", default="")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = audit(args.reports, args.prefix)
    if args.output is not None:
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({key: item for key, item in report.items() if key != "named_controls"}, indent=2), flush=True)


if __name__ == "__main__":
    main()
