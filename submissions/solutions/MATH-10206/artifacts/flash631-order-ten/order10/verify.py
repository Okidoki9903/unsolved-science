"""Audit the order-ten designated-opening reports and named-color controls."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import process_time

import networkx as nx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify_named import named_openings

ROWS = 12005168
DISCONNECTED = 288597
SOURCE_BYTES = 31112164


def check_counts(counts):
    graphs = counts["Graphs"]
    low_alice = counts["LowAlice"]
    low_bob = counts["LowBob"]
    high_alice = counts["HighAlice"]
    high_bob = counts["HighBob"]
    assert low_alice + low_bob == graphs * 10
    assert high_alice + high_bob + counts["HighNotRun"] == graphs * 10
    assert counts["HighNotRun"] <= low_bob
    assert counts["LowBobGraphs"] + counts["EmptyBothAlice"] + counts["EmptyReversalGraphs"] == graphs
    assert counts["EmptyReversalGraphs"] <= counts["DesignatedReversalGraphs"]
    assert counts["DesignatedReversalGraphs"] <= counts["DesignatedReversalOpenings"] <= high_bob
    assert counts["HighByDegree"] <= high_alice
    assert counts["NonThreeColorable"] <= counts["LowBobGraphs"]
    assert counts["Unknown"] == 0


def main():
    started = process_time()
    raw_paths = {name: HERE / name for name in ("pilot.json", "full.json", "full.checkpoints.jsonl")}
    raw = {name: path.read_bytes() for name, path in raw_paths.items()}
    source_hash = sha256((HERE / "OrderTen.cs").read_bytes()).hexdigest()
    pilot_report = json.loads(raw["pilot.json"])
    full_report = json.loads(raw["full.json"])
    assert pilot_report["source_sha256"] == full_report["source_sha256"] == source_hash
    assert full_report["runner_sha256"] == sha256((HERE / "run.ps1").read_bytes()).hexdigest()
    pilot, full = pilot_report["result"], full_report["result"]
    for report in (pilot, full):
        assert report["CatalogueRows"] == ROWS and report["InputBytes"] == SOURCE_BYTES
        check_counts(report["Counts"])
    assert pilot["InputSha256"] == full["InputSha256"]
    assert full["Counts"]["Graphs"] == ROWS and full["Counts"]["Disconnected"] == DISCONNECTED
    assert pilot["Counts"]["Graphs"] == pilot["SampleSize"]

    counts = Counter()
    end = 0
    saved_reversals = []
    records = [json.loads(line) for line in raw["full.checkpoints.jsonl"].splitlines()]
    assert len(records) == full["Checkpoints"]
    for record in records:
        start, stop = record["Start"], record["EndExclusive"]
        assert start == end and stop > start
        end = stop
        assert record["Counts"]["Graphs"] == stop - start
        assert len(bytes.fromhex(record["OutcomeSha256"])) == 32
        check_counts(record["Counts"])
        counts.update(record["Counts"])
        saved_reversals.extend(record["Reversals"])
    assert end == ROWS and dict(counts) == full["Counts"]
    assert saved_reversals == full["Reversals"]

    named_decisions, states = 0, 0
    examples = [*pilot["Controls"], *full["Reversals"]]
    for row in examples:
        graph = nx.from_graph6_bytes(row["Graph6"].encode("ascii"))
        low, low_states = named_openings(graph, 3)
        high, high_states = named_openings(graph, 4)
        assert low == row["Low"]
        if row["FullHigh"]:
            assert high == row["FullHigh"]
        else:
            assert high == row["High"]
        assert all(a == b or b == "-" for a, b in zip(high, row["High"]))
        named_decisions += len(low) + len(high)
        states += low_states + high_states

    report = {"verified": True, "source_sha256": source_hash,
              "report_sha256": {name: sha256(data).hexdigest() for name, data in raw.items()},
              "inventory_rows": end, "checkpoints_checked": len(records), "counts": full["Counts"],
              "named_graphs": len(examples), "named_decisions": named_decisions,
              "named_states": states, "networkx": nx.__version__,
              "cpu_seconds": round(process_time() - started, 6)}
    text = json.dumps(report, indent=2) + "\n"
    (HERE / "verified.json").write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")


if __name__ == "__main__":
    main()
