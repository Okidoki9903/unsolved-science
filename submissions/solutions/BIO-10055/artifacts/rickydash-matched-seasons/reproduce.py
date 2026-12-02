"""Recompute and independently audit seasonal pooling effects from both source archives."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def benchmark(folder):
    results = json.loads((folder / "results.json").read_text())
    verification = json.loads((folder / "verification.json").read_text())
    wisconsin = results["madison"]["designs"]["primary"]
    zurich = results["zurich"]["designs"]["primary"]
    return dict(
        wisconsin_extra_genera=wisconsin["union_difference"],
        zurich_extra_genera=zurich["union_difference"],
        wisconsin_repeated_lakes_extra_genera=wisconsin[
            "at_least_three_blocks_per_lake"
        ]["union_difference"],
        wisconsin_year_pair_blocks=wisconsin["lake_year_pair_blocks"],
        zurich_year_pair_blocks=zurich["lake_year_pair_blocks"],
        design_blocks_verified=sum(
            r["design_block_rows_reconstructed"] for r in verification.values()
        ),
        genus_or_taxon_block_patterns_verified=sum(
            r["individual_taxon_block_patterns_checked"] for r in verification.values()
        ),
    )


def main(cache, out):
    for script, args in [
        ("seasonal.py", [cache, out]),
        ("check.py", [cache, out]),
        ("figure.py", [out]),
    ]:
        subprocess.run([sys.executable, HERE / script, *args], check=True)
    calculated = benchmark(out)
    if calculated != json.loads((HERE / "benchmark.json").read_text()):
        raise ValueError("Reconstructed seasonal contrasts differ from the benchmark")
    (out / "benchmark.json").write_text(json.dumps(calculated, indent=2) + "\n")
    print(json.dumps(calculated, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache, args.out)
