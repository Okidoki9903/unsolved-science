#!/usr/bin/env python3
"""Run the full original control with a known ambient RNG state for comparison.

This is a direct-Python reference path, not a native old CLI with a seed option.
Only the development VIASH START/END parameter block is replaced, as Viash does.
"""
import argparse
from pathlib import Path
import anndata  # preload the same task dependencies before setting ambient state
import pandas
import numpy as np

parser = argparse.ArgumentParser(description=__doc__)
for name in ("source", "input-train", "input-test", "input-solution", "output"):
    parser.add_argument("--" + name, required=True)
parser.add_argument("--seed", type=int, required=True)
args = parser.parse_args()
source = Path(args.source).read_text()
start, end = source.index("## VIASH START"), source.index("## VIASH END")
source = source[:start] + source[end + len("## VIASH END"):]
np.random.seed(args.seed)
namespace = {
    "__name__": "__main__",
    "par": {"input_train": args.input_train, "input_test": args.input_test,
            "input_solution": args.input_solution, "output": args.output},
    "meta": {"name": "random_labels"},
}
exec(compile(source, args.source, "exec"), namespace)
