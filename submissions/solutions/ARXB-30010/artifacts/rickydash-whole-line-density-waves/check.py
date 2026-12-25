"""Reproduce all deterministic numerical cross-checks and the research figure."""

import os
from pathlib import Path
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
import boundary
import figure
import near_threshold
import periodic
import pulses


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    for module in [boundary, pulses, near_threshold, periodic, figure]:
        module.main(dest)
