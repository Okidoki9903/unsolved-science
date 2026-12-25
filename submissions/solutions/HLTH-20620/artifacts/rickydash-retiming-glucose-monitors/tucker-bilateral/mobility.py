"""Post-analysis diagnostic of which primary pairs could change partners at 15 minutes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

from decode import stored_daily_arms
from fetch import MANIFEST, read_checked
from recheck import day_lookup, time_dp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fixed_window import fixed_cost


def inspect(directory):
    totals = Counter()
    for entry in MANIFEST["files"]:
        arms = stored_daily_arms(read_checked(directory, entry))
        left, right = map(day_lookup, arms)
        for day in sorted(left.keys() & right.keys()):
            x, y = left[day], right[day]
            path = next(time_dp(x, y, 450))
            if len(path) < 48:
                continue
            t, u = np.asarray(path).T
            lag = abs(t[:, None] - u)
            edges = lag <= 900
            assert np.all(edges.diagonal())
            # A permutation moving a point uses a directed cycle through that point.
            _, component = connected_components(csr_matrix(edges), directed=True, connection="strong")
            movable = np.bincount(component)[component] > 1
            # Independent ordered-axis test for the same set of movable indices.
            neighbours = np.diag(edges, 1) & np.diag(edges, -1)
            assert np.array_equal(movable, np.r_[False, neighbours] | np.r_[neighbours, False])
            a, b = [x[i] for i in t], [y[j] for j in u]
            cost = abs(np.subtract.outer(a, b))
            best = fixed_cost(cost, lag, 900)["cost_sum"]
            improved = bool(best < int(np.trace(cost)))
            assert not improved or movable.any()
            totals.update(days=1, pairs=len(t), days_with_an_alternative=int(movable.any()),
                          pairs_that_can_change_partner=int(movable.sum()), days_with_strict_improvement=int(improved))
    return dict(totals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    print(json.dumps(inspect(parser.parse_args().directory), indent=2))
