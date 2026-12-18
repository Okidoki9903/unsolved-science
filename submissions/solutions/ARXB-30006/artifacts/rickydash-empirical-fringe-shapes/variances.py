"""Supplement the empirical comparison with finite critical-model variance for all 13 shapes."""

import json
from pathlib import Path
import sys
import numpy as np
from shapes import IDS, SIZE, critical_visits, critical_count_variance


def run(dest):
    summary = json.loads((dest / "summary.json").read_text())
    n = max(p["tips"] for p in summary["panels"].values())
    visits = critical_visits(n)
    var = critical_count_variance(visits)
    size = np.array([SIZE[k] for k in IDS])
    out = {}
    for name, source in summary["panels"].items():
        n = source["tips"]
        sd = size * np.sqrt(var[n]) / n
        diff = np.array(source["proportions"]["mean"]) - source["finite_critical"]
        out[name] = {
            "critical_variance_of_counts": var[n].tolist(),
            "critical_sd_leaf_share_pp": (sd * 100).tolist(),
            "mean_observed_minus_critical_in_model_sd": (diff / sd).tolist(),
        }
    (dest / "finite-variance.json").write_text(json.dumps(out, indent=2) + "\n")
    return out


if __name__ == "__main__":
    print(
        {
            k: y["mean_observed_minus_critical_in_model_sd"][0]
            for k, y in run(Path(sys.argv[1])).items()
        }
    )
