"""Recreate exploratory metric input-pair probes with full production H5AD I/O.

This runs direct Python, not Viash or a container. Only the Viash parameter block
is replaced. All inputs, score files, subprocess logs and source snapshots remain
under --output; an existing output directory is never overwritten.
"""

import argparse
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

import anndata as ad
import numpy as np
import pandas as pd


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def solution(ids):
    n = len(ids)
    return ad.AnnData(
        obs=pd.DataFrame(
            {"label": pd.Categorical(["A", "B"] * (n // 2), categories=["A", "B"]),
             "batch": pd.Categorical(["batch"] * n)}, index=ids),
        var=pd.DataFrame({"feature_id": ["g"], "feature_name": ["G"], "hvg": [True], "hvg_score": [1.]}, index=["g"]),
        layers={"counts": np.ones((n, 1), dtype=int), "normalized": np.ones((n, 1), dtype=float)},
        obsm={"X_pca": np.ones((n, 1))},
        uns={"dataset_id": "synthetic_cell_identity", "normalization_id": "synthetic",
             "dataset_name": "Synthetic cell identity fixture", "dataset_summary": "Software correctness only",
             "dataset_description": "Software correctness only", "dataset_organism": "synthetic"},
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = args.output.resolve()
    root.mkdir(parents=True, exist_ok=False)
    sources = root / "sources"
    sources.mkdir()
    source_hashes = {}
    for metric in ("accuracy", "f1"):
        source = args.repo / "src" / "metrics" / metric / "script.py"
        snapshot = sources / f"{metric}.py"
        snapshot.write_bytes(source.read_bytes())
        source_hashes[metric] = sha(snapshot)
    wrapper = root / "invoke.py"
    wrapper.write_text(
        "import json,sys\nfrom pathlib import Path\n"
        "source=Path(sys.argv[1]).read_text()\n"
        "before,rest=source.split('## VIASH START',1)\n"
        "_,after=rest.split('## VIASH END',1)\n"
        "exec(compile(before+after,sys.argv[1],'exec'),"
        "{'par':json.loads(sys.argv[2]),'meta':{'name':sys.argv[3]}})\n"
    )
    cases = [
        ("valid", ["a", "b", "c", "d"], ["A", "B", "A", "B"], None, {}),
        ("duplicate-correct", ["dup", "dup", "c", "d"], ["A", "B", "A", "B"], None, {}),
        ("duplicate-permuted", ["dup", "dup", "c", "d"], ["B", "A", "A", "B"], None, {}),
        ("reordered", ["a", "b", "c", "d"], ["B", "A", "B", "A"], ["d", "c", "b", "a"], {}),
        ("wrong-dataset", ["a", "b", "c", "d"], ["B", "A", "A", "B"], None,
         {"dataset_id": "another_dataset", "normalization_id": "another_normalization"}),
        ("empty", [], [], None, {}),
    ]
    results = []
    for name, ids, labels, predids, metadata in cases:
        directory = root / name
        directory.mkdir()
        truth = solution(ids)
        prediction = ad.AnnData(
            obs=pd.DataFrame({"label_pred": pd.Categorical(labels, categories=["A", "B"])},
                             index=ids if predids is None else predids),
            uns={"dataset_id": truth.uns["dataset_id"], "normalization_id": truth.uns["normalization_id"],
                 "method_id": "synthetic", **metadata},
        )
        truth.write_h5ad(directory / "solution.h5ad")
        prediction.write_h5ad(directory / "prediction.h5ad")
        for metric in ("accuracy", "f1"):
            output = directory / f"{metric}.h5ad"
            par = {"input_solution": str(directory / "solution.h5ad"),
                   "input_prediction": str(directory / "prediction.h5ad"), "output": str(output)}
            command = [sys.executable, str(wrapper), str(sources / f"{metric}.py"), json.dumps(par), metric]
            run = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 env={**os.environ, "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"})
            (directory / f"{metric}.log").write_text(run.stdout)
            row = {"case": name, "metric": metric, "exit_code": run.returncode,
                   "output_exists": output.exists(), "command": command}
            if output.exists():
                value = ad.read_h5ad(output).uns
                row.update({"metric_ids": np.atleast_1d(value["metric_ids"]).tolist(),
                            "metric_values": [float(x) if np.isfinite(x) else "NaN" for x in np.atleast_1d(value["metric_values"])],
                            "output_dataset_id": value["dataset_id"],
                            "output_normalization_id": value["normalization_id"], "output_sha256": sha(output)})
            else:
                row["error"] = run.stdout.splitlines()[-1]
            results.append(row)
    report = {"execution": "Direct Python; Viash parameter block replaced; no containers",
              "python": platform.python_version(), "repo_head": subprocess.check_output(
                  ["git", "-C", str(args.repo), "rev-parse", "HEAD"], text=True).strip(),
              "source_sha256": source_hashes,
              "dependencies": {name: importlib.metadata.version(name) for name in ("anndata", "numpy", "pandas", "scikit-learn")},
              "nonfinite_encoding": "NaN values are represented by the string NaN; raw H5AD files preserve floats",
              "results": results}
    (root / "report.json").write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    print(json.dumps([{k: row[k] for k in ("case", "metric", "exit_code", "output_exists", "metric_values", "error") if k in row}
                      for row in results], indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
