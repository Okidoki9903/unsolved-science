"""Show the original full script ignores an extra seed parameter deterministically.

Only synthetic inputs are used. This direct Python probe controls the incoming
global NumPy state; it does not rely on unrelated unseeded processes differing.
"""

import contextlib
import hashlib
import io
import json
from pathlib import Path

import anndata as ad
import numpy as np

ROOT = Path(__file__).resolve().parent
source_path = ROOT / "original_random_labels_script.py"
before, marker, rest = source_path.read_text().partition("## VIASH START")
assert marker
_, marker, after = rest.partition("## VIASH END")
assert marker
code = compile(before + after, str(source_path), "exec")
results = []
for ambient in (1, 2):
    directory = ROOT / f"original_seed_zero_ambient_{ambient}"
    directory.mkdir(exist_ok=False)
    par = {"input_train": str(ROOT / "old_cli_inputs/train.h5ad"),
           "input_test": str(ROOT / "old_cli_inputs/test.h5ad"),
           "input_solution": str(ROOT / "old_cli_inputs/solution.h5ad"),
           "output": str(directory / "prediction.h5ad"), "seed": 0}
    reference = np.random.RandomState(ambient)
    expected = reference.choice(["A", "B"], size=32, replace=True, p=[0.75, 0.25])
    np.random.seed(ambient)
    log = io.StringIO()
    with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
        exec(code, {"par": par, "meta": {"name": "random_labels"}})
    (directory / "execution.log").write_text(log.getvalue())
    actual_state, expected_state = np.random.get_state(), reference.get_state()
    assert actual_state[0] == expected_state[0]
    np.testing.assert_array_equal(actual_state[1], expected_state[1])
    assert actual_state[2:] == expected_state[2:]
    output = ad.read_h5ad(par["output"])
    assert output.obs["label_pred"].tolist() == expected.tolist()
    assert output.obs_names.tolist() == [f"query_{i}" for i in range(32)]
    output.obs[["label_pred"]].to_csv(directory / "prediction.csv", index_label="cell_id")
    results.append({"supplied_seed": 0, "ambient_seed": ambient,
                    "predictions": output.obs["label_pred"].tolist(),
                    "matches_ambient_reference": True, "global_state_matches_after_legacy_draw": True})
assert results[0]["predictions"] != results[1]["predictions"]  # fixed, controlled streams
report = {"execution": "Original full Python body with Viash parameter block replaced; synthetic inputs only",
          "source_sha256": hashlib.sha256(source_path.read_bytes()).hexdigest(),
          "results": results}
(ROOT / "controlled_ignored_seed.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
