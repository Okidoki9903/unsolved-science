"""Check the old seed flag with all required synthetic file arguments supplied."""

import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
source = (ROOT / "test_seed_snapshot.py").read_text().split("with tempfile.TemporaryDirectory() as temp:", 1)[0]
scope = {}
exec(compile(source, str(ROOT / "test_seed_snapshot.py"), "exec"), scope)
directory = ROOT / "old_cli_inputs"
directory.mkdir(exist_ok=False)
train, query = scope["fixture"](8, "train"), scope["fixture"](32, "query")
train.obs["label"] = scope["pd"].Categorical(["A"] * 6 + ["B"] * 2)
solution = query.copy()
solution.obs["label"] = scope["pd"].Categorical(["solution_only"] * query.n_obs)
solution.uns.update({"dataset_name": "Synthetic discovery", "dataset_summary": "Software test only",
                     "dataset_description": "No biological data."})
for name, data in (("train", train), ("test", query), ("solution", solution)):
    data.write_h5ad(directory / f"{name}.h5ad")
command = [str(ROOT / "original-executable/random_labels")]
for name in ("train", "test", "solution"):
    command.extend([f"--input_{name}", str(directory / f"{name}.h5ad")])
output = directory / "prediction.h5ad"
command.extend(["--output", str(output), "--seed", "0"])
run = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                     env={**os.environ, "PATH": str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]})
(ROOT / "old_valid_seed_argument.log").write_text(run.stdout)
report = {"command": command, "exit_code": run.returncode, "output_exists": output.exists()}
(ROOT / "old_valid_seed_argument.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
print(run.stdout)
