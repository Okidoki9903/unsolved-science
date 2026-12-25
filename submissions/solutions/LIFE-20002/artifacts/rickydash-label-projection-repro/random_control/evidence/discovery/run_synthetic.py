"""Run synthetic seed checks; no official-resource predictions or scores."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "task_random_control/src/control_methods/random_labels"
shutil.copy2(SOURCE / "script.py", ROOT / "random_labels_script.py")
shutil.copy2(SOURCE / "test_seed.py", ROOT / "test_seed_snapshot.py")
wrapper = ROOT / "execute_test.py"
wrapper.write_text(
    "import json,sys\nfrom pathlib import Path\n"
    "source=Path(sys.argv[1]).read_text()\n"
    "before,rest=source.split('## VIASH START',1)\n"
    "_,after=rest.split('## VIASH END',1)\n"
    "exec(compile(before+after,sys.argv[1],'exec'),{'meta':json.loads(sys.argv[2])})\n"
)
environment = {**os.environ, "PATH": str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"],
               "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
meta = {"executable": str(ROOT / "executable/random_labels"), "resources_dir": str(ROOT)}
commands = [
    ("new_help", [meta["executable"], "--help"]),
    ("old_seed_argument", [str(ROOT / "original-executable/random_labels"), "--seed", "0"]),
    ("synthetic_seed_regression", [sys.executable, str(wrapper), str(ROOT / "test_seed_snapshot.py"), json.dumps(meta)]),
]
outcomes = []
for name, command in commands:
    run = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=environment)
    (ROOT / f"{name}.log").write_text(run.stdout)
    outcomes.append({"name": name, "command": command, "exit_code": run.returncode, "log": f"{name}.log"})
    print(name, "exit", run.returncode, flush=True)
    print(run.stdout[-1000:], flush=True)
report = {"execution": "Native Viash-generated executable, synthetic regression Python harness; not the complete registered suite",
          "sources": {name: hashlib.sha256((SOURCE / name).read_bytes()).hexdigest()
                      for name in ("script.py", "config.vsh.yaml", "test_seed.py")},
          "outcomes": outcomes}
(ROOT / "outcomes.json").write_text(json.dumps(report, indent=2) + "\n")
if outcomes[0]["exit_code"] != 0 or outcomes[1]["exit_code"] == 0 or outcomes[2]["exit_code"] != 0:
    raise SystemExit(1)
