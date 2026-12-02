"""Run the exact standard-library replays of the pure and decorated constructions."""

from pathlib import Path
import json
import subprocess
import sys


DIRECTORY = Path(__file__).resolve().parent


def main():
    results = {}
    for checker in ("pure/check.py", "check_zero_three.py", "check_one.py", "near2.py"):
        result = subprocess.check_output([sys.executable, "-I", "-B", checker],
                                         cwd=DIRECTORY, encoding="utf-8").strip()
        results[checker] = json.loads(result) if result.startswith("{") else result
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
