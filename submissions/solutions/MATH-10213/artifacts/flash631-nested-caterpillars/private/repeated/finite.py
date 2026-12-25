"""Check every smaller ordinary repeated-private attachment site."""

import json
from pathlib import Path
from runpy import run_path


LITERAL = run_path(str(Path(__file__).with_name("literal.py")))


if __name__ == "__main__":
    report = {}
    for r in (0, 1):
        for m in range(1, 64):
            LITERAL["finite"](m, r)
        report[str(r)] = {"orders": 63, "maximumOrder": 252 + r,
                          "verifiedSitesUpToReflection": 63 * (63 + r)}
    print(json.dumps(report))
