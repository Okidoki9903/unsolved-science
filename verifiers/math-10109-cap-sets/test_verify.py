"""Tests for verify.py (reference implementation of exact_numeric_verifier).

Run: python3 test_verify.py
Covers: valid small cap sets, a violating line, format errors (bad length,
out-of-range coordinate, duplicate), the bundled FunSearch 512-set, and
Holden's bundled 1104-set via the CSV path. All test data lives in this
directory; no paths outside the repo are used.
Exit code 0 iff all tests pass.
"""

import json
import subprocess
import sys
import tempfile
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify import verify, load_json, load_csv  # noqa: E402

PASS = []
HERE = os.path.dirname(os.path.abspath(__file__))


def check(name, cond):
    PASS.append((name, bool(cond)))
    print(("PASS " if cond else "FAIL ") + name)


def to_points(base3_ints, n):
    return [[(v // (3 ** k)) % 3 for k in range(n)] for v in base3_ints]


def main():
    # 1. {0,1}^3 is a cap set of size 8.
    pts = [list(p) for p in __import__("itertools").product([0, 1], repeat=3)]
    check("{0,1}^3 valid", verify(3, pts)["verdict"] == "VALID_CAP_SET")

    # 2. The a(3)=9 construction from Phase 0 Branch C.
    pts = to_points([0, 1, 3, 4, 9, 10, 14, 17, 23], 3)
    v = verify(3, pts)
    check("9-cap valid", v["verdict"] == "VALID_CAP_SET" and v["checked_pairs"] == 36)

    # 3. A whole line is not a cap set; witness must be the line itself.
    v = verify(3, [[0, 0, 0], [1, 0, 0], [2, 0, 0]])
    check("line rejected", v["verdict"] == "NOT_A_CAP_SET"
          and set(map(tuple, v["witness"].values())) ==
          {(0, 0, 0), (1, 0, 0), (2, 0, 0)})

    # 4. Format errors.
    check("bad length", verify(3, [[0, 0]])["verdict"] == "FORMAT_ERROR")
    check("bad coordinate", verify(3, [[0, 0, 3]])["verdict"] == "FORMAT_ERROR")
    check("duplicate", verify(3, [[0, 0, 0], [0, 0, 0]])["verdict"] == "FORMAT_ERROR")
    check("empty set valid", verify(3, [])["verdict"] == "VALID_CAP_SET")

    # 5. FunSearch 512-set (bundled example) via a temp JSON file.
    fs_path = os.path.join(HERE, "example_funsearch_512.json")
    loaded, err = load_json(fs_path)
    assert err is None, err
    v = verify(*loaded)
    check("FunSearch 512 valid", v["verdict"] == "VALID_CAP_SET"
          and v["size"] == 512 and v["checked_pairs"] == 512 * 511 // 2)

    # 6. Holden 1104-set via the CSV path (bundled example).
    h_path = os.path.join(HERE, "example_holden_1104.csv")
    loaded, err = load_csv(h_path)
    assert err is None, err
    v = verify(*loaded)
    check("Holden 1104 valid (CSV)", v["verdict"] == "VALID_CAP_SET"
          and v["size"] == 1104)

    # 7. CLI exit codes: 0 valid, 1 not-a-cap, 2 format error.
    # Resolve the script relative to this test file, not the cwd.
    script = os.path.join(HERE, "verify.py")
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump({"n": 3, "points": [[0, 0, 0], [1, 0, 0], [2, 0, 0]]}, f)
        tmp = f.name
    r = subprocess.run([sys.executable, script, tmp],
                       capture_output=True, text=True)
    check("CLI exit 1 on violation", r.returncode == 1
          and json.loads(r.stdout)["verdict"] == "NOT_A_CAP_SET")
    os.unlink(tmp)

    failed = [n for n, ok in PASS if not ok]
    print("---- %d/%d passed ----" % (len(PASS) - len(failed), len(PASS)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
