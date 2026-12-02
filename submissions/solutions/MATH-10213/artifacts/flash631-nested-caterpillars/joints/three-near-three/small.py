"""Build and score every small hooked three-joint placement up to reflection."""

from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
from runpy import run_path


SHARED = Path(__file__).resolve().parents[1] / "two-near-three"
SCAN = run_path(str(SHARED / "scan.py"))


def words(s, sites):
    multiplicity = Counter(sites)
    word = "".join("RL"[i % 2] * (1 + multiplicity[i]) for i in range(4 * s - 5))
    reverse = word[::-1]
    if reverse[0] == "L":
        reverse = reverse.translate(str.maketrans("RL", "LR"))
    return tuple(dict.fromkeys((word, reverse)))


def small_cases():
    distinct = repeated = 0
    for s in range(2, 8):
        n = 4 * s - 1
        last = 4 * s - 6
        templates = tuple(SCAN["templates"](s, 3))
        for sites in combinations_with_replacement(range(last + 1), 3):
            if sites > tuple(last - x for x in reversed(sites)):
                continue
            for row in templates:
                for word in words(s, sites):
                    result = SCAN["match_prefix"](n, row[1], row[2], word)
                    if result is not None:
                        SCAN["literal"](s, result, word)
                        break
                else:
                    continue
                break
            else:
                raise ValueError("no small literal labeling", s, sites)
            distinct += len(set(sites)) == 3
            repeated += len(set(sites)) < 3
    return {"orders": list(range(7, 28, 4)), "distinctSiteCases": distinct, "repeatedSiteCases": repeated}


if __name__ == "__main__":
    print(json.dumps(small_cases()))
