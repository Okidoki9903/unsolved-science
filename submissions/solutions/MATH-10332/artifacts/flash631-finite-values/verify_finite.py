"""Verify the finite minimum-overlap certificates, using only the Python standard library."""

from collections import Counter
import json
from pathlib import Path


def propagated(limit):
    # Index zero is a placeholder. Entries 1..33 are the cited OEIS table.
    upper = [0,1,1,2,2,3,3,3,4,4,5,5,5,6,6,6,7,7,8,8,8,9,9,10,10,10,11,11,11,12,12,13,13,13]
    for n in range(len(upper),limit+1):
        dilations = [upper[d]*(n//d) for d in range(1,n) if n%d == 0]
        upper.append(min(upper[-1]+1,min(dilations)))
    return upper


def check(row):
    n, peak, word = row["n"], row["maximum"], row["word"]
    if type(n) is not int or type(peak) is not int or n <= 0:
        raise ValueError("Invalid order or claimed maximum")
    if len(word) != 2*n or set(word) != {"0", "1"} or word.count("1") != n:
        raise ValueError(f"Invalid balanced partition at n={n}")
    a = [i+1 for i,c in enumerate(word) if c == "1"]
    b = [i+1 for i,c in enumerate(word) if c == "0"]
    diffs = Counter(x-y for x in a for y in b)
    # A second method uses integer bit masks, with bit 0 for position 1.
    amask = int(word[::-1],2)
    bmask = ((1 << (2*n))-1) ^ amask
    for gap in range(2*n):
        if (amask & (bmask << gap)).bit_count() != diffs[gap]:
            raise ValueError(f"Positive-shift discrepancy at {gap}")
        if (bmask & (amask << gap)).bit_count() != diffs[-gap]:
            raise ValueError(f"Negative-shift discrepancy at {-gap}")
    # Published external theorem: c >= 0.379005. Its finite consequence
    # M(n) >= ceil(379005*n/10^6) is proved in README.md.
    lower = (379005*n + 999999)//1000000
    if sum(diffs.values()) != n*n or max(diffs.values()) != peak or peak != lower:
        raise ValueError(f"The bounds do not match at n={n}")
    return {"n":n, "M":peak, "ordered_pairs":n*n,
            "maximizing_shifts":sorted(k for k,v in diffs.items() if v == peak)}


if __name__ == "__main__":
    path = Path(__file__).resolve().with_name("certificates.json")
    rows = json.loads(path.read_text(encoding="utf-8"))
    if not rows or len({r["n"] for r in rows}) != len(rows):
        raise ValueError("Empty table or repeated order")
    bounds = propagated(max(r["n"] for r in rows))
    results = [check(r) for r in rows]
    for result in results:
        result["propagated_upper"] = bounds[result["n"]]
        if result["M"] >= result["propagated_upper"]:
            raise ValueError("The witness does not improve the stated comparison")
    print(json.dumps(results,indent=2))
