"""Exact next-term bounds for sequentially differential distributive lattices.

No points or ideals are enumerated. See moments.md for the double counting
argument. All coefficients, multiplicities and thresholds are integers.
"""

from math import comb


def invert(moments):
    """Recover counts indexed by size from their binomial moments."""
    counts = list(moments)
    for k in reversed(range(len(counts))):
        for j in range(k):
            counts[j] -= counts[k] * comb(k, j)
    return counts


def analyze(r):
    """Check a finite prefix. Include the next rank and its minimum parameter.

    A threshold of None means that rank is absent, so its parameter is free.
    A feasible last value can terminate the lattice. In the unbounded table
    None means that continuation to unbounded rank is impossible.
    """
    rows, degrees, thresholds, unbounded = {}, [], [], []
    # Every entry is the number of jointly available successors at a
    # previously tested pair. Store only nonempty classes.
    successors = {}
    for n in range(len(r) + 1):
        threshold = 0 if n == 0 else None
        for s in range(n):
            m = n - s
            total = sum(count * comb(r[s] + h, m)
                        for h, count in enumerate(degrees[s]) if count)
            marked = [sum(count * comb(available, m)
                          for count, available in successors[s - t, t])
                      for t in range(1, s + 1)]
            row = invert([total] + marked)
            rows[s, m] = row
            # The leading term of the new difference is the unknown r[n].
            offset = 2 * (m == 1) + sum((-1) ** j * comb(m, j) * r[n - j]
                                        for j in range(1, m + 1))
            active = []
            for k, count in enumerate(row):
                if count:
                    need = -offset - (-1) ** m * k
                    threshold = need if threshold is None else max(threshold, need)
                    if n < len(r):
                        active.append((count, r[n] - need))
            successors[s, m] = active
        moments = [0] + [sum(rows[n - t, t]) for t in range(1, n + 1)]
        moments[0] = 1 if not n else sum((-1) ** (t + 1) * moments[t]
                                       for t in range(1, n + 1))
        degrees.append(invert(moments))
        thresholds.append(threshold)
        if threshold is None:
            unbounded.append(None)
        else:
            minimum = next(h for h, count in enumerate(degrees[n]) if count)
            unbounded.append(max(threshold, 1 - minimum))
        if n < len(r) and threshold is not None and r[n] < threshold:
            raise ValueError(f"rank {n} needs at least {threshold}, got {r[n]}")
    return {"rows": rows, "thresholds": thresholds, "degrees": degrees,
            "unbounded": unbounded}


if __name__ == "__main__":
    import sys

    prefix = list(map(int, sys.argv[1:]))
    data = analyze(prefix)
    print("Minimum parameters through the next rank", data["thresholds"])
    print("Minimum for unbounded continuation", data["unbounded"][-1])
    print("Rank sizes", [sum(level) for level in data["degrees"]])
