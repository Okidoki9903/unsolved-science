"""Check the referee's literal equality example and its parent incidences."""
from collections import Counter
from itertools import combinations

rows = [(0, 1, 3), (0, 8, 20), (0, 10, 21), (0, 17, 22),
        (0, 7, 23), (0, 9, 24), (1, 5, 19), (2, 15, 21)]
parents = [0, 0, 0, 0, 0, 1, 21]
known = set(rows[0])
for parent, row in zip(parents, rows[1:]):
    if set(row) & known != {parent} or len(set(row)) != 3:
        raise ValueError("wrong parent or repeated label")
    known.update(row)
if len(known) != 17 or min(known) != 0 or max(known) != 24:
    raise ValueError("wrong vertex labels")
differences = sorted(abs(a-b) for row in rows for a, b in combinations(row, 2))
if differences != list(range(1, 25)):
    raise ValueError("wrong edge differences")
incidence = Counter(v for row in rows for v in row)
if incidence[5] != 1 or incidence[19] != 1 or incidence[21] != 2:
    raise ValueError("wrong pendant or shared maximum")
if len(rows)-1 != 2*3+1:
    raise ValueError("wrong equality order")
print("PASS: equality example, edge differences, parents and pendant incidences")
