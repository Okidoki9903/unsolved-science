#!/usr/bin/env python3
"""Independent exact-integer check of the OP6 sequence (not part of the Lean proof)."""
A = ((0, 3, 2), (0, 1, 3), (3, 3, 4))
det = (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
       - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
       + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
assert det == 21
v, orders, diff = (1, 1, 1), [], []
for k in range(2001):
    orders.append(min(v))
    diff.append(v[0] - v[1])
    assert v[2] >= max(v[0], v[1])
    if k >= 1:
        assert v[0] % 3 == 2 and v[1] % 3 == 1
        assert orders[k] % 3 == (2 if v[0] < v[1] else 1)
    v = tuple(sum(a * b for a, b in zip(row, v)) for row in A)
assert orders[:7] == [1, 4, 32, 235, 1633, 11453, 80218]
assert all(diff[k + 2] == -2 * diff[k + 1] - 3 * diff[k] for k in range(1999))
# no period up to 400 for the residue pattern on the second half of the range
signs = [o % 3 for o in orders]
assert all(any(signs[k] != signs[k + p] for k in range(1000, 1600)) for p in range(1, 401))
print("OP6 sequence check passed: det", det, "orders", orders[:7])
