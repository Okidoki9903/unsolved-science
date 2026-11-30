#!/usr/bin/env python3
"""MATH-10138: the bound any statement of the disk covering problem must carry.

r(n) = smallest radius such that n disks of radius r(n) cover the unit disk.
Area gives n*pi*r^2 >= pi, i.e. r(n) >= n^{-1/2}. Equality would need the n
disks to be disjoint, because their total area equals the disk's area, and to
cover the disk; a disjoint union of n >= 2 disks is disconnected while the unit
disk is connected, so equality is impossible for n >= 2. Hence r(n) > n^{-1/2}.
"""
import math
print(f"{'n':>3} {'n^-1/2':>9} {'n*r^2':>7}")
for n in range(1, 13):
    r = 1 / math.sqrt(n)
    print(f"{n:>3} {r:>9.4f} {n*r*r:>7.3f}")
print("\nr(1) = 1 (one disk of radius 1).")
print("r is non-increasing and r(n) > n^-1/2 for every n >= 2.")
print("The exact values are known only for small n, which is why a bare")
print("definition with no bound and no target cannot be scored.")
