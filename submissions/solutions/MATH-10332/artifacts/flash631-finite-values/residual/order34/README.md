# Independent exclusion of cap 13 at order 34

The [68-letter word](upper.json) attains 14. The four rows of [coefficients.json](coefficients.json) provide the exact quadratic bounds below. A separate finite computation used these same matrix coefficients with a different enumeration based on branching on paid parity deficits. This replay uses integer triangular residual bounds and 10 complete outer mirror pairs before enumerating the rest of the reflection mismatch path. The shared [mathematical argument](../order63/README.md) gives the parity equations and proves their coverage.

| Interval for $h$ | Weighted lower bound | Outcome |
|---|---:|---|
| $[0,1/100]$ | $517667138679/40000000000$ | [Row 0](row-0.json), $0\le34^2h\le11$ |
| $[1/100,1/40]$ | $518629444737/40000000016$ | [Row 1](row-1.json), $12\le34^2h\le28$ |
| $[1/40,1/20]$ | $521991209635/39999999996$ | Excludes cap 13 |
| $[1/20,1]$ | $264527836923/20000000008$ | Excludes cap 13 |

| Row | Recursion nodes | Prefix and path combinations | Consistent systems | Assignments | Balanced | Cap-13 words |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 9,072,343 | 1,159,653 | 40,993 | 5,228,828 | 520,885 | 0 |
| 1 | 7,941,241 | 1,573,771 | 6,539 | 13,939 | 1,287 | 0 |

From the parent directory run `python -B verify.py 34` followed by `pwsh -NoProfile -File check.ps1 -Order 34`. Both surviving intervals are exhausted, which gives **$M(34)=14$**. [Recorded enumeration](enumeration.json)
