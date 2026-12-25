# A continuum exclusion for one-peak and one-trough profiles

Every balanced one-peak or one-trough profile on $[-1,1]$ has peak overlap at least **$0.3810548380479374\ldots$**. This includes measurable profiles with a peak or trough at any location, unequal flanks, jumps, or flat regions. Haugland's published symmetric 51-cell profile has a peak below **$0.380926853433086975$** in exact arithmetic. Thus either one-turn restriction strictly raises the infimum, even compared with the infimum over reflection-symmetric profiles. The separation does not require an attaining continuum minimizer. [Haugland's construction](https://arxiv.org/html/1609.08000) · [One-turn proof](onepeak/README.md) · [Exact comparison](radial/README.md#upper-witnesses-and-distance-from-monotonicity)

## Problem and bounds

A balanced profile is a measurable $f:[-1,1]\to[0,1]$ with $\int f=1$. Extend both $f$ and its complement on this interval by zero. The objective is the largest signed overlap

$$M(f)=\sup_{t\in\mathbb R}\int_{\mathbb R} f(x)\bigl(\mathbf1_{[-1,1]}(x+t)-f(x+t)\bigr)\,dx.$$

A one-peak profile is nondecreasing up to some $m\in[-1,1]$ and nonincreasing thereafter, up to changes on sets of measure zero. A one-trough profile is its complement. Reflection and complementation each interchange the two signs of the lag and preserve the peak. The radial-monotone class consists of reflection-symmetric profiles monotone in $|x|$ in either direction.

| Restricted class | Certified lower bound | Exact feasible upper, rounded upward |
| --- | ---: | ---: |
| One peak or one trough, any location | $912245294741647043041/2394000032685282000000$ | `0.381990998347979759` |
| Reflection-symmetric and monotone in distance from the center | `0.381663` | `0.381990998347979759` |

The same rational 501-cell profile gives both upper endpoints, since its radial monotonicity gives a single centered peak. The radial lower bound uses a separate certificate. The exact restricted infima and the unrestricted continuum minimum remain open. [Shared upper witness](radial/radial501.json) · [Exact replay output](verification.json)

## How the continuum classes are covered

For one-peak profiles, take cell averages on grids of size 32 and 40. If the true mode lies in a cell, the grid mode lies in that cell or one of its two neighbors. Ten rational matrix certificates cover pairs of candidate grid modes. A certificate can combine ordinary signed lags with a quadratic expression obtained by interpolating between the two signs. The interpolation coefficient depends on the word and is always in $[0,1]$. This gives stronger finite inequalities while preserving the total weight assigned to each lag distance.

The transfer error is bounded by within-cell variation on the two flanks. At a proposed mode cell, the variation of the rising and falling parts is confined to the two corresponding ranges of cells. The checker bounds each weighted variation term using exact clique numbers of finite graphs whose edges depend on lag distance. Motzkin and Straus's simplex bound gives the inequality for each graph. The resulting mode intervals cover all of $[-1,1]$. [Grid and transfer proof](onepeak/README.md) · [Motzkin and Straus, 1965](https://doi.org/10.4153/CJM-1965-053-6)

For the radial class, a center-decreasing profile is a mixture of centered interval indicators. Balance means that the mean radius is $1/2$. Independent randomized rounding of the radii preserves this mean. At aligned shifts, its one-sided error is bounded by the largest weight at a lag where a difference term crosses a grid boundary. On a 48-subdivision radius grid the exact error is below `0.000239061`. The rational matrix inequality then gives the stronger radial lower bound. [Radius representation, transfer, and finite certificate](radial/README.md)

### Formal rounding bound

For any finite probability law on radii in $[0,1]$, independently rounding two draws to the 48-cell grid increases the weighted overlap in the radial certificate by at most $45899667859/192000000261120$. The theorem first bounds the rounding error for every pair of cell positions, then averages that inequality with nonnegative masses summing to one. Its 97 lag weights are those in the radial certificate. Lean 4.36.0 checked the standalone file and the catalog's checker audited all 168 declarations. The matrix certificate uses the separate exact rational replay. Passing to arbitrary radius laws remains part of the written proof. [Lean theorem and definitions](RadialRounding.lean) · [Radial certificate](radial/README.md)

## Stability in $L^1$

For any two balanced profiles $f,g$, one has $|M(f)-M(g)|\le\|f-g\|_1$. Set $v=f-g$ and write $\bar f=\mathbf1_{[-1,1]}-f$. At each signed shift, the difference of overlaps is

$$\int v(x)\bar f(x+t)\,dx-\int g(x)v(x+t)\,dx.$$

In each integral, a function with values between zero and one is paired with a translate of $v$. Since $\int v=0$, each integral has absolute value at most $\|v\|_1/2$. Take the supremum over shifts to get the inequality. If a shape class has lower bound $B$, then $\|f-g\|_1\ge B-M(f)$ for every balanced $g$ in that class.

In particular, any balanced profile with peak at most Haugland's witness is at distance at least **`0.00012798`** from every balanced one-peak or one-trough profile, and at least **`0.00073614`** from every balanced radial-monotone profile. The exact comparison and both decimal inequalities are checked by the replay.

## Unequal variances and reconstruction from signed shifts

For every balanced profile with peak at most **0.380927**, the variances of the two colors differ by more than **0.0526**. The sign of this difference splits the sublevel into two nonempty pieces. Every weak-* continuous path between the pieces reaches a peak above **0.3815**. A fourth-moment identity gives both constants. [Variance bound and path barrier](structure/README.md)

The full curve of signed overlaps determines the profile almost everywhere up to reflecting the interval and interchanging the colors simultaneously. For rational equal-cell profiles, polynomial division and an exact square test recover all possibilities. Below the stated cap, exponential moments can be stably recovered after choosing the representative with larger second moment. Even among balanced binary profiles, two signed overlap curves can differ arbitrarily little at every shift while the profiles stay apart in $L^1$ under either choice of representative. [Exact reconstruction](structure/README.md#reconstruction-from-all-signed-shifts) · [Stability from approximate data](structure/stability.md)

## Earlier work and reproduction

Moser and Murdeshwar studied the functional overlap of a profile with the translation of its complement. Haugland's 1996 paper discusses the passage from finite partitions to the functional problem, and his 2016 paper supplies the published 51-cell comparison used here. White gives a lower bound for the unrestricted continuum problem. The printed Haugland heights sum to exact mass one, with maximum at signed cell lags $-2$ and $2$. [Moser and Murdeshwar, 1966](https://doi.org/10.4064/cm-15-1-93-97) · [Haugland, 1996](https://doi.org/10.1006/jnth.1996.0064) · [Haugland, 2016](https://arxiv.org/abs/1609.08000) · [Published 51-cell heights](https://www.neutreeko.net/mop/051.htm) · [White](https://arxiv.org/abs/2201.05704)

Run `python -S -B replay.py` from this directory. The standard-library replay checks the rational lower certificates, the shared upper witness, the literal Haugland comparison, the strict gaps, the fourth-moment bounds, finite reconstruction controls, and the numerical constants in the stability estimates. Numerical solvers were used to propose coefficients. All replay arithmetic is exact. [Replay command](replay.py) · [Saved output](verification.json) · [SHA-256 receipt](receipt.json)
