# The global minimum on twelve equal cells

For twelve fractional cell heights in $[0,1]$ with sum six, the minimum peak over all 23 signed lags is the value of the isolated polynomial root specified in the [stationary equations](../twelve-stationary/README.md). Its exact enclosure is

$$
0.38221413991034581074276947249586
\ \le F_6\le\
0.38221413991034581074276947249587.
$$

Exactly four profiles attain the minimum. Starting from the root profile, they are its reflection, its complement, their composition and the original profile. Shifts between cell boundaries interpolate the adjacent signed overlaps, so the conclusion also holds for the peak over continuous shifts of each twelve-step profile.

## Proof

Let $a_i$ be the heights. For mirror pairs write $e_i=a_i+a_{11-i}-1$ and $y_i=a_i-a_{11-i}$. Balance eliminates $e_5$ from the eleven independent coordinates. Define

$$U=\frac{22932848394620897549335258937}{60000000000000000000000000000}.$$

An explicit profile attains $U$, and the upper endpoint of the root enclosure is strictly smaller. A minimizer exists because the feasible set is compact and the peak is continuous. It suffices to consider profiles at or below $U$. The [weighted lower certificate](../twelve/README.md) bounds their even rim magnitude by $|e_0|\ge0.986$ and gives limits for the mirror differences and their partial sums. Complementation negates every coordinate. Reflection negates the odd coordinates $y_i$ while preserving $e_i$. Each operation preserves the maximum over signed lags. Every candidate therefore has a representative with $e_0\ge0.986$ and $y_4\ge0$. The replay derives all coordinate and prefix bounds for that representative from the weighted certificate.

The [exterior tree](outside-tree.json) divides this domain at explicit rational coordinates. On 39 leaves a rational quadratic form proves that the peak is at least $U$. Each form combines lower estimates for the signed-lag maximum, subtracts nonnegative products of valid linear constraints, and accounts for the bounded coordinates. Its positive definite matrix is certified by exact integer elimination. The scalar checker constructs these matrices by evaluating the original ordered cell products at basis vectors and their sums. The tree leaves nine further boxes. [Construction of the quadratic forms](../twelve-global/README.md)

In each remaining box use the [local growth theorem](../twelve-basin/README.md) at the complemented stationary root $c$. In its eleven linear coordinates the theorem covers $|A(x-c)|_j\leq w_j$ and gives a strictly positive quadratic increase away from $c$. To treat the exterior using only integer coefficients, write $D=10^6$ and let $r$ be a row of $DA$. Let $q$ and $\eta$ be a rational center and error for $r\cdot c$, derived from the root enclosure. For that row use

$$l=\lceil q+\eta-Dw_j\rceil,\qquad u=\lfloor q-\eta+Dw_j\rfloor.$$

If $l\le r\cdot x\le u$ then the local inequality in that coordinate holds for the actual root. Otherwise one of $l-r\cdot x\ge0$ and $r\cdot x-u\ge0$ holds. Both exterior tests include the boundary. The 22 halfspaces from the eleven rows therefore cover every point outside the local region, within each of the nine boxes.

The [face certificates](outside-faces.json) close all $9\times22=198$ cases. In 90 cases the maximum of the asserted linear form is strictly negative throughout its box, so the intersection is empty. In the other 108 cases the checker verifies a positive definite quadratic form, with the additional face inequality available among its nonnegative factors. Two of these certificates use a weaker halfspace that contains the required face. The checker requires the change to its constant term to be nonnegative.

Every candidate of peak below $U$ consequently belongs to the certified local region after normalization. There the peak exceeds its value at $c$ for every $x\ne c$. Thus the stationary root gives the global minimum. At the reference root $e_0=-1$ and $y_4<0$. Reflection changes the sign of $y_4$, complementation changes the sign of $e_0$, and their composition also changes $e_0$. All four images are distinct.

## Reproduction

Run `python -S -B verify_exterior.py` from this directory with Python 3.10 or later. The checker uses the Python standard library and the adjacent proof directories. It verifies the local root and its growth bound, the strict comparison with $U$, the initial localization, all tree splits, the inner and outer faces and every nonempty leaf matrix. A full replay reports 39 ordinary leaves, 9 remaining boxes, 108 face matrices and 90 empty intersections. [Integrated verifier](verify_exterior.py)
