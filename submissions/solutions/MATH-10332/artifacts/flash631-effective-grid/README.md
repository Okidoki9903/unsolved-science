# How accurately can an equal grid approximate Erdős’s minimum overlap?

Let $\mu$ be the limiting Erdős minimum-overlap constant. Divide $[0,2]$ into $2n$ equal cells and assign each cell a height between zero and one. The height gives one color's density and its complement gives the other color's density. Require total mass one of each color. Write $F_n$ for the smallest achievable peak of their directed overlap across all shifts, including zero. Then for every $n\ge1$,

$$0\le F_n-\mu<1/n.$$

There is also an entirely finite search using integer heights. Fix $q\ge1$ and restrict the heights to multiples of $1/q$. Write $F_{n,q}$ for the resulting **global** minimum. The theorem gives

$$F_{n,q}-1/n-1/q<\mu\le F_{n,q}.$$

For instance, with $n=q=2000$ this gives width $0.001$. A sharper balanced rounding argument already gives this width at $n=2000,q=166$. Both examples require a certified global minimum. Exhaustive enumeration at either size would involve an impractically large number of profiles. An isolated feasible profile supplies the upper endpoint only. [Balanced rounding argument and controls](rounding/README.md)

## Proof

Extend the two color densities by zero to a circle of length four. Convolution with a nonnegative trigonometric polynomial averages the overlap over translations. Sample the smoothed densities at $4n$ equally spaced midpoints. With a polynomial of degree at most $2n-1$, the midpoint sum integrates every product in the sampled overlap exactly. Every original density therefore gives a feasible point in a finite lower optimization, denoted by $L_n(K)$.

Discard the exterior samples and distribute their missing masses back into the interior. The overlap at any one shift increases by at most the total mass added. For an explicit sine window $K$ this cost is strictly below $1/n$. Thus

$$L_n(K)\le\mu\le F_n\le L_n(K)+\delta_n(K),\qquad \delta_n(K)<1/n.$$

The argument applies even when the original density is irregular. The integer-height result follows by rounding while preserving each color's mass. [Mathematical argument and conventions](theorem/README.md) · [Uniform bound and optimal kernel](kernel/README.md)

## Binary words

The original minimum $M(n)$ uses binary words with $n$ ones and $n$ zeros. Rounding a fractional optimizer to this class gives, for $b_n=\min\{1/2,\mu+1/n\}$,

$$
0\le\frac{M(n)}n-\mu\le
\frac1n+\sqrt{\frac{2b_n(1-b_n)\log(4n-2)}n}
+\frac{\log(4n-2)}{3n}+\sqrt{\frac{b_n}n}.
$$

Each fixed nonzero lag count under independent rounding has the distribution of a sum of at most $n$ independent Bernoulli variables. A weighted path matching polynomial gives this distribution and bounds its variance. Concentration and balance repair then give the displayed bound, with asymptotic leading coefficient below $0.687$ for the term $\sqrt{\log n/n}$. Two deterministic algorithms round rational fractional profiles with exact arithmetic. [Binary rounding proof and algorithms](binary-rate/README.md)

## What was checked

- The written proof establishes the analytic transfer for every positive $n$. The Lean proof verifies the finite mass restoration and its simultaneous overlap bound for all cyclic shifts in the stated ordered-ring model. The catalog checker compiled and kernel-rechecked 77 declarations in Lean 4.36.0. [Lean theorem and scope](formal/README.md)
- The least possible boundary loss for this sampling procedure is the smallest eigenvalue of an explicit matrix. Integer certificate vectors and interval arithmetic enclose that loss to width $10^{-12}$ at ten orders through $n=256$. A separate calculation checked all ten intervals. [Kernel certificates](kernel/README.md) · [Independent checks](audit/README.md)
- Exact rational certificates enclose the lower optimization $L_n$ for a second kernel at orders two through eight. The lower endpoints hold for every feasible profile. The upper endpoints each have an explicit feasible profile. These small examples leave the best known bounds for $\mu$ unchanged. [Certificates and checked outputs](audit/README.md)
- The standard-library example enumerates every balanced profile on a specified small rational grid and checks its count by inclusion-exclusion. At $n=2,q=4$ it tests all 85 profiles and gives $F_{2,4}=13/32$. [Enumeration program](rational_grid.py)
- The binary checker enumerates the independent rounding law on 165 small fractional inputs, checks 3,116 signed lag moments, runs both deterministic methods, and checks balance repair in both directions on 242 imbalanced words. Run it with `python -S -B binary-rate/check_binary_rate.py`. [Binary replay record](binary-rate/verification.json)

From this directory, `python -B rational_grid.py 2 4` checks the last example. Run `python -B kernel/verify_kernel.py` for the optimal-kernel intervals and `python -B audit/transfer_bounds.py` for the certified lower optimizations. The kernel intervals require `python-flint`; the rational optimization examples use the Python standard library. The other proof files give their replay commands.

## Earlier work

Swinnerton-Dyer’s continuum characterization, reported by Haugland, identifies the binary limiting problem with the fractional continuum one. Haugland used step profiles to bound the limit from above. Zanghi explicitly asked about the reverse bound from an equal-cell optimum and described why directly averaging a density in each cell can fail. Here positive smoothing precedes exact midpoint integration; the error comes from restoring the boundary masses. White’s and Samar’s continuum lower bounds use different finite relaxations. This submission claims an approximation theorem and its verification, without asserting historical priority. [Haugland](https://arxiv.org/abs/1609.08000) · [Zanghi, section 8](https://www.benzanghi.com/blog/erdos-minimum-overlap-technical) · [White](https://arxiv.org/abs/2201.05704) · [Samar’s pinned certificate](https://github.com/jsamar/erdos-min-overlap-record/tree/3930d3ab82189a9cb525a9bc300035c54a43a069/c1b_lower_n500_v3)
