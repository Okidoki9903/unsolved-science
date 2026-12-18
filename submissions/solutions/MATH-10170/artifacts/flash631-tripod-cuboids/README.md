# A tripod packing exponent above 1.55906694

Let $f(n)$ be the largest number of positive-axis tripods with centers on an $n\times n\times n$ integer grid and arms of $n$ cells. Write $\rho_3=\sup_{n\ge2}\log f(n)/\log n$. The certificate proves

$$\rho_3>\frac{6856848916047}{4398046511104}>1.55906694.$$

Shuma Sato reported $\rho_3>1.558737$ from a family of 1,882 open cuboids. This construction keeps all 1,882 cuboids, extends 176 of them in boundary order, and splits 32 elementary intervals before reoptimizing the widths. At the test exponent the original family has a volume-power sum below one and the modified family has a sum above one. [Sato’s manuscript](https://hexagonmath.org/pdf/2611.01237v3) · [Source certificates](https://raw.githubusercontent.com/aomussi/ai-math-open-problems/ec547e4bd7301927a3208579792f146a16aac306/results/green-problem-88/certificate/README.md)

## Construction

Sato's data list each axis as a sequence of positive widths and each cuboid as three pairs of boundary indices. To find the possible extensions of one interval, hold its other two intervals fixed. Some other cuboids are already separated from it in the same direction on both fixed axes. For the rest, preserve every existing separation on the moving axis. This bounds each movable end by the nearest constrained boundary, or by the edge of the grid.

Individual enlargements can conflict when used together. Enumerate face choices within the allowable ranges and retain the variants compatible with every other source cuboid. A graph connects cuboids whose variants can conflict. In each connected component, use bounded branching to choose one compatible variant per cuboid, ranked by the sum of powered volumes. The finer grid splits original intervals in the ranges of movable faces to allow intermediate choices. The final grid has 352, 356, and 355 elementary intervals.

Alternate the face choices with changes to the elementary widths on each axis. For one axis with the other two fixed, the contribution of each cuboid is a constant times a concave power of its interval length. Jensen's inequality gives a separable lower estimate that agrees with the sum at the current widths. Maximizing that estimate gives the next width proposal. The selected widths are rounded to positive integers summing to $10^9$ on each axis.

**certificate.json** records the original elementary intervals to split, the 176 replacements by zero-based source position, and the three width lists. A split inserts a new boundary within its original interval. The verifier uses the resulting boundary order to remap the original cuboids before applying the replacements. The source data are from Shuma Sato's pinned commit **ec547e4bd7301927a3208579792f146a16aac306**, with SHA-256 digest **107223f71a138809abe458e1540ec231b06ff43018de708d958b6c75196d8425**. [Original cuboid data](https://raw.githubusercontent.com/aomussi/ai-math-open-problems/ec547e4bd7301927a3208579792f146a16aac306/results/green-problem-88/certificate/boxes-1882.json)

## Why the certificate implies the bound

Two grid centers give disjoint tripods precisely when one center is strictly smaller than the other in at least two coordinates. To see this, their coordinatewise maximum is on both tripods exactly when it differs from each center in at most one coordinate. Every coordinate difference is at most $n-1$, within the length of an arm.

For open cuboids, the corresponding sufficient condition is separation in the same direction on two axes. On an axis, the upper boundary index of the first cuboid may equal the lower boundary index of the second because the intervals are open. The verifier tests this condition in both directions for all 1,770,021 pairs in each family.

Let $v_B$ be the volume of a cuboid in the unit cube, and put $F(a)=\sum_B v_B^a$. All volumes lie strictly between zero and one. Thus $F$ is continuous and strictly decreasing, with a unique root $a_*$ of $F(a_*)=1$. By Gowers and Long's Lemma 3.3, for every $\epsilon>0$ a pairwise 2-comparable family of cuboids at this root yields some grid containing at least $n^{3a_*-\epsilon}$ pairwise 2-comparable integer centers. Hence $\rho_3\ge3a_*$. [Gowers and Long, Lemma 3.3](https://arxiv.org/pdf/1609.08688#page=24)

The test uses $a=2285616305349/2^{42}$ and $Q=2^{100}$. For each volume, the verifier first bounds $Qv_B$ by its integer floor and ceiling. It then takes 42 successive square roots with outward rounding. If $[L,U]/Q$ encloses a positive number, the next root is enclosed by $[\lfloor\sqrt{QL}\rfloor,\lceil\sqrt{QU}\rceil]/Q$. Multiplying the factors selected by the binary digits of $a$ with outward rounding encloses $v_B^a$. Summing the integer endpoints gives the following bounds.

| Family | Lower bound on $QF(a)$ | Upper bound on $QF(a)$ |
|---|---:|---:|
| Sato's pinned data | 1265836171718467703390448696052 | 1265836171718467703390472084493 |
| Modified data | 1267650673438132336616050194826 | 1267650673438132336616073666398 |

Here $Q=1267650600228229401496703205376$. The modified lower endpoint exceeds $Q$, so $a_*>a$ and $\rho_3>3a$. The original upper endpoint is below $Q$. This comparison applies to the two specified families. It leaves the best possible choice of cuboids and widths undetermined.

## Replay

Run the adjacent **verify.py** with Python 3.8 or later. It downloads the pinned source as data, checks its digest, applies the patch, checks both families and prints the bounds above. It uses only the standard library.

~~~text
python verify.py
~~~

For offline replay, supply a local copy of the original data.

~~~text
python verify.py --source boxes-1882.json
~~~

The evidence consists of the cited discretization lemma and an integer certificate checked by Python. The numerical search selected the geometry and widths. Independent peer review of this construction is pending.
