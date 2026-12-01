# A tripod packing exponent above 1.55902934

Let $f(n)$ be the largest number of positive-axis tripods with centers on an $n\times n\times n$ integer grid and arms of $n$ cells. Write $\rho_3=\sup_{n\ge2}\log f(n)/\log n$. The certificate proves

$$\rho_3>\frac{6856683549498}{4398046511104}>1.55902934.$$

Shuma Sato reported $\rho_3>1.558737$ from a family of 1,882 open cuboids. Our construction keeps all 1,882 cuboids, extends 134 of them in boundary indices, and changes the physical widths of the elementary intervals on all three axes. At the same test exponent the original family has a volume-power sum below one and the modified family has a sum above one. The exact value of $\rho_3$ remains open. [Sato, Section 7 and Appendix B.1](https://hexagonmath.org/pdf/2611.01237v3)

## Construction

Sato's data list each axis as a sequence of positive widths and each cuboid as three pairs of boundary indices. To enlarge one interval of a cuboid, hold its other two intervals fixed. Some other cuboids are already separated from it in the same direction on both fixed axes. For the rest, preserve every existing separation on the moving axis. Move each end to the nearest boundary imposed by these constraints, or to the edge of the grid when there is none. Rank candidate moves by their original gains in volume and break ties by cuboid index and axis. Apply them in that order, recomputing the permitted interval before each move.

With these boundary indices fixed, vary the elementary widths to increase the sum of the powered volumes. The numerical search updates one axis at a time. The certificate records the final widths as positive integers with the same denominator as the source, $10^9$. Each axis sums to that denominator and still has the same number of intervals as the source. The interval extensions refer to the original ordering of boundaries. Changing their widths then moves the physical boundaries.

**certificate.json** contains the 134 replacements, identified by zero-based position in the source, and the three new width lists. Applying this patch to the pinned input reconstructs the entire family. The original data are by Shuma Sato, from commit **ec547e4bd7301927a3208579792f146a16aac306**. The verifier checks their SHA-256 digest, **107223f71a138809abe458e1540ec231b06ff43018de708d958b6c75196d8425**, before reading the coordinates. [Original cuboid data](https://raw.githubusercontent.com/aomussi/ai-math-open-problems/ec547e4bd7301927a3208579792f146a16aac306/results/green-problem-88/certificate/boxes-1882.json)

## Why the certificate implies the bound

Two grid centers give disjoint tripods precisely when one center is strictly smaller than the other in at least two coordinates. To see this, their coordinatewise maximum is on both tripods exactly when it differs from each center in at most one coordinate. Every coordinate difference is at most $n-1$, within the length of an arm.

For open cuboids, the corresponding sufficient condition is separation in the same direction on two axes. On an axis, the upper boundary index of the first cuboid may equal the lower boundary index of the second because the intervals are open. The verifier tests this condition in both directions for all 1,770,021 pairs in each family.

Let $v_B$ be the volume of a cuboid in the unit cube, and put $F(a)=\sum_B v_B^a$. All volumes lie strictly between zero and one. Thus $F$ is continuous and strictly decreasing, with a unique root $a_*$ of $F(a_*)=1$. By Gowers and Long's Lemma 3.3, for every $\epsilon>0$ a pairwise 2-comparable family of cuboids at this root yields some grid containing at least $n^{3a_*-\epsilon}$ pairwise 2-comparable integer centers. Hence $\rho_3\ge3a_*$. [Gowers and Long, Lemma 3.3](https://arxiv.org/pdf/1609.08688#page=24)

The test uses $a=2285561183166/2^{42}$ and $Q=2^{100}$. For each volume, the verifier first bounds $Qv_B$ by its integer floor and ceiling. It then takes 42 successive square roots with outward rounding. If $[L,U]/Q$ encloses a positive number, the next root is enclosed by $[\lfloor\sqrt{QL}\rfloor,\lceil\sqrt{QU}\rceil]/Q$. Multiplying the factors selected by the binary digits of $a$ with outward rounding encloses $v_B^a$. Summing the integer endpoints gives the following bounds.

| Family | Lower bound on $QF(a)$ | Upper bound on $QF(a)$ |
|---|---:|---:|
| Sato's pinned data | 1266043055038529253758307524998 | 1266043055038529253758330933336 |
| Modified data | 1267650685604482053578596798305 | 1267650685604482053578620274964 |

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

The evidence consists of the cited discretization lemma and an integer certificate checked by Python. The numerical optimizer only selected the candidate widths. Independent peer review of this construction is pending.
