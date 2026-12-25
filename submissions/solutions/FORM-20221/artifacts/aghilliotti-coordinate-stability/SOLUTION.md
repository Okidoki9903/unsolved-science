# Stability of two-dimensional approximate convexity

Afzal, Breaz, Abbas, Cotîrlă, Khan and Rapeanu ask for the optimal Hyers–Ulam constants for one-sided two-dimensional approximate convexity in §6, pp. 30–31. For the intended coordinate-convex inequality, no finite uniform coefficient exists, even for continuous real functions on the fixed unit square. The typeset display exchanges some weight and endpoint variables. Its literal interpretation on the unit square has sharp coefficient 1 and a different zero-defect class. Both results are formalized in CoordinateStability.lean. [Source article](https://doi.org/10.3390/math12081238), [publisher PDF in the University of Pretoria repository](https://repository.up.ac.za/server/api/core/bitstreams/05f08c72-374f-4a75-acd9-d07956bbf3b8/content).

## The coordinate-convex inequality

The introduction describes convexity on the coordinates. Definitions 4 and 7 contain the same weight and endpoint interchange as §6. Remark 2 identifies their scalar specialization with Dragomir's coordinate convexity [14]. This is convexity of each one-variable section. Two consecutive one-variable Jensen inequalities give the corner inequality. The independent mixing weights belong on the right and the four corner evaluations use the coordinate endpoints. This is also the explicit coordinate-convex display in the subsequent literature. Section 6 adds a one-sided $\varepsilon$ to this inequality. Section 3, Proposition 2, prints an absolute-value condition. [Dragomir, Taiwanese J. Math. 5 (2001), 775–788](https://doi.org/10.11650/twjm/1500574995), [Özdemir et al., J. Inequal. Appl. 2012, 20, Definition 2](https://doi.org/10.1186/1029-242X-2012-20), [Sarıkaya et al., Integral Transforms Spec. Funct., Eq. (3)](https://doi.org/10.1080/10652469.2013.824436).

Write $B_t(a,b)=ta+(1-t)b$. A function $F$ on an interval square has rectangular defect at most $\varepsilon$ if for all coordinate endpoints $x,z,y,w$ and all $r,s\in[0,1]$,
$$
 F(B_r(x,z),B_s(y,w))\le
 B_r\big(B_s(F(x,y),F(x,w)),B_s(F(z,y),F(z,w))\big)+\varepsilon.
$$
Defect zero is equivalent to separate convexity. Degenerate coordinate intervals recover each section. Conversely, the two section inequalities give the rectangle inequality. The constructed witnesses satisfy the tests with arbitrary coordinate orderings and with degenerate intervals.

## Continuous witnesses with unbounded approximation error

Fix $L\ge3$. On the grid $\{-L,-1,1,L\}^2$, use the values below. Put $M=(L+1)/2$, $D=3M$, and $C=(L+1)D$.

| $y$ | $-L$ | $-1$ | $1$ | $L$ |
|---|---:|---:|---:|---:|
| $-L$ | $C$ | $D$ | $0$ | $C$ |
| $-1$ | $0$ | $M$ | $M$ | $D$ |
| $1$ | $D$ | $M$ | $M$ | $0$ |
| $L$ | $C$ | $0$ | $D$ | $C$ |

Extend by bilinear interpolation to $F_L$ on the square. It is continuous and nonnegative. Each grid row or column has, up to reversal, one of two sequences of values. The sequence $C,D,0,C$ interpolates to a convex polygonal function. Its slopes are $-LD/(L-1)$, $-D/2$ and $C/(L-1)$, in nondecreasing order. The sequence $0,M,M,D$ lies above $0,M-1,M,D$ by at most 1 after interpolation. The latter is convex, with slopes $1/2,1/2,(D-M)/(L-1)$. Each grid row and column therefore lies between a convex polygonal function $G$ and $G+1$. A section between grid lines is a convex combination of two such sections, so it has the same property. Applying convexity of the minorant and its two bounds gives section defect at most 1. Applying the two coordinate inequalities in succession gives rectangular defect at most 2.

The four inner points $P_0=(-1,-1)$, $P_1=(1,-1)$, $P_2=(1,1)$, and $P_3=(-1,1)$ carry value $M$. The respective exterior points $Q_0=(-L,-1)$, $Q_1=(1,-L)$, $Q_2=(L,1)$, and $Q_3=(-1,L)$ carry value zero. For $q=2/(L+1)>0$ one has $P_i=qQ_i+(1-q)P_{i+1}$ on a coordinate line, with indices modulo 4. Every separately convex $g$ satisfies
$$
  \sum_{i=0}^3 g(P_i) \le q\sum_{i=0}^3 g(Q_i)+(1-q)\sum_{i=0}^3 g(P_i).
$$
Cancelling $q$ gives $\sum g(P_i)\le\sum g(Q_i)$. If $|F_L-g|\le R$, the first sum is at least $4(M-R)$ and the second is at most $4R$. Thus $R\ge M/2$.

Transfer both coordinates by $t\mapsto L(2t-1)$ and divide the values by 2. The resulting continuous function on $[0,1]^2$ has defect at most 1. Its uniform distance to every separately convex function is at least $(L+1)/8$. Letting $L$ grow rules out every finite coefficient on the same square. Multiplication by any $\varepsilon>0$ gives the conclusion at that tolerance.

The rotating four-point geometry is the classical planar $T_4$ configuration. The contribution here is continuous interpolation with a uniform one-sided defect and a quantitative approximation gap growing on the fixed square. [Tartar, Some Remarks on Separately Convex Functions (1993)](https://doi.org/10.1007/978-1-4613-8360-4_12), [Matoušek and Plecháč, On Functional Separately Convex Hulls (1998)](https://doi.org/10.1007/PL00009331).

## Sharp coefficient for the literal display on the unit square

On the unit square every evaluation in the printed formula is meaningful. Interpreting the punctuation in its third evaluation as a coordinate separator, the right-hand side is
$$
  B_z\big(B_x(f(r,y),f(r,w)),B_x(f(s,y),f(s,w))\big)+\varepsilon.
$$
The left-hand side is $f(B_r(x,z),B_s(y,w))$.

Substitute $x=1,z=0,r=a,s=1,y=b$ to obtain $f(a,b)\le f(1,b)+\varepsilon$. Substitute $x=z=1,r=c,s=0,y=d,w=b$ to obtain $f(1,b)\le f(c,d)+\varepsilon$. Hence oscillation is at most $2\varepsilon$, and the exact maps are constants. Each approximately satisfying map is within $\varepsilon$ of the midpoint of its range infimum and supremum.

For sharpness at $\varepsilon=1$, let $h(1/2,0)=0$, $h(0,1)=2$, and $h=1$ elsewhere. All tests with left side at most 1 hold by nonnegative corner values and weights. Suppose the left evaluation is $(0,1)$. The $s$-labelled pair on the right cannot use the low point. If $s=1/2$ and one vertical endpoint were zero, their weighted mean could not be 1. The $r$-labelled pair either avoids the low point or has $r=1/2$, in which case $B_r(x,z)=0$ forces $x=z=0$. Its weight $z$ is then zero. The right-hand corner average is at least 1, proving the remaining tests. The two extreme values force distance at least 1 from every constant.

## Replay

The theorem CoordinateStability.no_finite_stability_constant constructs the continuous unit-square witness for every real candidate constant with the intended rectangle inequality UnitDefect. The theorems CoordinateStability.printed_exact_constant, CoordinateStability.printed_approximation and CoordinateStability.printed_constant_sharp verify the literal formula on the unit square. Run the repository's Lean checker with the pinned toolchain and Mathlib as specified in the contribution record.
