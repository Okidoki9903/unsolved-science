# A strict local minimum on the asymmetric 12-cell branch

The active branch contains an isolated strict local minimum for the **full** 12-cell fractional overlap problem. Its peak lies in the rational interval

```
[0.38221413991034581074276947249586,
 0.38221413991034581074276947249587]
```

This certificate proves strict local optimality and rules out a continuum of equally good profiles through the point. The later exterior proof establishes global optimality and shows that its symmetry orbit gives all global minimizers. A separate explicit rational profile improves the earlier feasible upper to at most `0.382214139910345849`. [Root certificate](branch-root.json) · [Exact output and rational heights](verification.json) · [Global proof](../twelve-exterior/README.md)

The problem is to choose twelve heights $a_i\in[0,1]$ with $\sum_{i=0}^{11}a_i=6$ to minimize the largest signed overlap. For each integer $d$ from $-11$ through $11$, the overlap is $\frac16\sum_{i:\ 0\le i+d<12}a_i(1-a_{i+d})$, with $i$ also in $0,\ldots,11$. The cells have width $1/6$. Between successive grid lags the overlap is affine because the two adjacent sets of cell pairs overlap by complementary fractions of a cell. The overlap vanishes once the absolute shift reaches 2, so the discrete maximum equals the peak over real shifts. The scaled signed overlap $G_d$ is 24 times this value, and the epigraph variable $t$ bounds every $G_d$ from above.

## Reduction of the active branch

Set $e_i=a_i+a_{11-i}-1$ and $y_i=a_i-a_{11-i}$ for $0\le i<6$. Then $2a_i-1=e_i+y_i$ and $2a_{11-i}-1=e_i-y_i$. Balance is equivalent to $\sum_{i=0}^5e_i=0$. On the branch, $e_0=-1$ and $y_0,\ldots,y_3=0$. Set $u=y_4$, $v=y_5$ and use $e_1,\ldots,e_4$ as the free even coordinates. Then $e_5=1-\sum_{i=1}^4e_i$. Denote the symmetric extension of $e$ by $E$ and its lag autocorrelation by $C_d(E)=\sum_{i=0}^{11-d}E_iE_{i+d}$.

The nine active signed lags are both signs of 1 through 4 and the negative sign of 5, with the convention that a positive lag has the one-height at the earlier cell. All values below are scaled by 24. The five distinct active polynomials are

$$
\begin{aligned}
g_1&=11-C_1(E)-2uv+v^2,&
g_2&=10-C_2(E)+2uv,\\
g_3&= 9-C_3(E)+u^2,&
g_4&= 8-C_4(E),\\
g_5&= 7-C_5(E)-2u.&&
\end{aligned}
$$

The odd extension has four central entries $(u,v,-v,-u)$, which gives the quadratic terms directly. At the verified point $u<0$ and the opposite lag 5 is inactive. On the equality branch let $p=g_4$, $T=7-C_5(E)-p$, $A=p-10+C_2(E)$, $B=p-9+C_3(E)$ and $D=2p-21+C_1(E)+C_2(E)$. The active equations reduce to the two quartic equations

$$
T^2=4B,\qquad A^2=4BD.
$$

When $T\ne0$, the original odd coordinates are $u=T/2$ and $v=A/T$. This gives an equivalent representation of the active equalities near the verified point. Feasibility still requires the height bounds and the other signed overlaps. The active branch locally has two tangent directions, and the stationary proof below distinguishes the isolated minimum from the surrounding equality branch.

## Exact root and local sufficiency

The root system in the six free coordinates $x$, scaled peak $t$, and five lag multipliers $w$ is

$$
g_d(x)=t\ (1\le d\le5),\qquad \sum_d w_d\nabla g_d(x)=0,\qquad \sum_d w_d=1.
$$

The checker constructs these polynomials from all ordered pairs. It reads a rational center in dimension 12 and a cube radius $10^{-39}$. It computes the inverse $R$ of the exact Jacobian at the center. The Jacobian is affine, so the sum of its exact coordinate slopes bounds the variation throughout the cube. The map $z\mapsto z-RF(z)$ maps the cube strictly inside itself and is a contraction there. The upper bound on its derivative norm is $10^{-30}$, and the center displacement is less than $0.000043376$ times the radius. This proves existence and uniqueness of the KKT root in that cube. [Polynomial model](stationary.py) · [Rational verifier](verify_branch.py)

The local check uses all 23 signed lags, zero included. Balance is built into the coordinates. The two rim heights vanish exactly, all ten other heights are strictly inside the box, and each inactive lag is at least `0.23902229` below $t$ in scaled units. The root equations and the signed-lag identity give zero active primal residuals. As a separate implementation check, rational interval evaluation contains zero in each residual and bounds its absolute value by $10^{-37}$.

To lift the five weights to the full signed system, use $G_{+d}-G_{-d}=4\sum_{i=0}^{d-1} y_i$ for $1\le d\le4$. The equal quadratic terms cancel and the linear terms leave the difference between the two boundary sums. Each pair has total weight $w_d$. Starting with $y_3$, choose the differences in pair weights at lags 4, 3 and 2 to cancel the derivatives in $y_3,y_2,y_1$, in that order. Split the lag-1 pair evenly. The lower rim inequalities are $-1-e_0-y_0\le0$ and $-1-e_0+y_0\le0$. Their multipliers absorb the remaining derivatives in $e_0$ and $y_0$. This gives positive multipliers for all nine active signed lags and both active rim constraints. Their certified minima are at least `0.01195784` and `0.14203788`, respectively. The exact identities give zero full stationarity residual. A direct check of every full stationarity component encloses zero and bounds the residual's absolute value by $10^{-37}$ in each coordinate, including $t$.

The direction $\mathrm{d}e_0=1,\ \mathrm{d}t=32$, with all other independent coordinates fixed, preserves the balance equation and strictly decreases every active inequality to first order. The certified decrease is at least one in the chosen constraint scaling. This is the Mangasarian–Fromovitz constraint qualification. The active gradients have one linear dependence since the difference of the two lag-1 gradients is twice the difference of the two rim gradients in the corresponding order.

Take a direction that satisfies all first-order active inequalities and has $\mathrm{d}t\le0$. Stationarity says its objective derivative plus the positive weighted sum of its active-constraint derivatives is zero. Each term is nonpositive, so $\mathrm{d}t=0$ and every active derivative vanishes. The rim gradients give $\mathrm{d}e_0=\mathrm{d}y_0=0$. Three more signed-lag differences give $\mathrm{d}y_1=\mathrm{d}y_2=\mathrm{d}y_3=0$. On those remaining six profile coordinates the four differences between distinct active lag gradients have rank four. The shared $-\mathrm{d}t$ term supplies one more independent active equation when $t$ is included. Thus the active-gradient rank is exactly ten out of twelve coordinates and the resulting tangent space has dimension two. Its directions are parameterized by $\mathrm{d}u,\mathrm{d}v$. The checker bounds the first diagonal entry of the reduced Lagrangian Hessian below by `4.75045336` and its determinant below by `1.50861982`. These two positive bounds certify a positive quadratic form on the entire two-dimensional tangent space.

For strict sufficiency, suppose distinct feasible epigraph points of objective at most $t_*$ approach the root. A subsequence of their normalized displacements converges to a unit direction. Feasibility and the objective bound give the first-order inequalities above, so that limiting direction must lie in the two-dimensional tangent space. The Lagrangian equals $t_*$ at the root, its gradient vanishes, and its Hessian is strictly positive in the limiting direction. Its quadratic expansion therefore gives Lagrangian values strictly greater than $t_*$ along that subsequence for sufficiently small displacements. Yet every feasible epigraph point has Lagrangian at most its objective, at most $t_*$. This contradiction proves strict local optimality, including against perturbations off the active branch. It also proves a strict local minimum for the profile: if another profile nearby had peak at most $t_*$, pairing it with the fixed epigraph coordinate $t_*$ would give one of the forbidden nearby points.

## Reflection and complementation

Reversing the cell order and replacing each height $a_i$ by $1-a_i$ each interchange lag $d$ with $-d$. Applying both operations preserves every signed lag. These are invertible maps of feasible profiles, so each of the four images is a strict local minimum of the same value. All four images are distinct. Reversal changes the sign of the nonzero coordinate $u$, while complementation and its composition with reversal change the zero rim heights to one. The checker also verifies orbit size four and the complete signed-lag permutation for the rational witness directly.

## Rational upper and replay

Rounding the six free coordinates to denominator $10^{15}$ preserves the two zero rims and exact balance after reconstructing $e_5$. The resulting height numerators, in order with common denominator $2\times10^{15}$, are

```
0, 757303889846643, 943576105955407, 1103130861534512,
1323056193194695, 1955056454218622, 1671298299656872,
1442567338256687, 1103130861534512, 943576105955407,
757303889846643, 0
```

Direct integer pair counting certifies its peak as `2293284839462075090676195405703/6000000000000000000000000000000`, reached at lags $-2$ and $2$. This is strictly below the earlier archived unrestricted upper by about $2.44\times10^{-15}$. The certified algebraic point itself supplies the upper endpoint of the narrower interval at the top of this document.

Run `python -B verify_branch.py` in this directory. The verifier uses only the standard library. It reads `branch-root.json` and the frozen earlier witness in `prior-upper.json`. The optional `--generate` uses `mpmath` to propose the rational center. The exact replay passed 276 literal signed-lag comparisons, 30 tests of the active branch formulas, and a corrupted-center rejection. [Exact verification record](verification.json) · [File hashes](receipt.json) · [Earlier rational witness](prior-upper.json)
