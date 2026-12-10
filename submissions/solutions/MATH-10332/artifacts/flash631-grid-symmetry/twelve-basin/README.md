# An explicit region around the 12-cell minimum

Let $x_*$ be the exact point certified in [twelve-stationary](../twelve-stationary/README.md), and let $C(x)$ be the peak signed overlap of a feasible twelve-cell profile. For each feasible profile in either region below, the rational checker proves

$$
C(x)-C(x_*)\;\ge\;\frac{\|A(x-x_*)\|_2^2}{24000}
\;\ge\;0.000000672884\,\|x-x_*\|_\infty^2.
$$

Here $x=(e_0,\ldots,e_4,y_0,\ldots,y_5)$ uses the independent mirror coordinates of the stationary proof. The remaining even coordinate is $e_5=-\sum_{i=0}^4e_i$. The matrix $A$ is invertible. Its integer numerator and common denominator are in [basin.json](basin.json). Consequently $x_*$ is the only profile in either region with peak at most $C(x_*)$. The exterior proof combines this local growth bound with a finite exclusion to prove the global result. [Global proof](../twelve-exterior/README.md)

## Certified regions

Both regions are centered at the exact point $x_*$. The cube has halfwidth `0.000299` in all eleven independent coordinates. In the tilted region let $h=x-x_*$ and $z=Ah$. Use the following halfwidths for the entries of $z$.

| Coordinates | Halfwidths |
| --- | --- |
| Four lag-gradient differences $G_2-G_1$, $G_3-G_1$, $G_4-G_1$, $G_{-5}-G_1$, evaluated at the rational root center and rounded to denominator $10^6$ | `0.00090`, `0.00108`, `0.00114`, `0.00120` |
| $\Delta y_1,\Delta y_2,\Delta y_3$ | `0.030`, `0.0876`, `0.0816` |
| $\Delta e_0+\Delta y_0$, $\Delta e_0-\Delta y_0$ | `0.0396`, `0.0336` |
| $\Delta y_4,\Delta y_5$ | `2`, `2` |

The last two halfwidths include the full feasible range of those displacements. This matters because the first four coordinates describe narrow directions that run across several of the original grid axes.

## Proof of the growth bound

Write $G_d=24$ times the signed overlap at lag $d$. The active lags are $d\in D=\{-5,-4,-3,-2,-1,1,2,3,4\}$, with shared value $t_*=24C(x_*)$. Define the two nonnegative rim slacks $r_\pm(x)=1+e_0\pm y_0$. The stationary proof supplies exact positive multipliers $\lambda_d$ on the nine lags and $\rho_s$ on the two rims, with $\sum_d\lambda_d=1$ and stationary first derivative for the weighted lag sum minus the weighted rim slacks.

For each region, the checker constructs an affine weight for every lag and rim, parameterized by $z$. A rational slope matrix $S$ defines $m=Sz$. The nine coordinates of $m$ multiply the following nine expressions.

1. Four differences $G_2-G_1$, $G_3-G_1$, $G_4-G_1$, $G_{-5}-G_1$.
2. Three first differences of $(G_d-G_{-d})/4$, at $d=2,3,4$. The exact lag formulas make these $y_1,y_2,y_3$.
3. The two rim slacks $r_+,r_-$.

Adding this weighted correction to $\sum_d\lambda_d(G_d-t_*)-\sum_s\rho_s r_s$ defines a polynomial $P$. Each lag correction has coefficients that sum to zero, so the new lag weights still sum to one. The two rim coefficients of the correction subtract from the multipliers $\rho_s$. An exact absolute row sum on the region bounds the variation of each weight. The replay proves all new multipliers remain positive. Thus $24[C(x)-C(x_*)]\ge P(x)$ for every feasible profile in the region.

Every one of the nine correction expressions vanishes at $x_*$. The exact local equations give $P(x_*)=0$ and $\nabla P(x_*)=0$. In the coordinates $z$, its exact expansion is

$$
P(x_*+h)=z^T\left(Q+\sum_{i=1}^4m_i(z) B_i\right)z.
$$

The constant matrix $Q$ contains the weighted lag Hessians divided by two and the quadratic terms from the corrections. Only the first four corrections have a quadratic part, which gives the matrices $B_i$ and the cubic terms above. The fractions defining $A,S$ and $B_i$ are exact. The checker encloses every entry of $Q$ by substituting the rational KKT box. It forms a symmetric rational midpoint $Q_0$ and subtracts a scalar error times the identity to obtain a lower matrix bound on $Q$. The error is the largest absolute error-row sum, which bounds the operator norm for a real symmetric error matrix.

For each region the checker encloses $(m_1,m_2,m_3,m_4)$ in a centered four-dimensional box by exact absolute row sums. The matrix above is affine in these four parameters. At each of the 16 corners, exact positive Schur pivots prove the lower matrix bound exceeds $I/1000$. Convex combinations give the same inequality throughout the box of parameters. This proves $P\ge\|z\|_2^2/1000$. The bound in the original sup norm follows from the exact row-sum bound on $A^{-1}$.

## Replay and use in a global search

Keep `twelve-basin` beside `twelve-stationary` and run `python -B verify_basin.py` from `twelve-basin`. The exact replay uses only the Python standard library. It calls the stationary verifier on its original inputs, then checks the two regions, five containment controls, eight comparisons against direct signed-lag expansion, and rejection of an oversized cube. [Exact replay output](verification.json) · [File hashes](receipt.json)

To check a closed axis-aligned box with exact endpoints in profile coordinates, import `read_data` and `covers_axis_box` from `verify_basin`. Replay the certificate first. Then call `covers_axis_box(box, *read_data())`. A return value of `cube` or `tilted` proves containment of the whole box, taking account of the KKT root enclosure. `None` means this interval test did not certify containment. A solver carrying all six even coordinates should omit its interval for $e_5$ and keep the balance convention above. The reference orientation has $e_0=-1$ and $y_4<0$. Use `complement=True` to check the complemented orientation, which has positive $e_0$ and $y_4$, and `reflection=True` to reverse the odd coordinates. Both operations preserve the peak.

The optional `python -B pilot.py` uses NumPy and SciPy on one thread to propose slope matrices. The proof relies on the frozen rational input and the exact checker.
