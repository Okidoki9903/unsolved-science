# A global lower bound for twelve fractional cells

Let $F_6$ be the least peak signed overlap on twelve equal cells of width $1/6$ in $[0,2]$. Each height $a_i$ is in $[0,1]$ and $\sum_i a_i=6$. A finite cover with 48 rationally verified leaves gives

$$\frac{38221413}{10^8}\le F_6\le
\frac{22932848394620897549335258937}{60000000000000000000000000000}.$$

The upper endpoint comes from the accompanying rational profile. The two endpoints differ by $9.91034829249\times10^{-9}$, rounded upward. Both bounds include asymmetric profiles. This is the earlier compact bracket, with two independent methods of replay. A refined cover and a local growth certificate establish the exact value and classify the minimizers. [Compact lower certificate](bound-compact.json) · [Upper profile and initial localization](../twelve/README.md) · [Exact global optimum](../twelve-exterior/README.md)

## Domain and signed lags

Write $e_i=a_i+a_{11-i}-1$ and $y_i=a_i-a_{11-i}$, $0\le i<6$. Then $\sum e_i=0$, and each pair satisfies $|e_i|+|y_i|\le1$. Complementation changes $(e,y)$ to $(-e,-y)$ and reflection changes it to $(e,-y)$, preserving the peak. We may therefore take $e_0\ge0$ and $y_4\ge0$. These choices work when either coordinate vanishes.

Only profiles at or below the stated upper bound need to be considered. On those profiles the prior rational certificate, rerun before either checker starts, implies $e_0\ge0.986$. For $P_d=\sum_{i<d}y_i$ the following outward-rounded bounds also hold:

| Index $i$ | Bound on $|y_i|$ | Bound on $|P_{i+1}|$ |
|---:|---:|---:|
| 0 | 0.014 | 0.014 |
| 1 | 0.038554 | 0.024554 |
| 2 | 0.060109 | 0.035556 |
| 3 | 0.086559 | 0.051003 |
| 4 | 0.218898 | 0.167896 |
| 5 | 1 | 1.731241 |

Set $e_5=-\sum_{i<5}e_i$. Use homogeneous coordinates $z=(t,e_0,\ldots,e_4,y_0,\ldots,y_5)$ with $t=1$ for a profile. Let $E=(e,\operatorname{reverse}(e))$, $Y=(y,-\operatorname{reverse}(y))$, and $s=E+Y$. For signed shift $d$, define

$$C_d=\sum_{0\le i,i+d<12}(t+s_i)(t-s_{i+d}).$$

At $t=1$ these are 24 times the original overlaps. Between two grid shifts the overlap interpolates linearly. For $1\le d\le6$, direct expansion gives

$$A_d=\frac{C_d+C_{-d}}2=(12-d)t^2-\sum_i E_iE_{i+d}-\sum_i Y_iY_{i+d},\qquad C_d-C_{-d}=4tP_d,$$

where the sums have both indices in range. Thus at $t=1$ every expression $A_d+2P_d v$ with $|v|\le1$ is bounded above by the actual largest signed count. In each box the checker uses $C_0$, both $C_{\pm d}$ for $1\le d\le6$, and the expressions for the two choices of sign in

$$v=\pm\frac{2V-l-u}{u-l},\qquad V\in\{y_4,y_5,P_d\},\quad l\le V\le u.$$

This gives 49 homogeneous quadratic lower estimates of the maximum. Only these shifts are needed to establish the lower bound. All signed shifts enter the upper witness check.

## Certificate at a leaf

The root box in $(e_0,\ldots,e_5,y_0,\ldots,y_5)$ uses the listed conditions, $0\le y_4$ and $|e_i|\le1$. Children split one of these intervals at an integer number of millionths. The two closed child boxes cover their parent, including their common boundary. A split in $e_5$ is permissible because $e_5$ is a linear function of the five free even coordinates.

Write $g_i$ for the nonnegative affine forms comprising the constant one, the distances to each endpoint for all box and prefix coordinates, and $1\pm e_i\pm y_i$ with all four sign choices. Linear forms use the homogeneous constant $t$. The products $g_i g_j$ for distinct forms are nonnegative on the box. Let $T_r$ denote the 49 lag expressions. Each recorded leaf proves positive definiteness of

$$
\sum_r\lambda_r T_r-24L t^2-\sum_{i<j}\rho_{ij}g_i g_j
+\epsilon\left(\sum_{a=1}^{11}z_a^2-11t^2\right),
\qquad L=38221413/10^8.
$$

Here the nonnegative lag weights sum to one, and $\rho_{ij},\epsilon\ge0$. Since each free coordinate lies in $[-1,1]$, the last term is nonpositive at $t=1$. It follows that the actual peak of every profile in this box is at least $L$. The compact certificate stores the lag weights as integers normalized by their sum, and the product and padding multipliers in units of $10^{-12}$.

The search used a numerical semidefinite program to propose the weights and splitting coordinates. The final tree has 47 splits and 48 leaves. A linear program shortened the product lists from 37,250 to 3,364 nonzero entries. Each shortened leaf was checked again in rational arithmetic. The proof depends on the final rational forms and coverage.

## Replay

From this directory run **python -B independent.py bound-compact.json**. This checker uses the Python standard library, including the relative helpers for the prior localization. It constructs the signed raw counts from individual pairs. It evaluates each proposed quadratic form at unit vectors and their pairwise sums, reconstructs its integer Gram matrix by polarization, and verifies all leading principal minors by fraction-free elimination. It also verifies every split and counts remaining open leaves. [Independent scalar checker](independent.py)

The second replay, **python -B cover.py bound-compact.json**, builds the forms by symmetric outer products and proves that the characteristic polynomial of the negative Gram matrix has strictly positive coefficients. Since a real symmetric matrix has only real eigenvalues, this certifies positive definiteness. The local run used NumPy 2.5.1 and python-flint 0.9.0. Regenerating the numerical proposals additionally uses CVXOPT 1.3.3. Both checkers reported 48 verified leaves and zero open leaves. [Matrix checker and bounded proposal search](cover.py)
