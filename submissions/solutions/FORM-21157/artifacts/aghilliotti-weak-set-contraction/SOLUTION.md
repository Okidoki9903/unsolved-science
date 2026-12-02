# A geometric orbit for the Amini-Harandi weak contraction problem

Open Problem 2 in Khojasteh, Karapinar and Khandani's preprint, published as Problem 1.3, has an affirmative answer. The printed control class is exactly the class of functions that dominate a positive truncated linear function. This fact allows an orbit with geometrically decreasing step lengths, even when the values of the map are closed and bounded without being compact. [Preprint, §2 Open Problem 2](https://arxiv.org/pdf/1506.05060#page=4) · [Published Problem 1.3](https://doi.org/10.1186/s13663-016-0501-z)

## Characterization of the controls

Write \(\mathcal A\) for the class in the question. Thus \(\theta:[0,\infty)\to[0,\infty)\) belongs to \(\mathcal A\) if a constant \(a>0\) and a nondecreasing continuous subadditive function \(\gamma:[0,\infty)\to[0,\infty)\), with \(\gamma^{-1}(\{0\})=\{0\}\), satisfy
\[
\theta(t)\le a\ \Longrightarrow\ \theta(t)\ge\gamma(t)
\qquad(t\ge0).
\]
Then
\[
\theta\in\mathcal A
\quad\Longleftrightarrow\quad
\exists c>0\ \forall t\ge0,\qquad
\theta(t)\ge c\min(t,1).
\]

For \(0<t\le1\), choose \(n=\lceil 1/t\rceil\). Monotonicity and subadditivity give \(\gamma(1)\le\gamma(nt)\le n\gamma(t)\). Since \(n\le 2/t\), this implies \(\gamma(t)\ge\gamma(1)t/2\). For \(t\ge1\), monotonicity gives \(\gamma(t)\ge\gamma(1)\). In the branch \(\theta(t)\le a\) we apply these estimates, and in the other branch we use \(\theta(t)>a\). The choice \(c=\min\{a,\gamma(1)/2\}>0\) works in both. Conversely, \(\gamma(t)=c\min(t,1)\) has all the required properties, since \(\min(x+y,1)\le\min(x,1)+\min(y,1)\) for nonnegative \(x,y\). The implication then holds for any \(a>0\).

## Fixed point and geometric convergence

Let \(X\) be a nonempty complete metric space and let \(T:X\to\mathcal{CB}(X)\), where \(\mathcal{CB}(X)\) consists of nonempty closed bounded sets. Use the Hausdorff metric \(H\) and assume the source inequality
\[
H(Tx,Ty)\le d(x,y)-\theta(d(x,y)).
\]
Fix any \(x_0\) and \(x_1\in T x_0\), choose \(R\ge\max(1,d(x_0,x_1))\), and put \(\delta=\min(1/2,c/R)>0\). For \(0\le t\le R\), the control characterization implies \(\theta(t)\ge\delta t\). Hence for \(d(x,y)\le R\) the Hausdorff inequality gives
\[
H(Tx,Ty)\le (1-\delta)d(x,y).
\]
Put \(r=1-\delta/2\). Given \(x_{n+1}\in T x_n\) and \(0<d(x_n,x_{n+1})\le R\), one can choose \(x_{n+2}\in T x_{n+1}\) with \(d(x_{n+1},x_{n+2})\le r\,d(x_n,x_{n+1})\). Indeed the infimum of the admissible distances is at most \(H(T x_n,T x_{n+1})<r\,d(x_n,x_{n+1})\). If \(x_n=x_{n+1}\), keep the orbit constant there. This proves \(d(x_n,x_{n+1})\le Rr^n\), so the orbit is Cauchy and converges to a point \(x_*\). Since \(T\) is Hausdorff-nonexpansive,
\[
d(x_*,T x_*)\le d(x_*,x_{n+1})+H(T x_n,T x_*)\le d(x_*,x_{n+1})+d(x_n,x_*).
\]
Taking the limit and using closedness gives \(x_*\in T x_*\).

## Relation to published results

Amini-Harandi's earlier Theorem 3.3 is cited in the target paper for the compact-valued case. The printed partial result, Corollary 2.5 in the published paper, assumes upper semicontinuity and a nonincreasing ratio \(\theta(t)/t\). The control characterization shows that the continuous minorant \(c\min(t,1)\) satisfies both properties, whether or not the original control does. Thus the characterized controls also give a direct application of that corollary, or of the Mizoguchi–Takahashi fixed-point theorem cited there as Theorem 1.2. The geometric orbit proof above gives the explicit decay estimate. [Amini-Harandi (2010)](https://doi.org/10.1016/j.na.2010.02.045) · [Khojasteh, Karapinar and Khandani (2016), Theorem 1.2 and Corollary 2.5](https://doi.org/10.1186/s13663-016-0501-z)

## Verification

`WeakSetContraction.sourceControl_iff` verifies the full equivalence of control classes. `WeakSetContraction.geometric_orbit` verifies the geometric-step orbit for a Hausdorff contraction on distances bounded by \(R\). `WeakSetContraction.published_problem_1_3` gives the fixed point with the printed control condition and Mathlib's usual real-valued Hausdorff distance on nonempty bounded sets.
