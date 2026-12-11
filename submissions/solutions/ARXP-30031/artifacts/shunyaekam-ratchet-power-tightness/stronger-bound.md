# A sharper power guarantee for the fixed-period Brownian ratchet

For the same unit-period, sine-biased controller as [PR #3924](https://github.com/Okidoki9903/unsolved-science/pull/3924), take the force amplitude $a=1/256$, start the phase uniformly or in its stationary law, and choose

$$
\epsilon^2=\min(1/16,8R/9),\qquad f=(12/89)a\epsilon.
$$

The averaged new information through every horizon is at most $R$ nats per unit time. The stationary gross load power obeys

$$
P\ge \frac{27}{93323264}\min(1/16,8R/9).
$$

For $0<R\le9/128$, the coefficient of $R$ is $3/11665408$, or $768/89$ times the original coefficient. On the original range $0<R\le1/4$, the guarantee is at least $216/89$ times the original. The original reflection and scalar comparison argument keeps the best open-loop load power at zero. Gross power counts work delivered to the load. Switching and information-processing costs are outside that quantity. [Original source, §III.2](https://arxiv.org/html/1205.4434#S3.SS2) · [Board upper bound](https://github.com/Okidoki9903/unsolved-science/pull/2074)

## A sharper bound on new information

Let $h(x)=\sin x$. For a fixed action history, write $\nu$ for the conditional phase law just before the next decision and $m=\nu(h)$. Define $F(z)=D_{\rm KL}(\mathrm{Bern}(1/2+z)\|\mathrm{Bern}(1/2))$. Conditional information at this history is exactly $\nu(F(\epsilon h))-F(\epsilon m)$. This identity subtracts the information predictable from previous actions. Since $F(0)=F'(0)=0$ and $F''(z)=4/(1-4z^2)$, for $|z|\le\epsilon\le1/4$,

$$
0\le F(z)-2z^2\le\frac{4 z^4}{3(1-4\epsilon^2)}\le 2z^4 .
$$

Discard the nonnegative $F(\epsilon m)$ and average the upper bound over histories. The result is at most $2(1+\epsilon^2)\epsilon^2\mu_k(h^2)$, where $\mu_k$ is the **unconditional** phase law before decision $k$. To bound it, use the original wrapped heat kernel $H$, uniform law $U$, and total variation in the supremum-over-events convention. Every held-action kernel differs from $H$ by at most $(a+f)/2$ in total variation per row. The same holds for their phase-dependent mixture. Since $H$ contracts by at most $4/5$ and preserves $U$, induction gives $\|\mu_k-U\|_{\rm TV}\le(5/2)(a+f)$ for a uniform start. The same bound holds for the stationary phase law by applying the inequality to that law. Thus $\mu_k(h^2)\le1/2+(5/2)(a+f)$ at every step.

For $a=1/256$ and $f\le a/16$, the new information per step averaged over histories is therefore at most

$$
\epsilon^2(1+\epsilon^2)[1+5(a+f)]
\le \epsilon^2\frac{71077}{65536}<\frac98\epsilon^2.
$$

## Optimizing the existing velocity estimate

Write $b=(1-e^{-1})/2$. The same no-load estimates as in the original proof give the two-sided inequality $|v(0)-b a\epsilon|\le8a^2\epsilon$. In detail, with $g_1$ the on-state expected lift displacement, $\|g_1-a(1-e^{-1})h\|_\infty\le a^2/2$. Comparing $\pi_\epsilon(h^2)$ with $U(h^2)=1/2$ costs at most $5a/2$. The resulting error in $\epsilon\pi_\epsilon(hg_1)$ is at most $3a^2\epsilon$. The residual $\tfrac12(\pi_\epsilon-\pi_0)(g_1)$ costs at most $5a^2\epsilon$ by reflection at zero bias and the stationary perturbation bound.

The loaded and no-load one-step displacements differ from the direct term $-f$ by at most $af$, uniformly over action and initial phase. This follows by synchronizing their Brownian paths, bounding the separation by $ft e^{at}$ and then integrating the difference of the sine drifts. The stationary phase change adds at most $10af$. These estimates hold through $f\le a/16$ since the total-variation contraction is at most $4/5+a+f<9/10$ throughout the increased interval. Hence $|v(f)-v(0)+f|\le11af$.

Using $b\ge5/16$ from the original Taylor check and $a=1/256$ now gives $v(f)\ge (9/32)a\epsilon-(267/256)f$. The power from this bound is a quadratic in load. Its maximum occurs at $f=(12/89)a\epsilon$, which lies within $[0,a/16]$ for $\epsilon\le1/4$. Substitution gives the claimed power guarantee.

## Joint weak-force and weak-feedback limit

The stationary rate here is the actual conditional mutual information rate $I$, rather than the budget in the finite bound. As $a,\epsilon\to0$ through positive values, choose $f=b a\epsilon/2$. Then

$$
\lim_{a,\epsilon\to0}\frac{P}{a^2 I}=\frac{(1-e^{-1})^2}{16}.
$$

To justify the rate normalization, conditioning $\nu$ on the next coin outcome reweights it by $w(x)/\nu(w)$ for $w=1/2\pm\epsilon h$. This conditioning changes the law in total variation by at most $\epsilon/(1/2-\epsilon)\le4\epsilon$. Evolving by the selected held-action kernel then gives conditional distance from $U$ at most $(a+f)/2+(4/5)(\|\nu-U\|_{\rm TV}+4\epsilon)$. Starting uniformly or at stationarity, induction bounds this distance for every history by $d=(5/2)(a+f)+16\epsilon$. From the binary divergence expansion, the per-history mutual information differs from $2\epsilon^2\operatorname{Var}_\nu(h)$ by at most $2\epsilon^4$. The variance differs from $1/2$ by at most $d+4d^2$. This gives $|I/\epsilon^2-1|\le2d+8d^2+2\epsilon^2$. In stationarity the rate exists because the action entropy conditioned on an increasing stationary past converges and the mean entropy conditioned on the current phase is fixed. The uniform estimate also holds for each finite-horizon average.

The two-sided velocity estimates give $v(f)=b a\epsilon/2+O(a^2\epsilon)$ at the selected load. Thus $P/(a^2\epsilon^2)\to b^2/4$. This limit refers to the stated family and fixed period. Feito and Cao obtain linear power in information per observation for a different weak-potential controller, and Cao-García and coauthors quantify entropy from correlated action records. Neither comparison supplies this sine controller's fixed-period coefficient or its uniform budget guarantee. [Feito and Cao, §3](https://arxiv.org/html/cond-mat/0703758#S3) · [Cao-García et al.](https://doi.org/10.1103/PhysRevE.108.034112)

Run `python3 check_stronger_bound.py` to check the improved constants, load range, crossover and a rational enclosure for the asymptotic coefficient. The code checks arithmetic. The bounds on the continuum process follow from the proof above and the original one-step kernel estimates.
