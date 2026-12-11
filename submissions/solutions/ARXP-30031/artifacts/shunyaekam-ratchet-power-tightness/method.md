# Linear small-rate power is attainable with a fixed measurement period

Cao and Feito ask in §III.B for performance bounds in terms of new information per unit time. The merged contribution #2074 proves an upper bound linear in the rate after optimizing load for a one-particle reflection-symmetric ratchet. We give a matching order lower bound in a smooth Brownian ratchet with a fixed measurement period. Earlier weak-potential calculations gave linear behavior in information per observation under an effective fast-control approximation. This construction controls the history-conditioned information rate at a fixed, nonvanishing step size. [Open problem](https://arxiv.org/abs/1205.4434) · [Earlier per-observation analysis](https://arxiv.org/abs/cond-mat/0703758) · [Board upper bound](https://github.com/Okidoki9903/unsolved-science/pull/2074)

Take a lifted phase $X$ on the line with period $2\pi$. In nondimensional units with diffusivity $D=1$ and mobility $\mu=1$, the lifted phase evolves over each unit-length step by
$$
dX_t=(a C\sin X_t-f)\,dt+\sqrt2\,dW_t,
\qquad a=1/256.
$$
The force comes from a smooth even potential. At integer time $k$, draw action $C_k\in\{0,1\}$ with $\Pr(C_k=1\mid X_k)=1/2+\epsilon\sin X_k$ for $0<\epsilon\le1/4$ and hold it for one unit of time. All action coins and future thermal increments are independent given the observed history.

## Information bound

For each past-action history and each complete observed path through time $k$, the policy uses the displayed Bernoulli law. Mutual information conditioned on past actions equals the expected KL distance to the action predictor conditioned only on past actions. Using a fixed fair-coin predictor can only increase that expectation, by the chain rule. The KL divergence to the fair coin is at most its chi-squared divergence $4\epsilon^2\sin^2 X_k$. Thus the average history-conditioned information rate is bounded above by the budget $R=4\epsilon^2$ nats per unit time uniformly over all horizons, even with correlations in the action record. We use $R$ as a budget and make no claim that the controller spends all of it.

## Uniform stationary estimates

Use total variation in the supremum-over-events convention. Let $H$ denote the free, no-load, unit-time wrapped Brownian kernel. Its Fourier density relative to the uniform law is at least $1-2\sum_{n\ge1}e^{-n^2}>1/5$, using $e^{-1}<3/8$, $e^{-2}<1/7$ and $n^2\ge2n$ for $n\ge2$. Its total-variation contraction coefficient is at most $4/5$. For either held action, Girsanov and Pinsker bound the kernel's distance to $H$, uniformly in the initial phase, by $(a+f)/\sqrt8\le(a+f)/2$. Indeed a uniform drift difference $M$ gives path KL at most $M^2/4$ and total variation at most $M/\sqrt8$. This applies also to two kernels differing only by an added load $f$, whose distance is at most $f/2$. It applies to the on and off kernels at zero load, whose distance is at most $a/2$.

Hence the action-averaged kernels used below, for $0\le f\le a/64$, contract total variation by at most $4/5+a+f<9/10$. They have unique invariant phase laws, and the expected mean lifted displacement per unit time converges from any initial law to its stationary value $v$. If two kernels differ uniformly by at most $b$ in total variation, their stationary laws differ by at most $b/(1-\delta)$ for either available contraction coefficient $\delta$. This follows by adding and subtracting the action of the same kernel on both laws.

## Positive velocity and power

At zero load let $g_1(x)$ be the expected one-step displacement under the on action. The off action has zero displacement. Synchronizing the on diffusion with a free Brownian motion, their lifted difference by time $t$ is at most $at$, since the added drift is bounded by $a$. The free sine expectation is $e^{-t}\sin x$, so
$$
\|g_1-a(1-e^{-1})\sin x\|_\infty\le a^2/2,
\qquad \|g_1\|_\infty\le a.
$$
Let $\pi_\epsilon$ denote the invariant phase law at zero load and $\mathcal U$ the uniform law. Compared with $H$ the feedback kernel differs by at most $a/2$, so $\|\pi_\epsilon-\mathcal U\|_{\rm TV}\le 5a/2$. Compared with the $\epsilon=0$ action mixture its difference is at most $a\epsilon/2$, so $\|\pi_\epsilon-\pi_0\|_{\rm TV}\le5a\epsilon$. The $\epsilon=0$ kernel is reflection symmetric, its invariant law is reflection invariant, and $\pi_0(g_1)=0$. Taking $h=\sin x$, we therefore have
$$
v(0)=\epsilon\pi_\epsilon(hg_1)+(\pi_\epsilon-\pi_0)(g_1)/2
\ge \epsilon\bigl(5a/16-3a^2-5a^2\bigr)\ge a\epsilon/4.
$$
Here $\sin^2$ has uniform mean $1/2$ and takes values in $[0,1]$, and the oscillation of $g_1$ is at most $2a$.

For a nonnegative load $f\le a/64$, synchronized trajectories at the same held action and with initial positions equal have difference at most $ft\,e^{at}$. This follows by Grönwall and the Lipschitz constant $a$. For either held action, let $\Delta_1(f)$ be the supremum over initial phases of the absolute difference in expected one-step lift displacement between load $f$ and zero load. Integrating the drift difference and using $e^a<2$ gives $\Delta_1(f)\le f+a\int_0^1 ft e^{at}\,dt\le f+af$. The loaded invariant phase law differs by at most $5f$, which alters the integral of the bounded no-load displacement by at most $10af$. Hence $v(f)\ge v(0)-(1+11a)f\ge v(0)-2f$. Choose $f=a\epsilon/16\le a/64$. This gives $v(f)\ge a\epsilon/8$, so the gross mechanical power delivered to the opposing load obeys
$$
P=f v(f)\ge \frac{a^2\epsilon^2}{128}=\frac{a^2}{512}R.
$$
For a reflection-invariant initial phase, every deterministic open-loop schedule has zero mean velocity at zero load by reflection, and nonpositive mean for nonnegative load by scalar pathwise comparison with the zero-load diffusion. The same applies to random schedules independent of the physical path. Thus optimized open-loop gross load power is zero, and the lower bound is on the gain in that quantity. The accounting excludes the work of switching the potential and costs of measurement, actuation, computation, or information erasure. It is a sharp statement about order in the information budget, with no claim that the constant is optimal.

## Replay

The dependency-free test checks the rational constants, including the heat-kernel floor and the load and velocity margins. The optional NumPy replay approximates the held-action diffusion on spatial grids of 24, 48 and 96 points. It independently solves the stationary phase balance and integrates the lifted drift over each action, which checks the sign and scale numerically. The continuum conclusion follows from the preceding proof.

~~~bash
python3.12 submissions/solutions/ARXP-30031/artifacts/shunyaekam-ratchet-power-tightness/check_power.py
OPENBLAS_NUM_THREADS=1 python3.14 submissions/solutions/ARXP-30031/artifacts/shunyaekam-ratchet-power-tightness/check_power.py --numerical
~~~

The [sharper bound and weak-force limit](stronger-bound.md) improve the finite guarantee for the same controller and compute its leading coefficient using the actual history-conditioned information rate. Run `python3 check_stronger_bound.py` from this directory for the supplementary arithmetic replay.
