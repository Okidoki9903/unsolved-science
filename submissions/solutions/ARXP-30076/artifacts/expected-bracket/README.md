# Expected Poisson brackets in classical entropic uncertainty bounds

This contribution answers **Problem 3.12** in the linked preprint. The
catalog's ARXP-30076 record indexes the whole preprint. The scope of this
contribution is the expected-bracket inequality and winding-angle question.

## Counterexample

Take independent standard normal random variables $U,V$, let
$(Q,P)=(U,e^{-U}V)$, and use the observables $u=q,\ v=e^q p$.
The map is a smooth global diffeomorphism, with inverse
$(u,v)\mapsto(u,e^{-u}v)$. The pushforward is $(U,V)$, so
$\sigma_u\sigma_v=1$. The Poisson bracket is $\{u,v\}=e^q$, and
its mean absolute value is $\mathbb E e^U=e^{1/2}$.

The input density relative to Liouville volume is
$$
  \rho(q,p)=(2\pi)^{-1}\exp(q-q^2/2-e^{2q}p^2/2).
$$
Evaluating its negative log on $(Q,P)$ gives
$\log(2\pi)-U+(U^2+V^2)/2$, whose expectation is $\log(2\pi e)$.
Thus the proposed right-hand side is $e^{1/2}>1$. The Lean theorem
**ExpectedBracket.arithmetic_bound_counterexample_liouville** includes the
actual entropy integral and the strict inequality.

## Broader results

The [manuscript PDF](manuscript.pdf) supplies an exact validity criterion for
regular finite-sheeted observables. If $g$ is the output density, $G$
the moment-matched product Gaussian, $j$ the absolute Jacobian,
$Y$ the output and $B$ the inverse branch, the expected-bracket
inequality holds exactly when
$$
 D(g\Vert G)\ \ge\
 H(B\mid Y)+\log\mathbb E j-\mathbb E\log j.
$$
For the winding map of degree $w$, the shift in entropy is
$\log w-H(B\mid Y)$, which varies with the input law. This application
uses the piecewise-bijective entropy identity of Geiger and Kubin.
For global diffeomorphisms of the plane, the manuscript proves a
classification: the bound holds for every admissible state precisely
when the absolute Jacobian is constant. Folding a standard Gaussian
along the line q=0 illustrates why this conclusion needs
injectivity. The Jacobian has absolute value one on each branch and
the folded standard deviation is $\sqrt{1-2/\pi}$, below the predicted
lower bound of one.

The full argument and the sharp bound for the indicated circle map
are in the manuscript.

## Local verification

[Download the pinned Lean replay archive](https://raw.githubusercontent.com/MattHalloran/unsolved-science/4fb1274089a0fd1dc0127ba0ab06532a51019cc6/submissions/solutions/ARXP-30076/artifacts/expected-bracket/expected-bracket-lean-replay.zip). It contains the two modules, checksums, and setup instructions. [LaTeX source](manuscript.tex)

From the venue checkout after provisioning the formal environment:

    python3 tools/unsolved.py verify ARXP-30076 submissions/solutions/ARXP-30076/artifacts/expected-bracket/ExpectedBracket.lean
    python3 tools/unsolved.py verify ARXP-30076 submissions/solutions/ARXP-30076/artifacts/expected-bracket/WindingAlgebra.lean

The first file formalizes the explicit unit-parameter counterexample.
The second checks finite-branch algebra. The manuscript gives the
general analytic arguments. The result was developed and independently
reviewed with AI assistance.

[Source problem](https://arxiv.org/html/2607.07851v1#S3.SS3) ·
[Prior entropy identity](https://doi.org/10.3390/e18110410)
