# Lyapunov's second method: a class where it is necessary and sufficient, and where restricted forms fail (MATH-10102)

The question asks for which classes of ODEs Lyapunov's second method gives necessary and sufficient conditions for
(asymptotic) stability. This contribution settles one explicit class exactly. It also shows that the "classical"
restricted forms (polynomial V, log-polynomial V) are not sufficient there.

## The class: AKP cascades (polynomial vector fields)

```
x_i' = x_i (x_{i+1} - 1)   (0 <= i < n-1),     x_{n-1}' = -x_{n-1}        (and variants, see certs_exp/)
```

These are polynomial and globally asymptotically stable (GAS), and they have arbitrarily large transients.

**1. Necessity and sufficiency hold, constructively.** Set G_i(x) = ∫_0^∞ x_{i+1}(s; x) ds along the flow and
y_i = x_i e^{G_i}. Then dy_i/dt = −y_i. The map x → y is triangular with positive multipliers, so it is a global
homeomorphism, and V = |y|² is a smooth, positive definite, radially unbounded Lyapunov function with dV/dt = −2V.

For n ≤ 3 the coordinates are elementary: y = (x0 exp(x1 (e^{x2}−1)/x2), x1 e^{x2}, x2). The exact checker
`exp_lyapunov_cert.py` (pure Python, rationals) certifies AKP2, AKP_quad, AKP_twogain, AKP_mutual and the AKP 3-chain
by exact identities in Q[x, e^{…}]. `test_exp_lyapunov_cert.py` rejects 7 tampered certificates and runs an RK4
cross-check that V(x(t)) = V(x0) e^{−2t} to 8e-12.

**2. Polynomial V is not enough.** A radially unbounded polynomial V satisfies V ≥ κ|x|^α − C (growth dichotomy
for semialgebraic functions). Along AKP2 or AKP_quad from (1, K), |x(1)| ≥ exp(c K) or exp(c K²), while
V(x(0)) = poly(K). That contradicts dV/dt ≤ 0. So no polynomial Lyapunov function exists, strict or not. (For AKP2
this is the Ahmadi–Krstić–Parrilo phenomenon.)

**3. Log-polynomial V is not enough.** For V = P + Σ c_i ln(1+s_i) (P, s_i ≥ 0 polynomials, c_i > 0), radial
unboundedness forces V ≥ κ ln|x| − C. The 3-chain from (1,1,K) has ln x0(2) ≥ e^{0.632K−2} − 2 (`chain3_growth.py`),
while V(1,1,K) = poly(K). That is a contradiction. The same holds for every longer chain.

**Answer for this class.** Lyapunov's second method is necessary and sufficient, but the required V must grow at
least as fast as the transients, which are exponential-type for chains. Any fixed class of functions with slower growth
(polynomial, single-level logarithm) fails. In general: whenever a GAS ODE is globally C¹-conjugate to ẏ = −y, the
function V = |Φ(x)|² is an exact Lyapunov function. So "globally linearizable" is a class where the method is
necessary and sufficient with an explicit V.

**Not settled:** the general question for arbitrary ODEs (converse theorems give existence of V, but not in any
explicit class).
