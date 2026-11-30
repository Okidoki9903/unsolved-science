# Closed-form global Lyapunov functions for the AKP family via global linearization (ARXC-30164)

Follow-up to the log-polynomial certificates (PR #2426) and to the dead end for the AKP 3-chain (PR #2427).
That dead end shows that no single-level log-polynomial V certifies the chain. This note gives an exact,
closed-form V for the chain, of exponential type:

```
x0' = x0 (x1 - 1),  x1' = x1 (x2 - 1),  x2' = -x2

y2 = x2
y1 = x1 e^{x2}
y0 = x0 exp( x1 F(x2) ),   F(a) = (e^a - 1)/a = sum_{k>=0} a^k/(k+1)!   (entire, F > 0)

dy/dt = -y   exactly,   so   V = y0^2 + y1^2 + y2^2   has   dV/dt = -2V.
```

**Hand check.** `d/dt (x1 F(x2)) = x1(x2-1)F - x1 x2 F' = -x1`, using `a F'(a) = 1 + (a-1)F(a)`. So
`d/dt y0 = y0 (x1 - 1 - x1) = -y0`.

**Why V is a global Lyapunov function.** `x -> y` is triangular with positive multipliers, so it is a
bijection of R³ with continuous inverse: `x2 = y2`, `x1 = y1 e^{-y2}`, `x0 = y0 exp(-x1 F(x2))`.
Hence V is smooth, V(0) = 0, V > 0 elsewhere, and every sublevel set is compact (V is radially unbounded).
Also `V(x(t)) = V(x(0)) e^{-2t}`.

This V is consistent with the growth obstruction: `V(1,1,K) ~ exp(2(e^K-1)/K)`, which matches the doubly
exponential transient `ln x0 ~ e^{0.63K}`. The obstruction only rules out V that grow like a polynomial in
logarithms, and this V does not.

## Certificates and checker

`exp_lyapunov_cert.py` is pure Python with exact rationals. It checks every claim as an identity of
polynomials in x and auxiliary symbols `a_k = exp(N_k/d_k)`:
- **Consistency:** `d D(N) - N D(d) = h d²`, where the derivation D is driven by f.
- **Removable singularity:** `N_k` vanishes on `d_k = 0`, so each a_k is smooth and positive on Rⁿ.
- **Triangularity:** each multiplier depends only on the variables of the later coordinates.
- **Linearization:** `D(y_i) = -r y_i`.

`certs_exp/` holds exact certificates for AKP2, AKP_quad (`y0 = x0 e^{x1²/2}`), AKP_twogain (`y0 = x0 e^{x1+x2}`),
AKP_mutual (`y0 = x0 e^{x2}`, `y1 = x1 e^{x2}`) and the AKP 3-chain.

`test_exp_lyapunov_cert.py` runs 5 valid certificates and 7 tampered ones: a singular exponent, a wrong rate, a wrong
coordinate order, a changed system, a wrong decay rate, a dropped multiplier, and a wrong power. It also runs an RK4
cross-check: `V(x(t))/(V(x0)e^{-2t})` deviates from 1 by at most 8e-12 on [0,4].

## The whole chain family

For the n-chain `x_i' = x_i(x_{i+1} - 1)` (i < n), `x_n' = -x_n`, set
`G_i(x) = ∫_0^∞ x_{i+1}(s; x) ds` along the flow and `y_i = x_i e^{G_i}`, `y_n = x_n`.
- Since `G_i(x(t)) = ∫_t^∞ x_{i+1}`, we get `dG_i/dt = -x_{i+1}`, so `dy_i/dt = -y_i`.
- G_i depends only on x_{i+1..n}, so the map is triangular and invertible.
- The integral converges locally uniformly because x_{i+1}(s) decays exponentially, so G_i is smooth.
- Therefore `V = |y|²` is a global Lyapunov function with `dV/dt = -2V` for every chain length.

Explicit forms:
- 2-chain: `G = x1`.
- 3-chain: `G0 = x1 (e^{x2}-1)/x2`, `G1 = x2`.
- 4-chain (variables x0..x3): `G0 = x1 ∫_0^1 exp( x2 (e^{x3 u} - 1)/x3 ) du`. This is not elementary.
  It is the next concrete target, for symbolic models as well as for exact checking.

## Relation to the paper

The y_i are principal Koopman eigenfunctions (eigenvalue -1) of these systems. For globally linearizable
systems, the problem "find a Lyapunov function" can be replaced by "find linearizing coordinates", which
gives V for free with an exact decay rate.

The paper's transformer found `ln(1+5x0²)+x1²` for AKP2. The linearization gives `x0² e^{2x1} + x1²` for
AKP2, and it also handles the 3-chain, where every log-polynomial V provably fails.

**Limitations.** The checker needs the user to supply the coordinates; it does not find them. It covers
exponents with at most a single-variable denominator. The n ≥ 4 statement is proved by the flow argument
above, not by the exact checker.
