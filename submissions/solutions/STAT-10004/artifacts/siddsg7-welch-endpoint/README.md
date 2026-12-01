# Welch's null rejection probability near a dominant two-observation sample

Consider the two-sided Welch–Satterthwaite test with nominal level `alpha`, unrounded degrees of freedom, and two independent normal samples of sizes 2 and `m >= 2`. Write `p` for the second sample's fraction of the true variance of the difference of means,

```text
p = (sigma2^2/m) / (sigma1^2/2 + sigma2^2/m).
```

Under equal population means, let `P(alpha,p,m)` be the rejection probability. The limiting value at `p = 0` is exactly `alpha`. For each fixed `alpha in (0,1)` and integer `m >= 2`, we obtain

```text
P(alpha,p,m) = alpha + K(alpha) p log(1/p) + D(alpha,m) p + o(p).
```

With `theta = pi alpha/2` and `c = cot(theta)`, the universal leading coefficient is

```text
J(theta) = integral_0^theta log(2 sin t) dt + (3/8) sin(2 theta).
K(alpha) = -2 (1+c^2) J(theta) / pi.
```

There is a unique interior zero `alpha_* ≈ 0.728373439202`. For every fixed second sample size, the approach is from above for `0 < alpha < alpha_*` and from below for `alpha_* < alpha < 1`. At a nominal 5% level, `K ≈ 17.09294826925`. The leading correction has infinite right derivative there, even though the endpoint test is calibrated. The next coefficient `D(alpha,m)` is given below.

Wang computed finite-sample rejection probabilities of Welch tests at selected parameters. The contribution here is the expansion at the endpoint, the explicit leading coefficient, its unique sign change, and the second coefficient that carries the dependence on the other sample size. This studies the named approximate test under normal sampling. The global maximum over the variance ratio, exact-test optimality, and behavior under nonnormal sampling remain outside the result. [Welch (1947)](https://doi.org/10.1093/biomet/34.1-2.28) · [Wang (1971)](https://doi.org/10.2307/2283538)

## Conditioning and expansion

Let `d = m-1`, `X ~ chi_square(1)`, `Y ~ chi_square(d)/d`, independently. The normal contrast under the null is independent of both sample variance estimates. Let `g(z) = 2 Phi(-z)`, `c_nu = t_nu^{-1}(1-alpha/2)`, and `q = p/(1-p)`. With `a = qY/X`, the standardized threshold conditional on the two variance estimates is

```text
sqrt(1-p) sqrt(X) h(a),
h(a) = sqrt(1+a) c_{nu(a)},
nu(a) = (1+a)^2 / (1+a^2/d).
```

Here `c = c_1`. The quantiles are smooth in positive degrees of freedom by differentiating their density integrals locally and applying the implicit function theorem. Since `nu'(0) = 2`, set `A = h'(0) = c/2 + 2 (d c_nu/d nu)|_{nu=1}`. Also put `lambda = (1+c^2)/2`.

First omit the common scale `sqrt(1-p)` and condition on `r = qY`. Define `F(r) = E_X g(sqrt(X) h(r/X))`, with `F(0) = alpha`. On `x >= r`, subtract the first-order term `g'(c sqrt(x)) A r/sqrt(x)` from the integrand difference. Its integrated value, using the density of `X`, is

```text
-(A/pi) r integral_r^infinity exp(-lambda x) dx/x.
```

The integral is `log(1/r) - gamma - log(lambda) + o(1)`, with `gamma` Euler's constant. To obtain the remaining coefficient, change variables to `x = r z` in the integral of the subtracted residual. After division by `r`, the residual converges to `-I/pi`, where

```text
I = integral_0^infinity (h(1/z) - c - 1_{z>=1} A/z) dz
  = integral_0^1 (h(a) - c - A a) da/a^2
    + integral_1^infinity (h(a) - c) da/a^2.
```

For the interchange, when `0 < z < 1`, `h(1/z) = O(sqrt(1+1/z))` and bounded `g'` give an envelope `O(z^(-1/2))` after the density factor. When `z >= 1`, Taylor's theorem for `h` on `[0,1]` and bounded `g',g''` give `O(z^(-2) + sqrt(r) z^(-3/2))`. Both bounds allow integrable domination for `r <= 1`. Using `g'(0) = -sqrt(2/pi)` and the normalizing constant of the chi-square density then gives exactly the claimed limit. In particular, `K = -A/pi` and

```text
F(r) = alpha + K r log(1/r) + (K[-gamma-log(lambda)] - I/pi) r + o(r).
```

Now average over `r = qY`. Its mean is `q`, and `E Y log(Y) = psi(d/2 + 1) - log(d/2)` by differentiating the gamma moment formula. The remainder divided by `q` is dominated by a constant times `Y(1 + log^+(Y))` for `q <= 1`. For `r <= 1` the remainder is `O(r)`, and for `r >= 1` boundedness of `F` gives `O(r(1+log(r)))`.

Restoring the scale factor adds `c p/(2 pi lambda) + o(p)`. Indeed, for `T_p = sqrt(X) h(qY/X)` the difference `(g(sqrt(1-p) T_p) - g(T_p))/p` converges pointwise to `-c sqrt(X) g'(c sqrt(X))/2`. It is bounded uniformly for small `p` because `z g'(z)` is bounded on the nonnegative half-line. Integration against the chi-square density gives `c/(2 pi lambda)`. Since `q log(1/q) = p log(1/p) + o(p)`, the second coefficient is

```text
D(alpha,m) = K[-gamma - log(lambda) - psi(d/2 + 1) + log(d/2)]
             - I/pi + c/(2 pi lambda).
```

For `K >= 0`, this coefficient increases strictly with integer `m`. For each `a > 0`, `nu(a)` increases with `d` and the positive upper Student quantile decreases with degrees of freedom, so `h(a)` and `I` decrease strictly while `c,A` stay fixed. The quantile ordering follows from the density ratio for two degrees of freedom parameters `nu2 > nu1`. Its logarithmic derivative is `x(nu2-nu1)(1-x^2)/[(nu1+x^2)(nu2+x^2)]` for `x > 0`. The ratio starts above 1 and tends to 0, so the density crosses once. To see the starting inequality, the derivative in `nu` of the log density at zero is `(psi((nu+1)/2)-psi(nu/2)-1/nu)/2 > 0`. The digamma difference equals the integral over `t > 0` of `exp(-nu t/2)/(1+exp(-t/2))`, which exceeds `1/nu`. Finally, `E Y log(Y)` decreases by Jensen's inequality applied to the average of the leave-one-out means of `d+1` independent chi-square(1) variables.

## Leading coefficient and its sign

The derivative at `nu = 1` of the log Student density at `x` is

```text
log(2) - 1/2 - (1/2) log(1+x^2) + x^2/(1+x^2).
```

For the tail integral at the Cauchy quantile `c`, substitute `x = cot(t)`. Differentiating the two-sided tail with respect to `nu` yields `(2/pi)` times the integral from zero to `theta` of `log(2 sin t) + cos(2t)/2`. The derivative of the tail with respect to the cutoff is `-2/[pi(1+c^2)]`. Implicit differentiation gives

```text
(d c_nu/d nu)|_{nu=1}
    = (1+c^2) [integral_0^theta log(2 sin t) dt + sin(2 theta)/4].
```

Substitution into `A` gives `A = 2(1+c^2)J(theta)`. For its sign, both endpoint values of `J` on `[0, pi/2]` are zero, using `integral_0^{pi/2} log(2 sin t) dt = 0`. For `z = sin(theta)`,

```text
J'(theta) = log(2 z) + 3/4 - 3 z^2/2.
```

This increases in `z` through `1/sqrt(3)` and then decreases. It is negative as `z -> 0`, positive at its maximum, and negative at `z = 1` since `log 2 < 3/4`. Thus `J` first decreases below zero, next increases, and finally decreases from positive values to the endpoint zero. Strict monotonicity of the middle segment gives its unique interior zero and the sign on either side. The approximate value of `alpha_*` is a numerical evaluation of this exact characterization.

## Numerical controls

The script reproduces finite-ratio probabilities by integrating the exact conditional Student tail over an angular beta density. It checks those values independently at four controls by conditioning directly on both chi-square variables and integrating the normal tail. It evaluates `D` through the separate convergent integral above and checks the expansion at two variance shares for each of twelve level and sample-size pairs. Approximate values at nominal 5% are:

| Second sample size | Rejection at p = 0.10 | Rejection at p = 0.01 | D(0.05,m) |
| ---: | ---: | ---: | ---: |
| 2 | 0.035982677 | 0.061916560 | -129.6118 |
| 5 | 0.094979545 | 0.096177372 | -116.1870 |
| 20 | 0.119491001 | 0.104027881 | -112.4057 |

The values at `p = 0.10` illustrate a finite-ratio effect outside the asymptotic limit. For `m = 20` this setting corresponds to `sigma2^2/sigma1^2 = 10/9`. The numerical controls are floating-point quadrature. The expansion and sign result follow from the analysis above.

```sh
python -m pip install scipy
python verify.py
```
