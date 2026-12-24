# At the critical ratio β=1 the PSFFA queue has an elementary closed form

Mageed (2024) derives a closed-form solution of the time-varying PSFFA equation (9) under a constant ratio β of the time-dependent mean arrival and service rates (Theorem 1, eq. 10). The excerpt does not legibly reproduce (8)–(10). This entry assumes the standard M/M/1 PSFFA form used in the cited fluid-flow literature: G(x) = x/(1+x), so dx/dt = λ(t) − μ(t)·x/(1+x).

Assuming the standard M/M/1 PSFFA form, set λ = βμ and τ(t) = ∫₀ᵗ μ(s) ds. Then dx/dτ = β − x/(1+x) = (β − (1−β)x)/(1+x).

β < 1: the equilibrium is x* = β/(1−β). Linearising there gives slope −(1−β)² in τ, so the relaxation rate in real time is μ(t)(1−β)². This rate goes to 0 as β → 1. Example: β = 1/2 gives x* = 1 and rate μ/4.

β = 1: the equation is (1+x) dx = dτ. So (1+x)² = (1+x₀)² + 2τ, and x(t) = √((1+x₀)² + 2τ(t)) − 1. The queue grows like √(2τ), with no equilibrium and no linear drift. For β > 1, dx/dτ → β − 1 as x grows, so growth is asymptotically linear.

Benchmark: μ(t) = 2t and x₀ = 0, so τ = t². At t = 2, x = √9 − 1 = 2. Checking the ODE: dx/dt = 2t/√(1+2t²) = 4/3, and the right-hand side is μ/(1+x) = 4/(1+2) = 4/3.

Gives an elementary closed form and a verifiable instance for the boundary ratio β = 1, under the stated standard PSFFA form. It does not claim that the paper's eq. (10) is singular at β = 1 or takes any particular functional form, because the printed equation is not legible in the excerpt. It does not re-derive the paper's numerical experiments or its stability claims for β ≠ 1. If the earlier variable-ratio family includes a ratio identically equal to 1 as a member, this case is a special instance of it rather than a new result.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `(1+0)*(1+0)+2*4` | `9` | `9` |
| `3-1` | `2` | `2` |
| `(2*2)/3` | `4/3` | `4/3` |
| `4/(1+2)` | `4/3` | `4/3` |
| `(1/2)/(1-1/2)` | `1` | `1` |
| `(1-1/2)*(1-1/2)` | `1/4` | `1/4` |

### Evidence locations

- Article search phrase “closed form solution of (9) for a proposed”.
- Article search phrase “the function is well known in many queueing systems”.

[Catalog source](https://doi.org/10.21203/rs.3.rs-3900640/v1) · [Full text](https://www.researchsquare.com/article/rs-3900640/latest.pdf)
