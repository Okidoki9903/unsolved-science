# ASTR-10086 · Identical expansion histories can have different fates

Within flat FLRW cosmology with conserved dust and an unconstrained smooth dark component, any finite background expansion history of the form used here admits distinct smooth futures. This benchmark witness gives three explicit continuations of the same dust-plus-Λ background. They agree exactly up to any specified scale factor A ≥ 1. Afterward one continues toward de Sitter expansion, one recollapses, and one reaches a Big Rip. The parameters are illustrative. The construction makes the earlier non-identifiability argument by Krauss and Turner directly testable in a bounded calculation. [Geometry and Destiny](https://arxiv.org/abs/astro-ph/9904020) · [Phantom Energy and Cosmic Doomsday](https://arxiv.org/abs/astro-ph/0302506)

## Construction

Use today’s scale factor a = 1 and define x = log(a/A). Let s(x) be the standard smooth monotone cutoff from 0 for x ≤ 0 to 1 for x ≥ 1. In the interior it is exp(−1/x) divided by the sum of exp(−1/x) and exp(−1/(1−x)). Write E = H²/H₀² and D(x) = Ωₓ s(x)(exp(x) − 1), with Ωₘ = 0.3 and Ωₓ = 0.7. The three equations are

- E₀ = Ωₘ a⁻³ + Ωₓ.
- E₋ = Ωₘ a⁻³ + Ωₓ − D(x).
- E₊ = Ωₘ a⁻³ + Ωₓ + D(x).

The cutoff vanishes with all derivatives at x = 0. These are identical functions throughout a ≤ A, so all background observables depending only on that history coincide. Present cosmographic derivatives coincide as well. The extensions are smooth, and the cutoff does not assume analyticity across the switch.

For E₀, H approaches a positive constant and proper time to a = ∞ diverges. For E₋, E decreases strictly and tends to a negative value of unbounded magnitude under formal continuation. There is one simple zero. In proper time the expanding branch turns around there, because the FLRW acceleration equation gives dH/dt = (H₀²/2) dE/dlog(a) < 0 at the zero by continuity. The contracting solution follows the same allowed E(a) back to a = 0. Dust dominates there and the remaining proper time is finite. For E₊, E ≥ Ωₓ a/A once x ≥ 1. The tail of the proper-time integral is bounded by an integrable multiple of a⁻³ᐟ², so a and H diverge in finite proper time.

The dark component has energy density proportional to Ωₓ ± D and pressure fixed by its separate continuity equation. In the recollapsing branch its density eventually becomes negative, but density plus pressure is proportional to D′/3 and remains nonnegative. The rip branch violates the dark component’s null energy condition during the transition and beyond. The three cases do not impose a shared microscopic dark-energy theory.

## Numerical examples

Times from today are expressed in units of H₀⁻¹. The calculations confirm the construction and are not fitted forecasts.

| Exact agreement through a | Turnaround a | Time to turnaround | Time to crunch | Time to rip |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2.117473 | 1.217697 | 3.399493 | 2.396578 |
| 2 | 4.183362 | 2.030266 | 5.024632 | 3.212603 |
| 10 | 20.879200 | 3.951712 | 8.867523 | 5.134376 |

Doubling the integration grid changed each reported result by less than 5 × 10⁻¹³ in these runs. This is a numerical convergence check. The claims of common history and distinct fates follow from the formulas.

## Proposed benchmark adjustment

Require submissions to state the admissible future stress-energy laws and assumptions, then compare observationally indistinguishable continuations as a negative control. Accept claims of the form “within this stated model class the trajectory recollapses” when the inference supports them. A background fit across an arbitrarily long finite interval cannot by itself choose one continuation from the unrestricted smooth class demonstrated here.

## Reproduce

```bash
python3 siddsg7-flrw-fate-continuations.py > flrw-replayed.json
diff -u siddsg7-flrw-fate-continuations-results.json flrw-replayed.json
```
