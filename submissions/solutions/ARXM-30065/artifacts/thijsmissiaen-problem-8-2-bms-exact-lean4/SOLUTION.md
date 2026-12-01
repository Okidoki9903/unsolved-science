# Exact values of `bms([n], 2)` for `n = 1, 2, 3, 4` and a sharp upper bound for `n = 8`

**ARXM-30065 · Banakh & Protasov, Problem 8.2 (arXiv:0901.3356v2)**

In Section 8 of *Symmetry and colorings: Some results and open problems* ([arXiv:0901.3356v2](https://arxiv.org/abs/0901.3356v2)), Banakh and Protasov remark:

> "In contrast, values `bms([n], 2)` are not known even for small `n > 3`. For `n = 4` we know that `bms([4], 2) ≤ 5/24` — this explains why the constant `5/24` appeared in Theorem 8.1. Answers (even particular) to the following problems would be very interesting."
>
> **8.2. Problem.** Calculate the values `bms([n], r)` (at least for small `n` and `r = 2`).

## Main results (formally verified in Lean 4.36.0)

Using the exact definition in Section 8 of Banakh & Protasov, where a blurred 2-coloring of `[n]` is `p : Fin n → [0, 1]` (`χ₁ = p`, `χ₂ = 1 - p`) and
$$
\mathrm{bms}([n], 2) = \inf_{p \in [0, 1]^n} \sup_{c \in \mathbb{Z}} \max\left( \frac{1}{n} \sum_{\substack{0 \le k < n \\ 0 \le c - k < n}} p_k p_{c-k},\; \frac{1}{n} \sum_{\substack{0 \le k < n \\ 0 \le c - k < n}} (1 - p_k)(1 - p_{c-k}) \right),
$$
we prove with zero `sorry`s and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

| `n` | Result | Extremal / witness blurred coloring `p` |
| :--- | :--- | :--- |
| `1` | `bms([1], 2) = 1/4` | `(1/2)` |
| `2` | `bms([2], 2) = 2/9` | `(2/3, 1/3)` |
| `3` | `bms([3], 2) = (1 + √3)/12` | `((1 + √3)/4, 1/2, (3 - √3)/4)` |
| `4` | **`bms([4], 2) = 5/24`** | `(1/2, 1/2 + √3/6, 1/2 - √3/6, 1/2)` |
| `8` | **`bms([8], 2) ≤ 1331/6400 < 5/24`** | `(507, 493, 819, 758, 242, 181, 507, 493) / 1000` |

In particular, `bms([4], 2) = 5/24` is exact (resolving the first open case `n > 3` highlighted in Section 8), and by Theorem 8.1(2, 4) of Banakh & Protasov, the explicit rational witness at `n = 8` gives the sharp quantitative upper bound `ms([0, 1], 2) = bms([0, 1], 2) ≤ 1331/6400 = 0.20796875 < 5/24`.

## Proof summary for `bms([4], 2) = 5/24`

Write `p_i = 1/2 + x_i` with `x_i ∈ [-1/2, 1/2]` (`i = 1, 2, 3, 4`). By sign-flip (`x_i ↦ -x_i`) and reversal (`(x_1, x_2, x_3, x_4) ↦ (x_4, x_3, x_2, x_1)`), assume without loss of generality that `s := x_1 + x_2 + x_3 + x_4 ≥ 0` and `D := x_4 - x_1 ≥ 0`. Let `d := x_2 - x_3`, and denote the three middle reflection maxima (multiplied by `4`) by:
- `M₄ = 3/4 + x₂² + 2 x₁ x₃ + |s - x₄|`
- `M₆ = 3/4 + x₃² + 2 x₂ x₄ + |s - x₁|`
- `M₅ = 1 + 2 x₁ x₄ + 2 x₂ x₃ + s`

A direct algebraic identity shows:
$$
(1 + 3D)\bigl(M_4 + M_6 - \tfrac{5}{3}\bigr) + 2\bigl(M_5 - \tfrac{5}{6}\bigr)
= \frac{D}{3}\bigl(3(d + D) + 1\bigr)^2 + Q_3(x_1, x_4, s),
$$
where `Q₃(x₁, x₄, s)` is completely independent of `d = x₂ - x₃`. Splitting into the six sign/order regions of `(x₁, x₄, s)` and homogenizing on the corresponding simplices in `[-1/2, 1/2]`, `Q₃` expands in every region as a sum of strictly positive rational multiples of products of nonnegative variables. Since `1 + 3D > 0`, it is impossible for `M₄, M₅, M₆` to all be strictly below `5/6`, yielding `bms([4], 2) ≥ 5/24`.
