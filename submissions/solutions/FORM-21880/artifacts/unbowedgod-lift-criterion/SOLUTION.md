# When does a factorization of the primal part lift? A criterion for Clifford algebras Cl(p,q,1)

**FORM-21880.** Z. Li, D. F. Scharler, H.-P. Schröcker, *Factorization results for left polynomials in some associative real algebras: state of the art, applications, and open questions*, J. Comput. Appl. Math. 349 (2019) 508-522, [arXiv:1803.06194v6](https://arxiv.org/abs/1803.06194). The catalog title is that of the earlier arXiv version. Type claimed: `reduction`.

## The question, verbatim

Section 6.5, pages 17-18. Let `A = (t - a₁)(t - a₂)⋯(t - aₙ)` be a factorization of the primal part in `Cl(p,q,0)`.

> We make the ansatz (11) C = (t − a₁ − εb₁)(t − a₂ − εb₂) ⋯ (t − aₙ − εbₙ) with yet undetermined coefficients b₁, b₂, …, bₙ of vanishing primal part. Comparing coefficients on both sides of (11) yields a system of linear equations for the unknown real coefficients of b₁, b₂, …, bₙ. [...]
>
> Generically, the solution to the linear system is unique but we already encountered cases with infinitely many solutions or with no solution at all (Examples 7 and 8). The algebra and geometry of factorization of non-motion polynomials in DH[t] (and in particular a kinematic interpretation) occurs in the theses [9, 11] but numerous open issues remain. In particular, sufficient criteria for existence of factorizations, that is, solvability of the system of linear equations arising from (11), would be desirable.

## Result

Let `â` be the grade involution of `Cl(p,q,0)`. Fix `a₁, …, aₙ`.

**Criterion.** The system arising from (11) is solvable for every dual part if and only if, for all `i < j`, the map `x ↦ â_i x − x a_j` is bijective on `Cl(p,q,0)`. In that case the solution is unique for every dual part.

The theorem holds for any ring `R` of primal parts and any bimodule `M` of dual parts. Sufficiency and uniqueness need no finiteness; necessity needs `M` finite-dimensional. For dual quaternions (`ε` central) the condition becomes: no two of the `a_i` agree in real part and norm, that is, no two are conjugate.

```lean
theorem existsUnique_lift (n : ℕ) (a : Fin n → R)
    (h : ∀ i j, i < j → Function.Bijective fun x : M => a i • x - op (a j) • x)
    (B : (TrivSqZeroExt R M)[X]) (hB : IsDual B) (hdeg : B.degree < n) :
    ∃! b : Fin n → M, (List.ofFn fun i => lin (a i) (b i)).prod =
      (List.ofFn fun i => lin (a i) (0 : M)).prod + B

theorem clifford_iff (Q : QuadraticForm k V) [FiniteDimensional k (CliffordAlgebra Q)] (n : ℕ)
    (a : Fin n → CliffordAlgebra Q) :
    (∀ B, IsDual B → B.degree < n → ∃ b, (List.ofFn fun i => lin (a i) (b i)).prod =
        (List.ofFn fun i => lin (a i) 0).prod + B) ↔
    ∀ i j, i < j → Function.Bijective fun x : CliffordAlgebra Q =>
      CliffordAlgebra.involute (a i) * x - x * a j

theorem dual_quaternion_iff (n : ℕ) (a : Fin n → ℍ[ℝ]) :
    (∀ B : (DualNumber ℍ[ℝ])[X], IsDual B → B.degree < n →
      ∃ b : Fin n → ℍ[ℝ], (List.ofFn fun i => lin (a i) (b i)).prod =
        (List.ofFn fun i => lin (a i) (0 : ℍ[ℝ])).prod + B) ↔
    ∀ i j, i < j → ¬ ((a i).re = (a j).re ∧ normSq (a i) = normSq (a j))
```

## Proof

Write `c = aₙ`, `A' = (t - a₁)⋯(t - aₙ₋₁)` and let `W` be the composition of the maps `S_i : x ↦ x c − a_i x`, `i < n`. Since dual times dual is zero, the product (11) equals `P'(t − c) − A' εbₙ`, where `P'` is the product of the first `n − 1` factors. Right evaluation at `c` kills `P'(t − c)` and sends `A' εm` to `εW(m)` (`eval_P_mul_C`). So the dual part `B` forces `W(bₙ) = −B(c)`. Once `bₙ` is chosen, `B + A'εbₙ` is right divisible by `t − c`, with a dual quotient of degree below `n − 1`, and induction applies (`exists_lift`, `unique_lift`). Conversely, solvability for constant `B` makes `W` surjective, hence every `S_i` bijective in finite dimension, and solvability for multiples of `t − c` passes to `n − 1` (`bij_of_solvable`). For quaternions, `a y − y b̄` lies in the kernel of `x ↦ a x − x b` when `a` and `b` share real part and norm, which gives `quaternion_bij_iff`.

## Definitions, compared with the paper

| Paper | Lean |
|---|---|
| left polynomials, `t` commutes with coefficients (Section 2) | Mathlib `Polynomial` over a noncommutative ring |
| `c = a + εb`, `ε² = 0` (Section 6.5) | `TrivSqZeroExt R M`, `inl a + inr b` |
| `Cl(p,q,1)`, where `ε` is the null generator | `M = Tw involute`: left action `a • x = â x`, right action `x c`, because `aε = εâ`. The identification `Cl(p,q,1) ≅ TrivSqZeroExt (Cl(p,q,0)) (Tw involute)` is by hand, not in Lean |
| `DH`, where `ε` is central | Mathlib's `DualNumber ℍ[ℝ]` |
| monic `C` with primal part `A` | `A + B` with `IsDual B` and `B.degree < n` |
| ansatz (11) | `(List.ofFn fun i => lin (a i) (b i)).prod` |

`dual_quaternion_iff` instantiates every hypothesis and has both outcomes, so the criterion is not vacuous. `artifacts/unbowedgod-lift-criterion/check.py` compares the rank of the system with the criterion in exact arithmetic on 480 random cases (dual quaternions, `Cl(2,0,1)`, `Cl(1,1,1)`, split quaternions with central `ε`; 189 of them singular) with no mismatch.

## Prior art and searches

- J. Siegele, M. Pfurner, H.-P. Schröcker, *Factorization of dual quaternion polynomials without Study's condition*, Adv. Appl. Clifford Algebras 31 (2021), [arXiv:2010.01945](https://arxiv.org/abs/2010.01945), read in full. Theorem 3.5 states a criterion for a single dual quaternion polynomial whose primal part has no real factor. For `DH` this covers existence in the generic case. It does not treat other Clifford algebras, primal parts with real factors, or the question for which factorizations of `A` every dual part can be reached.
- Also checked: arXiv 2209.02306 (motion polynomials), 2609.35518 (dual slice functions, 2026), 1805.03539. No Sylvester-type criterion found. Queries: "factorization of non-motion polynomials dual quaternions sufficient criteria", and the OpenAlex list of works citing the source.

## Scope

The criterion concerns solvability for all dual parts, for a fixed factorization of the primal part. For one given dual part the recursion `W(bₙ) = −B(c)` decides solvability step by step, but no closed form is given when some map is singular. "Sufficient criteria would be desirable" has no unique answer, so this is filed as a reduction.
