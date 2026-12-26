import Mathlib

/-!
# The Fatou conjecture: density of hyperbolicity in the quadratic family (MATH-10090)

Formalization of the Fatou conjecture as stated in the catalog: the quadratic family
`z ↦ z ^ 2 + c` of maps of the complex plane is hyperbolic for an open dense set of parameters `c`.

A quadratic polynomial is hyperbolic when it is expanding on its Julia set. For the family
`z ^ 2 + c` this is equivalent to the following behaviour of the orbit of the critical point `0`:
either the critical orbit tends to infinity, or it converges to an attracting periodic cycle.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - Wikipedia, Mandelbrot set (the hyperbolicity conjecture, implied by MLC):
    <https://en.wikipedia.org/wiki/Mandelbrot_set>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `quadraticMap`, `AttractingCycleOf`,
  `HyperbolicParam` and `FatouConjecture`, proves that the Fatou conjecture splits into openness and density,
  and verifies that `c = 0` and `c = -1` are hyperbolic parameters (superattracting
  fixed point and superattracting 2-cycle). It does not settle `FatouConjecture`.
-/

open Filter Topology

/-- The quadratic map `z ↦ z ^ 2 + c`. -/
def quadraticMap (c : ℂ) : ℂ → ℂ := fun z => z ^ 2 + c

/-- `p` lies on an attracting cycle of period `n ≥ 1` of `f`: `f^[n] p = p` and the multiplier
`(f^[n])'(p)` has modulus strictly less than `1`. -/
def AttractingCycleOf (f : ℂ → ℂ) (n : ℕ) (p : ℂ) : Prop :=
  0 < n ∧ f^[n] p = p ∧ ‖deriv (f^[n]) p‖ < 1

/-- The forward orbit of the critical point `0` converges to the cycle of `p`: its distance to the
finite set `{f^[j] p | j < n}` tends to `0`. -/
def CriticalOrbitConvergesTo (c : ℂ) (n : ℕ) (p : ℂ) : Prop :=
  Tendsto (fun k : ℕ => Metric.infDist ((quadraticMap c)^[k] 0)
    ((fun j : ℕ => (quadraticMap c)^[j] p) '' Set.Iio n)) atTop (𝓝 0)

/-- The critical orbit of `z ^ 2 + c` tends to infinity. -/
def CriticalOrbitEscapes (c : ℂ) : Prop :=
  Tendsto (fun k : ℕ => ‖(quadraticMap c)^[k] 0‖) atTop atTop

/-- A parameter `c` is hyperbolic when the critical orbit escapes to infinity or converges to an
attracting cycle. -/
def HyperbolicParam (c : ℂ) : Prop :=
  CriticalOrbitEscapes c ∨
    ∃ n : ℕ, ∃ p : ℂ, AttractingCycleOf (quadraticMap c) n p ∧ CriticalOrbitConvergesTo c n p

/-- The set of hyperbolic parameters of the quadratic family. -/
def hyperbolicSet : Set ℂ := {c | HyperbolicParam c}

/-- Open problem (MATH-10090, Fatou conjecture): the hyperbolic parameters of the quadratic family
form an open dense subset of `ℂ`. -/
def FatouConjecture : Prop := IsOpen hyperbolicSet ∧ Dense hyperbolicSet

theorem quadraticMap_iterate_zero (c : ℂ) : (quadraticMap c)^[0] 0 = 0 := rfl

theorem quadraticMap_apply (c z : ℂ) : quadraticMap c z = z ^ 2 + c := rfl

/-- `0` is a fixed point of `z ^ 2`. -/
theorem quadraticMap_zero_fixed : quadraticMap 0 0 = 0 := by
  simp [quadraticMap]

/-- The multiplier of the fixed point `0` of `z ^ 2` is `0`. -/
theorem deriv_quadraticMap_zero : deriv (quadraticMap 0) 0 = 0 := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + 0) (2 * 0) 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℂ)).add_const 0)
  have h2 : deriv (quadraticMap 0) 0 = 2 * 0 := h.deriv
  rw [h2]
  ring

/-- `c = 0` is a hyperbolic parameter: `0` is a superattracting fixed point. -/
theorem hyperbolicParam_zero : HyperbolicParam 0 := by
  right
  refine ⟨1, 0, ⟨one_pos, ?_, ?_⟩, ?_⟩
  · simp [quadraticMap]
  · rw [Function.iterate_one, deriv_quadraticMap_zero]
    simp
  · unfold CriticalOrbitConvergesTo
    have h : ∀ k : ℕ, (quadraticMap 0)^[k] 0 = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [quadraticMap]
    have hmem : (0 : ℂ) ∈ (fun j : ℕ => (quadraticMap 0)^[j] 0) '' Set.Iio 1 :=
      ⟨0, by simp, rfl⟩
    have : (fun k : ℕ => Metric.infDist ((quadraticMap 0)^[k] 0)
        ((fun j : ℕ => (quadraticMap 0)^[j] 0) '' Set.Iio 1)) = fun _ => 0 := by
      funext k
      rw [h k]
      exact Metric.infDist_zero_of_mem hmem
    rw [this]
    exact tendsto_const_nhds

/-- `z ^ 2 - 1` swaps `0` and `-1`. -/
theorem quadraticMap_neg_one_zero : quadraticMap (-1) 0 = -1 := by
  simp [quadraticMap]

theorem quadraticMap_neg_one_neg_one : quadraticMap (-1) (-1) = 0 := by
  simp [quadraticMap]

/-- `0` is a periodic point of period `2` for `z ^ 2 - 1`. -/
theorem quadraticMap_neg_one_period_two : (quadraticMap (-1))^[2] 0 = 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, quadraticMap_neg_one_zero,
    quadraticMap_neg_one_neg_one]

/-- The multiplier of the 2-cycle of `z ^ 2 - 1` is `0`. -/
theorem deriv_iterate_two_neg_one : deriv ((quadraticMap (-1))^[2]) 0 = 0 := by
  have hf : ∀ z : ℂ, HasDerivAt (quadraticMap (-1)) (2 * z) z := by
    intro z
    have h := (hasDerivAt_pow 2 z).add_const (-1)
    have e : (↑2 * z ^ (2 - 1) : ℂ) = 2 * z := by norm_num
    rw [← e]
    exact h
  have hcomp : HasDerivAt (quadraticMap (-1) ∘ quadraticMap (-1))
      (2 * quadraticMap (-1) 0 * (2 * 0)) 0 :=
    (hf (quadraticMap (-1) 0)).comp 0 (hf 0)
  have hit : (quadraticMap (-1))^[2] = quadraticMap (-1) ∘ quadraticMap (-1) := by
    funext z
    simp [Function.iterate_succ]
  rw [hit]
  rw [hcomp.deriv]
  ring

/-- `c = -1` is a hyperbolic parameter: `0` lies on a superattracting cycle of period `2`. -/
theorem hyperbolicParam_neg_one : HyperbolicParam (-1) := by
  right
  refine ⟨2, 0, ⟨two_pos, quadraticMap_neg_one_period_two, ?_⟩, ?_⟩
  · rw [deriv_iterate_two_neg_one]
    simp
  · unfold CriticalOrbitConvergesTo
    have hmem : ∀ k : ℕ, (quadraticMap (-1))^[k] 0 ∈
        (fun j : ℕ => (quadraticMap (-1))^[j] 0) '' Set.Iio 2 := by
      intro k
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨0, by simp, ?_⟩
        subst hm
        rw [← two_mul]
        induction m with
        | zero => rfl
        | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, quadraticMap_neg_one_period_two, ih]
      · refine ⟨1, by simp, ?_⟩
        subst hm
        show (quadraticMap (-1))^[1] 0 = _
        rw [Function.iterate_one]
        induction m with
        | zero => simp [quadraticMap]
        | succ m ih =>
          rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Function.iterate_add_apply,
            quadraticMap_neg_one_period_two, ih]
    have : (fun k : ℕ => Metric.infDist ((quadraticMap (-1))^[k] 0)
        ((fun j : ℕ => (quadraticMap (-1))^[j] 0) '' Set.Iio 2)) = fun _ => 0 := by
      funext k
      exact Metric.infDist_zero_of_mem (hmem k)
    rw [this]
    exact tendsto_const_nhds

theorem zero_mem_hyperbolicSet : (0 : ℂ) ∈ hyperbolicSet := hyperbolicParam_zero

theorem neg_one_mem_hyperbolicSet : (-1 : ℂ) ∈ hyperbolicSet := hyperbolicParam_neg_one

/-- The Fatou conjecture splits into openness and density of the hyperbolic parameters. -/
theorem fatouConjecture_iff :
    FatouConjecture ↔ IsOpen hyperbolicSet ∧ Dense hyperbolicSet := Iff.rfl
