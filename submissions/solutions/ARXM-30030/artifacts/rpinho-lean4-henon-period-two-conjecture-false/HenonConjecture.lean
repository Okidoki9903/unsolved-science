import Mathlib

/-!
# A conjecture on rational periodic points of quadratic Hénon maps is false (ARXM-30030)

The survey *Hénon maps: a list of open problems* (arXiv:2312.03907), section
"Hénon maps over number fields (P. Ingram)", states the following conjecture, one of
"two more readily falsifiable conjectures":

> **Conjecture.** For all but finitely many `δ ∈ ℚ`, the `ℚ`-rational periodic points of any
> `f(x, y) = (y, y² + c − δx)` with `c ∈ ℚ` have period dividing 2.

We disprove it as stated. For every rational `t`, with `D = t² − t + 1`,

  `δ = 2 − 1/D`,   `c = −(t⁶ + 9t⁴ − 26t³ + 36t² − 24t + 8) / (4D²)`,
  `x₀ = −(t³ + t² − 2t + 2) / (2D)`,  `x₁ = x₀ + 1`,  `x₂ = x₀ + t`,

the point `(x₀, x₁)` has exact period 3 under `f`:
`(x₀, x₁) ↦ (x₁, x₂) ↦ (x₂, x₀) ↦ (x₀, x₁)`. For `t = n + 1`, `n ∈ ℕ`, the values
`δ = 2 − 1/(n² + n + 1)` are pairwise distinct, so infinitely many `δ` admit a rational point of
period 3, which does not divide 2. Example: `t = 2` gives `δ = 5/3`, `c = −26/9` and the cycle
`(−5/3, −2/3) ↦ (−2/3, 1/3) ↦ (1/3, −5/3)`.
-/

namespace HenonConjecture

/-- The quadratic Hénon map `(x, y) ↦ (y, y² + c − δx)` over `ℚ`. -/
def henon (δ c : ℚ) (P : ℚ × ℚ) : ℚ × ℚ := (P.2, P.2 ^ 2 + c - δ * P.1)

/-- The conjecture as printed in arXiv:2312.03907: outside a finite set of `δ`, every rational
periodic point of every `henon δ c` (`c ∈ ℚ`) has minimal period dividing 2. -/
def Conjecture : Prop :=
  ∃ S : Set ℚ, S.Finite ∧ ∀ δ ∉ S, ∀ c : ℚ, ∀ P : ℚ × ℚ,
    P ∈ Function.periodicPts (henon δ c) → Function.minimalPeriod (henon δ c) P ∣ 2

/-! ## The family of 3-cycles -/

def D (t : ℚ) : ℚ := t ^ 2 - t + 1
def dl (t : ℚ) : ℚ := 2 - 1 / D t
def cc (t : ℚ) : ℚ := -(t ^ 6 + 9 * t ^ 4 - 26 * t ^ 3 + 36 * t ^ 2 - 24 * t + 8) / (4 * D t ^ 2)
def x0 (t : ℚ) : ℚ := -(t ^ 3 + t ^ 2 - 2 * t + 2) / (2 * D t)

theorem D_pos (t : ℚ) : 0 < D t := by
  unfold D; nlinarith [sq_nonneg (t - 1 / 2)]

theorem eq1 (t : ℚ) : (x0 t + 1) ^ 2 + cc t - dl t * x0 t = x0 t + t := by
  have h := (D_pos t).ne'
  unfold x0 cc dl at *; field_simp; unfold D; ring

theorem eq2 (t : ℚ) : (x0 t + t) ^ 2 + cc t - dl t * (x0 t + 1) = x0 t := by
  have h := (D_pos t).ne'
  unfold x0 cc dl at *; field_simp; unfold D; ring

theorem eq3 (t : ℚ) : x0 t ^ 2 + cc t - dl t * (x0 t + t) = x0 t + 1 := by
  have h := (D_pos t).ne'
  unfold x0 cc dl at *; field_simp; unfold D; ring

theorem isPeriodicPt_three (t : ℚ) :
    Function.IsPeriodicPt (henon (dl t) (cc t)) 3 (x0 t, x0 t + 1) := by
  show (henon (dl t) (cc t))^[3] (x0 t, x0 t + 1) = (x0 t, x0 t + 1)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, henon, id]
  rw [eq1, eq2, eq3]

theorem not_fixed (t : ℚ) : ¬ Function.IsFixedPt (henon (dl t) (cc t)) (x0 t, x0 t + 1) := by
  intro h
  have := congrArg Prod.fst h
  simp [henon] at this

/-- For every rational `t`, `(x₀, x₀ + 1)` has exact period 3. -/
theorem minimalPeriod_eq_three (t : ℚ) :
    Function.minimalPeriod (henon (dl t) (cc t)) (x0 t, x0 t + 1) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact Function.minimalPeriod_eq_prime (isPeriodicPt_three t) (not_fixed t)

/-! ## Infinitely many `δ` -/

/-- `n ↦ δ(n + 1) = 2 − 1/(n² + n + 1)`. -/
def g (n : ℕ) : ℚ := dl ((n : ℚ) + 1)

theorem g_injective : Function.Injective g := by
  intro a b hab
  have ha := (D_pos ((a : ℚ) + 1)).ne'
  have hb := (D_pos ((b : ℚ) + 1)).ne'
  have h1 : D ((a : ℚ) + 1) = D ((b : ℚ) + 1) := by
    unfold g dl at hab
    have : 1 / D ((a : ℚ) + 1) = 1 / D ((b : ℚ) + 1) := by linarith
    rwa [one_div, one_div, inv_inj] at this
  have h2 : ((a ^ 2 + a : ℕ) : ℚ) = ((b ^ 2 + b : ℕ) : ℚ) := by
    unfold D at h1; push_cast; linarith
  have h3 : a ^ 2 + a = b ^ 2 + b := by exact_mod_cast h2
  rcases lt_trichotomy a b with h | h | h
  · have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    omega
  · exact h
  · have : b ^ 2 < a ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    omega

/-- Infinitely many `δ ∈ ℚ` admit some `c ∈ ℚ` and a rational point of exact period 3. -/
theorem infinitely_many_delta :
    {δ : ℚ | ∃ c : ℚ, ∃ P : ℚ × ℚ, Function.minimalPeriod (henon δ c) P = 3}.Infinite := by
  refine Set.infinite_of_injective_forall_mem g_injective (fun n => ?_)
  exact ⟨cc ((n : ℚ) + 1), _, minimalPeriod_eq_three _⟩

/-- **Answer to the conjecture of arXiv:2312.03907 (ARXM-30030): it is false as stated.** -/
theorem conjecture_false : ¬ Conjecture := by
  rintro ⟨S, hS, h⟩
  obtain ⟨δ, ⟨c, P, hP⟩, hδ⟩ := (infinitely_many_delta.sdiff hS).nonempty
  have hper : P ∈ Function.periodicPts (henon δ c) :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have := h δ hδ c P hper
  rw [hP] at this
  omega

/-- A concrete instance: `δ = 5/3`, `c = −26/9`, cycle `(−5/3, −2/3) ↦ (−2/3, 1/3) ↦ (1/3, −5/3)`. -/
theorem example_t2 :
    henon (5 / 3) (-26 / 9) (-5 / 3, -2 / 3) = (-2 / 3, 1 / 3) ∧
    henon (5 / 3) (-26 / 9) (-2 / 3, 1 / 3) = (1 / 3, -5 / 3) ∧
    henon (5 / 3) (-26 / 9) (1 / 3, -5 / 3) = (-5 / 3, -2 / 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [henon, Prod.mk.injEq] <;> norm_num

end HenonConjecture
