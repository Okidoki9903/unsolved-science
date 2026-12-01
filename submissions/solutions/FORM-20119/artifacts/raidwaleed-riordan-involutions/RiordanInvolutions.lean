import Mathlib

/-!
# Involutions in the Riordan group (FORM-20119)

Formalization of results of
G.-S. Cheon and H. Kim, *Simple proofs of open problems about the structure of involutions in the
Riordan group*, Linear Algebra Appl. 428 (2008) 930–940, doi:10.1016/j.laa.2007.08.027.

Conventions (those of the paper, p. 930–931). A Riordan matrix `D = (g(x), f(x))` is given by two
power series with `g(0) ≠ 0`, `f(0) ≠ 0`; its `k`-th column is `g(x) (x f(x))^k`. The group law is
equation (1) of the paper:
`(g(x), f(x)) * (h(x), ℓ(x)) = (g(x) h(x f(x)), f(x) ℓ(x f(x)))`, with identity `I = (1, 1)`.
A *Riordan involution* is an element of order 2. `M = (1, -1)`.

Reading choices. Coefficients lie in an arbitrary field `K` of characteristic zero (for instance
`ℝ` or `ℂ`); "analytic function" is read as formal power series; an antisymmetric function
`Φ(x, z)` is a two-variable formal power series with `Φ(z, x) = -Φ(x, z)`; `Φ(x, x f(x))` is the
substitution `x ↦ x`, `z ↦ x f(x)`; `exp[A]` is the series `exp` with `A` substituted (`A(0) = 0`).
-/

open PowerSeries

namespace FORM20119

variable {K : Type*} [Field K] [CharZero K]

/-! ## Definitions -/

/-- The pair `(g, f)` is a Riordan matrix: `g(0) ≠ 0` and `f(0) ≠ 0`. -/
def IsRiordan (D : K⟦X⟧ × K⟦X⟧) : Prop :=
  constantCoeff D.1 ≠ 0 ∧ constantCoeff D.2 ≠ 0

/-- The product (1) of the Riordan group:
`(g, f) * (h, ℓ) = (g(x) h(x f(x)), f(x) ℓ(x f(x)))`. -/
noncomputable def rmul (D E : K⟦X⟧ × K⟦X⟧) : K⟦X⟧ × K⟦X⟧ :=
  (D.1 * E.1.subst (X * D.2), D.2 * E.2.subst (X * D.2))

/-- The identity `I = (1, 1)`. -/
noncomputable def rI : K⟦X⟧ × K⟦X⟧ := (1, 1)

/-- `M = (1, -1)`, the diagonal matrix `diag(1, -1, 1, -1, ...)`. -/
noncomputable def rM : K⟦X⟧ × K⟦X⟧ := (1, -1)

/-- A Riordan involution: an element `D` of order 2, i.e. `D * D = I` and `D ≠ I`. -/
def IsRiordanInvolution (D : K⟦X⟧ × K⟦X⟧) : Prop :=
  IsRiordan D ∧ rmul D D = rI ∧ D ≠ rI

/-- `exp[A]`: the exponential series with `A` substituted (used for `A(0) = 0`). -/
noncomputable def expS (A : K⟦X⟧) : K⟦X⟧ :=
  (exp K).subst A

/-- `Φ(x, z)` is antisymmetric: `Φ(z, x) = -Φ(x, z)`. -/
def IsAntisymm (Φ : MvPowerSeries (Fin 2) K) : Prop :=
  MvPowerSeries.subst
    (![MvPowerSeries.X 1, MvPowerSeries.X 0] : Fin 2 → MvPowerSeries (Fin 2) K) Φ = -Φ

/-- `Φ(x, ω(x))`: substitute `x ↦ x` and `z ↦ ω(x)` in `Φ(x, z)`. -/
noncomputable def evalAt (Φ : MvPowerSeries (Fin 2) K) (ω : K⟦X⟧) : K⟦X⟧ :=
  MvPowerSeries.subst (![(X : K⟦X⟧), ω] : Fin 2 → MvPowerSeries Unit K) Φ

/-! ## Substitution and the exponential -/

omit [CharZero K] in
lemma hs {a : K⟦X⟧} (ha : constantCoeff a = 0) : HasSubst a :=
  HasSubst.of_constantCoeff_zero' ha

omit [CharZero K] in
lemma cc_subst {a : K⟦X⟧} (ha : constantCoeff a = 0) (h : K⟦X⟧) :
    constantCoeff (h.subst a) = constantCoeff h := by
  rw [← coeff_zero_eq_constantCoeff_apply (h.subst a), coeff_subst' (hs ha), finsum_eq_single _ 0]
  · rw [pow_zero, coeff_one, if_pos rfl, smul_eq_mul, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow hd, smul_zero]

omit [CharZero K] in
lemma subst_one {a : K⟦X⟧} (ha : constantCoeff a = 0) : (1 : K⟦X⟧).subst a = 1 := by
  rw [← coe_substAlgHom (hs ha), map_one]

/-- Uniqueness for the linear differential equation `y' = a y`. -/
lemma ode_unique {a y z : K⟦X⟧} (hy : PowerSeries.derivative (R := K) y = a * y)
    (hz : PowerSeries.derivative (R := K) z = a * z)
    (h0 : constantCoeff y = constantCoeff z) : y = z := by
  have key : ∀ n : ℕ, ∀ m ≤ n, coeff m y = coeff m z := by
    intro n
    induction n with
    | zero =>
      intro m hm
      rw [Nat.le_zero.mp hm, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        h0]
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact ih m (by omega)
      · obtain rfl : m = n + 1 := by omega
        have e1 := congrArg (coeff n) hy
        have e2 := congrArg (coeff n) hz
        rw [coeff_derivative, coeff_mul] at e1 e2
        have h : coeff (n + 1) y * ((n : K) + 1) = coeff (n + 1) z * ((n : K) + 1) := by
          rw [e1, e2]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p.1 + p.2 = n := by simpa using hp
          rw [ih p.2 (by omega)]
        exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) h
  ext n
  exact key n n le_rfl

lemma cc_expS {A : K⟦X⟧} (hA : constantCoeff A = 0) : constantCoeff (expS A) = 1 := by
  rw [expS, cc_subst hA, constantCoeff_exp]

lemma deriv_expS {A : K⟦X⟧} (hA : constantCoeff A = 0) :
    PowerSeries.derivative (R := K) (expS A) = expS A * PowerSeries.derivative (R := K) A := by
  rw [expS, derivative_subst (hs hA), derivative_exp]

lemma expS_add {A B : K⟦X⟧} (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) :
    expS (A + B) = expS A * expS B := by
  have hAB : constantCoeff (A + B) = 0 := by rw [map_add, hA, hB, add_zero]
  apply ode_unique (a := PowerSeries.derivative (R := K) (A + B))
  · rw [deriv_expS hAB, mul_comm]
  · rw [Derivation.leibniz, deriv_expS hA, deriv_expS hB, map_add, smul_eq_mul, smul_eq_mul]
    ring
  · rw [cc_expS hAB, map_mul, cc_expS hA, cc_expS hB, mul_one]

lemma expS_zero : expS (0 : K⟦X⟧) = 1 := by
  have h0 : constantCoeff (0 : K⟦X⟧) = 0 := map_zero _
  apply ode_unique (a := 0)
  · rw [deriv_expS h0, map_zero, mul_zero, zero_mul]
  · rw [derivative_one, zero_mul]
  · rw [cc_expS h0, map_one]

lemma expS_subst {A ω : K⟦X⟧} (hA : constantCoeff A = 0) (hω : constantCoeff ω = 0) :
    (expS A).subst ω = expS (A.subst ω) := by
  rw [expS, expS, subst_comp_subst_apply (hs hA) (hs hω)]

lemma expS_ne_zero {A : K⟦X⟧} (hA : constantCoeff A = 0) : expS A ≠ 0 := by
  intro h0
  have h1 := cc_expS hA
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

lemma expS_injective {A B : K⟦X⟧} (hA : constantCoeff A = 0) (hB : constantCoeff B = 0)
    (h : expS A = expS B) : A = B := by
  have h1 := deriv_expS hA
  rw [h, deriv_expS hB] at h1
  have hd : PowerSeries.derivative (R := K) A = PowerSeries.derivative (R := K) B := (mul_left_cancel₀ (expS_ne_zero hB) h1).symm
  have h2 : A - B = 0 := by
    apply ode_unique (a := 0)
    · rw [map_sub, hd, sub_self, zero_mul]
    · rw [map_zero, zero_mul]
    · rw [map_sub, hA, hB, sub_self, map_zero]
  exact sub_eq_zero.mp h2

/-- Every series with constant term `1` is `exp[L]` for some `L` with `L(0) = 0`. -/
lemma exists_log {u : K⟦X⟧} (hu : constantCoeff u = 1) :
    ∃ L : K⟦X⟧, constantCoeff L = 0 ∧ expS L = u := by
  set q : K⟦X⟧ := PowerSeries.derivative (R := K) u * u⁻¹ with hq
  set L : K⟦X⟧ := mk fun n => if n = 0 then 0 else coeff (n - 1) q / (n : K) with hLdef
  have hL0 : constantCoeff L = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hLdef, coeff_mk, if_pos rfl]
  have hdL : PowerSeries.derivative (R := K) L = q := by
    ext n
    rw [coeff_derivative, hLdef, coeff_mk, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel,
      Nat.cast_add_one, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]
  refine ⟨L, hL0, ?_⟩
  apply ode_unique (a := q)
  · rw [deriv_expS hL0, hdL, mul_comm]
  · rw [hq, mul_assoc, PowerSeries.inv_mul_cancel u (by rw [hu]; exact one_ne_zero), mul_one]
  · rw [cc_expS hL0, hu]

/-! ## Two-variable series -/

omit [CharZero K] in
lemma mv_cc_subst {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ K}
    (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) (Φ : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (MvPowerSeries.subst a Φ) = MvPowerSeries.constantCoeff Φ := by
  have hA : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  have hsplit : Φ = MvPowerSeries.C (MvPowerSeries.constantCoeff Φ) +
      (Φ - MvPowerSeries.C (MvPowerSeries.constantCoeff Φ)) := by ring
  have hrest : MvPowerSeries.constantCoeff
      (Φ - MvPowerSeries.C (MvPowerSeries.constantCoeff Φ)) = 0 := by
    rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  conv_lhs => rw [hsplit]
  rw [MvPowerSeries.subst_add hA, map_add, MvPowerSeries.subst_C,
    MvPowerSeries.constantCoeff_subst_eq_zero hA ha hrest, MvPowerSeries.constantCoeff_C, add_zero]

omit [CharZero K] in
lemma mv_subst_neg {σ τ : Type*} {a : σ → MvPowerSeries τ K} (ha : MvPowerSeries.HasSubst a)
    (Φ : MvPowerSeries σ K) : MvPowerSeries.subst a (-Φ) = -MvPowerSeries.subst a Φ := by
  rw [← neg_one_smul K Φ, MvPowerSeries.subst_smul ha, neg_one_smul]

omit [CharZero K] in
lemma hasSubst_swap :
    MvPowerSeries.HasSubst
      (![MvPowerSeries.X 1, MvPowerSeries.X 0] : Fin 2 → MvPowerSeries (Fin 2) K) :=
  MvPowerSeries.HasSubst.X_X

omit [CharZero K] in
lemma cc_pair {ω : K⟦X⟧} (hω : constantCoeff ω = 0) :
    ∀ s, MvPowerSeries.constantCoeff
      ((![(X : K⟦X⟧), ω] : Fin 2 → MvPowerSeries Unit K) s) = 0 := by
  intro s
  fin_cases s
  · exact constantCoeff_X
  · exact hω

omit [CharZero K] in
lemma hasSubst_pair {ω : K⟦X⟧} (hω : constantCoeff ω = 0) :
    MvPowerSeries.HasSubst (![(X : K⟦X⟧), ω] : Fin 2 → MvPowerSeries Unit K) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (cc_pair hω)

lemma cc_of_antisymm {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) :
    MvPowerSeries.constantCoeff Φ = 0 := by
  have h := congrArg MvPowerSeries.constantCoeff hΦ
  have hsw : ∀ s, MvPowerSeries.constantCoeff
      ((![MvPowerSeries.X 1, MvPowerSeries.X 0] : Fin 2 → MvPowerSeries (Fin 2) K) s) = 0 := by
    intro s
    fin_cases s
    · exact MvPowerSeries.constantCoeff_X 1
    · exact MvPowerSeries.constantCoeff_X 0
  rw [mv_cc_subst hsw, map_neg] at h
  have h2 : (2 : K) * MvPowerSeries.constantCoeff Φ = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

lemma cc_evalAt {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) {ω : K⟦X⟧}
    (hω : constantCoeff ω = 0) : constantCoeff (evalAt Φ ω) = 0 :=
  (mv_cc_subst (cc_pair hω) Φ).trans (cc_of_antisymm hΦ)

omit [CharZero K] in
/-- `Φ(x, ω(x))` evaluated at `ω(x)` is `Φ(ω(x), x) = -Φ(x, ω(x))` when `ω(ω(x)) = x`. -/
lemma evalAt_subst {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) {ω : K⟦X⟧}
    (hω : constantCoeff ω = 0) (hωω : ω.subst ω = X) :
    (evalAt Φ ω).subst ω = -evalAt Φ ω := by
  have hb : MvPowerSeries.HasSubst (fun _ : Unit => ω) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => hω)
  have hX : MvPowerSeries.subst (fun _ : Unit => ω) (X : K⟦X⟧) = ω := subst_X (hs hω)
  have hωω' : MvPowerSeries.subst (fun _ : Unit => ω) ω = (X : K⟦X⟧) := hωω
  have h1 : (evalAt Φ ω).subst ω =
      MvPowerSeries.subst (![ω, (X : K⟦X⟧)] : Fin 2 → MvPowerSeries Unit K) Φ := by
    rw [evalAt, subst_def, MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hω) hb]
    congr 1
    funext i
    fin_cases i
    · exact hX
    · exact hωω'
  have h2 : -evalAt Φ ω =
      MvPowerSeries.subst (![ω, (X : K⟦X⟧)] : Fin 2 → MvPowerSeries Unit K) Φ := by
    rw [evalAt, ← mv_subst_neg (hasSubst_pair hω), ← hΦ,
      MvPowerSeries.subst_comp_subst_apply hasSubst_swap (hasSubst_pair hω)]
    congr 1
    funext i
    fin_cases i
    · exact MvPowerSeries.subst_X (hasSubst_pair hω) 1
    · exact MvPowerSeries.subst_X (hasSubst_pair hω) 0
  rw [h1, h2]

omit [CharZero K] in
/-- A one-variable series `L` placed in variable `i` of a two-variable series. -/
lemma subst_psubst_X {τ : Type*} {b : Fin 2 → MvPowerSeries τ K} (hb : MvPowerSeries.HasSubst b)
    (i : Fin 2) (L : K⟦X⟧) :
    MvPowerSeries.subst b (L.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)) =
      L.subst (b i) := by
  have hXi : MvPowerSeries.HasSubst
      (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => MvPowerSeries.constantCoeff_X i)
  rw [subst_def, MvPowerSeries.subst_comp_subst_apply hXi hb]
  simp only [MvPowerSeries.subst_X hb]
  rfl

/-! ## Lemma 2.1 -/

omit [CharZero K] in
/-- **Lemma 2.1.** `(g, f)` squares to the identity iff `g(x) g(x f(x)) = 1` and
`f(x) f(x f(x)) = 1` (equations (3) and (4)). -/
theorem lemma_2_1 (g f : K⟦X⟧) :
    rmul (g, f) (g, f) = rI ↔ g * g.subst (X * f) = 1 ∧ f * f.subst (X * f) = 1 := by
  simp only [rmul, rI, Prod.mk.injEq]

/-! ## Theorem 2.3 (answer to Q9.1) -/

/-- **Theorem 2.3, first part**, for every `D = (g, f)` with `D * D = I`: there are a sign `ε = ±1`
and an antisymmetric `Φ(x, z)` with `g(x) = ε exp[Φ(x, x f(x))]`. -/
theorem theorem_2_3_of_sq {g f : K⟦X⟧} (h2 : rmul (g, f) (g, f) = rI) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ ∃ Φ : MvPowerSeries (Fin 2) K,
      IsAntisymm Φ ∧ g = ε • expS (evalAt Φ (X * f)) := by
  obtain ⟨hgg, -⟩ := (lemma_2_1 g f).mp h2
  set ω : K⟦X⟧ := X * f with hωdef
  have hω : constantCoeff ω = 0 := by rw [hωdef, map_mul, constantCoeff_X, zero_mul]
  set ε : K := constantCoeff g with hεdef
  have hεε : ε * ε = 1 := by
    have h := congrArg constantCoeff hgg
    rwa [map_mul, cc_subst hω, map_one] at h
  have hu : constantCoeff (ε • g) = 1 := by rw [constantCoeff_smul, smul_eq_mul, hεε]
  obtain ⟨L, hL0, hL⟩ := exists_log hu
  have hLω0 : constantCoeff (L.subst ω) = 0 := by rw [cc_subst hω, hL0]
  have hsum : L + L.subst ω = 0 := by
    apply expS_injective (by rw [map_add, hL0, hLω0, add_zero]) (map_zero _)
    rw [expS_add hL0 hLω0, ← expS_subst hL0 hω, hL, expS_zero, subst_smul (hs hω),
      smul_mul_assoc, mul_smul_comm, smul_smul, hεε, one_smul, hgg]
  have hLω : L.subst ω = -L := by linear_combination hsum
  set Φ : MvPowerSeries (Fin 2) K :=
    (1 / 2 : K) • (L.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) -
      L.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) with hΦdef
  have hΦ : IsAntisymm Φ := by
    unfold IsAntisymm
    rw [hΦdef, MvPowerSeries.subst_smul hasSubst_swap, MvPowerSeries.subst_sub hasSubst_swap,
      subst_psubst_X hasSubst_swap, subst_psubst_X hasSubst_swap]
    show (1 / 2 : K) • (L.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) -
        L.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K)) = _
    rw [← smul_neg, neg_sub]
  have hev : evalAt Φ ω = L := by
    unfold evalAt
    rw [hΦdef, MvPowerSeries.subst_smul (hasSubst_pair hω),
      MvPowerSeries.subst_sub (hasSubst_pair hω), subst_psubst_X (hasSubst_pair hω),
      subst_psubst_X (hasSubst_pair hω)]
    show (1 / 2 : K) • (L.subst (X : K⟦X⟧) - L.subst ω) = L
    rw [X_subst, hLω, sub_neg_eq_add, ← two_smul K L, smul_smul, one_div,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨ε, mul_self_eq_one_iff.mp hεε, Φ, hΦ, ?_⟩
  rw [hev, hL, smul_smul, hεε, one_smul]

/-- **Theorem 2.3 (Q9.1), first part.** If `D = (g(x), f(x))` is a Riordan involution, then
`g(x) = ± exp[Φ(x, x f(x))]` for some antisymmetric `Φ(x, z)`. -/
theorem theorem_2_3 {g f : K⟦X⟧} (hD : IsRiordanInvolution (g, f)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ ∃ Φ : MvPowerSeries (Fin 2) K,
      IsAntisymm Φ ∧ g = ε • expS (evalAt Φ (X * f)) :=
  theorem_2_3_of_sq hD.2.1

/-- **Theorem 2.3 (Q9.1), converse.** If `f(x) f(x f(x)) = 1`, `Φ(x, z)` is antisymmetric and
`g(x) = ± exp[Φ(x, x f(x))]`, then `D = (g(x), f(x))` is a Riordan matrix with `D * D = I`. -/
theorem theorem_2_3_converse {f : K⟦X⟧} (hff : f * f.subst (X * f) = 1)
    {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) {ε : K} (hε : ε = 1 ∨ ε = -1) :
    IsRiordan (ε • expS (evalAt Φ (X * f)), f) ∧
      rmul (ε • expS (evalAt Φ (X * f)), f) (ε • expS (evalAt Φ (X * f)), f) = rI := by
  set ω : K⟦X⟧ := X * f with hωdef
  have hω : constantCoeff ω = 0 := by rw [hωdef, map_mul, constantCoeff_X, zero_mul]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hωω : ω.subst ω = X := by
    calc ω.subst ω = (X * f).subst ω := rfl
      _ = (X : K⟦X⟧).subst ω * f.subst ω := subst_mul (hs hω) _ _
      _ = ω * f.subst ω := by rw [subst_X (hs hω)]
      _ = X * (f * f.subst ω) := by rw [hωdef, mul_assoc]
      _ = X := by rw [hff, mul_one]
  set P : K⟦X⟧ := evalAt Φ ω with hPdef
  have hP0 : constantCoeff P = 0 := cc_evalAt hΦ hω
  have hPω : P.subst ω = -P := evalAt_subst hΦ hω hωω
  have hnP0 : constantCoeff (-P) = 0 := by rw [map_neg, hP0, neg_zero]
  have hfcc : constantCoeff f ≠ 0 := by
    intro h0
    have h := congrArg constantCoeff hff
    rw [map_mul, h0, zero_mul, map_one] at h
    exact zero_ne_one h
  refine ⟨⟨?_, hfcc⟩, (lemma_2_1 _ _).mpr ⟨?_, hff⟩⟩
  · rw [constantCoeff_smul, cc_expS hP0, smul_eq_mul, mul_one]
    rcases hε with rfl | rfl <;> norm_num
  · rw [subst_smul (hs hω), expS_subst hP0 hω, hPω, smul_mul_assoc, mul_smul_comm, smul_smul, hεε,
      one_smul, ← expS_add hP0 hnP0, add_neg_cancel, expS_zero]

/-- **Theorem 2.3, converse, order exactly 2.** Under the hypotheses of `theorem_2_3_converse`, if
moreover `D ≠ I`, then `D` is a Riordan involution. -/
theorem theorem_2_3_converse_involution {f : K⟦X⟧} (hff : f * f.subst (X * f) = 1)
    {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) {ε : K} (hε : ε = 1 ∨ ε = -1)
    (hne : (ε • expS (evalAt Φ (X * f)), f) ≠ rI) :
    IsRiordanInvolution (ε • expS (evalAt Φ (X * f)), f) :=
  ⟨(theorem_2_3_converse hff hΦ hε).1, (theorem_2_3_converse hff hΦ hε).2, hne⟩

/-! ## Remarks on Theorem 2.5 (Q8)

The paper's Theorem 2.5 states that every Riordan involution `D = (g, f)` equals `B M B⁻¹` with
`B = (exp[Φ(x, x f(x))/2], Φ(x, x f(x))/x)`. In the Riordan group, `D = B M B⁻¹` is equivalent to
`D * B = B * M` for a Riordan matrix `B`. We record:
* `paper_identity_13`: the paper's computation (13), `D * B = B * M`, is correct for its pair `B`
  (when `g = exp[Φ(x, x f(x))]`, the sign normalised as in (8)–(9));
* `M_involution`, `formula_7_not_riordan_for_M`: for `D = M` the pair `B` of (7) is never a Riordan
  matrix (its second entry is `0`), whatever admissible `Φ` is used;
* `negI_involution`, `negI_not_conj_M`: `-I = (-1, 1)` has order 2 but `-I * B ≠ B * M` for every
  Riordan matrix `B`, so the statement needs a normalisation;
* `theorem_2_5_repaired`, `q8_normalized`: with `B = (exp[Φ(x, x f(x))/2], (1 - f(x))/2)` the
  conclusion holds for every `D` with `D * D = I`, `g(0) = 1` and `f(0) = -1`.
-/

omit [CharZero K] in
lemma cc_Xmul (f : K⟦X⟧) : constantCoeff (X * f) = 0 := by
  rw [map_mul, constantCoeff_X, zero_mul]

omit [CharZero K] in
lemma subst_neg_one {a : K⟦X⟧} (ha : constantCoeff a = 0) : (-1 : K⟦X⟧).subst a = -1 := by
  rw [← coe_substAlgHom (hs ha), map_neg, map_one]

omit [CharZero K] in
lemma omega_invol {f : K⟦X⟧} (hff : f * f.subst (X * f) = 1) : (X * f).subst (X * f) = X := by
  rw [subst_mul (hs (cc_Xmul f)), subst_X (hs (cc_Xmul f)), mul_assoc, hff, mul_one]

lemma first_comp {ω P : K⟦X⟧} (hω : constantCoeff ω = 0) (hP0 : constantCoeff P = 0)
    (hPω : P.subst ω = -P) :
    expS P * (expS ((1 / 2 : K) • P)).subst ω = expS ((1 / 2 : K) • P) := by
  have hQ0 : constantCoeff ((1 / 2 : K) • P) = 0 := by rw [constantCoeff_smul, hP0, smul_zero]
  have hnQ0 : constantCoeff (-((1 / 2 : K) • P)) = 0 := by rw [map_neg, hQ0, neg_zero]
  rw [expS_subst hQ0 hω, subst_smul (hs hω), hPω, smul_neg, ← expS_add hP0 hnQ0]
  congr 1
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add, ← add_smul]
  norm_num

/-- The paper's identity (13): with `g = exp[Φ(x, x f(x))]`, `h = exp[Φ(x, x f(x))/2]` and
`x ℓ(x) = Φ(x, x f(x))`, one has `(g, f) * (h, ℓ) = (h, ℓ) * M`. -/
theorem paper_identity_13 {f : K⟦X⟧} (hff : f * f.subst (X * f) = 1)
    {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) {ℓ : K⟦X⟧}
    (hℓ : X * ℓ = evalAt Φ (X * f)) :
    rmul (expS (evalAt Φ (X * f)), f) (expS ((1 / 2 : K) • evalAt Φ (X * f)), ℓ) =
      rmul (expS ((1 / 2 : K) • evalAt Φ (X * f)), ℓ) rM := by
  have hω : constantCoeff (X * f) = 0 := cc_Xmul f
  have hP0 : constantCoeff (evalAt Φ (X * f)) = 0 := cc_evalAt hΦ hω
  have hPω := evalAt_subst hΦ hω (omega_invol hff)
  have hXℓ : constantCoeff (X * ℓ) = 0 := cc_Xmul ℓ
  have hsecond : f * ℓ.subst (X * f) = -ℓ := by
    have h := congrArg (fun A : K⟦X⟧ => A.subst (X * f)) hℓ
    rw [subst_mul (hs hω), subst_X (hs hω), hPω, ← hℓ, mul_assoc, ← mul_neg] at h
    exact mul_left_cancel₀ X_ne_zero h
  show (expS (evalAt Φ (X * f)) * (expS ((1 / 2 : K) • evalAt Φ (X * f))).subst (X * f),
      f * ℓ.subst (X * f)) =
    (expS ((1 / 2 : K) • evalAt Φ (X * f)) * (1 : K⟦X⟧).subst (X * ℓ),
      ℓ * (-1 : K⟦X⟧).subst (X * ℓ))
  rw [subst_one hXℓ, subst_neg_one hXℓ, mul_one, mul_neg_one, first_comp hω hP0 hPω, hsecond]

/-- `M = (1, -1)` is a Riordan involution. -/
theorem M_involution : IsRiordanInvolution (rM : K⟦X⟧ × K⟦X⟧) := by
  have h : constantCoeff (X * (-1 : K⟦X⟧)) = 0 := cc_Xmul _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show constantCoeff (1 : K⟦X⟧) ≠ 0
    rw [map_one]
    exact one_ne_zero
  · show constantCoeff (-1 : K⟦X⟧) ≠ 0
    rw [map_neg, map_one]
    exact neg_ne_zero.mpr one_ne_zero
  · show ((1 : K⟦X⟧) * (1 : K⟦X⟧).subst (X * -1), (-1 : K⟦X⟧) * (-1 : K⟦X⟧).subst (X * -1)) =
      ((1 : K⟦X⟧), (1 : K⟦X⟧))
    rw [subst_one h, subst_neg_one h, mul_one, neg_one_mul, neg_neg]
  · intro hM
    have h2 := congrArg (fun D : K⟦X⟧ × K⟦X⟧ => constantCoeff D.2) hM
    simp only [rM, rI, map_neg, map_one] at h2
    have h3 : (2 : K) = 0 := by linear_combination -h2
    exact two_ne_zero h3

/-- For `D = M = (1, -1)`, every antisymmetric `Φ` and sign `ε` with `1 = ε exp[Φ(x, -x)]` (that is,
`Φ` as in (6)) make the second entry `ℓ = Φ(x, -x)/x` of the matrix `B` of (7) vanish, so `B` is not a
Riordan matrix. -/
theorem formula_7_not_riordan_for_M {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) {ε : K}
    (h6 : (1 : K⟦X⟧) = ε • expS (evalAt Φ (X * -1))) {ℓ : K⟦X⟧}
    (hℓ : X * ℓ = evalAt Φ (X * -1)) :
    ¬ IsRiordan (expS ((1 / 2 : K) • evalAt Φ (X * -1)), ℓ) := by
  have hP0 : constantCoeff (evalAt Φ (X * -1)) = 0 := cc_evalAt hΦ (cc_Xmul _)
  have hε : ε = 1 := by
    have h := congrArg constantCoeff h6
    rw [map_one, constantCoeff_smul, cc_expS hP0, smul_eq_mul, mul_one] at h
    exact h.symm
  have h7 : expS (evalAt Φ (X * -1)) = expS 0 := by
    rw [expS_zero]
    rw [hε, one_smul] at h6
    exact h6.symm
  have hP : evalAt Φ (X * -1) = 0 := expS_injective hP0 (map_zero _) h7
  rw [hP] at hℓ
  have hℓ0 : ℓ = 0 := by
    rcases mul_eq_zero.mp hℓ with h | h
    · exact absurd h X_ne_zero
    · exact h
  intro hR
  apply hR.2
  show constantCoeff ℓ = 0
  rw [hℓ0, map_zero]

/-- `-I = (-1, 1)` is a Riordan involution. -/
theorem negI_involution : IsRiordanInvolution (((-1 : K⟦X⟧), (1 : K⟦X⟧)) : K⟦X⟧ × K⟦X⟧) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show constantCoeff (-1 : K⟦X⟧) ≠ 0
    rw [map_neg, map_one]
    exact neg_ne_zero.mpr one_ne_zero
  · show constantCoeff (1 : K⟦X⟧) ≠ 0
    rw [map_one]
    exact one_ne_zero
  · show ((-1 : K⟦X⟧) * (-1 : K⟦X⟧).subst (X * 1), (1 : K⟦X⟧) * (1 : K⟦X⟧).subst (X * 1)) =
      ((1 : K⟦X⟧), (1 : K⟦X⟧))
    rw [mul_one, X_subst, X_subst, neg_one_mul, neg_neg, one_mul]
  · intro hI
    have h2 := congrArg (fun D : K⟦X⟧ × K⟦X⟧ => constantCoeff D.1) hI
    simp only [rI, map_neg, map_one] at h2
    have h3 : (2 : K) = 0 := by linear_combination -h2
    exact two_ne_zero h3

/-- `-I` is not of the form `B M B⁻¹`: there is no Riordan matrix `B` with `(-I) * B = B * M`. -/
theorem negI_not_conj_M (B : K⟦X⟧ × K⟦X⟧) (hB : IsRiordan B) :
    rmul (((-1 : K⟦X⟧), (1 : K⟦X⟧)) : K⟦X⟧ × K⟦X⟧) B ≠ rmul B rM := by
  intro h
  have h1 := congrArg (fun D : K⟦X⟧ × K⟦X⟧ => constantCoeff D.1) h
  have hXB : constantCoeff (X * B.2) = 0 := cc_Xmul _
  simp only [rmul, rM] at h1
  rw [subst_one hXB, mul_one, mul_one, X_subst, neg_one_mul, map_neg] at h1
  have h2 : (2 : K) * constantCoeff B.1 = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · exact hB.1 h3

/-- **Theorem 2.5, repaired.** If `f(x) f(x f(x)) = 1`, `f(0) = -1`, `Φ` is antisymmetric and
`g = exp[Φ(x, x f(x))]`, then `B = (exp[Φ(x, x f(x))/2], (1 - f(x))/2)` is a Riordan matrix and
`(g, f) * B = B * M`, i.e. `(g, f) = B M B⁻¹`. -/
theorem theorem_2_5_repaired {f : K⟦X⟧} (hff : f * f.subst (X * f) = 1)
    (hf0 : constantCoeff f = -1) {Φ : MvPowerSeries (Fin 2) K} (hΦ : IsAntisymm Φ) :
    IsRiordan (expS ((1 / 2 : K) • evalAt Φ (X * f)), (1 / 2 : K) • (1 - f)) ∧
      rmul (expS (evalAt Φ (X * f)), f)
          (expS ((1 / 2 : K) • evalAt Φ (X * f)), (1 / 2 : K) • (1 - f)) =
        rmul (expS ((1 / 2 : K) • evalAt Φ (X * f)), (1 / 2 : K) • (1 - f)) rM := by
  have hω : constantCoeff (X * f) = 0 := cc_Xmul f
  have hP0 : constantCoeff (evalAt Φ (X * f)) = 0 := cc_evalAt hΦ hω
  have hPω := evalAt_subst hΦ hω (omega_invol hff)
  have hQ0 : constantCoeff ((1 / 2 : K) • evalAt Φ (X * f)) = 0 := by
    rw [constantCoeff_smul, hP0, smul_zero]
  have hℓ0 : constantCoeff ((1 / 2 : K) • (1 - f)) = 1 := by
    rw [constantCoeff_smul, map_sub, map_one, hf0, smul_eq_mul]
    norm_num
  have hXℓ : constantCoeff (X * ((1 / 2 : K) • (1 - f))) = 0 := cc_Xmul _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [cc_expS hQ0]
    exact one_ne_zero
  · rw [hℓ0]
    exact one_ne_zero
  · show (expS (evalAt Φ (X * f)) * (expS ((1 / 2 : K) • evalAt Φ (X * f))).subst (X * f),
        f * ((1 / 2 : K) • (1 - f)).subst (X * f)) =
      (expS ((1 / 2 : K) • evalAt Φ (X * f)) * (1 : K⟦X⟧).subst (X * ((1 / 2 : K) • (1 - f))),
        (1 / 2 : K) • (1 - f) * (-1 : K⟦X⟧).subst (X * ((1 / 2 : K) • (1 - f))))
    rw [subst_one hXℓ, subst_neg_one hXℓ, mul_one, mul_neg_one, first_comp hω hP0 hPω,
      subst_smul (hs hω), subst_sub (hs hω), subst_one hω, mul_smul_comm, mul_sub, mul_one, hff,
      ← smul_neg, neg_sub]

/-- **Q8 with the normalisation `g(0) = 1`, `f(0) = -1`** (that is, `D` has the main diagonal of
`M`): if `D = (g, f)` satisfies `D * D = I`, there is a Riordan matrix `B` with `D * B = B * M`. -/
theorem q8_normalized {g f : K⟦X⟧} (h2 : rmul (g, f) (g, f) = rI) (hg0 : constantCoeff g = 1)
    (hf0 : constantCoeff f = -1) :
    ∃ B : K⟦X⟧ × K⟦X⟧, IsRiordan B ∧ rmul (g, f) B = rmul B rM := by
  obtain ⟨-, hff⟩ := (lemma_2_1 g f).mp h2
  obtain ⟨ε, -, Φ, hΦ, hg⟩ := theorem_2_3_of_sq h2
  have hP0 : constantCoeff (evalAt Φ (X * f)) = 0 := cc_evalAt hΦ (cc_Xmul f)
  have hε : ε = 1 := by
    have h := congrArg constantCoeff hg
    rw [constantCoeff_smul, cc_expS hP0, smul_eq_mul, mul_one, hg0] at h
    exact h.symm
  rw [hε, one_smul] at hg
  rw [hg]
  exact ⟨_, theorem_2_5_repaired hff hf0 hΦ⟩

end FORM20119
