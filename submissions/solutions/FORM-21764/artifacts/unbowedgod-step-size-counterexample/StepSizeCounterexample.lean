import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-
FORM-21764. S. Chang, L. Wang, Y. K. Tang, G. Wang, "Moudafi's open question and simultaneous
iterative algorithm for general split equality variational inclusion problems and general split
equality optimization problems", Fixed Point Theory Appl. 2014:215.
Theorem 3.3 and Corollary 4.2 allow step sizes tending to 0: condition (iv) is only
{lam_n} in (0, 2/L). This file shows that both statements are false as printed.
See SOLUTION.md for scope and prior art.
-/

open Filter Topology
open scoped InnerProductSpace

namespace SplitEquality

/-! ### The notions of the paper -/

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued monotone mapping. -/
def IsMonotoneOp (U : H → Set H) : Prop :=
  ∀ x y, ∀ u ∈ U x, ∀ v ∈ U y, 0 ≤ ⟪u - v, x - y⟫_ℝ

/-- A set-valued maximal monotone mapping: monotone, with no proper monotone extension. -/
def IsMaxMonotone (U : H → Set H) : Prop :=
  IsMonotoneOp U ∧ ∀ V : H → Set H, IsMonotoneOp V → (∀ x, U x ⊆ V x) → V = U

/-- `J` is the resolvent `(I + μ U)⁻¹`. -/
def IsResolvent (U : H → Set H) (μ : ℝ) (J : H → H) : Prop :=
  ∀ x, ∃ u ∈ U (J x), x = J x + μ • u

/-- `P` is the metric projection onto `C`. -/
def IsMetricProj (C : Set H) (P : H → H) : Prop :=
  ∀ x, P x ∈ C ∧ ∀ c ∈ C, ‖x - P x‖ ≤ ‖x - c‖

/-- `f` is `k`-contractive. -/
def IsContr (k : ℝ) (f : H → H) : Prop := ∀ x y, ‖f x - f y‖ ≤ k * ‖x - y‖

end Defs

section Claims

variable (H₁ H₂ H₃ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]

/-- `G = [A, -B] : H₁ × H₂ → H₃`, on the Hilbert space product. -/
noncomputable def G {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃]
    [InnerProductSpace ℝ H₃] (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) :
    WithLp 2 (H₁ × H₂) →L[ℝ] H₃ :=
  A.comp (WithLp.fstL 2 ℝ H₁ H₂) - B.comp (WithLp.sndL 2 ℝ H₁ H₂)

/-- What Theorem 3.3 asserts, with its conclusion weakened to "`(x_n, y_n)` converges strongly to
some solution of (GSEVIP)". -/
def Theorem33 : Prop :=
  ∀ (U : ℕ → H₁ → Set H₁) (K : ℕ → H₂ → Set H₂), (∀ i, IsMaxMonotone (U i)) →
    (∀ i, IsMaxMonotone (K i)) →
  ∀ (μ : ℕ → ℝ) (JU : ℕ → H₁ → H₁) (JK : ℕ → H₂ → H₂), (∀ i, 0 < μ i) →
    (∀ i, IsResolvent (U i) (μ i) (JU i)) → (∀ i, IsResolvent (K i) (μ i) (JK i)) →
  ∀ (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (k : ℝ) (f₁ : H₁ → H₁) (f₂ : H₂ → H₂),
    0 < k → k < 1 → IsContr k f₁ → IsContr k f₂ →
  ∀ (α β : ℕ → ℝ) (γ lam : ℕ → ℕ → ℝ), (∀ n, 0 ≤ α n) → (∀ n, 0 ≤ β n) → (∀ n i, 0 ≤ γ n i) →
  ∀ (x : ℕ → H₁) (y : ℕ → H₂),
    (∀ n, x (n + 1) = α n • x n + β n • f₁ (x n) +
      ∑' i, γ n i • JU i (x n - lam n i • A.adjoint (A (x n) - B (y n)))) →
    (∀ n, y (n + 1) = α n • y n + β n • f₂ (y n) +
      ∑' i, γ n i • JK i (y n + lam n i • B.adjoint (A (x n) - B (y n)))) →
    -- the solution set is nonempty
    (∃ p q, (∀ i, 0 ∈ U i p ∧ 0 ∈ K i q) ∧ A p = B q) →
    -- (i)
    (∀ n, HasSum (γ n) (1 - α n - β n)) →
    -- (ii)
    Tendsto β atTop (𝓝 0) → ¬ Summable β →
    -- (iii)
    (∀ i, ∃ c > 0, ∀ᶠ n in atTop, c ≤ α n * γ n i) →
    -- (iv)
    (∀ n i, 0 < lam n i ∧ lam n i < 2 / ‖G A B‖ ^ 2) →
    ∃ p q, (∀ i, 0 ∈ U i p ∧ 0 ∈ K i q) ∧ A p = B q ∧
      Tendsto x atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 q)

/-- What Corollary 4.2 asserts, with its conclusion weakened to "`(x_n, y_n)` converges strongly to
some solution of the split equality feasibility problem (1.3)". -/
def Corollary42 : Prop :=
  ∀ (C : Set H₁) (Q : Set H₂), C.Nonempty → IsClosed C → Convex ℝ C →
    Q.Nonempty → IsClosed Q → Convex ℝ Q →
  ∀ (PC : H₁ → H₁) (PQ : H₂ → H₂), IsMetricProj C PC → IsMetricProj Q PQ →
  ∀ (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (k : ℝ) (f₁ : H₁ → H₁) (f₂ : H₂ → H₂),
    0 < k → k < 1 → IsContr k f₁ → IsContr k f₂ →
  ∀ (α β γ lam : ℕ → ℝ), (∀ n, 0 ≤ α n) → (∀ n, 0 ≤ β n) → (∀ n, 0 ≤ γ n) →
  ∀ (x : ℕ → H₁) (y : ℕ → H₂),
    (∀ n, x (n + 1) = α n • x n + β n • f₁ (x n) +
      γ n • PC (x n - lam n • A.adjoint (A (x n) - B (y n)))) →
    (∀ n, y (n + 1) = α n • y n + β n • f₂ (y n) +
      γ n • PQ (y n + lam n • B.adjoint (A (x n) - B (y n)))) →
    -- the solution set is nonempty
    (∃ p ∈ C, ∃ q ∈ Q, A p = B q) →
    -- (i)
    (∀ n, α n + β n + γ n = 1) →
    -- (ii)
    Tendsto β atTop (𝓝 0) → ¬ Summable β →
    -- (iii)
    (∃ c > 0, ∀ᶠ n in atTop, c ≤ α n * γ n) →
    -- (iv)
    (∀ n, 0 < lam n ∧ lam n < 2 / ‖G A B‖ ^ 2) →
    ∃ p ∈ C, ∃ q ∈ Q, A p = B q ∧ Tendsto x atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 q)

end Claims

/-! ### The counterexample: `A = B = I`, `C = Q = H`, `f₁ = u` constant, `f₂ = 0` -/

section Counter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The gap `d_n = x_n - y_n` cannot tend to `0` when `λ_n ≤ M β_n`. -/
theorem gap_not_tendsto {u : H} (hu : u ≠ 0) {β γ lam : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hβ0 : ∀ n, 0 ≤ β n) (hβ : ¬ Summable β) (hγ : ∀ n, 0 ≤ γ n ∧ γ n ≤ 1)
    (hlam : ∀ n, 0 ≤ lam n ∧ lam n ≤ M * β n) {d : ℕ → H}
    (hd : ∀ n, d (n + 1) = (1 - β n - 2 * (γ n * lam n)) • d n + β n • u) :
    ¬ Tendsto d atTop (𝓝 0) := by
  intro ht
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  have hs : Tendsto (fun n => ⟪d n, u⟫_ℝ) atTop (𝓝 0) := by
    have := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u))
    rwa [inner_zero_left] at this
  have hrec : ∀ n, ⟪d (n + 1), u⟫_ℝ =
      (1 - β n - 2 * (γ n * lam n)) * ⟪d n, u⟫_ℝ + β n * ‖u‖ ^ 2 := fun n => by
    rw [hd n, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  set s := fun n => ⟪d n, u⟫_ℝ with hsdef
  have hpos : 0 < 1 + 2 * M := by linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hs) (‖u‖ ^ 2 / (2 * (1 + 2 * M))) (by positivity)
  have hb : ∀ n ≥ N, (1 + 2 * M) * |s n| ≤ ‖u‖ ^ 2 / 2 := fun n hn => by
    have h1 := (hN n hn).le
    rw [Real.dist_eq, sub_zero] at h1
    calc (1 + 2 * M) * |s n| ≤ (1 + 2 * M) * (‖u‖ ^ 2 / (2 * (1 + 2 * M))) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ‖u‖ ^ 2 / 2 := by field_simp
  have hstep : ∀ n ≥ N, β n * (‖u‖ ^ 2 / 2) ≤ s (n + 1) - s n := fun n hn => by
    have h1 : γ n * lam n ≤ M * β n :=
      (mul_le_of_le_one_left (hlam n).1 (hγ n).2).trans (hlam n).2
    have h2 : (β n + 2 * (γ n * lam n)) * s n ≤ β n * ((1 + 2 * M) * |s n|) := by
      have h3 : 0 ≤ β n + 2 * (γ n * lam n) := by
        have := mul_nonneg (hγ n).1 (hlam n).1
        linarith [hβ0 n]
      calc (β n + 2 * (γ n * lam n)) * s n ≤ (β n + 2 * (γ n * lam n)) * |s n| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) h3
        _ ≤ (β n + 2 * (M * β n)) * |s n| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ = _ := by ring
    have h4 : β n * ((1 + 2 * M) * |s n|) ≤ β n * (‖u‖ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (hb n hn) (hβ0 n)
    have h5 : s (n + 1) = (1 - β n - 2 * (γ n * lam n)) * s n + β n * ‖u‖ ^ 2 := hrec n
    rw [h5]
    linarith
  have hsum : ∀ m, ∑ i ∈ Finset.range m, β (i + N) * (‖u‖ ^ 2 / 2) ≤ s (m + N) - s N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := hstep (m + N) (Nat.le_add_left _ _)
      rw [show m + 1 + N = m + N + 1 by ring]
      linarith
  have hbd : ∀ n ≥ N, |s n| ≤ ‖u‖ ^ 2 / 2 := fun n hn =>
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith)).trans (hb n hn)
  have hS : Summable fun i => β (i + N) * (‖u‖ ^ 2 / 2) :=
    summable_of_sum_range_le (c := ‖u‖ ^ 2)
      (fun i => mul_nonneg (hβ0 _) (by positivity)) fun m => by
        have h1 := (abs_le.1 (hbd (m + N) (Nat.le_add_left _ _))).2
        have h2 := (abs_le.1 (hbd N le_rfl)).1
        linarith [hsum m]
  have hS' : Summable fun i => β (i + N) := by
    have := hS.mul_right (‖u‖ ^ 2 / 2)⁻¹
    refine this.congr fun i => ?_
    rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  exact hβ ((summable_nat_add_iff N).1 hS')

/-- **Failure in general.** In every nontrivial real Hilbert space, for every choice of `α, β, γ`
with `α_n + β_n + γ_n = 1` and `Σ β_n = ∞`, every step size with `0 ≤ λ_n ≤ M β_n`, every `u ≠ 0`
and every starting point, the iteration (4.4) with `A = B = I`, `C = Q = H`, `f₁ = u`, `f₂ = 0`
does not converge to a solution. -/
theorem iteration_fails {u : H} (hu : u ≠ 0) {α β γ lam : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hα : ∀ n, 0 ≤ α n) (hβ0 : ∀ n, 0 ≤ β n) (hγ : ∀ n, 0 ≤ γ n) (hi : ∀ n, α n + β n + γ n = 1)
    (hβ : ¬ Summable β) (hlam : ∀ n, 0 ≤ lam n ∧ lam n ≤ M * β n) {x y : ℕ → H}
    (hx : ∀ n, x (n + 1) = α n • x n + β n • u + γ n • (x n - lam n • (x n - y n)))
    (hy : ∀ n, y (n + 1) = α n • y n + β n • (0 : H) + γ n • (y n + lam n • (x n - y n))) :
    ¬ ∃ p, Tendsto x atTop (𝓝 p) ∧ Tendsto y atTop (𝓝 p) := by
  rintro ⟨p, hp, hq⟩
  refine gap_not_tendsto hu hM hβ0 hβ
    (fun n => ⟨hγ n, by linarith [hi n, hα n, hβ0 n]⟩) hlam (d := fun n => x n - y n) (fun n => ?_)
    (by simpa using hp.sub hq)
  have e : 1 - β n = α n + γ n := by linarith [hi n]
  change x (n + 1) - y (n + 1) = _
  rw [hx n, hy n, e]
  module

theorem isMaxMonotone_zero : IsMaxMonotone (fun _ : H => ({0} : Set H)) := by
  refine ⟨?_, fun V hV hsub => ?_⟩
  · rintro x y u rfl v rfl
    simp
  · funext x
    refine Set.Subset.antisymm (fun v hv => ?_) (hsub x)
    have h := hV x (x + v) v hv 0 (hsub _ rfl)
    have h1 : ⟪v - 0, x - (x + v)⟫_ℝ = -‖v‖ ^ 2 := by
      rw [sub_zero, sub_add_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq]
    rw [h1] at h
    have : ‖v‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    simpa using this

theorem isResolvent_zero (μ : ℝ) : IsResolvent (fun _ : H => ({0} : Set H)) μ id :=
  fun x => ⟨0, rfl, by simp⟩

theorem norm_G_sq [Nontrivial H] : 0 < ‖G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)‖ ^ 2 ∧
    ‖G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)‖ ^ 2 ≤ 2 := by
  constructor
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have e : G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)
        (WithLp.toLp 2 (v, (0 : H))) = v := by simp [G]
    have hle := (G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)).le_opNorm
      (WithLp.toLp 2 (v, (0 : H)))
    rw [e] at hle
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    rcases (norm_nonneg (G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H))).eq_or_lt
      with h0 | h0
    · rw [← h0, zero_mul] at hle
      linarith
    · exact pow_pos h0 2
  · have h : ‖G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)‖ ≤ √2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun w => ?_
      have e : G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) w = w.fst - w.snd := by
        simp [G]
      rw [e]
      have h1 : ‖w.fst - w.snd‖ ≤ ‖w.fst‖ + ‖w.snd‖ := norm_sub_le _ _
      have h2 := WithLp.prod_norm_sq_eq_of_L2 w
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (by norm_num), h2]
      nlinarith [sq_nonneg (‖w.fst‖ - ‖w.snd‖), norm_nonneg (w.fst - w.snd)]
    calc _ ≤ √2 ^ 2 := by gcongr
      _ = 2 := Real.sq_sqrt (by norm_num)

/-- The parameters used: `β_n = 1/(n+2)`, `α_n = γ_n = (1 - β_n)/2`, `λ_n = β_n`. -/
noncomputable def b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem b_pos (n : ℕ) : 0 < b n := by unfold b; positivity

theorem b_le (n : ℕ) : b n ≤ 1 / 2 := by
  unfold b
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem b_tendsto : Tendsto b atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine h.congr fun n => ?_
  simp [b]

theorem b_not_summable : ¬ Summable b := by
  intro h
  have h2 : Summable fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) := h.congr fun n => by simp [b]
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 2).1 h2)

/-- A sequence of the iteration for the chosen parameters, from the starting point `(0,0)`. -/
noncomputable def w (u : H) : ℕ → H × H
  | 0 => (0, 0)
  | n + 1 =>
    (((1 - b n) / 2) • (w u n).1 + b n • u +
        ((1 - b n) / 2) • ((w u n).1 - b n • ((w u n).1 - (w u n).2)),
      ((1 - b n) / 2) • (w u n).2 + b n • (0 : H) +
        ((1 - b n) / 2) • ((w u n).2 + b n • ((w u n).1 - (w u n).2)))

theorem w_fails {u : H} (hu : u ≠ 0) :
    ¬ ∃ p, Tendsto (fun n => (w u n).1) atTop (𝓝 p) ∧ Tendsto (fun n => (w u n).2) atTop (𝓝 p) :=
  iteration_fails hu (M := 1) zero_le_one (α := fun n => (1 - b n) / 2) (β := b)
    (γ := fun n => (1 - b n) / 2) (lam := b) (fun n => by have := b_le n; linarith)
    (fun n => (b_pos n).le) (fun n => by have := b_le n; linarith) (fun n => by ring)
    b_not_summable (fun n => ⟨(b_pos n).le, by rw [one_mul]⟩) (fun _ => rfl) (fun _ => rfl)

theorem b_lt [Nontrivial H] (n : ℕ) :
    b n < 2 / ‖G (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H)‖ ^ 2 := by
  obtain ⟨h0, h2⟩ := norm_G_sq (H := H)
  rw [lt_div_iff₀ h0]
  have := mul_le_mul (b_le n) h2 h0.le (by norm_num)
  linarith

variable [CompleteSpace H] [Nontrivial H]

/-- **Corollary 4.2 is false** in every nontrivial real Hilbert space (`H₁ = H₂ = H₃ = H`). -/
theorem corollary42_false : ¬ Corollary42 H H H := by
  intro h
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hproj : IsMetricProj (Set.univ : Set H) id := fun x => ⟨trivial, fun c _ => by simp⟩
  obtain ⟨p, -, q, -, hpq, hp, hq⟩ := h Set.univ Set.univ Set.univ_nonempty isClosed_univ convex_univ
    Set.univ_nonempty isClosed_univ convex_univ id id hproj hproj
    (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) (1 / 2) (fun _ => u) (fun _ => 0)
    (by norm_num) (by norm_num) (fun x y => by simp)
    (fun x y => by simp)
    (fun n => (1 - b n) / 2) b (fun n => (1 - b n) / 2) b
    (fun n => by have := b_le n; linarith) (fun n => (b_pos n).le)
    (fun n => by have := b_le n; linarith)
    (fun n => (w u n).1) (fun n => (w u n).2) 
    (fun n => by
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, id_eq]
      rfl)
    (fun n => by
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, id_eq]
      rfl)
    ⟨0, trivial, 0, trivial, rfl⟩ (fun n => by ring) b_tendsto b_not_summable
    ⟨1 / 16, by norm_num, Eventually.of_forall fun n => by
      have := b_le n
      nlinarith [b_pos n]⟩
    (fun n => ⟨b_pos n, b_lt n⟩)
  have e : p = q := hpq
  subst e
  exact w_fails hu ⟨p, hp, hq⟩

/-- **Theorem 3.3 is false** in every nontrivial real Hilbert space (`H₁ = H₂ = H₃ = H`). -/
theorem theorem33_false : ¬ Theorem33 H H H := by
  intro h
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hgeo : ∀ c : ℝ, HasSum (fun i : ℕ => c / 2 / 2 ^ i) c := hasSum_geometric_two'
  have hsum : ∀ (c : ℝ) (v : H), ∑' i : ℕ, (c / 2 / 2 ^ i) • v = c • v := fun c v =>
    ((hgeo c).smul_const v).tsum_eq
  obtain ⟨p, q, -, hpq, hp, hq⟩ := h (fun _ _ => {0}) (fun _ _ => {0})
    (fun _ => isMaxMonotone_zero) (fun _ => isMaxMonotone_zero) (fun _ => 1) (fun _ => id)
    (fun _ => id) (fun _ => one_pos) (fun _ => isResolvent_zero 1) (fun _ => isResolvent_zero 1)
    (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) (1 / 2) (fun _ => u) (fun _ => 0)
    (by norm_num) (by norm_num) (fun x y => by simp)
    (fun x y => by simp)
    (fun n => (1 - b n) / 2) b (fun n i => (1 - b n) / 2 / 2 / 2 ^ i) (fun n _ => b n)
    (fun n => by have := b_le n; linarith) (fun n => (b_pos n).le)
    (fun n i => by
      have : 0 ≤ 1 - b n := by have := b_le n; linarith
      positivity)
    (fun n => (w u n).1) (fun n => (w u n).2)
    (fun n => by
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, id_eq, hsum]
      rfl)
    (fun n => by
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, id_eq, hsum]
      rfl)
    ⟨0, 0, fun _ => ⟨rfl, rfl⟩, rfl⟩
    (fun n => by
      have e : (1 : ℝ) - (1 - b n) / 2 - b n = (1 - b n) / 2 := by ring
      rw [e]
      exact hgeo _)
    b_tendsto b_not_summable
    (fun i => ⟨1 / 32 / 2 ^ i, by positivity, Eventually.of_forall fun n => by
      have h1 : (1 : ℝ) / 16 ≤ (1 - b n) / 2 * ((1 - b n) / 2) := by
        have := b_le n
        nlinarith [b_pos n]
      have h2 : (0 : ℝ) < 2 ^ i := by positivity
      rw [show (1 - b n) / 2 * ((1 - b n) / 2 / 2 / 2 ^ i) =
        ((1 - b n) / 2 * ((1 - b n) / 2)) / 2 / 2 ^ i by ring]
      exact div_le_div_of_nonneg_right (by linarith) h2.le⟩)
    (fun n _ => ⟨b_pos n, b_lt n⟩)
  have e : p = q := hpq
  subst e
  exact w_fails hu ⟨p, hp, hq⟩

/-- The instance `H = ℝ`. The theorems above cover every nontrivial real Hilbert space, in
particular the infinite-dimensional ones. -/
theorem corollary42_false_real : ¬ Corollary42 ℝ ℝ ℝ := corollary42_false

theorem theorem33_false_real : ¬ Theorem33 ℝ ℝ ℝ := theorem33_false

end Counter

end SplitEquality
