import Mathlib

/-!
# Selberg's orthogonality conjecture (MATH-10368)

Formalization of Selberg's orthogonality conjecture for the Selberg class, as listed in the catalog:
"Selberg's orthogonality conjecture: generalization of Mertens' theorem for functions in the
Selberg class."

The Selberg class \`S\` consists of Dirichlet series \`F(s) = ∑ aₙ n⁻ˢ\`, absolutely convergent for
\`Re s > 1\`, satisfying:
* analyticity: meromorphic continuation to \`ℂ\`, with no pole except possibly at \`s = 1\`;
* the Ramanujan bound: \`a₁ = 1\` and \`aₙ = O(n^ε)\` for every \`ε > 0\`;
* a functional equation \`Φ(s) = α · conj (Φ(1 - conj s))\`, where \`Φ = γ F\` and
  \`γ(s) = Qˢ ∏ Γ(ωᵢ s + μᵢ)\` with \`Q > 0\`, \`ωᵢ > 0\`, \`Re μᵢ ≥ 0\` and \`|α| = 1\`;
* an Euler product \`F(s) = ∏ₚ exp (∑_{k ≥ 1} b_{pᵏ} p^{-ks})\` for \`Re s > 1\`, with
  \`b_{pᵏ} = O(p^{kθ})\` for some \`θ < 1/2\`.

A function \`F ≠ 1\` in \`S\` is primitive when \`F = F₁ F₂\` with \`F₁, F₂ ∈ S\` forces \`F₁ = 1\` or
\`F₂ = 1\`. Selberg's conjectures 1 and 2 (Selberg 1992), collectively the orthogonality conjecture:
1. for every \`F ∈ S\` there is an integer \`n_F\` with \`∑_{p ≤ x} |a_p|² / p = n_F log log x + O(1)\`,
   and \`n_F = 1\` whenever \`F\` is primitive;
2. for distinct primitive \`F, F' ∈ S\`, \`∑_{p ≤ x} a_p · conj (a'_p) / p = O(1)\`.

* **Sources:**
  - Wikipedia, Selberg class: <https://en.wikipedia.org/wiki/Selberg_class>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
* **Author:** AIandLabor
* **Status:** Open question. This file defines \`InSelbergClass\`, \`IsPrimitive\`,
  \`SelbergConjecture1\`, \`SelbergConjecture2\` and \`SelbergOrthogonalityConjecture\`, and proves
  that the constant function \`1\` belongs to the Selberg class, that the Riemann zeta function
  belongs to the Selberg class, and that \`1\` is not primitive. It does not settle the conjecture.
-/

open Complex Filter Asymptotics
open scoped Real

/-- Dirichlet convolution of two coefficient sequences. -/
def dirichletConv (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, a d * b (n / d)

/-- The coefficients of the constant function \`1\`. -/
def oneCoeff : ℕ → ℂ := fun n => if n = 1 then 1 else 0

/-- The gamma factor \`γ(s) = Qˢ ∏ᵢ Γ(ωᵢ s + μᵢ)\`. -/
noncomputable def gammaFactor (Q : ℝ) {k : ℕ} (ω : Fin k → ℝ) (μ : Fin k → ℂ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ s * ∏ i, Complex.Gamma ((ω i : ℂ) * s + μ i)

/-- \`s\` avoids the poles of the gamma factor. -/
def GammaFactorRegular {k : ℕ} (ω : Fin k → ℝ) (μ : Fin k → ℂ) (s : ℂ) : Prop :=
  ∀ i : Fin k, ∀ m : ℕ, (ω i : ℂ) * s + μ i ≠ -(m : ℂ)

/-- Analyticity axiom: the Dirichlet series of \`a\` continues meromorphically to \`ℂ\`, with no pole
except possibly at \`s = 1\`. -/
def SelbergAnalyticity (a : ℕ → ℂ) : Prop :=
  ∃ G : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → G s = LSeries a s) ∧
    DifferentiableOn ℂ G {s | s ≠ 1} ∧
    ∃ m : ℕ, ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ s : ℂ, s ≠ 1 → H s = (s - 1) ^ m * G s

/-- Ramanujan axiom: \`a₁ = 1\` and \`aₙ = O(n^ε)\` for every \`ε > 0\`. -/
def SelbergRamanujan (a : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧ ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ => a n) =O[atTop] (fun n : ℕ => ((n : ℝ) ^ ε : ℝ))

/-- Functional equation axiom, stated through the analytic continuation \`G\` of the series. -/
def SelbergFunctionalEquation (G : ℂ → ℂ) : Prop :=
  ∃ Q : ℝ, 0 < Q ∧ ∃ k : ℕ, ∃ ω : Fin k → ℝ, ∃ μ : Fin k → ℂ, ∃ α : ℂ,
    (∀ i, 0 < ω i) ∧ (∀ i, 0 ≤ (μ i).re) ∧ ‖α‖ = 1 ∧
    ∀ s : ℂ, GammaFactorRegular ω μ s → GammaFactorRegular ω μ (1 - (starRingEnd ℂ) s) →
      gammaFactor Q ω μ s * G s =
        α * (starRingEnd ℂ) (gammaFactor Q ω μ (1 - (starRingEnd ℂ) s) *
          G (1 - (starRingEnd ℂ) s))

/-- Euler product axiom: for \`Re s > 1\`, \`LSeries a s = ∏ₚ exp (∑_{k ≥ 1} b_{pᵏ} p^{-ks})\`, with
\`b_{pᵏ} = O(p^{kθ})\` for some \`θ < 1/2\`. -/
def SelbergEulerProduct (a : ℕ → ℂ) : Prop :=
  ∃ b : ℕ → ℂ, ∃ θ : ℝ, θ < 1 / 2 ∧
    (fun m : ℕ => b m) =O[atTop] (fun m : ℕ => ((m : ℝ) ^ θ : ℝ)) ∧
    ∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Nat.Primes =>
        Complex.exp (∑' k : ℕ, b ((p : ℕ) ^ (k + 1)) / (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ s))
        (LSeries a s)

/-- The Selberg class, as a predicate on coefficient sequences \`a : ℕ → ℂ\` (the value at \`0\` is
irrelevant). -/
def InSelbergClass (a : ℕ → ℂ) : Prop :=
  (∀ s : ℂ, 1 < s.re → LSeriesSummable a s) ∧
  SelbergAnalyticity a ∧
  SelbergRamanujan a ∧
  (∃ G : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → G s = LSeries a s) ∧ SelbergFunctionalEquation G) ∧
  SelbergEulerProduct a

/-- \`a\` is the constant function \`1\`. -/
def IsOneFunction (a : ℕ → ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → a n = oneCoeff n

/-- \`F ≠ 1\` is primitive: it is in the Selberg class, and whenever its coefficients are the
Dirichlet convolution of the coefficients of two members of the class, one of them is \`1\`. -/
def IsPrimitive (a : ℕ → ℂ) : Prop :=
  InSelbergClass a ∧ ¬ IsOneFunction a ∧
    ∀ b c : ℕ → ℂ, InSelbergClass b → InSelbergClass c →
      (∀ n : ℕ, n ≠ 0 → a n = dirichletConv b c n) → IsOneFunction b ∨ IsOneFunction c

/-- The sum \`∑_{p ≤ x} f p / p\` over primes. -/
noncomputable def primeSum (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p / (p : ℂ)

/-- A complex function of a real variable is \`O(1)\` as \`x → ∞\`. -/
def IsBigOOne (f : ℝ → ℂ) : Prop := f =O[atTop] (fun _ : ℝ => (1 : ℂ))

/-- Selberg's Conjecture 1: for every \`F ∈ S\` there is an integer \`n_F\` with
\`∑_{p ≤ x} |a_p|² / p = n_F log log x + O(1)\`, and \`n_F = 1\` if \`F\` is primitive. -/
def SelbergConjecture1 : Prop :=
  ∀ a : ℕ → ℂ, InSelbergClass a →
    ∃ nF : ℕ,
      IsBigOOne (fun x : ℝ => primeSum (fun p => ((‖a p‖ ^ 2 : ℝ) : ℂ)) x -
        (nF : ℂ) * ((Real.log (Real.log x) : ℝ) : ℂ)) ∧
      (IsPrimitive a → nF = 1)

/-- Selberg's Conjecture 2: for distinct primitive \`F, F'\`,
\`∑_{p ≤ x} a_p · conj (a'_p) / p = O(1)\`. -/
def SelbergConjecture2 : Prop :=
  ∀ a a' : ℕ → ℂ, IsPrimitive a → IsPrimitive a' → (∃ n : ℕ, n ≠ 0 ∧ a n ≠ a' n) →
    IsBigOOne (fun x : ℝ => primeSum (fun p => a p * (starRingEnd ℂ) (a' p)) x)

/-- Open problem (MATH-10368): Selberg's orthogonality conjecture, i.e. Selberg's Conjectures 1
and 2 together. -/
def SelbergOrthogonalityConjecture : Prop := SelbergConjecture1 ∧ SelbergConjecture2

/-! ### Sanity checks -/

theorem oneCoeff_one : oneCoeff 1 = 1 := by simp [oneCoeff]

theorem LSeries_oneCoeff (s : ℂ) : LSeries oneCoeff s = 1 := by
  rw [LSeries, tsum_eq_single 1]
  · simp [LSeries.term, oneCoeff]
  · intro n hn
    simp [LSeries.term, oneCoeff, hn]

theorem LSeriesSummable_oneCoeff (s : ℂ) : LSeriesSummable oneCoeff s := by
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  have : n ≠ 1 := by simpa using hn
  simp [LSeries.term, oneCoeff, this]

/-- The constant function \`1\` belongs to the Selberg class. -/
theorem inSelbergClass_oneCoeff : InSelbergClass oneCoeff := by
  refine ⟨fun s _ => LSeriesSummable_oneCoeff s, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => 1, fun s _ => (LSeries_oneCoeff s).symm, differentiableOn_const _,
      0, fun _ => 1, differentiable_const _, fun s _ => by simp⟩
  · refine ⟨oneCoeff_one, fun ε _ => ?_⟩
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : n ≠ 1 := by omega
    simp [oneCoeff, this]
  · refine ⟨fun _ => 1, fun s _ => (LSeries_oneCoeff s).symm, 1, one_pos, 0, Fin.elim0, Fin.elim0,
      1, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp, ?_⟩
    intro s _ _
    simp [gammaFactor]
  · refine ⟨fun _ => 0, 0, by norm_num, isBigO_zero _ _, fun s _ => ?_⟩
    rw [LSeries_oneCoeff]
    simp

theorem isOneFunction_oneCoeff : IsOneFunction oneCoeff := fun _ _ => rfl

/-- The constant function \`1\` is not primitive, by definition of primitivity. -/
theorem not_isPrimitive_oneCoeff : ¬ IsPrimitive oneCoeff := fun h => h.2.1 isOneFunction_oneCoeff

/-- The Riemann zeta function belongs to the Selberg class. -/
theorem inSelbergClass_zeta : InSelbergClass (fun _ => 1) := by
  have hagree : ∀ s : ℂ, 1 < s.re → riemannZeta s = LSeries (fun _ => (1 : ℂ)) s := by
    intro s hs
    rw [zeta_eq_tsum_one_div_nat_cpow hs, LSeries]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
      intro h
      rw [h] at hs
      simp at hs
      linarith
    · simp [LSeries.term, hn, one_div]
  refine ⟨fun s hs => LSeriesSummable_one_iff.mpr hs, ?_, ?_, ?_, ?_⟩
  · refine ⟨riemannZeta, hagree, differentiableOn_riemannZeta, 1, riemannZeta₁,
      differentiable_riemannZeta₁, fun s hs => ?_⟩
    rw [riemannZeta_eq_inv_sub_mul hs, pow_one, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs),
      one_mul]
  · refine ⟨rfl, fun ε hε => ?_⟩
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [norm_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.one_le_rpow hn1 hε.le
  · refine ⟨riemannZeta, hagree, Real.rpow Real.pi (-(1 / 2)), Real.rpow_pos_of_pos Real.pi_pos _, 1,
      fun _ => 1 / 2, fun _ => 0, 1, fun _ => by norm_num, fun _ => by simp, by simp, ?_⟩
    intro s hs hs'
    have hreg : ∀ z : ℂ, GammaFactorRegular (fun _ : Fin 1 => (1 / 2 : ℝ))
        (fun _ : Fin 1 => (0 : ℂ)) z → z ≠ 0 := by
      intro z hz h0
      have := hz 0 0
      rw [h0] at this
      simp at this
    have key : ∀ z : ℂ, z ≠ 0 → GammaFactorRegular (fun _ : Fin 1 => (1 / 2 : ℝ))
        (fun _ : Fin 1 => (0 : ℂ)) z →
        gammaFactor (Real.rpow Real.pi (-(1 / 2))) (fun _ : Fin 1 => (1 / 2 : ℝ))
          (fun _ : Fin 1 => (0 : ℂ)) z * riemannZeta z = completedRiemannZeta z := by
      intro z hz hzreg
      rw [riemannZeta_def_of_ne_zero hz]
      have hΓ : Gammaℝ z = (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := rfl
      have hQ : ((Real.rpow Real.pi (-(1 / 2)) : ℝ) : ℂ) ^ z = (Real.pi : ℂ) ^ (-z / 2) := by
        have hbase : ((Real.rpow Real.pi (-(1 / 2)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [Complex.cpow_def_of_ne_zero hbase, Complex.cpow_def_of_ne_zero hpi,
          ← Complex.ofReal_log (x := Real.rpow Real.pi (-(1/2))) (Real.rpow_pos_of_pos Real.pi_pos _).le,
          ← Complex.ofReal_log Real.pi_pos.le,
          show Real.log (Real.rpow Real.pi (-(1/2))) = -(1/2) * Real.log Real.pi from Real.log_rpow Real.pi_pos _]
        congr 1
        push_cast
        ring
      simp only [gammaFactor, Fin.prod_univ_one, add_zero]
      have e1 : ((1 / 2 : ℝ) : ℂ) * z = z / 2 := by push_cast; ring
      rw [e1, hQ, hΓ]
      have hG : Complex.Gamma (z / 2) ≠ 0 := by
        apply Complex.Gamma_ne_zero
        intro m hm
        have hzr := hzreg 0 m
        simp only [add_zero] at hzr
        have e2 : ((1 / 2 : ℝ) : ℂ) * z = z / 2 := by push_cast; ring
        rw [e2, hm] at hzr
        exact hzr rfl
      field_simp
    rw [key s (hreg s hs) hs, key _ (hreg _ hs') hs', completedRiemannZeta_one_sub]
    simp
  · refine ⟨fun m => 1 / (m.factorization.support.sum fun q => (m.factorization q : ℂ)), 0,
      by norm_num, ?_, fun s hs => ?_⟩
    · rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : m ≠ 0 := by omega
      by_cases hm1 : m = 1
      · subst hm1
        simp
      have hpos : 0 < m.factorization.support.sum fun q => m.factorization q := by
        rw [Nat.pos_iff_ne_zero]
        intro h
        have hz : ∀ q ∈ m.factorization.support, m.factorization q = 0 :=
          fun q hq => (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Nat.zero_le _)).mp h q hq
        have hfz : m.factorization = 0 := by
          ext q
          by_cases hq : q ∈ m.factorization.support
          · exact hz q hq
          · exact Finsupp.notMem_support_iff.mp hq
        rcases (Nat.factorization_eq_zero_iff' m).mp hfz with h | h
        · exact hm0 h
        · exact hm1 h
      have h1 : (1 : ℝ) ≤ ((m.factorization.support.sum fun q => m.factorization q : ℕ) : ℝ) := by
        exact_mod_cast hpos
      simp only [one_div, norm_inv, one_mul, Real.rpow_zero]
      have hnorm : ‖∑ q ∈ m.factorization.support, (m.factorization q : ℂ)‖ =
          ((m.factorization.support.sum fun q => m.factorization q : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, Complex.norm_natCast]
      rw [hnorm]
      exact inv_le_one_of_one_le₀ h1
    · have hp := riemannZeta_eulerProduct_hasProd hs
      rw [← hagree s hs]
      refine hp.congr_fun ?_
      intro p
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
      have hnorm : ‖(((p : ℕ) : ℂ) ^ (-s))‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith [hs])
      have hsum : ∑' k : ℕ,
          (1 / (((p : ℕ) ^ (k + 1)).factorization.support.sum fun q =>
            (((p : ℕ) ^ (k + 1)).factorization q : ℂ))) /
            ((((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ s) =
          ∑' k : ℕ, ((((p : ℕ) : ℂ) ^ (-s)) ^ (k + 1)) / (k + 1) := by
        refine tsum_congr fun k => ?_
        have hpk : ((p : ℕ) ^ (k + 1)).factorization = Finsupp.single (p : ℕ) (k + 1) := by
          rw [Nat.factorization_pow, p.prop.factorization, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hpk]
        simp only [Finsupp.support_single _ (by omega : k + 1 ≠ 0), Finset.sum_singleton,
          Finsupp.single_eq_same]
        have hbase : (((p : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast p.prop.ne_zero
        push_cast
        rw [← Complex.natCast_cpow_natCast_mul]
        push_cast
        rw [show ((k : ℂ) + 1) * s = s * ((k + 1 : ℕ) : ℂ) by push_cast; ring,
          Complex.cpow_mul_nat]
        rw [div_eq_div_iff]
        · rw [one_div_mul_cancel (by exact_mod_cast Nat.succ_ne_zero k : (↑k + 1 : ℂ) ≠ 0), Complex.cpow_neg,
            ← mul_pow, inv_mul_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hbase)), one_pow]
        · exact pow_ne_zero _ (cpow_ne_zero_iff.mpr (Or.inl hbase))
        · exact_mod_cast Nat.succ_ne_zero k
      rw [hsum]
      have hs' := hasSum_taylorSeries_neg_log' hnorm
      rw [hs'.tsum_eq, Complex.exp_neg, Complex.exp_log]
      · rw [sub_ne_zero]
        intro h
        rw [← h, norm_one] at hnorm
        exact lt_irrefl _ hnorm

/-- The orthogonality conjecture splits into Selberg's Conjectures 1 and 2. -/
theorem selbergOrthogonalityConjecture_iff :
    SelbergOrthogonalityConjecture ↔ SelbergConjecture1 ∧ SelbergConjecture2 := Iff.rfl
