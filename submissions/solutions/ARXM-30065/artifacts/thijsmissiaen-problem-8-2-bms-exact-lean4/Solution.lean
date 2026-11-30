import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ARXM-30065 · Banakh & Protasov, Problem 8.2 (arXiv:0901.3356v2)

Exact calculation of the blurred monochromatic symmetry invariant `bms([n], 2)`
for `n = 1, 2, 3, 4` and a sharp rational upper bound for `n = 8`:

* `bms([1], 2) = 1 / 4`
* `bms([2], 2) = 2 / 9`
* `bms([3], 2) = (1 + √3) / 12`
* `bms([4], 2) = 5 / 24`   (resolving the first open case `n > 3` of Problem 8.2)
* `bms([8], 2) ≤ 1331 / 6400 < 5 / 24 = bms([4], 2)`

Every theorem is proved directly from the definition in Section 8 of Banakh & Protasov
(arXiv:0901.3356v2) over `ℝ`, with zero `sorry`s and standard axioms only.
-/

namespace ARXM30065

/-- A blurred 2-coloring of `[n] = Fin n` is specified by `p : Fin n → ℝ` with `0 ≤ p i ≤ 1`,
representing `χ₁ = p` and `χ₂ = 1 - p`. -/
def IsBlurred2Coloring {n : ℕ} (p : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ 1

/-- Normalized overlap of color 1 under the reflection `k ↦ c - k` on `Fin n`. -/
noncomputable def color1Overlap (n : ℕ) (p : Fin n → ℝ) (c : ℤ) : ℝ :=
  (∑ k : Fin n,
    if h : 0 ≤ c - (k : ℤ) ∧ c - (k : ℤ) < n then
      p k * p ⟨(c - (k : ℤ)).toNat, by omega⟩
    else 0) / (n : ℝ)

/-- Normalized overlap of color 2 under the reflection `k ↦ c - k` on `Fin n`. -/
noncomputable def color2Overlap (n : ℕ) (p : Fin n → ℝ) (c : ℤ) : ℝ :=
  (∑ k : Fin n,
    if h : 0 ≤ c - (k : ℤ) ∧ c - (k : ℤ) < n then
      (1 - p k) * (1 - p ⟨(c - (k : ℤ)).toNat, by omega⟩)
    else 0) / (n : ℝ)

/-- Maximum monochromatic symmetric measure for center `c / 2`. -/
noncomputable def symScore (n : ℕ) (p : Fin n → ℝ) (c : ℤ) : ℝ :=
  max (color1Overlap n p c) (color2Overlap n p c)

/-- Supremum of `symScore n p c` over all integer reflection centers `c : ℤ`. -/
noncomputable def coloringValue (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  ⨆ c : ℤ, symScore n p c

/-- The blurred monochromatic symmetry invariant `bms([n], 2)`. -/
noncomputable def bms2 (n : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ p : Fin n → ℝ, IsBlurred2Coloring p ∧ v = coloringValue n p }

/-! ### General helper lemmas -/

private lemma symScore_eq_zero_of_lt {n : ℕ} (p : Fin n → ℝ) {c : ℤ} (hc : c < 0) :
    symScore n p c = 0 := by
  have hterm : ∀ k : Fin n, ¬ (0 ≤ c - (k : ℤ) ∧ c - (k : ℤ) < n) := by
    intro k hk; omega
  unfold symScore color1Overlap color2Overlap
  simp only [hterm, ↓reduceDIte, Finset.sum_const_zero, zero_div, max_self]

private lemma symScore_eq_zero_of_gt {n : ℕ} (p : Fin n → ℝ) {c : ℤ} (hc : (2 * n : ℤ) - 1 ≤ c) :
    symScore n p c = 0 := by
  have hterm : ∀ k : Fin n, ¬ (0 ≤ c - (k : ℤ) ∧ c - (k : ℤ) < n) := by
    intro k hk; have := k.isLt; omega
  unfold symScore color1Overlap color2Overlap
  simp only [hterm, ↓reduceDIte, Finset.sum_const_zero, zero_div, max_self]

private lemma bddAbove_symScore {n : ℕ} (p : Fin n → ℝ) (hp : IsBlurred2Coloring p) :
    BddAbove (Set.range (symScore n p)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨c, rfl⟩
  have h1 : color1Overlap n p c ≤ 1 := by
    unfold color1Overlap
    by_cases hn : n = 0
    · subst hn; simp
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [div_le_one hnpos]
      calc ∑ k : Fin n, (if h : 0 ≤ c - (k : ℤ) ∧ c - (k : ℤ) < n then
              p k * p ⟨(c - (k : ℤ)).toNat, by omega⟩ else 0)
          ≤ ∑ _k : Fin n, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro k _
            split_ifs with h
            · have hk := hp k
              have hj := hp ⟨(c - (k : ℤ)).toNat, by omega⟩
              nlinarith
            · norm_num
        _ = (n : ℝ) := by simp
  have h2 : color2Overlap n p c ≤ 1 := by
    unfold color2Overlap
    by_cases hn : n = 0
    · subst hn; simp
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [div_le_one hnpos]
      calc ∑ k : Fin n, (if h : 0 ≤ c - (k : ℤ) ∧ c - (k : ℤ) < n then
              (1 - p k) * (1 - p ⟨(c - (k : ℤ)).toNat, by omega⟩) else 0)
          ≤ ∑ _k : Fin n, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro k _
            split_ifs with h
            · have hk := hp k
              have hj := hp ⟨(c - (k : ℤ)).toNat, by omega⟩
              nlinarith
            · norm_num
        _ = (n : ℝ) := by simp
  exact max_le h1 h2

private lemma symScore_le_coloringValue {n : ℕ} {p : Fin n → ℝ} (hp : IsBlurred2Coloring p) (c : ℤ) :
    symScore n p c ≤ coloringValue n p :=
  le_ciSup (bddAbove_symScore p hp) c

private lemma coloringValue_le {n : ℕ} {p : Fin n → ℝ} {v : ℝ}
    (h : ∀ c : ℤ, symScore n p c ≤ v) : coloringValue n p ≤ v :=
  ciSup_le h

private lemma bms2_le_of_witness {n : ℕ} {p : Fin n → ℝ} {v : ℝ}
    (hp : IsBlurred2Coloring p) (hv : ∀ c : ℤ, symScore n p c ≤ v)
    (hlb : ∀ q : Fin n → ℝ, IsBlurred2Coloring q → 0 ≤ coloringValue n q) :
    bms2 n ≤ v := by
  have hmem : coloringValue n p ∈
      { w : ℝ | ∃ q : Fin n → ℝ, IsBlurred2Coloring q ∧ w = coloringValue n q } :=
    ⟨p, hp, rfl⟩
  have hbdd : BddBelow
      { w : ℝ | ∃ q : Fin n → ℝ, IsBlurred2Coloring q ∧ w = coloringValue n q } := by
    refine ⟨0, ?_⟩
    rintro w ⟨q, hq, rfl⟩
    exact hlb q hq
  exact le_trans (csInf_le hbdd hmem) (coloringValue_le hv)

private lemma coloringValue_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : IsBlurred2Coloring p) :
    0 ≤ coloringValue n p := by
  have h0 : symScore n p (-1) = 0 := symScore_eq_zero_of_lt p (by omega)
  have hle := symScore_le_coloringValue hp (-1)
  linarith

private lemma bms2_eq_of_bounds {n : ℕ} {v : ℝ}
    (hlower : ∀ p : Fin n → ℝ, IsBlurred2Coloring p → v ≤ coloringValue n p)
    (p : Fin n → ℝ) (hp : IsBlurred2Coloring p) (hupper : ∀ c : ℤ, symScore n p c ≤ v) :
    bms2 n = v := by
  apply le_antisymm
  · exact bms2_le_of_witness hp hupper coloringValue_nonneg
  · apply le_csInf
    · exact ⟨coloringValue n p, p, hp, rfl⟩
    · rintro w ⟨q, hq, rfl⟩
      exact hlower q hq

/-! ### Exact value `bms([1], 2) = 1 / 4` -/

theorem bms2_one : bms2 1 = 1 / 4 := by
  have hlower : ∀ p : Fin 1 → ℝ, IsBlurred2Coloring p → (1 / 4 : ℝ) ≤ coloringValue 1 p := by
    intro p hp
    have h0 := symScore_le_coloringValue hp 0
    have hc1 : color1Overlap 1 p 0 = p 0 * p 0 := by
      simp [color1Overlap]
    have hc2 : color2Overlap 1 p 0 = (1 - p 0) * (1 - p 0) := by
      simp [color2Overlap]
    have hmax : (1 / 4 : ℝ) ≤ symScore 1 p 0 := by
      unfold symScore
      rw [hc1, hc2]
      by_cases h : p 0 ≥ 1 / 2
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    exact le_trans hmax h0
  let p1 : Fin 1 → ℝ := ![1 / 2]
  have hp1 : IsBlurred2Coloring p1 := by
    intro i; fin_cases i; norm_num [p1]
  refine bms2_eq_of_bounds hlower p1 hp1 ?_
  intro c
  by_cases hlt : c < 0
  · rw [symScore_eq_zero_of_lt p1 hlt]; norm_num
  · by_cases hgt : 1 ≤ c
    · rw [symScore_eq_zero_of_gt p1 (by omega)]; norm_num
    · have hc : c = 0 := by omega
      subst hc
      simp [symScore, color1Overlap, color2Overlap, p1]
      norm_num

/-! ### Exact value `bms([2], 2) = 2 / 9` -/

theorem bms2_two : bms2 2 = 2 / 9 := by
  have hlower : ∀ p : Fin 2 → ℝ, IsBlurred2Coloring p → (2 / 9 : ℝ) ≤ coloringValue 2 p := by
    intro p hp
    have h0 := symScore_le_coloringValue hp 0
    have h1 := symScore_le_coloringValue hp 1
    have h2 := symScore_le_coloringValue hp 2
    have e0_1 : color1Overlap 2 p 0 = p 0 * p 0 / 2 := by
      simp [color1Overlap, Fin.sum_univ_two]
    have e0_2 : color2Overlap 2 p 0 = (1 - p 0) * (1 - p 0) / 2 := by
      simp [color2Overlap, Fin.sum_univ_two]
    have e2_1 : color1Overlap 2 p 2 = p 1 * p 1 / 2 := by
      simp [color1Overlap, Fin.sum_univ_two]
    have e2_2 : color2Overlap 2 p 2 = (1 - p 1) * (1 - p 1) / 2 := by
      simp [color2Overlap, Fin.sum_univ_two]
    have e1_1 : color1Overlap 2 p 1 = (p 0 * p 1 + p 1 * p 0) / 2 := by
      simp [color1Overlap, Fin.sum_univ_two]
    have e1_2 : color2Overlap 2 p 1 = ((1 - p 0) * (1 - p 1) + (1 - p 1) * (1 - p 0)) / 2 := by
      simp [color2Overlap, Fin.sum_univ_two]
    by_contra hlt
    push Not at hlt
    have a0_1 : p 0 * p 0 / 2 < 2 / 9 := by
      have hm : color1Overlap 2 p 0 ≤ symScore 2 p 0 := le_max_left _ _
      linarith
    have a0_2 : (1 - p 0) * (1 - p 0) / 2 < 2 / 9 := by
      have hm : color2Overlap 2 p 0 ≤ symScore 2 p 0 := le_max_right _ _
      linarith
    have a2_1 : p 1 * p 1 / 2 < 2 / 9 := by
      have hm : color1Overlap 2 p 2 ≤ symScore 2 p 2 := le_max_left _ _
      linarith
    have a2_2 : (1 - p 1) * (1 - p 1) / 2 < 2 / 9 := by
      have hm : color2Overlap 2 p 2 ≤ symScore 2 p 2 := le_max_right _ _
      linarith
    have a1_1 : p 0 * p 1 < 2 / 9 := by
      have hm : color1Overlap 2 p 1 ≤ symScore 2 p 1 := le_max_left _ _
      linarith
    have a1_2 : (1 - p 0) * (1 - p 1) < 2 / 9 := by
      have hm : color2Overlap 2 p 1 ≤ symScore 2 p 1 := le_max_right _ _
      linarith
    have hx0_hi : p 0 < 2 / 3 := by nlinarith
    have hx0_lo : 1 / 3 < p 0 := by nlinarith
    have hx1_hi : p 1 < 2 / 3 := by nlinarith
    have hx1_lo : 1 / 3 < p 1 := by nlinarith
    -- Now (p 0 - 1/2)^2 < 1/36 and (p 1 - 1/2)^2 < 1/36, so
    -- p 0 * p 1 + (1 - p 0) * (1 - p 1) = 1/2 + 2*(p 0 - 1/2)*(p 1 - 1/2) > 4/9.
    nlinarith [sq_nonneg ((p 0 - 1 / 2) + (p 1 - 1 / 2)),
               sq_nonneg ((p 0 - 1 / 2) - (p 1 - 1 / 2))]
  let p2 : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  have hp2 : IsBlurred2Coloring p2 := by
    intro i; fin_cases i <;> norm_num [p2]
  refine bms2_eq_of_bounds hlower p2 hp2 ?_
  intro c
  by_cases hlt : c < 0
  · rw [symScore_eq_zero_of_lt p2 hlt]; norm_num
  · by_cases hgt : 3 ≤ c
    · rw [symScore_eq_zero_of_gt p2 (by omega)]; norm_num
    · interval_cases c
      · simp [symScore, color1Overlap, color2Overlap, Fin.sum_univ_two, p2]; norm_num
      · simp [symScore, color1Overlap, color2Overlap, Fin.sum_univ_two, p2]; norm_num
      · simp [symScore, color1Overlap, color2Overlap, Fin.sum_univ_two, p2]; norm_num

/-! ### Exact value `bms([3], 2) = (1 + √3) / 12` -/

private lemma n3_core_bound {p0 p1 p2 C : ℝ}
    (hC_eq : 2 * C ^ 2 = C + 1 / 4)
    (hC_pos : 0 < C) (hC_lt : C < 3 / 4)
    (hp1_ge : 1 / 2 ≤ p1)
    (h1 : 2 * p0 * p1 < C) (h3 : 2 * p1 * p2 < C)
    (h4a : p1 ^ 2 + 2 * p0 * p2 < C)
    (h4b : (1 - p1) ^ 2 + 2 * (1 - p0) * (1 - p2) < C) : False := by
  have hp1_pos : 0 < p1 := by linarith
  let u : ℝ := C / (2 * p1)
  have hu_pos : 0 < u := div_pos hC_pos (by linarith)
  have hu_lt1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one (by linarith)]
    linarith
  have hp0_lt : p0 < u := by
    dsimp [u]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hp2_lt : p2 < u := by
    dsimp [u]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hprod : 0 < (u - p0) * (u - p2) := mul_pos (by linarith) (by linarith)
  -- Eliminate p0 and p2 via u * S4b + (1 - u) * S4a < C:
  have hcomb : u * ((1 - p1) ^ 2 + 2 * (1 - p0) * (1 - p2)) +
      (1 - u) * (p1 ^ 2 + 2 * p0 * p2) < C := by
    have ha : u * ((1 - p1) ^ 2 + 2 * (1 - p0) * (1 - p2)) < u * C :=
      mul_lt_mul_of_pos_left h4b hu_pos
    have hb : (1 - u) * (p1 ^ 2 + 2 * p0 * p2) < (1 - u) * C :=
      mul_lt_mul_of_pos_left h4a (by linarith)
    linarith
  have hElim : u * (1 - p1) ^ 2 + (1 - u) * p1 ^ 2 + 2 * u * (1 - u) < C := by
    have hid : u * ((1 - p1) ^ 2 + 2 * (1 - p0) * (1 - p2)) +
        (1 - u) * (p1 ^ 2 + 2 * p0 * p2) -
        (u * (1 - p1) ^ 2 + (1 - u) * p1 ^ 2 + 2 * u * (1 - u)) =
        2 * (u - p0) * (u - p2) := by ring
    linarith
  -- Clear denominator 2 * p1^2 > 0:
  have hmul : 2 * p1 ^ 2 * (u * (1 - p1) ^ 2 + (1 - u) * p1 ^ 2 + 2 * u * (1 - u) - C) < 0 := by
    have hpos : 0 < 2 * p1 ^ 2 := by positivity
    nlinarith
  have hpoly : 2 * p1 ^ 2 * (u * (1 - p1) ^ 2 + (1 - u) * p1 ^ 2 + 2 * u * (1 - u) - C) =
      2 * p1 ^ 4 - 4 * C * p1 ^ 2 + 3 * C * p1 - C ^ 2 := by
    dsimp [u]
    field_simp
    ring
  rw [hpoly] at hmul
  let z : ℝ := p1 - 1 / 2
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hfactor : 2 * p1 ^ 4 - 4 * C * p1 ^ 2 + 3 * C * p1 - C ^ 2 =
      (1 - C) * z + (3 - 4 * C) * z ^ 2 + 4 * z ^ 3 + 2 * z ^ 4 := by
    have hp1_eq : p1 = z + 1 / 2 := by dsimp [z]; ring
    rw [hp1_eq]
    have hC2 : C ^ 2 = C / 2 + 1 / 8 := by linarith
    linear_combination -hC2
  rw [hfactor] at hmul
  have h1C : 0 < 1 - C := by linarith
  have h3C : 0 < 3 - 4 * C := by linarith
  have hnonneg : 0 ≤ (1 - C) * z + (3 - 4 * C) * z ^ 2 + 4 * z ^ 3 + 2 * z ^ 4 := by
    positivity
  linarith

theorem bms2_three : bms2 3 = (1 + Real.sqrt 3) / 12 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by nlinarith
  let C : ℝ := (1 + Real.sqrt 3) / 4
  have hC_eq : 2 * C ^ 2 = C + 1 / 4 := by
    dsimp [C]; nlinarith
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC_lt : C < 3 / 4 := by dsimp [C]; linarith
  have hlower : ∀ p : Fin 3 → ℝ, IsBlurred2Coloring p →
      (1 + Real.sqrt 3) / 12 ≤ coloringValue 3 p := by
    intro p hp
    have h1 := symScore_le_coloringValue hp 1
    have h2 := symScore_le_coloringValue hp 2
    have h3 := symScore_le_coloringValue hp 3
    have e1a : color1Overlap 3 p 1 = (2 * p 0 * p 1) / 3 := by
      simp [color1Overlap, Fin.sum_univ_three]; ring
    have e1b : color2Overlap 3 p 1 = (2 * (1 - p 0) * (1 - p 1)) / 3 := by
      simp [color2Overlap, Fin.sum_univ_three]; ring
    have e3a : color1Overlap 3 p 3 = (2 * p 1 * p 2) / 3 := by
      simp [color1Overlap, Fin.sum_univ_three]; ring
    have e3b : color2Overlap 3 p 3 = (2 * (1 - p 1) * (1 - p 2)) / 3 := by
      simp [color2Overlap, Fin.sum_univ_three]; ring
    have e2a : color1Overlap 3 p 2 = (p 1 ^ 2 + 2 * p 0 * p 2) / 3 := by
      simp [color1Overlap, Fin.sum_univ_three]; ring
    have e2b : color2Overlap 3 p 2 = ((1 - p 1) ^ 2 + 2 * (1 - p 0) * (1 - p 2)) / 3 := by
      simp [color2Overlap, Fin.sum_univ_three]; ring
    by_contra hlt
    push Not at hlt
    have s1a : 2 * p 0 * p 1 < C := by
      have hm : color1Overlap 3 p 1 ≤ symScore 3 p 1 := le_max_left _ _
      dsimp [C]; linarith
    have s1b : 2 * (1 - p 0) * (1 - p 1) < C := by
      have hm : color2Overlap 3 p 1 ≤ symScore 3 p 1 := le_max_right _ _
      dsimp [C]; linarith
    have s3a : 2 * p 1 * p 2 < C := by
      have hm : color1Overlap 3 p 3 ≤ symScore 3 p 3 := le_max_left _ _
      dsimp [C]; linarith
    have s3b : 2 * (1 - p 1) * (1 - p 2) < C := by
      have hm : color2Overlap 3 p 3 ≤ symScore 3 p 3 := le_max_right _ _
      dsimp [C]; linarith
    have s2a : p 1 ^ 2 + 2 * p 0 * p 2 < C := by
      have hm : color1Overlap 3 p 2 ≤ symScore 3 p 2 := le_max_left _ _
      dsimp [C]; linarith
    have s2b : (1 - p 1) ^ 2 + 2 * (1 - p 0) * (1 - p 2) < C := by
      have hm : color2Overlap 3 p 2 ≤ symScore 3 p 2 := le_max_right _ _
      dsimp [C]; linarith
    by_cases hp1 : 1 / 2 ≤ p 1
    · exact n3_core_bound hC_eq hC_pos hC_lt hp1 s1a s3a s2a s2b
    · have hp1' : 1 / 2 ≤ 1 - p 1 := by linarith
      refine n3_core_bound hC_eq hC_pos hC_lt hp1' s1b s3b s2b ?_
      have : 1 - (1 - p 0) = p 0 := by ring
      have : 1 - (1 - p 1) = p 1 := by ring
      have : 1 - (1 - p 2) = p 2 := by ring
      linarith
  let p3 : Fin 3 → ℝ := ![(1 + Real.sqrt 3) / 4, 1 / 2, (3 - Real.sqrt 3) / 4]
  have hp3 : IsBlurred2Coloring p3 := by
    intro i; fin_cases i <;> constructor <;> dsimp [p3] <;> linarith
  refine bms2_eq_of_bounds hlower p3 hp3 ?_
  intro c
  by_cases hlt : c < 0
  · rw [symScore_eq_zero_of_lt p3 hlt]; linarith
  · by_cases hgt : 5 ≤ c
    · rw [symScore_eq_zero_of_gt p3 (by omega)]; linarith
    · interval_cases c
      · simp only [symScore, color1Overlap, color2Overlap, Fin.sum_univ_three, p3]
        apply max_le <;> norm_num <;> nlinarith
      · simp only [symScore, color1Overlap, color2Overlap, Fin.sum_univ_three, p3]
        apply max_le <;> norm_num <;> nlinarith
      · simp only [symScore, color1Overlap, color2Overlap, Fin.sum_univ_three, p3]
        apply max_le <;> norm_num <;> nlinarith
      · simp only [symScore, color1Overlap, color2Overlap, Fin.sum_univ_three, p3]
        apply max_le <;> norm_num <;> nlinarith
      · simp only [symScore, color1Overlap, color2Overlap, Fin.sum_univ_three, p3]
        apply max_le <;> norm_num <;> nlinarith

/-! ### Exact value `bms([4], 2) = 5 / 24` (first open case `n > 3` of Problem 8.2) -/

/-- Exact polynomial quantity `Q₃(x₁, x₄, s)` appearing in the algebraic identity for `n = 4`. -/
private noncomputable def Q3 (x1 x4 s : ℝ) : ℝ :=
  let D := x4 - x1
  let F := s ^ 2 - 2 * x1 ^ 2 - 2 * x4 ^ 2 + 2 * |s - x1| + 2 * |s - x4|
  let R := 1 / 3 + (s - x1 - x4) ^ 2 + 4 * x1 * x4 + 2 * s
  R - (1 + 3 * D) * (1 / 3 - F) - D ^ 2 - D / 3

private lemma Q3_nonneg {x1 x4 s : ℝ}
    (hx1_lo : -(1 / 2 : ℝ) ≤ x1) (hx14 : x1 ≤ x4) (hx4_hi : x4 ≤ 1 / 2) (hs : 0 ≤ s) :
    0 ≤ Q3 x1 x4 s := by
  by_cases h_sx4 : x4 ≤ s
  · -- Case 1: s ≥ x4 ≥ x1
    have habs1 : |s - x1| = s - x1 := abs_of_nonneg (by linarith)
    have habs4 : |s - x4| = s - x4 := abs_of_nonneg (by linarith)
    unfold Q3; rw [habs1, habs4]
    by_cases hx1_pos : 0 ≤ x1
    · -- Subcase 1a: 0 ≤ x1 ≤ x4 ≤ 1/2, s = x4 + t
      set D := x4 - x1
      set r := 1 / 2 - x4
      set t := s - x4
      have hD : 0 ≤ D := by dsimp [D]; linarith
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hid :
          1 / 3 + (s - x1 - x4) ^ 2 + 4 * x1 * x4 + 2 * s -
            (1 + 3 * (x4 - x1)) * (1 / 3 - (s ^ 2 - 2 * x1 ^ 2 - 2 * x4 ^ 2 + 2 * (s - x1) + 2 * (s - x4))) -
            (x4 - x1) ^ 2 - (x4 - x1) / 3 =
          ((124 / 3 : ℝ) * D * r * x1 + (32 / 3 : ℝ) * D * r ^ 2 + (77 / 3 : ℝ) * D * x1 ^ 2 +
            (88 / 3 : ℝ) * D ^ 2 * r + (106 / 3 : ℝ) * D ^ 2 * x1 + (47 / 3 : ℝ) * D ^ 3 +
            20 * r * x1 ^ 2 + 8 * r ^ 2 * x1 + 12 * x1 ^ 3) +
          t * (76 * D * r + 82 * D * x1 + 58 * D ^ 2 + 48 * r * x1 + 24 * r ^ 2 + 24 * x1 ^ 2) +
          t ^ 2 * (7 * D + 4 * r + 4 * x1) := by
        have hx4_eq : x4 = x1 + D := by dsimp [D]; ring
        have hs_eq : s = x1 + D + t := by dsimp [D, t]; ring
        have hr_eq : r = 1 / 2 - x1 - D := by dsimp [D, r]; ring
        rw [hx4_eq, hs_eq, hr_eq]; ring
      rw [hid]; positivity
    · by_cases hx4_pos : 0 ≤ x4
      · -- Subcase 1b: -1/2 ≤ x1 ≤ 0 ≤ x4 ≤ 1/2, s = x4 + t
        set a := -x1
        set b := 1 / 2 + x1
        set r := 1 / 2 - x4
        set t := s - x4
        have ha : 0 ≤ a := by dsimp [a]; linarith
        have hb : 0 ≤ b := by dsimp [b]; linarith
        have hr : 0 ≤ r := by dsimp [r]; linarith
        have ht : 0 ≤ t := by dsimp [t]; linarith
        have hid :
            1 / 3 + (s - x1 - x4) ^ 2 + 4 * x1 * x4 + 2 * s -
              (1 + 3 * (x4 - x1)) * (1 / 3 - (s ^ 2 - 2 * x1 ^ 2 - 2 * x4 ^ 2 + 2 * (s - x1) + 2 * (s - x4))) -
              (x4 - x1) ^ 2 - (x4 - x1) / 3 =
            (936 * a * b ^ 2 * r * x4 ^ 2 + 416 * a * b ^ 2 * r ^ 2 * x4 +
              (64 / 3 : ℝ) * a * b ^ 2 * r ^ 3 + (1408 / 3 : ℝ) * a * b ^ 2 * x4 ^ 3 +
              1264 * a ^ 2 * b * r * x4 ^ 2 + 720 * a ^ 2 * b * r ^ 2 * x4 +
              (320 / 3 : ℝ) * a ^ 2 * b * r ^ 3 + (1736 / 3 : ℝ) * a ^ 2 * b * x4 ^ 3 +
              (1256 / 3 : ℝ) * a ^ 3 * r * x4 ^ 2 + (736 / 3 : ℝ) * a ^ 3 * r ^ 2 * x4 +
              (112 / 3 : ℝ) * a ^ 3 * r ^ 3 + (560 / 3 : ℝ) * a ^ 3 * x4 ^ 3 +
              (704 / 3 : ℝ) * b ^ 3 * r * x4 ^ 2 + (256 / 3 : ℝ) * b ^ 3 * r ^ 2 * x4 +
              (376 / 3 : ℝ) * b ^ 3 * x4 ^ 3) +
            t * (26 * a * b + 26 * a * r + 46 * a * x4 + 20 * a ^ 2 + 12 * b * r +
              26 * b * x4 + 6 * b ^ 2 + 26 * r * x4 + 6 * r ^ 2 + 26 * x4 ^ 2) +
            t ^ 2 * (5 * a + 2 * b + 2 * r + 5 * x4) := by
          have hx1_eq : x1 = -a := by dsimp [a]; ring
          have hb_eq : b = 1 / 2 - a := by dsimp [a, b]; ring
          have hr_eq : r = 1 / 2 - x4 := rfl
          have hs_eq : s = x4 + t := by dsimp [t]; ring
          rw [hx1_eq, hb_eq, hr_eq, hs_eq]; ring
        rw [hid]; positivity
      · -- Subcase 1c: -1/2 ≤ x1 ≤ x4 ≤ 0 ≤ s
        set c := -x4
        set D := x4 - x1
        set r := 1 / 2 + x1
        have hc : 0 ≤ c := by dsimp [c]; linarith
        have hD : 0 ≤ D := by dsimp [D]; linarith
        have hr : 0 ≤ r := by dsimp [r]; linarith
        have hid :
            1 / 3 + (s - x1 - x4) ^ 2 + 4 * x1 * x4 + 2 * s -
              (1 + 3 * (x4 - x1)) * (1 / 3 - (s ^ 2 - 2 * x1 ^ 2 - 2 * x4 ^ 2 + 2 * (s - x1) + 2 * (s - x4))) -
              (x4 - x1) ^ 2 - (x4 - x1) / 3 =
            ((208 / 3 : ℝ) * D * c * r + (188 / 3 : ℝ) * D * c ^ 2 + (8 / 3 : ℝ) * D * r ^ 2 +
              (148 / 3 : ℝ) * D ^ 2 * c + (40 / 3 : ℝ) * D ^ 2 * r + (14 / 3 : ℝ) * D ^ 3 +
              16 * c * r ^ 2 + 40 * c ^ 2 * r + 24 * c ^ 3) +
            s * (84 * D * c + 76 * D * r + 52 * D ^ 2 + 56 * c * r + 32 * c ^ 2 + 24 * r ^ 2) +
            s ^ 2 * (7 * D + 4 * c + 4 * r) := by
          have hx4_eq : x4 = -c := by dsimp [c]; ring
          have hx1_eq : x1 = -c - D := by dsimp [c, D]; ring
          have hr_eq : r = 1 / 2 - c - D := by dsimp [c, D, r]; ring
          rw [hx4_eq, hx1_eq, hr_eq]; ring
        rw [hid]; positivity
  · -- Now s < x4
    by_cases h_x1s : x1 ≤ s
    · -- Case 2: x1 ≤ s < x4
      have habs1 : |s - x1| = s - x1 := abs_of_nonneg (by linarith)
      have habs4 : |s - x4| = x4 - s := by
        rw [abs_of_neg (by linarith)]; ring
      unfold Q3; rw [habs1, habs4]
      by_cases hx1_pos : 0 ≤ x1
      · -- Subcase 2a: 0 ≤ x1 ≤ s ≤ x4 ≤ 1/2
        set p := s - x1
        set q := x4 - s
        set r := 1 / 2 - x4
        have hp : 0 ≤ p := by dsimp [p]; linarith
        have hq : 0 ≤ q := by dsimp [q]; linarith
        have hr : 0 ≤ r := by dsimp [r]; linarith
        have hid :
            1 / 3 + (s - x1 - x4) ^ 2 + 4 * x1 * x4 + 2 * s -
              (1 + 3 * (x4 - x1)) * (1 / 3 - (s ^ 2 - 2 * x1 ^ 2 - 2 * x4 ^ 2 + 2 * (s - x1) + 2 * (x4 - s))) -
              (x4 - x1) ^ 2 - (x4 - x1) / 3 =
            (116 / 3 : ℝ) * p * q * r + (134 / 3 : ℝ) * p * q * x1 + 18 * p * q ^ 2 +
              (124 / 3 : ℝ) * p * r * x1 + (32 / 3 : ℝ) * p * r ^ 2 + (77 / 3 : ℝ) * p * x1 ^ 2 +
              29 * p ^ 2 * q + (88 / 3 : ℝ) * p ^ 2 * r + (106 / 3 : ℝ) * p ^ 2 * x1 +
              (47 / 3 : ℝ) * p ^ 3 + (76 / 3 : ℝ) * q * r * x1 + (8 / 3 : ℝ) * q * r ^ 2 +
              (53 / 3 : ℝ) * q * x1 ^ 2 + (40 / 3 : ℝ) * q ^ 2 * r + (40 / 3 : ℝ) * q ^ 2 * x1 +
              (14 / 3 : ℝ) * q ^ 3 + 20 * r * x1 ^ 2 + 8 * r ^ 2 * x1 + 12 * x1 ^ 3 := by
          have hs_eq : s = x1 + p := by dsimp [p]; ring
          have hx4_eq : x4 = x1 + p + q := by dsimp [p, q]; ring
          have hr_eq : r = 1 / 2 - x1 - p - q := by dsimp [p, q, r]; ring
          rw [hs_eq, hx4_eq, hr_eq]; ring
        rw [hid]; positivity
      · -- Subcase 2b: -1/2 ≤ x1 ≤ 0 ≤ s ≤ x4 ≤ 1/2
        set a := -x1
        set b := 1 / 2 + x1
        set q := x4 - s
        set r := 1 / 2 - x4
        have ha : 0 ≤ a := by dsimp [a]; linarith
        have hb : 0 ≤ b := by dsimp [b]; linarith
        have hq : 0 ≤ q := by dsimp [q]; linarith
        have hr : 0 ≤ r := by dsimp [r]; linarith
        have hid :
            1 / 3 + (s - x1 - x4) ^ 2 + 4 * x1 * x4 + 2 * s -
              (1 + 3 * (x4 - x1)) * (1 / 3 - (s ^ 2 - 2 * x1 ^ 2 - 2 * x4 ^ 2 + 2 * (s - x1) + 2 * (x4 - s))) -
              (x4 - x1) ^ 2 - (x4 - x1) / 3 =
            1280 * a * b ^ 2 * q * r * s + 192 * a * b ^ 2 * q * r ^ 2 +
              896 * a * b ^ 2 * q * s ^ 2 + 464 * a * b ^ 2 * q ^ 2 * r +
              576 * a * b ^ 2 * q ^ 2 * s + (448 / 3 : ℝ) * a * b ^ 2 * q ^ 3 +
              936 * a * b ^ 2 * r * s ^ 2 + 416 * a * b ^ 2 * r ^ 2 * s +
              (64 / 3 : ℝ) * a * b ^ 2 * r ^ 3 + (1408 / 3 : ℝ) * a * b ^ 2 * s ^ 3 +
              1824 * a ^ 2 * b * q * r * s + 464 * a ^ 2 * b * q * r ^ 2 +
              1144 * a ^ 2 * b * q * s ^ 2 + 704 * a ^ 2 * b * q ^ 2 * r +
              768 * a ^ 2 * b * q ^ 2 * s + (608 / 3 : ℝ) * a ^ 2 * b * q ^ 3 +
              1264 * a ^ 2 * b * r * s ^ 2 + 720 * a ^ 2 * b * r ^ 2 * s +
              (320 / 3 : ℝ) * a ^ 2 * b * r ^ 3 + (1736 / 3 : ℝ) * a ^ 2 * b * s ^ 3 +
              (1696 / 3 : ℝ) * a ^ 3 * q * r * s + (448 / 3 : ℝ) * a ^ 3 * q * r ^ 2 +
              336 * a ^ 3 * q * s ^ 2 + (608 / 3 : ℝ) * a ^ 3 * q ^ 2 * r +
              192 * a ^ 3 * q ^ 2 * s + (128 / 3 : ℝ) * a ^ 3 * q ^ 3 +
              (1256 / 3 : ℝ) * a ^ 3 * r * s ^ 2 + (736 / 3 : ℝ) * a ^ 3 * r ^ 2 * s +
              (112 / 3 : ℝ) * a ^ 3 * r ^ 3 + (560 / 3 : ℝ) * a ^ 3 * s ^ 3 +
              (928 / 3 : ℝ) * b ^ 3 * q * r * s + (64 / 3 : ℝ) * b ^ 3 * q * r ^ 2 +
              232 * b ^ 3 * q * s ^ 2 + (320 / 3 : ℝ) * b ^ 3 * q ^ 2 * r +
              144 * b ^ 3 * q ^ 2 * s + (112 / 3 : ℝ) * b ^ 3 * q ^ 3 +
              (704 / 3 : ℝ) * b ^ 3 * r * s ^ 2 + (256 / 3 : ℝ) * b ^ 3 * r ^ 2 * s +
              (376 / 3 : ℝ) * b ^ 3 * s ^ 3 := by
          have hx1_eq : x1 = -a := by dsimp [a]; ring
          have hb_eq : b = 1 / 2 - a := by dsimp [a, b]; ring
          have hx4_eq : x4 = s + q := by dsimp [q]; ring
          have hr_eq : r = 1 / 2 - s - q := by dsimp [q, r]; ring
          rw [hx1_eq, hb_eq, hx4_eq, hr_eq]; ring
        rw [hid]; positivity
    · -- Case 3: 0 ≤ s < x1 ≤ x4 ≤ 1/2
      have habs1 : |s - x1| = x1 - s := by
        rw [abs_of_neg (by linarith)]; ring
      have habs4 : |s - x4| = x4 - s := by
        rw [abs_of_neg (by linarith)]; ring
      unfold Q3; rw [habs1, habs4]
      set a := x1 - s
      set D := x4 - x1
      set r := 1 / 2 - x4
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hD : 0 ≤ D := by dsimp [D]; linarith
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have hid :
          1 / 3 + (s - x1 - x4) ^ 2 + 4 * x1 * x4 + 2 * s -
            (1 + 3 * (x4 - x1)) * (1 / 3 - (s ^ 2 - 2 * x1 ^ 2 - 2 * x4 ^ 2 + 2 * (x1 - s) + 2 * (x4 - s))) -
            (x4 - x1) ^ 2 - (x4 - x1) / 3 =
          (208 / 3 : ℝ) * D * a * r + (220 / 3 : ℝ) * D * a * s + (188 / 3 : ℝ) * D * a ^ 2 +
            (76 / 3 : ℝ) * D * r * s + (8 / 3 : ℝ) * D * r ^ 2 + (53 / 3 : ℝ) * D * s ^ 2 +
            (148 / 3 : ℝ) * D ^ 2 * a + (40 / 3 : ℝ) * D ^ 2 * r + (40 / 3 : ℝ) * D ^ 2 * s +
            (14 / 3 : ℝ) * D ^ 3 + 56 * a * r * s + 16 * a * r ^ 2 + 44 * a * s ^ 2 +
            40 * a ^ 2 * r + 56 * a ^ 2 * s + 24 * a ^ 3 + 20 * r * s ^ 2 +
            8 * r ^ 2 * s + 12 * s ^ 3 := by
        have hx1_eq : x1 = s + a := by dsimp [a]; ring
        have hx4_eq : x4 = s + a + D := by dsimp [a, D]; ring
        have hr_eq : r = 1 / 2 - s - a - D := by dsimp [a, D, r]; ring
        rw [hx1_eq, hx4_eq, hr_eq]; ring
      rw [hid]; positivity

private lemma n4_ordered_lower {x1 x2 x3 x4 : ℝ}
    (hx1_lo : -(1 / 2 : ℝ) ≤ x1) (hx14 : x1 ≤ x4) (hx4_hi : x4 ≤ 1 / 2)
    (hs : 0 ≤ x1 + x2 + x3 + x4) :
    5 / 6 ≤ max
      (max (3 / 4 + x2 ^ 2 + 2 * x1 * x3 + |x1 + x2 + x3|)
           (3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4|))
      (1 + 2 * x1 * x4 + 2 * x2 * x3 + |x1 + x2 + x3 + x4|) := by
  let s := x1 + x2 + x3 + x4
  let d := x2 - x3
  let D := x4 - x1
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hQ : 0 ≤ Q3 x1 x4 s := Q3_nonneg hx1_lo hx14 hx4_hi hs
  let M4 := 3 / 4 + x2 ^ 2 + 2 * x1 * x3 + |x1 + x2 + x3|
  let M6 := 3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4|
  let M5 := 1 + 2 * x1 * x4 + 2 * x2 * x3 + |x1 + x2 + x3 + x4|
  have hu_eq : |x1 + x2 + x3| = |s - x4| := by congr 1; dsimp [s]; ring
  have hv_eq : |x2 + x3 + x4| = |s - x1| := by congr 1; dsimp [s]; ring
  have hs_abs : |x1 + x2 + x3 + x4| = s := abs_of_nonneg hs
  have hmaster :
      (1 + 3 * D) * (2 * (M4 + M6 - 5 / 3)) + 2 * (M5 - 5 / 6) =
      (D / 3) * (3 * (d + D) + 1) ^ 2 + Q3 x1 x4 s := by
    dsimp [M4, M6, M5, Q3]
    rw [hu_eq, hv_eq, hs_abs]
    dsimp [s, d, D]
    ring
  have hcomb : 0 ≤ (1 + 3 * D) * (2 * (M4 + M6 - 5 / 3)) + 2 * (M5 - 5 / 6) := by
    rw [hmaster]
    have hsq : 0 ≤ (D / 3) * (3 * (d + D) + 1) ^ 2 := by positivity
    linarith
  by_contra hlt
  push Not at hlt
  have hlt' := max_lt_iff.mp hlt
  have hM5 : M5 < 5 / 6 := hlt'.2
  have hM4 : M4 < 5 / 6 := (max_lt_iff.mp hlt'.1).1
  have hM6 : M6 < 5 / 6 := (max_lt_iff.mp hlt'.1).2
  have h1D : 0 < 1 + 3 * D := by linarith
  nlinarith

private lemma n4_general_lower {x1 x2 x3 x4 : ℝ}
    (hx1 : -(1 / 2 : ℝ) ≤ x1 ∧ x1 ≤ 1 / 2)
    (hx4 : -(1 / 2 : ℝ) ≤ x4 ∧ x4 ≤ 1 / 2) :
    5 / 6 ≤ max
      (max (3 / 4 + x2 ^ 2 + 2 * x1 * x3 + |x1 + x2 + x3|)
           (3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4|))
      (1 + 2 * x1 * x4 + 2 * x2 * x3 + |x1 + x2 + x3 + x4|) := by
  by_cases hs : 0 ≤ x1 + x2 + x3 + x4
  · by_cases h14 : x1 ≤ x4
    · exact n4_ordered_lower hx1.1 h14 hx4.2 hs
    · have h := n4_ordered_lower (x1 := x4) (x2 := x3) (x3 := x2) (x4 := x1)
        hx4.1 (by linarith) hx1.2 (by linarith)
      have e1 : 3 / 4 + x3 ^ 2 + 2 * x4 * x2 + |x4 + x3 + x2| =
          3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4| := by congr 1; ring; congr 1; ring
      have e2 : 3 / 4 + x2 ^ 2 + 2 * x3 * x1 + |x3 + x2 + x1| =
          3 / 4 + x2 ^ 2 + 2 * x1 * x3 + |x1 + x2 + x3| := by congr 1; ring; congr 1; ring
      have e3 : 1 + 2 * x4 * x1 + 2 * x3 * x2 + |x4 + x3 + x2 + x1| =
          1 + 2 * x1 * x4 + 2 * x2 * x3 + |x1 + x2 + x3 + x4| := by congr 1; ring; congr 1; ring
      rw [e1, e2, e3, max_comm (3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4|)] at h
      exact h
  · -- Negate all four coordinates so the sum becomes nonnegative:
    have hs' : 0 ≤ (-x1) + (-x2) + (-x3) + (-x4) := by linarith
    have hneg : 5 / 6 ≤ max
        (max (3 / 4 + (-x2) ^ 2 + 2 * (-x1) * (-x3) + |(-x1) + (-x2) + (-x3)|)
             (3 / 4 + (-x3) ^ 2 + 2 * (-x2) * (-x4) + |(-x2) + (-x3) + (-x4)|))
        (1 + 2 * (-x1) * (-x4) + 2 * (-x2) * (-x3) + |(-x1) + (-x2) + (-x3) + (-x4)|) := by
      by_cases h14 : -x1 ≤ -x4
      · exact n4_ordered_lower (by linarith) h14 (by linarith) hs'
      · have h := n4_ordered_lower (x1 := -x4) (x2 := -x3) (x3 := -x2) (x4 := -x1)
          (by linarith) (by linarith) (by linarith) (by linarith)
        have e1 : 3 / 4 + (-x3) ^ 2 + 2 * (-x4) * (-x2) + |(-x4) + (-x3) + (-x2)| =
            3 / 4 + (-x3) ^ 2 + 2 * (-x2) * (-x4) + |(-x2) + (-x3) + (-x4)| := by
          congr 1; ring; congr 1; ring
        have e2 : 3 / 4 + (-x2) ^ 2 + 2 * (-x3) * (-x1) + |(-x3) + (-x2) + (-x1)| =
            3 / 4 + (-x2) ^ 2 + 2 * (-x1) * (-x3) + |(-x1) + (-x2) + (-x3)| := by
          congr 1; ring; congr 1; ring
        have e3 : 1 + 2 * (-x4) * (-x1) + 2 * (-x3) * (-x2) + |(-x4) + (-x3) + (-x2) + (-x1)| =
            1 + 2 * (-x1) * (-x4) + 2 * (-x2) * (-x3) + |(-x1) + (-x2) + (-x3) + (-x4)| := by
          congr 1; ring; congr 1; ring
        rw [e1, e2, e3, max_comm (3 / 4 + (-x3) ^ 2 + 2 * (-x2) * (-x4) + |(-x2) + (-x3) + (-x4)|)] at h
        exact h
    have a1 : |(-x1) + (-x2) + (-x3)| = |x1 + x2 + x3| := by
      rw [show (-x1) + (-x2) + (-x3) = -(x1 + x2 + x3) by ring, abs_neg]
    have a2 : |(-x2) + (-x3) + (-x4)| = |x2 + x3 + x4| := by
      rw [show (-x2) + (-x3) + (-x4) = -(x2 + x3 + x4) by ring, abs_neg]
    have a3 : |(-x1) + (-x2) + (-x3) + (-x4)| = |x1 + x2 + x3 + x4| := by
      rw [show (-x1) + (-x2) + (-x3) + (-x4) = -(x1 + x2 + x3 + x4) by ring, abs_neg]
    rw [a1, a2, a3] at hneg
    convert hneg using 3 <;> ring

theorem bms2_four : bms2 4 = 5 / 24 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith
  have hlower : ∀ p : Fin 4 → ℝ, IsBlurred2Coloring p → (5 / 24 : ℝ) ≤ coloringValue 4 p := by
    intro p hp
    let x1 := p 0 - 1 / 2
    let x2 := p 1 - 1 / 2
    let x3 := p 2 - 1 / 2
    let x4 := p 3 - 1 / 2
    have hx1 : -(1 / 2 : ℝ) ≤ x1 ∧ x1 ≤ 1 / 2 := by
      have := hp 0; constructor <;> dsimp [x1] <;> linarith
    have hx4 : -(1 / 2 : ℝ) ≤ x4 ∧ x4 ≤ 1 / 2 := by
      have := hp 3; constructor <;> dsimp [x4] <;> linarith
    have hgen := n4_general_lower (x2 := x2) (x3 := x3) hx1 hx4
    have h2 := symScore_le_coloringValue hp 2
    have h3 := symScore_le_coloringValue hp 3
    have h4 := symScore_le_coloringValue hp 4
    have e2a : color1Overlap 4 p 2 = (3 / 4 + x2 ^ 2 + 2 * x1 * x3 + (x1 + x2 + x3)) / 4 := by
      simp [color1Overlap, Fin.sum_univ_four]; dsimp [x1, x2, x3]; ring
    have e2b : color2Overlap 4 p 2 = (3 / 4 + x2 ^ 2 + 2 * x1 * x3 - (x1 + x2 + x3)) / 4 := by
      simp [color2Overlap, Fin.sum_univ_four]; dsimp [x1, x2, x3]; ring
    have e4a : color1Overlap 4 p 4 = (3 / 4 + x3 ^ 2 + 2 * x2 * x4 + (x2 + x3 + x4)) / 4 := by
      simp [color1Overlap, Fin.sum_univ_four]; dsimp [x2, x3, x4]; ring
    have e4b : color2Overlap 4 p 4 = (3 / 4 + x3 ^ 2 + 2 * x2 * x4 - (x2 + x3 + x4)) / 4 := by
      simp [color2Overlap, Fin.sum_univ_four]; dsimp [x2, x3, x4]; ring
    have e3a : color1Overlap 4 p 3 = (1 + 2 * x1 * x4 + 2 * x2 * x3 + (x1 + x2 + x3 + x4)) / 4 := by
      simp [color1Overlap, Fin.sum_univ_four]; dsimp [x1, x2, x3, x4]; ring
    have e3b : color2Overlap 4 p 3 = (1 + 2 * x1 * x4 + 2 * x2 * x3 - (x1 + x2 + x3 + x4)) / 4 := by
      simp [color2Overlap, Fin.sum_univ_four]; dsimp [x1, x2, x3, x4]; ring
    have m2 : (3 / 4 + x2 ^ 2 + 2 * x1 * x3 + |x1 + x2 + x3|) / 4 ≤ symScore 4 p 2 := by
      unfold symScore; rw [e2a, e2b]
      rcases le_total 0 (x1 + x2 + x3) with h | h
      · rw [abs_of_nonneg h]; exact le_max_left _ _
      · rw [abs_of_nonpos h]; exact le_trans (by linarith) (le_max_right _ _)
    have m4 : (3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4|) / 4 ≤ symScore 4 p 4 := by
      unfold symScore; rw [e4a, e4b]
      rcases le_total 0 (x2 + x3 + x4) with h | h
      · rw [abs_of_nonneg h]; exact le_max_left _ _
      · rw [abs_of_nonpos h]; exact le_trans (by linarith) (le_max_right _ _)
    have m3 : (1 + 2 * x1 * x4 + 2 * x2 * x3 + |x1 + x2 + x3 + x4|) / 4 ≤ symScore 4 p 3 := by
      unfold symScore; rw [e3a, e3b]
      rcases le_total 0 (x1 + x2 + x3 + x4) with h | h
      · rw [abs_of_nonneg h]; exact le_max_left _ _
      · rw [abs_of_nonpos h]; exact le_trans (by linarith) (le_max_right _ _)
    by_contra hlt
    push Not at hlt
    have c1 : 3 / 4 + x2 ^ 2 + 2 * x1 * x3 + |x1 + x2 + x3| < 5 / 6 := by linarith
    have c2 : 3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4| < 5 / 6 := by linarith
    have c3 : 1 + 2 * x1 * x4 + 2 * x2 * x3 + |x1 + x2 + x3 + x4| < 5 / 6 := by linarith
    have cmax : max (max (3 / 4 + x2 ^ 2 + 2 * x1 * x3 + |x1 + x2 + x3|)
                         (3 / 4 + x3 ^ 2 + 2 * x2 * x4 + |x2 + x3 + x4|))
                    (1 + 2 * x1 * x4 + 2 * x2 * x3 + |x1 + x2 + x3 + x4|) < 5 / 6 :=
      max_lt (max_lt c1 c2) c3
    linarith
  let p4 : Fin 4 → ℝ := ![1 / 2, 1 / 2 + Real.sqrt 3 / 6, 1 / 2 - Real.sqrt 3 / 6, 1 / 2]
  have hp4 : IsBlurred2Coloring p4 := by
    intro i; fin_cases i <;> constructor <;> dsimp [p4] <;> linarith
  refine bms2_eq_of_bounds hlower p4 hp4 ?_
  intro c
  by_cases hlt : c < 0
  · rw [symScore_eq_zero_of_lt p4 hlt]; norm_num
  · by_cases hgt : 7 ≤ c
    · rw [symScore_eq_zero_of_gt p4 (by omega)]; norm_num
    · interval_cases c <;>
      · simp only [symScore, color1Overlap, color2Overlap, Fin.sum_univ_four, p4]
        apply max_le <;> norm_num <;> nlinarith

/-! ### Sharp rational upper bound `bms([8], 2) ≤ 1331 / 6400 < 5 / 24 = bms([4], 2)` -/

theorem bms2_eight_le : bms2 8 ≤ 1331 / 6400 := by
  let p8 : Fin 8 → ℝ :=
    ![507 / 1000, 493 / 1000, 819 / 1000, 758 / 1000,
      242 / 1000, 181 / 1000, 507 / 1000, 493 / 1000]
  have hp8 : IsBlurred2Coloring p8 := by
    intro i; fin_cases i <;> norm_num [p8]
  refine bms2_le_of_witness hp8 ?_ coloringValue_nonneg
  intro c
  by_cases hlt : c < 0
  · rw [symScore_eq_zero_of_lt p8 hlt]; norm_num
  · by_cases hgt : 15 ≤ c
    · rw [symScore_eq_zero_of_gt p8 (by omega)]; norm_num
    · interval_cases c <;>
      · simp only [symScore, color1Overlap, color2Overlap, Fin.sum_univ_eight, p8]
        apply max_le <;> norm_num

theorem bms2_eight_lt_four : bms2 8 < bms2 4 := by
  rw [bms2_four]
  exact lt_of_le_of_lt bms2_eight_le (by norm_num)

end ARXM30065
