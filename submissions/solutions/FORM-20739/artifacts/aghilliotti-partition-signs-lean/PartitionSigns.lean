import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace PartitionSigns
open Finset
open scoped BigOperators
noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def E (v : ℝ) (j : ℕ) : ℝ := 3 * (v / 3) ^ j / (1 - (v / 3) ^ (2 * j))
def H (v : ℝ) : ℝ := 3 * (v / 3) ^ 3 / (1 - (v / 3) ^ 2)

lemma odd_divisor {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : Odd d := by
  rcases hd with ⟨r, rfl⟩
  rw [Nat.odd_iff, Nat.mul_mod] at hm
  rw [Nat.odd_iff]
  have h₁ : d % 2 < 2 := Nat.mod_lt _ (by decide)
  have h₂ : r % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : d % 2 <;> interval_cases h' : r % 2 <;> simp_all

lemma quotient_odd {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : Odd (m / d) :=
  odd_divisor hm (Nat.div_dvd_of_dvd hd)

lemma individual_bound {d k : ℕ} {v y : ℝ} (hd : 3 ≤ d) (hk : 0 < k)
    (hv : 0 ≤ v) (hy : |y| ≤ v / d) : d * |y| ^ k ≤ 3 * (v / 3) ^ k := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdiv := div_nonneg hv hdpos.le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  calc
    _ ≤ (d : ℝ) * (v / d) ^ (l + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy _) hdpos.le
    _ = v * (v / d) ^ l := by rw [pow_succ]; field_simp
    _ ≤ v * (v / 3) ^ l := by
      apply mul_le_mul_of_nonneg_left _ hv
      apply pow_le_pow_left₀ hdiv
      apply div_le_div_of_nonneg_left hv (by norm_num)
      exact_mod_cast hd
    _ = _ := by rw [pow_succ]; ring

lemma divisor_tail (m j start : ℕ) (y : ℕ → ℝ) (S : Finset ℕ) (v : ℝ)
    (hm : Odd m) (hj : 0 < j) (hv : 0 ≤ v) (hv3 : v < 3)
    (hs : ∀ d ∈ S, d ∣ m ∧ 3 ≤ d ∧ 2 * start + 1 ≤ m / d ∧ |y d| ≤ v / d) :
    ∑ d ∈ S, (d : ℝ) * |y d| ^ (j * (m / d)) ≤
      3 * (v / 3) ^ (j * (2 * start + 1)) / (1 - (v / 3) ^ (2 * j)) := by
  let b := v / 3
  let e (d : ℕ) := (m / d - 1) / 2 - start
  have e_formula (d : ℕ) (hd : d ∈ S) : m / d = 2 * e d + (2 * start + 1) := by
    have ht := (hs d hd).2.2.1
    have ho := (Nat.odd_iff.mp (quotient_odd hm (hs d hd).1))
    dsimp [e]
    omega
  have hinj : Set.InjOn e (S : Set ℕ) := by
    intro x hx z hz he
    have hf := e_formula x hx
    have hg := e_formula z hz
    have hd : m / x = m / z := by omega
    obtain ⟨k, hk⟩ := hm
    have hm0 : m ≠ 0 := by omega
    rw [← Nat.div_div_self (hs x hx).1 hm0, ← Nat.div_div_self (hs z hz).1 hm0, hd]
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hc0 : 0 ≤ b ^ (2 * j) := by positivity
  have hc1 : b ^ (2 * j) < 1 := pow_lt_one₀ hb0 hb1 (by omega)
  have hseries : ∑ k ∈ S.image e, (b ^ (2 * j)) ^ k ≤ (1 - b ^ (2 * j))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hc0 hc1]
    exact Summable.sum_le_tsum (S.image e) (fun _ _ => by positivity)
      (summable_geometric_of_lt_one hc0 hc1)
  calc
    ∑ d ∈ S, (d : ℝ) * |y d| ^ (j * (m / d)) ≤
        ∑ d ∈ S, 3 * b ^ (j * (m / d)) := by
      apply sum_le_sum
      intro d hd
      exact individual_bound (hs d hd).2.1
        (Nat.mul_pos hj (by have := (hs d hd).2.2.1; omega))
        hv (hs d hd).2.2.2
    _ = (3 * b ^ (j * (2 * start + 1))) * (∑ k ∈ S.image e, (b ^ (2 * j)) ^ k) := by
      rw [mul_sum, sum_image hinj]
      apply sum_congr rfl
      intro d hd
      rw [e_formula d hd, Nat.mul_add, pow_add, ← pow_mul]
      rw [show (2 * j) * e d = j * (2 * e d) by ring]
      ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hseries (by positivity)


def base (s : ℕ) : ℝ := 2 ^ (2 ^ (s - 1) : ℕ)
def sigma (m : ℕ) : ℝ := ∑ d ∈ m.divisors, (d : ℝ)
def prevLevels (s : ℕ) : Finset ℕ := Ico 1 s

def higherSum (y : ℕ → ℕ → ℝ) (m s t : ℕ) : ℝ :=
  (∑ d ∈ m.divisors, (d : ℝ) * (y t d) ^ (2 ^ (s - t) * (m / d))) / (2 ^ (s - t) : ℝ)

def properSum (y : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.properDivisors, (d : ℝ) * (y d) ^ (m / d)

def Recurrence (y : ℕ → ℕ → ℝ) : Prop :=
  ∀ s m : ℕ, 1 ≤ s → Odd m →
    (m : ℝ) * y s m =
      2 * sigma m / (base s) ^ m +
      (∑ t ∈ prevLevels s, higherSum y m s t) - properSum (y s) m

lemma proper_mem {m d : ℕ} (hd : d ∈ m.properDivisors) :
    d ∣ m ∧ d < m := Nat.mem_properDivisors.mp hd

lemma odd_pos {m : ℕ} (hm : Odd m) : 0 < m := by
  obtain ⟨k, hk⟩ := hm
  omega

lemma divisor_ge_three {m d : ℕ} (hm : Odd m) (h : d ∣ m) (hd : d ≠ 1) :
    3 ≤ d := by
  rw [Nat.odd_iff] at hm
  have h' := Nat.odd_iff.mp (odd_divisor (Nat.odd_iff.mpr hm) h)
  omega

lemma quotient_ge_three {m d : ℕ} (hm : Odd m) (hdvd : d ∣ m) (hd : d < m) :
    3 ≤ m / d := by
  obtain ⟨k, hk⟩ := quotient_odd hm hdvd
  have hmul := Nat.div_mul_cancel hdvd
  by_contra! h
  have : m / d = 1 := by omega
  rw [this, one_mul] at hmul
  omega

lemma pow_even_j {s t m : ℕ} (hts : t < s) : Even (2 ^ (s - t) * m) := by
  have hpos : 0 < s - t := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk, pow_succ]
  use 2 ^ k * m
  ring

lemma higher_nonneg (y : ℕ → ℕ → ℝ) {s t m : ℕ} (hts : t < s) :
    0 ≤ higherSum y m s t := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro d hd
  exact mul_nonneg (by positivity) ((pow_even_j hts).pow_nonneg _)

lemma split_proper (y : ℕ → ℝ) {m : ℕ} (hm : 1 < m) :
    properSum y m =
      (∑ d ∈ (m.properDivisors.erase 1), (d : ℝ) * (y d) ^ (m / d)) + (y 1) ^ m := by
  unfold properSum
  have hmem : 1 ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hm⟩
  simpa using (sum_erase_add m.properDivisors (fun d => (d : ℝ) * (y d) ^ (m / d)) hmem).symm

lemma proper_bounds (y : ℕ → ℝ) {m : ℕ} (hm : Odd m) (hm' : 1 < m)
    {v : ℝ} (hv : 0 ≤ v) (hv3 : v < 3)
    (hprev : ∀ d, 3 ≤ d → d < m → Odd d → 0 < y d ∧ (d : ℝ) * y d ≤ v) :
    (y 1)^m ≤ properSum y m ∧ properSum y m ≤ (y 1)^m + H v := by
  have hdiv (d : ℕ) (hd : d ∈ m.properDivisors.erase 1) :
      d ∣ m ∧ d < m ∧ 3 ≤ d ∧ 3 ≤ m / d := by
    obtain ⟨hne, hp⟩ := mem_erase.mp hd
    obtain ⟨hv, hl⟩ := proper_mem hp
    exact ⟨hv, hl, divisor_ge_three hm hv hne, quotient_ge_three hm hv hl⟩
  have hpos (d : ℕ) (hd : d ∈ m.properDivisors.erase 1) : 0 < y d :=
    (hprev d (hdiv d hd).2.2.1 (hdiv d hd).2.1 (odd_divisor hm (hdiv d hd).1)).1
  have hsum := divisor_tail m 1 1 y (m.properDivisors.erase 1) v hm one_pos hv hv3 ?_
  · unfold H
    simp only [one_mul, Nat.reduceMul, Nat.reduceAdd] at hsum
    rw [split_proper y hm']
    have hnn : 0 ≤ ∑ d ∈ m.properDivisors.erase 1, (d : ℝ) * y d ^ (m / d) := by
      exact sum_nonneg (fun d hd => mul_nonneg (by positivity) (pow_nonneg (hpos d hd).le _))
    have h' : (∑ d ∈ m.properDivisors.erase 1, (d : ℝ) * y d ^ (m / d)) ≤
        3 * (v / 3) ^ 3 / (1 - (v / 3) ^ 2) := by
      refine le_trans ?_ hsum
      apply le_of_eq
      apply sum_congr rfl
      intro d hd
      rw [abs_of_pos (hpos d hd)]
    constructor <;> linarith
  · intro d hd
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hdiv d hd
    refine ⟨h₁, h₃, by simpa using h₄, ?_⟩
    have hh := hprev d h₃ h₂ (odd_divisor hm h₁)
    rw [abs_of_pos hh.1, le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast (show 0 < d by omega)),
      mul_comm]
    exact hh.2

lemma proper_nontriv_empty (m : ℕ) (hm : m = 3 ∨ m = 5 ∨ m = 7) :
    m.properDivisors.erase 1 = ∅ := by
  rcases hm with rfl | rfl | rfl <;> decide

lemma higher_upper (y : ℕ → ℕ → ℝ) {s t m : ℕ} (_ht : t < s)
    (hm : Odd m) (hm3 : 3 ≤ m)
    {q v : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hy : |y t 1| ≤ q)
    (hv : 0 ≤ v) (hv3 : v < 3)
    (hprev : ∀ d, Odd d → 3 ≤ d → |y t d| ≤ v / d) :
    higherSum y m s t ≤
      (q ^ (3 * 2 ^ (s - t)) + E v (2 ^ (s - t))) / (2 ^ (s - t) : ℝ) := by
  have hm0 : m ≠ 0 := (odd_pos hm).ne'
  let j : ℕ := 2 ^ (s - t)
  have hj : 0 < j := by dsimp [j]; positivity
  have hmem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm0
  unfold higherSum
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_erase_add m.divisors _ hmem, Nat.div_one, Nat.cast_one, one_mul]
  have h1 : (y t 1) ^ (j * m) ≤ q ^ (3 * j) := by
    calc
      _ ≤ |y t 1| ^ (j * m) := by rw [← abs_pow]; exact le_abs_self _
      _ ≤ q ^ (j * m) := pow_le_pow_left₀ (abs_nonneg _) hy _
      _ ≤ q ^ (3 * j) := by
        apply pow_le_pow_of_le_one hq hq1
        rw [mul_comm 3 j]
        exact Nat.mul_le_mul_left _ hm3
  have hx := divisor_tail m j 0 (y t) (m.divisors.erase 1) v hm hj hv hv3 ?_
  · unfold E
    simp only [Nat.mul_zero, zero_add, Nat.mul_one] at hx
    have hs : (∑ d ∈ m.divisors.erase 1, (d : ℝ) * (y t d) ^ (j * (m / d))) ≤
        3 * (v / 3) ^ j / (1 - (v / 3) ^ (2 * j)) := by
      refine le_trans (sum_le_sum fun d hd => ?_) hx
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← abs_pow]
      exact le_abs_self _
    change (∑ d ∈ m.divisors.erase 1, (d : ℝ) * (y t d) ^ (j * (m / d))) +
      (y t 1) ^ (j * m) ≤ q ^ (3 * j) + 3 * (v / 3) ^ j / (1 - (v / 3) ^ (2 * j))
    linarith
  · intro d hd
    obtain ⟨hn, hmem⟩ := mem_erase.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hmem
    exact ⟨hdiv, divisor_ge_three hm hdiv hn, by
      obtain ⟨k, hk⟩ := quotient_odd hm hdiv
      omega, hprev d (odd_divisor hm hdiv) (divisor_ge_three hm hdiv hn)⟩


def qTotal (Q : ℕ → ℝ) (s : ℕ) : ℝ :=
  2 / base s + ∑ t ∈ prevLevels s, (Q t) ^ (2 ^ (s - t)) / (2 ^ (s - t) : ℝ)

def vTotal (Q V : ℕ → ℝ) (s : ℕ) : ℝ :=
  18 / (base s) ^ 3 + ∑ t ∈ prevLevels s,
    ((Q t)^ (3 * 2 ^ (s-t)) + E (V t) (2 ^ (s-t))) / (2 ^ (s-t) : ℝ)

lemma higher_lower (y : ℕ → ℕ → ℝ) {s m : ℕ} (hs : 3 ≤ s) (hm : Odd m)
    (h1 : y 1 1 = 1) (h2 : y 2 1 = 1) :
    6 / (2 ^ s : ℝ) ≤ ∑ t ∈ prevLevels s, higherSum y m s t := by
  have h0 : m ≠ 0 := (odd_pos hm).ne'
  have hl (t : ℕ) (ht : t < s) (ht1 : y t 1 = 1) :
      1 / (2 ^ (s-t) : ℝ) ≤ higherSum y m s t := by
    unfold higherSum
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp : {1} ⊆ m.divisors := singleton_subset_iff.mpr (Nat.one_mem_divisors.mpr h0)
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d : ℝ) * (y t d) ^
        (2 ^ (s - t) * (m / d))) hp (fun d _ _ =>
        mul_nonneg (by positivity) ((pow_even_j ht).pow_nonneg _))
    simpa [ht1] using hsum
  have hsubset : ({1, 2} : Finset ℕ) ⊆ prevLevels s := by
    intro t ht
    simp [prevLevels] at ht ⊢
    rcases ht with rfl | rfl <;> omega
  have hprev := sum_le_sum_of_subset_of_nonneg (f := higherSum y m s) hsubset (fun t ht _ =>
    higher_nonneg y (mem_Ico.mp ht).2)
  simp at hprev
  have h := add_le_add (hl 1 (by omega) h1) (hl 2 (by omega) h2)
  refine le_trans ?_ (h.trans hprev)
  have hpow₁ : (2 : ℝ)^(s-1) = 2^(s-2) * 2 := by
    conv_lhs => rw [show s - 1 = s - 2 + 1 by omega, pow_succ]
  have hpow₂ : (2 : ℝ)^s = 2^(s-2) * 4 := by
    conv_lhs => rw [show s = s - 2 + 2 by omega, pow_add]
    norm_num
  rw [hpow₁, hpow₂]
  have hex : (2 : ℝ) ^ (s-2) ≠ 0 := by positivity
  field_simp <;> norm_num

lemma q_one_upper (y : ℕ → ℕ → ℝ) (hrec : Recurrence y) (Q : ℕ → ℝ)
    {s : ℕ} (hs : 1 ≤ s) (hp : ∀ t ∈ prevLevels s, |y t 1| ≤ Q t) :
    y s 1 ≤ qTotal Q s := by
  have hrec := hrec s 1 hs (by decide)
  simp [sigma, higherSum, properSum, Nat.divisors_one, Nat.properDivisors_one] at hrec
  rw [hrec]
  unfold qTotal
  apply add_le_add_right
  apply sum_le_sum
  intro t ht
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ |y t 1| ^ (2 ^ (s-t)) := by rw [← abs_pow]; exact le_abs_self _
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (hp t ht) _

theorem higher_induction (y : ℕ → ℕ → ℝ) (hrec : Recurrence y) (Q V : ℕ → ℝ)
    (hQ : ∀ s, 1 ≤ s → 0 ≤ Q s ∧ Q s ≤ 1) (hV : ∀ s, 1 ≤ s → 0 ≤ V s ∧ V s ≤ 1)
    (hone : y 1 1 = 1 ∧ y 2 1 = 1) (hqc : 1 ≤ Q 1 ∧ 1 ≤ Q 2)
    (hbase : ∀ s, s = 1 ∨ s = 2 → ∀ m, Odd m → 3 ≤ m → |y s m| ≤ V s / m)
    (hsmall : ∀ s, 3 ≤ s → s ≤ 8 → ∀ m, m = 3 ∨ m = 5 ∨ m = 7 → 0 < y s m)
    (hsigma : ∀ s, 3 ≤ s → ∀ m, 3 ≤ m → 2 * sigma m / (base s) ^ m ≤ 18 / (base s) ^ 3)
    (hcap : ∀ s, 3 ≤ s → qTotal Q s ≤ Q s ∧ vTotal Q V s ≤ V s)
    (hgap : ∀ s, 3 ≤ s → Q s ^ (if s ≤ 8 then 9 else 3 : ℕ) + H (V s) < 6 / (2 ^ s : ℝ)) :
    ∀ s, 3 ≤ s → 0 < y s 1 ∧ y s 1 ≤ Q s ∧
      ∀ m, 3 ≤ m → Odd m → 0 < y s m ∧ (m : ℝ) * y s m ≤ V s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihs =>
    intro hs
    have hprevQ (t : ℕ) (ht : t ∈ prevLevels s) : |y t 1| ≤ Q t := by
      have hts := mem_Ico.mp ht
      by_cases h3 : 3 ≤ t
      · have ht' := ihs t hts.2 h3
        simpa [abs_of_pos ht'.1] using ht'.2.1
      · have hcases : t = 1 ∨ t = 2 := by omega
        rcases hcases with rfl | rfl
        · simpa [hone.1] using hqc.1
        · simpa [hone.2] using hqc.2
    have hprevV (t : ℕ) (ht : t ∈ prevLevels s) (d : ℕ) (hod : Odd d) (hd : 3 ≤ d) :
        |y t d| ≤ V t / d := by
      have hts := mem_Ico.mp ht
      by_cases h3 : 3 ≤ t
      · have ht' := (ihs t hts.2 h3).2.2 d hd hod
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        rw [abs_of_pos ht'.1, le_div_iff₀ hd0, mul_comm]
        exact ht'.2
      · exact hbase t (by omega) d hod hd
    have hq := (q_one_upper y hrec Q (by omega) hprevQ).trans (hcap s hs).1
    have hqpos : 0 < y s 1 := by
      have hr := hrec s 1 (by omega) (by decide)
      have hl := higher_lower y hs (m := 1) (by decide) hone.1 hone.2
      have ht : 0 < 6 / (2 ^ s : ℝ) := by positivity
      have hb : 0 < 2 / base s := by unfold base; positivity
      simp [sigma, properSum, Nat.divisors_one, Nat.properDivisors_one] at hr
      linarith
    refine ⟨hqpos, hq, ?_⟩
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro hm3 hm
      have hmb : 1 < m := by omega
      have hV0 := (hV s (by omega)).1
      have hV1 := (hV s (by omega)).2
      have hfb := proper_bounds (y s) hm hmb hV0 (by linarith) (fun d h₃ hd => ihm d hd h₃)
      have hr := hrec s m (by omega) hm
      have hvsum :
          ∑ t ∈ prevLevels s, higherSum y m s t ≤
            ∑ t ∈ prevLevels s, ((Q t) ^ (3 * 2 ^ (s-t)) + E (V t) (2 ^ (s-t))) /
              (2 ^ (s-t) : ℝ) := by
        apply sum_le_sum
        intro t ht
        have hts := mem_Ico.mp ht
        have hQt := hQ t hts.1
        have hVt := hV t hts.1
        exact higher_upper y hts.2 hm hm3 hQt.1 hQt.2 (hprevQ t ht)
          hVt.1 (by linarith [hVt.2]) (hprevV t ht)
      have hUpper : (m : ℝ) * y s m ≤ V s := by
        have he := (hcap s hs).2
        unfold vTotal at he
        have hP : 0 ≤ properSum (y s) m := (pow_nonneg hqpos.le _).trans hfb.1
        linarith [hsigma s hs m hm3]
      refine ⟨?_, hUpper⟩
      by_cases hm9 : 9 ≤ m ∨ ¬ s ≤ 8
      · have hp : (if s ≤ 8 then 9 else 3 : ℕ) ≤ m := by
          split_ifs with h <;> omega
        have hqpow : (y s 1) ^ m ≤ (Q s) ^ (if s ≤ 8 then 9 else 3 : ℕ) :=
          (pow_le_pow_left₀ hqpos.le hq _).trans
            (pow_le_pow_of_le_one (hQ s (by omega)).1 (hQ s (by omega)).2 hp)
        have hl := higher_lower y hs hm hone.1 hone.2
        have hterm : 0 ≤ 2 * sigma m / (base s) ^ m := by
          unfold sigma base
          positivity
        have hgap' := hgap s hs
        have hml : 0 < (m : ℝ) * y s m := by linarith [hfb.2]
        exact pos_of_mul_pos_right hml (by positivity : 0 ≤ (m : ℝ))
      · obtain ⟨k, hk⟩ := hm
        exact hsmall s hs (by omega) m (by omega)

#print axioms higher_induction

lemma sigma_le_square {m : ℕ} (hm : 0 < m) : sigma m ≤ (m : ℝ)^2 := by
  unfold sigma
  calc
    _ ≤ ∑ d ∈ m.divisors, (m : ℝ) := by
      exact sum_le_sum (fun d hd => by exact_mod_cast Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
    _ = (#m.divisors : ℝ) * m := by simp
    _ ≤ _ := by
      rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.card_divisors_le_self m

lemma ratio_mono (b : ℝ) (hb : 2 ≤ b) {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    (n : ℝ)^2 / b^n ≤ (m : ℝ)^2 / b^m := by
  have hbpos : 0 < b := by linarith
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have hg : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have hineq : ((n : ℝ) + 1)^2 ≤ b * (n : ℝ)^2 := by
      have h₂ : ((n : ℝ) + 1)^2 ≤ 2 * (n : ℝ)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 3 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
      exact h₂.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    have hp : 0 < b^n := pow_pos hbpos _
    rw [Nat.cast_succ, pow_succ]
    apply (div_le_div_iff₀ (mul_pos hp hbpos) hp).mpr
    convert mul_le_mul_of_nonneg_right hineq hp.le using 1 <;> ring

lemma sigma_ratio (b : ℝ) (hb : 2 ≤ b) {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    2 * sigma n / b^n ≤ 2 * ((m : ℝ)^2 / b^m) := by
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hbp : 0 ≤ b ^ n := pow_nonneg (by linarith) _
  exact (div_le_div_of_nonneg_right (sigma_le_square (by omega)) hbp).trans (ratio_mono b hb hm hmn)

lemma source_sigma_cap {s m : ℕ} (hs : 3 ≤ s) (hm : 3 ≤ m) :
    2 * sigma m / (base s)^m ≤ 18 / (base s)^3 := by
  have hb : 2 ≤ base s := by
    unfold base
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show 1 ≤ 2 ^ (s - 1) by
        have hp : 0 < (2:ℕ) ^ (s-1) := by positivity
        omega))
  have h := sigma_ratio (base s) hb (m := 3) (n := m) (by norm_num) hm
  norm_num at h
  exact h.trans_eq (by ring)

lemma negative_proper (u : ℕ → ℝ) {m : ℕ} (hm : Odd m) (hm' : 1 < m)
    {v : ℝ} (hv : 0 ≤ v) (hv3 : v < 3) (h1 : u 1 = 1)
    (hp : ∀ d, 3 ≤ d → d < m → Odd d → u d ≤ 0 ∧ |u d| ≤ v / d) :
    1 - H v ≤ properSum u m ∧ properSum u m ≤ 1 := by
  let S := m.properDivisors.erase 1
  have hdiv (d : ℕ) (hd : d ∈ S) :
      d ∣ m ∧ d < m ∧ 3 ≤ d ∧ 3 ≤ m / d := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hd
    obtain ⟨hdd, hdl⟩ := proper_mem hmem
    exact ⟨hdd, hdl, divisor_ge_three hm hdd hne, quotient_ge_three hm hdd hdl⟩
  have hc (d : ℕ) (hd : d ∈ S) : u d ≤ 0 ∧ |u d| ≤ v / d :=
    hp d (hdiv d hd).2.2.1 (hdiv d hd).2.1 (odd_divisor hm (hdiv d hd).1)
  have heq :
      (∑ d ∈ S, (d : ℝ)*u d^(m/d)) = -(∑ d ∈ S, (d : ℝ)*|u d|^(m/d)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    rw [abs_of_nonpos (hc d hd).1, (quotient_odd hm (hdiv d hd).1).neg_pow, mul_neg, neg_neg]
  have ht := divisor_tail m 1 1 u S v hm one_pos hv hv3 (fun d hd =>
    ⟨(hdiv d hd).1, (hdiv d hd).2.2.1, by simpa using (hdiv d hd).2.2.2, (hc d hd).2⟩)
  have htot : (∑ d ∈ S, (d : ℝ)*|u d|^(m/d)) ≤ H v := by
    simpa [H] using ht
  have hnon : 0 ≤ ∑ d ∈ S, (d : ℝ)*|u d|^(m/d) :=
    sum_nonneg (fun d _ => mul_nonneg (by positivity) (pow_nonneg (abs_nonneg _) _))
  rw [split_proper u hm', h1, one_pow]
  change 1 - H v ≤ (∑ d ∈ S, (d : ℝ)*u d^(m/d)) + 1 ∧
    (∑ d ∈ S, (d : ℝ)*u d^(m/d)) + 1 ≤ 1
  rw [heq]
  exact ⟨by linarith, by linarith⟩

lemma at_one (y : ℕ → ℕ → ℝ) (hr : Recurrence y) : y 1 1 = 1 ∧ y 2 1 = 1 := by
  have h₁ := hr 1 1 (by decide) (by decide)
  have h₂ := hr 2 1 (by decide) (by decide)
  have e₁ : prevLevels 1 = ∅ := by decide
  have e₂ : prevLevels 2 = {1} := by decide
  simp [base, sigma, properSum, higherSum, Nat.divisors_one, Nat.properDivisors_one, e₁] at h₁
  simp [base, sigma, properSum, higherSum, Nat.divisors_one, Nat.properDivisors_one, e₂, h₁] at h₂
  norm_num at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem level_one (y : ℕ → ℕ → ℝ) (hr : Recurrence y)
    (seed3 : y 1 3 = 0) (seed5 : y 1 5 = -(1/8 : ℝ)) :
    ∀ m, 3 ≤ m → Odd m → (y 1 m ≤ 0 ∧ |y 1 m| ≤ 1 / m) ∧ (5 ≤ m → y 1 m < 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro hm ho
    by_cases hm7 : 7 ≤ m
    · have hcap := negative_proper (y 1) ho (by omega)
        (v := 1) (by norm_num) (by norm_num) (at_one y hr).1
        (fun d hd hl hod => (ihm d hl hd hod).1)
      have hrec := hr 1 m (by decide) ho
      have hnorm : 2 * sigma m / ((2 : ℝ) ^ m) ≤ 49/64 := by
        have hh := sigma_ratio 2 (by norm_num) (m := 7) (n := m) (by norm_num) hm7
        norm_num at hh
        exact hh
      have hv : 0 ≤ 2 * sigma m / ((2 : ℝ)^m) := by unfold sigma; positivity
      have e : prevLevels 1 = ∅ := by decide
      norm_num [base, e] at hrec
      norm_num [H] at hcap
      have hmn : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hp : (m : ℝ) * y 1 m < 0 := by linarith [hrec, hcap.1, hnorm]
      have hy : y 1 m < 0 := by
        by_contra! hh
        exact (not_lt_of_ge (mul_nonneg hmn.le hh)) hp
      refine ⟨⟨hy.le, ?_⟩, fun _ => hy⟩
      rw [abs_of_neg hy, le_div_iff₀ hmn]
      nlinarith [hcap.2]
    · obtain ⟨k, hk⟩ := ho
      have hm' : m = 3 ∨ m = 5 := by omega
      rcases hm' with rfl | rfl
      · norm_num [seed3]
      · norm_num [seed5]

theorem level_two (y : ℕ → ℕ → ℝ) (hr : Recurrence y)
    (seed3 : y 1 3 = 0) (seed5 : y 1 5 = -(1/8 : ℝ)) :
    ∀ m, 3 ≤ m → Odd m → y 2 m < 0 ∧ |y 2 m| ≤ (1/2 : ℝ) / m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro hm ho
    have hc := negative_proper (y 2) ho (by omega) (v := 1/2)
        (by norm_num) (by norm_num) (at_one y hr).2
        (fun d hd hl hod => ⟨(ihm d hl hd hod).1.le, (ihm d hl hd hod).2⟩)
    have hr' := hr 2 m (by decide) ho
    have e : prevLevels 2 = {1} := by decide
    norm_num [base, e] at hr'
    have hU := higher_upper y (s := 2) (t := 1) (by decide) ho hm
      (q := 1) (v := 1) (by norm_num) (by norm_num) (by rw [(at_one y hr).1, abs_one])
      (by norm_num) (by norm_num) (fun d hd h₃ => ((level_one y hr seed3 seed5) d h₃ hd).1.2)
    norm_num [E] at hU
    have hL : (1/2 : ℝ) ≤ higherSum y m 2 1 := by
      unfold higherSum
      norm_num
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hmem : {1} ⊆ m.divisors := singleton_subset_iff.mpr (Nat.one_mem_divisors.mpr (odd_pos ho).ne')
      have hsum := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ =>
        (d : ℝ) * y 1 d ^ (2 * (m / d))) hmem (fun d _ _ =>
          mul_nonneg (by positivity) (Even.pow_nonneg (by use m/d; ring) _))
      simpa [(at_one y hr).1] using hsum
    have hSigma : 2 * sigma m / ((4 : ℝ)^m) ≤ 9/32 := by
      have h := sigma_ratio 4 (by norm_num) (m := 3) (n := m) (by norm_num) hm
      norm_num at h
      exact h
    have hpos : 0 ≤ 2 * sigma m / ((4 : ℝ)^m) := by unfold sigma; positivity
    norm_num [H] at hc
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hn : (m : ℝ) * y 2 m < 0 := by linarith [hc.1]
    have hyn : y 2 m < 0 := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg hmR.le hh)) hn
    refine ⟨hyn, ?_⟩
    rw [abs_of_neg hyn, le_div_iff₀ hmR]
    nlinarith [hc.2]

#print axioms level_one
#print axioms level_two

def Q (s : ℕ) : ℝ :=
  if h : s < 9 then ![0, 1, 1, 7/8, 49/64, 63/100, 43/100, 21/100, 7/100] ⟨s, h⟩
  else 16 / (2 ^ s : ℝ)

def V (s : ℕ) : ℝ :=
  if h : s < 9 then ![0, 1, 1/2, 82/100, 72/100, 44/100, 18/100, 6/100, 26/1000] ⟨s, h⟩
  else 16 / (2 ^ s : ℝ)

lemma tail_le {s : ℕ} (hs : 9 ≤ s) : 16 / (2 ^ s : ℝ) ≤ 1 / 32 := by
  have h : (2 : ℝ)^9 ≤ 2^s := pow_le_pow_right₀ (by norm_num) hs
  norm_num at h
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma Q_unit (s : ℕ) (_hs : 1 ≤ s) : 0 ≤ Q s ∧ Q s ≤ 1 := by
  by_cases h : s < 9
  · interval_cases s <;> norm_num [Q]
  · simp [Q, h]
    exact ⟨by positivity, (tail_le (by omega)).trans (by norm_num)⟩

lemma V_unit (s : ℕ) (_hs : 1 ≤ s) : 0 ≤ V s ∧ V s ≤ 1 := by
  by_cases h : s < 9
  · interval_cases s <;> norm_num [V]
  · simp [V, h]
    exact ⟨by positivity, (tail_le (by omega)).trans (by norm_num)⟩

lemma E_anti {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    E v k ≤ E v j := by
  have h0 : 0 ≤ v / 3 := by positivity
  have h1 : v / 3 < 1 := by linarith
  have hj' : (v/3) ^ (2*j) < 1 := pow_lt_one₀ h0 h1 (by omega)
  have hk' : (v/3) ^ (2*k) ≤ (v/3) ^ (2*j) :=
    pow_le_pow_of_le_one h0 h1.le (Nat.mul_le_mul_left _ hjk)
  unfold E
  apply div_le_div₀ (by positivity) _ (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le hjk) (by norm_num)

lemma E_tail {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) {j : ℕ} (hj : 2 ≤ j) :
    E v j ≤ v^2 / 2 := by
  refine (E_anti hv hv1 (by decide : 0 < 2) hj).trans ?_
  unfold E
  have hs : (v/3)^4 ≤ (1/3 : ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  norm_num at hs
  norm_num
  apply (div_le_iff₀ (by linarith)).2
  have hb := mul_le_mul_of_nonneg_left hs (sq_nonneg v)
  nlinarith

lemma H_bound {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) : H v ≤ v^3 / 8 := by
  unfold H
  have hs : (v/3)^2 ≤ (1/3 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  norm_num at hs
  apply (div_le_iff₀ (by linarith)).2
  have hb := mul_le_mul_of_nonneg_left hs (pow_nonneg hv 3)
  nlinarith

lemma exponent_scale {s t : ℕ} (h : t ≤ s) (x : ℝ) :
    (2:ℝ)^s * (x / 2^(s-t)) = 2^t * x := by
  conv_lhs =>
    enter [1, 2]
    rw [← Nat.sub_add_cancel h]
  rw [pow_add]
  have hn : (2:ℝ)^(s-t) ≠ 0 := by positivity
  field_simp

lemma base_succ {s : ℕ} (hs : 1 ≤ s) : base (s+1) = base s ^ 2 := by
  unfold base
  simp only [Nat.add_sub_cancel]
  have e : (2:ℕ)^s = 2^(s-1)*2 := by conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
  rw [e, pow_mul]

lemma base_ge_two (s : ℕ) : 2 ≤ base s := by
  unfold base
  simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
    (show 1 ≤ 2 ^ (s - 1) by
      have h : 0 < (2:ℕ) ^ (s-1) := by positivity
      omega))

lemma leading_scale_mono {s : ℕ} (hs : 9 ≤ s) {j : ℕ} (hj : 0 < j) :
    (2:ℝ)^s / (base s)^j ≤ (2:ℝ)^9 / (base 9)^j := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    refine le_trans ?_ ih
    have hp : 0 < base s := by linarith [base_ge_two s]
    have hpow : 2 ≤ base s ^ j := (base_ge_two s).trans (by
      simpa using (pow_le_pow_right₀ (show 1 ≤ base s by linarith [base_ge_two s])
        (m := 1) (show 1 ≤ j by omega)))
    rw [pow_succ, base_succ (by omega)]
    -- Rewrite the squared base raised to j as two copies of the same power.
    rw [← pow_mul, two_mul, pow_add]
    have hx : 0 < base s ^ j := pow_pos hp _
    apply (div_le_div_iff₀ (mul_pos hx hx) hx).mpr
    have hl : 0 ≤ (2:ℝ)^s * (base s)^j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow hl]


lemma tail_sum (s : ℕ) (_hs : 9 ≤ s) :
    (∑ t ∈ Ico 9 s, (2:ℝ)^t * (16 / (2:ℝ)^t)^2) ≤ 1 := by
  have he (t : ℕ) : (2:ℝ)^t * (16 / (2:ℝ)^t)^2 = 256 * (1/2 : ℝ)^t := by
    rw [div_pow, div_pow, one_pow]
    have hn : (2:ℝ)^t ≠ 0 := by positivity
    field_simp <;> ring
  simp_rw [he]
  rw [← mul_sum]
  let b : ℝ := 1/2
  let J := (Ico 9 s).image (fun t => t - 9)
  have hinj : Set.InjOn (fun t : ℕ => t - 9) (Ico 9 s : Set ℕ) := by
    intro x hx y hy hh
    have h₁ := (mem_Ico.mp hx).1
    have h₂ := (mem_Ico.mp hy).1
    change x - 9 = y - 9 at hh
    omega
  have hSum : (∑ t ∈ Ico 9 s, b^t) = b^9 * (∑ j ∈ J, b^j) := by
    unfold J
    rw [mul_sum, sum_image hinj]
    apply sum_congr rfl
    intro t ht
    rw [← pow_add]
    have hh := (mem_Ico.mp ht).1
    congr 1
    omega
  change 256 * (∑ t ∈ Ico 9 s, b^t) ≤ 1
  rw [hSum]
  have hm : (∑ j ∈ J, b^j) ≤ (1-b)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by norm_num [b]) (by norm_num [b])]
    exact Summable.sum_le_tsum J (fun _ _ => by positivity) (summable_geometric_of_lt_one (by norm_num [b]) (by norm_num [b]))
  have hh : 0 ≤ b^9 := by norm_num [b]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hh) (by norm_num) |>.trans_eq ?_
  norm_num [b]

def qScaled (Q : ℕ → ℝ) (s t : ℕ) : ℝ :=
  (2:ℝ)^t * (Q t) ^ (2 ^ (s - t))

def vScaled (Q V : ℕ → ℝ) (s t : ℕ) : ℝ :=
  (2:ℝ)^t * ((Q t) ^ (3 * 2 ^ (s - t)) + E (V t) (2 ^ (s - t)))

lemma qTotal_scale (Q : ℕ → ℝ) (s : ℕ) :
    (2:ℝ)^s * qTotal Q s = 2 * ((2:ℝ)^s / base s) + ∑ t ∈ Ico 1 s, qScaled Q s t := by
  unfold qTotal prevLevels
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro t ht
    exact exponent_scale (mem_Ico.mp ht).2.le _

lemma vTotal_scale (Q V : ℕ → ℝ) (s : ℕ) :
    (2:ℝ)^s * vTotal Q V s = 18 * ((2:ℝ)^s / (base s)^3) + ∑ t ∈ Ico 1 s, vScaled Q V s t := by
  unfold vTotal prevLevels
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro t ht
    exact exponent_scale (mem_Ico.mp ht).2.le _

-- These exponent truncations only enlarge the finite upper-bound sums. They
-- keep the rational certificates small even when a base is doubly exponential.
lemma qScaled_coarse (s t : ℕ) (ht : 1 ≤ t) :
    qScaled Q s t ≤ (2:ℝ)^t * (Q t)^min (2^(s-t)) 24 := by
  unfold qScaled
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (Q_unit t ht).1 (Q_unit t ht).2 (min_le_left _ _)) (by positivity)

lemma vScaled_coarse (s t : ℕ) (ht : 1 ≤ t) :
    vScaled Q V s t ≤ (2:ℝ)^t *
      ((Q t)^min (3 * 2^(s-t)) 24 + E (V t) (min (2^(s-t)) 8)) := by
  unfold vScaled
  have hj : 0 < (2:ℕ)^(s-t) := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_of_le_one (Q_unit t ht).1 (Q_unit t ht).2 (min_le_left _ _))
    (E_anti (V_unit t ht).1 (V_unit t ht).2 (by omega) (min_le_left _ _))) (by positivity)

lemma leading_coarse (s j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    c * ((2:ℝ)^s / (base s)^j) ≤ c * (2^s / (2:ℝ)^min (2^(s-1)*j) 20) := by
  unfold base
  rw [← pow_mul]
  refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) le_rfl (by positivity) ?_) hc
  exact pow_le_pow_right₀ (by norm_num) (min_le_left _ _)


attribute [irreducible] base qScaled vScaled

lemma q_cap_3 : qTotal Q 3 ≤ Q 3 := by
  have hh : (0:ℝ) < 2^3 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [qTotal_scale]
  have h₀ : 2 * ((2:ℝ)^3 / base 3) ≤ 1 := by
    have hlead := leading_coarse 3 1 (c := 2) (by norm_num)
    rw [pow_one] at hlead
    refine hlead.trans ?_
    norm_num
  have h1 : qScaled Q 3 1 ≤ 2 := by
    refine (qScaled_coarse 3 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : qScaled Q 3 2 ≤ 4 := by
    refine (qScaled_coarse 3 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 3 = ({1,2} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2]

lemma v_cap_3 : vTotal Q V 3 ≤ V 3 := by
  have hh : (0:ℝ) < 2^3 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [vTotal_scale]
  have h₀ : 18 * ((2:ℝ)^3 / (base 3)^3) ≤ (9/256) := by
    refine (leading_coarse 3 3 (c := 18) (by norm_num)).trans ?_
    norm_num
  have h1 : vScaled Q V 3 1 ≤ (1037043/500000) := by
    refine (vScaled_coarse 3 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : vScaled Q V 3 2 ≤ (4333591/1000000) := by
    refine (vScaled_coarse 3 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 3 = ({1,2} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2]

lemma q_cap_4 : qTotal Q 4 ≤ Q 4 := by
  have hh : (0:ℝ) < 2^4 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [qTotal_scale]
  have h₀ : 2 * ((2:ℝ)^4 / base 4) ≤ (1/8) := by
    have hlead := leading_coarse 4 1 (c := 2) (by norm_num)
    rw [pow_one] at hlead
    refine hlead.trans ?_
    norm_num
  have h1 : qScaled Q 4 1 ≤ 2 := by
    refine (qScaled_coarse 4 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : qScaled Q 4 2 ≤ 4 := by
    refine (qScaled_coarse 4 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : qScaled Q 4 3 ≤ (49/8) := by
    refine (qScaled_coarse 4 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 4 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3]

lemma v_cap_4 : vTotal Q V 4 ≤ V 4 := by
  have hh : (0:ℝ) < 2^4 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [vTotal_scale]
  have h₀ : 18 * ((2:ℝ)^4 / (base 4)^3) ≤ (9/32768) := by
    refine (leading_coarse 4 3 (c := 18) (by norm_num)).trans ?_
    norm_num
  have h1 : vScaled Q V 4 1 ≤ (400183/200000) := by
    refine (vScaled_coarse 4 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : vScaled Q V 4 2 ≤ (200463/50000) := by
    refine (vScaled_coarse 4 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : vScaled Q V 4 3 ≤ (2696747/500000) := by
    refine (vScaled_coarse 4 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 4 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3]

lemma q_cap_5 : qTotal Q 5 ≤ Q 5 := by
  have hh : (0:ℝ) < 2^5 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [qTotal_scale]
  have h₀ : 2 * ((2:ℝ)^5 / base 5) ≤ (1/1024) := by
    have hlead := leading_coarse 5 1 (c := 2) (by norm_num)
    rw [pow_one] at hlead
    refine hlead.trans ?_
    norm_num
  have h1 : qScaled Q 5 1 ≤ 2 := by
    refine (qScaled_coarse 5 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : qScaled Q 5 2 ≤ 4 := by
    refine (qScaled_coarse 5 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : qScaled Q 5 3 ≤ (2344727/500000) := by
    refine (qScaled_coarse 5 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : qScaled Q 5 4 ≤ (9378907/1000000) := by
    refine (qScaled_coarse 5 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 5 = ({1,2,3,4} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4]

lemma v_cap_5 : vTotal Q V 5 ≤ V 5 := by
  have hh : (0:ℝ) < 2^5 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [vTotal_scale]
  have h₀ : 18 * ((2:ℝ)^5 / (base 5)^3) ≤ (9/16384) := by
    refine (leading_coarse 5 3 (c := 18) (by norm_num)).trans ?_
    norm_num
  have h1 : vScaled Q V 5 1 ≤ (400183/200000) := by
    refine (vScaled_coarse 5 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : vScaled Q V 5 2 ≤ (500001/125000) := by
    refine (vScaled_coarse 5 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : vScaled Q V 5 3 ≤ (349061/200000) := by
    refine (vScaled_coarse 5 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : vScaled Q V 5 4 ≤ (149917/25000) := by
    refine (vScaled_coarse 5 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 5 = ({1,2,3,4} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4]

lemma q_cap_6 : qTotal Q 6 ≤ Q 6 := by
  have hh : (0:ℝ) < 2^6 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [qTotal_scale]
  have h₀ : 2 * ((2:ℝ)^6 / base 6) ≤ (1/8192) := by
    have hlead := leading_coarse 6 1 (c := 2) (by norm_num)
    rw [pow_one] at hlead
    refine hlead.trans ?_
    norm_num
  have h1 : qScaled Q 6 1 ≤ 2 := by
    refine (qScaled_coarse 6 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : qScaled Q 6 2 ≤ 4 := by
    refine (qScaled_coarse 6 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : qScaled Q 6 3 ≤ (343609/125000) := by
    refine (qScaled_coarse 6 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : qScaled Q 6 4 ≤ (5497743/1000000) := by
    refine (qScaled_coarse 6 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : qScaled Q 6 5 ≤ (7938/625) := by
    refine (qScaled_coarse 6 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 6 = ({1,2,3,4,5} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5]

lemma v_cap_6 : vTotal Q V 6 ≤ V 6 := by
  have hh : (0:ℝ) < 2^6 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [vTotal_scale]
  have h₀ : 18 * ((2:ℝ)^6 / (base 6)^3) ≤ (9/8192) := by
    refine (leading_coarse 6 3 (c := 18) (by norm_num)).trans ?_
    norm_num
  have h1 : vScaled Q V 6 1 ≤ (400183/200000) := by
    refine (vScaled_coarse 6 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : vScaled Q V 6 2 ≤ (500001/125000) := by
    refine (vScaled_coarse 6 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : vScaled Q V 6 3 ≤ (325299/1000000) := by
    refine (vScaled_coarse 6 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : vScaled Q V 6 4 ≤ (808357/1000000) := by
    refine (vScaled_coarse 6 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : vScaled Q V 6 5 ≤ (162671/40000) := by
    refine (vScaled_coarse 6 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 6 = ({1,2,3,4,5} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5]

lemma q_cap_7 : qTotal Q 7 ≤ Q 7 := by
  have hh : (0:ℝ) < 2^7 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [qTotal_scale]
  have h₀ : 2 * ((2:ℝ)^7 / base 7) ≤ (1/4096) := by
    have hlead := leading_coarse 7 1 (c := 2) (by norm_num)
    rw [pow_one] at hlead
    refine hlead.trans ?_
    norm_num
  have h1 : qScaled Q 7 1 ≤ 2 := by
    refine (qScaled_coarse 7 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : qScaled Q 7 2 ≤ 4 := by
    refine (qScaled_coarse 7 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : qScaled Q 7 3 ≤ (944537/1000000) := by
    refine (qScaled_coarse 7 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : qScaled Q 7 4 ≤ (944537/500000) := by
    refine (qScaled_coarse 7 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : qScaled Q 7 5 ≤ (1260237/250000) := by
    refine (qScaled_coarse 7 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h6 : qScaled Q 7 6 ≤ (7396/625) := by
    refine (qScaled_coarse 7 6 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 7 = ({1,2,3,4,5,6} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5, h6]

lemma v_cap_7 : vTotal Q V 7 ≤ V 7 := by
  have hh : (0:ℝ) < 2^7 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [vTotal_scale]
  have h₀ : 18 * ((2:ℝ)^7 / (base 7)^3) ≤ (9/4096) := by
    refine (leading_coarse 7 3 (c := 18) (by norm_num)).trans ?_
    norm_num
  have h1 : vScaled Q V 7 1 ≤ (400183/200000) := by
    refine (vScaled_coarse 7 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : vScaled Q V 7 2 ≤ (500001/125000) := by
    refine (vScaled_coarse 7 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : vScaled Q V 7 3 ≤ (325299/1000000) := by
    refine (vScaled_coarse 7 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : vScaled Q V 7 4 ≤ (13431/500000) := by
    refine (vScaled_coarse 7 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : vScaled Q V 7 5 ≤ (42379/250000) := by
    refine (vScaled_coarse 7 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h6 : vScaled Q V 7 6 ≤ (1095777/1000000) := by
    refine (vScaled_coarse 7 6 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 7 = ({1,2,3,4,5,6} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5, h6]

lemma q_cap_8 : qTotal Q 8 ≤ Q 8 := by
  have hh : (0:ℝ) < 2^8 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [qTotal_scale]
  have h₀ : 2 * ((2:ℝ)^8 / base 8) ≤ (1/2048) := by
    have hlead := leading_coarse 8 1 (c := 2) (by norm_num)
    rw [pow_one] at hlead
    refine hlead.trans ?_
    norm_num
  have h1 : qScaled Q 8 1 ≤ 2 := by
    refine (qScaled_coarse 8 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : qScaled Q 8 2 ≤ 4 := by
    refine (qScaled_coarse 8 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : qScaled Q 8 3 ≤ (40569/125000) := by
    refine (qScaled_coarse 8 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : qScaled Q 8 4 ≤ (111519/500000) := by
    refine (qScaled_coarse 8 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : qScaled Q 8 5 ≤ (794099/1000000) := by
    refine (qScaled_coarse 8 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h6 : qScaled Q 8 6 ≤ (2188033/1000000) := by
    refine (qScaled_coarse 8 6 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h7 : qScaled Q 8 7 ≤ (3528/625) := by
    refine (qScaled_coarse 8 7 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5, h6, h7]

lemma v_cap_8 : vTotal Q V 8 ≤ V 8 := by
  have hh : (0:ℝ) < 2^8 := by positivity
  apply (mul_le_mul_iff_of_pos_left hh).mp
  rw [vTotal_scale]
  have h₀ : 18 * ((2:ℝ)^8 / (base 8)^3) ≤ (9/2048) := by
    refine (leading_coarse 8 3 (c := 18) (by norm_num)).trans ?_
    norm_num
  have h1 : vScaled Q V 8 1 ≤ (400183/200000) := by
    refine (vScaled_coarse 8 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : vScaled Q V 8 2 ≤ (500001/125000) := by
    refine (vScaled_coarse 8 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : vScaled Q V 8 3 ≤ (325299/1000000) := by
    refine (vScaled_coarse 8 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : vScaled Q V 8 4 ≤ (13431/500000) := by
    refine (vScaled_coarse 8 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : vScaled Q V 8 5 ≤ (51/100000) := by
    refine (vScaled_coarse 8 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h6 : vScaled Q V 8 6 ≤ (2523/500000) := by
    refine (vScaled_coarse 8 6 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h7 : vScaled Q V 8 7 ≤ (164579/1000000) := by
    refine (vScaled_coarse 8 7 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 8 = ({1,2,3,4,5,6,7} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5, h6, h7]

lemma q_cap_9 : 2 * ((2:ℝ)^9 / base 9) + ∑ t ∈ Ico 1 9, qScaled Q 9 t < 8 := by
  have h₀ : 2 * ((2:ℝ)^9 / base 9) ≤ (1/1024) := by
    have hlead := leading_coarse 9 1 (c := 2) (by norm_num)
    rw [pow_one] at hlead
    refine hlead.trans ?_
    norm_num
  have h1 : qScaled Q 9 1 ≤ 2 := by
    refine (qScaled_coarse 9 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : qScaled Q 9 2 ≤ 4 := by
    refine (qScaled_coarse 9 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : qScaled Q 9 3 ≤ (40569/125000) := by
    refine (qScaled_coarse 9 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : qScaled Q 9 4 ≤ (13167/500000) := by
    refine (qScaled_coarse 9 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : qScaled Q 9 5 ≤ (19707/1000000) := by
    refine (qScaled_coarse 9 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h6 : qScaled Q 9 6 ≤ (14961/200000) := by
    refine (qScaled_coarse 9 6 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h7 : qScaled Q 9 7 ≤ (31117/125000) := by
    refine (qScaled_coarse 9 7 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h8 : qScaled Q 9 8 ≤ (784/625) := by
    refine (qScaled_coarse 9 8 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 9 = ({1,2,3,4,5,6,7,8} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5, h6, h7, h8]

lemma v_cap_9 : 18 * ((2:ℝ)^9 / (base 9)^3) + ∑ t ∈ Ico 1 9, vScaled Q V 9 t < 8 := by
  have h₀ : 18 * ((2:ℝ)^9 / (base 9)^3) ≤ (9/1024) := by
    refine (leading_coarse 9 3 (c := 18) (by norm_num)).trans ?_
    norm_num
  have h1 : vScaled Q V 9 1 ≤ (400183/200000) := by
    refine (vScaled_coarse 9 1 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h2 : vScaled Q V 9 2 ≤ (500001/125000) := by
    refine (vScaled_coarse 9 2 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h3 : vScaled Q V 9 3 ≤ (325299/1000000) := by
    refine (vScaled_coarse 9 3 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h4 : vScaled Q V 9 4 ≤ (13431/500000) := by
    refine (vScaled_coarse 9 4 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h5 : vScaled Q V 9 5 ≤ (51/100000) := by
    refine (vScaled_coarse 9 5 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h6 : vScaled Q V 9 6 ≤ (1/1000000) := by
    refine (vScaled_coarse 9 6 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h7 : vScaled Q V 9 7 ≤ (63/1000000) := by
    refine (vScaled_coarse 9 7 (by decide)).trans ?_
    norm_num [Q, V, E]
  have h8 : vScaled Q V 9 8 ≤ (14429/250000) := by
    refine (vScaled_coarse 9 8 (by decide)).trans ?_
    norm_num [Q, V, E]
  have hI : Ico 1 9 = ({1,2,3,4,5,6,7,8} : Finset ℕ) := by decide
  rw [hI]
  norm_num [Q, V]
  linarith only [h₀, h1, h2, h3, h4, h5, h6, h7, h8]

lemma cap_finite (s : ℕ) (hs : 3 ≤ s) (hs8 : s ≤ 8) :
    qTotal Q s ≤ Q s ∧ vTotal Q V s ≤ V s := by
  interval_cases s
  · exact ⟨q_cap_3, v_cap_3⟩
  · exact ⟨q_cap_4, v_cap_4⟩
  · exact ⟨q_cap_5, v_cap_5⟩
  · exact ⟨q_cap_6, v_cap_6⟩
  · exact ⟨q_cap_7, v_cap_7⟩
  · exact ⟨q_cap_8, v_cap_8⟩

lemma cap_scaled_initial :
    2 * ((2:ℝ)^9 / base 9) + ∑ t ∈ Ico 1 9, qScaled Q 9 t < 8 ∧
    18 * ((2:ℝ)^9 / (base 9)^3) + ∑ t ∈ Ico 1 9, vScaled Q V 9 t < 8 :=
  ⟨q_cap_9, v_cap_9⟩

lemma cap_all (s : ℕ) (h3 : 3 ≤ s) : qTotal Q s ≤ Q s ∧ vTotal Q V s ≤ V s := by
  by_cases h8 : s ≤ 8
  · exact cap_finite s h3 h8
  have h9 : 9 ≤ s := by omega
  have hsplit : Ico 1 s = Ico 1 9 ∪ Ico 9 s :=
    (Ico_union_Ico_eq_Ico (by decide) h9).symm
  have hqpre : (∑ t ∈ Ico 1 9, qScaled Q s t) ≤ ∑ t ∈ Ico 1 9, qScaled Q 9 t := by
    apply sum_le_sum
    intro t ht
    have ht' := mem_Ico.mp ht
    have hq := Q_unit t ht'.1
    unfold qScaled
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one hq.1 hq.2
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hvpre : (∑ t ∈ Ico 1 9, vScaled Q V s t) ≤ ∑ t ∈ Ico 1 9, vScaled Q V 9 t := by
    apply sum_le_sum
    intro t ht
    have ht' := mem_Ico.mp ht
    have hq := Q_unit t ht'.1
    have hv := V_unit t ht'.1
    have hj : (2:ℕ)^(9-t) ≤ 2^(s-t) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold vScaled
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact pow_le_pow_of_le_one hq.1 hq.2 (Nat.mul_le_mul_left _ hj)
    · exact E_anti hv.1 hv.2 (by positivity) hj
  have hpt (t : ℕ) (ht : t ∈ Ico 9 s) :
      Q t = 16 / (2:ℝ)^t ∧ V t = 16 / (2:ℝ)^t ∧ 2 ≤ (2:ℕ)^(s-t) := by
    have ht' := mem_Ico.mp ht
    have h := not_lt.mpr ht'.1
    refine ⟨by simp [Q,h], by simp [V,h], ?_⟩
    have hpow : (2:ℕ)^1 ≤ 2^(s-t) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using hpow
  have hqtail : (∑ t ∈ Ico 9 s, qScaled Q s t) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (tail_sum s h9)
    intro t ht
    have ht' := hpt t ht
    unfold qScaled
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [ht'.1]
    exact pow_le_pow_of_le_one (by positivity) ((tail_le (mem_Ico.mp ht).1).trans (by norm_num)) ht'.2.2
  have hvtail : (∑ t ∈ Ico 9 s, vScaled Q V s t) ≤ 3 / 2 := by
    refine le_trans (sum_le_sum (g := fun t => (3/2 : ℝ) * ((2:ℝ)^t * (16 / (2:ℝ)^t)^2)) ?_) ?_
    · intro t ht
      obtain ⟨hQ,hV,ht₂⟩ := hpt t ht
      let u : ℝ := 16 / (2:ℝ)^t
      have hu0 : 0 ≤ u := by dsimp [u]; positivity
      have hu1 : u ≤ 1 := (tail_le (mem_Ico.mp ht).1).trans (by norm_num)
      unfold vScaled
      rw [hQ,hV]
      change (2:ℝ)^t * (u^(3 * 2^(s-t)) + E u (2^(s-t))) ≤ (3/2 : ℝ) * (2^t * u^2)
      have hq := pow_le_pow_of_le_one hu0 hu1 (m := 2) (n := 3 * 2 ^ (s-t)) (by omega)
      have hv := E_tail hu0 hu1 ht₂
      have h' : u^(3 * 2^(s-t)) + E u (2^(s-t)) ≤ (3/2 : ℝ) * u^2 := by linarith
      have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ (2:ℝ)^t by positivity)
      convert hm using 1 <;> ring
    · rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (tail_sum s h9) (by norm_num : (0:ℝ) ≤ 3 / 2)).trans_eq (mul_one _)
  have hqlead := leading_scale_mono h9 (j := 1) (by decide)
  rw [pow_one, pow_one] at hqlead
  have hvlead := leading_scale_mono h9 (j := 3) (by decide)
  have hqfinal : (2:ℝ)^s * qTotal Q s ≤ 16 := by
    rw [qTotal_scale, hsplit, sum_union (Ico_disjoint_Ico_consecutive ..), ← add_assoc]
    have hstep := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hqlead (by norm_num : (0:ℝ) ≤ 2)) hqpre) hqtail
    refine hstep.trans ?_
    exact (add_le_add cap_scaled_initial.1.le (le_refl (1:ℝ))).trans (by norm_num : (8:ℝ)+1 ≤ 16)
  have hvfinal : (2:ℝ)^s * vTotal Q V s ≤ 16 := by
    rw [vTotal_scale, hsplit, sum_union (Ico_disjoint_Ico_consecutive ..), ← add_assoc]
    have hstep := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hvlead (by norm_num : (0:ℝ) ≤ 18)) hvpre) hvtail
    refine hstep.trans ?_
    exact (add_le_add cap_scaled_initial.2.le (le_refl (3/2:ℝ))).trans (by norm_num : (8:ℝ)+3/2 ≤ 16)
  simp [Q,V,not_lt.mpr h9]
  constructor
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact hqfinal
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact hvfinal

lemma gap_all (s : ℕ) (hs : 3 ≤ s) :
    (Q s) ^ (if s ≤ 8 then 9 else 3 : ℕ) + H (V s) < 6 / (2:ℝ)^s := by
  by_cases h8 : s ≤ 8
  · interval_cases s <;> norm_num [Q,V,H]
  have h9 : 9 ≤ s := by omega
  simp [Q,V,not_lt.mpr h9, h8]
  have h0 : 0 ≤ 16 / (2:ℝ)^s := by positivity
  have h1 : 16 / (2:ℝ)^s ≤ 1 := (tail_le h9).trans (by norm_num)
  refine (add_le_add_right (H_bound h0 h1) _).trans_lt ?_
  have h2 : (2:ℝ)^9 ≤ 2^s := pow_le_pow_right₀ (by norm_num) h9
  norm_num at h2
  have hx : 0 < (2:ℝ)^s := by positivity
  have hsq : (512:ℝ)^2 ≤ ((2:ℝ)^s)^2 := pow_le_pow_left₀ (by norm_num) h2 2
  have hEq : (16 / (2:ℝ)^s)^3 + (16 / (2:ℝ)^s)^3 / 8 =
      (4608 : ℝ) / (((2:ℝ)^s)^2 * (2:ℝ)^s) := by
    field_simp <;> ring
  rw [hEq]
  apply (div_lt_div_iff₀ (by positivity) hx).mpr
  have hh : (4608 : ℝ) < 6 * ((2:ℝ)^s)^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hh hx]


lemma q_all (y : ℕ → ℕ → ℝ) (hr : Recurrence y) :
    ∀ s, 1 ≤ s → 0 < y s 1 ∧ y s 1 ≤ Q s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    by_cases h3 : 3 ≤ s
    · have hr' := hr s 1 hs (by decide)
      have hb : 0 < 2 / base s := by unfold base; positivity
      have hp : 0 ≤ ∑ t ∈ prevLevels s, higherSum y 1 s t :=
        sum_nonneg (fun t ht => higher_nonneg y (mem_Ico.mp ht).2)
      simp [sigma, properSum, Nat.divisors_one, Nat.properDivisors_one] at hr'
      have hy : 0 < y s 1 := by linarith
      refine ⟨hy, (q_one_upper y hr Q hs ?_).trans (cap_all s h3).1⟩
      intro t ht
      obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
      obtain ⟨hh, hh'⟩ := ih t ht₂ ht₁
      simpa [abs_of_pos hh] using hh'
    · have h : s = 1 ∨ s = 2 := by omega
      rcases h with rfl | rfl
      · norm_num [Q,(at_one y hr).1]
      · norm_num [Q,(at_one y hr).2]

lemma base_weights (y : ℕ → ℕ → ℝ) (hr : Recurrence y) :
    y 3 1 = (7/8 : ℝ) ∧ y 4 1 = (49/64 : ℝ) := by
  obtain ⟨h₁,h₂⟩ := at_one y hr
  have h₃ := hr 3 1 (by decide) (by decide)
  have h₄ := hr 4 1 (by decide) (by decide)
  have e₃ : prevLevels 3 = {1,2} := by decide
  have e₄ : prevLevels 4 = {1,2,3} := by decide
  norm_num [base, sigma, properSum, higherSum, Nat.divisors_one,
    Nat.properDivisors_one, e₃, h₁, h₂] at h₃
  norm_num [base, sigma, properSum, higherSum, Nat.divisors_one,
    Nat.properDivisors_one, e₄, h₁, h₂, h₃] at h₄
  exact ⟨h₃,h₄⟩

lemma single_lower (y : ℕ → ℕ → ℝ) {s t m : ℕ} (ht : t < s) (hm : Odd m) :
    (y t 1) ^ (2 ^ (s - t) * m) / (2 ^ (s - t) : ℝ) ≤ higherSum y m s t := by
  unfold higherSum
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm0 : m ≠ 0 := (odd_pos hm).ne'
  have hsub : {1} ⊆ m.divisors := singleton_subset_iff.mpr (Nat.one_mem_divisors.mpr hm0)
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d : ℝ) * (y t d) ^
      (2 ^ (s - t) * (m / d))) hsub (fun _ _ _ => mul_nonneg (by positivity) ((pow_even_j ht).pow_nonneg _))
  simpa using hh

lemma small_special_four (y : ℕ → ℕ → ℝ) (hr : Recurrence y) :
    (1/2 : ℝ) < ∑ t ∈ prevLevels 4, higherSum y 3 4 t := by
  have h : prevLevels 4 = {1,2,3} := by decide
  rw [h]
  have hl₁ := single_lower y (s := 4) (t := 1) (m := 3) (by decide) (by decide)
  have hl₂ := single_lower y (s := 4) (t := 2) (m := 3) (by decide) (by decide)
  have hl₃ := single_lower y (s := 4) (t := 3) (m := 3) (by decide) (by decide)
  norm_num [(at_one y hr).1,(at_one y hr).2,(base_weights y hr).1] at hl₁ hl₂ hl₃
  norm_num
  linarith

lemma small_special_five (y : ℕ → ℕ → ℝ) (hr : Recurrence y) :
    (3/10 : ℝ) < ∑ t ∈ prevLevels 5, higherSum y 3 5 t := by
  have h : prevLevels 5 = {1,2,3,4} := by decide
  rw [h]
  have hl₁ := single_lower y (s := 5) (t := 1) (m := 3) (by decide) (by decide)
  have hl₂ := single_lower y (s := 5) (t := 2) (m := 3) (by decide) (by decide)
  have hl₃ := single_lower y (s := 5) (t := 3) (m := 3) (by decide) (by decide)
  have hl₄ := single_lower y (s := 5) (t := 4) (m := 3) (by decide) (by decide)
  norm_num [(at_one y hr).1,(at_one y hr).2,(base_weights y hr).1,(base_weights y hr).2] at hl₁ hl₂ hl₃ hl₄
  norm_num
  linarith

lemma small_prime_signs (y : ℕ → ℕ → ℝ) (hr : Recurrence y)
    (s : ℕ) (hs : 3 ≤ s) (hs8 : s ≤ 8) (m : ℕ) (hm : m = 3 ∨ m = 5 ∨ m = 7) :
    0 < y s m := by
  have hmO : Odd m := by rcases hm with rfl | rfl | rfl <;> decide
  have hm1 : 1 < m := by omega
  have hh := hr s m (by omega) hmO
  have he := split_proper (y s) hm1
  rw [proper_nontriv_empty m hm, sum_empty, zero_add] at he
  rw [he] at hh
  have hqCap := q_all y hr s (by omega)
  have hPow := pow_le_pow_left₀ hqCap.1.le hqCap.2 m
  have hl := higher_lower y hs hmO (at_one y hr).1 (at_one y hr).2
  have hU : 0 ≤ 2 * sigma m / (base s)^m := by unfold sigma base; positivity
  have hmul : 0 < (m:ℝ)*y s m := by
    interval_cases s <;> rcases hm with rfl | rfl | rfl <;>
      norm_num [Q] at hPow hl <;> norm_num at hh hU ⊢ <;>
      first
      | linarith only [hh, hPow, hU, hl]
      | linarith only [hh, hPow, hU, small_special_four y hr]
      | linarith only [hh, hPow, hU, small_special_five y hr]
  exact pos_of_mul_pos_right hmul (by positivity : 0 ≤ (m:ℝ))

lemma level_one_seeds (y : ℕ → ℕ → ℝ) (hr : Recurrence y) :
    y 1 3 = 0 ∧ y 1 5 = -(1/8 : ℝ) := by
  have h₃ := hr 1 3 (by decide) (by decide)
  have h₅ := hr 1 5 (by decide) (by decide)
  have hd₃ : (3:ℕ).divisors = {1,3} := by decide
  have hd₅ : (5:ℕ).divisors = {1,5} := by decide
  have hp₃ : (3:ℕ).properDivisors = {1} := by decide
  have hp₅ : (5:ℕ).properDivisors = {1} := by decide
  have hl : prevLevels 1 = ∅ := by decide
  norm_num [sigma, properSum, base, hd₃, hd₅, hl, hp₃, hp₅, (at_one y hr).1] at h₃ h₅
  exact ⟨by linarith, by linarith⟩

/-- Every solution of the normalized divisor recurrence has all the required signs. -/
theorem normalized_signs (y : ℕ → ℕ → ℝ) (hr : Recurrence y) :
    (∀ m, Odd m → 5 ≤ m → y 1 m < 0) ∧
    (∀ m, Odd m → 3 ≤ m → y 2 m < 0) ∧
    (∀ s m, 3 ≤ s → Odd m → 0 < y s m) := by
  obtain ⟨h₃,h₅⟩ := level_one_seeds y hr
  have h₁ := level_one y hr h₃ h₅
  have h₂ := level_two y hr h₃ h₅
  have hb (s : ℕ) (hs : s = 1 ∨ s = 2) (m : ℕ) (hm : Odd m) (hm3 : 3 ≤ m) :
      |y s m| ≤ V s / m := by
    rcases hs with rfl | rfl
    · simpa [V] using (h₁ m hm3 hm).1.2
    · simpa [V] using (h₂ m hm3 hm).2
  have hc : (1:ℝ) ≤ Q 1 ∧ (1:ℝ) ≤ Q 2 := by norm_num [Q]
  have hfinal := higher_induction y hr Q V Q_unit V_unit (at_one y hr) hc hb
    (small_prime_signs y hr) (fun s hs m hm => source_sigma_cap hs hm) cap_all gap_all
  refine ⟨fun m h hm => (h₁ m (by omega) h).2 hm, fun m h hm => (h₂ m hm h).1, ?_⟩
  intro s m hs hm
  by_cases h : m = 1
  · rw [h]
    exact (hfinal s hs).1
  · obtain ⟨k,hk⟩ := hm
    exact ((hfinal s hs).2.2 m (by omega) ⟨k,hk⟩).1

#print axioms normalized_signs


/-- Problem 3's four sign statements, for the positive-index partition coefficients. -/
theorem problem_three (n : ℕ → ℤ)
    (hr : Recurrence (fun s m => (n (2 ^ s * m) : ℝ) / (base s)^m)) :
    (∀ k, 1 ≤ k → 0 < n (8*k)) ∧
    (∀ k, 1 ≤ k → n (8*k+2) < 0) ∧
    (∀ k, 1 ≤ k → n (8*k+4) < 0) ∧
    (∀ k, 1 ≤ k → n (8*k+6) < 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := normalized_signs _ hr
  have hd (s m : ℕ) : 0 < (base s)^m := by unfold base; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨r,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
    have hi : 8*k = 2 ^ (3+r)*m := by rw [he, pow_add]; ring
    rw [hi]
    have hh := h₃ (3+r) m (by omega) hm
    exact_mod_cast (div_pos_iff_of_pos_right (hd _ _)).mp hh
  · intro k hk
    have hh := h₁ (4*k+1) (by use 2*k; omega) (by omega)
    have hi : 2^1*(4*k+1) = 8*k+2 := by omega
    rw [hi] at hh
    rw [div_lt_iff₀ (hd _ _), zero_mul] at hh
    exact_mod_cast hh
  · intro k hk
    have hh := h₂ (2*k+1) (by use k) (by omega)
    have hi : 2^2*(2*k+1) = 8*k+4 := by omega
    rw [hi] at hh
    rw [div_lt_iff₀ (hd _ _), zero_mul] at hh
    exact_mod_cast hh
  · intro k hk
    have hh := h₁ (4*k+3) (by use 2*k+1; omega) (by omega)
    have hi : 2^1*(4*k+3) = 8*k+6 := by omega
    rw [hi] at hh
    rw [div_lt_iff₀ (hd _ _), zero_mul] at hh
    exact_mod_cast hh

#print axioms problem_three

end
end PartitionSigns
