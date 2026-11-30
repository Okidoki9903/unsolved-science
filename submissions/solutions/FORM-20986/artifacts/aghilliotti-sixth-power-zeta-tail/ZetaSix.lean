import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

open Filter
open scoped BigOperators Topology

namespace ZetaSix

def summand {K : Type*} [Field K] (x : K) : K := x⁻¹ ^ 6

def upper {K : Type*} [Field K] (x : K) : K :=
  1/(5*x^5) + 1/(2*x^6) + 1/(2*x^7) - 7/(15*x^9) + 1/x^11

def lower {K : Type*} [Field K] (x : K) : K := upper x - 33/(10*x^13)

def prefixFour {K : Type*} [Field K] (x : K) : K :=
  summand x + summand (x+1) + summand (x+2) + summand (x+3)

def polyNum (x : ℤ) : ℤ :=
  480*x^5 - 1200*x^4 + 1800*x^3 - 1500*x^2 + 370*x + 25

def polynomial {K : Type*} [Field K] (x : K) : K :=
  5*x^5 - (25/2)*x^4 + (75/4)*x^3 - (125/8)*x^2 + (185/48)*x + 25/96

def printed {K : Type*} [Field K] (x : K) : K := polynomial x + 1625/(192*x)

noncomputable def tail (n : ℕ) : ℝ := ∑' k : ℕ, summand ((n : ℝ) + k)

def poly : List ℕ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * poly cs x

theorem poly_nonneg (coeffs : List ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly coeffs x := by
  induction coeffs with
  | nil => simp [poly]
  | cons c cs hcs => exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hx hcs)

theorem poly_pos {a : ℕ} (ha : 0 < a) (cs : List ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < poly (a :: cs) x :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr ha) (mul_nonneg hx (poly_nonneg cs hx))

theorem lower_step {x : ℝ} (hx : 0 < x) :
    lower x - lower (x+1) ≤ summand x := by
  have hx' : 0 < x+1 := by positivity
  have hid : summand x - (lower x - lower (x+1)) =
      poly [99,1287,7692,27924,68459,119015,149511,135098,84962,34125,6825] x /
        (30*x^13*(x+1)^13) := by
    simp only [lower, upper, summand, poly]
    field_simp [hx.ne', hx'.ne']
    ring
  exact sub_nonneg.mp (hid ▸ div_nonneg (poly_nonneg _ hx.le) (by positivity))

theorem upper_step {x : ℝ} (hx : 0 < x) :
    summand x ≤ upper x - upper (x+1) := by
  have hx' : 0 < x+1 := by positivity
  have hid : upper x - upper (x+1) - summand x =
      poly [30,330,1636,4796,9145,11700,9906,5148,1287] x /
        (30*x^11*(x+1)^11) := by
    simp only [upper, summand, poly]
    field_simp [hx.ne', hx'.ne']
    ring
  exact sub_nonneg.mp (hid ▸ div_nonneg (poly_nonneg _ hx.le) (by positivity))

theorem upper_tendsto : Tendsto upper atTop (𝓝 (0 : ℝ)) := by
  have h (p : ℕ) (hp : 0 < p) : Tendsto (fun x : ℝ => 1/x^p) atTop (𝓝 0) := by
    simpa [one_div, Pi.inv_def] using (tendsto_pow_atTop (Nat.ne_of_gt hp)).inv_tendsto_atTop
  have hz := ((((h 5 (by decide)).const_mul (1/5)).add
    ((h 6 (by decide)).const_mul (1/2))).add ((h 7 (by decide)).const_mul (1/2))).sub
    ((h 9 (by decide)).const_mul (7/15))
  have hy := hz.add (h 11 (by decide))
  convert hy using 1
  · funext x
    unfold upper
    ring
  · norm_num

theorem lower_tendsto : Tendsto lower atTop (𝓝 (0 : ℝ)) := by
  have h : Tendsto (fun x : ℝ => 1/x^13) atTop (𝓝 0) := by
    simpa [one_div, Pi.inv_def] using (tendsto_pow_atTop (α := ℝ) (n := 13) (by decide)).inv_tendsto_atTop
  have hz := upper_tendsto.sub (h.const_mul (33/10))
  convert hz using 1
  · funext x
    unfold lower
    ring
  · norm_num

theorem series_summable (n : ℕ) : Summable fun k : ℕ => summand ((n : ℝ) + k) := by
  have hs := (summable_nat_add_iff n).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 6))
  simpa [summand, one_div, inv_pow, Nat.cast_add, add_comm] using hs

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ k hk =>
    rw [Finset.sum_range_succ, hk]
    ring

theorem tail_bounds (n : ℕ) (hn : 0 < n) : lower (n : ℝ) ≤ tail n ∧ tail n ≤ upper (n : ℝ) := by
  let N : ℕ → ℝ := fun k => (n : ℝ) + k
  have hN (k : ℕ) : 0 < N k := by dsimp [N]; positivity
  have hSucc (k : ℕ) : N (k+1) = N k + 1 := by simp [N, Nat.cast_add, add_assoc]
  have hNt : Tendsto N atTop atTop := by
    simpa [N, add_comm] using tendsto_atTop_add_const_right _ (n : ℝ) tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun k => lower (N k)) atTop (𝓝 0) := lower_tendsto.comp hNt
  have hU : Tendsto (fun k => upper (N k)) atTop (𝓝 0) := upper_tendsto.comp hNt
  have hT := (series_summable n).hasSum.tendsto_sum_nat
  have hLF : Tendsto (fun k => lower (n : ℝ) - lower (N k)) atTop (𝓝 (lower (n : ℝ))) := by
    simpa using (tendsto_const_nhds (x := lower (n : ℝ))).sub hL
  have hUF : Tendsto (fun k => upper (n : ℝ) - upper (N k)) atTop (𝓝 (upper (n : ℝ))) := by
    simpa using (tendsto_const_nhds (x := upper (n : ℝ))).sub hU
  constructor
  · refine le_of_tendsto_of_tendsto' hLF hT (fun k => ?_)
    have hs := telescope (fun k => lower (N k)) k
    simp only [N, Nat.cast_zero, add_zero] at hs
    rw [← hs]
    apply Finset.sum_le_sum
    intro i _
    change lower (N i) - lower (N (i+1)) ≤ summand (N i)
    rw [hSucc]
    exact lower_step (hN i)
  · refine le_of_tendsto_of_tendsto' hT hUF (fun k => ?_)
    have hs := telescope (fun k => upper (N k)) k
    simp only [N, Nat.cast_zero, add_zero] at hs
    rw [← hs]
    apply Finset.sum_le_sum
    intro i _
    change summand (N i) ≤ upper (N i) - upper (N (i+1))
    rw [hSucc]
    exact upper_step (hN i)

theorem lower_positive {x : ℝ} (hx : 3 ≤ x) : 0 < lower x := by
  have hx' : 0 < x := by linarith
  have hshift : 0 ≤ x - 3 := sub_nonneg.mpr hx
  have hid : lower x =
      poly [82143,202059,216516,132105,50206,12177,1842,159,6] (x-3) / (30*x^13) := by
    simp only [lower, upper, poly]
    field_simp [hx'.ne']
    ring
  rw [hid]
  exact div_pos (poly_pos (by decide) _ hshift) (by positivity)

theorem lower_inverse_gap {x : ℝ} (hx : 3 ≤ x) : polynomial x * upper x < 1 := by
  have hx' : 0 < x := by linarith
  have hshift : 0 ≤ x - 3 := sub_nonneg.mpr hx
  have hid : 1 - polynomial x * upper x =
      poly [285042,499347,342394,113086,17550,975] (x-3) / (576*x^11) := by
    simp only [polynomial, upper, poly]
    field_simp [hx'.ne']
    ring
  apply sub_pos.mp
  rw [hid]
  exact div_pos (poly_pos (by decide) _ hshift) (by positivity)

theorem upper_inverse_gap {x : ℝ} (hx : 813 ≤ x) :
    1 < (polynomial x + 1/96) * lower x := by
  have hx' : 0 < x := by linarith
  have hshift : 0 ≤ x - 813 := sub_nonneg.mpr hx
  have hid : (polynomial x + 1/96) * lower x - 1 =
      poly [3712035549828144384,706921709198030167437,6083309317604871333,
        22435669877616360,45969249847753,56512908686,41684961,17082,3] (x-813) /
        (1440*x^13) := by
    simp only [polynomial, lower, upper, poly]
    field_simp [hx'.ne']
    ring
  apply sub_pos.mp
  rw [hid]
  exact div_pos (poly_pos (by decide) _ hshift) (by positivity)

theorem scale_floor_gap (n : ℕ) :
    polynomial (n : ℝ) + 1/96 ≤ (⌊polynomial (n : ℝ)⌋ : ℝ) + 1 := by
  let a := polyNum (n : ℤ)
  have hP : polynomial (n : ℝ) = (a : ℝ) / 96 := by
    dsimp [a, polyNum, polynomial]
    push_cast
    ring
  have hn : (0 : ℤ) < 96 := by decide
  have hfloor : ⌊(a : ℝ) / 96⌋ = a / 96 := by
    simpa using Int.floor_div_cast_of_nonneg (n := 96) (by decide) (a : ℝ)
  have hbound := Int.emod_lt_of_pos a hn
  rw [hP, hfloor]
  have hbound' : a % 96 ≤ 95 := by omega
  have hh : a + 1 ≤ a / 96 * 96 + 96 := by omega
  have hh' : (a : ℝ) + 1 ≤ (a / 96 : ℤ) * (96 : ℝ) + 96 := by exact_mod_cast hh
  linarith

theorem large_case (n : ℕ) (hn : 813 ≤ n) :
    ⌊(tail n)⁻¹⌋ = ⌊polynomial (n : ℝ)⌋ ∧
      ⌊printed (n : ℝ)⌋ = ⌊polynomial (n : ℝ)⌋ := by
  have hn' : (813 : ℝ) ≤ n := by exact_mod_cast hn
  have h₃ : (3 : ℝ) ≤ n := by linarith
  have hx : 0 < (n : ℝ) := by linarith
  obtain ⟨hL, hU⟩ := tail_bounds n (by omega)
  have hL' := lower_positive h₃
  have ht := hL'.trans_le hL
  have hu := ht.trans_le hU
  have hpu : polynomial (n : ℝ) < (upper (n : ℝ))⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hu).2 (lower_inverse_gap h₃)
  have hpl : (lower (n : ℝ))⁻¹ < polynomial (n : ℝ) + 1/96 := by
    rw [← one_div]
    exact (div_lt_iff₀ hL').2 (upper_inverse_gap hn')
  have hpt : polynomial (n : ℝ) < (tail n)⁻¹ :=
    hpu.trans_le (inv_anti₀ ht hU)
  have htp : (tail n)⁻¹ < polynomial (n : ℝ) + 1/96 :=
    (inv_anti₀ hL' hL).trans_lt hpl
  have hslack := scale_floor_gap n
  have hfloor := Int.floor_le (polynomial (n : ℝ))
  constructor
  · apply Int.floor_eq_iff.mpr
    exact ⟨hfloor.trans hpt.le, htp.trans_le hslack⟩
  · have hsmall : 1625 / (192 * (n : ℝ)) < 1/96 :=
      (div_lt_iff₀ (by positivity)).2 (by linarith)
    apply Int.floor_eq_iff.mpr
    constructor
    · exact hfloor.trans (le_add_of_nonneg_right (by positivity))
    · exact (show polynomial (n : ℝ) + 1625/(192*(n : ℝ)) < polynomial (n : ℝ) + 1/96 by linarith).trans_le hslack

theorem tail_split (n : ℕ) : tail n = prefixFour (n : ℝ) + tail (n+4) := by
  have h := (series_summable n).sum_add_tsum_nat_add 4
  unfold prefixFour tail
  simpa [Finset.sum_range_succ, Nat.cast_add, Nat.cast_ofNat, add_assoc, add_left_comm,
    add_comm] using h.symm

def finiteValue (n : ℕ) : ℤ :=
  if n = 1 then 0 else if n = 2 then 57 else ⌊printed (n : ℚ)⌋

def finiteLower (n : ℕ) : ℚ := prefixFour (n : ℚ) + lower ((n : ℚ)+4)

def finiteUpper (n : ℕ) : ℚ := prefixFour (n : ℚ) + upper ((n : ℚ)+4)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem finite_certificate :
    ∀ k : Fin 812,
      let n := k.val + 1
      (finiteValue n : ℚ) ≤ (finiteUpper n)⁻¹ ∧
      (finiteLower n)⁻¹ < (finiteValue n : ℚ) + 1 := by
  decide +kernel


@[simp, norm_cast] theorem summand_ratCast (x : ℚ) :
    ((summand x : ℚ) : ℝ) = summand (x : ℝ) := by
  simp [summand]

@[simp, norm_cast] theorem upper_ratCast (x : ℚ) :
    ((upper x : ℚ) : ℝ) = upper (x : ℝ) := by
  simp [upper]

@[simp, norm_cast] theorem lower_ratCast (x : ℚ) :
    ((lower x : ℚ) : ℝ) = lower (x : ℝ) := by
  simp [lower]

@[simp, norm_cast] theorem prefixFour_ratCast (x : ℚ) :
    ((prefixFour x : ℚ) : ℝ) = prefixFour (x : ℝ) := by
  simp [prefixFour, Rat.cast_add]

@[simp, norm_cast] theorem polynomial_ratCast (x : ℚ) :
    ((polynomial x : ℚ) : ℝ) = polynomial (x : ℝ) := by
  simp [polynomial]

@[simp, norm_cast] theorem printed_ratCast (x : ℚ) :
    ((printed x : ℚ) : ℝ) = printed (x : ℝ) := by
  simp [printed]

theorem floor_ratCast (x : ℚ) : ⌊(x : ℝ)⌋ = ⌊x⌋ := by
  apply Int.floor_eq_iff.mpr
  obtain ⟨hl, hu⟩ := (Int.floor_eq_iff.mp (rfl : ⌊x⌋ = ⌊x⌋))
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem small_case (n : ℕ) (hp : 0 < n) (hn : n ≤ 812) :
    ⌊(tail n)⁻¹⌋ = finiteValue n := by
  let k : Fin 812 := ⟨n - 1, by omega⟩
  have hk : k.val + 1 = n := by change n - 1 + 1 = n; omega
  have h := finite_certificate k
  dsimp only at h
  rw [hk] at h
  obtain ⟨ha, hb⟩ := h
  have ha' : (finiteValue n : ℝ) ≤ ((finiteUpper n : ℚ) : ℝ)⁻¹ := by exact_mod_cast ha
  have hb' : (((finiteLower n : ℚ) : ℝ))⁻¹ < (finiteValue n : ℝ) + 1 := by exact_mod_cast hb
  let L := prefixFour (n : ℝ) + lower ((n : ℝ)+4)
  let U := prefixFour (n : ℝ) + upper ((n : ℝ)+4)
  have lcast : ((finiteLower n : ℚ) : ℝ) = L := by simp [finiteLower, L]
  have ucast : ((finiteUpper n : ℚ) : ℝ) = U := by simp [finiteUpper, U]
  rw [ucast] at ha'
  rw [lcast] at hb'
  obtain ⟨hl, hu⟩ := tail_bounds (n+4) (by omega)
  have hl' : L ≤ tail n := by
    rw [tail_split]
    simpa [L, Nat.cast_add] using add_le_add_right hl (prefixFour (n : ℝ))
  have hu' : tail n ≤ U := by
    rw [tail_split]
    simpa [U, Nat.cast_add] using add_le_add_right hu (prefixFour (n : ℝ))
  have hs : 0 ≤ prefixFour (n : ℝ) := by
    unfold prefixFour summand
    positivity
  have lpos : 0 < L := by
    have h4 : (3 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact add_pos_of_nonneg_of_pos hs (lower_positive h4)
  have tp := lpos.trans_le hl'
  apply Int.floor_eq_iff.mpr
  exact ⟨ha'.trans (inv_anti₀ tp hu'), (inv_anti₀ lpos hl').trans_lt hb'⟩

/-- Xu–Zhang–Chen Remark 4.2, equation (4.19), including its two initial values. -/
theorem printed_formula (n : ℕ) (hn : 0 < n) :
    ⌊(tail n)⁻¹⌋ =
      if n = 1 then 0 else if n = 2 then 57 else ⌊printed (n : ℝ)⌋ := by
  by_cases hlarge : 813 ≤ n
  · have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp only [h1, h2, ite_false]
    obtain ⟨ha, hb⟩ := large_case n hlarge
    exact ha.trans hb.symm
  · rw [small_case n hn (by omega)]
    have hf : ⌊printed (n : ℝ)⌋ = ⌊printed (n : ℚ)⌋ := by
      simpa only [printed_ratCast, Rat.cast_natCast] using floor_ratCast (printed (n : ℚ))
    simp [finiteValue, hf]

set_option maxRecDepth 5000 in
theorem polynomial_agrees_in_transition :
    ∀ k : Fin 31, let n := k.val + 782
      finiteValue n = ⌊polynomial (n : ℚ)⌋ := by
  decide +kernel

theorem uncorrected_after_781 (n : ℕ) (hn : 782 ≤ n) :
    ⌊(tail n)⁻¹⌋ = ⌊polynomial (n : ℝ)⌋ := by
  by_cases h : 813 ≤ n
  · exact (large_case n h).1
  · let k : Fin 31 := ⟨n - 782, by omega⟩
    have hk : k.val + 782 = n := by change n - 782 + 782 = n; omega
    have hm := polynomial_agrees_in_transition k
    dsimp only at hm
    rw [hk] at hm
    have hf : ⌊polynomial (n : ℝ)⌋ = ⌊polynomial (n : ℚ)⌋ := by
      simpa only [polynomial_ratCast, Rat.cast_natCast] using floor_ratCast (polynomial (n : ℚ))
    rw [small_case n (by omega) (by omega), hm, hf]

theorem last_disagreement : ⌊(tail 781)⁻¹⌋ ≠ ⌊polynomial (781 : ℝ)⌋ := by
  have hf : ⌊polynomial (781 : ℝ)⌋ = ⌊polynomial (781 : ℚ)⌋ := by
    simpa only [polynomial_ratCast, Rat.cast_ofNat] using floor_ratCast (polynomial (781 : ℚ))
  rw [small_case 781 (by decide) (by decide), hf]
  decide +kernel

end ZetaSix
