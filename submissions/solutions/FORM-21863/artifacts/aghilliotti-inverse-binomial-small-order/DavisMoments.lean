import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InverseBinomial

noncomputable def gammaMoment (p : ℝ) (n j : ℕ) : ℝ :=
  ((2 * j + n + 1).factorial : ℝ) / p ^ (2 * j + n + 2)

lemma gammaMoment_pos (p : ℝ) (hp : 0 < p) (n j : ℕ) : 0 < gammaMoment p n j := by
  unfold gammaMoment
  positivity

lemma gammaMoment_ratio (p : ℝ) (hp : 0 < p) (n j : ℕ) :
    gammaMoment p n (j + 1) * p ^ 2 =
      gammaMoment p n j * (2 * j + n + 2 : ℝ) * (2 * j + n + 3 : ℝ) := by
  have h1 : 2 * (j + 1) + n + 1 = (2 * j + n + 1) + 2 := by omega
  have h2 : 2 * (j + 1) + n + 2 = (2 * j + n + 2) + 2 := by omega
  unfold gammaMoment
  rw [h1, h2, pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma choose_step (m i : ℕ) (hi : i < m) :
    ((m.choose (i+1) : ℕ) : ℝ) * (i + 1 : ℝ) =
      (m.choose i : ℝ) * (m - i : ℝ) := by
  have h := Nat.choose_succ_right_eq m i
  have hR := congrArg (fun k : ℕ => (k : ℝ)) h
  push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at hR
  exact hR

noncomputable def baseTerm (p c : ℝ) (n m i : ℕ) : ℝ :=
  (m.choose i : ℝ) * c ^ i * gammaMoment p n (m - i) / gammaMoment p n m

lemma baseTerm_nonneg (p c : ℝ) (hp : 0 < p) (hc : 0 ≤ c) (n m i : ℕ) :
    0 ≤ baseTerm p c n m i := by
  have := gammaMoment_pos p hp n m
  have := gammaMoment_pos p hp n (m-i)
  unfold baseTerm
  positivity

lemma baseTerm_zero (p c : ℝ) (hp : 0 < p) (n m : ℕ) : baseTerm p c n m 0 = 1 := by
  have h := (gammaMoment_pos p hp n m).ne'
  simp [baseTerm, h]

lemma baseTerm_step_exact (p c : ℝ) (hp : 0 < p) (n m i : ℕ) (hi : i < m) :
    baseTerm p c n m (i+1) * (i+1 : ℝ) * (2*(m-i)+n : ℝ) * (2*(m-i)+n+1 : ℝ) =
      baseTerm p c n m i * c * p^2 * (m-i : ℝ) := by
  have h := gammaMoment_ratio p hp n (m - i - 1)
  have hm : m - i - 1 + 1 = m - i := by omega
  have hm' : m - (i+1) = m-i-1 := by omega
  have hcast : ((m-i-1 : ℕ) : ℝ) = (m-i : ℝ)-1 := by
    rw [Nat.cast_sub (Nat.le_sub_of_add_le (by omega)), Nat.cast_sub (Nat.le_of_lt hi)]
    norm_num
  rw [hm, hcast] at h
  unfold baseTerm
  rw [hm', pow_succ]
  calc
    _ = ((m.choose (i+1) : ℝ) * (i+1 : ℝ)) * c^i * c /
        gammaMoment p n m * (gammaMoment p n (m-i-1) *
          (2 * (m-i-1 : ℕ) + n + 2 : ℝ) * (2 * (m-i-1 : ℕ) + n + 3 : ℝ)) := by
          rw [hcast]; ring
    _ = _ := by rw [choose_step m i hi, hcast, ← h]; ring

lemma baseTerm_step_le (p c : ℝ) (hp : 0 < p) (hc : 0 ≤ c) (n m i : ℕ) (hi : i < m) :
    baseTerm p c n m (i+1) ≤ baseTerm p c n m i * (c * p^2 / (4*m)) := by
  have h := baseTerm_step_exact p c hp n m i hi
  have ht := baseTerm_nonneg p c hp hc n m (i+1)
  have hi' : (0:ℝ) < m-i := by
    exact sub_pos.mpr (by exact_mod_cast hi)
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hi
  have bridge : (i+1 : ℝ)*(m-i : ℝ) ≥ m := by
    have hmcast : (i:ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have hn := mul_nonneg (show 0 ≤ (i:ℝ) by positivity) (show 0 ≤ (m:ℝ)-i-1 by linarith)
    nlinarith only [hn]
  have leprod : (2*(m-i)+n : ℝ)*(2*(m-i)+n+1 : ℝ) ≥ 4*(m-i : ℝ)^2 := by
    calc
      _ ≥ (2*(m-i) : ℝ)*(2*(m-i) : ℝ) := by
        apply mul_le_mul <;> linarith [hi', (show 0 ≤ (n:ℝ) by positivity)]
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left leprod (mul_nonneg ht (show 0 ≤ (i+1:ℝ) by positivity))
  have hmul' := mul_le_mul_of_nonneg_left bridge (mul_nonneg ht (show 0 ≤ (4*(m-i):ℝ) by positivity))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (show 0 < (4*m : ℝ) by positivity)).2
  apply (le_of_mul_le_mul_right _ hi')
  calc
    _ ≤ baseTerm p c n m (i+1) * (i+1 : ℝ) * (4*(m-i : ℝ)^2) := by nlinarith only [hmul']
    _ ≤ _ := by nlinarith only [hmul, h]

lemma baseTerm_le_pow (p c : ℝ) (hp : 0 < p) (hc : 0 ≤ c) (n m i : ℕ) (hi : i ≤ m) :
    baseTerm p c n m i ≤ (c*p^2/(4*m))^i := by
  induction i with
  | zero => simp [baseTerm_zero p c hp]
  | succ i ih =>
      rw [pow_succ]
      exact (baseTerm_step_le p c hp hc n m i (by omega)).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

lemma baseTerm_one (p c : ℝ) (hp : 0 < p) (n m : ℕ) (hm : 0 < m) :
    baseTerm p c n m 1 = (m:ℝ) * c*p^2 / ((2*(m:ℝ)+n)*(2*(m:ℝ)+n+1)) := by
  have h := baseTerm_step_exact p c hp n m 0 hm
  rw [baseTerm_zero p c hp] at h
  push_cast at h
  simp only [zero_add, sub_zero, mul_one, one_mul] at h
  apply (eq_div_iff (show (2*(m:ℝ)+n)*(2*(m:ℝ)+n+1) ≠ 0 by positivity)).2
  nlinarith only [h]

lemma finite_tail (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 5/8) (k : ℕ) :
    (∑ i ∈ Finset.range k, x ^ (i+2)) ≤ (8/3)*x^2 := by
  have h : (∑ i ∈ Finset.range k, x ^ i) ≤ 8/3 := by
    have hgeom : (∑ i ∈ Finset.range k, x ^ i) * (1-x) = 1-x^k := by
      exact geom_sum_mul_neg x k
    have hs : 0 ≤ ∑ i ∈ Finset.range k, x^i := Finset.sum_nonneg (fun _ _ => by positivity)
    have hle := mul_le_mul_of_nonneg_left (show 3/8 ≤ 1-x by linarith) hs
    nlinarith only [hgeom, hle, pow_nonneg hx k]
  calc
    _ = (∑ i ∈ Finset.range k, x ^ i)*x^2 := by simp [pow_add, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma relative_error (δ : ℕ → ℝ) (hδ : ∀ j, 1/2 ≤ δ j)
    (herr : ∀ j : ℕ, |δ j-1| ≤ 5/((j:ℝ)+1)) :
    ∀ m : ℕ, 0 < m → |δ (m-1)/δ m-1| ≤ 20/(m:ℝ) := by
  intro m hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmδ : 0 < δ m := by linarith [hδ m]
  have hprev := herr (m-1)
  rw [Nat.cast_sub (Nat.one_le_of_lt hm), Nat.cast_one, sub_add_cancel] at hprev
  have habs : |δ (m-1)-δ m| ≤ 10/(m:ℝ) := by
    have hcur := herr m
    have hcut : (5:ℝ)/((m:ℝ)+1) ≤ 5/(m:ℝ) := by
      exact div_le_div_of_nonneg_left (by positivity) hp (by linarith)
    have htri := abs_sub_le (δ (m-1)) 1 (δ m)
    rw [abs_sub_comm (1:ℝ) (δ m)] at htri
    exact htri.trans ((add_le_add hprev (hcur.trans hcut)).trans_eq (by ring))
  rw [div_sub_one (ne_of_gt hmδ), abs_div, abs_of_pos hmδ]
  apply (div_le_iff₀ hmδ).2
  have ht := mul_le_mul_of_nonneg_left (hδ m) (show 0 ≤ 20/(m:ℝ) by positivity)
  exact habs.trans ((show (10:ℝ)/(m:ℝ) = (20/(m:ℝ))*(1/2) by ring).le.trans ht)

end InverseBinomial

namespace InverseBinomial

lemma first_error (n m : ℝ) (hn0 : 0 ≤ n) (hn3 : n ≤ 3) (hm : 1 ≤ m)
    (x : ℝ) (hx : 0 ≤ x) :
    |x*(4*m^2)/((2*m+n)*(2*m+n+1))-x| ≤ (13/2)*x/m := by
  have hterm : (2*m+n)*(2*m+n+1) = 4*m^2 + (2*n+1)*2*m + n*(n+1) := by ring
  have hn1 : 0 ≤ n+1 := by linarith
  have hm0 : 0 < m := by linarith
  have hd : 0 < (2*m+n)*(2*m+n+1) := by positivity
  have hbasic : 4*m^2 ≤ (2*m+n)*(2*m+n+1) := by
    rw [hterm]
    linarith [mul_nonneg (show 0 ≤ 2*n+1 by positivity) (show 0 ≤ 2*m by positivity),
      mul_nonneg hn0 hn1]
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hd).2
    (mul_le_mul_of_nonneg_left hbasic hx)))]
  have hex : (2*n+1)*2*m + n*(n+1) ≤ 26*m := by
    have h1 := mul_le_mul_of_nonneg_right (show 2*n+1 ≤ 7 by linarith) (show 0 ≤ 2*m by positivity)
    have h2 := mul_le_mul hn3 (show n+1 ≤ 4 by linarith) hn1 (show (0:ℝ)≤3 by norm_num)
    linarith
  calc
    _ = x * ((2*n+1)*2*m + n*(n+1)) / ((2*m+n)*(2*m+n+1)) := by
      field_simp [ne_of_gt hd, ne_of_gt (show 0 < 2*m+n by positivity),
        ne_of_gt (show 0 < 2*m+n+1 by positivity)]
      ring
    _ ≤ x * (26*m) / (4*m^2) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hex hx) (by positivity) hbasic
    _ = _ := by field_simp; ring

lemma sum_split_two (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.range (m+1), f i) = f 0 + f 1 + ∑ i ∈ Finset.range (m-1), f (i+2) := by
  rw [Finset.sum_range_succ']
  have h : m = (m-1)+1 := by omega
  conv_lhs => lhs; arg 1; rw [h]
  rw [Finset.sum_range_succ']
  simp only [zero_add, add_assoc, add_left_comm, add_comm]

end InverseBinomial

namespace InverseBinomial

/-- Explicit bound obtained from the normalized one-sided moment comparison. -/
theorem correction_bound (p : ℝ) (hp : 0 < p) (hp2 : p^2 ≤ 10)
    (n m : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (hm : n^2 ≤ m)
    (δ : ℕ → ℝ) (hδ : ∀ j, 1/2 ≤ δ j)
    (herr : ∀ j : ℕ, |δ j-1| ≤ 5/((j:ℝ)+1)) :
    |(∑ i ∈ Finset.range (m+1), baseTerm p ((n:ℝ)^2/4) n m i * (δ (m-i) / δ m))
      - 1 - p^2*(n:ℝ)^2/(16*(m:ℝ))| ≤ 30*(n:ℝ)^4/(m:ℝ)^2 := by
  let c := (n:ℝ)^2/4
  let x := c*p^2/(4*(m:ℝ))
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn3R : (n:ℝ) ≤ 3 := by exact_mod_cast hn3
  have hmR : (n:ℝ)^2 ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ (m:ℝ) := by nlinarith
  have hmR0 : 0 < (m:ℝ) := by linarith
  have hm0 : 0 < m := by exact_mod_cast hmR0
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hcase : ((n:ℝ)^2/4)*p^2 ≤ (5/2)*(n:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left hp2 hc
    dsimp [c] at h
    linarith
  have hxbound : x ≤ (5/8)*(n:ℝ)^2/(m:ℝ) := by
    dsimp [x,c]
    apply (div_le_div_iff₀ (show 0 < (4:ℝ)*(m:ℝ) by positivity) hmR0).2
    have hh := mul_le_mul_of_nonneg_right hcase hmR0.le
    convert hh using 1 <;> ring
  have hx' : x ≤ 5/8 := hxbound.trans ((div_le_iff₀ hmR0).2 (by linarith))
  have hδp : 0 < δ m := by linarith [hδ m]
  have hratio : ∀ j, 0 ≤ δ j / δ m ∧ δ j / δ m ≤ 12 := by
    intro j
    have hjp : 0 ≤ δ j := by linarith [hδ j]
    refine ⟨div_nonneg hjp hδp.le, (div_le_iff₀ hδp).2 ?_⟩
    have h := (abs_le.mp (herr j)).2
    have ht : (5:ℝ)/((j:ℝ)+1) ≤ 5 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith [show 0 ≤ (j:ℝ) by positivity]
    linarith [hδ m]
  let tail := ∑ i ∈ Finset.range (m-1), baseTerm p c n m (i+2) * (δ (m-(i+2)) / δ m)
  have htail0 : 0 ≤ tail := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (baseTerm_nonneg p c hp hc n m (i+2)) (hratio _).1
  have htail : tail ≤ 32*x^2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (m-1), 12*x^(i+2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hic : i+2 ≤ m := by have := Finset.mem_range.mp hi; omega
        rw [mul_comm (12:ℝ)]
        exact mul_le_mul (baseTerm_le_pow p c hp hc n m (i+2) hic) (hratio _).2
          (hratio _).1 (pow_nonneg hx _)
      _ = 12*(∑ i ∈ Finset.range (m-1), x^(i+2)) := by rw [Finset.mul_sum]
      _ ≤ _ := by linarith [finite_tail x hx hx' (m-1)]
  have hbase1 : baseTerm p c n m 1 ≤ x := by simpa [x] using baseTerm_le_pow p c hp hc n m 1 hm0
  have hbase1pos := baseTerm_nonneg p c hp hc n m 1
  have hbase1err : |baseTerm p c n m 1-x| ≤ (13/2)*x/(m:ℝ) := by
    rw [baseTerm_one p c hp n m hm0]
    have hnum : (m:ℝ)*c*p^2 = x*(4*(m:ℝ)^2) := by dsimp [x]; field_simp <;> ring
    rw [hnum]
    exact first_error n m (by positivity) hn3R hm1 x hx
  have hfirst : |baseTerm p c n m 1 * (δ (m-1)/δ m) - x| ≤ (53/2)*x/(m:ℝ) := by
    calc
      _ = |baseTerm p c n m 1 * (δ (m-1)/δ m-1) + (baseTerm p c n m 1-x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ = baseTerm p c n m 1*|δ (m-1)/δ m-1| + |baseTerm p c n m 1-x| := by
        rw [abs_mul, abs_of_nonneg hbase1pos]
      _ ≤ x*(20/(m:ℝ)) + (13/2)*x/(m:ℝ) := by
        exact add_le_add (mul_le_mul hbase1 (relative_error δ hδ herr m hm0)
          (abs_nonneg _) hx) hbase1err
      _ = _ := by ring
  have haux : (n:ℝ)^2 ≤ (n:ℝ)^4 := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℝ)^2 by nlinarith) (sq_nonneg (n:ℝ))
    nlinarith only [h]
  have hbound1 : (53/2)*x/(m:ℝ) ≤ (265/16)*(n:ℝ)^4/(m:ℝ)^2 := by
    have h1 := mul_le_mul_of_nonneg_left hxbound (show 0 ≤ (53:ℝ)/2 by norm_num)
    calc
      _ ≤ ((53/2)*((5/8)*(n:ℝ)^2/(m:ℝ)))/(m:ℝ) := div_le_div_of_nonneg_right h1 hmR0.le
      _ = (265/16)*(n:ℝ)^2/(m:ℝ)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haux (by norm_num)) (by positivity)
  have hbound2 : 32*x^2 ≤ (25/2)*(n:ℝ)^4/(m:ℝ)^2 := by
    have h1 := pow_le_pow_left₀ hx hxbound 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (32:ℝ) by norm_num)
    convert h2 using 1 <;> ring
  have hxform : p^2*(n:ℝ)^2/(16*(m:ℝ)) = x := by dsimp [x, c]; ring
  rw [hxform, sum_split_two _ m hm0]
  change |baseTerm p c n m 0 * (δ (m-0)/δ m) + baseTerm p c n m 1 *
      (δ (m-1)/δ m) + tail - 1 - x| ≤ _
  rw [baseTerm_zero p c hp, Nat.sub_zero, div_self hδp.ne', mul_one]
  calc
    _ = |(baseTerm p c n m 1 * (δ (m-1)/δ m) - x)+tail| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (53/2)*x/(m:ℝ)+32*x^2 := by rw [abs_of_nonneg htail0]; exact add_le_add hfirst htail
    _ ≤ (265/16)*(n:ℝ)^4/(m:ℝ)^2 + (25/2)*(n:ℝ)^4/(m:ℝ)^2 := add_le_add hbound1 hbound2
    _ ≤ _ := by
      have hnonneg : 0 ≤ (n:ℝ)^4/(m:ℝ)^2 := by positivity
      have hh := mul_le_mul_of_nonneg_right (show (265/16+25/2:ℝ) ≤ 30 by norm_num) hnonneg
      convert hh using 1 <;> ring

end InverseBinomial

open Set MeasureTheory

namespace InverseBinomial

noncomputable def expMon (p : ℝ) (k : ℕ) (t : ℝ) : ℝ := t^k * Real.exp (-(p*t))

lemma expMon_nonneg (p : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ expMon p k t := by
  unfold expMon
  positivity

lemma expMon_integrable (p : ℝ) (hp : 1 ≤ p) (k : ℕ) :
    IntegrableOn (expMon p k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k:ℝ)+1) (by positivity)
  rw [add_sub_cancel_right] at h
  simp_rw [Real.rpow_natCast] at h
  apply h.mono' (by unfold expMon; fun_prop : AEStronglyMeasurable (expMon p k) (volume.restrict (Ioi 0)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (expMon_nonneg p k ht'), mul_comm (Real.exp (-t))]
  unfold expMon
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) ht'.le]

lemma integral_expMon (p : ℝ) (hp : 0 < p) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, expMon p k t) = (k.factorial : ℝ) / p^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ)+1) (r := p) (by positivity) hp
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  simp_rw [Real.rpow_natCast] at h
  rw [← Nat.cast_succ, Real.rpow_natCast] at h
  rw [one_div, inv_pow] at h
  simpa only [expMon, Nat.succ_eq_add_one, mul_comm, div_eq_mul_inv] using h

lemma inv_one_sub_exp_bound (u : ℝ) (hu : 0 < u) :
    1/(1-Real.exp (-u)) ≤ 1+1/u := by
  have hh : Real.exp (-u) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hy := Real.add_one_le_exp u
  have h : Real.exp (-u)*(1+u) ≤ 1 := by
    have h0 := mul_le_mul_of_nonneg_left hy (Real.exp_pos (-u)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h0
    linarith
  apply (div_le_iff₀ (sub_pos.mpr hh)).2
  apply (le_of_mul_le_mul_right _ hu)
  calc
    (1:ℝ)*u ≤ (1+u)*(1-Real.exp (-u)) := by nlinarith only [h]
    _ = _ := by field_simp; ring

noncomputable def density (p : ℝ) : ℕ → ℝ → ℝ
  | 1, t => (t^2 + 1/4)*Real.exp (-(p*t))/(1+Real.exp (-(2*p*t)))
  | 2, t => (t^3 + t)*Real.exp (-(p*t))/(1-Real.exp (-(2*p*t)))
  | 3, t => (t^4 + (5/2)*t^2 + 9/16)*Real.exp (-(p*t))/(1+Real.exp (-(2*p*t)))
  | _, _ => 0

lemma density_measurable (p : ℝ) (n : ℕ) : Measurable (density p n) := by
  obtain _ | _ | _ | _ | n := n
  · change Measurable (fun _ : ℝ => (0:ℝ)); fun_prop
  · change Measurable (fun t : ℝ => (t^2+1/4)*Real.exp (-(p*t))/(1+Real.exp (-(2*p*t))))
    fun_prop
  · change Measurable (fun t : ℝ => (t^3+t)*Real.exp (-(p*t))/(1-Real.exp (-(2*p*t))))
    fun_prop
  · change Measurable (fun t : ℝ => (t^4+(5/2)*t^2+9/16)*Real.exp (-(p*t))/(1+Real.exp (-(2*p*t))))
    fun_prop
  · change Measurable (fun _ : ℝ => (0:ℝ)); fun_prop

end InverseBinomial

namespace InverseBinomial

open Complex
open scoped ComplexConjugate

lemma gamma_half_norm (t : ℝ) :
    ‖Gamma ((1/2 : ℂ) + (t:ℂ)*I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi*t) := by
  let z := (1/2 : ℂ)+(t:ℂ)*I
  have hz : 1-z = conj z := by
    dsimp [z]
    apply Complex.ext <;> simp [mul_re, mul_im] <;> norm_num
  have hs : sin ((Real.pi:ℂ)*z) = (Real.cosh (Real.pi*t):ℂ) := by
    have h : (Real.pi:ℂ)*z = (Real.pi:ℂ)/2 + ((Real.pi*t:ℝ):ℂ)*I := by
      dsimp [z]; push_cast; ring
    rw [h, sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      zero_mul, add_zero, one_mul, cos_mul_I, ofReal_cosh]
  have h := Gamma_mul_Gamma_one_sub z
  rw [hz, Gamma_conj, mul_conj', hs] at h
  exact_mod_cast h

lemma gamma_one_norm (t : ℝ) (ht : 0 < t) :
    ‖Gamma ((1:ℂ)+(t:ℂ)*I)‖ ^ 2 = Real.pi*t / Real.sinh (Real.pi*t) := by
  let z : ℂ := (t:ℂ)*I
  have hz0 : z ≠ 0 := by
    have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    exact mul_ne_zero htc Complex.I_ne_zero
  have hz : 1-z = conj (1+z) := by
    dsimp [z]; simp [map_mul, sub_eq_add_neg]
  have hs : sin ((Real.pi:ℂ)*z) = (Real.sinh (Real.pi*t):ℂ)*I := by
    have hh : ((Real.pi:ℂ)*z) = ((Real.pi*t:ℝ):ℂ)*I := by dsimp [z]; push_cast; ring
    rw [hh, Complex.sin_mul_I, Complex.ofReal_sinh]
  have h := Gamma_mul_Gamma_one_sub z
  rw [hz, Gamma_conj, hs] at h
  have hsh : Real.sinh (Real.pi*t) ≠ 0 := by
    rw [Real.sinh_eq]
    have hp : 0 < Real.pi*t := by positivity
    have hm := Real.exp_lt_exp.mpr (show -(Real.pi*t) < Real.pi*t by linarith)
    linarith
  have hshc : (Real.sinh (Real.pi*t):ℂ) ≠ 0 := by exact_mod_cast hsh
  calc
    _ = ((Gamma (1+z)) * conj (Gamma (1+z))).re := by rw [mul_conj']; norm_cast
    _ = (z * ((Real.pi:ℂ) / ((Real.sinh (Real.pi*t):ℂ)*I))).re := by
      have hr : Gamma (1+z) = z*Gamma z := by simpa [add_comm] using Gamma_add_one z hz0
      have he := congrArg (fun u : ℂ => u * conj (Gamma (1+z))) hr
      exact congrArg Complex.re (he.trans (by rw [mul_assoc, h]))
    _ = _ := by
      have hg : z * ((Real.pi:ℂ) / ((Real.sinh (Real.pi*t):ℂ)*I)) =
          ((Real.pi*t/Real.sinh (Real.pi*t):ℝ):ℂ) := by
        dsimp [z]; push_cast [hsh]; field_simp [hshc, Complex.I_ne_zero] <;> ring
      rw [hg, Complex.ofReal_re]

end InverseBinomial

namespace InverseBinomial

noncomputable def momentFun (p : ℝ) (n j : ℕ) (t : ℝ) : ℝ := t^(2*j) * density p n t

noncomputable def moment (p : ℝ) (n j : ℕ) : ℝ := ∫ t in Ioi (0:ℝ), momentFun p n j t

noncomputable def upperFun (p : ℝ) (n j : ℕ) (t : ℝ) : ℝ :=
  match n with
  | 1 => expMon p (2*j+2) t + 1/4 * expMon p (2*j) t
  | 2 => expMon p (2*j+3) t + expMon p (2*j+1) t +
      (1/(2*p)) * (expMon p (2*j+2) t + expMon p (2*j) t)
  | 3 => expMon p (2*j+4) t + 5/2 * expMon p (2*j+2) t + 9/16 * expMon p (2*j) t
  | _ => 0

lemma upperFun_integrable (p : ℝ) (hp : 1 ≤ p) (n j : ℕ) :
    IntegrableOn (upperFun p n j) (Ioi 0) := by
  have h := expMon_integrable p hp
  obtain _ | _ | _ | _ | n := n
  · change IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioi 0)
    exact integrable_zero ℝ ℝ _
  · exact (h _).add ((h _).const_mul _)
  · exact ((h _).add (h _)).add (((h _).add (h _)).const_mul _)
  · exact ((h _).add ((h _).const_mul _)).add ((h _).const_mul _)
  · change IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioi 0)
    exact integrable_zero ℝ ℝ _

lemma momentFun_bounds (p : ℝ) (hp : 0 < p) (n j : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (t : ℝ) (ht : 0 < t) :
    0 ≤ momentFun p n j t ∧ momentFun p n j t ≤ upperFun p n j t := by
  have hq0 : 0 < Real.exp (-(2*p*t)) := Real.exp_pos _
  have hq1 : Real.exp (-(2*p*t)) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith [show 0 < (2:ℝ)*p*t by positivity]
  have hplus : 1 ≤ 1+Real.exp (-(2*p*t)) := by linarith
  have hminus : 0 < 1-Real.exp (-(2*p*t)) := by linarith
  interval_cases n
  · simp only [momentFun, density, upperFun, expMon]
    rw [← mul_div_assoc]
    constructor
    · positivity
    · calc
        _ ≤ t^(2*j)*((t^2+1/4)*Real.exp (-(p*t))) := by
          apply div_le_self (by positivity) hplus
        _ = _ := by rw [pow_add]; ring
  · simp only [momentFun, density, upperFun, expMon]
    rw [← mul_div_assoc]
    constructor
    · positivity
    · have hh := inv_one_sub_exp_bound (2*p*t) (by positivity)
      calc
        _ = (t^(2*j)*((t^3+t)*Real.exp (-(p*t))))*(1/(1-Real.exp (-(2*p*t)))) := by ring
        _ ≤ (t^(2*j)*((t^3+t)*Real.exp (-(p*t))))*(1+1/(2*p*t)) := by
          exact mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by
          simp only [pow_add, pow_one]
          field_simp [hp.ne', ht.ne'] <;> ring
  · simp only [momentFun, density, upperFun, expMon]
    rw [← mul_div_assoc]
    constructor
    · positivity
    · calc
        _ ≤ t^(2*j)*((t^4+(5/2)*t^2+9/16)*Real.exp (-(p*t))) := by
          apply div_le_self (by positivity) hplus
        _ = _ := by simp only [pow_add]; ring

lemma momentFun_integrable (p : ℝ) (hp : 1 ≤ p) (n j : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    IntegrableOn (momentFun p n j) (Ioi 0) := by
  have hmeas : Measurable (momentFun p n j) := by
    unfold momentFun
    exact (measurable_id.pow_const _).mul (density_measurable p n)
  apply (upperFun_integrable p hp n j).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hb := momentFun_bounds p (by linarith) n j hn hn3 t ht
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

lemma moment_le_integral_upper (p : ℝ) (hp : 1 ≤ p) (n j : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    moment p n j ≤ ∫ t in Ioi (0:ℝ), upperFun p n j t := by
  apply integral_mono_ae (momentFun_integrable p hp n j hn hn3) (upperFun_integrable p hp n j)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (momentFun_bounds p (by linarith) n j hn hn3 t ht).2

end InverseBinomial

namespace InverseBinomial

noncomputable def polynomial : ℕ → ℝ → ℝ
  | 1, t => t^2 + 1/4
  | 2, t => t^3 + t
  | 3, t => t^4 + (5/2)*t^2 + 9/16
  | _, _ => 0

lemma momentFun_lower (p : ℝ) (hp : 0 < p) (n j : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (t : ℝ) (ht : 0 < t) :
    (1/2)*expMon p (2*j+n+1) t ≤ momentFun p n j t ∧
      expMon p (2*j+n+1) t - expMon (3*p) (2*j+n+1) t ≤ momentFun p n j t := by
  let a := expMon p (2*j+n+1) t
  let q := Real.exp (-(2*p*t))
  let b := t^(2*j) * polynomial n t * Real.exp (-(p*t))
  have ha : 0 ≤ a := expMon_nonneg p _ ht
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith [show 0 < (2:ℝ)*p*t by positivity]
  have hpoly : t^(n+1) ≤ polynomial n t := by
    interval_cases n <;> simp only [polynomial]
    · norm_num
    · norm_num
      linarith
    · norm_num
      linarith [sq_nonneg t]
  have hab : a ≤ b := by
    dsimp [a,b,expMon]
    rw [show 2*j+n+1 = 2*j+(n+1) by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)
  have hshift : expMon (3*p) (2*j+n+1) t = a*q := by
    have he : Real.exp (-(p*t))*Real.exp (-(2*p*t)) = Real.exp (-(3*p*t)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [a,q,expMon]
    calc
      _ = t^(2*j+n+1)*(Real.exp (-(p*t))*Real.exp (-(2*p*t))) := by
        rw [he]
      _ = _ := by ring
  rw [hshift]
  have hform : momentFun p n j t = b/(if n=2 then 1-q else 1+q) := by
    dsimp only [b, q]
    interval_cases n <;> norm_num [momentFun, density, polynomial] <;> ring
  rw [hform]
  change 1/2*a ≤ _ ∧ a-a*q ≤ _
  by_cases htwo : n=2
  · simp only [htwo, ↓reduceIte]
    have hh : a ≤ b/(1-q) := by
      apply (le_div_iff₀ (by linarith)).2
      have hle := mul_le_mul_of_nonneg_left (show 1-q ≤ 1 by linarith) ha
      simpa using hle.trans (by simpa using hab)
    exact ⟨(by linarith : 1/2*a ≤ a).trans hh,
      (by linarith [mul_nonneg ha hq0] : a-a*q ≤ a).trans hh⟩
  · simp only [htwo, ↓reduceIte]
    have hpq : 0 < 1+q := by linarith
    constructor <;> apply (le_div_iff₀ hpq).2
    · have hle := mul_le_mul_of_nonneg_left (show 1+q ≤ 2 by linarith) (show 0 ≤ 1/2*a by positivity)
      linarith
    · have hle := mul_nonneg ha (sq_nonneg q)
      nlinarith only [hle, hab]

lemma moment_lower_integrals (p : ℝ) (hp : 1 ≤ p) (n j : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    (1/2)*(∫ t in Ioi (0:ℝ), expMon p (2*j+n+1) t) ≤ moment p n j ∧
      (∫ t in Ioi (0:ℝ), expMon p (2*j+n+1) t) -
      (∫ t in Ioi (0:ℝ), expMon (3*p) (2*j+n+1) t) ≤ moment p n j := by
  have hp3 : 1 ≤ 3*p := by linarith
  have hm := momentFun_integrable p hp n j hn hn3
  have hmono := expMon_integrable p hp (2*j+n+1)
  have hshift := expMon_integrable (3*p) hp3 (2*j+n+1)
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae (hmono.const_mul _) hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (momentFun_lower p (by linarith) n j hn hn3 t ht).1
  · rw [← integral_sub hmono hshift]
    apply integral_mono_ae (hmono.sub hshift) hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (momentFun_lower p (by linarith) n j hn hn3 t ht).2

end InverseBinomial

namespace InverseBinomial

noncomputable def expMoment (p : ℝ) (k : ℕ) : ℝ := (k.factorial:ℝ)/p^(k+1)

lemma expMoment_pos (p : ℝ) (hp : 0 < p) (k : ℕ) : 0 < expMoment p k := by
  unfold expMoment
  positivity

lemma expMoment_step (p : ℝ) (hp : 0 < p) (k : ℕ) :
    expMoment p (k+1)*p = expMoment p k*((k:ℝ)+1) := by
  unfold expMoment
  rw [Nat.factorial_succ, pow_succ p (k+1)]
  push_cast
  field_simp

lemma expMoment_two (p : ℝ) (hp : 0 < p) (k : ℕ) :
    expMoment p (k+2)*p^2 = expMoment p k * ((k:ℝ)+1)*((k:ℝ)+2) := by
  have h1 := expMoment_step p hp k
  have h2 := expMoment_step p hp (k+1)
  push_cast at h2
  calc
    _ = (expMoment p (k+2)*p)*p := by ring
    _ = (expMoment p (k+1)*(k+1+1 : ℝ))*p := by rw [h2]
    _ = (expMoment p (k+1)*p)*(k+2:ℝ) := by ring
    _ = _ := by rw [h1]

lemma expMoment_four (p : ℝ) (hp : 0 < p) (k : ℕ) :
    expMoment p (k+4)*p^4 =
      expMoment p k * (((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)) := by
  have h1 := expMoment_two p hp k
  have h2 := expMoment_two p hp (k+2)
  push_cast at h2
  calc
    _ = (expMoment p (k+4)*p^2)*p^2 := by ring
    _ = (expMoment p (k+2)*(k+2+1:ℝ)*(k+2+2:ℝ))*p^2 := by rw [h2]
    _ = (expMoment p (k+2)*p^2)*(k+3:ℝ)*(k+4:ℝ) := by ring
    _ = _ := by rw [h1]; ring

lemma expMoment_two_bound (p : ℝ) (hp : 0 < p) (hp2 : p^2 ≤ 10) (k : ℕ) (jv d : ℝ)
    (hd : 0 < d) (hjv : 0 < jv) (hprod : d*jv ≤ ((k:ℝ)+1)*((k:ℝ)+2)) :
    expMoment p k ≤ (10/d)/jv * expMoment p (k+2) := by
  have hpos := (expMoment_pos p hp k).le
  have hbase := (expMoment_pos p hp (k+2)).le
  have hmul := mul_le_mul_of_nonneg_left hprod hpos
  have hp2mul := mul_le_mul_of_nonneg_left hp2 hbase
  have hc : expMoment p k * (d*jv) ≤ 10 * expMoment p (k+2) := by
    nlinarith only [hmul, hp2mul, expMoment_two p hp k]
  apply (le_of_mul_le_mul_right _ (mul_pos hd hjv))
  convert hc using 1
  field_simp <;> ring

lemma expMoment_four_bound (p : ℝ) (hp : 0 < p) (hp2 : p^2 ≤ 10) (k : ℕ) (jv d : ℝ)
    (hd : 0 < d) (hjv : 0 < jv) (hprod : d*jv ≤ ((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)) :
    expMoment p k ≤ (100/d)/jv * expMoment p (k+4) := by
  have hpos := (expMoment_pos p hp k).le
  have hbase := (expMoment_pos p hp (k+4)).le
  have hmul := mul_le_mul_of_nonneg_left hprod hpos
  have hp4 : p^4 ≤ 100 := by
    have hh := pow_le_pow_left₀ (sq_nonneg p) hp2 2
    nlinarith only [hh]
  have hp4mul := mul_le_mul_of_nonneg_left hp4 hbase
  have hc : expMoment p k * (d*jv) ≤ 100 * expMoment p (k+4) := by
    nlinarith only [hmul, hp4mul, expMoment_four p hp k]
  apply (le_of_mul_le_mul_right _ (mul_pos hd hjv))
  convert hc using 1
  field_simp <;> ring

lemma integral_add_on_pos (f g : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    (∫ t in Ioi (0:ℝ), f t + g t) = (∫ t in Ioi (0:ℝ), f t) + ∫ t in Ioi (0:ℝ), g t :=
  integral_add hf hg

lemma integral_upper_formula (p : ℝ) (hp : 1 ≤ p) (n j : ℕ) :
    (∫ t in Ioi (0:ℝ), upperFun p n j t) =
      match n with
      | 1 => expMoment p (2*j+2) + 1/4 * expMoment p (2*j)
      | 2 => expMoment p (2*j+3) + expMoment p (2*j+1) +
          (1/(2*p)) * (expMoment p (2*j+2) + expMoment p (2*j))
      | 3 => expMoment p (2*j+4) + 5/2 * expMoment p (2*j+2) + 9/16 * expMoment p (2*j)
      | _ => 0 := by
  have hB : ∀ k, ∫ t in Ioi (0:ℝ), expMon p k t = expMoment p k := fun k => integral_expMon p (by linarith) k
  have h := expMon_integrable p hp
  obtain _ | _ | _ | _ | n := n
  · change (∫ _t : ℝ in Ioi 0, (0:ℝ)) = 0
    exact integral_zero _ _
  · simp only [upperFun]
    rw [integral_add_on_pos _ _ (h _) ((h _).const_mul _), integral_const_mul, hB, hB]
  · simp only [upperFun]
    let f := fun t => expMon p (2*j+3) t + expMon p (2*j+1) t
    let g := fun t => expMon p (2*j+2) t + expMon p (2*j) t
    have hf : IntegrableOn f (Ioi 0) := (h _).add (h _)
    have hg : IntegrableOn g (Ioi 0) := (h _).add (h _)
    change (∫ t in Ioi (0:ℝ), f t + (1/(2*p))*g t) = _
    rw [integral_add_on_pos f _ hf (hg.const_mul _), integral_const_mul]
    dsimp [f,g]
    rw [integral_add_on_pos _ _ (h _) (h _), integral_add_on_pos _ _ (h _) (h _), hB, hB, hB, hB]
  · simp only [upperFun]
    let f := fun t => expMon p (2*j+4) t + 5/2 * expMon p (2*j+2) t
    have hf : IntegrableOn f (Ioi 0) := (h _).add ((h _).const_mul _)
    change (∫ t in Ioi (0:ℝ), f t + (9/16)*expMon p (2*j) t) = _
    rw [integral_add_on_pos f _ hf ((h _).const_mul _)]
    dsimp [f]
    rw [integral_add_on_pos _ _ (h _) ((h _).const_mul _), integral_const_mul, integral_const_mul, hB, hB, hB]
  · change (∫ _t : ℝ in Ioi 0, (0:ℝ)) = 0
    exact integral_zero _ _

end InverseBinomial

namespace InverseBinomial

lemma scaled_adjacent (p : ℝ) (hp : 0 < p) (k : ℕ) :
    (1/(2*p))*expMoment p k = expMoment p (k+1)/(2*((k:ℝ)+1)) := by
  have h := expMoment_step p hp k
  field_simp
  linarith

lemma moment_upper_num (p : ℝ) (hp : 1 ≤ p) (hp2 : p^2 ≤ 10) (n j : ℕ)
    (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    moment p n j ≤ expMoment p (2*j+n+1) * (1+5/((j:ℝ)+1)) := by
  have hp0 : 0 < p := by linarith
  have hj : 0 ≤ (j:ℝ) := by positivity
  have hj1 : 0 < (j:ℝ)+1 := by positivity
  have M := moment_le_integral_upper p hp n j hn hn3
  rw [integral_upper_formula p hp] at M
  interval_cases n
  · have h := expMoment_two_bound p hp0 hp2 (2*j) ((j:ℝ)+1) 2 (by norm_num) hj1 (by
      push_cast
      nlinarith [sq_nonneg (j:ℝ)])
    have hm : 0 ≤ expMoment p (2*j+2) / ((j:ℝ)+1) := by
      exact div_nonneg (expMoment_pos p hp0 _).le hj1.le
    change moment p 1 j ≤ expMoment p (2*j+2) * (1+5/((j:ℝ)+1))
    change moment p 1 j ≤ expMoment p (2*j+2) + 1/4 * expMoment p (2*j) at M
    linear_combination (norm := ring_nf) M + (1/4:ℝ)*h + (15/4:ℝ)*hm <;> norm_num
  · have h2 := expMoment_two_bound p hp0 hp2 (2*j+1) ((j:ℝ)+1) 6 (by norm_num) hj1 (by
      push_cast
      nlinarith [sq_nonneg (j:ℝ)])
    have hp1 : (1/(2*p))*expMoment p (2*j+2) ≤ (1/4)/((j:ℝ)+1)*expMoment p (2*j+3) := by
      rw [scaled_adjacent p hp0]
      have hh : (1:ℝ)/(2*(((2*j+2 : ℕ):ℝ)+1)) ≤ (1/4)/((j:ℝ)+1) := by
        push_cast
        apply (div_le_div_iff₀ (by positivity) hj1).2
        linarith
      simpa [div_eq_inv_mul, mul_comm, mul_assoc, mul_left_comm] using
        mul_le_mul_of_nonneg_right hh (expMoment_pos p hp0 (2*j+3)).le
    have hp3 : (1/(2*p))*expMoment p (2*j) ≤ (5/6)/((j:ℝ)+1)*expMoment p (2*j+3) := by
      rw [scaled_adjacent p hp0]
      have hh : expMoment p (2*j+1)/(2*(((2*j : ℕ):ℝ)+1)) ≤ expMoment p (2*j+1)/2 := by
        apply div_le_div_of_nonneg_left (expMoment_pos p hp0 _).le (by norm_num)
        push_cast
        linarith
      calc
        _ ≤ _ := hh
        _ ≤ _ := by
          have hh2 := div_le_div_of_nonneg_right h2 (show 0 ≤ (2:ℝ) by norm_num)
          convert hh2 using 1 <;> ring
    have hm : 0 ≤ expMoment p (2*j+3) / ((j:ℝ)+1) := by
      exact div_nonneg (expMoment_pos p hp0 _).le hj1.le
    change moment p 2 j ≤ expMoment p (2*j+3) * (1+5/((j:ℝ)+1))
    change moment p 2 j ≤ expMoment p (2*j+3) + expMoment p (2*j+1) +
          (1/(2*p)) * (expMoment p (2*j+2) + expMoment p (2*j)) at M
    linear_combination (norm := ring_nf) M + h2 + hp1 + hp3 + (9/4:ℝ)*hm <;> norm_num
  · have h2 := expMoment_two_bound p hp0 hp2 (2*j+2) ((j:ℝ)+1) 12 (by norm_num) hj1 (by
      push_cast
      nlinarith [sq_nonneg (j:ℝ)])
    have h4 := expMoment_four_bound p hp0 hp2 (2*j) ((j:ℝ)+1) 24 (by norm_num) hj1 (by
      push_cast
      calc
        (24:ℝ)*((j:ℝ)+1) = ((j:ℝ)+1)*2*3*4 := by ring
        _ ≤ _ := by gcongr <;> linarith)
    have hm : 0 ≤ expMoment p (2*j+4) / ((j:ℝ)+1) := by
      exact div_nonneg (expMoment_pos p hp0 _).le hj1.le
    change moment p 3 j ≤ expMoment p (2*j+4) * (1+5/((j:ℝ)+1))
    change moment p 3 j ≤ expMoment p (2*j+4) + (5/2) * expMoment p (2*j+2) + (9/16)*expMoment p (2*j) at M
    linear_combination (norm := ring_nf) M + (5/2:ℝ)*h2 + (9/16:ℝ)*h4 + (55/96:ℝ)*hm <;> norm_num

end InverseBinomial

namespace InverseBinomial

lemma expMoment_scale (p : ℝ) (hp : 0 < p) (k : ℕ) :
    expMoment (3*p) k = expMoment p k/(3:ℝ)^(k+1) := by
  unfold expMoment
  rw [mul_pow]
  field_simp

lemma nat_le_three_pow (j : ℕ) : (j:ℝ)+1 ≤ 3^(j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      push_cast
      rw [show j+1+1 = (j+1)+1 by rfl, pow_succ]
      linarith [show 0 ≤ (j:ℝ) by positivity]

noncomputable def momentRatio (p : ℝ) (n j : ℕ) : ℝ :=
  moment p n j / expMoment p (2*j+n+1)

lemma momentRatio_specs (p : ℝ) (hp : 1 ≤ p) (hp2 : p^2 ≤ 10) (n j : ℕ)
    (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    1/2 ≤ momentRatio p n j ∧ |momentRatio p n j-1| ≤ 5/((j:ℝ)+1) := by
  have hp0 : 0 < p := by linarith
  let L := expMoment p (2*j+n+1)
  have hL : 0 < L := expMoment_pos p hp0 _
  have hlow := moment_lower_integrals p hp n j hn hn3
  rw [integral_expMon p hp0, integral_expMon (3*p) (by positivity)] at hlow
  change 1/2*L ≤ moment p n j ∧ L-expMoment (3*p) (2*j+n+1) ≤ moment p n j at hlow
  have hscale : expMoment (3*p) (2*j+n+1) ≤ L / ((j:ℝ)+1) := by
    rw [expMoment_scale p hp0]
    apply div_le_div_of_nonneg_left hL.le (by positivity)
    exact (nat_le_three_pow j).trans (pow_le_pow_right₀ (show (1:ℝ)≤3 by norm_num) (by omega))
  have hnorm : 1-(1:ℝ)/((j:ℝ)+1) ≤ momentRatio p n j := by
    unfold momentRatio
    apply (le_div_iff₀ hL).2
    have hh := (sub_le_sub_left hscale L).trans hlow.2
    convert hh using 1 <;> ring
  have hup : momentRatio p n j ≤ 1+5/((j:ℝ)+1) := by
    unfold momentRatio
    apply (div_le_iff₀ hL).2
    rw [mul_comm]
    exact moment_upper_num p hp hp2 n j hn hn3
  constructor
  · exact (le_div_iff₀ hL).2 hlow.1
  · apply abs_le.mpr
    have hd := div_le_div_of_nonneg_right (show (1:ℝ)≤5 by norm_num) (show 0 ≤ ((j:ℝ)+1) by positivity)
    exact ⟨by linarith [hnorm, hd], by linarith [hup]⟩

end InverseBinomial

namespace InverseBinomial

open Complex
open scoped ComplexConjugate

noncomputable def davisWeight (n : ℕ) (t : ℝ) : ℝ :=
  ‖Gamma (((((n:ℝ)+2)/2:ℝ):ℂ)+(t:ℂ)*I)‖^2

lemma norm_affine_sq (u t : ℝ) : ‖(u:ℂ)+(t:ℂ)*I‖^2 = u^2+t^2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq, Complex.mul_re, Complex.mul_im, pow_two]

lemma gamma_norm_step (u t : ℝ) (ht : 0 < t) :
    ‖Gamma (((u+1:ℝ):ℂ)+(t:ℂ)*I)‖^2 = (u^2+t^2)*‖Gamma ((u:ℂ)+(t:ℂ)*I)‖^2 := by
  let z : ℂ := (u:ℂ)+(t:ℂ)*I
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp [z, Complex.mul_im] at h
    exact ht.ne' h
  have hcast : ((u+1:ℝ):ℂ)+(t:ℂ)*I = z+1 := by dsimp [z]; push_cast; ring
  rw [hcast, Gamma_add_one z hz, norm_mul, mul_pow]
  rw [norm_affine_sq]

lemma cosh_factor (v : ℝ) : Real.cosh v = Real.exp v * (1+Real.exp (-(2*v)))/2 := by
  rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
  congr 2 <;> ring

lemma sinh_factor (v : ℝ) : Real.sinh v = Real.exp v * (1-Real.exp (-(2*v)))/2 := by
  rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
  congr 2 <;> ring

lemma davisWeight_eq_density (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (t : ℝ) (ht : 0 < t) :
    davisWeight n t = (2*Real.pi)*density Real.pi n t := by
  have hev : Real.exp (-(2*Real.pi*t)) = Real.exp (-(2*(Real.pi*t))) := by congr 1; ring
  have hp : 0 < Real.pi*t := by positivity [Real.pi_pos]
  have hd : Real.exp (-(2*(Real.pi*t))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have he := Real.exp_pos (Real.pi*t)
  have hnexp : Real.exp (-(Real.pi*t)) = (Real.exp (Real.pi*t))⁻¹ := Real.exp_neg _
  have hg1 := gamma_norm_step (1/2) t ht
  have hg2 := gamma_norm_step 1 t ht
  have hg3 := gamma_norm_step (3/2) t ht
  norm_num at hg1 hg2 hg3
  interval_cases n
  · norm_num [davisWeight, density]
    rw [hg1, gamma_half_norm, cosh_factor, hev, hnexp]
    field_simp [he.ne', show 0 < 1+Real.exp (-(2*(Real.pi*t))) by positivity] <;> ring
  · norm_num [davisWeight, density]
    rw [hg2, gamma_one_norm t ht, sinh_factor, hev, hnexp]
    field_simp [he.ne', (sub_pos.mpr hd).ne'] <;> ring
  · norm_num [davisWeight, density]
    rw [hg3, hg1, gamma_half_norm, cosh_factor, hev, hnexp]
    field_simp [he.ne', show 0 < 1+Real.exp (-(2*(Real.pi*t))) by positivity] <;> ring

lemma davisWeight_even (n : ℕ) : Function.Even (davisWeight n) := by
  intro t
  unfold davisWeight
  have h : (((((n:ℝ)+2)/2:ℝ):ℂ)+((-t:ℝ):ℂ)*I) = conj (((((n:ℝ)+2)/2:ℝ):ℂ)+(t:ℂ)*I) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rw [h, Gamma_conj, norm_conj]

end InverseBinomial

namespace InverseBinomial

lemma whole_weighted (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (F : ℝ → ℝ) (hF : Function.Even F) :
    (∫ t, F t*davisWeight n t) = (4*Real.pi)*(∫ t in Ioi (0:ℝ), F t*density Real.pi n t) := by
  have he : Function.Even (fun t => F t*davisWeight n t) := by
    intro t
    change F (-t)*davisWeight n (-t) = _
    rw [hF t, davisWeight_even n t]
  have ha : (fun t => F t*davisWeight n t) = (fun t => F |t| * davisWeight n |t|) := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht)]
      exact (he t).symm
  rw [ha]
  have hAbs := integral_comp_abs (f := fun t => F t*davisWeight n t)
  rw [hAbs]
  have h : (∫ t in Ioi (0:ℝ), F t*davisWeight n t) =
      (∫ t in Ioi (0:ℝ), (2*Real.pi)*(F t*density Real.pi n t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change F t*davisWeight n t = (2*Real.pi)*(F t*density Real.pi n t)
    rw [davisWeight_eq_density n hn hn3 t ht]
    ring
  rw [h, integral_const_mul]
  ring

lemma even_power_two_mul (m : ℕ) : Function.Even (fun t : ℝ => t^(2*m)) := by
  intro t
  simp only [pow_mul, neg_sq]

lemma even_shifted (c : ℝ) (m : ℕ) : Function.Even (fun t : ℝ => (c+t^2)^m) := by
  intro t
  simp [neg_sq]

noncomputable def davisEven (n m : ℕ) : ℝ :=
  (∫ t, t^(2*m)*davisWeight n t)/(∫ t, davisWeight n t)

noncomputable def davisShifted (n m : ℕ) : ℝ :=
  (∫ t, ((n:ℝ)^2/4+t^2)^m*davisWeight n t)/(∫ t, davisWeight n t)

lemma shifted_integral_sum (p : ℝ) (hp : 1 ≤ p) (n m : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (c : ℝ) :
    (∫ t in Ioi (0:ℝ), (c+t^2)^m*density p n t) =
      ∑ i ∈ Finset.range (m+1), ((m.choose i : ℕ):ℝ)*c^i*moment p n (m-i) := by
  have hf : (fun t : ℝ => (c+t^2)^m*density p n t) =
      (fun t => ∑ i ∈ Finset.range (m+1), ((m.choose i : ℕ):ℝ)*c^i*momentFun p n (m-i) t) := by
    funext t
    rw [add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [momentFun, pow_mul]
    ring
  rw [hf, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul]
    rfl
  · intro i hi
    exact (momentFun_integrable p hp n (m-i) hn hn3).const_mul _

lemma davis_ratio_sum (n m : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    davisShifted n m / davisEven n m =
      (∑ i ∈ Finset.range (m+1), ((m.choose i : ℕ):ℝ)*((n:ℝ)^2/4)^i*moment Real.pi n (m-i)) /
        moment Real.pi n m := by
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hp2 : Real.pi^2 ≤ 10 := by
    nlinarith [Real.pi_lt_d2, mul_self_le_mul_self (le_of_lt Real.pi_pos) (le_of_lt Real.pi_lt_d2)]
  have hpos (j : ℕ) : 0 < moment Real.pi n j := by
    have h := (momentRatio_specs Real.pi hp hp2 n j hn hn3).1
    have hL := expMoment_pos Real.pi Real.pi_pos (2*j+n+1)
    unfold momentRatio at h
    have hq := (le_div_iff₀ hL).1 h
    linarith
  have hmass := whole_weighted n hn hn3 (fun _ => 1) (by intro t; rfl)
  simp only [one_mul] at hmass
  have hmass' : 0 < ∫ t, davisWeight n t := by
    rw [hmass]
    have h0 := hpos 0
    simp [moment, momentFun] at h0
    positivity
  unfold davisShifted davisEven
  rw [whole_weighted n hn hn3 _ (even_shifted _ _), whole_weighted n hn hn3 _ (even_power_two_mul _),
    shifted_integral_sum Real.pi hp n m hn hn3]
  change ((4*Real.pi)*_/(∫ t, davisWeight n t)) / ((4*Real.pi)*moment Real.pi n m/(∫ t, davisWeight n t)) = _
  field_simp [hmass'.ne', (hpos m).ne', Real.pi_pos.ne']

end InverseBinomial

namespace InverseBinomial

/-- Davis's explicit-constant question for the remaining positive orders 1, 2 and 3.
The definitions are normalized whole-line Gamma moments, as in the source. -/
theorem davis_small_order (n m : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) (hm : n^2 ≤ m) :
    |davisShifted n m / davisEven n m - 1 - Real.pi^2 * (n:ℝ)^2 / (16*(m:ℝ))| ≤
      30*(n:ℝ)^4/(m:ℝ)^2 := by
  let p := Real.pi
  let c := (n:ℝ)^2/4
  have hp : 1 ≤ p := by dsimp [p]; linarith [Real.pi_gt_three]
  have hp0 : 0 < p := by linarith
  have hp2 : p^2 ≤ 10 := by
    dsimp [p]
    nlinarith [mul_self_le_mul_self Real.pi_pos.le Real.pi_lt_d2.le]
  let δ := momentRatio p n
  have ht j := momentRatio_specs p hp hp2 n j hn hn3
  have hmp : 0 < moment p n m := by
    have h := (ht m).1
    unfold momentRatio at h
    have hbase := expMoment_pos p hp0 (2*m+n+1)
    have hq := (le_div_iff₀ hbase).1 h
    linarith
  have hsum : (∑ i ∈ Finset.range (m+1), baseTerm p c n m i * (δ (m-i) / δ m)) =
      (∑ i ∈ Finset.range (m+1), ((m.choose i : ℕ):ℝ)*c^i*moment p n (m-i)) / moment p n m := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    unfold baseTerm δ momentRatio
    have L1 := (gammaMoment_pos p hp0 n m).ne'
    have L2 := (gammaMoment_pos p hp0 n (m-i)).ne'
    change ↑(m.choose i)*c^i*gammaMoment p n (m-i)/gammaMoment p n m *
        ((moment p n (m-i)/gammaMoment p n (m-i))/(moment p n m/gammaMoment p n m)) = _
    field_simp [L1, L2, hmp.ne'] <;> ring
  rw [davis_ratio_sum n m hn hn3]
  change |(∑ i ∈ Finset.range (m+1), ((m.choose i : ℕ):ℝ)*c^i*moment p n (m-i))/moment p n m
    - 1 - p^2*(n:ℝ)^2/(16*(m:ℝ))| ≤ _
  rw [← hsum]
  exact correction_bound p hp0 hp2 n m hn hn3 hm δ (fun j => (ht j).1) (fun j => (ht j).2)

end InverseBinomial

#print axioms InverseBinomial.davis_small_order
