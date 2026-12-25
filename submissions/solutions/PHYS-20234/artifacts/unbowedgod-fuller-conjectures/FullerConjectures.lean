import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Hildebrand's conjectures on the Fuller problem: S is true, Problem 1 is solved, G is false

Source: R. Hildebrand, "An open problem of optimal control theory", J. Math. Sci. (N.Y.) 121 (2004)
2178-2220; Russian text: Itogi Nauki i Tekhniki. Ser. Sovrem. Mat. Pril. Temat. Obz. 110 (2006)
197-264. Page numbers below refer to the Russian text.

* `conjectureS`              Conjecture S (p. 225), all four assertions, all `λ ∈ (0,1)`, `n ≥ 1`.
* `problem1`                 Problem 1 (p. 233).
* `not_conjectureG`          Conjecture G (p. 224) is false.
* `fsum_zeros`               for the control sequence 1,2,1,2 and `h = (7/10,1/10,1/10,1/10)`, all
                             weights and all `n ≥ 4`: at least `n + 3` real zeros, not `n - 1`.
* `conjectureG_fails_on_24`  the same with the affine constraints of (24), `n = 2d`,
                             `σ = (-1)^{d-1}`, every `d ≥ 2`.
* `conjectureG_two_chains`   Conjecture G is true for all 2-chains.
* `printed_formula_fails`    the exponents printed in Conjecture S are misprinted signs.

Proof idea for S. With `t = e^{-x}`, `(1-t)^{n+1} w_s^{(n)}` is up to sign a sum of powers of `t`
with exponents `λ+k`, `1-λ+k` (negative coefficients) and `1, …, n` (positive coefficients), so it
has `2n` sign changes. Descartes' rule for real exponents bounds the number of its zeros by `2n`,
and `n+1` of them sit at `t = 1`. Rolle's theorem gives the `n-1` remaining ones and the signs.
-/

open Real Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Fuller

/-! ### Rolle's theorem for finite sets of zeros -/

lemma rolle_finset_strong {F F1 : ℝ → ℝ}
    (h : ∀ a b, a < b → F a = 0 → F b = 0 → ∃ c ∈ Ioo a b, F1 c = 0)
    (S : Finset ℝ) (hS : ∀ z ∈ S, F z = 0) :
    ∃ T : Finset ℝ, S.card ≤ T.card + 1 ∧
      ∀ t ∈ T, F1 t = 0 ∧ t ∉ S ∧ (∃ s ∈ S, t < s) ∧ ∃ s ∈ S, s < t := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a S hmax ih =>
    obtain ⟨T, hc, hT⟩ := ih (fun z hz => hS z (Finset.mem_insert_of_mem hz))
    have haS : a ∉ S := fun ha => lt_irrefl _ (hmax a ha)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp⟩
    · have hm := S.max'_mem hne
      obtain ⟨c, ⟨hc1, hc2⟩, hc0⟩ := h (S.max' hne) a (hmax _ hm)
        (hS _ (Finset.mem_insert_of_mem hm)) (hS a (Finset.mem_insert_self _ _))
      have hcT : c ∉ T := by
        intro hcT
        obtain ⟨_, _, ⟨s, hs, hlt⟩, _⟩ := hT c hcT
        exact absurd (S.le_max' s hs) (not_le.2 (hc1.trans hlt))
      refine ⟨insert c T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem hcT]; omega
      · intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · refine ⟨hc0, ?_, ⟨a, Finset.mem_insert_self _ _, hc2⟩,
            S.max' hne, Finset.mem_insert_of_mem hm, hc1⟩
          intro hmem
          rcases Finset.mem_insert.1 hmem with h' | h'
          · exact absurd hc2 (by rw [h']; exact lt_irrefl _)
          · exact absurd (S.le_max' _ h') (not_le.2 hc1)
        · obtain ⟨h1, h2, ⟨s, hs, hlt⟩, s', hs', hlt'⟩ := hT t ht
          refine ⟨h1, ?_, ⟨s, Finset.mem_insert_of_mem hs, hlt⟩,
            s', Finset.mem_insert_of_mem hs', hlt'⟩
          intro hmem
          rcases Finset.mem_insert.1 hmem with h' | h'
          · exact absurd (hmax s hs) (by rw [← h']; exact not_lt.2 hlt.le)
          · exact h2 h'

lemma rolle_finset {F F1 : ℝ → ℝ}
    (h : ∀ a b, a < b → F a = 0 → F b = 0 → ∃ c ∈ Ioo a b, F1 c = 0)
    (S : Finset ℝ) (hS : ∀ z ∈ S, F z = 0) :
    ∃ T : Finset ℝ, S.card ≤ T.card + 1 ∧ ∀ t ∈ T, F1 t = 0 ∧ t ∉ S := by
  obtain ⟨T, h1, h2⟩ := rolle_finset_strong h S hS
  exact ⟨T, h1, fun t ht => ⟨(h2 t ht).1, (h2 t ht).2.1⟩⟩

/-! ### A Descartes rule for exponential sums -/

variable {ι : Type*}

/-- The exponential sum `∑ a_i e^{-α_i x}`. -/
def EP (S : Finset ι) (a α : ι → ℝ) (x : ℝ) : ℝ := ∑ i ∈ S, a i * exp (-(α i) * x)

lemma hasDerivAt_EP (S : Finset ι) (a α : ι → ℝ) (x : ℝ) :
    HasDerivAt (EP S a α) (EP S (fun i => -(α i) * a i) α x) x := by
  unfold EP
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun y : ℝ => -(α i) * y) (-(α i)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(α i))
  have := (h1.exp).const_mul (a i)
  convert this using 1
  ring

lemma EP_twist (S : Finset ι) (a α : ι → ℝ) (β x : ℝ) :
    EP S (fun i => (β - α i) * a i) α x
      = EP S (fun i => -(α i) * a i) α x + β * EP S a α x := by
  unfold EP
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Rolle for the twisted derivative `F' + β F`. -/
lemma rolle_twist {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (β a b : ℝ) (hab : a < b)
    (ha : F a = 0) (hb : F b = 0) : ∃ c ∈ Ioo a b, F' c + β * F c = 0 := by
  have hd : ∀ x, HasDerivAt (fun y => exp (β * y) * F y) (exp (β * x) * (F' x + β * F x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have := (h1.exp).fun_mul (hF x)
    convert this using 1
    ring
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (by simp [ha, hb]) (fun x _ => hd x)
  exact ⟨c, hc, (mul_eq_zero.1 h0).resolve_left (exp_pos _).ne'⟩

lemma EP_rolle (S : Finset ι) (a α : ι → ℝ) (β : ℝ) (p q : ℝ) (hpq : p < q)
    (hp : EP S a α p = 0) (hq : EP S a α q = 0) :
    ∃ c ∈ Ioo p q, EP S (fun i => (β - α i) * a i) α c = 0 := by
  obtain ⟨c, hc, h⟩ := rolle_twist (hasDerivAt_EP S a α) β p q hpq hp hq
  exact ⟨c, hc, by rw [EP_twist]; exact h⟩

/-- Descartes' rule: if multiplying the coefficients by `∏ (β_j - α_i)` makes them all positive,
then the sum has at most as many zeros as there are separators `β_j`. -/
theorem descartes (S : Finset ι) (hS : S.Nonempty) (α : ι → ℝ) (L : List ℝ) :
    ∀ a : ι → ℝ, (∀ i ∈ S, 0 < (L.map fun β => β - α i).prod * a i) →
      ∀ Z : Finset ℝ, (∀ z ∈ Z, EP S a α z = 0) → Z.card ≤ L.length := by
  induction L with
  | nil =>
    intro a ha Z hZ
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · exfalso
      have : 0 < EP S a α z := by
        unfold EP
        exact Finset.sum_pos (fun i hi => mul_pos (by simpa using ha i hi) (exp_pos _)) hS
      exact this.ne' (hZ z hz)
  | cons β L ih =>
    intro a ha Z hZ
    obtain ⟨T, hc, hT⟩ := rolle_finset (EP_rolle S a α β) Z hZ
    have := ih (fun i => (β - α i) * a i) (fun i hi => by
      have := ha i hi
      simp only [List.map_cons, List.prod_cons] at this
      calc 0 < (β - α i) * (L.map fun β => β - α i).prod * a i := this
        _ = _ := by ring) T
      (fun t ht => (hT t ht).1)
    simp only [List.length_cons]
    omega

/-- The function `1 - e^{-x}`. -/
def E (x : ℝ) : ℝ := 1 - exp (-x)

lemma E_zero : E 0 = 0 := by simp [E]

lemma E_ne {x : ℝ} (hx : x ≠ 0) : E x ≠ 0 := by
  unfold E
  intro h
  have : exp (-x) = 1 := by linarith
  rw [exp_eq_one_iff] at this
  exact hx (by linarith)

lemma hasDerivAt_E (x : ℝ) : HasDerivAt E (exp (-x)) x := by
  unfold E
  have := ((hasDerivAt_neg x).exp).const_sub 1
  simpa using this

lemma contDiff_E : ContDiff ℝ ∞ E := by
  unfold E
  exact contDiff_const.sub (contDiff_neg.exp)

/-- Descartes' rule with a zero of order `M` at the origin: if the exponential sum equals
`(1 - e^{-x})^M G(x)` with `G` smooth, then `M` plus the number of zeros of `G`
(a zero of `G` at `0` included) is at most the number of separators. -/
theorem descartes_order (S : Finset ι) (hS : S.Nonempty) (α : ι → ℝ) (M : ℕ) :
    ∀ (L : List ℝ) (a : ι → ℝ) (G : ℝ → ℝ), ContDiff ℝ ∞ G →
      (∀ i ∈ S, 0 < (L.map fun β => β - α i).prod * a i) →
      (∀ x, EP S a α x = E x ^ M * G x) →
      ∀ Z : Finset ℝ, (∀ z ∈ Z, G z = 0) → Z.card + M ≤ L.length := by
  induction M with
  | zero =>
    intro L a G _ ha hF Z hZ
    simpa using descartes S hS α L a ha Z (fun z hz => by rw [hF]; simp [hZ z hz])
  | succ M ih =>
    intro L a G hG ha hF Z hZ
    cases L with
    | nil =>
      exfalso
      have := descartes S hS α [] a ha {0} (fun z hz => by
        rw [Finset.mem_singleton.1 hz, hF, E_zero]; simp)
      simp at this
    | cons β L =>
      have hGd : ∀ x, HasDerivAt G (deriv G x) x := fun x =>
        ((hG.differentiable (by simp)) x).hasDerivAt
      have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hG).2
      set G1 : ℝ → ℝ := fun x => (M + 1) * exp (-x) * G x + E x * (deriv G x + β * G x) with hG1
      have hF1 : ∀ x, EP S (fun i => (β - α i) * a i) α x = E x ^ M * G1 x := by
        intro x
        rw [EP_twist]
        have h1 : HasDerivAt (EP S a α)
            ((M + 1 : ℕ) * E x ^ M * exp (-x) * G x + E x ^ (M + 1) * deriv G x) x := by
          have h2 := ((hasDerivAt_E x).fun_pow (M + 1)).fun_mul (hGd x)
          have h3 : EP S a α = fun x => E x ^ (M + 1) * G x := funext hF
          rw [h3]
          simpa using h2
        rw [(hasDerivAt_EP S a α x).unique h1, hF, hG1]
        push_cast
        ring
      have hG1c : ContDiff ℝ ∞ G1 := by
        have he : ContDiff ℝ ∞ (fun x : ℝ => exp (-x)) := contDiff_neg.exp
        exact ((contDiff_const.mul he).mul hG).add
          (contDiff_E.mul (hG'.add (contDiff_const.mul hG)))
      have hpos : ∀ i ∈ S, 0 < (L.map fun β => β - α i).prod * ((β - α i) * a i) := by
        intro i hi
        have := ha i hi
        simp only [List.map_cons, List.prod_cons] at this
        calc 0 < (β - α i) * (L.map fun β => β - α i).prod * a i := this
          _ = _ := by ring
      -- zeros of the exponential sum: `Z ∪ {0}`
      have hZ0 : ∀ z ∈ insert 0 Z, EP S a α z = 0 := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [hF, E_zero]; simp
        · rw [hF, hZ z hz]; simp
      obtain ⟨T, hc, hT⟩ := rolle_finset (EP_rolle S a α β) (insert 0 Z) hZ0
      have hTG : ∀ t ∈ T, G1 t = 0 ∧ t ≠ 0 := by
        intro t ht
        have ht0 : t ≠ 0 := fun h => (hT t ht).2 (by simp [h])
        have := (hT t ht).1
        rw [hF1] at this
        exact ⟨(mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (E_ne ht0)), ht0⟩
      by_cases h0 : (0 : ℝ) ∈ Z
      · have h0T : (0 : ℝ) ∉ T := fun h => (hTG 0 h).2 rfl
        have := ih L (fun i => (β - α i) * a i) G1 hG1c hpos hF1 (insert 0 T) (by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · simp [hG1, hZ 0 h0, E_zero]
          · exact (hTG z hz).1)
        rw [Finset.card_insert_of_notMem h0T] at this
        rw [Finset.insert_eq_of_mem h0] at hc
        simp only [List.length_cons]
        omega
      · have := ih L (fun i => (β - α i) * a i) G1 hG1c hpos hF1 T (fun z hz => (hTG z hz).1)
        rw [Finset.card_insert_of_notMem h0] at hc
        simp only [List.length_cons]
        omega

/-! ### The functions `w_λ` and `w_s(·; λ)` of the paper -/

/-- `w_λ(x) = (1 - e^{-λx}) / (1 - e^{-x})`, with the value `w_λ(0) = λ` of (17). -/
def w (lam x : ℝ) : ℝ := if x = 0 then lam else (1 - exp (-(lam * x))) / (1 - exp (-x))

/-- `w_s(x; λ) = w_λ(x) + w_{1-λ}(x) - 1`. -/
def ws (lam x : ℝ) : ℝ := w lam x + w (1 - lam) x - 1

/-- `(1 - e^{-λx}) / x`, continued analytically to `x = 0`. -/
def phi (lam : ℝ) : ℝ → ℝ := dslope (fun x => 1 - exp (-(lam * x))) 0

lemma phi_of_ne (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    phi lam x = (1 - exp (-(lam * x))) / x := by
  unfold phi
  rw [dslope_of_ne _ hx, slope_def_field]
  simp

lemma phi_zero (lam : ℝ) : phi lam 0 = lam := by
  unfold phi
  rw [dslope_same]
  have h1 : HasDerivAt (fun y : ℝ => -(lam * y)) (-lam) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
  have := (h1.exp).const_sub 1
  simpa using this.deriv

lemma phi_analytic (lam x : ℝ) : AnalyticAt ℝ (phi lam) x := by
  unfold phi
  apply AnalyticAt.dslope
  have h1 : AnalyticAt ℝ (fun y : ℝ => -(lam * y)) x :=
    (analyticAt_const.mul analyticAt_id).neg
  exact analyticAt_const.sub h1.rexp

lemma phi_one_ne (x : ℝ) : phi 1 x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [phi_zero]; exact one_ne_zero
  · rw [phi_of_ne 1 hx, one_mul]
    exact div_ne_zero (E_ne hx) hx

lemma w_eq (lam : ℝ) : w lam = fun x => phi lam x / phi 1 x := by
  funext x
  unfold w
  split_ifs with hx
  · rw [hx, phi_zero, phi_zero, div_one]
  · rw [phi_of_ne lam hx, phi_of_ne 1 hx, one_mul]
    have := E_ne hx
    unfold E at this
    field_simp

lemma contDiff_w (lam : ℝ) : ContDiff ℝ ∞ (w lam) := by
  rw [w_eq]
  have h : AnalyticOnNhd ℝ (fun x => phi lam x / phi 1 x) univ := fun x _ =>
    (phi_analytic lam x).div (phi_analytic 1 x) (phi_one_ne x)
  exact h.contDiff

lemma contDiff_ws (lam : ℝ) : ContDiff ℝ ∞ (ws lam) := by
  unfold ws
  exact ((contDiff_w lam).add (contDiff_w (1 - lam))).sub contDiff_const

lemma contDiff_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

lemma hasDerivAt_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_iter hf n).differentiable (by simp) x).hasDerivAt

/-- (17): `w_λ(x) + w_{1-λ}(-x) = 1`. -/
lemma w_symm (lam x : ℝ) : w (1 - lam) (-x) = 1 - w lam x := by
  unfold w
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := E_ne hx
    have h2 := E_ne (neg_ne_zero.2 hx)
    unfold E at h1 h2
    rw [ite_eq_right hx, ite_eq_right (neg_ne_zero.2 hx)]
    have e1 : exp (-((1 - lam) * -x)) = exp x * exp (-(lam * x)) := by
      rw [← exp_add]; ring_nf
    have e2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    rw [neg_neg] at h2 ⊢
    rw [e1]
    rw [div_eq_iff h2]
    field_simp
    linear_combination (-(1 - exp (-(lam * x)))) * e2

lemma ws_neg (lam x : ℝ) : ws lam (-x) = -ws lam x := by
  unfold ws
  have h1 := w_symm lam x
  have h2 := w_symm (1 - lam) x
  rw [sub_sub_cancel] at h2
  rw [h1, h2]
  ring

lemma iter_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (n : ℕ) (x : ℝ) :
    iteratedDeriv n f (-x) = (-1) ^ (n + 1) * iteratedDeriv n f x := by
  have h1 : (fun x => f (-x)) = fun x => (-1 : ℝ) * f x := by
    funext y; rw [hf]; ring
  have h2 := iteratedDeriv_comp_neg n f x
  rw [h1, iteratedDeriv_const_mul_field] at h2
  have h3 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← mul_pow]; simp
  rw [smul_eq_mul] at h2
  calc iteratedDeriv n f (-x)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * iteratedDeriv n f (-x) := by rw [h3, one_mul]
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * iteratedDeriv n f (-x)) := by ring
    _ = (-1 : ℝ) ^ n * (-1 * iteratedDeriv n f x) := by rw [← h2]
    _ = _ := by ring

/-! ### The numerators of the derivatives -/

/-- Generalised Eulerian numbers: `c β n k` is the coefficient of `e^{-(β+k)x}` in
`(-1)^n (1 - e^{-x})^{n+1} (d/dx)^n [e^{-βx} / (1 - e^{-x})]`. -/
def c (β : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => β * c β n 0
  | n + 1, k + 1 => (β + (k + 1)) * c β n (k + 1) + (n + 1 - β - k) * c β n k

lemma c_zero (β : ℝ) (n : ℕ) : ∀ k, n < k → c β n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [c]
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [c]
    rw [ih (k + 1) (by omega), ih k (by omega)]
    ring

lemma c_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (n : ℕ) : ∀ k, k ≤ n → 0 < c β n k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [c]
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp only [c]; exact mul_pos h0 (ih 0 (by omega))
    · simp only [c]
      have hk' : k ≤ n := by omega
      have hkr : (k : ℝ) ≤ n := by exact_mod_cast hk'
      have h2 : 0 < (n + 1 - β - k : ℝ) * c β n k := mul_pos (by linarith) (ih k hk')
      have h3 : 0 ≤ (β + (k + 1) : ℝ) * c β n (k + 1) := by
        apply mul_nonneg (by positivity)
        rcases Nat.lt_or_ge n (k + 1) with h | h
        · rw [c_zero β n _ h]
        · exact (ih _ h).le
      linarith

lemma c_one (n : ℕ) : (∀ k, k ≤ n → 0 < c 1 (n + 1) k) ∧ c 1 (n + 1) (n + 1) = 0 := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain rfl : k = 0 := by omega
      simp [c]
    · simp [c]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases k with _ | k
      · rw [c]; exact mul_pos one_pos (ih1 0 (by omega))
      · rw [c]
        have hk' : k ≤ n := by omega
        have hkr : (k : ℝ) ≤ n := by exact_mod_cast hk'
        have h2 : 0 < (((n + 1 : ℕ) : ℝ) + 1 - 1 - k) * c 1 (n + 1) k :=
          mul_pos (by push_cast; linarith) (ih1 k hk')
        have h3 : 0 ≤ (1 + (k + 1) : ℝ) * c 1 (n + 1) (k + 1) := by
          apply mul_nonneg (by positivity)
          rcases Nat.lt_or_ge n (k + 1) with h | h
          · rw [show k + 1 = n + 1 by omega, ih2]
          · exact (ih1 _ h).le
        linarith
    · rw [c, c_zero 1 (n + 1) _ (by omega), ih2]
      ring

/-- The numerator `∑_k c β n k e^{-(β+k)x}`. -/
def T (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), c β n k * exp (-(β + k) * x)

lemma T_eq_EP (β : ℝ) (n : ℕ) :
    T β n = EP (Finset.range (n + 1)) (fun k => c β n k) (fun k => β + (k : ℝ)) := rfl

/-- `T_n' (1 - e^{-x}) - (n+1) e^{-x} T_n = -T_{n+1}`. -/
lemma T_step (β : ℝ) (n : ℕ) (x : ℝ) :
    EP (Finset.range (n + 1)) (fun k => -(β + (k : ℝ)) * c β n k) (fun k => β + (k : ℝ)) x * E x
      - (n + 1) * exp (-x) * T β n x = -T β (n + 1) x := by
  have e1 : ∀ k : ℕ, exp (-(β + k) * x) * exp (-x) = exp (-(β + ((k + 1 : ℕ) : ℝ)) * x) := by
    intro k; rw [← exp_add]; push_cast; ring_nf
  have hT : T β (n + 1) x =
      ∑ k ∈ Finset.range (n + 1), ((β + k) * c β n k * exp (-(β + k) * x)
        + (n + 1 - β - k) * c β n k * exp (-(β + ((k + 1 : ℕ) : ℝ)) * x)) := by
    unfold T
    rw [Finset.sum_range_succ']
    have h0 : c β (n + 1) 0 = β * c β n 0 := by rw [c]
    have hs : ∀ k : ℕ, c β (n + 1) (k + 1)
        = (β + (k + 1)) * c β n (k + 1) + (n + 1 - β - k) * c β n k := by
      intro k; rw [c]
    simp only [hs, add_mul, Finset.sum_add_distrib]
    have h2 : ∑ k ∈ Finset.range (n + 1), (β * c β n k * exp (-(β + k) * x)
          + k * c β n k * exp (-(β + k) * x))
        = ∑ k ∈ Finset.range (n + 1), (β * c β n (k + 1) * exp (-(β + ((k + 1 : ℕ) : ℝ)) * x)
          + (k + 1) * c β n (k + 1) * exp (-(β + ((k + 1 : ℕ) : ℝ)) * x))
          + β * c β n 0 * exp (-(β + ((0 : ℕ) : ℝ)) * x) := by
      have := Finset.sum_range_succ' (fun k : ℕ => β * c β n k * exp (-(β + k) * x)
          + k * c β n k * exp (-(β + k) * x)) (n + 1)
      rw [Finset.sum_range_succ, c_zero β n (n + 1) (by omega)] at this
      simp only [mul_zero, zero_mul, add_zero] at this
      rw [this]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      · push_cast; ring
    rw [h0]
    simp only [Finset.sum_add_distrib, add_mul] at h2 ⊢
    linarith
  rw [hT]
  unfold EP T E
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e1 k]
  ring

/-- The derivative of `T_n / (1 - e^{-x})^{n+1}` away from `0`. -/
lemma hasDerivAt_T_div (β : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => T β n y / E y ^ (n + 1)) (-(T β (n + 1) x / E x ^ (n + 2))) x := by
  have h1 := hasDerivAt_EP (Finset.range (n + 1)) (fun k => c β n k) (fun k => β + (k : ℝ)) x
  rw [← T_eq_EP] at h1
  have h2 := (hasDerivAt_E x).fun_pow (n + 1)
  have h3 := h1.fun_div h2 (pow_ne_zero _ (E_ne hx))
  have hE := E_ne hx
  convert h3 using 1
  rw [← neg_div, ← T_step β n x]
  rw [div_eq_div_iff (pow_ne_zero _ hE) (pow_ne_zero _ (pow_ne_zero _ hE))]
  push_cast
  ring

/-- The numerator of the `n`-th derivative of `w_s`. -/
def N (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ := 2 * T 1 n x - T lam n x - T (1 - lam) n x

lemma ws_of_ne (lam : ℝ) {x : ℝ} (hx : x ≠ 0) : ws lam x = 1 + N lam 0 x / E x := by
  have hE := E_ne hx
  unfold ws w N T
  simp only [ite_eq_right hx, zero_add, Finset.range_one, Finset.sum_singleton, c, Nat.cast_zero,
    add_zero, one_mul]
  rw [show (1 - exp (-x)) = E x from rfl, show exp (-(1 : ℝ) * x) = 1 - E x by unfold E; simp,
    show -lam * x = -(lam * x) by ring, show -(1 - lam) * x = -((1 - lam) * x) by ring]
  field_simp
  ring

lemma iter_ws (lam : ℝ) (n : ℕ) : ∀ x, x ≠ 0 → iteratedDeriv n (ws lam) x
    = (if n = 0 then 1 else 0) + (-1) ^ n * (N lam n x / E x ^ (n + 1)) := by
  induction n with
  | zero =>
    intro x hx
    simp [ws_of_ne lam hx]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (ws lam) =ᶠ[𝓝 x] fun y =>
        (if n = 0 then 1 else 0) + (-1) ^ n * (2 * (T 1 n y / E y ^ (n + 1))
          - T lam n y / E y ^ (n + 1) - T (1 - lam) n y / E y ^ (n + 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [ih y hy]
      unfold N
      ring
    rw [hev.deriv_eq]
    have h := ((((hasDerivAt_T_div 1 n hx).const_mul 2).fun_sub (hasDerivAt_T_div lam n hx)).fun_sub
      (hasDerivAt_T_div (1 - lam) n hx)).const_mul ((-1 : ℝ) ^ n) |>.const_add
      (if n = 0 then (1 : ℝ) else 0)
    rw [h.deriv, ite_eq_right (Nat.succ_ne_zero n)]
    unfold N
    ring

/-- For `n ≥ 1` the identity `(1 - e^{-x})^{n+1} w_s^{(n)}(x) = (-1)^n N_n(x)` holds everywhere. -/
lemma iter_ws_mul (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    E x ^ (n + 1) * iteratedDeriv n (ws lam) x = (-1) ^ n * N lam n x := by
  have hT : ∀ β, Continuous (T β n) := fun β => by
    rw [T_eq_EP]
    exact continuous_iff_continuousAt.2 fun y => (hasDerivAt_EP _ _ _ y).continuousAt
  have h1 : Continuous fun x => E x ^ (n + 1) * iteratedDeriv n (ws lam) x :=
    (contDiff_E.continuous.pow _).mul (contDiff_iter (contDiff_ws lam) n).continuous
  have h2 : Continuous fun x => (-1 : ℝ) ^ n * N lam n x := by
    unfold N
    exact continuous_const.mul (((continuous_const.mul (hT 1)).sub (hT lam)).sub (hT (1 - lam)))
  have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) h1 h2 (by
    intro y hy
    have hy' : y ≠ 0 := hy
    simp only
    rw [iter_ws lam n y hy', ite_eq_right (by omega), zero_add]
    have := pow_ne_zero (n + 1) (E_ne hy')
    field_simp)
  exact congrFun this x

lemma tendsto_T (β : ℝ) (hβ : 0 < β) (n : ℕ) : Tendsto (T β n) atTop (𝓝 0) := by
  have : Tendsto (fun x => ∑ k ∈ Finset.range (n + 1), c β n k * exp (-(β + k) * x)) atTop
      (𝓝 (∑ k ∈ Finset.range (n + 1), c β n k * 0)) := by
    apply tendsto_finsetSum
    intro k _
    apply Tendsto.const_mul
    have h : 0 < β + k := by positivity
    have := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop h)
    refine this.congr fun x => ?_
    simp only [Function.comp, id]
    congr 1
    ring
  rw [show T β n = fun x => ∑ k ∈ Finset.range (n + 1), c β n k * exp (-(β + k) * x) from rfl]
  simp only [mul_zero, Finset.sum_const_zero] at this
  exact this

lemma tendsto_E : Tendsto E atTop (𝓝 1) := by
  unfold E
  simpa using tendsto_exp_neg_atTop_nhds_zero.const_sub 1

lemma tendsto_iter_top {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n (ws lam)) atTop (𝓝 0) := by
  have hN : Tendsto (fun x => (-1 : ℝ) ^ n * (N lam n x / E x ^ (n + 1))) atTop (𝓝 0) := by
    have hN' : Tendsto (N lam n) atTop (𝓝 0) := by
      have := (((tendsto_T 1 one_pos n).const_mul 2).sub (tendsto_T lam h0 n)).sub
        (tendsto_T (1 - lam) (by linarith) n)
      rw [show N lam n = fun x => 2 * T 1 n x - T lam n x - T (1 - lam) n x from rfl]
      simpa using this
    have := (hN'.div (tendsto_E.pow (n + 1)) (by simp)).const_mul ((-1 : ℝ) ^ n)
    simpa using this
  refine hN.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with x hx
  rw [iter_ws lam n x hx, ite_eq_right (by omega), zero_add]

lemma tendsto_iter_bot {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) {n : ℕ}
    (h : Tendsto (iteratedDeriv n f) atTop (𝓝 0)) :
    Tendsto (iteratedDeriv n f) atBot (𝓝 0) := by
  have h1 := (h.comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ (n + 1))
  rw [mul_zero] at h1
  refine h1.congr fun x => ?_
  simp only [Function.comp]
  rw [iter_odd hf, ← mul_assoc, ← mul_pow]
  simp

/-! ### Upper bound: `w_s^{(n)}` has at most `n - 1` real zeros -/

/-- The separators `1 - δ, 1 + δ, 2 - δ, 2 + δ, …, n - δ, n + δ`. -/
def seps (δ : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => ((n : ℝ) + 1 - δ) :: ((n : ℝ) + 1 + δ) :: seps δ n

lemma seps_length (δ : ℝ) (n : ℕ) : (seps δ n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [seps, List.length_cons, ih]; ring

lemma seps_prod (δ α : ℝ) (n : ℕ) :
    ((seps δ n).map fun β => β - α).prod
      = ∏ k ∈ Finset.range n, (((k : ℝ) + 1 - α) ^ 2 - δ ^ 2) := by
  induction n with
  | zero => simp [seps]
  | succ n ih =>
    simp only [seps, List.map_cons, List.prod_cons, ih, Finset.prod_range_succ]
    ring

lemma seps_prod_pos {δ β : ℝ} (hδ : 0 < δ) (h0 : δ < β) (h1 : δ < 1 - β) (n j : ℕ) :
    0 < ((seps δ n).map fun γ => γ - (β + (j : ℝ))).prod := by
  rw [seps_prod]
  apply Finset.prod_pos
  intro k _
  have : δ ^ 2 < ((k : ℝ) + 1 - (β + j)) ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hδ]
    rcases Nat.lt_or_ge k j with h | h
    · have hc : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have hc : (j : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  linarith

lemma seps_prod_neg {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {n j : ℕ} (hj : j < n) :
    ((seps δ n).map fun γ => γ - (1 + (j : ℝ))).prod < 0 := by
  rw [seps_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hj)]
  apply mul_neg_of_neg_of_pos
  · have : ((j : ℝ) + 1 - (1 + j)) = 0 := by ring
    rw [this]
    nlinarith
  · apply Finset.prod_pos
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
    have : δ ^ 2 < ((k : ℝ) + 1 - (1 + j)) ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hδ]
      rcases Nat.lt_or_ge k j with h | h
      · have hc : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have hc : (j : ℝ) + 1 ≤ k := by exact_mod_cast lt_of_le_of_ne h (Ne.symm hkj)
        rw [abs_of_pos (by linarith)]; linarith
    linarith

/-- **Upper bound.** For `λ ∈ (0,1)` and `n ≥ 1`, `w_s^{(n)}(·; λ)` has at most `n - 1` zeros. -/
theorem zeros_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {n : ℕ} (hn : 1 ≤ n)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, iteratedDeriv n (ws lam) z = 0) : Z.card ≤ n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set n := m + 1 with hnm
  -- the index set: integers, `λ + k`, `1 - λ + k`
  let S : Finset (ℕ ⊕ (ℕ ⊕ ℕ)) :=
    (Finset.range n).disjSum ((Finset.range (n + 1)).disjSum (Finset.range (n + 1)))
  let α : ℕ ⊕ (ℕ ⊕ ℕ) → ℝ :=
    Sum.elim (fun k => 1 + (k : ℝ)) (Sum.elim (fun k => lam + (k : ℝ)) (fun k => 1 - lam + (k : ℝ)))
  let a : ℕ ⊕ (ℕ ⊕ ℕ) → ℝ :=
    Sum.elim (fun k => -(2 * c 1 n k)) (Sum.elim (fun k => c lam n k) (fun k => c (1 - lam) n k))
  have hEP : ∀ x, EP S a α x = -N lam n x := by
    intro x
    unfold EP N T
    simp only [S, α, a, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    have hc0 : c 1 n n = 0 := (c_one m).2
    rw [Finset.sum_range_succ (fun k : ℕ => c 1 n k * exp (-(1 + (k : ℝ)) * x)), hc0, zero_mul,
      add_zero]
    have h2 : ∑ k ∈ Finset.range n, -(2 * c 1 n k) * exp (-(1 + (k : ℝ)) * x)
        = -(2 * ∑ k ∈ Finset.range n, c 1 n k * exp (-(1 + (k : ℝ)) * x)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2]
    ring
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ < lam ∧ δ < 1 - lam := by
    obtain ⟨δ, h, h'⟩ := exists_between (lt_min h0 (sub_pos.2 h1))
    exact ⟨δ, h, lt_of_lt_of_le h' (min_le_left _ _), lt_of_lt_of_le h' (min_le_right _ _)⟩
  have hS : S.Nonempty := ⟨Sum.inl 0, by simp [S, hnm]⟩
  have hpos : ∀ i ∈ S, 0 < ((seps δ n).map fun β => β - α i).prod * a i := by
    intro i hi
    rcases i with k | k | k
    · have hk : k < n := by simpa [S] using hi
      have := (c_one m).1 k (by omega)
      exact mul_pos_of_neg_of_neg (seps_prod_neg hδ (by linarith) hk)
        (by simp only [a, Sum.elim_inl]; linarith)
    · have hk : k < n + 1 := by simpa [S] using hi
      exact mul_pos (seps_prod_pos hδ hδ1 hδ2 n k) (c_pos h0 h1 n k (by omega))
    · have hk : k < n + 1 := by simpa [S] using hi
      exact mul_pos (seps_prod_pos hδ hδ2 (by linarith) n k)
        (c_pos (by linarith) (by linarith) n k (by omega))
  have hG : ContDiff ℝ ∞ (fun x => (-1 : ℝ) ^ (n + 1) * iteratedDeriv n (ws lam) x) :=
    contDiff_const.mul (contDiff_iter (contDiff_ws lam) n)
  have := descartes_order S hS α (n + 1) (seps δ n) a _ hG hpos (fun x => by
      rw [hEP]
      have h := iter_ws_mul lam hn x
      have h3 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← mul_pow]; simp
      calc -N lam n x = -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * N lam n x) := by rw [h3, one_mul]
        _ = -((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * N lam n x)) := by ring
        _ = -((-1 : ℝ) ^ n * (E x ^ (n + 1) * iteratedDeriv n (ws lam) x)) := by rw [h]
        _ = _ := by ring) Z (fun z hz => by simp only [hZ z hz, mul_zero])
  rw [seps_length] at this
  omega

/-! ### The interlacing pattern of zeros and signs -/

/-- `x 0 < … < x (m-1)` are zeros of `G`, and `(-1)^k G > 0` on the `k`-th interval between them. -/
def Pattern (G : ℝ → ℝ) (m : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i j, i < j → j < m → x i < x j) ∧ (∀ i < m, G (x i) = 0) ∧
    ∀ k ≤ m, ∀ y, (∀ i < k, x i < y) → (∀ i, k ≤ i → i < m → y < x i) → 0 < (-1) ^ k * G y

lemma interior_crit {H H' : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H' x) x) {a y b : ℝ} (hay : a < y)
    (hyb : y < b) (ha : H a < H y) (hb : H b < H y) : ∃ c ∈ Ioo a b, H' c = 0 := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hay.trans hyb).le)
    (fun x _ => (hH x).continuousAt.continuousWithinAt)
  have hy := hmax (show y ∈ Icc a b from ⟨hay.le, hyb.le⟩)
  have hca : a < c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h] at hy; exact absurd ha (not_lt.2 hy)
    · exact h
  have hcb : c < b := by
    rcases hc.2.eq_or_lt with h | h
    · rw [h] at hy; exact absurd hb (not_lt.2 hy)
    · exact h
  exact ⟨c, ⟨hca, hcb⟩, (hmax.isLocalMax (Icc_mem_nhds hca hcb)).hasDerivAt_eq_zero (hH c)⟩

lemma exists_left {H : ℝ → ℝ} (h : Tendsto H atBot (𝓝 0)) (y : ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ a < y, H a < v := by
  have := (h.eventually (gt_mem_nhds hv)).and (eventually_lt_atBot y)
  obtain ⟨a, h1, h2⟩ := this.exists
  exact ⟨a, h2, h1⟩

lemma exists_right {H : ℝ → ℝ} (h : Tendsto H atTop (𝓝 0)) (y : ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ b, y < b ∧ H b < v := by
  have := (h.eventually (gt_mem_nhds hv)).and (eventually_gt_atTop y)
  obtain ⟨a, h1, h2⟩ := this.exists
  exact ⟨a, h2, h1⟩

lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]; simp

/-- Passing from `G` to `G'`: one zero in every interval of the pattern, and nothing else. -/
lemma pattern_step {G G' : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 0)) {m : ℕ} {x : ℕ → ℝ}
    (hP : Pattern G m x)
    (hle : ∀ Z : Finset ℝ, (∀ z ∈ Z, G' z = 0) → Z.card ≤ m + 1) :
    ∃ z : ℕ → ℝ, Pattern G' (m + 1) z ∧ ∀ k ≤ m, 0 < (-1) ^ k * G (z k) := by
  obtain ⟨hmono, hzero, hsign⟩ := hP
  -- a critical point in each interval
  have hex : ∀ k, ∃ z, k ≤ m → G' z = 0 ∧ (∀ i < k, x i < z) ∧ (∀ i, k ≤ i → i < m → z < x i) := by
    intro k
    by_cases hk : k ≤ m
    swap
    · exact ⟨0, fun h => absurd h hk⟩
    -- a point of the interval
    obtain ⟨y, hy1, hy2⟩ : ∃ y, (∀ i < k, x i < y) ∧ (∀ i, k ≤ i → i < m → y < x i) := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rcases Nat.eq_zero_or_pos m with hm | hm
        · exact ⟨0, fun i hi => by omega, fun i _ hi => by omega⟩
        · refine ⟨x 0 - 1, fun i hi => by omega, fun i _ hi => ?_⟩
          rcases Nat.eq_zero_or_pos i with rfl | h
          · linarith
          · linarith [hmono 0 i h hi]
      · rcases hk.eq_or_lt with hkm | hkm
        · refine ⟨x (k - 1) + 1, fun i hi => ?_, fun i h hi => by omega⟩
          rcases Nat.lt_or_ge i (k - 1) with h | h
          · linarith [hmono i (k - 1) h (by omega)]
          · obtain rfl : i = k - 1 := by omega
            linarith
        · have hlt := hmono (k - 1) k (by omega) hkm
          refine ⟨(x (k - 1) + x k) / 2, fun i hi => ?_, fun i h hi => ?_⟩
          · rcases Nat.lt_or_ge i (k - 1) with h | h
            · linarith [hmono i (k - 1) h (by omega)]
            · obtain rfl : i = k - 1 := by omega
              linarith
          · rcases h.eq_or_lt with h | h
            · rw [← h]; linarith
            · linarith [hmono k i h hi]
    have hypos := hsign k hk y hy1 hy2
    set H : ℝ → ℝ := fun t => (-1) ^ k * G t with hH
    have hHd : ∀ t, HasDerivAt H ((-1) ^ k * G' t) t := fun t => (hG t).const_mul _
    have hHb : Tendsto H atBot (𝓝 0) := by simpa using hbot.const_mul ((-1 : ℝ) ^ k)
    have hHt : Tendsto H atTop (𝓝 0) := by simpa using htop.const_mul ((-1 : ℝ) ^ k)
    obtain ⟨a, hay, haH, ha⟩ : ∃ a, a < y ∧ H a < H y ∧ ∀ i < k, x i ≤ a := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · obtain ⟨a, h1, h2⟩ := exists_left hHb y hypos
        exact ⟨a, h1, h2, fun i hi => by omega⟩
      · refine ⟨x (k - 1), hy1 _ (by omega), ?_, fun i hi => ?_⟩
        · simp only [hH, hzero (k - 1) (by omega), mul_zero]; exact hypos
        · rcases Nat.lt_or_ge i (k - 1) with h | h
          · exact (hmono i (k - 1) h (by omega)).le
          · obtain rfl : i = k - 1 := by omega
            exact le_rfl
    obtain ⟨b, hyb, hbH, hb⟩ : ∃ b, y < b ∧ H b < H y ∧ ∀ i, k ≤ i → i < m → b ≤ x i := by
      rcases hk.eq_or_lt with hkm | hkm
      · obtain ⟨b, h1, h2⟩ := exists_right hHt y hypos
        exact ⟨b, h1, h2, fun i h hi => by omega⟩
      · refine ⟨x k, hy2 k le_rfl hkm, ?_, fun i h hi => ?_⟩
        · simp only [hH, hzero k hkm, mul_zero]; exact hypos
        · rcases h.eq_or_lt with h | h
          · rw [h]
          · exact (hmono k i h hi).le
    obtain ⟨z, hz, hz0⟩ := interior_crit hHd hay hyb haH hbH
    refine ⟨z, fun _ => ⟨?_, fun i hi => (ha i hi).trans_lt hz.1,
      fun i h hi => hz.2.trans_le (hb i h hi)⟩⟩
    exact (mul_eq_zero.1 hz0).resolve_left (pow_ne_zero _ (by norm_num))
  choose z hz using hex
  have hzmono : ∀ i j, i < j → j < m + 1 → z i < z j := by
    intro i j hij hj
    exact ((hz i (by omega)).2.2 i le_rfl (by omega)).trans ((hz j (by omega)).2.1 i hij)
  have hzG : ∀ k ≤ m, 0 < (-1) ^ k * G (z k) := fun k hk =>
    hsign k hk _ (hz k hk).2.1 (hz k hk).2.2
  -- there are no other zeros
  have honly : ∀ y, G' y = 0 → ∃ i ≤ m, z i = y := by
    intro y hy
    by_contra hcon
    push Not at hcon
    have hinj : Set.InjOn z (Finset.range (m + 1) : Set ℕ) := by
      intro i hi j hj hij
      have hi' : i < m + 1 := by simpa using hi
      have hj' : j < m + 1 := by simpa using hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hzmono i j h hj').ne
      · exact h
      · exact absurd hij (hzmono j i h hi').ne'
    have hni : y ∉ (Finset.range (m + 1)).image z := by
      intro h
      obtain ⟨i, hi, hiy⟩ := Finset.mem_image.1 h
      exact hcon i (by have := Finset.mem_range.1 hi; omega) hiy
    have := hle (insert y ((Finset.range (m + 1)).image z)) (by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hy
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
        exact (hz i (by have := Finset.mem_range.1 hi; omega)).1)
    rw [Finset.card_insert_of_notMem hni, Finset.card_image_of_injOn hinj, Finset.card_range] at this
    omega
  refine ⟨z, ⟨hzmono, fun i hi => (hz i (by omega)).1, ?_⟩, hzG⟩
  intro k hk y hy1 hy2
  -- a point of the interval where `G'` has the right sign
  obtain ⟨c, hc1, hc2, hc⟩ : ∃ c, (∀ i < k, z i < c) ∧ (∀ i, k ≤ i → i < m + 1 → c < z i) ∧
      0 < (-1) ^ k * G' c := by
    obtain ⟨p, q, hpq, hp, hq, hpos⟩ : ∃ p q, p < q ∧ (∀ i < k, z i ≤ p) ∧
        (∀ i, k ≤ i → i < m + 1 → q ≤ z i) ∧ 0 < (-1) ^ k * (G q - G p) := by
      have hz_le : ∀ i j, i ≤ j → j < m + 1 → z i ≤ z j := by
        intro i j hij hj
        rcases hij.eq_or_lt with h | h
        · rw [h]
        · exact (hzmono i j h hj).le
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have h := hzG 0 (by omega)
        rw [pow_zero, one_mul] at h
        obtain ⟨p, hp, hp'⟩ := exists_left hbot (z 0) h
        exact ⟨p, z 0, hp, fun i hi => by omega, fun i _ hi => hz_le 0 i (by omega) hi, by
          rw [pow_zero, one_mul]; linarith⟩
      · have hkk : ((-1 : ℝ)) ^ k = -(-1) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        have h1 := hzG (k - 1) (by omega)
        rcases hk.eq_or_lt with hkm | hkm
        · have ht : Tendsto (fun t => (-1 : ℝ) ^ (k - 1) * G t) atTop (𝓝 0) := by
            simpa using htop.const_mul ((-1 : ℝ) ^ (k - 1))
          obtain ⟨q, hq, hq'⟩ := exists_right ht (z (k - 1)) h1
          refine ⟨z (k - 1), q, hq, fun i hi => hz_le i (k - 1) (by omega) (by omega),
            fun i h hi => by omega, ?_⟩
          rw [hkk]
          linarith
        · have h2 := hzG k (by omega)
          refine ⟨z (k - 1), z k, hzmono _ _ (by omega) hkm,
            fun i hi => hz_le i (k - 1) (by omega) (by omega),
            fun i h hi => hz_le k i h hi, ?_⟩
          rw [mul_sub]
          nth_rewrite 2 [hkk]
          linarith
    obtain ⟨c, hc, hder⟩ := exists_hasDerivAt_eq_slope G G' hpq
      (fun t _ => (hG t).continuousAt.continuousWithinAt) (fun t _ => hG t)
    refine ⟨c, fun i hi => (hp i hi).trans_lt hc.1, fun i h hi => hc.2.trans_le (hq i h hi), ?_⟩
    rw [hder, ← mul_div_assoc]
    exact div_pos hpos (sub_pos.2 hpq)
  by_contra hneg
  rw [not_lt] at hneg
  have hcont : Continuous fun t => (-1 : ℝ) ^ k * G' t := continuous_const.mul hG'
  -- a zero between `c` and `y`
  obtain ⟨t, ht1, ht2, ht0⟩ : ∃ t, (∀ i < k, z i < t) ∧ (∀ i, k ≤ i → i < m + 1 → t < z i) ∧
      G' t = 0 := by
    rcases le_total c y with hcy | hcy
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hcy hcont.continuousOn ⟨hneg, hc.le⟩
      exact ⟨t, fun i hi => (hc1 i hi).trans_le ht.1, fun i h hi => ht.2.trans_lt (hy2 i h hi),
        (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))⟩
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hcy hcont.continuousOn ⟨hneg, hc.le⟩
      exact ⟨t, fun i hi => (hy1 i hi).trans_le ht.1, fun i h hi => ht.2.trans_lt (hc2 i h hi),
        (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))⟩
  obtain ⟨i, hi, rfl⟩ := honly t ht0
  rcases Nat.lt_or_ge i k with h | h
  · exact lt_irrefl _ (ht1 i h)
  · exact lt_irrefl _ (ht2 i h (by omega))

/-! ### Conjecture S -/

/-- The first three sentences of Conjectures G and S for the function `f` and the order `n`:
`f^{(n)}` has exactly `n - 1` real zeros, the sign of `f^{(n-1)}` alternates on these zeros, and
exactly `[(n-1)/2]` zeros lie on the positive half-axis. -/
def ZerosClaim (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ x : Fin (n - 1) → ℝ, StrictMono x ∧
    (∀ y, iteratedDeriv n f y = 0 ↔ ∃ i, x i = y) ∧
    (∀ i j : Fin (n - 1), (i : ℕ) + 1 = j →
      iteratedDeriv (n - 1) f (x i) * iteratedDeriv (n - 1) f (x j) < 0) ∧
    {y | 0 < y ∧ iteratedDeriv n f y = 0}.encard = ((n - 1) / 2 : ℕ)

/-- **Conjecture S** (p. 225): the statement above for `w_s(·; λ)`, every `λ ∈ (0,1)` and every
`n ≥ 1`, together with: for `n = 2d` and `σ = (-1)^{d-1}` there are exactly `[d/2]` positive zeros
at which `σ w_s^{(n-1)} < 0`. -/
def ConjectureS : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ n : ℕ, 1 ≤ n → ZerosClaim (ws lam) n ∧
    ∀ d : ℕ, n = 2 * d →
      {y | 0 < y ∧ iteratedDeriv n (ws lam) y = 0 ∧
        (-1) ^ (d - 1) * iteratedDeriv (n - 1) (ws lam) y < 0}.encard = (d / 2 : ℕ)

lemma ws_zero (lam : ℝ) : ws lam 0 = 0 := by
  unfold ws w; simp

lemma ws_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : 0 < ws lam 1 := by
  have hE : 0 < 1 - exp (-1) := by
    have : exp (-1 : ℝ) < 1 := by rw [exp_lt_one_iff]; norm_num
    linarith
  have ha : exp (-lam) < 1 := by rw [exp_lt_one_iff]; linarith
  have hb : exp (-(1 - lam)) < 1 := by rw [exp_lt_one_iff]; linarith
  have hab : exp (-lam) * exp (-(1 - lam)) = exp (-1) := by rw [← exp_add]; ring_nf
  have : ws lam 1 = (1 - exp (-lam)) * (1 - exp (-(1 - lam))) / (1 - exp (-1)) := by
    unfold ws w
    simp only [one_ne_zero, ite_false, mul_one]
    rw [eq_div_iff hE.ne', sub_mul, add_mul, div_mul_cancel₀ _ hE.ne', div_mul_cancel₀ _ hE.ne']
    linear_combination -hab
  rw [this]
  exact div_pos (mul_pos (by linarith) (by linarith)) hE

lemma pattern_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (x : ℕ → ℝ) :
    Pattern (iteratedDeriv 1 (ws lam)) 0 x := by
  refine ⟨fun i j _ hj => by omega, fun i hi => by omega, ?_⟩
  intro k hk y _ _
  obtain rfl : k = 0 := by omega
  rw [pow_zero, one_mul]
  have hno : ∀ t, iteratedDeriv 1 (ws lam) t ≠ 0 := by
    intro t ht
    have := zeros_le h0 h1 le_rfl {t} (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact ht)
    simp at this
  have hd : ∀ t, HasDerivAt (ws lam) (iteratedDeriv 1 (ws lam) t) t := by
    intro t
    have := hasDerivAt_iter (contDiff_ws lam) 0 t
    rwa [iteratedDeriv_zero, zero_add] at this
  obtain ⟨q, _, hq⟩ := exists_hasDerivAt_eq_slope (ws lam) _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hqpos : 0 < iteratedDeriv 1 (ws lam) q := by
    rw [hq, ws_zero]
    have := ws_pos h0 h1
    simpa using this
  have hcont := (contDiff_iter (contDiff_ws lam) 1).continuous
  by_contra hneg
  rw [not_lt] at hneg
  rcases le_total q y with h | h
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' h hcont.continuousOn ⟨hneg, hqpos.le⟩
    exact hno t ht
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc h hcont.continuousOn ⟨hneg, hqpos.le⟩
    exact hno t ht

lemma pattern_exists {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) :
    ∃ x : ℕ → ℝ, Pattern (iteratedDeriv (m + 1) (ws lam)) m x ∧
      ∀ k < m, 0 < (-1) ^ k * iteratedDeriv m (ws lam) (x k) := by
  induction m with
  | zero => exact ⟨fun _ => 0, pattern_zero h0 h1 _, fun k hk => by omega⟩
  | succ m ih =>
    obtain ⟨x, hx, _⟩ := ih
    have ht := tendsto_iter_top h0 h1 (Nat.le_add_left 1 m)
    obtain ⟨z, hz, hs⟩ := pattern_step (hasDerivAt_iter (contDiff_ws lam) (m + 1))
      (contDiff_iter (contDiff_ws lam) (m + 1 + 1)).continuous
      (tendsto_iter_bot (ws_neg lam) ht) ht hx
      (fun Z hZ => by
        have := zeros_le h0 h1 (Nat.le_add_left 1 (m + 1)) Z hZ
        omega)
    exact ⟨z, hz, fun k hk => hs k (by omega)⟩

/-- Everything needed for Conjecture S, with the zeros indexed by `0, …, m - 1` (`m = n - 1`). -/
lemma zeros_data {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) :
    ∃ x : ℕ → ℝ, (∀ i j, i < j → j < m → x i < x j) ∧
      (∀ y, iteratedDeriv (m + 1) (ws lam) y = 0 ↔ ∃ i < m, x i = y) ∧
      (∀ k < m, 0 < (-1) ^ k * iteratedDeriv m (ws lam) (x k)) ∧
      (∀ i < m, 0 < x i ↔ m - m / 2 ≤ i) := by
  obtain ⟨x, ⟨hmono, hzero, _⟩, hsign⟩ := pattern_exists h0 h1 m
  have hinj : Set.InjOn x (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < m := by simpa using hi
    have hj' : j < m := by simpa using hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hmono i j h hj').ne
    · exact h
    · exact absurd hij (hmono j i h hi').ne'
  set Z : Finset ℝ := (Finset.range m).image x with hZ
  have hZcard : Z.card = m := by rw [hZ, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hZ0 : ∀ z ∈ Z, iteratedDeriv (m + 1) (ws lam) z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    exact hzero i (Finset.mem_range.1 hi)
  have hiff : ∀ y, iteratedDeriv (m + 1) (ws lam) y = 0 ↔ y ∈ Z := by
    intro y
    refine ⟨fun hy => ?_, hZ0 y⟩
    by_contra hni
    have := zeros_le h0 h1 (Nat.le_add_left 1 m) (insert y Z) (by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hy
      · exact hZ0 t ht)
    rw [Finset.card_insert_of_notMem hni, hZcard] at this
    omega
  have hmemZ : ∀ y, y ∈ Z ↔ ∃ i < m, x i = y := by
    intro y
    rw [hZ, Finset.mem_image]
    simp only [Finset.mem_range]
  -- the zero set is symmetric
  have hsymm : ∀ y, y ∈ Z ↔ -y ∈ Z := by
    intro y
    rw [← hiff, ← hiff, iter_odd (ws_neg lam)]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  set P := Z.filter (fun y => 0 < y)
  set M := Z.filter (fun y => y < 0)
  have hPM : P.card = M.card := by
    apply Finset.card_bij (fun y _ => -y)
    · intro y hy
      have := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨(hsymm y).1 this.1, by linarith [this.2]⟩
    · intro a _ b _ h; linarith
    · intro y hy
      have := Finset.mem_filter.1 hy
      exact ⟨-y, Finset.mem_filter.2 ⟨(hsymm y).1 this.1, by linarith [this.2]⟩, by ring⟩
  have hsub : Z ⊆ P ∪ M ∪ {0} := by
    intro y hy
    rcases lt_trichotomy y 0 with h | h | h
    · simp [M, hy, h]
    · simp [h]
    · simp [P, hy, h]
  have hle1 : m ≤ P.card + M.card + 1 := by
    calc m = Z.card := hZcard.symm
      _ ≤ (P ∪ M ∪ {0}).card := Finset.card_le_card hsub
      _ ≤ (P ∪ M).card + ({0} : Finset ℝ).card := Finset.card_union_le _ _
      _ ≤ P.card + M.card + 1 := by
        have := Finset.card_union_le P M
        simp only [Finset.card_singleton]
        omega
  have hle2 : P.card + M.card ≤ m := by
    have hd : Disjoint P M := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      have h1 := (Finset.mem_filter.1 hy).2
      have h2 := (Finset.mem_filter.1 hy').2
      linarith
    rw [← Finset.card_union_of_disjoint hd, ← hZcard]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hP : P.card = m / 2 := by omega
  refine ⟨x, hmono, fun y => (hiff y).trans (hmemZ y), hsign, ?_⟩
  -- the positive zeros are the last `m / 2` ones
  have hle : ∀ i j, i ≤ j → j < m → x i ≤ x j := by
    intro i j hij hj
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (hmono i j h hj).le
  intro i hi
  constructor
  · intro hpos
    have hs : (Finset.Ico i m).image x ⊆ P := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      exact Finset.mem_filter.2 ⟨(hmemZ _).2 ⟨j, hj2, rfl⟩, hpos.trans_le (hle i j hj1 hj2)⟩
    have := Finset.card_le_card hs
    rw [Finset.card_image_of_injOn (hinj.mono (by
      intro j hj
      have := Finset.mem_Ico.1 (Finset.mem_coe.1 hj)
      exact Finset.mem_coe.2 (Finset.mem_range.2 this.2))), Nat.card_Ico, hP] at this
    omega
  · intro hi'
    by_contra hneg
    rw [not_lt] at hneg
    have hs : P ⊆ (Finset.Ico (i + 1) m).image x := by
      intro y hy
      obtain ⟨hyZ, hy0⟩ := Finset.mem_filter.1 hy
      obtain ⟨j, hj, rfl⟩ := (hmemZ y).1 hyZ
      refine Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨?_, hj⟩, rfl⟩
      by_contra hji
      exact absurd hy0 (not_lt.2 ((hle j i (by omega) hi).trans hneg))
    have := (Finset.card_le_card hs).trans Finset.card_image_le
    rw [hP, Nat.card_Ico] at this
    omega

/-- **Conjecture S is true.** -/
theorem conjectureS : ConjectureS := by
  intro lam h0 h1 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, hmono, hiff, hsign, hpos⟩ := zeros_data h0 h1 m
  simp only [ZerosClaim, Nat.add_sub_cancel]
  refine ⟨⟨fun i => x i, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact hmono i j hij j.2
  · intro y
    rw [hiff]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  · intro i j hij
    have hi := hsign i i.2
    have hj := hsign j j.2
    rw [← hij, pow_succ, hij] at hj
    have := mul_pos hi hj
    have hsq := neg_one_pow_sq (i : ℕ)
    have e : (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv m (ws lam) (x i) *
        ((-1) ^ (i : ℕ) * -1 * iteratedDeriv m (ws lam) (x j))
        = -(((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (i : ℕ)) *
          (iteratedDeriv m (ws lam) (x i) * iteratedDeriv m (ws lam) (x j))) := by ring
    rw [e, hsq, one_mul] at this
    linarith
  · have : {y | 0 < y ∧ iteratedDeriv (m + 1) (ws lam) y = 0}
        = ((Finset.Ico (m - m / 2) m).image x : Finset ℝ) := by
      ext y
      simp only [mem_ofPred_eq, hiff, Finset.coe_image, mem_image, Finset.coe_Ico, mem_Ico]
      constructor
      · rintro ⟨hy, i, hi, rfl⟩
        exact ⟨i, ⟨(hpos i hi).1 hy, hi⟩, rfl⟩
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨(hpos i hi2).2 hi1, i, hi2, rfl⟩
    rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn, Nat.card_Ico]
    · congr 1; omega
    · intro i hi j hj hij
      have hi' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).2
      have hj' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hj)).2
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hmono i j h hj').ne
      · exact h
      · exact absurd hij (hmono j i h hi').ne'
  · intro d hd
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hm : m = 2 * e + 1 := by omega
    subst hm
    have : {y | 0 < y ∧ iteratedDeriv (2 * e + 1 + 1) (ws lam) y = 0 ∧
        (-1) ^ (e + 1 - 1) * iteratedDeriv (2 * e + 1) (ws lam) y < 0}
        = ((Finset.range ((e + 1) / 2)).image (fun j => x (e + 1 + 2 * j)) : Finset ℝ) := by
      ext y
      simp only [mem_ofPred_eq, hiff, Finset.coe_image, mem_image, Finset.coe_range, mem_Iio,
        Nat.add_sub_cancel]
      constructor
      · rintro ⟨hy, ⟨i, hi, rfl⟩, hlt⟩
        have hi1 : e + 1 ≤ i := by have := (hpos i hi).1 hy; omega
        obtain ⟨r, rfl⟩ : ∃ r, i = e + 1 + r := ⟨i - (e + 1), by omega⟩
        rcases Nat.even_or_odd' r with ⟨j, rfl | rfl⟩
        · exact ⟨j, by omega, rfl⟩
        · exfalso
          have hs := hsign _ hi
          have : ((-1 : ℝ)) ^ (e + 1 + (2 * j + 1)) = (-1) ^ e := by
            rw [show e + 1 + (2 * j + 1) = e + 2 * (j + 1) by ring, pow_add, pow_mul]
            simp
          rw [this] at hs
          linarith
      · rintro ⟨j, hj, rfl⟩
        have hlt : e + 1 + 2 * j < 2 * e + 1 := by omega
        refine ⟨(hpos _ hlt).2 (by omega), ⟨_, hlt, rfl⟩, ?_⟩
        have hs := hsign _ hlt
        have : ((-1 : ℝ)) ^ (e + 1 + 2 * j) = -(-1) ^ e := by
          rw [pow_add, pow_succ, pow_mul]
          simp
        rw [this] at hs
        linarith
    rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hmono _ _ (by omega) (by omega)).ne
    · exact h
    · exact absurd hij (hmono _ _ (by omega) (by omega)).ne'

/-! ### Problem 1 -/

open Polynomial in
/-- `pE k` is the polynomial `p_{k+1}` of (31): `p_1 = 1`,
`p_{n+1}(t) = (1 + n t) p_n(t) + t (1 - t) p_n'(t)`. -/
def pE : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => (1 + ((k : ℝ[X]) + 1) * X) * pE k + X * (1 - X) * derivative (pE k)

/-- `t p_n(t)`, where `p_0(t) = 1/t` (p. 232). -/
def tp (n : ℕ) (t : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | k + 1 => t * (pE k).eval t

/-- The function of Problem 1 (p. 233):
`∑_{k=0}^n C(n,k) t p_k(t) (1-t)^{n-k} (t^λ λ^{n-k} + t^{1-λ} (1-λ)^{n-k}) - 2 t p_n(t)`. -/
def prob1 (lam : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * tp k t * (1 - t) ^ (n - k) *
      (t ^ lam * lam ^ (n - k) + t ^ (1 - lam) * (1 - lam) ^ (n - k)) - 2 * tp n t

/-- **Problem 1** (p. 233): for all `λ ∈ (0,1)` and `n ≥ 1` this function has exactly `[(n-1)/2]`
zeros in the interval `(0,1)`. -/
def Problem1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ n : ℕ, 1 ≤ n →
    {t | 0 < t ∧ t < 1 ∧ prob1 lam n t = 0}.encard = ((n - 1) / 2 : ℕ)

/-- The derivative of `t p_k(t)`, in the form `t (1-t) (t p_k)' = t p_{k+1} - (k+1) t (t p_k)`. -/
lemma tp_deriv (k : ℕ) (t : ℝ) :
    ∃ d, HasDerivAt (tp k) d t ∧ t * (1 - t) * d = tp (k + 1) t - (k + 1) * t * tp k t := by
  rcases k with _ | k
  · refine ⟨0, by
      have : tp 0 = fun _ => (1 : ℝ) := rfl
      rw [this]; exact hasDerivAt_const t 1, ?_⟩
    simp [tp, pE]
  · refine ⟨1 * (pE k).eval t + t * (Polynomial.derivative (pE k)).eval t, ?_, ?_⟩
    · have : tp (k + 1) = fun t => t * (pE k).eval t := rfl
      rw [this]
      exact (hasDerivAt_id t).fun_mul ((pE k).hasDerivAt t)
    · simp only [tp, pE, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast]
      push_cast
      ring

/-- The Leibniz sum `∑_k C(n,k) t p_k(t) ((1-t) β)^{n-k}`. -/
def B (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * tp k t * ((1 - t) * β) ^ (n - k)

lemma B_deriv (β : ℝ) (n : ℕ) (t : ℝ) :
    ∃ d, HasDerivAt (B β n) d t ∧
      B β (n + 1) t = (1 - t) * β * B β n t + t * (1 - t) * d + (n + 1) * t * B β n t := by
  choose d hd hd' using fun k => tp_deriv k t
  set y := (1 - t) * β with hy
  have hy' : HasDerivAt (fun s : ℝ => (1 - s) * β) (-β) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).mul_const β
  refine ⟨∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
    (d k * y ^ (n - k) + tp k t * (((n - k : ℕ) : ℝ) * y ^ (n - k - 1) * -β)), ?_, ?_⟩
  · have hB : B β n = fun s => ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (tp k s * ((1 - s) * β) ^ (n - k)) := by
      funext s; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hB]
    exact HasDerivAt.fun_sum fun k _ => ((hd k).fun_mul (hy'.fun_pow (n - k))).const_mul _
  · -- the sum with `t p_{k+1}`
    have hmid : (1 - t) * β * B β n t + ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * tp (k + 1) t * y ^ (n - k) = B β (n + 1) t := by
      unfold B
      rw [← hy, Finset.sum_range_succ' _ (n + 1)]
      have e1 : ∀ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : ℝ) * tp (k + 1) t * y ^ (n + 1 - (k + 1))
          = (n.choose k : ℝ) * tp (k + 1) t * y ^ (n - k)
            + (n.choose (k + 1) : ℝ) * tp (k + 1) t * y ^ (n - k) := by
        intro k _
        rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
        push_cast; ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
      have e2 : y * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * tp k t * y ^ (n - k)
          = ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * tp (k + 1) t * y ^ (n - k)
            + ((n + 1).choose 0 : ℝ) * tp 0 t * y ^ (n + 1 - 0) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k => (n.choose (k + 1) : ℝ) *
          tp (k + 1) t * y ^ (n - k))]
        rw [Nat.choose_succ_self, mul_add, Finset.mul_sum]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, one_mul,
          Nat.sub_zero]
        rw [show y * (tp 0 t * y ^ n) = tp 0 t * y ^ (n + 1) by ring]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
        ring
      rw [e2]
      ring
    rw [← hmid, Finset.mul_sum]
    have e3 : ∀ k ∈ Finset.range (n + 1), t * (1 - t) * ((n.choose k : ℝ) *
        (d k * y ^ (n - k) + tp k t * (((n - k : ℕ) : ℝ) * y ^ (n - k - 1) * -β)))
        = (n.choose k : ℝ) * tp (k + 1) t * y ^ (n - k)
          - (n + 1) * t * ((n.choose k : ℝ) * tp k t * y ^ (n - k)) := by
      intro k hk
      have hk' : k ≤ n := by have := Finset.mem_range.1 hk; omega
      have hp : ((n - k : ℕ) : ℝ) * y ^ (n - k - 1) * ((1 - t) * β)
          = ((n - k : ℕ) : ℝ) * y ^ (n - k) := by
        rcases Nat.eq_zero_or_pos (n - k) with h | h
        · rw [h]; simp
        · rw [← hy, mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
      have hcast : ((n - k : ℕ) : ℝ) = n - k := by push_cast [hk']; ring
      calc t * (1 - t) * ((n.choose k : ℝ) *
            (d k * y ^ (n - k) + tp k t * (((n - k : ℕ) : ℝ) * y ^ (n - k - 1) * -β)))
          = (n.choose k : ℝ) * ((t * (1 - t) * d k) * y ^ (n - k)
            - t * tp k t * (((n - k : ℕ) : ℝ) * y ^ (n - k - 1) * ((1 - t) * β))) := by ring
        _ = _ := by rw [hd' k, hp, hcast]; ring
    rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold B
    rw [← hy]
    ring

/-- (30) for one summand: `T_n(x) = e^{-βx} B_n(e^{-x})`. -/
lemma T_eq_B (β : ℝ) (n : ℕ) : ∀ x, T β n x = exp (-β * x) * B β n (exp (-x)) := by
  induction n with
  | zero =>
    intro x
    simp [T, B, c, tp]
  | succ n ih =>
    intro x
    obtain ⟨d, hd, hB⟩ := B_deriv β n (exp (-x))
    have h1 := hasDerivAt_EP (Finset.range (n + 1)) (fun k => c β n k) (fun k => β + (k : ℝ)) x
    rw [← T_eq_EP, funext ih] at h1
    have he : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have he2 : HasDerivAt (fun y : ℝ => exp (-β * y)) (exp (-β * x) * -β) x := by
      have : HasDerivAt (fun y : ℝ => -β * y) (-β) x := by
        simpa using (hasDerivAt_id x).const_mul (-β)
      exact this.exp
    have h2 := he2.fun_mul (HasDerivAt.comp x hd he)
    have h3 := T_step β n x
    rw [h1.unique h2, ih x] at h3
    have h4 : T β (n + 1) x = -(-T β (n + 1) x) := by ring
    rw [h4, ← h3, hB]
    unfold E
    simp only [Function.comp]
    ring

lemma T_one_eq (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : T 1 n x = tp n (exp (-x)) := by
  have hB0 : ∀ m x, T 0 m x = tp m (exp (-x)) := by
    intro m x
    rw [T_eq_B]
    unfold B
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
    · intro k hk
      have := Finset.mem_range.1 hk
      rw [mul_zero, zero_pow (by omega), mul_zero]
  rw [← hB0]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ m, T 1 (m + 1) = T 0 (m + 1) := by
    intro m
    induction m with
    | zero =>
      funext x
      simp [T, c, Finset.sum_range_succ]
    | succ m ih =>
      funext x
      have h1 := T_step 1 (m + 1) x
      have h0 := T_step 0 (m + 1) x
      have hd1 := hasDerivAt_EP (Finset.range (m + 1 + 1)) (fun k => c 1 (m + 1) k)
        (fun k => (1 : ℝ) + (k : ℝ)) x
      have hd0 := hasDerivAt_EP (Finset.range (m + 1 + 1)) (fun k => c 0 (m + 1) k)
        (fun k => (0 : ℝ) + (k : ℝ)) x
      rw [← T_eq_EP] at hd1 hd0
      rw [ih] at hd1
      rw [hd1.unique hd0, ih] at h1
      linarith
  rw [key]

/-- (30): at `t = e^{-x}` the function of Problem 1 is `-N_n(x) = (t-1)^{n+1} w_s^{(n)}(x)`. -/
lemma prob1_eq (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    prob1 lam n (exp (-x)) = (exp (-x) - 1) ^ (n + 1) * iteratedDeriv n (ws lam) x := by
  have h := iter_ws_mul lam hn x
  have e1 : prob1 lam n (exp (-x)) = -N lam n x := by
    unfold N
    rw [T_eq_B lam, T_eq_B (1 - lam), T_one_eq n hn]
    unfold prob1 B
    have hr : ∀ a : ℝ, (exp (-x)) ^ a = exp (-a * x) := by
      intro a; rw [← exp_mul]; ring_nf
    rw [hr, hr]
    rw [Finset.mul_sum, Finset.mul_sum]
    have : ∀ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * tp k (exp (-x)) *
        (1 - exp (-x)) ^ (n - k) * (exp (-lam * x) * lam ^ (n - k)
          + exp (-(1 - lam) * x) * (1 - lam) ^ (n - k))
        = exp (-lam * x) * ((n.choose k : ℝ) * tp k (exp (-x)) *
            ((1 - exp (-x)) * lam) ^ (n - k))
          + exp (-(1 - lam) * x) * ((n.choose k : ℝ) * tp k (exp (-x)) *
            ((1 - exp (-x)) * (1 - lam)) ^ (n - k)) := by
      intro k _
      rw [mul_pow, mul_pow]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    ring
  have e2 : (exp (-x) - 1) ^ (n + 1) = (-1) ^ (n + 1) * E x ^ (n + 1) := by
    rw [← mul_pow]; unfold E; ring
  rw [e1, e2, mul_assoc, h, ← mul_assoc, pow_succ, mul_assoc ((-1 : ℝ) ^ n), mul_comm (-1 : ℝ),
    ← mul_assoc, neg_one_pow_sq]
  ring

/-- **Problem 1 is solved.** -/
theorem problem1 : Problem1 := by
  intro lam h0 h1 n hn
  obtain ⟨⟨_, _, _, _, hpos⟩, _⟩ := conjectureS lam h0 h1 n hn
  rw [← hpos]
  have : {t | 0 < t ∧ t < 1 ∧ prob1 lam n t = 0}
      = (fun x => exp (-x)) '' {y | 0 < y ∧ iteratedDeriv n (ws lam) y = 0} := by
    ext t
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨ht0, ht1, ht⟩
      have hlog : exp (- -log t) = t := by rw [neg_neg, exp_log ht0]
      have hl : log t < 0 := log_neg ht0 ht1
      refine ⟨-log t, ⟨by linarith, ?_⟩, hlog⟩
      rw [← hlog, prob1_eq lam hn, hlog] at ht
      exact (mul_eq_zero.1 ht).resolve_left (pow_ne_zero _ (by linarith))
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      refine ⟨exp_pos _, by rw [exp_lt_one_iff]; linarith, ?_⟩
      rw [prob1_eq lam hn, hx0, mul_zero]
  rw [this, Set.InjOn.encard_image]
  intro a _ b _ hab
  simpa using hab

/-! ### Conjecture G -/

section ConjectureG

variable {l s : ℕ}

/-- The entry `u_k^i` of the control `u^i` (p. 207): `σ` for `k ≠ i` and
`-σ (m - m_i) / m_i` for `k = i`, where `m = ∑ m_j`. -/
def u (m : Fin l → ℝ) (σ : ℝ) (k i : Fin l) : ℝ :=
  if k = i then -σ * ((∑ j, m j) - m i) / m i else σ

/-- The functions `f_i` of p. 212 for the control sequence `ctl` and the parameters `h`
(indices modulo `s`):
`f_i(x) = ∑_{j=1}^s v_i u^{ι_{i+j}} e^{-(h_{i+1}+⋯+h_{i+j-1})x} (1 - e^{-h_{i+j}x})/(1 - e^{-x})`,
where `v_i u = u_{ι_i} - u_{ι_{i+1}}`. The summation index here is `j - 1`. -/
def f (m : Fin l → ℝ) (σ : ℝ) (ctl : ZMod s → Fin l) (h : ZMod s → ℝ) (i : ZMod s) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range s,
    (u m σ (ctl i) (ctl (i + (j + 1 : ℕ))) - u m σ (ctl (i + 1)) (ctl (i + (j + 1 : ℕ))))
      * exp (-(∑ k ∈ Finset.range j, h (i + (k + 1 : ℕ))) * x) * w (h (i + (j + 1 : ℕ))) x

/-- `∑_{i=0}^{s-1} f_i`. -/
def fsum (m : Fin l → ℝ) (σ : ℝ) (ctl : ZMod s → Fin l) (h : ZMod s → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range s, f m σ ctl h (i : ZMod s) x

/-- **Conjecture G** (p. 224), for all numbers of controls `l`, weights `m`, signs `σ`,
chain lengths `s > 1`, cyclic control sequences (consecutive controls differ) and all
`h_j ∈ (0,1)` with `∑ h_j = 1`. -/
def ConjectureG : Prop :=
  ∀ (l s : ℕ) (m : Fin l → ℝ) (σ : ℝ) (ctl : ZMod s → Fin l) (h : ZMod s → ℝ),
    1 < s → (∀ i, 0 < m i) → (σ = 1 ∨ σ = -1) → (∀ i, ctl i ≠ ctl (i + 1)) →
    (∀ i, 0 < h i ∧ h i < 1) → ∑ i ∈ Finset.range s, h (i : ZMod s) = 1 →
    ∀ n : ℕ, 1 ≤ n → ZerosClaim (fsum m σ ctl h) n ∧
      ∀ d : ℕ, n = 2 * d → σ = (-1) ^ (d - 1) →
        {y | 0 < y ∧ iteratedDeriv n (fsum m σ ctl h) y = 0 ∧
          iteratedDeriv (n - 1) (fsum m σ ctl h) y < 0}.encard = (d / 2 : ℕ)

/-- `e^{-ax} w_b(x) = w_{a+b}(x) - w_a(x)`, cf. (18). -/
lemma exp_mul_w (a b x : ℝ) : exp (-a * x) * w b x = w (a + b) x - w a x := by
  unfold w
  by_cases hx : x = 0
  · simp [hx]
  · have hE := E_ne hx
    unfold E at hE
    have : exp (-((a + b) * x)) = exp (-a * x) * exp (-(b * x)) := by rw [← exp_add]; ring_nf
    rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, this,
      show -(a * x) = -a * x by ring]
    field_simp
    ring

lemma w_zero_left (x : ℝ) : w 0 x = 0 := by
  unfold w; split_ifs <;> simp

lemma w_one_left (x : ℝ) : w 1 x = 1 := by
  unfold w
  split_ifs with hx
  · rfl
  · rw [one_mul]
    exact div_self (E_ne hx)

/-- The control sequence `1, 2, 1, 2`. -/
def ctlG : ZMod 4 → Fin 2 := fun i => if i = 0 ∨ i = 2 then 0 else 1

/-- The parameters `h = (7/10, 1/10, 1/10, 1/10)`. -/
def hG : ZMod 4 → ℝ := fun i => if i = 0 then 7 / 10 else 1 / 10

/-- The combination `3 w_s(·; 1/10) + w_s(·; 3/10) - 2 w_s(·; 2/10)`. -/
def Q (x : ℝ) : ℝ := 3 * ws (1 / 10) x + ws (3 / 10) x - 2 * ws (1 / 5) x

lemma fsum_eq (m : Fin 2 → ℝ) (hm : ∀ i, 0 < m i) (σ x : ℝ) :
    fsum m σ ctlG hG x = σ * ((m 0 + m 1) ^ 2 / (m 0 * m 1)) * Q x := by
  have h0 := (hm 0).ne'
  have h1 := (hm 1).ne'
  have c0 : ctlG 0 = 0 := by decide
  have c1 : ctlG 1 = 1 := by decide
  have c2 : ctlG 2 = 0 := by decide
  have c3 : ctlG 3 = 1 := by decide
  have g0 : hG 0 = 7 / 10 := by simp [hG]
  have g1 : hG 1 = 1 / 10 := by rw [hG, ite_eq_right (by decide)]
  have g2 : hG 2 = 1 / 10 := by rw [hG, ite_eq_right (by decide)]
  have g3 : hG 3 = 1 / 10 := by rw [hG, ite_eq_right (by decide)]
  have u00 : u m σ 0 0 = -σ * m 1 / m 0 := by simp [u, Fin.sum_univ_two]
  have u11 : u m σ 1 1 = -σ * m 0 / m 1 := by simp [u, Fin.sum_univ_two]
  have u01 : u m σ 0 1 = σ := by simp [u]
  have u10 : u m σ 1 0 = σ := by simp [u]
  -- arithmetic in `ZMod 4`
  have a1 : ((1 : ℕ) : ZMod 4) = 1 := by decide
  have a2 : ((2 : ℕ) : ZMod 4) = 2 := by decide
  have a3 : ((3 : ℕ) : ZMod 4) = 3 := by decide
  have a4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
  have b1 : (1 : ZMod 4) + 1 = 2 := by decide
  have b2 : (1 : ZMod 4) + 2 = 3 := by decide
  have b3 : (1 : ZMod 4) + 3 = 0 := by decide
  have b4 : (2 : ZMod 4) + 1 = 3 := by decide
  have b5 : (2 : ZMod 4) + 2 = 0 := by decide
  have b6 : (2 : ZMod 4) + 3 = 1 := by decide
  have b7 : (3 : ZMod 4) + 1 = 0 := by decide
  have b8 : (3 : ZMod 4) + 2 = 1 := by decide
  have b9 : (3 : ZMod 4) + 3 = 2 := by decide
  have e : ∀ a b : ℝ, exp (-a * x) * w b x = w (a + b) x - w a x := fun a b => exp_mul_w a b x
  unfold fsum f
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.reduceAdd,
    a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8, b9, add_zero, c0, c1, c2, c3, g0, g1, g2, g3,
    u00, u11, u01, u10, mul_assoc, e, w_zero_left]
  unfold Q ws
  norm_num [w_one_left]
  field_simp
  ring

end ConjectureG

/-! ### Refutation of Conjecture G -/

lemma contDiff_Q : ContDiff ℝ ∞ Q := by
  unfold Q
  exact ((contDiff_const.mul (contDiff_ws _)).add (contDiff_ws _)).sub
    (contDiff_const.mul (contDiff_ws _))

lemma Q_neg (x : ℝ) : Q (-x) = -Q x := by
  unfold Q
  rw [ws_neg, ws_neg, ws_neg]
  ring

lemma iter_Q (n : ℕ) : iteratedDeriv n Q = fun x => 3 * iteratedDeriv n (ws (1 / 10)) x
    + iteratedDeriv n (ws (3 / 10)) x - 2 * iteratedDeriv n (ws (1 / 5)) x := by
  induction n with
  | zero => funext x; simp [Q]
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih]
    exact ((((hasDerivAt_iter (contDiff_ws (1 / 10)) n x).const_mul 3).fun_add
      (hasDerivAt_iter (contDiff_ws (3 / 10)) n x)).fun_sub
      ((hasDerivAt_iter (contDiff_ws (1 / 5)) n x).const_mul 2)).deriv

lemma tendsto_Q_top {n : ℕ} (hn : 1 ≤ n) : Tendsto (iteratedDeriv n Q) atTop (𝓝 0) := by
  rw [iter_Q]
  have h := (((tendsto_iter_top (lam := 1 / 10) (by norm_num) (by norm_num) hn).const_mul 3).add
    (tendsto_iter_top (lam := 3 / 10) (by norm_num) (by norm_num) hn)).sub
    ((tendsto_iter_top (lam := 1 / 5) (by norm_num) (by norm_num) hn).const_mul 2)
  simpa using h

/-- `T` at `x = -10 log u` is a polynomial in `u`. -/
lemma T_at (b : ℕ) {v : ℝ} (hv : 0 < v) :
    T ((b : ℝ) / 10) 4 (-10 * log v)
      = ∑ k ∈ Finset.range 5, c ((b : ℝ) / 10) 4 k * v ^ (b + 10 * k) := by
  unfold T
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← exp_log (pow_pos hv (b + 10 * k)), log_pow]
  congr 1
  push_cast
  ring

/-- The numerator of `Q''''` in terms of `v = e^{-x/10}`. -/
def R (v : ℝ) : ℝ :=
  4 * ∑ k ∈ Finset.range 5, c 1 4 k * v ^ (10 + 10 * k)
  - 3 * (∑ k ∈ Finset.range 5, c (1 / 10) 4 k * v ^ (1 + 10 * k)
    + ∑ k ∈ Finset.range 5, c (9 / 10) 4 k * v ^ (9 + 10 * k))
  - (∑ k ∈ Finset.range 5, c (3 / 10) 4 k * v ^ (3 + 10 * k)
    + ∑ k ∈ Finset.range 5, c (7 / 10) 4 k * v ^ (7 + 10 * k))
  + 2 * (∑ k ∈ Finset.range 5, c (1 / 5) 4 k * v ^ (2 + 10 * k)
    + ∑ k ∈ Finset.range 5, c (4 / 5) 4 k * v ^ (8 + 10 * k))

lemma Q4_at {v : ℝ} (hv : 0 < v) :
    (1 - v ^ 10) ^ 5 * iteratedDeriv 4 Q (-10 * log v) = R v := by
  have hE : E (-10 * log v) = 1 - v ^ 10 := by
    unfold E
    rw [← exp_log (pow_pos hv 10), log_pow]
    congr 2
    push_cast
    ring
  have h1 := T_at 10 hv
  have h2 := T_at 1 hv
  have h3 := T_at 9 hv
  have h4 := T_at 3 hv
  have h5 := T_at 7 hv
  have h6 := T_at 2 hv
  have h7 := T_at 8 hv
  rw [show ((10 : ℕ) : ℝ) / 10 = 1 by norm_num] at h1
  rw [show ((1 : ℕ) : ℝ) / 10 = 1 / 10 by norm_num] at h2
  rw [show ((9 : ℕ) : ℝ) / 10 = 9 / 10 by norm_num] at h3
  rw [show ((3 : ℕ) : ℝ) / 10 = 3 / 10 by norm_num] at h4
  rw [show ((7 : ℕ) : ℝ) / 10 = 7 / 10 by norm_num] at h5
  rw [show ((2 : ℕ) : ℝ) / 10 = 1 / 5 by norm_num] at h6
  rw [show ((8 : ℕ) : ℝ) / 10 = 4 / 5 by norm_num] at h7
  have k1 := iter_ws_mul (1 / 10) (n := 4) (by norm_num) (-10 * log v)
  have k2 := iter_ws_mul (3 / 10) (n := 4) (by norm_num) (-10 * log v)
  have k3 := iter_ws_mul (1 / 5) (n := 4) (by norm_num) (-10 * log v)
  rw [hE] at k1 k2 k3
  unfold N at k1 k2 k3
  rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, h1, h2, h3] at k1
  rw [show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num, h1, h4, h5] at k2
  rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, h1, h6, h7] at k3
  rw [iter_Q]
  unfold R
  linear_combination 3 * k1 + k2 - 2 * k3

lemma R1 : 0 < R (4 / 5) := by
  norm_num [R, c, Finset.sum_range_succ]

lemma R2 : R (1 / 2) < 0 := by
  norm_num [R, c, Finset.sum_range_succ]

lemma R3 : 0 < R (1 / 5) := by
  norm_num [R, c, Finset.sum_range_succ]

lemma R4 : R (1 / 10) < 0 := by
  norm_num [R, c, Finset.sum_range_succ]

lemma fac_pos {v : ℝ} (hv : 0 < v) (hv1 : v < 1) : 0 < (1 - v ^ 10) ^ 5 := by
  have : v ^ 10 < 1 := pow_lt_one₀ hv.le hv1 (by norm_num)
  exact pow_pos (by linarith) 5

lemma Q4_pos {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (h : 0 < R v) :
    0 < iteratedDeriv 4 Q (-10 * log v) := by
  rw [← Q4_at hv] at h
  exact (mul_pos_iff_of_pos_left (fac_pos hv hv1)).1 h

lemma Q4_neg {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (h : R v < 0) :
    iteratedDeriv 4 Q (-10 * log v) < 0 := by
  rw [← Q4_at hv] at h
  by_contra hcon
  exact absurd h (not_lt.2 (mul_nonneg (fac_pos hv hv1).le (not_lt.1 hcon)))

/-- `Q''''` has (at least) seven real zeros, three of them positive. -/
lemma Q4_zeros : ∃ z1 z2 z3, 0 < z1 ∧ z1 < z2 ∧ z2 < z3 ∧ iteratedDeriv 4 Q z1 = 0 ∧
    iteratedDeriv 4 Q z2 = 0 ∧ iteratedDeriv 4 Q z3 = 0 := by
  have p1 := Q4_pos (v := 4 / 5) (by norm_num) (by norm_num) R1
  have p2 := Q4_neg (v := 1 / 2) (by norm_num) (by norm_num) R2
  have p3 := Q4_pos (v := 1 / 5) (by norm_num) (by norm_num) R3
  have p4 := Q4_neg (v := 1 / 10) (by norm_num) (by norm_num) R4
  have l0 : log (4 / 5 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  have l1 : log (1 / 2 : ℝ) < log (4 / 5) := log_lt_log (by norm_num) (by norm_num)
  have l2 : log (1 / 5 : ℝ) < log (1 / 2) := log_lt_log (by norm_num) (by norm_num)
  have l3 : log (1 / 10 : ℝ) < log (1 / 5) := log_lt_log (by norm_num) (by norm_num)
  have hc : Continuous (iteratedDeriv 4 Q) := (contDiff_iter contDiff_Q 4).continuous
  obtain ⟨z1, h1, e1⟩ := intermediate_value_Ioo' (by linarith) hc.continuousOn ⟨p2, p1⟩
  obtain ⟨z2, h2, e2⟩ := intermediate_value_Ioo (by linarith) hc.continuousOn ⟨p2, p3⟩
  obtain ⟨z3, h3, e3⟩ := intermediate_value_Ioo' (by linarith) hc.continuousOn ⟨p4, p3⟩
  refine ⟨z1, z2, z3, ?_, h1.2.trans h2.1, h2.2.trans h3.1, e1, e2, e3⟩
  linarith [h1.1]

/-- Rolle with the limits `0` at `±∞`: the derivative has one zero more. -/
lemma zeros_up {H H' : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H' x) x) (hb : Tendsto H atBot (𝓝 0))
    (ht : Tendsto H atTop (𝓝 0)) (Z : Finset ℝ) (hne : Z.Nonempty) (hZ : ∀ z ∈ Z, H z = 0) :
    ∃ Z' : Finset ℝ, Z.card + 1 ≤ Z'.card ∧ ∀ z ∈ Z', H' z = 0 := by
  have hrolle : ∀ a b, a < b → H a = 0 → H b = 0 → ∃ c ∈ Ioo a b, H' c = 0 := by
    intro a b hab ha hbz
    exact exists_hasDerivAt_eq_zero hab (fun t _ => (hH t).continuousAt.continuousWithinAt)
      (by rw [ha, hbz]) (fun t _ => hH t)
  obtain ⟨T, hc, hT⟩ := rolle_finset_strong hrolle Z hZ
  have hmin := Z.min'_mem hne
  have hmax := Z.max'_mem hne
  have left : ∃ c < Z.min' hne, H' c = 0 := by
    set a := Z.min' hne with ha
    by_cases h0 : H (a - 1) = 0
    · obtain ⟨c, hc, h⟩ := hrolle (a - 1) a (by linarith) h0 (hZ _ hmin)
      exact ⟨c, hc.2, h⟩
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hb' : Tendsto (fun t => -1 * H t) atBot (𝓝 0) := by simpa using hb.const_mul (-1)
        obtain ⟨p, hp, hpv⟩ := exists_left hb' (a - 1) (v := -1 * H (a - 1)) (by linarith)
        obtain ⟨c, hc, h⟩ := interior_crit (fun t => (hH t).const_mul (-1)) hp
          (show a - 1 < a by linarith) hpv
          (show -1 * H a < -1 * H (a - 1) by rw [hZ _ hmin]; linarith)
        exact ⟨c, hc.2, by linarith⟩
      · obtain ⟨p, hp, hpv⟩ := exists_left hb (a - 1) hgt
        obtain ⟨c, hc, h⟩ := interior_crit hH hp (show a - 1 < a by linarith) hpv
          (show H a < H (a - 1) by rw [hZ _ hmin]; exact hgt)
        exact ⟨c, hc.2, h⟩
  have right : ∃ c, Z.max' hne < c ∧ H' c = 0 := by
    set a := Z.max' hne with ha
    by_cases h0 : H (a + 1) = 0
    · obtain ⟨c, hc, h⟩ := hrolle a (a + 1) (by linarith) (hZ _ hmax) h0
      exact ⟨c, hc.1, h⟩
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hb' : Tendsto (fun t => -1 * H t) atTop (𝓝 0) := by simpa using ht.const_mul (-1)
        obtain ⟨p, hp, hpv⟩ := exists_right hb' (a + 1) (v := -1 * H (a + 1)) (by linarith)
        obtain ⟨c, hc, h⟩ := interior_crit (fun t => (hH t).const_mul (-1))
          (show a < a + 1 by linarith) hp
          (show -1 * H a < -1 * H (a + 1) by rw [hZ _ hmax]; linarith) hpv
        exact ⟨c, hc.1, by linarith⟩
      · obtain ⟨p, hp, hpv⟩ := exists_right ht (a + 1) hgt
        obtain ⟨c, hc, h⟩ := interior_crit hH (show a < a + 1 by linarith) hp
          (show H a < H (a + 1) by rw [hZ _ hmax]; exact hgt) hpv
        exact ⟨c, hc.1, h⟩
  obtain ⟨c1, hc1, e1⟩ := left
  obtain ⟨c2, hc2, e2⟩ := right
  have h12 : c1 < c2 := hc1.trans_le ((Z.min'_le _ hmax).trans hc2.le)
  have n1 : c1 ∉ T := by
    intro h
    obtain ⟨_, _, _, s, hs, hlt⟩ := hT c1 h
    linarith [Z.min'_le s hs]
  have n2 : c2 ∉ T := by
    intro h
    obtain ⟨_, _, ⟨s, hs, hlt⟩, _⟩ := hT c2 h
    linarith [Z.le_max' s hs]
  refine ⟨insert c1 (insert c2 T), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem n2]
    · omega
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact h12.ne h
      · exact n1 h
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact e1
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact e2
      · exact (hT z hz).1

/-- For every `n ≥ 4` the `n`-th derivative of `Q` has at least `n + 3` real zeros. -/
theorem Q_zeros (k : ℕ) : ∃ Z : Finset ℝ, k + 7 ≤ Z.card ∧
    ∀ z ∈ Z, iteratedDeriv (k + 4) Q z = 0 := by
  induction k with
  | zero =>
    obtain ⟨z1, z2, z3, h1, h2, h3, e1, e2, e3⟩ := Q4_zeros
    have hneg : ∀ z, iteratedDeriv 4 Q z = 0 → iteratedDeriv 4 Q (-z) = 0 := by
      intro z hz; rw [iter_odd Q_neg, hz, mul_zero]
    have e0 : iteratedDeriv 4 Q 0 = 0 := by
      have := iter_odd Q_neg 4 0
      rw [neg_zero] at this
      norm_num at this
      linarith
    let g : Fin 7 → ℝ := ![-z3, -z2, -z1, 0, z1, z2, z3]
    have hg : StrictMono g := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i <;> simp [g] <;> linarith
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hg.injective]
      simp
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
      fin_cases i
      · exact hneg _ e3
      · exact hneg _ e2
      · exact hneg _ e1
      · exact e0
      · exact e1
      · exact e2
      · exact e3
  | succ k ih =>
    obtain ⟨Z, hc, hZ⟩ := ih
    have hne : Z.Nonempty := Finset.card_pos.1 (by omega)
    have ht := tendsto_Q_top (n := k + 4) (by omega)
    obtain ⟨Z', hc', hZ'⟩ := zeros_up (hasDerivAt_iter contDiff_Q (k + 4))
      (tendsto_iter_bot Q_neg ht) ht Z hne hZ
    refine ⟨Z', by omega, fun z hz => ?_⟩
    have := hZ' z hz
    rwa [show k + 4 + 1 = k + 1 + 4 by ring] at this

/-- For the control sequence `1, 2, 1, 2`, `h = (7/10, 1/10, 1/10, 1/10)`, **all** weights and
every `n ≥ 4`, the `n`-th derivative of `∑ f_i` has at least `n + 3` real zeros. -/
theorem fsum_zeros (m : Fin 2 → ℝ) (hm : ∀ i, 0 < m i) (σ : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∃ Z : Finset ℝ, n + 3 ≤ Z.card ∧ ∀ z ∈ Z, iteratedDeriv n (fsum m σ ctlG hG) z = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨Z, hc, hZ⟩ := Q_zeros k
  refine ⟨Z, by omega, fun z hz => ?_⟩
  rw [funext (fsum_eq m hm σ), iteratedDeriv_const_mul_field, hZ z hz, mul_zero]

/-- In particular the first assertion of Conjecture G fails for every `n ≥ 4`. -/
theorem not_zerosClaim (m : Fin 2 → ℝ) (hm : ∀ i, 0 < m i) (σ : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ¬ ZerosClaim (fsum m σ ctlG hG) n := by
  rintro ⟨x, _, hx, _⟩
  obtain ⟨Z, hc, hZ⟩ := fsum_zeros m hm σ hn
  have hsub : Z ⊆ Finset.univ.image x := by
    intro z hz
    obtain ⟨i, hi⟩ := (hx z).1 (hZ z hz)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The data of the counterexample satisfy every hypothesis of Conjecture G. -/
lemma dataG : (∀ i, ctlG i ≠ ctlG (i + 1)) ∧ (∀ i, 0 < hG i ∧ hG i < 1) ∧
    ∑ i ∈ Finset.range 4, hG (i : ZMod 4) = 1 := by
  refine ⟨by decide, fun i => ?_, ?_⟩
  · unfold hG
    split_ifs <;> norm_num
  · have e : ∀ i ∈ Finset.range 4, hG (i : ZMod 4) = if i = 0 then 7 / 10 else 1 / 10 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      interval_cases i <;> simp [hG] <;> decide
    rw [Finset.sum_congr rfl e]
    norm_num [Finset.sum_range_succ]

/-- **Conjecture G is false.** -/
theorem not_conjectureG : ¬ ConjectureG := by
  intro hG'
  have hm : ∀ i : Fin 2, (0 : ℝ) < (fun _ => 1 : Fin 2 → ℝ) i := fun _ => one_pos
  exact not_zerosClaim _ hm (-1) le_rfl
    (hG' 2 4 (fun _ => 1) (-1) ctlG hG (by norm_num) hm (Or.inr rfl) dataG.1 dataG.2.1 dataG.2.2
      4 (by norm_num)).1

/-- **Conjecture G fails also on the parameters of the system (24)**: with the weights
`m = (8, 2)` one has `S_k = ∑_{ι_j = k} h_j = m_k / (m_1 + m_2)` for both controls, and for every
`d ≥ 2`, `n = 2d`, `σ = (-1)^{d-1}`, the `n`-th derivative of `∑ f_i` has at least `n + 3`
real zeros instead of `n - 1`. -/
theorem conjectureG_fails_on_24 :
    ∃ m : Fin 2 → ℝ, (∀ i, 0 < m i) ∧
      (∀ k, ∑ i ∈ Finset.range 4, (if ctlG (i : ZMod 4) = k then hG (i : ZMod 4) else 0)
        = m k / ∑ j, m j) ∧
      ∀ d n : ℕ, 2 ≤ d → n = 2 * d → ∃ Z : Finset ℝ, n + 3 ≤ Z.card ∧
        ∀ z ∈ Z, iteratedDeriv n (fsum m ((-1) ^ (d - 1)) ctlG hG) z = 0 := by
  have hm : ∀ i : Fin 2, (0 : ℝ) < (![8, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  refine ⟨![8, 2], hm, ?_, fun d n hd hn => fsum_zeros _ hm _ (by omega)⟩
  have c0 : ctlG 0 = 0 := by decide
  have c1 : ctlG 1 = 1 := by decide
  have c2 : ctlG 2 = 0 := by decide
  have c3 : ctlG 3 = 1 := by decide
  have g0 : hG 0 = 7 / 10 := by simp [hG]
  have g1 : hG 1 = 1 / 10 := by rw [hG, ite_eq_right (by decide)]
  have g2 : hG 2 = 1 / 10 := by rw [hG, ite_eq_right (by decide)]
  have g3 : hG 3 = 1 / 10 := by rw [hG, ite_eq_right (by decide)]
  have a2 : ((2 : ℕ) : ZMod 4) = 2 := by decide
  have a3 : ((3 : ℕ) : ZMod 4) = 3 := by decide
  intro k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, a2, a3,
    c0, c1, c2, c3, g0, g1, g2, g3, Fin.sum_univ_two]
  fin_cases k <;> norm_num

/-! ### Conjecture G holds for 2-chains, and checks of the definitions -/

/-- The values `v_i u^{ι_j}` displayed on p. 213: `-σ m / m_j` if `ι_j = ι_i`, `σ m / m_j` if
`ι_j = ι_{i+1}`, and `0` otherwise. -/
lemma v_u {l : ℕ} (m : Fin l → ℝ) (hm : ∀ i, 0 < m i) (σ : ℝ) {a b : Fin l} (hab : a ≠ b)
    (j : Fin l) :
    u m σ a j - u m σ b j
      = if j = a then -σ * ((∑ k, m k) / m j) else if j = b then σ * ((∑ k, m k) / m j) else 0 := by
  have hj := (hm j).ne'
  unfold u
  by_cases h1 : a = j
  · subst h1
    rw [ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl]
    field_simp
    ring
  · by_cases h2 : b = j
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right (Ne.symm h1), ite_eq_left rfl]
      field_simp
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
      ring

/-- Example 2 of § 5: for a 2-chain `∑ f_i = σ (c_1 + c_2) w_s(·; h_1)` up to the factor `m/m'`. -/
lemma fsum_two {l : ℕ} (m : Fin l → ℝ) (hm : ∀ i, 0 < m i) (σ : ℝ) (ctl : ZMod 2 → Fin l)
    (h : ZMod 2 → ℝ) (hctl : ∀ i, ctl i ≠ ctl (i + 1)) (hsum : h 0 + h 1 = 1) (x : ℝ) :
    fsum m σ ctl h x
      = σ * ((∑ k, m k) / m (ctl 0) + (∑ k, m k) / m (ctl 1)) * ws (h 0) x := by
  have hne : ctl 0 ≠ ctl 1 := by simpa using hctl 0
  have a1 : ((1 : ℕ) : ZMod 2) = 1 := by decide
  have a2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have b1 : (1 : ZMod 2) + 1 = 0 := by decide
  have v00 : u m σ (ctl 0) (ctl 0) - u m σ (ctl 1) (ctl 0)
      = -σ * ((∑ k, m k) / m (ctl 0)) := by rw [v_u m hm σ hne, ite_eq_left rfl]
  have v01 : u m σ (ctl 0) (ctl 1) - u m σ (ctl 1) (ctl 1)
      = σ * ((∑ k, m k) / m (ctl 1)) := by
    rw [v_u m hm σ hne, ite_eq_right hne.symm, ite_eq_left rfl]
  have v10 : u m σ (ctl 1) (ctl 1) - u m σ (ctl 0) (ctl 1)
      = -σ * ((∑ k, m k) / m (ctl 1)) := by rw [v_u m hm σ hne.symm, ite_eq_left rfl]
  have v11 : u m σ (ctl 1) (ctl 0) - u m σ (ctl 0) (ctl 0)
      = σ * ((∑ k, m k) / m (ctl 0)) := by
    rw [v_u m hm σ hne.symm, ite_eq_right hne, ite_eq_left rfl]
  have e : ∀ a b : ℝ, exp (-a * x) * w b x = w (a + b) x - w a x := fun a b => exp_mul_w a b x
  unfold fsum f
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.reduceAdd,
    a1, a2, b1, add_zero, v00, v01, v10, v11, mul_assoc, e, w_zero_left]
  rw [add_comm (h 1) (h 0), hsum, w_one_left]
  unfold ws
  rw [show (1 : ℝ) - h 0 = h 1 by linarith]
  ring

/-- **Conjecture G is true for 2-chains** (any number of controls, any weights). -/
theorem conjectureG_two_chains {l : ℕ} (m : Fin l → ℝ) (hm : ∀ i, 0 < m i) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (ctl : ZMod 2 → Fin l) (h : ZMod 2 → ℝ)
    (hctl : ∀ i, ctl i ≠ ctl (i + 1)) (hh : ∀ i, 0 < h i ∧ h i < 1) (hsum : h 0 + h 1 = 1)
    (n : ℕ) (hn : 1 ≤ n) : ZerosClaim (fsum m σ ctl h) n ∧
      ∀ d : ℕ, n = 2 * d → σ = (-1) ^ (d - 1) →
        {y | 0 < y ∧ iteratedDeriv n (fsum m σ ctl h) y = 0 ∧
          iteratedDeriv (n - 1) (fsum m σ ctl h) y < 0}.encard = (d / 2 : ℕ) := by
  set C : ℝ := (∑ k, m k) / m (ctl 0) + (∑ k, m k) / m (ctl 1) with hC
  have hM : 0 < ∑ k, m k := Finset.sum_pos (fun i _ => hm i) ⟨ctl 0, Finset.mem_univ _⟩
  have hCpos : 0 < C := add_pos (div_pos hM (hm _)) (div_pos hM (hm _))
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hK : σ * C ≠ 0 := mul_ne_zero hσ0 hCpos.ne'
  have hit : ∀ k y, iteratedDeriv k (fsum m σ ctl h) y = σ * C * iteratedDeriv k (ws (h 0)) y := by
    intro k y
    rw [funext (fsum_two m hm σ ctl h hctl hsum), iteratedDeriv_const_mul_field]
  have hz : ∀ y, iteratedDeriv n (fsum m σ ctl h) y = 0 ↔ iteratedDeriv n (ws (h 0)) y = 0 := by
    intro y
    rw [hit, mul_eq_zero]
    exact or_iff_right hK
  obtain ⟨⟨x, h1, h2, h3, h4⟩, h5⟩ := conjectureS (h 0) (hh 0).1 (hh 0).2 n hn
  refine ⟨⟨x, h1, fun y => (hz y).trans (h2 y), fun i j hij => ?_, ?_⟩, fun d hd hs => ?_⟩
  · rw [hit, hit]
    have := mul_neg_of_pos_of_neg (mul_self_pos.2 hK) (h3 i j hij)
    calc _ = (σ * C * (σ * C)) * (iteratedDeriv (n - 1) (ws (h 0)) (x i) *
          iteratedDeriv (n - 1) (ws (h 0)) (x j)) := by ring
      _ < 0 := this
  · simp only [hz]
    exact h4
  · have key : ∀ y, iteratedDeriv (n - 1) (fsum m σ ctl h) y < 0
        ↔ (-1) ^ (d - 1) * iteratedDeriv (n - 1) (ws (h 0)) y < 0 := by
      intro y
      rw [hit, hs, show (-1 : ℝ) ^ (d - 1) * C * iteratedDeriv (n - 1) (ws (h 0)) y
        = C * ((-1) ^ (d - 1) * iteratedDeriv (n - 1) (ws (h 0)) y) by ring]
      constructor
      · intro hlt
        by_contra hcon
        exact absurd hlt (not_lt.2 (mul_nonneg hCpos.le (not_lt.1 hcon)))
      · exact mul_neg_of_pos_of_neg hCpos
    simp only [hz, key]
    exact h5 d hd

/-- The formula printed in Conjecture S has `e^{λx}`, `e^{(1-λ)x}` where the definition of `w_s` in
§ 7 has `e^{-λx}`, `e^{-(1-λ)x}`. This is the printed formula (analytically continued to `0`). -/
def wsPrinted (lam x : ℝ) : ℝ :=
  if x = 0 then -2 else
    (1 - exp (lam * x)) / (1 - exp (-x)) + (1 - exp ((1 - lam) * x)) / (1 - exp (-x)) - 1

/-- The printed formula cannot be meant: for `λ = 1/2` its second derivative has no zero at all
(the conjecture asserts exactly one), although `λ = 1/2` is the case proved by Borisov. -/
theorem printed_formula_fails (x : ℝ) : iteratedDeriv 2 (wsPrinted (1 / 2)) x < 0 := by
  have hfun : wsPrinted (1 / 2) = fun x => -2 * (exp (x / 2) - 1 + (1 + exp (x / 2))⁻¹) - 1 := by
    funext x
    have hy : 0 < exp (x / 2) := exp_pos _
    unfold wsPrinted
    split_ifs with hx
    · rw [hx]; norm_num
    · have hE := E_ne hx
      unfold E at hE
      have e1 : exp (-x) * (exp (x / 2) * exp (x / 2)) = 1 := by
        rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
      rw [show (1 - 1 / 2 : ℝ) * x = x / 2 by ring, show (1 / 2 : ℝ) * x = x / 2 by ring]
      have hy1 : (1 + exp (x / 2)) ≠ 0 := by positivity
      field_simp
      linear_combination (-2 : ℝ) * e1
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (x / 2)) (exp (x / 2) / 2) x := by
    intro x
    have h := ((hasDerivAt_id x).div_const 2).exp
    simpa [div_eq_mul_inv] using h
  have h1 : deriv (wsPrinted (1 / 2)) = fun x =>
      -(exp (x / 2)) + exp (x / 2) * ((1 + exp (x / 2))⁻¹ * (1 + exp (x / 2))⁻¹) := by
    funext x
    have hy1 : (1 + exp (x / 2)) ≠ 0 := by positivity
    rw [hfun]
    have := ((((hd x).sub_const 1).fun_add (((hd x).const_add 1).fun_inv hy1)).const_mul
      (-2)).sub_const 1
    rw [this.deriv]
    field_simp
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have hy : 0 < exp (x / 2) := exp_pos _
  have hy1 : (1 + exp (x / 2)) ≠ 0 := by positivity
  have hinv := ((hd x).const_add 1).fun_inv hy1
  have := (hd x).fun_neg.fun_add ((hd x).fun_mul (hinv.fun_mul hinv))
  rw [this.deriv]
  set y := exp (x / 2) with hydef
  have : -(y / 2) + (y / 2 * ((1 + y)⁻¹ * (1 + y)⁻¹) +
      y * (-(y / 2) / (1 + y) ^ 2 * (1 + y)⁻¹ + (1 + y)⁻¹ * (-(y / 2) / (1 + y) ^ 2)))
      = -(y / 2) * (y * (4 + 3 * y + y ^ 2)) / (1 + y) ^ 3 := by
    field_simp
    ring
  rw [this]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have : 0 < y / 2 * (y * (4 + 3 * y + y ^ 2)) := by positivity
  linarith

end Fuller
