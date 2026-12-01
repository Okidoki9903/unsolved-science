import Mathlib

/-!
# Evicting file keys with a predictor ("Dynamic Data Protection")

Source: "Data Security on Mobile Devices", arXiv:2105.12613v1, Section 3.5, which recommends "an
intelligent system which learns from user and app behavior to predict when certain file keys will be
used, and evict the encryption keys from memory of files which are unlikely to be imminently used" and
which "could fetch keys as needed".

Model. After a use of a file its key may stay in memory. Keeping it costs one unit per unit of time
(exposure to an attacker who reads memory). Evicting it costs `R` at the next use (fetching the key,
re-authentication). If the next use comes after a gap `g`, evicting at idle time `x` (`x = ⊤`: never)
costs `g` if `g < x`, and `x + R` otherwise. Before the gap starts, a predictor announces a guess `y` of
the gap. A policy chooses `x` from `y` and from everything observed before. This is the ski-rental
problem with predictions.

Results, for `R > 0`.
* `opt_le_cost`, `exists_cost_eq_opt`: the offline optimum of a gap is `min g R`.
* `two_le_of_competitive`: no policy, with any predictor, stays below `c * optimum + b` on all sequences
  with `c < 2`.
* `trust_exact`, `trust_robust`: the policy that trusts the predictor until its first costly error is
  exactly optimal when the predictions are correct, and never costs more than `2 * optimum + R`. By the
  previous item the factor `2` is best possible, and `1` trivially is.
* `consistent`, `robust`, `frontier`: if every single gap has to be handled well (no additive constant),
  the best trade-off is `1 + lam` with correct predictions against `1 + 1/lam` without.
-/

namespace KeyEviction

open ENNReal NNReal

/-- Cost of one gap `g` when the key is evicted at idle time `x`. -/
noncomputable def cost (R : ℝ) (x : ℝ≥0∞) (g : ℝ≥0) : ℝ :=
  if (g : ℝ≥0∞) < x then g else x.toReal + R

/-- Offline optimum of one gap: keep the key, or evict it at once. -/
noncomputable def opt (R : ℝ) (g : ℝ≥0) : ℝ := min (g : ℝ) R

theorem cost_of_lt {R : ℝ} {x : ℝ≥0∞} {g : ℝ≥0} (h : (g : ℝ≥0∞) < x) : cost R x g = g := ite_eq_left h

theorem cost_of_le {R : ℝ} {x : ℝ≥0∞} {g : ℝ≥0} (h : x ≤ g) : cost R x g = x.toReal + R :=
  ite_eq_right (not_lt.2 h)

/-- The cost of a finite threshold in real terms. -/
theorem cost_ofReal (R : ℝ) {a : ℝ} (ha : 0 ≤ a) (g : ℝ≥0) :
    cost R (ENNReal.ofReal a) g = if (g : ℝ) < a then (g : ℝ) else a + R := by
  have h : ((g : ℝ≥0∞) < ENNReal.ofReal a) ↔ (g : ℝ) < a := by
    rw [← ENNReal.ofReal_coe_nnreal]
    constructor
    · intro h
      by_contra hc
      exact absurd h (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 hc)))
    · intro h
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt g.2 h)).2 h
  unfold cost
  by_cases hc : (g : ℝ) < a
  · rw [ite_eq_left (h.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (h.1 h')), ite_eq_right hc, ENNReal.toReal_ofReal ha]

theorem opt_nonneg {R : ℝ} (hR : 0 ≤ R) (g : ℝ≥0) : 0 ≤ opt R g := le_min g.2 hR

theorem opt_le_cost {R : ℝ} (x : ℝ≥0∞) (g : ℝ≥0) : opt R g ≤ cost R x g := by
  rcases lt_or_ge (g : ℝ≥0∞) x with h | h
  · rw [cost_of_lt h]; exact min_le_left _ _
  · rw [cost_of_le h]
    exact (min_le_right _ _).trans (by linarith [ENNReal.toReal_nonneg (a := x)])

theorem exists_cost_eq_opt (R : ℝ) (g : ℝ≥0) : ∃ x, cost R x g = opt R g := by
  rcases le_total (g : ℝ) R with h | h
  · exact ⟨⊤, by rw [cost_of_lt ENNReal.coe_lt_top, opt, min_eq_left h]⟩
  · exact ⟨0, by rw [cost_of_le zero_le, opt, min_eq_right h]; simp⟩

/-- Evicting after idle time `R` costs at most twice the optimum of the gap. -/
theorem cost_R_le {R : ℝ} (hR : 0 ≤ R) (g : ℝ≥0) : cost R (ENNReal.ofReal R) g ≤ 2 * opt R g := by
  have hg : (0 : ℝ) ≤ g := g.2
  rw [cost_ofReal R hR, opt]
  split_ifs with h
  · rw [min_eq_left h.le]; linarith
  · rw [min_eq_right (not_lt.1 h)]; linarith

/-! ### Policies on sequences of gaps -/

/-- A policy: the past `(prediction, gap)` pairs and the current prediction determine the threshold. -/
abbrev Policy := List (ℝ≥0 × ℝ≥0) → ℝ≥0 → ℝ≥0∞

/-- Total cost of a policy on a sequence of `(prediction, gap)` pairs, after the history `h`. -/
noncomputable def total (R : ℝ) (π : Policy) : List (ℝ≥0 × ℝ≥0) → List (ℝ≥0 × ℝ≥0) → ℝ
  | _, [] => 0
  | h, p :: l => cost R (π h p.1) p.2 + total R π (h ++ [p]) l

/-- Offline optimum of a sequence. -/
noncomputable def optTotal (R : ℝ) : List (ℝ≥0 × ℝ≥0) → ℝ
  | [] => 0
  | p :: l => opt R p.2 + optTotal R l

theorem optTotal_nonneg {R : ℝ} (hR : 0 ≤ R) (l : List (ℝ≥0 × ℝ≥0)) : 0 ≤ optTotal R l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih => exact add_nonneg (opt_nonneg hR _) ih

/-- The adversary: for every policy, history and prediction there is a gap that costs at least `R` and
at least twice the optimum. -/
theorem exists_bad_gap {R : ℝ} (hR : 0 < R) (x : ℝ≥0∞) :
    ∃ g : ℝ≥0, 2 * opt R g ≤ cost R x g ∧ R ≤ cost R x g := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · refine ⟨(2 * R).toNNReal, ?_⟩
    have hg : (((2 * R).toNNReal : ℝ≥0) : ℝ) = 2 * R := Real.coe_toNNReal _ (by positivity)
    rw [cost_of_lt ENNReal.coe_lt_top, hg]
    have h : opt R (2 * R).toNNReal ≤ R := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  · refine ⟨x.toNNReal, ?_⟩
    have hc : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx
    rw [cost_of_le hc.ge]
    have h1 : opt R x.toNNReal ≤ x.toReal := min_le_left _ _
    have h2 : opt R x.toNNReal ≤ R := min_le_right _ _
    have h3 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
    exact ⟨by linarith, by linarith⟩

/-- The predictions in `l` are those of the predictor `pred`, a function of the past. -/
def Follows (pred : List (ℝ≥0 × ℝ≥0) → ℝ≥0) :
    List (ℝ≥0 × ℝ≥0) → List (ℝ≥0 × ℝ≥0) → Prop
  | _, [] => True
  | h, p :: l => p.1 = pred h ∧ Follows pred (h ++ [p]) l

theorem exists_bad_sequence {R : ℝ} (hR : 0 < R) (π : Policy) (pred : List (ℝ≥0 × ℝ≥0) → ℝ≥0)
    (n : ℕ) (h : List (ℝ≥0 × ℝ≥0)) :
    ∃ l, Follows pred h l ∧ 2 * optTotal R l ≤ total R π h l ∧ n * R ≤ total R π h l := by
  induction n generalizing h with
  | zero => exact ⟨[], trivial, by simp [optTotal, total], by simp [total]⟩
  | succ n ih =>
    obtain ⟨g, h1, h2⟩ := exists_bad_gap hR (π h (pred h))
    obtain ⟨l, h0, h3, h4⟩ := ih (h ++ [(pred h, g)])
    refine ⟨(pred h, g) :: l, ⟨rfl, h0⟩, ?_, ?_⟩
    · simp only [optTotal, total]; linarith
    · simp only [total]; push_cast; linarith

/-- **Lower bound.** For every predictor that does not see the future, no policy is better than
`2`-competitive on the sequences with the predictions of that predictor, even with an additive constant. -/
theorem two_le_of_competitive {R : ℝ} (hR : 0 < R) (π : Policy) (pred : List (ℝ≥0 × ℝ≥0) → ℝ≥0)
    {c b : ℝ} (h : ∀ l, Follows pred [] l → total R π [] l ≤ c * optTotal R l + b) : 2 ≤ c := by
  by_contra hc
  push Not at hc
  -- it suffices to treat nonnegative `c`
  have key : ∀ c' : ℝ, 0 ≤ c' → c' < 2 → ¬ ∀ l, Follows pred [] l →
      total R π [] l ≤ c' * optTotal R l + b := by
    intro c' h0 h2 hall
    obtain ⟨n, hn⟩ := exists_nat_gt (b / ((1 - c' / 2) * R))
    obtain ⟨l, hl0, hl1, hl2⟩ := exists_bad_sequence hR π pred n []
    have h3 := hall l hl0
    have hpos : 0 < (1 - c' / 2) * R := mul_pos (by linarith) hR
    rw [div_lt_iff₀ hpos] at hn
    have h4 : c' * optTotal R l ≤ c' / 2 * total R π [] l := by nlinarith
    have h5 : (1 - c' / 2) * (n * R) ≤ (1 - c' / 2) * total R π [] l :=
      mul_le_mul_of_nonneg_left hl2 (by linarith)
    nlinarith
  refine key (max c 0) (le_max_right _ _) (max_lt hc two_pos) fun l hl => (h l hl).trans ?_
  have := mul_le_mul_of_nonneg_right (le_max_left c 0) (optTotal_nonneg hR.le l)
  linarith

/-! ### Trust the predictor until its first costly error -/

/-- A costly error: a long gap was predicted, the key was evicted, and it was needed soon. -/
def Costly (R : ℝ) (p : ℝ≥0 × ℝ≥0) : Prop := R ≤ (p.1 : ℝ) ∧ (p.2 : ℝ) < R

open Classical in
/-- Predicted short: evict after idle time `R`. Predicted long: evict at once as long as no costly error
has occurred, and after idle time `R` from then on. -/
noncomputable def trust (R : ℝ) : Policy := fun h y =>
  if (y : ℝ) < R then ENNReal.ofReal R
  else if ∃ p ∈ h, Costly R p then ENNReal.ofReal R else 0

/-- **Consistency 1.** With correct predictions the policy is exactly optimal on every sequence. -/
theorem trust_exact {R : ℝ} (hR : 0 ≤ R) (l : List (ℝ≥0 × ℝ≥0)) (hl : ∀ p ∈ l, p.1 = p.2)
    (h : List (ℝ≥0 × ℝ≥0)) (hh : ∀ p ∈ h, p.1 = p.2) :
    total R (trust R) h l = optTotal R l := by
  induction l generalizing h with
  | nil => rfl
  | cons p l ih =>
    have hp : p.1 = p.2 := hl p (by simp)
    have hrest := ih (fun q hq => hl q (by simp [hq])) (h ++ [p]) (by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hh q hq
      · rw [List.mem_singleton.1 hq]; exact hp)
    simp only [total, optTotal]
    rw [hrest]
    congr 1
    rcases lt_or_ge (p.1 : ℝ) R with hy | hy
    · have ht : trust R h p.1 = ENNReal.ofReal R := ite_eq_left hy
      rw [ht, cost_ofReal R hR, ite_eq_left (hp ▸ hy), opt, min_eq_left (hp ▸ hy).le]
    · have hno : ¬ ∃ q ∈ h, Costly R q := by
        rintro ⟨q, hq, h1, h2⟩
        rw [hh q hq] at h1
        linarith
      have ht : trust R h p.1 = 0 := by
        unfold trust; rw [ite_eq_right (not_lt.2 hy), ite_eq_right hno]
      rw [ht, cost_of_le zero_le, opt, min_eq_right (hp ▸ hy)]
      simp

open Classical in
theorem trust_robust_aux {R : ℝ} (hR : 0 ≤ R) (l : List (ℝ≥0 × ℝ≥0)) (h : List (ℝ≥0 × ℝ≥0)) :
    total R (trust R) h l ≤ 2 * optTotal R l + if ∃ p ∈ h, Costly R p then 0 else R := by
  induction l generalizing h with
  | nil =>
    simp only [total, optTotal]
    split_ifs <;> linarith
  | cons p l ih =>
    have hrest := ih (h ++ [p])
    simp only [total, optTotal]
    by_cases hc : ∃ q ∈ h, Costly R q
    · have hc' : ∃ q ∈ h ++ [p], Costly R q := by
        obtain ⟨q, hq, hq'⟩ := hc
        exact ⟨q, List.mem_append_left _ hq, hq'⟩
      have ht : trust R h p.1 = ENNReal.ofReal R := by
        unfold trust; split_ifs <;> rfl
      rw [ite_eq_left hc'] at hrest
      rw [ite_eq_left hc, ht]
      have := cost_R_le hR p.2
      linarith
    · rw [ite_eq_right hc]
      by_cases hp : Costly R p
      · have hc' : ∃ q ∈ h ++ [p], Costly R q := ⟨p, by simp, hp⟩
        rw [ite_eq_left hc'] at hrest
        have ht : trust R h p.1 = 0 := by
          unfold trust; rw [ite_eq_right (not_lt.2 hp.1), ite_eq_right hc]
        rw [ht, cost_of_le zero_le]
        have := opt_nonneg hR p.2
        simp only [ENNReal.toReal_zero, zero_add]
        linarith
      · have hc' : ¬ ∃ q ∈ h ++ [p], Costly R q := by
          rintro ⟨q, hq, hq'⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact hc ⟨q, hq, hq'⟩
          · rw [List.mem_singleton.1 hq] at hq'; exact hp hq'
        rw [ite_eq_right hc'] at hrest
        have hcost : cost R (trust R h p.1) p.2 ≤ 2 * opt R p.2 := by
          rcases lt_or_ge (p.1 : ℝ) R with hy | hy
          · have ht : trust R h p.1 = ENNReal.ofReal R := ite_eq_left hy
            rw [ht]; exact cost_R_le hR p.2
          · have hg : R ≤ (p.2 : ℝ) := by
              by_contra hcon
              exact hp ⟨hy, not_le.1 hcon⟩
            have ht : trust R h p.1 = 0 := by
              unfold trust; rw [ite_eq_right (not_lt.2 hy), ite_eq_right hc]
            rw [ht, cost_of_le zero_le, opt, min_eq_right hg]
            simp only [ENNReal.toReal_zero, zero_add]
            linarith
        linarith

/-- **Robustness 2.** Whatever the predictions, the policy never costs more than twice the optimum plus
the price `R` of one interruption. -/
theorem trust_robust {R : ℝ} (hR : 0 ≤ R) (l : List (ℝ≥0 × ℝ≥0)) :
    total R (trust R) [] l ≤ 2 * optTotal R l + R := by
  classical
  have := trust_robust_aux hR l []
  simpa using this

/-! ### The trade-off for a single gap -/

/-- The threshold rule of Purohit, Svitkina and Kumar with parameter `lam`. -/
noncomputable def rule (R lam : ℝ) (y : ℝ≥0) : ℝ≥0∞ :=
  if R ≤ (y : ℝ) then ENNReal.ofReal (lam * R) else ENNReal.ofReal (R / lam)

theorem consistent {R lam : ℝ} (hR : 0 < R) (h0 : 0 < lam) (h1 : lam ≤ 1) (g : ℝ≥0) :
    cost R (rule R lam g) g ≤ (1 + lam) * opt R g := by
  have hg : (0 : ℝ) ≤ g := g.2
  unfold rule
  split_ifs with h
  · rw [cost_ofReal R (by positivity), ite_eq_right (by nlinarith), opt, min_eq_right h]
    linarith
  · push Not at h
    have : (g : ℝ) < R / lam := by rw [lt_div_iff₀ h0]; nlinarith
    rw [cost_ofReal R (by positivity), ite_eq_left this, opt, min_eq_left h.le]
    nlinarith

theorem robust {R lam : ℝ} (hR : 0 < R) (h0 : 0 < lam) (h1 : lam ≤ 1) (y g : ℝ≥0) :
    cost R (rule R lam y) g ≤ (1 + 1 / lam) * opt R g := by
  have hg : (0 : ℝ) ≤ g := g.2
  have hil : 1 ≤ 1 / lam := by rw [le_div_iff₀ h0]; linarith
  have e : (1 + 1 / lam) * (lam * R) = lam * R + R := by field_simp
  unfold rule
  split_ifs with h
  · rw [cost_ofReal R (by positivity)]
    split_ifs with hc
    · have : (g : ℝ) ≤ R := by nlinarith
      rw [opt, min_eq_left this]
      nlinarith
    · have : lam * R ≤ opt R g := le_min (not_lt.1 hc) (by nlinarith)
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + 1 / lam)
      linarith
  · rw [cost_ofReal R (by positivity)]
    have e2 : R / lam = 1 / lam * R := by ring
    split_ifs with hc
    · rcases le_total (g : ℝ) R with hgR | hgR
      · rw [opt, min_eq_left hgR]; nlinarith
      · rw [opt, min_eq_right hgR]; rw [e2] at hc; nlinarith
    · have : R ≤ (g : ℝ) := by
        have : R ≤ R / lam := by rw [e2]; nlinarith
        linarith [not_lt.1 hc]
      rw [opt, min_eq_right this, e2]; linarith

/-- **The trade-off is tight**: a rule that is `1 + lam`-consistent on every gap has robustness at least
`1 + 1/lam`. -/
theorem frontier {R lam ρ : ℝ} (hR : 0 < R) (h0 : 0 < lam) (h1 : lam ≤ 1) (r : ℝ≥0 → ℝ≥0∞)
    (hcons : ∀ g, cost R (r g) g ≤ (1 + lam) * opt R g)
    (hrob : ∀ y g, cost R (r y) g ≤ ρ * opt R g) : 1 + 1 / lam ≤ ρ := by
  set y : ℝ≥0 := (3 * R).toNNReal with hy
  have hyR : (y : ℝ) = 3 * R := Real.coe_toNNReal _ (by positivity)
  have hc := hcons y
  have ho : opt R y = R := by rw [opt, min_eq_right (by rw [hyR]; linarith)]
  rw [ho] at hc
  -- the rule evicts before the predicted use
  have hx : r y ≤ y := by
    by_contra hcon
    rw [cost_of_lt (not_le.1 hcon), hyR] at hc
    nlinarith
  rw [cost_of_le hx] at hc
  have hfin : r y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hx
  have hg := hrob y (r y).toNNReal
  rw [cost_of_le (ENNReal.coe_toNNReal hfin).ge] at hg
  have ha : (((r y).toNNReal : ℝ≥0) : ℝ) = (r y).toReal := rfl
  set a := (r y).toReal with hadef
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hal : a ≤ lam * R := by linarith
  rw [opt, ha, min_eq_left (by nlinarith)] at hg
  have ha1 : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hg; linarith
  have hρ : 1 < ρ := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h2 : R ≤ (ρ - 1) * (lam * R) := by nlinarith
  have h3 : 1 ≤ (ρ - 1) * lam := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h4 : 1 / lam ≤ ρ - 1 := by rw [div_le_iff₀ h0]; exact h3
  linarith

end KeyEviction
