import Mathlib

/-!
# The profit property of binomial replicating portfolios (Halidias, Problem 4)

N. Halidias, *Option pricing: examples and open problems*, Monte Carlo Methods Appl. 30 (2024), 1-17
(SOC-20086); open-access version doi:10.20944/preprints202211.0210.v4. Problem 4 there reads: "Does the
(realistic) binomial model can produce a replicating portfolio with the profit property for any known
contract? Let a replicating portfolio such that [its initial value is minimal] and the minimum is taken
over all the replicating portfolios. The question is: does this portfolio has the profit property for a
specific contract? If yes, what is the probability of profit for the writer?"

Setting of the paper: one period, zero interest rate, rates `0 < d < u` chosen by the writer. A portfolio
replicates (Definition 3) if it covers the payoff at all binomial prices. Profit property (Definition 2):
the profit is an increasing function of `u - u*` and of `d* - d`, where `u*, d*` are the realized rates;
the paper uses it to conclude that the writer has a profit on the event `d < S_T / S_0 < u`.

Answers proved here:
1. No (`butterfly_no_portfolio`): for a butterfly spread no portfolio has the profit property, for no rates.
2. One asset: for every convex payoff the cheapest replicating portfolio has the profit property
   (`convex_profitProperty`, with `hedge_minimal`, `hedge_unique`); it never loses between the two
   binomial prices, for all rates, iff the payoff is convex (`safe_iff_convex`).
3. Several assets: all replicating portfolios are free of losses on the box of the writer, for all rates,
   iff the payoff is convex in each price separately (`safe_iff_separatelyConvex`).
4. Probability of profit: for a convex payoff on one asset (not a straight line between the binomial
   prices) it equals the probability of `d < S_T / S_0 < u`, under every law of `S_T`
   (`probability_of_profit`).
-/

open Set

set_option linter.unusedSectionVars false

namespace BinomialHedge

/-! ## One asset -/

section OneAsset

/-- Profit of the writer at the final price `x`: portfolio of `a` shares and cash `b`, minus the payoff. -/
def profit (P : ℝ → ℝ) (a b x : ℝ) : ℝ := a * x + b - P x

/-- Shares of the binomial replicating portfolio, where `lo = d S₀` and `hi = u S₀`. -/
noncomputable def hedgeA (P : ℝ → ℝ) (lo hi : ℝ) : ℝ := (P hi - P lo) / (hi - lo)

/-- Cash of the binomial replicating portfolio. -/
noncomputable def hedgeB (P : ℝ → ℝ) (lo hi : ℝ) : ℝ := P lo - hedgeA P lo hi * lo

/-- Definition 2 for one asset. The final price is `u* S₀` after an up move and `d* S₀` after a down
move; `κ` separates the two. The profit increases in `u - u*` iff it decreases in the price on the up
side, and it increases in `d* - d` iff it increases in the price on the down side. -/
def ProfitProperty (f : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ κ ∈ Icc lo hi, MonotoneOn f (Ioc 0 κ) ∧ AntitoneOn f (Ici κ)

/-- `(a, b)` covers the payoff at the two binomial prices (Definition 3). -/
def Covers (P : ℝ → ℝ) (lo hi a b : ℝ) : Prop := P lo ≤ a * lo + b ∧ P hi ≤ a * hi + b

variable {P : ℝ → ℝ} {lo hi : ℝ}

lemma hedge_lo : hedgeA P lo hi * lo + hedgeB P lo hi = P lo := by unfold hedgeB; ring

lemma hedge_hi (h : lo < hi) : hedgeA P lo hi * hi + hedgeB P lo hi = P hi := by
  unfold hedgeB hedgeA
  have : hi - lo ≠ 0 := by linarith
  field_simp
  ring

/-- The binomial portfolio covers the payoff ... -/
theorem hedge_covers (h : lo < hi) : Covers P lo hi (hedgeA P lo hi) (hedgeB P lo hi) :=
  ⟨hedge_lo.ge, (hedge_hi h).ge⟩

/-- ... and it is the cheapest portfolio that does, for every initial price between `lo` and `hi`. -/
theorem hedge_minimal (h : lo < hi) {a b S : ℝ} (hS : S ∈ Icc lo hi) (hc : Covers P lo hi a b) :
    hedgeA P lo hi * S + hedgeB P lo hi ≤ a * S + b := by
  have h1 := hedge_lo (P := P) (lo := lo) (hi := hi)
  have h2 := hedge_hi (P := P) h
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨s1, s2⟩ := hS
  have key : 0 ≤ (hi - lo) * (a * S + b - (hedgeA P lo hi * S + hedgeB P lo hi)) := by
    have e : (hi - lo) * (a * S + b - (hedgeA P lo hi * S + hedgeB P lo hi)) =
        (hi - S) * (a * lo + b - (hedgeA P lo hi * lo + hedgeB P lo hi)) +
        (S - lo) * (a * hi + b - (hedgeA P lo hi * hi + hedgeB P lo hi)) := by ring
    rw [e, h1, h2]
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have := nonneg_of_mul_nonneg_right key (by linarith)
  linarith

/-- Only one cheapest portfolio exists when the initial price is strictly between `lo` and `hi`. -/
theorem hedge_unique (h : lo < hi) {a b S : ℝ} (hS : S ∈ Ioo lo hi) (hc : Covers P lo hi a b)
    (he : a * S + b = hedgeA P lo hi * S + hedgeB P lo hi) :
    a = hedgeA P lo hi ∧ b = hedgeB P lo hi := by
  have h1 := hedge_lo (P := P) (lo := lo) (hi := hi)
  have h2 := hedge_hi (P := P) h
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨s1, s2⟩ := hS
  set A := hedgeA P lo hi
  set B := hedgeB P lo hi
  have e1 : (a - A) * (S - lo) ≤ 0 := by nlinarith
  have e2 : 0 ≤ (a - A) * (hi - S) := by nlinarith
  have hA : a = A := by
    rcases lt_trichotomy a A with h3 | h3 | h3
    · nlinarith
    · exact h3
    · nlinarith
  refine ⟨hA, ?_⟩
  rw [hA] at he
  linarith

lemma profit_concave (hP : ConvexOn ℝ (Ioi 0) P) (a b : ℝ) : ConcaveOn ℝ (Ioi 0) (profit P a b) := by
  refine ⟨hP.1, fun x hx y hy s t hs ht hst => ?_⟩
  have := hP.2 hx hy hs ht hst
  simp only [smul_eq_mul, profit] at this ⊢
  have hb : b = s * b + t * b := by rw [← add_mul, hst, one_mul]
  nlinarith

/-- A concave function between two points is at least the smaller of the two values, weighted. -/
lemma concave_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hxz : x < z) : (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  have hzx : 0 < z - x := by linarith
  have := hf.2 (show x ∈ Ioi (0 : ℝ) from hx) (show z ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith)
    (show 0 ≤ (z - y) / (z - x) from div_nonneg (by linarith) hzx.le)
    (show 0 ≤ (y - x) / (z - x) from div_nonneg (by linarith) hzx.le)
    (by rw [← add_div]; rw [div_eq_one_iff_eq hzx.ne']; ring)
  simp only [smul_eq_mul] at this
  have hy : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by
    field_simp; ring
  rw [hy] at this
  have h2 := mul_le_mul_of_nonneg_left this hzx.le
  have e : (z - x) * ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) =
      (z - y) * f x + (y - x) * f z := by field_simp
  rwa [e] at h2

/-- **Convex payoff: the binomial portfolio makes no loss between the two binomial prices.** -/
theorem profit_nonneg (hP : ConvexOn ℝ (Ioi 0) P) (h0 : 0 < lo) (h : lo < hi) {x : ℝ}
    (hx : x ∈ Icc lo hi) : 0 ≤ profit P (hedgeA P lo hi) (hedgeB P lo hi) x := by
  have := concave_le (profit_concave hP (hedgeA P lo hi) (hedgeB P lo hi)) h0 hx.1 hx.2 h
  have e1 : profit P (hedgeA P lo hi) (hedgeB P lo hi) lo = 0 := by unfold profit; rw [hedge_lo]; ring
  have e2 : profit P (hedgeA P lo hi) (hedgeB P lo hi) hi = 0 := by unfold profit; rw [hedge_hi h]; ring
  rw [e1, e2, mul_zero, mul_zero, add_zero] at this
  exact nonneg_of_mul_nonneg_right this (by linarith)

/-- **... and no profit outside.** -/
theorem profit_nonpos (hP : ConvexOn ℝ (Ioi 0) P) (h0 : 0 < lo) (h : lo < hi) {x : ℝ} (hx0 : 0 < x)
    (hx : x ∉ Ioo lo hi) : profit P (hedgeA P lo hi) (hedgeB P lo hi) x ≤ 0 := by
  have hc := profit_concave hP (hedgeA P lo hi) (hedgeB P lo hi)
  have e1 : profit P (hedgeA P lo hi) (hedgeB P lo hi) lo = 0 := by unfold profit; rw [hedge_lo]; ring
  have e2 : profit P (hedgeA P lo hi) (hedgeB P lo hi) hi = 0 := by unfold profit; rw [hedge_hi h]; ring
  rcases le_or_gt x lo with hxl | hxl
  · rcases hxl.eq_or_lt with rfl | hxl
    · exact e1.le
    · have := concave_le hc hx0 hxl.le h.le (hxl.trans h)
      rw [e1, e2, mul_zero, mul_zero, add_zero] at this
      by_contra hcon
      push Not at hcon
      have := mul_pos (show 0 < hi - lo by linarith) hcon
      linarith
  · have hxh : hi ≤ x := by
      by_contra hcon
      exact hx ⟨hxl, not_le.1 hcon⟩
    rcases hxh.eq_or_lt with rfl | hxh
    · exact e2.le
    · have := concave_le hc h0 h.le hxh.le (h.trans hxh)
      rw [e1, e2, mul_zero, mul_zero, zero_add] at this
      by_contra hcon
      push Not at hcon
      have := mul_pos (show 0 < hi - lo by linarith) hcon
      linarith

/-- A concave function with a maximum at `κ` increases up to `κ` and decreases afterwards. -/
lemma unimodal_of_max {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) {κ : ℝ} (hκ : 0 < κ)
    (hmax : ∀ x, 0 < x → f x ≤ f κ) : MonotoneOn f (Ioc 0 κ) ∧ AntitoneOn f (Ici κ) := by
  constructor
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := concave_le hf hx.1 hxy hy.2 (hlt.trans_le hy.2)
      have h1 := hmax x hx.1
      have hxκ : 0 < κ - x := by linarith [hy.2]
      nlinarith [mul_nonneg (show 0 ≤ y - x by linarith) (show 0 ≤ f κ - f x by linarith)]
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hx' : κ ≤ x := hx
      have := concave_le hf hκ hx' hxy (hx'.trans_lt hlt)
      have h1 := hmax y (by linarith)
      have hxκ : 0 < y - κ := by linarith
      nlinarith [mul_nonneg (show 0 ≤ y - x by linarith) (show 0 ≤ f κ - f y by linarith)]

/-- **Every convex payoff on one asset: the cheapest replicating portfolio has the profit property**,
for all rates. This contains the call and the put (Theorem 1 of the paper), the straddle, the strangle
and every power option with exponent at least one. -/
theorem convex_profitProperty (hP : ConvexOn ℝ (Ioi 0) P) (h0 : 0 < lo) (h : lo < hi) :
    ProfitProperty (profit P (hedgeA P lo hi) (hedgeB P lo hi)) lo hi := by
  set f := profit P (hedgeA P lo hi) (hedgeB P lo hi) with hf
  have hc : ConcaveOn ℝ (Ioi 0) f := profit_concave hP _ _
  have hcont : ContinuousOn f (Icc lo hi) :=
    (hc.continuousOn isOpen_Ioi).mono fun x hx => lt_of_lt_of_le h0 hx.1
  obtain ⟨κ, hκ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h.le) hcont
  refine ⟨κ, hκ, unimodal_of_max hc (h0.trans_le hκ.1) fun x hx => ?_⟩
  by_cases hxb : x ∈ Ioo lo hi
  · exact hmax ⟨hxb.1.le, hxb.2.le⟩
  · exact (profit_nonpos hP h0 h hx hxb).trans (profit_nonneg hP h0 h hκ)

/-- **Probability of profit.** For a convex payoff that is not a straight line between the binomial
prices, the writer makes a profit exactly when the final price lies strictly between them. -/
theorem profit_pos_iff (hP : ConvexOn ℝ (Ioi 0) P) (h0 : 0 < lo) (h : lo < hi)
    (hne : ∃ z ∈ Ioo lo hi, P z ≠ hedgeA P lo hi * z + hedgeB P lo hi) {x : ℝ} (hx0 : 0 < x) :
    0 < profit P (hedgeA P lo hi) (hedgeB P lo hi) x ↔ x ∈ Ioo lo hi := by
  constructor
  · intro hp
    by_contra hx
    exact absurd (profit_nonpos hP h0 h hx0 hx) (not_le.2 hp)
  · intro hx
    obtain ⟨z, hz, hzne⟩ := hne
    set f := profit P (hedgeA P lo hi) (hedgeB P lo hi) with hf
    have hc : ConcaveOn ℝ (Ioi 0) f := profit_concave hP _ _
    have e1 : f lo = 0 := by simp only [hf, profit]; rw [hedge_lo]; ring
    have e2 : f hi = 0 := by simp only [hf, profit]; rw [hedge_hi h]; ring
    have hzp : 0 < f z := by
      refine lt_of_le_of_ne (profit_nonneg hP h0 h ⟨hz.1.le, hz.2.le⟩) fun h' => hzne ?_
      simp only [hf, profit] at h'
      linarith
    rcases le_or_gt x z with hxz | hxz
    · have := concave_le hc h0 hx.1.le hxz hz.1
      rw [e1, mul_zero, zero_add] at this
      have h2 : 0 < (z - lo) * f x := lt_of_lt_of_le (mul_pos (by linarith [hx.1]) hzp) this
      exact (mul_pos_iff_of_pos_left (by linarith [hz.1])).1 h2
    · have := concave_le hc (h0.trans hz.1) hxz.le hx.2.le hz.2
      rw [e2, mul_zero, add_zero] at this
      have h2 : 0 < (hi - z) * f x := lt_of_lt_of_le (mul_pos (by linarith [hx.2]) hzp) this
      exact (mul_pos_iff_of_pos_left (by linarith [hz.2])).1 h2

/-- Hence, under any law `μ` of the final price, the probability of profit is the probability of the
event `{d < S_T / S₀ < u}`, the number that the realistic binomial model fixes in advance. -/
theorem probability_of_profit (hP : ConvexOn ℝ (Ioi 0) P) (h0 : 0 < lo) (h : lo < hi)
    (hne : ∃ z ∈ Ioo lo hi, P z ≠ hedgeA P lo hi * z + hedgeB P lo hi)
    (μ : MeasureTheory.Measure ℝ) :
    μ {x | 0 < x ∧ 0 < profit P (hedgeA P lo hi) (hedgeB P lo hi) x} = μ (Ioo lo hi) := by
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact (profit_pos_iff hP h0 h hne hx).1 hp
  · intro hx
    have hx0 : 0 < x := h0.trans hx.1
    exact ⟨hx0, (profit_pos_iff hP h0 h hne hx0).2 hx⟩

/-- **The answer to the first question is no.** Payoff of a butterfly spread: long calls struck at
`K - w` and `K + w`, short two calls struck at `K`. -/
noncomputable def butterfly (K w x : ℝ) : ℝ := max (x - (K - w)) 0 - 2 * max (x - K) 0 + max (x - (K + w)) 0

/-- For a butterfly spread no portfolio at all has the profit property: not the cheapest replicating
portfolio, not a more expensive one, and not even a portfolio that does not replicate, whatever the
rates `0 < d < u` are. -/
theorem butterfly_no_portfolio {K w : ℝ} (hw : 0 < w) (hwK : w < K) (a b : ℝ) (h0 : 0 < lo) :
    ¬ ProfitProperty (profit (butterfly K w) a b) lo hi := by
  rintro ⟨κ, hκ, hm, ha⟩
  have hκ0 : 0 < κ := h0.trans_le hκ.1
  -- near zero and far away the payoff vanishes, so `a = 0`
  have hflat : ∀ x, x ≤ K - w → butterfly K w x = 0 := fun x hx => by
    unfold butterfly
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hflat' : ∀ x, K + w ≤ x → butterfly K w x = 0 := fun x hx => by
    unfold butterfly
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hpeak : butterfly K w K = w := by
    unfold butterfly
    rw [max_eq_left (by linarith), sub_self, max_self, max_eq_right (by linarith)]; ring
  have ha0 : 0 ≤ a := by
    set y := min κ (K - w) with hy
    have hy0 : 0 < y := lt_min hκ0 (by linarith)
    have h1 := hm (show y / 2 ∈ Ioc 0 κ from ⟨by linarith, by linarith [min_le_left κ (K - w)]⟩)
      (show y ∈ Ioc 0 κ from ⟨hy0, min_le_left _ _⟩) (by linarith)
    simp only [profit] at h1
    rw [hflat _ (by linarith [min_le_right κ (K - w)]), hflat _ (min_le_right _ _)] at h1
    nlinarith
  have ha1 : a ≤ 0 := by
    set y := max κ (K + w) with hy
    have hyκ : κ ≤ y := le_max_left κ (K + w)
    have h1 := ha (show y ∈ Ici κ from hyκ)
      (show y + 1 ∈ Ici κ from by simp only [mem_Ici]; linarith [le_max_left κ (K + w)]) (by linarith)
    simp only [profit] at h1
    rw [hflat' _ (le_max_right _ _), hflat' _ (by linarith [le_max_right κ (K + w)])] at h1
    linarith
  have haz : a = 0 := le_antisymm ha1 ha0
  subst haz
  rcases le_or_gt κ K with hk | hk
  · -- the profit rises again from `K` to `K + w`
    have h1 := ha (show K ∈ Ici κ from hk) (show K + w ∈ Ici κ from by simp only [mem_Ici]; linarith)
      (by linarith)
    simp only [profit] at h1
    rw [hpeak, hflat' _ le_rfl] at h1
    linarith
  · -- the profit falls from `K - w` to `K`
    have h1 := hm (show K - w ∈ Ioc 0 κ from ⟨by linarith, by linarith⟩)
      (show K ∈ Ioc 0 κ from ⟨by linarith, hk.le⟩) (by linarith)
    simp only [profit] at h1
    rw [hpeak, hflat _ le_rfl] at h1
    linarith

/-- Cash-or-nothing call. -/
noncomputable def digital (K x : ℝ) : ℝ := if K ≤ x then 1 else 0

/-- For the cash-or-nothing call the cheapest replicating portfolio loses money at the strike, inside
the interval on which the writer bets. -/
theorem digital_loss {K : ℝ} (h1 : lo < K) (h2 : K < hi) :
    profit (digital K) (hedgeA (digital K) lo hi) (hedgeB (digital K) lo hi) K < 0 := by
  have e1 : digital K lo = 0 := by unfold digital; rw [ite_eq_right (not_le.2 h1)]
  have e2 : digital K hi = 1 := by unfold digital; rw [ite_eq_left h2.le]
  have e3 : digital K K = 1 := by unfold digital; rw [ite_eq_left le_rfl]
  unfold profit hedgeB hedgeA
  rw [e1, e2, e3]
  have : (K - lo) / (hi - lo) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have e : (1 - 0) / (hi - lo) * K + (0 - (1 - 0) / (hi - lo) * lo) - 1 = (K - lo) / (hi - lo) - 1 := by
    ring
  rw [e]; linarith

/-- **Characterization, one asset.** The cheapest replicating portfolio never loses between the two
binomial prices, for all rates, if and only if the payoff is convex. -/
theorem safe_iff_convex :
    (∀ lo hi, 0 < lo → lo < hi → ∀ x ∈ Icc lo hi, 0 ≤ profit P (hedgeA P lo hi) (hedgeB P lo hi) x) ↔
      ConvexOn ℝ (Ioi 0) P := by
  constructor
  · intro H
    refine convexOn_of_slope_mono_adjacent (convex_Ioi 0) ?_
    intro x y z hx hz hxy hyz
    have h := H x z hx (hxy.trans hyz) y ⟨hxy.le, hyz.le⟩
    unfold profit hedgeB hedgeA at h
    have hzx : 0 < z - x := by linarith
    have h2 : 0 ≤ (P z - P x) * (y - x) - (P y - P x) * (z - x) := by
      have := mul_nonneg hzx.le h
      have e : (z - x) * ((P z - P x) / (z - x) * y + (P x - (P z - P x) / (z - x) * x) - P y) =
          (P z - P x) * (y - x) - (P y - P x) * (z - x) := by
        field_simp; ring
      rwa [e] at this
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro hP lo hi h0 h x hx
    exact profit_nonneg hP h0 h hx

end OneAsset

/-! ## Several assets (Definition 3) -/

section ManyAssets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Value at the prices `x` of `a i` shares of asset `i` and cash `b`. -/
def value (a : ι → ℝ) (b : ℝ) (x : ι → ℝ) : ℝ := ∑ i, a i * x i + b

/-- Definition 3: the portfolio covers the payoff at the `2^d` binomial price vectors. Here
`lo i = d i S i 0` and `hi i = u i S i 0`. -/
def IsReplicating (P : (ι → ℝ) → ℝ) (lo hi a : ι → ℝ) (b : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, x i = lo i ∨ x i = hi i) → P x ≤ value a b x

/-- Convex in each price separately, at positive prices. -/
def SeparatelyConvex (P : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 < x i) → ∀ i, ConvexOn ℝ (Ioi 0) fun t => P (Function.update x i t)

lemma value_update (a : ι → ℝ) (b : ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    value a b (Function.update x i t) = a i * t + (∑ j ∈ Finset.univ.erase i, a j * x j + b) := by
  unfold value
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Every replicating portfolio of a separately convex payoff makes no loss on the whole box**
`d i ≤ S i T / S i 0 ≤ u i`, and in particular the cheapest one does not. Under any law of the final prices the
probability of no loss is therefore at least the probability of that event. -/
theorem no_loss_on_box {P : (ι → ℝ) → ℝ} (hP : SeparatelyConvex P) {lo hi a : ι → ℝ} {b : ℝ}
    (h0 : ∀ i, 0 < lo i) (hlt : ∀ i, lo i < hi i) (hr : IsReplicating P lo hi a b) :
    ∀ x : ι → ℝ, (∀ i, x i ∈ Icc (lo i) (hi i)) → P x ≤ value a b x := by
  have key : ∀ (s : Finset ι) (x : ι → ℝ), (∀ i, x i ∈ Icc (lo i) (hi i)) →
      (∀ i, i ∉ s → x i = lo i ∨ x i = hi i) → P x ≤ value a b x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ h => hr x fun i => h i (Finset.notMem_empty i)
    | insert i s _ ih =>
        intro x hx hs
        have hpos : ∀ j, 0 < x j := fun j => (h0 j).trans_le (hx j).1
        have hstep : ∀ t, t = lo i ∨ t = hi i → P (Function.update x i t) ≤
            value a b (Function.update x i t) := by
          intro t ht
          apply ih
          · intro j
            by_cases hj : j = i
            · subst hj
              rw [Function.update_self]
              rcases ht with rfl | rfl
              exacts [⟨le_rfl, (hlt j).le⟩, ⟨(hlt j).le, le_rfl⟩]
            · rw [Function.update_of_ne hj]; exact hx j
          · intro j hj
            by_cases hji : j = i
            · subst hji; rw [Function.update_self]; exact ht
            · rw [Function.update_of_ne hji]
              exact hs j fun hmem => (Finset.mem_insert.1 hmem).elim hji hj
        have h1 := hstep (lo i) (Or.inl rfl)
        have h2 := hstep (hi i) (Or.inr rfl)
        rw [value_update] at h1 h2
        set B := ∑ j ∈ Finset.univ.erase i, a j * x j + b with hB
        have hconc := profit_concave (hP x hpos i) (a i) B
        have h3 := concave_le hconc (h0 i) (hx i).1 (hx i).2 (hlt i)
        have hl : 0 ≤ profit (fun t => P (Function.update x i t)) (a i) B (lo i) := by
          unfold profit; linarith
        have hh : 0 ≤ profit (fun t => P (Function.update x i t)) (a i) B (hi i) := by
          unfold profit; linarith
        have h4 : 0 ≤ (hi i - lo i) * profit (fun t => P (Function.update x i t)) (a i) B (x i) :=
          le_trans (add_nonneg (mul_nonneg (by linarith [(hx i).2]) hl)
            (mul_nonneg (by linarith [(hx i).1]) hh)) h3
        have h5 := nonneg_of_mul_nonneg_right h4 (by linarith [hlt i])
        unfold profit at h5
        have h6 := value_update a b x i (x i)
        simp only [Function.update_eq_self] at h6 h5
        rw [h6]; linarith
  intro x hx
  exact key Finset.univ x hx fun i hi => absurd (Finset.mem_univ i) hi

/-- **Characterization, several assets.** All replicating portfolios (for all rates) are free of losses
on the box on which the writer bets if and only if the payoff is convex in each price separately. -/
theorem safe_iff_separatelyConvex (P : (ι → ℝ) → ℝ) :
    (∀ (lo hi a : ι → ℝ) (b : ℝ), (∀ i, 0 < lo i) → (∀ i, lo i < hi i) → IsReplicating P lo hi a b →
      ∀ x : ι → ℝ, (∀ i, x i ∈ Icc (lo i) (hi i)) → P x ≤ value a b x) ↔ SeparatelyConvex P := by
  constructor
  · intro H w hw i
    refine convexOn_of_slope_mono_adjacent (convex_Ioi 0) ?_
    intro p y q hp hq hpy hyq
    have hpq : p < q := hpy.trans hyq
    set f : ℝ → ℝ := fun t => P (Function.update w i t) with hf
    -- the box `[p, q]` in direction `i` and `[w j, w j + 1]` in the other directions
    set lo : ι → ℝ := Function.update w i p with hlo
    set hi : ι → ℝ := Function.update (fun j => w j + 1) i q with hhi
    -- a portfolio that interpolates `f` on the edge through `w` and is large at the other corners
    let V : Finset (ι → ℝ) := Fintype.piFinset fun j => ({lo j, hi j} : Finset ℝ)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ V, P x - (hedgeA f p q * x i + hedgeB f p q) ≤ M := by
      obtain ⟨M, hM⟩ := (V.image fun x => P x - (hedgeA f p q * x i + hedgeB f p q)).exists_le
      exact ⟨M, fun x hx => hM _ (Finset.mem_image_of_mem _ hx)⟩
    set N := max M 0 with hN
    set a : ι → ℝ := fun j => if j = i then hedgeA f p q else N with ha
    set b : ℝ := hedgeB f p q - ∑ j ∈ Finset.univ.erase i, N * w j with hb
    have hval : ∀ x : ι → ℝ, value a b x =
        hedgeA f p q * x i + hedgeB f p q + ∑ j ∈ Finset.univ.erase i, N * (x j - w j) := by
      intro x
      unfold value
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : ∑ j ∈ Finset.univ.erase i, a j * x j = ∑ j ∈ Finset.univ.erase i, N * x j :=
        Finset.sum_congr rfl fun j hj => by
          simp only [ha, ite_eq_right (Finset.ne_of_mem_erase hj)]
      have h2 : ∑ j ∈ Finset.univ.erase i, N * (x j - w j) =
          ∑ j ∈ Finset.univ.erase i, N * x j - ∑ j ∈ Finset.univ.erase i, N * w j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, hb]
      simp only [ha, ite_true]
      ring
    have hloi : lo i = p := by rw [hlo, Function.update_self]
    have hhii : hi i = q := by rw [hhi, Function.update_self]
    have hloj : ∀ j, j ≠ i → lo j = w j := fun j hj => by rw [hlo, Function.update_of_ne hj]
    have hhij : ∀ j, j ≠ i → hi j = w j + 1 := fun j hj => by rw [hhi, Function.update_of_ne hj]
    have hr : IsReplicating P lo hi a b := by
      intro x hx
      rw [hval]
      have hterm : ∀ j ∈ Finset.univ.erase i, 0 ≤ N * (x j - w j) := by
        intro j hj
        have hji := Finset.ne_of_mem_erase hj
        refine mul_nonneg (le_max_right _ _) ?_
        rcases hx j with h | h
        · rw [h, hloj j hji]; linarith
        · rw [h, hhij j hji]; linarith
      by_cases hex : ∃ j, j ≠ i ∧ x j = hi j
      · obtain ⟨j, hji, hj⟩ := hex
        have h1 : N ≤ ∑ k ∈ Finset.univ.erase i, N * (x k - w k) := by
          refine le_trans ?_ (Finset.single_le_sum hterm (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩))
          rw [hj, hhij j hji]; linarith
        have h2 : x ∈ V := by
          rw [Fintype.mem_piFinset]
          intro k
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact hx k
        have h3 := hM x h2
        have h4 : M ≤ N := le_max_left _ _
        linarith
      · push Not at hex
        have hxw : x = Function.update w i (x i) := by
          ext j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]
          · rw [Function.update_of_ne hj, ← hloj j hj]
            exact (hx j).resolve_right (hex j hj)
        have hsum := Finset.sum_nonneg hterm
        have hPx : P x = f (x i) := by rw [hf]; exact congrArg P hxw
        rw [hPx]
        rcases hx i with h | h
        · rw [h, hloi]
          have := hedge_lo (P := f) (lo := p) (hi := q)
          linarith
        · rw [h, hhii]
          have := hedge_hi (P := f) hpq
          linarith
    have hfin := H lo hi a b (fun j => by
        by_cases hj : j = i
        · subst hj; rw [hloi]; exact hp
        · rw [hloj j hj]; exact hw j)
      (fun j => by
        by_cases hj : j = i
        · subst hj; rw [hloi, hhii]; exact hpq
        · rw [hloj j hj, hhij j hj]; linarith) hr (Function.update w i y) (fun j => by
        by_cases hj : j = i
        · subst hj; rw [hloi, hhii, Function.update_self]; exact ⟨hpy.le, hyq.le⟩
        · rw [hloj j hj, hhij j hj, Function.update_of_ne hj]; exact ⟨le_rfl, by linarith⟩)
    rw [hval, Function.update_self] at hfin
    have hz : ∑ j ∈ Finset.univ.erase i, N * (Function.update w i y j - w j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; ring
    rw [hz, add_zero] at hfin
    have hfy : f y ≤ hedgeA f p q * y + hedgeB f p q := hfin
    unfold hedgeB hedgeA at hfy
    have hzx : 0 < q - p := by linarith
    have h2 : 0 ≤ (f q - f p) * (y - p) - (f y - f p) * (q - p) := by
      have := mul_nonneg hzx.le (sub_nonneg.2 hfy)
      have e : (q - p) * ((f q - f p) / (q - p) * y + (f p - (f q - f p) / (q - p) * p) - f y) =
          (f q - f p) * (y - p) - (f y - f p) * (q - p) := by
        field_simp; ring
      rwa [e] at this
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro hP lo hi a b h0 hlt hr x hx
    exact no_loss_on_box hP h0 hlt hr x hx

/-- A jointly convex payoff is separately convex: the calls on the maximum, the spread and basket options. -/
theorem SeparatelyConvex.of_convexOn {P : (ι → ℝ) → ℝ} (hP : ConvexOn ℝ univ P) : SeparatelyConvex P := by
  intro x _ i
  refine ⟨convex_Ioi 0, fun s _ t _ p q hp hq hpq => ?_⟩
  have := hP.2 (mem_univ (Function.update x i s)) (mem_univ (Function.update x i t)) hp hq hpq
  have e : p • Function.update x i s + q • Function.update x i t =
      Function.update x i (p • s + q • t) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hj, smul_eq_mul]
      rw [← add_mul, hpq, one_mul]
  rw [e] at this
  exact this

/-- The payoff `max {S₁, S₂, K}` of Section 4.2. -/
theorem max_option (K : ℝ) : SeparatelyConvex fun x : Fin 2 → ℝ => max (max (x 0) (x 1)) K := by
  apply SeparatelyConvex.of_convexOn
  refine ConvexOn.sup (ConvexOn.sup ?_ ?_) (convexOn_const K convex_univ)
  · exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).convexOn convex_univ
  · exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).convexOn convex_univ

/-- The spread option `max {S₁ - S₂, 0}` of Section 4.3. -/
theorem spread_option : SeparatelyConvex fun x : Fin 2 → ℝ => max (x 0 - x 1) 0 := by
  apply SeparatelyConvex.of_convexOn
  refine ConvexOn.sup ?_ (convexOn_const 0 convex_univ)
  exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).convexOn convex_univ

/-- The product `S₁ S₂` is separately convex although it is not convex. -/
theorem product_option : SeparatelyConvex fun x : Fin 2 → ℝ => x 0 * x 1 := by
  intro x _ i
  refine ⟨convex_Ioi 0, fun s _ t _ p q _ _ hpq => le_of_eq ?_⟩
  fin_cases i <;> simp <;> ring

end ManyAssets

end BinomialHedge
