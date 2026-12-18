import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sakai's problem: shadowing and Lipschitz shadowing for an equivalent metric

K. Sakai, *Shadowing properties of hyperbolic homeomorphisms*, RIMS Kokyuroku 1107 (1999),
p. 18, asks: if a homeomorphism `f` of a compact metric space `(X, d)` has the shadowing
property, is there an equivalent metric `D` for which `f` has the Lipschitz shadowing property?

The answer is yes (`sakai_problem`), with every Lipschitz constant `L > 1`, and with `f` and
`f⁻¹` both `L`-Lipschitz (`strong_answer`).
-/

namespace SakaiShadowing

variable {X : Type*}

/-! ## The definitions of the paper, p. 16 -/

/-- `{x i}` is a `δ`-pseudo-orbit of `f` with respect to the distance function `d`. -/
def IsPseudoOrbit (d : X → X → ℝ) (f : Equiv.Perm X) (δ : ℝ) (x : ℤ → X) : Prop :=
  ∀ i : ℤ, d (f (x i)) (x (i + 1)) < δ

/-- The orbit of `y` stays `ε`-close to `{x i}`. -/
def IsTracedBy (d : X → X → ℝ) (f : Equiv.Perm X) (ε : ℝ) (x : ℤ → X) (y : X) : Prop :=
  ∀ i : ℤ, d ((f ^ i) y) (x i) < ε

/-- The shadowing property. -/
def HasShadowing (d : X → X → ℝ) (f : Equiv.Perm X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → X, IsPseudoOrbit d f δ x → ∃ y, IsTracedBy d f ε x y

/-- The Lipschitz shadowing property with a given constant `L`. -/
def HasLipschitzShadowingWith (d : X → X → ℝ) (f : Equiv.Perm X) (L : ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x : ℤ → X, IsPseudoOrbit d f ε x →
    ∃ y, IsTracedBy d f (L * ε) x y

/-- The Lipschitz shadowing property. -/
def HasLipschitzShadowing (d : X → X → ℝ) (f : Equiv.Perm X) : Prop :=
  ∃ L > 0, HasLipschitzShadowingWith d f L

/-- The function `D` is a metric on `X` which induces the given topology of `X`. When the
topology comes from a metric `d`, this says that `D` is a metric equivalent to `d`. -/
def IsCompatibleMetric [t : TopologicalSpace X] (D : X → X → ℝ) : Prop :=
  ∃ M : MetricSpace X, M.dist = D ∧ M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t

/-! ## The gauge `φ t = sup_n q ^ n * min 1 (t / r n)` -/

/-- The gauge function attached to a ratio `q` and radii `r n`. -/
noncomputable def gauge (q : ℝ) (r : ℕ → ℝ) (t : ℝ) : ℝ :=
  ⨆ n : ℕ, q ^ n * min 1 (t / r n)

section gauge

variable {q : ℝ} {r : ℕ → ℝ}

theorem gauge_bdd (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    BddAbove (Set.range fun n : ℕ => q ^ n * min 1 (t / r n)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have h2 : (0 : ℝ) < q ^ n := pow_pos hq0 n
  calc q ^ n * min 1 (t / r n) ≤ q ^ n * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) h2.le
    _ ≤ 1 := by linarith

theorem le_gauge (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) (n : ℕ) :
    q ^ n * min 1 (t / r n) ≤ gauge q r t :=
  le_ciSup (f := fun n : ℕ => q ^ n * min 1 (t / r n)) (gauge_bdd hq0 hq1 t) n

theorem gauge_le_one (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) : gauge q r t ≤ 1 := by
  refine ciSup_le fun n => ?_
  have h1 : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have h2 : (0 : ℝ) < q ^ n := pow_pos hq0 n
  calc q ^ n * min 1 (t / r n) ≤ q ^ n * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) h2.le
    _ ≤ 1 := by linarith

theorem gauge_zero : gauge q r 0 = 0 := by
  simp [gauge]

theorem gauge_pos (hq0 : 0 < q) (hq1 : q < 1) (hr : ∀ n, 0 < r n) {t : ℝ} (ht : 0 < t) :
    0 < gauge q r t := by
  have h := le_gauge (r := r) hq0 hq1 t 0
  have h2 : 0 < min 1 (t / r 0) := lt_min one_pos (div_pos ht (hr 0))
  simp only [pow_zero, one_mul] at h
  linarith

theorem gauge_mono (hq0 : 0 < q) (hq1 : q < 1) (hr : ∀ n, 0 < r n) {s t : ℝ} (hst : s ≤ t) :
    gauge q r s ≤ gauge q r t := by
  refine ciSup_le fun n => le_trans ?_ (le_gauge hq0 hq1 t n)
  exact mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (div_le_div_of_nonneg_right hst (hr n).le)) (pow_pos hq0 n).le

theorem gauge_add (hq0 : 0 < q) (hq1 : q < 1) (hr : ∀ n, 0 < r n) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : gauge q r (s + t) ≤ gauge q r s + gauge q r t := by
  refine ciSup_le fun n => ?_
  have h1 := le_gauge (r := r) hq0 hq1 s n
  have h2 := le_gauge (r := r) hq0 hq1 t n
  have h3 : 0 ≤ s / r n := div_nonneg hs (hr n).le
  have h4 : 0 ≤ t / r n := div_nonneg ht (hr n).le
  have h5 : min 1 ((s + t) / r n) ≤ min 1 (s / r n) + min 1 (t / r n) := by
    rw [add_div]
    rcases le_total 1 (s / r n) with ha | ha
    · rw [min_eq_left ha]
      exact (min_le_left _ _).trans (by have := le_min zero_le_one h4; linarith)
    · rcases le_total 1 (t / r n) with hb | hb
      · rw [min_eq_left hb]
        exact (min_le_left _ _).trans (by have := le_min zero_le_one h3; linarith)
      · rw [min_eq_right ha, min_eq_right hb]
        exact min_le_right _ _
  have h6 := mul_le_mul_of_nonneg_left h5 (pow_pos hq0 n).le
  rw [mul_add] at h6
  linarith

/-- If `gauge t < q ^ n`, then `t < r n`. -/
theorem lt_of_gauge_lt (hq0 : 0 < q) (hq1 : q < 1) (hr : ∀ n, 0 < r n) {t : ℝ} {n : ℕ}
    (h : gauge q r t < q ^ n) : t < r n := by
  by_contra hcon
  have h1 := le_gauge (r := r) hq0 hq1 t n
  rw [min_eq_left ((one_le_div (hr n)).2 (not_lt.1 hcon)), mul_one] at h1
  linarith

theorem radii_le (hq0 : 0 < q) (hstep : ∀ n, r (n + 1) ≤ q * r n) (k j : ℕ) :
    r (k + j) ≤ q ^ j * r k := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc r (k + (j + 1)) ≤ q * r (k + j) := hstep (k + j)
      _ ≤ q * (q ^ j * r k) := mul_le_mul_of_nonneg_left ih hq0.le
      _ = q ^ (j + 1) * r k := by ring

/-- If `0 ≤ t ≤ r n`, then `gauge t ≤ q ^ n`. -/
theorem gauge_le_pow (hq0 : 0 < q) (hq1 : q < 1) (hr : ∀ n, 0 < r n)
    (hstep : ∀ n, r (n + 1) ≤ q * r n) {t : ℝ} {n : ℕ} (h : t ≤ r n) :
    gauge q r t ≤ q ^ n := by
  refine ciSup_le fun k => ?_
  have hk : (0 : ℝ) < q ^ k := pow_pos hq0 k
  rcases le_total n k with hnk | hkn
  · calc q ^ k * min 1 (t / r k) ≤ q ^ k * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hk.le
      _ = q ^ k := mul_one _
      _ ≤ q ^ n := pow_le_pow_of_le_one hq0.le hq1.le hnk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 : t / r k ≤ q ^ j := by
      rw [div_le_iff₀ (hr k)]
      exact h.trans (radii_le hq0 hstep k j)
    calc q ^ k * min 1 (t / r k) ≤ q ^ k * q ^ j :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h1) hk.le
      _ = q ^ (k + j) := (pow_add q k j).symm

/-- Every `s ∈ (0, 1)`-scale: `q ^ (n + 1) ≤ s`, and `s < q ^ n` unless `n = 0`. -/
theorem exists_scale (hq0 : 0 < q) (hq1 : q < 1) {s : ℝ} (hs : 0 < s) :
    ∃ n : ℕ, q ^ (n + 1) ≤ s ∧ (n = 0 ∨ s < q ^ n) := by
  classical
  have hex : ∃ n : ℕ, q ^ (n + 1) ≤ s := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs hq1
    exact ⟨n, (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ n)).trans hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · exact Or.inl h0
  · right
    have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex from hpos)] at h
    exact not_le.1 h

/-- The metric `gauge (d x y)`. It has the same uniformity, hence the same topology, as `d`. -/
noncomputable abbrev gaugeMetric (m : MetricSpace X) (hq0 : 0 < q) (hq1 : q < 1)
    (hr : ∀ n, 0 < r n) (hstep : ∀ n, r (n + 1) ≤ q * r n) : MetricSpace X where
  dist x y := gauge q r (m.dist x y)
  dist_self x := by
    show gauge q r (dist x x) = 0
    rw [dist_self, gauge_zero]
  dist_comm x y := by
    show gauge q r (dist x y) = gauge q r (dist y x)
    rw [dist_comm]
  dist_triangle x y z := by
    show gauge q r (dist x z) ≤ gauge q r (dist x y) + gauge q r (dist y z)
    exact (gauge_mono hq0 hq1 hr (dist_triangle x y z)).trans
      (gauge_add hq0 hq1 hr dist_nonneg dist_nonneg)
  toUniformSpace := m.toPseudoMetricSpace.toUniformSpace
  uniformity_dist := by
    show uniformity X = ⨅ ε > 0, Filter.principal {p : X × X | gauge q r (dist p.1 p.2) < ε}
    apply le_antisymm
    · refine le_iInf₂ fun ε hε => Filter.le_principal_iff.2 ?_
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hq1
      refine Filter.mem_of_superset (Metric.dist_mem_uniformity (hr n)) ?_
      intro p hp
      exact (gauge_le_pow hq0 hq1 hr hstep (le_of_lt hp)).trans_lt hn
    · rw [Metric.uniformity_basis_dist.ge_iff]
      intro ε hε
      have hr0 : 0 < ε / r 0 := div_pos hε (hr 0)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0 hq1
      have hrn : r n < ε := by
        have h := radii_le hq0 hstep 0 n
        rw [zero_add] at h
        rw [lt_div_iff₀ (hr 0)] at hn
        linarith
      refine Filter.mem_iInf_of_mem (q ^ n) (Filter.mem_iInf_of_mem (pow_pos hq0 n) ?_)
      rw [Filter.mem_principal]
      intro p hp
      exact (lt_of_gauge_lt hq0 hq1 hr hp).trans hrn
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    exact absurd h (gauge_pos hq0 hq1 hr (dist_pos.2 hne)).ne'

end gauge

/-! ## Choice of the radii -/

/-- The moduli of shadowing and of uniform continuity give a fast sequence of radii. -/
theorem exists_radii [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X)
    (hf : HasShadowing (dist : X → X → ℝ) f.toEquiv) {q : ℝ} (hq0 : 0 < q) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ (∀ n, r (n + 1) ≤ q * r n) ∧
      (∀ n x, IsPseudoOrbit dist f.toEquiv (r (n + 1)) x → ∃ y, IsTracedBy dist f.toEquiv (r n) x y) ∧
      (∀ n a b, dist a b < r (n + 1) → dist (f a) (f b) < r n) ∧
      (∀ n a b, dist a b < r (n + 1) → dist (f.symm a) (f.symm b) < r n) := by
  have hu1 := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hu2 := CompactSpace.uniformContinuous_of_continuous f.symm.continuous
  have step : ∀ t : {t : ℝ // 0 < t}, ∃ s : {t : ℝ // 0 < t}, s.1 ≤ q * t.1 ∧
      (∀ x, IsPseudoOrbit dist f.toEquiv s.1 x → ∃ y, IsTracedBy dist f.toEquiv t.1 x y) ∧
      (∀ a b, dist a b < s.1 → dist (f a) (f b) < t.1) ∧
      (∀ a b, dist a b < s.1 → dist (f.symm a) (f.symm b) < t.1) := by
    rintro ⟨t, ht⟩
    obtain ⟨δ, hδ, h1⟩ := hf t ht
    obtain ⟨η, hη, h2⟩ := Metric.uniformContinuous_iff.1 hu1 t ht
    obtain ⟨θ, hθ, h3⟩ := Metric.uniformContinuous_iff.1 hu2 t ht
    refine ⟨⟨min (q * t) (min δ (min η θ)),
      lt_min (mul_pos hq0 ht) (lt_min hδ (lt_min hη hθ))⟩, min_le_left _ _, ?_, ?_, ?_⟩
    · intro x hx
      exact h1 x fun i => (hx i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · intro a b hab
      exact h2 (hab.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · intro a b hab
      exact h3 (hab.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  choose g hg using step
  let r : ℕ → {t : ℝ // 0 < t} := fun n => Nat.rec ⟨1, one_pos⟩ (fun _ t => g t) n
  exact ⟨fun n => (r n).1, fun n => (r n).2, fun n => (hg (r n)).1, fun n => (hg (r n)).2.1,
    fun n => (hg (r n)).2.2.1, fun n => (hg (r n)).2.2.2⟩

/-! ## The answer -/

/-- **Strong form.** Let `f` be a homeomorphism of a compact metric space with the shadowing
property. For every `L > 1` there is an equivalent metric `D`, a nondecreasing subadditive
function of the given metric, for which `f` has the Lipschitz shadowing property with constant
`L` and for which `f` and `f⁻¹` are `L`-Lipschitz. -/
theorem strong_answer [m : MetricSpace X] [CompactSpace X] (f : X ≃ₜ X)
    (hf : HasShadowing (dist : X → X → ℝ) f.toEquiv) {L : ℝ} (hL : 1 < L) :
    ∃ D : X → X → ℝ, IsCompatibleMetric D ∧
      HasLipschitzShadowingWith D f.toEquiv L ∧
      (∀ x y, D (f x) (f y) ≤ L * D x y) ∧
      (∀ x y, D (f.symm x) (f.symm y) ≤ L * D x y) ∧
      ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ s t, 0 ≤ s → 0 ≤ t → φ (s + t) ≤ φ s + φ t) ∧
        ∀ x y, D x y = φ (dist x y) := by
  -- the ratio `q = 1 / √L`
  have hL0 : 0 < L := one_pos.trans hL
  have hsq : 1 < √L := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  set q : ℝ := (√L)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 (one_pos.trans hsq)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hsq
  have hLq : ∀ n : ℕ, L * q ^ (n + 2) = q ^ n := by
    intro n
    have h1 : L * q ^ 2 = 1 := by
      rw [hq, inv_pow, Real.sq_sqrt hL0.le, mul_inv_cancel₀ hL0.ne']
    calc L * q ^ (n + 2) = q ^ n * (L * q ^ 2) := by ring
      _ = q ^ n := by rw [h1, mul_one]
  obtain ⟨r, hr, hstep, hsh, hf1, hf2⟩ := exists_radii f hf hq0
  -- a map which sends `r (n + 1)`-close pairs to `r n`-close pairs is `L`-Lipschitz
  have hlip : ∀ h : X → X, (∀ n a b, dist a b < r (n + 1) → dist (h a) (h b) < r n) →
      ∀ x y, gauge q r (dist (h x) (h y)) ≤ L * gauge q r (dist x y) := by
    intro h hh x y
    rcases eq_or_ne x y with rfl | hne
    · simp [gauge_zero]
    · obtain ⟨n, hn1, hn2⟩ := exists_scale hq0 hq1 (gauge_pos hq0 hq1 hr (dist_pos.2 hne))
      rcases n with _ | n
      · have h1 := gauge_le_one (r := r) hq0 hq1 (dist (h x) (h y))
        have h2 : L * q ^ 2 = 1 := by simpa using hLq 0
        have h3 : q ^ 2 ≤ q ^ (0 + 1) := pow_le_pow_of_le_one hq0.le hq1.le (by norm_num)
        have h4 := mul_le_mul_of_nonneg_left (h3.trans hn1) hL0.le
        linarith
      · rcases hn2 with h0 | hn2
        · exact absurd h0 (Nat.succ_ne_zero n)
        · have h1 := hh n x y (lt_of_gauge_lt hq0 hq1 hr hn2)
          have h2 := gauge_le_pow hq0 hq1 hr hstep h1.le
          have h3 := mul_le_mul_of_nonneg_left hn1 hL0.le
          have h4 := hLq n
          linarith
  refine ⟨fun x y => gauge q r (dist x y), ⟨gaugeMetric m hq0 hq1 hr hstep, rfl, rfl⟩, ?_, hlip f hf1, hlip f.symm hf2,
    gauge q r, fun s t hst => gauge_mono hq0 hq1 hr hst,
    fun s t hs ht => gauge_add hq0 hq1 hr hs ht, fun _ _ => rfl⟩
  -- Lipschitz shadowing
  refine ⟨q, hq0, fun ε hε hεq x hx => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hε (hεq.trans hq1.le) hq0 hq1
  rcases n with _ | n
  · rw [zero_add, pow_one] at hn1
    exact absurd hεq (not_le.2 hn1)
  · obtain ⟨y, hy⟩ := hsh n x fun i => lt_of_gauge_lt hq0 hq1 hr ((hx i).trans_le hn2)
    refine ⟨y, fun i => ?_⟩
    have h1 : gauge q r (dist ((f.toEquiv ^ i) y) (x i)) ≤ q ^ n :=
      gauge_le_pow hq0 hq1 hr hstep (hy i).le
    have h2 := mul_lt_mul_of_pos_left hn1 hL0
    have h3 : L * q ^ (n + 1 + 1) = q ^ n := hLq n
    exact h1.trans_lt (h3 ▸ h2)

/-- **Sakai's problem (RIMS Kokyuroku 1107 (1999), p. 18): the answer is yes.** If a
homeomorphism of a compact metric space has the shadowing property, then it has the Lipschitz
shadowing property for some equivalent metric. -/
theorem sakai_problem [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X)
    (hf : HasShadowing (dist : X → X → ℝ) f.toEquiv) :
    ∃ D : X → X → ℝ, IsCompatibleMetric D ∧ HasLipschitzShadowing D f.toEquiv := by
  obtain ⟨D, hD, hL, -⟩ := strong_answer f hf one_lt_two
  exact ⟨D, hD, 2, two_pos, hL⟩

/-! ## The converse, and the characterization -/

/-- On a compact space, equivalent metrics are uniformly equivalent. -/
theorem uniform_of_compatible [m : MetricSpace X] [c : CompactSpace X] {D : X → X → ℝ}
    (h : IsCompatibleMetric D) {ε : ℝ} (hε : 0 < ε) :
    (∃ δ > 0, ∀ x y, dist x y < δ → D x y < ε) ∧
      ∃ δ > 0, ∀ x y, D x y < δ → dist x y < ε := by
  obtain ⟨M, rfl, hM⟩ := h
  have hu : M.toPseudoMetricSpace.toUniformSpace = m.toPseudoMetricSpace.toUniformSpace :=
    @unique_uniformity_of_compact X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace c
      _ _ hM rfl
  constructor
  · have hmem : {p : X × X | M.dist p.1 p.2 < ε} ∈
        @uniformity X m.toPseudoMetricSpace.toUniformSpace := by
      rw [← hu]
      exact @Metric.dist_mem_uniformity X M.toPseudoMetricSpace ε hε
    obtain ⟨δ, hδ, hsub⟩ := (@Metric.mem_uniformity_dist X m.toPseudoMetricSpace _).1 hmem
    exact ⟨δ, hδ, fun x y hxy => hsub hxy⟩
  · have hmem : {p : X × X | m.dist p.1 p.2 < ε} ∈
        @uniformity X M.toPseudoMetricSpace.toUniformSpace := by
      rw [hu]
      exact @Metric.dist_mem_uniformity X m.toPseudoMetricSpace ε hε
    obtain ⟨δ, hδ, hsub⟩ := (@Metric.mem_uniformity_dist X M.toPseudoMetricSpace _).1 hmem
    exact ⟨δ, hδ, fun x y hxy => hsub hxy⟩

/-- **Characterization**: Sakai's theorem, p. 16, without the assumption that `f` is expansive. -/
theorem hasShadowing_iff [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) :
    HasShadowing (dist : X → X → ℝ) f.toEquiv ↔
      ∃ D : X → X → ℝ, IsCompatibleMetric D ∧ HasLipschitzShadowing D f.toEquiv := by
  refine ⟨sakai_problem f, ?_⟩
  rintro ⟨D, hD, L, hL, ε₀, hε₀, hsh⟩ ε hε
  obtain ⟨-, η, hη, h1⟩ := uniform_of_compatible hD hε
  have hpos : 0 < min ε₀ (η / L) := lt_min hε₀ (div_pos hη hL)
  obtain ⟨⟨δ, hδ, h2⟩, -⟩ := uniform_of_compatible hD hpos
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hsh _ hpos (min_le_left _ _) x fun i => h2 _ _ (hx i)
  refine ⟨y, fun i => h1 _ _ ((hy i).trans_le ?_)⟩
  calc L * min ε₀ (η / L) ≤ L * (η / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
    _ = η := mul_div_cancel₀ η hL.ne'

/-! ## The hypothesis is satisfiable without expansiveness -/

/-- An isometry of an ultrametric space has the shadowing property. Such a map is far from
expansive when the space is infinite, so this case is not covered by Sakai's theorem. -/
theorem hasShadowing_of_isometry [MetricSpace X] [IsUltrametricDist X] (f : Equiv.Perm X)
    (hf : ∀ a b, dist (f a) (f b) = dist a b) : HasShadowing (dist : X → X → ℝ) f := by
  intro ε hε
  refine ⟨ε, hε, fun x hx => ⟨x 0, fun i => ?_⟩⟩
  have hstep : ∀ i : ℤ, dist ((f ^ (i + 1)) (x 0)) (f (x i)) = dist ((f ^ i) (x 0)) (x i) := by
    intro i
    rw [add_comm, zpow_add, zpow_one]
    exact hf _ _
  induction i using Int.induction_on with
  | zero => simpa using hε
  | succ i ih =>
    refine (dist_triangle_max _ (f (x i)) _).trans_lt (max_lt ?_ (hx i))
    rw [hstep]; exact ih
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [← h]
    have h2 := hx (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h2 ⊢
    refine (dist_triangle_max _ (x (-(i : ℤ))) _).trans_lt (max_lt ih ?_)
    rwa [dist_comm]

/-- Expansive, p. 16. -/
def IsExpansive (d : X → X → ℝ) (f : Equiv.Perm X) : Prop :=
  ∃ e > 0, ∀ x y, (∀ n : ℤ, d ((f ^ n) x) ((f ^ n) y) ≤ e) → x = y

/-- The 2-adic odometer `x ↦ x + 1` on the infinite compact space of 2-adic integers. -/
noncomputable def odometer : ℤ_[2] ≃ₜ ℤ_[2] := Homeomorph.addRight 1

theorem odometer_dist (a b : ℤ_[2]) : dist (odometer a) (odometer b) = dist a b :=
  dist_add_right a b 1

theorem odometer_zpow_dist (n : ℤ) (a b : ℤ_[2]) :
    dist ((odometer.toEquiv ^ n) a) ((odometer.toEquiv ^ n) b) = dist a b := by
  have hstep : ∀ i : ℤ, dist ((odometer.toEquiv ^ (i + 1)) a) ((odometer.toEquiv ^ (i + 1)) b) =
      dist ((odometer.toEquiv ^ i) a) ((odometer.toEquiv ^ i) b) := by
    intro i
    rw [add_comm, zpow_add, zpow_one]
    exact odometer_dist _ _
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hstep, ih]
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← h, ih]

/-- **Non-vacuity.** The odometer has the shadowing property and is not expansive, so
`sakai_problem` applies to it although Sakai's theorem does not. -/
theorem odometer_shadowing_not_expansive :
    HasShadowing (dist : ℤ_[2] → ℤ_[2] → ℝ) odometer.toEquiv ∧
      ¬ IsExpansive (dist : ℤ_[2] → ℤ_[2] → ℝ) odometer.toEquiv := by
  refine ⟨hasShadowing_of_isometry _ odometer_dist, ?_⟩
  rintro ⟨e, he, h⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hne : (2 : ℤ_[2]) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  refine hne (h _ 0 fun n => ?_)
  rw [odometer_zpow_dist, dist_zero_right, norm_pow]
  have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  rw [h2]
  exact hk.le

end SakaiShadowing
