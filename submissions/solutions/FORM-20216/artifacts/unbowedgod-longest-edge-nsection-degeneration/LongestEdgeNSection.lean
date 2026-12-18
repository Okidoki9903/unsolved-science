import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic

/-!
# Longest-edge `n`-section is not regular in any dimension `d ≥ 3`, for any `n ≥ 2`

Source: S. Korotov, A. Plaza, J. P. Suárez, *Longest-edge n-section algorithms: Properties and open
problems*, J. Comput. Appl. Math. 293 (2016) 139-146, Section 4, Problem 1.

* `open_set_of_three_le`: for `n ≥ 3`, `d ≥ 3` a nonempty open set of `d`-simplices degenerates.
* `longest_edge_nsection_not_regular`: for `n ≥ 2`, `d ≥ 3` some nondegenerate `d`-simplex does.
* `similarity_classes_infinite`: the number of similarity classes is then infinite.

All statements hold for the classical and for the conforming algorithm, for every initial finite
set of nondegenerate simplices that contains the given one, and for every choice of longest edges.
`iUnion_child`, `vol_child`, `rule_nonempty`, `conf_run_exists` are checks of the definitions.
-/

namespace LENSection
open Set Function

variable {d n : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A `d`-simplex in `ℝ^d`, given by its `d + 1` (labelled) vertices. -/
abbrev Simp (d : ℕ) := Fin (d + 1) → E d

/-- The closed convex body spanned by the vertices. -/
def body (T : Simp d) : Set (E d) := convexHull ℝ (range T)

/-- The `m`-th of the points dividing `[P, Q]` into `n` equal parts. -/
noncomputable def divPt (n : ℕ) (P Q : E d) (m : ℕ) : E d := P + ((m : ℝ) / n) • (Q - P)

/-- The `m`-th child (`m < n`): the edge `[T i, T j]` is replaced by its `m`-th subedge. -/
noncomputable def child (n : ℕ) (T : Simp d) (i j : Fin (d + 1)) (m : ℕ) : Simp d :=
  update (update T i (divPt n (T i) (T j) m)) j (divPt n (T i) (T j) (m + 1))

/-- `{i, j}` is a longest edge of `T`. -/
def IsLongest (T : Simp d) (i j : Fin (d + 1)) : Prop :=
  i ≠ j ∧ ∀ a b, dist (T a) (T b) ≤ dist (T i) (T j)

/-- An arbitrary way of choosing one longest edge in every simplex, at every refinement level. -/
structure Rule (d : ℕ) where
  edge : ℕ → Simp d → Fin (d + 1) × Fin (d + 1)
  longest : ∀ k T, IsLongest T (edge k T).1 (edge k T).2

/-- The classical longest-edge `n`-section algorithm started from `𝒯₀`. -/
def classical (n : ℕ) (σ : Rule d) (𝒯₀ : Set (Simp d)) : ℕ → Set (Simp d)
  | 0 => 𝒯₀
  | k + 1 => {S | ∃ T ∈ classical n σ 𝒯₀ k, ∃ m < n,
      S = child n T (σ.edge k T).1 (σ.edge k T).2 m}

/-- One step of the conforming longest-edge `n`-section algorithm: some globally longest edge
`[P, Q]` is chosen and every simplex having this edge is split into `n` pieces. -/
def ConfStep (n : ℕ) (𝒯 𝒯' : Set (Simp d)) : Prop :=
  ∃ P Q : E d, P ≠ Q ∧ (∃ T ∈ 𝒯, P ∈ range T ∧ Q ∈ range T) ∧
    (∀ T ∈ 𝒯, ∀ a b, dist (T a) (T b) ≤ dist P Q) ∧
    𝒯' = {S | S ∈ 𝒯 ∧ ¬ (P ∈ range S ∧ Q ∈ range S)} ∪
      {S | ∃ T ∈ 𝒯, ∃ i j, T i = P ∧ T j = Q ∧ ∃ m < n, S = child n T i j m}

/-- The maximal diameter tends to zero (this is what makes the partitions a "family"). -/
def Shrinks (𝒯 : ℕ → Set (Simp d)) : Prop :=
  ∀ ε > 0, ∃ k, ∀ k' ≥ k, ∀ T ∈ 𝒯 k', Metric.diam (body T) < ε

/-- Regularity: `meas_d S ≥ C (diam S)^d` with one `C > 0` for all simplices that occur. -/
def Regular (𝒯 : ℕ → Set (Simp d)) : Prop :=
  ∃ C > 0, ∀ k, ∀ T ∈ 𝒯 k, C * Metric.diam (body T) ^ d ≤ MeasureTheory.volume.real (body T)

/-! ### One step -/

lemma divPt_zero (P Q : E d) : divPt n P Q 0 = P := by simp [divPt]

lemma divPt_last (hn : n ≠ 0) (P Q : E d) : divPt n P Q n = Q := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp [divPt, div_self this]

lemma child_i (T : Simp d) {i j} (h : i ≠ j) (m) :
    child n T i j m i = divPt n (T i) (T j) m := by
  simp [child, update_of_ne h]

lemma child_j (T : Simp d) (i j) (m) : child n T i j m j = divPt n (T i) (T j) (m + 1) := by
  simp [child]

lemma child_other (T : Simp d) {i j x} (hi : x ≠ i) (hj : x ≠ j) (m) :
    child n T i j m x = T x := by
  simp [child, update_of_ne hi, update_of_ne hj]

/-- contraction factor for new edges -/
noncomputable def rho (n : ℕ) : ℝ := Real.sqrt (1 - ((n : ℝ) - 1) / n ^ 2)

lemma rho_nonneg : 0 ≤ rho n := Real.sqrt_nonneg _

lemma rho_sq (hn : 2 ≤ n) : rho n ^ 2 = 1 - ((n : ℝ) - 1) / n ^ 2 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.sq_sqrt ?_
  rw [sub_nonneg, div_le_one (by positivity)]
  nlinarith

lemma rho_lt_one (hn : 2 ≤ n) : rho n < 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := rho_sq hn
  have h3 : 0 < ((n : ℝ) - 1) / n ^ 2 := div_pos (by linarith) (by positivity)
  nlinarith [rho_nonneg (n := n)]

lemma inv_le_rho (hn : 2 ≤ n) : 1 / (n : ℝ) ≤ rho n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine abs_le_of_sq_le_sq' ?_ rho_nonneg |>.2
  rw [rho_sq hn, div_pow, one_pow, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
  nlinarith

/-- distance from a vertex to an interior division point -/
lemma interior_dist (hn : 2 ≤ n) {V P Q : E d} (hP : dist V P ≤ dist P Q)
    (hQ : dist V Q ≤ dist P Q) {m : ℕ} (h0 : 1 ≤ m) (h1 : m < n) :
    dist V (divPt n P Q m) ≤ rho n * dist P Q := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast h0
  have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h1
  set x : ℝ := (m : ℝ) / n with hx
  have hx1 : ((n : ℝ) - 1) / n ^ 2 ≤ x * (1 - x) := by
    have : x * (1 - x) = (m : ℝ) * (n - m) / n ^ 2 := by rw [hx]; field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; linarith
  have key : ‖V - divPt n P Q m‖ ^ 2 =
      (1 - x) * ‖V - P‖ ^ 2 + x * ‖V - Q‖ ^ 2 - x * (1 - x) * ‖P - Q‖ ^ 2 := by
    have e1 : V - divPt n P Q m = (V - P) - x • (Q - P) := by
      simp only [divPt, ← hx]; abel
    have e2 : V - Q = (V - P) - (Q - P) := by abel
    have e3 : ‖P - Q‖ = ‖Q - P‖ := norm_sub_rev _ _
    rw [e1, e2, e3]
    generalize V - P = X
    generalize Q - P = Y
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [dist_eq_norm, dist_eq_norm] at hP hQ
  rw [dist_eq_norm, dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg rho_nonneg (norm_nonneg _)) |>.2
  rw [key, mul_pow, rho_sq hn]
  have a1 : ‖V - P‖ ^ 2 ≤ ‖P - Q‖ ^ 2 := by gcongr
  have a2 : ‖V - Q‖ ^ 2 ≤ ‖P - Q‖ ^ 2 := by gcongr
  have a3 := mul_le_mul_of_nonneg_right hx1 (sq_nonneg ‖P - Q‖)
  nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hx2), mul_le_mul_of_nonneg_left a2 hx0]

lemma dist_sub (hn : 2 ≤ n) (P Q : E d) (m : ℕ) :
    dist (divPt n P Q m) (divPt n P Q (m + 1)) ≤ rho n * dist P Q := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : divPt n P Q m - divPt n P Q (m + 1) = (-(1 / (n : ℝ))) • (Q - P) := by
    simp only [divPt]; push_cast; module
  rw [dist_eq_norm, e, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    dist_comm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (inv_le_rho hn) (norm_nonneg _)

/-- Every edge of a child is an old edge other than the one cut, or is short. -/
lemma child_edge (hn : 2 ≤ n) {T : Simp d} {i j} (h : IsLongest T i j) {m : ℕ} (hm : m < n)
    (a b : Fin (d + 1)) :
    (child n T i j m a = T a ∧ child n T i j m b = T b ∧ ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i)) ∨
      dist (child n T i j m a) (child n T i j m b) ≤ rho n * dist (T i) (T j) := by
  obtain ⟨hij, hl⟩ := h
  have hn0 : n ≠ 0 := by omega
  have hpos : 0 ≤ rho n * dist (T i) (T j) := mul_nonneg rho_nonneg dist_nonneg
  have far : ∀ x, ∀ m', 1 ≤ m' → m' < n →
      dist (T x) (divPt n (T i) (T j) m') ≤ rho n * dist (T i) (T j) := fun x _ h0 h1 =>
    interior_dist hn (hl _ _) (hl _ _) h0 h1
  -- the value of the child at any vertex outside the cut edge, against `i` and against `j`
  have hi : ∀ x, child n T i j m i = T i ∨
      dist (T x) (child n T i j m i) ≤ rho n * dist (T i) (T j) := by
    intro x
    rw [child_i T hij]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · left; rw [h0, divPt_zero]
    · right; exact far x m h0 hm
  have hj : ∀ x, child n T i j m j = T j ∨
      dist (T x) (child n T i j m j) ≤ rho n * dist (T i) (T j) := by
    intro x
    rw [child_j]
    rcases Nat.lt_or_ge (m + 1) n with h0 | h0
    · right; exact far x (m + 1) (by omega) h0
    · left
      have : m + 1 = n := by omega
      rw [this, divPt_last hn0]
  by_cases hab : a = b
  · right; rw [hab, dist_self]; exact hpos
  by_cases ai : a = i
  · by_cases bj : b = j
    · right; rw [ai, bj, child_i T hij, child_j]; exact dist_sub hn _ _ _
    · have bi : b ≠ i := fun e => hab (ai.trans e.symm)
      rcases hi b with e | e
      · left; rw [ai, child_other T bi bj]; exact ⟨e, rfl, fun e => bj e.2, fun e => hij e.1⟩
      · right; rw [ai, child_other T bi bj, dist_comm]; exact e
  · by_cases aj : a = j
    · by_cases bi : b = i
      · right; rw [aj, bi, child_i T hij, child_j, dist_comm]; exact dist_sub hn _ _ _
      · have bj : b ≠ j := fun e => hab (aj.trans e.symm)
        rcases hj b with e | e
        · left; rw [aj, child_other T bi bj]; exact ⟨e, rfl, fun e => hij e.1.symm, fun e => bi e.2⟩
        · right; rw [aj, child_other T bi bj, dist_comm]; exact e
    · rw [child_other T ai aj]
      by_cases bi : b = i
      · rcases hi a with e | e
        · left; rw [bi]; exact ⟨rfl, e, fun e => ai e.1, fun e => aj e.1⟩
        · right; rw [bi]; exact e
      · by_cases bj : b = j
        · rcases hj a with e | e
          · left; rw [bj]; exact ⟨rfl, e, fun e => ai e.1, fun e => aj e.1⟩
          · right; rw [bj]; exact e
        · left; rw [child_other T bi bj]; exact ⟨rfl, rfl, fun e => ai e.1, fun e => aj e.1⟩

/-! ### Both algorithms shrink, and both are instances of `Proc` -/

/-- all edges of all simplices of level `k` have length at most `h` -/
def Bd (𝒯 : ℕ → Set (Simp d)) (k : ℕ) (h : ℝ) : Prop :=
  ∀ T ∈ 𝒯 k, ∀ a b, dist (T a) (T b) ≤ h

/-- A refinement process in which a simplex is either kept or replaced by all `n` children with
respect to one of its longest edges. -/
def Proc (n : ℕ) (𝒯 : ℕ → Set (Simp d)) : Prop :=
  ∀ k, ∀ T ∈ 𝒯 k, T ∈ 𝒯 (k + 1) ∨
    ∃ i j, IsLongest T i j ∧ ∀ m < n, child n T i j m ∈ 𝒯 (k + 1)

/-- shrinking, in terms of edges -/
def Small (𝒯 : ℕ → Set (Simp d)) : Prop := ∀ ε > 0, ∃ k, ∀ k' ≥ k, Bd 𝒯 k' ε

lemma small_of (hn : 2 ≤ n) {𝒯 : ℕ → Set (Simp d)} {H : ℝ} (hH : 0 ≤ H) (h0 : Bd 𝒯 0 H)
    (mono : ∀ k h, Bd 𝒯 k h → Bd 𝒯 (k + 1) h)
    (drop : ∀ k h, 0 ≤ h → Bd 𝒯 k h → ∃ k', Bd 𝒯 k' (rho n * h)) : Small 𝒯 := by
  have all : ∀ m : ℕ, ∃ k, Bd 𝒯 k (rho n ^ m * H) := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa using h0⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := drop k _ (mul_nonneg (pow_nonneg rho_nonneg _) hH) hk
      exact ⟨k', by rwa [pow_succ', mul_assoc]⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (H + 1) by positivity) (rho_lt_one hn)
  obtain ⟨k, hk⟩ := all m
  refine ⟨k, fun k' hk' => ?_⟩
  have hb : Bd 𝒯 k' (rho n ^ m * H) := by
    induction k', hk' using Nat.le_induction with
    | base => exact hk
    | succ j _ ih => exact mono _ _ ih
  intro T hT a b
  refine (hb T hT a b).trans ?_
  rw [lt_div_iff₀ (by positivity)] at hm
  nlinarith [pow_nonneg (rho_nonneg (n := n)) m]

lemma child_bd (hn : 2 ≤ n) {T : Simp d} {i j} (h : IsLongest T i j) {m : ℕ} (hm : m < n) {r : ℝ}
    (hr : ∀ a b, dist (T a) (T b) ≤ r) (a b) :
    dist (child n T i j m a) (child n T i j m b) ≤ r := by
  rcases child_edge hn h hm a b with ⟨e1, e2, -⟩ | e
  · rw [e1, e2]; exact hr a b
  · refine e.trans ((mul_le_of_le_one_left dist_nonneg (rho_lt_one hn).le).trans (hr i j))

lemma finite_bd {𝒯₀ : Set (Simp d)} (hf : 𝒯₀.Finite) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ T ∈ 𝒯₀, ∀ a b, dist (T a) (T b) ≤ H := by
  have : (⋃ T ∈ 𝒯₀, range T).Finite := hf.biUnion fun T _ => finite_range T
  refine ⟨Metric.diam (⋃ T ∈ 𝒯₀, range T), Metric.diam_nonneg, fun T hT a b => ?_⟩
  exact Metric.dist_le_diam_of_mem this.isBounded (mem_biUnion hT (mem_range_self a))
    (mem_biUnion hT (mem_range_self b))

lemma classical_proc (σ : Rule d) (𝒯₀ : Set (Simp d)) : Proc n (classical n σ 𝒯₀) :=
  fun k T hT => Or.inr ⟨_, _, σ.longest k T, fun m hm => ⟨T, hT, m, hm, rfl⟩⟩

open Classical in
lemma classical_small (hn : 2 ≤ n) (σ : Rule d) {𝒯₀ : Set (Simp d)} (hf : 𝒯₀.Finite) :
    Small (classical n σ 𝒯₀) := by
  obtain ⟨H, hH, h0⟩ := finite_bd hf
  refine small_of hn hH h0 ?_ ?_
  · rintro k h hb S ⟨T, hT, m, hm, rfl⟩ a b
    exact child_bd hn (σ.longest k T) hm (hb T hT) a b
  · intro k h h0 hb
    let big : Simp d → Finset (Fin (d + 1) × Fin (d + 1)) := fun T =>
      Finset.univ.filter fun p => rho n * h < dist (T p.1) (T p.2)
    have key : ∀ r, ∀ T ∈ classical n σ 𝒯₀ (k + r),
        (∀ a b, dist (T a) (T b) ≤ h) ∧ (big T).card ≤ (d + 1) * (d + 1) - r := by
      intro r
      induction r with
      | zero =>
        intro T hT
        exact ⟨hb T hT, (Finset.card_le_univ _).trans (by simp)⟩
      | succ r ih =>
        intro S hS
        obtain ⟨T, hT, m, hm, hSe⟩ : ∃ T ∈ classical n σ 𝒯₀ (k + r), ∃ m < n,
          S = child n T (σ.edge (k + r) T).1 (σ.edge (k + r) T).2 m := hS
        obtain ⟨hT1, hT2⟩ := ih T hT
        have hl := σ.longest (k + r) T
        set i := (σ.edge (k + r) T).1
        set j := (σ.edge (k + r) T).2
        rw [hSe]
        refine ⟨child_bd hn hl hm hT1, ?_⟩
        have hsub : big (child n T i j m) ⊆ (big T).erase (i, j) := by
          rintro ⟨a, b⟩ hab
          simp only [big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Prod.mk.injEq] at hab ⊢
          rcases child_edge hn hl hm a b with ⟨e1, e2, e3, -⟩ | e
          · rw [e1, e2] at hab; exact ⟨e3, hab⟩
          · exact absurd hab (not_lt.2 (e.trans
              (mul_le_mul_of_nonneg_left (hT1 i j) rho_nonneg)))
        by_cases hne : (i, j) ∈ big T
        · have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hne] at this
          omega
        · have hemp : big T = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            rintro ⟨a, b⟩ hab
            simp only [big, Finset.mem_filter, Finset.mem_univ, true_and] at hab hne
            exact hne (hab.trans_le (hl.2 a b))
          rw [hemp] at hsub
          have : big (child n T i j m) = ∅ := Finset.subset_empty.1 (by simpa using hsub)
          rw [this]; simp
    refine ⟨k + (d + 1) * (d + 1), fun T hT a b => ?_⟩
    have h1 := (key _ T hT).2
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at h1
    by_contra hc
    have : (a, b) ∈ big T := by simpa [big] using not_le.1 hc
    rw [h1] at this
    simp at this

/-! ### Affine independence is inherited by children -/

lemma affInd_iff (T : Simp d) : AffineIndependent ℝ T ↔
    ∀ w : Fin (d + 1) → ℝ, ∑ i, w i = 0 → ∑ i, w i • T i = 0 → ∀ i, w i = 0 := by
  rw [affineIndependent_iff]
  constructor
  · intro h w h1 h2 i
    exact h Finset.univ w h1 h2 i (Finset.mem_univ i)
  · intro h s w h1 h2 e he
    have := h (fun i => if i ∈ s then w i else 0) (by simpa [Finset.sum_ite_mem] using h1)
      (by simpa [ite_smul, Finset.sum_ite_mem] using h2) e
    simpa [he] using this

lemma child_affInd (hn : 2 ≤ n) {T : Simp d} (hT : AffineIndependent ℝ T) {i j} (hij : i ≠ j)
    (m : ℕ) : AffineIndependent ℝ (child n T i j m) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [affInd_iff] at hT ⊢
  intro w h1 h2
  set x : ℝ := (m : ℝ) / n with hx
  set y : ℝ := ((m + 1 : ℕ) : ℝ) / n with hy
  have hxy : y - x = 1 / n := by rw [hx, hy]; push_cast; ring
  -- weights with respect to the parent
  let w' : Fin (d + 1) → ℝ := fun l => w l + (if l = i then (-x * w i + (1 - y) * w j) else 0)
    + (if l = j then (x * w i - (1 - y) * w j) else 0)
  have e1 : ∑ l, w' l = 0 := by
    simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1]
    ring
  have e2 : ∑ l, w' l • T l = 0 := by
    have : ∀ l, w' l • T l = w l • child n T i j m l +
        ((if l = i then (w i • T i - w i • divPt n (T i) (T j) m
            + (-x * w i + (1 - y) * w j) • T i) else 0)
        + (if l = j then (w j • T j - w j • divPt n (T i) (T j) (m + 1)
            + (x * w i - (1 - y) * w j) • T j) else 0)) := by
      intro l
      by_cases li : l = i
      · subst li
        simp only [w', ite_true, hij, ite_false, child_i T hij]
        module
      · by_cases lj : l = j
        · subst lj
          simp only [w', ite_true, li, ite_false, child_j]
          module
        · simp only [w', li, lj, ite_false, child_other T li lj]
          module
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, h2, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, divPt, ← hx, ← hy]
    module
  have h := hT w' e1 e2
  have hi : w i + (-x * w i + (1 - y) * w j) = 0 := by simpa [w', hij] using h i
  have hj : w j + (x * w i - (1 - y) * w j) = 0 := by simpa [w', hij.symm] using h j
  have hwj : w j = 0 := by
    have : (1 / (n : ℝ)) * w j = 0 := by
      rw [← hxy]; linear_combination (1 - x) * hj - x * hi
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have hwi : w i = 0 := by
    rw [hwj] at hi hj; linarith
  intro l
  by_cases li : l = i
  · rw [li, hwi]
  by_cases lj : l = j
  · rw [lj, hwj]
  simpa [w', li, lj] using h l

/-! ### The conforming algorithm -/

lemma conf_step_affInd (hn : 2 ≤ n) {𝒮 𝒮' : Set (Simp d)} (hs : ConfStep n 𝒮 𝒮')
    (h : ∀ T ∈ 𝒮, AffineIndependent ℝ T) : ∀ T ∈ 𝒮', AffineIndependent ℝ T := by
  obtain ⟨P, Q, hPQ, -, -, he⟩ := hs
  rw [he]
  rintro S (⟨hS, -⟩ | ⟨T, hT, i, j, hi, hj, m, -, rfl⟩)
  · exact h S hS
  · refine child_affInd hn (h T hT) ?_ m
    rintro rfl
    exact hPQ (hi.symm.trans hj)

lemma conf_affInd (hn : 2 ≤ n) {𝒯 : ℕ → Set (Simp d)} (hs : ∀ k, ConfStep n (𝒯 k) (𝒯 (k + 1)))
    (h0 : ∀ T ∈ 𝒯 0, AffineIndependent ℝ T) : ∀ k, ∀ T ∈ 𝒯 k, AffineIndependent ℝ T := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact conf_step_affInd hn (hs k) ih

lemma conf_proc {𝒯 : ℕ → Set (Simp d)} (hs : ∀ k, ConfStep n (𝒯 k) (𝒯 (k + 1))) : Proc n 𝒯 := by
  intro k T hT
  obtain ⟨P, Q, hPQ, -, hl, he⟩ := hs k
  by_cases h : P ∈ range T ∧ Q ∈ range T
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    refine Or.inr ⟨i, j, ⟨?_, fun a b => by rw [hi, hj]; exact hl T hT a b⟩, fun m hm => ?_⟩
    · rintro rfl
      exact hPQ (hi.symm.trans hj)
    · rw [he]; exact Or.inr ⟨T, hT, i, j, hi, hj, m, hm, rfl⟩
  · left; rw [he]; exact Or.inl ⟨hT, h⟩

lemma conf_small (hn : 2 ≤ n) {𝒯 : ℕ → Set (Simp d)} (hs : ∀ k, ConfStep n (𝒯 k) (𝒯 (k + 1)))
    (hf : (𝒯 0).Finite) (h0 : ∀ T ∈ 𝒯 0, AffineIndependent ℝ T) : Small 𝒯 := by
  have hind := conf_affInd hn hs h0
  have hfin : ∀ k, (𝒯 k).Finite := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih =>
      obtain ⟨P, Q, -, -, -, he⟩ := hs k
      rw [he]
      refine (ih.subset (show {S | S ∈ 𝒯 k ∧ ¬ (P ∈ range S ∧ Q ∈ range S)} ⊆ 𝒯 k from
        fun S hS => hS.1)).union ?_
      refine (ih.biUnion (t := fun T => ⋃ p : Fin (d + 1) × Fin (d + 1), ⋃ m : Fin n,
        {child n T p.1 p.2 m}) fun T _ => finite_iUnion fun p => finite_iUnion fun m =>
          finite_singleton _).subset ?_
      rintro S ⟨T, hT, i, j, -, -, m, hm, rfl⟩
      simp only [mem_iUnion, mem_singleton_iff]
      exact ⟨T, hT, (i, j), ⟨m, hm⟩, rfl⟩
  have mono : ∀ k h, Bd 𝒯 k h → Bd 𝒯 (k + 1) h := by
    intro k h hb S hS
    obtain ⟨P, Q, hPQ, -, hl, he⟩ := hs k
    rw [he] at hS
    rcases hS with ⟨hS, -⟩ | ⟨T, hT, i, j, hi, hj, m, hm, rfl⟩
    · exact hb S hS
    · refine child_bd hn ⟨?_, fun a b => by rw [hi, hj]; exact hl T hT a b⟩ hm (hb T hT)
      rintro rfl
      exact hPQ (hi.symm.trans hj)
  obtain ⟨H, hH, hH0⟩ := finite_bd hf
  refine small_of hn hH hH0 mono ?_
  intro k h hh hb
  -- long edges, as pairs of points
  let L : ℕ → Set (E d × E d) := fun k =>
    {p | rho n * h < dist p.1 p.2 ∧ ∃ T ∈ 𝒯 k, p.1 ∈ range T ∧ p.2 ∈ range T}
  have Lfin : ∀ k, (L k).Finite := by
    intro k
    have : (⋃ T ∈ 𝒯 k, range T).Finite := (hfin k).biUnion fun T _ => finite_range T
    refine (this.prod this).subset ?_
    rintro ⟨x, y⟩ ⟨-, T, hT, hx, hy⟩
    exact ⟨mem_biUnion hT hx, mem_biUnion hT hy⟩
  suffices ∀ N k, Bd 𝒯 k h → (L k).ncard ≤ N → ∃ k', Bd 𝒯 k' (rho n * h) from
    this _ k hb le_rfl
  intro N
  induction N with
  | zero =>
    intro k _ hN
    refine ⟨k, fun T hT a b => ?_⟩
    by_contra hc
    have : L k = ∅ := (ncard_eq_zero (Lfin k)).1 (Nat.le_zero.1 hN)
    have hm : (T a, T b) ∈ L k := ⟨not_le.1 hc, T, hT, mem_range_self a, mem_range_self b⟩
    rw [this] at hm
    exact hm
  | succ N ih =>
    intro k hb hN
    obtain ⟨P, Q, hPQ, ⟨T₁, hT₁, hP₁, hQ₁⟩, hl, he⟩ := hs k
    by_cases hlong : rho n * h < dist P Q
    · refine ih (k + 1) (mono k h hb) ?_
      have hss : L (k + 1) ⊆ L k \ {(P, Q)} := by
        rintro ⟨x, y⟩ ⟨hxy, S, hS, ⟨a, ha⟩, ⟨b, hb'⟩⟩
        simp only at hxy ha hb'
        rw [he] at hS
        rcases hS with ⟨hS, hno⟩ | ⟨T, hT, i, j, hi, hj, m, hm, rfl⟩
        · refine ⟨⟨hxy, S, hS, ⟨a, ha⟩, ⟨b, hb'⟩⟩, ?_⟩
          rintro ⟨⟩
          exact hno ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩
        · have hij : i ≠ j := by rintro rfl; exact hPQ (hi.symm.trans hj)
          have hL : IsLongest T i j := ⟨hij, fun a b => by rw [hi, hj]; exact hl T hT a b⟩
          rcases child_edge hn hL hm a b with ⟨e1, e2, e3, -⟩ | e
          · rw [e1] at ha; rw [e2] at hb'
            refine ⟨⟨hxy, T, hT, ⟨a, ha⟩, ⟨b, hb'⟩⟩, ?_⟩
            rintro ⟨⟩
            have inj := (hind k T hT).injective
            exact e3 ⟨inj (ha.trans hi.symm), inj (hb'.trans hj.symm)⟩
          · exfalso
            rw [ha, hb'] at e
            exact absurd hxy (not_lt.2 (e.trans
              (mul_le_mul_of_nonneg_left (hb T hT i j) rho_nonneg)))
      have hmem : (P, Q) ∈ L k := ⟨hlong, T₁, hT₁, hP₁, hQ₁⟩
      have := ncard_le_ncard hss ((Lfin k).sdiff)
      rw [ncard_sdiff_singleton_of_mem hmem] at this
      omega
    · exact ⟨k, fun T hT a b => (hl T hT a b).trans (not_lt.1 hlong)⟩

/-! ### Volume of a simplex with a short affine combination of vertices -/

/-- the corner simplex `conv{0, e₀, …, e_{d-1}}` -/
noncomputable def corner (d : ℕ) : Simp d := Fin.cons 0 fun i => EuclideanSpace.single i 1

lemma body_diam (T : Simp d) : Metric.diam (body T) = Metric.diam (range T) := convexHull_diam _

lemma dist_le_diam (T : Simp d) (a b) : dist (T a) (T b) ≤ Metric.diam (body T) := by
  rw [body_diam]
  exact Metric.dist_le_diam_of_mem (finite_range T).isBounded (mem_range_self a) (mem_range_self b)

lemma diam_le (T : Simp d) {h : ℝ} (h0 : 0 ≤ h) (hb : ∀ a b, dist (T a) (T b) ≤ h) :
    Metric.diam (body T) ≤ h := by
  rw [body_diam]
  refine Metric.diam_le_of_forall_dist_le h0 ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact hb a b

/-- `meas_d T = |det| · meas_d corner`, with the determinant of the edge vectors at vertex `0`. -/
lemma vol_eq (T : Simp d) : MeasureTheory.volume.real (body T) =
    |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det fun i => T i.succ - T 0| *
      MeasureTheory.volume.real (body (corner d)) := by
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb
  let L : E d →ₗ[ℝ] E d := b.constr ℝ fun i => T i.succ - T 0
  have hbi : ∀ i, b i = EuclideanSpace.single i (1 : ℝ) := fun i => by simp [hb]
  have hL : ∀ i, L (EuclideanSpace.single i 1) = T i.succ - T 0 := fun i => by
    rw [← hbi]; exact b.constr_basis _ _ _
  have hbody : body T = (fun x => T 0 + x) '' (L '' body (corner d)) := by
    have e1 : L '' body (corner d) = convexHull ℝ (L '' range (corner d)) :=
      L.image_convexHull _
    have e2 : (fun x => T 0 + x) '' convexHull ℝ (L '' range (corner d)) =
        convexHull ℝ ((fun x => T 0 + x) '' (L '' range (corner d))) := by
      have := convexHull_vadd (𝕜 := ℝ) (T 0) (L '' range (corner d))
      simpa [← Set.image_vadd] using this.symm
    rw [e1, e2, body, ← range_comp, ← range_comp]
    congr 1
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [corner]
    · simp [corner, hL]
  have hdet : LinearMap.det L = b.det fun i => T i.succ - T 0 := by
    have := b.det_comp L b
    rw [b.det_self, mul_one] at this
    rw [← this]
    congr 1
    funext i
    simp [hbi, hL]
  rw [hbody, MeasureTheory.measureReal_def, Set.image_add_left, MeasureTheory.measure_preimage_add,
    MeasureTheory.Measure.addHaar_image_linearMap, hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), MeasureTheory.measureReal_def]

lemma det_le (v : Fin d → E d) :
    |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det v| ≤ ∏ i, ‖v i‖ := by
  have : Fact (Module.finrank ℝ (E d) = d) := ⟨by simp⟩
  rw [← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin d) ℝ) rfl]
  exact Orientation.abs_volumeForm_apply_le _ v

/-- If some affine combination `∑ λ_i T_i` with `∑ λ_i = 0` and `|λ_a| = 1` is short, the volume is
small. -/
lemma vol_le (T : Simp d) (l : Fin (d + 1) → ℝ) (h0 : ∑ i, l i = 0) (a : Fin d)
    (ha : |l a.succ| = 1) : MeasureTheory.volume.real (body T) ≤
    MeasureTheory.volume.real (body (corner d)) *
      (‖∑ i, l i • T i‖ * Metric.diam (body T) ^ (d - 1)) := by
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb
  set v : Fin d → E d := fun i => T i.succ - T 0 with hv
  set z := ∑ i, l i • T i with hz
  have hz' : z = ∑ i, l i.succ • v i := by
    rw [hz, Fin.sum_univ_succ]
    have : l 0 = -∑ i : Fin d, l i.succ := by
      rw [Fin.sum_univ_succ] at h0; linarith
    simp only [hv, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [this]; module
  have h1 : b.det (update v a z) = l a.succ * b.det v := by
    rw [hz', b.det.map_update_sum]
    rw [Finset.sum_eq_single a]
    · rw [b.det.map_update_smul, update_eq_self, smul_eq_mul]
    · intro i _ hi
      rw [b.det.map_update_smul, b.det.map_update_self v hi.symm, smul_zero]
    · simp
  have h2 : |b.det v| ≤ ‖z‖ * Metric.diam (body T) ^ (d - 1) := by
    have := det_le (update v a z)
    rw [← hb, h1, abs_mul, ha, one_mul] at this
    refine this.trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), update_self]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ i ∈ Finset.univ.erase a, ‖update v a z i‖
        ≤ ∏ i ∈ Finset.univ.erase a, Metric.diam (body T) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
          rw [update_of_ne (Finset.ne_of_mem_erase hi), hv, ← dist_eq_norm]
          exact dist_le_diam T _ _
      _ = _ := by simp
  rw [vol_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg

/-- Degeneration criterion. -/
lemma not_regular_of (hd : 1 ≤ d) {𝒯 : ℕ → Set (Simp d)}
    (h : ∀ ε > 0, ∃ k, ∃ T ∈ 𝒯 k, 0 < Metric.diam (body T) ∧ ∃ l : Fin (d + 1) → ℝ, ∃ a : Fin d,
      ∑ i, l i = 0 ∧ |l a.succ| = 1 ∧ ‖∑ i, l i • T i‖ ≤ ε * Metric.diam (body T)) :
    ¬ Regular 𝒯 := by
  rintro ⟨C, hC, hreg⟩
  set κ := MeasureTheory.volume.real (body (corner d))
  have hκ : 0 ≤ κ := ENNReal.toReal_nonneg
  obtain ⟨k, T, hT, hpos, l, a, h0, ha, hz⟩ := h (C / (2 * (κ + 1))) (by positivity)
  have h1 := (hreg k T hT).trans (vol_le T l h0 a ha)
  set D := Metric.diam (body T)
  have h2 : D ^ d = D * D ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h2] at h1
  have hD : 0 < D ^ (d - 1) := by positivity
  have h3 : C * D ≤ κ * ‖∑ i, l i • T i‖ := by
    refine le_of_mul_le_mul_right ?_ hD
    calc _ = C * (D * D ^ (d - 1)) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h4 : κ * ‖∑ i, l i • T i‖ ≤ κ * (C / (2 * (κ + 1)) * D) := mul_le_mul_of_nonneg_left hz hκ
  have h5 : κ * (C / (2 * (κ + 1)) * D) = (κ / (κ + 1)) * (C * D / 2) := by
    field_simp
  have h6 : κ / (κ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h7 : 0 < C * D := by positivity
  nlinarith

/-! ### Waiting: edges outside the tracked face are cut without changing the face -/

lemma wait (hn : 1 ≤ n) {𝒯 : ℕ → Set (Simp d)} (hP : Proc n 𝒯) (hS : Small 𝒯) {k : ℕ} {T : Simp d}
    (hT : T ∈ 𝒯 k) (F : Set (Fin (d + 1))) {a b} (ha : a ∈ F) (hb : b ∈ F) (hab : T a ≠ T b) :
    ∃ k', ∃ T' : Simp d, (∀ x ∈ F, T' x = T x) ∧ ∃ i ∈ F, ∃ j ∈ F, IsLongest T' i j ∧
      ∀ m < n, child n T' i j m ∈ 𝒯 (k' + 1) := by
  by_contra hcon
  push Not at hcon
  have stuck : ∀ r, ∃ T' ∈ 𝒯 (k + r), ∀ x ∈ F, T' x = T x := by
    intro r
    induction r with
    | zero => exact ⟨T, hT, fun _ _ => rfl⟩
    | succ r ih =>
      obtain ⟨T', hT', hF⟩ := ih
      rcases hP _ T' hT' with h | ⟨i, j, hl, hc⟩
      · exact ⟨T', h, hF⟩
      · have hij := hl.1
        by_cases hi : i ∈ F
        · by_cases hj : j ∈ F
          · obtain ⟨m, hm, hm'⟩ := hcon (k + r) T' hF i hi j hj hl
            exact absurd (hc m hm) hm'
          · refine ⟨_, hc 0 (by omega), fun x hx => ?_⟩
            have xj : x ≠ j := fun e => hj (e ▸ hx)
            by_cases xi : x = i
            · rw [xi, child_i T' hij, divPt_zero]; exact hF i hi
            · rw [child_other T' xi xj]; exact hF x hx
        · refine ⟨_, hc (n - 1) (by omega), fun x hx => ?_⟩
          have xi : x ≠ i := fun e => hi (e ▸ hx)
          by_cases xj : x = j
          · rw [xj, child_j, Nat.sub_add_cancel hn, divPt_last (by omega)]; exact hF j (xj ▸ hx)
          · rw [child_other T' xi xj]; exact hF x hx
  obtain ⟨K, hK⟩ := hS (dist (T a) (T b) / 2) (half_pos (dist_pos.2 hab))
  obtain ⟨T', hT', hF⟩ := stuck K
  have := hK (k + K) (by omega) T' hT' a b
  rw [hF a ha, hF b hb] at this
  have := dist_pos.2 hab
  linarith

lemma shrinks_of_small {𝒯 : ℕ → Set (Simp d)} (h : Small 𝒯) : Shrinks 𝒯 := by
  intro ε hε
  obtain ⟨k, hk⟩ := h (ε / 2) (half_pos hε)
  exact ⟨k, fun k' hk' T hT =>
    (diam_le T (half_pos hε).le (hk k' hk' T hT)).trans_lt (half_lt_self hε)⟩

/-! ### The trisection engine: a four-vertex face `A, B, C, D` with `A` close to `B` -/

/-- midpoint -/
noncomputable def mid (A B : E d) : E d := (1 / 2 : ℝ) • (A + B)

lemma mid_comm (A B : E d) : mid A B = mid B A := by simp [mid, add_comm]

lemma norm_half (u : E d) : ‖(1 / 2 : ℝ) • u‖ = ‖u‖ / 2 := by
  rw [norm_smul]; norm_num; ring

/-- The distances in the tracked face before and after the first cut. -/
lemma metric {cs ws A B C D : E d} {x τ G : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hτ : 10 * τ ≤ G)
    (hp : ‖C - mid A B - cs‖ ≤ τ) (hq : ‖D - mid A B - ws‖ ≤ τ) (hu : ‖A - B‖ ≤ τ)
    (m1 : ‖cs‖ ≤ ‖ws‖ - G) (m2 : ‖ws - cs‖ ≤ ‖ws‖ - G) (m3 : ‖cs - (1 - x) • ws‖ ≤ ‖ws‖ - G)
    (m4 : G ≤ x * ‖ws‖) :
    ‖ws‖ - 2 * τ ≤ dist A D ∧ ‖ws‖ - 2 * τ ≤ dist B D ∧ dist A B ≤ ‖ws‖ - 7 * τ ∧
    dist A C ≤ ‖ws‖ - 7 * τ ∧ dist B C ≤ ‖ws‖ - 7 * τ ∧ dist C D ≤ ‖ws‖ - 7 * τ ∧
    dist (D + x • (A - D)) B ≤ ‖ws‖ - 7 * τ ∧ dist (D + x • (A - D)) C ≤ ‖ws‖ - 7 * τ ∧
    dist (D + x • (A - D)) D ≤ ‖ws‖ - 7 * τ := by
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hu
  have hW : 0 ≤ ‖ws‖ := norm_nonneg _
  set p := C - mid A B - cs with hp'
  set q := D - mid A B - ws with hq'
  set u := A - B with hu'
  set W := ‖ws‖
  have hh : ‖(1 / 2 : ℝ) • u‖ ≤ τ / 2 := by rw [norm_half]; linarith
  have hh' : ‖-((1 / 2 : ℝ) • u)‖ ≤ τ / 2 := by rw [norm_neg]; exact hh
  have hp2 : ‖-p‖ ≤ τ := by rw [norm_neg]; exact hp
  have hq2 : ‖-q‖ ≤ τ := by rw [norm_neg]; exact hq
  have hxG : G ≤ W / 2 := by nlinarith
  have hxW : (1 - x) * W ≤ W - G := by linarith
  have hlt : ∀ {v : E d} {r : ℝ}, ‖v‖ ≤ r → ‖(1 - x) • v‖ ≤ r := by
    intro v r h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [norm_nonneg v]
  simp only [dist_eq_norm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : ws = -(A - D) + -q + (1 / 2 : ℝ) • u := by simp only [hq', hu', mid]; module
    have := norm_add₃_le (a := -(A - D)) (b := -q) (c := (1 / 2 : ℝ) • u)
    rw [← e, norm_neg (A - D)] at this
    change W ≤ _ at this
    linarith
  · have e : ws = -(B - D) + -q + -((1 / 2 : ℝ) • u) := by simp only [hq', hu', mid]; module
    have := norm_add₃_le (a := -(B - D)) (b := -q) (c := -((1 / 2 : ℝ) • u))
    rw [← e, norm_neg (B - D)] at this
    change W ≤ _ at this
    linarith
  · linarith
  · have e : A - C = (1 / 2 : ℝ) • u + -cs + -p := by simp only [hp', hu', mid]; module
    have := norm_add₃_le (a := (1 / 2 : ℝ) • u) (b := -cs) (c := -p)
    rw [← e, norm_neg cs] at this
    linarith
  · have e : B - C = -((1 / 2 : ℝ) • u) + -cs + -p := by simp only [hp', hu', mid]; module
    have := norm_add₃_le (a := -((1 / 2 : ℝ) • u)) (b := -cs) (c := -p)
    rw [← e, norm_neg cs] at this
    linarith
  · have e : C - D = -(ws - cs) + p + -q := by simp only [hp', hq']; module
    have := norm_add₃_le (a := -(ws - cs)) (b := p) (c := -q)
    rw [← e, norm_neg (ws - cs)] at this
    linarith
  · have e : D + x • (A - D) - B = (1 - x) • ws + (1 - x) • q + ((x + 1) / 2) • u := by
      simp only [hq', hu', mid]; module
    have := norm_add₃_le (a := (1 - x) • ws) (b := (1 - x) • q) (c := ((x + 1) / 2) • u)
    have h1 := hlt hq
    have h2 : ‖(1 - x) • ws‖ ≤ W - G := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hxW
    have h3 : ‖((x + 1) / 2) • u‖ ≤ τ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg u]
    rw [← e] at this
    linarith
  · have e : D + x • (A - D) - C = -(cs - (1 - x) • ws) + ((1 - x) • q + (x / 2) • u) + -p := by
      simp only [hp', hq', hu', mid]; module
    have := norm_add₃_le (a := -(cs - (1 - x) • ws)) (b := (1 - x) • q + (x / 2) • u) (c := -p)
    have h0 := norm_add_le ((1 - x) • q) ((x / 2) • u)
    have h1 := hlt hq
    have h3 : ‖(x / 2) • u‖ ≤ τ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg u]
    rw [← e, norm_neg (cs - _)] at this
    linarith
  · have e : D + x • (A - D) - D = x • ((1 / 2 : ℝ) • u + -ws + -q) := by
      simp only [hq', hu', mid]; module
    have := norm_add₃_le (a := (1 / 2 : ℝ) • u) (b := -ws) (c := -q)
    rw [norm_neg ws] at this
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx0]
    have h1 : ‖(1 / 2 : ℝ) • u + -ws + -q‖ ≤ W + 2 * τ := by
      change _ ≤ _ + W + _ at this
      linarith
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • u + -ws + -q)]

/-- The linear dynamics of `(C, D)` relative to the midpoint of `AB`, with an adapted norm `N`, an
invariant set of ideal positions and a strict longest-edge margin. -/
structure Engine (d n : ℕ) where
  s : ℝ
  g : ℝ
  K : ℝ
  N : E d → E d → ℝ
  Ideal : ℝ → E d → E d → Prop
  cs : E d
  ws : E d
  hs : 1 / (n : ℝ) < s
  hg : 0 < g
  hK : 0 < K
  start : Ideal 1 cs ws
  ideal_step : ∀ {l c w}, Ideal l c w → Ideal (s * l) (-(1 / (n : ℝ)) • w) (c - (1 - 1 / (n : ℝ)) • w)
  m1 : ∀ {l c w}, 0 < l → Ideal l c w → ‖c‖ ≤ ‖w‖ - g * l
  m2 : ∀ {l c w}, 0 < l → Ideal l c w → ‖w - c‖ ≤ ‖w‖ - g * l
  m3 : ∀ {l c w}, 0 < l → Ideal l c w → ‖c - (1 - 1 / (n : ℝ)) • w‖ ≤ ‖w‖ - g * l
  m4 : ∀ {l c w}, 0 < l → Ideal l c w → g * l ≤ 1 / (n : ℝ) * ‖w‖
  N_add : ∀ c c' w w', N (c + c') (w + w') ≤ N c w + N c' w'
  N_step : ∀ c w, N (-(1 / (n : ℝ)) • w) (c - (1 - 1 / (n : ℝ)) • w) ≤ s * N c w
  N_c : ∀ c w, ‖c‖ ≤ K * N c w
  N_w : ∀ c w, ‖w‖ ≤ K * N c w
  N_le : ∀ c w, N c w ≤ K * (‖c‖ + ‖w‖)

namespace Engine

noncomputable def κ (e : Engine d n) : ℝ := e.K / (e.s - 1 / (n : ℝ))
noncomputable def η (e : Engine d n) : ℝ := min (e.g / (10 * e.K)) (e.κ * e.g / 10)

lemma κ_pos (e : Engine d n) : 0 < e.κ := div_pos e.hK (sub_pos.2 e.hs)
lemma η_pos (e : Engine d n) : 0 < e.η :=
  lt_min (div_pos e.hg (by linarith [e.hK])) (by have := e.κ_pos; have := e.hg; positivity)
lemma N_nonneg (e : Engine d n) (c w) : 0 ≤ e.N c w :=
  nonneg_of_mul_nonneg_right ((norm_nonneg c).trans (e.N_c c w)) e.hK

/-- closeness of `(A, B, C, D)` to the ideal position at scale `l` -/
def Near (e : Engine d n) (l : ℝ) (A B C D : E d) : Prop :=
  0 < l ∧ ∃ cs ws, e.Ideal l cs ws ∧
    e.N (C - mid A B - cs) (D - mid A B - ws) + e.κ * ‖A - B‖ ≤ e.η * l

lemma Near.symm {e : Engine d n} {l : ℝ} {A B C D : E d} (h : e.Near l A B C D) :
    e.Near l B A C D := by
  obtain ⟨hl, cs, ws, hI, hN⟩ := h
  exact ⟨hl, cs, ws, hI, by rwa [mid_comm, norm_sub_rev]⟩

lemma Near.metric {e : Engine d n} (hn : 2 ≤ n) {l : ℝ} {A B C D : E d} (h : e.Near l A B C D) :
    ∃ W τ : ℝ, 0 < τ ∧ e.g * l ≤ W - 2 * τ ∧ W - 2 * τ ≤ dist A D ∧ W - 2 * τ ≤ dist B D ∧
    dist A B ≤ W - 7 * τ ∧
    dist A C ≤ W - 7 * τ ∧ dist B C ≤ W - 7 * τ ∧ dist C D ≤ W - 7 * τ ∧
    dist (D + (1 / (n : ℝ)) • (A - D)) B ≤ W - 7 * τ ∧
    dist (D + (1 / (n : ℝ)) • (A - D)) C ≤ W - 7 * τ ∧
    dist (D + (1 / (n : ℝ)) • (A - D)) D ≤ W - 7 * τ := by
  obtain ⟨hl, cs, ws, hI, hN⟩ := h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hx : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  have hK := e.hK
  have hκ := e.κ_pos
  have hu0 : 0 ≤ e.κ * ‖A - B‖ := by positivity
  have hN1 : e.N (C - mid A B - cs) (D - mid A B - ws) ≤ e.g / (10 * e.K) * l := by
    have : e.η * l ≤ e.g / (10 * e.K) * l := mul_le_mul_of_nonneg_right (min_le_left _ _) hl.le
    linarith
  have hN2 : e.K * e.N (C - mid A B - cs) (D - mid A B - ws) ≤ e.g * l / 10 := by
    calc _ ≤ e.K * (e.g / (10 * e.K) * l) := mul_le_mul_of_nonneg_left hN1 hK.le
      _ = _ := by field_simp
  have hu : ‖A - B‖ ≤ e.g * l / 10 := by
    have h1 : e.η * l ≤ e.κ * e.g / 10 * l := mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le
    have h2 : e.κ * ‖A - B‖ ≤ e.κ * (e.g * l / 10) := by
      have := e.N_nonneg (C - mid A B - cs) (D - mid A B - ws)
      linarith
    exact le_of_mul_le_mul_left h2 hκ
  have hgl : 0 < e.g * l := mul_pos e.hg hl
  have m4 := e.m4 hl hI
  have hW : e.g * l ≤ ‖ws‖ / 2 := by nlinarith [norm_nonneg ws]
  refine ⟨‖ws‖, e.g * l / 10, by positivity, by linarith, ?_⟩
  exact LENSection.metric hx0 hx (by linarith) ((e.N_c _ _).trans hN2) ((e.N_w _ _).trans hN2) hu
    (e.m1 hl hI) (e.m2 hl hI) (e.m3 hl hI) m4

/-- The two cuts bring the face back to an ideal position at scale `s * l`. -/
lemma Near.next {e : Engine d n} {l : ℝ} {A B C D : E d} (h : e.Near l A B C D) :
    e.Near (e.s * l) (D + (1 / (n : ℝ)) • (A - D)) (B + (1 - 1 / (n : ℝ)) • (D - B))
      (B + (1 - 2 * (1 / (n : ℝ))) • (D - B)) C ∧
    ‖D + (1 / (n : ℝ)) • (A - D) - (B + (1 - 1 / (n : ℝ)) • (D - B))‖ = ‖A - B‖ / n := by
  obtain ⟨hl, cs, ws, hI, hN⟩ := h
  have hx0 : 0 ≤ 1 / (n : ℝ) := by positivity
  set x : ℝ := 1 / (n : ℝ) with hx
  have hs : 0 < e.s := hx0.trans_lt e.hs
  have hun : ‖D + x • (A - D) - (B + (1 - x) • (D - B))‖ = ‖A - B‖ / n := by
    have : D + x • (A - D) - (B + (1 - x) • (D - B)) = x • (A - B) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx0, hx]; ring
  refine ⟨⟨mul_pos hs hl, -x • ws, cs - (1 - x) • ws, e.ideal_step hI, ?_⟩, hun⟩
  rw [hun]
  set p := C - mid A B - cs with hp
  set q := D - mid A B - ws with hq
  set u := A - B with hu
  have e1 : B + (1 - 2 * x) • (D - B) - mid (D + x • (A - D)) (B + (1 - x) • (D - B)) - -x • ws =
      -x • q + -x • u := by
    simp only [hq, hu, mid]; module
  have e2 : C - mid (D + x • (A - D)) (B + (1 - x) • (D - B)) - (cs - (1 - x) • ws) =
      (p - (1 - x) • q) + 0 := by
    simp only [hp, hq, mid]; module
  rw [e1, e2]
  have h1 := e.N_add (-x • q) (-x • u) (p - (1 - x) • q) 0
  have h2 := e.N_step p q
  have h3 : e.N (-x • u) 0 ≤ e.K * ‖u‖ := by
    refine (e.N_le _ _).trans ?_
    rw [norm_zero, add_zero, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hx0]
    have hx1 : x ≤ 1 := by
      rw [hx]
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact (div_le_one (by exact_mod_cast h)).2 (by exact_mod_cast h)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hx1) e.hK.le
  have hκ : e.K + e.κ * x = e.s * e.κ := by
    have : e.s - x ≠ 0 := (sub_pos.2 e.hs).ne'
    have hk : e.κ * (e.s - x) = e.K := div_mul_cancel₀ _ this
    linarith
  have h4 : e.κ * (‖u‖ / n) = e.κ * x * ‖u‖ := by rw [hx]; ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left hN hs.le
  have h6 : e.K * ‖u‖ + e.κ * x * ‖u‖ = e.s * (e.κ * ‖u‖) := by rw [← add_mul, hκ]; ring
  calc _ ≤ e.s * e.N p q + e.K * ‖u‖ + e.κ * x * ‖u‖ := by linarith
    _ = e.s * (e.N p q + e.κ * ‖u‖) := by rw [add_assoc, h6]; ring
    _ ≤ e.s * (e.η * l) := h5
    _ = _ := by ring

end Engine

lemma divPt_rev {P Q : E d} {m m' : ℕ} (hn : n ≠ 0) (h : m + m' = n) :
    divPt n P Q m = divPt n Q P m' := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : (m : ℝ) / n = 1 - (m' : ℝ) / n := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn']; exact_mod_cast h
  simp only [divPt, this]; module

/-- The choice of child does not depend on the orientation of the cut edge. -/
lemma cut {𝒯 : ℕ → Set (Simp d)} {k : ℕ} {T : Simp d} {i j} (hij : i ≠ j)
    (h : (∀ m < n, child n T i j m ∈ 𝒯 k) ∨ (∀ m < n, child n T j i m ∈ 𝒯 k)) {m : ℕ} (hm : m < n) :
    ∃ S ∈ 𝒯 k, S i = divPt n (T i) (T j) m ∧ S j = divPt n (T i) (T j) (m + 1) ∧
      ∀ x, x ≠ i → x ≠ j → S x = T x := by
  rcases h with h | h
  · exact ⟨_, h m hm, child_i T hij m, child_j T i j m, fun x hi hj => child_other T hi hj m⟩
  · refine ⟨_, h (n - 1 - m) (by omega), ?_, ?_, fun x hi hj => child_other T hj hi _⟩
    · rw [child_j]; exact (divPt_rev (by omega) (by omega)).symm
    · rw [child_i T hij.symm]; exact (divPt_rev (by omega) (by omega)).symm

/-- the state of a simplex: four distinct vertices near an ideal position -/
def St (e : Engine d n) (l U : ℝ) (T : Simp d) : Prop :=
  ∃ a b c f : Fin (d + 1), a ≠ b ∧ a ≠ c ∧ a ≠ f ∧ b ≠ c ∧ b ≠ f ∧ c ≠ f ∧
    e.Near l (T a) (T b) (T c) (T f) ∧ ‖T a - T b‖ = U

lemma round_core (hn : 2 ≤ n) {𝒯 : ℕ → Set (Simp d)} (hP : Proc n 𝒯) (hS : Small 𝒯) (e : Engine d n)
    {l : ℝ} {A B C D : E d} (hN : e.Near l A B C D) {k : ℕ} {T : Simp d} (hT : T ∈ 𝒯 k)
    {a b c f : Fin (d + 1)} (ab : a ≠ b) (ac : a ≠ c) (af : a ≠ f) (bc : b ≠ c) (bf : b ≠ f)
    (cf : c ≠ f) (hA : T a = D + (1 / (n : ℝ)) • (A - D)) (hB : T b = B) (hC : T c = C)
    (hD : T f = D) : ∃ k', ∃ T' ∈ 𝒯 k', St e (e.s * l) (‖A - B‖ / n) T' := by
  obtain ⟨W, τ, hτ, hgl, -, d2, -, -, d5, d6, d7, d8, d9⟩ := hN.metric hn
  have hgl0 : 0 < e.g * l := mul_pos e.hg hN.1
  have hbf : T b ≠ T f := by
    rw [hB, hD]; intro h; rw [h, dist_self] at d2; linarith
  obtain ⟨k', T', hT', i, hi, j, hj, hl, hc⟩ :=
    wait (by omega) hP hS hT {a, b, c, f} (a := b) (b := f) (by simp) (by simp) hbf
  have tA : T' a = D + (1 / (n : ℝ)) • (A - D) := (hT' a (by simp)).trans hA
  have tB : T' b = B := (hT' b (by simp)).trans hB
  have tC : T' c = C := (hT' c (by simp)).trans hC
  have tD : T' f = D := (hT' f (by simp)).trans hD
  have hge : dist B D ≤ dist (T' i) (T' j) := by
    have := hl.2 b f; rwa [tB, tD] at this
  have hne := hl.1
  have c1 := dist_comm (D + (1 / (n : ℝ)) • (A - D)) B
  have c2 := dist_comm (D + (1 / (n : ℝ)) • (A - D)) C
  have c3 := dist_comm (D + (1 / (n : ℝ)) • (A - D)) D
  have c4 := dist_comm B C
  have c5 := dist_comm C D
  have hij : (i = b ∧ j = f) ∨ (i = f ∧ j = b) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
      | (exfalso; simp only [tA, tB, tC, tD] at hge; linarith)
  have hcut : (∀ m < n, child n T' b f m ∈ 𝒯 (k' + 1)) ∨
      (∀ m < n, child n T' f b m ∈ 𝒯 (k' + 1)) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hc
    · exact Or.inr hc
  obtain ⟨S, hS', s1, s2, s3⟩ := cut bf hcut (m := n - 2) (by omega)
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have c1 : ((n - 2 : ℕ) : ℝ) / n = 1 - 2 * (1 / (n : ℝ)) := by
    rw [Nat.cast_sub hn]; push_cast; field_simp
  have c2 : ((n - 2 + 1 : ℕ) : ℝ) / n = 1 - 1 / (n : ℝ) := by
    rw [show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega)]; push_cast; field_simp
  rw [divPt, c1, tB, tD] at s1
  rw [divPt, c2, tB, tD] at s2
  have s4 := (s3 a ab af).trans tA
  have s5 := (s3 c bc.symm cf).trans tC
  have hnext := hN.next
  refine ⟨k' + 1, S, hS', a, f, b, c, af, ab, ac, bf.symm, cf.symm, bc, ?_, ?_⟩
  · rw [s4, s2, s1, s5]; exact hnext.1
  · rw [s4, s2]; exact hnext.2

lemma round (hn : 2 ≤ n) {𝒯 : ℕ → Set (Simp d)} (hP : Proc n 𝒯) (hS : Small 𝒯) (e : Engine d n)
    {l U : ℝ} {k : ℕ} {T : Simp d} (hT : T ∈ 𝒯 k) (hSt : St e l U T) :
    ∃ k', ∃ T' ∈ 𝒯 k', St e (e.s * l) (U / n) T' := by
  obtain ⟨a, b, c, f, ab, ac, af, bc, bf, cf, hN, rfl⟩ := hSt
  obtain ⟨W, τ, hτ, hgl, d1, d2, d3, d4, d5, d6, -⟩ := hN.metric hn
  have hgl0 : 0 < e.g * l := mul_pos e.hg hN.1
  have hbf : T b ≠ T f := by
    intro h; rw [h, dist_self] at d2; linarith
  obtain ⟨k', T', hT', i, hi, j, hj, hl, hc⟩ :=
    wait (by omega) hP hS hT {a, b, c, f} (a := b) (b := f) (by simp) (by simp) hbf
  have tA : T' a = T a := hT' a (by simp)
  have tB : T' b = T b := hT' b (by simp)
  have tC : T' c = T c := hT' c (by simp)
  have tD : T' f = T f := hT' f (by simp)
  have hge : dist (T b) (T f) ≤ dist (T' i) (T' j) := by
    have := hl.2 b f; rwa [tB, tD] at this
  have hne := hl.1
  have c1 := dist_comm (T a) (T b)
  have c2 := dist_comm (T a) (T c)
  have c3 := dist_comm (T b) (T c)
  have c4 := dist_comm (T c) (T f)
  have hij : ((i = a ∧ j = f) ∨ (i = f ∧ j = a)) ∨ ((i = b ∧ j = f) ∨ (i = f ∧ j = b)) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | (exfalso; simp only [tA, tB, tC, tD] at hge; linarith)
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have last : ∀ X Y : E d, divPt n X Y (n - 1) = Y + (1 / (n : ℝ)) • (X - Y) := by
    intro X Y
    rw [divPt_rev (m' := 1) (by omega) (by omega), divPt]; norm_num
  rcases hij with hij | hij
  · have hcut : (∀ m < n, child n T' a f m ∈ 𝒯 (k' + 1)) ∨
        (∀ m < n, child n T' f a m ∈ 𝒯 (k' + 1)) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hc
      · exact Or.inr hc
    obtain ⟨S, hS', s1, s2, s3⟩ := cut af hcut (m := n - 1) (by omega)
    rw [last, tA, tD] at s1
    rw [Nat.sub_add_cancel (by omega), divPt_last (by omega), tD] at s2
    exact round_core hn hP hS e hN hS' ab ac af bc bf cf s1 ((s3 b ab.symm bf).trans tB)
      ((s3 c ac.symm cf).trans tC) s2
  · have hcut : (∀ m < n, child n T' b f m ∈ 𝒯 (k' + 1)) ∨
        (∀ m < n, child n T' f b m ∈ 𝒯 (k' + 1)) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hc
      · exact Or.inr hc
    obtain ⟨S, hS', s1, s2, s3⟩ := cut bf hcut (m := n - 1) (by omega)
    rw [last, tB, tD] at s1
    rw [Nat.sub_add_cancel (by omega), divPt_last (by omega), tD] at s2
    rw [norm_sub_rev]
    exact round_core hn hP hS e hN.symm hS' ab.symm bc bf ac af cf s1 ((s3 a ab af).trans tA)
      ((s3 c bc.symm cf).trans tC) s2

lemma engine_not_regular (hd : 1 ≤ d) (hn : 2 ≤ n) {𝒯 : ℕ → Set (Simp d)} (hP : Proc n 𝒯)
    (hS : Small 𝒯) (e : Engine d n) {l U : ℝ} {k : ℕ} {T : Simp d} (hT : T ∈ 𝒯 k)
    (hSt : St e l U T) : ¬ Regular 𝒯 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < e.s := (by positivity : (0 : ℝ) ≤ 1 / n).trans_lt e.hs
  have iter : ∀ r : ℕ, ∃ k', ∃ T' ∈ 𝒯 k', St e (e.s ^ r * l) (U / n ^ r) T' := by
    intro r
    induction r with
    | zero => exact ⟨k, T, hT, by simpa using hSt⟩
    | succ r ih =>
      obtain ⟨k', T', hT', hSt'⟩ := ih
      obtain ⟨k'', T'', hT'', hSt''⟩ := round hn hP hS e hT' hSt'
      exact ⟨k'', T'', hT'', by rwa [pow_succ', mul_assoc, pow_succ, ← div_div]⟩
  have hl : 0 < l := by obtain ⟨a, b, c, f, -, -, -, -, -, -, hN, -⟩ := hSt; exact hN.1
  have hU : 0 ≤ U := by obtain ⟨a, b, c, f, -, -, -, -, -, -, -, rfl⟩ := hSt; exact norm_nonneg _
  have hq : 1 / (n * e.s) < 1 := by
    rw [div_lt_one (by positivity)]
    have := e.hs
    rw [div_lt_iff₀ hn0] at this
    linarith
  refine not_regular_of hd fun ε hε => ?_
  have hgl : 0 < e.g * l := mul_pos e.hg hl
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < ε * (e.g * l) / (U + 1) by positivity) hq
  obtain ⟨k', T', hT', a, b, c, f, ab, ac, af, bc, bf, cf, hN, hu⟩ := iter r
  obtain ⟨W, τ, hτ, hW, d1, -⟩ := hN.metric hn
  have hD : e.g * (e.s ^ r * l) ≤ Metric.diam (body T') := (hW.trans d1).trans (dist_le_diam T' a f)
  have hDpos : 0 < e.g * (e.s ^ r * l) := mul_pos e.hg (mul_pos (pow_pos hs r) hl)
  -- the short vector
  have hshort : ‖T' a - T' b‖ ≤ ε * Metric.diam (body T') := by
    rw [hu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD hε.le)
    rw [div_pow, one_pow, mul_pow, lt_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)] at hr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨k', T', hT', hDpos.trans_le hD, ?_⟩
  -- one of the two labels is not `0`
  have comb : ∀ x y : Fin (d + 1), x ≠ y →
      ∑ i, (Pi.single x (1 : ℝ) - Pi.single y (1 : ℝ) : Fin (d + 1) → ℝ) i = 0 ∧
      ∑ i, (Pi.single x (1 : ℝ) - Pi.single y (1 : ℝ) : Fin (d + 1) → ℝ) i • T' i =
        T' x - T' y := by
    intro x y _
    constructor
    · simp [Finset.sum_sub_distrib]
    · simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]
  by_cases ha : a = 0
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 (fun h : b = 0 => ab (ha.trans h.symm))
    refine ⟨_, j, (comb b a ab.symm).1, ?_, ?_⟩
    · rw [hj]; simp [ab.symm]
    · rw [(comb b a ab.symm).2, norm_sub_rev]; exact hshort
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 ha
    refine ⟨_, j, (comb a b ab).1, ?_, ?_⟩
    · rw [hj]; simp [ab]
    · rw [(comb a b ab).2]; exact hshort

/-! ### Explicit nondegenerate simplices -/

/-- the vector with first three coordinates `u` and all others `0` -/
noncomputable def vec (r : ℕ) (u : Fin 3 → ℝ) : E (3 + r) :=
  WithLp.toLp 2 (Fin.addCases (motive := fun _ => ℝ) u fun _ => 0)

lemma vec_left (r : ℕ) (u : Fin 3 → ℝ) (i : Fin 3) : vec r u (Fin.castAdd r i) = u i := by
  simp [vec]

lemma vec_right (r : ℕ) (u : Fin 3 → ℝ) (j : Fin r) : vec r u (Fin.natAdd 3 j) = 0 := by
  simp [vec]

lemma vec_inner (r : ℕ) (u v : Fin 3 → ℝ) :
    inner ℝ (vec r u) (vec r v) = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp only [vec_left, vec_right, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, mul_zero,
    Finset.sum_const_zero, add_zero]
  ring

lemma vec_norm_sq (r : ℕ) (u : Fin 3 → ℝ) : ‖vec r u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec_inner]; ring

lemma vec_sub (r : ℕ) (u v : Fin 3 → ℝ) : vec r u - vec r v = vec r (u - v) := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [vec_left]
  · simp [vec_right]

/-- the simplex `conv{0, M₀, M₁, M₂, e₃, …, e_{d-1}}`, `d = 3 + r` -/
noncomputable def mkS (r : ℕ) (M : Fin 3 → Fin 3 → ℝ) : Simp (3 + r) :=
  Fin.cons 0 (Fin.addCases (motive := fun _ => E (3 + r)) (fun i => vec r (M i))
    fun j => EuclideanSpace.single (Fin.natAdd 3 j) 1)

/-- label of the vertex `M_i` -/
def lab (r : ℕ) (i : Fin 3) : Fin (3 + r + 1) := (Fin.castAdd r i).succ

lemma mkS_zero (r : ℕ) (M) : mkS r M 0 = 0 := rfl

lemma mkS_lab (r : ℕ) (M) (i : Fin 3) : mkS r M (lab r i) = vec r (M i) := by
  simp [mkS, lab]

lemma lab_inj (r : ℕ) : Injective (lab r) := fun i j h => by
  simpa [lab] using h

lemma lab_ne_zero (r : ℕ) (i) : lab r i ≠ 0 := Fin.succ_ne_zero _

lemma mkS_affInd (r : ℕ) (M : Fin 3 → Fin 3 → ℝ) (hM : (Matrix.of M).det ≠ 0) :
    AffineIndependent ℝ (mkS r M) := by
  rw [affInd_iff]
  intro w h1 h2
  rw [Fin.sum_univ_succ, Fin.sum_univ_add, mkS_zero, smul_zero, zero_add] at h2
  have e1 : ∀ i : Fin 3, mkS r M (Fin.castAdd r i).succ = vec r (M i) := mkS_lab r M
  have e2 : ∀ j : Fin r, mkS r M (Fin.natAdd 3 j).succ = EuclideanSpace.single (Fin.natAdd 3 j) 1 :=
    fun j => by simp [mkS]
  simp only [e1, e2] at h2
  have hr : ∀ j : Fin r, w (Fin.natAdd 3 j).succ = 0 := by
    intro j
    have := congrArg (fun v : E (3 + r) => v (Fin.natAdd 3 j)) h2
    simpa [vec_right, Pi.single_apply, Finset.sum_apply] using this
  have hl : ∀ i : Fin 3, w (Fin.castAdd r i).succ = 0 := by
    have hv : Matrix.vecMul (fun i : Fin 3 => w (Fin.castAdd r i).succ) (Matrix.of M) = 0 := by
      funext k
      have := congrArg (fun v : E (3 + r) => v (Fin.castAdd r k)) h2
      simp only [hr, zero_smul, Finset.sum_const_zero, add_zero] at this
      simpa [vec_left, Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM hv) i
  have hs : ∀ i : Fin (3 + r), w i.succ = 0 := fun i =>
    Fin.addCases (motive := fun i => w i.succ = 0) hl hr i
  have h0 : w 0 = 0 := by
    rw [Fin.sum_univ_succ] at h1; simpa [hs] using h1
  intro i
  exact Fin.cases h0 hs i

/-! ### The degeneration statement -/

/-- Whatever finite set of nondegenerate simplices containing `T` one starts from, and whatever
longest edges are chosen, both versions of the longest-edge `n`-section algorithm produce a family
(the maximal diameter tends to `0`) which is not regular. -/
def Degenerates (n : ℕ) (T : Simp d) : Prop :=
  ∀ 𝒯₀ : Set (Simp d), 𝒯₀.Finite → (∀ S ∈ 𝒯₀, AffineIndependent ℝ S) → T ∈ 𝒯₀ →
    (∀ σ : Rule d, Shrinks (classical n σ 𝒯₀) ∧ ¬ Regular (classical n σ 𝒯₀)) ∧
    (∀ 𝒯 : ℕ → Set (Simp d), 𝒯 0 = 𝒯₀ → (∀ k, ConfStep n (𝒯 k) (𝒯 (k + 1))) →
      Shrinks 𝒯 ∧ ¬ Regular 𝒯)

lemma degenerates_of (hn : 2 ≤ n) (T : Simp d)
    (h : ∀ 𝒯 : ℕ → Set (Simp d), Proc n 𝒯 → Small 𝒯 → T ∈ 𝒯 0 → ¬ Regular 𝒯) :
    Degenerates n T := by
  intro 𝒯₀ hf hA hT
  refine ⟨fun σ => ?_, fun 𝒯 h0 hs => ?_⟩
  · have hS := classical_small hn σ hf
    exact ⟨shrinks_of_small hS, h _ (classical_proc σ 𝒯₀) hS hT⟩
  · subst h0
    have hS := conf_small hn hs hf hA
    exact ⟨shrinks_of_small hS, h _ (conf_proc hs) hS hT⟩

/-- an engine gives an open set of degenerating simplices -/
theorem Engine.open_set {r : ℕ} (hn : 2 ≤ n) (e : Engine (3 + r) n)
    (hw : ∀ ε > 0, ∃ c w : Fin 3 → ℝ, c 2 = 0 ∧ w 2 = 0 ∧ c 0 * w 1 - c 1 * w 0 ≠ 0 ∧
      ‖vec r c - e.cs‖ ≤ ε ∧ ‖vec r w - e.ws‖ ≤ ε) :
    ∃ U : Set (Simp (3 + r)), IsOpen U ∧ U.Nonempty ∧
      ∀ T ∈ U, AffineIndependent ℝ T ∧ Degenerates n T := by
  have hK := e.hK
  have hκ := e.κ_pos
  have hη := e.η_pos
  set ρ : ℝ := e.η / (2 * e.K + e.κ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : e.K * (ρ + ρ) + e.κ * ρ = e.η := by rw [hρ]; field_simp; ring
  let m : Simp (3 + r) → E (3 + r) := fun T => mid (T (lab r 2)) (T 0)
  refine ⟨{T | AffineIndependent ℝ T} ∩ ({T | ‖T (lab r 0) - m T - e.cs‖ < ρ} ∩
    ({T | ‖T (lab r 1) - m T - e.ws‖ < ρ} ∩ {T | ‖T (lab r 2) - T 0‖ < ρ})), ?_, ?_, ?_⟩
  · refine isOpen_setOfPred_affineIndependent.inter (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
    all_goals
      refine isOpen_lt ?_ continuous_const
      try simp only [m, mid]
      fun_prop
  · obtain ⟨c, w, hc, hw', hdet, h1, h2⟩ := hw (ρ / 4) (by positivity)
    let M : Fin 3 → Fin 3 → ℝ := ![c, w, ![0, 0, ρ / 2]]
    have nA : ‖vec r ![0, 0, ρ / 2]‖ = ρ / 2 := by
      rw [← abs_of_nonneg (norm_nonneg (vec r _)), ← abs_of_pos (show 0 < ρ / 2 by positivity),
        ← sq_eq_sq_iff_abs_eq_abs, vec_norm_sq]
      simp
    have e0 : mkS r M (lab r 0) = vec r c := mkS_lab r M 0
    have e1 : mkS r M (lab r 1) = vec r w := mkS_lab r M 1
    have e2 : mkS r M (lab r 2) = vec r ![0, 0, ρ / 2] := mkS_lab r M 2
    have hm : ‖m (mkS r M)‖ = ρ / 4 := by
      simp only [m, mid, e2, mkS_zero, add_zero]
      rw [norm_half, nA]; ring
    refine ⟨mkS r M, mkS_affInd r M ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hc, hw']
      have : (c 0 * w 1 - c 1 * w 0) * (ρ / 2) ≠ 0 := mul_ne_zero hdet (by positivity)
      intro h0
      apply this
      linarith
    · simp only [mem_ofPred_eq, e0]
      have : vec r c - m (mkS r M) - e.cs = (vec r c - e.cs) - m (mkS r M) := by abel
      rw [this]
      have := norm_sub_le (vec r c - e.cs) (m (mkS r M))
      linarith
    · simp only [mem_ofPred_eq, e1]
      have : vec r w - m (mkS r M) - e.ws = (vec r w - e.ws) - m (mkS r M) := by abel
      rw [this]
      have := norm_sub_le (vec r w - e.ws) (m (mkS r M))
      linarith
    · simp only [mem_ofPred_eq, e2, mkS_zero, sub_zero, nA]
      linarith
  · rintro T ⟨hA, hc, hw', hu⟩
    refine ⟨hA, degenerates_of hn T fun 𝒯 hP hS hT => ?_⟩
    have l01 : lab r 0 ≠ lab r 1 := fun h => by simpa using lab_inj r h
    have l02 : lab r 0 ≠ lab r 2 := fun h => by simpa using lab_inj r h
    have l12 : lab r 1 ≠ lab r 2 := fun h => by simpa using lab_inj r h
    refine engine_not_regular (by omega) hn hP hS e (l := 1) hT
      ⟨lab r 2, 0, lab r 0, lab r 1, lab_ne_zero r 2, l02.symm, l12.symm, (lab_ne_zero r 0).symm,
        (lab_ne_zero r 1).symm, l01, ⟨one_pos, e.cs, e.ws, e.start, ?_⟩, rfl⟩
    simp only [mem_ofPred_eq, m] at hc hw' hu
    have h1 := e.N_le (T (lab r 0) - mid (T (lab r 2)) (T 0) - e.cs)
      (T (lab r 1) - mid (T (lab r 2)) (T 0) - e.ws)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hc.le hw'.le) hK.le
    have h3 := mul_le_mul_of_nonneg_left hu.le hκ.le
    linarith

/-! ### The engine for `n = 3, 4, 5` (elliptic base) -/

lemma norm_comb_sq (c w : E d) (p q : ℝ) :
    ‖p • c + q • w‖ ^ 2 = p ^ 2 * ‖c‖ ^ 2 + 2 * p * q * inner ℝ c w + q ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  ring

/-- adapted norm -/
noncomputable def NE (n : ℕ) (c w : E d) : ℝ :=
  ‖WithLp.toLp 2 (w - (((n : ℝ) - 1) / 2) • c,
    Real.sqrt (n - (((n : ℝ) - 1) / 2) ^ 2) • c)‖

lemma NE_sq (h3 : 3 ≤ n) (h5 : n ≤ 5) (c w : E d) :
    NE n c w ^ 2 = n * ‖c‖ ^ 2 - (n - 1) * inner ℝ c w + ‖w‖ ^ 2 := by
  have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have h5' : (n : ℝ) ≤ 5 := by exact_mod_cast h5
  have hδ : (0 : ℝ) ≤ n - (((n : ℝ) - 1) / 2) ^ 2 := by nlinarith
  rw [NE, WithLp.prod_norm_sq_eq_of_L2]
  have e1 : w - (((n : ℝ) - 1) / 2) • c = (-(((n : ℝ) - 1) / 2)) • c + (1 : ℝ) • w := by module
  change ‖w - (((n : ℝ) - 1) / 2) • c‖ ^ 2 +
    ‖Real.sqrt (n - (((n : ℝ) - 1) / 2) ^ 2) • c‖ ^ 2 = _
  rw [e1, norm_comb_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hδ]
  ring

/-- ideal positions: the shape-preserving base of `E_n` -/
def IE (n : ℕ) (l : ℝ) (c w : E d) : Prop :=
  ‖c‖ ^ 2 = l ^ 2 ∧ ‖w‖ ^ 2 = n * l ^ 2 ∧ inner ℝ c w = ((n : ℝ) - 1) / 2 * l ^ 2

lemma NE_nonneg (c w : E d) : 0 ≤ NE n c w := norm_nonneg _

lemma IE_margin (h3 : 3 ≤ n) {l : ℝ} (hl : 0 < l) {w v : E d} (hw : ‖w‖ ^ 2 = n * l ^ 2)
    (hv : ‖v‖ ^ 2 ≤ 2 * l ^ 2) : ‖v‖ ≤ ‖w‖ - 1 / 4 * l := by
  have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have h1 : 173 / 100 * l ≤ ‖w‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [hw]; nlinarith [sq_nonneg l]
  have h2 : ‖v‖ ≤ 145 / 100 * l := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg l]
  linarith

noncomputable def engineE (r : ℕ) (h3 : 3 ≤ n) (h5 : n ≤ 5) : Engine (3 + r) n := by
  have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have h5' : (n : ℝ) ≤ 5 := by exact_mod_cast h5
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ : (1 : ℝ) ≤ n - (((n : ℝ) - 1) / 2) ^ 2 := by nlinarith
  have hs2 : (1 / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt hn0.le, one_pow]
  refine
    { s := 1 / Real.sqrt n, g := 1 / 4, K := 4, N := NE n, Ideal := IE n
      cs := vec r ![1, 0, 0]
      ws := vec r ![((n : ℝ) - 1) / 2, Real.sqrt (n - (((n : ℝ) - 1) / 2) ^ 2), 0]
      hs := ?_, hg := by norm_num, hK := by norm_num, start := ?_, ideal_step := ?_, m1 := ?_
      m2 := ?_, m3 := ?_, m4 := ?_, N_add := ?_, N_step := ?_, N_c := ?_, N_w := ?_, N_le := ?_ }
  · refine one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hn0) ?_
    rw [Real.sqrt_lt' hn0]; nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [vec_norm_sq]; simp
    · rw [vec_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.sq_sqrt (by linarith)]; ring
    · rw [vec_inner]; simp
  · rintro l c w ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h2, mul_pow, hs2]; field_simp
    · have : c - (1 - 1 / (n : ℝ)) • w = (1 : ℝ) • c + (-(1 - 1 / (n : ℝ))) • w := by module
      rw [this, norm_comb_sq, h1, h2, h3, mul_pow, hs2]; field_simp; ring
    · rw [inner_sub_right, inner_smul_right, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm, h2, h3, mul_pow, hs2]
      simp only [conj_trivial]
      field_simp; ring
  · rintro l c w hl ⟨h1, h2, -⟩
    exact IE_margin h3 hl h2 (by rw [h1]; nlinarith [sq_nonneg l])
  · rintro l c w hl ⟨h1, h2, h4⟩
    refine IE_margin h3 hl h2 ?_
    rw [norm_sub_sq_real, real_inner_comm, h1, h2, h4]
    nlinarith [sq_nonneg l]
  · rintro l c w hl ⟨h1, h2, h4⟩
    refine IE_margin h3 hl h2 ?_
    have : c - (1 - 1 / (n : ℝ)) • w = (1 : ℝ) • c + (-(1 - 1 / (n : ℝ))) • w := by module
    rw [this, norm_comb_sq, h1, h2, h4]
    have : (1 : ℝ) ^ 2 * l ^ 2 + 2 * 1 * -(1 - 1 / (n : ℝ)) * (((n : ℝ) - 1) / 2 * l ^ 2) +
        (-(1 - 1 / (n : ℝ))) ^ 2 * (n * l ^ 2) = l ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg l]
  · rintro l c w hl ⟨-, h2, -⟩
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow (1 / (n : ℝ)), h2]
    have : (1 / (n : ℝ)) ^ 2 * (n * l ^ 2) = 1 / (n : ℝ) * l ^ 2 := by field_simp
    rw [this, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg l)
    rw [le_div_iff₀ hn0]; linarith
  · intro c c' w w'
    have := norm_add_le (WithLp.toLp 2 (w - (((n : ℝ) - 1) / 2) • c,
      Real.sqrt (n - (((n : ℝ) - 1) / 2) ^ 2) • c)) (WithLp.toLp 2 (w' - (((n : ℝ) - 1) / 2) • c',
      Real.sqrt (n - (((n : ℝ) - 1) / 2) ^ 2) • c'))
    refine le_trans (le_of_eq ?_) this
    have e1 : w + w' - (((n : ℝ) - 1) / 2) • (c + c') =
        (w - (((n : ℝ) - 1) / 2) • c) + (w' - (((n : ℝ) - 1) / 2) • c') := by module
    rw [NE, e1, smul_add]
    rfl
  · intro c w
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (NE_nonneg _ _)) |>.2
    rw [mul_pow, hs2, NE_sq h3 h5, NE_sq h3 h5]
    have : c - (1 - 1 / (n : ℝ)) • w = (1 : ℝ) • c + (-(1 - 1 / (n : ℝ))) • w := by module
    rw [inner_sub_right, inner_smul_right, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm c w, this, norm_comb_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]
    refine le_of_eq ?_
    field_simp; ring
  · intro c w
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by norm_num) (NE_nonneg _ _)) |>.2
    rw [mul_pow, NE_sq h3 h5]
    have h := norm_comb_sq c w (-(((n : ℝ) - 1) / 2)) 1
    have h0 := sq_nonneg ‖(-(((n : ℝ) - 1) / 2)) • c + (1 : ℝ) • w‖
    rw [h] at h0
    nlinarith [mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖c‖), sq_nonneg ‖c‖]
  · intro c w
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by norm_num) (NE_nonneg _ _)) |>.2
    rw [mul_pow, NE_sq h3 h5]
    -- `16 (n a - (n-1) b + e) - e = ‖√15 w - …c‖² + …`
    have h := norm_comb_sq c w (-(8 * ((n : ℝ) - 1) / 15)) 1
    have h0 := sq_nonneg ‖(-(8 * ((n : ℝ) - 1) / 15)) • c + (1 : ℝ) • w‖
    rw [h] at h0
    have h1 : (0 : ℝ) ≤ 16 * n - 15 * (8 * ((n : ℝ) - 1) / 15) ^ 2 := by nlinarith
    nlinarith [mul_nonneg h1 (sq_nonneg ‖c‖)]
  · intro c w
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [NE_sq h3 h5]
    have h1 : -(‖c‖ * ‖w‖) ≤ inner ℝ c w := by
      have := abs_real_inner_le_norm c w
      exact (abs_le.1 this).1
    have hc := norm_nonneg c
    have hw := norm_nonneg w
    nlinarith [mul_nonneg hc hw, mul_nonneg hc hc, mul_nonneg hw hw,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]

/-! ### The engine for `n ≥ 6` (rank-one attractor) -/

lemma exists_pq (hn : 6 ≤ n) : ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧ p + q = 1 - 1 / (n : ℝ) ∧
    p * q = 1 / (n : ℝ) := by
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Δ : ℝ := (n : ℝ) ^ 2 - 6 * n + 1 with hΔ
  have hΔ1 : 1 ≤ Δ := by nlinarith
  set s := Real.sqrt Δ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt (by linarith)
  have hslt : s < n - 1 := by
    refine abs_lt_of_sq_lt_sq' ?_ (by linarith) |>.2
    rw [hs2, hΔ]; nlinarith
  refine ⟨((n : ℝ) - 1 - s) / (2 * n), ((n : ℝ) - 1 + s) / (2 * n), ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith
  · field_simp; ring
  · have : ((n : ℝ) - 1 - s) / (2 * n) * (((n : ℝ) - 1 + s) / (2 * n)) =
        (((n : ℝ) - 1) ^ 2 - s ^ 2) / (4 * n ^ 2) := by field_simp; ring
    rw [this, hs2, hΔ]; field_simp; ring

noncomputable def engineH (r : ℕ) (hn : 6 ≤ n) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hsum : p + q = 1 - 1 / (n : ℝ)) (hprod : p * q = 1 / (n : ℝ)) : Engine (3 + r) n := by
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < 1 / (n : ℝ) := by positivity
  set x : ℝ := 1 / (n : ℝ) with hxdef
  have hd : 0 < q - p := by linarith
  have hxp : x ≤ p := by nlinarith
  have hx1 : x ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h6
  have hK : 0 < 2 + 1 / (q - p) := by positivity
  have hq0 : 0 < q := hp.trans hpq
  have comp : ∀ {a b : E (3 + r)} {α β : ℝ}, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      ‖(1 / (q - p)) • (α • a - β • b)‖ ≤ (2 + 1 / (q - p)) * (‖b‖ + ‖a‖) := by
    intro a b α β h1 h2 h3 h4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ‖α • a - β • b‖ ≤ ‖b‖ + ‖a‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
        abs_of_nonneg h3]
      nlinarith [norm_nonneg a, norm_nonneg b]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine
    { s := q, g := x, K := 2 + 1 / (q - p)
      N := fun c w => ‖c - q • w‖ + ‖c - p • w‖
      Ideal := fun l c w => c = p • w ∧ ‖w‖ = l
      cs := vec r ![p, 0, 0], ws := vec r ![1, 0, 0]
      hs := ?_, hg := hx, hK := hK, start := ?_, ideal_step := ?_, m1 := ?_
      m2 := ?_, m3 := ?_, m4 := ?_, N_add := ?_, N_step := ?_, N_c := ?_, N_w := ?_, N_le := ?_ }
  · rw [← hxdef, ← hprod]; nlinarith
  · constructor
    · ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [PiLp.smul_apply, vec_left]
        fin_cases i <;> simp
      · simp only [PiLp.smul_apply, vec_right, smul_zero]
    · rw [← abs_of_nonneg (norm_nonneg (vec r _)), ← abs_one, ← sq_eq_sq_iff_abs_eq_abs,
        vec_norm_sq]
      simp
  · rintro l c w ⟨rfl, rfl⟩
    rw [← hxdef]
    have : p • w - (1 - x) • w = (-q) • w := by rw [← hsum]; module
    rw [this]
    refine ⟨?_, ?_⟩
    · rw [smul_smul, ← hprod]; congr 1; ring
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hq0]
  · rintro l c w hl ⟨rfl, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    nlinarith [norm_nonneg w]
  · rintro l c w hl ⟨rfl, rfl⟩
    have : w - p • w = (1 - p) • w := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [norm_nonneg w]
  · rintro l c w hl ⟨rfl, rfl⟩
    rw [← hxdef]
    have : p • w - (1 - x) • w = (-q) • w := by rw [← hsum]; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hq0]
    nlinarith [norm_nonneg w]
  · rintro l c w hl ⟨rfl, rfl⟩
    exact le_rfl
  · intro c c' w w'
    have e1 : c + c' - q • (w + w') = (c - q • w) + (c' - q • w') := by module
    have e2 : c + c' - p • (w + w') = (c - p • w) + (c' - p • w') := by module
    simp only [e1, e2]
    linarith [norm_add_le (c - q • w) (c' - q • w'), norm_add_le (c - p • w) (c' - p • w')]
  · intro c w
    simp only [← hxdef]
    have e1 : -x • w - q • (c - (1 - x) • w) = (-q) • (c - q • w) := by
      rw [← hsum, ← hprod]; module
    have e2 : -x • w - p • (c - (1 - x) • w) = (-p) • (c - p • w) := by
      rw [← hsum, ← hprod]; module
    rw [e1, e2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
      abs_of_pos hq0, abs_of_pos hp]
    nlinarith [norm_nonneg (c - p • w)]
  · intro c w
    have : c = (1 / (q - p)) • (q • (c - p • w) - p • (c - q • w)) := by
      have e : q • (c - p • w) - p • (c - q • w) = (q - p) • c := by module
      rw [e, smul_smul, one_div_mul_cancel hd.ne', one_smul]
    calc ‖c‖ = ‖(1 / (q - p)) • (q • (c - p • w) - p • (c - q • w))‖ := by rw [← this]
      _ ≤ _ := comp hq0.le hq.le hp.le (by linarith)
  · intro c w
    have : w = (1 / (q - p)) • ((1 : ℝ) • (c - p • w) - (1 : ℝ) • (c - q • w)) := by
      have e : (1 : ℝ) • (c - p • w) - (1 : ℝ) • (c - q • w) = (q - p) • w := by module
      rw [e, smul_smul, one_div_mul_cancel hd.ne', one_smul]
    calc ‖w‖ = ‖(1 / (q - p)) • ((1 : ℝ) • (c - p • w) - (1 : ℝ) • (c - q • w))‖ := by rw [← this]
      _ ≤ _ := comp zero_le_one le_rfl zero_le_one le_rfl
  · intro c w
    have h1 := norm_sub_le c (q • w)
    have h2 := norm_sub_le c (p • w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq0] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h2
    have h3 : 0 < 1 / (q - p) := by positivity
    nlinarith [norm_nonneg c, norm_nonneg w, mul_nonneg h3.le (norm_nonneg c),
      mul_nonneg h3.le (norm_nonneg w)]

/-- **Longest-edge `n`-section, `n ≥ 3`.** In every dimension `d ≥ 3` there is a nonempty open set
of nondegenerate `d`-simplices from which both versions of the algorithm, with any choice of
longest edges, produce a family that is not regular. -/
theorem open_set_of_three_le (hd : 3 ≤ d) (hn : 3 ≤ n) :
    ∃ U : Set (Simp d), IsOpen U ∧ U.Nonempty ∧
      ∀ T ∈ U, AffineIndependent ℝ T ∧ Degenerates n T := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  rcases Nat.lt_or_ge n 6 with h | h
  · refine (engineE r hn (by omega)).open_set (by omega) fun ε hε => ?_
    refine ⟨![1, 0, 0], ![((n : ℝ) - 1) / 2, Real.sqrt (n - (((n : ℝ) - 1) / 2) ^ 2), 0], rfl, rfl,
      ?_, ?_, ?_⟩
    · have h3' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h5' : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
      have : 0 < Real.sqrt (n - (((n : ℝ) - 1) / 2) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      simpa using this.ne'
    · change ‖vec r ![1, 0, 0] - vec r ![1, 0, 0]‖ ≤ ε
      rw [sub_self, norm_zero]; exact hε.le
    · change ‖vec r _ - vec r _‖ ≤ ε
      rw [sub_self, norm_zero]; exact hε.le
  · obtain ⟨p, q, hp, hpq, hq, hsum, hprod⟩ := exists_pq h
    refine (engineH r h hp hpq hq hsum hprod).open_set (by omega) fun ε hε => ?_
    refine ⟨![p, ε, 0], ![1, 0, 0], rfl, rfl, ?_, ?_, ?_⟩
    · simpa using hε.ne'
    · change ‖vec r ![p, ε, 0] - vec r ![p, 0, 0]‖ ≤ ε
      refine abs_le_of_sq_le_sq' ?_ hε.le |>.2
      rw [vec_sub, vec_norm_sq]
      simp
    · change ‖vec r _ - vec r _‖ ≤ ε
      rw [sub_self, norm_zero]; exact hε.le

/-! ### Bisection (`n = 2`): the tie-free word of length 32

The word and the one-parameter family of tetrahedra are those of Adiprasito, Kalmanovich and
Solomon, arXiv:2609.08846, Theorem 1.2. `tabA`, `tabB` list the squared edge lengths
`α + τ β` (edges `01, 02, 03, 12, 13, 23`) after `k` bisections, multiplied by `4 ^ k`. -/

def word : List (Fin 4 × Fin 4) := [(0, 1), (2, 3), (3, 1), (2, 1), (1, 0), (2, 0), (0, 3), (3, 1), (1, 0), (2, 3), (3, 0), (1, 0), (0, 2), (1, 2), (2, 3), (0, 3), (3, 1), (2, 0), (0, 1), (2, 1), (1, 3), (2, 3), (3, 0), (1, 0), (0, 2), (3, 1), (1, 2), (0, 2), (2, 3), (0, 3), (3, 1), (1, 2)]

def tabA : List (List ℤ) := [
  [2048, 1024, 512, 512, 1024, 1024],
  [2048, 1024, 1024, 2048, 4096, 4096],
  [8192, 0, 4096, 8192, 16384, 4096],
  [32768, 0, 8192, 32768, 16384, 8192],
  [131072, 32768, 32768, 32768, 65536, 16384],
  [131072, 131072, 131072, 0, 65536, 65536],
  [524288, 131072, 524288, 131072, 262144, 262144],
  [1048576, 262144, 524288, 524288, 1048576, 1048576],
  [4194304, 1048576, 2097152, 2097152, 1048576, 2097152],
  [4194304, 4194304, 8388608, 2097152, 2097152, 8388608],
  [16777216, 16777216, 33554432, 0, 8388608, 8388608],
  [67108864, 67108864, 33554432, 0, 16777216, 16777216],
  [67108864, 268435456, 134217728, 67108864, 33554432, 67108864],
  [0, 268435456, 134217728, 268435456, 134217728, 268435456],
  [268435456, 1073741824, 536870912, 268435456, 536870912, 1073741824],
  [1073741824, 2147483648, 2147483648, 536870912, 2147483648, 1073741824],
  [4294967296, 4294967296, 2147483648, 2147483648, 8589934592, 4294967296],
  [17179869184, 17179869184, 4294967296, 8589934592, 8589934592, 4294967296],
  [68719476736, 17179869184, 17179869184, 34359738368, 34359738368, 0],
  [68719476736, 34359738368, 34359738368, 137438953472, 137438953472, 0],
  [274877906944, 68719476736, 137438953472, 137438953472, 549755813888, 137438953472],
  [274877906944, 274877906944, 549755813888, 0, 549755813888, 549755813888],
  [1099511627776, 1099511627776, 2199023255552, 549755813888, 2199023255552, 549755813888],
  [4398046511104, 4398046511104, 2199023255552, 2199023255552, 4398046511104, 1099511627776],
  [4398046511104, 17592186044416, 8796093022208, 8796093022208, 8796093022208, 4398046511104],
  [8796093022208, 17592186044416, 8796093022208, 35184372088832, 35184372088832, 17592186044416],
  [35184372088832, 70368744177664, 0, 140737488355328, 35184372088832, 70368744177664],
  [70368744177664, 281474976710656, 0, 140737488355328, 70368744177664, 281474976710656],
  [140737488355328, 281474976710656, 281474976710656, 562949953421312, 281474976710656, 1125899906842624],
  [562949953421312, 0, 1125899906842624, 562949953421312, 1125899906842624, 1125899906842624],
  [2251799813685248, 1125899906842624, 1125899906842624, 2251799813685248, 4503599627370496, 4503599627370496],
  [9007199254740992, 4503599627370496, 2251799813685248, 9007199254740992, 4503599627370496, 9007199254740992],
  [18014398509481984, 18014398509481984, 9007199254740992, 9007199254740992, 18014398509481984, 36028797018963968]]

def tabB : List (List ℤ) := [
  [4, 225, 36, 289, 64, 81],
  [4, 1024, 196, 1156, 256, 324],
  [16, 2116, 784, 2500, 1024, 324],
  [64, 8464, 576, 10000, 1024, 4624],
  [256, 7056, 2304, 10000, 4096, 1296],
  [256, 28224, 9216, 33856, 12544, 5184],
  [1024, 28224, 36864, 40000, 50176, 576],
  [65536, 20736, 36864, 160000, 200704, 2304],
  [262144, 82944, 4096, 640000, 200704, 123904],
  [262144, 331776, 16384, 1183744, 147456, 495616],
  [1048576, 200704, 65536, 2166784, 589824, 495616],
  [4194304, 802816, 65536, 8667136, 3211264, 1327104],
  [4194304, 3211264, 262144, 14745600, 2359296, 5308416],
  [34668544, 3211264, 7929856, 58982400, 9437184, 21233664],
  [16777216, 12845056, 31719424, 58982400, 2359296, 84934656],
  [67108864, 4194304, 126877696, 37748736, 9437184, 84934656],
  [26214400, 51380224, 126877696, 150994944, 37748736, 339738624],
  [104857600, 205520896, 268435456, 603979776, 37748736, 943718400],
  [419430400, 205520896, 1073741824, 1212153856, 150994944, 2218786816],
  [419430400, 2415919104, 2030043136, 4848615424, 603979776, 8875147264],
  [1677721600, 822083584, 8120172544, 4848615424, 2415919104, 14109638656],
  [17179869184, 3288334336, 32480690176, 35500589056, 2415919104, 56438554624],
  [68719476736, 15099494400, 129922760704, 19394461696, 9663676416, 56438554624],
  [274877906944, 60397977600, 129922760704, 77577846784, 26843545600, 13153337344],
  [274877906944, 241591910400, 519691042816, 1073741824, 38654705664, 52613349376],
  [310311387136, 241591910400, 903016873984, 4294967296, 154618822656, 210453397504],
  [1241245548544, 966367641600, 2272037699584, 17179869184, 154618822656, 274877906944],
  [4398046511104, 3865470566400, 9088150798336, 17179869184, 841813590016, 1099511627776],
  [4964982194176, 3865470566400, 16509854285824, 68719476736, 3367254360064, 4398046511104],
  [19859928776704, 36352603193344, 66039417143296, 2473901162496, 13469017440256, 4398046511104],
  [618475290624, 15461882265600, 66039417143296, 9895604649984, 53876069761024, 17592186044416],
  [2473901162496, 61847529062400, 79439715106816, 39582418599936, 53876069761024, 1099511627776],
  [89060441849856, 247390116249600, 317758860427264, 39582418599936, 70368744177664, 4398046511104]]


/-- entry of a list, `0` outside its range -/
def ent (l : List ℤ) : ℕ → ℤ := fun k => l.getD k 0

/-- squared edge `x y` of a row -/
def sq (l : List ℤ) (x y : Fin 4) : ℤ :=
  if x = y then 0
  else if x < y then ent l (x.val * (7 - x.val) / 2 + y.val - x.val - 1)
  else ent l (y.val * (7 - y.val) / 2 + x.val - y.val - 1)

def rowA (k : ℕ) (x y : Fin 4) : ℤ := sq (tabA.getD k []) x y
def rowB (k : ℕ) (x y : Fin 4) : ℤ := sq (tabB.getD k []) x y
def wrd (k : ℕ) : Fin 4 × Fin 4 := word.getD k (0, 0)

/-- four times the squared edges after vertex `i` is replaced by the midpoint of `i j` -/
def upd (a : Fin 4 → Fin 4 → ℤ) (i j x y : Fin 4) : ℤ :=
  if x = y then 0
  else if x = i then (if y = j then a i j else 2 * a i y + 2 * a j y - a i j)
  else if y = i then (if x = j then a i j else 2 * a i x + 2 * a j x - a i j)
  else 4 * a x y

lemma check_ne : ∀ k < 32, (wrd k).1 ≠ (wrd k).2 := by decide +kernel

lemma check_updA : ∀ k < 32, ∀ x y, rowA (k + 1) x y = upd (rowA k) (wrd k).1 (wrd k).2 x y := by
  decide +kernel

lemma check_updB : ∀ k < 32, ∀ x y, rowB (k + 1) x y = upd (rowB k) (wrd k).1 (wrd k).2 x y := by
  decide +kernel

/-- the prescribed edge is the unique longest one, for all `0 < τ ≤ 1` -/
lemma check_longest : ∀ k < 32, ∀ x y, (x = (wrd k).1 ∧ y = (wrd k).2) ∨
    (x = (wrd k).2 ∧ y = (wrd k).1) ∨
    (rowA k x y ≤ rowA k (wrd k).1 (wrd k).2 ∧
      rowA k x y + rowB k x y < rowA k (wrd k).1 (wrd k).2 + rowB k (wrd k).1 (wrd k).2) := by
  decide +kernel

lemma check_pos : ∀ k < 32, 0 < rowA k (wrd k).1 (wrd k).2 ∧ 0 ≤ rowB k (wrd k).1 (wrd k).2 := by
  decide +kernel

/-- the final relabelling -/
def pr : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma check_ret : ∀ x y, rowA 32 (pr x) (pr y) = 2 ^ 44 * rowA 0 x y ∧
    rowB 32 (pr x) (pr y) = 2 ^ 40 * rowB 0 x y := by decide +kernel

lemma sq_symm (l : List ℤ) (x y : Fin 4) : sq l x y = sq l y x := by
  unfold sq
  rcases lt_trichotomy x y with h | h | h
  · simp [h, h.ne, h.ne', h.not_gt]
  · simp [h]
  · simp [h, h.ne, h.ne', h.not_gt]

/-- four distinct vertices whose squared distances are `γ (α + τ β)` with row `k` of the table -/
def St2 (k : ℕ) (γ τ : ℝ) (T : Simp d) : Prop :=
  ∃ ρ : Fin 4 → Fin (d + 1), Injective ρ ∧
    ∀ x y, dist (T (ρ x)) (T (ρ y)) ^ 2 = γ * ((rowA k x y : ℝ) + τ * (rowB k x y : ℝ))

lemma mid_dist_sq (P Q V : E d) :
    dist ((1 / 2 : ℝ) • (P + Q)) V ^ 2 = dist P V ^ 2 / 2 + dist Q V ^ 2 / 2 - dist P Q ^ 2 / 4 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have e1 : (1 / 2 : ℝ) • (P + Q) - V = (1 / 2 : ℝ) • (P - V) + (1 / 2 : ℝ) • (Q - V) := by module
  have e2 : P - Q = (1 : ℝ) • (P - V) + (-1 : ℝ) • (Q - V) := by module
  rw [e1, e2, norm_comb_sq, norm_comb_sq]
  ring

lemma step2 {𝒯 : ℕ → Set (Simp d)} (hP : Proc 2 𝒯) (hS : Small 𝒯) {γ τ : ℝ} (hγ : 0 < γ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) {k : ℕ} (hk : k < 32) {m : ℕ} {T : Simp d} (hT : T ∈ 𝒯 m)
    (h : St2 k γ τ T) : ∃ m', ∃ T' ∈ 𝒯 m', St2 (k + 1) (γ / 4) τ T' := by
  obtain ⟨ρ, hρ, hd⟩ := h
  set i := (wrd k).1 with hi
  set j := (wrd k).2 with hj
  have hij : i ≠ j := check_ne k hk
  have hpos : 0 < dist (T (ρ i)) (T (ρ j)) ^ 2 := by
    rw [hd]
    obtain ⟨h1, h2⟩ := check_pos k hk
    have h1' : (0 : ℝ) < (rowA k i j : ℝ) := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ (rowB k i j : ℝ) := by exact_mod_cast h2
    positivity
  have hne : T (ρ i) ≠ T (ρ j) := by
    intro h; rw [h, dist_self] at hpos; norm_num at hpos
  obtain ⟨m', T', hT', i', ⟨x, rfl⟩, j', ⟨y, rfl⟩, hl, hc⟩ :=
    wait (by norm_num) hP hS hT (range ρ) (mem_range_self i) (mem_range_self j) hne
  have t : ∀ z, T' (ρ z) = T (ρ z) := fun z => hT' _ (mem_range_self z)
  have hge : dist (T (ρ i)) (T (ρ j)) ^ 2 ≤ dist (T (ρ x)) (T (ρ y)) ^ 2 := by
    have := hl.2 (ρ i) (ρ j)
    rw [t, t, t, t] at this
    gcongr
  have hxy : (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
    rcases check_longest k hk x y with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [hd, hd] at hge
      have h1' : (rowA k x y : ℝ) ≤ rowA k i j := by exact_mod_cast h1
      have h2' : (rowA k x y : ℝ) + rowB k x y < rowA k i j + rowB k i j := by exact_mod_cast h2
      have := le_of_mul_le_mul_left hge hγ
      nlinarith
  have hcut : (∀ q < 2, child 2 T' (ρ i) (ρ j) q ∈ 𝒯 (m' + 1)) ∨
      (∀ q < 2, child 2 T' (ρ j) (ρ i) q ∈ 𝒯 (m' + 1)) := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hc
    · exact Or.inr hc
  obtain ⟨S, hS', s1, s2, s3⟩ := cut (hρ.ne hij) hcut (m := 1) (by norm_num)
  have s1' : S (ρ i) = (1 / 2 : ℝ) • (T (ρ i) + T (ρ j)) := by
    rw [s1, divPt, t, t]; push_cast; module
  have s2' : S (ρ j) = T (ρ j) := by
    rw [s2, divPt_last (by norm_num), t]
  have s3' : ∀ z, z ≠ i → z ≠ j → S (ρ z) = T (ρ z) := fun z h1 h2 => by
    rw [s3 _ (hρ.ne h1) (hρ.ne h2), t]
  have s4 : ∀ z, z ≠ i → S (ρ z) = T (ρ z) := fun z h1 => by
    by_cases h2 : z = j
    · rw [h2, s2']
    · exact s3' z h1 h2
  have symA : ∀ u v, rowA k u v = rowA k v u := fun u v => sq_symm _ u v
  have symB : ∀ u v, rowB k u v = rowB k v u := fun u v => sq_symm _ u v
  have dd : ∀ u v, dist (T (ρ u)) (T (ρ v)) ^ 2 =
      γ * ((rowA k u v : ℝ) + τ * (rowB k u v : ℝ)) := hd
  -- distances from the new vertex
  have new : ∀ z, z ≠ i → dist (S (ρ i)) (S (ρ z)) ^ 2 =
      γ / 4 * ((upd (rowA k) i j i z : ℝ) + τ * (upd (rowB k) i j i z : ℝ)) := by
    intro z hz
    rw [s1', s4 z hz, mid_dist_sq, dd, dd, dd]
    by_cases hzj : z = j
    · subst hzj
      have z0 : rowA k j j = 0 := by simp [rowA, sq]
      have z1 : rowB k j j = 0 := by simp [rowB, sq]
      simp only [upd, hij, ite_true, ite_false, z0, z1]
      push_cast; ring
    · simp only [upd, hz.symm, hzj, ite_true, ite_false]
      push_cast; ring
  refine ⟨m' + 1, S, hS', ρ, hρ, fun u v => ?_⟩
  rw [check_updA k hk, check_updB k hk, ← hi, ← hj]
  have usym : ∀ a : Fin 4 → Fin 4 → ℤ, ∀ z, z ≠ i → upd a i j z i = upd a i j i z := by
    intro a z hz
    simp only [upd, hz, hz.symm, ite_true, ite_false]
  by_cases huv : u = v
  · subst huv
    simp [upd]
  · by_cases hu : u = i
    · subst hu
      exact new v (fun h => huv h.symm)
    · by_cases hv : v = i
      · subst hv
        rw [dist_comm, new u hu, usym _ _ hu, usym _ _ hu]
      · rw [s4 u hu, s4 v hv, dd]
        simp only [upd, huv, hu, hv, ite_false]
        push_cast; ring

lemma round2 {𝒯 : ℕ → Set (Simp d)} (hP : Proc 2 𝒯) (hS : Small 𝒯) {γ τ : ℝ} (hγ : 0 < γ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) {m : ℕ} {T : Simp d} (hT : T ∈ 𝒯 m) (h : St2 0 γ τ T) :
    ∃ γ' > 0, ∃ m', ∃ T' ∈ 𝒯 m', St2 0 γ' (τ / 16) T' := by
  have all : ∀ k ≤ 32, ∃ m', ∃ T' ∈ 𝒯 m', St2 k (γ / 4 ^ k) τ T' := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨m, T, hT, by simpa using h⟩
    | succ k ih =>
      intro hk
      obtain ⟨m', T', hT', hs⟩ := ih (by omega)
      obtain ⟨m'', T'', hT'', hs'⟩ := step2 hP hS (by positivity) hτ hτ1 (by omega) hT' hs
      exact ⟨m'', T'', hT'', by rwa [pow_succ, ← div_div]⟩
  obtain ⟨m', T', hT', ρ, hρ, hd⟩ := all 32 le_rfl
  refine ⟨γ / 4 ^ 32 * 2 ^ 44, by positivity, m', T', hT', ρ ∘ pr, hρ.comp (by decide), ?_⟩
  intro x y
  obtain ⟨h1, h2⟩ := check_ret x y
  simp only [comp_apply]
  rw [hd, h1, h2]
  push_cast
  ring

lemma st2_not_regular (hd : 1 ≤ d) {𝒯 : ℕ → Set (Simp d)} (hP : Proc 2 𝒯) (hS : Small 𝒯)
    {T : Simp d} (hT : T ∈ 𝒯 0) (h : St2 0 1 1 T) : ¬ Regular 𝒯 := by
  have iter : ∀ r : ℕ, ∃ γ > 0, ∃ m, ∃ T' ∈ 𝒯 m, St2 0 γ ((1 / 16 : ℝ) ^ r) T' := by
    intro r
    induction r with
    | zero => exact ⟨1, one_pos, 0, T, hT, by simpa using h⟩
    | succ r ih =>
      obtain ⟨γ, hγ, m, T', hT', hs⟩ := ih
      obtain ⟨γ', hγ', m', T'', hT'', hs'⟩ := round2 hP hS hγ (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hT' hs
      refine ⟨γ', hγ', m', T'', hT'', ?_⟩
      convert hs' using 1
      rw [pow_succ]; ring
  refine not_regular_of hd fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < ε ^ 2 by positivity)
    (show (1 / 16 : ℝ) < 1 by norm_num)
  obtain ⟨γ, hγ, m, T', hT', ρ, hρ, hdist⟩ := iter r
  set τ : ℝ := (1 / 16 : ℝ) ^ r with hτ
  have hτ0 : 0 < τ := by positivity
  have d01 := hdist 0 1
  have d02 := hdist 0 2
  have d03 := hdist 0 3
  have d12 := hdist 1 2
  have d13 := hdist 1 3
  have d23 := hdist 2 3
  have v : (rowA 0 0 1 = 2048 ∧ rowA 0 0 2 = 1024 ∧ rowA 0 0 3 = 512 ∧ rowA 0 1 2 = 512 ∧
      rowA 0 1 3 = 1024 ∧ rowA 0 2 3 = 1024) ∧ rowB 0 0 1 = 4 ∧ rowB 0 0 2 = 225 ∧
      rowB 0 0 3 = 36 ∧ rowB 0 1 2 = 289 ∧ rowB 0 1 3 = 64 ∧ rowB 0 2 3 = 81 := by decide +kernel
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4, b5, b6⟩ := v
  rw [a1, b1] at d01
  rw [a2, b2] at d02
  rw [a3, b3] at d03
  rw [a4, b4] at d12
  rw [a5, b5] at d13
  rw [a6, b6] at d23
  push_cast at d01 d02 d03 d12 d13 d23
  set D := Metric.diam (body T')
  have hD : dist (T' (ρ 0)) (T' (ρ 1)) ≤ D := dist_le_diam _ _ _
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hD2 : 2048 * γ ≤ D ^ 2 := by
    have : dist (T' (ρ 0)) (T' (ρ 1)) ^ 2 ≤ D ^ 2 := by gcongr
    nlinarith [mul_pos hγ hτ0]
  have hDpos : 0 < D := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hD2; nlinarith
  set z := T' (ρ 0) + T' (ρ 1) - T' (ρ 2) - T' (ρ 3) with hz
  have hz2 : ‖z‖ ^ 2 = 529 * γ * τ := by
    have key : ‖z‖ ^ 2 = dist (T' (ρ 0)) (T' (ρ 2)) ^ 2 + dist (T' (ρ 0)) (T' (ρ 3)) ^ 2 +
        dist (T' (ρ 1)) (T' (ρ 2)) ^ 2 + dist (T' (ρ 1)) (T' (ρ 3)) ^ 2 -
        dist (T' (ρ 0)) (T' (ρ 1)) ^ 2 - dist (T' (ρ 2)) (T' (ρ 3)) ^ 2 := by
      have e0 : z = ((T' (ρ 0) - T' (ρ 2)) + (T' (ρ 1) - T' (ρ 3))) := by rw [hz]; abel
      set p := T' (ρ 0) - T' (ρ 2) with hp
      set q := T' (ρ 1) - T' (ρ 3) with hq
      set s := T' (ρ 2) - T' (ρ 3) with hs
      have e1 : T' (ρ 0) - T' (ρ 3) = p + s := by rw [hp, hs]; abel
      have e2 : T' (ρ 1) - T' (ρ 2) = q - s := by rw [hq, hs]; abel
      have e3 : T' (ρ 0) - T' (ρ 1) = p + s - q := by rw [hp, hs, hq]; abel
      rw [e0]
      simp only [dist_eq_norm, ← hp, ← hq, ← hs, e1, e2, e3]
      rw [norm_sub_sq_real (p + s) q, norm_add_sq_real p s, norm_add_sq_real p q,
        norm_sub_sq_real q s, inner_add_left, real_inner_comm s q]
      ring
    rw [key, d01, d02, d03, d12, d13, d23]; ring
  have hshort : ‖z‖ ≤ ε * D := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hz2, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hD2 (sq_nonneg ε), mul_lt_mul_of_pos_left hr hγ]
  refine ⟨m, T', hT', hDpos, ?_⟩
  let l : Fin (d + 1) → ℝ :=
    Pi.single (ρ 0) 1 + Pi.single (ρ 1) 1 - Pi.single (ρ 2) 1 - Pi.single (ρ 3) 1
  have l0 : ∑ i, l i = 0 := by simp [l, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have lz : ∑ i, l i • T' i = z := by
    simp [l, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply,
      ite_smul, hz]
  have ne : ∀ {x y : Fin 4}, x ≠ y → ρ x ≠ ρ y := fun h => hρ.ne h
  by_cases h0 : ρ 0 = 0
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2
      (fun h : ρ 1 = 0 => ne (show (0 : Fin 4) ≠ 1 by decide) (h0.trans h.symm))
    refine ⟨l, j, l0, ?_, by rw [lz]; exact hshort⟩
    rw [hj]
    simp [l, ne (show (1 : Fin 4) ≠ 0 by decide),
      ne (show (1 : Fin 4) ≠ 2 by decide), ne (show (1 : Fin 4) ≠ 3 by decide)]
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h0
    refine ⟨l, j, l0, ?_, by rw [lz]; exact hshort⟩
    rw [hj]
    simp [l, ne (show (0 : Fin 4) ≠ 1 by decide),
      ne (show (0 : Fin 4) ≠ 2 by decide), ne (show (0 : Fin 4) ≠ 3 by decide)]

/-- **Longest-edge bisection.** In every dimension `d ≥ 3` there is a nondegenerate `d`-simplex
from which both versions of the algorithm, with any choice of longest edges, produce a family that
is not regular. -/
theorem exists_of_two (hd : 3 ≤ d) :
    ∃ T : Simp d, AffineIndependent ℝ T ∧ Degenerates 2 T := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  let M : Fin 3 → Fin 3 → ℝ :=
    ![![40, 8 * Real.sqrt 7, -2], ![32, 0, 15], ![8, 8 * Real.sqrt 7, 6]]
  refine ⟨mkS r M, mkS_affInd r M ?_, degenerates_of le_rfl _ fun 𝒯 hP hS hT => ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have : 0 < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
    nlinarith
  · refine st2_not_regular (by omega) hP hS hT ?_
    let ρ : Fin 4 → Fin (3 + r + 1) := Fin.cons 0 (lab r)
    have hρ : Injective ρ := by
      rw [Fin.cons_injective_iff]
      refine ⟨?_, lab_inj r⟩
      rintro ⟨i, hi⟩
      exact lab_ne_zero r i hi
    let P : Fin 4 → Fin 3 → ℝ := Fin.cons 0 M
    have hpt : ∀ x, mkS r M (ρ x) = vec r (P x) := by
      intro x
      refine Fin.cases ?_ (fun i => ?_) x
      · have : vec r (0 : Fin 3 → ℝ) = 0 := by
          have := vec_sub r 0 0
          rw [sub_self, sub_zero] at this
          exact this.symm
        simp only [ρ, P, Fin.cons_zero, mkS_zero, this]
      · simp only [ρ, P, Fin.cons_succ, mkS_lab]
    refine ⟨ρ, hρ, fun x y => ?_⟩
    rw [hpt, hpt, dist_eq_norm, vec_sub, vec_norm_sq]
    have v : ∀ x y, rowA 0 x y = (![![0, 2048, 1024, 512], ![2048, 0, 512, 1024],
        ![1024, 512, 0, 1024], ![512, 1024, 1024, 0]] : Fin 4 → Fin 4 → ℤ) x y ∧
        rowB 0 x y = (![![0, 4, 225, 36], ![4, 0, 289, 64], ![225, 289, 0, 81],
        ![36, 64, 81, 0]] : Fin 4 → Fin 4 → ℤ) x y := by decide +kernel
    rw [(v x y).1, (v x y).2]
    have p0 : P 0 = 0 := rfl
    have p1 : P 1 = ![40, 8 * Real.sqrt 7, -2] := rfl
    have p2 : P 2 = ![32, 0, 15] := rfl
    have p3 : P 3 = ![8, 8 * Real.sqrt 7, 6] := rfl
    fin_cases x <;> fin_cases y <;>
      simp [p0, p1, p2, p3, mul_pow, h7] <;> norm_num

/-- **Main theorem.** A negative answer to the regularity question in Problem 1 of Korotov, Plaza
and Suárez for every `n ≥ 2` and every dimension `d ≥ 3`, for the classical and the conforming
algorithm and for every way of choosing the longest edges. -/
theorem longest_edge_nsection_not_regular (hd : 3 ≤ d) (hn : 2 ≤ n) :
    ∃ T : Simp d, AffineIndependent ℝ T ∧ Degenerates n T := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact exists_of_two hd
  · obtain ⟨U, -, ⟨T, hT⟩, hU⟩ := open_set_of_three_le hd h
    exact ⟨T, hU T hT⟩

/-! ### Sanity checks: the definitions are not vacuous -/

lemma exists_longest (hd : 1 ≤ d) (T : Simp d) : ∃ i j, IsLongest T i j := by
  have hne : (Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) => p.1 ≠ p.2).Nonempty :=
    ⟨(0, Fin.last d), by simp [Fin.ext_iff]; omega⟩
  obtain ⟨⟨i, j⟩, hmem, hmax⟩ := Finset.exists_max_image _ (fun p => dist (T p.1) (T p.2)) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem hmax
  refine ⟨i, j, hmem, fun a b => ?_⟩
  by_cases hab : a = b
  · rw [hab, dist_self]; exact dist_nonneg
  · exact hmax (a, b) hab

/-- selection rules exist -/
theorem rule_nonempty (hd : 1 ≤ d) : Nonempty (Rule d) := by
  choose f g h using exists_longest hd
  exact ⟨⟨fun _ T => (f T, g T), fun _ T => h T⟩⟩

/-- runs of the conforming algorithm exist -/
theorem conf_run_exists (hd : 1 ≤ d) (hn : 2 ≤ n) (𝒯₀ : Set (Simp d)) (hf : 𝒯₀.Finite)
    (hne : 𝒯₀.Nonempty) (hA : ∀ S ∈ 𝒯₀, AffineIndependent ℝ S) :
    ∃ 𝒯 : ℕ → Set (Simp d), 𝒯 0 = 𝒯₀ ∧ ∀ k, ConfStep n (𝒯 k) (𝒯 (k + 1)) := by
  let X := {𝒮 : Set (Simp d) // 𝒮.Finite ∧ 𝒮.Nonempty ∧ ∀ S ∈ 𝒮, AffineIndependent ℝ S}
  have next : ∀ 𝒮 : X, ∃ 𝒮' : X, ConfStep n 𝒮.1 𝒮'.1 := by
    rintro ⟨𝒮, h1, h2, h3⟩
    have step : ∃ 𝒮', ConfStep n 𝒮 𝒮' ∧ 𝒮'.Finite ∧ 𝒮'.Nonempty := by
      choose f g hfg using exists_longest (d := d) hd
      obtain ⟨T, hT, hmax⟩ := exists_max_image 𝒮 (fun T => dist (T (f T)) (T (g T))) h1 h2
      have inj := (h3 T hT).injective
      refine ⟨_, ⟨T (f T), T (g T), fun h => (hfg T).1 (inj h),
        ⟨T, hT, mem_range_self _, mem_range_self _⟩,
        fun S hS a b => ((hfg S).2 a b).trans (hmax S hS), rfl⟩, ?_, ?_⟩
      · refine (h1.subset (show {S | S ∈ 𝒮 ∧ ¬ (T (f T) ∈ range S ∧ T (g T) ∈ range S)} ⊆ 𝒮 from
          fun S hS => hS.1)).union ?_
        refine (h1.biUnion (t := fun T => ⋃ p : Fin (d + 1) × Fin (d + 1), ⋃ m : Fin n,
          {child n T p.1 p.2 m}) fun T _ => finite_iUnion fun p => finite_iUnion fun m =>
            finite_singleton _).subset ?_
        rintro S ⟨T', hT', i, j, -, -, m, hm, rfl⟩
        simp only [mem_iUnion, mem_singleton_iff]
        exact ⟨T', hT', (i, j), ⟨m, hm⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨T, hT, _, _, rfl, rfl, 0, by omega, rfl⟩⟩
    obtain ⟨𝒮', hs, hfin, hne'⟩ := step
    exact ⟨⟨𝒮', hfin, hne', conf_step_affInd hn hs h3⟩, hs⟩
  choose nx hnx using next
  let run : ℕ → X := fun k => Nat.rec ⟨𝒯₀, hf, hne, hA⟩ (fun _ 𝒮 => nx 𝒮) k
  exact ⟨fun k => (run k).1, rfl, fun k => hnx (run k)⟩


lemma mem_body (T : Simp d) (x : E d) :
    x ∈ body T ↔ ∃ w : Fin (d + 1) → ℝ, (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 ∧ ∑ l, w l • T l = x := by
  constructor
  · intro hx
    have hsub : body T ⊆ {x | ∃ w : Fin (d + 1) → ℝ, (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 ∧
        ∑ l, w l • T l = x} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨k, rfl⟩
        refine ⟨Pi.single k 1, fun l => ?_, by simp, by simp [Pi.single_apply, ite_smul]⟩
        by_cases h : l = k <;> simp [h]
      · rintro x ⟨w, h1, h2, rfl⟩ y ⟨v, h3, h4, rfl⟩ a b ha hb hab
        refine ⟨fun l => a * w l + b * v l, fun l => ?_, ?_, ?_⟩
        · have := h1 l; have := h3 l; positivity
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h4]; linarith
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    exact hsub hx
  · rintro ⟨w, h1, h2, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun l _ => h1 l) h2
      fun l _ => subset_convexHull ℝ _ (mem_range_self l)

/-- the children cover the parent, and lie in it -/
theorem iUnion_child (hn : 1 ≤ n) (T : Simp d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⋃ m : Fin n, body (child n T i j m) = body T := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine Subset.antisymm (iUnion_subset fun m => ?_) fun x hx => ?_
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    have pt : ∀ m' : ℕ, m' ≤ n → divPt n (T i) (T j) m' ∈ body T := by
      intro m' hm'
      have h1 : (m' : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hm')
      have e : divPt n (T i) (T j) m' = (1 - (m' : ℝ) / n) • T i + ((m' : ℝ) / n) • T j := by
        simp only [divPt]; module
      rw [e]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self i))
        (subset_convexHull ℝ _ (mem_range_self j)) (by linarith) (by positivity) (by ring)
    rintro _ ⟨k, rfl⟩
    by_cases ki : k = i
    · rw [ki, child_i T hij]; exact pt _ m.2.le
    · by_cases kj : k = j
      · rw [kj, child_j]; exact pt _ m.2
      · rw [child_other T ki kj]; exact subset_convexHull ℝ _ (mem_range_self k)
  · obtain ⟨w, h0, h1, rfl⟩ := (mem_body T x).1 hx
    set s := w i + w j with hs
    have hs0 : 0 ≤ s := add_nonneg (h0 i) (h0 j)
    obtain ⟨m, hm1, hm2⟩ : ∃ m : Fin n, (m : ℝ) * s ≤ n * w j ∧ n * w j ≤ ((m : ℝ) + 1) * s := by
      rcases hs0.eq_or_lt with h | h
      · have hj : w j = 0 := by have := h0 i; have := h0 j; linarith
        exact ⟨⟨0, hn⟩, by simp [← h, hj], by simp [← h, hj]⟩
      · have hq : 0 ≤ n * w j / s := div_nonneg (mul_nonneg hn0.le (h0 j)) hs0
        rcases Nat.lt_or_ge ⌊n * w j / s⌋₊ n with hf | hf
        · refine ⟨⟨_, hf⟩, ?_, ?_⟩
          · have := Nat.floor_le hq; rwa [le_div_iff₀ h] at this
          · have := (Nat.lt_floor_add_one (n * w j / s)).le; rwa [div_le_iff₀ h] at this
        · refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
          · have := (Nat.cast_le (α := ℝ).2 hf).trans (Nat.floor_le hq)
            rw [le_div_iff₀ h] at this
            refine le_trans (mul_le_mul_of_nonneg_right ?_ hs0) this
            exact_mod_cast Nat.sub_le n 1
          · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub hn]; push_cast; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (by have := h0 i; linarith) hn0.le
    refine mem_iUnion.2 ⟨m, (mem_body _ _).2 ?_⟩
    let u : Fin (d + 1) → ℝ := fun l => w l +
      (if l = i then (((m : ℝ) + 1) * s - n * w j) - w i else 0) +
      (if l = j then (n * w j - (m : ℝ) * s) - w j else 0)
    have ui : u i = ((m : ℝ) + 1) * s - n * w j := by simp [u, hij]
    have uj : u j = n * w j - (m : ℝ) * s := by simp [u, hij.symm]
    refine ⟨u, fun l => ?_, ?_, ?_⟩
    · by_cases li : l = i
      · rw [li, ui]; linarith
      · by_cases lj : l = j
        · rw [lj, uj]; linarith
        · simpa [u, li, lj] using h0 l
    · simp only [u, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1]
      rw [hs]; ring
    · have : ∀ l, u l • child n T i j m l = w l • T l +
          ((if l = i then u i • divPt n (T i) (T j) m - w i • T i else 0) +
          (if l = j then u j • divPt n (T i) (T j) (m + 1) - w j • T j else 0)) := by
        intro l
        by_cases li : l = i
        · subst li; simp only [ite_true, hij, ite_false, child_i T hij]; module
        · by_cases lj : l = j
          · subst lj; simp only [ite_true, li, ite_false, child_j]; module
          · simp only [li, lj, ite_false, child_other T li lj]
            simp [u, li, lj]
      rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, divPt, ui, uj]
      have e1 : (((m : ℝ) + 1) * s - n * w j) * (1 - (m : ℝ) / n) +
          (n * w j - (m : ℝ) * s) * (1 - ((m : ℕ) + 1 : ℕ) / n) = w i := by
        rw [hs]; push_cast; field_simp; ring
      have e2 : (((m : ℝ) + 1) * s - n * w j) * ((m : ℝ) / n) +
          (n * w j - (m : ℝ) * s) * (((m : ℕ) + 1 : ℕ) / n) = w j := by
        rw [hs]; push_cast; field_simp; ring
      rw [← sub_eq_zero]
      have : (∑ l, w l • T l) + ((((m : ℝ) + 1) * s - n * w j) • (T i + ((m : ℝ) / n) • (T j - T i))
          - w i • T i + ((n * w j - (m : ℝ) * s) • (T i + ((((m : ℕ) + 1 : ℕ) : ℝ) / n) • (T j - T i))
          - w j • T j)) - ∑ l, w l • T l =
          ((((m : ℝ) + 1) * s - n * w j) * (1 - (m : ℝ) / n) +
          (n * w j - (m : ℝ) * s) * (1 - ((m : ℕ) + 1 : ℕ) / n) - w i) • T i +
          ((((m : ℝ) + 1) * s - n * w j) * ((m : ℝ) / n) +
          (n * w j - (m : ℝ) * s) * (((m : ℕ) + 1 : ℕ) / n) - w j) • T j := by module
      rw [this, e1, e2, sub_self, sub_self, zero_smul, zero_smul, add_zero]

lemma body_comp (T : Simp d) (π : Equiv.Perm (Fin (d + 1))) : body (T ∘ π) = body T := by
  rw [body, body, range_comp, π.surjective.range_eq, image_univ]

/-- each child has `1/n` of the volume of its parent (so the children do not overlap) -/
theorem vol_child (hd : 2 ≤ d) (hn : 1 ≤ n) (T : Simp d) {i j : Fin (d + 1)} (hij : i ≠ j)
    (m : ℕ) : MeasureTheory.volume.real (body (child n T i j m)) =
      MeasureTheory.volume.real (body T) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- first the case that the cut edge avoids the label `0`
  have main : ∀ (T : Simp d) (a c : Fin d), a ≠ c →
      MeasureTheory.volume.real (body (child n T a.succ c.succ m)) =
        MeasureTheory.volume.real (body T) / n := by
    intro T a c hac
    set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb
    set v : Fin d → E d := fun l => T l.succ - T 0 with hv
    set x : ℝ := (m : ℝ) / n with hx
    set y : ℝ := ((m + 1 : ℕ) : ℝ) / n with hy
    have hxy : y - x = 1 / n := by rw [hx, hy]; push_cast; ring
    have hne : a.succ ≠ c.succ := fun h => hac (Fin.succ_injective _ h)
    have edges : (fun l : Fin d => child n T a.succ c.succ m l.succ - child n T a.succ c.succ m 0) =
        update (update v a ((1 - x) • v a + x • v c)) c ((1 - y) • v a + y • v c) := by
      funext l
      rw [child_other T (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero c).symm]
      by_cases lc : l = c
      · subst lc
        rw [update_self, child_j, divPt, ← hy]; simp only [hv]; module
      · rw [update_of_ne lc]
        by_cases la : l = a
        · subst la
          rw [update_self, child_i T hne, divPt, ← hx]; simp only [hv]; module
        · rw [update_of_ne la, child_other T (fun h => la (Fin.succ_injective _ h))
            (fun h => lc (Fin.succ_injective _ h))]
    have swap : b.det (update (update v c (v a)) a (v c)) = -b.det v := by
      have := b.det.map_swap v hac
      rw [← this]
      congr 1
      funext l
      by_cases la : l = a
      · subst la; simp
      · by_cases lc : l = c
        · subst lc; simp [la]
        · simp [la, lc, Equiv.swap_apply_of_ne_of_ne]
    have e1 : b.det (update (update v a ((1 - x) • v a + x • v c)) c (v a)) = -(x * b.det v) := by
      rw [update_comm hac, b.det.map_update_add, b.det.map_update_smul, b.det.map_update_smul, swap]
      have : b.det (update (update v c (v a)) a (v a)) = 0 :=
        b.det.map_eq_zero_of_eq _ (i := a) (j := c) (by simp [hac.symm]) hac
      rw [this]; simp
    have e2 : b.det (update (update v a ((1 - x) • v a + x • v c)) c (v c)) =
        (1 - x) * b.det v := by
      rw [update_comm hac, update_eq_self, b.det.map_update_add, b.det.map_update_smul,
        b.det.map_update_smul, update_eq_self, b.det.map_update_self v hac]
      simp
    have e3 : b.det (update (update v a ((1 - x) • v a + x • v c)) c ((1 - y) • v a + y • v c)) =
        (1 / n) * b.det v := by
      rw [b.det.map_update_add, b.det.map_update_smul, b.det.map_update_smul, e1, e2, ← hxy]
      simp only [smul_eq_mul]; ring
    have e4 := vol_eq (child n T a.succ c.succ m)
    rw [edges, ← hb, e3, abs_mul, abs_of_pos (by positivity)] at e4
    rw [e4, vol_eq T]
    ring
  -- relabel so that the label `0` is not on the cut edge
  obtain ⟨z, hzi, hzj⟩ : ∃ z : Fin (d + 1), z ≠ i ∧ z ≠ j := by
    have : ({i, j} : Finset (Fin (d + 1))).card < Fintype.card (Fin (d + 1)) := by
      rw [Fintype.card_fin]; exact (Finset.card_le_two).trans_lt (by omega)
    obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({i, j} : Finset (Fin (d + 1)))) (t := Finset.univ) (by simpa using this)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.2⟩
  let π : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 z
  have hi : π i ≠ 0 := fun h => hzi (by
    have : i = π 0 := by rw [← h]; simp [π]
    rw [this]; simp [π])
  have hj : π j ≠ 0 := fun h => hzj (by
    have : j = π 0 := by rw [← h]; simp [π]
    rw [this]; simp [π])
  obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 hi
  obtain ⟨c, hc⟩ := Fin.exists_succ_eq.2 hj
  have hac : a ≠ c := by
    rintro rfl
    exact hij (π.injective (ha.symm.trans hc))
  have hππ : ∀ l, π (π l) = l := fun l => by simp [π]
  have e : child n (T ∘ π) a.succ c.succ m = child n T i j m ∘ π := by
    funext l
    have hTa : (T ∘ π) a.succ = T i := by rw [ha, comp_apply, hππ]
    have hTc : (T ∘ π) c.succ = T j := by rw [hc, comp_apply, hππ]
    by_cases la : l = a.succ
    · rw [la, child_i _ (fun h => hac (Fin.succ_injective _ h)), hTa, hTc, comp_apply, ha, hππ,
        child_i T hij]
    · by_cases lc : l = c.succ
      · rw [lc, child_j, hTa, hTc, comp_apply, hc, hππ, child_j]
      · rw [child_other _ la lc, comp_apply, comp_apply, child_other T]
        · intro h; exact la (by rw [ha, ← h, hππ])
        · intro h; exact lc (by rw [hc, ← h, hππ])
  have := main (T ∘ π) a c hac
  rwa [e, body_comp, body_comp] at this

lemma vol_pos {T : Simp d} (hT : AffineIndependent ℝ T) :
    0 < MeasureTheory.volume.real (body T) := by
  have hspan : affineSpan ℝ (range T) = ⊤ :=
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  have hint : (interior (body T)).Nonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan
  rw [MeasureTheory.measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨MeasureTheory.Measure.measure_pos_of_nonempty_interior _ hint, ?_⟩
  exact ((isBounded_convexHull.2 (finite_range T).isBounded).measure_lt_top)

/-- Every descendant is nondegenerate, and the similarity-invariant quality `meas_d S / (diam S)^d`
takes infinitely many values: there are infinitely many similarity classes. -/
theorem infinitely_many_shapes (hd : 1 ≤ d) {𝒯 : ℕ → Set (Simp d)}
    (hA : ∀ k, ∀ T ∈ 𝒯 k, AffineIndependent ℝ T) (hr : ¬ Regular 𝒯) :
    {x : ℝ | ∃ k, ∃ T ∈ 𝒯 k,
      x = MeasureTheory.volume.real (body T) / Metric.diam (body T) ^ d}.Infinite := by
  intro hfin
  apply hr
  have hdiam : ∀ {T : Simp d}, AffineIndependent ℝ T → 0 < Metric.diam (body T) := by
    intro T hT
    have h01 : T 0 ≠ T (Fin.last d) := fun h => by
      have := hT.injective h
      simp [Fin.ext_iff] at this; omega
    exact (dist_pos.2 h01).trans_le (dist_le_diam T _ _)
  have hpos : ∀ x ∈ {x : ℝ | ∃ k, ∃ T ∈ 𝒯 k,
      x = MeasureTheory.volume.real (body T) / Metric.diam (body T) ^ d}, 0 < x := by
    rintro x ⟨k, T, hT, rfl⟩
    exact div_pos (vol_pos (hA k T hT)) (pow_pos (hdiam (hA k T hT)) _)
  obtain ⟨C, hC, hmin⟩ : ∃ C > 0, ∀ x ∈ {x : ℝ | ∃ k, ∃ T ∈ 𝒯 k,
      x = MeasureTheory.volume.real (body T) / Metric.diam (body T) ^ d}, C ≤ x := by
    rcases eq_empty_or_nonempty {x : ℝ | ∃ k, ∃ T ∈ 𝒯 k,
      x = MeasureTheory.volume.real (body T) / Metric.diam (body T) ^ d} with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact absurd hx (notMem_empty x)⟩
    · obtain ⟨C, hC, hmin⟩ := exists_min_image _ id hfin h
      exact ⟨C, hpos C hC, hmin⟩
  refine ⟨C, hC, fun k T hT => ?_⟩
  have := hmin _ ⟨k, T, hT, rfl⟩
  rwa [le_div_iff₀ (pow_pos (hdiam (hA k T hT)) _)] at this

/-- On Problem 2: for every `n ≥ 2` and `d ≥ 3` there are simplices for which no finite estimate of
the number of similarity classes exists, for either algorithm and any choice of longest edges. -/
theorem similarity_classes_infinite (hd : 3 ≤ d) (hn : 2 ≤ n) :
    ∃ T : Simp d, AffineIndependent ℝ T ∧
      (∀ σ : Rule d, {x : ℝ | ∃ k, ∃ S ∈ classical n σ {T} k,
        x = MeasureTheory.volume.real (body S) / Metric.diam (body S) ^ d}.Infinite) ∧
      (∀ 𝒯 : ℕ → Set (Simp d), 𝒯 0 = {T} → (∀ k, ConfStep n (𝒯 k) (𝒯 (k + 1))) →
        {x : ℝ | ∃ k, ∃ S ∈ 𝒯 k,
          x = MeasureTheory.volume.real (body S) / Metric.diam (body S) ^ d}.Infinite) := by
  obtain ⟨T, hT, hdeg⟩ := longest_edge_nsection_not_regular (n := n) hd hn
  have hA : ∀ S ∈ ({T} : Set (Simp d)), AffineIndependent ℝ S := by
    rintro S rfl; exact hT
  have h := hdeg {T} (finite_singleton T) hA rfl
  refine ⟨T, hT, fun σ => ?_, fun 𝒯 h0 hs => ?_⟩
  · refine infinitely_many_shapes (by omega) ?_ (h.1 σ).2
    intro k
    induction k with
    | zero => exact hA
    | succ k ih =>
      rintro S ⟨S', hS', m, -, rfl⟩
      exact child_affInd hn (ih S' hS') (σ.longest k S').1 m
  · refine infinitely_many_shapes (by omega) ?_ (h.2 𝒯 h0 hs).2
    exact conf_affInd hn hs (by rw [h0]; exact hA)

end LENSection
