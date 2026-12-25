import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic

open Set Metric

namespace MultivaluedQuasiContraction

abbrev Point := Fin 6

def distances : Array (Array ℕ) := #[
  #[0, 14, 30, 15, 23, 30],
  #[14, 0, 16, 29, 29, 24],
  #[30, 16, 0, 19, 18, 30],
  #[15, 29, 19, 0, 30, 18],
  #[23, 29, 18, 30, 0, 12],
  #[30, 24, 30, 18, 12, 0]]

def d (i j : Point) : ℕ := (distances[i.val]!)[j.val]!

def image (i : Point) : List Point :=
  #[[1, 5], [2, 4], [3, 5], [0, 4], [0, 3], [1, 2]][i.val]!

def values (i : Point) : Set Point := {j | j ∈ image i}

def pointDistance (i j : Point) : ℕ :=
  (image j).foldr (fun k r => min (d i k) r) 30

def maxTerms (i j : Point) : ℕ :=
  max (d i j) (max (pointDistance i i) (max (pointDistance j j)
    (max (pointDistance i j) (pointDistance j i))))

theorem d_self : ∀ i : Point, d i i = 0 := by decide

theorem d_symm : ∀ i j : Point, d i j = d j i := by decide

theorem d_triangle : ∀ i j k : Point, d i k ≤ d i j + d j k := by decide

theorem d_separates : ∀ i j : Point, d i j = 0 → i = j := by decide

theorem image_nonempty : ∀ i : Point, ∃ j : Point, j ∈ image i := by decide

theorem no_self_image : ∀ i : Point, i ∉ image i := by decide

theorem near_lower : ∀ i j k : Point, k ∈ image j → pointDistance i j ≤ d i k := by decide

theorem near_attained : ∀ i j : Point, ∃ k : Point, k ∈ image j ∧ d i k = pointDistance i j := by
  decide

theorem directed_bound : ∀ i j k : Point, k ∈ image i → 5 * pointDistance k j ≤ 4 * maxTerms i j := by
  decide

@[instance_reducible]
noncomputable def pointMetric : MetricSpace Point :=
  MetricSpace.ofDistTopology (fun i j => (d i j : ℝ))
    (fun i => by rw [d_self]; norm_num)
    (fun i j => by rw [d_symm i j])
    (fun i j k => by exact_mod_cast d_triangle i j k)
    (fun s => by
      constructor
      · intro _ i hi
        refine ⟨1, by norm_num, ?_⟩
        intro j hj
        have hlt : d i j < 1 := by exact_mod_cast hj
        have he := d_separates i j (by omega)
        simpa only [he] using hi
      · intro _
        exact isOpen_discrete _)
    (fun i j h => d_separates i j (Nat.cast_eq_zero.mp h))

attribute [local instance] pointMetric

theorem actual_set_distance (i j : Point) : infDist i (values j) = pointDistance i j := by
  have hj : (values j).Nonempty := image_nonempty j
  refine le_antisymm ?_ ((le_infDist hj).2 ?_)
  · obtain ⟨k, hk, heq⟩ := near_attained i j
    have h := infDist_le_dist_of_mem (x := i) (s := values j) hk
    change infDist i (values j) ≤ (d i k : ℝ) at h
    simpa only [heq] using h
  · intro k hk
    change (pointDistance i j : ℝ) ≤ (d i k : ℝ)
    exact_mod_cast near_lower i j k hk

noncomputable def sourceMax {X : Type*} [MetricSpace X] (T : X → Set X) (x y : X) : ℝ :=
  max (dist x y) (max (infDist x (T x)) (max (infDist y (T y))
    (max (infDist x (T y)) (infDist y (T x)))))

theorem max_cast (i j : Point) : sourceMax values i j = maxTerms i j := by
  simp only [sourceMax, actual_set_distance, maxTerms, Nat.cast_max]
  rfl

theorem contraction (i j : Point) : hausdorffDist (values i) (values j) ≤
    (4 / 5 : ℝ) * sourceMax values i j := by
  rw [max_cast]
  apply hausdorffDist_le_of_infDist (by positivity)
  · intro k hk
    rw [actual_set_distance]
    have h : (5 : ℝ) * pointDistance k j ≤ 4 * maxTerms i j := by
      exact_mod_cast directed_bound i j k hk
    linarith
  · intro k hk
    rw [actual_set_distance]
    have hsymm : ∀ x y : Point, maxTerms y x = maxTerms x y := by decide
    have hm := hsymm i j
    have h : (5 : ℝ) * pointDistance k i ≤ 4 * maxTerms j i := by
      exact_mod_cast directed_bound j i k hk
    rw [hm] at h
    linarith

/-- The complete metric space and multivalued map satisfy the printed five-term
Hausdorff condition with `α = 4 / 5`, yet have no fixed point. -/
theorem published_question_counterexample :
    Nonempty Point ∧ CompleteSpace Point ∧
    (∀ i, (values i).Nonempty ∧ IsClosed (values i) ∧ Bornology.IsBounded (values i)) ∧
    (1 / 2 : ℝ) ≤ 4 / 5 ∧ (4 / 5 : ℝ) < 1 ∧
    (∀ i j, hausdorffDist (values i) (values j) ≤ (4 / 5 : ℝ) * sourceMax values i j) ∧
    ¬ ∃ i, i ∈ values i := by
  refine ⟨inferInstance, inferInstance, ?_, by norm_num, by norm_num, contraction, ?_⟩
  · intro i
    exact ⟨image_nonempty i, (Set.toFinite _).isClosed, (Set.toFinite _).isBounded⟩
  · rintro ⟨i, hi⟩
    exact no_self_image i hi

/-- The original universal question is false for the exact five-term condition. -/
theorem published_question_negative :
    ¬ (∀ (X : Type) [MetricSpace X] [Nonempty X] [CompleteSpace X]
      (T : X → Set X),
      (∀ x, (T x).Nonempty ∧ IsClosed (T x) ∧ Bornology.IsBounded (T x)) →
      ∀ q : ℝ, 1 / 2 ≤ q → q < 1 →
      (∀ x y, hausdorffDist (T x) (T y) ≤ q * sourceMax T x y) →
      ∃ x, x ∈ T x) := by
  intro h
  obtain ⟨_, _, hvalues, hqlo, hqhi, hcontraction, hno⟩ := published_question_counterexample
  exact hno (h Point values hvalues (4 / 5) hqlo hqhi hcontraction)

#print axioms published_question_negative

end MultivaluedQuasiContraction
