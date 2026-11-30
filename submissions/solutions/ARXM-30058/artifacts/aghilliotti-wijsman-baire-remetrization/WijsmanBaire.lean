import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Order.Filter.Bases.Finite
import Mathlib.Tactic

open Set Filter Topology Metric

namespace WijsmanBaire

noncomputable section
set_option linter.style.haveILetI false

def ClosedFamily (X : Type*) [TopologicalSpace X] :=
  {s : Set X // IsClosed s ∧ s.Nonempty}

@[instance_reducible]
def wijsman (X : Type*) [MetricSpace X] : TopologicalSpace (ClosedFamily X) :=
  ⨅ x : X, TopologicalSpace.induced (fun A : ClosedFamily X ↦ infDist x A.val) inferInstance

section Hyperspace

variable {X : Type*} [MetricSpace X]

local instance : TopologicalSpace (ClosedFamily X) := wijsman X

theorem continuous_distance (x : X) :
    Continuous (fun A : ClosedFamily X ↦ infDist x A.val) :=
  continuous_iInf_dom (i := x) continuous_induced_dom

theorem finite_approximation {V D : Set X} (hD : V ⊆ closure D)
    {A : ClosedFamily X} (hA : A.val ⊆ V) {O : Set (ClosedFamily X)}
    (hO : O ∈ 𝓝 A) :
    ∃ B ∈ O, B.val.Finite ∧ B.val ⊆ D := by
  classical
  change O ∈ @nhds _ (wijsman X) A at hO
  rw [wijsman, nhds_iInf] at hO
  obtain ⟨I, hIfin, N, hN, hEq⟩ := Filter.mem_iInf.mp hO
  letI := hIfin.fintype
  have hone (x : I) : ∃ ε > 0, ∀ B : ClosedFamily X,
      |infDist (x : X) B.val - infDist (x : X) A.val| < ε → B ∈ N x := by
    have hx := hN x
    rw [nhds_induced] at hx
    obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hx
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε, hε, fun B hB ↦ hsub ?_⟩
    apply he
    rw [Metric.mem_ball, Real.dist_eq]
    exact hB
  choose ε hε hεN using hone
  have lower : ∃ δ : ℝ, 0 < δ ∧ ∀ i, 3 * δ < ε i := by
    by_cases he : IsEmpty I
    · exact ⟨1, by norm_num, fun i ↦ (he.false i).elim⟩
    · haveI : Nonempty I := not_isEmpty_iff.mp he
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
      refine ⟨ε i / 4, div_pos (hε i) (by norm_num), fun j ↦ ?_⟩
      linarith [hi j (Finset.mem_univ j), hε i]
  obtain ⟨δ,hδ,hδε⟩ := lower
  obtain ⟨p, hp⟩ := A.property.2
  have hex (i : I) : ∃ y ∈ A.val, dist (i : X) y < infDist (i : X) A.val + δ :=
    (infDist_lt_iff A.property.2).mp (by linarith)
  choose a haA ha using hex
  let points : Option I → X := fun j ↦ j.elim p a
  have hpoints (j : Option I) : points j ∈ A.val := by cases j <;> simp [points, hp, haA]
  have hpert (j : Option I) : ∃ y ∈ D, dist (points j) y < δ := by
    have hh := hD (hA (hpoints j))
    rw [Metric.mem_closure_iff] at hh
    obtain ⟨y, hy, hd⟩ := hh δ hδ
    exact ⟨y, hy, by simpa [dist_comm] using hd⟩
  choose b hbD hb using hpert
  let B : ClosedFamily X :=
    ⟨range b, (Set.finite_range b).isClosed, ⟨b none, mem_range_self none⟩⟩
  refine ⟨B, ?_, Set.finite_range b, range_subset_iff.mpr hbD⟩
  rw [hEq, mem_iInter]
  intro i
  apply hεN i B
  have hu : infDist (i : X) B.val < infDist (i : X) A.val + 2*δ := by
    have h₁ : infDist (i : X) B.val ≤ dist (i : X) (b (some i)) :=
      infDist_le_dist_of_mem (mem_range_self (some i))
    have h₂ := dist_triangle (i : X) (a i) (b (some i))
    have h₃ : dist (a i) (b (some i)) < δ := hb (some i)
    linarith [ha i]
  have hl : infDist (i : X) A.val - δ ≤ infDist (i : X) B.val := by
    apply (le_infDist B.property.2).mpr
    rintro _ ⟨j, rfl⟩
    have h₁ : infDist (i : X) A.val ≤ dist (i : X) (points j) :=
      infDist_le_dist_of_mem (hpoints j)
    have h₂ := dist_triangle (i : X) (b j) (points j)
    rw [dist_comm (b j) (points j)] at h₂
    linarith [hb j]
  exact abs_lt.mpr ⟨by linarith [hδε i], by linarith [hδε i]⟩

theorem infDist_gt_of_finite {x : X} {s : Set X} (hs : s.Finite) (hne : s.Nonempty)
    {r : ℝ} (h : ∀ y ∈ s, r < dist x y) : r < infDist x s := by
  classical
  have hNe : hs.toFinset.Nonempty := hs.toFinset_nonempty.mpr hne
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image hs.toFinset (dist x) hNe
  exact (h y (hs.mem_toFinset.mp hy)).trans_le
    ((le_infDist hne).mpr fun z hz ↦ hmin z (hs.mem_toFinset.mpr hz))

theorem hyperspace_obstruction {V : Set X} (hne : V.Nonempty) (C : ℕ → Set X)
    (hcover : V ⊆ ⋃ i, C i) (hdense : ∀ i, V ⊆ closure (V \ C i))
    (gate : X) (a : ℕ → X)
    (hgate : ∀ x, 2 < dist gate x ↔ x ∈ V)
    (ha : ∀ i x, x ∈ V → (2 < dist (a i) x ↔ x ∉ C i)) :
    ¬ BaireSpace (ClosedFamily X) := by
  intro hBaire
  letI : BaireSpace (ClosedFamily X) := hBaire
  let U : Set (ClosedFamily X) := {s | 2 < infDist gate s.val}
  have hu : IsOpen U := isOpen_lt continuous_const (continuous_distance gate)
  have hUA (A : U) : A.val.val ⊆ V := by
    intro x hx
    exact (hgate x).mp (A.property.trans_le (infDist_le_dist_of_mem hx))
  haveI : Nonempty U := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨⟨⟨{x}, isClosed_singleton, singleton_nonempty _⟩, ?_⟩⟩
    change 2 < infDist gate {x}
    simpa using (hgate x).mpr hx
  let E (i : ℕ) : Set U := {A | 2 < infDist (a i) A.val.val}
  have hopen (i : ℕ) : IsOpen (E i) :=
    isOpen_lt continuous_const ((continuous_distance (a i)).comp continuous_subtype_val)
  have hd (i : ℕ) : Dense (E i) := by
    refine dense_iff_inter_open.mpr ?_
    intro O hO hOne
    obtain ⟨A, hA⟩ := hOne
    rcases isOpen_induced_iff.mp hO with ⟨Z, hZ, rfl⟩
    have hmem : Z ∩ U ∈ 𝓝 A.val := (hZ.inter hu).mem_nhds ⟨hA, A.property⟩
    obtain ⟨B, hB, hfin, hBD⟩ := finite_approximation (hdense i) (hUA A) hmem
    refine ⟨⟨B, hB.2⟩, hB.1, ?_⟩
    exact infDist_gt_of_finite hfin B.property.2 fun y hy ↦
      (ha i y (hBD hy).1).mpr (hBD hy).2
  letI : BaireSpace U := hu.baireSpace
  have hint : Set.Nonempty (⋂ i, E i) := (dense_iInter_of_isOpen_nat hopen hd).nonempty
  obtain ⟨A, hA⟩ := hint
  obtain ⟨x, hx⟩ := A.val.property.2
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover (hUA A hx))
  have hlt : 2 < dist (a i) x := (mem_iInter.mp hA i).trans_le (infDist_le_dist_of_mem hx)
  exact ((ha i x (hUA A hx)).mp hlt) hxi

end Hyperspace

section Remetrization

open BoundedContinuousFunction

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

@[instance_reducible]
def boundedMetric : MetricSpace X :=
  MetricSpace.ofDistTopology (fun x y : X ↦ min 1 (dist x y))
    (by simp) (fun x y ↦ by rw [dist_comm])
    (by
      intro x y z
      by_cases hxy : dist x y ≤ 1
      · by_cases hyz : dist y z ≤ 1
        · simp only [min_eq_right hxy, min_eq_right hyz]
          exact (min_le_right _ _).trans (dist_triangle x y z)
        · rw [min_eq_right hxy, min_eq_left (le_of_not_ge hyz)]
          linarith [min_le_left (1 : ℝ) (dist x z), dist_nonneg (x := x) (y := y)]
      · rw [min_eq_left (le_of_not_ge hxy)]
        linarith [min_le_left (1 : ℝ) (dist x z), le_min zero_le_one
          (dist_nonneg (x := y) (y := z))])
    (by
      intro S
      constructor
      · intro h x hx
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h x hx
        refine ⟨min 1 r, lt_min zero_lt_one hr, fun y hy ↦ hsub ?_⟩
        rw [Metric.mem_ball, dist_comm]
        rcases min_lt_iff.mp hy with hbad | hgood
        · exact (hbad.not_ge (min_le_left _ _)).elim
        · exact hgood.trans_le (min_le_right _ _)
      · intro h
        apply Metric.isOpen_iff.mpr
        intro x hx
        obtain ⟨r, hr, hsub⟩ := h x hx
        exact ⟨r, hr, fun y hy ↦ hsub y ((min_le_right _ _).trans_lt (by
          simpa [Metric.mem_ball, dist_comm] using hy))⟩)
    (by
      intro x y h
      rcases min_choice (1 : ℝ) (dist x y) with hh | hh
      · linarith
      · exact dist_eq_zero.mp (hh.symm.trans h))

@[instance_reducible]
def augmentedMetric (f : X → Y) (hf : Continuous f) : MetricSpace X :=
  MetricSpace.ofDistTopology (fun x y : X ↦ max (dist x y) (dist (f x) (f y)))
    (by simp) (fun x y ↦ by rw [dist_comm x y, dist_comm (f x) (f y)])
    (by
      intro x y z
      refine max_le ?_ ?_
      · exact (dist_triangle x y z).trans (add_le_add (le_max_left ..) (le_max_left ..))
      · exact (dist_triangle (f x) (f y) (f z)).trans
          (add_le_add (le_max_right ..) (le_max_right ..)))
    (by
      intro S
      constructor
      · intro h x hx
        obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp h x hx
        exact ⟨r, hr, fun y hy ↦ hs ((Metric.mem_ball).mpr (by
          rw [dist_comm]; exact (le_max_left ..).trans_lt hy))⟩
      · intro h
        apply Metric.isOpen_iff.mpr
        intro x hx
        obtain ⟨r, hr, hsub⟩ := h x hx
        obtain ⟨δ, hδ, hfd⟩ := Metric.continuousAt_iff.mp hf.continuousAt r hr
        refine ⟨min δ r, lt_min hδ hr, fun y hy ↦ hsub y (max_lt_iff.mpr ⟨?_, ?_⟩)⟩
        all_goals have hh : dist y x < min δ r := Metric.mem_ball.mp hy
        · rw [dist_comm]
          exact hh.trans_le (min_le_right ..)
        · rw [dist_comm]
          exact hfd (hh.trans_le (min_le_left ..)))
    (by
      intro x y h
      exact dist_eq_zero.mp (le_antisymm (h ▸ (le_max_left (dist x y) _)) dist_nonneg))

theorem find_wijsman_metric {V : Set X} (hV : IsOpen V) (hVne : V.Nonempty)
    (C : ℕ → Set X) (hC : ∀ i, IsClosed (C i)) (hCne : ∀ i, (C i).Nonempty)
    (a : Option ℕ → X) (haV : ∀ i, a i ∉ V)
    (hbound : ∀ x y : X, dist x y ≤ 1)
    (hsep : Pairwise fun i j ↦ dist (a i) (a j) = 1)
    (hcov : V ⊆ ⋃ i, C i) (hden : ∀ i, V ⊆ closure (V \ C i))
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hra : ∀ i x, x ∈ V → r ≤ dist x (a i)) :
    ∃ d : MetricSpace X, d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) ∧
      ¬ @BaireSpace (@ClosedFamily X d.toUniformSpace.toTopologicalSpace) (@wijsman X d) := by
  classical
  have hVcn : Vᶜ.Nonempty := ⟨a none, haV none⟩
  let w (x : X) := infDist x Vᶜ
  let v (i : Option ℕ) (x : X) : ℝ := i.elim 1 (fun j ↦ infDist x (C j))
  let b (i : Option ℕ) (x : X) : ℝ := max 0 (1 - dist x (a i) / r)
  let F (x : X) (i : Option ℕ) : ℝ := 2 * b i x - w x * v i x / 2
  have inf_bounds (x : X) {s : Set X} (hs : s.Nonempty) : infDist x s ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨y, hy⟩ := hs
    exact ⟨infDist_nonneg, (infDist_le_dist_of_mem hy).trans (hbound x y)⟩
  have hw (x : X) : w x ∈ Icc (0 : ℝ) 1 := inf_bounds x hVcn
  have hv (i : Option ℕ) (x : X) : v i x ∈ Icc (0 : ℝ) 1 := by
    cases i
    · exact ⟨zero_le_one, le_rfl⟩
    · exact inf_bounds x (hCne _)
  have hb (i : Option ℕ) (x : X) : b i x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_max_left .., max_le zero_le_one ?_⟩
    exact sub_le_self 1 (div_nonneg dist_nonneg hr.le)
  have hF (x : X) (i : Option ℕ) : F x i ∈ Icc (-(1/2) : ℝ) 2 := by
    have hp : w x * v i x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hw x).1 (hv i x).1, (mul_le_mul_of_nonneg_right (hw x).2 (hv i x).1).trans (by simpa using (hv i x).2)⟩
    exact ⟨by dsimp [F]; linarith [(hb i x).1, hp.2],
      by dsimp [F]; linarith [(hb i x).2, hp.1]⟩
  have abs_sub_infDist_le (x y : X) (s : Set X) : |infDist x s - infDist y s| ≤ dist x y := by
    apply abs_le.mpr
    have h₁ := infDist_le_infDist_add_dist (x := x) (y := y) (s := s)
    have h₂ := infDist_le_infDist_add_dist (x := y) (y := x) (s := s)
    rw [dist_comm y x] at h₂
    exact ⟨by linarith, by linarith⟩
  have wlip (x y : X) : |w x - w y| ≤ dist x y := abs_sub_infDist_le x y _
  have vlip (i : Option ℕ) (x y : X) : |v i x - v i y| ≤ dist x y := by
    cases i
    · simp [v]
    · exact abs_sub_infDist_le x y _
  have blip (i : Option ℕ) (x y : X) : |b i x - b i y| ≤ dist x y / r := by
    have harg : |(1 - dist x (a i) / r) - (1 - dist y (a i) / r)| ≤ dist x y / r := by
      rw [show (1 - dist x (a i) / r) - (1 - dist y (a i) / r) =
        (dist y (a i) - dist x (a i))/r by ring, abs_div, abs_of_pos hr]
      refine div_le_div_of_nonneg_right ?_ hr.le
      have h₁ := dist_triangle y x (a i)
      have h₂ := dist_triangle x y (a i)
      rw [dist_comm y x] at h₁
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h₁ := abs_le.mp harg
    change |max 0 (1 - dist x (a i) / r) - max 0 (1 - dist y (a i) / r)| ≤ _
    apply abs_le.mpr
    constructor
    · have h₂ : max 0 (1 - dist y (a i) / r) ≤
          max 0 (1 - dist x (a i) / r) + dist x y / r := by
        apply max_le
        · exact add_nonneg (le_max_left ..) (div_nonneg dist_nonneg hr.le)
        · linarith [le_max_right 0 (1 - dist x (a i) / r), h₁.1]
      linarith
    · have h₂ : max 0 (1 - dist x (a i) / r) ≤
          max 0 (1 - dist y (a i) / r) + dist x y / r := by
        apply max_le
        · exact add_nonneg (le_max_left ..) (div_nonneg dist_nonneg hr.le)
        · linarith [le_max_right 0 (1 - dist y (a i) / r), h₁.2]
      linarith
  have Flip (x y : X) (i : Option ℕ) : |F x i - F y i| ≤ (2 / r + 1) * dist x y := by
    have ab := blip i x y
    have aw := wlip x y
    have av := vlip i x y
    have h₁ : |w x * v i x - w y * v i y| ≤ 2 * dist x y := by
      rw [show w x * v i x - w y * v i y = (w x - w y) * v i x + w y * (v i x - v i y) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (hv i x).1, abs_of_nonneg (hw y).1]
      nlinarith [mul_le_mul_of_nonneg_left (hv i x).2 (abs_nonneg (w x - w y)),
        mul_le_mul_of_nonneg_right (hw y).2 (abs_nonneg (v i x - v i y))]
    rw [show F x i - F y i =
      2 * (b i x - b i y) + -(w x * v i x - w y * v i y) / 2 by dsimp [F]; ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_two, abs_div, abs_neg]
    calc
      _ ≤ 2 * (dist x y / r) + (2 * dist x y) / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ab zero_le_two)
          (div_le_div_of_nonneg_right h₁ zero_le_two)
      _ = (2 / r + 1) * dist x y := by ring
  letI : TopologicalSpace (Option ℕ) := ⊥
  letI : DiscreteTopology (Option ℕ) := ⟨rfl⟩
  let G (x : X) : Option ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨F x, continuous_of_discreteTopology⟩ 3 (fun i j ↦ by
      change dist (F x i) (F x j) ≤ _
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [(hF x i).1, (hF x j).2],
        by linarith [(hF x j).1, (hF x i).2]⟩)
  have hG (x : X) (i : Option ℕ) : G x i = F x i := rfl
  have hcG : Continuous G := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨2/r + 1, by positivity⟩) ?_).continuous
    intro x y
    change dist (G x) (G y) ≤ (2 / r + 1) * dist x y
    apply (BoundedContinuousFunction.dist_le (mul_nonneg (by positivity) dist_nonneg)).mpr
    intro i
    rw [hG, hG, Real.dist_eq]
    exact Flip x y i
  have Fanchor (i j : Option ℕ) : F (a i) j = if i = j then 2 else 0 := by
    have hw0 : w (a i) = 0 := infDist_zero_of_mem (haV i)
    by_cases hij : i = j
    · subst j; simp [F, w, hw0, b]
    · have hh : dist (a i) (a j) = 1 := hsep hij
      have hz : 1 - 1/r ≤ 0 := by
        have h : 1 ≤ 1/r := (le_div_iff₀ hr).mpr (by simpa using hr₁)
        linarith
      simp only [F, hw0, zero_mul, zero_div, sub_zero, b, hh, max_eq_left hz, mul_zero,
        hij, ite_false]
  have hmatch (i : Option ℕ) (x : X) :
      2 < max (dist (a i) x) (dist (G (a i)) (G x)) ↔ F x i < 0 := by
    constructor
    · intro h
      by_contra hn
      have hle : dist (G (a i)) (G x) ≤ 2 := by
        apply (BoundedContinuousFunction.dist_le (by norm_num)).mpr
        intro j
        rw [hG, hG, Fanchor, Real.dist_eq]
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl]
          exact abs_le.mpr ⟨by linarith [(hF x i).2], by linarith [le_of_not_gt hn]⟩
        · rw [ite_eq_right hij, zero_sub, abs_neg]
          exact abs_le.mpr ⟨by linarith [(hF x j).1], (hF x j).2⟩
      exact (not_lt_of_ge (max_le ((hbound _ _).trans (by norm_num)) hle)) h
    · intro h
      have hh := BoundedContinuousFunction.dist_coe_le_dist (f := G (a i)) (g := G x) i
      rw [hG, hG, Fanchor, ite_eq_left rfl, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ 2-F x i)] at hh
      exact (show (2 : ℝ) < 2 - F x i by linarith).trans_le (hh.trans (le_max_right ..))
  have hwin (x : X) : 0 < w x ↔ x ∈ V := by
    simpa only [w, mem_compl_iff, not_not] using
      (hV.isClosed_compl.notMem_iff_infDist_pos (x := x) hVcn).symm
  have bzero (i : Option ℕ) (x : X) (hx : x ∈ V) : b i x = 0 := by
    have hh : 1 ≤ dist x (a i) / r := (le_div_iff₀ hr).mpr (by simpa using hra i x hx)
    exact max_eq_left (by linarith)
  have hgate (x : X) :
      2 < max (dist (a none) x) (dist (G (a none)) (G x)) ↔ x ∈ V := by
    rw [hmatch]
    constructor
    · intro hx
      have hn := (hb none x).1
      have hwpos : 0 < w x := by dsimp [F, v] at hx; linarith
      exact (hwin x).mp hwpos
    · intro hx
      dsimp [F, v]
      rw [bzero _ _ hx]
      linarith [(hwin x).mpr hx]
  have hai (i : ℕ) (x : X) (hx : x ∈ V) :
      2 < max (dist (a (some i)) x) (dist (G (a (some i))) (G x)) ↔ x ∉ C i := by
    rw [hmatch]
    dsimp [F, v]
    rw [bzero _ _ hx]
    have hwpos := (hwin x).mpr hx
    have hvpos := (hC i).notMem_iff_infDist_pos (x := x) (hCne i)
    constructor
    · intro h
      apply hvpos.mpr
      by_contra hn
      have hs := mul_nonpos_of_nonneg_of_nonpos hwpos.le (le_of_not_gt hn)
      linarith only [h, hs]
    · intro h
      have hp := mul_pos hwpos (hvpos.mp h)
      linarith only [hp]
  exact ⟨augmentedMetric G hcG, rfl, @hyperspace_obstruction X (augmentedMetric G hcG)
    V hVne C hcov hden (a none) (fun i ↦ a (some i)) hgate hai⟩

end Remetrization

section Construction

open UniformSpace

variable {X : Type*} [m : MetricSpace X]

theorem closedBall_incomplete_from_category (F : ℕ → Set X)
    (hc : ∀ n, IsClosed (F n)) (hd : ∀ n, IsNowhereDense (F n))
    {y : X} {r : ℝ} (hr : 0 < r) (hcover : closedBall y r ⊆ ⋃ n, F n) :
    ¬ IsComplete (closedBall y r) := by
  intro h
  letI : CompleteSpace (closedBall y r) := h.completeSpace_coe
  let f : ball y r → closedBall y r := fun x ↦ ⟨x.val, ball_subset_closedBall x.property⟩
  have hf : IsEmbedding f :=
    (IsEmbedding.subtypeVal (p := fun z : X ↦ z ∈ closedBall y r)).of_comp_iff.mp
      (IsEmbedding.subtypeVal (p := fun z : X ↦ z ∈ ball y r))
  have hrange : range f = Subtype.val ⁻¹' ball y r := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hmem
      exact ⟨⟨z.val, hmem⟩, Subtype.ext rfl⟩
  have hfe : IsOpenEmbedding f :=
    ⟨hf, hrange ▸ isOpen_ball.preimage continuous_subtype_val⟩
  letI : BaireSpace (ball y r) := hfe.baireSpace
  letI : Nonempty (ball y r) := ⟨⟨y, mem_ball_self hr⟩⟩
  let D (n : ℕ) : Set (ball y r) := Subtype.val ⁻¹' (F n)ᶜ
  have hO (n : ℕ) : IsOpen (D n) := (hc n).isOpen_compl.preimage continuous_subtype_val
  have hD (n : ℕ) : Dense (D n) :=
    (isClosed_isNowhereDense_iff_compl.mp ⟨hc n, hd n⟩).2.preimage
      isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen_nat hO hD).nonempty
  obtain ⟨n,hpn⟩ := mem_iUnion.mp (hcover (ball_subset_closedBall p.property))
  exact (mem_iInter.mp hp n) hpn

theorem unbounded_function_on_incomplete_closed {K : Set X}
    (hK : IsClosed K) (hn : ¬ IsComplete K) :
    ∃ h : X → ℝ, Continuous h ∧ ∀ M : ℝ, ∃ x ∈ K, M < h x := by
  let c : X → Completion X := fun x ↦ (x : Completion X)
  have he : IsUniformEmbedding c := Completion.isUniformEmbedding_coe X
  have hnc : ¬ IsClosed (c '' K) := fun hc ↦
    hn ((isComplete_image_iff he.isUniformInducing).mp hc.isComplete)
  have hsub : ¬ closure (c '' K) ⊆ c '' K := fun hs ↦
    hnc (closure_subset_iff_isClosed.mp hs)
  obtain ⟨z, hz, hnz⟩ := not_subset.mp hsub
  have hnot (x : X) : c x ≠ z := by
    intro hx
    have hxK : x ∈ K := by
      rw [← hK.closure_eq, he.isEmbedding.closure_eq_preimage_closure_image]
      change c x ∈ closure (c '' K)
      rwa [hx]
    exact hnz ⟨x, hxK, hx⟩
  let h : X → ℝ := fun x ↦ (dist (c x) z)⁻¹
  have hc : Continuous h :=
    (he.isEmbedding.continuous.dist continuous_const).inv₀ fun x ↦ dist_ne_zero.mpr (hnot x)
  refine ⟨h, hc, fun M ↦ ?_⟩
  have hpos : 0 < max 1 (M+1) := zero_lt_one.trans_le (le_max_left ..)
  have hδ : 0 < (max 1 (M+1))⁻¹ := inv_pos.mpr hpos
  obtain ⟨v, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hz _ hδ
  have hdist : 0 < dist (c x) z := dist_pos.mpr (hnot x)
  have hi : max 1 (M+1) < h x := by
    change max 1 (M+1) < (dist (c x) z)⁻¹
    calc
      _ = ((max 1 (M+1))⁻¹)⁻¹ := by rw [inv_inv]
      _ < _ := inv_lt_inv₀ hδ hdist |>.mpr (by simpa [dist_comm] using hd)
  exact ⟨x, hx, (lt_add_one M).trans_le (le_max_right ..) |>.trans hi⟩

omit m in
theorem spaced_centers {K : Set X} {h : X → ℝ}
    (hunb : ∀ M : ℝ, ∃ x ∈ K, M < h x) :
    ∃ a : Option ℕ → X, (∀ i, a i ∈ K) ∧
      Pairwise (fun i j ↦ 1 ≤ |h (a i) - h (a j)|) := by
  classical
  choose v hvK hv using hunb
  let b : ℕ → X := Nat.rec (v 0) fun _ x ↦ v (h x + 1)
  have hbK (n : ℕ) : b n ∈ K := by cases n <;> exact hvK _
  have hb (n : ℕ) : h (b n) + 1 ≤ h (b (n+1)) := (hv _).le
  have hm : Monotone fun n ↦ h (b n) :=
    monotone_nat_of_le_succ fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hb n)
  let ix : Option ℕ → ℕ := fun i ↦ i.elim 0 Nat.succ
  have hix : Function.Injective ix := by intro i j hh; cases i <;> cases j <;> simp_all [ix]
  refine ⟨fun i ↦ b (ix i), fun i ↦ hbK _, ?_⟩
  intro i j hij
  refine (le_abs).mpr ?_
  rcases lt_or_gt_of_ne (fun hh ↦ hij (hix hh)) with hh | hh
  · have := (hb (ix i)).trans (hm (Nat.succ_le_of_lt hh))
    right
    linarith
  · have := (hb (ix j)).trans (hm (Nat.succ_le_of_lt hh))
    left
    linarith

theorem nonBaire_remetrization (hbad : ¬ BaireSpace X) :
    ∃ d : MetricSpace X, d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) ∧
      ¬ @BaireSpace (@ClosedFamily X d.toUniformSpace.toTopologicalSpace) (@wijsman X d) := by
  classical
  rw [baireSpace_iff_interior_iUnion_eq_empty] at hbad
  push Not at hbad
  obtain ⟨F, hc, hd, hU⟩ := hbad
  let U : Set X := interior (⋃ n, F n)
  have hUne : U.Nonempty := hU
  have hUo : IsOpen U := isOpen_interior
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (interior_subset hx)
  have hdense : Dense (F i)ᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨hc i, hd i⟩).2
  obtain ⟨y, hy, hyf⟩ := (dense_iff_inter_open.mp hdense) U hUo ⟨x, hx⟩
  have hxy : x ≠ y := fun h ↦ hyf (h ▸ hxi)
  obtain ⟨rx, hrx, hrxU⟩ := Metric.isOpen_iff.mp hUo x hx
  obtain ⟨ry, hry, hryU⟩ := Metric.isOpen_iff.mp hUo y hy
  let r := min 1 (min (rx/2) (min (ry/2) (dist x y/4)))
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := min_le_left ..
  have hrx' : r ≤ rx/2 := (min_le_right ..).trans (min_le_left ..)
  have hry' : r ≤ ry/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hrxy : r ≤ dist x y/4 :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let K : Set X := closedBall y r
  let V : Set X := ball x r
  have hKsub : K ⊆ U := fun z hz ↦ hryU (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
  have hVsub : V ⊆ U := fun z hz ↦ hrxU (Metric.mem_ball.mpr
    ((Metric.mem_ball.mp hz).trans_le (by linarith)))
  have hVk (u v : X) (hu : u ∈ V) (hv : v ∈ K) : r ≤ dist u v := by
    have h₁ := dist_triangle x u y
    have h₂ := dist_triangle u v y
    have h₃ := Metric.mem_ball.mp hu
    have h₄ := Metric.mem_closedBall.mp hv
    rw [dist_comm x u] at h₁
    linarith
  have hn : ¬ IsComplete K := closedBall_incomplete_from_category F hc hd hr
    (hKsub.trans interior_subset)
  obtain ⟨h, hh, hunb⟩ := unbounded_function_on_incomplete_closed isClosed_closedBall hn
  obtain ⟨a, ha, hsep⟩ := spaced_centers hunb
  let C (n : ℕ) := insert x (F n)
  have hC (n : ℕ) : IsClosed (C n) := by
    simpa only [C, Set.insert_eq] using isClosed_singleton.union (hc n)
  have hCne (n : ℕ) : (C n).Nonempty := ⟨x, mem_insert ..⟩
  have hCnd (n : ℕ) : IsNowhereDense (C n) := by
    have hs : {x} ⊆ F i := singleton_subset_iff.mpr hxi
    rw [show C n = {x} ∪ F n from Set.insert_eq x (F n)]
    exact IsNowhereDense.union (IsNowhereDense.mono hs (hd i)) (hd n)
  have hcov : V ⊆ ⋃ n, C n := by
    intro z hz
    obtain ⟨n, hzn⟩ := mem_iUnion.mp (interior_subset (hVsub hz))
    exact mem_iUnion.mpr ⟨n, mem_insert_of_mem _ hzn⟩
  have hden (n : ℕ) : V ⊆ closure (V \ C n) := by
    intro v hv
    have hd' : Dense (C n)ᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨hC n, hCnd n⟩).2
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hne : (ball v ε ∩ V).Nonempty := ⟨v, mem_ball_self hε, hv⟩
    obtain ⟨z, hzO, hz⟩ := (dense_iff_inter_open.mp hd') _ (isOpen_ball.inter isOpen_ball) hne
    exact ⟨z, ⟨hzO.2, hz⟩, by rw [dist_comm]; exact Metric.mem_ball.mp hzO.1⟩
  have haV (i : Option ℕ) : a i ∉ V := by
    intro hnV
    exact hr.not_ge (by simpa using hVk (a i) (a i) hnV (ha i))
  have hqBound (u v : X) :
      @dist X (@boundedMetric X (augmentedMetric h hh)).toDist u v ≤ 1 := min_le_left ..
  have hqSep : Pairwise fun i j ↦
      @dist X (@boundedMetric X (augmentedMetric h hh)).toDist (a i) (a j) = 1 := by
    intro i j hij
    change min 1 (max (dist (a i) (a j)) (dist (h (a i)) (h (a j)))) = 1
    apply min_eq_left
    exact (hsep hij).trans (by rw [Real.dist_eq]; exact le_max_right ..)
  have hqCross (i : Option ℕ) (z : X) (hz : z ∈ V) :
      r ≤ @dist X (@boundedMetric X (augmentedMetric h hh)).toDist z (a i) := by
    change r ≤ min 1 (max (dist z (a i)) (dist (h z) (h (a i))))
    exact le_min hr₁ ((hVk _ _ hz (ha i)).trans (le_max_left ..))
  exact @find_wijsman_metric X (@boundedMetric X (augmentedMetric h hh))
    V isOpen_ball ⟨x, mem_ball_self hr⟩ C hC hCne a haV hqBound hqSep hcov hden
    r hr hr₁ hqCross

/-- Cao's Question 4.7 for an arbitrary metrizable space, using its original metric only
to name the topology. Every compatible metric is quantified in the premise. -/
theorem cao_question_4_7 (h : ∀ d : MetricSpace X,
    d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) →
    @BaireSpace (@ClosedFamily X d.toUniformSpace.toTopologicalSpace) (@wijsman X d)) :
    BaireSpace X := by
  by_contra hn
  obtain ⟨d, hd, hbd⟩ := nonBaire_remetrization hn
  exact hbd (h d hd)

#print axioms cao_question_4_7

end Construction

end

end WijsmanBaire
