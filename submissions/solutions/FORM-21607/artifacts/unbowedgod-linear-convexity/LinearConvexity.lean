import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Linearly convex sets: answers to Questions 1, 2 and 8 of Zelinskii (2008)

Source: Yu. B. Zelinskii, *Some unsolved problems of complex linear convex analysis*,
Matematychni Studii 30 (2008), no. 2, 195-197, doi:10.30970/ms.30.2.195-197.

* `linConvex_of_subset_torus`: every subset of the distinguished torus of `C^n` is linearly convex.
* `exists_linConvex_homeomorph`: every compact subset of `R^n` is homeomorphic to a linearly convex
  compact subset of `C^n`.
* `question1_fails`, `question2_fails`: hence Questions 1 (for every `n ≥ 3`) and 2 have negative
  answers; the counterexample is the sphere `S^{n-1}`.
* `question8_fails`: Question 8 has a negative answer for all `1 < m < n`; the counterexample is the
  disc `{(t, t^2, ..., t^n) : |t| ≤ 1}`.
* `question9_boundary`: partial result on Question 9 (the version with boundary points is true).
-/

open Module Complex Metric

namespace LinearConvexity

/-- `C^n` with its usual topology. -/
abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- `R^n` with its usual topology. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere `S^{n-1}` of `R^n`. -/
noncomputable abbrev unitSphere (n : ℕ) : Set (Rn n) := Metric.sphere 0 1

/-- Definition 1 of the source, stated relative to a complex affine plane `L`: every point of `L`
outside `E` lies on a complex hyperplane *of `L`* that does not meet `E`. -/
def LinConvexIn {n : ℕ} (L : AffineSubspace ℂ (Cn n)) (E : Set (Cn n)) : Prop :=
  ∀ z ∈ L, z ∉ E → ∃ H : AffineSubspace ℂ (Cn n), H ≤ L ∧ z ∈ H ∧
    finrank ℂ H.direction + 1 = finrank ℂ L.direction ∧ Disjoint (H : Set (Cn n)) E

/-- Definition 1 of the source: `E ⊆ C^n` is linearly convex if every point outside `E` lies on a
complex hyperplane that does not meet `E`. -/
def LinConvex {n : ℕ} (E : Set (Cn n)) : Prop :=
  ∀ z, z ∉ E → ∃ H : AffineSubspace ℂ (Cn n), z ∈ H ∧
    finrank ℂ H.direction + 1 = n ∧ Disjoint (H : Set (Cn n)) E

/-- The two definitions agree for `L = C^n`. -/
theorem linConvexIn_top {n : ℕ} (E : Set (Cn n)) : LinConvexIn ⊤ E ↔ LinConvex E := by
  have h : finrank ℂ (⊤ : AffineSubspace ℂ (Cn n)).direction = n := by
    rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  simp [LinConvexIn, LinConvex, h]

/-- Definition 2 of the source: `E ⊆ R^N` is `(N, m)`-convex if every point outside `E` lies on a
real `m`-plane that does not meet `E`. -/
def PlaneConvex {N : ℕ} (m : ℕ) (E : Set (Rn N)) : Prop :=
  ∀ x, x ∉ E → ∃ P : AffineSubspace ℝ (Rn N), x ∈ P ∧
    finrank ℝ P.direction = m ∧ Disjoint (P : Set (Rn N)) E

/-! ### Hyperplanes and linear forms -/

/-- A nonzero linear form that does not take its value at `z` on `E` gives a hyperplane. -/
theorem hyperplane_of_form {n : ℕ} {E : Set (Cn n)} {z : Cn n} (f : Dual ℂ (Cn n)) (hf : f ≠ 0)
    (h : ∀ w ∈ E, f w ≠ f z) : ∃ H : AffineSubspace ℂ (Cn n), z ∈ H ∧
      finrank ℂ H.direction + 1 = n ∧ Disjoint (H : Set (Cn n)) E := by
  refine ⟨AffineSubspace.mk' z (LinearMap.ker f), AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk', Dual.finrank_ker_add_one_of_ne_zero hf]
    simp
  · rw [Set.disjoint_left]
    intro w hw hwE
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      sub_eq_zero] at hw
    exact h w hwE hw

/-- Conversely a complex hyperplane through `z` is a level set of a nonzero linear form. -/
theorem form_of_hyperplane {n : ℕ} {H : AffineSubspace ℂ (Cn n)} {z : Cn n} (hz : z ∈ H)
    (hH : finrank ℂ H.direction + 1 = n) :
    ∃ f : Dual ℂ (Cn n), f ≠ 0 ∧ ∀ w, f w = f z → w ∈ H := by
  have hlt : H.direction < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top] at hH
    simp at hH
  obtain ⟨f, hf, hle⟩ := H.direction.exists_le_ker_of_lt_top hlt
  have heq : H.direction = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have := Dual.finrank_ker_add_one_of_ne_zero hf
    simp only [finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  refine ⟨f, hf, fun w hw => ?_⟩
  have : w -ᵥ z ∈ H.direction := by
    rw [heq, vsub_eq_sub, LinearMap.mem_ker, map_sub, hw, sub_self]
  simpa using AffineSubspace.vadd_mem_of_mem_direction this hz

/-! ### The distinguished torus: every subset is linearly convex -/

/-- The distinguished torus `T^n = {|z_1| = ... = |z_n| = 1}`. -/
def torus (n : ℕ) : Set (Cn n) := {z | ∀ j, ‖z j‖ = 1}

/-- The linear form `w ↦ ∑ conj(z_j) w_j`. -/
noncomputable def peakForm {n : ℕ} (z : Cn n) : Dual ℂ (Cn n) :=
  ∑ j, (starRingEnd ℂ (z j)) • (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).toLinearMap

theorem peakForm_apply {n : ℕ} (z w : Cn n) :
    peakForm z w = ∑ j, starRingEnd ℂ (z j) * w j := by
  simp [peakForm, LinearMap.sum_apply]

/-- On the torus the form `peakForm z` takes the value `n` only at `z`. -/
theorem peakForm_peak {n : ℕ} {z w : Cn n} (hz : z ∈ torus n) (hw : w ∈ torus n)
    (h : peakForm z w = peakForm z z) : w = z := by
  have h1 : ∀ j, starRingEnd ℂ (z j) * z j = 1 := fun j => by
    rw [Complex.conj_mul', hz j]; norm_num
  have hn : ∀ j, ‖starRingEnd ℂ (z j) * w j‖ = 1 := fun j => by
    rw [norm_mul, RCLike.norm_conj, hz j, hw j, one_mul]
  rw [peakForm_apply, peakForm_apply] at h
  simp only [h1] at h
  have hre : ∑ j, (1 - (starRingEnd ℂ (z j) * w j).re) = 0 := by
    have := congrArg Complex.re h
    rw [Complex.re_sum, Complex.re_sum] at this
    rw [Finset.sum_sub_distrib, this]
    simp
  have hle : ∀ j ∈ Finset.univ, 0 ≤ 1 - (starRingEnd ℂ (z j) * w j).re := fun j _ => by
    have := Complex.re_le_norm (starRingEnd ℂ (z j) * w j)
    rw [hn j] at this
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hle).1 hre
  ext j
  have hr : (starRingEnd ℂ (z j) * w j).re = 1 := by
    have := hall j (Finset.mem_univ j); linarith
  have hi : (starRingEnd ℂ (z j) * w j).im = 0 := by
    have h2 := Complex.sq_norm (starRingEnd ℂ (z j) * w j)
    rw [hn j, Complex.normSq_apply, hr] at h2
    nlinarith
  have he : starRingEnd ℂ (z j) * w j = 1 := Complex.ext (by rw [hr]; simp) (by rw [hi]; simp)
  have hz0 : starRingEnd ℂ (z j) ≠ 0 := fun h0 => by
    have := h1 j
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hz0 (he.trans (h1 j).symm)

/-- Every subset of the distinguished torus of `C^n` is linearly convex. -/
theorem linConvex_of_subset_torus {n : ℕ} (hn : 0 < n) {E : Set (Cn n)} (hE : E ⊆ torus n) :
    LinConvex E := by
  intro z hz
  by_cases ht : z ∈ torus n
  · refine hyperplane_of_form (peakForm z) (fun h0 => ?_) fun w hw h => hz ?_
    · have h1 : peakForm z z = (n : ℂ) := by
        rw [peakForm_apply]
        have : ∀ j, starRingEnd ℂ (z j) * z j = 1 := fun j => by
          rw [Complex.conj_mul', ht j]; norm_num
        simp [this]
      rw [h0, LinearMap.zero_apply] at h1
      exact hn.ne' (by exact_mod_cast h1.symm)
    · rwa [← peakForm_peak ht (hE hw) h]
  · simp only [torus, Set.mem_ofPred_eq, not_forall] at ht
    obtain ⟨j, hj⟩ := ht
    refine hyperplane_of_form (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).toLinearMap
      (fun h0 => ?_) fun w hw h => hj ?_
    · have := LinearMap.congr_fun h0 (EuclideanSpace.single j 1)
      simp at this
    · have hwj : w j = z j := by simpa using h
      rw [← hwj]
      exact hE hw j

/-- The map `x ↦ (exp(i x_1 / R), ..., exp(i x_n / R))` from `R^n` to the torus. -/
noncomputable def expMap (n : ℕ) (R : ℝ) (x : Rn n) : Cn n :=
  WithLp.toLp 2 fun j => Complex.exp (((x j / R : ℝ) : ℂ) * I)

theorem expMap_mem_torus (n : ℕ) (R : ℝ) (x : Rn n) : expMap n R x ∈ torus n := fun j => by
  simp only [expMap]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_expMap (n : ℕ) (R : ℝ) : Continuous (expMap n R) := by
  unfold expMap
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fun_prop

theorem expMap_injOn {n : ℕ} {R : ℝ} (hR : 0 < R) {x y : Rn n} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (h : expMap n R x = expMap n R y) : x = y := by
  have key : ∀ (v : Rn n), ‖v‖ ≤ R → ∀ j, |v j / R| ≤ 1 := fun v hv j => by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact ((PiLp.norm_apply_le v j).trans hv)
  have hpi := Real.two_le_pi
  ext j
  have hj : Complex.exp (((x j / R : ℝ) : ℂ) * I) = Complex.exp (((y j / R : ℝ) : ℂ) * I) := by
    have := congrArg (fun v : Cn n => v j) h
    simpa [expMap] using this
  have hx' := abs_le.1 (key x hx j)
  have hy' := abs_le.1 (key y hy j)
  have him : ∀ t : ℝ, ((t : ℂ) * I).im = t := fun t => by simp
  have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [him]; linarith) (by rw [him]; linarith)
    (by rw [him]; linarith) (by rw [him]; linarith) hj
  have h2 : x j / R = y j / R := by
    have := congrArg Complex.im this
    rwa [him, him] at this
  exact (div_left_inj₀ hR.ne').1 h2

/-- **Every compact subset of `R^n` is homeomorphic to a linearly convex compact subset of `C^n`**,
which can be taken inside the distinguished torus. -/
theorem exists_linConvex_homeomorph {n : ℕ} (hn : 0 < n) (X : Set (Rn n)) (hX : IsCompact X) :
    ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ torus n ∧ LinConvex K ∧ Nonempty (X ≃ₜ K) := by
  obtain ⟨R, hR, hXR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ X, ‖x‖ ≤ R := by
    obtain ⟨C, hC⟩ := hX.isBounded.exists_norm_le
    exact ⟨max C 1, lt_max_of_lt_right one_pos, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have hc : Continuous (fun x : X => expMap n R x) :=
    (continuous_expMap n R).comp continuous_subtype_val
  have hi : Function.Injective (fun x : X => expMap n R x) := fun x y h =>
    Subtype.ext (expMap_injOn hR (hXR _ x.2) (hXR _ y.2) h)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have hsub : Set.range (fun x : X => expMap n R x) ⊆ torus n := by
    rintro _ ⟨x, rfl⟩
    exact expMap_mem_torus n R x
  exact ⟨Set.range fun x : X => expMap n R x, isCompact_range hc, hsub,
    linConvex_of_subset_torus hn hsub, ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph⟩⟩

/-! ### Question 1 and Question 2 -/

section Cohomology

open CategoryTheory Opposite

/-- `H^i(X)` is nontrivial, for a family `H` of contravariant functors from topological spaces to
abelian groups (for instance the Čech, or the singular, cohomology functors). -/
def Nontriv (H : ℕ → TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ) (i : ℕ) (X : Type) [TopologicalSpace X] :
    Prop :=
  ¬ Limits.IsZero ((H i).obj (op (TopCat.of X)))

theorem Nontriv.congr (H : ℕ → TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ) (i : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : Nontriv H i X ↔ Nontriv H i Y :=
  not_congr (((H i).mapIso (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).op).symm
    ).isZero_iff

/-- Question 1 of the source in `C^n`: if `K ⊆ C^n` is a linearly convex compact set with
`H^i(K) ≠ 0`, is it true that `H^j(K) ≠ 0` for all `0 < j < i`? -/
def Question1 (n : ℕ) (H : ℕ → TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ) : Prop :=
  ∀ K : Set (Cn n), IsCompact K → LinConvex K → ∀ i, Nontriv H i K →
    ∀ j, 0 < j → j < i → Nontriv H j K

/-- A consequence of Question 2 of the source: if `K ⊆ R^N` is an `(N, m)`-convex compact set with
`H^i(K) ≠ 0` and `i > k`, then `H^l(K) ≠ 0` for some `l` in the first interval `(0; k]`.
The source has `k = [N / m]`; the author's monograph has `k = N - m - 1`. -/
def Question2 (N m k : ℕ) (H : ℕ → TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ) : Prop :=
  ∀ K : Set (Rn N), IsCompact K → PlaneConvex m K → ∀ i, Nontriv H i K → k < i →
    ∃ l, 0 < l ∧ l ≤ k ∧ Nontriv H l K

/-- For every `n ≥ 1` the sphere `S^{n-1}` is homeomorphic to a linearly convex compact subset of
`C^n`. -/
theorem sphere_linConvex {n : ℕ} (hn : 0 < n) :
    ∃ K : Set (Cn n), IsCompact K ∧ LinConvex K ∧ Nonempty (unitSphere n ≃ₜ K) := by
  obtain ⟨K, hK, -, hL, he⟩ := exists_linConvex_homeomorph hn (unitSphere n) (isCompact_sphere _ _)
  exact ⟨K, hK, hL, he⟩

/-- **Answer to Question 1: no, for every `n ≥ 3`.** The hypotheses on `H` are the textbook values
`H^{n-1}(S^{n-1}) ≠ 0` and `H^1(S^{n-1}) = 0`. -/
theorem question1_fails {n : ℕ} (hn : 3 ≤ n) (H : ℕ → TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (htop : Nontriv H (n - 1) (unitSphere n)) (hone : ¬ Nontriv H 1 (unitSphere n)) :
    ¬ Question1 n H := by
  intro hQ
  obtain ⟨K, hK, hL, ⟨e⟩⟩ := sphere_linConvex (n := n) (by omega)
  exact hone ((Nontriv.congr H 1 e).2 (hQ K hK hL (n - 1) ((Nontriv.congr H _ e).1 htop) 1
    one_pos (by omega)))

/-- The sphere `S^{n-1}` is homeomorphic to a `(2n, 2n-2)`-convex compact subset of `R^{2n}`. -/
theorem sphere_planeConvex {n : ℕ} (hn : 0 < n) :
    ∃ K : Set (Rn (2 * n)), IsCompact K ∧ PlaneConvex (2 * n - 2) K ∧
      Nonempty (unitSphere n ≃ₜ K) := by
  obtain ⟨K, hK, hL, ⟨e⟩⟩ := sphere_linConvex hn
  have hdim : finrank ℝ (Cn n) = finrank ℝ (Rn (2 * n)) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  let φ : Cn n ≃L[ℝ] Rn (2 * n) := ContinuousLinearEquiv.ofFinrankEq hdim
  refine ⟨φ '' K, hK.image φ.continuous, fun x hx => ?_, ⟨e.trans (φ.toHomeomorph.image K)⟩⟩
  have hx' : φ.symm x ∉ K := fun h => hx ⟨_, h, φ.apply_symm_apply x⟩
  obtain ⟨P, hzP, hP, hd⟩ := hL _ hx'
  refine ⟨AffineSubspace.mk' x ((P.direction.restrictScalars ℝ).map φ.toLinearEquiv.toLinearMap),
    AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk', LinearEquiv.finrank_map_eq]
    have : finrank ℝ (P.direction.restrictScalars ℝ) = 2 * finrank ℂ P.direction :=
      finrank_real_of_complex P.direction
    omega
  · rw [Set.disjoint_left]
    rintro _ hy ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_map] at hy
    obtain ⟨v, hv, hvy⟩ := hy
    have hv' : v = w - φ.symm x := by
      apply φ.injective
      rw [map_sub, φ.apply_symm_apply]
      exact hvy
    have hwP : w ∈ P := by
      have : w -ᵥ φ.symm x ∈ P.direction := by
        rw [vsub_eq_sub, ← hv']
        exact hv
      simpa using AffineSubspace.vadd_mem_of_mem_direction this hzP
    exact Set.disjoint_left.1 hd hwP hw

/-- **Answer to Question 2: no, for `(N, m) = (2n, 2n-2)` and every `n ≥ 3`**, under both versions
of the interval length: `[N / m] = N - m - 1 = 1`. -/
theorem question2_fails {n : ℕ} (hn : 3 ≤ n) (H : ℕ → TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (htop : Nontriv H (n - 1) (unitSphere n)) (hone : ¬ Nontriv H 1 (unitSphere n)) :
    ¬ Question2 (2 * n) (2 * n - 2) (2 * n / (2 * n - 2)) H ∧
      ¬ Question2 (2 * n) (2 * n - 2) (2 * n - (2 * n - 2) - 1) H := by
  have h1 : 2 * n / (2 * n - 2) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h2 : 2 * n - (2 * n - 2) - 1 = 1 := by omega
  rw [h1, h2, and_self]
  intro hQ
  obtain ⟨K, hK, hL, ⟨e⟩⟩ := sphere_planeConvex (n := n) (by omega)
  obtain ⟨l, hl0, hl1, hl⟩ := hQ K hK hL (n - 1) ((Nontriv.congr H _ e).1 htop) (by omega)
  obtain rfl : l = 1 := by omega
  exact hone ((Nontriv.congr H 1 e).2 hl)

/-- The hypotheses of `question1_fails` and `question2_fails` are consistent. -/
theorem hypotheses_consistent {n : ℕ} (hn : 3 ≤ n) :
    ∃ H : ℕ → TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℤ,
      Nontriv H (n - 1) (unitSphere n) ∧ ¬ Nontriv H 1 (unitSphere n) := by
  refine ⟨fun i => (Functor.const _).obj (if i = 1 then ModuleCat.of ℤ PUnit
    else ModuleCat.of ℤ ℤ), ?_, ?_⟩
  · have h : n - 1 ≠ 1 := by omega
    simp only [Nontriv, Functor.const_obj_obj, ite_eq_right h]
    intro h0
    have := ModuleCat.subsingleton_of_isZero h0
    exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)
  · simp only [Nontriv, Functor.const_obj_obj, ite_true, not_not]
    exact ModuleCat.isZero_of_subsingleton _

end Cohomology

/-! ### Question 8 -/

section Question8

open Polynomial

/-- The rational normal curve `t ↦ (t, t^2, ..., t^n)`. -/
noncomputable def curve (n : ℕ) (t : ℂ) : Cn n := WithLp.toLp 2 fun j => t ^ (j.val + 1)

/-- The disc `{(t, t^2, ..., t^n) : |t| ≤ 1}`. -/
noncomputable def normalDisc (n : ℕ) : Set (Cn n) := curve n '' closedBall 0 1

theorem isCompact_normalDisc (n : ℕ) : IsCompact (normalDisc n) := by
  refine (isCompact_closedBall _ _).image ?_
  unfold curve
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fun_prop)

/-- The polynomial `t ↦ f(t, t^2, ..., t^n) - c`. -/
noncomputable def pullback {n : ℕ} (f : Dual ℂ (Cn n)) (c : ℂ) : ℂ[X] :=
  ∑ j : Fin n, C (f (EuclideanSpace.single j 1)) * X ^ (j.val + 1) - C c

theorem form_apply {n : ℕ} (f : Dual ℂ (Cn n)) (w : Cn n) :
    f w = ∑ j, f (EuclideanSpace.single j 1) * w j := by
  have hw : w = ∑ j, w j • (EuclideanSpace.single j (1 : ℂ) : Cn n) := by
    have := (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr w
    simpa using this.symm
  conv_lhs => rw [hw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem eval_pullback {n : ℕ} (f : Dual ℂ (Cn n)) (c t : ℂ) :
    (pullback f c).eval t = f (curve n t) - c := by
  rw [form_apply, pullback, eval_sub, eval_C, eval_finsetSum]
  simp [curve]

theorem coeff_pullback {n : ℕ} (f : Dual ℂ (Cn n)) (c : ℂ) (j : Fin n) :
    (pullback f c).coeff (j.val + 1) = f (EuclideanSpace.single j 1) := by
  rw [pullback, coeff_sub, coeff_C_succ, sub_zero, finsetSum_coeff,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    exact fun h => hij (Fin.ext (by omega))
  · simp

theorem coeff_zero_pullback {n : ℕ} (f : Dual ℂ (Cn n)) (c : ℂ) :
    (pullback f c).coeff 0 = -c := by
  rw [pullback, coeff_sub, coeff_C_zero, finsetSum_coeff, Finset.sum_eq_zero, zero_sub]
  intro i _
  simp

theorem natDegree_pullback_le {n : ℕ} (f : Dual ℂ (Cn n)) (c : ℂ) :
    (pullback f c).natDegree ≤ n := by
  refine (natDegree_sub_C).trans_le (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem exists_single_ne_zero {n : ℕ} {f : Dual ℂ (Cn n)} (hf : f ≠ 0) :
    ∃ j, f (EuclideanSpace.single j 1) ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (LinearMap.ext fun w => by simp [form_apply f w, h])

theorem pullback_ne_zero {n : ℕ} {f : Dual ℂ (Cn n)} (hf : f ≠ 0) (c : ℂ) : pullback f c ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_single_ne_zero hf
  intro h
  rw [← coeff_pullback f c j, h, coeff_zero] at hj
  exact hj rfl

/-- A proper affine subspace of `C^n` meets the disc in a finite set. -/
theorem normalDisc_inter_finite {n : ℕ} (L : AffineSubspace ℂ (Cn n))
    (hL : finrank ℂ L.direction < n) : (normalDisc n ∩ L).Finite := by
  rcases Set.eq_empty_or_nonempty (normalDisc n ∩ (L : Set (Cn n))) with h | ⟨z, -, hz⟩
  · rw [h]; exact Set.finite_empty
  have hlt : L.direction < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top, finrank_euclideanSpace_fin] at hL
    exact lt_irrefl _ hL
  obtain ⟨f, hf, hle⟩ := L.direction.exists_le_ker_of_lt_top hlt
  refine ((pullback f (f z)).roots.toFinset.finite_toSet.image (curve n)).subset ?_
  rintro _ ⟨⟨t, -, rfl⟩, ht⟩
  refine ⟨t, ?_, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (pullback_ne_zero hf _), IsRoot.def,
    eval_pullback, ← map_sub]
  exact hle (AffineSubspace.vsub_mem_direction ht hz)

/-- A finite set is linearly convex inside every plane of positive dimension. -/
theorem linConvexIn_of_finite {n : ℕ} {L : AffineSubspace ℂ (Cn n)}
    (hL : 0 < finrank ℂ L.direction) {E : Set (Cn n)} (hE : E.Finite) (hEL : E ⊆ L) :
    LinConvexIn L E := by
  intro z hz hzE
  obtain ⟨v₀, hv₀⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hL
  have : Finite E := hE
  let v : Option E → L.direction := fun o => o.elim v₀ fun w =>
    ⟨(w : Cn n) -ᵥ z, AffineSubspace.vsub_mem_direction (hEL w.2) hz⟩
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) v (by
    rintro (_ | w)
    · exact hv₀
    · intro h
      have h1 : (w : Cn n) -ᵥ z = 0 := congrArg Subtype.val h
      rw [vsub_eq_zero_iff_eq] at h1
      exact hzE (h1 ▸ w.2))
  have hf0 : f ≠ 0 := fun h => hf none (by rw [h]; rfl)
  refine ⟨AffineSubspace.mk' z ((LinearMap.ker f).map L.direction.subtype), ?_,
    AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
  · intro w hw
    rw [AffineSubspace.mem_mk', Submodule.mem_map] at hw
    obtain ⟨u, -, hu⟩ := hw
    have : w -ᵥ z ∈ L.direction := hu ▸ u.2
    simpa using AffineSubspace.vadd_mem_of_mem_direction this hz
  · rw [AffineSubspace.direction_mk', Submodule.finrank_map_subtype_eq,
      Dual.finrank_ker_add_one_of_ne_zero hf0]
  · rw [Set.disjoint_left]
    intro w hw hwE
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_map] at hw
    obtain ⟨u, hu, huw⟩ := hw
    refine hf (some ⟨w, hwE⟩) ?_
    have : v (some ⟨w, hwE⟩) = u := Subtype.ext huw.symm
    rw [this]
    exact hu

theorem one_lt_norm_prod (s : Multiset ℂ) (hs : s ≠ 0) (h : ∀ x ∈ s, 1 < ‖x‖) : 1 < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self a s)
    rcases eq_or_ne s 0 with rfl | hs'
    · simpa using ha
    · have := ih hs' fun x hx => h x (Multiset.mem_cons_of_mem hx)
      nlinarith

/-- For `n ≥ 2` the disc is not linearly convex: every complex hyperplane through `(0, ..., 0, 1)`
meets it, by Vieta's formula for the product of the roots. -/
theorem not_linConvex_normalDisc {n : ℕ} (hn : 2 ≤ n) : ¬ LinConvex (normalDisc n) := by
  intro h
  let last : Fin n := ⟨n - 1, by omega⟩
  let z : Cn n := EuclideanSpace.single last 1
  have hz : z ∉ normalDisc n := by
    rintro ⟨t, -, ht⟩
    have h0 : t = 0 := by
      have := congrArg (fun v : Cn n => v ⟨0, by omega⟩) ht
      have hne : (⟨0, by omega⟩ : Fin n) ≠ last := by
        simp only [last, ne_eq, Fin.mk.injEq]; omega
      simpa [curve, z, hne] using this
    have := congrArg (fun v : Cn n => v last) ht
    simp [curve, z, h0] at this
  obtain ⟨H, hzH, hH, hd⟩ := h z hz
  obtain ⟨f, hf, hmem⟩ := form_of_hyperplane hzH hH
  -- it suffices to find a root of the pulled back polynomial in the closed unit disc
  suffices hroot : ∃ t, ‖t‖ ≤ 1 ∧ (pullback f (f z)).eval t = 0 by
    obtain ⟨t, ht, h0⟩ := hroot
    rw [eval_pullback, sub_eq_zero] at h0
    exact Set.disjoint_left.1 hd (hmem _ h0) ⟨t, by simpa using ht, rfl⟩
  rcases eq_or_ne (f z) 0 with hc | hc
  · exact ⟨0, by simp, by rw [← coeff_zero_eq_eval_zero, coeff_zero_pullback, hc, neg_zero]⟩
  · have hcoeff : (pullback f (f z)).coeff n = f z := by
      have := coeff_pullback f (f z) last
      have hl : last.val + 1 = n := by simp only [last]; omega
      rwa [hl] at this
    have hdeg : (pullback f (f z)).natDegree = n :=
      natDegree_eq_of_le_of_coeff_ne_zero (natDegree_pullback_le _ _) (by rwa [hcoeff])
    have hs := (IsAlgClosed.splits (pullback f (f z)))
    have hprod := hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [coeff_zero_pullback, leadingCoeff, hdeg, hcoeff] at hprod
    have hnorm : ‖(pullback f (f z)).roots.prod‖ = 1 := by
      have := congrArg norm hprod
      rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
      exact mul_left_cancel₀ (norm_ne_zero_iff.2 hc) (by rw [← this, mul_one])
    by_contra hno
    push Not at hno
    refine absurd hnorm (one_lt_norm_prod _ (fun h0 => ?_) fun x hx => ?_).ne'
    · have := hs.natDegree_eq_card_roots
      rw [hdeg, h0, Multiset.card_zero] at this
      omega
    · by_contra hx1
      exact hno x (not_lt.1 hx1) (isRoot_of_mem_roots hx)

/-- **Answer to Question 8: no, for all `1 < m < n`.** There is a compact set `K ⊆ C^n`, all of
whose sections by complex `m`-planes are linearly convex, which is not linearly convex. -/
theorem question8_fails {n m : ℕ} (hm : 1 < m) (hmn : m < n) :
    ∃ K : Set (Cn n), IsCompact K ∧
      (∀ L : AffineSubspace ℂ (Cn n), finrank ℂ L.direction = m → LinConvexIn L (K ∩ L)) ∧
      ¬ LinConvex K :=
  ⟨normalDisc n, isCompact_normalDisc n, fun L hL => linConvexIn_of_finite (by omega)
    (normalDisc_inter_finite L (by omega)) Set.inter_subset_right,
    not_linConvex_normalDisc (by omega)⟩

end Question8

/-! ### Question 9: the boundary version is true -/

section Question9

open Filter Topology

theorem exists_submodule_between {n : ℕ} (S : Submodule ℂ (Cn n)) {m : ℕ} (h1 : finrank ℂ S ≤ m)
    (h2 : m ≤ n) : ∃ W : Submodule ℂ (Cn n), S ≤ W ∧ finrank ℂ W = m := by
  induction m, h1 using Nat.le_induction with
  | base => exact ⟨S, le_rfl, rfl⟩
  | succ k hk ih =>
    obtain ⟨W, hSW, hW⟩ := ih (by omega)
    have hne : W ≠ ⊤ := fun h => by
      rw [h, finrank_top, finrank_euclideanSpace_fin] at hW
      omega
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra hcon
      push Not at hcon
      exact hne (Submodule.eq_top_iff'.2 hcon)
    refine ⟨W ⊔ Submodule.span ℂ {v}, hSW.trans le_sup_left, ?_⟩
    have hlt : W < W ⊔ Submodule.span ℂ {v} := by
      refine lt_of_le_of_ne le_sup_left fun h => hv ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have a := Submodule.finrank_lt_finrank_of_lt hlt
    have b := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span ℂ {v})
    have c : finrank ℂ (Submodule.span ℂ {v}) ≤ 1 := by
      have := finrank_span_finset_le_card (R := ℂ) ({v} : Finset (Cn n))
      rwa [Finset.coe_singleton, Finset.card_singleton] at this
    omega

/-- If the complex line `λ ↦ u + λ w` stays outside the open ball of radius `‖u‖`, then `w ⊥ u`. -/
theorem inner_eq_zero_of_norm_le {n : ℕ} {u w : Cn n} (h : ∀ c : ℂ, ‖u‖ ≤ ‖u + c • w‖) :
    inner ℂ u w = 0 := by
  by_contra hne
  have hw : w ≠ 0 := fun h0 => hne (by rw [h0, inner_zero_right])
  have hwpos : 0 < ‖w‖ ^ 2 := by positivity
  set a : ℂ := inner ℂ u w with ha
  have hapos : 0 < ‖a‖ ^ 2 := by positivity
  have hsq := norm_add_sq (𝕜 := ℂ) u ((-(starRingEnd ℂ a) / (‖w‖ ^ 2 : ℝ) : ℂ) • w)
  have hge := pow_le_pow_left₀ (norm_nonneg u) (h (-(starRingEnd ℂ a) / (‖w‖ ^ 2 : ℝ) : ℂ)) 2
  rw [hsq, inner_smul_right, ← ha, norm_smul, mul_pow, norm_div, norm_neg, RCLike.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg hwpos.le] at hge
  have hre : RCLike.re (-(starRingEnd ℂ a) / ((‖w‖ ^ 2 : ℝ) : ℂ) * a) = -(‖a‖ ^ 2 / ‖w‖ ^ 2) := by
    have : -(starRingEnd ℂ a) / ((‖w‖ ^ 2 : ℝ) : ℂ) * a = ((-(‖a‖ ^ 2 / ‖w‖ ^ 2) : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, neg_mul, Complex.conj_mul']
      push_cast
      ring
    rw [this]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
  rw [hre, div_pow, div_mul_eq_mul_div, pow_two (‖w‖ ^ 2), mul_div_mul_right _ _ hwpos.ne'] at hge
  have : 0 < ‖a‖ ^ 2 / ‖w‖ ^ 2 := div_pos hapos hwpos
  linarith

/-- At a point `p + u ∉ D` of the boundary sphere of a ball `B(p, ‖u‖) ⊆ D`, the complex tangent
hyperplane of the ball does not meet `D`. -/
theorem tangent_avoids {n m : ℕ} (hm : 1 < m) (hmn : m < n) {D : Set (Cn n)}
    (hsec : ∀ L : AffineSubspace ℂ (Cn n), finrank ℂ L.direction = m → LinConvexIn L (D ∩ L))
    {p u : Cn n} (hu : u ≠ 0) (hball : ball p ‖u‖ ⊆ D) (hq : p + u ∉ D)
    {v : Cn n} (hv : inner ℂ u v = 0) : p + u + v ∉ D := by
  obtain ⟨W, hSW, hW⟩ := exists_submodule_between (Submodule.span ℂ {u, v}) (m := m)
    ((by
      have := finrank_span_finset_le_card (R := ℂ) ({u, v} : Finset (Cn n))
      rw [Finset.coe_pair] at this
      exact this.trans (Finset.card_le_two.trans hm))) hmn.le
  have huW : u ∈ W := hSW (Submodule.subset_span (by simp))
  have hvW : v ∈ W := hSW (Submodule.subset_span (by simp))
  have hL : finrank ℂ (AffineSubspace.mk' (p + u) W).direction = m := by
    rw [AffineSubspace.direction_mk', hW]
  obtain ⟨N, hNL, hqN, hN, hd⟩ := hsec _ hL (p + u) (AffineSubspace.self_mem_mk' _ _)
    fun h => hq h.1
  rw [hL] at hN
  have hNW : N.direction ≤ W := by
    have := AffineSubspace.direction_le hNL
    rwa [AffineSubspace.direction_mk'] at this
  -- points of `N` lie outside `D`
  have hout : ∀ w ∈ N.direction, p + u + w ∉ D := fun w hw hD => by
    have hmem : p + u + w ∈ N := by
      have := AffineSubspace.vadd_mem_of_mem_direction hw hqN
      rwa [vadd_eq_add, add_comm] at this
    exact Set.disjoint_left.1 hd hmem ⟨hD, hNL hmem⟩
  -- directions of `N` are orthogonal to `u`
  have horth : ∀ w ∈ N.direction, inner ℂ u w = 0 := fun w hw => by
    refine inner_eq_zero_of_norm_le fun c => ?_
    by_contra hlt
    refine hout (c • w) (N.direction.smul_mem c hw) (hball ?_)
    rw [mem_ball, dist_eq_norm]
    have : p + u + c • w - p = u + c • w := by abel
    rw [this]
    exact not_le.1 hlt
  let T : Submodule ℂ (Cn n) := W ⊓ LinearMap.ker (innerSL ℂ u).toLinearMap
  have hNT : N.direction ≤ T := fun w hw => ⟨hNW hw, by simpa using horth w hw⟩
  have hTW : T < W := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : u ∈ T := by rw [h]; exact huW
    have h0 : inner ℂ u u = 0 := by simpa using this.2
    exact hu (inner_self_eq_zero.1 h0)
  have hfin := Submodule.finrank_lt_finrank_of_lt hTW
  have hEq : N.direction = T := by
    refine Submodule.eq_of_le_of_finrank_eq hNT ?_
    have := Submodule.finrank_mono hNT
    omega
  refine hout v ?_
  rw [hEq]
  exact ⟨hvW, by simpa using hv⟩

/-- **Question 9, boundary version.** Let `D ⊆ C^n` be open and let all its sections by complex
`m`-planes be linearly convex, `1 < m < n`. Then every boundary point of `D` lies on a complex
hyperplane that does not meet `D` (that is, `D` is weakly linearly convex). -/
theorem question9_boundary {n m : ℕ} (hm : 1 < m) (hmn : m < n) {D : Set (Cn n)} (hD : IsOpen D)
    (hsec : ∀ L : AffineSubspace ℂ (Cn n), finrank ℂ L.direction = m → LinConvexIn L (D ∩ L)) :
    ∀ z ∈ frontier D, ∃ H : AffineSubspace ℂ (Cn n), z ∈ H ∧
      finrank ℂ H.direction + 1 = n ∧ Disjoint (H : Set (Cn n)) D := by
  intro z hz
  rw [hD.frontier_eq] at hz
  obtain ⟨hzcl, hzD⟩ := hz
  obtain ⟨p, hp, hpz⟩ := mem_closure_iff_seq_limit.1 hzcl
  -- nearest points of the complement
  have hne : (Dᶜ).Nonempty := ⟨z, hzD⟩
  have hq : ∀ k, ∃ q ∈ Dᶜ, infDist (p k) Dᶜ = dist (p k) q := fun k =>
    hD.isClosed_compl.exists_infDist_eq_dist hne (p k)
  choose q hqD hqd using hq
  have hdist : ∀ k, dist (p k) (q k) ≤ dist (p k) z := fun k => by
    rw [← hqd k]; exact infDist_le_dist_of_mem hzD
  have hu0 : ∀ k, q k - p k ≠ 0 := fun k h => by
    rw [sub_eq_zero] at h
    exact hqD k (h ▸ hp k)
  have hball : ∀ k, ball (p k) ‖q k - p k‖ ⊆ D := fun k w hw => by
    by_contra hwD
    have h1 : infDist (p k) Dᶜ ≤ dist (p k) w := infDist_le_dist_of_mem hwD
    rw [hqd k, dist_comm (p k) w, dist_comm (p k) (q k), dist_eq_norm (q k)] at h1
    exact absurd (mem_ball.1 hw) (not_lt.2 h1)
  have havoid : ∀ k v, inner ℂ (q k - p k) v = 0 → q k + v ∉ D := fun k v hv => by
    have := tangent_avoids hm hmn hsec (hu0 k) (hball k) (by simpa using hqD k) hv
    simpa using this
  have hd0 : Tendsto (fun k => dist (p k) z) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hpz
  have hqz : Tendsto q atTop (𝓝 z) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => ?_) (by simpa using hd0.add hd0))
    calc dist (q k) z ≤ dist (q k) (p k) + dist (p k) z := dist_triangle _ _ _
      _ ≤ dist (p k) z + dist (p k) z := by
        rw [dist_comm (q k)]
        exact add_le_add_left (hdist k) _
  -- unit normals and a convergent subsequence
  let e : ℕ → Cn n := fun k => ((‖q k - p k‖ : ℝ) : ℂ)⁻¹ • (q k - p k)
  have hnorm : ∀ k, ‖q k - p k‖ ≠ 0 := fun k => norm_ne_zero_iff.2 (hu0 k)
  have he : ∀ k, e k ∈ sphere (0 : Cn n) 1 := fun k => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (hnorm k)]
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Cn n) 1).tendsto_subseq he
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha1]; exact one_ne_zero)
  have hea : ∀ k v, inner ℂ (e k) v = 0 → q k + v ∉ D := fun k v hv => by
    refine havoid k v ?_
    rw [inner_smul_left, mul_eq_zero] at hv
    refine hv.resolve_left ?_
    rw [map_inv₀, Complex.conj_ofReal]
    exact inv_ne_zero (Complex.ofReal_ne_zero.2 (hnorm k))
  -- the limit hyperplane avoids `D`
  have hlimit : ∀ v, inner ℂ a v = 0 → z + v ∉ D := fun v hv hvD => by
    have hcont : Tendsto (fun k => q (φ k) + (v - inner ℂ (e (φ k)) v • e (φ k))) atTop
        (𝓝 (z + (v - inner ℂ a v • a))) := by
      refine (hqz.comp hφ.tendsto_atTop).add (tendsto_const_nhds.sub ?_)
      exact (hlim.inner tendsto_const_nhds).smul hlim
    rw [hv, zero_smul, sub_zero] at hcont
    obtain ⟨k, hk⟩ := (hcont.eventually (hD.mem_nhds hvD)).exists
    refine hea (φ k) _ ?_ hk
    have h1 : inner ℂ (e (φ k)) (e (φ k)) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.1 (he (φ k))]
      simp
    rw [inner_sub_right, inner_smul_right, h1, mul_one, sub_self]
  refine hyperplane_of_form (innerSL ℂ a).toLinearMap (fun h0 => ?_) fun w hw h => ?_
  · have : inner ℂ a a = (0 : ℂ) := by simpa using LinearMap.congr_fun h0 a
    exact ha0 (inner_self_eq_zero.1 this)
  · refine hlimit (w - z) ?_ (by simpa using hw)
    rw [inner_sub_right, sub_eq_zero]
    simpa using h

end Question9

end LinearConvexity
