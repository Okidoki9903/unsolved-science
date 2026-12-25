import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

namespace NSC
open Filter
open scoped Topology ZeroAtInfty

abbrev Seq := C₀(ℕ, ℝ)

theorem value_bound (b : Seq) (j : ℕ) : ‖b j‖ ≤ ‖b‖ :=
  BoundedContinuousFunction.norm_coe_le_norm b.toBCF j

noncomputable def radius (k : ℕ) : ℝ := (1/2)^(k+1)

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

theorem radius_le_half (k : ℕ) : radius k ≤ 1/2 := by
  rw [radius, pow_succ]
  have h : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem radius_lt_one (k : ℕ) : radius k < 1 := by
  linarith [radius_le_half k]

theorem radius_limit : Tendsto radius atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => (1/2:ℝ)^(k+1)) atTop (𝓝 0)
  simp only [pow_succ]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (1/2)

noncomputable def series (b : Seq) (r : ℝ) (offset : ℕ := 0) : ℝ :=
  ∑' j : ℕ, b (j+offset) * r^(j+1)

theorem summable_term (b : Seq) {r : ℝ} (hr : 0 ≤ r) (hR : r < 1) (a : ℕ) :
    Summable (fun j : ℕ => b (j+a) * r^(j+1)) := by
  have h := (hasSum_geometric_of_lt_one hr hR).summable.mul_left (‖b‖*r)
  apply h.of_norm_bounded
  intro j
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hr _), pow_succ]
  calc
    ‖b (j+a)‖ * (r ^ j * r) ≤ ‖b‖ * (r ^ j * r) :=
      mul_le_mul_of_nonneg_right (value_bound b _) (by positivity)
    _ = (‖b‖*r) * r^j := by ring

theorem series_bound (b : Seq) {r : ℝ} (hr : 0 ≤ r) (hR : r < 1) (a : ℕ) :
    ‖series b r a‖ ≤ ‖b‖ * r / (1-r) := by
  have h := (hasSum_geometric_of_lt_one hr hR).mul_left (‖b‖ * r)
  have hd : ∀ (j : ℕ), ‖b (j+a) * r^(j+1)‖ ≤ (‖b‖*r)*r^j := by
    intro j
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hr _), pow_succ]
    calc
      ‖b (j+a)‖ * (r ^ j * r) ≤ ‖b‖ * (r ^ j * r) :=
        mul_le_mul_of_nonneg_right (value_bound b _) (by positivity)
      _ = (‖b‖*r) * r^j := by ring
  have hs := h.summable.of_nonneg_of_le (fun j => norm_nonneg (b (j+a) * r^(j+1))) hd
  calc
    ‖series b r a‖ ≤ ∑' j : ℕ, ‖b (j+a) * r^(j+1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j : ℕ, (‖b‖*r)*r^j := hs.tsum_le_tsum hd h.summable
    _ = ‖b‖ * r / (1-r) := by rw [h.tsum_eq, div_eq_mul_inv]

theorem series_limit (b : Seq) (a : ℕ) :
    Tendsto (fun k => series b (radius k) a) atTop (𝓝 0) := by
  apply squeeze_zero_norm
  · exact fun k => series_bound b (le_of_lt (radius_pos k)) (radius_lt_one k) a
  · convert (radius_limit.const_mul ‖b‖).div (tendsto_const_nhds.sub radius_limit)
      (by norm_num : (1:ℝ)-0 ≠ 0) using 1; simp

theorem leading_term (b : Seq) {r : ℝ} (hr : 0 ≤ r) (hR : r < 1) (n : ℕ)
    (hn : ∀ j < n, b j = 0) :
    series b r 0 = r^(n+1) * (b n + series b r (n+1)) := by
  have h := (summable_term b hr hR 0).sum_add_tsum_nat_add (n+1)
  simp only [Nat.add_zero] at h
  have pref : (∑ j ∈ Finset.range (n+1), b j * r^(j+1)) = b n * r^(n+1) := by
    apply Finset.sum_eq_single n
    · intro j hj hne
      rw [hn j (by have q := Finset.mem_range.mp hj; omega), zero_mul]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [pref] at h
  have tail : (∑' j : ℕ, b (j+(n+1)) * r^(j+(n+1)+1)) =
      r^(n+1) * series b r (n+1) := by
    unfold series
    rw [← tsum_mul_left]
    congr 1
    funext j
    have e : j+(n+1)+1 = (n+1)+(j+1) := by omega
    rw [e, pow_add]
    ring
  rw [tail] at h
  change (∑' j : ℕ, b j * r^(j+1)) = _
  rw [← h]
  ring

theorem eventual_nonzero_series (b : Seq) (hb : b ≠ 0) :
    ∀ᶠ k in atTop, series b (radius k) 0 ≠ 0 := by
  classical
  have hn : ∃ n, b n ≠ 0 := by
    by_contra! h
    apply hb
    ext k
    simpa using h k
  let n := Nat.find hn
  have hn0 : b n ≠ 0 := Nat.find_spec hn
  have hbefore : ∀ j < n, b j = 0 := by
    intro j hj
    simpa using Nat.find_min hn hj
  have hlim := (series_limit b (n+1)).const_add (b n)
  have be : ∀ᶠ k in atTop, b n + series b (radius k) (n+1) ≠ 0 := by
    have lim : Tendsto (fun k => b n + series b (radius k) (n+1)) atTop (𝓝 (b n)) := by simpa using hlim
    exact lim (isOpen_compl_singleton.mem_nhds (by simpa using hn0) :
      ({0} : Set ℝ)ᶜ ∈ 𝓝 (b n))
  filter_upwards [be] with k hk
  rw [leading_term b (le_of_lt (radius_pos k)) (radius_lt_one k) n hbefore]
  exact mul_ne_zero (pow_ne_zero _ (ne_of_gt (radius_pos k))) hk


/-- The odd sample coordinates are a bounded linear map of the anchor sequence. -/
noncomputable def encodeTailLinear : Seq →ₗ[ℝ] Seq where
  toFun b :=
    { toFun := fun k => series b (radius k) 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        exact series_limit b 0 }
  map_add' a b := by
    ext k
    change (∑' j : ℕ, (a j + b j) * radius k ^ (j+1)) = _
    simp only [add_mul]
    have ha := summable_term a (le_of_lt (radius_pos k)) (radius_lt_one k) 0
    have hb := summable_term b (le_of_lt (radius_pos k)) (radius_lt_one k) 0
    simp only [Nat.add_zero] at ha hb
    exact ha.tsum_add hb
  map_smul' c b := by
    ext k
    change (∑' j : ℕ, (c * b j) * radius k ^ (j+1)) = c * (∑' j : ℕ, b j * radius k ^ (j+1))
    simp only [mul_assoc, tsum_mul_left]

noncomputable def encodeTail : Seq →L[ℝ] Seq :=
  encodeTailLinear.mkContinuous 1 <| by
    intro b
    rw [one_mul]
    change ‖(encodeTailLinear b).toBCF‖ ≤ ‖b‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg b)).mpr
    intro k
    change ‖series b (radius k) 0‖ ≤ ‖b‖
    refine (series_bound b (le_of_lt (radius_pos k)) (radius_lt_one k) 0).trans ?_
    apply (div_le_iff₀ (by linarith [radius_lt_one k])).2
    nlinarith [mul_le_mul_of_nonneg_left (radius_le_half k) (norm_nonneg b)]

/-- The graph coder retains its input in the even-sample component. -/
noncomputable def encode : Seq →L[ℝ] Seq × Seq :=
  (ContinuousLinearMap.id ℝ Seq).prod encodeTail

theorem not_finite_seq : ¬ Module.Finite ℝ Seq := by
  intro h
  let v (i : ℕ) : Seq :=
    { toFun := Pi.single i 1
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop i] with n hn
        simp [Pi.single_eq_of_ne (ne_of_gt hn)] }
  let Q : Seq →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hLI : LinearIndependent ℝ (Q ∘ v) := Pi.linearIndependent_single_one ℕ ℝ
  have hLI' : LinearIndependent ℝ v := hLI.of_comp Q
  exact Infinite.not_finite hLI'.finite

/-- Given bounded interpolation on a sample sequence, the closed projected
subspace has eventually nonzero values on the selected odd samples. -/
theorem subspace_of_interpolation
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (X : Submodule ℝ C(T, ℝ)) (t : ℕ → T) (p : T) (ht : Tendsto t atTop (𝓝 p))
    (S : Seq × Seq →L[ℝ] X) (A : X →L[ℝ] Seq)
    (left : ∀ x : Seq × Seq, A (S x) = x.1)
    (sample : ∀ (x : Seq × Seq) n, (S x : C(T, ℝ)) (t n) = x.2 n) :
    ∃ Y : Submodule ℝ X,
      IsClosed (Y : Set X) ∧ ¬ Module.Finite ℝ Y ∧
      (∃ P : X →L[ℝ] X, LinearMap.range P.toLinearMap = Y ∧ ∀ x, P (P x) = P x) ∧
      ∃ u : ℕ → T, Tendsto u atTop (𝓝 p) ∧
        ∀ y : Y, y ≠ 0 → ∀ᶠ k in atTop, ((y : X) : C(T, ℝ)) (u k) ≠ 0 := by
  let J := S.comp encode
  have hJ (b : Seq) : A (J b) = b := left (encode b)
  have hJi : Function.Injective J := Function.LeftInverse.injective hJ
  let P := J.comp A
  have hP (x : X) : P (P x) = P x := by
    change J (A (J (A x))) = _
    rw [hJ]
    rfl
  let Y := J.toLinearMap.range
  have hy : (↑Y : Set X) = ↑(P - ContinuousLinearMap.id ℝ X).toLinearMap.ker := by
    ext x
    change (∃ b, J b = x) ↔ P x - x = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨b, rfl⟩
      show J (A (J b)) = J b
      rw [hJ]
    · intro h
      exact ⟨A x, h⟩
  refine ⟨Y, ?_, ?_, ⟨P, ?_, hP⟩, t, ht, ?_⟩
  · rw [hy]
    exact (P - ContinuousLinearMap.id ℝ X).isClosed_ker
  · intro h
    let hF : FiniteDimensional ℝ J.toLinearMap.range := h
    exact not_finite_seq (@FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _
      J.toLinearMap.rangeRestrict
      (fun a b hab => hJi (congrArg Subtype.val hab)) hF)
  · ext x
    change (∃ b, P b = x) ↔ (∃ b, J b = x)
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨A b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨J b, by show J (A (J b)) = J b; rw [hJ]⟩
  · intro y hn
    obtain ⟨b, hb⟩ := y.property
    have bn : b ≠ 0 := by
      intro b0
      apply hn
      apply Subtype.ext
      change (y : X) = 0
      rw [← hb, b0, map_zero]
    have key (n : ℕ) : ((y : X) : C(T, ℝ)) (t n) = series b (radius n) 0 := by
      rw [← hb]
      exact sample (encode b) n
    filter_upwards [eventual_nonzero_series b bn] with n h
    simpa only [key] using h


/-- A sequence of sample points ending at a common zero defines bounded sampling. -/
noncomputable def evaluation
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (X : Submodule ℝ C(T, ℝ)) (t : ℕ → T) (p : T) (ht : Tendsto t atTop (𝓝 p))
    (hz : ∀ x : X, (x : C(T, ℝ)) p = 0) : X →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        { toFun := fun k => (x : C(T, ℝ)) (t k)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
            change Tendsto ((x : C(T, ℝ)) ∘ t) atTop (𝓝 0)
            rw [← hz x]
            exact ((x : C(T, ℝ)).continuous.tendsto p).comp ht }
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (by
      intro x
      rw [one_mul]
      change ‖(show Seq from _).toBCF‖ ≤ ‖x‖
      apply (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
      exact fun k => ContinuousMap.norm_coe_le_norm (x : C(T, ℝ)) (t k))

def interleave (x : Seq × Seq) (k : ℕ) : ℝ :=
  if k % 2 = 0 then x.1 (k/2) else x.2 (k/2)

theorem toInfinity_div2 : Tendsto (fun n : ℕ => n/2) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨2*b, fun a ha => by omega⟩

noncomputable def join : (Seq × Seq) →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        { toFun := interleave x
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            have h₀ := zero_at_infty x.1
            have h₁ := zero_at_infty x.2
            rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h₀ h₁ ⊢
            have hh₀ := h₀.comp toInfinity_div2
            have hh₁ := h₁.comp toInfinity_div2
            apply Metric.tendsto_nhds.2
            intro e he
            filter_upwards [Metric.tendsto_nhds.1 hh₀ e he, Metric.tendsto_nhds.1 hh₁ e he] with n h0 h1
            unfold interleave
            split <;> assumption }
      map_add' := by
        intro x y
        ext k
        change interleave (x+y) k = interleave x k + interleave y k
        by_cases hp : k % 2 = 0 <;> simp [interleave, hp]
      map_smul' := by
        intro r x
        ext k
        change interleave (r • x) k = r * interleave x k
        by_cases hp : k % 2 = 0 <;> simp [interleave, hp] }
    1 (by
      intro x
      rw [one_mul]
      change ‖(show Seq from _).toBCF‖ ≤ ‖x‖
      apply (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
      intro k
      change ‖interleave x k‖ ≤ ‖x‖
      unfold interleave
      split
      · exact (value_bound x.1 (k/2)).trans (le_max_left _ _)
      · exact (value_bound x.2 (k/2)).trans (le_max_right _ _))

@[simp] theorem join_even (x : Seq × Seq) (k : ℕ) : join x (2*k) = x.1 k := by
  change interleave x (2*k) = _
  unfold interleave
  rw [ite_eq_left (by omega), show 2*k/2 = k by omega]

@[simp] theorem join_odd (x : Seq × Seq) (k : ℕ) : join x (2*k+1) = x.2 k := by
  change interleave x (2*k+1) = _
  unfold interleave
  rw [ite_eq_right (by omega), show (2*k+1)/2 = k by omega]

noncomputable def evenCoordinates : Seq →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        { toFun := fun k => x (2*k)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            have h := zero_at_infty x
            rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h ⊢
            refine h.comp (Filter.tendsto_atTop_atTop.mpr ?_)
            exact fun b => ⟨b, fun a ha => by omega⟩ }
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (by
      intro x
      rw [one_mul]
      change ‖(show Seq from _).toBCF‖ ≤ ‖x‖
      exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr (fun k => value_bound x (2*k)))

theorem closed_nsc_of_approximate_interpolation
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (X : Submodule ℝ C(T, ℝ)) (t : ℕ → T) (p : T) (ht : Tendsto t atTop (𝓝 p))
    (hz : ∀ x : X, (x : C(T, ℝ)) p = 0)
    (S₀ : Seq →L[ℝ] X)
    (h : ‖ContinuousLinearMap.id ℝ Seq - (evaluation X t p ht hz).comp S₀‖ < 1) :
    ∃ Y : Submodule ℝ X,
      IsClosed (Y : Set X) ∧ ¬ Module.Finite ℝ Y ∧
      (∃ P : X →L[ℝ] X, LinearMap.range P.toLinearMap = Y ∧ ∀ x, P (P x) = P x) ∧
      ∃ u : ℕ → T, Tendsto u atTop (𝓝 p) ∧
        ∀ y : Y, y ≠ 0 → ∀ᶠ k in atTop, ((y : X) : C(T, ℝ)) (u k) ≠ 0 := by
  let E := evaluation X t p ht hz
  let R : Seq →L[ℝ] Seq := 1 - E.comp S₀
  have hR : ‖R‖ < 1 := h
  let U := Units.oneSub R hR
  have hU : (U : Seq →L[ℝ] Seq) = E.comp S₀ := by
    rw [Units.val_oneSub, show (1 : Seq →L[ℝ] Seq) - R = E.comp S₀ by
      unfold R
      abel]
  let S := S₀.comp (↑(U⁻¹) : Seq →L[ℝ] Seq)
  have hES (x : Seq) : E (S x) = x := by
    have unit := Units.mul_inv U
    rw [hU] at unit
    exact congrArg (fun f : Seq →L[ℝ] Seq => f x) unit
  have ht' : Tendsto (fun n => t (2*n+1)) atTop (𝓝 p) :=
    ht.comp (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩))
  apply subspace_of_interpolation X (fun n => t (2*n+1)) p ht' (S.comp join) (evenCoordinates.comp E)
  · intro x
    ext n
    change E (S (join x)) (2*n) = x.1 n
    rw [hES, join_even]
  · intro x n
    change E (S (join x)) (2*n+1) = x.2 n
    rw [hES, join_odd]


section Synthesis
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
variable {X : Submodule ℝ C(T, ℝ)}

theorem finite_synthesis_bound
    (f : ℕ → X) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (hs : Summable e)
    (fn : ∀ i, ‖f i‖ ≤ 1)
    (disjoint : ∀ t : T, ∃ j : ℕ, ∀ i ≠ j, ‖(f i : C(T, ℝ)) t‖ ≤ e i)
    (b : Seq) (B : ℝ) (hB : 0 ≤ B) (s : Finset ℕ)
    (bounds : ∀ i ∈ s, ‖b i‖ ≤ B) :
    ‖∑ i ∈ s, b i • f i‖ ≤ (1 + ∑' i, e i) * B := by
  classical
  change ‖(∑ i ∈ s, b i • f i : X).val‖ ≤ _
  have hn : 0 ≤ ∑' i, e i := tsum_nonneg he
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  obtain ⟨j, hj⟩ := disjoint t
  calc
    ‖(∑ i ∈ s, b i • f i : X).val t‖ = ‖∑ i ∈ s, b i * (f i : C(T, ℝ)) t‖ := by
      change ‖(ContinuousMap.evalCLM ℝ t) (X.subtype (∑ i ∈ s, b i • f i))‖ = _
      rw [map_sum, map_sum]
      simp
    _ ≤ ∑ i ∈ s, (e i + (if i = j then 1 else 0)) * B := by
      apply norm_sum_le_of_le
      intro i hi
      rw [norm_mul]
      have fi : ‖(f i : C(T, ℝ)) t‖ ≤ e i + (if i = j then 1 else 0) := by
        by_cases h : i = j
        · subst i
          have hh := (ContinuousMap.norm_coe_le_norm (f j : C(T, ℝ)) t).trans (fn j)
          simpa using hh.trans (by linarith [he j] : (1 : ℝ) ≤ e j + 1)
        · simpa [h] using hj i h
      have z : 0 ≤ e i + (if i = j then 1 else 0) := by
        split <;> linarith [he i]
      simpa only [mul_comm] using mul_le_mul (bounds i hi) fi (norm_nonneg _) hB
    _ ≤ (1 + ∑' i, e i) * B := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_right _ hB
      have hs' := hs.sum_le_tsum s (fun i _ => he i)
      have hsingle : (∑ i ∈ s, (if i = j then (1:ℝ) else 0)) ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split <;> norm_num
      linarith

theorem summable_synthesis [CompleteSpace X]
    (f : ℕ → X) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (hs : Summable e)
    (fn : ∀ i, ‖f i‖ ≤ 1)
    (disjoint : ∀ t : T, ∃ j : ℕ, ∀ i ≠ j, ‖(f i : C(T, ℝ)) t‖ ≤ e i)
    (b : Seq) : Summable (fun i => b i • f i) := by
  rw [summable_iff_vanishing_norm]
  intro ε hp
  let c : ℝ := 1 + ∑' i, e i
  have hts : 0 ≤ ∑' i, e i := tsum_nonneg he
  have hc : 0 < c := by dsimp [c]; linarith
  have hb := zero_at_infty b
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop, Metric.tendsto_atTop] at hb
  obtain ⟨N, hN⟩ := hb (ε/(2*c)) (by positivity)
  refine ⟨Finset.range N, fun t ht => ?_⟩
  have total := finite_synthesis_bound f e he hs fn disjoint b (ε/(2*c)) (by positivity)
    t (fun i hi => by
      have hNi : N ≤ i := by
        by_contra! h
        exact (Finset.disjoint_left.mp ht hi (Finset.mem_range.mpr h)).elim
      simpa only [dist_zero_right] using (hN i hNi).le)
  refine total.trans_lt ?_
  change c*(ε/(2*c)) < ε
  rw [div_eq_mul_inv]
  calc
    c * (ε * (2*c)⁻¹) = ε/2 := by field_simp
    _ < ε := by linarith

noncomputable def synthesis [CompleteSpace X]
    (f : ℕ → X) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (hs : Summable e)
    (fn : ∀ i, ‖f i‖ ≤ 1)
    (disjoint : ∀ t : T, ∃ j : ℕ, ∀ i ≠ j, ‖(f i : C(T, ℝ)) t‖ ≤ e i) :
    Seq →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun b => ∑' i, b i • f i
      map_add' := by
        intro a b
        change (∑' i, (a i + b i) • f i) = _
        simp only [add_smul]
        exact (summable_synthesis f e he hs fn disjoint a).tsum_add
          (summable_synthesis f e he hs fn disjoint b)
      map_smul' := by
        intro r b
        change (∑' i, (r*b i) • f i) = _
        simp only [mul_smul, RingHom.id_apply]
        exact (summable_synthesis f e he hs fn disjoint b).tsum_const_smul r }
    (1 + ∑' i, e i) (by
      intro b
      exact le_of_tendsto' (summable_synthesis f e he hs fn disjoint b).hasSum.norm fun s =>
        finite_synthesis_bound f e he hs fn disjoint b ‖b‖ (norm_nonneg b) s
          (fun i _ => value_bound b i))

/-- Quantitative sampling bound for a sequence of almost disjoint peaks. -/
theorem sampling_defect [CompleteSpace X]
    (f : ℕ → X) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (hs : Summable e)
    (fn : ∀ i, ‖f i‖ ≤ 1)
    (disjoint : ∀ t : T, ∃ j : ℕ, ∀ i ≠ j, ‖(f i : C(T, ℝ)) t‖ ≤ e i)
    (t : ℕ → T) (p : T) (ht : Tendsto t atTop (𝓝 p))
    (hz : ∀ x : X, (x : C(T, ℝ)) p = 0)
    (hside : ∀ i k, ‖(f i : C(T, ℝ)) (t k) - (if i = k then 1 else 0)‖ ≤ e i) :
    ‖ContinuousLinearMap.id ℝ Seq -
      (evaluation X t p ht hz).comp (synthesis f e he hs fn disjoint)‖ ≤ ∑' i, e i := by
  have nn : 0 ≤ ∑' i, e i := tsum_nonneg he
  apply ContinuousLinearMap.opNorm_le_bound _ nn
  intro b
  change ‖(show Seq from _).toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro k
  let E := (ContinuousMap.evalCLM ℝ (t k)).comp X.subtypeL
  change ‖b k - E (∑' i, b i • f i)‖ ≤ _
  rw [norm_sub_rev]
  have s1 := summable_synthesis f e he hs fn disjoint b
  have e1 : E (∑' i, b i • f i) = ∑' i, b i * (f i : C(T, ℝ)) (t k) := by
    rw [E.map_tsum s1]
    exact tsum_congr fun i => rfl
  have t1 : Summable (fun i => b i * (f i : C(T, ℝ)) (t k)) := s1.map E E.continuous
  have t2 : HasSum (fun i : ℕ => if i = k then b k else 0) (b k) := hasSum_ite_eq k (b k)
  rw [e1, ← t2.tsum_eq, ← t1.tsum_sub t2.summable]
  refine tsum_of_norm_bounded (hs.hasSum.mul_right ‖b‖) (fun i => ?_)
  have diff : b i * (f i : C(T, ℝ)) (t k) - (if i = k then b k else 0) =
      b i * ((f i : C(T, ℝ)) (t k) - (if i = k then 1 else 0)) := by
    by_cases h : i = k
    · simp [h, mul_sub]
    · simp [h]
  rw [diff, norm_mul, mul_comm]
  exact mul_le_mul (hside i k) (value_bound b i) (norm_nonneg _) (he i)


theorem closed_nsc_of_peaks [CompleteSpace X]
    (f : ℕ → X) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i) (hs : Summable e) (small : ∑' i, e i < 1)
    (fn : ∀ i, ‖f i‖ ≤ 1)
    (disjoint : ∀ t : T, ∃ j : ℕ, ∀ i ≠ j, ‖(f i : C(T, ℝ)) t‖ ≤ e i)
    (t : ℕ → T) (p : T) (ht : Tendsto t atTop (𝓝 p))
    (hz : ∀ x : X, (x : C(T, ℝ)) p = 0)
    (hside : ∀ i k, ‖(f i : C(T, ℝ)) (t k) - (if i = k then 1 else 0)‖ ≤ e i) :
    ∃ Y : Submodule ℝ X,
      IsClosed (Y : Set X) ∧ ¬ Module.Finite ℝ Y ∧
      (∃ P : X →L[ℝ] X, LinearMap.range P.toLinearMap = Y ∧ ∀ x, P (P x) = P x) ∧
      ∃ u : ℕ → T, Tendsto u atTop (𝓝 p) ∧
        ∀ y : Y, y ≠ 0 → ∀ᶠ k in atTop, ((y : X) : C(T, ℝ)) (u k) ≠ 0 :=
  closed_nsc_of_approximate_interpolation X t p ht hz (synthesis f e he hs fn disjoint)
    ((sampling_defect f e he hs fn disjoint t p ht hz hside).trans_lt small)

end Synthesis

section Construction
abbrev I := Set.Icc (0 : ℝ) 1
def endpoint : I := ⟨1, by simp⟩

variable (X : Submodule ℝ C(I, ℝ))

/-- The finite sampling consequence of equicontinuity on every interval [0,a], a<1. -/
def finiteSampling : Prop :=
  ∀ (a : I), a < endpoint → ∀ ε : ℝ, 0 < ε →
    ∃ s : Finset I, ∀ (f : X), ‖f‖ ≤ 1 →
      (∀ t ∈ s, (f : C(I, ℝ)) t = 0) →
      ∀ t ≤ a, ‖(f : C(I, ℝ)) t‖ ≤ ε

theorem attained_norm (f : C(I, ℝ)) : ∃ t : I, ‖f t‖ = ‖f‖ := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set I).Nonempty from ⟨endpoint, Set.mem_univ _⟩) f.continuous.norm.continuousOn
  have h : ∀ u : I, ‖f u‖ ≤ ‖f t‖ := fun u => ht (Set.mem_univ _)
  exact ⟨t, le_antisymm (ContinuousMap.norm_coe_le_norm f t)
    ((ContinuousMap.norm_le f (norm_nonneg _)).mpr h)⟩

theorem norm_one_vanishing (inf : ¬ Module.Finite ℝ X) (s : Finset I) :
    ∃ f : X, ‖f‖ = 1 ∧ ∀ t ∈ s, (f : C(I, ℝ)) t = 0 := by
  let L : X →ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun f t => (f : C(I, ℝ)) t
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : ∃ f : X, f ≠ 0 ∧ L f = 0 := by
    by_contra! he
    apply inf
    apply FiniteDimensional.of_injective L
    rw [← L.ker_eq_bot, L.ker_eq_bot']
    exact fun f hf => Classical.byContradiction (fun hz => he f hz hf)
  obtain ⟨f, hn, hf⟩ := h
  have pos : 0 < ‖f‖ := norm_pos_iff.mpr hn
  refine ⟨‖f‖⁻¹ • f, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := attained_norm (f : C(I, ℝ))
    apply le_antisymm
    · change ‖((‖f‖⁻¹ • f : X) : C(I, ℝ))‖ ≤ 1
      apply (ContinuousMap.norm_le _ (by norm_num)).mpr
      intro q
      change ‖‖f‖⁻¹ * (f : C(I, ℝ)) q‖ ≤ 1
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      calc
        ‖f‖⁻¹ * ‖(f : C(I, ℝ)) q‖ ≤ ‖f‖⁻¹ * ‖f‖ :=
          mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (f : C(I, ℝ)) q) (by positivity)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt pos)
    · have hf : ‖((‖f‖⁻¹ • f : X) : C(I, ℝ)) t‖ = 1 := by
        change ‖‖f‖⁻¹ * (f : C(I, ℝ)) t‖ = 1
        rw [norm_mul, ht, Real.norm_of_nonneg (by positivity)]
        exact inv_mul_cancel₀ (ne_of_gt pos)
      exact hf.ge.trans (ContinuousMap.norm_coe_le_norm ((‖f‖⁻¹ • f : X) : C(I, ℝ)) t)
  · intro t ht
    change ‖f‖⁻¹ * (f : C(I, ℝ)) t = 0
    rw [show (f : C(I, ℝ)) t = 0 from congrFun hf ⟨t, ht⟩, mul_zero]

theorem real_peak (f : C(I, ℝ)) (hn : ‖f‖ = 1) :
    ∃ t : I, f t = 1 ∨ f t = -1 := by
  obtain ⟨t, ht⟩ := attained_norm f
  rw [hn, Real.norm_eq_abs, abs_eq (by norm_num : (0:ℝ) ≤ 1)] at ht
  exact ⟨t, ht⟩

structure Stage where
  left : I
  left_lt : left < endpoint

structure Step (X : Submodule ℝ C(I, ℝ)) (s : Stage) (n : ℕ) where
  f : X
  peak : I
  next : Stage
  norm_one : ‖f‖ = 1
  left_small : ∀ t ≤ s.left, ‖(f : C(I, ℝ)) t‖ ≤ radius (n+2)
  peak_value : (f : C(I, ℝ)) peak = 1
  past_peak : s.left < peak
  peak_next : peak < next.left
  right_small : ∀ t ≥ next.left, ‖(f : C(I, ℝ)) t‖ ≤ radius (n+2)
  next_near : 1 - radius n < next.left.val

theorem exists_step (cover : finiteSampling X) (inf : ¬ Module.Finite ℝ X)
    (hz : ∀ f : X, (f : C(I, ℝ)) endpoint = 0) (s : Stage) (n : ℕ) :
    Nonempty (Step X s n) := by
  classical
  obtain ⟨samples, hSamples⟩ := cover s.left s.left_lt _ (radius_pos (n+2))
  obtain ⟨g, hg, hg0⟩ := norm_one_vanishing X inf samples
  obtain ⟨peak, hp⟩ := real_peak (g : C(I, ℝ)) hg
  let f : X := if (g : C(I, ℝ)) peak = 1 then g else -g
  have hfn : ‖f‖ = 1 := by
    unfold f
    split
    · exact hg
    · change ‖-(g : C(I, ℝ))‖ = 1
      rw [norm_neg]
      exact hg
  have hf0 (t : I) (ht : t ∈ samples) : (f : C(I, ℝ)) t = 0 := by
    have : (g : C(I, ℝ)) t = 0 := hg0 t ht
    unfold f
    split
    · exact this
    · change -(g : C(I, ℝ)) t = 0
      rw [this, neg_zero]
  have hf1 : (f : C(I, ℝ)) peak = 1 := by
    unfold f
    split
    · assumption
    · rename_i notOne
      change -(g : C(I, ℝ)) peak = 1
      rw [hp.resolve_left notOne, neg_neg]
  have left : ∀ t ≤ s.left, ‖(f : C(I, ℝ)) t‖ ≤ radius (n+2) :=
    hSamples f hfn.le hf0
  have hpast : s.left < peak := by
    by_contra! hn
    have bad := left peak hn
    rw [hf1, norm_one] at bad
    exact (not_le_of_gt (radius_lt_one (n+2))) bad
  have hp1 : peak < endpoint := by
    by_contra! hn
    have eq : peak = endpoint := le_antisymm peak.property.2 hn
    have zz := hz f
    rw [← eq, hf1] at zz
    exact one_ne_zero zz
  have c := (f : C(I, ℝ)).continuous.continuousAt (x := endpoint)
  obtain ⟨δ, dp, hd⟩ := Metric.continuousAt_iff.mp c _ (radius_pos (n+2))
  let b : ℝ := (1 + max peak.val (max (1-δ) (1-radius n))) / 2
  have hmax : max peak.val (max (1-δ) (1-radius n)) < 1 := by
    have hPeak : peak.val < 1 := hp1
    simp only [max_lt_iff]
    exact ⟨hPeak, by linarith, by linarith [radius_pos n]⟩
  have bp : peak.val < b := by
    dsimp [b]
    have hl := le_max_left peak.val (max (1-δ) (1-radius n))
    linarith
  have bl : b < 1 := by dsimp [b]; linarith
  have be : 0 ≤ b := le_trans peak.property.1 bp.le
  let a : I := ⟨b, be, bl.le⟩
  have hbδ : 1 - δ < b := by
    dsimp [b]
    have hl := (le_max_left (1-δ) (1-radius n)).trans (le_max_right peak.val _)
    linarith
  have hbnear : 1 - radius n < b := by
    dsimp [b]
    have hl := (le_max_right (1-δ) (1-radius n)).trans (le_max_right peak.val _)
    linarith
  have right (t : I) (ht : t ≥ a) : ‖(f : C(I, ℝ)) t‖ ≤ radius (n+2) := by
    have hdist : dist t endpoint < δ := by
      change dist t.val (1:ℝ) < δ
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
      have h : b ≤ t.val := ht
      linarith
    simpa only [hz f, dist_zero_right] using (hd hdist).le
  exact ⟨⟨f, peak, ⟨a, bl⟩,
    hfn, left, hf1, hpast, bp, right, hbnear⟩⟩


noncomputable def stages
    (cover : finiteSampling X) (inf : ¬ Module.Finite ℝ X)
    (hz : ∀ f : X, (f : C(I, ℝ)) endpoint = 0) : ℕ → Stage
  | 0 => ⟨⟨0, by simp⟩, by norm_num [endpoint]⟩
  | n+1 => (Classical.choice (exists_step X cover inf hz (stages cover inf hz n) n)).next

theorem radii_geometric : HasSum (fun n => radius (n+2)) (1/4) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    ((1/2:ℝ)^3)
  convert h using 1
  · funext n
    unfold radius
    rw [show n+2+1 = 3+n by omega, pow_add]
  · norm_num

def NSCAt (Y : Submodule ℝ X) (p : I) : Prop :=
  ∃ u : ℕ → I, Tendsto u atTop (𝓝 p) ∧
    ∀ y : Y, y ≠ 0 → ∀ᶠ k in atTop, ((y : X) : C(I, ℝ)) (u k) ≠ 0

/-- On the endpoint-zero subspace, finite sampling away from 1 supplies
both the gliding-hump construction and the resulting closed NSC subspace. -/
theorem endpoint_zero_question [CompleteSpace X]
    (cover : finiteSampling X) (inf : ¬ Module.Finite ℝ X)
    (hz : ∀ f : X, (f : C(I, ℝ)) endpoint = 0) :
    ∃ Y : Submodule ℝ X,
      IsClosed (Y : Set X) ∧ ¬ Module.Finite ℝ Y ∧
      (∃ P : X →L[ℝ] X, LinearMap.range P.toLinearMap = Y ∧ ∀ x, P (P x) = P x) ∧
      NSCAt X Y endpoint := by
  classical
  let sa := stages X cover inf hz
  let a (n : ℕ) := (sa n).left
  let step (n : ℕ) := Classical.choice (exists_step X cover inf hz (sa n) n)
  let f (n : ℕ) := (step n).f
  let t (n : ℕ) := (step n).peak
  let e (n : ℕ) := radius (n+2)
  have step_next (n : ℕ) : (step n).next.left = a (n+1) := rfl
  have lower (n : ℕ) : a n < t n := (step n).past_peak
  have upper (n : ℕ) : t n < a (n+1) := (step n).peak_next
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun n => (lower n).trans (upper n)
  have tskip (n : ℕ) : 1 - radius n < (t (n+1)).val := by
    have h := (step n).next_near
    rw [step_next] at h
    exact h.trans (lower (n+1))
  have ht : Tendsto t atTop (𝓝 endpoint) := by
    rw [tendsto_subtype_rng]
    apply (tendsto_add_atTop_iff_nat 1).mp
    have low := (tendsto_const_nhds.sub radius_limit :
      Tendsto (fun n => 1-radius n) atTop (𝓝 ((1:ℝ)-0)))
    have low' : Tendsto (fun n => 1-radius n) atTop (𝓝 (1:ℝ)) := by simpa using low
    change Tendsto (fun n => (t (n+1)).val) atTop (𝓝 (1:ℝ))
    exact low'.squeeze tendsto_const_nhds (fun n => (tskip n).le) (fun n => (t (n+1)).property.2)
  have tinyLeft (n : ℕ) (x : I) (hx : x ≤ a n) : ‖(f n : C(I, ℝ)) x‖ ≤ e n :=
    (step n).left_small x hx
  have tinyRight (n : ℕ) (x : I) (hx : a (n+1) ≤ x) : ‖(f n : C(I, ℝ)) x‖ ≤ e n :=
    (step n).right_small x hx
  have uniqueShell (x : I) : ∃ j : ℕ, ∀ i ≠ j, ‖(f i : C(I, ℝ)) x‖ ≤ e i := by
    by_cases h : ∃ j, a j < x ∧ x < a (j+1)
    · obtain ⟨j, l, r⟩ := h
      refine ⟨j, fun i hn => ?_⟩
      rcases lt_or_gt_of_ne hn with il | ir
      · exact tinyRight i x ((inc.monotone (by omega : i+1 ≤ j)).trans l.le)
      · exact tinyLeft i x (r.le.trans (inc.monotone (by omega : j+1 ≤ i)))
    · refine ⟨0, fun i _ => ?_⟩
      by_cases hl : x ≤ a i
      · exact tinyLeft i x hl
      · have hi : a (i+1) ≤ x := by
          by_contra! hr
          exact h ⟨i, lt_of_not_ge hl, hr⟩
        exact tinyRight i x hi
  have hSide (i k : ℕ) : ‖(f i : C(I, ℝ)) (t k) - (if i = k then 1 else 0)‖ ≤ e i := by
    rcases lt_trichotomy i k with h | rfl | h
    · have side := tinyRight i (t k) ((inc.monotone (by omega : i+1 ≤ k)).trans (lower k).le)
      simpa [ne_of_lt h] using side
    · have eq := (step i).peak_value
      change (f i : C(I, ℝ)) (t i) = 1 at eq
      simp [eq, e, (radius_pos (i+2)).le]
    · have side := tinyLeft i (t k) ((upper k).le.trans (inc.monotone (by omega : k+1 ≤ i)))
      simpa [ne_of_gt h] using side
  have eSmall : ∑' n, e n < 1 := by
    change ∑' n, radius (n+2) < (1:ℝ)
    rw [radii_geometric.tsum_eq]
    norm_num
  exact closed_nsc_of_peaks f e (fun i => (radius_pos _).le) radii_geometric.summable eSmall
    (fun i => (step i).norm_one.le) uniqueShell t endpoint ht hz hSide


/-- Full existence result once the finite-sampling consequence of
Theorem 5.5(2) is supplied. The resulting closed subspace is infinite
dimensional, lies in X, and has a witnessing sequence converging to 1. -/
theorem question_5_6_of_finite_sampling
    (closed : IsClosed (X : Set C(I, ℝ))) (inf : ¬ Module.Finite ℝ X)
    (cover : finiteSampling X) :
    ∃ Y : Submodule ℝ C(I, ℝ), Y ≤ X ∧ IsClosed (Y : Set C(I, ℝ)) ∧ ¬ Module.Finite ℝ Y ∧
      ∃ u : ℕ → I, Tendsto u atTop (𝓝 endpoint) ∧
        ∀ y : Y, y ≠ 0 → ∀ᶠ k in atTop, (y : C(I, ℝ)) (u k) ≠ 0 := by
  let evaluationAt := ContinuousMap.evalCLM ℝ (M := ℝ) endpoint
  let X₀ := X ⊓ evaluationAt.toLinearMap.ker
  have x₀Closed : IsClosed (X₀ : Set C(I, ℝ)) := closed.inter evaluationAt.isClosed_ker
  let : CompleteSpace X₀ := completeSpace_coe_iff_isComplete.mpr x₀Closed.isComplete
  have hz (f : X₀) : (f : C(I, ℝ)) endpoint = 0 := f.property.2
  have inherited : finiteSampling X₀ := by
    intro a ha ε he
    obtain ⟨s, hs⟩ := cover a ha ε he
    exact ⟨s, fun f hn => hs ⟨f.val, f.property.1⟩ hn⟩
  have infinite : ¬ Module.Finite ℝ X₀ := by
    intro F
    let L : X →ₗ[ℝ] ℝ := evaluationAt.toLinearMap.comp X.subtype
    let K : L.ker →ₗ[ℝ] X₀ :=
      { toFun := fun f => ⟨f.val.val, f.val.property, f.property⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have iK : Function.Injective K := fun f g eq => by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : X₀ => (z : C(I, ℝ))) eq
    let hK : FiniteDimensional ℝ L.ker :=
      @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ K iK F
    have hComap : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℝ).comap L) := by
      let _ : FiniteDimensional ℝ L.ker := hK
      infer_instance
    rw [Submodule.comap_top] at hComap
    have Ltop : (⊤ : Submodule ℝ X) ≃ₗ[ℝ] X := Submodule.topEquiv
    exact inf (@FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Ltop.symm.toLinearMap Ltop.symm.injective hComap)
  obtain ⟨Y, YClosed, YInf, _, u, ht, hu⟩ := endpoint_zero_question X₀ inherited infinite hz
  let Z := Y.map X₀.subtype
  have Zle : Z ≤ X := by
    rintro f ⟨g, hg, rfl⟩
    exact g.property.1
  have ZClosed : IsClosed (Z : Set C(I, ℝ)) :=
    x₀Closed.isClosedMap_subtype_val (Y : Set X₀) YClosed
  let Eqv : Y ≃ₗ[ℝ] Z := Submodule.equivMapOfInjective X₀.subtype Subtype.val_injective Y
  have ZInf : ¬ Module.Finite ℝ Z := by
    intro fz
    exact YInf (@FiniteDimensional.of_injective ℝ Y _ _ _ Z _ _ Eqv.toLinearMap Eqv.injective fz)
  refine ⟨Z, Zle, ZClosed, ZInf, u, ht, fun z hn => ?_⟩
  let y : Y := Eqv.symm z
  have hy : Eqv y = z := Eqv.apply_symm_apply z
  have hy0 : y ≠ 0 := by
    intro eq
    apply hn
    rw [← hy, eq, map_zero]
  have yy : (((y : X₀) : C(I, ℝ))) = (z : C(I, ℝ)) := congrArg (fun z : Z => (z : C(I, ℝ))) hy
  simpa only [yy] using hu y hy0


def equicontinuityBelowOne : Prop :=
  ∀ t : I, t < endpoint → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (f : X), ‖f‖ ≤ 1 → ∀ u : I, dist u t < δ →
      ‖(f : C(I, ℝ)) u - (f : C(I, ℝ)) t‖ ≤ ε

theorem finite_sampling_of_equicontinuity (heq : equicontinuityBelowOne X) :
    finiteSampling X := by
  classical
  intro a ha ε he
  let S : Set I := Set.Iic a
  have hS : IsCompact S := isClosed_Iic.isCompact
  have loc (t : S) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (f : X), ‖f‖ ≤ 1 → ∀ u : I, dist u t < δ →
        ‖(f : C(I, ℝ)) u - (f : C(I, ℝ)) t‖ ≤ ε :=
    heq t (lt_of_le_of_lt t.property ha) ε he
  choose δ hδ using loc
  let U (t : S) := Metric.ball t.val (δ t)
  have cover : S ⊆ ⋃ t, U t := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hδ ⟨x,hx⟩).1⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  let points := s.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨points, fun f fn f0 x hx => ?_⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨ts, hts⟩ := Set.mem_iUnion.mp ht
  have fv : (f : C(I, ℝ)) t.val = 0 := f0 _ (Finset.mem_map.mpr ⟨t,ts,rfl⟩)
  simpa only [fv, sub_zero] using (hδ t).2 f fn x hts

/-- Question 5.6, starting from the source's already proved singleton
oscillation spectrum in Theorem 5.5(2). -/
theorem question_5_6
    (closed : IsClosed (X : Set C(I, ℝ))) (inf : ¬ Module.Finite ℝ X)
    (heq : equicontinuityBelowOne X) :
    ∃ Y : Submodule ℝ C(I, ℝ), Y ≤ X ∧ IsClosed (Y : Set C(I, ℝ)) ∧ ¬ Module.Finite ℝ Y ∧
      ∃ u : ℕ → I, Tendsto u atTop (𝓝 endpoint) ∧
        ∀ y : Y, y ≠ 0 → ∀ᶠ k in atTop, (y : C(I, ℝ)) (u k) ≠ 0 :=
  question_5_6_of_finite_sampling X closed inf (finite_sampling_of_equicontinuity X heq)


/-- Literal formulation of the source's Definition 2.10. -/
def SequentiallyCancelable (Y : Submodule ℝ C(I, ℝ)) (p : I) : Prop :=
  ∀ u : ℕ → I, Tendsto u atTop (𝓝 p) →
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
      ∃ y : Y, y ≠ 0 ∧ ∀ n, (y : C(I, ℝ)) (u (subseq n)) = 0

theorem source_question_5_6
    (closed : IsClosed (X : Set C(I, ℝ))) (inf : ¬ Module.Finite ℝ X)
    (heq : equicontinuityBelowOne X) :
    ∃ Y : Submodule ℝ C(I, ℝ), Y ≤ X ∧ IsClosed (Y : Set C(I, ℝ)) ∧
      ¬ Module.Finite ℝ Y ∧ ¬ SequentiallyCancelable Y endpoint := by
  obtain ⟨Y, hYX, hc, hinf, u, hu, hz⟩ := question_5_6 X closed inf heq
  refine ⟨Y, hYX, hc, hinf, fun sc => ?_⟩
  obtain ⟨s, hs, y, hy, hyz⟩ := sc u hu
  have cofinal : Tendsto s atTop atTop := Filter.tendsto_atTop_atTop_of_monotone hs.monotone
    (fun n => ⟨n, hs.id_le n⟩)
  have ev := cofinal.eventually (hz y hy)
  have impossible : ∀ᶠ n in (atTop : Filter ℕ), False := by
    filter_upwards [ev] with n hn
    exact hn (hyz n)
  obtain ⟨N, bad⟩ := Filter.eventually_atTop.mp impossible
  exact bad N le_rfl

end Construction
end NSC
