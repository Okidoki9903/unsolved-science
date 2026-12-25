import Mathlib

/-!
# Shamir's scheme over an infinite field can be perfect

Source: L. Csirmaz, "Secret sharing schemes: solved & unsolved problems" (CECC 2008), slide 25:
"Do there exist an infinite field `F` and a distribution on the linear functions so that `s` and `σ_j` are
independent?  Can we also have all `σ_i` have the same distribution?"

Both answers are yes (`shamir_two_infinity`, `real_answer`), for every threshold (`exists_perfect_shamir`,
`real_all_thresholds`), over every field of size continuum, with participants at the points of any countably
infinite subfield.  The measure is the Haar measure of the Pontryagin dual of `(K, +)`, which is a `K`-vector
space of dimension continuum and hence `K`-linearly isomorphic to `F`.
-/


open MeasureTheory Measure ProbabilityTheory Cardinal Topology

namespace InfiniteShamir

abbrev T : Type := AddCircle (1 : ℝ)

section Dual

variable (K : Type) [Field K]

/-- Characters of the discrete additive group of `K`, as a subgroup of the product `T^K`. -/
def dual : AddSubgroup (K → T) where
  carrier := {f | ∀ x y, f (x + y) = f x + f y}
  zero_mem' := fun x y => by simp
  add_mem' := fun {f g} hf hg x y => by
    simp only [Pi.add_apply, hf x y, hg x y]; abel
  neg_mem' := fun {f} hf x y => by
    simp only [Pi.neg_apply, hf x y]; abel

theorem isClosed_dual : IsClosed (dual K : Set (K → T)) := by
  have : (dual K : Set (K → T)) = ⋂ x, ⋂ y, {f | f (x + y) = f x + f y} := by
    ext f; simp [dual]
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))

instance : CompactSpace (dual K) := isCompact_iff_compactSpace.1 (isClosed_dual K).isCompact

instance [Countable K] : PolishSpace (dual K) := (isClosed_dual K).polishSpace

instance [Countable K] : BorelSpace (dual K) := Subtype.borelSpace _

variable {K}

theorem dual_add (f : dual K) (x y : K) : f.1 (x + y) = f.1 x + f.1 y := f.2 x y

/-- `K` acts on its dual by `(c • f) x = f (c x)`. -/
instance : SMul K (dual K) :=
  ⟨fun c f => ⟨fun x => f.1 (c * x), fun x y => by
    change f.1 (c * (x + y)) = _
    rw [mul_add, dual_add]⟩⟩

theorem smul_apply' (c : K) (f : dual K) (x : K) : (c • f).1 x = f.1 (c * x) := rfl

instance : Module K (dual K) where
  one_smul f := Subtype.ext (funext fun x => by rw [smul_apply', one_mul])
  mul_smul a b f := Subtype.ext (funext fun x => by
    rw [smul_apply', smul_apply', smul_apply', show a * b * x = b * (a * x) by ring])
  smul_zero a := rfl
  smul_add a f g := rfl
  add_smul a b f := Subtype.ext (funext fun x => by
    change f.1 ((a + b) * x) = f.1 (a * x) + f.1 (b * x)
    rw [add_mul, dual_add])
  zero_smul f := Subtype.ext (funext fun x => by
    have h := dual_add f 0 0
    rw [add_zero] at h
    change f.1 (0 * x) = 0
    rw [zero_mul]
    exact left_eq_add.1 h)

theorem continuous_smul' (c : K) : Continuous fun f : dual K => c • f := by
  refine Continuous.subtype_mk (continuous_pi fun x => ?_) _
  exact (continuous_apply (c * x)).comp continuous_subtype_val

/-- The embedding of the rational circle in the real circle. -/
theorem exists_circle_hom : ∃ φ : AddCircle (1 : ℚ) →+ T, Function.Injective φ := by
  let φ : AddCircle (1 : ℚ) →+ T := QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    intro x hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩)
  refine ⟨φ, (injective_iff_map_eq_zero φ).2 fun a => ?_⟩
  induction a using QuotientAddGroup.induction_on with
  | H z =>
    intro h
    have h' : ((z : ℝ) : T) = 0 := h
    rw [AddCircle.coe_eq_zero_iff] at h'
    obtain ⟨n, hn⟩ := h'
    refine (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
    have : ((n : ℚ) : ℝ) = (z : ℝ) := by rw [← hn]; simp
    simpa using Rat.cast_injective this

instance : Nontrivial (dual K) := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (one_ne_zero (α := K))
  obtain ⟨φ, hφ⟩ := exists_circle_hom
  let f : dual K := ⟨fun x => φ (c x), fun x y => by simp [map_add]⟩
  refine ⟨⟨f, 0, fun h => hc ?_⟩⟩
  have h1 : φ (c 1) = 0 := congrFun (congrArg Subtype.val h) 1
  exact hφ (by rw [h1, map_zero])

instance [Infinite K] : Infinite (dual K) := by
  obtain ⟨f, hf⟩ := exists_ne (0 : dual K)
  exact Infinite.of_injective (fun c : K => c • f) (smul_left_injective K hf)

instance [Infinite K] : (𝓝[≠] (0 : dual K)).NeBot := by
  by_contra h
  rw [Filter.not_neBot, ← isOpen_singleton_iff_punctured_nhds] at h
  have : DiscreteTopology (dual K) := discreteTopology_of_isOpen_singleton_zero h
  have : Finite (dual K) := finite_of_compact_of_discrete
  exact not_finite (dual K)

variable (K)

variable [Countable K]

/-- Normalised Haar measure on the dual. -/
noncomputable def haar : Measure (dual K) := addHaarMeasure ⊤

instance : IsAddHaarMeasure (haar K) := by unfold haar; infer_instance

instance : IsProbabilityMeasure (haar K) := ⟨by
  have h := addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (dual K)))
  simpa [haar] using h⟩

theorem not_countable_dual [Infinite K] : ¬ Countable (dual K) := by
  intro h
  have h0 : haar K Set.univ = 0 := Set.Countable.measure_zero (Set.countable_univ_iff.2 h) _
  rw [measure_univ] at h0
  exact one_ne_zero h0

theorem mk_dual [Infinite K] : #(dual K) = 𝔠 := by
  have e : dual K ≃ ℝ := (PolishSpace.measurableEquivOfNotCountable (not_countable_dual K)
    (by rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_real]; exact not_le.2 Cardinal.aleph0_lt_continuum)).toEquiv
  rw [Cardinal.mk_congr e, Cardinal.mk_real]

/-- A field of size continuum over a countably infinite subfield is `K`-linearly isomorphic to the dual. -/
theorem exists_linearEquiv [Infinite K] (F : Type) [Field F] [Algebra K F] (hF : #F = 𝔠) :
    Nonempty (dual K ≃ₗ[K] F) := by
  have hK : #K < 𝔠 := lt_of_le_of_lt (Cardinal.mk_le_aleph0_iff.2 inferInstance) Cardinal.aleph0_lt_continuum
  apply nonempty_linearEquiv_of_rank_eq
  rw [Module.Free.rank_eq_mk_of_infinite_lt K (dual K) (by simpa [mk_dual K] using hK),
    Module.Free.rank_eq_mk_of_infinite_lt K F (by simpa [hF] using hK), mk_dual K, hF]

/-- Evaluation at `n` distinct points preserves Haar measure. -/
theorem measurePreserving_eval {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) :
    MeasurePreserving (fun (g : Fin n → dual K) (j : Fin n) => ∑ i : Fin n, x j ^ (i : ℕ) • g i)
      (Measure.pi fun _ => haar K) (Measure.pi fun _ => haar K) := by
  let V := Matrix.vandermonde x
  have hdet : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.2 hx).isUnit
  let φ : (Fin n → dual K) →+ (Fin n → dual K) :=
    { toFun := fun g j => ∑ i : Fin n, x j ^ (i : ℕ) • g i
      map_zero' := by funext j; simp
      map_add' := fun g h => by
        funext j
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib] }
  have hcont : Continuous φ := continuous_pi fun j => by
    change Continuous fun g : Fin n → dual K => ∑ i : Fin n, x j ^ (i : ℕ) • g i
    exact continuous_finsetSum _ fun (i : Fin n) _ =>
      (continuous_smul' (x j ^ (i : ℕ))).comp (continuous_apply (A := fun _ : Fin n => dual K) i)
  have hsurj : Function.Surjective φ := by
    intro h
    refine ⟨fun i => ∑ l, V⁻¹ i l • h l, ?_⟩
    funext j
    change ∑ i : Fin n, x j ^ (i : ℕ) • ∑ l, V⁻¹ i l • h l = h j
    have h1 : ∀ i : Fin n, x j ^ (i : ℕ) • ∑ l, V⁻¹ i l • h l = ∑ l, (V j i * V⁻¹ i l) • h l := by
      intro i
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_smul]; rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    have h2 : ∀ l, ∑ i, (V j i * V⁻¹ i l) • h l = (V * V⁻¹) j l • h l := by
      intro l
      rw [← Finset.sum_smul, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun l _ => h2 l, Matrix.mul_nonsing_inv V hdet]
    simp [Matrix.one_apply]
  exact AddMonoidHom.measurePreserving (f := φ) hcont hsurj (by simp [measure_univ])

end Dual

/-! ### Shamir's scheme over an infinite field -/

section Scheme

variable {F : Type} [Field F]

/-- The share (or secret) at the point `y`: the value of the polynomial with coefficients `a`. -/
def share {n : ℕ} (y : F) (a : Fin n → F) : F := ∑ i : Fin n, a i * y ^ (i : ℕ)

/-- **Main theorem.**  Let `F` be any field of size continuum and `K` any countably infinite subfield.  There are
a standard Borel structure on `F`, for which addition and scaling by `K` are measurable, and an atomless
probability measure `μ` such that Shamir's scheme with i.i.d. `μ` coefficients is perfect for every threshold:
the values at any `n` distinct points of `K` are independent and each has law `μ`. -/
theorem exists_perfect_shamir (hF : #F = 𝔠) (K : Type) [Field K] [Countable K] [Infinite K] [Algebra K F] :
    ∃ (_ : MeasurableSpace F) (μ : Measure F), StandardBorelSpace F ∧ IsProbabilityMeasure μ ∧
      (∀ c : F, μ {c} = 0) ∧ Measurable (fun p : F × F => p.1 + p.2) ∧
      (∀ c : K, Measurable fun y : F => algebraMap K F c * y) ∧
      ∀ (n : ℕ) (x : Fin n → K), Function.Injective x →
        (∀ j, Measurable (share (n := n) (algebraMap K F (x j)))) ∧
        (∀ j, (Measure.pi fun _ : Fin n => μ).map (share (algebraMap K F (x j))) = μ) ∧
        iIndepFun (fun j => share (n := n) (algebraMap K F (x j))) (Measure.pi fun _ : Fin n => μ) := by
  obtain ⟨e⟩ := exists_linearEquiv K F hF
  let τ : TopologicalSpace F := TopologicalSpace.induced e.toEquiv.symm inferInstance
  have hτ : PolishSpace F := e.toEquiv.symm.polishSpace_induced
  let mF : MeasurableSpace F := MeasurableSpace.comap e.toEquiv.symm inferInstance
  have hB : BorelSpace F := ⟨(congrArg (fun m => MeasurableSpace.comap e.toEquiv.symm m)
    (BorelSpace.measurable_eq (α := dual K))).trans borel_comap.symm⟩
  let E : dual K ≃ᵐ F :=
    { toEquiv := e.toEquiv
      measurable_toFun := by
        refine measurable_comap_iff.2 ?_
        have : (e.toEquiv.symm ∘ e.toEquiv : dual K → dual K) = id := by funext z; simp
        change Measurable (e.toEquiv.symm ∘ e.toEquiv)
        rw [this]; exact measurable_id
      measurable_invFun := comap_measurable _ }
  let μ : Measure F := (haar K).map E
  have hμ : MeasurePreserving E (haar K) μ := E.measurable.measurePreserving _
  have hprob : IsProbabilityMeasure μ := ⟨by rw [E.map_apply, Set.preimage_univ, measure_univ]⟩
  have hEsymm : ∀ g, E.symm (E g) = g := E.symm_apply_apply
  have hshare : ∀ {n : ℕ} (c : K) (g : Fin n → dual K),
      share (algebraMap K F c) (fun i => E (g i)) = E (∑ i : Fin n, c ^ (i : ℕ) • g i) := by
    intro n c g
    change ∑ i : Fin n, e (g i) * algebraMap K F c ^ (i : ℕ) = e (∑ i : Fin n, c ^ (i : ℕ) • g i)
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def, map_pow, mul_comm]
  refine ⟨mF, μ, inferInstance, hprob, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [E.map_apply]
    have : E ⁻¹' {c} = {E.symm c} := by
      ext z
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, E.eq_symm_apply]
    rw [this, measure_singleton]
  · have : (fun p : F × F => p.1 + p.2) = fun p : F × F => E (E.symm p.1 + E.symm p.2) := by
      funext p
      change p.1 + p.2 = e (e.symm p.1 + e.symm p.2)
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    rw [this]
    exact E.measurable.comp ((E.symm.measurable.comp measurable_fst).add (E.symm.measurable.comp measurable_snd))
  · intro c
    have : (fun y : F => algebraMap K F c * y) = fun y : F => E (c • E.symm y) := by
      funext y
      change algebraMap K F c * y = e (c • e.symm y)
      rw [map_smul, e.apply_symm_apply, Algebra.smul_def]
    rw [this]
    exact E.measurable.comp ((continuous_smul' c).measurable.comp E.symm.measurable)
  · intro n x hx
    have hEpi : MeasurePreserving (fun (g : Fin n → dual K) i => E (g i)) (Measure.pi fun _ => haar K)
        (Measure.pi fun _ => μ) := measurePreserving_pi _ _ fun _ => hμ
    have hev := measurePreserving_eval K x hx
    have hcomp : (fun (a : Fin n → F) (j : Fin n) => share (algebraMap K F (x j)) a) ∘
        (fun (g : Fin n → dual K) i => E (g i)) =
        (fun (g : Fin n → dual K) i => E (g i)) ∘ fun (g : Fin n → dual K) (j : Fin n) =>
          ∑ i : Fin n, x j ^ (i : ℕ) • g i := by
      funext g j
      exact hshare (x j) g
    have hmeas1 : ∀ j, Measurable (share (n := n) (algebraMap K F (x j))) := by
      intro j
      have : share (n := n) (algebraMap K F (x j)) =
          fun a => E (∑ i : Fin n, x j ^ (i : ℕ) • E.symm (a i)) := by
        funext a
        rw [← hshare]
        simp
      rw [this]
      refine E.measurable.comp (Finset.measurable_sum _ fun i _ => ?_)
      exact (continuous_smul' _).measurable.comp (E.symm.measurable.comp (measurable_pi_apply i))
    have hmeas : Measurable fun (a : Fin n → F) (j : Fin n) => share (algebraMap K F (x j)) a :=
      Measurable.of_eval hmeas1
    have hlaw : (Measure.pi fun _ : Fin n => μ).map
        (fun a j => share (algebraMap K F (x j)) a) = Measure.pi fun _ : Fin n => μ := by
      conv_lhs => rw [← hEpi.map_eq]
      rw [Measure.map_map hmeas hEpi.measurable, hcomp, ← Measure.map_map hEpi.measurable hev.measurable,
        hev.map_eq, hEpi.map_eq]
    have hmarg : ∀ j, (Measure.pi fun _ : Fin n => μ).map (share (algebraMap K F (x j))) = μ := by
      intro j
      have h1 : share (n := n) (algebraMap K F (x j)) =
          Function.eval j ∘ fun a j => share (algebraMap K F (x j)) a := rfl
      rw [h1, ← Measure.map_map (measurable_pi_apply j) hmeas, hlaw]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => μ) j).map_eq
    refine ⟨hmeas1, hmarg, ?_⟩
    rw [iIndepFun_iff_map_fun_eq_pi_map fun j => (hmeas1 j).aemeasurable, hlaw]
    simp only [hmarg]

/-- Any `k` shares determine the secret: two polynomials with the same shares at `k` distinct points agree
everywhere.  (This is a pointwise statement, with no exceptional null set.) -/
theorem reconstruct {n : ℕ} (x : Fin n → F) (hx : Function.Injective x) (a b : Fin n → F)
    (h : ∀ j, share (x j) a = share (x j) b) : a = b := by
  have h0 : Matrix.mulVec (Matrix.vandermonde x) (a - b) = 0 := by
    funext j
    have := h j
    simp only [share] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.sub_apply, Pi.zero_apply, mul_sub,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa [mul_comm] using this
  exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.2 hx) h0)

/-- The secret is independent of the joint value of any `n` shares in the `(n+1)`-threshold scheme. -/
theorem secret_indep {n : ℕ} [MeasurableSpace F] {μ : Measure F} [IsProbabilityMeasure μ] (x : Fin (n + 1) → F)
    (hm : ∀ j, Measurable (share (n := n + 1) (x j)))
    (h : iIndepFun (fun j => share (n := n + 1) (x j)) (Measure.pi fun _ : Fin (n + 1) => μ)) :
    IndepFun (share (n := n + 1) (x 0)) (fun a (j : Fin n) => share (x j.succ) a)
      (Measure.pi fun _ : Fin (n + 1) => μ) := by
  have h1 := h.indepFun_finset {0} (Finset.univ.erase 0) (by simp) hm
  have hφ : Measurable fun v : ({0} : Finset (Fin (n + 1))) → F => v ⟨0, by simp⟩ := measurable_pi_apply _
  have hψ : Measurable fun (v : (Finset.univ.erase (0 : Fin (n + 1)) : Finset (Fin (n + 1))) → F)
      (j : Fin n) => v ⟨j.succ, by simp⟩ := Measurable.of_eval fun j => measurable_pi_apply _
  exact h1.comp hφ hψ

/-- **The question of the source, for `(2, ∞)`-threshold.**  With `p(x) = a x + b`, secret `s = p(x_s)` and shares
`σ_x = p(x)`: for every field `F` of size continuum and every countably infinite subfield `K` there is a
distribution `P` of `(a, b)` such that, for all points of `K`, the secret is independent of every single share,
all shares (and the secret) have the same distribution, this distribution has no atoms, and any two shares
determine the secret. -/
theorem shamir_two_infinity (hF : #F = 𝔠) (K : Type) [Field K] [Countable K] [Infinite K] [Algebra K F] :
    ∃ (_ : MeasurableSpace F) (P : Measure (F × F)) (ν : Measure F), StandardBorelSpace F ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ (∀ c : F, ν {c} = 0) ∧
      (∀ x : K, Measurable (fun p : F × F => p.1 * algebraMap K F x + p.2) ∧
        P.map (fun p : F × F => p.1 * algebraMap K F x + p.2) = ν) ∧
      (∀ xs x : K, xs ≠ x → IndepFun (fun p : F × F => p.1 * algebraMap K F xs + p.2)
        (fun p : F × F => p.1 * algebraMap K F x + p.2) P) ∧
      (∀ xs x y : K, x ≠ y → ∃ u v : F, ∀ p : F × F, p.1 * algebraMap K F xs + p.2 =
        u * (p.1 * algebraMap K F x + p.2) + v * (p.1 * algebraMap K F y + p.2)) := by
  obtain ⟨mF, μ, hSB, hprob, hatom, -, -, h⟩ := exists_perfect_shamir hF K
  let J : (Fin 2 → F) → F × F := fun a => (a 1, a 0)
  have hJ : Measurable J := (measurable_pi_apply 1).prodMk (measurable_pi_apply 0)
  have hval : ∀ x : K, (fun p : F × F => p.1 * algebraMap K F x + p.2) ∘ J =
      share (n := 2) (algebraMap K F x) := by
    intro x
    funext a
    simp only [J, Function.comp, share, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
    ring
  have hpt : ∀ x : K, ∃ y : K, Function.Injective ![x, y] := by
    intro x
    obtain ⟨y, hy⟩ := exists_ne x
    refine ⟨y, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  have hshare : ∀ x : K, Measurable (share (n := 2) (algebraMap K F x)) ∧
      (Measure.pi fun _ : Fin 2 => μ).map (share (algebraMap K F x)) = μ := by
    intro x
    obtain ⟨y, hy⟩ := hpt x
    exact ⟨(h 2 _ hy).1 0, (h 2 _ hy).2.1 0⟩
  let Q : (F × F) ≃ᵐ (Fin 2 → F) := MeasurableEquiv.finTwoArrow.symm
  have hJQ : ∀ p : F × F, J (Q p.swap) = p := by
    intro p; rfl
  have hmeas : ∀ x : K, Measurable (fun p : F × F => p.1 * algebraMap K F x + p.2) := by
    intro x
    have : (fun p : F × F => p.1 * algebraMap K F x + p.2) =
        share (n := 2) (algebraMap K F x) ∘ fun p => Q p.swap := by
      funext p
      rw [← hval x, Function.comp, Function.comp, hJQ]
    rw [this]
    exact (hshare x).1.comp (Q.measurable.comp measurable_swap)
  refine ⟨mF, (Measure.pi fun _ : Fin 2 => μ).map J, μ, hSB,
    ⟨by rw [Measure.map_apply hJ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, hprob, hatom, ?_, ?_, ?_⟩
  · intro x
    refine ⟨hmeas x, ?_⟩
    rw [Measure.map_map (hmeas x) hJ, hval x, (hshare x).2]
  · intro xs x hne
    have hinj : Function.Injective ![xs, x] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hind := (h 2 _ hinj).2.2.indepFun (show (0 : Fin 2) ≠ 1 by decide)
    rw [indepFun_iff_map_prod_eq_prod_map_map (hmeas xs).aemeasurable (hmeas x).aemeasurable,
      Measure.map_map ((hmeas xs).prodMk (hmeas x)) hJ, Measure.map_map (hmeas xs) hJ,
      Measure.map_map (hmeas x) hJ, hval xs, hval x]
    have hpair : (fun p : F × F => (p.1 * algebraMap K F xs + p.2, p.1 * algebraMap K F x + p.2)) ∘ J =
        fun a => (share (n := 2) (algebraMap K F xs) a, share (n := 2) (algebraMap K F x) a) := by
      funext a
      exact Prod.ext (congrFun (hval xs) a) (congrFun (hval x) a)
    rw [hpair]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hshare xs).1.aemeasurable (hshare x).1.aemeasurable).1 hind
  · intro xs x y hne
    have hd : algebraMap K F x - algebraMap K F y ≠ 0 :=
      sub_ne_zero.2 fun e => hne ((algebraMap K F).injective e)
    refine ⟨(algebraMap K F xs - algebraMap K F y) / (algebraMap K F x - algebraMap K F y),
      (algebraMap K F x - algebraMap K F xs) / (algebraMap K F x - algebraMap K F y), fun p => ?_⟩
    field_simp
    ring

/-- A concrete answer: the field of real numbers, with a participant at every nonzero rational point and the
secret `b = p(0)`. -/
theorem real_answer : ∃ (_ : MeasurableSpace ℝ) (P : Measure (ℝ × ℝ)) (ν : Measure ℝ),
    StandardBorelSpace ℝ ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ (∀ c : ℝ, ν {c} = 0) ∧
      P.map (fun p : ℝ × ℝ => p.2) = ν ∧
      (∀ x : ℚ, P.map (fun p : ℝ × ℝ => p.1 * x + p.2) = ν) ∧
      (∀ x : ℚ, x ≠ 0 → IndepFun (fun p : ℝ × ℝ => p.2) (fun p : ℝ × ℝ => p.1 * x + p.2) P) := by
  obtain ⟨m, P, ν, h1, h2, h3, h4, h5, h6, -⟩ := shamir_two_infinity Cardinal.mk_real ℚ
  refine ⟨m, P, ν, h1, h2, h3, h4, by simpa using (h5 0).2, fun x => by simpa using (h5 x).2, fun x hx => ?_⟩
  simpa using h6 0 x (Ne.symm hx)

/-- All thresholds at once over the reals: one measure `μ` such that, for every `n`, the secret of the
`(n+1, ∞)`-threshold scheme with i.i.d. `μ` coefficients is independent of any `n` shares taken jointly. -/
theorem real_all_thresholds : ∃ (_ : MeasurableSpace ℝ) (μ : Measure ℝ), IsProbabilityMeasure μ ∧
    (∀ c : ℝ, μ {c} = 0) ∧ ∀ (n : ℕ) (x : Fin (n + 1) → ℚ), Function.Injective x →
      IndepFun (share (n := n + 1) (x 0 : ℝ)) (fun a (j : Fin n) => share (x j.succ : ℝ) a)
        (Measure.pi fun _ : Fin (n + 1) => μ) := by
  obtain ⟨m, μ, -, h2, h3, -, -, h⟩ := exists_perfect_shamir Cardinal.mk_real ℚ
  refine ⟨m, μ, h2, h3, fun n x hx => ?_⟩
  obtain ⟨hm, -, hi⟩ := h (n + 1) x hx
  exact secret_indep (fun j => (x j : ℝ)) hm hi

end Scheme

end InfiniteShamir
