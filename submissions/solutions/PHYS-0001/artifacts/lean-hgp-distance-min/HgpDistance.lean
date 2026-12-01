import Mathlib

/-!
# Distance of hypergraph-product (HGP) codes, one sector at a time

Classical parity-check matrices `H1 : Matrix m1 n1 (ZMod 2)`, `H2 : Matrix m2 n2 (ZMod 2)`.
Qubits are `(n1 × n2) ⊕ (m1 × m2)`, X checks are indexed by `m1 × n2`, Z checks by `n1 × m2`.

* `HX_mul_HZ_transpose` : `H_X * H_Zᵀ = 0` (the code is CSS).
* `hgp_X_distance` : if `ker H1ᵀ = 0` and every nonzero codeword of `ker H2` has weight `≥ d2`,
  every X-logical (in `ker H_Z`, not in the row space of `H_X`) has weight `≥ d2`.
* `hgp_Z_distance` : the symmetric statement (`ker H2ᵀ = 0`, distance `d1` of `ker H1`), obtained
  from `hgp_X_distance` by the relabelling `H1 ↔ H2`, which swaps the roles of `H_X` and `H_Z`.
* `hgp_distance_min` : under both hypotheses every non-trivial logical of either type has
  weight `≥ min d1 d2`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace HGP

variable {m1 n1 m2 n2 : Type*} [Fintype m1] [Fintype n1] [Fintype m2] [Fintype n2]
  [DecidableEq m1] [DecidableEq n1] [DecidableEq m2] [DecidableEq n2]

/-- Qubits of the hypergraph product. -/
abbrev Qubit (n1 n2 m1 m2 : Type*) := (n1 × n2) ⊕ (m1 × m2)

/-- X parity-check matrix, rows `m1 × n2`. -/
def HX (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2)) :
    Matrix (m1 × n2) (Qubit n1 n2 m1 m2) (ZMod 2) :=
  fun c q =>
    match c, q with
    | (i, b), Sum.inl (a, b') => if b' = b then H1 i a else 0
    | (i, b), Sum.inr (i', s) => if i' = i then H2 s b else 0

/-- Z parity-check matrix, rows `n1 × m2`. -/
def HZ (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2)) :
    Matrix (n1 × m2) (Qubit n1 n2 m1 m2) (ZMod 2) :=
  fun c q =>
    match c, q with
    | (a, s), Sum.inl (a', b) => if a' = a then H2 s b else 0
    | (a, s), Sum.inr (i, s') => if s' = s then H1 i a else 0

/-- Hamming weight of a GF(2) vector. -/
def wt {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun q => v q ≠ 0).card

section lemmas

variable (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2))

lemma HZ_mulVec_apply (x : Qubit n1 n2 m1 m2 → ZMod 2) (a : n1) (s : m2) :
    (HZ H1 H2 *ᵥ x) (a, s) =
      (∑ b, H2 s b * x (Sum.inl (a, b))) + ∑ i, H1 i a * x (Sum.inr (i, s)) := by
  simp [HZ, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul]

lemma vecMul_HX_inl (c : m1 × n2 → ZMod 2) (a : n1) (b : n2) :
    (c ᵥ* HX H1 H2) (Sum.inl (a, b)) = ∑ i, c (i, b) * H1 i a := by
  simp [HX, vecMul, dotProduct, Fintype.sum_prod_type, mul_ite]

lemma vecMul_HX_inr (c : m1 × n2 → ZMod 2) (i : m1) (s : m2) :
    (c ᵥ* HX H1 H2) (Sum.inr (i, s)) = ∑ b, c (i, b) * H2 s b := by
  simp [HX, vecMul, dotProduct, Fintype.sum_prod_type, mul_ite]

end lemmas

/-! ### (1) The code is CSS -/

theorem HX_mul_HZ_transpose (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2)) :
    HX H1 H2 * (HZ H1 H2)ᵀ = 0 := by
  ext ⟨i, b⟩ ⟨a, s⟩
  simp [HX, HZ, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul,
    mul_ite]
  rw [mul_comm (H2 s b)]
  exact CharTwo.add_self_eq_zero _

lemma HZ_mulVec_vecMul_HX (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2))
    (c : m1 × n2 → ZMod 2) : HZ H1 H2 *ᵥ (c ᵥ* HX H1 H2) = 0 := by
  rw [← mulVec_transpose, mulVec_mulVec, ← transpose_transpose (HZ H1 H2), ← transpose_mul,
    HX_mul_HZ_transpose, transpose_zero, zero_mulVec]

/-! ### (2) Main lemma: distance of the X sector -/

theorem hgp_X_distance (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2))
    (hker1 : ∀ y : m1 → ZMod 2, y ᵥ* H1 = 0 → y = 0)
    (d2 : ℕ) (hd2 : ∀ v : n2 → ZMod 2, v ≠ 0 → H2 *ᵥ v = 0 → d2 ≤ wt v)
    (x : Qubit n1 n2 m1 m2 → ZMod 2) (hx : HZ H1 H2 *ᵥ x = 0)
    (hnot : ¬ ∃ c : m1 × n2 → ZMod 2, c ᵥ* HX H1 H2 = x) : d2 ≤ wt x := by
  classical
  by_contra hlt
  push Not at hlt
  apply hnot
  -- columns of block 1 that carry support
  let S : Finset n2 := Finset.univ.filter fun b => ∃ a, x (Sum.inl (a, b)) ≠ 0
  have hScard : S.card ≤ wt x := by
    have hch : ∀ b ∈ S, ∃ a, x (Sum.inl (a, b)) ≠ 0 := fun b hb => by
      simpa [S] using hb
    rcases isEmpty_or_nonempty n1 with hn | hn
    · have : S = ∅ := by
        ext b
        simp [S]
      simp [this]
    choose! f hf using hch
    unfold wt
    apply Finset.card_le_card_of_injOn (fun b => Sum.inl (f b, b))
    · intro b hb
      simpa using hf b hb
    · intro b1 _ b2 _ h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2
  -- vectors supported on `S`
  let V : Submodule (ZMod 2) (n2 → ZMod 2) :=
    { carrier := {v | ∀ b, b ∉ S → v b = 0}
      add_mem' := by
        intro u v hu hv b hb
        simp [hu b hb, hv b hb]
      zero_mem' := by
        intro b _
        rfl
      smul_mem' := by
        intro r v hv b hb
        simp [hv b hb] }
  have hVwt : ∀ v ∈ V, wt v ≤ S.card := by
    intro v hv
    unfold wt
    apply Finset.card_le_card
    intro b hb
    by_contra h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb (hv b h)
  -- `H2` is injective on `V`
  let φ : V →ₗ[ZMod 2] (m2 → ZMod 2) := (Matrix.mulVecLin H2).comp V.subtype
  have hinj : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hv0 : (v : n2 → ZMod 2) ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hd2 v hv0 (by simpa [φ] using hv)
    have h2 := hVwt v v.2
    omega
  obtain ⟨Q, hQ⟩ := LinearMap.exists_leftInverse_of_injective φ hinj
  let Y : m1 → (m2 → ZMod 2) := fun i s => x (Sum.inr (i, s))
  let X1 : n1 → V := fun a => ⟨fun b => x (Sum.inl (a, b)), by
    intro b hb
    by_contra h
    exact hb (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨a, h⟩)⟩
  have hX1 : ∀ a, φ (X1 a) = ∑ i, H1 i a • Y i := by
    intro a
    ext s
    have h := congrFun hx (a, s)
    rw [HZ_mulVec_apply] at h
    simp only [φ, X1, Y, LinearMap.comp_apply, Submodule.subtype_apply, mulVecLin_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    rw [← sub_eq_zero, CharTwo.sub_eq_add]
    simpa [mulVec, dotProduct] using h
  have hX1' : ∀ a, X1 a = ∑ i, H1 i a • Q (Y i) := by
    intro a
    have h := congrArg Q (hX1 a)
    rw [← LinearMap.comp_apply, hQ, LinearMap.id_apply, map_sum] at h
    simpa [map_smul] using h
  -- the stabilizer coefficients
  let c : m1 × n2 → ZMod 2 := fun p => (Q (Y p.1) : n2 → ZMod 2) p.2
  refine ⟨c, ?_⟩
  -- `z = x - stab(c)` has empty block 1 and lies in `ker H_Z`
  set z : Qubit n1 n2 m1 m2 → ZMod 2 := x - c ᵥ* HX H1 H2 with hz
  have hz1 : ∀ a b, z (Sum.inl (a, b)) = 0 := by
    intro a b
    have h := congrArg (fun v : V => (v : n2 → ZMod 2) b) (hX1' a)
    simp only [X1, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [hz, Pi.sub_apply, vecMul_HX_inl, h, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hzker : HZ H1 H2 *ᵥ z = 0 := by
    rw [hz, mulVec_sub, hx, HZ_mulVec_vecMul_HX, sub_zero]
  have hz2 : ∀ i s, z (Sum.inr (i, s)) = 0 := by
    intro i s
    have hy : (fun i => z (Sum.inr (i, s))) ᵥ* H1 = 0 := by
      ext a
      have h := congrFun hzker (a, s)
      rw [HZ_mulVec_apply] at h
      simp only [hz1, mul_zero, Finset.sum_const_zero, zero_add, Pi.zero_apply] at h
      simp only [vecMul, dotProduct, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact congrFun (hker1 _ hy) i
  have hz0 : z = 0 := by
    funext q
    rcases q with ⟨a, b⟩ | ⟨i, s⟩
    · exact hz1 a b
    · exact hz2 i s
  exact (sub_eq_zero.mp hz0).symm

/-! ### (3) The Z sector, by the relabelling `H1 ↔ H2` -/

/-- Qubit relabelling between the swapped product and the original one. -/
def qswap (n1 n2 m1 m2 : Type*) : Qubit n2 n1 m2 m1 ≃ Qubit n1 n2 m1 m2 :=
  Equiv.sumCongr (Equiv.prodComm n2 n1) (Equiv.prodComm m2 m1)

lemma HZ_swap (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2)) :
    HZ H2 H1 = (HX H1 H2).submatrix (Equiv.prodComm n2 m1) (qswap n1 n2 m1 m2) := by
  ext ⟨b, i⟩ (⟨b', a⟩ | ⟨s, i'⟩) <;> rfl

lemma HX_swap (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2)) :
    HX H2 H1 = (HZ H1 H2).submatrix (Equiv.prodComm m2 n1) (qswap n1 n2 m1 m2) := by
  ext ⟨s, a⟩ (⟨b, a'⟩ | ⟨s', i⟩) <;> rfl

lemma wt_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : κ → ZMod 2) :
    wt (v ∘ e) = wt v := by
  unfold wt
  exact Finset.card_equiv e (by simp)

/-- **Z sector.** If `ker H2ᵀ = 0` and every nonzero codeword of `ker H1` has weight `≥ d1`,
every Z-logical (in `ker H_X`, not in the row space of `H_Z`) has weight `≥ d1`. -/
theorem hgp_Z_distance (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2))
    (hker2 : ∀ y : m2 → ZMod 2, y ᵥ* H2 = 0 → y = 0)
    (d1 : ℕ) (hd1 : ∀ v : n1 → ZMod 2, v ≠ 0 → H1 *ᵥ v = 0 → d1 ≤ wt v)
    (x : Qubit n1 n2 m1 m2 → ZMod 2) (hx : HX H1 H2 *ᵥ x = 0)
    (hnot : ¬ ∃ c : n1 × m2 → ZMod 2, c ᵥ* HZ H1 H2 = x) : d1 ≤ wt x := by
  have h := hgp_X_distance H2 H1 hker2 d1 hd1 (x ∘ qswap n1 n2 m1 m2) ?_ ?_
  · rwa [wt_comp_equiv] at h
  · rw [HZ_swap, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id, hx]
    rfl
  · rintro ⟨c, hc⟩
    apply hnot
    refine ⟨c ∘ (Equiv.prodComm m2 n1).symm, ?_⟩
    have hc' := congrArg (fun f => f ∘ (qswap n1 n2 m1 m2).symm) hc
    rw [HX_swap, submatrix_vecMul_equiv, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hc'
    exact hc'

/-- **HGP distance.** Under both hypotheses, every non-trivial logical operator of either type
has weight `≥ min d1 d2`. -/
theorem hgp_distance_min (H1 : Matrix m1 n1 (ZMod 2)) (H2 : Matrix m2 n2 (ZMod 2))
    (hker1 : ∀ y : m1 → ZMod 2, y ᵥ* H1 = 0 → y = 0)
    (hker2 : ∀ y : m2 → ZMod 2, y ᵥ* H2 = 0 → y = 0)
    (d1 d2 : ℕ) (hd1 : ∀ v : n1 → ZMod 2, v ≠ 0 → H1 *ᵥ v = 0 → d1 ≤ wt v)
    (hd2 : ∀ v : n2 → ZMod 2, v ≠ 0 → H2 *ᵥ v = 0 → d2 ≤ wt v)
    (x : Qubit n1 n2 m1 m2 → ZMod 2) :
    ((HZ H1 H2 *ᵥ x = 0 ∧ ¬ ∃ c : m1 × n2 → ZMod 2, c ᵥ* HX H1 H2 = x) →
        min d1 d2 ≤ wt x) ∧
      ((HX H1 H2 *ᵥ x = 0 ∧ ¬ ∃ c : n1 × m2 → ZMod 2, c ᵥ* HZ H1 H2 = x) →
        min d1 d2 ≤ wt x) := by
  refine ⟨fun ⟨hx, hn⟩ => ?_, fun ⟨hx, hn⟩ => ?_⟩
  · exact le_trans (min_le_right _ _) (hgp_X_distance H1 H2 hker1 d2 hd2 x hx hn)
  · exact le_trans (min_le_left _ _) (hgp_Z_distance H1 H2 hker2 d1 hd1 x hx hn)

end HGP
