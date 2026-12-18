import Mathlib

/-!
# Problem XXXV of arXiv:2307.08777 (Jelisiejew): the smoothability defect can exceed the degree

For a finite scheme `Γ = Spec A` the smoothability defect `δ(Γ)` is the minimal `deg Γ' - deg Γ`
over finite smoothable `Γ' ⊇ Γ`, i.e. over smoothable finite algebras `B` with a surjection `B → A`.
The problem asks whether `δ(Γ) > deg Γ` can happen.  Over every infinite field the answer is yes,
already in degree 28 (`problem_XXXV`), and `δ` grows at least quadratically (`defect_quadratic`,
`defect_not_linear`).  Smoothability is the existence of an abstract smoothing over `k⟦t⟧`, as in
§2.9 of the source.  `exists_smoothable_cover` shows that the defects involved are finite, so no
statement here is vacuous.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped TensorProduct PowerSeries

namespace SmoothabilityDefect

universe u


/-- An abstract smoothing of the finite `k`-algebra `B` (§2.9 of the source): a finite flat
`k⟦t⟧`-algebra with geometrically reduced generic fibre and special fibre `B`. -/
structure AbstractSmoothing (k B : Type u) [Field k] [CommRing B] [Algebra k B] where
  total : Type u
  [commRing : CommRing total]
  [algebra : Algebra k⟦X⟧ total]
  finite : Module.Finite k⟦X⟧ total
  flat : Module.Flat k⟦X⟧ total
  geomReduced : IsReduced (AlgebraicClosure (FractionRing k⟦X⟧) ⊗[k⟦X⟧] total)
  special : total →+* B
  special_surjective : Function.Surjective special
  special_ker : RingHom.ker special =
    Ideal.span {algebraMap k⟦X⟧ total (PowerSeries.X : k⟦X⟧)}
  special_algebraMap : ∀ c : k,
    special (algebraMap k⟦X⟧ total (PowerSeries.C c)) = algebraMap k B c

attribute [instance] AbstractSmoothing.commRing AbstractSmoothing.algebra

/-! ### Linear functionals on a reduced finite algebra over an algebraically closed field -/

theorem exists_diagonalization (K E : Type*) [Field K] [IsAlgClosed K] [CommRing E] [Algebra K E]
    [Module.Finite K E] [IsReduced E] (D : ℕ) (hD : Module.finrank K E ≤ D) :
    ∃ χ : E → Fin D → K, ∀ Λ : E →ₗ[K] K, ∃ h : Fin D → K, ∀ a b : E,
      Λ (a * b) = ∑ s, h s * (χ a s * χ b s) := by
  classical
  haveI : IsArtinianRing E := IsArtinianRing.of_finite K E
  let e := IsArtinianRing.equivPi E
  haveI : Finite (MaximalSpectrum E) := inferInstance
  letI : Fintype (MaximalSpectrum E) := Fintype.ofFinite _
  have hb : ∀ I : MaximalSpectrum E, Function.Bijective (algebraMap K (E ⧸ I.asIdeal)) := by
    intro I
    haveI := I.isMaximal
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  let g : ∀ I : MaximalSpectrum E, K ≃ₐ[K] (E ⧸ I.asIdeal) := fun I =>
    AlgEquiv.ofBijective (Algebra.ofId K _) (hb I)
  let e' : E ≃ₗ[K] (MaximalSpectrum E → K) :=
    (e.toLinearEquiv.restrictScalars K).trans
      (LinearEquiv.piCongrRight fun I => (g I).symm.toLinearEquiv)
  have he'mul : ∀ a b I, e' (a * b) I = e' a I * e' b I := by
    intro a b I
    simp [e', e]
  have hcard : Fintype.card (MaximalSpectrum E) ≤ D := by
    have := e'.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨ι⟩ : Nonempty (MaximalSpectrum E ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨fun a s => if h : ∃ I, ι I = s then e' a h.choose else 0, fun Λ => ?_⟩
  refine ⟨fun s => if h : ∃ I, ι I = s then Λ (e'.symm (Pi.single h.choose 1)) else 0, ?_⟩
  intro a b
  have hsum : Λ (a * b) =
      ∑ I, Λ (e'.symm (Pi.single I 1)) * (e' a I * e' b I) := by
    conv_lhs => rw [← e'.symm_apply_apply (a * b), ← Finset.univ_sum_single (e' (a * b))]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have : (Pi.single I (e' (a * b) I) : MaximalSpectrum E → K) =
        e' (a * b) I • Pi.single I 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, smul_eq_mul, he'mul, mul_comm]
  rw [hsum]
  have hch : ∀ I, (⟨I, rfl⟩ : ∃ J, ι J = ι I).choose = I := fun I =>
    ι.injective (⟨I, rfl⟩ : ∃ J, ι J = ι I).choose_spec
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hex : ∃ J, ι J = ι I := ⟨I, rfl⟩
    simp only [hex, dite_true]
    have : hex.choose = I := ι.injective hex.choose_spec
    rw [this]
  · intro s _ hs
    have : ¬ ∃ I, ι I = s := by
      rintro ⟨I, rfl⟩
      exact hs (by simp)
    simp [this]

/-! ### Specialization -/

section Special

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B] (S : AbstractSmoothing k B)

theorem special_smul (p : k⟦X⟧) (a : S.total) :
    S.special (p • a) = algebraMap k B (PowerSeries.constantCoeff p) * S.special a := by
  obtain ⟨q, hq⟩ : ∃ q, p = PowerSeries.C (PowerSeries.constantCoeff p) + PowerSeries.X * q := by
    have : (PowerSeries.X : k⟦X⟧) ∣ p - PowerSeries.C (PowerSeries.constantCoeff p) := by
      rw [PowerSeries.X_dvd_iff]; simp
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by rw [← hq]; ring⟩
  have hX : S.special (algebraMap k⟦X⟧ S.total PowerSeries.X) = 0 := by
    rw [← RingHom.mem_ker, S.special_ker]
    exact Ideal.subset_span rfl
  rw [Algebra.smul_def, map_mul]
  congr 1
  conv_lhs => rw [hq]
  rw [map_add, map_add, map_mul, map_mul, hX, S.special_algebraMap, zero_mul, add_zero]

/-- The total space of a smoothing has rank at most the dimension of the special fibre, and
every functional on the special fibre lifts. -/
theorem exists_lift_functional [Module.Finite k B] (Λ : B →ₗ[k] k) :
    ∃ L : S.total →ₗ[k⟦X⟧] k⟦X⟧, ∀ a, PowerSeries.constantCoeff (L a) = Λ (S.special a) := by
  haveI := S.finite
  haveI := S.flat
  haveI : Module.Free k⟦X⟧ S.total := Module.free_of_flat_of_isLocalRing
  let β := Module.Free.chooseBasis k⟦X⟧ S.total
  refine ⟨β.constr k⟦X⟧ fun i => PowerSeries.C (Λ (S.special (β i))), fun a => ?_⟩
  rw [Module.Basis.constr_apply_fintype, map_sum]
  conv_rhs => rw [← β.sum_repr a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [special_smul, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, map_mul,
    PowerSeries.constantCoeff_C, Module.Basis.equivFun_apply]

theorem finrank_total_le [Module.Finite k B] :
    Module.finrank k⟦X⟧ S.total ≤ Module.finrank k B := by
  haveI := S.finite
  haveI := S.flat
  haveI : Module.Free k⟦X⟧ S.total := Module.free_of_flat_of_isLocalRing
  let β := Module.Free.chooseBasis k⟦X⟧ S.total
  have hli : LinearIndependent k (fun i => S.special (β i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : S.special (∑ i, (PowerSeries.C (c i) : k⟦X⟧) • β i) = 0 := by
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [special_smul, ← Algebra.smul_def]
      simp
    rw [← RingHom.mem_ker, S.special_ker, Ideal.mem_span_singleton] at h0
    obtain ⟨z, hz⟩ := h0
    have h1 := congrArg (fun a => β.repr a i) hz
    simp only [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [map_sum, Finset.sum_apply'] at h1
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul] at h1
    rw [Finset.sum_eq_single i (by
        intro j _ hj; simp [hj]) (by simp)] at h1
    simp only [Finsupp.single_eq_same, mul_one] at h1
    have h2 := congrArg PowerSeries.constantCoeff h1
    simpa using h2
  have := hli.fintype_card_le_finrank
  rwa [← Module.finrank_eq_card_chooseBasisIndex] at this

end Special

/-- `B` is smoothable if it has an abstract smoothing. -/
def IsSmoothable (k B : Type u) [Field k] [CommRing B] [Algebra k B] : Prop :=
  Nonempty (AbstractSmoothing k B)

/-! ### Parameter count -/

/-- The generic bilinear map with `D` diagonal terms: the polynomials `∑ₛ hₗₛ gᵢₛ gⱼₛ`. -/
noncomputable def universalTensor (k : Type u) [Field k] (n r D : ℕ)
    (q : Sym2 (Fin n) × Fin r) : MvPolynomial ((Fin n ⊕ Fin r) × Fin D) k :=
  ∑ s : Fin D, MvPolynomial.X (Sum.inr q.2, s) *
    Sym2.lift ⟨fun i j => MvPolynomial.X (Sum.inl i, s) * MvPolynomial.X (Sum.inl j, s),
      fun _ _ => mul_comm _ _⟩ q.1

theorem exists_relation (k : Type u) [Field k] (n r D : ℕ)
    (h : (n + r) * D < (n * (n + 1) / 2) * r) :
    ∃ F : MvPolynomial (Sym2 (Fin n) × Fin r) k, F ≠ 0 ∧
      MvPolynomial.aeval (universalTensor k n r D) F = 0 := by
  by_contra hcon
  push Not at hcon
  have hind : AlgebraicIndependent k (universalTensor k n r D) := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hne
    exact hcon p hne hp
  have h1 := hind.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin, Sym2.card] at h1
  have : (n+1).choose 2 = n * (n+1) / 2 := by
    rw [Nat.choose_two_right]; simp [mul_comm]
  rw [this] at h1
  omega



section TwoStep

variable {k : Type u} [Field k] {n r : ℕ}

/-- The algebra `k ⊕ kⁿ ⊕ kʳ` with `xᵢ xⱼ = ∑ₗ c_{ijl} yₗ` and all other products of `x`'s and `y`'s
zero.  It is local of degree `1 + n + r` with `m³ = 0`. -/
structure TwoStep (c : Sym2 (Fin n) × Fin r → k) where
  scalar : k
  lin : Fin n → k
  quad : Fin r → k

namespace TwoStep

variable {c : Sym2 (Fin n) × Fin r → k}

@[ext] theorem ext' {x y : TwoStep c} (h₁ : x.scalar = y.scalar) (h₂ : ∀ i, x.lin i = y.lin i)
    (h₃ : ∀ l, x.quad l = y.quad l) : x = y := by
  cases x; cases y
  simp only [mk.injEq]
  exact ⟨h₁, funext h₂, funext h₃⟩

def toProd (c : Sym2 (Fin n) × Fin r → k) : TwoStep c ≃ k × (Fin n → k) × (Fin r → k) where
  toFun x := (x.scalar, x.lin, x.quad)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The symmetric bilinear map given by the structure constants. -/
def form (c : Sym2 (Fin n) × Fin r → k) (u v : Fin n → k) (l : Fin r) : k :=
  ∑ i, ∑ j, c (s(i, j), l) * (u i * v j)

theorem form_comm (u v : Fin n → k) (l : Fin r) : form c u v l = form c v u l := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Sym2.eq_swap, mul_comm (u j)]

theorem form_lin (a b : k) (u v w : Fin n → k) (l : Fin r) :
    form c (fun i => a * u i + b * v i) w l = a * form c u w l + b * form c v w l := by
  unfold form
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_lin' (a b : k) (u v w : Fin n → k) (l : Fin r) :
    form c w (fun i => a * u i + b * v i) l = a * form c w u l + b * form c w v l := by
  rw [form_comm, form_lin, form_comm u, form_comm v]

theorem form_zero (u : Fin n → k) (l : Fin r) : form c u (fun _ => 0) l = 0 := by
  simp [form]

instance : Zero (TwoStep c) := ⟨⟨0, 0, 0⟩⟩
instance : One (TwoStep c) := ⟨⟨1, 0, 0⟩⟩
instance : Add (TwoStep c) := ⟨fun x y => ⟨x.scalar + y.scalar, x.lin + y.lin, x.quad + y.quad⟩⟩
instance : Neg (TwoStep c) := ⟨fun x => ⟨-x.scalar, -x.lin, -x.quad⟩⟩
instance : SMul k (TwoStep c) := ⟨fun a x => ⟨a * x.scalar, a • x.lin, a • x.quad⟩⟩
instance : Mul (TwoStep c) := ⟨fun x y =>
  ⟨x.scalar * y.scalar, fun i => x.scalar * y.lin i + y.scalar * x.lin i,
    fun l => x.scalar * y.quad l + y.scalar * x.quad l + form c x.lin y.lin l⟩⟩

@[simp] theorem zero_scalar : (0 : TwoStep c).scalar = 0 := rfl
@[simp] theorem zero_lin (i) : (0 : TwoStep c).lin i = 0 := rfl
@[simp] theorem zero_quad (l) : (0 : TwoStep c).quad l = 0 := rfl
@[simp] theorem one_scalar : (1 : TwoStep c).scalar = 1 := rfl
@[simp] theorem one_lin (i) : (1 : TwoStep c).lin i = 0 := rfl
@[simp] theorem one_quad (l) : (1 : TwoStep c).quad l = 0 := rfl
@[simp] theorem add_scalar (x y : TwoStep c) : (x + y).scalar = x.scalar + y.scalar := rfl
@[simp] theorem add_lin (x y : TwoStep c) (i) : (x + y).lin i = x.lin i + y.lin i := rfl
@[simp] theorem add_quad (x y : TwoStep c) (i) : (x + y).quad i = x.quad i + y.quad i := rfl
@[simp] theorem neg_scalar (x : TwoStep c) : (-x).scalar = -x.scalar := rfl
@[simp] theorem neg_lin (x : TwoStep c) (i) : (-x).lin i = -x.lin i := rfl
@[simp] theorem neg_quad (x : TwoStep c) (i) : (-x).quad i = -x.quad i := rfl
@[simp] theorem smul_scalar (a : k) (x : TwoStep c) : (a • x).scalar = a * x.scalar := rfl
@[simp] theorem smul_lin (a : k) (x : TwoStep c) (i) : (a • x).lin i = a * x.lin i := rfl
@[simp] theorem smul_quad (a : k) (x : TwoStep c) (i) : (a • x).quad i = a * x.quad i := rfl
@[simp] theorem mul_scalar (x y : TwoStep c) : (x * y).scalar = x.scalar * y.scalar := rfl
@[simp] theorem mul_lin (x y : TwoStep c) (i) :
    (x * y).lin i = x.scalar * y.lin i + y.scalar * x.lin i := rfl
@[simp] theorem mul_quad (x y : TwoStep c) (l) : (x * y).quad l =
    x.scalar * y.quad l + y.scalar * x.quad l + form c x.lin y.lin l := rfl

theorem mul_lin_fun (x y : TwoStep c) :
    (x * y).lin = fun i => x.scalar * y.lin i + y.scalar * x.lin i := rfl

theorem form_one_left (u : Fin n → k) (l : Fin r) : form c (1 : TwoStep c).lin u l = 0 := by
  simp [form]

theorem form_zero_left (u : Fin n → k) (l : Fin r) : form c (0 : TwoStep c).lin u l = 0 := by
  simp [form]

theorem form_add_left (x y : TwoStep c) (u : Fin n → k) (l : Fin r) :
    form c (x + y).lin u l = form c x.lin u l + form c y.lin u l := by
  have h : (x + y).lin = fun i => 1 * x.lin i + 1 * y.lin i := by funext i; simp
  rw [h, form_lin, one_mul, one_mul]

theorem form_smul_left (a : k) (x : TwoStep c) (u : Fin n → k) (l : Fin r) :
    form c (a • x).lin u l = a * form c x.lin u l := by
  have h : (a • x).lin = fun i => a * x.lin i + 0 * x.lin i := by funext i; simp
  rw [h, form_lin, zero_mul, add_zero]

theorem form_mul_left (x y : TwoStep c) (u : Fin n → k) (l : Fin r) :
    form c (x * y).lin u l = x.scalar * form c y.lin u l + y.scalar * form c x.lin u l :=
  form_lin _ _ _ _ _ _

protected theorem mul_comm' (x y : TwoStep c) : x * y = y * x := by
  ext <;> simp [form_comm x.lin y.lin] <;> ring

instance : AddCommGroup (TwoStep c) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : CommRing (TwoStep c) where
  mul_assoc x y z := by
    ext
    · simp [mul_assoc]
    · simp; ring
    · simp only [mul_quad, mul_scalar]
      rw [form_mul_left, form_comm x.lin (y * z).lin, form_mul_left, form_comm z.lin x.lin,
        form_comm y.lin x.lin]
      ring
  one_mul x := by ext <;> simp [form_one_left]
  mul_one x := by rw [TwoStep.mul_comm']; ext <;> simp [form_one_left]
  mul_comm := TwoStep.mul_comm'
  left_distrib x y z := by
    ext
    · simp [mul_add]
    · simp; ring
    · simp only [mul_quad, add_quad, add_scalar]
      rw [form_comm x.lin, form_add_left, form_comm y.lin, form_comm z.lin]
      ring
  right_distrib x y z := by
    ext
    · simp [add_mul]
    · simp; ring
    · simp only [mul_quad, add_quad, add_scalar]
      rw [form_add_left]
      ring
  zero_mul x := by ext <;> simp [form_zero_left]
  mul_zero x := by rw [TwoStep.mul_comm']; ext <;> simp [form_zero_left]
  neg_add_cancel := neg_add_cancel
  zsmul := zsmulRec

instance : Module k (TwoStep c) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance : Algebra k (TwoStep c) := Algebra.ofModule
  (fun a x y => by
    ext
    · simp [mul_assoc]
    · simp; ring
    · simp only [mul_quad, smul_quad, smul_scalar, form_smul_left]; ring)
  (fun a x y => by
    ext
    · simp; ring
    · simp; ring
    · simp only [mul_quad, smul_quad, smul_scalar]
      rw [form_comm, form_smul_left, form_comm]; ring)

def toProdLinear (c : Sym2 (Fin n) × Fin r → k) :
    TwoStep c ≃ₗ[k] k × (Fin n → k) × (Fin r → k) :=
  { toProd c with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

instance : Module.Finite k (TwoStep c) := Module.Finite.equiv (toProdLinear c).symm

theorem finrank_eq (c : Sym2 (Fin n) × Fin r → k) : Module.finrank k (TwoStep c) = 1 + n + r := by
  rw [(toProdLinear c).finrank_eq]
  simp [add_assoc]

@[simp] theorem algebraMap_scalar (a : k) : (algebraMap k (TwoStep c) a).scalar = a := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] theorem algebraMap_lin (a : k) (i) : (algebraMap k (TwoStep c) a).lin i = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] theorem algebraMap_quad (a : k) (l) : (algebraMap k (TwoStep c) a).quad l = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The augmentation, whose kernel is the maximal ideal. -/
def aug (c : Sym2 (Fin n) × Fin r → k) : TwoStep c →+* k where
  toFun := scalar
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mul_mul_eq_zero {x y z : TwoStep c} (hx : x.scalar = 0) (hy : y.scalar = 0)
    (hz : z.scalar = 0) : x * y * z = 0 := by
  have hlin : (x * y).lin = fun _ => 0 := by
    funext i; simp [hx, hy]
  ext
  · simp [hx]
  · simp [hx, hy, hz]
  · rw [mul_quad, hlin, form_comm, form_zero]
    simp [hx, hz]

theorem ker_aug_pow : RingHom.ker (aug c) ^ 3 = ⊥ := by
  rw [eq_bot_iff, pow_succ, pow_two, Ideal.mul_le]
  intro x hx z hz
  refine Submodule.mul_induction_on (C := fun x => x * z ∈ (⊥ : Ideal (TwoStep c))) hx ?_ ?_
  · intro a ha b hb
    exact mul_mul_eq_zero ha hb hz
  · intro a b ha hb
    rw [add_mul]
    exact add_mem ha hb

theorem isUnit_of_scalar_ne_zero {x : TwoStep c} (hx : x.scalar ≠ 0) : IsUnit x := by
  have hν : IsNilpotent (x - algebraMap k _ x.scalar) := by
    refine ⟨3, ?_⟩
    have h0 : (x - algebraMap k (TwoStep c) x.scalar).scalar = 0 := by
      simp [sub_eq_add_neg]
    rw [pow_succ, pow_two]
    exact mul_mul_eq_zero h0 h0 h0
  have hu : IsUnit (algebraMap k (TwoStep c) x.scalar) := (IsUnit.mk0 _ hx).map _
  have := hν.isUnit_add_right_of_commute hu (Commute.all _ _)
  simpa using this

instance : Nontrivial (TwoStep c) :=
  ⟨0, 1, fun h => by simpa using congrArg scalar h⟩

instance : IsLocalRing (TwoStep c) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : x.scalar = 0
  · right
    refine isUnit_of_scalar_ne_zero ?_
    simp [sub_eq_add_neg, hx]
  · exact Or.inl (isUnit_of_scalar_ne_zero hx)

/-- The generators `xᵢ`. -/
def X (c : Sym2 (Fin n) × Fin r → k) (i : Fin n) : TwoStep c := ⟨0, Pi.single i 1, 0⟩
def Y (c : Sym2 (Fin n) × Fin r → k) (l : Fin r) : TwoStep c := ⟨0, 0, Pi.single l 1⟩

def scalarL (c : Sym2 (Fin n) × Fin r → k) : TwoStep c →ₗ[k] k where
  toFun x := x.scalar
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def linL (c : Sym2 (Fin n) × Fin r → k) (i : Fin n) : TwoStep c →ₗ[k] k where
  toFun x := x.lin i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def quadL (c : Sym2 (Fin n) × Fin r → k) (l : Fin r) : TwoStep c →ₗ[k] k where
  toFun x := x.quad l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quad_X_mul_X (i j : Fin n) (l : Fin r) : (X c i * X c j).quad l = c (s(i, j), l) := by
  simp only [X, mul_quad, form]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem eq_sum (x : TwoStep c) :
    x = algebraMap k _ x.scalar + ∑ i, x.lin i • X c i + ∑ l, x.quad l • Y c l := by
  ext i
  · change scalarL c x = scalarL c (algebraMap k _ x.scalar + ∑ i, x.lin i • X c i + ∑ l, x.quad l • Y c l)
    simp only [map_add, map_sum, map_smul]
    simp [scalarL, X, Y]
  · change linL c i x = linL c i (algebraMap k _ x.scalar + ∑ i, x.lin i • X c i + ∑ l, x.quad l • Y c l)
    simp only [map_add, map_sum, map_smul]
    simp [linL, X, Y, Pi.single_apply]
  · change quadL c i x = quadL c i (algebraMap k _ x.scalar + ∑ i, x.lin i • X c i + ∑ l, x.quad l • Y c l)
    simp only [map_add, map_sum, map_smul]
    simp [quadL, X, Y, Pi.single_apply]

end TwoStep

end TwoStep


/-! ### The bound -/

theorem finite_of_smoothing {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (S : AbstractSmoothing k B) : Module.Finite k B := by
  haveI := S.finite
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := k⟦X⟧) (M := S.total)
  classical
  refine ⟨⟨t.image S.special, ?_⟩⟩
  rw [eq_top_iff]
  rintro b -
  obtain ⟨a, rfl⟩ := S.special_surjective b
  have ha : a ∈ Submodule.span k⟦X⟧ (t : Set S.total) := by rw [ht]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul p x _ hx =>
    rw [special_smul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

/-- Any bilinear map read off from a smoothable algebra of dimension at most `D` satisfies every
universal relation of `D`-term tensors. -/
theorem relation_of_smoothing {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (S : AbstractSmoothing k B) {n r D : ℕ} (hD : Module.finrank k B ≤ D)
    (b : Fin n → B) (Λ : Fin r → B →ₗ[k] k)
    (F : MvPolynomial (Sym2 (Fin n) × Fin r) k)
    (hF : MvPolynomial.aeval (universalTensor k n r D) F = 0) :
    MvPolynomial.eval (fun q : Sym2 (Fin n) × Fin r =>
      Sym2.lift ⟨fun i j => Λ q.2 (b i * b j),
        fun i j => congrArg (Λ q.2) (mul_comm (b i) (b j))⟩ q.1) F = 0 := by
  haveI := finite_of_smoothing S
  haveI := S.finite
  haveI := S.flat
  haveI := S.geomReduced
  haveI : Module.Free k⟦X⟧ S.total := Module.free_of_flat_of_isLocalRing
  let K := AlgebraicClosure (FractionRing k⟦X⟧)
  let E := K ⊗[k⟦X⟧] S.total
  have hE : Module.finrank K E ≤ D := by
    have : Module.finrank K E = Module.finrank k⟦X⟧ S.total := Module.finrank_baseChange
    rw [this]
    exact (finrank_total_le S).trans hD
  obtain ⟨χ, hχ⟩ := exists_diagonalization K E D hE
  choose a ha using fun i => S.special_surjective (b i)
  choose L hL using fun l => exists_lift_functional S (Λ l)
  let LK : Fin r → E →ₗ[K] K := fun l =>
    (Algebra.TensorProduct.rid k⟦X⟧ K K).toLinearMap ∘ₗ (L l).baseChange K
  have hLK : ∀ l z, LK l (1 ⊗ₜ z) = algebraMap k⟦X⟧ K (L l z) := by
    intro l z
    change (TensorProduct.AlgebraTensorModule.rid k⟦X⟧ K K) ((L l).baseChange K (1 ⊗ₜ z)) = _
    rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
      Algebra.algebraMap_eq_smul_one]
  choose h hh using fun l => hχ (LK l)
  let v : (Fin n ⊕ Fin r) × Fin D → K := fun p =>
    Sum.elim (fun i => χ (1 ⊗ₜ a i) p.2) (fun l => h l p.2) p.1
  let T : Sym2 (Fin n) × Fin r → k⟦X⟧ := fun q =>
    Sym2.lift ⟨fun i j => L q.2 (a i * a j),
      fun i j => congrArg (L q.2) (mul_comm (a i) (a j))⟩ q.1
  have hT : ∀ q, MvPolynomial.aeval v (universalTensor k n r D q) = algebraMap k⟦X⟧ K (T q) := by
    rintro ⟨z, l⟩
    induction z using Sym2.inductionOn with
    | hf i j =>
      simp only [universalTensor, T, Sym2.lift_mk, map_sum, map_mul, MvPolynomial.aeval_X]
      rw [← hLK]
      have : (1 : K) ⊗ₜ[k⟦X⟧] (a i * a j) = ((1 : K) ⊗ₜ[k⟦X⟧] a i) * ((1 : K) ⊗ₜ[k⟦X⟧] a j) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [this, hh]
      rfl
  have h1 : MvPolynomial.aeval (fun q => algebraMap k⟦X⟧ K (T q)) F = 0 := by
    have h2 := congrArg (MvPolynomial.aeval v) hF
    rw [map_zero, MvPolynomial.comp_aeval_apply] at h2
    simpa only [hT] using h2
  have h3 : MvPolynomial.aeval T F = 0 := by
    have hinj : Function.Injective (algebraMap k⟦X⟧ K) := by
      rw [IsScalarTower.algebraMap_eq k⟦X⟧ (FractionRing k⟦X⟧) K]
      exact (algebraMap (FractionRing k⟦X⟧) K).injective.comp
        (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧))
    apply hinj
    rw [map_zero, ← h1]
    exact (MvPolynomial.aeval_algebraMap_apply K T F).symm
  have h4 := congrArg PowerSeries.constantCoeff h3
  rw [MvPolynomial.aeval_def, map_zero, MvPolynomial.hom_eval₂] at h4
  have hring : (PowerSeries.constantCoeff (R := k)).comp (algebraMap k k⟦X⟧) = RingHom.id k := by
    ext x; simp
  rw [hring] at h4
  have hcoef : (fun i => PowerSeries.constantCoeff (T i)) = fun q : Sym2 (Fin n) × Fin r =>
      Sym2.lift ⟨fun i j => Λ q.2 (b i * b j),
        fun i j => congrArg (Λ q.2) (mul_comm (b i) (b j))⟩ q.1 := by
    funext q
    obtain ⟨z, l⟩ := q
    induction z using Sym2.inductionOn with
    | hf i j =>
      simp only [T, Sym2.lift_mk]
      rw [hL, map_mul, ha, ha]
  rw [hcoef] at h4
  exact h4

/-- **Main bound.** If `(n + r) D < r n(n+1)/2` then for suitable structure constants every smoothable
algebra surjecting onto the two-step algebra has dimension greater than `D`. -/
theorem exists_twoStep_bound (k : Type u) [Field k] [Infinite k] (n r D : ℕ)
    (h : (n + r) * D < (n * (n + 1) / 2) * r) :
    ∃ c : Sym2 (Fin n) × Fin r → k,
      ∀ (B : Type u) [CommRing B] [Algebra k B], IsSmoothable k B →
        ∀ f : B →ₐ[k] TwoStep c, Function.Surjective f → D < Module.finrank k B := by
  obtain ⟨F, hF0, hF⟩ := exists_relation k n r D h
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c F ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hF0 (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  refine ⟨c, fun B _ _ ⟨S⟩ f hf => ?_⟩
  by_contra hD
  push Not at hD
  choose b hb using fun i => hf (TwoStep.X c i)
  have := relation_of_smoothing S hD b (fun l => TwoStep.quadL c l ∘ₗ f.toLinearMap) F hF
  apply hc
  rw [← this]
  congr 2
  funext q
  obtain ⟨z, l⟩ := q
  induction z using Sym2.inductionOn with
  | hf i j =>
    simp only [Sym2.lift_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hb]
    exact (TwoStep.quad_X_mul_X i j l).symm

/-! ### Every two-step algebra is a quotient of a smoothable algebra -/

section Cover

variable (k : Type u) [Field k] [Infinite k]

/-- Three distinct scalars. -/
noncomputable def node (j : Fin 3) : k := Infinite.natEmbedding k j

theorem node_injective : Function.Injective (node k) := fun _ _ h =>
  Fin.ext ((Infinite.natEmbedding k).injective h)

/-- The grid of `3 ^ N` points of `𝔸^N`, scaled by the parameter. -/
noncomputable def gridHom (σ : Type) : MvPolynomial σ k⟦X⟧ →ₐ[k⟦X⟧] ((σ → Fin 3) → k⟦X⟧) :=
  MvPolynomial.aeval fun i s => PowerSeries.C (node k (s i)) * PowerSeries.X

/-- The coordinate ring of the family of scaled grids. -/
noncomputable abbrev GridTotal (σ : Type) : Type u := (gridHom k σ).range

/-- Its fibre at zero. -/
noncomputable abbrev GridFibre (σ : Type) : Type u :=
  GridTotal k σ ⧸ Ideal.span {algebraMap k⟦X⟧ (GridTotal k σ) (PowerSeries.X : k⟦X⟧)}

theorem gridTotal_finite (σ : Type) [Finite σ] : Module.Finite k⟦X⟧ (GridTotal k σ) := by
  haveI : IsNoetherian k⟦X⟧ ((σ → Fin 3) → k⟦X⟧) := isNoetherian_pi
  exact Module.Finite.of_injective (gridHom k σ).range.val.toLinearMap Subtype.val_injective

theorem gridTotal_flat (σ : Type) [Finite σ] : Module.Flat k⟦X⟧ (GridTotal k σ) := by
  haveI := gridTotal_finite k σ
  haveI : Module.IsTorsionFree k⟦X⟧ (GridTotal k σ) :=
    Function.Injective.moduleIsTorsionFree (Subtype.val : GridTotal k σ → _)
      Subtype.val_injective (fun _ _ => rfl)
  haveI : Module.Free k⟦X⟧ (GridTotal k σ) := Module.free_of_finite_type_torsion_free'
  infer_instance

theorem gridTotal_reduced (σ : Type) [Finite σ] :
    IsReduced (AlgebraicClosure (FractionRing k⟦X⟧) ⊗[k⟦X⟧] GridTotal k σ) := by
  classical
  letI : Fintype σ := Fintype.ofFinite σ
  let K := AlgebraicClosure (FractionRing k⟦X⟧)
  haveI : Module.Flat k⟦X⟧ K := Module.Flat.trans k⟦X⟧ (FractionRing k⟦X⟧) K
  let ι : K ⊗[k⟦X⟧] GridTotal k σ →ₐ[K] K ⊗[k⟦X⟧] ((σ → Fin 3) → k⟦X⟧) :=
    Algebra.TensorProduct.map (AlgHom.id K K) (gridHom k σ).range.val
  have hι : Function.Injective ι := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := K)
      (gridHom k σ).range.val.toLinearMap Subtype.val_injective
    exact this
  let e : K ⊗[k⟦X⟧] ((σ → Fin 3) → k⟦X⟧) ≃ₐ[K] ((σ → Fin 3) → K) :=
    Algebra.TensorProduct.piScalarRight k⟦X⟧ K K (σ → Fin 3)
  haveI : IsReduced ((σ → Fin 3) → K) := inferInstance
  exact isReduced_of_injective (e.toAlgHom.comp ι) (e.injective.comp hι)

noncomputable def gridSmoothing (σ : Type) [Finite σ] : AbstractSmoothing k (GridFibre k σ) where
  total := GridTotal k σ
  finite := gridTotal_finite k σ
  flat := gridTotal_flat k σ
  geomReduced := gridTotal_reduced k σ
  special := Ideal.Quotient.mk _
  special_surjective := Ideal.Quotient.mk_surjective
  special_ker := Ideal.mk_ker
  special_algebraMap _ := rfl

/-- A polynomial vanishing on the scaled grid has no terms of degree at most two at `t = 0`. -/
theorem constantCoeff_coeff_eq_zero (σ : Type) [Finite σ] (p : MvPolynomial σ k⟦X⟧)
    (hp : gridHom k σ p = 0) (m : σ →₀ ℕ) (hm : m.degree ≤ 2) :
    PowerSeries.constantCoeff (p.coeff m) = 0 := by
  classical
  letI : Fintype σ := Fintype.ofFinite σ
  let N := m.degree
  let P : MvPolynomial σ k := ∑ e ∈ p.support,
    if e.degree ≤ N then MvPolynomial.monomial e (PowerSeries.coeff (N - e.degree) (p.coeff e))
    else 0
  have hdeg : ∀ i, P.degreeOf i < (Finset.univ.image (node k)).card := by
    intro i
    rw [Finset.card_image_of_injective _ (node_injective k), Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_lt_iff (by norm_num)]
    intro e _
    split_ifs with he
    · by_cases h0 : PowerSeries.coeff (N - e.degree) (p.coeff e) = 0
      · simp [h0]
      · rw [MvPolynomial.degreeOf_monomial_eq e i h0]
        have : e i ≤ e.degree := Finsupp.le_degree i e
        omega
    · simp
  have hP : P = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
      (fun _ => Finset.univ.image (node k)) hdeg fun x hx => ?_
    have hx' : ∀ i, ∃ j, node k j = x i := fun i => by simpa using hx i
    choose s hs using hx'
    have h0 := congrFun hp s
    have h1 : gridHom k σ p s = ∑ e ∈ p.support,
        p.coeff e * (PowerSeries.C (∏ i, x i ^ e i) * PowerSeries.X ^ e.degree) := by
      simp only [gridHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_apply,
        Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow, hs]
    rw [h1] at h0
    have h2 := congrArg (PowerSeries.coeff N) h0
    rw [Pi.zero_apply, map_zero, map_sum] at h2
    rw [← h2, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : p.coeff e * (PowerSeries.C (∏ i, x i ^ e i) * PowerSeries.X ^ e.degree) =
        PowerSeries.C (∏ i, x i ^ e i) * (p.coeff e * PowerSeries.X ^ e.degree) := by ring
    rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    split_ifs with he
    · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      ring
    · simp
  have hc : P.coeff m = PowerSeries.constantCoeff (p.coeff m) := by
    simp only [P, MvPolynomial.coeff_sum]
    by_cases hmem : m ∈ p.support
    · rw [Finset.sum_eq_single_of_mem m hmem]
      · rw [ite_eq_left le_rfl, MvPolynomial.coeff_monomial, ite_eq_left rfl, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
      · intro e _ hne
        split_ifs
        · rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
        · simp
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hmem, map_zero]
      · intro e he
        have hne : e ≠ m := fun h => hmem (h ▸ he)
        split_ifs
        · rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
        · simp
  rw [← hc, hP]
  rfl

variable {k}

theorem exists_smoothable_cover {n r : ℕ} (c : Sym2 (Fin n) × Fin r → k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : IsSmoothable k B)
      (f : B →ₐ[k] TwoStep c), Function.Surjective f := by
  classical
  let σ := Fin n ⊕ Fin r
  let gen : σ → TwoStep c := Sum.elim (TwoStep.X c) (TwoStep.Y c)
  have hgen : ∀ i, gen i ∈ RingHom.ker (TwoStep.aug c) := by
    rintro (i | l) <;> rfl
  let ψ : MvPolynomial σ k⟦X⟧ →+* TwoStep c :=
    MvPolynomial.eval₂Hom ((algebraMap k (TwoStep c)).comp PowerSeries.constantCoeff) gen
  let φ : MvPolynomial σ k⟦X⟧ →+* GridTotal k σ := (gridHom k σ).rangeRestrict
  have hφ : Function.Surjective φ := (gridHom k σ).rangeRestrict_surjective
  have hmon : ∀ m : σ →₀ ℕ, 3 ≤ m.degree → ∏ i, gen i ^ m i = 0 := by
    intro m hm
    have h1 : ∏ i, gen i ^ m i ∈ ∏ i, RingHom.ker (TwoStep.aug c) ^ m i :=
      Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hgen i) _
    rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at h1
    have h2 := Ideal.pow_le_pow_right hm h1
    rwa [TwoStep.ker_aug_pow] at h2
  have hker : RingHom.ker φ ≤ RingHom.ker ψ := by
    intro p hp
    have hp' : gridHom k σ p = 0 := congrArg Subtype.val hp
    rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m.degree ≤ 2
    · rw [RingHom.comp_apply, constantCoeff_coeff_eq_zero k σ p hp' m hm, map_zero, zero_mul]
    · rw [hmon m (by omega), mul_zero]
  let g : GridTotal k σ →+* TwoStep c := RingHom.liftOfSurjective φ hφ ⟨ψ, hker⟩
  have hg : ∀ p, g (φ p) = ψ p := fun p =>
    RingHom.liftOfRightInverse_comp_apply φ _ _ ⟨ψ, hker⟩ p
  have hgalg : ∀ a : k⟦X⟧, g (algebraMap k⟦X⟧ (GridTotal k σ) a) =
      algebraMap k (TwoStep c) (PowerSeries.constantCoeff a) := by
    intro a
    have : algebraMap k⟦X⟧ (GridTotal k σ) a = φ (MvPolynomial.C a) := by
      apply Subtype.ext
      change _ = gridHom k σ (MvPolynomial.C a)
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl
    rw [this, hg]
    simp [ψ]
  let f₀ : GridFibre k σ →+* TwoStep c := Ideal.Quotient.lift _ g (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, hgalg]
    simp)
  let f : GridFibre k σ →ₐ[k] TwoStep c :=
    { f₀ with
      commutes' := fun a => by
        change g (algebraMap k⟦X⟧ (GridTotal k σ) (PowerSeries.C a)) = _
        rw [hgalg, PowerSeries.constantCoeff_C] }
  refine ⟨GridFibre k σ, inferInstance, inferInstance, ⟨gridSmoothing k σ⟩, f, ?_⟩
  intro x
  refine ⟨Ideal.Quotient.mk _ (φ (MvPolynomial.C (PowerSeries.C x.scalar) +
    ∑ i, MvPolynomial.C (PowerSeries.C (x.lin i)) * MvPolynomial.X (Sum.inl i) +
    ∑ l, MvPolynomial.C (PowerSeries.C (x.quad l)) * MvPolynomial.X (Sum.inr l))), ?_⟩
  change g (φ _) = x
  rw [hg]
  conv_rhs => rw [TwoStep.eq_sum x]
  simp [ψ, gen, Algebra.smul_def]

end Cover

/-! ### The smoothability defect -/

/-- The smoothability defect: the least `dim B - dim A` over smoothable `B` surjecting onto `A`. -/
noncomputable def defect (k A : Type u) [Field k] [CommRing A] [Algebra k A] : ℕ∞ :=
  ⨅ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : IsSmoothable k B)
    (f : B →ₐ[k] A) (_ : Function.Surjective f),
    ((Module.finrank k B - Module.finrank k A : ℕ) : ℕ∞)

theorem defect_lt_top {k : Type u} [Field k] [Infinite k] {n r : ℕ}
    (c : Sym2 (Fin n) × Fin r → k) : defect k (TwoStep c) < ⊤ := by
  obtain ⟨B, hB, hA, hS, f, hf⟩ := exists_smoothable_cover c
  refine lt_of_le_of_lt (iInf_le_of_le B (iInf_le_of_le hB (iInf_le_of_le hA
    (iInf_le_of_le hS (iInf_le_of_le f (iInf_le _ hf)))))) ?_
  exact ENat.natCast_lt_top _

theorem le_defect {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
    {m : ℕ}
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B], IsSmoothable k B →
        ∀ f : B →ₐ[k] A, Function.Surjective f → m + Module.finrank k A ≤ Module.finrank k B) :
    (m : ℕ∞) ≤ defect k A := by
  refine le_iInf fun B => le_iInf fun _ => le_iInf fun _ => le_iInf fun hS => le_iInf fun f =>
    le_iInf fun hf => ?_
  have := h B hS f hf
  exact_mod_cast (by omega : m ≤ Module.finrank k B - Module.finrank k A)

/-- **Lower bound.** -/
theorem exists_local_algebra_with_defect (k : Type u) [Field k] [Infinite k] (n r D : ℕ)
    (h : (n + r) * D < (n * (n + 1) / 2) * r) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      IsLocalRing A ∧ Module.Finite k A ∧ Module.finrank k A = 1 + n + r ∧
      ((D + 1 - (1 + n + r) : ℕ) : ℕ∞) ≤ defect k A ∧ defect k A < ⊤ := by
  obtain ⟨c, hc⟩ := exists_twoStep_bound k n r D h
  refine ⟨TwoStep c, inferInstance, inferInstance, inferInstance, inferInstance,
    TwoStep.finrank_eq c, ?_, defect_lt_top c⟩
  apply le_defect
  intro B _ _ hS f hf
  have h1 := hc B hS f hf
  haveI := finite_of_smoothing hS.some
  have h2 : Module.finrank k (TwoStep c) ≤ Module.finrank k B :=
    LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hf
  rw [TwoStep.finrank_eq] at h2 ⊢
  omega

/-- **Problem XXXV.** The defect can exceed the degree; degree 28 suffices. -/
theorem problem_XXXV (k : Type u) [Field k] [Infinite k] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      IsLocalRing A ∧ Module.Finite k A ∧ Module.finrank k A = 28 ∧
      ((Module.finrank k A : ℕ) : ℕ∞) < defect k A ∧ defect k A < ⊤ := by
  obtain ⟨A, hA, hA', hl, hf, hd, hlow, htop⟩ :=
    exists_local_algebra_with_defect k 19 8 56 (by norm_num)
  refine ⟨A, hA, hA', hl, hf, hd, lt_of_lt_of_le ?_ hlow, htop⟩
  rw [hd]
  norm_num

/-- Quadratic growth: in degree `d = 3m + 1` the defect reaches `⌊m(2m+1)/3⌋ - d`. -/
theorem defect_quadratic (k : Type u) [Field k] [Infinite k] (m : ℕ) (hm : 1 ≤ m) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      IsLocalRing A ∧ Module.Finite k A ∧ Module.finrank k A = 3 * m + 1 ∧
      ((m * (2 * m + 1) / 3 - (3 * m + 1) : ℕ) : ℕ∞) ≤ defect k A ∧ defect k A < ⊤ := by
  have hpos : 1 ≤ m * (2 * m + 1) := Nat.mul_pos hm (by omega)
  obtain ⟨A, hA, hA', hl, hf, hd, hlow, htop⟩ :=
    exists_local_algebra_with_defect k (2 * m) m ((m * (2 * m + 1) - 1) / 3) (by
      have h1 : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) := by
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h1]
      have h2 : 3 * ((m * (2 * m + 1) - 1) / 3) < m * (2 * m + 1) := by omega
      calc (2 * m + m) * ((m * (2 * m + 1) - 1) / 3)
          = m * (3 * ((m * (2 * m + 1) - 1) / 3)) := by ring
        _ < m * (m * (2 * m + 1)) := Nat.mul_lt_mul_of_pos_left h2 hm
        _ = m * (2 * m + 1) * m := by ring)
  refine ⟨A, hA, hA', hl, hf, by rw [hd]; ring, le_trans ?_ hlow, htop⟩
  have : m * (2 * m + 1) / 3 - (3 * m + 1) ≤
      (m * (2 * m + 1) - 1) / 3 + 1 - (1 + 2 * m + m) := by omega
  exact_mod_cast this

/-- The defect is not bounded by any multiple of the degree. -/
theorem defect_not_linear (k : Type u) [Field k] [Infinite k] (C : ℕ) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      IsLocalRing A ∧ Module.Finite k A ∧
      ((C * Module.finrank k A : ℕ) : ℕ∞) < defect k A ∧ defect k A < ⊤ := by
  obtain ⟨A, hA, hA', hl, hf, hd, hlow, htop⟩ := defect_quadratic k (6 * (C + 1)) (by omega)
  refine ⟨A, hA, hA', hl, hf, lt_of_lt_of_le ?_ hlow, htop⟩
  rw [hd]
  have h1 : 6 * (C + 1) * (2 * (6 * (C + 1)) + 1) / 3 = 2 * (C + 1) * (12 * (C + 1) + 1) := by
    rw [show 6 * (C + 1) * (2 * (6 * (C + 1)) + 1) = 3 * (2 * (C + 1) * (12 * (C + 1) + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [h1]
  have h2 : C * (3 * (6 * (C + 1)) + 1) + (3 * (6 * (C + 1)) + 1) <
      2 * (C + 1) * (12 * (C + 1) + 1) := by nlinarith
  exact_mod_cast (by omega : C * (3 * (6 * (C + 1)) + 1) <
    2 * (C + 1) * (12 * (C + 1) + 1) - (3 * (6 * (C + 1)) + 1))

end SmoothabilityDefect
