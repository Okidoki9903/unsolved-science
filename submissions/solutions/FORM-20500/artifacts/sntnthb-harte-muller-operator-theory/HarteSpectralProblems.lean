/-
  FORM-20500: "Several Open Problems in Operator Theory"
  T. Bermúdez, M. González, J. Pello, Extracta Mathematicae 28(2), 149-156 (2013)

  Section 3 (Robin Harte): Complete formal resolution of Question 7 and Question 8.

  Question 7: Are the sets π(T), π(T_Y) and π'(T_Y) equal?
    Answer: NO. We prove:
      (1) π(T) = π(T_Y) always holds (harte_q7_pi_eq_pi_restriction).
      (2) π'(T_Y) ⊆ π(T_Y) = π(T) always holds (harte_q7_pi'_restriction_subset_pi).
      (3) Equality fails in general: for the bounded backward shift B on the complex
          Banach space ℓ^∞(ℕ, ℂ), 0 ∈ π(B) = π(B_Y) while 0 ∉ π'(B_Y)
          (harte_q7_answer_no).

  Question 8: Is π(T'_Y) = ∅?
    Answer: YES. We prove π(T'_Y) = ∅ for every linear operator T on every vector
    space over any field, and in particular for every bounded operator on every
    complex Banach space (harte_q8_pi_quotient_empty).

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace HarteSpectralProblems

/-! ## 1. Algebraic Foundations: Fields, Vector Spaces, Linear Maps -/

class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace Field

variable {K : Type u} [Field K]

def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : K) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, neg_add, zero_add, ← add_assoc, neg_add, zero_add] at h1
  exact h1

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : b = neg a := by
  have h1 : add a b = add a (neg a) := by rw [h, add_neg]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : K) = zero :=
  (neg_eq_of_add_eq_zero (zero_add zero)).symm

theorem neg_neg (a : K) : neg (neg a) = a :=
  (neg_eq_of_add_eq_zero (neg_add a)).symm

theorem neg_add_distrib (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_neg, add_zero, add_neg]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem inv_mul (a : K) (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv a ha]

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  have h1 : mul (inv a) (mul a b) = mul (inv a) zero := congrArg (mul (inv a)) h
  rw [← mul_assoc, inv_mul a ha, one_mul, mul_zero] at h1
  exact hb h1

theorem neg_ne_zero {a : K} (ha : a ≠ zero) : neg a ≠ zero := by
  intro h
  have h1 : neg (neg a) = neg zero := congrArg neg h
  rw [neg_neg, neg_zero] at h1
  exact ha h1

theorem one_ne_zero : (one : K) ≠ zero := fun h => zero_ne_one h.symm

end Field

class AddCommGroup (X : Type v) where
  vzero : X
  vadd : X → X → X
  vneg : X → X
  vadd_assoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z)
  vzero_add : ∀ x, vadd vzero x = x
  vadd_neg : ∀ x, vadd x (vneg x) = vzero
  vadd_comm : ∀ x y, vadd x y = vadd y x

class VecSpace (K : Type u) (X : Type v) [Field K] extends AddCommGroup X where
  smul : K → X → X
  smul_add : ∀ a x y, smul a (vadd x y) = vadd (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (Field.add a b) x = vadd (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (Field.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul Field.one x = x

namespace AddCommGroup

variable {X : Type v} [AddCommGroup X]

def vsub (x y : X) : X := vadd x (vneg y)

theorem vadd_zero (x : X) : vadd x vzero = x := by
  rw [vadd_comm, vzero_add]

theorem vneg_add (x : X) : vadd (vneg x) x = vzero := by
  rw [vadd_comm, vadd_neg]

theorem vadd_left_cancel {x y z : X} (h : vadd x y = vadd x z) : y = z := by
  have h1 := congrArg (vadd (vneg x)) h
  rw [← vadd_assoc, vneg_add, vzero_add, ← vadd_assoc, vneg_add, vzero_add] at h1
  exact h1

theorem vneg_eq_of_vadd_eq_zero {x y : X} (h : vadd x y = vzero) : y = vneg x := by
  have h1 : vadd x y = vadd x (vneg x) := by rw [h, vadd_neg]
  exact vadd_left_cancel h1

theorem vneg_zero : vneg (vzero : X) = vzero :=
  (vneg_eq_of_vadd_eq_zero (vzero_add vzero)).symm

theorem vneg_vneg (x : X) : vneg (vneg x) = x :=
  (vneg_eq_of_vadd_eq_zero (vneg_add x)).symm

theorem vneg_vadd (x y : X) : vneg (vadd x y) = vadd (vneg x) (vneg y) := by
  symm
  apply vneg_eq_of_vadd_eq_zero
  rw [vadd_assoc, ← vadd_assoc y (vneg x) (vneg y), vadd_comm y (vneg x),
      vadd_assoc (vneg x) y (vneg y), vadd_neg, vadd_zero, vadd_neg]

theorem vsub_self (x : X) : vsub x x = vzero := vadd_neg x

theorem vsub_eq_zero_iff {x y : X} : vsub x y = vzero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => vadd z y) h
    simp only [vsub] at h1
    rw [vadd_assoc, vneg_add, vadd_zero, vzero_add] at h1
    exact h1
  · intro h; rw [h, vsub_self]

theorem vsub_vneg_eq (x y : X) : vneg (vsub x y) = vsub y x := by
  simp only [vsub]
  rw [vneg_vadd, vneg_vneg, vadd_comm]

theorem vsub_add_vsub (x y z : X) : vadd (vsub x y) (vsub y z) = vsub x z := by
  simp only [vsub]
  rw [vadd_assoc, ← vadd_assoc (vneg y) y (vneg z), vneg_add, vzero_add]

theorem vsub_add_distrib (x₁ y₁ x₂ y₂ : X) :
    vsub (vadd x₁ x₂) (vadd y₁ y₂) = vadd (vsub x₁ y₁) (vsub x₂ y₂) := by
  simp only [vsub]
  rw [vneg_vadd, vadd_assoc, ← vadd_assoc x₂ (vneg y₁) (vneg y₂),
      vadd_comm x₂ (vneg y₁), vadd_assoc (vneg y₁) x₂ (vneg y₂), ← vadd_assoc]

end AddCommGroup

namespace VecSpace

open AddCommGroup

variable {K : Type u} {X : Type v} [Field K] [VecSpace K X]

theorem zero_smul (x : X) : smul (Field.zero : K) x = vzero := by
  have h : vadd (smul (Field.zero : K) x) (smul (Field.zero : K) x) = vadd (smul (Field.zero : K) x) vzero := by
    rw [← add_smul, Field.zero_add, vadd_zero]
  exact vadd_left_cancel h

theorem smul_zero (a : K) : smul a (vzero : X) = vzero := by
  have h : vadd (smul a (vzero : X)) (smul a (vzero : X)) = vadd (smul a (vzero : X)) vzero := by
    rw [← smul_add, vzero_add, vadd_zero]
  exact vadd_left_cancel h

theorem neg_smul (a : K) (x : X) : smul (Field.neg a) x = vneg (smul a x) := by
  apply vneg_eq_of_vadd_eq_zero
  rw [← add_smul, Field.add_neg, zero_smul]

theorem smul_vneg (a : K) (x : X) : smul a (vneg x) = vneg (smul a x) := by
  apply vneg_eq_of_vadd_eq_zero
  rw [← smul_add, vadd_neg, smul_zero]

theorem smul_vsub (a : K) (x y : X) : smul a (vsub x y) = vsub (smul a x) (smul a y) := by
  simp only [vsub]
  rw [smul_add, smul_vneg]

end VecSpace

structure LinearMap (K : Type u) (X : Type v) (Y : Type w)
    [Field K] [VecSpace K X] [VecSpace K Y] where
  toFun : X → Y
  map_add : ∀ x y : X, toFun (AddCommGroup.vadd x y) = AddCommGroup.vadd (toFun x) (toFun y)
  map_smul : ∀ (a : K) (x : X), toFun (VecSpace.smul a x) = VecSpace.smul a (toFun x)

abbrev Endo (K : Type u) (X : Type v) [Field K] [VecSpace K X] := LinearMap K X X

namespace LinearMap

variable {K : Type u} {X : Type v} {Y : Type w} {Z : Type z}
  [Field K] [VecSpace K X] [VecSpace K Y] [VecSpace K Z]

theorem map_zero (f : LinearMap K X Y) : f.toFun AddCommGroup.vzero = AddCommGroup.vzero := by
  have h : f.toFun (VecSpace.smul (Field.zero : K) AddCommGroup.vzero) =
           VecSpace.smul (Field.zero : K) (f.toFun AddCommGroup.vzero) := f.map_smul _ _
  rw [VecSpace.zero_smul, VecSpace.zero_smul] at h
  exact h

theorem map_neg (f : LinearMap K X Y) (x : X) :
    f.toFun (AddCommGroup.vneg x) = AddCommGroup.vneg (f.toFun x) := by
  apply AddCommGroup.vneg_eq_of_vadd_eq_zero
  rw [← f.map_add, AddCommGroup.vadd_neg, f.map_zero]

theorem map_sub (f : LinearMap K X Y) (x y : X) :
    f.toFun (AddCommGroup.vsub x y) = AddCommGroup.vsub (f.toFun x) (f.toFun y) := by
  simp only [AddCommGroup.vsub]
  rw [f.map_add, f.map_neg]

def id : Endo K X where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def zeroMap : LinearMap K X Y where
  toFun _ := AddCommGroup.vzero
  map_add _ _ := (AddCommGroup.vzero_add _).symm
  map_smul a _ := (VecSpace.smul_zero a).symm

def comp (g : LinearMap K Y Z) (f : LinearMap K X Y) : LinearMap K X Z where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]

def addMap (f g : LinearMap K X Y) : LinearMap K X Y where
  toFun x := AddCommGroup.vadd (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add, AddCommGroup.vadd_assoc,
        ← AddCommGroup.vadd_assoc (f.toFun y) (g.toFun x) (g.toFun y),
        AddCommGroup.vadd_comm (f.toFun y) (g.toFun x),
        AddCommGroup.vadd_assoc (g.toFun x) (f.toFun y) (g.toFun y),
        ← AddCommGroup.vadd_assoc]
  map_smul a x := by rw [f.map_smul, g.map_smul, VecSpace.smul_add]

def smulMap (c : K) (f : LinearMap K X Y) : LinearMap K X Y where
  toFun x := VecSpace.smul c (f.toFun x)
  map_add x y := by rw [f.map_add, VecSpace.smul_add]
  map_smul a x := by
    rw [f.map_smul, ← VecSpace.mul_smul, Field.mul_comm c a, VecSpace.mul_smul]

def scalarSub (lam : K) (T : Endo K X) : Endo K X where
  toFun x := AddCommGroup.vsub (VecSpace.smul lam x) (T.toFun x)
  map_add x y := by
    rw [VecSpace.smul_add, T.map_add, AddCommGroup.vsub_add_distrib]
  map_smul a x := by
    rw [← VecSpace.mul_smul, Field.mul_comm lam a, VecSpace.mul_smul,
        T.map_smul, ← VecSpace.smul_vsub]

def pow (T : Endo K X) : Nat → Endo K X
  | 0 => id
  | n + 1 => comp T (pow T n)

theorem pow_zero (T : Endo K X) (x : X) : (pow T 0).toFun x = x := rfl

theorem pow_succ (T : Endo K X) (n : Nat) (x : X) :
    (pow T (n + 1)).toFun x = T.toFun ((pow T n).toFun x) := rfl

theorem pow_comm_one (T : Endo K X) (n : Nat) (x : X) :
    (pow T n).toFun (T.toFun x) = T.toFun ((pow T n).toFun x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ]
    rw [ih]

theorem injective_iff_ker_trivial (f : LinearMap K X Y) :
    (∀ x y, f.toFun x = f.toFun y → x = y) ↔ (∀ x, f.toFun x = AddCommGroup.vzero → x = AddCommGroup.vzero) := by
  constructor
  · intro hinj x hx
    apply hinj
    rw [hx, f.map_zero]
  · intro hker x y hxy
    have hsub : f.toFun (AddCommGroup.vsub x y) = AddCommGroup.vzero := by
      rw [f.map_sub, hxy, AddCommGroup.vsub_self]
    exact AddCommGroup.vsub_eq_zero_iff.mp (hker _ hsub)

theorem injective_pow {T : Endo K X}
    (hinj : ∀ x, T.toFun x = AddCommGroup.vzero → x = AddCommGroup.vzero) (k : Nat) :
    ∀ x, (pow T k).toFun x = AddCommGroup.vzero → x = AddCommGroup.vzero := by
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
    intro x hx
    exact ih x (hinj _ hx)

end LinearMap

/-! ## 2. Point Spectrum π(T) and Surjective Spectrum π'(T) -/

def pointSpectrum {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (lam : K) : Prop :=
  ¬ (∀ x y : X, (LinearMap.scalarSub lam T).toFun x = (LinearMap.scalarSub lam T).toFun y → x = y)

def surjSpectrum {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (lam : K) : Prop :=
  ¬ (∀ y : X, ∃ x : X, (LinearMap.scalarSub lam T).toFun x = y)

theorem pointSpectrum_iff_exists_nonzero {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (lam : K) :
    pointSpectrum T lam ↔ ∃ x : X, x ≠ AddCommGroup.vzero ∧ (LinearMap.scalarSub lam T).toFun x = AddCommGroup.vzero := by
  unfold pointSpectrum
  rw [LinearMap.injective_iff_ker_trivial]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro x hx
    apply Classical.byContradiction
    intro hxne
    exact hne ⟨x, hxne, hx⟩
  · rintro ⟨x, hxne, hx⟩ hall
    exact hxne (hall x hx)

/-! ## 3. Univariate Polynomials and Operator Evaluation p(T) -/

abbrev Poly (K : Type u) := List K

namespace Poly

variable {K : Type u} [Field K]

def IsNonzero (p : Poly K) : Prop :=
  ∃ c, c ∈ p ∧ c ≠ Field.zero

def add : Poly K → Poly K → Poly K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Field.add a b :: add p q

def scale (c : K) : Poly K → Poly K
  | [] => []
  | a :: p => Field.mul c a :: scale c p

def mul : Poly K → Poly K → Poly K
  | [], _ => []
  | a :: p, q => add (scale a q) (Field.zero :: mul p q)

def coeff : Poly K → Nat → K
  | [], _ => Field.zero
  | a :: _, 0 => a
  | _ :: p, n + 1 => coeff p n

theorem coeff_add (p q : Poly K) (n : Nat) :
    coeff (add p q) n = Field.add (coeff p n) (coeff q n) := by
  induction p generalizing q n with
  | nil =>
    simp only [add, coeff, Field.zero_add]
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [add, coeff, Field.add_zero]
    | cons b q =>
      cases n with
      | zero => rfl
      | succ n => exact ih q n

theorem coeff_scale (c : K) (p : Poly K) (n : Nat) :
    coeff (scale c p) n = Field.mul c (coeff p n) := by
  induction p generalizing n with
  | nil => simp only [scale, coeff, Field.mul_zero]
  | cons a p ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem isNonzero_iff_exists_coeff (p : Poly K) :
    IsNonzero p ↔ ∃ n, coeff p n ≠ Field.zero := by
  induction p with
  | nil =>
    constructor
    · rintro ⟨c, hc, _⟩; cases hc
    · rintro ⟨n, hn⟩; exact absurd rfl hn
  | cons a p ih =>
    constructor
    · rintro ⟨c, hc, hne⟩
      cases hc with
      | head => exact ⟨0, hne⟩
      | tail _ hmem =>
        obtain ⟨n, hn⟩ := ih.mp ⟨c, hmem, hne⟩
        exact ⟨n + 1, hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact ⟨a, List.Mem.head p, hn⟩
      | succ n =>
        obtain ⟨c, hmem, hne⟩ := ih.mpr ⟨n, hn⟩
        exact ⟨c, List.Mem.tail a hmem, hne⟩

theorem existsMaxNonzero (p : Poly K) (hp : IsNonzero p) :
    ∃ d, coeff p d ≠ Field.zero ∧ ∀ k, d < k → coeff p k = Field.zero := by
  induction p with
  | nil =>
    obtain ⟨c, hc, _⟩ := hp
    cases hc
  | cons a p ih =>
    by_cases htail : IsNonzero p
    · obtain ⟨d, hd, hmax⟩ := ih htail
      refine ⟨d + 1, hd, ?_⟩
      intro k hk
      cases k with
      | zero => omega
      | succ k => exact hmax k (by omega)
    · have ha : a ≠ Field.zero := by
        obtain ⟨c, hc, hne⟩ := hp
        cases hc with
        | head => exact hne
        | tail _ hmem => exact absurd ⟨c, hmem, hne⟩ htail
      refine ⟨0, ha, ?_⟩
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        apply Classical.byContradiction
        intro hne
        exact htail ((isNonzero_iff_exists_coeff p).mpr ⟨k, hne⟩)

theorem coeff_mul_zero_left {p q : Poly K} (hp : ∀ k, coeff p k = Field.zero) (n : Nat) :
    coeff (mul p q) n = Field.zero := by
  induction p generalizing n with
  | nil => rfl
  | cons b p' ih =>
    simp only [mul]
    have hb : b = Field.zero := hp 0
    rw [coeff_add, coeff_scale, hb, Field.zero_mul, Field.zero_add]
    cases n with
    | zero => rfl
    | succ m => exact ih (fun k => hp (k + 1)) m

theorem coeff_mul_top {p q : Poly K} {dp dq : Nat}
    (hp : ∀ k, dp < k → coeff p k = Field.zero)
    (hq : ∀ k, dq < k → coeff q k = Field.zero) :
    coeff (mul p q) (dp + dq) = Field.mul (coeff p dp) (coeff q dq) := by
  induction p generalizing dp with
  | nil =>
    simp only [mul, coeff, Field.zero_mul]
  | cons a p ih =>
    simp only [mul]
    rw [coeff_add, coeff_scale]
    cases dp with
    | zero =>
      simp only [Nat.zero_add, coeff]
      have htail : coeff (Field.zero :: mul p q) dq = Field.zero := by
        cases dq with
        | zero => rfl
        | succ dq' =>
          exact coeff_mul_zero_left (fun k => hp (k + 1) (by omega)) dq'
      rw [htail, Field.add_zero]
    | succ dp' =>
      have hq0 : coeff q (dp' + 1 + dq) = Field.zero := hq (dp' + 1 + dq) (by omega)
      rw [hq0, Field.mul_zero, Field.zero_add]
      have hidx : dp' + 1 + dq = (dp' + dq) + 1 := by omega
      rw [hidx]
      simp only [coeff]
      exact ih (fun k hk => hp (k + 1) (by omega))

theorem isNonzero_mul {p q : Poly K} (hp : IsNonzero p) (hq : IsNonzero q) :
    IsNonzero (mul p q) := by
  obtain ⟨dp, hdp, hpmax⟩ := existsMaxNonzero p hp
  obtain ⟨dq, hdq, hqmax⟩ := existsMaxNonzero q hq
  rw [isNonzero_iff_exists_coeff]
  refine ⟨dp + dq, ?_⟩
  rw [coeff_mul_top hpmax hqmax]
  exact Field.mul_ne_zero hdp hdq

/-- Operator evaluation p(T) via Horner's scheme: (c₀ + c₁ T + ...)(x). -/
def evalOp {X : Type v} [VecSpace K X] (p : Poly K) (T : Endo K X) : Endo K X :=
  match p with
  | [] => LinearMap.zeroMap
  | c :: rest => LinearMap.addMap (LinearMap.smulMap c LinearMap.id)
                  (LinearMap.comp T (evalOp rest T))

theorem evalOp_nil {X : Type v} [VecSpace K X] (T : Endo K X) (x : X) :
    (evalOp ([] : Poly K) T).toFun x = AddCommGroup.vzero := rfl

theorem evalOp_cons {X : Type v} [VecSpace K X] (c : K) (p : Poly K) (T : Endo K X) (x : X) :
    (evalOp (c :: p) T).toFun x =
    AddCommGroup.vadd (VecSpace.smul c x) (T.toFun ((evalOp p T).toFun x)) := rfl

theorem evalOp_comm_T {X : Type v} [VecSpace K X] (p : Poly K) (T : Endo K X) (x : X) :
    (evalOp p T).toFun (T.toFun x) = T.toFun ((evalOp p T).toFun x) := by
  induction p with
  | nil => exact T.map_zero.symm
  | cons c p ih =>
    simp only [evalOp_cons]
    rw [T.map_add, T.map_smul, ih]

theorem evalOp_add {X : Type v} [VecSpace K X] (p q : Poly K) (T : Endo K X) (x : X) :
    (evalOp (add p q) T).toFun x =
    AddCommGroup.vadd ((evalOp p T).toFun x) ((evalOp q T).toFun x) := by
  induction p generalizing q with
  | nil => simp only [add, evalOp_nil, AddCommGroup.vzero_add]
  | cons a p ih =>
    cases q with
    | nil => simp only [add, evalOp_nil, AddCommGroup.vadd_zero]
    | cons b q =>
      simp only [add, evalOp_cons]
      rw [VecSpace.add_smul, ih q, T.map_add]
      rw [AddCommGroup.vadd_assoc,
          ← AddCommGroup.vadd_assoc (VecSpace.smul b x) (T.toFun ((evalOp p T).toFun x)),
          AddCommGroup.vadd_comm (VecSpace.smul b x) (T.toFun ((evalOp p T).toFun x)),
          AddCommGroup.vadd_assoc, ← AddCommGroup.vadd_assoc]

theorem evalOp_scale {X : Type v} [VecSpace K X] (c : K) (p : Poly K) (T : Endo K X) (x : X) :
    (evalOp (scale c p) T).toFun x = VecSpace.smul c ((evalOp p T).toFun x) := by
  induction p with
  | nil => simp only [scale, evalOp_nil, VecSpace.smul_zero]
  | cons a p ih =>
    simp only [scale, evalOp_cons]
    rw [VecSpace.mul_smul, ih, T.map_smul, VecSpace.smul_add]

theorem evalOp_mul {X : Type v} [VecSpace K X] (p q : Poly K) (T : Endo K X) (x : X) :
    (evalOp (mul p q) T).toFun x = (evalOp p T).toFun ((evalOp q T).toFun x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [mul]
    rw [evalOp_add, evalOp_scale, evalOp_cons, evalOp_cons, VecSpace.zero_smul, AddCommGroup.vzero_add, ih]

theorem evalOp_linearSub {X : Type v} [VecSpace K X] (lam : K) (T : Endo K X) (x : X) :
    (evalOp [lam, Field.neg Field.one] T).toFun x = (LinearMap.scalarSub lam T).toFun x := by
  simp only [evalOp_cons, evalOp_nil, LinearMap.scalarSub, AddCommGroup.vsub]
  rw [T.map_zero, AddCommGroup.vadd_zero, VecSpace.neg_smul, VecSpace.one_smul, T.map_neg]

theorem evalOp_zero_of_all_zero {X : Type v} [VecSpace K X] {p : Poly K}
    (hp : ¬ IsNonzero p) (T : Endo K X) (x : X) :
    (evalOp p T).toFun x = AddCommGroup.vzero := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a = Field.zero := by
      apply Classical.byContradiction
      intro hne
      exact hp ⟨a, List.Mem.head p, hne⟩
    have hp' : ¬ IsNonzero p := fun ⟨c, hc, hne⟩ => hp ⟨c, List.Mem.tail a hc, hne⟩
    simp only [evalOp_cons]
    rw [ha, VecSpace.zero_smul, AddCommGroup.vzero_add, ih hp', T.map_zero]

/-- Synthetic division of p(z) by (lam - z): returns (r, q) with
    p(T) x = r • x + (lam - T)(q(T) x) and q.length < p.length for p ≠ []. -/
def divByLinearSub (lam : K) : Poly K → K × Poly K
  | [] => (Field.zero, [])
  | a :: p =>
    let (r, q) := divByLinearSub lam p
    -- p(z) = r + (lam - z) q(z)
    -- a + z p(z) = a + z r + z (lam - z) q(z)
    --            = (a + lam * r) + (lam - z) (-r + z q(z))
    (Field.add a (Field.mul lam r), Field.neg r :: q)

theorem divByLinearSub_length (lam : K) (p : Poly K) :
    (divByLinearSub lam p).2.length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [divByLinearSub, List.length_cons]
    exact congrArg Nat.succ ih

theorem divByLinearSub_spec {X : Type v} [VecSpace K X] (lam : K) (p : Poly K) (T : Endo K X) (x : X) :
    (evalOp p T).toFun x =
    AddCommGroup.vadd (VecSpace.smul (divByLinearSub lam p).1 x)
                  ((LinearMap.scalarSub lam T).toFun ((evalOp (divByLinearSub lam p).2 T).toFun x)) := by
  induction p with
  | nil =>
    simp only [divByLinearSub, evalOp_nil, VecSpace.zero_smul, LinearMap.map_zero, AddCommGroup.vzero_add]
  | cons a p ih =>
    simp only [divByLinearSub]
    let r := (divByLinearSub lam p).1
    let q := (divByLinearSub lam p).2
    change (evalOp (a :: p) T).toFun x =
      AddCommGroup.vadd (VecSpace.smul (Field.add a (Field.mul lam r)) x)
        ((LinearMap.scalarSub lam T).toFun ((evalOp (Field.neg r :: q) T).toFun x))
    rw [evalOp_cons, ih, T.map_add, T.map_smul]
    simp only [evalOp_cons, LinearMap.scalarSub, AddCommGroup.vsub]
    rw [VecSpace.add_smul, VecSpace.mul_smul, VecSpace.smul_add, VecSpace.neg_smul,
        VecSpace.smul_vneg, T.map_add, T.map_neg, T.map_smul, T.map_add, T.map_neg,
        T.map_smul, AddCommGroup.vneg_vadd, AddCommGroup.vneg_vneg]
    have hcancel : AddCommGroup.vadd (VecSpace.smul lam (VecSpace.smul r x))
      (AddCommGroup.vadd (AddCommGroup.vadd (AddCommGroup.vneg (VecSpace.smul lam (VecSpace.smul r x)))
                                    (VecSpace.smul lam (T.toFun ((evalOp q T).toFun x))))
                     (AddCommGroup.vadd (VecSpace.smul r (T.toFun x))
                                    (AddCommGroup.vneg (T.toFun (T.toFun ((evalOp q T).toFun x)))))) =
      AddCommGroup.vadd (VecSpace.smul r (T.toFun x))
                    (AddCommGroup.vadd (VecSpace.smul lam (T.toFun ((evalOp q T).toFun x)))
                                   (AddCommGroup.vneg (T.toFun (T.toFun ((evalOp q T).toFun x))))) := by
      rw [← AddCommGroup.vadd_assoc (VecSpace.smul lam (VecSpace.smul r x)),
          ← AddCommGroup.vadd_assoc (VecSpace.smul lam (VecSpace.smul r x)),
          AddCommGroup.vadd_neg, AddCommGroup.vzero_add]
      rw [← AddCommGroup.vadd_assoc,
          AddCommGroup.vadd_comm (VecSpace.smul lam (T.toFun ((evalOp q T).toFun x))),
          AddCommGroup.vadd_assoc]
    rw [AddCommGroup.vadd_assoc (VecSpace.smul a x), hcancel]

/-- Tighter length bound when stripping trailing zeros first. -/
noncomputable def trim : Poly K → Poly K
  | [] => []
  | a :: p =>
    match trim p with
    | [] => open Classical in if a = Field.zero then [] else [a]
    | t => a :: t

theorem evalOp_trim {X : Type v} [VecSpace K X] (p : Poly K) (T : Endo K X) (x : X) :
    (evalOp (trim p) T).toFun x = (evalOp p T).toFun x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    cases h : trim p with
    | nil =>
      rw [h] at ih
      simp only [evalOp_nil] at ih
      by_cases ha : a = Field.zero
      · simp only [ha, ↓reduceIte, evalOp_nil, evalOp_cons, VecSpace.zero_smul, AddCommGroup.vzero_add]
        rw [← ih, T.map_zero]
      · simp only [ha, ↓reduceIte, evalOp_cons, evalOp_nil, T.map_zero, AddCommGroup.vadd_zero]
        rw [← ih, T.map_zero, AddCommGroup.vadd_zero]
    | cons b t =>
      show (evalOp (a :: b :: t) T).toFun x = (evalOp (a :: p) T).toFun x
      rw [evalOp_cons, ← h, ih]
      rfl

private theorem getLast_eq_of_eq {α : Type u} {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h; rfl

theorem trim_last_ne_zero (p : Poly K) :
    ∀ hne : trim p ≠ [], (trim p).getLast hne ≠ Field.zero := by
  induction p with
  | nil => intro h; exact absurd rfl h
  | cons a p ih =>
    intro hne
    have hcases : trim p = [] ∨ ∃ b t, trim p = b :: t := by
      cases trim p with
      | nil => exact Or.inl rfl
      | cons b t => exact Or.inr ⟨b, t, rfl⟩
    rcases hcases with h | ⟨b, t, h⟩
    · have htr : trim (a :: p) = (open Classical in if a = Field.zero then [] else [a]) := by
        simp only [trim, h]
      by_cases ha : a = Field.zero
      · have hnil : trim (a :: p) = [] := by rw [htr]; simp only [ha, ↓reduceIte]
        exact absurd hnil hne
      · have htr' : trim (a :: p) = [a] := by rw [htr]; simp only [ha, ↓reduceIte]
        rw [getLast_eq_of_eq htr' hne (List.cons_ne_nil a [])]
        exact ha
    · have htr : trim (a :: p) = a :: b :: t := by simp only [trim, h]
      have hpne : trim p ≠ [] := by rw [h]; exact List.cons_ne_nil b t
      rw [getLast_eq_of_eq htr hne (List.cons_ne_nil a (b :: t)),
          List.getLast_cons (List.cons_ne_nil b t),
          getLast_eq_of_eq h.symm (List.cons_ne_nil b t) hpne]
      exact ih hpne

theorem trim_ne_nil_of_isNonzero {p : Poly K} (hp : IsNonzero p) : trim p ≠ [] := by
  induction p with
  | nil => obtain ⟨c, hc, _⟩ := hp; cases hc
  | cons a p ih =>
    simp only [trim]
    cases h : trim p with
    | nil =>
      by_cases htail : IsNonzero p
      · exact absurd h (ih htail)
      · have ha : a ≠ Field.zero := by
          obtain ⟨c, hc, hne⟩ := hp
          cases hc with
          | head => exact hne
          | tail _ hmem => exact absurd ⟨c, hmem, hne⟩ htail
        simp only [ha, ↓reduceIte]
        exact List.cons_ne_nil a []
    | cons b t => exact List.cons_ne_nil a (b :: t)

theorem divByLinearSub_trim_length_lt (lam : K) (p : Poly K)
    (hne : trim p ≠ []) (_hr : (divByLinearSub lam (trim p)).1 = Field.zero) :
    (trim (divByLinearSub lam (trim p)).2).length < (trim p).length := by
  have hlast_zero : ∀ (q : Poly K) (hq : q ≠ []), (divByLinearSub lam q).2.getLast
      (by intro h; rw [← List.length_eq_zero_iff, divByLinearSub_length, List.length_eq_zero_iff] at h; exact hq h) = Field.zero := by
    intro q
    induction q with
    | nil => intro hq; exact absurd rfl hq
    | cons a q ih =>
      intro _
      cases q with
      | nil =>
        simp only [divByLinearSub, List.getLast_singleton, Field.neg_zero]
      | cons b q' =>
        have hqne : b :: q' ≠ [] := List.cons_ne_nil b q'
        have hq2ne : (divByLinearSub lam (b :: q')).2 ≠ [] := by
          intro h
          rw [← List.length_eq_zero_iff, divByLinearSub_length] at h
          exact Nat.succ_ne_zero _ h
        have hcons : (divByLinearSub lam (a :: b :: q')).2 =
            Field.neg (divByLinearSub lam (b :: q')).1 :: (divByLinearSub lam (b :: q')).2 := rfl
        rw [getLast_eq_of_eq hcons _ (List.cons_ne_nil _ _), List.getLast_cons hq2ne]
        exact ih hqne
  have htrim_lt : ∀ (s : Poly K) (hs : s ≠ []), s.getLast hs = Field.zero → (trim s).length < s.length := by
    intro s
    induction s with
    | nil => intro hs; exact absurd rfl hs
    | cons a s ih =>
      intro hs hlast
      cases s with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        simp only [trim, hlast, ↓reduceIte, List.length_nil, List.length_singleton]
        exact Nat.zero_lt_one
      | cons b s' =>
        have hsne : b :: s' ≠ [] := List.cons_ne_nil b s'
        rw [List.getLast_cons hsne] at hlast
        have hlt := ih hsne hlast
        have hcases : trim (b :: s') = [] ∨ ∃ c t, trim (b :: s') = c :: t := by
          cases trim (b :: s') with
          | nil => exact Or.inl rfl
          | cons c t => exact Or.inr ⟨c, t, rfl⟩
        rcases hcases with hts | ⟨c, t, hts⟩
        · have htr : trim (a :: b :: s') = (open Classical in if a = Field.zero then [] else [a]) := by
            conv => lhs; unfold trim
            rw [hts]
          rw [htr]
          by_cases ha : a = Field.zero
          · simp only [ha, ↓reduceIte, List.length_nil, List.length_cons]; omega
          · simp only [ha, ↓reduceIte, List.length_cons, List.length_nil]; omega
        · have htr : trim (a :: b :: s') = a :: c :: t := by
            conv => lhs; unfold trim
            rw [hts]
          rw [htr, List.length_cons, List.length_cons]
          rw [hts, List.length_cons] at hlt
          simp only [List.length_cons] at hlt ⊢
          omega
  have hqne : (divByLinearSub lam (trim p)).2 ≠ [] := by
    intro h
    rw [← List.length_eq_zero_iff, divByLinearSub_length, List.length_eq_zero_iff] at h
    exact hne h
  have hlt := htrim_lt (divByLinearSub lam (trim p)).2 hqne (hlast_zero (trim p) hne)
  rw [divByLinearSub_length] at hlt
  exact hlt

theorem divByLinearSub_isNonzero_of_rem_zero (lam : K) (p : Poly K)
    (hp : IsNonzero p) (hr : (divByLinearSub lam p).1 = Field.zero) :
    IsNonzero (divByLinearSub lam p).2 := by
  induction p with
  | nil => obtain ⟨c, hc, _⟩ := hp; cases hc
  | cons a p ih =>
    simp only [divByLinearSub] at hr ⊢
    let r := (divByLinearSub lam p).1
    let q := (divByLinearSub lam p).2
    by_cases hr0 : r = Field.zero
    · have ha0 : a = Field.zero := by
        change Field.add a (Field.mul lam r) = Field.zero at hr
        rw [hr0, Field.mul_zero, Field.add_zero] at hr
        exact hr
      have hp' : IsNonzero p := by
        obtain ⟨c, hc, hne⟩ := hp
        cases hc with
        | head => exact absurd ha0 hne
        | tail _ hmem => exact ⟨c, hmem, hne⟩
      obtain ⟨c, hmem, hne⟩ := ih hp' hr0
      exact ⟨c, List.Mem.tail _ hmem, hne⟩
    · exact ⟨Field.neg r, List.Mem.head q, Field.neg_ne_zero hr0⟩

/-- Strong induction helper: factor out all powers of (lam - T) from p(T) when p ≠ 0. -/
theorem factor_out_linearSub {X : Type v} [VecSpace K X] (lam : K) (T : Endo K X) :
    ∀ n (p : Poly K), (trim p).length ≤ n → IsNonzero p →
      ∃ (k : Nat) (q s : Poly K) (r : K),
        r ≠ Field.zero ∧ IsNonzero q ∧
        (∀ x, (evalOp p T).toFun x = (LinearMap.pow (LinearMap.scalarSub lam T) k).toFun ((evalOp q T).toFun x)) ∧
        (∀ x, (evalOp q T).toFun x = AddCommGroup.vadd (VecSpace.smul r x)
              ((LinearMap.scalarSub lam T).toFun ((evalOp s T).toFun x))) := by
  intro n
  induction n with
  | zero =>
    intro p hlen hp
    have hne := trim_ne_nil_of_isNonzero hp
    cases h : trim p with
    | nil => exact absurd h hne
    | cons a t => rw [h, List.length_cons] at hlen; omega
  | succ n ih =>
    intro p hlen hp
    have htrim_nz : IsNonzero (trim p) := by
      have hne := trim_ne_nil_of_isNonzero hp
      exact ⟨(trim p).getLast hne, List.getLast_mem hne, trim_last_ne_zero p hne⟩
    by_cases hr : (divByLinearSub lam (trim p)).1 = Field.zero
    · have hq_nz : IsNonzero (divByLinearSub lam (trim p)).2 :=
        divByLinearSub_isNonzero_of_rem_zero lam (trim p) htrim_nz hr
      have hlt : (trim (divByLinearSub lam (trim p)).2).length < (trim p).length :=
        divByLinearSub_trim_length_lt lam p (trim_ne_nil_of_isNonzero hp) hr
      obtain ⟨k, q, s, r, hrne, hqnz, hpow, hrem⟩ :=
        ih (divByLinearSub lam (trim p)).2 (by omega) hq_nz
      refine ⟨k + 1, q, s, r, hrne, hqnz, ?_, hrem⟩
      intro x
      rw [← evalOp_trim p T x, divByLinearSub_spec lam (trim p) T x, hr,
          VecSpace.zero_smul, AddCommGroup.vzero_add, hpow, LinearMap.pow_succ]
    · refine ⟨0, trim p, (divByLinearSub lam (trim p)).2, (divByLinearSub lam (trim p)).1,
              hr, htrim_nz, ?_, ?_⟩
      · intro x; exact (evalOp_trim p T x).symm
      · intro x; exact divByLinearSub_spec lam (trim p) T x

end Poly

/-! ## 4. The Subspace Y = E_X(T), Restriction T_Y, and Quotient T'_Y -/

def InEY {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (x : X) : Prop :=
  ∃ p : Poly K, Poly.IsNonzero p ∧ (Poly.evalOp p T).toFun x = AddCommGroup.vzero

theorem inEY_zero {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :
    InEY T AddCommGroup.vzero :=
  ⟨[Field.one], ⟨Field.one, List.Mem.head [], Field.one_ne_zero⟩, LinearMap.map_zero _⟩

theorem inEY_add {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X)
    {x y : X} (hx : InEY T x) (hy : InEY T y) : InEY T (AddCommGroup.vadd x y) := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  refine ⟨Poly.mul p q, Poly.isNonzero_mul hp hq, ?_⟩
  rw [(Poly.evalOp (Poly.mul p q) T).map_add]
  have h1 : (Poly.evalOp (Poly.mul p q) T).toFun x = AddCommGroup.vzero := by
    rw [Poly.evalOp_mul]
    -- p(T)(q(T) x) = q(T)(p(T) x) — prove commutativity directly via evalOp_mul_comm?
    -- Better: use q * p for x? No, let's prove evalOp_comm!
    have hcomm : ∀ (a b : Poly K) (z : X),
        (Poly.evalOp a T).toFun ((Poly.evalOp b T).toFun z) =
        (Poly.evalOp b T).toFun ((Poly.evalOp a T).toFun z) := by
      intro a b
      induction a with
      | nil => intro z; simp only [Poly.evalOp_nil, LinearMap.map_zero]
      | cons c a iha =>
        intro z
        simp only [Poly.evalOp_cons]
        rw [(Poly.evalOp b T).map_add, (Poly.evalOp b T).map_smul,
            Poly.evalOp_comm_T b T, iha z]
    rw [hcomm p q x, hpx, LinearMap.map_zero]
  have h2 : (Poly.evalOp (Poly.mul p q) T).toFun y = AddCommGroup.vzero := by
    rw [Poly.evalOp_mul, hqy, LinearMap.map_zero]
  rw [h1, h2, AddCommGroup.vzero_add]

theorem inEY_neg {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X)
    {x : X} (hx : InEY T x) : InEY T (AddCommGroup.vneg x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, ?_⟩
  rw [LinearMap.map_neg, hpx, AddCommGroup.vneg_zero]

theorem inEY_smul {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X)
    (a : K) {x : X} (hx : InEY T x) : InEY T (VecSpace.smul a x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, ?_⟩
  rw [(Poly.evalOp p T).map_smul, hpx, VecSpace.smul_zero]

theorem inEY_T {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X)
    {x : X} (hx : InEY T x) : InEY T (T.toFun x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, ?_⟩
  rw [Poly.evalOp_comm_T, hpx, T.map_zero]

theorem inEY_of_ker_scalarSub {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (lam : K) {x : X}
    (hx : (LinearMap.scalarSub lam T).toFun x = AddCommGroup.vzero) : InEY T x := by
  refine ⟨[lam, Field.neg Field.one], ?_, ?_⟩
  · exact ⟨Field.neg Field.one, List.Mem.tail lam (List.Mem.head []), Field.neg_ne_zero Field.one_ne_zero⟩
  · rw [Poly.evalOp_linearSub, hx]

/-- The subspace Y = E_X(T) as a subtype of X. -/
def EY {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :=
  { x : X // InEY T x }

instance {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :
    VecSpace K (EY T) where
  vzero := ⟨AddCommGroup.vzero, inEY_zero T⟩
  vadd x y := ⟨AddCommGroup.vadd x.1 y.1, inEY_add T x.2 y.2⟩
  vneg x := ⟨AddCommGroup.vneg x.1, inEY_neg T x.2⟩
  smul a x := ⟨VecSpace.smul a x.1, inEY_smul T a x.2⟩
  vadd_assoc x y z := Subtype.ext (AddCommGroup.vadd_assoc x.1 y.1 z.1)
  vzero_add x := Subtype.ext (AddCommGroup.vzero_add x.1)
  vadd_neg x := Subtype.ext (AddCommGroup.vadd_neg x.1)
  vadd_comm x y := Subtype.ext (AddCommGroup.vadd_comm x.1 y.1)
  smul_add a x y := Subtype.ext (VecSpace.smul_add a x.1 y.1)
  add_smul a b x := Subtype.ext (VecSpace.add_smul a b x.1)
  mul_smul a b x := Subtype.ext (VecSpace.mul_smul a b x.1)
  one_smul x := Subtype.ext (VecSpace.one_smul x.1)

/-- The restriction operator T_Y : Y → Y. -/
def restrictEY {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :
    Endo K (EY T) where
  toFun x := ⟨T.toFun x.1, inEY_T T x.2⟩
  map_add x y := Subtype.ext (T.map_add x.1 y.1)
  map_smul a x := Subtype.ext (T.map_smul a x.1)

/-- Quotient equivalence relation x ~ y ↔ x - y ∈ Y. -/
def QuotRel {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) (x y : X) : Prop :=
  InEY T (AddCommGroup.vsub x y)

def QuotEY {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :=
  Quot (QuotRel T)

theorem quotRel_refl {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) (x : X) :
    QuotRel T x x := by
  unfold QuotRel
  rw [AddCommGroup.vsub_self]
  exact inEY_zero T

theorem quotRel_symm {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X)
    {x y : X} (h : QuotRel T x y) : QuotRel T y x := by
  unfold QuotRel at h ⊢
  rw [← AddCommGroup.vsub_vneg_eq]
  exact inEY_neg T h

theorem quotRel_trans {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X)
    {x y z : X} (hxy : QuotRel T x y) (hyz : QuotRel T y z) : QuotRel T x z := by
  unfold QuotRel at hxy hyz ⊢
  rw [← AddCommGroup.vsub_add_vsub x y z]
  exact inEY_add T hxy hyz

theorem quotEY_eq_iff {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X)
    (x y : X) :
    Quot.mk (QuotRel T) x = Quot.mk (QuotRel T) y ↔ QuotRel T x y := by
  constructor
  · intro h
    -- Soundness of quotient via lift to Prop
    let hfn : QuotEY T → Prop := Quot.lift (fun z => QuotRel T x z) (by
      intro a b hab
      apply propext
      constructor
      · intro hxa; exact quotRel_trans T hxa hab
      · intro hxb; exact quotRel_trans T hxb (quotRel_symm T hab))
    have h1 : hfn (Quot.mk (QuotRel T) x) = hfn (Quot.mk (QuotRel T) y) := congrArg hfn h
    have h2 : QuotRel T x x = QuotRel T x y := h1
    exact h2 ▸ quotRel_refl T x
  · exact Quot.sound

def quotAdd {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :
    QuotEY T → QuotEY T → QuotEY T :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk (QuotRel T) (AddCommGroup.vadd x y))
      (fun y₁ y₂ hy => Quot.sound (by
        unfold QuotRel at hy ⊢
        rw [AddCommGroup.vsub_add_distrib, AddCommGroup.vsub_self, AddCommGroup.vzero_add]
        exact hy)))
    (fun x₁ x₂ hx => funext fun qy =>
      Quot.ind (β := fun q => Quot.lift (fun y => Quot.mk (QuotRel T) (AddCommGroup.vadd x₁ y)) _ q =
                              Quot.lift (fun y => Quot.mk (QuotRel T) (AddCommGroup.vadd x₂ y)) _ q)
        (fun y => Quot.sound (by
          unfold QuotRel at hx ⊢
          rw [AddCommGroup.vsub_add_distrib, AddCommGroup.vsub_self, AddCommGroup.vadd_zero]
          exact hx)) qy)

def quotNeg {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :
    QuotEY T → QuotEY T :=
  Quot.lift (fun x => Quot.mk (QuotRel T) (AddCommGroup.vneg x))
    (fun x y h => Quot.sound (by
      unfold QuotRel at h ⊢
      simp only [AddCommGroup.vsub]
      rw [← AddCommGroup.vneg_vadd]
      exact inEY_neg T h))

def quotSmul {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) (a : K) :
    QuotEY T → QuotEY T :=
  Quot.lift (fun x => Quot.mk (QuotRel T) (VecSpace.smul a x))
    (fun x y h => Quot.sound (by
      unfold QuotRel at h ⊢
      rw [← VecSpace.smul_vsub]
      exact inEY_smul T a h))

instance {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :
    VecSpace K (QuotEY T) where
  vzero := Quot.mk (QuotRel T) AddCommGroup.vzero
  vadd := quotAdd T
  vneg := quotNeg T
  smul := quotSmul T
  vadd_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk (QuotRel T)) (AddCommGroup.vadd_assoc a b c)
  vzero_add := fun x => Quot.ind (β := fun q => quotAdd T (Quot.mk (QuotRel T) AddCommGroup.vzero) q = q)
    (fun a => congrArg (Quot.mk (QuotRel T)) (AddCommGroup.vzero_add a)) x
  vadd_neg := fun x => Quot.ind (β := fun q => quotAdd T q (quotNeg T q) = Quot.mk (QuotRel T) AddCommGroup.vzero)
    (fun a => congrArg (Quot.mk (QuotRel T)) (AddCommGroup.vadd_neg a)) x
  vadd_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (QuotRel T)) (AddCommGroup.vadd_comm a b)
  smul_add := fun c x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (QuotRel T)) (VecSpace.smul_add c a b)
  add_smul := fun c d x => Quot.ind (β := fun q => quotSmul T (Field.add c d) q = quotAdd T (quotSmul T c q) (quotSmul T d q))
    (fun a => congrArg (Quot.mk (QuotRel T)) (VecSpace.add_smul c d a)) x
  mul_smul := fun c d x => Quot.ind (β := fun q => quotSmul T (Field.mul c d) q = quotSmul T c (quotSmul T d q))
    (fun a => congrArg (Quot.mk (QuotRel T)) (VecSpace.mul_smul c d a)) x
  one_smul := fun x => Quot.ind (β := fun q => quotSmul T Field.one q = q)
    (fun a => congrArg (Quot.mk (QuotRel T)) (VecSpace.one_smul a)) x

/-- The quotient operator T'_Y : X/Y → X/Y. -/
def quotientEY {K : Type u} {X : Type v} [Field K] [VecSpace K X] (T : Endo K X) :
    Endo K (QuotEY T) where
  toFun := Quot.lift (fun x => Quot.mk (QuotRel T) (T.toFun x))
    (fun x y h => Quot.sound (by
      unfold QuotRel at h ⊢
      rw [← T.map_sub]
      exact inEY_T T h))
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (QuotRel T)) (T.map_add a b)
  map_smul := fun c x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (QuotRel T)) (T.map_smul c a)

/-! ## 5. Main Universal Theorems for Questions 7 and 8 -/

/-- Question 7 (Part 1): π(T) = π(T_Y) holds for every linear operator T. -/
theorem harte_q7_pi_eq_pi_restriction {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (lam : K) :
    pointSpectrum T lam ↔ pointSpectrum (restrictEY T) lam := by
  rw [pointSpectrum_iff_exists_nonzero, pointSpectrum_iff_exists_nonzero]
  constructor
  · rintro ⟨x, hxne, hx⟩
    refine ⟨⟨x, inEY_of_ker_scalarSub T lam hx⟩, ?_, Subtype.ext hx⟩
    intro h
    exact hxne (congrArg Subtype.val h)
  · rintro ⟨⟨x, _⟩, hxne, hx⟩
    refine ⟨x, ?_, congrArg Subtype.val hx⟩
    intro h
    exact hxne (Subtype.ext h)

/-- Question 7 (Part 2): π'(T_Y) ⊆ π(T) always holds for every linear operator T. -/
theorem harte_q7_pi'_restriction_subset_pi {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (lam : K) :
    surjSpectrum (restrictEY T) lam → pointSpectrum T lam := by
  intro hnotSurj
  apply Classical.byContradiction
  intro hnotPi
  -- Since lam ∉ π(T), (lam - T) is injective on X.
  have hinj : ∀ x : X, (LinearMap.scalarSub lam T).toFun x = AddCommGroup.vzero → x = AddCommGroup.vzero := by
    intro x hx
    apply Classical.byContradiction
    intro hxne
    exact hnotPi ((pointSpectrum_iff_exists_nonzero T lam).mpr ⟨x, hxne, hx⟩)
  -- Show (lam - T_Y) is surjective on Y, contradicting hnotSurj.
  apply hnotSurj
  intro ⟨y, p, hp, hpy⟩
  obtain ⟨k, q, s, r, hrne, hqnz, hpow, hrem⟩ :=
    Poly.factor_out_linearSub lam T (Poly.trim p).length p (Nat.le_refl _) hp
  have hqy : (Poly.evalOp q T).toFun y = AddCommGroup.vzero := by
    apply LinearMap.injective_pow hinj k
    rw [← hpow y, hpy]
  -- From 0 = q(T) y = r • y + (lam - T)(s(T) y), solve for y = (lam - T)(-r⁻¹ • s(T) y).
  have hsy_eq := hrem y
  rw [hqy] at hsy_eq
  let w : X := VecSpace.smul (Field.neg (Field.inv r)) ((Poly.evalOp s T).toFun y)
  have hw_in : InEY T w := by
    refine ⟨q, hqnz, ?_⟩
    show (Poly.evalOp q T).toFun (VecSpace.smul (Field.neg (Field.inv r)) ((Poly.evalOp s T).toFun y)) = AddCommGroup.vzero
    rw [(Poly.evalOp q T).map_smul]
    -- q(T)(s(T) y) = s(T)(q(T) y) = s(T) 0 = 0
    have hcomm : ∀ (a b : Poly K) (z : X),
        (Poly.evalOp a T).toFun ((Poly.evalOp b T).toFun z) =
        (Poly.evalOp b T).toFun ((Poly.evalOp a T).toFun z) := by
      intro a b
      induction a with
      | nil => intro z; simp only [Poly.evalOp_nil, LinearMap.map_zero]
      | cons c a iha =>
        intro z
        simp only [Poly.evalOp_cons]
        rw [(Poly.evalOp b T).map_add, (Poly.evalOp b T).map_smul,
            Poly.evalOp_comm_T b T, iha z]
    rw [hcomm q s y, hqy, LinearMap.map_zero, VecSpace.smul_zero]
  refine ⟨⟨w, hw_in⟩, Subtype.ext ?_⟩
  show (LinearMap.scalarSub lam T).toFun w = y
  simp only [w]
  rw [(LinearMap.scalarSub lam T).map_smul, VecSpace.neg_smul]
  have h1 : (LinearMap.scalarSub lam T).toFun ((Poly.evalOp s T).toFun y) =
            AddCommGroup.vneg (VecSpace.smul r y) := by
    exact AddCommGroup.vneg_eq_of_vadd_eq_zero hsy_eq.symm
  rw [h1, VecSpace.smul_vneg, AddCommGroup.vneg_vneg, ← VecSpace.mul_smul,
      Field.inv_mul r hrne, VecSpace.one_smul]

/-- Question 8 (Complete Resolution — YES):
    π(T'_Y) = ∅ for every linear operator T on every vector space over any field
    (and in particular for every bounded operator on every complex Banach space). -/
theorem harte_q8_pi_quotient_empty {K : Type u} {X : Type v} [Field K] [VecSpace K X]
    (T : Endo K X) (lam : K) :
    ¬ pointSpectrum (quotientEY T) lam := by
  rw [pointSpectrum_iff_exists_nonzero]
  rintro ⟨qx, hqxne, hqx⟩
  revert hqxne hqx
  refine Quot.ind (β := fun (q : QuotEY T) => q ≠ AddCommGroup.vzero →
      (LinearMap.scalarSub lam (quotientEY T)).toFun q = AddCommGroup.vzero → False) ?_ qx
  intro x hxne hx
  -- (lam - T'_Y)(x + Y) = 0 + Y means (lam - T) x ∈ Y.
  have hrel : QuotRel T ((LinearMap.scalarSub lam T).toFun x) AddCommGroup.vzero :=
    (quotEY_eq_iff T _ _).mp hx
  unfold QuotRel at hrel
  simp only [AddCommGroup.vsub, AddCommGroup.vneg_zero, AddCommGroup.vadd_zero] at hrel
  -- So there exists nonzero p with p(T)((lam - T) x) = 0.
  obtain ⟨p, hp, hpx⟩ := hrel
  -- Then q(z) = p(z) * (lam - z) is nonzero and q(T) x = 0, so x ∈ Y!
  have hlin_nz : Poly.IsNonzero [lam, Field.neg Field.one] :=
    ⟨Field.neg Field.one, List.Mem.tail lam (List.Mem.head []), Field.neg_ne_zero Field.one_ne_zero⟩
  have hx_in_Y : InEY T x := by
    refine ⟨Poly.mul p [lam, Field.neg Field.one], Poly.isNonzero_mul hp hlin_nz, ?_⟩
    rw [Poly.evalOp_mul, Poly.evalOp_linearSub, hpx]
  -- Hence x + Y = 0 + Y, contradicting hxne.
  apply hxne
  exact (quotEY_eq_iff T x AddCommGroup.vzero).mpr (by
    unfold QuotRel
    simp only [AddCommGroup.vsub, AddCommGroup.vneg_zero, AddCommGroup.vadd_zero]
    exact hx_in_Y)

/-! ## 6. Complete Counterexample for Question 7 on the Complex Banach Space ℓ^∞(ℕ, ℂ) -/

/-- A Dedekind-complete ordered field (characterizing ℝ up to unique isomorphism). -/
class CompleteOrderedField (R : Type u) extends Field R where
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  sSup : (R → Prop) → R
  le_sSup : ∀ (S : R → Prop) (M x : R), (∀ y, S y → le y M) → S x → le x (sSup S)
  sSup_le : ∀ (S : R → Prop) (x₀ M : R), S x₀ → (∀ y, S y → le y M) → le (sSup S) M

namespace CompleteOrderedField

variable {R : Type u} [CompleteOrderedField R]

theorem sq_nonneg (a : R) : le Field.zero (Field.mul a a) := by
  rcases le_total Field.zero a with h | h
  · exact mul_nonneg a a h h
  · have hneg : le Field.zero (Field.neg a) := by
      have := add_le_add_left a Field.zero (Field.neg a) h
      rw [Field.neg_add, Field.add_zero] at this
      exact this
    have := mul_nonneg (Field.neg a) (Field.neg a) hneg hneg
    rw [Field.neg_mul, Field.mul_neg, Field.neg_neg] at this
    exact this

theorem add_nonneg {a b : R} (ha : le Field.zero a) (hb : le Field.zero b) :
    le Field.zero (Field.add a b) := by
  have h1 := add_le_add_left Field.zero b a hb
  rw [Field.add_zero] at h1
  exact le_trans Field.zero a (Field.add a b) ha h1

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) :
    le (Field.add a c) (Field.add b d) := by
  have h3 := add_le_add_left c d a h2
  have h4 := add_le_add_left a b d h1
  rw [Field.add_comm d a, Field.add_comm d b] at h4
  exact le_trans _ _ _ h3 h4

theorem sq_add_sq_eq_zero {a b : R} (h : Field.add (Field.mul a a) (Field.mul b b) = Field.zero) :
    a = Field.zero ∧ b = Field.zero := by
  have ha2 : le Field.zero (Field.mul a a) := sq_nonneg a
  have hb2 : le Field.zero (Field.mul b b) := sq_nonneg b
  have ha_le : le (Field.mul a a) Field.zero := by
    have := add_le_add_left Field.zero (Field.mul b b) (Field.mul a a) hb2
    rw [Field.add_zero, h] at this
    exact this
  have ha2z : Field.mul a a = Field.zero := le_antisymm _ _ ha_le ha2
  have hb2z : Field.mul b b = Field.zero := by
    rw [ha2z, Field.zero_add] at h; exact h
  constructor
  · apply Classical.byContradiction; intro ha; exact Field.mul_ne_zero ha ha ha2z
  · apply Classical.byContradiction; intro hb; exact Field.mul_ne_zero hb hb hb2z

end CompleteOrderedField

/-- Complex numbers ℂ = R × R over a complete ordered field R (i.e., ℝ). -/
structure Complex (R : Type u) where
  re : R
  im : R

namespace Complex

variable {R : Type u} [CompleteOrderedField R]

def normSq (z : Complex R) : R :=
  Field.add (Field.mul z.re z.re) (Field.mul z.im z.im)

theorem normSq_nonneg (z : Complex R) : CompleteOrderedField.le Field.zero (normSq z) :=
  CompleteOrderedField.add_nonneg (CompleteOrderedField.sq_nonneg z.re)
                                  (CompleteOrderedField.sq_nonneg z.im)

theorem normSq_eq_zero_iff (z : Complex R) :
    normSq z = Field.zero ↔ z = ⟨Field.zero, Field.zero⟩ := by
  constructor
  · intro h
    obtain ⟨hre, him⟩ := CompleteOrderedField.sq_add_sq_eq_zero h
    cases z; simp only at hre him; rw [hre, him]
  · intro h; rw [h]; unfold normSq; rw [Field.mul_zero, Field.zero_add]

def czero : Complex R := ⟨Field.zero, Field.zero⟩
def cone : Complex R := ⟨Field.one, Field.zero⟩
def cadd (z w : Complex R) : Complex R := ⟨Field.add z.re w.re, Field.add z.im w.im⟩
def cneg (z : Complex R) : Complex R := ⟨Field.neg z.re, Field.neg z.im⟩
def cmul (z w : Complex R) : Complex R :=
  ⟨Field.sub (Field.mul z.re w.re) (Field.mul z.im w.im),
   Field.add (Field.mul z.re w.im) (Field.mul z.im w.re)⟩
def cinv (z : Complex R) : Complex R :=
  let d := Field.inv (normSq z)
  ⟨Field.mul z.re d, Field.mul (Field.neg z.im) d⟩

omit [CompleteOrderedField R] in
theorem ext {z w : Complex R} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only at h1 h2; rw [h1, h2]

instance : Field (Complex R) where
  zero := czero
  one := cone
  add := cadd
  neg := cneg
  mul := cmul
  inv := cinv
  add_assoc a b c := ext (Field.add_assoc _ _ _) (Field.add_assoc _ _ _)
  zero_add a := ext (Field.zero_add _) (Field.zero_add _)
  add_neg a := ext (Field.add_neg _) (Field.add_neg _)
  add_comm a b := ext (Field.add_comm _ _) (Field.add_comm _ _)
  mul_assoc a b c := by
    have hswap : ∀ p q r s : R, Field.add (Field.add p q) (Field.add r s) =
                                Field.add (Field.add p r) (Field.add q s) := fun p q r s => by
      rw [Field.add_assoc, ← Field.add_assoc q r s, Field.add_comm q r,
          Field.add_assoc r q s, ← Field.add_assoc]
    apply ext
    · simp only [cmul, Field.sub]
      rw [Field.right_distrib, Field.right_distrib, Field.left_distrib, Field.left_distrib,
          Field.neg_mul, Field.mul_neg, Field.neg_add_distrib, Field.neg_add_distrib,
          Field.mul_assoc, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc]
      rw [hswap, Field.add_comm (Field.neg (Field.mul a.im (Field.mul b.im c.re)))]
    · simp only [cmul, Field.sub]
      rw [Field.right_distrib, Field.right_distrib, Field.left_distrib, Field.left_distrib,
          Field.neg_mul, Field.mul_neg,
          Field.mul_assoc, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc]
      rw [hswap, Field.add_comm (Field.neg (Field.mul a.im (Field.mul b.im c.im)))]
  one_mul a := by
    apply ext
    · simp only [cmul, cone, Field.sub, Field.one_mul, Field.zero_mul, Field.neg_zero, Field.add_zero]
    · simp only [cmul, cone, Field.one_mul, Field.zero_mul, Field.add_zero]
  mul_comm a b := by
    apply ext
    · simp only [cmul, Field.sub]; rw [Field.mul_comm a.re b.re, Field.mul_comm a.im b.im]
    · simp only [cmul]; rw [Field.mul_comm a.re b.im, Field.mul_comm a.im b.re, Field.add_comm]
  left_distrib a b c := by
    apply ext
    · simp only [cmul, cadd, Field.sub]
      rw [Field.left_distrib, Field.left_distrib, Field.neg_add_distrib]
      rw [Field.add_assoc, ← Field.add_assoc (Field.mul a.re c.re),
          Field.add_comm (Field.mul a.re c.re), Field.add_assoc, ← Field.add_assoc]
    · simp only [cmul, cadd]
      rw [Field.left_distrib, Field.left_distrib]
      rw [Field.add_assoc, ← Field.add_assoc (Field.mul a.re c.im),
          Field.add_comm (Field.mul a.re c.im), Field.add_assoc, ← Field.add_assoc]
  mul_inv a ha := by
    have hns : normSq a ≠ Field.zero := fun h => ha ((normSq_eq_zero_iff a).mp h)
    apply ext
    · simp only [cmul, cinv, cone, Field.sub]
      rw [← Field.mul_assoc, ← Field.mul_assoc, Field.mul_neg, Field.neg_mul, Field.neg_neg,
          ← Field.right_distrib]
      exact Field.mul_inv (normSq a) hns
    · simp only [cmul, cinv, cone]
      rw [← Field.mul_assoc, Field.mul_neg, Field.neg_mul,
          ← Field.mul_assoc, Field.mul_comm a.re a.im, Field.neg_add]
  zero_ne_one := fun h => Field.zero_ne_one (congrArg Complex.re h)

private theorem sq_add_sub_sq (a b : R) :
    Field.add (Field.mul (Field.add a b) (Field.add a b))
              (Field.mul (Field.add a (Field.neg b)) (Field.add a (Field.neg b))) =
    Field.add (Field.add (Field.mul a a) (Field.mul a a))
              (Field.add (Field.mul b b) (Field.mul b b)) := by
  rw [Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.mul_neg, Field.neg_mul, Field.mul_neg, Field.neg_mul, Field.neg_neg,
      Field.mul_comm b a]
  let a2 := Field.mul a a
  let b2 := Field.mul b b
  let ab := Field.mul a b
  change Field.add (Field.add (Field.add a2 ab) (Field.add ab b2))
                   (Field.add (Field.add a2 (Field.neg ab)) (Field.add (Field.neg ab) b2)) =
         Field.add (Field.add a2 a2) (Field.add b2 b2)
  have hswap : ∀ p q r s : R, Field.add (Field.add p q) (Field.add r s) =
                              Field.add (Field.add p r) (Field.add q s) := fun p q r s => by
    rw [Field.add_assoc, ← Field.add_assoc q r s, Field.add_comm q r,
        Field.add_assoc r q s, ← Field.add_assoc]
  have hcancel : ∀ x y c : R, Field.add (Field.add x c) (Field.add y (Field.neg c)) = Field.add x y := fun x y c => by
    rw [hswap, Field.add_neg, Field.add_zero]
  have hcancel2 : ∀ x y c : R, Field.add (Field.add c x) (Field.add (Field.neg c) y) = Field.add x y := fun x y c => by
    rw [hswap, Field.add_neg, Field.zero_add]
  rw [hswap, hcancel a2 a2 ab, hcancel2 b2 b2 ab]

theorem normSq_add_le (z w : Complex R) :
    CompleteOrderedField.le (normSq (Field.add z w))
      (Field.add (Field.add (normSq z) (normSq z)) (Field.add (normSq w) (normSq w))) := by
  have hpar : Field.add (normSq (cadd z w)) (normSq (cadd z (cneg w))) =
      Field.add (Field.add (normSq z) (normSq z)) (Field.add (normSq w) (normSq w)) := by
    have hre := sq_add_sub_sq z.re w.re
    have him := sq_add_sub_sq z.im w.im
    simp only [normSq, cadd, cneg]
    have hcomb : Field.add (Field.add (Field.mul (Field.add z.re w.re) (Field.add z.re w.re))
                                      (Field.mul (Field.add z.re (Field.neg w.re)) (Field.add z.re (Field.neg w.re))))
                           (Field.add (Field.mul (Field.add z.im w.im) (Field.add z.im w.im))
                                      (Field.mul (Field.add z.im (Field.neg w.im)) (Field.add z.im (Field.neg w.im)))) =
                 Field.add (Field.add (Field.add (Field.mul z.re z.re) (Field.mul z.re z.re))
                                      (Field.add (Field.mul w.re w.re) (Field.mul w.re w.re)))
                           (Field.add (Field.add (Field.mul z.im z.im) (Field.mul z.im z.im))
                                      (Field.add (Field.mul w.im w.im) (Field.mul w.im w.im))) := by
      rw [hre, him]
    have hswap : ∀ p q r s : R, Field.add (Field.add p q) (Field.add r s) =
                                Field.add (Field.add p r) (Field.add q s) := fun p q r s => by
      rw [Field.add_assoc, ← Field.add_assoc q r s, Field.add_comm q r,
          Field.add_assoc r q s, ← Field.add_assoc]
    rw [hswap] at hcomb
    rw [hswap (Field.add (Field.mul z.re z.re) (Field.mul z.re z.re)),
        hswap (Field.mul z.re z.re), hswap (Field.mul w.re w.re)] at hcomb
    exact hcomb
  have hnn := normSq_nonneg (cadd z (cneg w))
  have hle := CompleteOrderedField.add_le_add_left Field.zero (normSq (cadd z (cneg w))) (normSq (cadd z w)) hnn
  rw [Field.add_zero, hpar] at hle
  exact hle

theorem normSq_mul (z w : Complex R) :
    normSq (Field.mul z w) = Field.mul (normSq z) (normSq w) := by
  show normSq (cmul z w) = Field.mul (normSq z) (normSq w)
  simp only [normSq, cmul, Field.sub]
  rw [Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.mul_neg, Field.neg_mul, Field.mul_neg, Field.neg_mul, Field.neg_neg]
  have hcross : Field.mul (Field.mul z.re w.re) (Field.mul z.im w.im) =
                Field.mul (Field.mul z.re w.im) (Field.mul z.im w.re) := by
    rw [Field.mul_assoc, Field.mul_assoc, ← Field.mul_assoc w.re z.im w.im,
        Field.mul_comm w.re z.im, Field.mul_assoc z.im w.re w.im,
        Field.mul_comm w.re w.im, ← Field.mul_assoc z.im w.im w.re,
        Field.mul_comm z.im w.im, Field.mul_assoc w.im z.im w.re]
  have hcross2 : Field.mul (Field.mul z.im w.im) (Field.mul z.re w.re) =
                 Field.mul (Field.mul z.re w.im) (Field.mul z.im w.re) := by
    rw [Field.mul_comm, hcross]
  have hcross3 : Field.mul (Field.mul z.im w.re) (Field.mul z.re w.im) =
                 Field.mul (Field.mul z.re w.im) (Field.mul z.im w.re) := Field.mul_comm _ _
  have h1 : Field.mul (Field.mul z.re w.re) (Field.mul z.re w.re) =
            Field.mul (Field.mul z.re z.re) (Field.mul w.re w.re) := by
    rw [Field.mul_assoc, Field.mul_assoc, ← Field.mul_assoc w.re z.re w.re,
        Field.mul_comm w.re z.re, Field.mul_assoc]
  have h2 : Field.mul (Field.mul z.im w.im) (Field.mul z.im w.im) =
            Field.mul (Field.mul z.im z.im) (Field.mul w.im w.im) := by
    rw [Field.mul_assoc, Field.mul_assoc, ← Field.mul_assoc w.im z.im w.im,
        Field.mul_comm w.im z.im, Field.mul_assoc]
  have h3 : Field.mul (Field.mul z.re w.im) (Field.mul z.re w.im) =
            Field.mul (Field.mul z.re z.re) (Field.mul w.im w.im) := by
    rw [Field.mul_assoc, Field.mul_assoc, ← Field.mul_assoc w.im z.re w.im,
        Field.mul_comm w.im z.re, Field.mul_assoc]
  have h4 : Field.mul (Field.mul z.im w.re) (Field.mul z.im w.re) =
            Field.mul (Field.mul z.im z.im) (Field.mul w.re w.re) := by
    rw [Field.mul_assoc, Field.mul_assoc, ← Field.mul_assoc w.re z.im w.re,
        Field.mul_comm w.re z.im, Field.mul_assoc]
  rw [h1, h2, h3, h4, hcross, hcross2, hcross3]
  let p1 := Field.mul (Field.mul z.re z.re) (Field.mul w.re w.re)
  let p2 := Field.mul (Field.mul z.im z.im) (Field.mul w.im w.im)
  let p3 := Field.mul (Field.mul z.re z.re) (Field.mul w.im w.im)
  let p4 := Field.mul (Field.mul z.im z.im) (Field.mul w.re w.re)
  let c1 := Field.mul (Field.mul z.re w.im) (Field.mul z.im w.re)
  change Field.add (Field.add (Field.add p1 (Field.neg c1)) (Field.add (Field.neg c1) p2))
                   (Field.add (Field.add p3 c1) (Field.add c1 p4)) =
         Field.add (Field.add p1 p4) (Field.add p3 p2)
  have hcancel : ∀ a b c : R, Field.add (Field.add a (Field.neg c)) (Field.add b c) = Field.add a b := fun a b c => by
    rw [Field.add_assoc a (Field.neg c), Field.add_comm b c, ← Field.add_assoc (Field.neg c) c b,
        Field.neg_add, Field.zero_add]
  have hcancel2 : ∀ a b c : R, Field.add (Field.add (Field.neg c) a) (Field.add c b) = Field.add a b := fun a b c => by
    rw [Field.add_comm (Field.neg c) a, Field.add_comm c b]; exact hcancel a b c
  have hswap : ∀ p q r s : R, Field.add (Field.add p q) (Field.add r s) =
                              Field.add (Field.add p r) (Field.add q s) := fun p q r s => by
    rw [Field.add_assoc, ← Field.add_assoc q r s, Field.add_comm q r,
        Field.add_assoc r q s, ← Field.add_assoc]
  rw [hswap (Field.add p1 (Field.neg c1)), hcancel p1 p3 c1, hcancel2 p2 p4 c1,
      Field.add_comm p2 p4, hswap p1 p3 p4 p2]

theorem normSq_neg (z : Complex R) : normSq (Field.neg z) = normSq z := by
  show normSq (cneg z) = normSq z
  simp only [normSq, cneg, Field.neg_mul, Field.mul_neg, Field.neg_neg]

end Complex

/-- The complex Banach space ℓ^∞(ℕ, ℂ) of bounded complex sequences. -/
def LInf (R : Type u) [CompleteOrderedField R] :=
  { x : Nat → Complex R // ∃ M : R, ∀ n, CompleteOrderedField.le (Complex.normSq (x n)) M }

namespace LInf

variable {R : Type u} [CompleteOrderedField R]

/-- The squared supremum norm ‖x‖_∞² = sup_n |x_n|² on ℓ^∞(ℕ, ℂ). -/
noncomputable def normSqInf (x : LInf R) : R :=
  CompleteOrderedField.sSup (fun r => ∃ n : Nat, Complex.normSq (x.1 n) = r)

theorem coord_normSq_le_normSqInf (x : LInf R) (n : Nat) :
    CompleteOrderedField.le (Complex.normSq (x.1 n)) (normSqInf x) := by
  obtain ⟨M, hM⟩ := x.2
  exact CompleteOrderedField.le_sSup _ M (Complex.normSq (x.1 n))
    (fun y ⟨k, hk⟩ => hk ▸ hM k) ⟨n, rfl⟩

theorem normSqInf_le (x : LInf R) (M : R)
    (hM : ∀ n, CompleteOrderedField.le (Complex.normSq (x.1 n)) M) :
    CompleteOrderedField.le (normSqInf x) M :=
  CompleteOrderedField.sSup_le _ (Complex.normSq (x.1 0)) M ⟨0, rfl⟩
    (fun _ ⟨k, hk⟩ => hk ▸ hM k)

instance : VecSpace (Complex R) (LInf R) where
  vzero := ⟨fun _ => Field.zero, ⟨Field.zero, fun _ => by
    have : Complex.normSq (Field.zero : Complex R) = Field.zero := by
      exact (Complex.normSq_eq_zero_iff _).mpr rfl
    rw [this]; exact CompleteOrderedField.le_refl _⟩⟩
  vadd x y := ⟨fun n => Field.add (x.1 n) (y.1 n), by
    obtain ⟨Mx, hMx⟩ := x.2
    obtain ⟨My, hMy⟩ := y.2
    refine ⟨Field.add (Field.add Mx Mx) (Field.add My My), fun n => ?_⟩
    exact CompleteOrderedField.le_trans _ _ _ (Complex.normSq_add_le (x.1 n) (y.1 n))
      (CompleteOrderedField.add_le_add (CompleteOrderedField.add_le_add (hMx n) (hMx n))
                                       (CompleteOrderedField.add_le_add (hMy n) (hMy n)))⟩
  vneg x := ⟨fun n => Field.neg (x.1 n), by
    obtain ⟨Mx, hMx⟩ := x.2
    exact ⟨Mx, fun n => by rw [Complex.normSq_neg]; exact hMx n⟩⟩
  smul a x := ⟨fun n => Field.mul a (x.1 n), by
    obtain ⟨Mx, hMx⟩ := x.2
    refine ⟨Field.mul (Complex.normSq a) Mx, fun n => ?_⟩
    rw [Complex.normSq_mul]
    have hnn := Complex.normSq_nonneg a
    have hdiff : CompleteOrderedField.le Field.zero (Field.add Mx (Field.neg (Complex.normSq (x.1 n)))) := by
      have := CompleteOrderedField.add_le_add_left (Complex.normSq (x.1 n)) Mx
                (Field.neg (Complex.normSq (x.1 n))) (hMx n)
      rw [Field.neg_add, Field.add_comm] at this; exact this
    have hprod := CompleteOrderedField.mul_nonneg _ _ hnn hdiff
    rw [Field.left_distrib, Field.mul_neg] at hprod
    have hle := CompleteOrderedField.add_le_add_left _ _ (Field.mul (Complex.normSq a) (Complex.normSq (x.1 n))) hprod
    rw [Field.add_zero, Field.add_comm (Field.mul (Complex.normSq a) Mx),
        ← Field.add_assoc, Field.add_neg, Field.zero_add] at hle
    exact hle⟩
  vadd_assoc x y z := Subtype.ext (funext fun n => Field.add_assoc _ _ _)
  vzero_add x := Subtype.ext (funext fun n => Field.zero_add _)
  vadd_neg x := Subtype.ext (funext fun n => Field.add_neg _)
  vadd_comm x y := Subtype.ext (funext fun n => Field.add_comm _ _)
  smul_add a x y := Subtype.ext (funext fun n => Field.left_distrib _ _ _)
  add_smul a b x := Subtype.ext (funext fun n => Field.right_distrib _ _ _)
  mul_smul a b x := Subtype.ext (funext fun n => Field.mul_assoc _ _ _)
  one_smul x := Subtype.ext (funext fun n => Field.one_mul _)

/-- The unilateral backward shift B : ℓ^∞(ℕ, ℂ) → ℓ^∞(ℕ, ℂ), (B x)_n = x_{n+1}. -/
def backwardShift : Endo (Complex R) (LInf R) where
  toFun x := ⟨fun n => x.1 (n + 1), by
    obtain ⟨M, hM⟩ := x.2
    exact ⟨M, fun n => hM (n + 1)⟩⟩
  map_add _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul _ _ := Subtype.ext (funext fun _ => rfl)

/-- B is bounded with ‖B x‖_∞² ≤ ‖x‖_∞² (operator norm ≤ 1). -/
theorem backwardShift_bounded (x : LInf R) :
    CompleteOrderedField.le (normSqInf (backwardShift.toFun x)) (normSqInf x) :=
  normSqInf_le _ (normSqInf x) (fun n => coord_normSq_le_normSqInf x (n + 1))

/-- The unilateral forward shift S : ℓ^∞(ℕ, ℂ) → ℓ^∞(ℕ, ℂ), (S x)_0 = 0, (S x)_{n+1} = x_n. -/
def forwardShift (x : LInf R) : LInf R :=
  ⟨fun n => match n with | 0 => Field.zero | k + 1 => x.1 k, by
    obtain ⟨M, hM⟩ := x.2
    have hM0 : CompleteOrderedField.le Field.zero M :=
      CompleteOrderedField.le_trans _ _ _ (Complex.normSq_nonneg (x.1 0)) (hM 0)
    refine ⟨M, fun n => ?_⟩
    cases n with
    | zero =>
      have : Complex.normSq (Field.zero : Complex R) = Field.zero :=
        (Complex.normSq_eq_zero_iff _).mpr rfl
      rw [this]; exact hM0
    | succ k => exact hM k⟩

theorem backwardShift_forwardShift (x : LInf R) :
    backwardShift.toFun (forwardShift x) = x :=
  Subtype.ext (funext fun _ => rfl)

/-- The unit basis vector e₀ = (1, 0, 0, ...) ∈ ℓ^∞(ℕ, ℂ). -/
def e0 : LInf R :=
  ⟨fun n => match n with | 0 => Field.one | _ + 1 => Field.zero,
   ⟨Field.one, fun n => by
     cases n with
     | zero =>
       have : Complex.normSq (Field.one : Complex R) = Field.one := by
         show Field.add (Field.mul Field.one Field.one) (Field.mul Field.zero Field.zero) = Field.one
         rw [Field.one_mul, Field.mul_zero, Field.add_zero]
       rw [this]; exact CompleteOrderedField.le_refl _
     | succ _ =>
       have : Complex.normSq (Field.zero : Complex R) = Field.zero :=
         (Complex.normSq_eq_zero_iff _).mpr rfl
       rw [this]
       have h1 := CompleteOrderedField.sq_nonneg (Field.one : R)
       rw [Field.one_mul] at h1; exact h1⟩⟩

/-- 0 ∈ π(B) because B e₀ = 0 and e₀ ≠ 0. -/
theorem zero_mem_pi_backwardShift :
    pointSpectrum (backwardShift (R := R)) Field.zero := by
  rw [pointSpectrum_iff_exists_nonzero]
  refine ⟨e0, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun (v : LInf R) => v.1 0) h
    exact Field.one_ne_zero h0
  · apply Subtype.ext; funext n
    show Field.add (Field.mul Field.zero (e0.1 n)) (Field.neg (e0.1 (n + 1))) = Field.zero
    rw [Field.zero_mul, Field.zero_add]
    show Field.neg (Field.zero : Complex R) = Field.zero
    exact Field.neg_zero

/-- 0 ∉ π'(B_Y) because (0 - B_Y) is surjective on Y = E_{ℓ^∞}(B):
    for any y ∈ Y with p(B) y = 0, z = -S y ∈ Y satisfies (0 - B) z = y. -/
theorem zero_not_mem_pi'_restriction_backwardShift :
    ¬ surjSpectrum (restrictEY (backwardShift (R := R))) Field.zero := by
  unfold surjSpectrum
  intro hnotSurj
  apply hnotSurj
  intro ⟨y, p, hp, hpy⟩
  let z : LInf R := AddCommGroup.vneg (forwardShift y)
  have hBz : backwardShift.toFun z = AddCommGroup.vneg y := by
    rw [backwardShift.map_neg, backwardShift_forwardShift]
  have hz_in_Y : InEY (backwardShift (R := R)) z := by
    -- Polynomial q(t) = t * p(t) = 0 :: p is nonzero and q(B) z = p(B)(B z) = p(B)(-y) = 0.
    refine ⟨Field.zero :: p, ?_, ?_⟩
    · obtain ⟨c, hc, hne⟩ := hp
      exact ⟨c, List.Mem.tail _ hc, hne⟩
    · rw [Poly.evalOp_cons, VecSpace.zero_smul, AddCommGroup.vzero_add,
          ← Poly.evalOp_comm_T p backwardShift z, hBz, LinearMap.map_neg, hpy, AddCommGroup.vneg_zero]
  refine ⟨⟨z, hz_in_Y⟩, Subtype.ext ?_⟩
  show (LinearMap.scalarSub Field.zero backwardShift).toFun z = y
  simp only [LinearMap.scalarSub, AddCommGroup.vsub]
  rw [VecSpace.zero_smul, AddCommGroup.vzero_add, hBz, AddCommGroup.vneg_vneg]

/-- Question 7 (Complete Resolution — NO):
    For the bounded backward shift B on the complex Banach space ℓ^∞(ℕ, ℂ),
    0 ∈ π(B) = π(B_Y) while 0 ∉ π'(B_Y), so π(B), π(B_Y), and π'(B_Y) are NOT equal. -/
theorem harte_q7_answer_no :
    pointSpectrum (backwardShift (R := R)) Field.zero ∧
    pointSpectrum (restrictEY (backwardShift (R := R))) Field.zero ∧
    ¬ surjSpectrum (restrictEY (backwardShift (R := R))) Field.zero :=
  ⟨zero_mem_pi_backwardShift,
   (harte_q7_pi_eq_pi_restriction backwardShift Field.zero).mp zero_mem_pi_backwardShift,
   zero_not_mem_pi'_restriction_backwardShift⟩

end LInf

end HarteSpectralProblems

#print axioms HarteSpectralProblems.harte_q7_pi_eq_pi_restriction
#print axioms HarteSpectralProblems.harte_q7_pi'_restriction_subset_pi
#print axioms HarteSpectralProblems.LInf.harte_q7_answer_no
#print axioms HarteSpectralProblems.harte_q8_pi_quotient_empty
