/-
  Problem XXXIV from J. Jelisiejew,
  "Open problems in deformations of Artinian algebras, Hilbert schemes and around"
  (arXiv:2307.08777v2):
  "Give a 'small' example of a disconnected multigraded Hilbert scheme,
   preferably with H_r eventually constant."

  We construct an explicit 4-variable N^2-graded polynomial ring
    S = R[x, y, z, w]
  with twisted-cubic multigrading
    deg(x) = (0, 1), deg(y) = (1, 1), deg(z) = (2, 1), deg(w) = (3, 1),
  and an eventually constant Hilbert function h : Nat -> Nat -> Nat
  (satisfying h(a, b) = 0 for all b >= 4, and total length sum h = 12).

  We prove from first principles (Init-only, zero external imports) that
  for EVERY local commutative ring R (including every field k and every
  ring of dual numbers k[eps]/(eps^2)):
    1. Two explicit distinct monomial ideals I1, I2 lie in Hilb_S^h(R).
    2. Every R-point I in Hilb_S^h(R) equals either I1 or I2.
    3. Over any field k, Hilb_S^h(k) = {I1, I2} with I1 != I2, and the
       Zariski tangent spaces at both [I1] and [I2] vanish identically
       (via dual numbers k[eps]/(eps^2)).

  Hence, as a scheme over Z, Hilb_S^h is isomorphic to Spec(Z) |_| Spec(Z),
  the minimal disconnected reduced scheme of two isolated points.
-/

namespace ProblemXXXIV

/-! ## 1. Commutative Rings, Local Rings, Fields, and Dual Numbers -/

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRingBasic
variable {R : Type} [CRing R]

def r0 : R := CRing.zero
def r1 : R := CRing.one
def radd (a b : R) : R := CRing.add a b
def rneg (a : R) : R := CRing.neg a
def rmul (a b : R) : R := CRing.mul a b

theorem radd_assoc (a b c : R) : radd (radd a b) c = radd a (radd b c) := CRing.add_assoc a b c
theorem radd_comm (a b : R) : radd a b = radd b a := CRing.add_comm a b
theorem rzero_add (a : R) : radd r0 a = a := CRing.zero_add a
theorem radd_left_neg (a : R) : radd (rneg a) a = r0 := CRing.add_left_neg a
theorem rmul_assoc (a b c : R) : rmul (rmul a b) c = rmul a (rmul b c) := CRing.mul_assoc a b c
theorem rmul_comm (a b : R) : rmul a b = rmul b a := CRing.mul_comm a b
theorem rone_mul (a : R) : rmul r1 a = a := CRing.one_mul a
theorem rleft_distrib (a b c : R) : rmul a (radd b c) = radd (rmul a b) (rmul a c) :=
  CRing.left_distrib a b c

theorem radd_zero (a : R) : radd a r0 = a := by
  rw [radd_comm, rzero_add]

theorem rmul_one (a : R) : rmul a r1 = a := by
  rw [rmul_comm, rone_mul]

theorem right_distrib (a b c : R) : rmul (radd a b) c = radd (rmul a c) (rmul b c) := by
  rw [rmul_comm, rleft_distrib, rmul_comm c a, rmul_comm c b]

theorem radd_right_neg (a : R) : radd a (rneg a) = r0 := by
  rw [radd_comm, radd_left_neg]

theorem radd_left_cancel {a b c : R} (h : radd a b = radd a c) : b = c := by
  have h1 : radd (rneg a) (radd a b) = radd (rneg a) (radd a c) := congrArg (radd (rneg a)) h
  rw [← radd_assoc, ← radd_assoc, radd_left_neg, rzero_add, rzero_add] at h1
  exact h1

theorem rmul_zero (a : R) : rmul a r0 = r0 := by
  have h : radd (rmul a r0) (rmul a r0) = radd (rmul a r0) r0 := by
    rw [← rleft_distrib, rzero_add, radd_zero]
  exact radd_left_cancel h

theorem rzero_mul (a : R) : rmul r0 a = r0 := by
  rw [rmul_comm, rmul_zero]

theorem rneg_eq_of_add_eq_zero {a b : R} (h : radd a b = r0) : b = rneg a := by
  apply radd_left_cancel (a := a)
  rw [h, radd_right_neg]

theorem rmul_neg (a b : R) : rmul a (rneg b) = rneg (rmul a b) := by
  apply rneg_eq_of_add_eq_zero
  rw [← rleft_distrib, radd_right_neg, rmul_zero]

theorem rneg_mul (a b : R) : rmul (rneg a) b = rneg (rmul a b) := by
  rw [rmul_comm, rmul_neg, rmul_comm]

theorem rneg_zero : rneg (r0 : R) = r0 := by
  symm
  exact rneg_eq_of_add_eq_zero (rzero_add r0)

theorem rneg_neg (a : R) : rneg (rneg a) = a := by
  symm
  exact rneg_eq_of_add_eq_zero (radd_left_neg a)

def IsUnit (a : R) : Prop := ∃ b : R, rmul a b = r1

theorem isUnit_one : IsUnit (r1 : R) := ⟨r1, rone_mul r1⟩

theorem isUnit_of_mul_left {a b : R} (h : IsUnit (rmul a b)) : IsUnit b := by
  rcases h with ⟨c, hc⟩
  refine ⟨rmul a c, ?_⟩
  have h1 : rmul b (rmul a c) = rmul (rmul a b) c := by
    rw [← rmul_assoc, rmul_comm b a]
  exact h1.trans hc

theorem isUnit_of_mul_right {a b : R} (h : IsUnit (rmul a b)) : IsUnit a := by
  rw [rmul_comm] at h
  exact isUnit_of_mul_left h

theorem eq_zero_of_mul_unit {a u : R} (hu : IsUnit u) (h : rmul a u = r0) : a = r0 := by
  rcases hu with ⟨v, hv⟩
  have h1 : rmul (rmul a u) v = rmul r0 v := congrArg (fun t => rmul t v) h
  rw [rmul_assoc, hv, rmul_one, rzero_mul] at h1
  exact h1

end CRingBasic

class IsLocalRing (R : Type) [CRing R] : Prop where
  one_ne_zero : (r1 : R) ≠ r0
  unit_of_add_unit : ∀ a b : R, IsUnit (radd a b) → IsUnit a ∨ IsUnit b

class IsField (k : Type) [CRing k] : Prop where
  one_ne_zero : (r1 : k) ≠ r0
  inv_of_ne_zero : ∀ a : k, a ≠ r0 → IsUnit a

instance instLocalOfField (k : Type) [CRing k] [IsField k] : IsLocalRing k where
  one_ne_zero := IsField.one_ne_zero
  unit_of_add_unit a b h := by
    by_cases ha : a = r0
    · right
      rw [ha, rzero_add] at h
      exact h
    · left
      exact IsField.inv_of_ne_zero a ha

/-- Dual numbers k[eps]/(eps^2) over a commutative ring k. -/
structure DualNum (k : Type) where
  re : k
  im : k

instance instCRingDualNum (k : Type) [CRing k] : CRing (DualNum k) where
  zero := ⟨r0, r0⟩
  one := ⟨r1, r0⟩
  add x y := ⟨radd x.re y.re, radd x.im y.im⟩
  neg x := ⟨rneg x.re, rneg x.im⟩
  mul x y := ⟨rmul x.re y.re, radd (rmul x.re y.im) (rmul x.im y.re)⟩
  add_assoc a b c := by
    cases a; cases b; cases c
    simp only [radd_assoc]
  add_comm a b := by
    cases a; cases b
    simp only [radd_comm]
  zero_add a := by
    cases a
    simp only [rzero_add]
  add_left_neg a := by
    cases a
    simp only [radd_left_neg]
  mul_assoc a b c := by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    cases c with | mk c0 c1 =>
    show DualNum.mk (rmul (rmul a0 b0) c0)
      (radd (rmul (rmul a0 b0) c1) (rmul (radd (rmul a0 b1) (rmul a1 b0)) c0)) =
      DualNum.mk (rmul a0 (rmul b0 c0))
      (radd (rmul a0 (radd (rmul b0 c1) (rmul b1 c0))) (rmul a1 (rmul b0 c0)))
    congr 1
    · exact rmul_assoc a0 b0 c0
    · rw [right_distrib, rleft_distrib, rmul_assoc, rmul_assoc, rmul_assoc, radd_assoc]
  mul_comm a b := by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    show DualNum.mk (rmul a0 b0) (radd (rmul a0 b1) (rmul a1 b0)) =
         DualNum.mk (rmul b0 a0) (radd (rmul b0 a1) (rmul b1 a0))
    congr 1
    · exact rmul_comm a0 b0
    · rw [rmul_comm a0 b1, rmul_comm a1 b0, radd_comm]
  one_mul a := by
    cases a with | mk a0 a1 =>
    show DualNum.mk (rmul r1 a0) (radd (rmul r1 a1) (rmul r0 a0)) = DualNum.mk a0 a1
    rw [rone_mul, rone_mul, rzero_mul, radd_zero]
  left_distrib a b c := by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    cases c with | mk c0 c1 =>
    show DualNum.mk (rmul a0 (radd b0 c0))
      (radd (rmul a0 (radd b1 c1)) (rmul a1 (radd b0 c0))) =
      DualNum.mk (radd (rmul a0 b0) (rmul a0 c0))
      (radd (radd (rmul a0 b1) (rmul a1 b0)) (radd (rmul a0 c1) (rmul a1 c0)))
    congr 1
    · exact rleft_distrib a0 b0 c0
    · rw [rleft_distrib, rleft_distrib,
          radd_assoc, ← radd_assoc (rmul a0 c1), radd_comm (rmul a0 c1) (rmul a1 b0),
          radd_assoc (rmul a1 b0), ← radd_assoc]

theorem dualNum_isUnit_of_re_isUnit {k : Type} [CRing k] {x : DualNum k}
    (hx : IsUnit x.re) : IsUnit x := by
  rcases hx with ⟨v, hv⟩
  refine ⟨⟨v, rneg (rmul (rmul v v) x.im)⟩, ?_⟩
  show DualNum.mk (rmul x.re v)
    (radd (rmul x.re (rneg (rmul (rmul v v) x.im))) (rmul x.im v)) = DualNum.mk r1 r0
  have him : radd (rmul x.re (rneg (rmul (rmul v v) x.im))) (rmul x.im v) = r0 := by
    rw [rmul_neg, ← rmul_assoc, ← rmul_assoc, hv, rone_mul,
        rmul_comm v x.im, radd_left_neg]
  rw [hv, him]

instance instLocalDualNum (k : Type) [CRing k] [IsField k] : IsLocalRing (DualNum k) where
  one_ne_zero := by
    intro h
    have hre : (r1 : k) = r0 := congrArg DualNum.re h
    exact IsField.one_ne_zero hre
  unit_of_add_unit a b h := by
    rcases h with ⟨c, hc⟩
    have hre : rmul (radd a.re b.re) c.re = r1 := congrArg DualNum.re hc
    have hunit : IsUnit (radd a.re b.re) := ⟨c.re, hre⟩
    rcases IsLocalRing.unit_of_add_unit a.re b.re hunit with ha | hb
    · exact Or.inl (dualNum_isUnit_of_re_isUnit ha)
    · exact Or.inr (dualNum_isUnit_of_re_isUnit hb)

/-! ## 2. Monomials, Twisted-Cubic N^2-Grading, and Homogeneous Polynomials -/

/-- A monomial x^ex * y^ey * z^ez * w^ew in S = R[x, y, z, w]. -/
structure Mon4 where
  ex : Nat
  ey : Nat
  ez : Nat
  ew : Nat
  deriving DecidableEq

/-- Twisted-cubic N^2-grading:
    deg(x) = (0, 1), deg(y) = (1, 1), deg(z) = (2, 1), deg(w) = (3, 1). -/
def mdeg (m : Mon4) : Nat × Nat :=
  (m.ey + 2 * m.ez + 3 * m.ew, m.ex + m.ey + m.ez + m.ew)

/-- Homogeneous polynomial of multidegree (a, b): supported on monomials of degree (a, b). -/
def IsHomog {R : Type} [CRing R] (a b : Nat) (f : Mon4 → R) : Prop :=
  ∀ m : Mon4, mdeg m ≠ (a, b) → f m = r0

def pzero (R : Type) [CRing R] : Mon4 → R := fun _ => r0
def padd {R : Type} [CRing R] (f g : Mon4 → R) : Mon4 → R := fun m => radd (f m) (g m)
def psmul {R : Type} [CRing R] (r : R) (f : Mon4 → R) : Mon4 → R := fun m => rmul r (f m)

/-- Single monomial basis polynomial m. -/
def monPoly {R : Type} [CRing R] (m : Mon4) : Mon4 → R :=
  fun m' => if m' = m then r1 else r0

/-- Multiplication by x, y, z, w on polynomials. -/
def mulX {R : Type} [CRing R] (f : Mon4 → R) : Mon4 → R :=
  fun m => match m.ex with
    | 0 => r0
    | n + 1 => f ⟨n, m.ey, m.ez, m.ew⟩

def mulY {R : Type} [CRing R] (f : Mon4 → R) : Mon4 → R :=
  fun m => match m.ey with
    | 0 => r0
    | n + 1 => f ⟨m.ex, n, m.ez, m.ew⟩

def mulZ {R : Type} [CRing R] (f : Mon4 → R) : Mon4 → R :=
  fun m => match m.ez with
    | 0 => r0
    | n + 1 => f ⟨m.ex, m.ey, n, m.ew⟩

def mulW {R : Type} [CRing R] (f : Mon4 → R) : Mon4 → R :=
  fun m => match m.ew with
    | 0 => r0
    | n + 1 => f ⟨m.ex, m.ey, m.ez, n⟩

section PolyHomog
variable {R : Type} [CRing R]

theorem isHomog_zero (a b : Nat) : IsHomog a b (pzero R) := fun _ _ => rfl

theorem isHomog_add {a b : Nat} {f g : Mon4 → R} (hf : IsHomog a b f) (hg : IsHomog a b g) :
    IsHomog a b (padd f g) := by
  intro m hm
  simp only [padd, hf m hm, hg m hm, rzero_add]

theorem isHomog_smul {a b : Nat} {f : Mon4 → R} (r : R) (hf : IsHomog a b f) :
    IsHomog a b (psmul r f) := by
  intro m hm
  simp only [psmul, hf m hm, rmul_zero]

theorem isHomog_monPoly (m : Mon4) : IsHomog (mdeg m).1 (mdeg m).2 (monPoly (R := R) m) := by
  intro m' hm'
  simp only [monPoly]
  split
  · next heq => subst heq; exact absurd rfl hm'
  · rfl

theorem isHomog_monPoly_eq {a b : Nat} {m : Mon4} (hm : mdeg m = (a, b)) :
    IsHomog a b (monPoly (R := R) m) := by
  intro m' hm'
  simp only [monPoly]
  split
  · next heq => subst heq; exact absurd hm hm'
  · rfl

theorem isHomog_mulX {a b : Nat} {f : Mon4 → R} (hf : IsHomog a b f) :
    IsHomog a (b + 1) (mulX f) := by
  intro m hm
  cases m with | mk ex ey ez ew =>
  cases ex with
  | zero => rfl
  | succ n =>
    apply hf
    intro hdeg
    apply hm
    simp only [mdeg, Prod.mk.injEq] at hdeg ⊢
    omega

theorem isHomog_mulY {a b : Nat} {f : Mon4 → R} (hf : IsHomog a b f) :
    IsHomog (a + 1) (b + 1) (mulY f) := by
  intro m hm
  cases m with | mk ex ey ez ew =>
  cases ey with
  | zero => rfl
  | succ n =>
    apply hf
    intro hdeg
    apply hm
    simp only [mdeg, Prod.mk.injEq] at hdeg ⊢
    omega

theorem isHomog_mulZ {a b : Nat} {f : Mon4 → R} (hf : IsHomog a b f) :
    IsHomog (a + 2) (b + 1) (mulZ f) := by
  intro m hm
  cases m with | mk ex ey ez ew =>
  cases ez with
  | zero => rfl
  | succ n =>
    apply hf
    intro hdeg
    apply hm
    simp only [mdeg, Prod.mk.injEq] at hdeg ⊢
    omega

theorem isHomog_mulW {a b : Nat} {f : Mon4 → R} (hf : IsHomog a b f) :
    IsHomog (a + 3) (b + 1) (mulW f) := by
  intro m hm
  cases m with | mk ex ey ez ew =>
  cases ew with
  | zero => rfl
  | succ n =>
    apply hf
    intro hdeg
    apply hm
    simp only [mdeg, Prod.mk.injEq] at hdeg ⊢
    omega

theorem mulX_monPoly (ex ey ez ew : Nat) :
    mulX (monPoly (R := R) ⟨ex, ey, ez, ew⟩) = monPoly ⟨ex + 1, ey, ez, ew⟩ := by
  funext m
  cases m with | mk a b c d =>
  cases a with
  | zero => simp [mulX, monPoly]
  | succ n => simp [mulX, monPoly]

theorem mulY_monPoly (ex ey ez ew : Nat) :
    mulY (monPoly (R := R) ⟨ex, ey, ez, ew⟩) = monPoly ⟨ex, ey + 1, ez, ew⟩ := by
  funext m
  cases m with | mk a b c d =>
  cases b with
  | zero => simp [mulY, monPoly]
  | succ n => simp [mulY, monPoly]

theorem mulZ_monPoly (ex ey ez ew : Nat) :
    mulZ (monPoly (R := R) ⟨ex, ey, ez, ew⟩) = monPoly ⟨ex, ey, ez + 1, ew⟩ := by
  funext m
  cases m with | mk a b c d =>
  cases c with
  | zero => simp [mulZ, monPoly]
  | succ n => simp [mulZ, monPoly]

theorem mulW_monPoly (ex ey ez ew : Nat) :
    mulW (monPoly (R := R) ⟨ex, ey, ez, ew⟩) = monPoly ⟨ex, ey, ez, ew + 1⟩ := by
  funext m
  cases m with | mk a b c d =>
  cases d with
  | zero => simp [mulW, monPoly]
  | succ n => simp [mulW, monPoly]

theorem mulX_add (f g : Mon4 → R) : mulX (padd f g) = padd (mulX f) (mulX g) := by
  funext m; cases m with | mk a b c d => cases a <;> simp [mulX, padd, rzero_add]

theorem mulY_add (f g : Mon4 → R) : mulY (padd f g) = padd (mulY f) (mulY g) := by
  funext m; cases m with | mk a b c d => cases b <;> simp [mulY, padd, rzero_add]

theorem mulZ_add (f g : Mon4 → R) : mulZ (padd f g) = padd (mulZ f) (mulZ g) := by
  funext m; cases m with | mk a b c d => cases c <;> simp [mulZ, padd, rzero_add]

theorem mulX_smul (r : R) (f : Mon4 → R) : mulX (psmul r f) = psmul r (mulX f) := by
  funext m; cases m with | mk a b c d => cases a <;> simp [mulX, psmul, rmul_zero]

theorem mulY_smul (r : R) (f : Mon4 → R) : mulY (psmul r f) = psmul r (mulY f) := by
  funext m; cases m with | mk a b c d => cases b <;> simp [mulY, psmul, rmul_zero]

theorem mulZ_smul (r : R) (f : Mon4 → R) : mulZ (psmul r f) = psmul r (mulZ f) := by
  funext m; cases m with | mk a b c d => cases c <;> simp [mulZ, psmul, rmul_zero]

end PolyHomog

/-! ## 3. N^2-Homogeneous Ideals and the Multigraded Hilbert Functor -/

/-- An N^2-homogeneous ideal of S = R[x, y, z, w]. -/
structure HomogIdeal (R : Type) [CRing R] where
  mem : Nat → Nat → (Mon4 → R) → Prop
  homog : ∀ a b f, mem a b f → IsHomog a b f
  zero_mem : ∀ a b, mem a b (pzero R)
  add_mem : ∀ a b f g, mem a b f → mem a b g → mem a b (padd f g)
  smul_mem : ∀ a b r f, mem a b f → mem a b (psmul r f)
  mulX_mem : ∀ a b f, mem a b f → mem a (b + 1) (mulX f)
  mulY_mem : ∀ a b f, mem a b f → mem (a + 1) (b + 1) (mulY f)
  mulZ_mem : ∀ a b f, mem a b f → mem (a + 2) (b + 1) (mulZ f)
  mulW_mem : ∀ a b f, mem a b f → mem (a + 3) (b + 1) (mulW f)

def HomogIdeal.Eq {R : Type} [CRing R] (I J : HomogIdeal R) : Prop :=
  ∀ a b f, I.mem a b f ↔ J.mem a b f

/-- The Hilbert function h : Nat -> Nat -> Nat with 12 nonzero entries (all equal to 1)
    and h(a, b) = 0 for all b >= 4 (eventually constant = 0). -/
def h (a b : Nat) : Nat :=
  match b with
  | 0 => if a = 0 then 1 else 0
  | 1 => if a ≤ 3 then 1 else 0
  | 2 => if a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 then 1 else 0
  | 3 => if a = 3 ∨ a = 4 ∨ a = 6 then 1 else 0
  | _ + 4 => 0

theorem h_eventually_constant : ∀ a b : Nat, b ≥ 4 → h a b = 0 := by
  intro a b hb
  match b with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | _ + 4 => rfl

/-- An R-linear functional on S_{a,b} witnessing that (S/I)_{a,b} is free of rank 1 over R. -/
structure RankOneQuot (R : Type) [CRing R] (I : HomogIdeal R) (a b : Nat) where
  eval : (Mon4 → R) → R
  map_zero : eval (pzero R) = r0
  map_add : ∀ f g, IsHomog a b f → IsHomog a b g → eval (padd f g) = radd (eval f) (eval g)
  map_smul : ∀ r f, IsHomog a b f → eval (psmul r f) = rmul r (eval f)
  surj : ∃ f, IsHomog a b f ∧ eval f = r1
  ker_eq : ∀ f, IsHomog a b f → (I.mem a b f ↔ eval f = r0)

/-- The Haiman-Sturmfels multigraded Hilbert functor Hilb_S^h(R) for local rings R:
    for every (a, b), (S/I)_{a,b} is free of rank h(a, b) over R. -/
def IsHilbPoint (R : Type) [CRing R] (I : HomogIdeal R) : Prop :=
  ∀ a b : Nat,
    (h a b = 0 → ∀ f, IsHomog a b f → I.mem a b f) ∧
    (h a b = 1 → Nonempty (RankOneQuot R I a b))

/-! ## 4. The Two Explicit Monomial Ideals I1 and I2 -/

/-- The 12 basis monomials outside I1:
    1, x, y, z, w, x^2, y^2, yz, z^2, y^3, y^2 z, z^3. -/
def inO1 (m : Mon4) : Bool :=
  (m = ⟨0,0,0,0⟩) || (m = ⟨1,0,0,0⟩) || (m = ⟨0,1,0,0⟩) || (m = ⟨0,0,1,0⟩) ||
  (m = ⟨0,0,0,1⟩) || (m = ⟨2,0,0,0⟩) || (m = ⟨0,2,0,0⟩) || (m = ⟨0,1,1,0⟩) ||
  (m = ⟨0,0,2,0⟩) || (m = ⟨0,3,0,0⟩) || (m = ⟨0,2,1,0⟩) || (m = ⟨0,0,3,0⟩)

/-- The 12 basis monomials outside I2:
    1, x, y, z, w, x^2, xz, xw, z^2, x^2 w, x z^2, z^3. -/
def inO2 (m : Mon4) : Bool :=
  (m = ⟨0,0,0,0⟩) || (m = ⟨1,0,0,0⟩) || (m = ⟨0,1,0,0⟩) || (m = ⟨0,0,1,0⟩) ||
  (m = ⟨0,0,0,1⟩) || (m = ⟨2,0,0,0⟩) || (m = ⟨1,0,1,0⟩) || (m = ⟨1,0,0,1⟩) ||
  (m = ⟨0,0,2,0⟩) || (m = ⟨2,0,0,1⟩) || (m = ⟨1,0,2,0⟩) || (m = ⟨0,0,3,0⟩)

theorem inO1_down_x {ex ey ez ew : Nat} (h1 : inO1 ⟨ex + 1, ey, ez, ew⟩ = true) :
    inO1 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO1, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

theorem inO1_down_y {ex ey ez ew : Nat} (h1 : inO1 ⟨ex, ey + 1, ez, ew⟩ = true) :
    inO1 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO1, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

theorem inO1_down_z {ex ey ez ew : Nat} (h1 : inO1 ⟨ex, ey, ez + 1, ew⟩ = true) :
    inO1 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO1, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

theorem inO1_down_w {ex ey ez ew : Nat} (h1 : inO1 ⟨ex, ey, ez, ew + 1⟩ = true) :
    inO1 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO1, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

theorem inO2_down_x {ex ey ez ew : Nat} (h2 : inO2 ⟨ex + 1, ey, ez, ew⟩ = true) :
    inO2 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO2, Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

theorem inO2_down_y {ex ey ez ew : Nat} (h2 : inO2 ⟨ex, ey + 1, ez, ew⟩ = true) :
    inO2 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO2, Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

theorem inO2_down_z {ex ey ez ew : Nat} (h2 : inO2 ⟨ex, ey, ez + 1, ew⟩ = true) :
    inO2 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO2, Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

theorem inO2_down_w {ex ey ez ew : Nat} (h2 : inO2 ⟨ex, ey, ez, ew + 1⟩ = true) :
    inO2 ⟨ex, ey, ez, ew⟩ = true := by
  simp only [inO2, Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    cases h <;> decide

def I1 (R : Type) [CRing R] : HomogIdeal R where
  mem a b f := IsHomog a b f ∧ ∀ m, inO1 m = true → f m = r0
  homog _ _ _ hf := hf.1
  zero_mem a b := ⟨isHomog_zero a b, fun _ _ => rfl⟩
  add_mem _ _ _ _ hf hg := ⟨isHomog_add hf.1 hg.1, fun m hm => by
    simp only [padd, hf.2 m hm, hg.2 m hm, rzero_add]⟩
  smul_mem _ _ r _ hf := ⟨isHomog_smul r hf.1, fun m hm => by
    simp only [psmul, hf.2 m hm, rmul_zero]⟩
  mulX_mem _ _ _ hf := ⟨isHomog_mulX hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ex with
    | zero => rfl
    | succ n => exact hf.2 ⟨n, ey, ez, ew⟩ (inO1_down_x hm)⟩
  mulY_mem _ _ _ hf := ⟨isHomog_mulY hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ey with
    | zero => rfl
    | succ n => exact hf.2 ⟨ex, n, ez, ew⟩ (inO1_down_y hm)⟩
  mulZ_mem _ _ _ hf := ⟨isHomog_mulZ hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ez with
    | zero => rfl
    | succ n => exact hf.2 ⟨ex, ey, n, ew⟩ (inO1_down_z hm)⟩
  mulW_mem _ _ _ hf := ⟨isHomog_mulW hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ew with
    | zero => rfl
    | succ n => exact hf.2 ⟨ex, ey, ez, n⟩ (inO1_down_w hm)⟩

def I2 (R : Type) [CRing R] : HomogIdeal R where
  mem a b f := IsHomog a b f ∧ ∀ m, inO2 m = true → f m = r0
  homog _ _ _ hf := hf.1
  zero_mem a b := ⟨isHomog_zero a b, fun _ _ => rfl⟩
  add_mem _ _ _ _ hf hg := ⟨isHomog_add hf.1 hg.1, fun m hm => by
    simp only [padd, hf.2 m hm, hg.2 m hm, rzero_add]⟩
  smul_mem _ _ r _ hf := ⟨isHomog_smul r hf.1, fun m hm => by
    simp only [psmul, hf.2 m hm, rmul_zero]⟩
  mulX_mem _ _ _ hf := ⟨isHomog_mulX hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ex with
    | zero => rfl
    | succ n => exact hf.2 ⟨n, ey, ez, ew⟩ (inO2_down_x hm)⟩
  mulY_mem _ _ _ hf := ⟨isHomog_mulY hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ey with
    | zero => rfl
    | succ n => exact hf.2 ⟨ex, n, ez, ew⟩ (inO2_down_y hm)⟩
  mulZ_mem _ _ _ hf := ⟨isHomog_mulZ hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ez with
    | zero => rfl
    | succ n => exact hf.2 ⟨ex, ey, n, ew⟩ (inO2_down_z hm)⟩
  mulW_mem _ _ _ hf := ⟨isHomog_mulW hf.1, fun m hm => by
    cases m with | mk ex ey ez ew =>
    cases ew with
    | zero => rfl
    | succ n => exact hf.2 ⟨ex, ey, ez, n⟩ (inO2_down_w hm)⟩

/-- Helper: unique monomial of multidegree (a, b) in O1 (when h a b = 1). -/
def basisO1 (a b : Nat) : Option Mon4 :=
  match b with
  | 0 => if a = 0 then some ⟨0, 0, 0, 0⟩ else none
  | 1 => match a with
         | 0 => some ⟨1, 0, 0, 0⟩ | 1 => some ⟨0, 1, 0, 0⟩
         | 2 => some ⟨0, 0, 1, 0⟩ | 3 => some ⟨0, 0, 0, 1⟩ | _ => none
  | 2 => match a with
         | 0 => some ⟨2, 0, 0, 0⟩ | 2 => some ⟨0, 2, 0, 0⟩
         | 3 => some ⟨0, 1, 1, 0⟩ | 4 => some ⟨0, 0, 2, 0⟩ | _ => none
  | 3 => match a with
         | 3 => some ⟨0, 3, 0, 0⟩ | 4 => some ⟨0, 2, 1, 0⟩
         | 6 => some ⟨0, 0, 3, 0⟩ | _ => none
  | _ + 4 => none

/-- Helper: unique monomial of multidegree (a, b) in O2 (when h a b = 1). -/
def basisO2 (a b : Nat) : Option Mon4 :=
  match b with
  | 0 => if a = 0 then some ⟨0, 0, 0, 0⟩ else none
  | 1 => match a with
         | 0 => some ⟨1, 0, 0, 0⟩ | 1 => some ⟨0, 1, 0, 0⟩
         | 2 => some ⟨0, 0, 1, 0⟩ | 3 => some ⟨0, 0, 0, 1⟩ | _ => none
  | 2 => match a with
         | 0 => some ⟨2, 0, 0, 0⟩ | 2 => some ⟨1, 0, 1, 0⟩
         | 3 => some ⟨1, 0, 0, 1⟩ | 4 => some ⟨0, 0, 2, 0⟩ | _ => none
  | 3 => match a with
         | 3 => some ⟨2, 0, 0, 1⟩ | 4 => some ⟨1, 0, 2, 0⟩
         | 6 => some ⟨0, 0, 3, 0⟩ | _ => none
  | _ + 4 => none

theorem basisO1_of_inO1 {m : Mon4} (hm : inO1 m = true) :
    basisO1 (mdeg m).1 (mdeg m).2 = some m := by
  simp only [inO1, Bool.or_eq_true, decide_eq_true_eq] at hm
  rcases hm with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    rfl

theorem basisO2_of_inO2 {m : Mon4} (hm : inO2 m = true) :
    basisO2 (mdeg m).1 (mdeg m).2 = some m := by
  simp only [inO2, Bool.or_eq_true, decide_eq_true_eq] at hm
  rcases hm with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    rfl

theorem basisO1_of_h_eq_one {a b : Nat} (hh : h a b = 1) :
    ∃ m : Mon4, basisO1 a b = some m ∧ mdeg m = (a, b) ∧ inO1 m = true := by
  match b with
  | 0 =>
    simp only [h] at hh
    split at hh
    · next ha => subst ha; exact ⟨⟨0,0,0,0⟩, rfl, rfl, rfl⟩
    · contradiction
  | 1 =>
    simp only [h] at hh
    split at hh
    · next ha =>
      match a with
      | 0 => exact ⟨⟨1,0,0,0⟩, rfl, rfl, rfl⟩
      | 1 => exact ⟨⟨0,1,0,0⟩, rfl, rfl, rfl⟩
      | 2 => exact ⟨⟨0,0,1,0⟩, rfl, rfl, rfl⟩
      | 3 => exact ⟨⟨0,0,0,1⟩, rfl, rfl, rfl⟩
      | _ + 4 => omega
    · contradiction
  | 2 =>
    simp only [h] at hh
    split at hh
    · next ha =>
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨⟨2,0,0,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨0,2,0,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨0,1,1,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨0,0,2,0⟩, rfl, rfl, rfl⟩
    · contradiction
  | 3 =>
    simp only [h] at hh
    split at hh
    · next ha =>
      rcases ha with rfl | rfl | rfl
      · exact ⟨⟨0,3,0,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨0,2,1,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨0,0,3,0⟩, rfl, rfl, rfl⟩
    · contradiction
  | _ + 4 => simp [h] at hh

theorem basisO2_of_h_eq_one {a b : Nat} (hh : h a b = 1) :
    ∃ m : Mon4, basisO2 a b = some m ∧ mdeg m = (a, b) ∧ inO2 m = true := by
  match b with
  | 0 =>
    simp only [h] at hh
    split at hh
    · next ha => subst ha; exact ⟨⟨0,0,0,0⟩, rfl, rfl, rfl⟩
    · contradiction
  | 1 =>
    simp only [h] at hh
    split at hh
    · next ha =>
      match a with
      | 0 => exact ⟨⟨1,0,0,0⟩, rfl, rfl, rfl⟩
      | 1 => exact ⟨⟨0,1,0,0⟩, rfl, rfl, rfl⟩
      | 2 => exact ⟨⟨0,0,1,0⟩, rfl, rfl, rfl⟩
      | 3 => exact ⟨⟨0,0,0,1⟩, rfl, rfl, rfl⟩
      | _ + 4 => omega
    · contradiction
  | 2 =>
    simp only [h] at hh
    split at hh
    · next ha =>
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨⟨2,0,0,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨1,0,1,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨1,0,0,1⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨0,0,2,0⟩, rfl, rfl, rfl⟩
    · contradiction
  | 3 =>
    simp only [h] at hh
    split at hh
    · next ha =>
      rcases ha with rfl | rfl | rfl
      · exact ⟨⟨2,0,0,1⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨1,0,2,0⟩, rfl, rfl, rfl⟩
      · exact ⟨⟨0,0,3,0⟩, rfl, rfl, rfl⟩
    · contradiction
  | _ + 4 => simp [h] at hh

theorem basisO1_none_of_h_eq_zero {a b : Nat} (hh : h a b = 0) : basisO1 a b = none := by
  match b with
  | 0 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha => simp [basisO1, ha]
  | 1 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha =>
      match a with
      | 0 | 1 | 2 | 3 => omega
      | _ + 4 => rfl
  | 2 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha =>
      match a with
      | 0 | 2 | 3 | 4 => simp at ha
      | 1 => rfl
      | _ + 5 => rfl
  | 3 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha =>
      match a with
      | 3 | 4 | 6 => simp at ha
      | 0 | 1 | 2 | 5 => rfl
      | _ + 7 => rfl
  | _ + 4 => rfl

theorem basisO2_none_of_h_eq_zero {a b : Nat} (hh : h a b = 0) : basisO2 a b = none := by
  match b with
  | 0 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha => simp [basisO2, ha]
  | 1 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha =>
      match a with
      | 0 | 1 | 2 | 3 => omega
      | _ + 4 => rfl
  | 2 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha =>
      match a with
      | 0 | 2 | 3 | 4 => simp at ha
      | 1 => rfl
      | _ + 5 => rfl
  | 3 =>
    simp only [h] at hh
    split at hh
    · contradiction
    · next ha =>
      match a with
      | 3 | 4 | 6 => simp at ha
      | 0 | 1 | 2 | 5 => rfl
      | _ + 7 => rfl
  | _ + 4 => rfl

theorem I1_isHilbPoint (R : Type) [CRing R] : IsHilbPoint R (I1 R) := by
  intro a b
  constructor
  · intro hh f hf
    refine ⟨hf, fun m hm => ?_⟩
    apply hf m
    intro hdeg
    have hb := basisO1_of_inO1 hm
    rw [hdeg] at hb
    rw [basisO1_none_of_h_eq_zero hh] at hb
    contradiction
  · intro hh
    rcases basisO1_of_h_eq_one hh with ⟨m0, hb0, hdeg0, hm0⟩
    refine ⟨{
      eval := fun f => f m0
      map_zero := rfl
      map_add := fun _ _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      surj := ⟨monPoly m0, isHomog_monPoly_eq hdeg0, by simp [monPoly]⟩
      ker_eq := fun f hf => by
        constructor
        · intro hmem; exact hmem.2 m0 hm0
        · intro hfz
          refine ⟨hf, fun m hm => ?_⟩
          by_cases hmd : mdeg m = (a, b)
          · have hb := basisO1_of_inO1 hm
            rw [hmd, hb0] at hb
            cases hb
            exact hfz
          · exact hf m hmd
    }⟩

theorem I2_isHilbPoint (R : Type) [CRing R] : IsHilbPoint R (I2 R) := by
  intro a b
  constructor
  · intro hh f hf
    refine ⟨hf, fun m hm => ?_⟩
    apply hf m
    intro hdeg
    have hb := basisO2_of_inO2 hm
    rw [hdeg] at hb
    rw [basisO2_none_of_h_eq_zero hh] at hb
    contradiction
  · intro hh
    rcases basisO2_of_h_eq_one hh with ⟨m0, hb0, hdeg0, hm0⟩
    refine ⟨{
      eval := fun f => f m0
      map_zero := rfl
      map_add := fun _ _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      surj := ⟨monPoly m0, isHomog_monPoly_eq hdeg0, by simp [monPoly]⟩
      ker_eq := fun f hf => by
        constructor
        · intro hmem; exact hmem.2 m0 hm0
        · intro hfz
          refine ⟨hf, fun m hm => ?_⟩
          by_cases hmd : mdeg m = (a, b)
          · have hb := basisO2_of_inO2 hm
            rw [hmd, hb0] at hb
            cases hb
            exact hfz
          · exact hf m hmd
    }⟩

theorem I1_ne_I2 (R : Type) [CRing R] [IsLocalRing R] : ¬ HomogIdeal.Eq (I1 R) (I2 R) := by
  intro heq
  have hxz1 : (I1 R).mem 2 2 (monPoly ⟨1, 0, 1, 0⟩) := by
    refine ⟨isHomog_monPoly ⟨1, 0, 1, 0⟩, fun m hm => ?_⟩
    simp only [monPoly]
    split
    · next h => subst h; contradiction
    · rfl
  have hxz2 : (I2 R).mem 2 2 (monPoly ⟨1, 0, 1, 0⟩) := (heq 2 2 _).mp hxz1
  have h10 : (r1 : R) = r0 := by
    have := hxz2.2 ⟨1, 0, 1, 0⟩ rfl
    simp [monPoly] at this
    exact this
  exact IsLocalRing.one_ne_zero h10

/-! ## 5. Exact Basis Decompositions of the Key Multidegrees -/

section Decomp
variable {R : Type} [CRing R]

/-- 1-monomial decomposition: when S_{a,b} is spanned by a single monomial m0. -/
theorem decomp_1 {a b : Nat} {m0 : Mon4}
    (huniq : ∀ m : Mon4, mdeg m = (a, b) → m = m0)
    {f : Mon4 → R} (hf : IsHomog a b f) :
    f = psmul (f m0) (monPoly m0) := by
  funext m
  by_cases heq : m = m0
  · subst heq; simp [psmul, monPoly, rmul_one]
  · have hmd : mdeg m ≠ (a, b) := fun h => heq (huniq m h)
    simp [psmul, monPoly, heq, hf m hmd, rmul_zero]

/-- 2-monomial decomposition: when S_{a,b} is spanned by distinct m1, m2. -/
theorem decomp_2 {a b : Nat} {m1 m2 : Mon4} (hne : m1 ≠ m2)
    (hspan : ∀ m : Mon4, mdeg m = (a, b) → m = m1 ∨ m = m2)
    {f : Mon4 → R} (hf : IsHomog a b f) :
    f = padd (psmul (f m1) (monPoly m1)) (psmul (f m2) (monPoly m2)) := by
  funext m
  by_cases h1 : m = m1
  · subst h1
    simp [padd, psmul, monPoly, hne, rmul_one, rmul_zero, radd_zero]
  · by_cases h2 : m = m2
    · subst h2
      simp [padd, psmul, monPoly, h1, rmul_one, rmul_zero, rzero_add]
    · have hmd : mdeg m ≠ (a, b) := fun h => by
        rcases hspan m h with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      simp [padd, psmul, monPoly, h1, h2, hf m hmd, rmul_zero, rzero_add]

/-- 3-monomial decomposition: when S_{a,b} is spanned by pairwise distinct m1, m2, m3. -/
theorem decomp_3 {a b : Nat} {m1 m2 m3 : Mon4}
    (h12 : m1 ≠ m2) (h13 : m1 ≠ m3) (h23 : m2 ≠ m3)
    (hspan : ∀ m : Mon4, mdeg m = (a, b) → m = m1 ∨ m = m2 ∨ m = m3)
    {f : Mon4 → R} (hf : IsHomog a b f) :
    f = padd (psmul (f m1) (monPoly m1))
             (padd (psmul (f m2) (monPoly m2)) (psmul (f m3) (monPoly m3))) := by
  funext m
  by_cases hm1 : m = m1
  · subst hm1
    simp [padd, psmul, monPoly, h12, h13, rmul_one, rmul_zero, radd_zero]
  · by_cases hm2 : m = m2
    · subst hm2
      simp [padd, psmul, monPoly, hm1, h23, rmul_one, rmul_zero, rzero_add, radd_zero]
    · by_cases hm3 : m = m3
      · subst hm3
        simp [padd, psmul, monPoly, hm1, hm2, rmul_one, rmul_zero, rzero_add]
      · have hmd : mdeg m ≠ (a, b) := fun h => by
          rcases hspan m h with rfl | rfl | rfl
          · exact hm1 rfl
          · exact hm2 rfl
          · exact hm3 rfl
        simp [padd, psmul, monPoly, hm1, hm2, hm3, hf m hmd, rmul_zero, rzero_add]

-- Span lemmas for each of the 12 multidegrees with h(a, b) = 1:
theorem span_0_0 (m : Mon4) (hm : mdeg m = (0, 0)) : m = ⟨0, 0, 0, 0⟩ := by
  cases m; simp [mdeg, Prod.mk.injEq] at hm; congr <;> omega
theorem span_0_1 (m : Mon4) (hm : mdeg m = (0, 1)) : m = ⟨1, 0, 0, 0⟩ := by
  cases m; simp [mdeg, Prod.mk.injEq] at hm; congr <;> omega
theorem span_1_1 (m : Mon4) (hm : mdeg m = (1, 1)) : m = ⟨0, 1, 0, 0⟩ := by
  cases m; simp [mdeg, Prod.mk.injEq] at hm; congr <;> omega
theorem span_2_1 (m : Mon4) (hm : mdeg m = (2, 1)) : m = ⟨0, 0, 1, 0⟩ := by
  cases m; simp [mdeg, Prod.mk.injEq] at hm; congr <;> omega
theorem span_3_1 (m : Mon4) (hm : mdeg m = (3, 1)) : m = ⟨0, 0, 0, 1⟩ := by
  cases m; simp [mdeg, Prod.mk.injEq] at hm; congr <;> omega
theorem span_0_2 (m : Mon4) (hm : mdeg m = (0, 2)) : m = ⟨2, 0, 0, 0⟩ := by
  cases m; simp [mdeg, Prod.mk.injEq] at hm; congr <;> omega

theorem span_2_2 (m : Mon4) (hm : mdeg m = (2, 2)) :
    m = ⟨0, 2, 0, 0⟩ ∨ m = ⟨1, 0, 1, 0⟩ := by
  cases m with | mk ex ey ez ew =>
  simp [mdeg, Prod.mk.injEq] at hm
  have : ew = 0 := by omega
  subst this
  have : ez = 0 ∨ ez = 1 := by omega
  rcases this with rfl | rfl
  · left; congr <;> omega
  · right; congr <;> omega

theorem span_3_2 (m : Mon4) (hm : mdeg m = (3, 2)) :
    m = ⟨0, 1, 1, 0⟩ ∨ m = ⟨1, 0, 0, 1⟩ := by
  cases m with | mk ex ey ez ew =>
  simp [mdeg, Prod.mk.injEq] at hm
  have : ew = 0 ∨ ew = 1 := by omega
  rcases this with rfl | rfl
  · left; congr <;> omega
  · right; congr <;> omega

theorem span_4_2 (m : Mon4) (hm : mdeg m = (4, 2)) :
    m = ⟨0, 0, 2, 0⟩ ∨ m = ⟨0, 1, 0, 1⟩ := by
  cases m with | mk ex ey ez ew =>
  simp [mdeg, Prod.mk.injEq] at hm
  have : ew = 0 ∨ ew = 1 := by omega
  rcases this with rfl | rfl
  · left; congr <;> omega
  · right; congr <;> omega

theorem span_3_3 (m : Mon4) (hm : mdeg m = (3, 3)) :
    m = ⟨0, 3, 0, 0⟩ ∨ m = ⟨1, 1, 1, 0⟩ ∨ m = ⟨2, 0, 0, 1⟩ := by
  cases m with | mk ex ey ez ew =>
  simp [mdeg, Prod.mk.injEq] at hm
  have : ew = 0 ∨ ew = 1 := by omega
  rcases this with rfl | rfl
  · have : ez = 0 ∨ ez = 1 := by omega
    rcases this with rfl | rfl
    · left; congr <;> omega
    · right; left; congr <;> omega
  · right; right; congr <;> omega

theorem span_4_3 (m : Mon4) (hm : mdeg m = (4, 3)) :
    m = ⟨0, 2, 1, 0⟩ ∨ m = ⟨1, 0, 2, 0⟩ ∨ m = ⟨1, 1, 0, 1⟩ := by
  cases m with | mk ex ey ez ew =>
  simp [mdeg, Prod.mk.injEq] at hm
  have : ew = 0 ∨ ew = 1 := by omega
  rcases this with rfl | rfl
  · have : ez = 1 ∨ ez = 2 := by omega
    rcases this with rfl | rfl
    · left; congr <;> omega
    · right; left; congr <;> omega
  · right; right; congr <;> omega

theorem span_6_3 (m : Mon4) (hm : mdeg m = (6, 3)) :
    m = ⟨0, 0, 3, 0⟩ ∨ m = ⟨0, 1, 1, 1⟩ ∨ m = ⟨1, 0, 0, 2⟩ := by
  cases m with | mk ex ey ez ew =>
  simp [mdeg, Prod.mk.injEq] at hm
  have : ew = 0 ∨ ew = 1 ∨ ew = 2 := by omega
  rcases this with rfl | rfl | rfl
  · left; congr <;> omega
  · right; left; congr <;> omega
  · right; right; congr <;> omega

end Decomp

/-! ## 6. Main Theorem: Exact Classification of Hilb_S^h(R) for Any Local Ring R -/

section MainProof
variable {R : Type} [CRing R]

/-- If S_{a,b} is spanned by a single monomial m0 and (S/I)_{a,b} is rank 1,
    then phi(m0) is a unit and I_{a,b} = {0}. -/
theorem rank1_single {I : HomogIdeal R} {a b : Nat} (m0 : Mon4)
    (hm0 : mdeg m0 = (a, b))
    (huniq : ∀ m, mdeg m = (a, b) → m = m0)
    (q : RankOneQuot R I a b) :
    IsUnit (q.eval (monPoly m0)) ∧ ∀ f, IsHomog a b f → (I.mem a b f ↔ f m0 = r0) := by
  have hhm0 : IsHomog a b (monPoly (R := R) m0) := isHomog_monPoly_eq hm0
  rcases q.surj with ⟨g, hg, hgv⟩
  have hgd := decomp_1 huniq hg
  rw [hgd, q.map_smul (g m0) (monPoly m0) hhm0] at hgv
  have hu : IsUnit (q.eval (monPoly m0)) := isUnit_of_mul_left ⟨r1, by rw [hgv, rmul_one]⟩
  refine ⟨hu, fun f hf => ?_⟩
  have hfe : q.eval f = rmul (f m0) (q.eval (monPoly m0)) := by
    conv => lhs; rw [decomp_1 huniq hf]
    exact q.map_smul (f m0) (monPoly m0) hhm0
  rw [q.ker_eq f hf, hfe]
  constructor
  · exact eq_zero_of_mul_unit hu
  · intro h0; rw [h0, rzero_mul]

/-- If S_{a,b} is spanned by m1, m2 and (S/I)_{a,b} is rank 1, then
    phi(m1) or phi(m2) is a unit (since R is local). -/
theorem rank1_pair_unit [IsLocalRing R] {I : HomogIdeal R} {a b : Nat} (m1 m2 : Mon4)
    (hm1 : mdeg m1 = (a, b)) (hm2 : mdeg m2 = (a, b)) (hne : m1 ≠ m2)
    (hspan : ∀ m, mdeg m = (a, b) → m = m1 ∨ m = m2)
    (q : RankOneQuot R I a b) :
    IsUnit (q.eval (monPoly m1)) ∨ IsUnit (q.eval (monPoly m2)) := by
  have hh1 : IsHomog a b (monPoly (R := R) m1) := isHomog_monPoly_eq hm1
  have hh2 : IsHomog a b (monPoly (R := R) m2) := isHomog_monPoly_eq hm2
  rcases q.surj with ⟨g, hg, hgv⟩
  rw [decomp_2 hne hspan hg,
      q.map_add _ _ (isHomog_smul _ hh1) (isHomog_smul _ hh2),
      q.map_smul _ _ hh1, q.map_smul _ _ hh2] at hgv
  have hsum : IsUnit (radd (rmul (g m1) (q.eval (monPoly m1)))
                           (rmul (g m2) (q.eval (monPoly m2)))) := by
    rw [hgv]; exact isUnit_one
  rcases IsLocalRing.unit_of_add_unit _ _ hsum with h1 | h2
  · exact Or.inl (isUnit_of_mul_left h1)
  · exact Or.inr (isUnit_of_mul_left h2)

/-- If S_{a,b} is spanned by m1, m2, m3 and m2, m3 are in I, then phi(m1) is a unit
    and I_{a,b} = { f | f m1 = 0 }. -/
theorem rank1_triple_kill2 {I : HomogIdeal R} {a b : Nat} (m1 m2 m3 : Mon4)
    (hm1 : mdeg m1 = (a, b)) (hm2 : mdeg m2 = (a, b)) (hm3 : mdeg m3 = (a, b))
    (h12 : m1 ≠ m2) (h13 : m1 ≠ m3) (h23 : m2 ≠ m3)
    (hspan : ∀ m, mdeg m = (a, b) → m = m1 ∨ m = m2 ∨ m = m3)
    (q : RankOneQuot R I a b)
    (hi2 : I.mem a b (monPoly m2)) (hi3 : I.mem a b (monPoly m3)) :
    IsUnit (q.eval (monPoly m1)) ∧ ∀ f, IsHomog a b f → (I.mem a b f ↔ f m1 = r0) := by
  have hh1 : IsHomog a b (monPoly (R := R) m1) := isHomog_monPoly_eq hm1
  have hh2 : IsHomog a b (monPoly (R := R) m2) := isHomog_monPoly_eq hm2
  have hh3 : IsHomog a b (monPoly (R := R) m3) := isHomog_monPoly_eq hm3
  have hq2 : q.eval (monPoly m2) = r0 := (q.ker_eq _ hh2).mp hi2
  have hq3 : q.eval (monPoly m3) = r0 := (q.ker_eq _ hh3).mp hi3
  have eval_eq : ∀ f, IsHomog a b f → q.eval f = rmul (f m1) (q.eval (monPoly m1)) := by
    intro f hf
    conv => lhs; rw [decomp_3 h12 h13 h23 hspan hf]
    rw [q.map_add _ _ (isHomog_smul _ hh1) (isHomog_add (isHomog_smul _ hh2) (isHomog_smul _ hh3)),
        q.map_add _ _ (isHomog_smul _ hh2) (isHomog_smul _ hh3),
        q.map_smul _ _ hh1, q.map_smul _ _ hh2, q.map_smul _ _ hh3,
        hq2, hq3, rmul_zero, rmul_zero, radd_zero, radd_zero]
  rcases q.surj with ⟨g, hg, hgv⟩
  rw [eval_eq g hg] at hgv
  have hu : IsUnit (q.eval (monPoly m1)) := isUnit_of_mul_left ⟨r1, by rw [hgv, rmul_one]⟩
  refine ⟨hu, fun f hf => ?_⟩
  rw [q.ker_eq f hf, eval_eq f hf]
  constructor
  · exact eq_zero_of_mul_unit hu
  · intro h0; rw [h0, rzero_mul]

/-- If S_{a,b} is spanned by m1, m2, m3 and ALL THREE are in I, contradiction with RankOneQuot. -/
theorem rank1_triple_absurd [IsLocalRing R] {I : HomogIdeal R} {a b : Nat} (m1 m2 m3 : Mon4)
    (hm1 : mdeg m1 = (a, b)) (hm2 : mdeg m2 = (a, b)) (hm3 : mdeg m3 = (a, b))
    (h12 : m1 ≠ m2) (h13 : m1 ≠ m3) (h23 : m2 ≠ m3)
    (hspan : ∀ m, mdeg m = (a, b) → m = m1 ∨ m = m2 ∨ m = m3)
    (q : RankOneQuot R I a b)
    (hi1 : I.mem a b (monPoly m1)) (hi2 : I.mem a b (monPoly m2)) (hi3 : I.mem a b (monPoly m3)) :
    False := by
  have hh1 : IsHomog a b (monPoly (R := R) m1) := isHomog_monPoly_eq hm1
  have hh2 : IsHomog a b (monPoly (R := R) m2) := isHomog_monPoly_eq hm2
  have hh3 : IsHomog a b (monPoly (R := R) m3) := isHomog_monPoly_eq hm3
  have hq1 : q.eval (monPoly m1) = r0 := (q.ker_eq _ hh1).mp hi1
  have hq2 : q.eval (monPoly m2) = r0 := (q.ker_eq _ hh2).mp hi2
  have hq3 : q.eval (monPoly m3) = r0 := (q.ker_eq _ hh3).mp hi3
  rcases q.surj with ⟨g, hg, hgv⟩
  rw [decomp_3 h12 h13 h23 hspan hg,
      q.map_add _ _ (isHomog_smul _ hh1) (isHomog_add (isHomog_smul _ hh2) (isHomog_smul _ hh3)),
      q.map_add _ _ (isHomog_smul _ hh2) (isHomog_smul _ hh3),
      q.map_smul _ _ hh1, q.map_smul _ _ hh2, q.map_smul _ _ hh3,
      hq1, hq2, hq3, rmul_zero, rmul_zero, rmul_zero, radd_zero, radd_zero] at hgv
  exact IsLocalRing.one_ne_zero hgv.symm

/-- If S_{a,b} is spanned by m1, m2 and m2 ∈ I, then I_{a,b} = { f | f m1 = 0 }. -/
theorem rank1_pair_kill1 {I : HomogIdeal R} {a b : Nat} (m1 m2 : Mon4)
    (hm1 : mdeg m1 = (a, b)) (hm2 : mdeg m2 = (a, b)) (hne : m1 ≠ m2)
    (hspan : ∀ m, mdeg m = (a, b) → m = m1 ∨ m = m2)
    (q : RankOneQuot R I a b)
    (hi2 : I.mem a b (monPoly m2)) :
    ∀ f, IsHomog a b f → (I.mem a b f ↔ f m1 = r0) := by
  have hh1 : IsHomog a b (monPoly (R := R) m1) := isHomog_monPoly_eq hm1
  have hh2 : IsHomog a b (monPoly (R := R) m2) := isHomog_monPoly_eq hm2
  have hq2 : q.eval (monPoly m2) = r0 := (q.ker_eq _ hh2).mp hi2
  have eval_eq : ∀ f, IsHomog a b f → q.eval f = rmul (f m1) (q.eval (monPoly m1)) := by
    intro f hf
    conv => lhs; rw [decomp_2 hne hspan hf]
    rw [q.map_add _ _ (isHomog_smul _ hh1) (isHomog_smul _ hh2),
        q.map_smul _ _ hh1, q.map_smul _ _ hh2, hq2, rmul_zero, radd_zero]
  rcases q.surj with ⟨g, hg, hgv⟩
  rw [eval_eq g hg] at hgv
  have hu : IsUnit (q.eval (monPoly m1)) := isUnit_of_mul_left ⟨r1, by rw [hgv, rmul_one]⟩
  intro f hf
  rw [q.ker_eq f hf, eval_eq f hf]
  constructor
  · exact eq_zero_of_mul_unit hu
  · intro h0; rw [h0, rzero_mul]

/-- Extract the linear relation m2 + c * m1 ∈ I when q(m1) is a unit. -/
theorem rank1_pair_rel {I : HomogIdeal R} {a b : Nat} (m1 m2 : Mon4)
    (hm1 : mdeg m1 = (a, b)) (hm2 : mdeg m2 = (a, b))
    (q : RankOneQuot R I a b) (hu1 : IsUnit (q.eval (monPoly m1))) :
    ∃ c : R, I.mem a b (padd (monPoly m2) (psmul c (monPoly m1))) := by
  rcases hu1 with ⟨uinv, huinv⟩
  let c : R := rneg (rmul (q.eval (monPoly m2)) uinv)
  refine ⟨c, ?_⟩
  have hh1 : IsHomog a b (monPoly (R := R) m1) := isHomog_monPoly_eq hm1
  have hh2 : IsHomog a b (monPoly (R := R) m2) := isHomog_monPoly_eq hm2
  rw [q.ker_eq _ (isHomog_add hh2 (isHomog_smul c hh1)),
      q.map_add _ _ hh2 (isHomog_smul c hh1),
      q.map_smul c _ hh1]
  show radd (q.eval (monPoly m2)) (rmul (rneg (rmul (q.eval (monPoly m2)) uinv)) (q.eval (monPoly m1))) = r0
  rw [rneg_mul, rmul_assoc, rmul_comm uinv (q.eval (monPoly m1)),
      huinv, rmul_one, radd_right_neg]

/-- Helper: characterize membership in I1 R at a multidegree (a, b) with unique basis m0. -/
theorem mem_I1_iff_of_basis {a b : Nat} {m0 : Mon4}
    (hb0 : basisO1 a b = some m0) (hm0 : inO1 m0 = true)
    {f : Mon4 → R} (hf : IsHomog a b f) :
    (I1 R).mem a b f ↔ f m0 = r0 := by
  constructor
  · intro hmem; exact hmem.2 m0 hm0
  · intro hfz
    refine ⟨hf, fun m hm => ?_⟩
    by_cases hmd : mdeg m = (a, b)
    · have hb := basisO1_of_inO1 hm
      rw [hmd, hb0] at hb
      cases hb
      exact hfz
    · exact hf m hmd

/-- Helper: characterize membership in I2 R at a multidegree (a, b) with unique basis m0. -/
theorem mem_I2_iff_of_basis {a b : Nat} {m0 : Mon4}
    (hb0 : basisO2 a b = some m0) (hm0 : inO2 m0 = true)
    {f : Mon4 → R} (hf : IsHomog a b f) :
    (I2 R).mem a b f ↔ f m0 = r0 := by
  constructor
  · intro hmem; exact hmem.2 m0 hm0
  · intro hfz
    refine ⟨hf, fun m hm => ?_⟩
    by_cases hmd : mdeg m = (a, b)
    · have hb := basisO2_of_inO2 hm
      rw [hmd, hb0] at hb
      cases hb
      exact hfz
    · exact hf m hmd

/-- If I agrees with I1 on the 6 non-trivial degrees, then HomogIdeal.Eq I (I1 R). -/
theorem eq_I1_of_degrees {I : HomogIdeal R} (hI : IsHilbPoint R I)
    (h22 : ∀ f, IsHomog 2 2 f → (I.mem 2 2 f ↔ f ⟨0, 2, 0, 0⟩ = r0))
    (h32 : ∀ f, IsHomog 3 2 f → (I.mem 3 2 f ↔ f ⟨0, 1, 1, 0⟩ = r0))
    (h42 : ∀ f, IsHomog 4 2 f → (I.mem 4 2 f ↔ f ⟨0, 0, 2, 0⟩ = r0))
    (h33 : ∀ f, IsHomog 3 3 f → (I.mem 3 3 f ↔ f ⟨0, 3, 0, 0⟩ = r0))
    (h43 : ∀ f, IsHomog 4 3 f → (I.mem 4 3 f ↔ f ⟨0, 2, 1, 0⟩ = r0))
    (h63 : ∀ f, IsHomog 6 3 f → (I.mem 6 3 f ↔ f ⟨0, 0, 3, 0⟩ = r0)) :
    HomogIdeal.Eq I (I1 R) := by
  have h1 := I1_isHilbPoint R
  intro a b f
  by_cases hf : IsHomog a b f
  · by_cases hh0 : h a b = 0
    · exact ⟨fun _ => (h1 a b).1 hh0 f hf, fun _ => (hI a b).1 hh0 f hf⟩
    · have hh1 : h a b = 1 := by
        unfold h at hh0 ⊢
        split at hh0 <;> (try split at hh0) <;> simp_all
      rcases basisO1_of_h_eq_one hh1 with ⟨m0, hb0, _, hm0⟩
      rw [mem_I1_iff_of_basis hb0 hm0 hf]
      match b with
      | 0 =>
        have ha : a = 0 := by unfold h at hh1; split at hh1 <;> simp_all
        subst ha; cases hb0
        obtain ⟨q⟩ := (hI 0 0).2 rfl
        exact (rank1_single ⟨0,0,0,0⟩ rfl span_0_0 q).2 f hf
      | 1 =>
        match a with
        | 0 => cases hb0; obtain ⟨q⟩ := (hI 0 1).2 rfl; exact (rank1_single ⟨1,0,0,0⟩ rfl span_0_1 q).2 f hf
        | 1 => cases hb0; obtain ⟨q⟩ := (hI 1 1).2 rfl; exact (rank1_single ⟨0,1,0,0⟩ rfl span_1_1 q).2 f hf
        | 2 => cases hb0; obtain ⟨q⟩ := (hI 2 1).2 rfl; exact (rank1_single ⟨0,0,1,0⟩ rfl span_2_1 q).2 f hf
        | 3 => cases hb0; obtain ⟨q⟩ := (hI 3 1).2 rfl; exact (rank1_single ⟨0,0,0,1⟩ rfl span_3_1 q).2 f hf
        | _ + 4 => simp [h] at hh1
      | 2 =>
        match a with
        | 0 => cases hb0; obtain ⟨q⟩ := (hI 0 2).2 rfl; exact (rank1_single ⟨2,0,0,0⟩ rfl span_0_2 q).2 f hf
        | 2 => cases hb0; exact h22 f hf
        | 3 => cases hb0; exact h32 f hf
        | 4 => cases hb0; exact h42 f hf
        | 1 => simp [h] at hh1
        | _ + 5 => simp [h] at hh1
      | 3 =>
        match a with
        | 3 => cases hb0; exact h33 f hf
        | 4 => cases hb0; exact h43 f hf
        | 6 => cases hb0; exact h63 f hf
        | 0 | 1 | 2 | 5 => simp [h] at hh1
        | _ + 7 => simp [h] at hh1
      | _ + 4 => simp [h] at hh1
  · exact ⟨fun hm => absurd (I.homog a b f hm) hf, fun hm => absurd ((I1 R).homog a b f hm) hf⟩

/-- If I agrees with I2 on the 6 non-trivial degrees, then HomogIdeal.Eq I (I2 R). -/
theorem eq_I2_of_degrees {I : HomogIdeal R} (hI : IsHilbPoint R I)
    (h22 : ∀ f, IsHomog 2 2 f → (I.mem 2 2 f ↔ f ⟨1, 0, 1, 0⟩ = r0))
    (h32 : ∀ f, IsHomog 3 2 f → (I.mem 3 2 f ↔ f ⟨1, 0, 0, 1⟩ = r0))
    (h42 : ∀ f, IsHomog 4 2 f → (I.mem 4 2 f ↔ f ⟨0, 0, 2, 0⟩ = r0))
    (h33 : ∀ f, IsHomog 3 3 f → (I.mem 3 3 f ↔ f ⟨2, 0, 0, 1⟩ = r0))
    (h43 : ∀ f, IsHomog 4 3 f → (I.mem 4 3 f ↔ f ⟨1, 0, 2, 0⟩ = r0))
    (h63 : ∀ f, IsHomog 6 3 f → (I.mem 6 3 f ↔ f ⟨0, 0, 3, 0⟩ = r0)) :
    HomogIdeal.Eq I (I2 R) := by
  have h2 := I2_isHilbPoint R
  intro a b f
  by_cases hf : IsHomog a b f
  · by_cases hh0 : h a b = 0
    · exact ⟨fun _ => (h2 a b).1 hh0 f hf, fun _ => (hI a b).1 hh0 f hf⟩
    · have hh1 : h a b = 1 := by
        unfold h at hh0 ⊢
        split at hh0 <;> (try split at hh0) <;> simp_all
      rcases basisO2_of_h_eq_one hh1 with ⟨m0, hb0, _, hm0⟩
      rw [mem_I2_iff_of_basis hb0 hm0 hf]
      match b with
      | 0 =>
        have ha : a = 0 := by unfold h at hh1; split at hh1 <;> simp_all
        subst ha; cases hb0
        obtain ⟨q⟩ := (hI 0 0).2 rfl
        exact (rank1_single ⟨0,0,0,0⟩ rfl span_0_0 q).2 f hf
      | 1 =>
        match a with
        | 0 => cases hb0; obtain ⟨q⟩ := (hI 0 1).2 rfl; exact (rank1_single ⟨1,0,0,0⟩ rfl span_0_1 q).2 f hf
        | 1 => cases hb0; obtain ⟨q⟩ := (hI 1 1).2 rfl; exact (rank1_single ⟨0,1,0,0⟩ rfl span_1_1 q).2 f hf
        | 2 => cases hb0; obtain ⟨q⟩ := (hI 2 1).2 rfl; exact (rank1_single ⟨0,0,1,0⟩ rfl span_2_1 q).2 f hf
        | 3 => cases hb0; obtain ⟨q⟩ := (hI 3 1).2 rfl; exact (rank1_single ⟨0,0,0,1⟩ rfl span_3_1 q).2 f hf
        | _ + 4 => simp [h] at hh1
      | 2 =>
        match a with
        | 0 => cases hb0; obtain ⟨q⟩ := (hI 0 2).2 rfl; exact (rank1_single ⟨2,0,0,0⟩ rfl span_0_2 q).2 f hf
        | 2 => cases hb0; exact h22 f hf
        | 3 => cases hb0; exact h32 f hf
        | 4 => cases hb0; exact h42 f hf
        | 1 => simp [h] at hh1
        | _ + 5 => simp [h] at hh1
      | 3 =>
        match a with
        | 3 => cases hb0; exact h33 f hf
        | 4 => cases hb0; exact h43 f hf
        | 6 => cases hb0; exact h63 f hf
        | 0 | 1 | 2 | 5 => simp [h] at hh1
        | _ + 7 => simp [h] at hh1
      | _ + 4 => simp [h] at hh1
  · exact ⟨fun hm => absurd (I.homog a b f hm) hf, fun hm => absurd ((I2 R).homog a b f hm) hf⟩

/-- THE MAIN THEOREM:
    For EVERY local commutative ring R, EVERY R-point I of Hilb_S^h(R)
    equals either I1 or I2. -/
theorem hilb_local_classification [IsLocalRing R] (I : HomogIdeal R) (hI : IsHilbPoint R I) :
    HomogIdeal.Eq I (I1 R) ∨ HomogIdeal.Eq I (I2 R) := by
  -- Step 1: Forced monomials from h = 0
  have h_xy : I.mem 1 2 (monPoly ⟨1, 1, 0, 0⟩) := (hI 1 2).1 rfl _ (isHomog_monPoly ⟨1, 1, 0, 0⟩)
  have h_zw : I.mem 5 2 (monPoly ⟨0, 0, 1, 1⟩) := (hI 5 2).1 rfl _ (isHomog_monPoly ⟨0, 0, 1, 1⟩)
  have h_w2 : I.mem 6 2 (monPoly ⟨0, 0, 0, 2⟩) := (hI 6 2).1 rfl _ (isHomog_monPoly ⟨0, 0, 0, 2⟩)
  have h_xyz : I.mem 3 3 (monPoly ⟨1, 1, 1, 0⟩) := by
    have := I.mulZ_mem 1 2 _ h_xy; rwa [mulZ_monPoly] at this
  have h_xyw : I.mem 4 3 (monPoly ⟨1, 1, 0, 1⟩) := by
    have := I.mulW_mem 1 2 _ h_xy; rwa [mulW_monPoly] at this
  have h_yzw : I.mem 6 3 (monPoly ⟨0, 1, 1, 1⟩) := by
    have := I.mulY_mem 5 2 _ h_zw; rwa [mulY_monPoly] at this
  have h_xw2 : I.mem 6 3 (monPoly ⟨1, 0, 0, 2⟩) := by
    have := I.mulX_mem 6 2 _ h_w2; rwa [mulX_monPoly] at this

  -- Step 2: Degree (6, 3) => z^3 is a basis, hence (4, 2) has y*w ∈ I
  obtain ⟨q63⟩ := (hI 6 3).2 rfl
  have ⟨_, h63⟩ := rank1_triple_kill2 ⟨0,0,3,0⟩ ⟨0,1,1,1⟩ ⟨1,0,0,2⟩
                    rfl rfl rfl (by decide) (by decide) (by decide)
                    span_6_3 q63 h_yzw h_xw2
  obtain ⟨q42⟩ := (hI 4 2).2 rfl
  have h_yw : I.mem 4 2 (monPoly ⟨0, 1, 0, 1⟩) := by
    rcases rank1_pair_unit ⟨0,0,2,0⟩ ⟨0,1,0,1⟩ rfl rfl (by decide) span_4_2 q42 with hu_z2 | hu_yw
    · rcases rank1_pair_rel ⟨0,0,2,0⟩ ⟨0,1,0,1⟩ rfl rfl q42 hu_z2 with ⟨c, hrel⟩
      have hz := I.mulZ_mem 4 2 _ hrel
      rw [mulZ_add, mulZ_smul, mulZ_monPoly, mulZ_monPoly] at hz
      have hfz := (h63 _ (I.homog 6 3 _ hz)).mp hz
      have hc0 : c = r0 := by
        simp [padd, psmul, monPoly, rzero_add, rmul_one] at hfz
        exact hfz
      rw [hc0] at hrel
      have heq : padd (monPoly (R := R) ⟨0, 1, 0, 1⟩) (psmul r0 (monPoly ⟨0, 0, 2, 0⟩)) =
                 monPoly ⟨0, 1, 0, 1⟩ := by
        funext m; simp [padd, psmul, rzero_mul, radd_zero]
      rwa [heq] at hrel
    · rcases rank1_pair_rel ⟨0,1,0,1⟩ ⟨0,0,2,0⟩ rfl rfl q42 hu_yw with ⟨c, hrel⟩
      have hz := I.mulZ_mem 4 2 _ hrel
      rw [mulZ_add, mulZ_smul, mulZ_monPoly, mulZ_monPoly] at hz
      have hfz := (h63 _ (I.homog 6 3 _ hz)).mp hz
      have h10 : (r1 : R) = r0 := by
        simp [padd, psmul, monPoly, rmul_zero, radd_zero] at hfz
        exact hfz
      exact False.elim (IsLocalRing.one_ne_zero h10)
  have h42 := rank1_pair_kill1 ⟨0,0,2,0⟩ ⟨0,1,0,1⟩ rfl rfl (by decide) span_4_2 q42 h_yw

  -- Step 3: Case split on (2, 2) and (3, 2)
  obtain ⟨q22⟩ := (hI 2 2).2 rfl
  obtain ⟨q32⟩ := (hI 3 2).2 rfl
  obtain ⟨q33⟩ := (hI 3 3).2 rfl
  obtain ⟨q43⟩ := (hI 4 3).2 rfl

  rcases rank1_pair_unit ⟨0,2,0,0⟩ ⟨1,0,1,0⟩ rfl rfl (by decide) span_2_2 q22 with hu_y2 | hu_xz
  · -- Case A: y^2 is a unit in (S/I)_{2,2}, so xz + beta * y^2 ∈ I_{2,2}
    rcases rank1_pair_rel ⟨0,2,0,0⟩ ⟨1,0,1,0⟩ rfl rfl q22 hu_y2 with ⟨beta, hrel22⟩
    rcases rank1_pair_unit ⟨0,1,1,0⟩ ⟨1,0,0,1⟩ rfl rfl (by decide) span_3_2 q32 with hu_yz | hu_xw
    · -- Subcase A1: yz is a unit in (S/I)_{3,2}, so xw + delta * yz ∈ I_{3,2} => I = I1!
      rcases rank1_pair_rel ⟨0,1,1,0⟩ ⟨1,0,0,1⟩ rfl rfl q32 hu_yz with ⟨delta, hrel32⟩
      have hz22 := I.mulZ_mem 2 2 _ hrel22
      rw [mulZ_add, mulZ_smul, mulZ_monPoly, mulZ_monPoly] at hz22
      have hy32 := I.mulY_mem 3 2 _ hrel32
      rw [mulY_add, mulY_smul, mulY_monPoly, mulY_monPoly] at hy32
      have hh_y2z : IsHomog 4 3 (monPoly (R := R) ⟨0, 2, 1, 0⟩) := isHomog_monPoly ⟨0, 2, 1, 0⟩
      have hh_xz2 : IsHomog 4 3 (monPoly (R := R) ⟨1, 0, 2, 0⟩) := isHomog_monPoly ⟨1, 0, 2, 0⟩
      have hh_xyw : IsHomog 4 3 (monPoly (R := R) ⟨1, 1, 0, 1⟩) := isHomog_monPoly ⟨1, 1, 0, 1⟩
      have hq43_xyw : q43.eval (monPoly ⟨1, 1, 0, 1⟩) = r0 := (q43.ker_eq _ hh_xyw).mp h_xyw
      have hq43_rel : radd (q43.eval (monPoly ⟨1, 0, 2, 0⟩))
                           (rmul beta (q43.eval (monPoly ⟨0, 2, 1, 0⟩))) = r0 := by
        have := (q43.ker_eq _ (isHomog_add hh_xz2 (isHomog_smul beta hh_y2z))).mp hz22
        rw [q43.map_add _ _ hh_xz2 (isHomog_smul beta hh_y2z), q43.map_smul beta _ hh_y2z] at this
        exact this
      have hq43_xz2 : q43.eval (monPoly ⟨1, 0, 2, 0⟩) =
                      rmul (rneg beta) (q43.eval (monPoly ⟨0, 2, 1, 0⟩)) := by
        rw [rneg_mul]
        exact rneg_eq_of_add_eq_zero (by rw [radd_comm]; exact hq43_rel)
      rcases q43.surj with ⟨g, hg, hgv⟩
      rw [decomp_3 (by decide) (by decide) (by decide) span_4_3 hg,
          q43.map_add _ _ (isHomog_smul _ hh_y2z) (isHomog_add (isHomog_smul _ hh_xz2) (isHomog_smul _ hh_xyw)),
          q43.map_add _ _ (isHomog_smul _ hh_xz2) (isHomog_smul _ hh_xyw),
          q43.map_smul _ _ hh_y2z, q43.map_smul _ _ hh_xz2, q43.map_smul _ _ hh_xyw,
          hq43_xyw, rmul_zero, radd_zero, hq43_xz2, ← rmul_assoc, ← right_distrib] at hgv
      have hu_y2z : IsUnit (q43.eval (monPoly ⟨0, 2, 1, 0⟩)) :=
        isUnit_of_mul_left ⟨r1, by rw [hgv, rmul_one]⟩
      have hq43_hy : rmul delta (q43.eval (monPoly ⟨0, 2, 1, 0⟩)) = r0 := by
        have := (q43.ker_eq _ (isHomog_add hh_xyw (isHomog_smul delta hh_y2z))).mp hy32
        rw [q43.map_add _ _ hh_xyw (isHomog_smul delta hh_y2z),
            q43.map_smul delta _ hh_y2z, hq43_xyw, rzero_add] at this
        exact this
      have hdelta0 : delta = r0 := eq_zero_of_mul_unit hu_y2z hq43_hy
      have h_xw : I.mem 3 2 (monPoly ⟨1, 0, 0, 1⟩) := by
        rw [hdelta0] at hrel32
        have heq : padd (monPoly (R := R) ⟨1, 0, 0, 1⟩) (psmul r0 (monPoly ⟨0, 1, 1, 0⟩)) =
                   monPoly ⟨1, 0, 0, 1⟩ := by
          funext m; simp [padd, psmul, rzero_mul, radd_zero]
        rwa [heq] at hrel32
      have h_x2w : I.mem 3 3 (monPoly ⟨2, 0, 0, 1⟩) := by
        have := I.mulX_mem 3 2 _ h_xw; rwa [mulX_monPoly] at this
      have ⟨_, h33⟩ := rank1_triple_kill2 ⟨0,3,0,0⟩ ⟨1,1,1,0⟩ ⟨2,0,0,1⟩
                        rfl rfl rfl (by decide) (by decide) (by decide)
                        span_3_3 q33 h_xyz h_x2w
      have hy22 := I.mulY_mem 2 2 _ hrel22
      rw [mulY_add, mulY_smul, mulY_monPoly, mulY_monPoly] at hy22
      have hf33 := (h33 _ (I.homog 3 3 _ hy22)).mp hy22
      have hbeta0 : beta = r0 := by
        simp [padd, psmul, monPoly, rzero_add, rmul_one] at hf33
        exact hf33
      have h_xz : I.mem 2 2 (monPoly ⟨1, 0, 1, 0⟩) := by
        rw [hbeta0] at hrel22
        have heq : padd (monPoly (R := R) ⟨1, 0, 1, 0⟩) (psmul r0 (monPoly ⟨0, 2, 0, 0⟩)) =
                   monPoly ⟨1, 0, 1, 0⟩ := by
          funext m; simp [padd, psmul, rzero_mul, radd_zero]
        rwa [heq] at hrel22
      have h_xz2 : I.mem 4 3 (monPoly ⟨1, 0, 2, 0⟩) := by
        have := I.mulZ_mem 2 2 _ h_xz; rwa [mulZ_monPoly] at this
      have h22 := rank1_pair_kill1 ⟨0,2,0,0⟩ ⟨1,0,1,0⟩ rfl rfl (by decide) span_2_2 q22 h_xz
      have h32 := rank1_pair_kill1 ⟨0,1,1,0⟩ ⟨1,0,0,1⟩ rfl rfl (by decide) span_3_2 q32 h_xw
      have ⟨_, h43⟩ := rank1_triple_kill2 ⟨0,2,1,0⟩ ⟨1,0,2,0⟩ ⟨1,1,0,1⟩
                        rfl rfl rfl (by decide) (by decide) (by decide)
                        span_4_3 q43 h_xz2 h_xyw
      exact Or.inl (eq_I1_of_degrees hI h22 h32 h42 h33 h43 h63)

    · -- Subcase A2: xw is a unit in (S/I)_{3,2} => contradiction in (4,3)!
      rcases rank1_pair_rel ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ rfl rfl q32 hu_xw with ⟨gamma, hrel32⟩
      have hy32 := I.mulY_mem 3 2 _ hrel32
      rw [mulY_add, mulY_smul, mulY_monPoly, mulY_monPoly] at hy32
      have h_y2z : I.mem 4 3 (monPoly ⟨0, 2, 1, 0⟩) := by
        have hsub := I.add_mem 4 3 _ _ hy32 (I.smul_mem 4 3 (rneg gamma) _ h_xyw)
        have heq : padd (padd (monPoly (R := R) ⟨0, 2, 1, 0⟩) (psmul gamma (monPoly ⟨1, 1, 0, 1⟩)))
                        (psmul (rneg gamma) (monPoly ⟨1, 1, 0, 1⟩)) = monPoly ⟨0, 2, 1, 0⟩ := by
          funext m
          simp only [padd, psmul]
          rw [radd_assoc, ← right_distrib, radd_right_neg, rzero_mul, radd_zero]
        rwa [heq] at hsub
      have hz22 := I.mulZ_mem 2 2 _ hrel22
      rw [mulZ_add, mulZ_smul, mulZ_monPoly, mulZ_monPoly] at hz22
      have h_xz2 : I.mem 4 3 (monPoly ⟨1, 0, 2, 0⟩) := by
        have hsub := I.add_mem 4 3 _ _ hz22 (I.smul_mem 4 3 (rneg beta) _ h_y2z)
        have heq : padd (padd (monPoly (R := R) ⟨1, 0, 2, 0⟩) (psmul beta (monPoly ⟨0, 2, 1, 0⟩)))
                        (psmul (rneg beta) (monPoly ⟨0, 2, 1, 0⟩)) = monPoly ⟨1, 0, 2, 0⟩ := by
          funext m
          simp only [padd, psmul]
          rw [radd_assoc, ← right_distrib, radd_right_neg, rzero_mul, radd_zero]
        rwa [heq] at hsub
      exact False.elim (rank1_triple_absurd ⟨0,2,1,0⟩ ⟨1,0,2,0⟩ ⟨1,1,0,1⟩
                          rfl rfl rfl (by decide) (by decide) (by decide)
                          span_4_3 q43 h_y2z h_xz2 h_xyw)

  · -- Case B: xz is a unit in (S/I)_{2,2}, so y^2 + alpha * xz ∈ I_{2,2}
    rcases rank1_pair_rel ⟨1,0,1,0⟩ ⟨0,2,0,0⟩ rfl rfl q22 hu_xz with ⟨alpha, hrel22⟩
    rcases rank1_pair_unit ⟨0,1,1,0⟩ ⟨1,0,0,1⟩ rfl rfl (by decide) span_3_2 q32 with hu_yz | hu_xw
    · -- Subcase B1: yz is a unit in (S/I)_{3,2} => contradiction in (3,3)!
      rcases rank1_pair_rel ⟨0,1,1,0⟩ ⟨1,0,0,1⟩ rfl rfl q32 hu_yz with ⟨delta, hrel32⟩
      have hy22 := I.mulY_mem 2 2 _ hrel22
      rw [mulY_add, mulY_smul, mulY_monPoly, mulY_monPoly] at hy22
      have h_y3 : I.mem 3 3 (monPoly ⟨0, 3, 0, 0⟩) := by
        have hsub := I.add_mem 3 3 _ _ hy22 (I.smul_mem 3 3 (rneg alpha) _ h_xyz)
        have heq : padd (padd (monPoly (R := R) ⟨0, 3, 0, 0⟩) (psmul alpha (monPoly ⟨1, 1, 1, 0⟩)))
                        (psmul (rneg alpha) (monPoly ⟨1, 1, 1, 0⟩)) = monPoly ⟨0, 3, 0, 0⟩ := by
          funext m
          simp only [padd, psmul]
          rw [radd_assoc, ← right_distrib, radd_right_neg, rzero_mul, radd_zero]
        rwa [heq] at hsub
      have hx32 := I.mulX_mem 3 2 _ hrel32
      rw [mulX_add, mulX_smul, mulX_monPoly, mulX_monPoly] at hx32
      have h_x2w : I.mem 3 3 (monPoly ⟨2, 0, 0, 1⟩) := by
        have hsub := I.add_mem 3 3 _ _ hx32 (I.smul_mem 3 3 (rneg delta) _ h_xyz)
        have heq : padd (padd (monPoly (R := R) ⟨2, 0, 0, 1⟩) (psmul delta (monPoly ⟨1, 1, 1, 0⟩)))
                        (psmul (rneg delta) (monPoly ⟨1, 1, 1, 0⟩)) = monPoly ⟨2, 0, 0, 1⟩ := by
          funext m
          simp only [padd, psmul]
          rw [radd_assoc, ← right_distrib, radd_right_neg, rzero_mul, radd_zero]
        rwa [heq] at hsub
      exact False.elim (rank1_triple_absurd ⟨0,3,0,0⟩ ⟨1,1,1,0⟩ ⟨2,0,0,1⟩
                          rfl rfl rfl (by decide) (by decide) (by decide)
                          span_3_3 q33 h_y3 h_xyz h_x2w)

    · -- Subcase B2: xw is a unit in (S/I)_{3,2} => I = I2!
      rcases rank1_pair_rel ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ rfl rfl q32 hu_xw with ⟨gamma, hrel32⟩
      have hy32 := I.mulY_mem 3 2 _ hrel32
      rw [mulY_add, mulY_smul, mulY_monPoly, mulY_monPoly] at hy32
      have h_y2z : I.mem 4 3 (monPoly ⟨0, 2, 1, 0⟩) := by
        have hsub := I.add_mem 4 3 _ _ hy32 (I.smul_mem 4 3 (rneg gamma) _ h_xyw)
        have heq : padd (padd (monPoly (R := R) ⟨0, 2, 1, 0⟩) (psmul gamma (monPoly ⟨1, 1, 0, 1⟩)))
                        (psmul (rneg gamma) (monPoly ⟨1, 1, 0, 1⟩)) = monPoly ⟨0, 2, 1, 0⟩ := by
          funext m
          simp only [padd, psmul]
          rw [radd_assoc, ← right_distrib, radd_right_neg, rzero_mul, radd_zero]
        rwa [heq] at hsub
      have span_4_3' : ∀ m, mdeg m = (4, 3) →
          m = ⟨1, 0, 2, 0⟩ ∨ m = ⟨0, 2, 1, 0⟩ ∨ m = ⟨1, 1, 0, 1⟩ := by
        intro m hm
        rcases span_4_3 m hm with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have ⟨_, h43⟩ := rank1_triple_kill2 ⟨1,0,2,0⟩ ⟨0,2,1,0⟩ ⟨1,1,0,1⟩
                        rfl rfl rfl (by decide) (by decide) (by decide)
                        span_4_3' q43 h_y2z h_xyw
      have hz22 := I.mulZ_mem 2 2 _ hrel22
      rw [mulZ_add, mulZ_smul, mulZ_monPoly, mulZ_monPoly] at hz22
      have hf43 := (h43 _ (I.homog 4 3 _ hz22)).mp hz22
      have halpha0 : alpha = r0 := by
        simp [padd, psmul, monPoly, rzero_add, rmul_one] at hf43
        exact hf43
      have h_y2 : I.mem 2 2 (monPoly ⟨0, 2, 0, 0⟩) := by
        rw [halpha0] at hrel22
        have heq : padd (monPoly (R := R) ⟨0, 2, 0, 0⟩) (psmul r0 (monPoly ⟨1, 0, 1, 0⟩)) =
                   monPoly ⟨0, 2, 0, 0⟩ := by
          funext m; simp [padd, psmul, rzero_mul, radd_zero]
        rwa [heq] at hrel22
      have h_y3 : I.mem 3 3 (monPoly ⟨0, 3, 0, 0⟩) := by
        have := I.mulY_mem 2 2 _ h_y2; rwa [mulY_monPoly] at this
      have span_3_3' : ∀ m, mdeg m = (3, 3) →
          m = ⟨2, 0, 0, 1⟩ ∨ m = ⟨0, 3, 0, 0⟩ ∨ m = ⟨1, 1, 1, 0⟩ := by
        intro m hm
        rcases span_3_3 m hm with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      have ⟨_, h33⟩ := rank1_triple_kill2 ⟨2,0,0,1⟩ ⟨0,3,0,0⟩ ⟨1,1,1,0⟩
                        rfl rfl rfl (by decide) (by decide) (by decide)
                        span_3_3' q33 h_y3 h_xyz
      have hx32 := I.mulX_mem 3 2 _ hrel32
      rw [mulX_add, mulX_smul, mulX_monPoly, mulX_monPoly] at hx32
      have hf33 := (h33 _ (I.homog 3 3 _ hx32)).mp hx32
      have hgamma0 : gamma = r0 := by
        simp [padd, psmul, monPoly, rzero_add, rmul_one] at hf33
        exact hf33
      have h_yz : I.mem 3 2 (monPoly ⟨0, 1, 1, 0⟩) := by
        rw [hgamma0] at hrel32
        have heq : padd (monPoly (R := R) ⟨0, 1, 1, 0⟩) (psmul r0 (monPoly ⟨1, 0, 0, 1⟩)) =
                   monPoly ⟨0, 1, 1, 0⟩ := by
          funext m; simp [padd, psmul, rzero_mul, radd_zero]
        rwa [heq] at hrel32
      have span_2_2' : ∀ m, mdeg m = (2, 2) → m = ⟨1, 0, 1, 0⟩ ∨ m = ⟨0, 2, 0, 0⟩ :=
        fun m hm => (span_2_2 m hm).symm
      have span_3_2' : ∀ m, mdeg m = (3, 2) → m = ⟨1, 0, 0, 1⟩ ∨ m = ⟨0, 1, 1, 0⟩ :=
        fun m hm => (span_3_2 m hm).symm
      have h22 := rank1_pair_kill1 ⟨1,0,1,0⟩ ⟨0,2,0,0⟩ rfl rfl (by decide) span_2_2' q22 h_y2
      have h32 := rank1_pair_kill1 ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ rfl rfl (by decide) span_3_2' q32 h_yz
      exact Or.inr (eq_I2_of_degrees hI h22 h32 h42 h33 h43 h63)

end MainProof

/-! ## 7. Corollaries: Field Points & Vanishing of Zariski Tangent Spaces -/

/-- Over ANY field k, Hilb_S^h(k) consists of exactly two distinct points I1 and I2. -/
theorem hilb_field_two_points (k : Type) [CRing k] [IsField k] :
    IsHilbPoint k (I1 k) ∧
    IsHilbPoint k (I2 k) ∧
    ¬ HomogIdeal.Eq (I1 k) (I2 k) ∧
    ∀ I : HomogIdeal k, IsHilbPoint k I → HomogIdeal.Eq I (I1 k) ∨ HomogIdeal.Eq I (I2 k) :=
  ⟨I1_isHilbPoint k, I2_isHilbPoint k, I1_ne_I2 k, fun I hI => hilb_local_classification I hI⟩

/-- Over ANY field k, the dual-number points Hilb_S^h(k[eps]/(eps^2)) also consist
    of ONLY the two trivial deformations I1 and I2, proving that the Zariski tangent spaces
    T_{[I1]} Hilb_S^h and T_{[I2]} Hilb_S^h both vanish identically! -/
theorem hilb_dual_numbers_trivial (k : Type) [CRing k] [IsField k]
    (I : HomogIdeal (DualNum k)) (hI : IsHilbPoint (DualNum k) I) :
    HomogIdeal.Eq I (I1 (DualNum k)) ∨ HomogIdeal.Eq I (I2 (DualNum k)) :=
  hilb_local_classification I hI

end ProblemXXXIV

#print axioms ProblemXXXIV.h_eventually_constant
#print axioms ProblemXXXIV.hilb_local_classification
#print axioms ProblemXXXIV.hilb_field_two_points
#print axioms ProblemXXXIV.hilb_dual_numbers_trivial
