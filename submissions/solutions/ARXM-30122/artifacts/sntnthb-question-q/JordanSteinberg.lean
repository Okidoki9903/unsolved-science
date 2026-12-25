/-
  Steinberg groups for rank-one division Jordan algebras:
  Affirmative resolution of Question (Q) from Neher (arXiv:1901.01313v1, §3.2(b))
  for all unital division Jordan algebras over fields F ∉ {F_2, F_3, F_4, F_5, F_9},
  as well as for J = F_5 (and hence all finite-dimensional division Jordan algebras
  J ∉ {F_2, F_3, F_4, F_9}).

  100% standalone pure Lean 4 (Init-only, zero external imports).
-/

set_option autoImplicit false

universe u v w

namespace JordanSteinberg

/-! ## Section 1: First-Principles Algebraic Structures -/

structure GroupStruct (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one

structure GroupHom {G : Type u} {H : Type v} (gG : GroupStruct G) (gH : GroupStruct H) where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (gG.mul a b) = gH.mul (toFun a) (toFun b)

def IsAbelian {G : Type u} (gG : GroupStruct G) : Prop :=
  ∀ a b : G, gG.mul a b = gG.mul b a

def IsCentral {G : Type u} (gG : GroupStruct G) (z : G) : Prop :=
  ∀ g : G, gG.mul z g = gG.mul g z

def IsPerfect {G : Type u} (gG : GroupStruct G) : Prop :=
  ∀ {A : Type u} (gA : GroupStruct A), IsAbelian gA →
    ∀ (φ : GroupHom gG gA) (g : G), φ.toFun g = gA.one

structure FieldStruct (F : Type u) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

/-- Unital quadratic division Jordan algebra over a field F. -/
structure DivJordanAlg {F : Type u} (fF : FieldStruct F) (J : Type v) where
  zero : J
  one : J
  add : J → J → J
  neg : J → J
  smul : F → J → J
  U : J → J → J
  jinv : J → J
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : J, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : J, add a b = add b a
  zero_add : ∀ a : J, add zero a = a
  add_left_neg : ∀ a : J, add (neg a) a = zero
  smul_add : ∀ (c : F) (a b : J), smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ (c d : F) (a : J), smul (fF.add c d) a = add (smul c a) (smul d a)
  mul_smul : ∀ (c d : F) (a : J), smul (fF.mul c d) a = smul c (smul d a)
  one_smul : ∀ a : J, smul fF.one a = a
  U_add : ∀ b a₁ a₂ : J, U b (add a₁ a₂) = add (U b a₁) (U b a₂)
  U_smul_arg : ∀ (c : F) (b a : J), U b (smul c a) = smul c (U b a)
  U_smul_base : ∀ (c : F) (b a : J), U (smul c b) a = smul (fF.mul c c) (U b a)
  U_one : ∀ a : J, U one a = a
  U_jinv_self : ∀ b : J, b ≠ zero → U b (jinv b) = b
  U_jinv_cancel_left : ∀ b a : J, b ≠ zero → U (jinv b) (U b a) = a
  U_jinv_cancel_right : ∀ b a : J, b ≠ zero → U b (U (jinv b) a) = a
  U_fundamental : ∀ b x a : J, U (U b x) a = U b (U x (U b a))

/-! ## Section 2: Derived Group, Field, and Division Jordan Algebra Lemmas -/

section GroupLemmas
variable {G : Type u} (gG : GroupStruct G)

def gComm (a b : G) : G :=
  gG.mul (gG.mul (gG.mul a b) (gG.inv a)) (gG.inv b)

def gConj (a b : G) : G :=
  gG.mul (gG.mul a b) (gG.inv a)

theorem g_mul_left_cancel {a b c : G} (h : gG.mul a b = gG.mul a c) : b = c := by
  have h1 := congrArg (gG.mul (gG.inv a)) h
  rw [← gG.mul_assoc, ← gG.mul_assoc, gG.mul_left_inv, gG.one_mul, gG.one_mul] at h1
  exact h1

theorem g_mul_right_cancel {a b c : G} (h : gG.mul a c = gG.mul b c) : a = b := by
  have h1 := congrArg (fun x => gG.mul x (gG.inv c)) h
  rw [gG.mul_assoc, gG.mul_assoc, gG.mul_right_inv, gG.mul_one, gG.mul_one] at h1
  exact h1

theorem g_inv_eq_of_mul_eq_one {a b : G} (h : gG.mul a b = gG.one) : gG.inv a = b := by
  apply g_mul_left_cancel gG (a := a)
  rw [gG.mul_right_inv, h]

theorem g_inv_one : gG.inv gG.one = gG.one :=
  g_inv_eq_of_mul_eq_one gG (gG.one_mul gG.one)

theorem g_inv_inv (a : G) : gG.inv (gG.inv a) = a :=
  g_inv_eq_of_mul_eq_one gG (gG.mul_left_inv a)

theorem g_mul_inv_rev (a b : G) : gG.inv (gG.mul a b) = gG.mul (gG.inv b) (gG.inv a) := by
  apply g_inv_eq_of_mul_eq_one gG
  rw [gG.mul_assoc, ← gG.mul_assoc b, gG.mul_right_inv, gG.one_mul, gG.mul_right_inv]

theorem g_conj_one (a : G) : gConj gG a gG.one = gG.one := by
  unfold gConj
  rw [gG.mul_one, gG.mul_right_inv]

theorem g_conj_mul (a b c : G) :
    gConj gG a (gG.mul b c) = gG.mul (gConj gG a b) (gConj gG a c) := by
  unfold gConj
  symm
  rw [gG.mul_assoc (gG.mul a b) (gG.inv a), ← gG.mul_assoc (gG.inv a) (gG.mul a c),
      ← gG.mul_assoc (gG.inv a) a c, gG.mul_left_inv, gG.one_mul,
      ← gG.mul_assoc (gG.mul a b) c (gG.inv a), gG.mul_assoc a b c]

theorem g_conj_inv (a b : G) : gConj gG a (gG.inv b) = gG.inv (gConj gG a b) := by
  symm
  apply g_inv_eq_of_mul_eq_one gG
  rw [← g_conj_mul, gG.mul_right_inv, g_conj_one]

theorem g_conj_compose (a b c : G) :
    gConj gG (gG.mul a b) c = gConj gG a (gConj gG b c) := by
  unfold gConj
  rw [g_mul_inv_rev, gG.mul_assoc a b c, gG.mul_assoc a (gG.mul b c),
      ← gG.mul_assoc (gG.mul b c), ← gG.mul_assoc a]

theorem g_conj_inv_cancel (a b : G) : gConj gG (gG.inv a) (gConj gG a b) = b := by
  rw [← g_conj_compose, gG.mul_left_inv]
  unfold gConj
  rw [gG.one_mul, g_inv_one, gG.mul_one]

theorem g_conj_cancel_inv (a b : G) : gConj gG a (gConj gG (gG.inv a) b) = b := by
  rw [← g_conj_compose, gG.mul_right_inv]
  unfold gConj
  rw [gG.one_mul, g_inv_one, gG.mul_one]

theorem g_conj_comm (g a b : G) :
    gConj gG g (gComm gG a b) = gComm gG (gConj gG g a) (gConj gG g b) := by
  unfold gComm
  rw [g_conj_mul, g_conj_mul, g_conj_mul, g_conj_inv, g_conj_inv]

theorem g_comm_self (a : G) : gComm gG a a = gG.one := by
  unfold gComm
  rw [gG.mul_assoc a a (gG.inv a), gG.mul_right_inv, gG.mul_one, gG.mul_right_inv]

theorem g_comm_eq_mul_conj (a b : G) :
    gComm gG a b = gG.mul (gConj gG a b) (gG.inv b) := rfl

theorem g_comm_mul_right_of_abelian_sub (g u v : G)
    (h1 : gG.mul (gConj gG g v) (gG.inv u) = gG.mul (gG.inv u) (gConj gG g v))
    (h2 : gG.mul (gG.inv v) (gG.inv u) = gG.mul (gG.inv u) (gG.inv v)) :
    gComm gG g (gG.mul u v) = gG.mul (gComm gG g u) (gComm gG g v) := by
  rw [g_comm_eq_mul_conj, g_conj_mul, g_mul_inv_rev]
  rw [g_comm_eq_mul_conj, g_comm_eq_mul_conj]
  rw [gG.mul_assoc (gConj gG g u), ← gG.mul_assoc (gConj gG g v) (gG.inv v) (gG.inv u)]
  rw [gG.mul_assoc (gConj gG g v), h2, ← gG.mul_assoc (gConj gG g v) (gG.inv u) (gG.inv v)]
  rw [h1, gG.mul_assoc (gG.inv u), ← gG.mul_assoc (gConj gG g u)]

theorem g_hom_map_one {H : Type v} (gH : GroupStruct H) (φ : GroupHom gG gH) :
    φ.toFun gG.one = gH.one := by
  apply g_mul_left_cancel gH (a := φ.toFun gG.one)
  rw [← φ.map_mul, gG.one_mul, gH.mul_one]

theorem g_hom_map_inv {H : Type v} (gH : GroupStruct H) (φ : GroupHom gG gH) (a : G) :
    φ.toFun (gG.inv a) = gH.inv (φ.toFun a) := by
  symm
  apply g_inv_eq_of_mul_eq_one gH
  rw [← φ.map_mul, gG.mul_right_inv, g_hom_map_one]

theorem g_hom_map_conj {H : Type v} (gH : GroupStruct H) (φ : GroupHom gG gH) (a b : G) :
    φ.toFun (gConj gG a b) = gConj gH (φ.toFun a) (φ.toFun b) := by
  unfold gConj
  rw [φ.map_mul, φ.map_mul, g_hom_map_inv]

theorem g_hom_map_comm {H : Type v} (gH : GroupStruct H) (φ : GroupHom gG gH) (a b : G) :
    φ.toFun (gComm gG a b) = gComm gH (φ.toFun a) (φ.toFun b) := by
  unfold gComm
  rw [φ.map_mul, φ.map_mul, φ.map_mul, g_hom_map_inv, g_hom_map_inv]

end GroupLemmas

section FieldLemmas
variable {F : Type u} (fF : FieldStruct F)

def fSub (a b : F) : F := fF.add a (fF.neg b)
def fSq (a : F) : F := fF.mul a a
def fPow4 (a : F) : F := fSq fF (fSq fF a)
def fPow8 (a : F) : F := fSq fF (fPow4 fF a)

theorem f_add_zero (a : F) : fF.add a fF.zero = a := by
  rw [fF.add_comm, fF.zero_add]

theorem f_add_right_neg (a : F) : fF.add a (fF.neg a) = fF.zero := by
  rw [fF.add_comm, fF.add_left_neg]

theorem f_add_left_cancel {a b c : F} (h : fF.add a b = fF.add a c) : b = c := by
  have h1 := congrArg (fF.add (fF.neg a)) h
  rw [← fF.add_assoc, ← fF.add_assoc, fF.add_left_neg, fF.zero_add, fF.zero_add] at h1
  exact h1

theorem f_neg_eq_of_add_eq_zero {a b : F} (h : fF.add a b = fF.zero) : fF.neg a = b := by
  apply f_add_left_cancel fF (a := a)
  rw [f_add_right_neg, h]

theorem f_neg_zero : fF.neg fF.zero = fF.zero :=
  f_neg_eq_of_add_eq_zero fF (fF.zero_add fF.zero)

theorem f_neg_neg (a : F) : fF.neg (fF.neg a) = a :=
  f_neg_eq_of_add_eq_zero fF (fF.add_left_neg a)

theorem f_mul_one (a : F) : fF.mul a fF.one = a := by
  rw [fF.mul_comm, fF.one_mul]

theorem f_right_distrib (a b c : F) :
    fF.mul (fF.add a b) c = fF.add (fF.mul a c) (fF.mul b c) := by
  rw [fF.mul_comm, fF.left_distrib, fF.mul_comm c a, fF.mul_comm c b]

theorem f_mul_zero (a : F) : fF.mul a fF.zero = fF.zero := by
  apply f_add_left_cancel fF (a := fF.mul a fF.zero)
  rw [← fF.left_distrib, fF.zero_add, f_add_zero]

theorem f_zero_mul (a : F) : fF.mul fF.zero a = fF.zero := by
  rw [fF.mul_comm, f_mul_zero]

theorem f_mul_neg (a b : F) : fF.mul a (fF.neg b) = fF.neg (fF.mul a b) := by
  symm
  apply f_neg_eq_of_add_eq_zero fF
  rw [← fF.left_distrib, f_add_right_neg, f_mul_zero]

theorem f_neg_mul (a b : F) : fF.mul (fF.neg a) b = fF.neg (fF.mul a b) := by
  rw [fF.mul_comm, f_mul_neg, fF.mul_comm]

theorem f_neg_one_mul (a : F) : fF.mul (fF.neg fF.one) a = fF.neg a := by
  rw [f_neg_mul, fF.one_mul]

theorem f_inv_mul_cancel {a : F} (ha : a ≠ fF.zero) : fF.mul (fF.inv a) a = fF.one := by
  rw [fF.mul_comm, fF.mul_inv_cancel a ha]

theorem f_mul_ne_zero {a b : F} (ha : a ≠ fF.zero) (hb : b ≠ fF.zero) :
    fF.mul a b ≠ fF.zero := by
  intro h
  have h1 := congrArg (fun x => fF.mul (fF.inv a) x) h
  rw [← fF.mul_assoc, f_inv_mul_cancel fF ha, fF.one_mul, f_mul_zero] at h1
  exact hb h1

theorem f_inv_ne_zero {a : F} (ha : a ≠ fF.zero) : fF.inv a ≠ fF.zero := by
  intro h
  have h1 := fF.mul_inv_cancel a ha
  rw [h, f_mul_zero] at h1
  exact fF.zero_ne_one h1

theorem f_inv_mul {a b : F} (ha : a ≠ fF.zero) (hb : b ≠ fF.zero) :
    fF.inv (fF.mul a b) = fF.mul (fF.inv a) (fF.inv b) := by
  have hab := f_mul_ne_zero fF ha hb
  have h1 : fF.mul (fF.mul a b) (fF.inv (fF.mul a b)) =
            fF.mul (fF.mul a b) (fF.mul (fF.inv a) (fF.inv b)) := by
    rw [fF.mul_inv_cancel _ hab]
    rw [fF.mul_assoc a b, ← fF.mul_assoc b (fF.inv a), fF.mul_comm b (fF.inv a)]
    rw [fF.mul_assoc (fF.inv a) b, fF.mul_inv_cancel b hb, f_mul_one]
    rw [fF.mul_inv_cancel a ha]
  have h2 := congrArg (fF.mul (fF.inv (fF.mul a b))) h1
  rw [← fF.mul_assoc (fF.inv (fF.mul a b)) (fF.mul a b),
      ← fF.mul_assoc (fF.inv (fF.mul a b)) (fF.mul a b),
      f_inv_mul_cancel fF hab, fF.one_mul, fF.one_mul] at h2
  exact h2

theorem f_sub_eq_zero_iff (a b : F) : fSub fF a b = fF.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := f_neg_eq_of_add_eq_zero fF h
    have h2 := congrArg fF.neg h1
    rw [f_neg_neg, f_neg_neg] at h2
    exact h2
  · intro h
    rw [h]
    exact f_add_right_neg fF b

theorem f_sub_ne_zero {a b : F} (h : a ≠ b) : fSub fF a b ≠ fF.zero := by
  intro h0
  exact h ((f_sub_eq_zero_iff fF a b).mp h0)

theorem f_add_ne_zero_of_ne_neg {a b : F} (h : a ≠ fF.neg b) : fF.add a b ≠ fF.zero := by
  intro h0
  have h1 := f_neg_eq_of_add_eq_zero fF h0
  have h2 := congrArg fF.neg h1
  rw [f_neg_neg] at h2
  exact h h2

end FieldLemmas

section JordanLemmas
variable {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)

theorem j_add_zero (a : J) : jJ.add a jJ.zero = a := by
  rw [jJ.add_comm, jJ.zero_add]

theorem j_add_right_neg (a : J) : jJ.add a (jJ.neg a) = jJ.zero := by
  rw [jJ.add_comm, jJ.add_left_neg]

theorem j_add_left_cancel {a b c : J} (h : jJ.add a b = jJ.add a c) : b = c := by
  have h1 := congrArg (jJ.add (jJ.neg a)) h
  rw [← jJ.add_assoc, ← jJ.add_assoc, jJ.add_left_neg, jJ.zero_add, jJ.zero_add] at h1
  exact h1

theorem j_neg_eq_of_add_eq_zero {a b : J} (h : jJ.add a b = jJ.zero) : jJ.neg a = b := by
  apply j_add_left_cancel fF jJ (a := a)
  rw [j_add_right_neg, h]

theorem j_neg_zero : jJ.neg jJ.zero = jJ.zero :=
  j_neg_eq_of_add_eq_zero fF jJ (jJ.zero_add jJ.zero)

theorem j_neg_neg (a : J) : jJ.neg (jJ.neg a) = a :=
  j_neg_eq_of_add_eq_zero fF jJ (jJ.add_left_neg a)

theorem j_zero_smul (a : J) : jJ.smul fF.zero a = jJ.zero := by
  apply j_add_left_cancel fF jJ (a := jJ.smul fF.zero a)
  rw [← jJ.add_smul, fF.zero_add, j_add_zero]

theorem j_smul_zero (c : F) : jJ.smul c jJ.zero = jJ.zero := by
  apply j_add_left_cancel fF jJ (a := jJ.smul c jJ.zero)
  rw [← jJ.smul_add, jJ.zero_add, j_add_zero]

theorem j_neg_one_smul (a : J) : jJ.smul (fF.neg fF.one) a = jJ.neg a := by
  symm
  apply j_neg_eq_of_add_eq_zero fF jJ
  have h1 : jJ.add a (jJ.smul (fF.neg fF.one) a) =
            jJ.add (jJ.smul fF.one a) (jJ.smul (fF.neg fF.one) a) := by
    rw [jJ.one_smul]
  rw [h1, ← jJ.add_smul, f_add_right_neg, j_zero_smul]

theorem j_neg_smul (c : F) (a : J) : jJ.smul (fF.neg c) a = jJ.neg (jJ.smul c a) := by
  rw [← f_neg_one_mul fF c, jJ.mul_smul, j_neg_one_smul]

theorem j_smul_neg (c : F) (a : J) : jJ.smul c (jJ.neg a) = jJ.neg (jJ.smul c a) := by
  rw [← j_neg_one_smul fF jJ a, ← jJ.mul_smul, fF.mul_comm, jJ.mul_smul, j_neg_one_smul]

theorem j_smul_ne_zero {c : F} {a : J} (hc : c ≠ fF.zero) (ha : a ≠ jJ.zero) :
    jJ.smul c a ≠ jJ.zero := by
  intro h
  have h1 := congrArg (jJ.smul (fF.inv c)) h
  rw [← jJ.mul_smul, f_inv_mul_cancel fF hc, jJ.one_smul, j_smul_zero] at h1
  exact ha h1

theorem j_U_zero_arg (b : J) : jJ.U b jJ.zero = jJ.zero := by
  apply j_add_left_cancel fF jJ (a := jJ.U b jJ.zero)
  rw [← jJ.U_add, jJ.zero_add, j_add_zero]

theorem j_U_neg_arg (b a : J) : jJ.U b (jJ.neg a) = jJ.neg (jJ.U b a) := by
  rw [← j_neg_one_smul fF jJ a, jJ.U_smul_arg, j_neg_one_smul]

theorem j_U_neg_base (b a : J) : jJ.U (jJ.neg b) a = jJ.U b a := by
  rw [← j_neg_one_smul fF jJ b, jJ.U_smul_base]
  have h1 : fF.mul (fF.neg fF.one) (fF.neg fF.one) = fF.one := by
    rw [f_neg_one_mul, f_neg_neg]
  rw [h1, jJ.one_smul]

theorem j_U_smul_one (c : F) (a : J) :
    jJ.U (jJ.smul c jJ.one) a = jJ.smul (fF.mul c c) a := by
  rw [jJ.U_smul_base, jJ.U_one]

theorem j_U_injective {b a₁ a₂ : J} (hb : b ≠ jJ.zero) (h : jJ.U b a₁ = jJ.U b a₂) :
    a₁ = a₂ := by
  have h1 := congrArg (jJ.U (jJ.jinv b)) h
  rw [jJ.U_jinv_cancel_left b a₁ hb, jJ.U_jinv_cancel_left b a₂ hb] at h1
  exact h1

theorem j_U_ne_zero {b x : J} (hb : b ≠ jJ.zero) (hx : x ≠ jJ.zero) :
    jJ.U b x ≠ jJ.zero := by
  intro h
  apply hx
  apply j_U_injective fF jJ hb
  rw [h, j_U_zero_arg]

theorem j_jinv_ne_zero {b : J} (hb : b ≠ jJ.zero) : jJ.jinv b ≠ jJ.zero := by
  intro h
  apply hb
  have h1 := jJ.U_jinv_self b hb
  rw [h, j_U_zero_arg] at h1
  exact h1.symm

theorem j_neg_ne_zero {b : J} (hb : b ≠ jJ.zero) : jJ.neg b ≠ jJ.zero := by
  intro h
  apply hb
  have h1 := congrArg jJ.neg h
  rw [j_neg_neg, j_neg_zero] at h1
  exact h1

theorem j_jinv_neg {b : J} (hb : b ≠ jJ.zero) :
    jJ.jinv (jJ.neg b) = jJ.neg (jJ.jinv b) := by
  have hnb := j_neg_ne_zero fF jJ hb
  apply j_U_injective fF jJ hnb
  rw [jJ.U_jinv_self _ hnb, j_U_neg_base, j_U_neg_arg, jJ.U_jinv_self b hb]

theorem j_jinv_smul_one {c : F} (hc : c ≠ fF.zero) :
    jJ.jinv (jJ.smul c jJ.one) = jJ.smul (fF.inv c) jJ.one := by
  have hc1 : jJ.smul c jJ.one ≠ jJ.zero :=
    j_smul_ne_zero fF jJ hc (fun h => jJ.zero_ne_one h.symm)
  apply j_U_injective fF jJ hc1
  rw [jJ.U_jinv_self _ hc1, j_U_smul_one, ← jJ.mul_smul, fF.mul_assoc,
      fF.mul_inv_cancel c hc, f_mul_one]

theorem j_jinv_U {b x : J} (hb : b ≠ jJ.zero) (hx : x ≠ jJ.zero) :
    jJ.jinv (jJ.U b x) = jJ.U (jJ.jinv b) (jJ.jinv x) := by
  have hbx := j_U_ne_zero fF jJ hb hx
  apply j_U_injective fF jJ hbx
  rw [jJ.U_jinv_self _ hbx, jJ.U_fundamental,
      jJ.U_jinv_cancel_right b _ hb, jJ.U_jinv_self x hx]

theorem j_jinv_one : jJ.jinv jJ.one = jJ.one := by
  have h1 : jJ.one ≠ jJ.zero := fun h => jJ.zero_ne_one h.symm
  apply j_U_injective fF jJ h1
  rw [jJ.U_jinv_self _ h1, jJ.U_one]

end JordanLemmas

/-! ## Section 3: First-Principles Construction of the Rank-One Steinberg Group `St(J)` -/

section StConstruction
variable {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)

inductive StWord (J : Type v) where
  | one : StWord J
  | xp : J → StWord J
  | xm : J → StWord J
  | inv : StWord J → StWord J
  | mul : StWord J → StWord J → StWord J

def wWord (b : J) : StWord J :=
  StWord.mul (StWord.mul (StWord.xm (jJ.jinv b)) (StWord.xp b)) (StWord.xm (jJ.jinv b))

inductive StRel : StWord J → StWord J → Prop where
  | refl (w : StWord J) : StRel w w
  | symm {w₁ w₂ : StWord J} : StRel w₁ w₂ → StRel w₂ w₁
  | trans {w₁ w₂ w₃ : StWord J} : StRel w₁ w₂ → StRel w₂ w₃ → StRel w₁ w₃
  | mul_congr {a₁ a₂ b₁ b₂ : StWord J} :
      StRel a₁ a₂ → StRel b₁ b₂ → StRel (StWord.mul a₁ b₁) (StWord.mul a₂ b₂)
  | inv_congr {a₁ a₂ : StWord J} :
      StRel a₁ a₂ → StRel (StWord.inv a₁) (StWord.inv a₂)
  | mul_assoc (a b c : StWord J) :
      StRel (StWord.mul (StWord.mul a b) c) (StWord.mul a (StWord.mul b c))
  | one_mul (a : StWord J) : StRel (StWord.mul StWord.one a) a
  | mul_one (a : StWord J) : StRel (StWord.mul a StWord.one) a
  | mul_left_inv (a : StWord J) : StRel (StWord.mul (StWord.inv a) a) StWord.one
  | mul_right_inv (a : StWord J) : StRel (StWord.mul a (StWord.inv a)) StWord.one
  | xp_add (a b : J) : StRel (StWord.xp (jJ.add a b)) (StWord.mul (StWord.xp a) (StWord.xp b))
  | xm_add (a b : J) : StRel (StWord.xm (jJ.add a b)) (StWord.mul (StWord.xm a) (StWord.xm b))
  | w_conj (b a : J) (hb : b ≠ jJ.zero) :
      StRel (StWord.mul (StWord.mul (wWord fF jJ b) (StWord.xm a)) (StWord.inv (wWord fF jJ b)))
            (StWord.xp (jJ.U b a))

def St : Type v := Quot (StRel fF jJ)

def St.mk (w : StWord J) : St fF jJ := Quot.mk (StRel fF jJ) w

def St.one : St fF jJ := St.mk fF jJ StWord.one

def St.mul : St fF jJ → St fF jJ → St fF jJ :=
  Quot.lift
    (fun w₁ => Quot.lift
      (fun w₂ => St.mk fF jJ (StWord.mul w₁ w₂))
      (fun _ _ h => Quot.sound (StRel.mul_congr (StRel.refl w₁) h)))
    (fun _ _ h => funext fun q => Quot.inductionOn q fun w₂ =>
      Quot.sound (StRel.mul_congr h (StRel.refl w₂)))

def St.inv : St fF jJ → St fF jJ :=
  Quot.lift
    (fun w => St.mk fF jJ (StWord.inv w))
    (fun _ _ h => Quot.sound (StRel.inv_congr h))

def St.groupStruct : GroupStruct (St fF jJ) where
  one := St.one fF jJ
  mul := St.mul fF jJ
  inv := St.inv fF jJ
  mul_assoc := fun a b c => by
    refine Quot.inductionOn a (fun wa => Quot.inductionOn b (fun wb => Quot.inductionOn c (fun wc => ?_)))
    exact Quot.sound (StRel.mul_assoc wa wb wc)
  one_mul := fun a => by
    refine Quot.inductionOn a (fun wa => ?_)
    exact Quot.sound (StRel.one_mul wa)
  mul_one := fun a => by
    refine Quot.inductionOn a (fun wa => ?_)
    exact Quot.sound (StRel.mul_one wa)
  mul_left_inv := fun a => by
    refine Quot.inductionOn a (fun wa => ?_)
    exact Quot.sound (StRel.mul_left_inv wa)
  mul_right_inv := fun a => by
    refine Quot.inductionOn a (fun wa => ?_)
    exact Quot.sound (StRel.mul_right_inv wa)

def xp (a : J) : St fF jJ := St.mk fF jJ (StWord.xp a)
def xm (a : J) : St fF jJ := St.mk fF jJ (StWord.xm a)

def wb (b : J) : St fF jJ :=
  (St.groupStruct fF jJ).mul
    ((St.groupStruct fF jJ).mul (xm fF jJ (jJ.jinv b)) (xp fF jJ b))
    (xm fF jJ (jJ.jinv b))

theorem xp_add (a b : J) :
    xp fF jJ (jJ.add a b) = (St.groupStruct fF jJ).mul (xp fF jJ a) (xp fF jJ b) :=
  Quot.sound (StRel.xp_add a b)

theorem xm_add (a b : J) :
    xm fF jJ (jJ.add a b) = (St.groupStruct fF jJ).mul (xm fF jJ a) (xm fF jJ b) :=
  Quot.sound (StRel.xm_add a b)

theorem wb_conj_xm (b a : J) (hb : b ≠ jJ.zero) :
    gConj (St.groupStruct fF jJ) (wb fF jJ b) (xm fF jJ a) = xp fF jJ (jJ.U b a) :=
  Quot.sound (StRel.w_conj b a hb)

/-- Universal property of St(J): any pair of additive maps into a group H satisfying (R2)
    induces a group homomorphism St(J) → H. -/
def StWord.eval {H : Type w} (gH : GroupStruct H) (fp fm : J → H) : StWord J → H
  | StWord.one => gH.one
  | StWord.xp a => fp a
  | StWord.xm a => fm a
  | StWord.inv w => gH.inv (StWord.eval gH fp fm w)
  | StWord.mul w₁ w₂ => gH.mul (StWord.eval gH fp fm w₁) (StWord.eval gH fp fm w₂)

def St.lift {H : Type w} (gH : GroupStruct H) (fp fm : J → H)
    (hfp : ∀ a b : J, fp (jJ.add a b) = gH.mul (fp a) (fp b))
    (hfm : ∀ a b : J, fm (jJ.add a b) = gH.mul (fm a) (fm b))
    (hw : ∀ (b a : J), b ≠ jJ.zero →
      gConj gH (gH.mul (gH.mul (fm (jJ.jinv b)) (fp b)) (fm (jJ.jinv b))) (fm a) =
        fp (jJ.U b a)) :
    GroupHom (St.groupStruct fF jJ) gH where
  toFun := Quot.lift (StWord.eval gH fp fm) (by
    intro w₁ w₂ hrel
    induction hrel with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | mul_congr _ _ ih₁ ih₂ => simp only [StWord.eval, ih₁, ih₂]
    | inv_congr _ ih => simp only [StWord.eval, ih]
    | mul_assoc a b c => exact gH.mul_assoc _ _ _
    | one_mul a => exact gH.one_mul _
    | mul_one a => exact gH.mul_one _
    | mul_left_inv a => exact gH.mul_left_inv _
    | mul_right_inv a => exact gH.mul_right_inv _
    | xp_add a b => exact hfp a b
    | xm_add a b => exact hfm a b
    | w_conj b a hb => exact hw b a hb)
  map_mul := fun x y => by
    refine Quot.inductionOn x (fun wx => Quot.inductionOn y (fun wy => rfl))

theorem St.hom_ext {H : Type w} (gH : GroupStruct H)
    (φ₁ φ₂ : GroupHom (St.groupStruct fF jJ) gH)
    (hp : ∀ a : J, φ₁.toFun (xp fF jJ a) = φ₂.toFun (xp fF jJ a))
    (hm : ∀ a : J, φ₁.toFun (xm fF jJ a) = φ₂.toFun (xm fF jJ a)) :
    ∀ g : St fF jJ, φ₁.toFun g = φ₂.toFun g := by
  intro g
  refine Quot.inductionOn g (fun w => ?_)
  induction w with
  | one => exact (g_hom_map_one _ gH φ₁).trans (g_hom_map_one _ gH φ₂).symm
  | xp a => exact hp a
  | xm a => exact hm a
  | inv w ih =>
    change φ₁.toFun (St.mk fF jJ w) = φ₂.toFun (St.mk fF jJ w) at ih
    change φ₁.toFun ((St.groupStruct fF jJ).inv (St.mk fF jJ w)) =
           φ₂.toFun ((St.groupStruct fF jJ).inv (St.mk fF jJ w))
    rw [g_hom_map_inv (St.groupStruct fF jJ) gH φ₁, g_hom_map_inv (St.groupStruct fF jJ) gH φ₂, ih]
  | mul w₁ w₂ ih₁ ih₂ =>
    change φ₁.toFun (St.mk fF jJ w₁) = φ₂.toFun (St.mk fF jJ w₁) at ih₁
    change φ₁.toFun (St.mk fF jJ w₂) = φ₂.toFun (St.mk fF jJ w₂) at ih₂
    change φ₁.toFun ((St.groupStruct fF jJ).mul (St.mk fF jJ w₁) (St.mk fF jJ w₂)) =
           φ₂.toFun ((St.groupStruct fF jJ).mul (St.mk fF jJ w₁) (St.mk fF jJ w₂))
    rw [φ₁.map_mul, φ₂.map_mul, ih₁, ih₂]

theorem St.central_of_comm_gens {z : St fF jJ}
    (hp : ∀ a : J, (St.groupStruct fF jJ).mul z (xp fF jJ a) =
                   (St.groupStruct fF jJ).mul (xp fF jJ a) z)
    (hm : ∀ a : J, (St.groupStruct fF jJ).mul z (xm fF jJ a) =
                   (St.groupStruct fF jJ).mul (xm fF jJ a) z) :
    IsCentral (St.groupStruct fF jJ) z := by
  let gS := St.groupStruct fF jJ
  let φ₁ : GroupHom gS gS := {
    toFun := fun g => gConj gS z g
    map_mul := fun a b => g_conj_mul gS z a b
  }
  let φ₂ : GroupHom gS gS := {
    toFun := fun g => g
    map_mul := fun _ _ => rfl
  }
  have heq : ∀ g, φ₁.toFun g = φ₂.toFun g := by
    apply St.hom_ext fF jJ gS φ₁ φ₂
    · intro a
      show gConj gS z (xp fF jJ a) = xp fF jJ a
      unfold gConj
      rw [hp a, gS.mul_assoc, gS.mul_right_inv, gS.mul_one]
    · intro a
      show gConj gS z (xm fF jJ a) = xm fF jJ a
      unfold gConj
      rw [hm a, gS.mul_assoc, gS.mul_right_inv, gS.mul_one]
  intro g
  have h1 : gConj gS z g = g := heq g
  have h2 := congrArg (fun x => gS.mul x z) h1
  unfold gConj at h2
  rw [gS.mul_assoc, gS.mul_left_inv, gS.mul_one] at h2
  exact h2

end StConstruction

/-! ## Section 4: Structural Identities in `St(J)` and Perfection -/

section StIdentities
variable {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)

theorem xp_zero : xp fF jJ jJ.zero = (St.groupStruct fF jJ).one := by
  let gS := St.groupStruct fF jJ
  apply g_mul_left_cancel gS (a := xp fF jJ jJ.zero)
  rw [← xp_add, jJ.zero_add, gS.mul_one]

theorem xm_zero : xm fF jJ jJ.zero = (St.groupStruct fF jJ).one := by
  let gS := St.groupStruct fF jJ
  apply g_mul_left_cancel gS (a := xm fF jJ jJ.zero)
  rw [← xm_add, jJ.zero_add, gS.mul_one]

theorem xp_neg (a : J) : xp fF jJ (jJ.neg a) = (St.groupStruct fF jJ).inv (xp fF jJ a) := by
  let gS := St.groupStruct fF jJ
  symm
  apply g_inv_eq_of_mul_eq_one gS
  rw [← xp_add, j_add_right_neg, xp_zero]

theorem xm_neg (a : J) : xm fF jJ (jJ.neg a) = (St.groupStruct fF jJ).inv (xm fF jJ a) := by
  let gS := St.groupStruct fF jJ
  symm
  apply g_inv_eq_of_mul_eq_one gS
  rw [← xm_add, j_add_right_neg, xm_zero]

theorem xp_comm (a b : J) :
    (St.groupStruct fF jJ).mul (xp fF jJ a) (xp fF jJ b) =
    (St.groupStruct fF jJ).mul (xp fF jJ b) (xp fF jJ a) := by
  rw [← xp_add, ← xp_add, jJ.add_comm]

theorem wb_inv (b : J) (hb : b ≠ jJ.zero) :
    (St.groupStruct fF jJ).inv (wb fF jJ b) = wb fF jJ (jJ.neg b) := by
  let gS := St.groupStruct fF jJ
  unfold wb
  rw [g_mul_inv_rev gS, g_mul_inv_rev gS, ← gS.mul_assoc]
  rw [← xm_neg, ← xp_neg, j_jinv_neg fF jJ hb]

theorem wb_conj_xp (b a : J) (hb : b ≠ jJ.zero) :
    gConj (St.groupStruct fF jJ) (wb fF jJ b) (xp fF jJ a) = xm fF jJ (jJ.U (jJ.jinv b) a) := by
  let gS := St.groupStruct fF jJ
  have hnb := j_neg_ne_zero fF jJ hb
  have h1 := wb_conj_xm fF jJ (jJ.neg b) (jJ.U (jJ.jinv b) a) hnb
  rw [j_U_neg_base fF jJ, jJ.U_jinv_cancel_right b a hb, ← wb_inv fF jJ b hb] at h1
  have h2 := congrArg (gConj gS (wb fF jJ b)) h1
  rw [g_conj_cancel_inv gS] at h2
  exact h2.symm

def w1 : St fF jJ := wb fF jJ jJ.one

theorem w1_conj_xm (a : J) :
    gConj (St.groupStruct fF jJ) (w1 fF jJ) (xm fF jJ a) = xp fF jJ a := by
  have h1 : jJ.one ≠ jJ.zero := fun h => jJ.zero_ne_one h.symm
  have h := wb_conj_xm fF jJ jJ.one a h1
  rw [jJ.U_one] at h
  exact h

theorem w1_inv_conj_xp (a : J) :
    gConj (St.groupStruct fF jJ) ((St.groupStruct fF jJ).inv (w1 fF jJ)) (xp fF jJ a) = xm fF jJ a := by
  let gS := St.groupStruct fF jJ
  have h := congrArg (gConj gS (gS.inv (w1 fF jJ))) (w1_conj_xm fF jJ a)
  rw [g_conj_inv_cancel gS] at h
  exact h.symm

theorem w1_inv_conj_xm (a : J) :
    gConj (St.groupStruct fF jJ) ((St.groupStruct fF jJ).inv (w1 fF jJ)) (xm fF jJ a) = xp fF jJ a := by
  have h1 : jJ.one ≠ jJ.zero := fun h => jJ.zero_ne_one h.symm
  have hn1 := j_neg_ne_zero fF jJ h1
  have h := wb_conj_xm fF jJ (jJ.neg jJ.one) a hn1
  rw [j_U_neg_base fF jJ, jJ.U_one, ← wb_inv fF jJ jJ.one h1] at h
  exact h

def hb (b : J) : St fF jJ :=
  (St.groupStruct fF jJ).mul (wb fF jJ b) ((St.groupStruct fF jJ).inv (w1 fF jJ))

theorem hb_conj_xp (b a : J) (hbnz : b ≠ jJ.zero) :
    gConj (St.groupStruct fF jJ) (hb fF jJ b) (xp fF jJ a) = xp fF jJ (jJ.U b a) := by
  let gS := St.groupStruct fF jJ
  unfold hb
  rw [g_conj_compose gS, w1_inv_conj_xp, wb_conj_xm fF jJ b a hbnz]

theorem hb_conj_xm (b a : J) (hbnz : b ≠ jJ.zero) :
    gConj (St.groupStruct fF jJ) (hb fF jJ b) (xm fF jJ a) = xm fF jJ (jJ.U (jJ.jinv b) a) := by
  let gS := St.groupStruct fF jJ
  unfold hb
  rw [g_conj_compose gS, w1_inv_conj_xm, wb_conj_xp fF jJ b a hbnz]

theorem hb_conj_wb (b x : J) (hbnz : b ≠ jJ.zero) (hxnz : x ≠ jJ.zero) :
    gConj (St.groupStruct fF jJ) (hb fF jJ b) (wb fF jJ x) = wb fF jJ (jJ.U b x) := by
  let gS := St.groupStruct fF jJ
  unfold wb
  rw [g_conj_mul gS, g_conj_mul gS]
  rw [hb_conj_xm fF jJ b (jJ.jinv x) hbnz]
  rw [hb_conj_xp fF jJ b x hbnz]
  rw [j_jinv_U fF jJ hbnz hxnz]

/-- Key commutator centrality lemma: for any b ≠ 0 and central scalar c ≠ 0,
    the commutator [h_b, h_{c·1}] lies in the center of St(J). -/
theorem comm_hb_hc_central (b : J) (hbnz : b ≠ jJ.zero) (c : F) (hcnz : c ≠ fF.zero) :
    IsCentral (St.groupStruct fF jJ) (gComm (St.groupStruct fF jJ) (hb fF jJ b) (hb fF jJ (jJ.smul c jJ.one))) := by
  let gS := St.groupStruct fF jJ
  have h1nz : jJ.one ≠ jJ.zero := fun h => jJ.zero_ne_one h.symm
  have hc1nz : jJ.smul c jJ.one ≠ jJ.zero := j_smul_ne_zero fF jJ hcnz h1nz
  have hb1nz : jJ.U b jJ.one ≠ jJ.zero := j_U_ne_zero fF jJ hbnz h1nz
  have hbc1nz : jJ.U b (jJ.smul c jJ.one) ≠ jJ.zero := j_U_ne_zero fF jJ hbnz hc1nz
  have hbc1_eq : jJ.U b (jJ.smul c jJ.one) = jJ.smul c (jJ.U b jJ.one) :=
    jJ.U_smul_arg c b jJ.one
  -- Compute how conj (h_b h_c h_b⁻¹) acts on xp a and xm a, and compare with h_c.
  have hconj_hc : gConj gS (hb fF jJ b) (hb fF jJ (jJ.smul c jJ.one)) =
      gS.mul (wb fF jJ (jJ.U b (jJ.smul c jJ.one))) (gS.inv (wb fF jJ (jJ.U b jJ.one))) := by
    change gConj gS (hb fF jJ b) (gS.mul (wb fF jJ (jJ.smul c jJ.one)) (gS.inv (w1 fF jJ))) = _
    rw [g_conj_mul gS, g_conj_inv gS]
    rw [hb_conj_wb fF jJ b (jJ.smul c jJ.one) hbnz hc1nz]
    unfold w1
    rw [hb_conj_wb fF jJ b jJ.one hbnz h1nz]
  have hU_cancel : ∀ a : J,
      jJ.U (jJ.U b (jJ.smul c jJ.one)) (jJ.U (jJ.jinv (jJ.U b jJ.one)) a) =
        jJ.smul (fF.mul c c) a := by
    intro a
    rw [hbc1_eq, jJ.U_smul_base, jJ.U_jinv_cancel_right (jJ.U b jJ.one) a hb1nz]
  have hU_inv_cancel : ∀ a : J,
      jJ.U (jJ.jinv (jJ.U b (jJ.smul c jJ.one))) (jJ.U (jJ.U b jJ.one) a) =
        jJ.smul (fF.mul (fF.inv c) (fF.inv c)) a := by
    intro a
    have hinv1 : jJ.U (jJ.jinv b) jJ.one = jJ.jinv (jJ.U b jJ.one) := by
      rw [j_jinv_U fF jJ hbnz h1nz, j_jinv_one fF jJ]
    rw [j_jinv_U fF jJ hbnz hc1nz, j_jinv_smul_one fF jJ hcnz,
        jJ.U_smul_arg, jJ.U_smul_base, hinv1,
        jJ.U_jinv_cancel_left (jJ.U b jJ.one) a hb1nz]
  -- Helper: conjugation by z = [h_b, h_c] = (h_b h_c h_b⁻¹) h_c⁻¹ fixes xp a and xm a
  have hconj_z_xp : ∀ a : J,
      gConj gS (gComm gS (hb fF jJ b) (hb fF jJ (jJ.smul c jJ.one))) (xp fF jJ a) = xp fF jJ a := by
    intro a
    rw [g_comm_eq_mul_conj gS, g_conj_compose gS, hconj_hc]
    -- First compute gConj gS (gS.inv (hb c)) (xp a)
    have hinv_hc_xp : gConj gS (gS.inv (hb fF jJ (jJ.smul c jJ.one))) (xp fF jJ a) =
        xp fF jJ (jJ.smul (fF.mul (fF.inv c) (fF.inv c)) a) := by
      have h1 := hb_conj_xp fF jJ (jJ.smul c jJ.one) (jJ.smul (fF.mul (fF.inv c) (fF.inv c)) a) hc1nz
      rw [j_U_smul_one, ← jJ.mul_smul] at h1
      have hcc : fF.mul (fF.mul c c) (fF.mul (fF.inv c) (fF.inv c)) = fF.one := by
        rw [fF.mul_assoc c c, ← fF.mul_assoc c (fF.inv c), fF.mul_inv_cancel c hcnz,
            fF.one_mul, fF.mul_inv_cancel c hcnz]
      rw [hcc, jJ.one_smul] at h1
      have h2 := congrArg (gConj gS (gS.inv (hb fF jJ (jJ.smul c jJ.one)))) h1
      rw [g_conj_inv_cancel gS] at h2
      exact h2.symm
    rw [hinv_hc_xp, g_conj_compose gS]
    -- Compute gConj gS (gS.inv (wb (U b 1))) (xp ...)
    have hinv_wb_xp : ∀ u : J,
        gConj gS (gS.inv (wb fF jJ (jJ.U b jJ.one))) (xp fF jJ u) =
          xm fF jJ (jJ.U (jJ.jinv (jJ.U b jJ.one)) u) := by
      intro u
      have h1 := wb_conj_xm fF jJ (jJ.U b jJ.one) (jJ.U (jJ.jinv (jJ.U b jJ.one)) u) hb1nz
      rw [jJ.U_jinv_cancel_right _ u hb1nz] at h1
      have h2 := congrArg (gConj gS (gS.inv (wb fF jJ (jJ.U b jJ.one)))) h1
      rw [g_conj_inv_cancel gS] at h2
      exact h2.symm
    rw [hinv_wb_xp, wb_conj_xm fF jJ _ _ hbc1nz, hU_cancel, ← jJ.mul_smul]
    have hcc : fF.mul (fF.mul c c) (fF.mul (fF.inv c) (fF.inv c)) = fF.one := by
      rw [fF.mul_assoc c c, ← fF.mul_assoc c (fF.inv c), fF.mul_inv_cancel c hcnz,
          fF.one_mul, fF.mul_inv_cancel c hcnz]
    rw [hcc, jJ.one_smul]
  have hconj_z_xm : ∀ a : J,
      gConj gS (gComm gS (hb fF jJ b) (hb fF jJ (jJ.smul c jJ.one))) (xm fF jJ a) = xm fF jJ a := by
    intro a
    rw [g_comm_eq_mul_conj gS, g_conj_compose gS, hconj_hc]
    have hinv_hc_xm : gConj gS (gS.inv (hb fF jJ (jJ.smul c jJ.one))) (xm fF jJ a) =
        xm fF jJ (jJ.smul (fF.mul c c) a) := by
      have h1 := hb_conj_xm fF jJ (jJ.smul c jJ.one) (jJ.smul (fF.mul c c) a) hc1nz
      rw [j_jinv_smul_one fF jJ hcnz, j_U_smul_one, ← jJ.mul_smul] at h1
      have hcc : fF.mul (fF.mul (fF.inv c) (fF.inv c)) (fF.mul c c) = fF.one := by
        rw [fF.mul_assoc, ← fF.mul_assoc (fF.inv c) c c, f_inv_mul_cancel fF hcnz,
            fF.one_mul, f_inv_mul_cancel fF hcnz]
      rw [hcc, jJ.one_smul] at h1
      have h2 := congrArg (gConj gS (gS.inv (hb fF jJ (jJ.smul c jJ.one)))) h1
      rw [g_conj_inv_cancel gS] at h2
      exact h2.symm
    rw [hinv_hc_xm, g_conj_compose gS]
    have hinv_wb_xm : ∀ u : J,
        gConj gS (gS.inv (wb fF jJ (jJ.U b jJ.one))) (xm fF jJ u) =
          xp fF jJ (jJ.U (jJ.U b jJ.one) u) := by
      intro u
      rw [wb_inv fF jJ _ hb1nz, wb_conj_xm fF jJ _ u (j_neg_ne_zero fF jJ hb1nz),
          j_U_neg_base fF jJ]
    rw [hinv_wb_xm, wb_conj_xp fF jJ _ _ hbc1nz, hU_inv_cancel, ← jJ.mul_smul]
    have hcc : fF.mul (fF.mul (fF.inv c) (fF.inv c)) (fF.mul c c) = fF.one := by
      rw [fF.mul_assoc, ← fF.mul_assoc (fF.inv c) c c, f_inv_mul_cancel fF hcnz,
          fF.one_mul, f_inv_mul_cancel fF hcnz]
    rw [hcc, jJ.one_smul]
  apply St.central_of_comm_gens fF jJ
  · intro a
    have h := congrArg (fun x => gS.mul x (gComm gS (hb fF jJ b) (hb fF jJ (jJ.smul c jJ.one))))
                (hconj_z_xp a)
    unfold gConj at h
    rw [gS.mul_assoc, gS.mul_left_inv, gS.mul_one] at h
    exact h
  · intro a
    have h := congrArg (fun x => gS.mul x (gComm gS (hb fF jJ b) (hb fF jJ (jJ.smul c jJ.one))))
                (hconj_z_xm a)
    unfold gConj at h
    rw [gS.mul_assoc, gS.mul_left_inv, gS.mul_one] at h
    exact h

/-- If there exists a scalar c ∈ F× with c² ≠ 1, then St(J) is perfect. -/
theorem st_perfect (c : F) (hcnz : c ≠ fF.zero) (hc2 : fF.mul c c ≠ fF.one) :
    IsPerfect (St.groupStruct fF jJ) := by
  let gS := St.groupStruct fF jJ
  have h1nz : jJ.one ≠ jJ.zero := fun h => jJ.zero_ne_one h.symm
  have hc1nz : jJ.smul c jJ.one ≠ jJ.zero := j_smul_ne_zero fF jJ hcnz h1nz
  have hd_ne : fSub fF (fF.mul c c) fF.one ≠ fF.zero := f_sub_ne_zero fF hc2
  intro A gA hAb φ
  have hcomm_triv : ∀ x y : St fF jJ, φ.toFun (gComm gS x y) = gA.one := by
    intro x y
    rw [g_hom_map_comm gS gA φ]
    unfold gComm
    rw [hAb (φ.toFun x) (φ.toFun y), gA.mul_assoc (φ.toFun y) (φ.toFun x),
        gA.mul_right_inv, gA.mul_one, gA.mul_right_inv]
  have hxp_eq_comm : ∀ a : J,
      xp fF jJ a = gComm gS (hb fF jJ (jJ.smul c jJ.one))
                     (xp fF jJ (jJ.smul (fF.inv (fSub fF (fF.mul c c) fF.one)) a)) := by
    intro a
    rw [g_comm_eq_mul_conj gS, hb_conj_xp fF jJ _ _ hc1nz, j_U_smul_one,
        ← xp_neg, ← xp_add, ← j_neg_one_smul fF jJ, ← jJ.mul_smul, ← jJ.mul_smul,
        ← jJ.add_smul, ← f_right_distrib]
    change xp fF jJ a = xp fF jJ (jJ.smul (fF.mul (fSub fF (fF.mul c c) fF.one)
                          (fF.inv (fSub fF (fF.mul c c) fF.one))) a)
    rw [fF.mul_inv_cancel _ hd_ne, jJ.one_smul]
  have hxp_one : ∀ a : J, φ.toFun (xp fF jJ a) = gA.one := by
    intro a
    rw [hxp_eq_comm a]
    exact hcomm_triv _ _
  have hxm_one : ∀ a : J, φ.toFun (xm fF jJ a) = gA.one := by
    intro a
    rw [← w1_inv_conj_xp fF jJ a, g_hom_map_conj gS gA φ, hxp_one, g_conj_one]
  let trivHom : GroupHom gS gA := {
    toFun := fun _ => gA.one
    map_mul := fun _ _ => (gA.one_mul gA.one).symm
  }
  exact St.hom_ext fF jJ gA φ trivHom hxp_one hxm_one

end StIdentities

/-! ## Section 5: Central Extensions, Central Closedness, and the Master Lifting Theorem -/

section CentralExtensions

structure CentralExtension {G : Type u} (gG : GroupStruct G) (E : Type u) where
  gE : GroupStruct E
  proj : GroupHom gE gG
  surj : ∀ g : G, ∃ e : E, proj.toFun e = g
  central : ∀ k e : E, proj.toFun k = gG.one → gE.mul k e = gE.mul e k

def CentrallyClosed {G : Type u} (gG : GroupStruct G) : Prop :=
  ∀ {E : Type u} (ext : CentralExtension gG E),
    ∃ s : GroupHom gG ext.gE,
      (∀ g : G, ext.proj.toFun (s.toFun g) = g) ∧
      (∀ s' : GroupHom gG ext.gE, (∀ g : G, ext.proj.toFun (s'.toFun g) = g) →
        ∀ g : G, s'.toFun g = s.toFun g)

section ExtHelpers
variable {G E : Type u} {gG : GroupStruct G} (ext : CentralExtension gG E)

theorem ext_ker_eq {e₁ e₂ : E} (h : ext.proj.toFun e₁ = ext.proj.toFun e₂) :
    ext.proj.toFun (ext.gE.mul e₁ (ext.gE.inv e₂)) = gG.one := by
  rw [ext.proj.map_mul, g_hom_map_inv ext.gE gG ext.proj, h, gG.mul_right_inv]

theorem ext_conj_lift_indep {g₁ g₂ e : E} (h : ext.proj.toFun g₁ = ext.proj.toFun g₂) :
    gConj ext.gE g₁ e = gConj ext.gE g₂ e := by
  let k := ext.gE.mul g₁ (ext.gE.inv g₂)
  have hk : ext.proj.toFun k = gG.one := ext_ker_eq ext h
  have hg1 : g₁ = ext.gE.mul k g₂ := by
    show g₁ = ext.gE.mul (ext.gE.mul g₁ (ext.gE.inv g₂)) g₂
    rw [ext.gE.mul_assoc, ext.gE.mul_left_inv, ext.gE.mul_one]
  rw [hg1, g_conj_compose ext.gE]
  unfold gConj
  rw [ext.central k _ hk, ext.gE.mul_assoc, ext.gE.mul_right_inv, ext.gE.mul_one]

theorem ext_comm_lift_indep {a₁ a₂ b₁ b₂ : E}
    (ha : ext.proj.toFun a₁ = ext.proj.toFun a₂)
    (hb : ext.proj.toFun b₁ = ext.proj.toFun b₂) :
    gComm ext.gE a₁ b₁ = gComm ext.gE a₂ b₂ := by
  let kb := ext.gE.mul b₁ (ext.gE.inv b₂)
  have hkb : ext.proj.toFun kb = gG.one := ext_ker_eq ext hb
  have hb1 : b₁ = ext.gE.mul kb b₂ := by
    show b₁ = ext.gE.mul (ext.gE.mul b₁ (ext.gE.inv b₂)) b₂
    rw [ext.gE.mul_assoc, ext.gE.mul_left_inv, ext.gE.mul_one]
  rw [g_comm_eq_mul_conj ext.gE, ext_conj_lift_indep ext ha, hb1,
      g_conj_mul ext.gE, g_mul_inv_rev ext.gE]
  have hckb : gConj ext.gE a₂ kb = kb := by
    unfold gConj
    rw [← ext.central kb a₂ hkb, ext.gE.mul_assoc, ext.gE.mul_right_inv, ext.gE.mul_one]
  rw [hckb, ext.gE.mul_assoc kb, ← ext.gE.mul_assoc (gConj ext.gE a₂ b₂),
      ext.central kb _ hkb]
  rw [ext.gE.mul_assoc (ext.gE.mul (gConj ext.gE a₂ b₂) (ext.gE.inv b₂)) (ext.gE.inv kb) kb,
      ext.gE.mul_left_inv, ext.gE.mul_one]
  rfl

/-- In a central extension of a perfect group, every lift of a central element is central. -/
theorem ext_lift_central_of_perfect (hperf : IsPerfect gG) {z : E}
    (hz : IsCentral gG (ext.proj.toFun z)) :
    IsCentral ext.gE z := by
  -- Define χ : G → Ker(p) ⊆ E by χ(g) = [z, lift(g)]
  have hchoose : ∀ g : G, ∃ e : E, ext.proj.toFun e = g := ext.surj
  let lift : G → E := fun g => Classical.choose (hchoose g)
  have hlift : ∀ g : G, ext.proj.toFun (lift g) = g := fun g => Classical.choose_spec (hchoose g)
  -- The kernel K = {k : E // proj k = 1} is an abelian group
  let K := { k : E // ext.proj.toFun k = gG.one }
  let gK : GroupStruct K := {
    one := ⟨ext.gE.one, g_hom_map_one ext.gE gG ext.proj⟩
    mul := fun x y => ⟨ext.gE.mul x.1 y.1, by rw [ext.proj.map_mul, x.2, y.2, gG.one_mul]⟩
    inv := fun x => ⟨ext.gE.inv x.1, by rw [g_hom_map_inv ext.gE gG ext.proj, x.2, g_inv_one]⟩
    mul_assoc := fun a b c => Subtype.ext (ext.gE.mul_assoc a.1 b.1 c.1)
    one_mul := fun a => Subtype.ext (ext.gE.one_mul a.1)
    mul_one := fun a => Subtype.ext (ext.gE.mul_one a.1)
    mul_left_inv := fun a => Subtype.ext (ext.gE.mul_left_inv a.1)
    mul_right_inv := fun a => Subtype.ext (ext.gE.mul_right_inv a.1)
  }
  have hKAb : IsAbelian gK := fun a b => Subtype.ext (ext.central a.1 b.1 a.2)
  have hcomm_in_ker : ∀ e : E, ext.proj.toFun (gComm ext.gE z e) = gG.one := by
    intro e
    rw [g_hom_map_comm ext.gE gG ext.proj]
    unfold gComm
    rw [hz (ext.proj.toFun e), gG.mul_assoc (ext.proj.toFun e) (ext.proj.toFun z),
        gG.mul_right_inv, gG.mul_one, gG.mul_right_inv]
  let χ : GroupHom gG gK := {
    toFun := fun g => ⟨gComm ext.gE z (lift g), hcomm_in_ker (lift g)⟩
    map_mul := fun a b => by
      apply Subtype.ext
      change gComm ext.gE z (lift (gG.mul a b)) =
             ext.gE.mul (gComm ext.gE z (lift a)) (gComm ext.gE z (lift b))
      have hl : ext.proj.toFun (lift (gG.mul a b)) = ext.proj.toFun (ext.gE.mul (lift a) (lift b)) := by
        rw [hlift, ext.proj.map_mul, hlift, hlift]
      rw [ext_comm_lift_indep ext rfl hl]
      -- Use [z, u v] = [z, u] * [z, v] since [z, v] ∈ Ker(p) is central in E
      let u := lift a
      let v := lift b
      have hkv : ext.proj.toFun (gComm ext.gE z v) = gG.one := hcomm_in_ker v
      have hzv : gConj ext.gE z v = ext.gE.mul (gComm ext.gE z v) v := by
        rw [g_comm_eq_mul_conj ext.gE, ext.gE.mul_assoc, ext.gE.mul_left_inv, ext.gE.mul_one]
      rw [g_comm_eq_mul_conj ext.gE, g_conj_mul ext.gE, g_mul_inv_rev ext.gE, hzv]
      rw [ext.gE.mul_assoc (gConj ext.gE z u),
          ← ext.gE.mul_assoc (ext.gE.mul (gComm ext.gE z v) v) (ext.gE.inv v) (ext.gE.inv u),
          ext.gE.mul_assoc (gComm ext.gE z v) v (ext.gE.inv v), ext.gE.mul_right_inv, ext.gE.mul_one]
      rw [ext.central _ (ext.gE.inv u) hkv, ← ext.gE.mul_assoc]
      rfl
  }
  intro e
  have htriv := hperf gK hKAb χ (ext.proj.toFun e)
  have h1 : gComm ext.gE z (lift (ext.proj.toFun e)) = ext.gE.one := congrArg Subtype.val htriv
  have h2 : gComm ext.gE z e = ext.gE.one := by
    rw [ext_comm_lift_indep ext rfl (hlift (ext.proj.toFun e)).symm, h1]
  unfold gComm at h2
  have h3 := congrArg (fun x => ext.gE.mul (ext.gE.mul x e) z) h2
  rw [ext.gE.one_mul, ext.gE.mul_assoc (ext.gE.mul (ext.gE.mul z e) (ext.gE.inv z)) (ext.gE.inv e) e,
      ext.gE.mul_left_inv, ext.gE.mul_one,
      ext.gE.mul_assoc (ext.gE.mul z e) (ext.gE.inv z) z, ext.gE.mul_left_inv, ext.gE.mul_one] at h3
  exact h3

/-- Uniqueness of splittings of a central extension of a perfect group. -/
theorem ext_splitting_unique (hperf : IsPerfect gG)
    (s₁ s₂ : GroupHom gG ext.gE)
    (hs₁ : ∀ g, ext.proj.toFun (s₁.toFun g) = g)
    (hs₂ : ∀ g, ext.proj.toFun (s₂.toFun g) = g) :
    ∀ g : G, s₁.toFun g = s₂.toFun g := by
  let K := { k : E // ext.proj.toFun k = gG.one }
  let gK : GroupStruct K := {
    one := ⟨ext.gE.one, g_hom_map_one ext.gE gG ext.proj⟩
    mul := fun x y => ⟨ext.gE.mul x.1 y.1, by rw [ext.proj.map_mul, x.2, y.2, gG.one_mul]⟩
    inv := fun x => ⟨ext.gE.inv x.1, by rw [g_hom_map_inv ext.gE gG ext.proj, x.2, g_inv_one]⟩
    mul_assoc := fun a b c => Subtype.ext (ext.gE.mul_assoc a.1 b.1 c.1)
    one_mul := fun a => Subtype.ext (ext.gE.one_mul a.1)
    mul_one := fun a => Subtype.ext (ext.gE.mul_one a.1)
    mul_left_inv := fun a => Subtype.ext (ext.gE.mul_left_inv a.1)
    mul_right_inv := fun a => Subtype.ext (ext.gE.mul_right_inv a.1)
  }
  have hKAb : IsAbelian gK := fun a b => Subtype.ext (ext.central a.1 b.1 a.2)
  have hdiff_ker : ∀ g : G, ext.proj.toFun (ext.gE.mul (s₁.toFun g) (ext.gE.inv (s₂.toFun g))) = gG.one :=
    fun g => ext_ker_eq ext ((hs₁ g).trans (hs₂ g).symm)
  let δ : GroupHom gG gK := {
    toFun := fun g => ⟨ext.gE.mul (s₁.toFun g) (ext.gE.inv (s₂.toFun g)), hdiff_ker g⟩
    map_mul := fun a b => by
      apply Subtype.ext
      change ext.gE.mul (s₁.toFun (gG.mul a b)) (ext.gE.inv (s₂.toFun (gG.mul a b))) =
             ext.gE.mul (ext.gE.mul (s₁.toFun a) (ext.gE.inv (s₂.toFun a)))
                        (ext.gE.mul (s₁.toFun b) (ext.gE.inv (s₂.toFun b)))
      rw [s₁.map_mul, s₂.map_mul, g_mul_inv_rev ext.gE]
      have hkb := hdiff_ker b
      rw [ext.gE.mul_assoc (s₁.toFun a),
          ← ext.gE.mul_assoc (s₁.toFun b) (ext.gE.inv (s₂.toFun b)) (ext.gE.inv (s₂.toFun a)),
          ext.central _ (ext.gE.inv (s₂.toFun a)) hkb,
          ← ext.gE.mul_assoc]
  }
  intro g
  have htriv : ext.gE.mul (s₁.toFun g) (ext.gE.inv (s₂.toFun g)) = ext.gE.one :=
    congrArg Subtype.val (hperf gK hKAb δ g)
  have h := congrArg (fun x => ext.gE.mul x (s₂.toFun g)) htriv
  rw [ext.gE.mul_assoc, ext.gE.mul_left_inv, ext.gE.mul_one, ext.gE.one_mul] at h
  exact h

end ExtHelpers

/- The alternating bi-additive commutator pairing ω⁺ : J × J → E on lifts of x⁺(J). -/
section OmegaAndMaster
variable {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)

noncomputable def omegaPlus {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) : E :=
  gComm ext.gE (Classical.choose (ext.surj (xp fF jJ a)))
               (Classical.choose (ext.surj (xp fF jJ b)))

theorem omegaPlus_in_ker {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) :
    ext.proj.toFun (omegaPlus fF jJ ext a b) = (St.groupStruct fF jJ).one := by
  unfold omegaPlus
  rw [g_hom_map_comm ext.gE (St.groupStruct fF jJ) ext.proj]
  rw [Classical.choose_spec (ext.surj (xp fF jJ a)), Classical.choose_spec (ext.surj (xp fF jJ b))]
  unfold gComm
  let gS := St.groupStruct fF jJ
  change gS.mul (gS.mul (gS.mul (xp fF jJ a) (xp fF jJ b)) (gS.inv (xp fF jJ a))) (gS.inv (xp fF jJ b)) = gS.one
  rw [xp_comm fF jJ a b, gS.mul_assoc (xp fF jJ b) (xp fF jJ a),
      gS.mul_right_inv, gS.mul_one, gS.mul_right_inv]

theorem omegaPlus_eq_comm {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    {a b : J} {ea eb : E}
    (ha : ext.proj.toFun ea = xp fF jJ a) (hb : ext.proj.toFun eb = xp fF jJ b) :
    omegaPlus fF jJ ext a b = gComm ext.gE ea eb :=
  ext_comm_lift_indep ext
    ((Classical.choose_spec (ext.surj (xp fF jJ a))).trans ha.symm)
    ((Classical.choose_spec (ext.surj (xp fF jJ b))).trans hb.symm)

theorem omegaPlus_self {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a : J) :
    omegaPlus fF jJ ext a a = ext.gE.one := by
  unfold omegaPlus
  exact g_comm_self ext.gE _

theorem omegaPlus_add_right {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (a b₁ b₂ : J) :
    omegaPlus fF jJ ext a (jJ.add b₁ b₂) =
      ext.gE.mul (omegaPlus fF jJ ext a b₁) (omegaPlus fF jJ ext a b₂) := by
  let ea := Classical.choose (ext.surj (xp fF jJ a))
  let eb₁ := Classical.choose (ext.surj (xp fF jJ b₁))
  let eb₂ := Classical.choose (ext.surj (xp fF jJ b₂))
  have ha : ext.proj.toFun ea = xp fF jJ a := Classical.choose_spec (ext.surj (xp fF jJ a))
  have hb₁ : ext.proj.toFun eb₁ = xp fF jJ b₁ := Classical.choose_spec (ext.surj (xp fF jJ b₁))
  have hb₂ : ext.proj.toFun eb₂ = xp fF jJ b₂ := Classical.choose_spec (ext.surj (xp fF jJ b₂))
  have hb₁₂ : ext.proj.toFun (ext.gE.mul eb₁ eb₂) = xp fF jJ (jJ.add b₁ b₂) := by
    rw [ext.proj.map_mul, hb₁, hb₂, ← xp_add]
  rw [omegaPlus_eq_comm fF jJ ext ha hb₁₂]
  have hkb₂ : ext.proj.toFun (gComm ext.gE ea eb₂) = St.one fF jJ := by
    rw [← omegaPlus_eq_comm fF jJ ext ha hb₂]
    exact omegaPlus_in_ker fF jJ ext a b₂
  have hzb₂ : gConj ext.gE ea eb₂ = ext.gE.mul (gComm ext.gE ea eb₂) eb₂ := by
    rw [g_comm_eq_mul_conj ext.gE, ext.gE.mul_assoc, ext.gE.mul_left_inv, ext.gE.mul_one]
  rw [g_comm_eq_mul_conj ext.gE, g_conj_mul ext.gE, g_mul_inv_rev ext.gE, hzb₂]
  rw [ext.gE.mul_assoc (gConj ext.gE ea eb₁),
      ← ext.gE.mul_assoc (ext.gE.mul (gComm ext.gE ea eb₂) eb₂) (ext.gE.inv eb₂) (ext.gE.inv eb₁),
      ext.gE.mul_assoc (gComm ext.gE ea eb₂) eb₂ (ext.gE.inv eb₂),
      ext.gE.mul_right_inv, ext.gE.mul_one]
  rw [ext.central _ (ext.gE.inv eb₁) hkb₂, ← ext.gE.mul_assoc]
  rfl

theorem omegaPlus_skew {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) :
    omegaPlus fF jJ ext b a = ext.gE.inv (omegaPlus fF jJ ext a b) := by
  unfold omegaPlus
  symm
  apply g_inv_eq_of_mul_eq_one ext.gE
  unfold gComm
  let ea := Classical.choose (ext.surj (xp fF jJ a))
  let eb := Classical.choose (ext.surj (xp fF jJ b))
  have h : ext.gE.mul (ext.gE.mul (ext.gE.mul (ext.gE.mul ea eb) (ext.gE.inv ea)) (ext.gE.inv eb))
                      (ext.gE.mul (ext.gE.mul (ext.gE.mul eb ea) (ext.gE.inv eb)) (ext.gE.inv ea)) =
           ext.gE.one := by
    rw [ext.gE.mul_assoc (ext.gE.mul (ext.gE.mul ea eb) (ext.gE.inv ea)) (ext.gE.inv eb)]
    rw [← ext.gE.mul_assoc (ext.gE.inv eb) (ext.gE.mul (ext.gE.mul eb ea) (ext.gE.inv eb)) (ext.gE.inv ea)]
    rw [← ext.gE.mul_assoc (ext.gE.inv eb) (ext.gE.mul eb ea) (ext.gE.inv eb)]
    rw [← ext.gE.mul_assoc (ext.gE.inv eb) eb ea, ext.gE.mul_left_inv, ext.gE.one_mul]
    rw [ext.gE.mul_assoc (ext.gE.mul ea eb) (ext.gE.inv ea)]
    rw [← ext.gE.mul_assoc (ext.gE.inv ea) (ext.gE.mul ea (ext.gE.inv eb)) (ext.gE.inv ea)]
    rw [← ext.gE.mul_assoc (ext.gE.inv ea) ea (ext.gE.inv eb), ext.gE.mul_left_inv, ext.gE.one_mul]
    rw [← ext.gE.mul_assoc (ext.gE.mul ea eb) (ext.gE.inv eb) (ext.gE.inv ea)]
    rw [ext.gE.mul_assoc ea eb (ext.gE.inv eb), ext.gE.mul_right_inv, ext.gE.mul_one, ext.gE.mul_right_inv]
  exact h

theorem omegaPlus_add_left {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (a₁ a₂ b : J) :
    omegaPlus fF jJ ext (jJ.add a₁ a₂) b =
      ext.gE.mul (omegaPlus fF jJ ext a₁ b) (omegaPlus fF jJ ext a₂ b) := by
  rw [omegaPlus_skew fF jJ ext b (jJ.add a₁ a₂)]
  rw [omegaPlus_add_right fF jJ ext b a₁ a₂, g_mul_inv_rev ext.gE]
  rw [← omegaPlus_skew fF jJ ext b a₁, ← omegaPlus_skew fF jJ ext b a₂]
  exact ext.central _ _ (omegaPlus_in_ker fF jJ ext a₂ b)

theorem omegaPlus_zero_right {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a : J) :
    omegaPlus fF jJ ext a jJ.zero = ext.gE.one := by
  apply g_mul_left_cancel ext.gE (a := omegaPlus fF jJ ext a jJ.zero)
  rw [← omegaPlus_add_right, jJ.zero_add, ext.gE.mul_one]

theorem omegaPlus_neg_right {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) :
    omegaPlus fF jJ ext a (jJ.neg b) = ext.gE.inv (omegaPlus fF jJ ext a b) := by
  symm
  apply g_inv_eq_of_mul_eq_one ext.gE
  rw [← omegaPlus_add_right, j_add_right_neg, omegaPlus_zero_right]

theorem omegaPlus_neg_left {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) :
    omegaPlus fF jJ ext (jJ.neg a) b = ext.gE.inv (omegaPlus fF jJ ext a b) := by
  rw [omegaPlus_skew fF jJ ext b (jJ.neg a), omegaPlus_neg_right, g_inv_inv, omegaPlus_skew]

theorem omegaPlus_U_inv {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (b a₁ a₂ : J) (hbnz : b ≠ jJ.zero) :
    omegaPlus fF jJ ext (jJ.U b a₁) (jJ.U b a₂) = omegaPlus fF jJ ext a₁ a₂ := by
  let eh := Classical.choose (ext.surj (hb fF jJ b))
  let ea₁ := Classical.choose (ext.surj (xp fF jJ a₁))
  let ea₂ := Classical.choose (ext.surj (xp fF jJ a₂))
  have hh : ext.proj.toFun eh = hb fF jJ b := Classical.choose_spec (ext.surj (hb fF jJ b))
  have ha₁ : ext.proj.toFun ea₁ = xp fF jJ a₁ := Classical.choose_spec (ext.surj (xp fF jJ a₁))
  have ha₂ : ext.proj.toFun ea₂ = xp fF jJ a₂ := Classical.choose_spec (ext.surj (xp fF jJ a₂))
  have hca₁ : ext.proj.toFun (gConj ext.gE eh ea₁) = xp fF jJ (jJ.U b a₁) := by
    rw [g_hom_map_conj ext.gE (St.groupStruct fF jJ) ext.proj, hh, ha₁, hb_conj_xp fF jJ b a₁ hbnz]
  have hca₂ : ext.proj.toFun (gConj ext.gE eh ea₂) = xp fF jJ (jJ.U b a₂) := by
    rw [g_hom_map_conj ext.gE (St.groupStruct fF jJ) ext.proj, hh, ha₂, hb_conj_xp fF jJ b a₂ hbnz]
  rw [omegaPlus_eq_comm fF jJ ext hca₁ hca₂, ← g_conj_comm ext.gE]
  have hker := omegaPlus_in_ker fF jJ ext a₁ a₂
  unfold omegaPlus at hker
  unfold gConj
  rw [← ext.central _ eh hker, ext.gE.mul_assoc, ext.gE.mul_right_inv, ext.gE.mul_one]
  rfl

theorem omegaPlus_sq_inv {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (c : F) (hcnz : c ≠ fF.zero) (a₁ a₂ : J) :
    omegaPlus fF jJ ext (jJ.smul (fF.mul c c) a₁) (jJ.smul (fF.mul c c) a₂) =
      omegaPlus fF jJ ext a₁ a₂ := by
  have h1nz : jJ.one ≠ jJ.zero := fun h => jJ.zero_ne_one h.symm
  have hc1nz : jJ.smul c jJ.one ≠ jJ.zero := j_smul_ne_zero fF jJ hcnz h1nz
  have h := omegaPlus_U_inv fF jJ ext (jJ.smul c jJ.one) a₁ a₂ hc1nz
  rw [j_U_smul_one, j_U_smul_one] at h
  exact h

/-- Master Criterion: If there exists c ∈ F× with c² ≠ 1 and ω⁺ vanishes on every
    central extension E of St(J), then St(J) is centrally closed. -/
theorem st_centrally_closed_of_omega_trivial
    (c : F) (hcnz : c ≠ fF.zero) (hc2 : fF.mul c c ≠ fF.one)
    (homega : ∀ {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J),
      omegaPlus fF jJ ext a b = ext.gE.one) :
    CentrallyClosed (St.groupStruct fF jJ) := by
  let gS := St.groupStruct fF jJ
  have hperf : IsPerfect gS := st_perfect fF jJ c hcnz hc2
  have h1nz : jJ.one ≠ jJ.zero := fun h => jJ.zero_ne_one h.symm
  have hc1nz : jJ.smul c jJ.one ≠ jJ.zero := j_smul_ne_zero fF jJ hcnz h1nz
  have hd_ne : fSub fF (fF.mul c c) fF.one ≠ fF.zero := f_sub_ne_zero fF hc2
  let dinv : F := fF.inv (fSub fF (fF.mul c c) fF.one)
  intro E ext
  -- Lift helper
  let lift : St fF jJ → E := fun g => Classical.choose (ext.surj g)
  have hlift : ∀ g, ext.proj.toFun (lift g) = g := fun g => Classical.choose_spec (ext.surj g)
  -- Step 2: Any two elements in p⁻¹(x⁺(J)) commute!
  have hUplus_ab : ∀ {u v : E} {a b : J},
      ext.proj.toFun u = xp fF jJ a → ext.proj.toFun v = xp fF jJ b →
      ext.gE.mul u v = ext.gE.mul v u := by
    intro u v a b hu hv
    have h1 : gComm ext.gE u v = ext.gE.one := by
      rw [← omegaPlus_eq_comm fF jJ ext hu hv]
      exact homega ext a b
    unfold gComm at h1
    have h2 := congrArg (fun x => ext.gE.mul (ext.gE.mul x v) u) h1
    rw [ext.gE.one_mul,
        ext.gE.mul_assoc (ext.gE.mul (ext.gE.mul u v) (ext.gE.inv u)) (ext.gE.inv v) v,
        ext.gE.mul_left_inv, ext.gE.mul_one,
        ext.gE.mul_assoc (ext.gE.mul u v) (ext.gE.inv u) u,
        ext.gE.mul_left_inv, ext.gE.mul_one] at h2
    exact h2
  -- Step 3: Define x̂⁺(a) := [lift(h_c), lift(x⁺((c² - 1)⁻¹ · a))]
  let xhp : J → E := fun a =>
    gComm ext.gE (lift (hb fF jJ (jJ.smul c jJ.one))) (lift (xp fF jJ (jJ.smul dinv a)))
  have hxhp_proj : ∀ a : J, ext.proj.toFun (xhp a) = xp fF jJ a := by
    intro a
    show ext.proj.toFun (gComm ext.gE (lift (hb fF jJ (jJ.smul c jJ.one)))
                                      (lift (xp fF jJ (jJ.smul dinv a)))) = xp fF jJ a
    rw [g_hom_map_comm ext.gE gS ext.proj, hlift, hlift,
        g_comm_eq_mul_conj gS, hb_conj_xp fF jJ _ _ hc1nz, j_U_smul_one,
        ← xp_neg, ← xp_add, ← j_neg_one_smul fF jJ, ← jJ.mul_smul, ← jJ.mul_smul,
        ← jJ.add_smul, ← f_right_distrib]
    change xp fF jJ (jJ.smul (fF.mul (fSub fF (fF.mul c c) fF.one) dinv) a) = xp fF jJ a
    rw [fF.mul_inv_cancel _ hd_ne, jJ.one_smul]
  have hxhp_add : ∀ a₁ a₂ : J, xhp (jJ.add a₁ a₂) = ext.gE.mul (xhp a₁) (xhp a₂) := by
    intro a₁ a₂
    let g := lift (hb fF jJ (jJ.smul c jJ.one))
    let u := lift (xp fF jJ (jJ.smul dinv a₁))
    let v := lift (xp fF jJ (jJ.smul dinv a₂))
    have huv_proj : ext.proj.toFun (lift (xp fF jJ (jJ.smul dinv (jJ.add a₁ a₂)))) =
                    ext.proj.toFun (ext.gE.mul u v) := by
      rw [hlift, ext.proj.map_mul, hlift, hlift, ← xp_add, jJ.smul_add]
    show gComm ext.gE g (lift (xp fF jJ (jJ.smul dinv (jJ.add a₁ a₂)))) =
         ext.gE.mul (gComm ext.gE g u) (gComm ext.gE g v)
    rw [ext_comm_lift_indep ext rfl huv_proj]
    have hgv_proj : ext.proj.toFun (gConj ext.gE g v) =
                    xp fF jJ (jJ.smul (fF.mul c c) (jJ.smul dinv a₂)) := by
      rw [g_hom_map_conj ext.gE gS ext.proj, hlift, hlift,
          hb_conj_xp fF jJ _ _ hc1nz, j_U_smul_one]
    have hu_inv_proj : ext.proj.toFun (ext.gE.inv u) = xp fF jJ (jJ.neg (jJ.smul dinv a₁)) := by
      rw [g_hom_map_inv ext.gE gS ext.proj, hlift, xp_neg]
    have hv_inv_proj : ext.proj.toFun (ext.gE.inv v) = xp fF jJ (jJ.neg (jJ.smul dinv a₂)) := by
      rw [g_hom_map_inv ext.gE gS ext.proj, hlift, xp_neg]
    exact g_comm_mul_right_of_abelian_sub ext.gE g u v
      (hUplus_ab hgv_proj hu_inv_proj) (hUplus_ab hv_inv_proj hu_inv_proj)
  -- Step 4: Equivariance lift(h_b) x̂⁺(a) lift(h_b)⁻¹ = x̂⁺(U(b) a)
  have hxhp_equiv : ∀ (b a : J), b ≠ jJ.zero →
      gConj ext.gE (lift (hb fF jJ b)) (xhp a) = xhp (jJ.U b a) := by
    intro b a hbnz
    show gConj ext.gE (lift (hb fF jJ b))
           (gComm ext.gE (lift (hb fF jJ (jJ.smul c jJ.one)))
                         (lift (xp fF jJ (jJ.smul dinv a)))) =
         gComm ext.gE (lift (hb fF jJ (jJ.smul c jJ.one)))
                      (lift (xp fF jJ (jJ.smul dinv (jJ.U b a))))
    rw [g_conj_comm ext.gE]
    let z := gComm ext.gE (lift (hb fF jJ b)) (lift (hb fF jJ (jJ.smul c jJ.one)))
    have hz_proj : ext.proj.toFun z = gComm gS (hb fF jJ b) (hb fF jJ (jJ.smul c jJ.one)) := by
      show ext.proj.toFun (gComm ext.gE _ _) = _
      rw [g_hom_map_comm ext.gE gS ext.proj, hlift, hlift]
    have hz_central : IsCentral ext.gE z := by
      apply ext_lift_central_of_perfect ext hperf
      rw [hz_proj]
      exact comm_hb_hc_central fF jJ b hbnz c hcnz
    have hconj_hc_eq : gConj ext.gE (lift (hb fF jJ b)) (lift (hb fF jJ (jJ.smul c jJ.one))) =
                       ext.gE.mul z (lift (hb fF jJ (jJ.smul c jJ.one))) := by
      show gConj ext.gE _ _ = ext.gE.mul (gComm ext.gE _ _) _
      rw [g_comm_eq_mul_conj ext.gE, ext.gE.mul_assoc, ext.gE.mul_left_inv, ext.gE.mul_one]
    have hconj_xp_proj :
        ext.proj.toFun (gConj ext.gE (lift (hb fF jJ b)) (lift (xp fF jJ (jJ.smul dinv a)))) =
        ext.proj.toFun (lift (xp fF jJ (jJ.smul dinv (jJ.U b a)))) := by
      rw [g_hom_map_conj ext.gE gS ext.proj, hlift, hlift, hlift,
          hb_conj_xp fF jJ b _ hbnz, jJ.U_smul_arg]
    rw [ext_comm_lift_indep ext rfl hconj_xp_proj, hconj_hc_eq]
    -- Since z is central in E, [z * g, u] = [g, u]
    let g := lift (hb fF jJ (jJ.smul c jJ.one))
    let u := lift (xp fF jJ (jJ.smul dinv (jJ.U b a)))
    rw [g_comm_eq_mul_conj ext.gE, g_comm_eq_mul_conj ext.gE, g_conj_compose ext.gE]
    have hzu : gConj ext.gE z (gConj ext.gE g u) = gConj ext.gE g u := by
      unfold gConj
      rw [hz_central _, ext.gE.mul_assoc, ext.gE.mul_right_inv, ext.gE.mul_one]
    rw [hzu]
  -- Step 5: Define x̂⁻(a) := lift(w₁)⁻¹ x̂⁺(a) lift(w₁) and verify (R1) and (R2)
  let xhm : J → E := fun a => gConj ext.gE (ext.gE.inv (lift (w1 fF jJ))) (xhp a)
  have hxhm_proj' : ∀ a : J, ext.proj.toFun (xhm a) = xm fF jJ a := by
    intro a
    show ext.proj.toFun (gConj ext.gE (ext.gE.inv (lift (w1 fF jJ))) (xhp a)) = xm fF jJ a
    rw [g_hom_map_conj ext.gE gS ext.proj, g_hom_map_inv ext.gE gS ext.proj, hlift,
        hxhp_proj, w1_inv_conj_xp]
  have hxhm_add : ∀ a₁ a₂ : J, xhm (jJ.add a₁ a₂) = ext.gE.mul (xhm a₁) (xhm a₂) := by
    intro a₁ a₂
    show gConj ext.gE _ (xhp (jJ.add a₁ a₂)) = _
    rw [hxhp_add, g_conj_mul ext.gE]
  have hrel2 : ∀ (b a : J), b ≠ jJ.zero →
      gConj ext.gE (ext.gE.mul (ext.gE.mul (xhm (jJ.jinv b)) (xhp b)) (xhm (jJ.jinv b))) (xhm a) =
        xhp (jJ.U b a) := by
    intro b a hbnz
    have hwb_proj :
        ext.proj.toFun (ext.gE.mul (ext.gE.mul (xhm (jJ.jinv b)) (xhp b)) (xhm (jJ.jinv b))) =
        ext.proj.toFun (lift (wb fF jJ b)) := by
      rw [ext.proj.map_mul, ext.proj.map_mul, hxhm_proj', hxhp_proj, hlift]
      rfl
    rw [ext_conj_lift_indep ext hwb_proj]
    show gConj ext.gE (lift (wb fF jJ b)) (gConj ext.gE (ext.gE.inv (lift (w1 fF jJ))) (xhp a)) =
         xhp (jJ.U b a)
    rw [← g_conj_compose ext.gE]
    have hhb_proj :
        ext.proj.toFun (ext.gE.mul (lift (wb fF jJ b)) (ext.gE.inv (lift (w1 fF jJ)))) =
        ext.proj.toFun (lift (hb fF jJ b)) := by
      rw [ext.proj.map_mul, g_hom_map_inv ext.gE gS ext.proj, hlift, hlift, hlift]
      rfl
    rw [ext_conj_lift_indep ext hhb_proj]
    exact hxhp_equiv b a hbnz
  let s : GroupHom gS ext.gE := St.lift fF jJ ext.gE xhp xhm hxhp_add hxhm_add hrel2
  refine ⟨s, ?_, ?_⟩
  · -- p ∘ s = id
    let ps : GroupHom gS gS := {
      toFun := fun g => ext.proj.toFun (s.toFun g)
      map_mul := fun a b => by rw [s.map_mul, ext.proj.map_mul]
    }
    let idH : GroupHom gS gS := {
      toFun := fun g => g
      map_mul := fun _ _ => rfl
    }
    exact St.hom_ext fF jJ gS ps idH hxhp_proj hxhm_proj'
  · -- uniqueness
    intro s' hs'
    exact ext_splitting_unique ext hperf s' s hs' (by
      let ps : GroupHom gS gS := {
        toFun := fun g => ext.proj.toFun (s.toFun g)
        map_mul := fun a b => by rw [s.map_mul, ext.proj.map_mul]
      }
      let idH : GroupHom gS gS := {
        toFun := fun g => g
        map_mul := fun _ _ => rfl
      }
      exact St.hom_ext fF jJ gS ps idH hxhp_proj hxhm_proj')

end OmegaAndMaster

end CentralExtensions

/-! ## Section 6: Vanishing of `ω⁺` in All Three Regimes -/

section OmegaVanishing
variable {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)

/-- Helper: in an abelian group, g² = g * g. -/
private def gTwo {E : Type v} (gE : GroupStruct E) (x : E) : E := gE.mul x x

private theorem omegaPlus_two_mul_left {E : Type v}
    (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) :
    omegaPlus fF jJ ext (jJ.add a a) b = gTwo ext.gE (omegaPlus fF jJ ext a b) :=
  omegaPlus_add_left fF jJ ext a a b

private theorem omegaPlus_two_smul_left {E : Type v}
    (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) :
    omegaPlus fF jJ ext (jJ.smul (fF.add fF.one fF.one) a) b =
      gTwo ext.gE (omegaPlus fF jJ ext a b) := by
  rw [jJ.add_smul, jJ.one_smul]
  exact omegaPlus_add_left fF jJ ext a a b

private theorem omegaPlus_two_smul_right {E : Type v}
    (ext : CentralExtension (St.groupStruct fF jJ) E) (a b : J) :
    omegaPlus fF jJ ext a (jJ.smul (fF.add fF.one fF.one) b) =
      gTwo ext.gE (omegaPlus fF jJ ext a b) := by
  rw [jJ.add_smul, jJ.one_smul]
  exact omegaPlus_add_right fF jJ ext a b b

private theorem omegaPlus_sq_adj {E : Type v}
    (ext : CentralExtension (St.groupStruct fF jJ) E)
    (c : F) (hcnz : c ≠ fF.zero) (a b : J) :
    omegaPlus fF jJ ext (jJ.smul (fF.mul c c) a) b =
      omegaPlus fF jJ ext a (jJ.smul (fF.mul (fF.inv c) (fF.inv c)) b) := by
  have h := omegaPlus_sq_inv fF jJ ext c hcnz a (jJ.smul (fF.mul (fF.inv c) (fF.inv c)) b)
  rw [← jJ.mul_smul] at h
  have hcc : fF.mul (fF.mul c c) (fF.mul (fF.inv c) (fF.inv c)) = fF.one := by
    rw [fF.mul_assoc c c, ← fF.mul_assoc c (fF.inv c), fF.mul_inv_cancel c hcnz,
        fF.one_mul, fF.mul_inv_cancel c hcnz]
  rw [hcc, jJ.one_smul] at h
  exact h

/-- Regime 1 (Odd characteristic, F ∉ {F_3, F_5, F_9}):
    If 1 + 1 ≠ 0 and ∃ d ∈ F× with d^8 ≠ 1, then ω⁺ = 1 identically. -/
theorem omega_trivial_char_ne_two
    (h2 : fF.add fF.one fF.one ≠ fF.zero)
    (d : F) (hdnz : d ≠ fF.zero) (hd8 : fPow8 fF d ≠ fF.one)
    {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (a b : J) :
    omegaPlus fF jJ ext a b = ext.gE.one := by
  let two := fF.add fF.one fF.one
  let c := fSq fF d
  have hcnz : c ≠ fF.zero := f_mul_ne_zero fF hdnz hdnz
  have hd4_ne_one : fPow4 fF d ≠ fF.one := by
    intro h
    apply hd8
    show fF.mul (fPow4 fF d) (fPow4 fF d) = fF.one
    rw [h, fF.one_mul]
  have hd4_ne_neg_one : fPow4 fF d ≠ fF.neg fF.one := by
    intro h
    apply hd8
    show fF.mul (fPow4 fF d) (fPow4 fF d) = fF.one
    rw [h, f_neg_one_mul, f_neg_neg]
  have hc_ne_one : c ≠ fF.one := by
    intro h
    apply hd4_ne_one
    show fF.mul c c = fF.one
    rw [h, fF.one_mul]
  have hc_ne_neg_one : c ≠ fF.neg fF.one := by
    intro h
    apply hd4_ne_one
    show fF.mul c c = fF.one
    rw [h, f_neg_one_mul, f_neg_neg]
  have hcp1 : fF.add c fF.one ≠ fF.zero := f_add_ne_zero_of_ne_neg fF hc_ne_neg_one
  have hcm1 : fSub fF c fF.one ≠ fF.zero := f_sub_ne_zero fF hc_ne_one
  -- Helper: abelianness of kernel elements
  have hkab : ∀ x₁ y₁ x₂ y₂ : J,
      ext.gE.mul (omegaPlus fF jJ ext x₁ y₁) (omegaPlus fF jJ ext x₂ y₂) =
      ext.gE.mul (omegaPlus fF jJ ext x₂ y₂) (omegaPlus fF jJ ext x₁ y₁) :=
    fun x₁ y₁ x₂ y₂ => ext.central _ _ (omegaPlus_in_ker fF jJ ext x₁ y₁)
  -- For any x, y: ω((c+1)² x, (c+1)² y) = ω(x, y) = ω((c-1)² x, (c-1)² y)
  have hstep1 : ∀ x y : J,
      ext.gE.mul (gTwo ext.gE (gTwo ext.gE (omegaPlus fF jJ ext (jJ.smul (fF.add (fSq fF c) fF.one) x) (jJ.smul c y))))
                 (gTwo ext.gE (gTwo ext.gE (omegaPlus fF jJ ext (jJ.smul c x) (jJ.smul (fF.add (fSq fF c) fF.one) y)))) =
      ext.gE.one := by
    intro x y
    let u := fF.add (fSq fF c) fF.one
    let v := fF.mul two c
    have hsq_plus : fF.mul (fF.add c fF.one) (fF.add c fF.one) = fF.add u v := by
      show fF.mul (fF.add c fF.one) (fF.add c fF.one) =
           fF.add (fF.add (fF.mul c c) fF.one) (fF.mul (fF.add fF.one fF.one) c)
      rw [fF.left_distrib, f_right_distrib, f_right_distrib, fF.one_mul, f_mul_one,
          f_right_distrib, fF.one_mul, fF.one_mul]
      rw [fF.add_assoc (fF.mul c c) c, ← fF.add_assoc c c fF.one,
          fF.add_comm (fF.add c c) fF.one, ← fF.add_assoc (fF.mul c c) fF.one (fF.add c c)]
    have hsq_minus : fF.mul (fSub fF c fF.one) (fSub fF c fF.one) = fF.add u (fF.neg v) := by
      show fF.mul (fF.add c (fF.neg fF.one)) (fF.add c (fF.neg fF.one)) =
           fF.add (fF.add (fF.mul c c) fF.one) (fF.neg (fF.mul (fF.add fF.one fF.one) c))
      rw [fF.left_distrib, f_right_distrib, f_right_distrib, f_neg_one_mul, f_mul_neg,
          f_mul_one, f_neg_one_mul, f_neg_neg, f_right_distrib, fF.one_mul]
      have hneg_cc : fF.neg (fF.add c c) = fF.add (fF.neg c) (fF.neg c) := by
        apply f_neg_eq_of_add_eq_zero fF
        rw [fF.add_assoc, ← fF.add_assoc c (fF.neg c), f_add_right_neg, fF.zero_add, f_add_right_neg]
      rw [hneg_cc]
      rw [fF.add_assoc (fF.mul c c) (fF.neg c), ← fF.add_assoc (fF.neg c) (fF.neg c) fF.one,
          fF.add_comm (fF.add (fF.neg c) (fF.neg c)) fF.one,
          ← fF.add_assoc (fF.mul c c) fF.one (fF.add (fF.neg c) (fF.neg c))]
    have hp := omegaPlus_sq_inv fF jJ ext (fF.add c fF.one) hcp1 x y
    have hm := omegaPlus_sq_inv fF jJ ext (fSub fF c fF.one) hcm1 x y
    rw [hsq_plus] at hp
    rw [hsq_minus] at hm
    -- Expand ω((u+v)x, (u+v)y) = ω(ux, uy) * ω(ux, vy) * ω(vx, uy) * ω(vx, vy)
    let A := omegaPlus fF jJ ext (jJ.smul u x) (jJ.smul u y)
    let B := omegaPlus fF jJ ext (jJ.smul u x) (jJ.smul v y)
    let C := omegaPlus fF jJ ext (jJ.smul v x) (jJ.smul u y)
    let D := omegaPlus fF jJ ext (jJ.smul v x) (jJ.smul v y)
    have hp_exp : ext.gE.mul (ext.gE.mul A B) (ext.gE.mul C D) = omegaPlus fF jJ ext x y := by
      rw [← hp, jJ.add_smul u v x, jJ.add_smul u v y,
          omegaPlus_add_left, omegaPlus_add_right, omegaPlus_add_right]
    have hm_exp : ext.gE.mul (ext.gE.mul A (ext.gE.inv B)) (ext.gE.mul (ext.gE.inv C) D) =
                  omegaPlus fF jJ ext x y := by
      rw [← hm, jJ.add_smul u (fF.neg v) x, jJ.add_smul u (fF.neg v) y,
          j_neg_smul fF jJ v x, j_neg_smul fF jJ v y,
          omegaPlus_add_left, omegaPlus_add_right, omegaPlus_add_right,
          omegaPlus_neg_right, omegaPlus_neg_left, omegaPlus_neg_right,
          omegaPlus_neg_left, g_inv_inv]
    -- Multiply hp_exp by inv(hm_exp): A and D cancel, leaving B² * C² = 1!
    have hmul : ext.gE.mul (ext.gE.mul (ext.gE.mul A B) (ext.gE.mul C D))
                           (ext.gE.inv (ext.gE.mul (ext.gE.mul A (ext.gE.inv B))
                                                   (ext.gE.mul (ext.gE.inv C) D))) =
                ext.gE.one := by
      rw [hp_exp, hm_exp, ext.gE.mul_right_inv]
    have hA : ext.proj.toFun A = (St.groupStruct fF jJ).one := omegaPlus_in_ker fF jJ ext _ _
    have hB : ext.proj.toFun B = (St.groupStruct fF jJ).one := omegaPlus_in_ker fF jJ ext _ _
    have hC : ext.proj.toFun C = (St.groupStruct fF jJ).one := omegaPlus_in_ker fF jJ ext _ _
    have hD : ext.proj.toFun D = (St.groupStruct fF jJ).one := omegaPlus_in_ker fF jJ ext _ _
    have hBC : ext.gE.mul (gTwo ext.gE B) (gTwo ext.gE C) = ext.gE.one := by
      rw [g_mul_inv_rev ext.gE, g_mul_inv_rev ext.gE, g_mul_inv_rev ext.gE,
          g_inv_inv ext.gE, g_inv_inv ext.gE] at hmul
      have hcomm_ker : ∀ p q : E, ext.proj.toFun p = (St.groupStruct fF jJ).one →
          ext.gE.mul p q = ext.gE.mul q p := fun p q hp => ext.central p q hp
      -- Simplify hmul step by step
      have hstep :
          ext.gE.mul (ext.gE.mul (ext.gE.mul A B) (ext.gE.mul C D))
                     (ext.gE.mul (ext.gE.mul (ext.gE.inv D) C) (ext.gE.mul B (ext.gE.inv A))) =
          ext.gE.mul (gTwo ext.gE B) (gTwo ext.gE C) := by
        -- Pull D and D⁻¹ together, then A and A⁻¹ together
        rw [ext.gE.mul_assoc (ext.gE.mul A B) (ext.gE.mul C D),
            ← ext.gE.mul_assoc (ext.gE.mul C D) (ext.gE.mul (ext.gE.inv D) C),
            ext.gE.mul_assoc C D (ext.gE.mul (ext.gE.inv D) C),
            ← ext.gE.mul_assoc D (ext.gE.inv D) C, ext.gE.mul_right_inv, ext.gE.one_mul]
        rw [← ext.gE.mul_assoc (ext.gE.mul A B) (ext.gE.mul C C),
            ext.gE.mul_assoc A B (ext.gE.mul C C),
            hcomm_ker A (ext.gE.mul B (ext.gE.mul C C)) hA,
            ext.gE.mul_assoc (ext.gE.mul B (ext.gE.mul C C)) A (ext.gE.mul B (ext.gE.inv A)),
            ← ext.gE.mul_assoc A B (ext.gE.inv A), hcomm_ker A B hA,
            ext.gE.mul_assoc B A (ext.gE.inv A), ext.gE.mul_right_inv, ext.gE.mul_one]
        rw [ext.gE.mul_assoc B (ext.gE.mul C C) B,
            hcomm_ker (ext.gE.mul C C) B (by rw [ext.proj.map_mul, hC, (St.groupStruct fF jJ).one_mul]),
            ← ext.gE.mul_assoc B B (ext.gE.mul C C)]
        rfl
      rw [← hstep]
      exact hmul
    -- Note B = gTwo (ω(u x, c y)) and C = gTwo (ω(c x, u y))
    have hB_eq : B = gTwo ext.gE (omegaPlus fF jJ ext (jJ.smul u x) (jJ.smul c y)) := by
      show omegaPlus fF jJ ext (jJ.smul u x) (jJ.smul (fF.mul two c) y) = _
      rw [jJ.mul_smul]
      exact omegaPlus_two_smul_right fF jJ ext _ _
    have hC_eq : C = gTwo ext.gE (omegaPlus fF jJ ext (jJ.smul c x) (jJ.smul u y)) := by
      show omegaPlus fF jJ ext (jJ.smul (fF.mul two c) x) (jJ.smul u y) = _
      rw [jJ.mul_smul]
      exact omegaPlus_two_smul_left fF jJ ext _ _
    rw [← hB_eq, ← hC_eq]
    exact hBC
  -- Now specialize hstep1 to x = c⁻¹ • a', y = c⁻¹ • b'
  let t : F := fF.add c (fF.inv c)
  have ht_eq : fF.mul (fF.add (fSq fF c) fF.one) (fF.inv c) = t := by
    rw [f_right_distrib, fF.one_mul]
    show fF.add (fF.mul (fF.mul c c) (fF.inv c)) (fF.inv c) = fF.add c (fF.inv c)
    rw [fF.mul_assoc, fF.mul_inv_cancel c hcnz, f_mul_one]
  have ht_ne_zero : t ≠ fF.zero := by
    intro h0
    have h1 := congrArg (fF.mul c) h0
    rw [fF.left_distrib, fF.mul_inv_cancel c hcnz, f_mul_zero] at h1
    have h2 := f_neg_eq_of_add_eq_zero fF h1
    have h3 : fF.mul c c = fF.neg fF.one := by
      have h4 := congrArg fF.neg h2
      rw [f_neg_neg] at h4
      exact h4
    exact hd4_ne_neg_one h3
  have hstep2 : ∀ x y : J,
      omegaPlus fF jJ ext (jJ.smul t x) y = omegaPlus fF jJ ext x (jJ.smul t y) := by
    intro x y
    show omegaPlus fF jJ ext (jJ.smul (fF.add (fF.mul d d) (fF.inv (fF.mul d d))) x) y =
         omegaPlus fF jJ ext x (jJ.smul (fF.add (fF.mul d d) (fF.inv (fF.mul d d))) y)
    rw [jJ.add_smul, jJ.add_smul, omegaPlus_add_left, omegaPlus_add_right]
    rw [f_inv_mul fF hdnz hdnz]
    rw [omegaPlus_sq_adj fF jJ ext d hdnz x y]
    have hinv_inv : fF.inv (fF.inv d) = d := by
      have hdinv := f_inv_ne_zero fF hdnz
      have h1 : fF.mul (fF.inv d) (fF.inv (fF.inv d)) = fF.mul (fF.inv d) d := by
        rw [fF.mul_inv_cancel _ hdinv, f_inv_mul_cancel fF hdnz]
      have h2 := congrArg (fF.mul d) h1
      rw [← fF.mul_assoc, ← fF.mul_assoc, fF.mul_inv_cancel d hdnz, fF.one_mul, fF.one_mul] at h2
      exact h2
    have h2 := omegaPlus_sq_adj fF jJ ext (fF.inv d) (f_inv_ne_zero fF hdnz) x y
    rw [hinv_inv] at h2
    rw [h2]
    exact hkab _ _ _ _
  -- Combine hstep1 and hstep2: 8 * ω(t • x, y) = 1!
  have h8 : ∀ x y : J,
      gTwo ext.gE (gTwo ext.gE (gTwo ext.gE (omegaPlus fF jJ ext (jJ.smul t x) y))) = ext.gE.one := by
    intro x y
    have h1 := hstep1 (jJ.smul (fF.inv c) x) (jJ.smul (fF.inv c) y)
    rw [← jJ.mul_smul, ← jJ.mul_smul, ← jJ.mul_smul, ← jJ.mul_smul,
        ht_eq, fF.mul_inv_cancel c hcnz, jJ.one_smul, jJ.one_smul] at h1
    rw [← hstep2 x y] at h1
    exact h1
  -- Finally, 8 * t is invertible in F since char(F) ≠ 2 and t ≠ 0!
  let eightT : F := fF.mul two (fF.mul two (fF.mul two t))
  have heightT_ne : eightT ≠ fF.zero :=
    f_mul_ne_zero fF h2 (f_mul_ne_zero fF h2 (f_mul_ne_zero fF h2 ht_ne_zero))
  have hfin := h8 (jJ.smul (fF.inv eightT) a) b
  rw [← omegaPlus_two_smul_left fF jJ ext, ← omegaPlus_two_smul_left fF jJ ext,
      ← omegaPlus_two_smul_left fF jJ ext] at hfin
  rw [← jJ.mul_smul, ← jJ.mul_smul, ← jJ.mul_smul, ← jJ.mul_smul] at hfin
  have hassoc :
      fF.mul (fF.mul (fF.mul (fF.mul two two) two) t) (fF.inv eightT) =
      fF.mul eightT (fF.inv eightT) := by
    show fF.mul (fF.mul (fF.mul (fF.mul two two) two) t) (fF.inv eightT) =
         fF.mul (fF.mul two (fF.mul two (fF.mul two t))) (fF.inv eightT)
    rw [fF.mul_assoc two two two, fF.mul_assoc two (fF.mul two two) t, fF.mul_assoc two two t]
  rw [hassoc, fF.mul_inv_cancel _ heightT_ne, jJ.one_smul] at hfin
  exact hfin

/-- Regime 2 (Characteristic 2, |F| ≥ 8, i.e., F ∉ {F_2, F_4}):
    If 1 + 1 = 0 and ∃ b₁, b₂ ∈ F \ {0, 1} with b₁ ≠ b₂ and b₁ + b₂ ≠ 1,
    then ω⁺ = 1 identically. -/
theorem omega_trivial_char_two
    (h2 : fF.add fF.one fF.one = fF.zero)
    (b₁ b₂ : F)
    (hb1_0 : b₁ ≠ fF.zero) (hb1_1 : b₁ ≠ fF.one)
    (hb2_0 : b₂ ≠ fF.zero) (hb2_1 : b₂ ≠ fF.one)
    (hb12 : b₁ ≠ b₂) (hb12_1 : fF.add b₁ b₂ ≠ fF.one)
    {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (a b : J) :
    omegaPlus fF jJ ext a b = ext.gE.one := by
  -- In char 2, every x + x = 0 in F and in J, and ω² = 1!
  have hadd_self_F : ∀ x : F, fF.add x x = fF.zero := by
    intro x
    have h : fF.add x x = fF.mul (fF.add fF.one fF.one) x := by
      rw [f_right_distrib, fF.one_mul]
    rw [h, h2, f_zero_mul]
  have hsq_add : ∀ x y : F,
      fF.mul (fF.add x y) (fF.add x y) = fF.add (fF.mul x x) (fF.mul y y) := by
    intro x y
    rw [fF.left_distrib, f_right_distrib, f_right_distrib, fF.mul_comm y x]
    rw [fF.add_assoc (fF.mul x x), ← fF.add_assoc (fF.mul x y) (fF.mul x y),
        hadd_self_F, fF.zero_add]
  have homega_sq_one : ∀ x y : J,
      ext.gE.mul (omegaPlus fF jJ ext x y) (omegaPlus fF jJ ext x y) = ext.gE.one := by
    intro x y
    change gTwo ext.gE (omegaPlus fF jJ ext x y) = ext.gE.one
    rw [← omegaPlus_two_smul_left fF jJ ext x y, h2, j_zero_smul]
    rw [omegaPlus_skew fF jJ ext y jJ.zero, omegaPlus_zero_right, g_inv_one]
  -- Key char-2 identity: for any w ∈ F with w ≠ 0 and w + 1 ≠ 0,
  -- ω(w² x, y) * ω(x, w² y) = ω(x, y)
  have hchar2_id : ∀ (w : F), w ≠ fF.zero → fF.add w fF.one ≠ fF.zero →
      ext.gE.mul (omegaPlus fF jJ ext (jJ.smul (fF.mul w w) a) b)
                 (omegaPlus fF jJ ext a (jJ.smul (fF.mul w w) b)) =
      omegaPlus fF jJ ext a b := by
    intro w hw0 hw1
    have h1 := omegaPlus_sq_inv fF jJ ext (fF.add w fF.one) hw1 a b
    rw [hsq_add, fF.one_mul] at h1
    rw [jJ.add_smul, jJ.add_smul, jJ.one_smul, jJ.one_smul,
        omegaPlus_add_left, omegaPlus_add_right, omegaPlus_add_right] at h1
    rw [omegaPlus_sq_inv fF jJ ext w hw0 a b] at h1
    -- h1 says: (ω(a,b) * ω(w² a, b)) * (ω(a, w² b) * ω(a, b)) = ω(a, b)
    -- In the abelian kernel, the two ω(a, b)'s cancel because ω(a, b)² = 1!
    let P := omegaPlus fF jJ ext a b
    let Q := omegaPlus fF jJ ext (jJ.smul (fF.mul w w) a) b
    let R := omegaPlus fF jJ ext a (jJ.smul (fF.mul w w) b)
    have hPker : ext.proj.toFun P = (St.groupStruct fF jJ).one := omegaPlus_in_ker fF jJ ext a b
    have hQker : ext.proj.toFun Q = (St.groupStruct fF jJ).one := omegaPlus_in_ker fF jJ ext _ _
    have hRker : ext.proj.toFun R = (St.groupStruct fF jJ).one := omegaPlus_in_ker fF jJ ext _ _
    have hsimp : ext.gE.mul (ext.gE.mul P Q) (ext.gE.mul R P) = ext.gE.mul Q R := by
      rw [ext.gE.mul_assoc P Q (ext.gE.mul R P), ext.central P _ hPker,
          ext.gE.mul_assoc Q (ext.gE.mul R P) P, ext.gE.mul_assoc R P P,
          homega_sq_one a b, ext.gE.mul_one]
    rw [hsimp] at h1
    exact h1
  -- Verify all 6 non-zero conditions for b₁, b₂, b₁ + b₂
  have hb1_p1 : fF.add b₁ fF.one ≠ fF.zero := by
    intro h
    apply hb1_1
    have h0 := congrArg (fF.add fF.one) h
    rw [fF.add_comm b₁ fF.one, ← fF.add_assoc, hadd_self_F, fF.zero_add, f_add_zero] at h0
    exact h0
  have hb2_p1 : fF.add b₂ fF.one ≠ fF.zero := by
    intro h
    apply hb2_1
    have h0 := congrArg (fF.add fF.one) h
    rw [fF.add_comm b₂ fF.one, ← fF.add_assoc, hadd_self_F, fF.zero_add, f_add_zero] at h0
    exact h0
  have hb12_0 : fF.add b₁ b₂ ≠ fF.zero := by
    intro h
    apply hb12
    have h0 := congrArg (fF.add b₂) h
    rw [fF.add_comm b₁ b₂, ← fF.add_assoc, hadd_self_F, fF.zero_add, f_add_zero] at h0
    exact h0
  have hb12_p1 : fF.add (fF.add b₁ b₂) fF.one ≠ fF.zero := by
    intro h
    apply hb12_1
    have h0 := congrArg (fF.add fF.one) h
    rw [fF.add_comm (fF.add b₁ b₂) fF.one, ← fF.add_assoc, hadd_self_F, fF.zero_add, f_add_zero] at h0
    exact h0
  -- Apply hchar2_id to b₁, b₂, and b₁ + b₂
  have hI1 := hchar2_id b₁ hb1_0 hb1_p1
  have hI2 := hchar2_id b₂ hb2_0 hb2_p1
  have hI3 := hchar2_id (fF.add b₁ b₂) hb12_0 hb12_p1
  rw [hsq_add, jJ.add_smul, jJ.add_smul, omegaPlus_add_left, omegaPlus_add_right] at hI3
  -- Rearrange hI3 = (Q1 * Q2) * (R1 * R2) = (Q1 * R1) * (Q2 * R2) = P * P = 1!
  let Q1 := omegaPlus fF jJ ext (jJ.smul (fF.mul b₁ b₁) a) b
  let Q2 := omegaPlus fF jJ ext (jJ.smul (fF.mul b₂ b₂) a) b
  let R1 := omegaPlus fF jJ ext a (jJ.smul (fF.mul b₁ b₁) b)
  let R2 := omegaPlus fF jJ ext a (jJ.smul (fF.mul b₂ b₂) b)
  have hQ2ker : ext.proj.toFun Q2 = St.one fF jJ := omegaPlus_in_ker fF jJ ext _ _
  have hrearr : ext.gE.mul (ext.gE.mul Q1 Q2) (ext.gE.mul R1 R2) =
                ext.gE.mul (ext.gE.mul Q1 R1) (ext.gE.mul Q2 R2) := by
    rw [ext.gE.mul_assoc Q1 Q2 (ext.gE.mul R1 R2),
        ← ext.gE.mul_assoc Q2 R1 R2, ext.central Q2 R1 hQ2ker,
        ext.gE.mul_assoc R1 Q2 R2, ← ext.gE.mul_assoc Q1 R1 (ext.gE.mul Q2 R2)]
  rw [hrearr, hI1, hI2, homega_sq_one a b] at hI3
  exact hI3.symm

/-- Natural scalar multiplication on J: n · 1. -/
def natOne : Nat → J
  | 0 => jJ.zero
  | n + 1 => jJ.add (natOne n) jJ.one

theorem omegaPlus_natOne_left {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (n : Nat) :
    omegaPlus fF jJ ext (natOne fF jJ n) jJ.one = ext.gE.one := by
  induction n with
  | zero =>
    rw [natOne, omegaPlus_skew fF jJ ext jJ.one jJ.zero, omegaPlus_zero_right, g_inv_one]
  | succ k ih =>
    rw [natOne, omegaPlus_add_left, ih, omegaPlus_self, ext.gE.one_mul]

theorem omegaPlus_natOne_both {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (m n : Nat) :
    omegaPlus fF jJ ext (natOne fF jJ m) (natOne fF jJ n) = ext.gE.one := by
  induction n with
  | zero => exact omegaPlus_zero_right fF jJ ext _
  | succ k ih =>
    rw [natOne, omegaPlus_add_right, ih, omegaPlus_natOne_left, ext.gE.one_mul]

/-- Regime 3 (Prime-field spanned, covering J = F_5):
    If every element of J is a natural multiple of 1, then ω⁺ = 1 identically. -/
theorem omega_trivial_nat_spanned
    (hspan : ∀ a : J, ∃ n : Nat, a = natOne fF jJ n)
    {E : Type v} (ext : CentralExtension (St.groupStruct fF jJ) E)
    (a b : J) :
    omegaPlus fF jJ ext a b = ext.gE.one := by
  rcases hspan a with ⟨m, rfl⟩
  rcases hspan b with ⟨n, rfl⟩
  exact omegaPlus_natOne_both fF jJ ext m n

end OmegaVanishing

/-! ## Section 7: Main Resolution Theorems for Question (Q) -/

/-- Main Theorem 1 (Odd characteristic, F ∉ {F_3, F_5, F_9}):
    For ANY unital division Jordan algebra J over a field F with char(F) ≠ 2
    and ∃ d ∈ F× with d^8 ≠ 1, the rank-one Steinberg group St(J) is centrally closed. -/
theorem st_centrally_closed_char_ne_two
    {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)
    (h2 : fF.add fF.one fF.one ≠ fF.zero)
    (d : F) (hdnz : d ≠ fF.zero) (hd8 : fPow8 fF d ≠ fF.one) :
    CentrallyClosed (St.groupStruct fF jJ) := by
  have hd2 : fF.mul d d ≠ fF.one := by
    intro h
    apply hd8
    show fF.mul (fF.mul (fF.mul d d) (fF.mul d d)) (fF.mul (fF.mul d d) (fF.mul d d)) = fF.one
    rw [h, fF.one_mul, fF.one_mul]
  intro _ ext
  exact st_centrally_closed_of_omega_trivial fF jJ d hdnz hd2
    (fun {_} ext' a b => omega_trivial_char_ne_two fF jJ h2 d hdnz hd8 ext' a b) ext

/-- Main Theorem 2 (Characteristic 2, |F| ≥ 8, i.e., F ∉ {F_2, F_4}):
    For ANY unital division Jordan algebra J over a field F of characteristic 2
    with |F| ≥ 8, the rank-one Steinberg group St(J) is centrally closed. -/
theorem st_centrally_closed_char_two
    {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)
    (h2 : fF.add fF.one fF.one = fF.zero)
    (b₁ b₂ : F)
    (hb1_0 : b₁ ≠ fF.zero) (hb1_1 : b₁ ≠ fF.one)
    (hb2_0 : b₂ ≠ fF.zero) (hb2_1 : b₂ ≠ fF.one)
    (hb12 : b₁ ≠ b₂) (hb12_1 : fF.add b₁ b₂ ≠ fF.one) :
    CentrallyClosed (St.groupStruct fF jJ) := by
  have hb1_sq : fF.mul b₁ b₁ ≠ fF.one := by
    intro h
    apply hb1_1
    have hbb : fF.add b₁ b₁ = fF.zero := by
      have hx : fF.add b₁ b₁ = fF.mul (fF.add fF.one fF.one) b₁ := by
        rw [f_right_distrib, fF.one_mul]
      rw [hx, h2, f_zero_mul]
    have h0 : fF.mul (fF.add b₁ fF.one) (fF.add b₁ fF.one) = fF.zero := by
      rw [fF.left_distrib, f_right_distrib, f_right_distrib, fF.one_mul, f_mul_one, fF.one_mul, h]
      rw [fF.add_assoc fF.one b₁, ← fF.add_assoc b₁ b₁ fF.one, hbb, fF.zero_add, h2]
    have hne : fF.add b₁ fF.one = fF.zero := by
      by_cases h' : fF.add b₁ fF.one = fF.zero
      · exact h'
      · exfalso
        exact f_mul_ne_zero fF h' h' h0
    have h1 := congrArg (fF.add fF.one) hne
    rw [fF.add_comm b₁ fF.one, ← fF.add_assoc, h2, fF.zero_add, f_add_zero] at h1
    exact h1
  intro _ ext
  exact st_centrally_closed_of_omega_trivial fF jJ b₁ hb1_0 hb1_sq
    (fun {_} ext' a b => omega_trivial_char_two fF jJ h2 b₁ b₂ hb1_0 hb1_1 hb2_0 hb2_1 hb12 hb12_1 ext' a b) ext

/-- Main Theorem 3 (Prime-field spanned division Jordan algebras, covering J = F_5):
    If every element of J is a natural multiple of 1 and ∃ c ∈ F× with c² ≠ 1,
    then St(J) is centrally closed. -/
theorem st_centrally_closed_prime_field
    {F : Type u} {J : Type v} (fF : FieldStruct F) (jJ : DivJordanAlg fF J)
    (c : F) (hcnz : c ≠ fF.zero) (hc2 : fF.mul c c ≠ fF.one)
    (hspan : ∀ a : J, ∃ n : Nat, a = natOne fF jJ n) :
    CentrallyClosed (St.groupStruct fF jJ) :=
  st_centrally_closed_of_omega_trivial fF jJ c hcnz hc2
    (fun {_} ext a b => omega_trivial_nat_spanned fF jJ hspan ext a b)

/-! ## Section 8: Concrete Non-Vacuity Witnesses (F_5, F_7, F_8, and 2-dim F_49 over F_7) -/

/-- Any field F is a unital division Jordan algebra over itself via U(b) a = b² a. -/
def fieldAsDivJordan {F : Type u} (fF : FieldStruct F) : DivJordanAlg fF F where
  zero := fF.zero
  one := fF.one
  add := fF.add
  neg := fF.neg
  smul := fF.mul
  U := fun b a => fF.mul (fF.mul b b) a
  jinv := fF.inv
  zero_ne_one := fF.zero_ne_one
  add_assoc := fF.add_assoc
  add_comm := fF.add_comm
  zero_add := fF.zero_add
  add_left_neg := fF.add_left_neg
  smul_add := fF.left_distrib
  add_smul := f_right_distrib fF
  mul_smul := fF.mul_assoc
  one_smul := fF.one_mul
  U_add := fun b a₁ a₂ => fF.left_distrib _ a₁ a₂
  U_smul_arg := fun c b a => by
    rw [← fF.mul_assoc, fF.mul_comm (fF.mul b b) c, fF.mul_assoc]
  U_smul_base := fun c b a => by
    rw [fF.mul_assoc c b, ← fF.mul_assoc b c b, fF.mul_comm b c, fF.mul_assoc c b b,
        ← fF.mul_assoc c c, fF.mul_assoc]
  U_one := fun a => by rw [fF.one_mul, fF.one_mul]
  U_jinv_self := fun b hb => by
    rw [fF.mul_assoc, fF.mul_inv_cancel b hb, f_mul_one]
  U_jinv_cancel_left := fun b a hb => by
    rw [← fF.mul_assoc, fF.mul_assoc (fF.inv b) (fF.inv b),
        ← fF.mul_assoc (fF.inv b) b b, f_inv_mul_cancel fF hb, fF.one_mul,
        f_inv_mul_cancel fF hb, fF.one_mul]
  U_jinv_cancel_right := fun b a hb => by
    rw [← fF.mul_assoc, fF.mul_assoc b b, ← fF.mul_assoc b (fF.inv b),
        fF.mul_inv_cancel b hb, fF.one_mul, fF.mul_inv_cancel b hb, fF.one_mul]
  U_fundamental := fun b x a => by
    -- ((b² x)² a) = b² (x² (b² a))
    have h1 : fF.mul (fF.mul (fF.mul b b) x) (fF.mul (fF.mul b b) x) =
              fF.mul (fF.mul b b) (fF.mul (fF.mul x x) (fF.mul b b)) := by
      rw [fF.mul_assoc (fF.mul b b) x, ← fF.mul_assoc x (fF.mul b b) x,
          fF.mul_comm x (fF.mul b b), fF.mul_assoc (fF.mul b b) x x,
          fF.mul_comm (fF.mul b b) (fF.mul x x)]
    rw [h1, fF.mul_assoc (fF.mul b b) (fF.mul (fF.mul x x) (fF.mul b b)) a,
        fF.mul_assoc (fF.mul x x) (fF.mul b b) a]

/-- Concrete field F_5. -/
def F5Field : FieldStruct (Fin 5) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv := fun a => ⟨(a.val * a.val * a.val) % 5, Nat.mod_lt _ (by decide)⟩
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

theorem st_F5_centrally_closed :
    CentrallyClosed (St.groupStruct F5Field (fieldAsDivJordan F5Field)) := by
  apply st_centrally_closed_prime_field F5Field (fieldAsDivJordan F5Field) ⟨2, by decide⟩
    (by decide) (by decide)
  intro a
  refine ⟨a.val, ?_⟩
  revert a
  decide

/-- Concrete field F_7. -/
def F7Field : FieldStruct (Fin 7) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(7 - a.val) % 7, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 7, Nat.mod_lt _ (by decide)⟩
  inv := fun a => ⟨(a.val * a.val * a.val * a.val * a.val) % 7, Nat.mod_lt _ (by decide)⟩
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

theorem st_F7_centrally_closed :
    CentrallyClosed (St.groupStruct F7Field (fieldAsDivJordan F7Field)) :=
  st_centrally_closed_char_ne_two F7Field (fieldAsDivJordan F7Field)
    (by decide) ⟨3, by decide⟩ (by decide) (by decide)

/-- Concrete field F_8 = F_2[x]/(x^3 + x + 1) encoded on Fin 8 via bit-polynomials. -/
def f8Mul (a b : Fin 8) : Fin 8 :=
  let av := a.val
  let bv := b.val
  let a0 := av % 2; let a1 := (av / 2) % 2; let a2 := (av / 4) % 2
  let b0 := bv % 2; let b1 := (bv / 2) % 2; let b2 := (bv / 4) % 2
  -- Product mod (x^3 + x + 1): x^3 = x + 1, x^4 = x^2 + x
  let p0 := a0 * b0
  let p1 := a0 * b1 + a1 * b0
  let p2 := a0 * b2 + a1 * b1 + a2 * b0
  let p3 := a1 * b2 + a2 * b1
  let p4 := a2 * b2
  let c0 := (p0 + p3) % 2
  let c1 := (p1 + p3 + p4) % 2
  let c2 := (p2 + p4) % 2
  ⟨c0 + 2 * c1 + 4 * c2, by omega⟩

def f8Add (a b : Fin 8) : Fin 8 :=
  let av := a.val; let bv := b.val
  let c0 := (av % 2 + bv % 2) % 2
  let c1 := ((av / 2) % 2 + (bv / 2) % 2) % 2
  let c2 := ((av / 4) % 2 + (bv / 4) % 2) % 2
  ⟨c0 + 2 * c1 + 4 * c2, by omega⟩

def f8Inv (a : Fin 8) : Fin 8 :=
  let a2 := f8Mul a a
  let a4 := f8Mul a2 a2
  f8Mul a2 a4 -- a^6 = a⁻¹ in F_8×

def F8Field : FieldStruct (Fin 8) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f8Add
  neg := id
  mul := f8Mul
  inv := f8Inv
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

theorem st_F8_centrally_closed :
    CentrallyClosed (St.groupStruct F8Field (fieldAsDivJordan F8Field)) :=
  st_centrally_closed_char_two F8Field (fieldAsDivJordan F8Field)
    (by decide) ⟨2, by decide⟩ ⟨4, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete 2-dimensional division Jordan algebra over F_7: F_7[i]/(i^2 + 1).
    (Demonstrates dim_F J > 1.) -/
def f49Add (x y : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (F7Field.add x.1 y.1, F7Field.add x.2 y.2)

def f49Neg (x : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (F7Field.neg x.1, F7Field.neg x.2)

def f49Mul (x y : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (F7Field.add (F7Field.mul x.1 y.1) (F7Field.neg (F7Field.mul x.2 y.2)),
   F7Field.add (F7Field.mul x.1 y.2) (F7Field.mul x.2 y.1))

def f49Inv (x : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  let norm := F7Field.add (F7Field.mul x.1 x.1) (F7Field.mul x.2 x.2)
  let ninv := F7Field.inv norm
  (F7Field.mul x.1 ninv, F7Field.mul (F7Field.neg x.2) ninv)

private theorem f7_neg_add (a b : Fin 7) :
    F7Field.neg (F7Field.add a b) = F7Field.add (F7Field.neg a) (F7Field.neg b) := by
  revert a b; decide

private theorem f7_sub_assoc_helper (a b c d : Fin 7) :
    F7Field.add (F7Field.add a b) (F7Field.add c d) =
    F7Field.add (F7Field.add a c) (F7Field.add b d) := by
  rw [F7Field.add_assoc a b, ← F7Field.add_assoc b c d, F7Field.add_comm b c,
      F7Field.add_assoc c b d, ← F7Field.add_assoc a c]

def F49Field : FieldStruct (Fin 7 × Fin 7) where
  zero := (F7Field.zero, F7Field.zero)
  one := (F7Field.one, F7Field.zero)
  add := f49Add
  neg := f49Neg
  mul := f49Mul
  inv := f49Inv
  zero_ne_one := by decide
  add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ =>
    Prod.ext (F7Field.add_assoc a1 b1 c1) (F7Field.add_assoc a2 b2 c2)
  add_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ =>
    Prod.ext (F7Field.add_comm a1 b1) (F7Field.add_comm a2 b2)
  zero_add := fun ⟨a1, a2⟩ =>
    Prod.ext (F7Field.zero_add a1) (F7Field.zero_add a2)
  add_left_neg := fun ⟨a1, a2⟩ =>
    Prod.ext (F7Field.add_left_neg a1) (F7Field.add_left_neg a2)
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply Prod.ext
    · -- Real part: ((a1 b1 - a2 b2) c1 - (a1 b2 + a2 b1) c2) = (a1 (b1 c1 - b2 c2) - a2 (b1 c2 + b2 c1))
      show F7Field.add
             (F7Field.mul (F7Field.add (F7Field.mul a1 b1) (F7Field.neg (F7Field.mul a2 b2))) c1)
             (F7Field.neg (F7Field.mul (F7Field.add (F7Field.mul a1 b2) (F7Field.mul a2 b1)) c2)) =
           F7Field.add
             (F7Field.mul a1 (F7Field.add (F7Field.mul b1 c1) (F7Field.neg (F7Field.mul b2 c2))))
             (F7Field.neg (F7Field.mul a2 (F7Field.add (F7Field.mul b1 c2) (F7Field.mul b2 c1))))
      rw [f_right_distrib, f_right_distrib, F7Field.left_distrib, F7Field.left_distrib,
          f7_neg_add, f7_neg_add, f_neg_mul, f_mul_neg,
          F7Field.mul_assoc, F7Field.mul_assoc, F7Field.mul_assoc, F7Field.mul_assoc]
      rw [f7_sub_assoc_helper, F7Field.add_comm (F7Field.neg (F7Field.mul a2 (F7Field.mul b2 c1)))]
    · -- Imag part: ((a1 b1 - a2 b2) c2 + (a1 b2 + a2 b1) c1) = (a1 (b1 c2 + b2 c1) + a2 (b1 c1 - b2 c2))
      show F7Field.add
             (F7Field.mul (F7Field.add (F7Field.mul a1 b1) (F7Field.neg (F7Field.mul a2 b2))) c2)
             (F7Field.mul (F7Field.add (F7Field.mul a1 b2) (F7Field.mul a2 b1)) c1) =
           F7Field.add
             (F7Field.mul a1 (F7Field.add (F7Field.mul b1 c2) (F7Field.mul b2 c1)))
             (F7Field.mul a2 (F7Field.add (F7Field.mul b1 c1) (F7Field.neg (F7Field.mul b2 c2))))
      rw [f_right_distrib, f_right_distrib, F7Field.left_distrib, F7Field.left_distrib,
          f_neg_mul, f_mul_neg,
          F7Field.mul_assoc, F7Field.mul_assoc, F7Field.mul_assoc, F7Field.mul_assoc]
      rw [f7_sub_assoc_helper, F7Field.add_comm (F7Field.neg (F7Field.mul a2 (F7Field.mul b2 c2)))]
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    apply Prod.ext
    · show F7Field.add (F7Field.mul a1 b1) (F7Field.neg (F7Field.mul a2 b2)) =
           F7Field.add (F7Field.mul b1 a1) (F7Field.neg (F7Field.mul b2 a2))
      rw [F7Field.mul_comm a1 b1, F7Field.mul_comm a2 b2]
    · show F7Field.add (F7Field.mul a1 b2) (F7Field.mul a2 b1) =
           F7Field.add (F7Field.mul b1 a2) (F7Field.mul b2 a1)
      rw [F7Field.mul_comm a1 b2, F7Field.mul_comm a2 b1, F7Field.add_comm]
  one_mul := fun ⟨a1, a2⟩ => by
    revert a1 a2
    decide
  left_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply Prod.ext
    · show F7Field.add (F7Field.mul a1 (F7Field.add b1 c1))
                       (F7Field.neg (F7Field.mul a2 (F7Field.add b2 c2))) =
           F7Field.add (F7Field.add (F7Field.mul a1 b1) (F7Field.neg (F7Field.mul a2 b2)))
                       (F7Field.add (F7Field.mul a1 c1) (F7Field.neg (F7Field.mul a2 c2)))
      rw [F7Field.left_distrib, F7Field.left_distrib, f7_neg_add]
      exact (f7_sub_assoc_helper _ _ _ _).symm
    · show F7Field.add (F7Field.mul a1 (F7Field.add b2 c2)) (F7Field.mul a2 (F7Field.add b1 c1)) =
           F7Field.add (F7Field.add (F7Field.mul a1 b2) (F7Field.mul a2 b1))
                       (F7Field.add (F7Field.mul a1 c2) (F7Field.mul a2 c1))
      rw [F7Field.left_distrib, F7Field.left_distrib]
      exact (f7_sub_assoc_helper _ _ _ _).symm
  mul_inv_cancel := fun ⟨a1, a2⟩ h => by
    have h' : ¬(a1 = F7Field.zero ∧ a2 = F7Field.zero) := by
      intro ⟨h1, h2⟩; exact h (Prod.ext h1 h2)
    revert h'
    revert a1 a2
    decide

def F49OverF7 : DivJordanAlg F7Field (Fin 7 × Fin 7) :=
  let j49 := fieldAsDivJordan F49Field
  { zero := j49.zero
    one := j49.one
    add := j49.add
    neg := j49.neg
    smul := fun c x => f49Mul (c, F7Field.zero) x
    U := j49.U
    jinv := j49.jinv
    zero_ne_one := j49.zero_ne_one
    add_assoc := j49.add_assoc
    add_comm := j49.add_comm
    zero_add := j49.zero_add
    add_left_neg := j49.add_left_neg
    smul_add := fun c a b => j49.smul_add (c, F7Field.zero) a b
    add_smul := fun c d a => by
      have h : (F7Field.add c d, F7Field.zero) = f49Add (c, F7Field.zero) (d, F7Field.zero) :=
        Prod.ext rfl (F7Field.zero_add F7Field.zero).symm
      rw [h]
      exact j49.add_smul (c, F7Field.zero) (d, F7Field.zero) a
    mul_smul := fun c d a => by
      have h : (F7Field.mul c d, F7Field.zero) = f49Mul (c, F7Field.zero) (d, F7Field.zero) := by
        revert c d; decide
      rw [h]
      exact j49.mul_smul (c, F7Field.zero) (d, F7Field.zero) a
    one_smul := fun a => j49.one_smul a
    U_add := j49.U_add
    U_smul_arg := fun c b a => j49.U_smul_arg (c, F7Field.zero) b a
    U_smul_base := fun c b a => by
      have h : (F7Field.mul c c, F7Field.zero) = f49Mul (c, F7Field.zero) (c, F7Field.zero) := by
        revert c; decide
      rw [h]
      exact j49.U_smul_base (c, F7Field.zero) b a
    U_one := j49.U_one
    U_jinv_self := j49.U_jinv_self
    U_jinv_cancel_left := j49.U_jinv_cancel_left
    U_jinv_cancel_right := j49.U_jinv_cancel_right
    U_fundamental := j49.U_fundamental }

theorem st_F49OverF7_centrally_closed :
    CentrallyClosed (St.groupStruct F7Field F49OverF7) :=
  st_centrally_closed_char_ne_two F7Field F49OverF7
    (by decide) ⟨3, by decide⟩ (by decide) (by decide)

end JordanSteinberg

#print axioms JordanSteinberg.st_perfect
#print axioms JordanSteinberg.st_centrally_closed_of_omega_trivial
#print axioms JordanSteinberg.st_centrally_closed_char_ne_two
#print axioms JordanSteinberg.st_centrally_closed_char_two
#print axioms JordanSteinberg.st_centrally_closed_prime_field
#print axioms JordanSteinberg.st_F5_centrally_closed
#print axioms JordanSteinberg.st_F7_centrally_closed
#print axioms JordanSteinberg.st_F8_centrally_closed
#print axioms JordanSteinberg.st_F49OverF7_centrally_closed
