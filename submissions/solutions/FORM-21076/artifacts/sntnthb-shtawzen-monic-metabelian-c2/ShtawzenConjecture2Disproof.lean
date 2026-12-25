/-!
# Disproof of Conjecture 2 from Shtawzen (2022)

Reference:
  Oliver V. Shtawzen, "On Some Applications and Open Problems about (m-Groups)",
  Galoitica: Journal of Mathematical Structures and Applications (GJMSA),
  Vol. 1, No. 1, pp. 48-51 (2022), DOI: 10.54216/gjmsa.010105.

Verbatim Conjecture 2 (pp. 50-51):
  "Let G be a monic group then G is meta abelian if and only if G_m and G_n are meta abelian."

We construct an explicit finite monic group G = Heis(F_7) ⋊ (C_2 × C_3) of order
|G| = 2058 = 2 * 3 * 7^3 with m = 2 and n = 3 (satisfying 2 | 2058, 3 | 2058,
gcd(2, 3) = 1, and both G_2 and G_3 closed under multiplication) such that:
  1. G_2 = Heis(F_7) ⋊ C_3 (order 1029) is metabelian,
  2. G_3 = Heis(F_7) ⋊ C_2 (order 686) is metabelian,
  3. G is NOT metabelian: there exist x, y, u, v in G with [[x, y], [u, v]] ≠ 1.

Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace ShtawzenConjecture2

/-! ## 1. General Finite Group Definitions -/

/-- A finite group equipped with an explicit bijection to `Fin card`. -/
structure FinGroup where
  Carrier : Type
  card : Nat
  toFin : Carrier → Fin card
  fromFin : Fin card → Carrier
  left_inv : ∀ x, fromFin (toFin x) = x
  right_inv : ∀ i, toFin (fromFin i) = i
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one
  mul_right_inv : ∀ x, mul x (inv x) = one

/-- Group exponentiation `x^k`. -/
def FinGroup.pow (G : FinGroup) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | k + 1 => G.mul (G.pow x k) x

/-- Group commutator `[x, y] = x⁻¹ y⁻¹ x y`. -/
def FinGroup.comm (G : FinGroup) (x y : G.Carrier) : G.Carrier :=
  G.mul (G.mul (G.inv x) (G.inv y)) (G.mul x y)

/-- Membership in the `m`-th power subset `G_m = {x^m | x ∈ G}`. -/
def IsPowerOf (G : FinGroup) (m : Nat) (w : G.Carrier) : Prop :=
  ∃ x : G.Carrier, G.pow x m = w

/-- Shtawzen (2022): `G` is an `m`-group (`m`-power closed) iff
    `∀ x, y ∈ G, ∃ z ∈ G, x^m y^m = z^m`. -/
def IsMGroup (G : FinGroup) (m : Nat) : Prop :=
  ∀ x y : G.Carrier, ∃ z : G.Carrier, G.mul (G.pow x m) (G.pow y m) = G.pow z m

/-- Shtawzen (2022), Definition [1] (p. 48):
    `G` is a monic group with respect to `m, n` iff `G` is an `m`-group with `m | |G|`,
    `G` is an `n`-group with `n | |G|`, and `gcd(m, n) = 1`. -/
def IsMonicGroup (G : FinGroup) (m n : Nat) : Prop :=
  IsMGroup G m ∧ m ∣ G.card ∧ IsMGroup G n ∧ n ∣ G.card ∧ Nat.gcd m n = 1

/-- Subgroup predicate inside `G`. -/
def IsSubgroup (G : FinGroup) (P : G.Carrier → Prop) : Prop :=
  P G.one ∧
  (∀ x y, P x → P y → P (G.mul x y)) ∧
  (∀ x, P x → P (G.inv x))

/-- A subgroup `P ≤ G` is metabelian iff it contains a normal abelian subgroup `A ⊴ P`
    such that `P / A` is abelian (equivalently, every commutator `[x, y]` of elements
    in `P` lies in `A`). -/
def IsMetabelianSubgroup (G : FinGroup) (P : G.Carrier → Prop) : Prop :=
  ∃ A : G.Carrier → Prop,
    IsSubgroup G A ∧
    (∀ a, A a → P a) ∧
    (∀ g a, P g → A a → A (G.mul (G.mul g a) (G.inv g))) ∧
    (∀ a b, A a → A b → G.mul a b = G.mul b a) ∧
    (∀ x y, P x → P y → A (G.comm x y))

/-- A group `G` is metabelian iff `G` itself (as a subgroup of `G`) is metabelian. -/
def IsMetabelian (G : FinGroup) : Prop :=
  IsMetabelianSubgroup G (fun _ => True)

/-- In any metabelian subgroup `P ≤ G`, every double commutator `[[x, y], [u, v]]` is `1`. -/
theorem metabelian_comm_comm_eq_one (G : FinGroup) (P : G.Carrier → Prop)
    (hM : IsMetabelianSubgroup G P)
    (x y u v : G.Carrier) (hx : P x) (hy : P y) (hu : P u) (hv : P v) :
    G.comm (G.comm x y) (G.comm u v) = G.one := by
  rcases hM with ⟨A, _, _, _, hAb, hComm⟩
  have h1 : A (G.comm x y) := hComm x y hx hy
  have h2 : A (G.comm u v) := hComm u v hu hv
  have hmul : G.mul (G.comm x y) (G.comm u v) = G.mul (G.comm u v) (G.comm x y) :=
    hAb _ _ h1 h2
  change G.mul (G.mul (G.inv (G.comm x y)) (G.inv (G.comm u v)))
      (G.mul (G.comm x y) (G.comm u v)) = G.one
  rw [hmul, G.mul_assoc, ← G.mul_assoc (G.inv (G.comm u v)) (G.comm u v) (G.comm x y),
      G.mul_left_inv, G.one_mul, G.mul_left_inv]

/-! ## 2. Explicit Construction of `G = Heis(F_7) ⋊ (C_2 × C_3)` -/

/-- Elements of `G = Heis(F_7) ⋊ (C_2 × C_3)` represented as 5-tuples
    `(a, b, c, s, t) ∈ Fin 7 × Fin 7 × Fin 7 × Fin 2 × Fin 3`. -/
structure Elem where
  a : Fin 7
  b : Fin 7
  c : Fin 7
  s : Fin 2
  t : Fin 3
  deriving DecidableEq

/-- Scaling factor `λ(s) ∈ {1, 6} ⊂ Z/7Z` (order 2). -/
def lam (s : Nat) : Nat :=
  if s % 2 = 0 then 1 else 6

/-- Scaling factor `μ(t) ∈ {1, 2, 4} ⊂ Z/7Z` (order 3). -/
def mu (t : Nat) : Nat :=
  if t % 3 = 0 then 1 else if t % 3 = 1 then 2 else 4

def eOne : Elem :=
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩

def eMul (x y : Elem) : Elem :=
  let l := lam x.s.val
  let m := mu x.t.val
  let a2 := (l * y.a.val) % 7
  let b2 := (m * y.b.val) % 7
  let c2 := (l * m * y.c.val) % 7
  { a := ⟨(x.a.val + a2) % 7, Nat.mod_lt _ (by decide)⟩
    b := ⟨(x.b.val + b2) % 7, Nat.mod_lt _ (by decide)⟩
    c := ⟨(x.c.val + c2 + x.a.val * b2) % 7, Nat.mod_lt _ (by decide)⟩
    s := ⟨(x.s.val + y.s.val) % 2, Nat.mod_lt _ (by decide)⟩
    t := ⟨(x.t.val + y.t.val) % 3, Nat.mod_lt _ (by decide)⟩ }

def eInv (x : Elem) : Elem :=
  let si := (2 - x.s.val) % 2
  let ti := (3 - x.t.val) % 3
  let l := lam si
  let m := mu ti
  let ai := (7 - x.a.val) % 7
  let bi := (7 - x.b.val) % 7
  let ci := (x.a.val * x.b.val + 7 - x.c.val) % 7
  { a := ⟨(l * ai) % 7, Nat.mod_lt _ (by decide)⟩
    b := ⟨(m * bi) % 7, Nat.mod_lt _ (by decide)⟩
    c := ⟨(l * m * ci) % 7, Nat.mod_lt _ (by decide)⟩
    s := ⟨si, Nat.mod_lt _ (by decide)⟩
    t := ⟨ti, Nat.mod_lt _ (by decide)⟩ }

/-! ### Helper arithmetic lemmas for `lam`, `mu`, and mod 7 -/

private theorem lam_0 : lam 0 = 1 := rfl
private theorem lam_1 : lam 1 = 6 := rfl
private theorem mu_0 : mu 0 = 1 := rfl
private theorem mu_1 : mu 1 = 2 := rfl
private theorem mu_2 : mu 2 = 4 := rfl

private theorem lam_add (s1 s2 : Nat) :
    lam ((s1 + s2) % 2) % 7 = (lam s1 * lam s2) % 7 := by
  have h1 : s1 % 2 = 0 ∨ s1 % 2 = 1 := by omega
  have h2 : s2 % 2 = 0 ∨ s2 % 2 = 1 := by omega
  unfold lam
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have h3 : (s1 + s2) % 2 % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (s1 + s2) % 2 % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (s1 + s2) % 2 % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (s1 + s2) % 2 % 2 = 0 := by omega
    simp [h1, h2, h3]

private theorem mu_add (t1 t2 : Nat) :
    mu ((t1 + t2) % 3) % 7 = (mu t1 * mu t2) % 7 := by
  have h1 : t1 % 3 = 0 ∨ t1 % 3 = 1 ∨ t1 % 3 = 2 := by omega
  have h2 : t2 % 3 = 0 ∨ t2 % 3 = 1 ∨ t2 % 3 = 2 := by omega
  unfold mu
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · have h3 : (t1 + t2) % 3 % 3 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 2 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 2 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 2 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (t1 + t2) % 3 % 3 = 1 := by omega
    simp [h1, h2, h3]

private theorem elem_ext {x y : Elem}
    (ha : x.a.val = y.a.val) (hb : x.b.val = y.b.val) (hc : x.c.val = y.c.val)
    (hs : x.s.val = y.s.val) (ht : x.t.val = y.t.val) : x = y := by
  cases x; cases y
  simp only [Elem.mk.injEq]
  exact ⟨Fin.ext ha, Fin.ext hb, Fin.ext hc, Fin.ext hs, Fin.ext ht⟩

private theorem mod7_eq_add {x1 x2 y1 y2 : Nat}
    (hx : x1 % 7 = x2 % 7) (hy : y1 % 7 = y2 % 7) :
    (x1 + y1) % 7 = (x2 + y2) % 7 := by
  rw [Nat.add_mod, hx, hy, ← Nat.add_mod]

private theorem mod7_eq_mul {x1 x2 y1 y2 : Nat}
    (hx : x1 % 7 = x2 % 7) (hy : y1 % 7 = y2 % 7) :
    (x1 * y1) % 7 = (x2 * y2) % 7 := by
  rw [Nat.mul_mod, hx, hy, ← Nat.mul_mod]

/-! ### Group axioms for `Elem` -/

theorem eOne_mul (x : Elem) : eMul eOne x = x := by
  apply elem_ext
  · simp [eMul, eOne, lam_0, Nat.mod_eq_of_lt x.a.isLt]
  · simp [eMul, eOne, mu_0, Nat.mod_eq_of_lt x.b.isLt]
  · simp [eMul, eOne, lam_0, mu_0, Nat.mod_eq_of_lt x.c.isLt]
  · simp [eMul, eOne, Nat.mod_eq_of_lt x.s.isLt]
  · simp [eMul, eOne, Nat.mod_eq_of_lt x.t.isLt]

theorem eMul_one (x : Elem) : eMul x eOne = x := by
  apply elem_ext
  · simp [eMul, eOne, Nat.mod_eq_of_lt x.a.isLt]
  · simp [eMul, eOne, Nat.mod_eq_of_lt x.b.isLt]
  · simp [eMul, eOne, Nat.mod_eq_of_lt x.c.isLt]
  · simp [eMul, eOne, Nat.mod_eq_of_lt x.s.isLt]
  · simp [eMul, eOne, Nat.mod_eq_of_lt x.t.isLt]

private theorem ab_assoc_mod7 (l1 l2 l12 a1 a2 a3 : Nat) (hl : l12 % 7 = (l1 * l2) % 7) :
    ((a1 + l1 * a2 % 7) % 7 + l12 * a3 % 7) % 7 =
    (a1 + l1 * ((a2 + l2 * a3 % 7) % 7) % 7) % 7 := by
  have hL : ((a1 + l1 * a2 % 7) % 7 + l12 * a3 % 7) % 7 = (a1 + l1 * a2 + l1 * l2 * a3) % 7 := by
    apply mod7_eq_add
    · rw [Nat.mod_mod]
      exact mod7_eq_add rfl (Nat.mod_mod _ _)
    · rw [Nat.mod_mod]
      exact mod7_eq_mul hl rfl
  have hR : (a1 + l1 * ((a2 + l2 * a3 % 7) % 7) % 7) % 7 = (a1 + l1 * (a2 + l2 * a3)) % 7 := by
    apply mod7_eq_add rfl
    rw [Nat.mod_mod]
    apply mod7_eq_mul rfl
    rw [Nat.mod_mod]
    exact mod7_eq_add rfl (Nat.mod_mod _ _)
  rw [hL, hR]
  congr 1
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem c_assoc_mod7 (l1 l2 m1 m2 l12 m12 a1 a2 b2 b3 c1 c2 c3 : Nat)
    (hl : l12 % 7 = (l1 * l2) % 7) (hm : m12 % 7 = (m1 * m2) % 7) :
    ((c1 + l1 * m1 * c2 % 7 + a1 * (m1 * b2 % 7)) % 7 +
      l12 * m12 * c3 % 7 +
      (a1 + l1 * a2 % 7) % 7 * (m12 * b3 % 7)) % 7 =
    (c1 + l1 * m1 * ((c2 + l2 * m2 * c3 % 7 + a2 * (m2 * b3 % 7)) % 7) % 7 +
      a1 * (m1 * ((b2 + m2 * b3 % 7) % 7) % 7)) % 7 := by
  have hL : ((c1 + l1 * m1 * c2 % 7 + a1 * (m1 * b2 % 7)) % 7 +
      l12 * m12 * c3 % 7 +
      (a1 + l1 * a2 % 7) % 7 * (m12 * b3 % 7)) % 7 =
    (c1 + l1 * m1 * c2 + a1 * (m1 * b2) + l1 * l2 * (m1 * m2) * c3 +
      (a1 + l1 * a2) * (m1 * m2 * b3)) % 7 := by
    apply mod7_eq_add
    · apply mod7_eq_add
      · rw [Nat.mod_mod]
        apply mod7_eq_add
        · exact mod7_eq_add rfl (Nat.mod_mod _ _)
        · exact mod7_eq_mul rfl (Nat.mod_mod _ _)
      · rw [Nat.mod_mod]
        exact mod7_eq_mul (mod7_eq_mul hl hm) rfl
    · apply mod7_eq_mul
      · rw [Nat.mod_mod]
        exact mod7_eq_add rfl (Nat.mod_mod _ _)
      · rw [Nat.mod_mod]
        exact mod7_eq_mul hm rfl
  have hR : (c1 + l1 * m1 * ((c2 + l2 * m2 * c3 % 7 + a2 * (m2 * b3 % 7)) % 7) % 7 +
      a1 * (m1 * ((b2 + m2 * b3 % 7) % 7) % 7)) % 7 =
    (c1 + l1 * m1 * (c2 + l2 * m2 * c3 + a2 * (m2 * b3)) +
      a1 * (m1 * (b2 + m2 * b3))) % 7 := by
    apply mod7_eq_add
    · apply mod7_eq_add rfl
      rw [Nat.mod_mod]
      apply mod7_eq_mul rfl
      rw [Nat.mod_mod]
      apply mod7_eq_add
      · exact mod7_eq_add rfl (Nat.mod_mod _ _)
      · exact mod7_eq_mul rfl (Nat.mod_mod _ _)
    · apply mod7_eq_mul rfl
      rw [Nat.mod_mod]
      apply mod7_eq_mul rfl
      rw [Nat.mod_mod]
      exact mod7_eq_add rfl (Nat.mod_mod _ _)
  rw [hL, hR]
  congr 1
  have p1 : l1 * l2 * (m1 * m2) * c3 = l1 * m1 * (l2 * m2 * c3) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have p2 : (a1 + l1 * a2) * (m1 * m2 * b3) = a1 * (m1 * (m2 * b3)) + l1 * m1 * (a2 * (m2 * b3)) := by
    rw [Nat.add_mul]
    have q1 : a1 * (m1 * m2 * b3) = a1 * (m1 * (m2 * b3)) := by simp only [Nat.mul_assoc]
    have q2 : l1 * a2 * (m1 * m2 * b3) = l1 * m1 * (a2 * (m2 * b3)) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [q1, q2]
  rw [p1, p2, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem eMul_assoc (x y z : Elem) : eMul (eMul x y) z = eMul x (eMul y z) := by
  apply elem_ext
  · simp only [eMul]
    exact ab_assoc_mod7 (lam x.s.val) (lam y.s.val) (lam ((x.s.val + y.s.val) % 2))
      x.a.val y.a.val z.a.val (lam_add x.s.val y.s.val)
  · simp only [eMul]
    exact ab_assoc_mod7 (mu x.t.val) (mu y.t.val) (mu ((x.t.val + y.t.val) % 3))
      x.b.val y.b.val z.b.val (mu_add x.t.val y.t.val)
  · simp only [eMul]
    exact c_assoc_mod7 (lam x.s.val) (lam y.s.val) (mu x.t.val) (mu y.t.val)
      (lam ((x.s.val + y.s.val) % 2)) (mu ((x.t.val + y.t.val) % 3))
      x.a.val y.a.val y.b.val z.b.val x.c.val y.c.val z.c.val
      (lam_add x.s.val y.s.val) (mu_add x.t.val y.t.val)
  · simp only [eMul]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod x.s.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  · simp only [eMul]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod x.t.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem c_left_inv_mod7 (li mi a b c : Nat) (ha : a < 7) (hc : c < 7) :
    (li * mi * ((a * b + 7 - c) % 7) % 7 +
      li * mi * c % 7 +
      li * ((7 - a) % 7) % 7 * (mi * b % 7)) % 7 = 0 := by
  have h1 : (li * mi * ((a * b + 7 - c) % 7) % 7 +
      li * mi * c % 7 +
      li * ((7 - a) % 7) % 7 * (mi * b % 7)) % 7 =
    (li * mi * ((a * b + 7 - c) + c + (7 - a) * b)) % 7 := by
    have hstep : (li * mi * ((a * b + 7 - c) % 7) % 7 +
        li * mi * c % 7 +
        li * ((7 - a) % 7) % 7 * (mi * b % 7)) % 7 =
      (li * mi * (a * b + 7 - c) + li * mi * c + li * (7 - a) * (mi * b)) % 7 := by
      apply mod7_eq_add
      · apply mod7_eq_add
        · rw [Nat.mod_mod]
          exact mod7_eq_mul rfl (Nat.mod_mod _ _)
        · exact Nat.mod_mod _ _
      · apply mod7_eq_mul
        · rw [Nat.mod_mod]
          exact mod7_eq_mul rfl (Nat.mod_mod _ _)
        · exact Nat.mod_mod _ _
    rw [hstep]
    congr 1
    have hterm : li * (7 - a) * (mi * b) = li * mi * ((7 - a) * b) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hterm, ← Nat.mul_add, ← Nat.mul_add]
  rw [h1]
  have hsum : (a * b + 7 - c) + c + (7 - a) * b = 7 * (1 + b) := by
    have hsub : a * b + 7 - c + c = a * b + 7 := by omega
    have hmul : (7 - a) * b + a * b = 7 * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    omega
  rw [hsum]
  have h7 : li * mi * (7 * (1 + b)) = 7 * (li * mi * (1 + b)) := by
    simp only [Nat.mul_assoc, Nat.mul_comm]
  rw [h7, Nat.mul_mod_right]

theorem eMul_left_inv (x : Elem) : eMul (eInv x) x = eOne := by
  have ha := x.a.isLt; have hb := x.b.isLt; have hc := x.c.isLt
  have hs := x.s.isLt; have ht := x.t.isLt
  apply elem_ext
  · simp only [eMul, eInv, eOne]
    have h1 : (lam ((2 - x.s.val) % 2) * ((7 - x.a.val) % 7) % 7 +
        lam ((2 - x.s.val) % 2) * x.a.val % 7) % 7 =
      (lam ((2 - x.s.val) % 2) * (7 - x.a.val) + lam ((2 - x.s.val) % 2) * x.a.val) % 7 := by
      apply mod7_eq_add
      · rw [Nat.mod_mod]; exact mod7_eq_mul rfl (Nat.mod_mod _ _)
      · exact Nat.mod_mod _ _
    rw [h1, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt ha), Nat.mul_mod_left]
  · simp only [eMul, eInv, eOne]
    have h2 : (mu ((3 - x.t.val) % 3) * ((7 - x.b.val) % 7) % 7 +
        mu ((3 - x.t.val) % 3) * x.b.val % 7) % 7 =
      (mu ((3 - x.t.val) % 3) * (7 - x.b.val) + mu ((3 - x.t.val) % 3) * x.b.val) % 7 := by
      apply mod7_eq_add
      · rw [Nat.mod_mod]; exact mod7_eq_mul rfl (Nat.mod_mod _ _)
      · exact Nat.mod_mod _ _
    rw [h2, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hb), Nat.mul_mod_left]
  · simp only [eMul, eInv, eOne]
    exact c_left_inv_mod7 (lam ((2 - x.s.val) % 2)) (mu ((3 - x.t.val) % 3))
      x.a.val x.b.val x.c.val ha hc
  · simp only [eMul, eInv, eOne]; omega
  · simp only [eMul, eInv, eOne]; omega

theorem eMul_right_inv (x : Elem) : eMul x (eInv x) = eOne := by
  have h1 : eMul (eInv (eInv x)) (eInv x) = eOne := eMul_left_inv (eInv x)
  have h2 : eMul (eInv x) x = eOne := eMul_left_inv x
  calc eMul x (eInv x)
      = eMul eOne (eMul x (eInv x)) := (eOne_mul _).symm
    _ = eMul (eMul (eInv (eInv x)) (eInv x)) (eMul x (eInv x)) := by rw [h1]
    _ = eMul (eInv (eInv x)) (eMul (eInv x) (eMul x (eInv x))) := by rw [eMul_assoc]
    _ = eMul (eInv (eInv x)) (eMul (eMul (eInv x) x) (eInv x)) := by rw [eMul_assoc]
    _ = eMul (eInv (eInv x)) (eMul eOne (eInv x)) := by rw [h2]
    _ = eMul (eInv (eInv x)) (eInv x) := by rw [eOne_mul]
    _ = eOne := h1

/-! ### Explicit bijection `Elem ≃ Fin 2058` -/

def elemToFin (x : Elem) : Fin 2058 :=
  ⟨(((x.a.val * 7 + x.b.val) * 7 + x.c.val) * 2 + x.s.val) * 3 + x.t.val, by
    have ha := x.a.isLt; have hb := x.b.isLt; have hc := x.c.isLt
    have hs := x.s.isLt; have ht := x.t.isLt
    omega⟩

def elemFromFin (i : Fin 2058) : Elem :=
  let v := i.val
  let t := v % 3
  let v1 := v / 3
  let s := v1 % 2
  let v2 := v1 / 2
  let c := v2 % 7
  let v3 := v2 / 7
  let b := v3 % 7
  let a := v3 / 7
  { a := ⟨a, by omega⟩
    b := ⟨b, Nat.mod_lt _ (by decide)⟩
    c := ⟨c, Nat.mod_lt _ (by decide)⟩
    s := ⟨s, Nat.mod_lt _ (by decide)⟩
    t := ⟨t, Nat.mod_lt _ (by decide)⟩ }

theorem elem_left_inv (x : Elem) : elemFromFin (elemToFin x) = x := by
  have ha := x.a.isLt; have hb := x.b.isLt; have hc := x.c.isLt
  have hs := x.s.isLt; have ht := x.t.isLt
  apply elem_ext <;> simp only [elemFromFin, elemToFin] <;> omega

theorem elem_right_inv (i : Fin 2058) : elemToFin (elemFromFin i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [elemToFin, elemFromFin]
  omega

/-- The counterexample finite group `G = Heis(F_7) ⋊ (C_2 × C_3)` of order `2058`. -/
def G : FinGroup where
  Carrier := Elem
  card := 2058
  toFin := elemToFin
  fromFin := elemFromFin
  left_inv := elem_left_inv
  right_inv := elem_right_inv
  one := eOne
  mul := eMul
  inv := eInv
  mul_assoc := eMul_assoc
  one_mul := eOne_mul
  mul_one := eMul_one
  mul_left_inv := eMul_left_inv
  mul_right_inv := eMul_right_inv

/-! ## 3. Exact Characterization of `G_2` and `G_3` -/

private theorem pow2_eq (x : Elem) : G.pow x 2 = eMul x x := by
  simp [FinGroup.pow, G, eOne_mul]

private theorem pow3_eq (x : Elem) : G.pow x 3 = eMul (eMul x x) x := by
  simp [FinGroup.pow, G, eOne_mul]

/-- Explicit square root inside `G_2 = {x | x.s = 0}`. -/
def sqrtG2 (g : Elem) : Elem :=
  let t' := (2 * g.t.val) % 3
  let a' := (4 * g.a.val) % 7
  let inv1m := if t' = 0 then 4 else if t' = 1 then 5 else 3
  let b' := (inv1m * g.b.val) % 7
  let c' := (inv1m * (g.c.val + 7 - (a' * (mu t' * b' % 7)) % 7)) % 7
  { a := ⟨a', Nat.mod_lt _ (by decide)⟩
    b := ⟨b', Nat.mod_lt _ (by decide)⟩
    c := ⟨c', Nat.mod_lt _ (by decide)⟩
    s := ⟨0, by decide⟩
    t := ⟨t', Nat.mod_lt _ (by decide)⟩ }

private theorem sqrt_c_helper (k m c p : Nat) (hc : c < 7) (hkm : (k * (1 + m)) % 7 = 1) :
    ((k * (c + 7 - p % 7)) % 7 + m * ((k * (c + 7 - p % 7)) % 7) % 7 + p) % 7 = c := by
  have h1 : ((k * (c + 7 - p % 7)) % 7 + m * ((k * (c + 7 - p % 7)) % 7) % 7 + p) % 7 =
      (k * (1 + m) * (c + 7 - p % 7) + p) % 7 := by
    have hstep : ((k * (c + 7 - p % 7)) % 7 + m * ((k * (c + 7 - p % 7)) % 7) % 7 + p) % 7 =
        (k * (c + 7 - p % 7) + m * (k * (c + 7 - p % 7)) + p) % 7 := by
      apply mod7_eq_add _ rfl
      apply mod7_eq_add (Nat.mod_mod _ _)
      rw [Nat.mod_mod]
      exact mod7_eq_mul rfl (Nat.mod_mod _ _)
    rw [hstep]
    congr 1
    have hfac : k * (c + 7 - p % 7) + m * (k * (c + 7 - p % 7)) =
        k * (1 + m) * (c + 7 - p % 7) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_left_comm m k, ← Nat.mul_assoc]
    rw [hfac]
  rw [h1]
  have h2 : (k * (1 + m) * (c + 7 - p % 7) + p) % 7 = (1 * (c + 7 - p % 7) + p) % 7 := by
    apply mod7_eq_add _ rfl
    exact mod7_eq_mul hkm rfl
  rw [h2, Nat.one_mul]
  omega

theorem sqrtG2_sq (g : Elem) (hs : g.s.val = 0) : eMul (sqrtG2 g) (sqrtG2 g) = g := by
  have ha := g.a.isLt; have hb := g.b.isLt; have hc := g.c.isLt; have ht := g.t.isLt
  have htc : g.t.val = 0 ∨ g.t.val = 1 ∨ g.t.val = 2 := by omega
  apply elem_ext
  · simp [eMul, sqrtG2, lam]; omega
  · rcases htc with h0 | h1 | h2
    · simp [eMul, sqrtG2, h0, mu]; omega
    · simp [eMul, sqrtG2, h1, mu]; omega
    · simp [eMul, sqrtG2, h2, mu]; omega
  · rcases htc with h0 | h1 | h2
    · simp only [eMul, sqrtG2, h0, lam, mu]
      simp only [Nat.mul_zero, Nat.zero_mod, ite_true, Nat.one_mul]
      simpa [Nat.one_mul] using
        sqrt_c_helper 4 1 g.c.val (4 * g.a.val % 7 * (4 * g.b.val % 7 % 7)) hc (by decide)
    · simp only [eMul, sqrtG2, h1, lam, mu]
      simp only [show 2 * 1 % 3 = 2 by decide, show ¬(2 = 0) by decide,
        show ¬(2 = 1) by decide, ite_true, ite_false, Nat.one_mul]
      exact sqrt_c_helper 3 4 g.c.val (4 * g.a.val % 7 * (4 * (3 * g.b.val % 7) % 7)) hc (by decide)
    · simp only [eMul, sqrtG2, h2, lam, mu]
      simp only [show 2 * 2 % 3 = 1 by decide, show ¬(1 = 0) by decide,
        ite_true, ite_false, Nat.one_mul]
      exact sqrt_c_helper 5 2 g.c.val (4 * g.a.val % 7 * (2 * (5 * g.b.val % 7) % 7)) hc (by decide)
  · simp [eMul, sqrtG2]; omega
  · simp [eMul, sqrtG2]; omega

/-- `w ∈ G_2 ↔ w.s = 0`. -/
theorem mem_G2_iff (w : Elem) : IsPowerOf G 2 w ↔ w.s.val = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hpow : G.pow x 2 = eMul x x := pow2_eq x
    rw [← hx, hpow]
    simp only [eMul]
    have hs := x.s.isLt
    omega
  · intro hs
    exact ⟨sqrtG2 w, by rw [pow2_eq]; exact sqrtG2_sq w hs⟩

/-- `G` is a `2`-group (`2`-power closed). -/
theorem G_is_2group : IsMGroup G 2 := by
  intro x y
  have hx : (G.pow x 2).s.val = 0 := (mem_G2_iff _).mp ⟨x, rfl⟩
  have hy : (G.pow y 2).s.val = 0 := (mem_G2_iff _).mp ⟨y, rfl⟩
  have hxy : (G.mul (G.pow x 2) (G.pow y 2)).s.val = 0 := by
    change ((G.pow x 2).s.val + (G.pow y 2).s.val) % 2 = 0
    rw [hx, hy]
  rcases (mem_G2_iff _).mpr hxy with ⟨z, hz⟩
  exact ⟨z, hz.symm⟩

/-- Explicit cube root inside `G_3 = {x | x.t = 0}`. -/
def cbrtG3 (g : Elem) : Elem :=
  let b' := (5 * g.b.val) % 7
  if g.s.val = 0 then
    let a' := (5 * g.a.val) % 7
    let c' := (5 * (g.c.val + 7 - (3 * a' * b') % 7)) % 7
    { a := ⟨a', Nat.mod_lt _ (by decide)⟩
      b := ⟨b', Nat.mod_lt _ (by decide)⟩
      c := ⟨c', Nat.mod_lt _ (by decide)⟩
      s := g.s
      t := ⟨0, by decide⟩ }
  else
    let a' := g.a.val
    let c' := (g.c.val + 7 - (a' * b') % 7) % 7
    { a := ⟨a', g.a.isLt⟩
      b := ⟨b', Nat.mod_lt _ (by decide)⟩
      c := ⟨c', Nat.mod_lt _ (by decide)⟩
      s := g.s
      t := ⟨0, by decide⟩ }

private theorem cbrt_c0_helper (a' b' c : Nat) (hc : c < 7) :
    let c' := (5 * (c + 7 - (3 * a' * b') % 7)) % 7
    ((c' + 1 * 1 * c' % 7 + a' * (1 * b' % 7)) % 7 +
      1 * 1 * c' % 7 +
      (a' + 1 * a' % 7) % 7 * (1 * b' % 7)) % 7 = c := by
  intro c'
  have h1 : ((c' + 1 * 1 * c' % 7 + a' * (1 * b' % 7)) % 7 +
      1 * 1 * c' % 7 +
      (a' + 1 * a' % 7) % 7 * (1 * b' % 7)) % 7 =
    (3 * c' + 3 * a' * b') % 7 := by
    have hstep : ((c' + 1 * 1 * c' % 7 + a' * (1 * b' % 7)) % 7 +
        1 * 1 * c' % 7 +
        (a' + 1 * a' % 7) % 7 * (1 * b' % 7)) % 7 =
      (c' + c' + a' * b' + c' + (a' + a') * b') % 7 := by
      apply mod7_eq_add
      · apply mod7_eq_add
        · rw [Nat.mod_mod]
          apply mod7_eq_add
          · apply mod7_eq_add rfl
            rw [Nat.one_mul, Nat.mod_mod]
          · apply mod7_eq_mul rfl
            rw [Nat.one_mul, Nat.mod_mod]
        · rw [Nat.one_mul, Nat.mod_mod]
      · apply mod7_eq_mul
        · rw [Nat.mod_mod]
          apply mod7_eq_add rfl
          rw [Nat.one_mul, Nat.mod_mod]
        · rw [Nat.one_mul, Nat.mod_mod]
    rw [hstep]
    congr 1
    have h2ab : (a' + a') * b' = a' * b' + a' * b' := Nat.add_mul a' a' b'
    have h3ab : 3 * a' * b' = a' * b' + (a' * b' + a' * b') := by
      have h3 : 3 * a' = a' + (a' + a') := by omega
      rw [h3, Nat.add_mul, Nat.add_mul]
    omega
  rw [h1]
  have h2 : (3 * c' + 3 * a' * b') % 7 = (3 * (5 * (c + 7 - (3 * a' * b') % 7)) + 3 * a' * b') % 7 := by
    apply mod7_eq_add _ rfl
    exact mod7_eq_mul rfl (Nat.mod_mod _ _)
  rw [h2]
  omega

private theorem cbrt_c1_helper (a' b' c : Nat) (hc : c < 7) :
    let c' := (c + 7 - (a' * b') % 7) % 7
    ((c' + 6 * 1 * c' % 7 + a' * (1 * b' % 7)) % 7 +
      1 * 1 * c' % 7 +
      (a' + 6 * a' % 7) % 7 * (1 * b' % 7)) % 7 = c := by
  intro c'
  have h1 : ((c' + 6 * 1 * c' % 7 + a' * (1 * b' % 7)) % 7 +
      1 * 1 * c' % 7 +
      (a' + 6 * a' % 7) % 7 * (1 * b' % 7)) % 7 =
    (c' + 6 * c' + a' * b' + c' + (a' + 6 * a') * b') % 7 := by
    apply mod7_eq_add
    · apply mod7_eq_add
      · rw [Nat.mod_mod]
        apply mod7_eq_add
        · apply mod7_eq_add rfl
          rw [Nat.mul_one, Nat.mod_mod]
        · apply mod7_eq_mul rfl
          rw [Nat.one_mul, Nat.mod_mod]
      · rw [Nat.one_mul, Nat.mod_mod]
    · apply mod7_eq_mul
      · rw [Nat.mod_mod]
        exact mod7_eq_add rfl (Nat.mod_mod _ _)
      · rw [Nat.one_mul, Nat.mod_mod]
  rw [h1]
  have h7a : (a' + 6 * a') * b' = 7 * (a' * b') := by
    have : a' + 6 * a' = 7 * a' := by omega
    rw [this, Nat.mul_assoc]
  rw [h7a]
  have h2 : (c' + 6 * c' + a' * b' + c' + 7 * (a' * b')) % 7 = (c' + a' * b') % 7 := by
    have : c' + 6 * c' + a' * b' + c' + 7 * (a' * b') = (c' + a' * b') + 7 * (c' + a' * b') := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rw [h2]
  have h3 : (c' + a' * b') % 7 = ((c + 7 - (a' * b') % 7) + a' * b') % 7 :=
    mod7_eq_add (Nat.mod_mod _ _) rfl
  rw [h3]
  omega

theorem cbrtG3_cube (g : Elem) (ht : g.t.val = 0) :
    eMul (eMul (cbrtG3 g) (cbrtG3 g)) (cbrtG3 g) = g := by
  have ha := g.a.isLt; have hb := g.b.isLt; have hc := g.c.isLt; have hs := g.s.isLt
  have hsc : g.s.val = 0 ∨ g.s.val = 1 := by omega
  rcases hsc with h0 | h1
  · apply elem_ext
    · simp [eMul, cbrtG3, h0, lam]; omega
    · simp [eMul, cbrtG3, h0, mu]; omega
    · simp only [eMul, cbrtG3, h0, ite_true, lam, mu]
      exact cbrt_c0_helper (5 * g.a.val % 7) (5 * g.b.val % 7) g.c.val hc
    · simp [eMul, cbrtG3, h0]
    · simp [eMul, cbrtG3, h0]; omega
  · apply elem_ext
    · simp [eMul, cbrtG3, h1, lam]; omega
    · simp [eMul, cbrtG3, h1, mu]; omega
    · simp only [eMul, cbrtG3, h1, show ¬(1 = 0) by decide, ite_false, lam, mu]
      simp only [show (0 : Nat) % 3 = 0 by decide, ite_true]
      exact cbrt_c1_helper g.a.val (5 * g.b.val % 7) g.c.val hc
    · simp [eMul, cbrtG3, h1]
    · simp [eMul, cbrtG3, h1]; omega

/-- `w ∈ G_3 ↔ w.t = 0`. -/
theorem mem_G3_iff (w : Elem) : IsPowerOf G 3 w ↔ w.t.val = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hpow : G.pow x 3 = eMul (eMul x x) x := pow3_eq x
    rw [← hx, hpow]
    simp only [eMul]
    have ht := x.t.isLt
    omega
  · intro ht
    exact ⟨cbrtG3 w, by rw [pow3_eq]; exact cbrtG3_cube w ht⟩

/-- `G` is a `3`-group (`3`-power closed). -/
theorem G_is_3group : IsMGroup G 3 := by
  intro x y
  have hx : (G.pow x 3).t.val = 0 := (mem_G3_iff _).mp ⟨x, rfl⟩
  have hy : (G.pow y 3).t.val = 0 := (mem_G3_iff _).mp ⟨y, rfl⟩
  have hxy : (G.mul (G.pow x 3) (G.pow y 3)).t.val = 0 := by
    change ((G.pow x 3).t.val + (G.pow y 3).t.val) % 3 = 0
    rw [hx, hy]
  rcases (mem_G3_iff _).mpr hxy with ⟨z, hz⟩
  exact ⟨z, hz.symm⟩

/-- `G` is a monic group with respect to `m = 2, n = 3`. -/
theorem G_is_monic : IsMonicGroup G 2 3 := by
  refine ⟨G_is_2group, ⟨1029, rfl⟩, G_is_3group, ⟨686, rfl⟩, by decide⟩

/-! ## 4. Proof that `G_2` and `G_3` are Metabelian -/

/-- Normal abelian subgroup `A_2 = {(0, b, c, 0, 0)} ⊴ G_2`. -/
def A2 (x : Elem) : Prop :=
  x.a.val = 0 ∧ x.s.val = 0 ∧ x.t.val = 0

theorem G2_is_metabelian : IsMetabelianSubgroup G (IsPowerOf G 2) := by
  refine ⟨A2, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨hxa, hxs, hxt⟩ ⟨hya, hys, hyt⟩
      simp [A2, G, eMul, hxa, hxs, hxt, hya, hys, hyt]
    · rintro x ⟨hxa, hxs, hxt⟩
      simp [A2, G, eInv, hxa, hxs, hxt]
  · rintro a ⟨_, has, _⟩
    exact (mem_G2_iff a).mpr has
  · rintro g a hg ⟨haa, has, hat⟩
    have hgs : g.s.val = 0 := (mem_G2_iff g).mp hg
    have ha := g.a.isLt; have ht := g.t.isLt
    refine ⟨?_, ?_, ?_⟩
    · simp [G, eMul, eInv, hgs, haa, has, lam]
    · simp [G, eMul, eInv, hgs, has]
    · simp [G, eMul, eInv, hat]
  · rintro x y ⟨hxa, hxs, hxt⟩ ⟨hya, hys, hyt⟩
    apply elem_ext
    · simp [G, eMul, hxa, hya, hxs, hys, lam]
    · simp [G, eMul, hxt, hyt, mu]; omega
    · simp [G, eMul, hxa, hya, hxs, hys, hxt, hyt, lam, mu]; omega
    · simp [G, eMul, hxs, hys]
    · simp [G, eMul, hxt, hyt]
  · intro x y hx hy
    have hxs : x.s.val = 0 := (mem_G2_iff x).mp hx
    have hys : y.s.val = 0 := (mem_G2_iff y).mp hy
    have hxa := x.a.isLt; have hya := y.a.isLt
    have hxt := x.t.isLt; have hyt := y.t.isLt
    refine ⟨?_, ?_, ?_⟩
    · simp [FinGroup.comm, G, eMul, eInv, hxs, hys, lam]; omega
    · simp [FinGroup.comm, G, eMul, eInv, hxs, hys]
    · simp [FinGroup.comm, G, eMul, eInv]; omega

/-- Normal abelian subgroup `A_3 = {(a, 0, c, 0, 0)} ⊴ G_3`. -/
def A3 (x : Elem) : Prop :=
  x.b.val = 0 ∧ x.s.val = 0 ∧ x.t.val = 0

theorem G3_is_metabelian : IsMetabelianSubgroup G (IsPowerOf G 3) := by
  refine ⟨A3, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨hxb, hxs, hxt⟩ ⟨hyb, hys, hyt⟩
      simp [A3, G, eMul, hxb, hxs, hxt, hyb, hys, hyt]
    · rintro x ⟨hxb, hxs, hxt⟩
      simp [A3, G, eInv, hxb, hxs, hxt]
  · rintro a ⟨_, _, hat⟩
    exact (mem_G3_iff a).mpr hat
  · rintro g a hg ⟨hab, has, hat⟩
    have hgt : g.t.val = 0 := (mem_G3_iff g).mp hg
    have hb := g.b.isLt; have hs := g.s.isLt
    refine ⟨?_, ?_, ?_⟩
    · simp [G, eMul, eInv, hgt, hab, hat, mu]
    · simp [G, eMul, eInv, has]
    · simp [G, eMul, eInv, hgt, hat]
  · rintro x y ⟨hxb, hxs, hxt⟩ ⟨hyb, hys, hyt⟩
    apply elem_ext
    · simp [G, eMul, hxs, hys, lam]; omega
    · simp [G, eMul, hxb, hyb, hxt, hyt, mu]
    · simp [G, eMul, hxb, hyb, hxs, hys, hxt, hyt, lam, mu]; omega
    · simp [G, eMul, hxs, hys]
    · simp [G, eMul, hxt, hyt]
  · intro x y hx hy
    have hxt : x.t.val = 0 := (mem_G3_iff x).mp hx
    have hyt : y.t.val = 0 := (mem_G3_iff y).mp hy
    have hxb := x.b.isLt; have hyb := y.b.isLt
    have hxs := x.s.isLt; have hys := y.s.isLt
    refine ⟨?_, ?_, ?_⟩
    · simp [FinGroup.comm, G, eMul, eInv, hxt, hyt, mu]; omega
    · simp [FinGroup.comm, G, eMul, eInv]; omega
    · simp [FinGroup.comm, G, eMul, eInv, hxt, hyt]

/-! ## 5. Proof that `G` is NOT Metabelian & Main Disproof Theorem -/

def wx : Elem := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
def wy : Elem := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
def wu : Elem := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
def wv : Elem := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩

def eComm (x y : Elem) : Elem :=
  eMul (eMul (eInv x) (eInv y)) (eMul x y)

theorem witness_non_metabelian : G.comm (G.comm wx wy) (G.comm wu wv) ≠ G.one := by
  change eComm (eComm wx wy) (eComm wu wv) ≠ eOne
  decide

theorem G_not_metabelian : ¬ IsMetabelian G := by
  intro hM
  have hEq : G.comm (G.comm wx wy) (G.comm wu wv) = G.one :=
    metabelian_comm_comm_eq_one G (fun _ => True) hM wx wy wu wv trivial trivial trivial trivial
  exact witness_non_metabelian hEq

/-- **Main Theorem (Disproof of Conjecture 2 of Shtawzen, 2022):**
    There exists a finite monic group `G` (of order `2058`, with `m = 2, n = 3`,
    `1 < m`, `1 < n`, `m | |G|`, `n | |G|`, `gcd(m, n) = 1`) such that both power
    subgroups `G_m` and `G_n` are metabelian, yet `G` itself is NOT metabelian. -/
theorem shtawzen_conjecture2_false :
    ∃ (G : FinGroup) (m n : Nat),
      1 < m ∧ 1 < n ∧
      IsMonicGroup G m n ∧
      IsMetabelianSubgroup G (IsPowerOf G m) ∧
      IsMetabelianSubgroup G (IsPowerOf G n) ∧
      ¬ IsMetabelian G :=
  ⟨G, 2, 3, by decide, by decide, G_is_monic, G2_is_metabelian, G3_is_metabelian, G_not_metabelian⟩

end ShtawzenConjecture2

#print axioms ShtawzenConjecture2.shtawzen_conjecture2_false
