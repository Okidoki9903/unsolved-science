/-!
# Complete Classification of Shtawzen's MA-Group `F_G` for Abelian Groups

This standalone Lean 4 (`Init`-only) formalization resolves Open Problem 2 of:
Oliver V. Shtawzen, "On A Novel Group Derived From a Generalization of Integer Exponents
and Open Problems", *Galoitica: Journal of Mathematical Structures and Applications* (GJMSA),
Vol. 1, No. 1, pp. 12–35 (2022), DOI `10.54216/gjmsa.010102`, Section 3 (p. 34):

> "Describe MA-group `F_G` for any abelian group `G`."

## Main Results Formalized
1. **Universal Orbit-Stabilizer Decomposition (`maGroup_iso_prodFixed`)**:
   For ANY abelian group `G` (finite or infinite), the MA-group `F_G` is isomorphic
   (as an abelian group and as a `ℤ`-module / MA-module) to the direct product over
   `Aut(G)`-orbits of the stabilizer fixed-point subgroups:
     `F_G ≅ ∏_{ω ∈ G / Aut(G)} G^{Stab(x_ω)}`.
   Independence of orbit representatives is proved in `stabFixed_iso_of_orbitRel`.

2. **Hom-Orthogonal Direct Product Theorem (`maGroup_prod_iso`)**:
   For ANY abelian groups `A, B` with `Hom(A, B) = 0` and `Hom(B, A) = 0`
   (including all coprime-exponent abelian groups, `coprime_exponent_homOrthogonal`),
     `F_{A × B} ≅ (Orbit(B) → F_A) × (Orbit(A) → F_B)`.
   For finite abelian groups, this reduces `F_G` completely to finite abelian `p`-groups.

3. **Exact Fixed-Point Subgroup Theorem for ALL Finite Abelian `p`-Groups (`finite_pgroup_stabFixed_unified`)**:
   For EVERY finite abelian `p`-group `P` (prime `p`, exact exponent `p^E`, `E ≥ 1`)
   and EVERY `x ∈ P`:
     `P^{Stab(x)} = ⟨x⟩ + P^{Aut(P)}`,
   where `P^{Aut(P)} = {0}` whenever `p` is odd or `|2^{E-1} P| > 2`, and
   `P^{Aut(P)} = {0, z_0} ≅ ℤ/2ℤ` when `p = 2` and `2^{E-1} P = {0, z_0}` (`z_0 ≠ 0`).

4. **Explicit Classification for ALL Free Abelian Groups `ℤ^n` (`maGroup_freeAbelian_iso`)**:
   For EVERY `n ≥ 1`, `F_{ℤ^n} ≅ (Nat → Int) = ℤ^{ℕ_{>0}}` (independent of `n`).
-/

namespace ShtawzenMA

/-! ## Section 1: Core Definitions (Verbatim Shtawzen 2022, Def. 1 & Section 3) -/

class AbGroup (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg : ∀ a : G, add a (neg a) = zero

namespace AbGroup

variable {G : Type u} [AbGroup G]

def sub (a b : G) : G := add a (neg b)

theorem add_zero (a : G) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : G) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem add_left_cancel {a b c : G} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : G} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem neg_unique {a b : G} (h : add a b = zero) : b = neg a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg]

theorem neg_zero : neg (zero : G) = zero := by
  symm
  exact neg_unique (zero_add zero)

theorem neg_neg (a : G) : neg (neg a) = a := by
  symm
  exact neg_unique (neg_add a)

theorem neg_add_distrib (a b : G) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_unique
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_neg, add_zero, add_neg]

theorem sub_self (a : G) : sub a a = zero := add_neg a

theorem sub_eq_zero {a b : G} : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 : add (sub a b) b = add zero b := congrArg (fun z => add z b) h
    unfold sub at h1
    rw [add_assoc, neg_add, add_zero, zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact sub_self b

theorem add_sub_cancel (a b : G) : sub (add a b) b = a := by
  unfold sub
  rw [add_assoc, add_neg, add_zero]

theorem sub_add_cancel (a b : G) : add (sub a b) b = a := by
  unfold sub
  rw [add_assoc, neg_add, add_zero]

def nsmul : Nat → G → G
  | 0, _ => zero
  | n + 1, x => add (nsmul n x) x

theorem nsmul_zero (x : G) : nsmul 0 x = zero := rfl

theorem nsmul_succ (n : Nat) (x : G) : nsmul (n + 1) x = add (nsmul n x) x := rfl

theorem nsmul_one (x : G) : nsmul 1 x = x := by
  rw [nsmul_succ, nsmul_zero, zero_add]

theorem nsmul_zero_right : ∀ n : Nat, nsmul n (zero : G) = zero
  | 0 => rfl
  | n + 1 => by rw [nsmul_succ, nsmul_zero_right n, zero_add]

theorem nsmul_add (m n : Nat) (x : G) : nsmul (m + n) x = add (nsmul m x) (nsmul n x) := by
  induction n with
  | zero => rw [Nat.add_zero, nsmul_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, nsmul_succ, ih, nsmul_succ, add_assoc]

theorem nsmul_mul (m n : Nat) (x : G) : nsmul (m * n) x = nsmul n (nsmul m x) := by
  induction n with
  | zero => rw [Nat.mul_zero, nsmul_zero, nsmul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, nsmul_add, ih, nsmul_succ]

theorem nsmul_add_right (n : Nat) (x y : G) :
    nsmul n (add x y) = add (nsmul n x) (nsmul n y) := by
  induction n with
  | zero => simp [nsmul_zero, zero_add]
  | succ k ih =>
    rw [nsmul_succ, ih, nsmul_succ, nsmul_succ]
    rw [add_assoc, ← add_assoc (nsmul k y) x y, add_comm (nsmul k y) x,
        add_assoc x (nsmul k y) y, ← add_assoc]

theorem nsmul_neg (n : Nat) (x : G) : nsmul n (neg x) = neg (nsmul n x) := by
  induction n with
  | zero => rw [nsmul_zero, nsmul_zero, neg_zero]
  | succ k ih =>
    rw [nsmul_succ, ih, nsmul_succ, neg_add_distrib]

def zsmul : Int → G → G
  | Int.ofNat n, x => nsmul n x
  | Int.negSucc n, x => neg (nsmul (n + 1) x)

theorem zsmul_ofNat (n : Nat) (x : G) : zsmul (Int.ofNat n) x = nsmul n x := rfl

theorem zsmul_natCast (n : Nat) (x : G) : zsmul (n : Int) x = nsmul n x := rfl

theorem zsmul_zero (x : G) : zsmul 0 x = zero := rfl

theorem zsmul_one (x : G) : zsmul 1 x = x := nsmul_one x

theorem zsmul_neg_one (x : G) : zsmul (-1) x = neg x := by
  change neg (nsmul 1 x) = neg x
  rw [nsmul_one]

theorem zsmul_zero_right (k : Int) : zsmul k (zero : G) = zero := by
  cases k with
  | ofNat n => exact nsmul_zero_right n
  | negSucc n =>
    change neg (nsmul (n + 1) zero) = zero
    rw [nsmul_zero_right, neg_zero]

theorem zsmul_neg (k : Int) (x : G) : zsmul (-k) x = neg (zsmul k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change zsmul 0 x = neg (nsmul 0 x)
      rw [zsmul_zero, nsmul_zero, neg_zero]
    | succ m => rfl
  | negSucc n =>
    change nsmul (n + 1) x = neg (neg (nsmul (n + 1) x))
    rw [neg_neg]

theorem zsmul_neg_right (k : Int) (x : G) : zsmul k (neg x) = neg (zsmul k x) := by
  cases k with
  | ofNat n => exact nsmul_neg n x
  | negSucc n =>
    change neg (nsmul (n + 1) (neg x)) = neg (neg (nsmul (n + 1) x))
    rw [nsmul_neg]

private theorem zsmul_ofNat_sub (m n : Nat) (x : G) :
    zsmul ((m : Int) - (n : Int)) x = sub (nsmul m x) (nsmul n x) := by
  by_cases h : n ≤ m
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have hsub : (m : Int) - (n : Int) = (d : Int) := by omega
    rw [hsub]
    change nsmul d x = sub (nsmul m x) (nsmul n x)
    rw [hd, nsmul_add, add_comm (nsmul n x) (nsmul d x), add_sub_cancel]
  · have hlt : m < n := Nat.lt_of_not_le h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsub : (m : Int) - (n : Int) = Int.negSucc d := by omega
    rw [hsub]
    change neg (nsmul (d + 1) x) = sub (nsmul m x) (nsmul n x)
    have hn : n = m + (d + 1) := by omega
    rw [hn]
    change neg (nsmul (d + 1) x) = add (nsmul m x) (neg (nsmul (m + (d + 1)) x))
    rw [nsmul_add m (d + 1) x, neg_add_distrib, ← add_assoc, add_neg, zero_add]

theorem zsmul_add (a b : Int) (x : G) : zsmul (a + b) x = add (zsmul a x) (zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact nsmul_add m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [h, zsmul_ofNat_sub]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [h, zsmul_ofNat_sub, sub, add_comm]
      rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change neg (nsmul (m + n + 2) x) = add (neg (nsmul (m + 1) x)) (neg (nsmul (n + 1) x))
      have hm : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hm, nsmul_add, neg_add_distrib]

theorem zsmul_sub (a b : Int) (x : G) : zsmul (a - b) x = sub (zsmul a x) (zsmul b x) := by
  have h : a - b = a + (-b) := by omega
  rw [h, zsmul_add, zsmul_neg]
  rfl

theorem zsmul_add_right (k : Int) (x y : G) :
    zsmul k (add x y) = add (zsmul k x) (zsmul k y) := by
  cases k with
  | ofNat n => exact nsmul_add_right n x y
  | negSucc n =>
    change neg (nsmul (n + 1) (add x y)) = add (neg (nsmul (n + 1) x)) (neg (nsmul (n + 1) y))
    rw [nsmul_add_right, neg_add_distrib]

theorem zsmul_mul (a b : Int) (x : G) : zsmul (a * b) x = zsmul a (zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change nsmul (m * n) x = nsmul m (nsmul n x)
      rw [Nat.mul_comm, nsmul_mul]
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = - Int.ofNat (m * (n + 1)) := by
        rw [Int.negSucc_eq, Int.mul_neg]
        rfl
      rw [h, zsmul_neg, zsmul_ofNat]
      change neg (nsmul (m * (n + 1)) x) = nsmul m (neg (nsmul (n + 1) x))
      rw [nsmul_neg, Nat.mul_comm, nsmul_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = - Int.ofNat ((m + 1) * n) := by
        rw [Int.negSucc_eq, Int.neg_mul]
        rfl
      rw [h, zsmul_neg, zsmul_ofNat]
      change neg (nsmul ((m + 1) * n) x) = neg (nsmul (m + 1) (nsmul n x))
      rw [Nat.mul_comm, nsmul_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]
        rfl
      rw [h, zsmul_ofNat]
      change nsmul ((m + 1) * (n + 1)) x = neg (nsmul (m + 1) (neg (nsmul (n + 1) x)))
      rw [nsmul_neg, neg_neg, Nat.mul_comm, nsmul_mul]

end AbGroup

structure GroupHom (A : Type u) (B : Type v) [AbGroup A] [AbGroup B] where
  toFun : A → B
  map_add : ∀ x y : A, toFun (AbGroup.add x y) = AbGroup.add (toFun x) (toFun y)

namespace GroupHom

variable {A : Type u} {B : Type v} [AbGroup A] [AbGroup B]

theorem map_zero (h : GroupHom A B) : h.toFun AbGroup.zero = AbGroup.zero := by
  have h1 : AbGroup.add (h.toFun AbGroup.zero) (h.toFun AbGroup.zero) =
      AbGroup.add (h.toFun AbGroup.zero) AbGroup.zero := by
    rw [← h.map_add, AbGroup.zero_add, AbGroup.add_zero]
  exact AbGroup.add_left_cancel h1

theorem map_neg (h : GroupHom A B) (x : A) :
    h.toFun (AbGroup.neg x) = AbGroup.neg (h.toFun x) := by
  apply AbGroup.neg_unique
  rw [← h.map_add, AbGroup.add_neg, h.map_zero]

theorem map_sub (h : GroupHom A B) (x y : A) :
    h.toFun (AbGroup.sub x y) = AbGroup.sub (h.toFun x) (h.toFun y) := by
  unfold AbGroup.sub
  rw [h.map_add, h.map_neg]

theorem map_nsmul (h : GroupHom A B) (n : Nat) (x : A) :
    h.toFun (AbGroup.nsmul n x) = AbGroup.nsmul n (h.toFun x) := by
  induction n with
  | zero => exact h.map_zero
  | succ k ih => rw [AbGroup.nsmul_succ, h.map_add, ih, AbGroup.nsmul_succ]

theorem map_zsmul (h : GroupHom A B) (k : Int) (x : A) :
    h.toFun (AbGroup.zsmul k x) = AbGroup.zsmul k (h.toFun x) := by
  cases k with
  | ofNat n => exact h.map_nsmul n x
  | negSucc n =>
    change h.toFun (AbGroup.neg (AbGroup.nsmul (n + 1) x)) =
      AbGroup.neg (AbGroup.nsmul (n + 1) (h.toFun x))
    rw [h.map_neg, h.map_nsmul]

end GroupHom

structure GroupAut (G : Type u) [AbGroup G] where
  toFun : G → G
  invFun : G → G
  left_inv : ∀ x : G, invFun (toFun x) = x
  right_inv : ∀ x : G, toFun (invFun x) = x
  map_add : ∀ x y : G, toFun (AbGroup.add x y) = AbGroup.add (toFun x) (toFun y)

namespace GroupAut

variable {G : Type u} [AbGroup G]

def toHom (f : GroupAut G) : GroupHom G G := ⟨f.toFun, f.map_add⟩

theorem map_zero (f : GroupAut G) : f.toFun AbGroup.zero = AbGroup.zero :=
  f.toHom.map_zero

theorem map_neg (f : GroupAut G) (x : G) :
    f.toFun (AbGroup.neg x) = AbGroup.neg (f.toFun x) :=
  f.toHom.map_neg x

theorem map_nsmul (f : GroupAut G) (n : Nat) (x : G) :
    f.toFun (AbGroup.nsmul n x) = AbGroup.nsmul n (f.toFun x) :=
  f.toHom.map_nsmul n x

theorem map_zsmul (f : GroupAut G) (k : Int) (x : G) :
    f.toFun (AbGroup.zsmul k x) = AbGroup.zsmul k (f.toFun x) :=
  f.toHom.map_zsmul k x

theorem inv_map_add (f : GroupAut G) (x y : G) :
    f.invFun (AbGroup.add x y) = AbGroup.add (f.invFun x) (f.invFun y) := by
  have h : f.toFun (f.invFun (AbGroup.add x y)) =
      f.toFun (AbGroup.add (f.invFun x) (f.invFun y)) := by
    rw [f.right_inv, f.map_add, f.right_inv, f.right_inv]
  have h2 := congrArg f.invFun h
  rw [f.left_inv, f.left_inv] at h2
  exact h2

def id (G : Type u) [AbGroup G] : GroupAut G where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl

def comp (f g : GroupAut G) : GroupAut G where
  toFun := fun x => f.toFun (g.toFun x)
  invFun := fun x => g.invFun (f.invFun x)
  left_inv := fun x => by rw [f.left_inv, g.left_inv]
  right_inv := fun x => by rw [g.right_inv, f.right_inv]
  map_add := fun x y => by rw [g.map_add, f.map_add]

def symm (f : GroupAut G) : GroupAut G where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_add := f.inv_map_add

def negAut (G : Type u) [AbGroup G] : GroupAut G where
  toFun := AbGroup.neg
  invFun := AbGroup.neg
  left_inv := AbGroup.neg_neg
  right_inv := AbGroup.neg_neg
  map_add := AbGroup.neg_add_distrib

end GroupAut

structure AbGroupIso (A : Type u) (B : Type v) [AbGroup A] [AbGroup B] where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ x : A, invFun (toFun x) = x
  right_inv : ∀ y : B, toFun (invFun y) = y
  map_add : ∀ x y : A, toFun (AbGroup.add x y) = AbGroup.add (toFun x) (toFun y)

namespace AbGroupIso

def toHom {A : Type u} {B : Type v} [AbGroup A] [AbGroup B] (e : AbGroupIso A B) :
    GroupHom A B := ⟨e.toFun, e.map_add⟩

theorem map_zsmul {A : Type u} {B : Type v} [AbGroup A] [AbGroup B]
    (e : AbGroupIso A B) (k : Int) (x : A) :
    e.toFun (AbGroup.zsmul k x) = AbGroup.zsmul k (e.toFun x) :=
  e.toHom.map_zsmul k x

end AbGroupIso

/-- Verbatim Definition 1 & Section 3 of Shtawzen (2022):
    A power map on an additive abelian group `G` is a mapping `φ : G → G` satisfying
    `φ(-x) = -φ(x)` and `φ ∘ f = f ∘ φ` for every automorphism `f ∈ Aut(G)`. -/
structure PowerMap (G : Type u) [AbGroup G] where
  toFun : G → G
  map_neg : ∀ x : G, toFun (AbGroup.neg x) = AbGroup.neg (toFun x)
  comm_aut : ∀ (f : GroupAut G) (x : G), toFun (f.toFun x) = f.toFun (toFun x)

theorem PowerMap.ext {G : Type u} [AbGroup G] {φ ψ : PowerMap G}
    (h : ∀ x : G, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  have hfun : _ = _ := funext h
  cases hfun
  rfl

/-- For any abelian group `G`, `Aut(G)`-equivariance alone implies `φ(-x) = -φ(x)`,
    because `x ↦ -x` is an automorphism of `G`. -/
theorem comm_aut_implies_map_neg {G : Type u} [AbGroup G] (φ : G → G)
    (h : ∀ (f : GroupAut G) (x : G), φ (f.toFun x) = f.toFun (φ x)) :
    ∀ x : G, φ (AbGroup.neg x) = AbGroup.neg (φ x) :=
  fun x => h (GroupAut.negAut G) x

/-- The MA-group `(F_G, +)` of an abelian group `G` under pointwise addition
    (Shtawzen 2022, Section 3, p. 32). -/
instance maGroupInst (G : Type u) [AbGroup G] : AbGroup (PowerMap G) where
  zero := {
    toFun := fun _ => AbGroup.zero
    map_neg := fun _ => AbGroup.neg_zero.symm
    comm_aut := fun f _ => f.map_zero.symm
  }
  add := fun φ ψ => {
    toFun := fun x => AbGroup.add (φ.toFun x) (ψ.toFun x)
    map_neg := fun x => by rw [φ.map_neg, ψ.map_neg, AbGroup.neg_add_distrib]
    comm_aut := fun f x => by rw [φ.comm_aut, ψ.comm_aut, f.map_add]
  }
  neg := fun φ => {
    toFun := fun x => AbGroup.neg (φ.toFun x)
    map_neg := fun x => by rw [φ.map_neg]
    comm_aut := fun f x => by rw [φ.comm_aut, f.map_neg]
  }
  add_assoc := fun a b c => PowerMap.ext fun x => AbGroup.add_assoc _ _ _
  add_comm := fun a b => PowerMap.ext fun x => AbGroup.add_comm _ _
  zero_add := fun a => PowerMap.ext fun x => AbGroup.zero_add _
  add_neg := fun a => PowerMap.ext fun x => AbGroup.add_neg _

/-- Shtawzen (2022), Theorem 6(a): `φ(0) + φ(0) = 0` for every power map `φ`. -/
theorem powerMap_zero_two_torsion {G : Type u} [AbGroup G] (φ : PowerMap G) :
    AbGroup.add (φ.toFun AbGroup.zero) (φ.toFun AbGroup.zero) = AbGroup.zero := by
  have h : φ.toFun AbGroup.zero = AbGroup.neg (φ.toFun AbGroup.zero) := by
    have h0 := φ.map_neg AbGroup.zero
    rw [AbGroup.neg_zero] at h0
    exact h0
  conv => lhs; rhs; rw [h]
  exact AbGroup.add_neg _

/-! ## Section 2: Theorem 1 — Universal Orbit-Stabilizer Decomposition for ANY Abelian Group -/

/-- Two elements `x, y ∈ G` lie in the same `Aut(G)`-orbit. -/
def OrbitRel (G : Type u) [AbGroup G] (x y : G) : Prop :=
  ∃ f : GroupAut G, f.toFun x = y

def OrbitSetoid (G : Type u) [AbGroup G] : Setoid G where
  r := OrbitRel G
  iseqv := {
    refl := fun x => ⟨GroupAut.id G, rfl⟩
    symm := fun ⟨f, hf⟩ => ⟨f.symm, by rw [← hf]; exact f.left_inv _⟩
    trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨g.comp f, by change g.toFun (f.toFun _) = _; rw [hf, hg]⟩
  }

/-- The set of `Aut(G)`-orbits `G / Aut(G)`. -/
abbrev Orbit (G : Type u) [AbGroup G] : Type u := Quotient (OrbitSetoid G)

/-- The stabilizer fixed-point subgroup `G^{Stab(x)}`. -/
def StabFixed (G : Type u) [AbGroup G] (x : G) : Type u :=
  { y : G // ∀ f : GroupAut G, f.toFun x = x → f.toFun y = y }

instance stabFixedAbGroup (G : Type u) [AbGroup G] (x : G) : AbGroup (StabFixed G x) where
  zero := ⟨AbGroup.zero, fun f _ => f.map_zero⟩
  add := fun a b => ⟨AbGroup.add a.val b.val, fun f hf => by
    rw [f.map_add, a.property f hf, b.property f hf]⟩
  neg := fun a => ⟨AbGroup.neg a.val, fun f hf => by
    rw [f.map_neg, a.property f hf]⟩
  add_assoc := fun a b c => Subtype.ext (AbGroup.add_assoc a.val b.val c.val)
  add_comm := fun a b => Subtype.ext (AbGroup.add_comm a.val b.val)
  zero_add := fun a => Subtype.ext (AbGroup.zero_add a.val)
  add_neg := fun a => Subtype.ext (AbGroup.add_neg a.val)

/-- Independence of orbit representatives: if `x` and `y` lie in the same `Aut(G)`-orbit,
    then `G^{Stab(x)} ≅ G^{Stab(y)}` as abelian groups. -/
def stabFixed_iso_of_orbitRel {G : Type u} [AbGroup G] {x y : G}
    (f : GroupAut G) (hf : f.toFun x = y) :
    AbGroupIso (StabFixed G x) (StabFixed G y) where
  toFun := fun a => ⟨f.toFun a.val, fun g hg => by
    have hconj : (f.symm.comp (g.comp f)).toFun x = x := by
      change f.invFun (g.toFun (f.toFun x)) = x
      rw [hf, hg, ← hf, f.left_inv]
    have hfix := a.property (f.symm.comp (g.comp f)) hconj
    change f.invFun (g.toFun (f.toFun a.val)) = a.val at hfix
    have h2 := congrArg f.toFun hfix
    rw [f.right_inv] at h2
    exact h2⟩
  invFun := fun b => ⟨f.invFun b.val, fun g hg => by
    have hconj : (f.comp (g.comp f.symm)).toFun y = y := by
      change f.toFun (g.toFun (f.invFun y)) = y
      rw [← hf, f.left_inv, hg]
    have hfix := b.property (f.comp (g.comp f.symm)) hconj
    change f.toFun (g.toFun (f.invFun b.val)) = b.val at hfix
    have h2 := congrArg f.invFun hfix
    rw [f.left_inv] at h2
    exact h2⟩
  left_inv := fun a => Subtype.ext (f.left_inv a.val)
  right_inv := fun b => Subtype.ext (f.right_inv b.val)
  map_add := fun a b => Subtype.ext (f.map_add a.val b.val)

noncomputable def orbitRep {G : Type u} [AbGroup G] (ω : Orbit G) : G :=
  Classical.choose (Quotient.exists_rep ω)

theorem orbitRep_spec {G : Type u} [AbGroup G] (ω : Orbit G) :
    Quotient.mk (OrbitSetoid G) (orbitRep ω) = ω :=
  Classical.choose_spec (Quotient.exists_rep ω)

/-- The direct product `∏_{ω ∈ G / Aut(G)} G^{Stab(x_ω)}`. -/
def ProdFixed (G : Type u) [AbGroup G] : Type u :=
  ∀ ω : Orbit G, StabFixed G (orbitRep ω)

noncomputable instance prodFixedAbGroup (G : Type u) [AbGroup G] : AbGroup (ProdFixed G) where
  zero := fun _ => AbGroup.zero
  add := fun u v ω => AbGroup.add (u ω) (v ω)
  neg := fun u ω => AbGroup.neg (u ω)
  add_assoc := fun a b c => funext fun ω => AbGroup.add_assoc (a ω) (b ω) (c ω)
  add_comm := fun a b => funext fun ω => AbGroup.add_comm (a ω) (b ω)
  zero_add := fun a => funext fun ω => AbGroup.zero_add (a ω)
  add_neg := fun a => funext fun ω => AbGroup.add_neg (a ω)

private theorem orbitRel_rep {G : Type u} [AbGroup G] (x : G) :
    OrbitRel G (orbitRep (Quotient.mk (OrbitSetoid G) x)) x :=
  Quotient.exact (orbitRep_spec (Quotient.mk (OrbitSetoid G) x))

private noncomputable def autFromRep {G : Type u} [AbGroup G] (x : G) : GroupAut G :=
  Classical.choose (orbitRel_rep x)

private theorem autFromRep_spec {G : Type u} [AbGroup G] (x : G) :
    (autFromRep x).toFun (orbitRep (Quotient.mk (OrbitSetoid G) x)) = x :=
  Classical.choose_spec (orbitRel_rep x)

private theorem stabFixed_apply_eq {G : Type u} [AbGroup G] {x : G}
    (y : StabFixed G x) {f g : GroupAut G} (h : f.toFun x = g.toFun x) :
    f.toFun y.val = g.toFun y.val := by
  have hstab : (g.symm.comp f).toFun x = x := by
    change g.invFun (f.toFun x) = x
    rw [h, g.left_inv]
  have hfix := y.property (g.symm.comp f) hstab
  change g.invFun (f.toFun y.val) = y.val at hfix
  have h2 := congrArg g.toFun hfix
  rw [g.right_inv] at h2
  exact h2

/-- **Theorem 1 (Universal Structure Theorem for ANY Abelian Group `G`)**:
    For every abelian group `G` (finite or infinite), the MA-group `F_G` is isomorphic
    to `∏_{ω ∈ G / Aut(G)} G^{Stab(x_ω)}` as an abelian group (and automatically as
    a `ℤ`-module / MA-module via `AbGroupIso.map_zsmul`). -/
noncomputable def maGroup_iso_prodFixed (G : Type u) [AbGroup G] :
    AbGroupIso (PowerMap G) (ProdFixed G) where
  toFun := fun φ ω => ⟨φ.toFun (orbitRep ω), fun f hf => by
    rw [← φ.comm_aut, hf]⟩
  invFun := fun u => {
    toFun := fun x => (autFromRep x).toFun (u (Quotient.mk (OrbitSetoid G) x)).val
    map_neg := comm_aut_implies_map_neg
      (fun x => (autFromRep x).toFun (u (Quotient.mk (OrbitSetoid G) x)).val)
      (fun g x => by
        have hq : Quotient.mk (OrbitSetoid G) (g.toFun x) = Quotient.mk (OrbitSetoid G) x :=
          Quotient.sound ⟨g.symm, g.left_inv x⟩
        have hspec1 : (autFromRep (g.toFun x)).toFun
            (orbitRep (Quotient.mk (OrbitSetoid G) (g.toFun x))) = g.toFun x :=
          autFromRep_spec (g.toFun x)
        rw [hq] at hspec1 ⊢
        have hspec2 : (g.comp (autFromRep x)).toFun
            (orbitRep (Quotient.mk (OrbitSetoid G) x)) = g.toFun x := by
          change g.toFun ((autFromRep x).toFun _) = g.toFun x
          rw [autFromRep_spec]
        exact stabFixed_apply_eq (u (Quotient.mk (OrbitSetoid G) x)) (hspec1.trans hspec2.symm))
    comm_aut := fun g x => by
      have hq : Quotient.mk (OrbitSetoid G) (g.toFun x) = Quotient.mk (OrbitSetoid G) x :=
        Quotient.sound ⟨g.symm, g.left_inv x⟩
      have hspec1 : (autFromRep (g.toFun x)).toFun
          (orbitRep (Quotient.mk (OrbitSetoid G) (g.toFun x))) = g.toFun x :=
        autFromRep_spec (g.toFun x)
      rw [hq] at hspec1 ⊢
      have hspec2 : (g.comp (autFromRep x)).toFun
          (orbitRep (Quotient.mk (OrbitSetoid G) x)) = g.toFun x := by
        change g.toFun ((autFromRep x).toFun _) = g.toFun x
        rw [autFromRep_spec]
      exact stabFixed_apply_eq (u (Quotient.mk (OrbitSetoid G) x)) (hspec1.trans hspec2.symm)
  }
  left_inv := fun φ => PowerMap.ext fun x => by
    change (autFromRep x).toFun (φ.toFun (orbitRep (Quotient.mk (OrbitSetoid G) x))) = φ.toFun x
    rw [← φ.comm_aut, autFromRep_spec]
  right_inv := fun u => funext fun ω => Subtype.ext <| by
    change (autFromRep (orbitRep ω)).toFun
      (u (Quotient.mk (OrbitSetoid G) (orbitRep ω))).val = (u ω).val
    have hq : Quotient.mk (OrbitSetoid G) (orbitRep ω) = ω := orbitRep_spec ω
    have hspec : (autFromRep (orbitRep ω)).toFun
        (orbitRep (Quotient.mk (OrbitSetoid G) (orbitRep ω))) = orbitRep ω :=
      autFromRep_spec (orbitRep ω)
    rw [hq] at hspec ⊢
    exact (u ω).property (autFromRep (orbitRep ω)) hspec
  map_add := fun _ _ => funext fun _ => Subtype.ext rfl

/-! ## Section 3: Theorem 2 — Hom-Orthogonal Direct Product Decomposition -/

instance prodAbGroup (A : Type u) (B : Type v) [AbGroup A] [AbGroup B] : AbGroup (A × B) where
  zero := (AbGroup.zero, AbGroup.zero)
  add := fun x y => (AbGroup.add x.1 y.1, AbGroup.add x.2 y.2)
  neg := fun x => (AbGroup.neg x.1, AbGroup.neg x.2)
  add_assoc := fun _ _ _ => Prod.ext (AbGroup.add_assoc _ _ _) (AbGroup.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (AbGroup.add_comm _ _) (AbGroup.add_comm _ _)
  zero_add := fun _ => Prod.ext (AbGroup.zero_add _) (AbGroup.zero_add _)
  add_neg := fun _ => Prod.ext (AbGroup.add_neg _) (AbGroup.add_neg _)

instance funAbGroup (I : Type u) (A : Type v) [AbGroup A] : AbGroup (I → A) where
  zero := fun _ => AbGroup.zero
  add := fun f g i => AbGroup.add (f i) (g i)
  neg := fun f i => AbGroup.neg (f i)
  add_assoc := fun a b c => funext fun i => AbGroup.add_assoc (a i) (b i) (c i)
  add_comm := fun a b => funext fun i => AbGroup.add_comm (a i) (b i)
  zero_add := fun a => funext fun i => AbGroup.zero_add (a i)
  add_neg := fun a => funext fun i => AbGroup.add_neg (a i)

/-- Two abelian groups `A, B` are Hom-orthogonal when `Hom(A, B) = 0` and `Hom(B, A) = 0`. -/
def HomOrthogonal (A : Type u) (B : Type v) [AbGroup A] [AbGroup B] : Prop :=
  (∀ (h : GroupHom A B) (a : A), h.toFun a = AbGroup.zero) ∧
  (∀ (h : GroupHom B A) (b : B), h.toFun b = AbGroup.zero)

def prodAut {A : Type u} {B : Type v} [AbGroup A] [AbGroup B]
    (fA : GroupAut A) (fB : GroupAut B) : GroupAut (A × B) where
  toFun := fun p => (fA.toFun p.1, fB.toFun p.2)
  invFun := fun p => (fA.invFun p.1, fB.invFun p.2)
  left_inv := fun p => Prod.ext (fA.left_inv p.1) (fB.left_inv p.2)
  right_inv := fun p => Prod.ext (fA.right_inv p.1) (fB.right_inv p.2)
  map_add := fun p q => Prod.ext (fA.map_add p.1 q.1) (fB.map_add p.2 q.2)

theorem aut_prod_split {A : Type u} {B : Type v} [AbGroup A] [AbGroup B]
    (h : HomOrthogonal A B) (f : GroupAut (A × B)) :
    ∃ (fA : GroupAut A) (fB : GroupAut B),
      ∀ (a : A) (b : B), f.toFun (a, b) = (fA.toFun a, fB.toFun b) := by
  have h12 : ∀ a : A, (f.toFun (a, AbGroup.zero)).2 = AbGroup.zero := by
    let g : GroupHom A B := {
      toFun := fun a => (f.toFun (a, AbGroup.zero)).2
      map_add := fun a1 a2 => by
        have hm := congrArg Prod.snd (f.map_add (a1, AbGroup.zero) (a2, AbGroup.zero))
        change (f.toFun (AbGroup.add a1 a2, AbGroup.add AbGroup.zero AbGroup.zero)).2 = _ at hm
        rw [AbGroup.zero_add] at hm
        exact hm
    }
    exact h.1 g
  have h21 : ∀ b : B, (f.toFun (AbGroup.zero, b)).1 = AbGroup.zero := by
    let g : GroupHom B A := {
      toFun := fun b => (f.toFun (AbGroup.zero, b)).1
      map_add := fun b1 b2 => by
        have hm := congrArg Prod.fst (f.map_add (AbGroup.zero, b1) (AbGroup.zero, b2))
        change (f.toFun (AbGroup.add AbGroup.zero AbGroup.zero, AbGroup.add b1 b2)).1 = _ at hm
        rw [AbGroup.zero_add] at hm
        exact hm
    }
    exact h.2 g
  have h12_inv : ∀ a : A, (f.invFun (a, AbGroup.zero)).2 = AbGroup.zero := by
    let g : GroupHom A B := {
      toFun := fun a => (f.invFun (a, AbGroup.zero)).2
      map_add := fun a1 a2 => by
        have hm := congrArg Prod.snd (f.inv_map_add (a1, AbGroup.zero) (a2, AbGroup.zero))
        change (f.invFun (AbGroup.add a1 a2, AbGroup.add AbGroup.zero AbGroup.zero)).2 = _ at hm
        rw [AbGroup.zero_add] at hm
        exact hm
    }
    exact h.1 g
  have h21_inv : ∀ b : B, (f.invFun (AbGroup.zero, b)).1 = AbGroup.zero := by
    let g : GroupHom B A := {
      toFun := fun b => (f.invFun (AbGroup.zero, b)).1
      map_add := fun b1 b2 => by
        have hm := congrArg Prod.fst (f.inv_map_add (AbGroup.zero, b1) (AbGroup.zero, b2))
        change (f.invFun (AbGroup.add AbGroup.zero AbGroup.zero, AbGroup.add b1 b2)).1 = _ at hm
        rw [AbGroup.zero_add] at hm
        exact hm
    }
    exact h.2 g
  let fA : GroupAut A := {
    toFun := fun a => (f.toFun (a, AbGroup.zero)).1
    invFun := fun a => (f.invFun (a, AbGroup.zero)).1
    left_inv := fun a => by
      have hp : f.toFun (a, AbGroup.zero) = ((f.toFun (a, AbGroup.zero)).1, AbGroup.zero) :=
        Prod.ext rfl (h12 a)
      have hl := congrArg Prod.fst (f.left_inv (a, AbGroup.zero))
      rw [hp] at hl
      exact hl
    right_inv := fun a => by
      have hp : f.invFun (a, AbGroup.zero) = ((f.invFun (a, AbGroup.zero)).1, AbGroup.zero) :=
        Prod.ext rfl (h12_inv a)
      have hr := congrArg Prod.fst (f.right_inv (a, AbGroup.zero))
      rw [hp] at hr
      exact hr
    map_add := fun a1 a2 => by
      have hm := congrArg Prod.fst (f.map_add (a1, AbGroup.zero) (a2, AbGroup.zero))
      change (f.toFun (AbGroup.add a1 a2, AbGroup.add AbGroup.zero AbGroup.zero)).1 = _ at hm
      rw [AbGroup.zero_add] at hm
      exact hm
  }
  let fB : GroupAut B := {
    toFun := fun b => (f.toFun (AbGroup.zero, b)).2
    invFun := fun b => (f.invFun (AbGroup.zero, b)).2
    left_inv := fun b => by
      have hp : f.toFun (AbGroup.zero, b) = (AbGroup.zero, (f.toFun (AbGroup.zero, b)).2) :=
        Prod.ext (h21 b) rfl
      have hl := congrArg Prod.snd (f.left_inv (AbGroup.zero, b))
      rw [hp] at hl
      exact hl
    right_inv := fun b => by
      have hp : f.invFun (AbGroup.zero, b) = (AbGroup.zero, (f.invFun (AbGroup.zero, b)).2) :=
        Prod.ext (h21_inv b) rfl
      have hr := congrArg Prod.snd (f.right_inv (AbGroup.zero, b))
      rw [hp] at hr
      exact hr
    map_add := fun b1 b2 => by
      have hm := congrArg Prod.snd (f.map_add (AbGroup.zero, b1) (AbGroup.zero, b2))
      change (f.toFun (AbGroup.add AbGroup.zero AbGroup.zero, AbGroup.add b1 b2)).2 = _ at hm
      rw [AbGroup.zero_add] at hm
      exact hm
  }
  refine ⟨fA, fB, fun a b => ?_⟩
  have hsplit : (a, b) = AbGroup.add (a, AbGroup.zero) (AbGroup.zero, b) :=
    Prod.ext (AbGroup.add_zero a).symm (AbGroup.zero_add b).symm
  rw [hsplit, f.map_add]
  apply Prod.ext
  · change AbGroup.add (f.toFun (a, AbGroup.zero)).1 (f.toFun (AbGroup.zero, b)).1 = _
    rw [h21 b, AbGroup.add_zero]
  · change AbGroup.add (f.toFun (a, AbGroup.zero)).2 (f.toFun (AbGroup.zero, b)).2 = _
    rw [h12 a, AbGroup.zero_add]

/-- **Theorem 2 (Hom-Orthogonal Direct Product Decomposition)**:
    Whenever `Hom(A, B) = 0` and `Hom(B, A) = 0`, the MA-group of `A × B` decomposes
    canonically (and constructively!) as:
      `F_{A × B} ≅ (Orbit(B) → F_A) × (Orbit(A) → F_B)`. -/
def maGroup_prod_iso (A : Type u) (B : Type v) [AbGroup A] [AbGroup B]
    (h : HomOrthogonal A B) :
    AbGroupIso (PowerMap (A × B)) ((Orbit B → PowerMap A) × (Orbit A → PowerMap B)) where
  toFun := fun φ =>
    ( fun ωB => Quotient.liftOn ωB
        (fun b => {
          toFun := fun a => (φ.toFun (a, b)).1
          map_neg := fun a => by
            have h1 := congrArg Prod.fst (φ.comm_aut (prodAut (GroupAut.negAut A) (GroupAut.id B)) (a, b))
            exact h1
          comm_aut := fun fA a => by
            have h1 := congrArg Prod.fst (φ.comm_aut (prodAut fA (GroupAut.id B)) (a, b))
            exact h1
        })
        (fun b1 b2 ⟨gB, hgB⟩ => PowerMap.ext fun a => by
          have h1 := congrArg Prod.fst (φ.comm_aut (prodAut (GroupAut.id A) gB) (a, b1))
          change (φ.toFun (a, gB.toFun b1)).1 = (φ.toFun (a, b1)).1 at h1
          rw [hgB] at h1
          exact h1.symm),
      fun ωA => Quotient.liftOn ωA
        (fun a => {
          toFun := fun b => (φ.toFun (a, b)).2
          map_neg := fun b => by
            have h1 := congrArg Prod.snd (φ.comm_aut (prodAut (GroupAut.id A) (GroupAut.negAut B)) (a, b))
            exact h1
          comm_aut := fun fB b => by
            have h1 := congrArg Prod.snd (φ.comm_aut (prodAut (GroupAut.id A) fB) (a, b))
            exact h1
        })
        (fun a1 a2 ⟨gA, hgA⟩ => PowerMap.ext fun b => by
          have h1 := congrArg Prod.snd (φ.comm_aut (prodAut gA (GroupAut.id B)) (a1, b))
          change (φ.toFun (gA.toFun a1, b)).2 = (φ.toFun (a1, b)).2 at h1
          rw [hgA] at h1
          exact h1.symm) )
  invFun := fun ψ => {
    toFun := fun p =>
      ((ψ.1 (Quotient.mk (OrbitSetoid B) p.2)).toFun p.1,
       (ψ.2 (Quotient.mk (OrbitSetoid A) p.1)).toFun p.2)
    map_neg := fun p => by
      have hqB : Quotient.mk (OrbitSetoid B) (AbGroup.neg p.2) = Quotient.mk (OrbitSetoid B) p.2 :=
        Quotient.sound ⟨GroupAut.negAut B, AbGroup.neg_neg p.2⟩
      have hqA : Quotient.mk (OrbitSetoid A) (AbGroup.neg p.1) = Quotient.mk (OrbitSetoid A) p.1 :=
        Quotient.sound ⟨GroupAut.negAut A, AbGroup.neg_neg p.1⟩
      apply Prod.ext
      · change (ψ.1 (Quotient.mk (OrbitSetoid B) (AbGroup.neg p.2))).toFun (AbGroup.neg p.1) = _
        rw [hqB, (ψ.1 _).map_neg]; rfl
      · change (ψ.2 (Quotient.mk (OrbitSetoid A) (AbGroup.neg p.1))).toFun (AbGroup.neg p.2) = _
        rw [hqA, (ψ.2 _).map_neg]; rfl
    comm_aut := fun f p => by
      obtain ⟨fA, fB, hf⟩ := aut_prod_split h f
      rw [hf p.1 p.2, hf]
      have hqB : Quotient.mk (OrbitSetoid B) (fB.toFun p.2) = Quotient.mk (OrbitSetoid B) p.2 :=
        Quotient.sound ⟨fB.symm, fB.left_inv p.2⟩
      have hqA : Quotient.mk (OrbitSetoid A) (fA.toFun p.1) = Quotient.mk (OrbitSetoid A) p.1 :=
        Quotient.sound ⟨fA.symm, fA.left_inv p.1⟩
      apply Prod.ext
      · change (ψ.1 (Quotient.mk (OrbitSetoid B) (fB.toFun p.2))).toFun (fA.toFun p.1) = _
        rw [hqB, (ψ.1 _).comm_aut]
      · change (ψ.2 (Quotient.mk (OrbitSetoid A) (fA.toFun p.1))).toFun (fB.toFun p.2) = _
        rw [hqA, (ψ.2 _).comm_aut]
  }
  left_inv := fun φ => PowerMap.ext fun p => Prod.ext rfl rfl
  right_inv := fun ψ => Prod.ext
    (funext fun ωB => Quotient.inductionOn ωB fun b => PowerMap.ext fun a => rfl)
    (funext fun ωA => Quotient.inductionOn ωA fun a => PowerMap.ext fun b => rfl)
  map_add := fun _ _ => Prod.ext
    (funext fun ωB => Quotient.inductionOn ωB fun _ => PowerMap.ext fun _ => rfl)
    (funext fun ωA => Quotient.inductionOn ωA fun _ => PowerMap.ext fun _ => rfl)

/-- Extended Euclidean algorithm / Bézout's identity for `Nat.gcd`. -/
def bezout (a b : Nat) : Int × Int :=
  if _hb : b = 0 then (1, 0)
  else
    let p := bezout b (a % b)
    (p.2, p.1 - Int.ofNat (a / b) * p.2)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

theorem bezout_spec (a b : Nat) :
    (bezout a b).1 * Int.ofNat a + (bezout a b).2 * Int.ofNat b = Int.ofNat (Nat.gcd a b) := by
  unfold bezout
  split
  · next hb =>
    subst hb
    simp [Nat.gcd_zero_right]
  · next hb =>
    have ih := bezout_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have hdiv : Int.ofNat a = Int.ofNat (a / b) * Int.ofNat b + Int.ofNat (a % b) := by
      have h : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have h1 : Int.ofNat (b * (a / b) + a % b) = Int.ofNat a := congrArg Int.ofNat h
      have h2 : Int.ofNat (b * (a / b) + a % b) =
          Int.ofNat b * Int.ofNat (a / b) + Int.ofNat (a % b) := rfl
      rw [h2, Int.mul_comm (Int.ofNat b)] at h1
      exact h1.symm
    rw [hgcd, ← ih]
    dsimp only
    let u := (bezout b (a % b)).1
    let v := (bezout b (a % b)).2
    show v * Int.ofNat a + (u - Int.ofNat (a / b) * v) * Int.ofNat b =
      u * Int.ofNat b + v * Int.ofNat (a % b)
    rw [hdiv, Int.mul_add, Int.sub_mul]
    have hassoc : Int.ofNat (a / b) * v * Int.ofNat b = v * (Int.ofNat (a / b) * Int.ofNat b) := by
      rw [Int.mul_comm (Int.ofNat (a / b)) v, Int.mul_assoc]
    rw [hassoc]
    omega
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero (by assumption))

theorem bezout_spec_cast (a b : Nat) :
    (bezout a b).1 * (a : Int) + (bezout a b).2 * (b : Int) = (Nat.gcd a b : Int) :=
  bezout_spec a b

/-- Coprime-exponent abelian groups are automatically Hom-orthogonal. -/
theorem coprime_exponent_homOrthogonal {A : Type u} {B : Type v} [AbGroup A] [AbGroup B]
    {m n : Nat} (hA : ∀ a : A, AbGroup.nsmul m a = AbGroup.zero)
    (hB : ∀ b : B, AbGroup.nsmul n b = AbGroup.zero)
    (hcop : Nat.gcd m n = 1) : HomOrthogonal A B := by
  have hbez := bezout_spec m n
  rw [hcop] at hbez
  let u := (bezout m n).1
  let v := (bezout m n).2
  have hbez' : u * Int.ofNat m + v * Int.ofNat n = 1 := hbez
  constructor
  · intro h a
    have h1 : AbGroup.zsmul (u * Int.ofNat m + v * Int.ofNat n) (h.toFun a) = h.toFun a := by
      rw [hbez', AbGroup.zsmul_one]
    rw [← h1, AbGroup.zsmul_add, AbGroup.zsmul_mul, AbGroup.zsmul_mul,
        AbGroup.zsmul_ofNat, AbGroup.zsmul_ofNat,
        ← h.map_nsmul, hA a, h.map_zero, hB (h.toFun a),
        AbGroup.zsmul_zero_right, AbGroup.zsmul_zero_right, AbGroup.zero_add]
  · intro h b
    have h1 : AbGroup.zsmul (u * Int.ofNat m + v * Int.ofNat n) (h.toFun b) = h.toFun b := by
      rw [hbez', AbGroup.zsmul_one]
    rw [← h1, AbGroup.zsmul_add, AbGroup.zsmul_mul, AbGroup.zsmul_mul,
        AbGroup.zsmul_ofNat, AbGroup.zsmul_ofNat,
        hA (h.toFun b), ← h.map_nsmul, hB b, h.map_zero,
        AbGroup.zsmul_zero_right, AbGroup.zsmul_zero_right, AbGroup.zero_add]

/-- Corollary: Coprime-exponent direct product decomposition of MA-groups
    (yielding full primary decomposition for all finite abelian groups). -/
def maGroup_coprime_prod_iso (A : Type u) (B : Type v) [AbGroup A] [AbGroup B]
    {m n : Nat} (hA : ∀ a : A, AbGroup.nsmul m a = AbGroup.zero)
    (hB : ∀ b : B, AbGroup.nsmul n b = AbGroup.zero)
    (hcop : Nat.gcd m n = 1) :
    AbGroupIso (PowerMap (A × B)) ((Orbit B → PowerMap A) × (Orbit A → PowerMap B)) :=
  maGroup_prod_iso A B (coprime_exponent_homOrthogonal hA hB hcop)

/-! ## Section 4: Theorem 3 — Exact Fixed-Point Subgroup Theorem for ALL Finite Abelian `p`-Groups -/

/-- The cyclic group `ℤ / m ℤ` for `m > 0`. -/
structure ZMod (m : Nat) (hm : 0 < m) where
  val : Nat
  isLt : val < m

theorem ZMod.ext {m : Nat} {hm : 0 < m} {a b : ZMod m hm} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp only [ZMod.mk.injEq]
  exact h

def ZMod.ofNat {m : Nat} (hm : 0 < m) (n : Nat) : ZMod m hm :=
  ⟨n % m, Nat.mod_lt n hm⟩

def ZMod.ofInt {m : Nat} (hm : 0 < m) (k : Int) : ZMod m hm :=
  ⟨(k % (m : Int)).toNat, by
    have hlt : k % (m : Int) < (m : Int) := Int.emod_lt_of_pos k (by omega)
    have hnn : 0 ≤ k % (m : Int) := Int.emod_nonneg k (by omega)
    omega⟩

instance zmodAbGroup (m : Nat) (hm : 0 < m) : AbGroup (ZMod m hm) where
  zero := ⟨0, hm⟩
  add := fun a b => ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg := fun a => ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  add_assoc := fun a b c => ZMod.ext <| by
    change ((a.val + b.val) % m + c.val) % m = (a.val + (b.val + c.val) % m) % m
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => ZMod.ext <| by
    change (a.val + b.val) % m = (b.val + a.val) % m
    rw [Nat.add_comm]
  zero_add := fun a => ZMod.ext <| by
    change (0 + a.val) % m = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg := fun a => ZMod.ext <| by
    change (a.val + (m - a.val) % m) % m = 0
    rw [Nat.add_mod_mod]
    have hle : a.val ≤ m := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_of_le hle, Nat.mod_self]

theorem ZMod.nsmul_val {m : Nat} {hm : 0 < m} (n : Nat) (a : ZMod m hm) :
    (AbGroup.nsmul n a).val = (n * a.val) % m := by
  induction n with
  | zero =>
    change 0 = (0 * a.val) % m
    simp
  | succ k ih =>
    change ((AbGroup.nsmul k a).val + a.val) % m = ((k + 1) * a.val) % m
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem ZMod.ofInt_add {m : Nat} (hm : 0 < m) (a b : Int) :
    ZMod.ofInt hm (a + b) = AbGroup.add (ZMod.ofInt hm a) (ZMod.ofInt hm b) := by
  apply ZMod.ext
  change ((a + b) % (m : Int)).toNat =
    ((a % (m : Int)).toNat + (b % (m : Int)).toNat) % m
  have ha0 : 0 ≤ a % (m : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (m : Int) := Int.emod_nonneg b (by omega)
  have h1 : (a + b) % (m : Int) = (a % (m : Int) + b % (m : Int)) % (m : Int) :=
    Int.add_emod a b (m : Int)
  rw [h1]
  have hcast : a % (m : Int) + b % (m : Int) =
      (((a % (m : Int)).toNat + (b % (m : Int)).toNat : Nat) : Int) := by omega
  rw [hcast, ← Int.natCast_emod]
  rfl

theorem ZMod.ofInt_zero {m : Nat} (hm : 0 < m) : ZMod.ofInt hm 0 = AbGroup.zero := by
  apply ZMod.ext
  change ((0 : Int) % (m : Int)).toNat = 0
  simp

theorem ZMod.ofInt_ofNat {m : Nat} (hm : 0 < m) (n : Nat) :
    ZMod.ofInt hm ((n : Int)) = ZMod.ofNat hm n := by
  apply ZMod.ext
  change ((n : Int) % (m : Int)).toNat = n % m
  rw [← Int.natCast_emod]
  rfl

theorem ZMod.ofInt_eq_iff {m : Nat} (hm : 0 < m) (a b : Int) :
    ZMod.ofInt hm a = ZMod.ofInt hm b ↔ (m : Int) ∣ (a - b) := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    change (a % (m : Int)).toNat = (b % (m : Int)).toNat at hv
    have ha0 : 0 ≤ a % (m : Int) := Int.emod_nonneg a (by omega)
    have hb0 : 0 ≤ b % (m : Int) := Int.emod_nonneg b (by omega)
    have hmod : a % (m : Int) = b % (m : Int) := by omega
    refine ⟨a / (m : Int) - b / (m : Int), ?_⟩
    have ha := Int.mul_ediv_add_emod a (m : Int)
    have hb := Int.mul_ediv_add_emod b (m : Int)
    rw [Int.mul_sub]
    omega
  · intro ⟨q, hq⟩
    apply ZMod.ext
    change (a % (m : Int)).toNat = (b % (m : Int)).toNat
    have hab : a = b + (m : Int) * q := by omega
    rw [hab, Int.add_mul_emod_self_left]

theorem ZMod.nsmul_eq_zero_of_exp {P : Type u} [AbGroup P] {m : Nat}
    (hexp : ∀ x : P, AbGroup.nsmul m x = AbGroup.zero) (k : Int) (x : P)
    (hdvd : (m : Int) ∣ k) : AbGroup.zsmul k x = AbGroup.zero := by
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Int.mul_comm, AbGroup.zsmul_mul, AbGroup.zsmul_natCast, hexp x, AbGroup.zsmul_zero_right]

theorem ZMod.zsmul_congr_mod {P : Type u} [AbGroup P] {m : Nat}
    (hexp : ∀ x : P, AbGroup.nsmul m x = AbGroup.zero) {a b : Int} (x : P)
    (hdvd : (m : Int) ∣ (a - b)) : AbGroup.zsmul a x = AbGroup.zsmul b x := by
  apply AbGroup.sub_eq_zero.mp
  rw [← AbGroup.zsmul_sub]
  exact ZMod.nsmul_eq_zero_of_exp hexp (a - b) x hdvd

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem IsPrime.pow_pos {p : Nat} (hp : IsPrime p) (k : Nat) : 0 < p ^ k :=
  Nat.pow_pos hp.pos

theorem IsPrime.gcd_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp'
  · exact h1
  · exfalso
    rw [← hp'] at hnd
    exact hnd (Nat.gcd_dvd_right p a)

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := hp.gcd_eq_one_of_not_dvd ha
    have hbez := bezout_spec_cast p a
    rw [hcop] at hbez
    obtain ⟨k, hk⟩ := h
    let q : Int := (bezout p a).1 * (b : Int) + (bezout p a).2 * (k : Int)
    have h1 : (b : Int) = (p : Int) * q := by
      have hmul : ((bezout p a).1 * (p : Int) + (bezout p a).2 * (a : Int)) * (b : Int) =
          (1 : Int) * (b : Int) := congrArg (fun z => z * (b : Int)) hbez
      have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        have hk' : ((a * b : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Int.ofNat hk
        exact hk'
      rw [Int.add_mul, Int.one_mul, Int.mul_assoc (bezout p a).2 (a : Int) (b : Int), hab] at hmul
      dsimp only [q]
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm (p : Int) (bezout p a).1, Int.mul_comm (p : Int) (bezout p a).2,
          Int.mul_assoc (bezout p a).2]
      exact hmul.symm
    have hpos : 0 ≤ q := by
      have hp0 : (0 : Int) < (p : Int) := by have := hp.1; omega
      apply Classical.byContradiction; intro hneg
      have hle : q ≤ -1 := by omega
      have hmul_neg : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    refine ⟨q.toNat, ?_⟩
    have hcast : (q.toNat : Int) = q := by omega
    have h2 : (b : Int) = ((p * q.toNat : Nat) : Int) := by
      have hm : ((p * q.toNat : Nat) : Int) = (p : Int) * (q.toNat : Int) := rfl
      rw [hm, hcast, h1]
    exact Int.ofNat.inj h2

theorem IsPrime.dvd_pow_cases {p k d : Nat} (hp : IsPrime p) (hd : d ∣ p ^ k) :
    ∃ j : Nat, j ≤ k ∧ d = p ^ j := by
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one hd⟩
  | succ k ih =>
    by_cases hpd : p ∣ d
    · obtain ⟨q, hq⟩ := hpd
      have hq_dvd : q ∣ p ^ k := by
        obtain ⟨m, hm⟩ := hd
        rw [hq, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc] at hm
        have hm' := Nat.eq_of_mul_eq_mul_left hp.pos hm
        exact ⟨m, hm'⟩
      obtain ⟨j, hjle, hj⟩ := ih hq_dvd
      refine ⟨j + 1, Nat.succ_le_succ hjle, ?_⟩
      rw [hq, hj, Nat.pow_succ, Nat.mul_comm]
    · have hcop : Nat.gcd p d = 1 := hp.gcd_eq_one_of_not_dvd hpd
      have hd1 : d ∣ p ^ k := by
        obtain ⟨m, hm⟩ := hd
        rw [Nat.pow_succ] at hm
        have hbez := bezout_spec_cast p d
        rw [hcop] at hbez
        let q : Int := (bezout p d).1 * (m : Int) + (bezout p d).2 * ((p ^ k : Nat) : Int)
        have h1 : ((p ^ k : Nat) : Int) = (d : Int) * q := by
          have hmul : ((bezout p d).1 * (p : Int) + (bezout p d).2 * (d : Int)) * ((p ^ k : Nat) : Int) =
              (1 : Int) * ((p ^ k : Nat) : Int) := congrArg (fun z => z * ((p ^ k : Nat) : Int)) hbez
          rw [Int.add_mul, Int.one_mul] at hmul
          have hcomm : (bezout p d).1 * (p : Int) * ((p ^ k : Nat) : Int) =
              (bezout p d).1 * ((d : Int) * (m : Int)) := by
            have hdm : (p : Int) * ((p ^ k : Nat) : Int) = (d : Int) * (m : Int) := by
              have h' : ((p * p ^ k : Nat) : Int) = ((d * m : Nat) : Int) := by
                rw [Nat.mul_comm p (p ^ k), hm]
              exact h'
            rw [Int.mul_assoc, hdm]
          rw [hcomm] at hmul
          dsimp only [q]
          rw [Int.mul_add]
          have ha : (d : Int) * ((bezout p d).1 * (m : Int)) = (bezout p d).1 * ((d : Int) * (m : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm (d : Int) (bezout p d).1, Int.mul_assoc]
          have hb : (d : Int) * ((bezout p d).2 * ((p ^ k : Nat) : Int)) =
              (bezout p d).2 * (d : Int) * ((p ^ k : Nat) : Int) := by
            rw [← Int.mul_assoc, Int.mul_comm (d : Int) (bezout p d).2]
          rw [ha, hb, hmul]
        have hdpos : 0 < d := by
          apply Classical.byContradiction; intro h0
          have hd0 : d = 0 := by omega
          rw [hd0, Nat.zero_mul] at hm
          have hpowpos := hp.pow_pos (k + 1)
          rw [Nat.pow_succ] at hpowpos
          omega
        have hqnn : 0 ≤ q := by
          apply Classical.byContradiction; intro hneg
          have hle : q ≤ -1 := by omega
          have : (d : Int) * q ≤ (d : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
        refine ⟨q.toNat, ?_⟩
        have hcast : (q.toNat : Int) = q := by omega
        have h2 : ((p ^ k : Nat) : Int) = ((d * q.toNat : Nat) : Int) := by
          have hm' : ((d * q.toNat : Nat) : Int) = (d : Int) * (q.toNat : Int) := rfl
          rw [hm', hcast, h1]
        exact Int.ofNat.inj h2
      obtain ⟨j, hjle, hj⟩ := ih hd1
      exact ⟨j, Nat.le_succ_of_le hjle, hj⟩

theorem IsPrime.gcd_pow_eq_one {p a E : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd a (p ^ E) = 1 := by
  obtain ⟨j, _, hj⟩ := hp.dvd_pow_cases (Nat.gcd_dvd_right a (p ^ E))
  cases j with
  | zero => rw [hj, Nat.pow_zero]
  | succ j =>
    exfalso
    have hpd : p ∣ Nat.gcd a (p ^ E) := by
      rw [hj, Nat.pow_succ]
      exact ⟨p ^ j, Nat.mul_comm _ _⟩
    exact hnd (Nat.dvd_trans hpd (Nat.gcd_dvd_left a (p ^ E)))

/-- Subgroup of an abelian group `P`. -/
structure Subgroup (P : Type u) [AbGroup P] where
  mem : P → Prop
  zero_mem : mem AbGroup.zero
  add_mem : ∀ {x y : P}, mem x → mem y → mem (AbGroup.add x y)
  neg_mem : ∀ {x : P}, mem x → mem (AbGroup.neg x)

namespace Subgroup

variable {P : Type u} [AbGroup P]

theorem sub_mem (K : Subgroup P) {x y : P} (hx : K.mem x) (hy : K.mem y) :
    K.mem (AbGroup.sub x y) :=
  K.add_mem hx (K.neg_mem hy)

theorem nsmul_mem (K : Subgroup P) {x : P} (hx : K.mem x) : ∀ n : Nat, K.mem (AbGroup.nsmul n x)
  | 0 => K.zero_mem
  | n + 1 => K.add_mem (K.nsmul_mem hx n) hx

theorem zsmul_mem (K : Subgroup P) {x : P} (hx : K.mem x) : ∀ k : Int, K.mem (AbGroup.zsmul k x)
  | Int.ofNat n => K.nsmul_mem hx n
  | Int.negSucc n => K.neg_mem (K.nsmul_mem hx (n + 1))

/-- The subgroup `K + ⟨a⟩`. -/
def adjoin (K : Subgroup P) (a : P) : Subgroup P where
  mem := fun v => ∃ u : P, K.mem u ∧ ∃ t : Int, v = AbGroup.add u (AbGroup.zsmul t a)
  zero_mem := ⟨AbGroup.zero, K.zero_mem, 0, by rw [AbGroup.zsmul_zero, AbGroup.zero_add]⟩
  add_mem := fun ⟨u1, hu1, t1, hv1⟩ ⟨u2, hu2, t2, hv2⟩ =>
    ⟨AbGroup.add u1 u2, K.add_mem hu1 hu2, t1 + t2, by
      rw [hv1, hv2, AbGroup.zsmul_add, AbGroup.add_assoc, ← AbGroup.add_assoc (AbGroup.zsmul t1 a) u2,
          AbGroup.add_comm (AbGroup.zsmul t1 a) u2, AbGroup.add_assoc u2, ← AbGroup.add_assoc]⟩
  neg_mem := fun ⟨u, hu, t, hv⟩ =>
    ⟨AbGroup.neg u, K.neg_mem hu, -t, by
      rw [hv, AbGroup.neg_add_distrib, AbGroup.zsmul_neg]⟩

end Subgroup

/-- Homomorphism defined on a subgroup `K ≤ P` into `ZMod m hm`. -/
structure SubHom (P : Type u) [AbGroup P] (K : Subgroup P) (m : Nat) (hm : 0 < m) where
  toFun : (x : P) → K.mem x → ZMod m hm
  map_add : ∀ {x y : P} (hx : K.mem x) (hy : K.mem y),
    toFun (AbGroup.add x y) (K.add_mem hx hy) = AbGroup.add (toFun x hx) (toFun y hy)

namespace SubHom

variable {P : Type u} [AbGroup P] {K : Subgroup P} {m : Nat} {hm : 0 < m}

theorem map_zero (π : SubHom P K m hm) : π.toFun AbGroup.zero K.zero_mem = AbGroup.zero := by
  have h1 : AbGroup.add (π.toFun AbGroup.zero K.zero_mem) (π.toFun AbGroup.zero K.zero_mem) =
      AbGroup.add (π.toFun AbGroup.zero K.zero_mem) AbGroup.zero := by
    rw [AbGroup.add_zero, ← π.map_add K.zero_mem K.zero_mem]
    have hcongr : ∀ {x y : P} (hx : K.mem x) (hy : K.mem y), x = y → π.toFun x hx = π.toFun y hy := by
      intro x y hx hy hxy; subst hxy; rfl
    exact hcongr _ _ (AbGroup.zero_add AbGroup.zero)
  exact AbGroup.add_left_cancel h1

theorem map_neg (π : SubHom P K m hm) {x : P} (hx : K.mem x) :
    π.toFun (AbGroup.neg x) (K.neg_mem hx) = AbGroup.neg (π.toFun x hx) := by
  apply AbGroup.neg_unique
  rw [← π.map_add hx (K.neg_mem hx)]
  have hcongr : ∀ {a b : P} (ha : K.mem a) (hb : K.mem b), a = b → π.toFun a ha = π.toFun b hb := by
    intro a b ha hb hab; subst hab; rfl
  exact (hcongr _ K.zero_mem (AbGroup.add_neg x)).trans π.map_zero

theorem map_nsmul (π : SubHom P K m hm) {x : P} (hx : K.mem x) :
    ∀ n : Nat, π.toFun (AbGroup.nsmul n x) (K.nsmul_mem hx n) = AbGroup.nsmul n (π.toFun x hx)
  | 0 => π.map_zero
  | n + 1 => by
    change π.toFun (AbGroup.add (AbGroup.nsmul n x) x) (K.add_mem (K.nsmul_mem hx n) hx) =
      AbGroup.add (AbGroup.nsmul n (π.toFun x hx)) (π.toFun x hx)
    rw [π.map_add (K.nsmul_mem hx n) hx, π.map_nsmul hx n]

theorem map_zsmul (π : SubHom P K m hm) {x : P} (hx : K.mem x) :
    ∀ k : Int, π.toFun (AbGroup.zsmul k x) (K.zsmul_mem hx k) = AbGroup.zsmul k (π.toFun x hx)
  | Int.ofNat n => π.map_nsmul hx n
  | Int.negSucc n => by
    change π.toFun (AbGroup.neg (AbGroup.nsmul (n + 1) x)) (K.neg_mem (K.nsmul_mem hx (n + 1))) =
      AbGroup.neg (AbGroup.nsmul (n + 1) (π.toFun x hx))
    rw [π.map_neg (K.nsmul_mem hx (n + 1)), π.map_nsmul hx (n + 1)]

end SubHom

/-- Well-ordering principle on `Nat`: every nonempty predicate has a least witness. -/
private theorem exists_least_le (Q : Nat → Prop) :
    ∀ bound : Nat, (∃ j : Nat, j ≤ bound ∧ Q j) →
      ∃ k : Nat, k ≤ bound ∧ Q k ∧ ∀ j : Nat, j < k → ¬ Q j := by
  intro bound
  induction bound with
  | zero =>
    intro ⟨j, hjle, hqj⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨0, Nat.le_refl 0, hqj, fun _ hlt => by omega⟩
  | succ b ih =>
    intro ⟨j, hjle, hqj⟩
    by_cases hex : ∃ i : Nat, i ≤ b ∧ Q i
    · obtain ⟨k, hkle, hqk, hmin⟩ := ih hex
      exact ⟨k, Nat.le_succ_of_le hkle, hqk, hmin⟩
    · have hjb : j = b + 1 := by
        apply Classical.byContradiction; intro hne
        exact hex ⟨j, by omega, hqj⟩
      subst hjb
      exact ⟨b + 1, Nat.le_refl _, hqj, fun i hi hqi => hex ⟨i, Nat.le_of_lt_succ hi, hqi⟩⟩

/-- If `k` is the least exponent with `p^k • a ∈ K`, then `t • a ∈ K ↔ (p^k : Int) ∣ t`. -/
private theorem zsmul_mem_iff_pow_dvd {P : Type u} [AbGroup P] {p : Nat} (hp : IsPrime p)
    (K : Subgroup P) (a : P) {k : Nat}
    (hk : K.mem (AbGroup.nsmul (p ^ k) a))
    (hmin : ∀ j : Nat, j < k → ¬ K.mem (AbGroup.nsmul (p ^ j) a))
    (t : Int) : K.mem (AbGroup.zsmul t a) ↔ ((p ^ k : Nat) : Int) ∣ t := by
  constructor
  · intro ht
    have hpk_pos : 0 < p ^ k := hp.pow_pos k
    let r : Nat := (t % ((p ^ k : Nat) : Int)).toNat
    have hr_lt : r < p ^ k := by
      have h1 : t % ((p ^ k : Nat) : Int) < ((p ^ k : Nat) : Int) := Int.emod_lt_of_pos t (by omega)
      have h2 : 0 ≤ t % ((p ^ k : Nat) : Int) := Int.emod_nonneg t (by omega)
      omega
    have hr_cast : (r : Int) = t % ((p ^ k : Nat) : Int) := by
      have h2 : 0 ≤ t % ((p ^ k : Nat) : Int) := Int.emod_nonneg t (by omega)
      omega
    have hr_mem : K.mem (AbGroup.nsmul r a) := by
      have hdiv := Int.mul_ediv_add_emod t (((p ^ k : Nat) : Int))
      have hsub : (r : Int) = t - ((p ^ k : Nat) : Int) * (t / ((p ^ k : Nat) : Int)) := by omega
      have hz : AbGroup.nsmul r a =
          AbGroup.sub (AbGroup.zsmul t a) (AbGroup.zsmul (t / ((p ^ k : Nat) : Int)) (AbGroup.nsmul (p ^ k) a)) := by
        rw [← AbGroup.zsmul_natCast, hsub, AbGroup.zsmul_sub, Int.mul_comm, AbGroup.zsmul_mul, AbGroup.zsmul_natCast]
      rw [hz]
      exact K.sub_mem ht (K.zsmul_mem hk _)
    by_cases hr0 : r = 0
    · refine ⟨t / ((p ^ k : Nat) : Int), ?_⟩
      have hdiv := Int.mul_ediv_add_emod t (((p ^ k : Nat) : Int))
      omega
    · exfalso
      let d := Nat.gcd r (p ^ k)
      obtain ⟨j, hjle, hjd⟩ := hp.dvd_pow_cases (Nat.gcd_dvd_right r (p ^ k))
      have hjlt : j < k := by
        apply Classical.byContradiction; intro hge
        have hjk : j = k := by omega
        rw [hjk] at hjd
        have hdvd : p ^ k ∣ r := by
          rw [← hjd]
          exact Nat.gcd_dvd_left r (p ^ k)
        have hle : p ^ k ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd
        omega
      have hbez := bezout_spec_cast r (p ^ k)
      rw [hjd] at hbez
      have hpj_mem : K.mem (AbGroup.nsmul (p ^ j) a) := by
        rw [← AbGroup.zsmul_natCast, ← hbez, AbGroup.zsmul_add, AbGroup.zsmul_mul, AbGroup.zsmul_mul,
            AbGroup.zsmul_natCast, AbGroup.zsmul_natCast]
        exact K.add_mem (K.zsmul_mem hr_mem _) (K.zsmul_mem hk _)
      exact hmin j hjlt hpj_mem
  · intro ⟨q, hq⟩
    rw [hq, Int.mul_comm, AbGroup.zsmul_mul, AbGroup.zsmul_natCast]
    exact K.zsmul_mem hk q

/-- One-step Baer extension: extend `π : K → ZMod (p^E)` to `K + ⟨a⟩`. -/
private noncomputable def extend_subHom_step {P : Type u} [AbGroup P] {p E : Nat}
    (hp : IsPrime p) (hexp : ∀ x : P, AbGroup.nsmul (p ^ E) x = AbGroup.zero)
    (K : Subgroup P) (π : SubHom P K (p ^ E) (hp.pow_pos E)) (a : P) :
    { π' : SubHom P (K.adjoin a) (p ^ E) (hp.pow_pos E) //
      ∀ (u : P) (hu : K.mem u),
        π'.toFun u ⟨u, hu, 0, by rw [AbGroup.zsmul_zero, AbGroup.add_zero]⟩ = π.toFun u hu } := by
  have hex : ∃ j : Nat, j ≤ E ∧ K.mem (AbGroup.nsmul (p ^ j) a) :=
    ⟨E, Nat.le_refl E, by rw [hexp a]; exact K.zero_mem⟩
  have hleast := exists_least_le (fun j => K.mem (AbGroup.nsmul (p ^ j) a)) E hex
  let k : Nat := Classical.choose hleast
  have hk_spec := Classical.choose_spec hleast
  have hkle : k ≤ E := hk_spec.1
  have hk_mem : K.mem (AbGroup.nsmul (p ^ k) a) := hk_spec.2.1
  have hk_min : ∀ j : Nat, j < k → ¬ K.mem (AbGroup.nsmul (p ^ j) a) := hk_spec.2.2
  -- Show p^k divides (π (p^k • a)).val
  let c : Nat := (π.toFun (AbGroup.nsmul (p ^ k) a) hk_mem).val
  have hc_dvd : p ^ k ∣ c := by
    have hmul : AbGroup.nsmul (p ^ (E - k)) (AbGroup.nsmul (p ^ k) a) = AbGroup.zero := by
      rw [← AbGroup.nsmul_mul, ← Nat.pow_add, Nat.add_sub_of_le hkle, hexp a]
    have hpi0 : AbGroup.nsmul (p ^ (E - k)) (π.toFun (AbGroup.nsmul (p ^ k) a) hk_mem) = AbGroup.zero := by
      rw [← π.map_nsmul hk_mem (p ^ (E - k))]
      calc
        π.toFun (AbGroup.nsmul (p ^ (E - k)) (AbGroup.nsmul (p ^ k) a)) (K.nsmul_mem hk_mem _)
          = π.toFun AbGroup.zero K.zero_mem := by congr 1
        _ = AbGroup.zero := π.map_zero
    have hval : (p ^ (E - k) * c) % (p ^ E) = 0 := by
      have hv := congrArg ZMod.val hpi0
      rw [ZMod.nsmul_val] at hv
      exact hv
    have hdvdE : p ^ E ∣ p ^ (E - k) * c := Nat.dvd_of_mod_eq_zero hval
    obtain ⟨q, hq⟩ := hdvdE
    have hpow : p ^ E = p ^ (E - k) * p ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hkle]
    rw [hpow, Nat.mul_assoc] at hq
    exact ⟨q, Nat.eq_of_mul_eq_mul_left (hp.pow_pos (E - k)) hq⟩
  let b : Nat := c / p ^ k
  have hkb : p ^ k * b = c := Nat.mul_div_cancel' hc_dvd
  -- Well-definedness of (u, t) ↦ π(u) + t * b mod p^E
  have hwd : ∀ (u1 u2 : P) (hu1 : K.mem u1) (hu2 : K.mem u2) (t1 t2 : Int),
      AbGroup.add u1 (AbGroup.zsmul t1 a) = AbGroup.add u2 (AbGroup.zsmul t2 a) →
      AbGroup.add (π.toFun u1 hu1) (ZMod.ofInt (hp.pow_pos E) (t1 * (b : Int))) =
      AbGroup.add (π.toFun u2 hu2) (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int))) := by
    intro u1 u2 hu1 hu2 t1 t2 heq
    have hdiff : AbGroup.zsmul (t1 - t2) a = AbGroup.sub u2 u1 := by
      rw [AbGroup.zsmul_sub]
      apply AbGroup.add_right_cancel (a := u1)
      apply AbGroup.add_right_cancel (a := AbGroup.zsmul t2 a)
      -- simpler: prove (t1 - t2)•a + u1 = u2
      have h1 : AbGroup.add (AbGroup.sub (AbGroup.zsmul t1 a) (AbGroup.zsmul t2 a)) (AbGroup.zsmul t2 a) =
          AbGroup.zsmul t1 a := AbGroup.sub_add_cancel _ _
      have h2 : AbGroup.add (AbGroup.add (AbGroup.sub (AbGroup.zsmul t1 a) (AbGroup.zsmul t2 a)) u1) (AbGroup.zsmul t2 a) =
          AbGroup.add u1 (AbGroup.zsmul t1 a) := by
        rw [AbGroup.add_assoc, AbGroup.add_comm u1 (AbGroup.zsmul t2 a), ← AbGroup.add_assoc, h1, AbGroup.add_comm]
      have h3 : AbGroup.add (AbGroup.add (AbGroup.sub u2 u1) u1) (AbGroup.zsmul t2 a) =
          AbGroup.add u2 (AbGroup.zsmul t2 a) := by
        rw [AbGroup.sub_add_cancel]
      rw [h2, h3, heq]
    have hmem : K.mem (AbGroup.zsmul (t1 - t2) a) := by
      rw [hdiff]
      exact K.sub_mem hu2 hu1
    have hdvd : ((p ^ k : Nat) : Int) ∣ (t1 - t2) :=
      (zsmul_mem_iff_pow_dvd hp K a hk_mem hk_min (t1 - t2)).mp hmem
    obtain ⟨q, hq⟩ := hdvd
    have hsub_u : AbGroup.sub u2 u1 = AbGroup.zsmul q (AbGroup.nsmul (p ^ k) a) := by
      rw [← hdiff, hq, Int.mul_comm, AbGroup.zsmul_mul, AbGroup.zsmul_natCast]
    have hpi_sub : AbGroup.sub (π.toFun u2 hu2) (π.toFun u1 hu1) =
        AbGroup.zsmul q (π.toFun (AbGroup.nsmul (p ^ k) a) hk_mem) := by
      rw [← π.map_zsmul hk_mem q]
      have hlhs : AbGroup.sub (π.toFun u2 hu2) (π.toFun u1 hu1) =
          π.toFun (AbGroup.sub u2 u1) (K.sub_mem hu2 hu1) := by
        unfold AbGroup.sub
        rw [π.map_add hu2 (K.neg_mem hu1), π.map_neg hu1]
      rw [hlhs]
      have hcongr : ∀ {x y : P} (hx : K.mem x) (hy : K.mem y), x = y → π.toFun x hx = π.toFun y hy := by
        intro x y hx hy hxy; subst hxy; rfl
      exact hcongr _ _ hsub_u
    -- Convert ZMod.ofInt (t1 * b) - ZMod.ofInt (t2 * b) = q • π(p^k • a)
    have htb : AbGroup.sub (ZMod.ofInt (hp.pow_pos E) (t1 * (b : Int)))
        (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int))) =
        AbGroup.zsmul q (π.toFun (AbGroup.nsmul (p ^ k) a) hk_mem) := by
      have hpi_c : π.toFun (AbGroup.nsmul (p ^ k) a) hk_mem = ZMod.ofInt (hp.pow_pos E) ((c : Int)) := by
        apply ZMod.ext
        rw [ZMod.ofInt_ofNat]
        change c = c % p ^ E
        exact (Nat.mod_eq_of_lt (π.toFun (AbGroup.nsmul (p ^ k) a) hk_mem).isLt).symm
      have hzsmul_ofInt : ∀ (m : Int) (n : Nat),
          AbGroup.zsmul m (ZMod.ofInt (hp.pow_pos E) ((n : Int))) =
          ZMod.ofInt (hp.pow_pos E) (m * (n : Int)) := by
        intro m n
        have hns : ∀ (r : Nat), AbGroup.nsmul r (ZMod.ofInt (hp.pow_pos E) ((n : Int))) =
            ZMod.ofInt (hp.pow_pos E) ((r * n : Nat) : Int) := by
          intro r
          induction r with
          | zero =>
            rw [AbGroup.nsmul_zero, Nat.zero_mul]
            exact (ZMod.ofInt_zero (hp.pow_pos E)).symm
          | succ r ih =>
            rw [AbGroup.nsmul_succ, ih, Nat.succ_mul]
            have hadd : ((r * n + n : Nat) : Int) = ((r * n : Nat) : Int) + (n : Int) := rfl
            rw [hadd, ZMod.ofInt_add]
        cases m with
        | ofNat r => exact hns r
        | negSucc r =>
          change AbGroup.neg (AbGroup.nsmul (r + 1) (ZMod.ofInt (hp.pow_pos E) ((n : Int)))) = _
          rw [hns (r + 1)]
          symm
          apply AbGroup.neg_unique
          rw [← ZMod.ofInt_add]
          have h0 : (((r + 1) * n : Nat) : Int) + Int.negSucc r * (n : Int) = 0 := by
            rw [Int.negSucc_eq, Int.neg_mul]
            have hm : (((r + 1) * n : Nat) : Int) = ((r : Int) + 1) * (n : Int) := by
              have h1 : (((r + 1) * n : Nat) : Int) = ((r + 1 : Nat) : Int) * (n : Int) := rfl
              have h2 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := rfl
              rw [h1, h2]
            rw [hm]
            omega
          rw [h0, ZMod.ofInt_zero]
      rw [hpi_c, hzsmul_ofInt]
      have hneg_ofInt : ∀ z : Int,
          AbGroup.neg (ZMod.ofInt (hp.pow_pos E) z) = ZMod.ofInt (hp.pow_pos E) (-z) := by
        intro z
        symm
        apply AbGroup.neg_unique
        rw [← ZMod.ofInt_add]
        have h0 : z + -z = 0 := by omega
        rw [h0, ZMod.ofInt_zero]
      unfold AbGroup.sub
      rw [hneg_ofInt, ← ZMod.ofInt_add]
      have heq_int : t1 * (b : Int) + -(t2 * (b : Int)) = q * (c : Int) := by
        have hkb_int : ((p ^ k : Nat) : Int) * (b : Int) = (c : Int) := by
          have h1 : ((p ^ k * b : Nat) : Int) = (c : Int) := congrArg Int.ofNat hkb
          exact h1
        have hsub_mul : t1 * (b : Int) + -(t2 * (b : Int)) = (t1 - t2) * (b : Int) := by
          rw [Int.sub_mul]; omega
        rw [hsub_mul, hq, Int.mul_comm (((p ^ k : Nat) : Int)) q, Int.mul_assoc, hkb_int]
      rw [heq_int]
    -- Now combine hpi_sub and htb
    have hcomb : AbGroup.sub (π.toFun u2 hu2) (π.toFun u1 hu1) =
        AbGroup.sub (ZMod.ofInt (hp.pow_pos E) (t1 * (b : Int)))
          (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int))) := hpi_sub.trans htb.symm
    have hadd1 := congrArg (fun z => AbGroup.add z (AbGroup.add (π.toFun u1 hu1) (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int))))) hcomb
    have hl : AbGroup.add (AbGroup.sub (π.toFun u2 hu2) (π.toFun u1 hu1))
        (AbGroup.add (π.toFun u1 hu1) (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int)))) =
        AbGroup.add (π.toFun u2 hu2) (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int))) := by
      rw [← AbGroup.add_assoc, AbGroup.sub_add_cancel]
    have hr : AbGroup.add (AbGroup.sub (ZMod.ofInt (hp.pow_pos E) (t1 * (b : Int)))
          (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int))))
        (AbGroup.add (π.toFun u1 hu1) (ZMod.ofInt (hp.pow_pos E) (t2 * (b : Int)))) =
        AbGroup.add (π.toFun u1 hu1) (ZMod.ofInt (hp.pow_pos E) (t1 * (b : Int))) := by
      rw [AbGroup.add_comm (π.toFun u1 hu1), ← AbGroup.add_assoc, AbGroup.sub_add_cancel, AbGroup.add_comm]
    rw [hl, hr] at hadd1
    exact hadd1.symm
  let π' : SubHom P (K.adjoin a) (p ^ E) (hp.pow_pos E) := {
    toFun := fun v hv =>
      let u := Classical.choose hv
      let hu := (Classical.choose_spec hv).1
      let t := Classical.choose (Classical.choose_spec hv).2
      AbGroup.add (π.toFun u hu) (ZMod.ofInt (hp.pow_pos E) (t * (b : Int)))
    map_add := fun {x y} hx hy => by
      let ux := Classical.choose hx
      have hux : K.mem ux := (Classical.choose_spec hx).1
      let tx := Classical.choose (Classical.choose_spec hx).2
      have hxeq : x = AbGroup.add ux (AbGroup.zsmul tx a) := Classical.choose_spec (Classical.choose_spec hx).2
      let uy := Classical.choose hy
      have huy : K.mem uy := (Classical.choose_spec hy).1
      let ty := Classical.choose (Classical.choose_spec hy).2
      have hyeq : y = AbGroup.add uy (AbGroup.zsmul ty a) := Classical.choose_spec (Classical.choose_spec hy).2
      let uxy := Classical.choose (K.adjoin a |>.add_mem hx hy)
      have huxy : K.mem uxy := (Classical.choose_spec (K.adjoin a |>.add_mem hx hy)).1
      let txy := Classical.choose (Classical.choose_spec (K.adjoin a |>.add_mem hx hy)).2
      have hxyeq : AbGroup.add x y = AbGroup.add uxy (AbGroup.zsmul txy a) :=
        Classical.choose_spec (Classical.choose_spec (K.adjoin a |>.add_mem hx hy)).2
      have hsum : AbGroup.add uxy (AbGroup.zsmul txy a) =
          AbGroup.add (AbGroup.add ux uy) (AbGroup.zsmul (tx + ty) a) := by
        rw [← hxyeq, hxeq, hyeq, AbGroup.zsmul_add, AbGroup.add_assoc,
            ← AbGroup.add_assoc (AbGroup.zsmul tx a) uy, AbGroup.add_comm (AbGroup.zsmul tx a) uy,
            AbGroup.add_assoc uy, ← AbGroup.add_assoc]
      have heq := hwd uxy (AbGroup.add ux uy) huxy (K.add_mem hux huy) txy (tx + ty) hsum
      rw [heq, π.map_add hux huy, Int.add_mul, ZMod.ofInt_add]
      rw [AbGroup.add_assoc, ← AbGroup.add_assoc (π.toFun uy huy),
          AbGroup.add_comm (π.toFun uy huy), AbGroup.add_assoc, ← AbGroup.add_assoc]
  }
  refine ⟨π', fun u hu => ?_⟩
  dsimp only [π']
  let hv : (K.adjoin a).mem u := ⟨u, hu, 0, by rw [AbGroup.zsmul_zero, AbGroup.add_zero]⟩
  let u1 := Classical.choose hv
  have hu1 : K.mem u1 := (Classical.choose_spec hv).1
  let t1 := Classical.choose (Classical.choose_spec hv).2
  have heq1 : u = AbGroup.add u1 (AbGroup.zsmul t1 a) := Classical.choose_spec (Classical.choose_spec hv).2
  have heq2 : AbGroup.add u1 (AbGroup.zsmul t1 a) = AbGroup.add u (AbGroup.zsmul 0 a) := by
    rw [← heq1, AbGroup.zsmul_zero, AbGroup.add_zero]
  have h := hwd u1 u hu1 hu t1 0 heq2
  rw [h, Int.zero_mul, ZMod.ofInt_zero, AbGroup.add_zero]

/-- Extend `π : K → ZMod (p^E)` across a finite list of elements `L : List P`. -/
private noncomputable def extend_subHom_list {P : Type u} [AbGroup P] {p E : Nat}
    (hp : IsPrime p) (hexp : ∀ x : P, AbGroup.nsmul (p ^ E) x = AbGroup.zero) :
    ∀ (L : List P) (K : Subgroup P) (π : SubHom P K (p ^ E) (hp.pow_pos E)),
      { K' : Subgroup P //
        (∀ x, K.mem x → K'.mem x) ∧
        (∀ x, x ∈ L → K'.mem x) ∧
        ∃ π' : SubHom P K' (p ^ E) (hp.pow_pos E),
          ∀ (x : P) (hx : K.mem x) (hx' : K'.mem x), π'.toFun x hx' = π.toFun x hx }
  | [], K, π =>
    ⟨K, fun _ hx => hx, fun _ hmem => False.elim (List.not_mem_nil hmem), π, fun _ _ _ => rfl⟩
  | a :: rest, K, π => by
    let step := extend_subHom_step hp hexp K π a
    let K1 := K.adjoin a
    let π1 := step.val
    let recRes := extend_subHom_list hp hexp rest K1 π1
    refine ⟨recRes.val, ?_, ?_, ?_⟩
    · intro x hx
      exact recRes.property.1 x ⟨x, hx, 0, by rw [AbGroup.zsmul_zero, AbGroup.add_zero]⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact recRes.property.1 x ⟨AbGroup.zero, K.zero_mem, 1, by rw [AbGroup.zero_add, AbGroup.zsmul_one]⟩
      · exact recRes.property.2.1 x htail
    · obtain ⟨π', hπ'⟩ := recRes.property.2.2
      refine ⟨π', fun x hx hx' => ?_⟩
      have hx1 : K1.mem x := ⟨x, hx, 0, by rw [AbGroup.zsmul_zero, AbGroup.add_zero]⟩
      rw [hπ' x hx1 hx']
      exact step.property x hx

/-- **Baer Extension Lemma for Finite Abelian `p`-Groups**:
    For any finite abelian group `P` of exponent dividing `p^E`, subgroup `H ≤ P`, and `w ∉ H`,
    there exists a homomorphism `π : P → ZMod (p^E)` vanishing on `H` with `π(w) ≠ 0`. -/
theorem exists_hom_vanishing_on_subgroup {P : Type u} [AbGroup P] {p E : Nat}
    (hp : IsPrime p) (hexp : ∀ x : P, AbGroup.nsmul (p ^ E) x = AbGroup.zero)
    (elems : List P) (hfin : ∀ x : P, x ∈ elems)
    (H : Subgroup P) {w : P} (hw : ¬ H.mem w) :
    ∃ π : GroupHom P (ZMod (p ^ E) (hp.pow_pos E)),
      (∀ x : P, H.mem x → π.toFun x = AbGroup.zero) ∧ π.toFun w ≠ AbGroup.zero := by
  have hex : ∃ j : Nat, j ≤ E ∧ H.mem (AbGroup.nsmul (p ^ j) w) :=
    ⟨E, Nat.le_refl E, by rw [hexp w]; exact H.zero_mem⟩
  have hleast := exists_least_le (fun j => H.mem (AbGroup.nsmul (p ^ j) w)) E hex
  let k : Nat := Classical.choose hleast
  have hk_spec := Classical.choose_spec hleast
  have hkle : k ≤ E := hk_spec.1
  have hk_mem : H.mem (AbGroup.nsmul (p ^ k) w) := hk_spec.2.1
  have hk_min : ∀ j : Nat, j < k → ¬ H.mem (AbGroup.nsmul (p ^ j) w) := hk_spec.2.2
  have hk_pos : 1 ≤ k := by
    apply Classical.byContradiction; intro h0
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.pow_zero, AbGroup.nsmul_one] at hk_mem
    exact hw hk_mem
  have hwd0 : ∀ (u1 u2 : P) (t1 t2 : Int), H.mem u1 → H.mem u2 →
      AbGroup.add u1 (AbGroup.zsmul t1 w) = AbGroup.add u2 (AbGroup.zsmul t2 w) →
      ZMod.ofInt (hp.pow_pos E) (t1 * ((p ^ (E - k) : Nat) : Int)) =
      ZMod.ofInt (hp.pow_pos E) (t2 * ((p ^ (E - k) : Nat) : Int)) := by
    intro u1 u2 t1 t2 hu1 hu2 heq
    have hdiff : AbGroup.zsmul (t1 - t2) w = AbGroup.sub u2 u1 := by
      rw [AbGroup.zsmul_sub]
      apply AbGroup.add_right_cancel (a := u1)
      apply AbGroup.add_right_cancel (a := AbGroup.zsmul t2 w)
      have h1 := AbGroup.sub_add_cancel (AbGroup.zsmul t1 w) (AbGroup.zsmul t2 w)
      have h2 : AbGroup.add (AbGroup.add (AbGroup.sub (AbGroup.zsmul t1 w) (AbGroup.zsmul t2 w)) u1) (AbGroup.zsmul t2 w) =
          AbGroup.add u1 (AbGroup.zsmul t1 w) := by
        rw [AbGroup.add_assoc, AbGroup.add_comm u1 (AbGroup.zsmul t2 w), ← AbGroup.add_assoc, h1, AbGroup.add_comm]
      have h3 : AbGroup.add (AbGroup.add (AbGroup.sub u2 u1) u1) (AbGroup.zsmul t2 w) =
          AbGroup.add u2 (AbGroup.zsmul t2 w) := by
        rw [AbGroup.sub_add_cancel]
      rw [h2, h3, heq]
    have hmem : H.mem (AbGroup.zsmul (t1 - t2) w) := by rw [hdiff]; exact H.sub_mem hu2 hu1
    obtain ⟨q, hq⟩ := (zsmul_mem_iff_pow_dvd hp H w hk_mem hk_min (t1 - t2)).mp hmem
    rw [ZMod.ofInt_eq_iff]
    refine ⟨q, ?_⟩
    have hpow : ((p ^ E : Nat) : Int) = ((p ^ k : Nat) : Int) * ((p ^ (E - k) : Nat) : Int) := by
      have h1 : p ^ E = p ^ k * p ^ (E - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hkle]
      exact congrArg Int.ofNat h1
    rw [← Int.sub_mul, hq, hpow]
    rw [Int.mul_comm (((p ^ k : Nat) : Int)) q, Int.mul_assoc,
        Int.mul_comm (((p ^ k : Nat) : Int)) (((p ^ (E - k) : Nat) : Int)),
        Int.mul_comm q]
  let π0 : SubHom P (H.adjoin w) (p ^ E) (hp.pow_pos E) := {
    toFun := fun v hv =>
      let t := Classical.choose (Classical.choose_spec hv).2
      ZMod.ofInt (hp.pow_pos E) (t * ((p ^ (E - k) : Nat) : Int))
    map_add := fun {x y} hx hy => by
      let ux := Classical.choose hx
      have hux : H.mem ux := (Classical.choose_spec hx).1
      let tx := Classical.choose (Classical.choose_spec hx).2
      have hxeq : x = AbGroup.add ux (AbGroup.zsmul tx w) := Classical.choose_spec (Classical.choose_spec hx).2
      let uy := Classical.choose hy
      have huy : H.mem uy := (Classical.choose_spec hy).1
      let ty := Classical.choose (Classical.choose_spec hy).2
      have hyeq : y = AbGroup.add uy (AbGroup.zsmul ty w) := Classical.choose_spec (Classical.choose_spec hy).2
      let uxy := Classical.choose ((H.adjoin w).add_mem hx hy)
      have huxy : H.mem uxy := (Classical.choose_spec ((H.adjoin w).add_mem hx hy)).1
      let txy := Classical.choose (Classical.choose_spec ((H.adjoin w).add_mem hx hy)).2
      have hxyeq : AbGroup.add x y = AbGroup.add uxy (AbGroup.zsmul txy w) :=
        Classical.choose_spec (Classical.choose_spec ((H.adjoin w).add_mem hx hy)).2
      have hsum : AbGroup.add uxy (AbGroup.zsmul txy w) =
          AbGroup.add (AbGroup.add ux uy) (AbGroup.zsmul (tx + ty) w) := by
        rw [← hxyeq, hxeq, hyeq, AbGroup.zsmul_add, AbGroup.add_assoc,
            ← AbGroup.add_assoc (AbGroup.zsmul tx w) uy, AbGroup.add_comm (AbGroup.zsmul tx w) uy,
            AbGroup.add_assoc uy, ← AbGroup.add_assoc]
      rw [hwd0 uxy (AbGroup.add ux uy) txy (tx + ty) huxy (H.add_mem hux huy) hsum,
          Int.add_mul, ZMod.ofInt_add]
  }
  let ext := extend_subHom_list hp hexp elems (H.adjoin w) π0
  obtain ⟨π', hπ'⟩ := ext.property.2.2
  have hall : ∀ x : P, ext.val.mem x := fun x => ext.property.2.1 x (hfin x)
  let π : GroupHom P (ZMod (p ^ E) (hp.pow_pos E)) := {
    toFun := fun x => π'.toFun x (hall x)
    map_add := fun x y => π'.map_add (hall x) (hall y)
  }
  refine ⟨π, ?_, ?_⟩
  · intro x hx
    have hx0 : (H.adjoin w).mem x := ⟨x, hx, 0, by rw [AbGroup.zsmul_zero, AbGroup.add_zero]⟩
    change π'.toFun x (hall x) = AbGroup.zero
    rw [hπ' x hx0 (hall x)]
    dsimp only [π0]
    let u1 := Classical.choose hx0
    have hu1 : H.mem u1 := (Classical.choose_spec hx0).1
    let t1 := Classical.choose (Classical.choose_spec hx0).2
    have heq1 : x = AbGroup.add u1 (AbGroup.zsmul t1 w) := Classical.choose_spec (Classical.choose_spec hx0).2
    have heq2 : AbGroup.add u1 (AbGroup.zsmul t1 w) = AbGroup.add x (AbGroup.zsmul 0 w) := by
      rw [← heq1, AbGroup.zsmul_zero, AbGroup.add_zero]
    rw [hwd0 u1 x t1 0 hu1 hx heq2, Int.zero_mul, ZMod.ofInt_zero]
  · intro hzero
    have hw0 : (H.adjoin w).mem w := ⟨AbGroup.zero, H.zero_mem, 1, by rw [AbGroup.zero_add, AbGroup.zsmul_one]⟩
    change π'.toFun w (hall w) = AbGroup.zero at hzero
    rw [hπ' w hw0 (hall w)] at hzero
    dsimp only [π0] at hzero
    let u1 := Classical.choose hw0
    have hu1 : H.mem u1 := (Classical.choose_spec hw0).1
    let t1 := Classical.choose (Classical.choose_spec hw0).2
    have heq1 : w = AbGroup.add u1 (AbGroup.zsmul t1 w) := Classical.choose_spec (Classical.choose_spec hw0).2
    have heq2 : AbGroup.add u1 (AbGroup.zsmul t1 w) = AbGroup.add AbGroup.zero (AbGroup.zsmul 1 w) := by
      rw [← heq1, AbGroup.zero_add, AbGroup.zsmul_one]
    rw [hwd0 u1 AbGroup.zero t1 1 hu1 H.zero_mem heq2, Int.one_mul, ZMod.ofInt_ofNat] at hzero
    have hv := congrArg ZMod.val hzero
    change p ^ (E - k) % p ^ E = 0 at hv
    have hlt : p ^ (E - k) < p ^ E := by
      have hlt_exp : E - k < E := by omega
      exact Nat.pow_lt_pow_right (by have := hp.1; omega) hlt_exp
    rw [Nat.mod_eq_of_lt hlt] at hv
    have hpos := hp.pow_pos (E - k)
    omega

/-- **Rank-1 Automorphism Lemma**:
    Given `π : P → ZMod (p^E)`, `g ∈ P`, and `c : Nat` with `gcd(1 + c * π(g), p^E) = 1`,
    the map `v ↦ v + (c * π(v)) • g` is an automorphism of `P` with explicit inverse. -/
def rankOne_aut {P : Type u} [AbGroup P] {p E : Nat} (hp : IsPrime p)
    (hexp : ∀ x : P, AbGroup.nsmul (p ^ E) x = AbGroup.zero)
    (π : GroupHom P (ZMod (p ^ E) (hp.pow_pos E))) (g : P) (c : Nat)
    (hcop : Nat.gcd (1 + c * (π.toFun g).val) (p ^ E) = 1) : GroupAut P :=
  let m := p ^ E
  let t : Int := (bezout (1 + c * (π.toFun g).val) m).1
  let hbez : t * Int.ofNat (1 + c * (π.toFun g).val) +
      (bezout (1 + c * (π.toFun g).val) m).2 * (m : Int) = 1 := by
    have h := bezout_spec_cast (1 + c * (π.toFun g).val) m
    rw [hcop] at h
    exact h
  have hpi_zsmul : ∀ (k : Int) (v : P),
      (m : Int) ∣ (Int.ofNat (π.toFun (AbGroup.zsmul k v)).val - k * Int.ofNat (π.toFun v).val) := by
    intro k v
    rw [π.map_zsmul]
    have hval_ofInt : ∀ a : ZMod m (hp.pow_pos E), a = ZMod.ofInt (hp.pow_pos E) (a.val : Int) := by
      intro a
      apply ZMod.ext
      rw [ZMod.ofInt_ofNat]
      exact (Nat.mod_eq_of_lt a.isLt).symm
    have hzsmul_ofInt : ∀ (r : Int) (n : Nat),
        AbGroup.zsmul r (ZMod.ofInt (hp.pow_pos E) ((n : Int))) =
        ZMod.ofInt (hp.pow_pos E) (r * (n : Int)) := by
      intro r n
      have hns : ∀ (s : Nat), AbGroup.nsmul s (ZMod.ofInt (hp.pow_pos E) ((n : Int))) =
          ZMod.ofInt (hp.pow_pos E) ((s * n : Nat) : Int) := by
        intro s
        induction s with
        | zero =>
          rw [AbGroup.nsmul_zero, Nat.zero_mul]
          exact (ZMod.ofInt_zero (hp.pow_pos E)).symm
        | succ s ih =>
          rw [AbGroup.nsmul_succ, ih, Nat.succ_mul]
          have hadd : ((s * n + n : Nat) : Int) = ((s * n : Nat) : Int) + (n : Int) := rfl
          rw [hadd, ZMod.ofInt_add]
      cases r with
      | ofNat s => exact hns s
      | negSucc s =>
        change AbGroup.neg (AbGroup.nsmul (s + 1) (ZMod.ofInt (hp.pow_pos E) ((n : Int)))) = _
        rw [hns (s + 1)]
        symm
        apply AbGroup.neg_unique
        rw [← ZMod.ofInt_add]
        have h0 : (((s + 1) * n : Nat) : Int) + Int.negSucc s * (n : Int) = 0 := by
          rw [Int.negSucc_eq, Int.neg_mul]
          have hm : (((s + 1) * n : Nat) : Int) = ((s : Int) + 1) * (n : Int) := by
            have h1 : (((s + 1) * n : Nat) : Int) = ((s + 1 : Nat) : Int) * (n : Int) := rfl
            have h2 : ((s + 1 : Nat) : Int) = (s : Int) + 1 := rfl
            rw [h1, h2]
          rw [hm]; omega
        rw [h0, ZMod.ofInt_zero]
    rw [← ZMod.ofInt_eq_iff (hp.pow_pos E)]
    change ZMod.ofInt (hp.pow_pos E) ((AbGroup.zsmul k (π.toFun v)).val : Int) =
      ZMod.ofInt (hp.pow_pos E) (k * ((π.toFun v).val : Int))
    rw [← hval_ofInt (AbGroup.zsmul k (π.toFun v)), ← hzsmul_ofInt k (π.toFun v).val, ← hval_ofInt (π.toFun v)]
  have hpi_add : ∀ (x y : P),
      (m : Int) ∣ (Int.ofNat (π.toFun (AbGroup.add x y)).val -
        (Int.ofNat (π.toFun x).val + Int.ofNat (π.toFun y).val)) := by
    intro x y
    rw [π.map_add]
    change (m : Int) ∣ (Int.ofNat (((π.toFun x).val + (π.toFun y).val) % m) -
        (Int.ofNat (π.toFun x).val + Int.ofNat (π.toFun y).val))
    have hdiv := Nat.div_add_mod ((π.toFun x).val + (π.toFun y).val) m
    refine ⟨- Int.ofNat (((π.toFun x).val + (π.toFun y).val) / m), ?_⟩
    have h1 : Int.ofNat (m * (((π.toFun x).val + (π.toFun y).val) / m)) +
        Int.ofNat (((π.toFun x).val + (π.toFun y).val) % m) =
        Int.ofNat (π.toFun x).val + Int.ofNat (π.toFun y).val := by
      have h2 : Int.ofNat (m * (((π.toFun x).val + (π.toFun y).val) / m) +
          ((π.toFun x).val + (π.toFun y).val) % m) =
          Int.ofNat ((π.toFun x).val + (π.toFun y).val) := congrArg Int.ofNat hdiv
      exact h2
    rw [Int.mul_neg]
    have h3 : Int.ofNat (m * (((π.toFun x).val + (π.toFun y).val) / m)) =
        (m : Int) * Int.ofNat (((π.toFun x).val + (π.toFun y).val) / m) := rfl
    rw [h3] at h1
    omega
  { toFun := fun v => AbGroup.add v (AbGroup.zsmul ((c : Int) * Int.ofNat (π.toFun v).val) g)
    invFun := fun v => AbGroup.add v (AbGroup.zsmul (-((c : Int) * t * Int.ofNat (π.toFun v).val)) g)
    left_inv := fun v => by
      rw [AbGroup.add_assoc, ← AbGroup.zsmul_add]
      -- Need: c*π(v) - c*t*π(v + c*π(v)•g) ≡ 0 (mod m)
      have hd1 := hpi_add v (AbGroup.zsmul ((c : Int) * Int.ofNat (π.toFun v).val) g)
      have hd2 := hpi_zsmul ((c : Int) * Int.ofNat (π.toFun v).val) g
      obtain ⟨q1, hq1⟩ := hd1
      obtain ⟨q2, hq2⟩ := hd2
      have hcoeff : (m : Int) ∣
          ((c : Int) * Int.ofNat (π.toFun v).val +
            -((c : Int) * t * Int.ofNat (π.toFun (AbGroup.add v (AbGroup.zsmul ((c : Int) * Int.ofNat (π.toFun v).val) g))).val)) := by
        have hstep : Int.ofNat (π.toFun (AbGroup.add v (AbGroup.zsmul ((c : Int) * Int.ofNat (π.toFun v).val) g))).val =
            Int.ofNat (π.toFun v).val * Int.ofNat (1 + c * (π.toFun g).val) + (m : Int) * (q1 + q2) := by
          have h1c : Int.ofNat (1 + c * (π.toFun g).val) = 1 + (c : Int) * Int.ofNat (π.toFun g).val := rfl
          rw [h1c, Int.mul_add, Int.mul_one, Int.mul_add]
          have hcomm : Int.ofNat (π.toFun v).val * ((c : Int) * Int.ofNat (π.toFun g).val) =
              (c : Int) * Int.ofNat (π.toFun v).val * Int.ofNat (π.toFun g).val := by
            rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (π.toFun v).val) ((c : Int))]
          rw [hcomm]
          omega
        rw [hstep]
        let s := (bezout (1 + c * (π.toFun g).val) m).2
        refine ⟨(c : Int) * Int.ofNat (π.toFun v).val * s - (c : Int) * t * (q1 + q2), ?_⟩
        have ht1 : 1 - t * Int.ofNat (1 + c * (π.toFun g).val) = s * (m : Int) := by
          have hbez' : t * Int.ofNat (1 + c * (π.toFun g).val) + s * (m : Int) = 1 := hbez
          omega
        have hexpand : (c : Int) * Int.ofNat (π.toFun v).val +
            -((c : Int) * t * (Int.ofNat (π.toFun v).val * Int.ofNat (1 + c * (π.toFun g).val) + (m : Int) * (q1 + q2))) =
            (c : Int) * Int.ofNat (π.toFun v).val * (1 - t * Int.ofNat (1 + c * (π.toFun g).val)) -
            (m : Int) * ((c : Int) * t * (q1 + q2)) := by
          rw [Int.mul_add, Int.mul_sub, Int.mul_one]
          have h1 : (c : Int) * t * (Int.ofNat (π.toFun v).val * Int.ofNat (1 + c * (π.toFun g).val)) =
              (c : Int) * Int.ofNat (π.toFun v).val * (t * Int.ofNat (1 + c * (π.toFun g).val)) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc ((c : Int)) t,
                Int.mul_comm t (Int.ofNat (π.toFun v).val), ← Int.mul_assoc, Int.mul_assoc ((c : Int) * Int.ofNat (π.toFun v).val)]
          have h2 : (c : Int) * t * ((m : Int) * (q1 + q2)) =
              (m : Int) * ((c : Int) * t * (q1 + q2)) := by
            rw [← Int.mul_assoc, Int.mul_comm ((c : Int) * t) ((m : Int)), Int.mul_assoc]
          rw [h1, h2]
          omega
        rw [hexpand, ht1, Int.mul_sub]
        have h3 : (c : Int) * Int.ofNat (π.toFun v).val * (s * (m : Int)) =
            (m : Int) * ((c : Int) * Int.ofNat (π.toFun v).val * s) := by
          rw [Int.mul_comm s ((m : Int)), ← Int.mul_assoc,
              Int.mul_comm ((c : Int) * Int.ofNat (π.toFun v).val) ((m : Int)), Int.mul_assoc]
        rw [h3]
      rw [ZMod.nsmul_eq_zero_of_exp hexp _ g hcoeff, AbGroup.add_zero]
    right_inv := fun v => by
      rw [AbGroup.add_assoc, ← AbGroup.zsmul_add]
      have hd1 := hpi_add v (AbGroup.zsmul (-((c : Int) * t * Int.ofNat (π.toFun v).val)) g)
      have hd2 := hpi_zsmul (-((c : Int) * t * Int.ofNat (π.toFun v).val)) g
      obtain ⟨q1, hq1⟩ := hd1
      obtain ⟨q2, hq2⟩ := hd2
      have hcoeff : (m : Int) ∣
          (-((c : Int) * t * Int.ofNat (π.toFun v).val) +
            (c : Int) * Int.ofNat (π.toFun (AbGroup.add v (AbGroup.zsmul (-((c : Int) * t * Int.ofNat (π.toFun v).val)) g))).val) := by
        have hstep : Int.ofNat (π.toFun (AbGroup.add v (AbGroup.zsmul (-((c : Int) * t * Int.ofNat (π.toFun v).val)) g))).val =
            Int.ofNat (π.toFun v).val - (c : Int) * t * Int.ofNat (π.toFun v).val * Int.ofNat (π.toFun g).val +
            (m : Int) * (q1 + q2) := by
          rw [Int.neg_mul] at hq2
          rw [Int.mul_add]
          omega
        rw [hstep]
        let s := (bezout (1 + c * (π.toFun g).val) m).2
        refine ⟨(c : Int) * Int.ofNat (π.toFun v).val * s + (c : Int) * (q1 + q2), ?_⟩
        have ht1 : 1 - t * (1 + (c : Int) * Int.ofNat (π.toFun g).val) = s * (m : Int) := by
          have h1c : Int.ofNat (1 + c * (π.toFun g).val) = 1 + (c : Int) * Int.ofNat (π.toFun g).val := rfl
          have hbez' : t * Int.ofNat (1 + c * (π.toFun g).val) + s * (m : Int) = 1 := hbez
          rw [h1c] at hbez'
          omega
        have hexpand : -((c : Int) * t * Int.ofNat (π.toFun v).val) +
            (c : Int) * (Int.ofNat (π.toFun v).val - (c : Int) * t * Int.ofNat (π.toFun v).val * Int.ofNat (π.toFun g).val +
              (m : Int) * (q1 + q2)) =
            (c : Int) * Int.ofNat (π.toFun v).val * (1 - t * (1 + (c : Int) * Int.ofNat (π.toFun g).val)) +
            (m : Int) * ((c : Int) * (q1 + q2)) := by
          rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_add]
          have h1 : (c : Int) * ((c : Int) * t * Int.ofNat (π.toFun v).val * Int.ofNat (π.toFun g).val) =
              (c : Int) * Int.ofNat (π.toFun v).val * (t * ((c : Int) * Int.ofNat (π.toFun g).val)) := by
            have ha : (c : Int) * t * Int.ofNat (π.toFun v).val = (c : Int) * Int.ofNat (π.toFun v).val * t := by
              rw [Int.mul_assoc, Int.mul_comm t, ← Int.mul_assoc]
            rw [ha]
            have hb : (c : Int) * ((c : Int) * Int.ofNat (π.toFun v).val * t * Int.ofNat (π.toFun g).val) =
                (c : Int) * Int.ofNat (π.toFun v).val * (t * ((c : Int) * Int.ofNat (π.toFun g).val)) := by
              rw [Int.mul_assoc ((c : Int) * Int.ofNat (π.toFun v).val) t,
                  Int.mul_comm (c : Int) ((c : Int) * Int.ofNat (π.toFun v).val * (t * Int.ofNat (π.toFun g).val)),
                  Int.mul_assoc ((c : Int) * Int.ofNat (π.toFun v).val),
                  Int.mul_assoc t, Int.mul_comm (Int.ofNat (π.toFun g).val) (c : Int)]
            exact hb
          have h2 : (c : Int) * t * Int.ofNat (π.toFun v).val =
              (c : Int) * Int.ofNat (π.toFun v).val * t := by
            rw [Int.mul_assoc, Int.mul_comm t, ← Int.mul_assoc]
          have h3 : (c : Int) * ((m : Int) * q1 + (m : Int) * q2) =
              (m : Int) * ((c : Int) * (q1 + q2)) := by
            rw [← Int.mul_add, ← Int.mul_assoc, Int.mul_comm (c : Int) (m : Int), Int.mul_assoc]
          have h4 : (c : Int) * Int.ofNat (π.toFun v).val * (t * (1 + (c : Int) * Int.ofNat (π.toFun g).val)) =
              (c : Int) * Int.ofNat (π.toFun v).val * t +
              (c : Int) * Int.ofNat (π.toFun v).val * (t * ((c : Int) * Int.ofNat (π.toFun g).val)) := by
            rw [Int.mul_add t 1, Int.mul_one, Int.mul_add]
          rw [h1, h2, h3, h4]
          omega
        rw [hexpand, ht1]
        have h3 : (c : Int) * Int.ofNat (π.toFun v).val * (s * (m : Int)) =
            (m : Int) * ((c : Int) * Int.ofNat (π.toFun v).val * s) := by
          rw [Int.mul_comm s ((m : Int)), ← Int.mul_assoc,
              Int.mul_comm ((c : Int) * Int.ofNat (π.toFun v).val) ((m : Int)), Int.mul_assoc]
        rw [h3, ← Int.mul_add]
      rw [ZMod.nsmul_eq_zero_of_exp hexp _ g hcoeff, AbGroup.add_zero]
    map_add := fun x y => by
      have hd := hpi_add x y
      obtain ⟨q, hq⟩ := hd
      have hcongr : (m : Int) ∣
          ((c : Int) * Int.ofNat (π.toFun (AbGroup.add x y)).val -
           ((c : Int) * Int.ofNat (π.toFun x).val + (c : Int) * Int.ofNat (π.toFun y).val)) := by
        refine ⟨(c : Int) * q, ?_⟩
        rw [← Int.mul_add, ← Int.mul_sub, hq, ← Int.mul_assoc, Int.mul_comm ((c : Int)) ((m : Int)), Int.mul_assoc]
      rw [ZMod.zsmul_congr_mod hexp g hcongr, AbGroup.zsmul_add]
      rw [AbGroup.add_assoc, ← AbGroup.add_assoc y, AbGroup.add_comm y, AbGroup.add_assoc, ← AbGroup.add_assoc]
  }

/-- Helper: if `g` has exact order `p^E` (i.e. `p^(E-1) • g ≠ 0`) and `k • g = 0`, then `p^E ∣ k`. -/
private theorem pow_dvd_of_nsmul_eq_zero {P : Type u} [AbGroup P] {p E : Nat}
    (hp : IsPrime p) (hE : 1 ≤ E)
    (hexp : ∀ x : P, AbGroup.nsmul (p ^ E) x = AbGroup.zero)
    {g : P} (hord : AbGroup.nsmul (p ^ (E - 1)) g ≠ AbGroup.zero)
    {n : Nat} (hn : AbGroup.nsmul n g = AbGroup.zero) : p ^ E ∣ n := by
  let d := Nat.gcd n (p ^ E)
  obtain ⟨j, hjle, hjd⟩ := hp.dvd_pow_cases (Nat.gcd_dvd_right n (p ^ E))
  have hbez := bezout_spec_cast n (p ^ E)
  have hdj : AbGroup.nsmul (p ^ j) g = AbGroup.zero := by
    have h1 : ((p ^ j : Nat) : Int) = (bezout n (p ^ E)).1 * (n : Int) + (bezout n (p ^ E)).2 * ((p ^ E : Nat) : Int) := by
      rw [hbez]; exact congrArg Int.ofNat hjd.symm
    rw [← AbGroup.zsmul_natCast, h1, AbGroup.zsmul_add, AbGroup.zsmul_mul, AbGroup.zsmul_mul,
        AbGroup.zsmul_natCast, AbGroup.zsmul_natCast, hn, hexp g,
        AbGroup.zsmul_zero_right, AbGroup.zsmul_zero_right, AbGroup.zero_add]
  have hjE : j = E := by
    apply Classical.byContradiction; intro hne
    have hjlt : j ≤ E - 1 := by omega
    have hmul : AbGroup.nsmul (p ^ (E - 1)) g = AbGroup.zero := by
      have hpow : p ^ (E - 1) = p ^ j * p ^ (E - 1 - j) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hjlt]
      rw [hpow, AbGroup.nsmul_mul, hdj, AbGroup.nsmul_zero_right]
    exact hord hmul
  rw [hjE] at hjd
  rw [← hjd]
  exact Nat.gcd_dvd_left n (p ^ E)

/-- Cyclic subgroup `⟨x⟩` generated by `x`. -/
def CyclicSubgroup (P : Type u) [AbGroup P] (x : P) : Subgroup P where
  mem := fun y => ∃ k : Int, AbGroup.zsmul k x = y
  zero_mem := ⟨0, AbGroup.zsmul_zero x⟩
  add_mem := fun ⟨k1, h1⟩ ⟨k2, h2⟩ => ⟨k1 + k2, by rw [AbGroup.zsmul_add, h1, h2]⟩
  neg_mem := fun ⟨k, h⟩ => ⟨-k, by rw [AbGroup.zsmul_neg, h]⟩

/-- Elements fixed by all automorphisms: `P^{Aut(P)}`. -/
def AutFixed (P : Type u) [AbGroup P] (y : P) : Prop :=
  ∀ f : GroupAut P, f.toFun y = y

/-- Elements fixed by `Stab_{Aut(P)}(x)`: `P^{Stab(x)}`. -/
def InStabFixed (P : Type u) [AbGroup P] (x y : P) : Prop :=
  ∀ f : GroupAut P, f.toFun x = x → f.toFun y = y

/-- Easy direction: `⟨x⟩ + P^{Aut(P)} ⊆ P^{Stab(x)}` for ANY abelian group `P`. -/
theorem cyclic_add_autFixed_subset_stabFixed {P : Type u} [AbGroup P] (x y : P) :
    (∃ a b : P, (CyclicSubgroup P x).mem a ∧ AutFixed P b ∧ y = AbGroup.add a b) →
    InStabFixed P x y := by
  intro ⟨a, b, ⟨k, hk⟩, hb, hy⟩ f hf
  rw [hy, f.map_add, ← hk, f.map_zsmul, hf, hb f]

/-- Core contradiction step: if `π(x) = 0`, `y ∈ P^{Stab(x)}`, `g` has exact order `p^E`,
    and `p ∤ (1 + c * π(g))`, then `p^E ∣ c * π(y)`. -/
private theorem rankOne_forces_dvd {P : Type u} [AbGroup P] {p E : Nat}
    (hp : IsPrime p) (hE : 1 ≤ E)
    (hexp : ∀ v : P, AbGroup.nsmul (p ^ E) v = AbGroup.zero)
    (π : GroupHom P (ZMod (p ^ E) (hp.pow_pos E)))
    {x y g : P} (hfix : InStabFixed P x y) (hπx : π.toFun x = AbGroup.zero)
    (hord : AbGroup.nsmul (p ^ (E - 1)) g ≠ AbGroup.zero)
    (c : Nat) (hnd : ¬ p ∣ (1 + c * (π.toFun g).val)) :
    p ^ E ∣ c * (π.toFun y).val := by
  have hcop : Nat.gcd (1 + c * (π.toFun g).val) (p ^ E) = 1 := hp.gcd_pow_eq_one hnd
  let f := rankOne_aut hp hexp π g c hcop
  have hfx : f.toFun x = x := by
    change AbGroup.add x (AbGroup.zsmul ((c : Int) * Int.ofNat (π.toFun x).val) g) = x
    rw [hπx]
    change AbGroup.add x (AbGroup.zsmul ((c : Int) * (0 : Int)) g) = x
    rw [Int.mul_zero, AbGroup.zsmul_zero, AbGroup.add_zero]
  have hfy : f.toFun y = y := hfix f hfx
  change AbGroup.add y (AbGroup.zsmul ((c : Int) * Int.ofNat (π.toFun y).val) g) = y at hfy
  have h0 : AbGroup.zsmul ((c : Int) * Int.ofNat (π.toFun y).val) g = AbGroup.zero := by
    apply AbGroup.add_left_cancel (a := y)
    rw [hfy, AbGroup.add_zero]
  have hns : AbGroup.nsmul (c * (π.toFun y).val) g = AbGroup.zero := h0
  exact pow_dvd_of_nsmul_eq_zero hp hE hexp hord hns

/-- **Theorem 3a (Odd Prime `p`-Groups)**:
    For every finite abelian `p`-group `P` with odd prime `p` and exact exponent `p^E` (`E ≥ 1`),
    `P^{Stab(x)} = ⟨x⟩` for every `x ∈ P` (and in particular `P^{Aut(P)} = {0}`). -/
theorem finite_pgroup_odd_stabFixed {P : Type u} [AbGroup P] {p E : Nat}
    (hp : IsPrime p) (hodd : 3 ≤ p) (hE : 1 ≤ E)
    (hexp : ∀ v : P, AbGroup.nsmul (p ^ E) v = AbGroup.zero)
    {e0 : P} (he0 : AbGroup.nsmul (p ^ (E - 1)) e0 ≠ AbGroup.zero)
    (elems : List P) (hfin : ∀ v : P, v ∈ elems)
    (x y : P) :
    InStabFixed P x y ↔ (CyclicSubgroup P x).mem y := by
  constructor
  · intro hfix
    apply Classical.byContradiction; intro hnot
    obtain ⟨π, hπH, hπy⟩ := exists_hom_vanishing_on_subgroup hp hexp elems hfin (CyclicSubgroup P x) hnot
    have hπx : π.toFun x = AbGroup.zero := hπH x ⟨1, AbGroup.zsmul_one x⟩
    have hval_pos : 0 < (π.toFun y).val := by
      apply Classical.byContradiction; intro h0
      have hv0 : (π.toFun y).val = 0 := by omega
      exact hπy (ZMod.ext hv0)
    -- Pick c ∈ {1, 2} such that p ∤ (1 + c * π(e0))
    have hc : ∃ c : Nat, (c = 1 ∨ c = 2) ∧ ¬ p ∣ (1 + c * (π.toFun e0).val) := by
      by_cases h1 : p ∣ (1 + 1 * (π.toFun e0).val)
      · refine ⟨2, Or.inr rfl, fun h2 => ?_⟩
        -- Then p ∣ (1 + 2*a) - (1 + a) = a, so p ∣ 1, impossible!
        obtain ⟨q1, hq1⟩ := h1
        obtain ⟨q2, hq2⟩ := h2
        have hp_dvd_1 : p ∣ 1 := by
          -- 2*(1 + a) - (1 + 2a) = 1
          have h1eq : 2 * (p * q1) = p * q2 + 1 := by omega
          refine ⟨2 * q1 - q2, ?_⟩
          have hmul : p * (2 * q1 - q2) = 2 * (p * q1) - p * q2 := by
            rw [Nat.mul_sub, Nat.mul_comm p (2 * q1), Nat.mul_assoc, Nat.mul_comm q1 p]
          omega
        have := Nat.le_of_dvd (by omega) hp_dvd_1
        omega
      · exact ⟨1, Or.inl rfl, h1⟩
    obtain ⟨c, hc12, hnd⟩ := hc
    have hdvd := rankOne_forces_dvd hp hE hexp π hfix hπx he0 c hnd
    have hc_nd : ¬ p ∣ c := by
      intro hpc
      have hle := Nat.le_of_dvd (by rcases hc12 with rfl | rfl <;> omega) hpc
      rcases hc12 with rfl | rfl <;> omega
    have hcop_c : Nat.gcd c (p ^ E) = 1 := hp.gcd_pow_eq_one hc_nd
    -- Since p^E ∣ c * (π y).val and gcd(c, p^E) = 1, p^E ∣ (π y).val
    have hbez := bezout_spec_cast c (p ^ E)
    rw [hcop_c] at hbez
    obtain ⟨q, hq⟩ := hdvd
    have hdvd_y : p ^ E ∣ (π.toFun y).val := by
      have hint : ((p ^ E : Nat) : Int) ∣ ((π.toFun y).val : Int) := by
        refine ⟨(bezout c (p ^ E)).1 * (q : Int) + (bezout c (p ^ E)).2 * ((π.toFun y).val : Int), ?_⟩
        have hbez1 : (bezout c (p ^ E)).1 * (c : Int) + (bezout c (p ^ E)).2 * ((p ^ E : Nat) : Int) = 1 := hbez
        have hmul := congrArg (fun z => z * ((π.toFun y).val : Int)) hbez1
        rw [Int.add_mul, Int.one_mul] at hmul
        have hcq : (c : Int) * ((π.toFun y).val : Int) = ((p ^ E : Nat) : Int) * (q : Int) := by
          have h1 : ((c * (π.toFun y).val : Nat) : Int) = ((p ^ E * q : Nat) : Int) := congrArg Int.ofNat hq
          exact h1
        rw [Int.mul_assoc (bezout c (p ^ E)).1 (c : Int) ((π.toFun y).val : Int), hcq] at hmul
        rw [Int.mul_add]
        have ha : ((p ^ E : Nat) : Int) * ((bezout c (p ^ E)).1 * (q : Int)) =
            (bezout c (p ^ E)).1 * (((p ^ E : Nat) : Int) * (q : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm (((p ^ E : Nat) : Int)), Int.mul_assoc]
        have hb : ((p ^ E : Nat) : Int) * ((bezout c (p ^ E)).2 * ((π.toFun y).val : Int)) =
            (bezout c (p ^ E)).2 * ((p ^ E : Nat) : Int) * ((π.toFun y).val : Int) := by
          rw [← Int.mul_assoc, Int.mul_comm (((p ^ E : Nat) : Int))]
        rw [ha, hb, hmul]
      obtain ⟨r, hr⟩ := hint
      have hrnn : 0 ≤ r := by
        have hpos := hp.pow_pos E
        apply Classical.byContradiction; intro hneg
        have hle : r ≤ -1 := by omega
        have : ((p ^ E : Nat) : Int) * r ≤ ((p ^ E : Nat) : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
        omega
      refine ⟨r.toNat, ?_⟩
      have hcast : (r.toNat : Int) = r := by omega
      have h2 : ((π.toFun y).val : Int) = ((p ^ E * r.toNat : Nat) : Int) := by
        have hm' : ((p ^ E * r.toNat : Nat) : Int) = ((p ^ E : Nat) : Int) * (r.toNat : Int) := rfl
        rw [hm', hcast, hr]
      exact Int.ofNat.inj h2
    have hle := Nat.le_of_dvd hval_pos hdvd_y
    have hlt := (π.toFun y).isLt
    omega
  · intro hy
    exact cyclic_add_autFixed_subset_stabFixed x y ⟨y, AbGroup.zero, hy, fun f => f.map_zero, (AbGroup.add_zero y).symm⟩

private theorem two_isPrime : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := by
    apply Classical.byContradiction; intro h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd
    obtain ⟨q, hq⟩ := hd
    omega
  omega

private theorem mod_pow2_mod2 {E : Nat} (hE : 1 ≤ E) (n : Nat) :
    (n % 2 ^ E) % 2 = n % 2 := by
  have hpow : 2 ^ E = 2 * 2 ^ (E - 1) := by
    have hE' : E = (E - 1) + 1 := by omega
    conv => lhs; rw [hE', Nat.pow_succ, Nat.mul_comm]
  have hdiv : 2 * (2 ^ (E - 1) * (n / 2 ^ E)) + n % 2 ^ E = n := by
    rw [← Nat.mul_assoc, ← hpow]
    exact Nat.div_add_mod n (2 ^ E)
  omega

/-- **Theorem 3b (`2`-Groups with Multiplicity `≥ 2` at Top Exponent)**:
    If `P` is a finite abelian `2`-group of exact exponent `2^E` (`E ≥ 1`) with at least
    two distinct nonzero elements in `2^{E-1} P`, then `P^{Stab(x)} = ⟨x⟩` for every `x ∈ P`. -/
theorem finite_2group_mult_ge2_stabFixed {P : Type u} [AbGroup P] {E : Nat}
    (hE : 1 ≤ E)
    (hexp : ∀ v : P, AbGroup.nsmul (2 ^ E) v = AbGroup.zero)
    {e1 e2 : P}
    (he1 : AbGroup.nsmul (2 ^ (E - 1)) e1 ≠ AbGroup.zero)
    (he2 : AbGroup.nsmul (2 ^ (E - 1)) e2 ≠ AbGroup.zero)
    (hne : AbGroup.nsmul (2 ^ (E - 1)) e1 ≠ AbGroup.nsmul (2 ^ (E - 1)) e2)
    (elems : List P) (hfin : ∀ v : P, v ∈ elems)
    (x y : P) :
    InStabFixed P x y ↔ (CyclicSubgroup P x).mem y := by
  constructor
  · intro hfix
    apply Classical.byContradiction; intro hnot
    obtain ⟨π, hπH, hπy⟩ := exists_hom_vanishing_on_subgroup two_isPrime hexp elems hfin (CyclicSubgroup P x) hnot
    have hπx : π.toFun x = AbGroup.zero := hπH x ⟨1, AbGroup.zsmul_one x⟩
    have hval_pos : 0 < (π.toFun y).val := by
      apply Classical.byContradiction; intro h0
      have hv0 : (π.toFun y).val = 0 := by omega
      exact hπy (ZMod.ext hv0)
    -- e1 + e2 also has exact order 2^E
    have he12 : AbGroup.nsmul (2 ^ (E - 1)) (AbGroup.add e1 e2) ≠ AbGroup.zero := by
      intro h0
      rw [AbGroup.nsmul_add_right] at h0
      have hinv2 : AbGroup.add (AbGroup.nsmul (2 ^ (E - 1)) e2) (AbGroup.nsmul (2 ^ (E - 1)) e2) = AbGroup.zero := by
        rw [← AbGroup.nsmul_add]
        have h2pow : 2 ^ (E - 1) + 2 ^ (E - 1) = 2 ^ E := by
          have h1 : 2 ^ E = 2 ^ (E - 1) * 2 := by
            have hE' : E = (E - 1) + 1 := by omega
            conv => lhs; rw [hE', Nat.pow_succ]
          omega
        rw [h2pow, hexp e2]
      have hneg2 : AbGroup.neg (AbGroup.nsmul (2 ^ (E - 1)) e2) = AbGroup.nsmul (2 ^ (E - 1)) e2 :=
        (AbGroup.neg_unique hinv2).symm
      have heq : AbGroup.nsmul (2 ^ (E - 1)) e1 = AbGroup.nsmul (2 ^ (E - 1)) e2 := by
        have h0' : AbGroup.add (AbGroup.nsmul (2 ^ (E - 1)) e2) (AbGroup.nsmul (2 ^ (E - 1)) e1) = AbGroup.zero := by
          rw [AbGroup.add_comm]; exact h0
        have h2 := AbGroup.neg_unique h0'
        rw [hneg2] at h2
        exact h2
      exact hne heq
    -- At least one of e1, e2, e1 + e2 has even π-image
    have hchosen : ∃ g : P, AbGroup.nsmul (2 ^ (E - 1)) g ≠ AbGroup.zero ∧ ¬ 2 ∣ (1 + 1 * (π.toFun g).val) := by
      by_cases h1 : 2 ∣ (π.toFun e1).val
      · exact ⟨e1, he1, fun hd => by obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := hd; omega⟩
      · by_cases h2 : 2 ∣ (π.toFun e2).val
        · exact ⟨e2, he2, fun hd => by obtain ⟨a, ha⟩ := h2; obtain ⟨b, hb⟩ := hd; omega⟩
        · refine ⟨AbGroup.add e1 e2, he12, fun hd => ?_⟩
          rw [π.map_add] at hd
          change 2 ∣ (1 + 1 * (((π.toFun e1).val + (π.toFun e2).val) % 2 ^ E)) at hd
          have hmod_even : 2 ∣ ((π.toFun e1).val + (π.toFun e2).val) % 2 ^ E := by
            have hodd1 : (π.toFun e1).val % 2 = 1 := by
              have hlt := Nat.mod_lt (π.toFun e1).val (by omega : 0 < 2)
              have hne0 : (π.toFun e1).val % 2 ≠ 0 := fun hz => h1 (Nat.dvd_of_mod_eq_zero hz)
              omega
            have hodd2 : (π.toFun e2).val % 2 = 1 := by
              have hlt := Nat.mod_lt (π.toFun e2).val (by omega : 0 < 2)
              have hne0 : (π.toFun e2).val % 2 ≠ 0 := fun hz => h2 (Nat.dvd_of_mod_eq_zero hz)
              omega
            have hmod0 : (((π.toFun e1).val + (π.toFun e2).val) % 2 ^ E) % 2 = 0 := by
              rw [mod_pow2_mod2 hE]
              omega
            exact Nat.dvd_of_mod_eq_zero hmod0
          obtain ⟨a, ha⟩ := hmod_even
          obtain ⟨b, hb⟩ := hd
          omega
    obtain ⟨g, hg_ord, hg_nd⟩ := hchosen
    have hdvd := rankOne_forces_dvd two_isPrime hE hexp π hfix hπx hg_ord 1 hg_nd
    rw [Nat.one_mul] at hdvd
    have hle := Nat.le_of_dvd hval_pos hdvd
    have hlt := (π.toFun y).isLt
    omega
  · intro hy
    exact cyclic_add_autFixed_subset_stabFixed x y ⟨y, AbGroup.zero, hy, fun f => f.map_zero, (AbGroup.add_zero y).symm⟩

/-- **Theorem 3c (`2`-Groups with Unique Top-Exponent Involution `z0`)**:
    If `P` is a finite abelian `2`-group of exact exponent `2^E` (`E ≥ 1`) with
    `2^{E-1} P = {0, z0}` (`z0 ≠ 0`), then:
    1. `P^{Aut(P)} = {0, z0} ≅ ℤ/2ℤ`, and
    2. For every `x ∈ P`, `P^{Stab(x)} = ⟨x⟩ + {0, z0}`. -/
theorem finite_2group_mult_eq1_stabFixed {P : Type u} [AbGroup P] {E : Nat}
    (hE : 1 ≤ E)
    (hexp : ∀ v : P, AbGroup.nsmul (2 ^ E) v = AbGroup.zero)
    {e0 z0 : P} (hz0_ne : z0 ≠ AbGroup.zero)
    (he0 : AbGroup.nsmul (2 ^ (E - 1)) e0 = z0)
    (huniq : ∀ v : P, AbGroup.nsmul (2 ^ (E - 1)) v = AbGroup.zero ∨ AbGroup.nsmul (2 ^ (E - 1)) v = z0)
    (elems : List P) (hfin : ∀ v : P, v ∈ elems) :
    AutFixed P z0 ∧
    (∀ y : P, AutFixed P y ↔ y = AbGroup.zero ∨ y = z0) ∧
    (∀ x y : P, InStabFixed P x y ↔
      (CyclicSubgroup P x).mem y ∨ (CyclicSubgroup P x).mem (AbGroup.sub y z0)) := by
  have hz0_aut : AutFixed P z0 := by
    intro f
    have h1 : f.toFun z0 = AbGroup.nsmul (2 ^ (E - 1)) (f.toFun e0) := by
      rw [← he0, f.map_nsmul]
    rcases huniq (f.toFun e0) with h0 | hz
    · exfalso
      rw [h0] at h1
      have h2 := congrArg f.invFun h1
      rw [f.left_inv] at h2
      have h0' : f.invFun AbGroup.zero = AbGroup.zero := f.symm.map_zero
      rw [h0'] at h2
      exact hz0_ne h2
    · rw [h1, hz]
  have he0_ord : AbGroup.nsmul (2 ^ (E - 1)) e0 ≠ AbGroup.zero := by
    rw [he0]; exact hz0_ne
  have hmain : ∀ x y : P, InStabFixed P x y ↔
      (CyclicSubgroup P x).mem y ∨ (CyclicSubgroup P x).mem (AbGroup.sub y z0) := by
    intro x y
    constructor
    · intro hfix
      by_cases hyH : (CyclicSubgroup P x).mem y
      · exact Or.inl hyH
      · right
        -- Obtain π with π|_H = 0, π(y) ≠ 0
        obtain ⟨π, hπH, hπy⟩ := exists_hom_vanishing_on_subgroup two_isPrime hexp elems hfin (CyclicSubgroup P x) hyH
        have hπx : π.toFun x = AbGroup.zero := hπH x ⟨1, AbGroup.zsmul_one x⟩
        have hval_pos : 0 < (π.toFun y).val := by
          apply Classical.byContradiction; intro h0
          have hv0 : (π.toFun y).val = 0 := by omega
          exact hπy (ZMod.ext hv0)
        -- π(e0) MUST be odd (otherwise 1 + u_{e0} moves y!)
        have hπe0_odd : ¬ 2 ∣ (π.toFun e0).val := by
          intro heven
          have hnd : ¬ 2 ∣ (1 + 1 * (π.toFun e0).val) := by
            obtain ⟨a, ha⟩ := heven; intro ⟨b, hb⟩; omega
          have hdvd := rankOne_forces_dvd two_isPrime hE hexp π hfix hπx he0_ord 1 hnd
          rw [Nat.one_mul] at hdvd
          have hle := Nat.le_of_dvd hval_pos hdvd
          have hlt := (π.toFun y).isLt
          omega
        -- Taking c = 2: 1 + 2*π(e0) is odd, so 2^E ∣ 2 * π(y), hence π(y) = 2^(E-1)!
        have hnd2 : ¬ 2 ∣ (1 + 2 * (π.toFun e0).val) := fun ⟨b, hb⟩ => by omega
        have hdvd2 := rankOne_forces_dvd two_isPrime hE hexp π hfix hπx he0_ord 2 hnd2
        have hpowE : 2 ^ E = 2 * 2 ^ (E - 1) := by
          have hE' : E = (E - 1) + 1 := by omega
          conv => lhs; rw [hE', Nat.pow_succ, Nat.mul_comm]
        have hπy_val : (π.toFun y).val = 2 ^ (E - 1) := by
          obtain ⟨q, hq⟩ := hdvd2
          have hq2 : 2 * (π.toFun y).val = 2 * (2 ^ (E - 1) * q) := by
            rw [hq, hpowE, Nat.mul_assoc]
          have hq' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hq2
          have hlt := (π.toFun y).isLt
          have hposE1 := two_isPrime.pow_pos (E - 1)
          have hq1 : q = 1 := by
            apply Classical.byContradiction; intro hne1
            have : q = 0 ∨ q ≥ 2 := by omega
            rcases this with rfl | hge2
            · omega
            · have : 2 ^ (E - 1) * q ≥ 2 ^ (E - 1) * 2 := Nat.mul_le_mul_left _ hge2
              omega
          rw [hq', hq1, Nat.mul_one]
        -- Also π(z0) = 2^(E-1) * π(e0) ≡ 2^(E-1) (mod 2^E), so π(y - z0) = 0!
        have hπz0 : (π.toFun z0).val = 2 ^ (E - 1) := by
          rw [← he0, π.map_nsmul, ZMod.nsmul_val]
          have hodd : (π.toFun e0).val % 2 = 1 := by
            have hlt := Nat.mod_lt (π.toFun e0).val (by omega : 0 < 2)
            have hne0 : (π.toFun e0).val % 2 ≠ 0 := fun hz => hπe0_odd (Nat.dvd_of_mod_eq_zero hz)
            omega
          let k := (π.toFun e0).val / 2
          have heq : (π.toFun e0).val = 2 * k + 1 := by
            have h := Nat.div_add_mod (π.toFun e0).val 2
            omega
          rw [heq, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (E - 1)) 2,
              ← hpowE, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := two_isPrime.pow_pos (E - 1); omega)]
        have hπ_sub : π.toFun (AbGroup.sub y z0) = AbGroup.zero := by
          rw [π.map_sub]
          apply AbGroup.sub_eq_zero.mpr
          exact ZMod.ext (hπy_val.trans hπz0.symm)
        -- Now prove y - z0 ∈ ⟨x⟩ using the 3-line trick π' = σ - π!
        apply Classical.byContradiction; intro hnot_sub
        have hfix_sub : InStabFixed P x (AbGroup.sub y z0) := by
          intro f hf
          unfold AbGroup.sub
          rw [f.map_add, f.map_neg, hfix f hf, hz0_aut f]
        obtain ⟨σ, hσH, hσ_sub⟩ :=
          exists_hom_vanishing_on_subgroup two_isPrime hexp elems hfin (CyclicSubgroup P x) hnot_sub
        have hσx : σ.toFun x = AbGroup.zero := hσH x ⟨1, AbGroup.zsmul_one x⟩
        -- Build π' with π'(x) = 0, π'(y - z0) ≠ 0, and π'(e0) EVEN!
        have hex_even : ∃ π' : GroupHom P (ZMod (2 ^ E) (two_isPrime.pow_pos E)),
            π'.toFun x = AbGroup.zero ∧ π'.toFun (AbGroup.sub y z0) ≠ AbGroup.zero ∧
            2 ∣ (π'.toFun e0).val := by
          by_cases hσe0 : 2 ∣ (σ.toFun e0).val
          · exact ⟨σ, hσx, hσ_sub, hσe0⟩
          · let π' : GroupHom P (ZMod (2 ^ E) (two_isPrime.pow_pos E)) := {
              toFun := fun v => AbGroup.sub (σ.toFun v) (π.toFun v)
              map_add := fun u v => by
                rw [σ.map_add, π.map_add]
                unfold AbGroup.sub
                rw [AbGroup.neg_add_distrib, AbGroup.add_assoc, ← AbGroup.add_assoc (σ.toFun v),
                    AbGroup.add_comm (σ.toFun v), AbGroup.add_assoc, ← AbGroup.add_assoc]
            }
            refine ⟨π', ?_, ?_, ?_⟩
            · change AbGroup.sub (σ.toFun x) (π.toFun x) = AbGroup.zero
              rw [hσx, hπx, AbGroup.sub_self]
            · change AbGroup.sub (σ.toFun (AbGroup.sub y z0)) (π.toFun (AbGroup.sub y z0)) ≠ AbGroup.zero
              rw [hπ_sub]
              unfold AbGroup.sub
              rw [AbGroup.neg_zero, AbGroup.add_zero]
              exact hσ_sub
            · change 2 ∣ ((σ.toFun e0).val + (2 ^ E - (π.toFun e0).val) % 2 ^ E) % 2 ^ E
              have hodd1 : (σ.toFun e0).val % 2 = 1 := by
                have hlt := Nat.mod_lt (σ.toFun e0).val (by omega : 0 < 2)
                have hne0 : (σ.toFun e0).val % 2 ≠ 0 := fun hz => hσe0 (Nat.dvd_of_mod_eq_zero hz)
                omega
              have hodd2 : (π.toFun e0).val % 2 = 1 := by
                have hlt := Nat.mod_lt (π.toFun e0).val (by omega : 0 < 2)
                have hne0 : (π.toFun e0).val % 2 ≠ 0 := fun hz => hπe0_odd (Nat.dvd_of_mod_eq_zero hz)
                omega
              have hlt2 := (π.toFun e0).isLt
              have h2E_even : 2 ^ E % 2 = 0 := by rw [hpowE]; omega
              have hmod1_odd : ((2 ^ E - (π.toFun e0).val) % 2 ^ E) % 2 = 1 := by
                rw [mod_pow2_mod2 hE]
                omega
              have hmod2_even : (((σ.toFun e0).val + (2 ^ E - (π.toFun e0).val) % 2 ^ E) % 2 ^ E) % 2 = 0 := by
                rw [mod_pow2_mod2 hE]
                omega
              exact Nat.dvd_of_mod_eq_zero hmod2_even
        obtain ⟨π', hπ'x, hπ'sub, hπ'e0_even⟩ := hex_even
        have hnd' : ¬ 2 ∣ (1 + 1 * (π'.toFun e0).val) := by
          obtain ⟨a, ha⟩ := hπ'e0_even; intro ⟨b, hb⟩; omega
        have hdvd' := rankOne_forces_dvd two_isPrime hE hexp π' hfix_sub hπ'x he0_ord 1 hnd'
        rw [Nat.one_mul] at hdvd'
        have hval_pos' : 0 < (π'.toFun (AbGroup.sub y z0)).val := by
          apply Classical.byContradiction; intro h0
          have hv0 : (π'.toFun (AbGroup.sub y z0)).val = 0 := by omega
          exact hπ'sub (ZMod.ext hv0)
        have hle := Nat.le_of_dvd hval_pos' hdvd'
        have hlt := (π'.toFun (AbGroup.sub y z0)).isLt
        omega
    · intro h
      rcases h with hyH | hyzH
      · exact cyclic_add_autFixed_subset_stabFixed x y
          ⟨y, AbGroup.zero, hyH, fun f => f.map_zero, (AbGroup.add_zero y).symm⟩
      · exact cyclic_add_autFixed_subset_stabFixed x y
          ⟨AbGroup.sub y z0, z0, hyzH, hz0_aut, (AbGroup.sub_add_cancel y z0).symm⟩
  refine ⟨hz0_aut, ?_, hmain⟩
  intro y
  have h0 : AutFixed P y ↔ InStabFixed P AbGroup.zero y := by
    constructor
    · intro h f _; exact h f
    · intro h f; exact h f f.map_zero
  rw [h0, hmain AbGroup.zero y]
  constructor
  · intro h
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [AbGroup.zsmul_zero_right] at hk; exact hk.symm
    · right; rw [AbGroup.zsmul_zero_right] at hk; exact AbGroup.sub_eq_zero.mp hk.symm
  · intro h
    rcases h with rfl | rfl
    · exact Or.inl ⟨0, AbGroup.zsmul_zero _⟩
    · exact Or.inr ⟨0, by rw [AbGroup.zsmul_zero, AbGroup.sub_self]⟩

/-- **Theorem 3 (Unified Fixed-Point Subgroup Theorem for ALL Finite Abelian `p`-Groups)**:
    For EVERY finite abelian `p`-group `P` (prime `p`, exact exponent `p^E`, `E ≥ 1`)
    and EVERY `x, y ∈ P`:
      `y ∈ P^{Stab(x)}  ↔  y ∈ ⟨x⟩ + P^{Aut(P)}`. -/
theorem finite_pgroup_stabFixed_unified {P : Type u} [AbGroup P] {p E : Nat}
    (hp : IsPrime p) (hE : 1 ≤ E)
    (hexp : ∀ v : P, AbGroup.nsmul (p ^ E) v = AbGroup.zero)
    {e0 : P} (he0 : AbGroup.nsmul (p ^ (E - 1)) e0 ≠ AbGroup.zero)
    (elems : List P) (hfin : ∀ v : P, v ∈ elems)
    (x y : P) :
    InStabFixed P x y ↔
      ∃ a b : P, (CyclicSubgroup P x).mem a ∧ AutFixed P b ∧ y = AbGroup.add a b := by
  constructor
  · intro hfix
    by_cases hp2 : p = 2
    · subst hp2
      by_cases hmult : ∃ e2 : P, AbGroup.nsmul (2 ^ (E - 1)) e2 ≠ AbGroup.zero ∧
          AbGroup.nsmul (2 ^ (E - 1)) e0 ≠ AbGroup.nsmul (2 ^ (E - 1)) e2
      · obtain ⟨e2, he2, hne⟩ := hmult
        have hy := (finite_2group_mult_ge2_stabFixed hE hexp he0 he2 hne elems hfin x y).mp hfix
        exact ⟨y, AbGroup.zero, hy, fun f => f.map_zero, (AbGroup.add_zero y).symm⟩
      · have huniq : ∀ v : P, AbGroup.nsmul (2 ^ (E - 1)) v = AbGroup.zero ∨
            AbGroup.nsmul (2 ^ (E - 1)) v = AbGroup.nsmul (2 ^ (E - 1)) e0 := by
          intro v
          by_cases hv0 : AbGroup.nsmul (2 ^ (E - 1)) v = AbGroup.zero
          · exact Or.inl hv0
          · right
            apply Classical.byContradiction; intro hne
            exact hmult ⟨v, hv0, fun heq => hne heq.symm⟩
        have hres := finite_2group_mult_eq1_stabFixed hE hexp he0 rfl huniq elems hfin
        rcases (hres.2.2 x y).mp hfix with hyH | hyzH
        · exact ⟨y, AbGroup.zero, hyH, fun f => f.map_zero, (AbGroup.add_zero y).symm⟩
        · exact ⟨AbGroup.sub y (AbGroup.nsmul (2 ^ (E - 1)) e0), AbGroup.nsmul (2 ^ (E - 1)) e0,
            hyzH, hres.1, (AbGroup.sub_add_cancel y _).symm⟩
    · have hodd : 3 ≤ p := by have := hp.1; omega
      have hy := (finite_pgroup_odd_stabFixed hp hodd hE hexp he0 elems hfin x y).mp hfix
      exact ⟨y, AbGroup.zero, hy, fun f => f.map_zero, (AbGroup.add_zero y).symm⟩
  · exact cyclic_add_autFixed_subset_stabFixed x y

/-! ## Section 5: Theorem 4 — Free Abelian Groups `ℤ^n` and Refutation of Shtawzen's p. 33 Theorem -/

instance intAbGroup : AbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := fun a => by change a + -a = 0; omega

private theorem int_nsmul_eq (n : Nat) (x : Int) : AbGroup.nsmul n x = (n : Int) * x := by
  induction n with
  | zero =>
    change (0 : Int) = (0 : Int) * x
    rw [Int.zero_mul]
  | succ k ih =>
    change AbGroup.nsmul k x + x = ((k + 1 : Nat) : Int) * x
    rw [ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
    rw [h1, Int.add_mul, Int.one_mul]

private theorem int_zsmul_eq (k x : Int) : AbGroup.zsmul k x = k * x := by
  cases k with
  | ofNat n => exact int_nsmul_eq n x
  | negSucc n =>
    change -(AbGroup.nsmul (n + 1) x) = Int.negSucc n * x
    rw [int_nsmul_eq (n + 1) x, Int.negSucc_eq, Int.neg_mul]
    rfl

private theorem fun_nsmul_apply {I : Type u} {A : Type v} [AbGroup A]
    (n : Nat) (f : I → A) (i : I) :
    (AbGroup.nsmul n f) i = AbGroup.nsmul n (f i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change AbGroup.add (AbGroup.nsmul k f i) (f i) = AbGroup.add (AbGroup.nsmul k (f i)) (f i)
    rw [ih]

private theorem fun_zsmul_apply {I : Type u} {A : Type v} [AbGroup A]
    (k : Int) (f : I → A) (i : I) :
    (AbGroup.zsmul k f) i = AbGroup.zsmul k (f i) := by
  cases k with
  | ofNat n => exact fun_nsmul_apply n f i
  | negSucc n =>
    change AbGroup.neg (AbGroup.nsmul (n + 1) f i) = AbGroup.neg (AbGroup.nsmul (n + 1) (f i))
    rw [fun_nsmul_apply]

/-- GCD of the first `k` coordinates of `v : Fin n → Int`. -/
def vecGcdAux {n : Nat} (v : Fin n → Int) : ∀ k : Nat, k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => Nat.gcd (vecGcdAux v k (Nat.le_of_succ_le hk)) (v ⟨k, hk⟩).natAbs

/-- GCD of all coordinates of `v : Fin n → Int`. -/
def vecGcd {n : Nat} (v : Fin n → Int) : Nat :=
  vecGcdAux v n (Nat.le_refl n)

private theorem vecGcdAux_dvd {n : Nat} (v : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n) (i : Fin n), i.val < k → vecGcdAux v k hk ∣ (v i).natAbs
  | 0, _, _, hi => False.elim (by omega)
  | k + 1, hk, i, hi => by
    unfold vecGcdAux
    by_cases heq : i.val = k
    · have hi' : i = ⟨k, hk⟩ := Fin.ext heq
      rw [hi']
      exact Nat.gcd_dvd_right _ _
    · have hlt : i.val < k := by omega
      exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (vecGcdAux_dvd v k (Nat.le_of_succ_le hk) i hlt)

theorem vecGcd_dvd_coord {n : Nat} (v : Fin n → Int) (i : Fin n) :
    vecGcd v ∣ (v i).natAbs :=
  vecGcdAux_dvd v n (Nat.le_refl n) i i.isLt

private theorem dvd_vecGcdAux {n : Nat} (v : Fin n → Int) (d : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), (∀ i : Fin n, i.val < k → d ∣ (v i).natAbs) → d ∣ vecGcdAux v k hk
  | 0, _, _ => Nat.dvd_zero d
  | k + 1, hk, h => by
    unfold vecGcdAux
    exact Nat.dvd_gcd
      (dvd_vecGcdAux v d k (Nat.le_of_succ_le hk) fun i hi => h i (by omega))
      (h ⟨k, hk⟩ (Nat.lt_succ_self k))

theorem dvd_vecGcd_of_dvd_all {n : Nat} (v : Fin n → Int) (d : Nat)
    (h : ∀ i : Fin n, d ∣ (v i).natAbs) : d ∣ vecGcd v :=
  dvd_vecGcdAux v d n (Nat.le_refl n) fun i _ => h i

theorem vecGcd_eq_zero_iff {n : Nat} (v : Fin n → Int) :
    vecGcd v = 0 ↔ v = AbGroup.zero := by
  constructor
  · intro h0
    funext i
    have hd := vecGcd_dvd_coord v i
    rw [h0] at hd
    have ha0 : (v i).natAbs = 0 := Nat.eq_zero_of_zero_dvd hd
    exact Int.natAbs_eq_zero.mp ha0
  · intro h0
    have hd : 0 ∣ vecGcd v := dvd_vecGcd_of_dvd_all v 0 fun i => by
      rw [h0]
      exact Nat.dvd_refl 0
    exact Nat.eq_zero_of_zero_dvd hd

/-- Primitive part of `v : Fin n → Int`: `primVec v i = v i / vecGcd v`. -/
def primVec {n : Nat} (v : Fin n → Int) : Fin n → Int :=
  fun i => v i / (vecGcd v : Int)

theorem vecGcd_smul_primVec {n : Nat} (v : Fin n → Int) :
    AbGroup.nsmul (vecGcd v) (primVec v) = v := by
  funext i
  rw [fun_nsmul_apply, int_nsmul_eq]
  unfold primVec
  have hd : vecGcd v ∣ (v i).natAbs := vecGcd_dvd_coord v i
  have hd_int : (vecGcd v : Int) ∣ v i := Int.ofNat_dvd_left.mpr hd
  exact Int.mul_ediv_cancel' hd_int

theorem vecGcd_aut_invariant {n : Nat} (f : GroupAut (Fin n → Int)) (v : Fin n → Int) :
    vecGcd (f.toFun v) = vecGcd v := by
  have h1 : ∀ (g : GroupAut (Fin n → Int)) (w : Fin n → Int), vecGcd w ∣ vecGcd (g.toFun w) := by
    intro g w
    apply dvd_vecGcd_of_dvd_all
    intro i
    have hw : g.toFun w = AbGroup.nsmul (vecGcd w) (g.toFun (primVec w)) := by
      rw [← g.map_nsmul, vecGcd_smul_primVec]
    have hi : g.toFun w i = (vecGcd w : Int) * (g.toFun (primVec w) i) := by
      rw [hw, fun_nsmul_apply, int_nsmul_eq]
    rw [hi, Int.natAbs_mul, Int.natAbs_natCast]
    exact ⟨(g.toFun (primVec w) i).natAbs, rfl⟩
  have hd1 := h1 f v
  have hd2 := h1 f.symm (f.toFun v)
  have hinv : f.symm.toFun (f.toFun v) = v := f.left_inv v
  rw [hinv] at hd2
  exact Nat.dvd_antisymm hd2 hd1

theorem aut_primVec {n : Nat} (f : GroupAut (Fin n → Int)) (v : Fin n → Int)
    (hv : v ≠ AbGroup.zero) :
    f.toFun (primVec v) = primVec (f.toFun v) := by
  have hdpos : 0 < vecGcd v := by
    have hne : vecGcd v ≠ 0 := fun h0 => hv ((vecGcd_eq_zero_iff v).mp h0)
    omega
  funext i
  have hmul : (vecGcd v : Int) * (f.toFun (primVec v) i) = (vecGcd v : Int) * (primVec (f.toFun v) i) := by
    have hL : (vecGcd v : Int) * (f.toFun (primVec v) i) = f.toFun v i := by
      rw [← int_nsmul_eq, ← fun_nsmul_apply, ← f.map_nsmul, vecGcd_smul_primVec]
    have hR : (vecGcd v : Int) * (primVec (f.toFun v) i) = f.toFun v i := by
      rw [← vecGcd_aut_invariant f v, ← int_nsmul_eq, ← fun_nsmul_apply, vecGcd_smul_primVec]
    exact hL.trans hR.symm
  exact Int.eq_of_mul_eq_mul_left (by omega : (vecGcd v : Int) ≠ 0) hmul

/-- Elementary shear automorphism on `ℤ^n`: adds `q * v j` to coordinate `i` (`i ≠ j`). -/
def shearAut {n : Nat} (i j : Fin n) (hne : i ≠ j) (q : Int) : GroupAut (Fin n → Int) where
  toFun := fun v k => if k = i then v i + q * v j else v k
  invFun := fun v k => if k = i then v i - q * v j else v k
  left_inv := fun v => funext fun k => by
    by_cases hki : k = i
    · subst hki
      have hji : j ≠ k := hne.symm
      simp [hji]
    · simp [hki]
  right_inv := fun v => funext fun k => by
    by_cases hki : k = i
    · subst hki
      have hji : j ≠ k := hne.symm
      simp [hji]
    · simp [hki]
  map_add := fun u v => funext fun k => by
    change (if k = i then (u i + v i) + q * (u j + v j) else u k + v k) =
      (if k = i then u i + q * u j else u k) + (if k = i then v i + q * v j else v k)
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      rw [Int.mul_add]
      omega
    · simp [hki]

/-- Elementary coordinate-swap automorphism on `ℤ^n`. -/
def swapAut {n : Nat} (i j : Fin n) : GroupAut (Fin n → Int) where
  toFun := fun v k => if k = i then v j else if k = j then v i else v k
  invFun := fun v k => if k = i then v j else if k = j then v i else v k
  left_inv := fun v => funext fun k => by
    by_cases hki : k = i
    · subst hki
      by_cases hij : k = j
      · subst hij; simp
      · simp [Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  right_inv := fun v => funext fun k => by
    by_cases hki : k = i
    · subst hki
      by_cases hij : k = j
      · subst hij; simp
      · simp [Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  map_add := fun u v => funext fun k => by
    change (if k = i then u j + v j else if k = j then u i + v i else u k + v k) =
      (if k = i then u j else if k = j then u i else u k) +
      (if k = i then v j else if k = j then v i else v k)
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]

/-- Elementary sign-flip automorphism on coordinate `i` of `ℤ^n`. -/
def flipAut {n : Nat} (i : Fin n) : GroupAut (Fin n → Int) where
  toFun := fun v k => if k = i then -v i else v k
  invFun := fun v k => if k = i then -v i else v k
  left_inv := fun v => funext fun k => by
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  right_inv := fun v => funext fun k => by
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  map_add := fun u v => funext fun k => by
    change (if k = i then -(u i + v i) else u k + v k) =
      (if k = i then -u i else u k) + (if k = i then -v i else v k)
    by_cases hki : k = i
    · subst hki; simp; omega
    · simp [hki]

/-- L1 norm `∑_i |v i|` of `v : Fin n → Int`. -/
def l1NormAux {n : Nat} (v : Fin n → Int) : ∀ k : Nat, k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => l1NormAux v k (Nat.le_of_succ_le hk) + (v ⟨k, hk⟩).natAbs

def l1Norm {n : Nat} (v : Fin n → Int) : Nat :=
  l1NormAux v n (Nat.le_refl n)

private theorem l1NormAux_update_lt {n : Nat} (v w : Fin n → Int) (j : Fin n)
    (heq : ∀ i : Fin n, i ≠ j → w i = v i) (hlt : (w j).natAbs < (v j).natAbs) :
    ∀ (k : Nat) (hk : k ≤ n),
      (j.val < k → l1NormAux w k hk < l1NormAux v k hk) ∧
      (k ≤ j.val → l1NormAux w k hk = l1NormAux v k hk)
  | 0, _ => ⟨fun h => False.elim (by omega), fun _ => rfl⟩
  | k + 1, hk => by
    have ih := l1NormAux_update_lt v w j heq hlt k (Nat.le_of_succ_le hk)
    constructor
    · intro hjlt
      unfold l1NormAux
      by_cases hjk : j.val = k
      · have hj' : j = ⟨k, hk⟩ := Fin.ext hjk
        rw [ih.2 (by omega), ← hj']
        omega
      · have hlt' : j.val < k := by omega
        have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hjk (congrArg Fin.val h).symm
        rw [heq ⟨k, hk⟩ hne]
        have := ih.1 hlt'
        omega
    · intro hkle
      unfold l1NormAux
      have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => by
        have hval : k = j.val := congrArg Fin.val h
        omega
      rw [ih.2 (by omega), heq ⟨k, hk⟩ hne]

theorem l1Norm_update_lt {n : Nat} (v w : Fin n → Int) (j : Fin n)
    (heq : ∀ i : Fin n, i ≠ j → w i = v i) (hlt : (w j).natAbs < (v j).natAbs) :
    l1Norm w < l1Norm v :=
  (l1NormAux_update_lt v w j heq hlt n (Nat.le_refl n)).1 j.isLt

/-- Standard basis vector `e_0 = (1, 0, ..., 0)` in `ℤ^n` (`n ≥ 1`). -/
def basisE0 (n : Nat) (hn : 1 ≤ n) : Fin n → Int :=
  fun i => if i = ⟨0, hn⟩ then 1 else 0

/-- Every primitive vector `v ∈ ℤ^n` (`vecGcd v = 1`) lies in the `Aut(ℤ^n)`-orbit of `e_0`. -/
theorem prim_in_orbit_e0 {n : Nat} (hn : 1 ≤ n) :
    ∀ (B : Nat) (v : Fin n → Int), l1Norm v ≤ B → vecGcd v = 1 →
      OrbitRel (Fin n → Int) (basisE0 n hn) v := by
  intro B
  induction B with
  | zero =>
    intro v hle hprim
    exfalso
    have h0 : ∀ i : Fin n, v i = 0 := by
      intro i
      have hle_i : ∀ (k : Nat) (hk : k ≤ n), i.val < k → (v i).natAbs ≤ l1NormAux v k hk := by
        intro k
        induction k with
        | zero => intro _ hi; omega
        | succ k ih =>
          intro hk hi
          unfold l1NormAux
          by_cases heq : i.val = k
          · have hi' : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hi']; omega
          · have := ih (Nat.le_of_succ_le hk) (by omega); omega
      have h0i : (v i).natAbs ≤ 0 := Nat.le_trans (hle_i n (Nat.le_refl n) i.isLt) hle
      exact Int.natAbs_eq_zero.mp (by omega)
    have hv0 : v = AbGroup.zero := funext h0
    have hg0 : vecGcd v = 0 := (vecGcd_eq_zero_iff v).mpr hv0
    omega
  | succ B ih =>
    intro v hle hprim
    -- Find if there exist two distinct nonzero coordinates i ≠ j
    by_cases htwo : ∃ (i j : Fin n), i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0
    · obtain ⟨i0, j0, hne0, hi0, hj0⟩ := htwo
      -- Order them so 0 < |v i| ≤ |v j|
      have hpair : ∃ (i j : Fin n), i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 ∧ (v i).natAbs ≤ (v j).natAbs := by
        by_cases hcmp : (v i0).natAbs ≤ (v j0).natAbs
        · exact ⟨i0, j0, hne0, hi0, hj0, hcmp⟩
        · exact ⟨j0, i0, hne0.symm, hj0, hi0, by omega⟩
      obtain ⟨i, j, hne, hi_ne, hj_ne, hle_ij⟩ := hpair
      let q : Int := if (0 ≤ v i ∧ 0 ≤ v j) ∨ (v i < 0 ∧ v j < 0) then -1 else 1
      let f := shearAut j i hne.symm q
      let w := f.toFun v
      have hw_lt : (w j).natAbs < (v j).natAbs := by
        have hwj : w j = v j + q * v i := by
          dsimp only [w, f, shearAut]
          simp only [↓reduceIte]
        rw [hwj]
        dsimp only [q]
        split <;> omega
      have hw_eq : ∀ k : Fin n, k ≠ j → w k = v k := by
        intro k hk
        change (if k = j then v j + q * v i else v k) = v k
        simp [hk]
      have hl1 : l1Norm w < l1Norm v := l1Norm_update_lt v w j hw_eq hw_lt
      have hw_prim : vecGcd w = 1 := (vecGcd_aut_invariant f v).trans hprim
      obtain ⟨g, hg⟩ := ih w (by omega) hw_prim
      refine ⟨f.symm.comp g, ?_⟩
      change f.invFun (g.toFun (basisE0 n hn)) = v
      rw [hg]
      exact f.left_inv v
    · -- Only one nonzero coordinate!
      have hex_nz : ∃ i : Fin n, v i ≠ 0 := by
        apply Classical.byContradiction; intro hall
        have hv0 : v = AbGroup.zero := funext fun i =>
          Classical.byContradiction fun hne => hall ⟨i, hne⟩
        have hg0 : vecGcd v = 0 := (vecGcd_eq_zero_iff v).mpr hv0
        omega
      obtain ⟨i, hi_ne⟩ := hex_nz
      have hother : ∀ k : Fin n, k ≠ i → v k = 0 := by
        intro k hk
        apply Classical.byContradiction; intro hknz
        exact htwo ⟨i, k, hk.symm, hi_ne, hknz⟩
      have habs1 : (v i).natAbs = 1 := by
        have hd : (v i).natAbs ∣ vecGcd v := dvd_vecGcd_of_dvd_all v (v i).natAbs fun k => by
          by_cases hki : k = i
          · rw [hki]; exact Nat.dvd_refl _
          · rw [hother k hki]; exact Nat.dvd_zero _
        rw [hprim] at hd
        exact Nat.eq_one_of_dvd_one hd
      have hvi_pm : v i = 1 ∨ v i = -1 := by omega
      let s := swapAut i ⟨0, hn⟩
      rcases hvi_pm with h1 | hm1
      · refine ⟨s, funext fun k => ?_⟩
        change (if k = i then basisE0 n hn ⟨0, hn⟩ else if k = ⟨0, hn⟩ then basisE0 n hn i else basisE0 n hn k) = v k
        by_cases hki : k = i
        · subst hki; simp [basisE0, h1]
        · rw [hother k hki]
          by_cases hk0 : k = ⟨0, hn⟩
          · subst hk0
            have hi0 : i ≠ ⟨0, hn⟩ := fun h => hki h.symm
            simp [basisE0, hki, hi0]
          · simp [basisE0, hki, hk0]
      · refine ⟨s.comp (flipAut ⟨0, hn⟩), funext fun k => ?_⟩
        change (if k = i then (flipAut ⟨0, hn⟩).toFun (basisE0 n hn) ⟨0, hn⟩
                else if k = ⟨0, hn⟩ then (flipAut ⟨0, hn⟩).toFun (basisE0 n hn) i
                else (flipAut ⟨0, hn⟩).toFun (basisE0 n hn) k) = v k
        by_cases hki : k = i
        · subst hki; simp [flipAut, basisE0, hm1]
        · rw [hother k hki]
          by_cases hk0 : k = ⟨0, hn⟩
          · subst hk0
            have hi0 : i ≠ ⟨0, hn⟩ := fun h => hki h.symm
            simp [flipAut, basisE0, hki, hi0]
          · simp [flipAut, basisE0, hki, hk0]

/-- **Theorem 4 (Complete Explicit Classification of MA-Groups of ALL Free Abelian Groups `ℤ^n`)**:
    For EVERY `n ≥ 1`, `F_{ℤ^n} ≅ (Nat → Int) = ℤ^{ℕ_{>0}}` (independent of `n`!),
    where `c : Nat → Int` corresponds to `φ(0) = 0` and `φ(x) = c(gcd(x) - 1) • (x / gcd(x))`. -/
def maGroup_freeAbelian_iso (n : Nat) (hn : 1 ≤ n) :
    AbGroupIso (PowerMap (Fin n → Int)) (Nat → Int) where
  toFun := fun φ k => φ.toFun (AbGroup.nsmul (k + 1) (basisE0 n hn)) ⟨0, hn⟩
  invFun := fun c => {
    toFun := fun x =>
      if vecGcd x = 0 then AbGroup.zero
      else AbGroup.zsmul (c (vecGcd x - 1)) (primVec x)
    map_neg := comm_aut_implies_map_neg
      (fun x => if vecGcd x = 0 then AbGroup.zero else AbGroup.zsmul (c (vecGcd x - 1)) (primVec x))
      (fun f x => by
        rw [vecGcd_aut_invariant f x]
        by_cases h0 : vecGcd x = 0
        · simp [h0, f.map_zero]
        · simp only [h0, ↓reduceIte]
          have hx_ne : x ≠ AbGroup.zero := fun hx => h0 ((vecGcd_eq_zero_iff x).mpr hx)
          rw [f.map_zsmul, aut_primVec f x hx_ne])
    comm_aut := fun f x => by
      rw [vecGcd_aut_invariant f x]
      by_cases h0 : vecGcd x = 0
      · simp [h0, f.map_zero]
      · simp only [h0, ↓reduceIte]
        have hx_ne : x ≠ AbGroup.zero := fun hx => h0 ((vecGcd_eq_zero_iff x).mpr hx)
        rw [f.map_zsmul, aut_primVec f x hx_ne]
  }
  left_inv := fun φ => PowerMap.ext fun x => by
    dsimp only
    by_cases h0 : vecGcd x = 0
    · simp only [h0, ↓reduceIte]
      have hx0 : x = AbGroup.zero := (vecGcd_eq_zero_iff x).mp h0
      rw [hx0]
      -- φ(0) = 0 since 2 • φ(0) = 0 in torsion-free ℤ^n
      have h2 := powerMap_zero_two_torsion φ
      symm
      funext i
      have hi := congrFun h2 i
      change φ.toFun AbGroup.zero i + φ.toFun AbGroup.zero i = 0 at hi
      change φ.toFun AbGroup.zero i = 0
      omega
    · simp only [h0, ↓reduceIte]
      have hdpos : 0 < vecGcd x := Nat.pos_of_ne_zero h0
      have hprim : vecGcd (primVec x) = 1 := by
        have hmul : vecGcd x * vecGcd (primVec x) = vecGcd x := by
          have hd1 : vecGcd x * vecGcd (primVec x) ∣ vecGcd x := by
            apply dvd_vecGcd_of_dvd_all
            intro i
            have hxi : x i = (vecGcd x : Int) * (primVec x i) := by
              have h := congrFun (vecGcd_smul_primVec x) i
              rw [fun_nsmul_apply, int_nsmul_eq] at h
              exact h.symm
            rw [hxi, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_dvd_mul_left (vecGcd x) (vecGcd_dvd_coord (primVec x) i)
          have hd2 : vecGcd x ∣ vecGcd x * vecGcd (primVec x) := ⟨vecGcd (primVec x), rfl⟩
          exact Nat.dvd_antisymm hd1 hd2
        have hmul' : vecGcd x * vecGcd (primVec x) = vecGcd x * 1 := by rw [Nat.mul_one]; exact hmul
        exact Nat.eq_of_mul_eq_mul_left hdpos hmul'
      obtain ⟨f, hf⟩ := prim_in_orbit_e0 hn (l1Norm (primVec x)) (primVec x) (Nat.le_refl _) hprim
      -- Show φ(d • e_0) is a multiple of e_0 using shears!
      let d := vecGcd x - 1
      have hd_eq : d + 1 = vecGcd x := by omega
      have hcoord0 : ∀ j : Fin n, j ≠ ⟨0, hn⟩ →
          φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) j = 0 := by
        intro j hj
        let sh := shearAut ⟨0, hn⟩ j hj.symm 1
        have hfix : sh.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) =
            AbGroup.nsmul (d + 1) (basisE0 n hn) := funext fun k => by
          change (if k = ⟨0, hn⟩ then _ else _) = _
          by_cases hk0 : k = ⟨0, hn⟩
          · subst hk0
            simp only [↓reduceIte, fun_nsmul_apply, int_nsmul_eq, basisE0, hj, ↓reduceIte,
                       Int.mul_zero, Int.add_zero]
          · simp [hk0]
        have hcomm := congrFun (φ.comm_aut sh (AbGroup.nsmul (d + 1) (basisE0 n hn))) ⟨0, hn⟩
        rw [hfix] at hcomm
        change φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) ⟨0, hn⟩ =
          φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) ⟨0, hn⟩ +
          1 * φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) j at hcomm
        omega
      have hphi_de0 : φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) =
          AbGroup.zsmul (φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) ⟨0, hn⟩) (basisE0 n hn) := by
        funext j
        rw [fun_zsmul_apply, int_zsmul_eq]
        by_cases hj0 : j = ⟨0, hn⟩
        · subst hj0; simp [basisE0]
        · simp [basisE0, hj0, hcoord0 j hj0]
      have hx_eq : x = f.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) := by
        rw [f.map_nsmul, hf, hd_eq, vecGcd_smul_primVec]
      have hR : φ.toFun x =
          AbGroup.zsmul (φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) ⟨0, hn⟩) (primVec x) := by
        calc
          φ.toFun x = φ.toFun (f.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn))) := congrArg φ.toFun hx_eq
          _ = f.toFun (φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn))) := φ.comm_aut f _
          _ = f.toFun (AbGroup.zsmul (φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) ⟨0, hn⟩) (basisE0 n hn)) :=
                congrArg f.toFun hphi_de0
          _ = AbGroup.zsmul (φ.toFun (AbGroup.nsmul (d + 1) (basisE0 n hn)) ⟨0, hn⟩) (primVec x) := by
                rw [f.map_zsmul, hf]
      exact hR.symm
  right_inv := fun c => funext fun k => by
    dsimp only
    have hgcd : vecGcd (AbGroup.nsmul (k + 1) (basisE0 n hn)) = k + 1 := by
      apply Nat.dvd_antisymm
      · have hd := vecGcd_dvd_coord (AbGroup.nsmul (k + 1) (basisE0 n hn)) ⟨0, hn⟩
        rw [fun_nsmul_apply, int_nsmul_eq] at hd
        simp [basisE0] at hd
        exact hd
      · apply dvd_vecGcd_of_dvd_all
        intro i
        rw [fun_nsmul_apply, int_nsmul_eq, Int.natAbs_mul, Int.natAbs_natCast]
        exact ⟨(basisE0 n hn i).natAbs, rfl⟩
    rw [hgcd]
    have hne : k + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    rw [fun_zsmul_apply, int_zsmul_eq]
    have hprim0 : primVec (AbGroup.nsmul (k + 1) (basisE0 n hn)) ⟨0, hn⟩ = 1 := by
      unfold primVec
      rw [hgcd, fun_nsmul_apply, int_nsmul_eq]
      simp only [basisE0, ↓reduceIte, Int.mul_one]
      exact Int.ediv_self (by omega)
    rw [hprim0, Int.mul_one]
  map_add := fun _ _ => funext fun _ => rfl

/-- Refutation of Shtawzen (2022), p. 33 (Theorem `F_{Z_p} = P-hom(Z_p)`) at `p = 2`:
    `F_{Z_2} ≅ Z_2 × Z_2` (order 4, NOT order 2), because `Aut(Z_2) = {id}`! -/
def maGroup_Z2_iso :
    AbGroupIso (PowerMap (ZMod 2 (by omega)))
               (ZMod 2 (by omega) × ZMod 2 (by omega)) where
  toFun := fun φ => (φ.toFun ⟨0, by omega⟩, φ.toFun ⟨1, by omega⟩)
  invFun := fun p => {
    toFun := fun x => if x.val = 0 then p.1 else p.2
    map_neg := fun x => by
      have hx : x.val = 0 ∨ x.val = 1 := by have := x.isLt; omega
      rcases hx with h0 | h1
      · have hneg : (AbGroup.neg x).val = 0 := by
          change (2 - x.val) % 2 = 0; omega
        simp only [h0, hneg, ↓reduceIte]
        apply ZMod.ext
        have hp := p.1.isLt
        change p.1.val = (2 - p.1.val) % 2; omega
      · have hneg : (AbGroup.neg x).val = 1 := by
          change (2 - x.val) % 2 = 1; omega
        simp only [h1, hneg]
        apply ZMod.ext
        have hp := p.2.isLt
        change p.2.val = (2 - p.2.val) % 2; omega
    comm_aut := fun f x => by
      have hf_id : ∀ y : ZMod 2 (by omega), f.toFun y = y := by
        intro y
        have hy : y.val = 0 ∨ y.val = 1 := by have := y.isLt; omega
        rcases hy with h0 | h1
        · have hy0 : y = AbGroup.zero := ZMod.ext h0
          rw [hy0, f.map_zero]
        · apply Classical.byContradiction; intro hne
          have hfy0 : (f.toFun y).val = 0 := by
            have := (f.toFun y).isLt
            have hne_val : (f.toFun y).val ≠ 1 := fun h => hne (ZMod.ext (h.trans h1.symm))
            omega
          have hfy : f.toFun y = AbGroup.zero := ZMod.ext hfy0
          have hinv := congrArg f.invFun hfy
          rw [f.left_inv] at hinv
          have h0' : f.invFun AbGroup.zero = AbGroup.zero := f.symm.map_zero
          rw [h0'] at hinv
          have := congrArg ZMod.val hinv
          change y.val = 0 at this
          omega
      rw [hf_id x, hf_id]
  }
  left_inv := fun φ => PowerMap.ext fun x => by
    have hx : x.val = 0 ∨ x.val = 1 := by have := x.isLt; omega
    rcases hx with h0 | h1
    · have hx0 : x = ⟨0, by omega⟩ := ZMod.ext h0
      rw [hx0]; rfl
    · have hx1 : x = ⟨1, by omega⟩ := ZMod.ext h1
      rw [hx1]; rfl
  right_inv := fun p => Prod.ext rfl rfl
  map_add := fun _ _ => Prod.ext rfl rfl

/-- Refutation of Shtawzen (2022), p. 33 (bottom theorem `F_{Z_{p_1...p_k}} ≅ ∏ P-hom(Z_{p_i})`)
    at `G = Z_2 × Z_3 ≅ Z_6`: by Theorem 2 (`maGroup_coprime_prod_iso`), `F_{Z_2 × Z_3}`
    decomposes as `(Orbit Z_3 → F_{Z_2}) × (Orbit Z_2 → F_{Z_3})`, which has order `4^2 * 3^2 = 144 ≠ 6`. -/
def maGroup_Z2_prod_Z3_iso :
    AbGroupIso (PowerMap (ZMod 2 (by omega) × ZMod 3 (by omega)))
               ((Orbit (ZMod 3 (by omega)) → PowerMap (ZMod 2 (by omega))) ×
                (Orbit (ZMod 2 (by omega)) → PowerMap (ZMod 3 (by omega)))) :=
  maGroup_coprime_prod_iso (ZMod 2 (by omega)) (ZMod 3 (by omega)) (m := 2) (n := 3)
    (fun a => ZMod.ext (by rw [ZMod.nsmul_val]; change (2 * a.val) % 2 = 0; omega))
    (fun b => ZMod.ext (by rw [ZMod.nsmul_val]; change (3 * b.val) % 3 = 0; omega))
    (by decide)

end ShtawzenMA

/-! ## Axiom Verification -/
#print axioms ShtawzenMA.maGroup_iso_prodFixed
#print axioms ShtawzenMA.stabFixed_iso_of_orbitRel
#print axioms ShtawzenMA.maGroup_prod_iso
#print axioms ShtawzenMA.maGroup_coprime_prod_iso
#print axioms ShtawzenMA.finite_pgroup_odd_stabFixed
#print axioms ShtawzenMA.finite_2group_mult_ge2_stabFixed
#print axioms ShtawzenMA.finite_2group_mult_eq1_stabFixed
#print axioms ShtawzenMA.finite_pgroup_stabFixed_unified
#print axioms ShtawzenMA.maGroup_freeAbelian_iso
#print axioms ShtawzenMA.maGroup_Z2_iso
#print axioms ShtawzenMA.maGroup_Z2_prod_Z3_iso



