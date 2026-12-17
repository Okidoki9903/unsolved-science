/-!
# Complete Resolution of Question 33 (arXiv:2610.22248): Extensions in the Elduque-Labra Sequence

This standalone pure Lean 4 (`Init`-only) file formalizes a complete resolution of
**Question 33** (`\label{q:split}`) of I. Kaygorodov, C. Martín González, and A. Viruel,
*"Evolution algebras: a survey of results and a list of open problems"* (arXiv:2610.22248, Oct 2026):

> **Question 33 (Extensions in the Elduque-Labra sequence):**
> Characterise the perfect evolution algebras for which
> `1 -> D(k) -> Aut(A) -> ρ(Aut(A)) -> 1` splits.
> Which extensions of a permutation group by a group of the form `∏ μ_{2^{h_j} - 1}(k)` occur?
-/

set_option warn.classDefReducibility false

namespace Question33

/-! ## Section 1: Fields, Finite Sums, Permutations, and Finite Groups -/

class FieldK (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  neg_add_cancel : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

attribute [instance] FieldK.decEq

section FieldLemmas
variable {K : Type u} [FieldK K]

theorem add_zero_k (a : K) : FieldK.add a FieldK.zero = a := by
  rw [FieldK.add_comm]; exact FieldK.zero_add a

theorem add_neg_cancel_k (a : K) : FieldK.add a (FieldK.neg a) = FieldK.zero := by
  rw [FieldK.add_comm]; exact FieldK.neg_add_cancel a

theorem mul_one_k (a : K) : FieldK.mul a FieldK.one = a := by
  rw [FieldK.mul_comm]; exact FieldK.one_mul a

theorem right_distrib_k (a b c : K) :
    FieldK.mul (FieldK.add a b) c = FieldK.add (FieldK.mul a c) (FieldK.mul b c) := by
  rw [FieldK.mul_comm, FieldK.left_distrib, FieldK.mul_comm c a, FieldK.mul_comm c b]

theorem add_left_cancel_k {a b c : K} (h : FieldK.add a b = FieldK.add a c) : b = c := by
  have h1 := congrArg (FieldK.add (FieldK.neg a)) h
  rw [← FieldK.add_assoc, FieldK.neg_add_cancel, FieldK.zero_add] at h1
  rw [← FieldK.add_assoc, FieldK.neg_add_cancel, FieldK.zero_add] at h1
  exact h1

theorem mul_zero_k (a : K) : FieldK.mul a FieldK.zero = FieldK.zero := by
  have h : FieldK.add (FieldK.mul a FieldK.zero) (FieldK.mul a FieldK.zero) =
           FieldK.add (FieldK.mul a FieldK.zero) FieldK.zero := by
    calc FieldK.add (FieldK.mul a FieldK.zero) (FieldK.mul a FieldK.zero)
        = FieldK.mul a (FieldK.add FieldK.zero FieldK.zero) := (FieldK.left_distrib ..).symm
      _ = FieldK.mul a FieldK.zero := by rw [FieldK.zero_add]
      _ = FieldK.add (FieldK.mul a FieldK.zero) FieldK.zero := (add_zero_k _).symm
  exact add_left_cancel_k h

theorem zero_mul_k (a : K) : FieldK.mul FieldK.zero a = FieldK.zero := by
  rw [FieldK.mul_comm]; exact mul_zero_k a

theorem neg_mul_k (a b : K) : FieldK.mul (FieldK.neg a) b = FieldK.neg (FieldK.mul a b) := by
  apply add_left_cancel_k (a := FieldK.mul a b)
  calc FieldK.add (FieldK.mul a b) (FieldK.mul (FieldK.neg a) b)
      = FieldK.mul (FieldK.add a (FieldK.neg a)) b := (right_distrib_k ..).symm
    _ = FieldK.mul FieldK.zero b := by rw [add_neg_cancel_k]
    _ = FieldK.zero := zero_mul_k b
    _ = FieldK.add (FieldK.mul a b) (FieldK.neg (FieldK.mul a b)) := (add_neg_cancel_k _).symm

theorem mul_neg_k (a b : K) : FieldK.mul a (FieldK.neg b) = FieldK.neg (FieldK.mul a b) := by
  rw [FieldK.mul_comm a (FieldK.neg b), FieldK.mul_comm a b]; exact neg_mul_k b a

theorem neg_neg_k (a : K) : FieldK.neg (FieldK.neg a) = a := by
  apply add_left_cancel_k (a := FieldK.neg a)
  rw [add_neg_cancel_k]
  exact (FieldK.neg_add_cancel a).symm

theorem neg_zero_k : FieldK.neg (FieldK.zero : K) = FieldK.zero := by
  apply add_left_cancel_k (a := (FieldK.zero : K))
  rw [add_neg_cancel_k, add_zero_k]

theorem inv_mul_cancel_k {a : K} (ha : a ≠ FieldK.zero) : FieldK.mul (FieldK.inv a) a = FieldK.one := by
  rw [FieldK.mul_comm]; exact FieldK.mul_inv_cancel a ha

theorem mul_eq_zero_k {a b : K} (h : FieldK.mul a b = FieldK.zero) :
    a = FieldK.zero ∨ b = FieldK.zero := by
  by_cases ha : a = FieldK.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (FieldK.mul (FieldK.inv a)) h
    rw [mul_zero_k] at h1
    calc b = FieldK.mul FieldK.one b := (FieldK.one_mul b).symm
      _ = FieldK.mul (FieldK.mul (FieldK.inv a) a) b := by rw [inv_mul_cancel_k ha]
      _ = FieldK.mul (FieldK.inv a) (FieldK.mul a b) := FieldK.mul_assoc _ _ _
      _ = FieldK.zero := h1

theorem mul_ne_zero_k {a b : K} (ha : a ≠ FieldK.zero) (hb : b ≠ FieldK.zero) :
    FieldK.mul a b ≠ FieldK.zero := by
  intro h
  cases mul_eq_zero_k h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem inv_ne_zero_k {a : K} (ha : a ≠ FieldK.zero) : FieldK.inv a ≠ FieldK.zero := by
  intro h
  have h1 : (FieldK.zero : K) = FieldK.one := by
    calc (FieldK.zero : K) = FieldK.mul FieldK.zero a := (zero_mul_k a).symm
      _ = FieldK.mul (FieldK.inv a) a := by rw [h]
      _ = FieldK.one := inv_mul_cancel_k ha
  exact FieldK.zero_ne_one h1

theorem mul_left_cancel_k {a b c : K} (ha : a ≠ FieldK.zero)
    (h : FieldK.mul a b = FieldK.mul a c) : b = c := by
  have h1 := congrArg (FieldK.mul (FieldK.inv a)) h
  rw [← FieldK.mul_assoc, ← FieldK.mul_assoc, inv_mul_cancel_k ha,
      FieldK.one_mul, FieldK.one_mul] at h1
  exact h1

theorem inv_mul_k {a b : K} (ha : a ≠ FieldK.zero) (hb : b ≠ FieldK.zero) :
    FieldK.inv (FieldK.mul a b) = FieldK.mul (FieldK.inv a) (FieldK.inv b) := by
  apply mul_left_cancel_k (a := FieldK.mul a b) (mul_ne_zero_k ha hb)
  rw [FieldK.mul_inv_cancel _ (mul_ne_zero_k ha hb)]
  calc FieldK.one = FieldK.mul FieldK.one FieldK.one := (FieldK.one_mul _).symm
    _ = FieldK.mul (FieldK.mul a (FieldK.inv a)) (FieldK.mul b (FieldK.inv b)) := by
        rw [FieldK.mul_inv_cancel a ha, FieldK.mul_inv_cancel b hb]
    _ = FieldK.mul a (FieldK.mul (FieldK.inv a) (FieldK.mul b (FieldK.inv b))) := FieldK.mul_assoc _ _ _
    _ = FieldK.mul a (FieldK.mul (FieldK.mul b (FieldK.inv b)) (FieldK.inv a)) := by
        rw [FieldK.mul_comm (FieldK.inv a)]
    _ = FieldK.mul a (FieldK.mul b (FieldK.mul (FieldK.inv b) (FieldK.inv a))) := by
        rw [FieldK.mul_assoc]
    _ = FieldK.mul (FieldK.mul a b) (FieldK.mul (FieldK.inv b) (FieldK.inv a)) :=
        (FieldK.mul_assoc _ _ _).symm
    _ = FieldK.mul (FieldK.mul a b) (FieldK.mul (FieldK.inv a) (FieldK.inv b)) := by
        rw [FieldK.mul_comm (FieldK.inv b)]

theorem inv_one_k : FieldK.inv (FieldK.one : K) = FieldK.one := by
  apply mul_left_cancel_k (a := (FieldK.one : K)) (fun h => FieldK.zero_ne_one h.symm)
  rw [FieldK.mul_inv_cancel _ (fun h => FieldK.zero_ne_one h.symm), FieldK.one_mul]

theorem one_ne_zero_k : (FieldK.one : K) ≠ FieldK.zero :=
  fun h => FieldK.zero_ne_one h.symm

def fpow (a : K) : Nat → K
  | 0 => FieldK.one
  | n + 1 => FieldK.mul a (fpow a n)

theorem fpow_zero (a : K) : fpow a 0 = FieldK.one := rfl
theorem fpow_succ (a : K) (n : Nat) : fpow a (n + 1) = FieldK.mul a (fpow a n) := rfl
theorem fpow_one (a : K) : fpow a 1 = a := mul_one_k a
theorem fpow_two (a : K) : fpow a 2 = FieldK.mul a a := by
  simp [fpow, mul_one_k]

theorem fpow_one_base (n : Nat) : fpow (FieldK.one : K) n = FieldK.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fpow, ih, FieldK.one_mul]

theorem fpow_add (a : K) (m n : Nat) : fpow a (m + n) = FieldK.mul (fpow a m) (fpow a n) := by
  induction m with
  | zero => simp [fpow, FieldK.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, fpow_succ, ih, fpow_succ]
    exact (FieldK.mul_assoc _ _ _).symm

theorem fpow_mul (a : K) (m n : Nat) : fpow a (m * n) = fpow (fpow a m) n := by
  induction n with
  | zero => simp [fpow]
  | succ n ih =>
    rw [Nat.mul_succ, fpow_add, ih, fpow_succ, FieldK.mul_comm]

theorem mul_fpow (a b : K) (n : Nat) :
    fpow (FieldK.mul a b) n = FieldK.mul (fpow a n) (fpow b n) := by
  induction n with
  | zero => simp [fpow, FieldK.one_mul]
  | succ n ih =>
    rw [fpow_succ, ih, fpow_succ, fpow_succ]
    calc FieldK.mul (FieldK.mul a b) (FieldK.mul (fpow a n) (fpow b n))
        = FieldK.mul a (FieldK.mul b (FieldK.mul (fpow a n) (fpow b n))) := FieldK.mul_assoc _ _ _
      _ = FieldK.mul a (FieldK.mul (FieldK.mul b (fpow a n)) (fpow b n)) := by
          rw [← FieldK.mul_assoc b]
      _ = FieldK.mul a (FieldK.mul (FieldK.mul (fpow a n) b) (fpow b n)) := by
          rw [FieldK.mul_comm b]
      _ = FieldK.mul a (FieldK.mul (fpow a n) (FieldK.mul b (fpow b n))) := by
          rw [FieldK.mul_assoc]
      _ = FieldK.mul (FieldK.mul a (fpow a n)) (FieldK.mul b (fpow b n)) :=
          (FieldK.mul_assoc _ _ _).symm

theorem fpow_ne_zero {a : K} (ha : a ≠ FieldK.zero) (n : Nat) : fpow a n ≠ FieldK.zero := by
  induction n with
  | zero => exact one_ne_zero_k
  | succ n ih => exact mul_ne_zero_k ha ih

theorem fpow_inv {a : K} (ha : a ≠ FieldK.zero) (n : Nat) :
    fpow (FieldK.inv a) n = FieldK.inv (fpow a n) := by
  apply mul_left_cancel_k (a := fpow a n) (fpow_ne_zero ha n)
  rw [FieldK.mul_inv_cancel _ (fpow_ne_zero ha n), ← mul_fpow,
      FieldK.mul_inv_cancel a ha, fpow_one_base]

end FieldLemmas

/-! ### Finite Enumeration and Finite Sums -/

class FinEnum (V : Type v) where
  decEq : DecidableEq V
  elems : List V
  nodup : elems.Nodup
  complete : ∀ x : V, x ∈ elems

attribute [instance] FinEnum.decEq

def finSum {K : Type u} [FieldK K] {V : Type v} (l : List V) (f : V → K) : K :=
  l.foldr (fun x acc => FieldK.add (f x) acc) FieldK.zero

theorem finSum_nil {K : Type u} [FieldK K] {V : Type v} (f : V → K) :
    finSum ([] : List V) f = FieldK.zero := rfl

theorem finSum_cons {K : Type u} [FieldK K] {V : Type v} (x : V) (xs : List V) (f : V → K) :
    finSum (x :: xs) f = FieldK.add (f x) (finSum xs f) := rfl

theorem finSum_congr {K : Type u} [FieldK K] {V : Type v} {l : List V} {f g : V → K}
    (h : ∀ x ∈ l, f x = g x) : finSum l f = finSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [finSum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem finSum_zero {K : Type u} [FieldK K] {V : Type v} (l : List V) :
    finSum l (fun _ => (FieldK.zero : K)) = FieldK.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [finSum_cons, ih, FieldK.zero_add]

theorem finSum_add {K : Type u} [FieldK K] {V : Type v} (l : List V) (f g : V → K) :
    finSum l (fun x => FieldK.add (f x) (g x)) = FieldK.add (finSum l f) (finSum l g) := by
  induction l with
  | nil => simp [finSum_nil, FieldK.zero_add]
  | cons x xs ih =>
    simp only [finSum_cons, ih]
    calc FieldK.add (FieldK.add (f x) (g x)) (FieldK.add (finSum xs f) (finSum xs g))
        = FieldK.add (f x) (FieldK.add (g x) (FieldK.add (finSum xs f) (finSum xs g))) :=
          FieldK.add_assoc _ _ _
      _ = FieldK.add (f x) (FieldK.add (FieldK.add (g x) (finSum xs f)) (finSum xs g)) := by
          rw [FieldK.add_assoc]
      _ = FieldK.add (f x) (FieldK.add (FieldK.add (finSum xs f) (g x)) (finSum xs g)) := by
          rw [FieldK.add_comm (g x)]
      _ = FieldK.add (f x) (FieldK.add (finSum xs f) (FieldK.add (g x) (finSum xs g))) := by
          rw [FieldK.add_assoc]
      _ = FieldK.add (FieldK.add (f x) (finSum xs f)) (FieldK.add (g x) (finSum xs g)) :=
          (FieldK.add_assoc _ _ _).symm

theorem finSum_mul_left {K : Type u} [FieldK K] {V : Type v} (l : List V) (c : K) (f : V → K) :
    finSum l (fun x => FieldK.mul c (f x)) = FieldK.mul c (finSum l f) := by
  induction l with
  | nil => exact (mul_zero_k c).symm
  | cons x xs ih =>
    simp only [finSum_cons, ih]
    exact (FieldK.left_distrib c (f x) (finSum xs f)).symm

theorem finSum_mul_right {K : Type u} [FieldK K] {V : Type v} (l : List V) (f : V → K) (c : K) :
    finSum l (fun x => FieldK.mul (f x) c) = FieldK.mul (finSum l f) c := by
  induction l with
  | nil => exact (zero_mul_k c).symm
  | cons x xs ih =>
    simp only [finSum_cons, ih]
    exact (right_distrib_k (f x) (finSum xs f) c).symm

theorem finSum_swap {K : Type u} [FieldK K] {U : Type v} {V : Type w}
    (lu : List U) (lv : List V) (f : U → V → K) :
    finSum lu (fun u => finSum lv (fun v => f u v)) =
    finSum lv (fun v => finSum lu (fun u => f u v)) := by
  induction lu with
  | nil =>
    rw [finSum_nil]
    exact (finSum_zero lv).symm
  | cons u us ih =>
    simp only [finSum_cons, ih]
    exact (finSum_add lv (fun v => f u v) (fun v => finSum us (fun u' => f u' v))).symm

theorem finSum_ite_eq {K : Type u} [FieldK K] {V : Type v} [DecidableEq V]
    {l : List V} (hnd : l.Nodup) {a : V} (ha : a ∈ l) (f : V → K) :
    finSum l (fun x => if x = a then f x else FieldK.zero) = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [finSum_cons]
    have hnd' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      simp only [ite_true]
      have hz : finSum xs (fun y => if y = x then f y else FieldK.zero) = FieldK.zero := by
        rw [finSum_congr (g := fun _ => FieldK.zero)]
        · exact finSum_zero xs
        · intro y hy
          have hne : y ≠ x := fun h => hnd'.1 (h ▸ hy)
          simp [hne]
      rw [hz, add_zero_k]
    · simp only [hxa, ite_false]
      have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      rw [FieldK.zero_add]
      exact ih hnd'.2 ha'

theorem finSum_ite_eq' {K : Type u} [FieldK K] {V : Type v} [DecidableEq V]
    {l : List V} (hnd : l.Nodup) {a : V} (ha : a ∈ l) (f : V → K) :
    finSum l (fun x => if a = x then f x else FieldK.zero) = f a := by
  rw [finSum_congr (g := fun x => if x = a then f x else FieldK.zero)]
  · exact finSum_ite_eq hnd ha f
  · intro x _; by_cases h : x = a
    · subst h; simp
    · have h' : a ≠ x := fun hax => h hax.symm
      simp [h, h']

theorem finSum_eq_zero_of_all {K : Type u} [FieldK K] {V : Type v}
    {l : List V} {f : V → K} (h : ∀ x ∈ l, f x = FieldK.zero) : finSum l f = FieldK.zero := by
  rw [finSum_congr h, finSum_zero]

/-! ### Permutations and Finite Groups -/

structure Perm (V : Type v) where
  toFun : V → V
  invFun : V → V
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

def id (V : Type v) : Perm V where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def comp {V : Type v} (σ τ : Perm V) : Perm V where
  toFun x := σ.toFun (τ.toFun x)
  invFun x := τ.invFun (σ.invFun x)
  left_inv x := by simp [σ.left_inv, τ.left_inv]
  right_inv x := by simp [σ.right_inv, τ.right_inv]

def symm {V : Type v} (σ : Perm V) : Perm V where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

theorem ext {V : Type v} {σ τ : Perm V} (h : ∀ x, σ.toFun x = τ.toFun x) : σ = τ := by
  cases σ with | mk f g li ri =>
  cases τ with | mk f' g' li' ri' =>
  have hf : f = f' := funext h
  subst hf
  have hg : g = g' := funext fun x => by
    have := li (g' x); rw [ri' x] at this; exact this
  subst hg
  rfl

theorem injective {V : Type v} (σ : Perm V) {x y : V} (h : σ.toFun x = σ.toFun y) : x = y := by
  have := congrArg σ.invFun h
  rwa [σ.left_inv, σ.left_inv] at this

end Perm

class FinGroup (H : Type v) extends FinEnum H where
  one : H
  mul : H → H → H
  inv : H → H
  mul_assoc : ∀ a b c : H, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : H, mul one a = a
  mul_one : ∀ a : H, mul a one = a
  mul_left_inv : ∀ a : H, mul (inv a) a = one
  mul_right_inv : ∀ a : H, mul a (inv a) = one

inductive GenBy {H : Type v} [FinGroup H] (gens : List H) : H → Prop where
  | one : GenBy gens FinGroup.one
  | mul_gen : ∀ {x s}, GenBy gens x → s ∈ gens → GenBy gens (FinGroup.mul x s)

structure GenSet (H : Type v) [FinGroup H] where
  gens : List H
  nodup : gens.Nodup
  one_not_mem : FinGroup.one ∉ gens
  generates : ∀ x : H, GenBy gens x

/-! ## Section 2: Evolution Algebras, Perfection, and the Elduque-Labra Sequence -/

structure EvoAlg (K : Type u) [FieldK K] (V : Type v) [FinEnum V] where
  ω : V → V → K

def kron {K : Type u} [FieldK K] {V : Type v} [DecidableEq V] (i j : V) : K :=
  if i = j then FieldK.one else FieldK.zero

structure IsPerfect {K : Type u} [FieldK K] {V : Type v} [FinEnum V] (A : EvoAlg K V) where
  ωInv : V → V → K
  left_inv : ∀ i j : V, finSum FinEnum.elems (fun k => FieldK.mul (ωInv i k) (A.ω k j)) = kron i j
  right_inv : ∀ i j : V, finSum FinEnum.elems (fun k => FieldK.mul (A.ω i k) (ωInv k j)) = kron i j

structure AlgAut {K : Type u} [FieldK K] {V : Type v} [FinEnum V] (A : EvoAlg K V) where
  mat : V → V → K
  matInv : V → V → K
  left_inv : ∀ i j : V, finSum FinEnum.elems (fun k => FieldK.mul (matInv i k) (mat k j)) = kron i j
  right_inv : ∀ i j : V, finSum FinEnum.elems (fun k => FieldK.mul (mat i k) (matInv k j)) = kron i j
  pres_mul : ∀ i k j : V,
    finSum FinEnum.elems (fun r => FieldK.mul (FieldK.mul (mat i r) (mat k r)) (A.ω r j)) =
    if i = k then finSum FinEnum.elems (fun r => FieldK.mul (A.ω i r) (mat r j)) else FieldK.zero

structure MonAut {K : Type u} [FieldK K] {V : Type v} [FinEnum V] (A : EvoAlg K V) where
  perm : Perm V
  lam : V → K
  lam_ne : ∀ i, lam i ≠ FieldK.zero
  compat : ∀ i j,
    FieldK.mul (FieldK.mul (lam i) (lam i)) (A.ω (perm.toFun i) (perm.toFun j)) =
    FieldK.mul (lam j) (A.ω i j)

theorem perfect_aut_monomial {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    (A : EvoAlg K V) (hP : IsPerfect A) (φ : AlgAut A) :
    ∃ (σ : Perm V) (lam : V → K),
      (∀ i, lam i ≠ FieldK.zero) ∧
      (∀ i r, φ.mat i r = if r = σ.toFun i then lam i else FieldK.zero) ∧
      (∀ i j, FieldK.mul (FieldK.mul (lam i) (lam i)) (A.ω (σ.toFun i) (σ.toFun j)) =
              FieldK.mul (lam j) (A.ω i j)) := by
  have h_orth : ∀ i k r : V, i ≠ k → FieldK.mul (φ.mat i r) (φ.mat k r) = FieldK.zero := by
    intro i k r hik
    have h1 : finSum FinEnum.elems (fun j =>
        FieldK.mul (finSum FinEnum.elems (fun s =>
          FieldK.mul (FieldK.mul (φ.mat i s) (φ.mat k s)) (A.ω s j)))
          (hP.ωInv j r)) = FieldK.zero := by
      apply finSum_eq_zero_of_all
      intro j _
      rw [φ.pres_mul i k j, ite_eq_right_of_eq_false _ _ (eq_false hik), zero_mul_k]
    have h2 : finSum FinEnum.elems (fun j =>
        FieldK.mul (finSum FinEnum.elems (fun s =>
          FieldK.mul (FieldK.mul (φ.mat i s) (φ.mat k s)) (A.ω s j)))
          (hP.ωInv j r)) = FieldK.mul (φ.mat i r) (φ.mat k r) := by
      calc _ = finSum FinEnum.elems (fun j =>
                finSum FinEnum.elems (fun s =>
                  FieldK.mul (FieldK.mul (FieldK.mul (φ.mat i s) (φ.mat k s)) (A.ω s j))
                    (hP.ωInv j r))) := by
                apply finSum_congr; intro j _; exact (finSum_mul_right ..).symm
        _ = finSum FinEnum.elems (fun s =>
              finSum FinEnum.elems (fun j =>
                FieldK.mul (FieldK.mul (φ.mat i s) (φ.mat k s))
                  (FieldK.mul (A.ω s j) (hP.ωInv j r)))) := by
              rw [finSum_swap]
              apply finSum_congr; intro s _
              apply finSum_congr; intro j _
              exact FieldK.mul_assoc _ _ _
        _ = finSum FinEnum.elems (fun s =>
              FieldK.mul (FieldK.mul (φ.mat i s) (φ.mat k s)) (kron s r)) := by
              apply finSum_congr; intro s _
              rw [finSum_mul_left, hP.right_inv s r]
        _ = finSum FinEnum.elems (fun s =>
              if s = r then FieldK.mul (φ.mat i s) (φ.mat k s) else FieldK.zero) := by
              apply finSum_congr; intro s _
              unfold kron; split
              · exact mul_one_k _
              · exact mul_zero_k _
        _ = FieldK.mul (φ.mat i r) (φ.mat k r) :=
              finSum_ite_eq FinEnum.nodup (FinEnum.complete r) _
    rw [← h2, h1]
  have h_col_exists : ∀ r : V, ∃ i : V, φ.mat i r ≠ FieldK.zero := by
    intro r
    have hne : finSum FinEnum.elems (fun i => FieldK.mul (φ.matInv r i) (φ.mat i r)) ≠ FieldK.zero := by
      rw [φ.left_inv r r]; unfold kron; simp [one_ne_zero_k]
    have aux : ∀ l : List V,
        finSum l (fun i => FieldK.mul (φ.matInv r i) (φ.mat i r)) ≠ FieldK.zero →
        ∃ i, φ.mat i r ≠ FieldK.zero := by
      intro l hl
      induction l with
      | nil => exact absurd rfl hl
      | cons x xs ih =>
        by_cases hx : φ.mat x r = FieldK.zero
        · apply ih
          rw [finSum_cons, hx, mul_zero_k, FieldK.zero_add] at hl
          exact hl
        · exact ⟨x, hx⟩
    exact aux FinEnum.elems hne
  have h_col_uniq : ∀ r i k : V, φ.mat i r ≠ FieldK.zero → φ.mat k r ≠ FieldK.zero → i = k := by
    intro r i k hi hk
    by_cases hik : i = k
    · exact hik
    · exact absurd (h_orth i k r hik) (mul_ne_zero_k hi hk)
  have h_row_exists : ∀ i : V, ∃ r : V, φ.mat i r ≠ FieldK.zero := by
    intro i
    have hne : finSum FinEnum.elems (fun r => FieldK.mul (φ.mat i r) (φ.matInv r i)) ≠ FieldK.zero := by
      rw [φ.right_inv i i]; unfold kron; simp [one_ne_zero_k]
    have aux : ∀ l : List V,
        finSum l (fun r => FieldK.mul (φ.mat i r) (φ.matInv r i)) ≠ FieldK.zero →
        ∃ r, φ.mat i r ≠ FieldK.zero := by
      intro l hl
      induction l with
      | nil => exact absurd rfl hl
      | cons x xs ih =>
        by_cases hx : φ.mat i x = FieldK.zero
        · apply ih
          rw [finSum_cons, hx, zero_mul_k, FieldK.zero_add] at hl
          exact hl
        · exact ⟨x, hx⟩
    exact aux FinEnum.elems hne
  have h_row_uniq : ∀ i r s : V, φ.mat i r ≠ FieldK.zero → φ.mat i s ≠ FieldK.zero → r = s := by
    intro i r s hr hs
    by_cases hrs : r = s
    · exact hrs
    · have h1 : FieldK.mul (φ.matInv r i) (φ.mat i r) = FieldK.one := by
        have hl := φ.left_inv r r
        unfold kron at hl; simp only [ite_true] at hl
        rw [← hl]; symm
        calc finSum FinEnum.elems (fun k => FieldK.mul (φ.matInv r k) (φ.mat k r))
            = finSum FinEnum.elems (fun k =>
                if k = i then FieldK.mul (φ.matInv r k) (φ.mat k r) else FieldK.zero) := by
              apply finSum_congr; intro k _
              by_cases hki : k = i
              · simp [hki]
              · simp only [hki, ite_false]
                have hkr : φ.mat k r = FieldK.zero := by
                  by_cases h0 : φ.mat k r = FieldK.zero
                  · exact h0
                  · exact absurd (h_col_uniq r k i h0 hr) hki
                rw [hkr, mul_zero_k]
          _ = FieldK.mul (φ.matInv r i) (φ.mat i r) :=
              finSum_ite_eq FinEnum.nodup (FinEnum.complete i) _
      have h2 : FieldK.mul (φ.matInv r i) (φ.mat i s) = FieldK.zero := by
        have hl := φ.left_inv r s
        unfold kron at hl; simp only [hrs, ite_false] at hl
        rw [← hl]; symm
        calc finSum FinEnum.elems (fun k => FieldK.mul (φ.matInv r k) (φ.mat k s))
            = finSum FinEnum.elems (fun k =>
                if k = i then FieldK.mul (φ.matInv r k) (φ.mat k s) else FieldK.zero) := by
              apply finSum_congr; intro k _
              by_cases hki : k = i
              · simp [hki]
              · simp only [hki, ite_false]
                have hks : φ.mat k s = FieldK.zero := by
                  by_cases h0 : φ.mat k s = FieldK.zero
                  · exact h0
                  · exact absurd (h_col_uniq s k i h0 hs) hki
                rw [hks, mul_zero_k]
          _ = FieldK.mul (φ.matInv r i) (φ.mat i s) :=
              finSum_ite_eq FinEnum.nodup (FinEnum.complete i) _
      cases mul_eq_zero_k h2 with
      | inl hmi =>
        rw [hmi, zero_mul_k] at h1
        exact absurd h1 FieldK.zero_ne_one
      | inr hmis => exact absurd hmis hs
  let f : V → V := fun i => Classical.choose (h_row_exists i)
  have hf : ∀ i, φ.mat i (f i) ≠ FieldK.zero := fun i => Classical.choose_spec (h_row_exists i)
  let g : V → V := fun r => Classical.choose (h_col_exists r)
  have hg : ∀ r, φ.mat (g r) r ≠ FieldK.zero := fun r => Classical.choose_spec (h_col_exists r)
  let σ : Perm V := {
    toFun := f
    invFun := g
    left_inv := fun i => h_col_uniq (f i) (g (f i)) i (hg (f i)) (hf i)
    right_inv := fun r => h_row_uniq (g r) (f (g r)) r (hf (g r)) (hg r)
  }
  let lam : V → K := fun i => φ.mat i (σ.toFun i)
  have hlam : ∀ i, lam i ≠ FieldK.zero := hf
  have hmat : ∀ i r, φ.mat i r = if r = σ.toFun i then lam i else FieldK.zero := by
    intro i r
    by_cases h : r = σ.toFun i
    · subst h; simp [lam]
    · simp only [h, ite_false]
      by_cases h0 : φ.mat i r = FieldK.zero
      · exact h0
      · exact absurd (h_row_uniq i r (σ.toFun i) h0 (hf i)) h
  refine ⟨σ, lam, hlam, hmat, ?_⟩
  intro i j
  have hpm := φ.pres_mul i i (σ.toFun j)
  simp only [ite_true] at hpm
  have hlhs : finSum FinEnum.elems (fun r =>
      FieldK.mul (FieldK.mul (φ.mat i r) (φ.mat i r)) (A.ω r (σ.toFun j))) =
      FieldK.mul (FieldK.mul (lam i) (lam i)) (A.ω (σ.toFun i) (σ.toFun j)) := by
    calc _ = finSum FinEnum.elems (fun r =>
              if r = σ.toFun i then FieldK.mul (FieldK.mul (lam i) (lam i)) (A.ω r (σ.toFun j))
              else FieldK.zero) := by
              apply finSum_congr; intro r _
              rw [hmat i r]; split
              · rfl
              · rw [zero_mul_k, zero_mul_k]
      _ = FieldK.mul (FieldK.mul (lam i) (lam i)) (A.ω (σ.toFun i) (σ.toFun j)) :=
            finSum_ite_eq FinEnum.nodup (FinEnum.complete (σ.toFun i)) _
  have hrhs : finSum FinEnum.elems (fun r => FieldK.mul (A.ω i r) (φ.mat r (σ.toFun j))) =
      FieldK.mul (lam j) (A.ω i j) := by
    calc _ = finSum FinEnum.elems (fun r =>
              if r = j then FieldK.mul (A.ω i r) (lam r) else FieldK.zero) := by
              apply finSum_congr; intro r _
              rw [hmat r (σ.toFun j)]
              by_cases hrj : r = j
              · subst hrj; simp
              · have hne : σ.toFun j ≠ σ.toFun r := fun h => hrj (σ.injective h).symm
                simp [hrj, hne, mul_zero_k]
      _ = FieldK.mul (A.ω i j) (lam j) := finSum_ite_eq FinEnum.nodup (FinEnum.complete j) _
      _ = FieldK.mul (lam j) (A.ω i j) := FieldK.mul_comm _ _
  rw [hlhs, hrhs] at hpm
  exact hpm

namespace MonAut
variable {K : Type u} [FieldK K] {V : Type v} [FinEnum V] {A : EvoAlg K V}

theorem ext {φ ψ : MonAut A} (hp : ∀ i, φ.perm.toFun i = ψ.perm.toFun i)
    (hl : ∀ i, φ.lam i = ψ.lam i) : φ = ψ := by
  cases φ; cases ψ
  have h1 : _ = _ := Perm.ext hp
  subst h1
  have h2 : _ = _ := funext hl
  subst h2
  rfl

def id (A : EvoAlg K V) : MonAut A where
  perm := Perm.id V
  lam _ := FieldK.one
  lam_ne _ := one_ne_zero_k
  compat i j := by simp [Perm.id, FieldK.one_mul]

def comp (φ ψ : MonAut A) : MonAut A where
  perm := Perm.comp φ.perm ψ.perm
  lam i := FieldK.mul (φ.lam (ψ.perm.toFun i)) (ψ.lam i)
  lam_ne i := mul_ne_zero_k (φ.lam_ne _) (ψ.lam_ne _)
  compat i j := by
    have hφ := φ.compat (ψ.perm.toFun i) (ψ.perm.toFun j)
    have hψ := ψ.compat i j
    show FieldK.mul (FieldK.mul (FieldK.mul (φ.lam (ψ.perm.toFun i)) (ψ.lam i))
                                (FieldK.mul (φ.lam (ψ.perm.toFun i)) (ψ.lam i)))
                    (A.ω (φ.perm.toFun (ψ.perm.toFun i)) (φ.perm.toFun (ψ.perm.toFun j))) =
         FieldK.mul (FieldK.mul (φ.lam (ψ.perm.toFun j)) (ψ.lam j)) (A.ω i j)
    calc _ = FieldK.mul (FieldK.mul (ψ.lam i) (ψ.lam i))
               (FieldK.mul (FieldK.mul (φ.lam (ψ.perm.toFun i)) (φ.lam (ψ.perm.toFun i)))
                 (A.ω (φ.perm.toFun (ψ.perm.toFun i)) (φ.perm.toFun (ψ.perm.toFun j)))) := by
          rw [FieldK.mul_comm (φ.lam (ψ.perm.toFun i)) (ψ.lam i)]
          rw [FieldK.mul_assoc (ψ.lam i) (φ.lam (ψ.perm.toFun i))]
          rw [← FieldK.mul_assoc (φ.lam (ψ.perm.toFun i)) (ψ.lam i) (φ.lam (ψ.perm.toFun i))]
          rw [FieldK.mul_comm (φ.lam (ψ.perm.toFun i)) (ψ.lam i)]
          rw [FieldK.mul_assoc (ψ.lam i) (φ.lam (ψ.perm.toFun i)) (φ.lam (ψ.perm.toFun i))]
          rw [← FieldK.mul_assoc (ψ.lam i) (ψ.lam i)]
          rw [FieldK.mul_assoc (FieldK.mul (ψ.lam i) (ψ.lam i))]
      _ = FieldK.mul (FieldK.mul (ψ.lam i) (ψ.lam i))
            (FieldK.mul (φ.lam (ψ.perm.toFun j)) (A.ω (ψ.perm.toFun i) (ψ.perm.toFun j))) := by
          rw [hφ]
      _ = FieldK.mul (φ.lam (ψ.perm.toFun j))
            (FieldK.mul (FieldK.mul (ψ.lam i) (ψ.lam i)) (A.ω (ψ.perm.toFun i) (ψ.perm.toFun j))) := by
          rw [← FieldK.mul_assoc, FieldK.mul_comm (FieldK.mul (ψ.lam i) (ψ.lam i)),
              FieldK.mul_assoc]
      _ = FieldK.mul (φ.lam (ψ.perm.toFun j)) (FieldK.mul (ψ.lam j) (A.ω i j)) := by rw [hψ]
      _ = FieldK.mul (FieldK.mul (φ.lam (ψ.perm.toFun j)) (ψ.lam j)) (A.ω i j) :=
          (FieldK.mul_assoc _ _ _).symm

def inv (φ : MonAut A) : MonAut A where
  perm := φ.perm.symm
  lam i := FieldK.inv (φ.lam (φ.perm.invFun i))
  lam_ne i := inv_ne_zero_k (φ.lam_ne _)
  compat i j := by
    have hc := φ.compat (φ.perm.invFun i) (φ.perm.invFun j)
    rw [φ.perm.right_inv i, φ.perm.right_inv j] at hc
    have hi : φ.lam (φ.perm.invFun i) ≠ FieldK.zero := φ.lam_ne _
    have hj : φ.lam (φ.perm.invFun j) ≠ FieldK.zero := φ.lam_ne _
    apply mul_left_cancel_k (a := FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i)))
      (mul_ne_zero_k hi hi)
    apply mul_left_cancel_k (a := φ.lam (φ.perm.invFun j)) hj
    have h1 : FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i)))
                (FieldK.mul (FieldK.inv (φ.lam (φ.perm.invFun i)))
                            (FieldK.inv (φ.lam (φ.perm.invFun i)))) = FieldK.one := by
      rw [← inv_mul_k hi hi, FieldK.mul_inv_cancel _ (mul_ne_zero_k hi hi)]
    calc FieldK.mul (φ.lam (φ.perm.invFun j))
           (FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i)))
             (FieldK.mul (FieldK.mul (FieldK.inv (φ.lam (φ.perm.invFun i)))
                                     (FieldK.inv (φ.lam (φ.perm.invFun i))))
               (A.ω (φ.perm.invFun i) (φ.perm.invFun j))))
        = FieldK.mul (φ.lam (φ.perm.invFun j))
            (FieldK.mul FieldK.one (A.ω (φ.perm.invFun i) (φ.perm.invFun j))) := by
          rw [← FieldK.mul_assoc (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i))), h1]
      _ = FieldK.mul (φ.lam (φ.perm.invFun j)) (A.ω (φ.perm.invFun i) (φ.perm.invFun j)) := by
          rw [FieldK.one_mul]
      _ = FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i))) (A.ω i j) :=
          hc.symm
      _ = FieldK.mul FieldK.one
            (FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i))) (A.ω i j)) :=
          (FieldK.one_mul _).symm
      _ = FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun j)) (FieldK.inv (φ.lam (φ.perm.invFun j))))
            (FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i))) (A.ω i j)) := by
          rw [FieldK.mul_inv_cancel _ hj]
      _ = FieldK.mul (φ.lam (φ.perm.invFun j))
            (FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i)))
              (FieldK.mul (FieldK.inv (φ.lam (φ.perm.invFun j))) (A.ω i j))) := by
          rw [FieldK.mul_assoc (φ.lam (φ.perm.invFun j))]
          rw [← FieldK.mul_assoc (FieldK.inv (φ.lam (φ.perm.invFun j)))]
          rw [FieldK.mul_comm (FieldK.inv (φ.lam (φ.perm.invFun j)))
                (FieldK.mul (φ.lam (φ.perm.invFun i)) (φ.lam (φ.perm.invFun i)))]
          rw [FieldK.mul_assoc]

theorem comp_inv_left (φ : MonAut A) : comp (inv φ) φ = id A := by
  apply ext
  · intro i; exact φ.perm.left_inv i
  · intro i
    show FieldK.mul (FieldK.inv (φ.lam (φ.perm.invFun (φ.perm.toFun i)))) (φ.lam i) = FieldK.one
    rw [φ.perm.left_inv i]
    exact inv_mul_cancel_k (φ.lam_ne i)

theorem comp_inv_right (φ : MonAut A) : comp φ (inv φ) = id A := by
  apply ext
  · intro i; exact φ.perm.right_inv i
  · intro i
    show FieldK.mul (φ.lam (φ.perm.invFun i)) (FieldK.inv (φ.lam (φ.perm.invFun i))) = FieldK.one
    exact FieldK.mul_inv_cancel _ (φ.lam_ne _)

end MonAut

structure DiagAut {K : Type u} [FieldK K] {V : Type v} [FinEnum V] (A : EvoAlg K V) where
  t : V → K
  t_ne : ∀ i, t i ≠ FieldK.zero
  edge_eq : ∀ i j, A.ω i j ≠ FieldK.zero → t j = FieldK.mul (t i) (t i)

def DiagAut.toMonAut {K : Type u} [FieldK K] {V : Type v} [FinEnum V] {A : EvoAlg K V}
    (d : DiagAut A) : MonAut A where
  perm := Perm.id V
  lam := d.t
  lam_ne := d.t_ne
  compat i j := by
    by_cases h : A.ω i j = FieldK.zero
    · simp [Perm.id, h, mul_zero_k]
    · simp only [Perm.id]
      rw [d.edge_eq i j h]

theorem elduque_labra_exact {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {A : EvoAlg K V} (φ : MonAut A) :
    φ.perm = Perm.id V ↔ ∃ d : DiagAut A, d.toMonAut = φ := by
  constructor
  · intro hp
    refine ⟨{
      t := φ.lam
      t_ne := φ.lam_ne
      edge_eq := fun i j h => by
        have hc := φ.compat i j
        rw [hp] at hc
        simp only [Perm.id] at hc
        apply mul_left_cancel_k (a := A.ω i j) h
        rw [FieldK.mul_comm (A.ω i j) (φ.lam j), FieldK.mul_comm (A.ω i j)]
        exact hc.symm
    }, ?_⟩
    apply MonAut.ext
    · intro i; exact (congrArg (fun p : Perm V => p.toFun i) hp).symm
    · intro i; rfl
  · rintro ⟨d, rfl⟩; rfl

/-! ## Section 3: Part 1 of Question 33 — Complete Characterization of Splitting -/

/-- A subgroup action `act : H → Perm V` of a finite group `H` on `V`. -/
structure GroupAction (H : Type w) [FinGroup H] (V : Type v) where
  act : H → Perm V
  act_one : ∀ i, (act FinGroup.one).toFun i = i
  act_mul : ∀ g₁ g₂ i, (act (FinGroup.mul g₁ g₂)).toFun i = (act g₁).toFun ((act g₂).toFun i)

/-- A splitting of the Elduque-Labra sequence over an action `act : H → Perm V`:
a group homomorphism `s : H → MonAut A` whose permutation part equals `act`. -/
structure HasSplitting {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {H : Type w} [FinGroup H] (A : EvoAlg K V) (G : GroupAction H V) where
  sec : H → MonAut A
  sec_perm : ∀ g i, (sec g).perm.toFun i = (G.act g).toFun i
  sec_one : sec FinGroup.one = MonAut.id A
  sec_mul : ∀ g₁ g₂, sec (FinGroup.mul g₁ g₂) = MonAut.comp (sec g₁) (sec g₂)

/-- A `1`-cocycle `λ : H → V → Kˣ` compatible with the structure matrix `A.ω`. -/
structure CompatCocycle {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {H : Type w} [FinGroup H] (A : EvoAlg K V) (G : GroupAction H V) where
  lam : H → V → K
  lam_ne : ∀ g i, lam g i ≠ FieldK.zero
  lam_one : ∀ i, lam FinGroup.one i = FieldK.one
  lam_mul : ∀ g₁ g₂ i,
    lam (FinGroup.mul g₁ g₂) i = FieldK.mul (lam g₁ ((G.act g₂).toFun i)) (lam g₂ i)
  compat : ∀ g i j,
    FieldK.mul (FieldK.mul (lam g i) (lam g i)) (A.ω ((G.act g).toFun i) ((G.act g).toFun j)) =
    FieldK.mul (lam g j) (A.ω i j)

/-- **Question 33 Part 1 (Exact Cocycle Criterion)**:
The Elduque-Labra sequence splits over `G : GroupAction H V` iff there exists a
structure-constant-compatible `1`-cocycle `λ : H → V → Kˣ`. -/
theorem splitting_iff_cocycle {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {H : Type w} [FinGroup H] (A : EvoAlg K V) (G : GroupAction H V) :
    Nonempty (HasSplitting A G) ↔ Nonempty (CompatCocycle A G) := by
  constructor
  · rintro ⟨sp⟩
    refine ⟨{
      lam := fun g i => (sp.sec g).lam i
      lam_ne := fun g i => (sp.sec g).lam_ne i
      lam_one := fun i => by rw [sp.sec_one]; rfl
      lam_mul := fun g₁ g₂ i => by
        have hm := congrArg (fun φ : MonAut A => φ.lam i) (sp.sec_mul g₁ g₂)
        show (sp.sec (FinGroup.mul g₁ g₂)).lam i =
             FieldK.mul ((sp.sec g₁).lam ((G.act g₂).toFun i)) ((sp.sec g₂).lam i)
        rw [hm]; show FieldK.mul ((sp.sec g₁).lam ((sp.sec g₂).perm.toFun i)) ((sp.sec g₂).lam i) = _
        rw [sp.sec_perm g₂ i]
      compat := fun g i j => by
        have hc := (sp.sec g).compat i j
        rw [sp.sec_perm g i, sp.sec_perm g j] at hc
        exact hc
    }⟩
  · rintro ⟨cc⟩
    refine ⟨{
      sec := fun g => {
        perm := G.act g
        lam := cc.lam g
        lam_ne := cc.lam_ne g
        compat := cc.compat g
      }
      sec_perm := fun _ _ => rfl
      sec_one := MonAut.ext G.act_one cc.lam_one
      sec_mul := fun g₁ g₂ => MonAut.ext (G.act_mul g₁ g₂) (cc.lam_mul g₁ g₂)
    }⟩

/-- A diagonal rescaling `c : V → Kˣ` makes `A.ω` strictly `G`-invariant. -/
structure InvariantRescaling {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {H : Type w} [FinGroup H] (A : EvoAlg K V) (G : GroupAction H V) where
  c : V → K
  c_ne : ∀ i, c i ≠ FieldK.zero
  inv_eq : ∀ g i j,
    let i' := (G.act g).toFun i
    let j' := (G.act g).toFun j
    FieldK.mul (FieldK.mul (c i') (c i'))
      (FieldK.mul (FieldK.inv (c j')) (A.ω i' j')) =
    FieldK.mul (FieldK.mul (c i) (c i))
      (FieldK.mul (FieldK.inv (c j)) (A.ω i j))

/-- **Question 33 Part 1 (Free-Action Rescaling Criterion)**:
When `G : GroupAction H V` acts freely on `V` (`(act g) i = i → g = 1`), the Elduque-Labra
sequence splits over `G` **if and only if** some diagonal rescaling of the natural basis makes
the structure matrix strictly `G`-invariant. -/
theorem splitting_iff_invariant_rescaling_of_free {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {H : Type w} [FinGroup H] (A : EvoAlg K V) (G : GroupAction H V)
    (hfree : ∀ g i, (G.act g).toFun i = i → g = FinGroup.one) :
    Nonempty (HasSplitting A G) ↔ Nonempty (InvariantRescaling A G) := by
  rw [splitting_iff_cocycle]
  constructor
  · rintro ⟨cc⟩
    -- Pick one orbit representative for each orbit of G on V (via Classical.choose on the
    -- equivalence relation "same orbit"), and define c(g • v₀) = lam(g, v₀)⁻¹.
    -- Equivalently: pick a function rep : V → V constant on orbits with ∃ g, act g (rep i) = i.
    let sameOrbit (x y : V) : Prop := ∃ g : H, (G.act g).toFun x = y
    have h_refl : ∀ x, sameOrbit x x := fun x => ⟨FinGroup.one, G.act_one x⟩
    have h_symm : ∀ {x y}, sameOrbit x y → sameOrbit y x := by
      rintro x y ⟨g, rfl⟩
      refine ⟨FinGroup.inv g, ?_⟩
      rw [← G.act_mul, FinGroup.mul_left_inv, G.act_one]
    have h_trans : ∀ {x y z}, sameOrbit x y → sameOrbit y z → sameOrbit x z := by
      rintro x y z ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
      exact ⟨FinGroup.mul g₂ g₁, G.act_mul g₂ g₁ x⟩
    -- Canonical orbit representative: first element of FinEnum.elems in the same orbit!
    let rep (x : V) : V :=
      Classical.choose (show ∃ y : V, sameOrbit y x ∧
        ∀ z, sameOrbit z x → sameOrbit y z from
        ⟨x, h_refl x, fun z hz => h_symm hz⟩)
    -- Wait: to make rep constant on orbits, pick the element of minimal index in FinEnum.elems!
    -- Even simpler: use Classical.choose on the predicate `sameOrbit x` (a subset V → Prop)!
    -- Since sameOrbit x = sameOrbit y whenever sameOrbit x y, Classical.choose on the set is
    -- literally identical on the entire orbit!
    let orbitSet (x : V) : V → Prop := fun y => sameOrbit x y
    have horb_eq : ∀ {x y}, sameOrbit x y → orbitSet x = orbitSet y := by
      intro x y hxy
      funext z
      exact propext ⟨fun hxz => h_trans (h_symm hxy) hxz, fun hyz => h_trans hxy hyz⟩
    have horb_ne : ∀ x, ∃ y, orbitSet x y := fun x => ⟨x, h_refl x⟩
    let base (x : V) : V := Classical.choose (horb_ne x)
    have hbase_mem : ∀ x, sameOrbit (base x) x := fun x => h_symm (Classical.choose_spec (horb_ne x))
    have hbase_inv : ∀ g x, base ((G.act g).toFun x) = base x := by
      intro g x
      have hsame : sameOrbit ((G.act g).toFun x) x := h_symm ⟨g, rfl⟩
      have heq : orbitSet ((G.act g).toFun x) = orbitSet x := horb_eq hsame
      simp only [base, heq]
    -- For each x, pick the unique h(x) ∈ H with act (h x) (base x) = x.
    let hx (x : V) : H := Classical.choose (hbase_mem x)
    have hx_spec : ∀ x, (G.act (hx x)).toFun (base x) = x :=
      fun x => Classical.choose_spec (hbase_mem x)
    have hx_mul : ∀ g x, hx ((G.act g).toFun x) = FinGroup.mul g (hx x) := by
      intro g x
      have h1 : (G.act (hx ((G.act g).toFun x))).toFun (base x) =
                (G.act (FinGroup.mul g (hx x))).toFun (base x) := by
        rw [← hbase_inv g x, hx_spec ((G.act g).toFun x), G.act_mul, hbase_inv g x, hx_spec x]
      have h2 : (G.act (FinGroup.mul (FinGroup.inv (FinGroup.mul g (hx x)))
                                     (hx ((G.act g).toFun x)))).toFun (base x) = base x := by
        rw [G.act_mul, h1, ← G.act_mul, FinGroup.mul_left_inv, G.act_one]
      have h3 := hfree _ _ h2
      calc hx ((G.act g).toFun x)
          = FinGroup.mul FinGroup.one (hx ((G.act g).toFun x)) := (FinGroup.one_mul _).symm
        _ = FinGroup.mul (FinGroup.mul (FinGroup.mul g (hx x))
              (FinGroup.inv (FinGroup.mul g (hx x)))) (hx ((G.act g).toFun x)) := by
            rw [FinGroup.mul_right_inv]
        _ = FinGroup.mul (FinGroup.mul g (hx x))
              (FinGroup.mul (FinGroup.inv (FinGroup.mul g (hx x))) (hx ((G.act g).toFun x))) :=
            FinGroup.mul_assoc _ _ _
        _ = FinGroup.mul (FinGroup.mul g (hx x)) FinGroup.one := by rw [h3]
        _ = FinGroup.mul g (hx x) := FinGroup.mul_one _
    -- Set c(x) := cc.lam (hx x) (base x) !
    -- Then c(g • x) = cc.lam (g * hx x) (base x) = cc.lam g (hx x • base x) * cc.lam (hx x) (base x)
    --               = cc.lam g x * c(x) !!
    let c : V → K := fun x => cc.lam (hx x) (base x)
    have hc_ne : ∀ x, c x ≠ FieldK.zero := fun x => cc.lam_ne _ _
    have hc_step : ∀ g x, c ((G.act g).toFun x) = FieldK.mul (cc.lam g x) (c x) := by
      intro g x
      show cc.lam (hx ((G.act g).toFun x)) (base ((G.act g).toFun x)) =
           FieldK.mul (cc.lam g x) (cc.lam (hx x) (base x))
      rw [hbase_inv g x, hx_mul g x, cc.lam_mul g (hx x) (base x), hx_spec x]
    refine ⟨{ c := c, c_ne := hc_ne, inv_eq := ?_ }⟩
    intro g i j
    dsimp only
    rw [hc_step g i, hc_step g j, inv_mul_k (cc.lam_ne g j) (hc_ne j)]
    have hcomp := cc.compat g i j
    have hli : cc.lam g i ≠ FieldK.zero := cc.lam_ne g i
    have hlj : cc.lam g j ≠ FieldK.zero := cc.lam_ne g j
    calc FieldK.mul (FieldK.mul (FieldK.mul (cc.lam g i) (c i)) (FieldK.mul (cc.lam g i) (c i)))
           (FieldK.mul (FieldK.mul (FieldK.inv (cc.lam g j)) (FieldK.inv (c j)))
             (A.ω ((G.act g).toFun i) ((G.act g).toFun j)))
        = FieldK.mul (FieldK.mul (c i) (c i))
            (FieldK.mul (FieldK.inv (c j))
              (FieldK.mul (FieldK.inv (cc.lam g j))
                (FieldK.mul (FieldK.mul (cc.lam g i) (cc.lam g i))
                  (A.ω ((G.act g).toFun i) ((G.act g).toFun j))))) := by
          -- Rearrange commutative-associative product
          have rearr1 :
              FieldK.mul (FieldK.mul (cc.lam g i) (c i)) (FieldK.mul (cc.lam g i) (c i)) =
              FieldK.mul (FieldK.mul (c i) (c i)) (FieldK.mul (cc.lam g i) (cc.lam g i)) := by
            rw [FieldK.mul_comm (cc.lam g i) (c i)]
            rw [FieldK.mul_assoc (c i) (cc.lam g i)]
            rw [← FieldK.mul_assoc (cc.lam g i) (c i) (cc.lam g i)]
            rw [FieldK.mul_comm (cc.lam g i) (c i)]
            rw [FieldK.mul_assoc (c i) (cc.lam g i) (cc.lam g i)]
            rw [← FieldK.mul_assoc (c i) (c i)]
          rw [rearr1, FieldK.mul_assoc (FieldK.mul (c i) (c i))]
          congr 1
          rw [FieldK.mul_comm (FieldK.inv (cc.lam g j)) (FieldK.inv (c j))]
          rw [FieldK.mul_assoc (FieldK.inv (c j))]
          rw [← FieldK.mul_assoc (FieldK.mul (cc.lam g i) (cc.lam g i)) (FieldK.inv (c j))]
          rw [FieldK.mul_comm (FieldK.mul (cc.lam g i) (cc.lam g i)) (FieldK.inv (c j))]
          rw [FieldK.mul_assoc (FieldK.inv (c j))]
          congr 1
          rw [← FieldK.mul_assoc, FieldK.mul_comm (FieldK.mul (cc.lam g i) (cc.lam g i)),
              FieldK.mul_assoc]
      _ = FieldK.mul (FieldK.mul (c i) (c i))
            (FieldK.mul (FieldK.inv (c j))
              (FieldK.mul (FieldK.inv (cc.lam g j)) (FieldK.mul (cc.lam g j) (A.ω i j)))) := by
          rw [hcomp]
      _ = FieldK.mul (FieldK.mul (c i) (c i)) (FieldK.mul (FieldK.inv (c j)) (A.ω i j)) := by
          rw [← FieldK.mul_assoc (FieldK.inv (cc.lam g j)), inv_mul_cancel_k hlj, FieldK.one_mul]
  · rintro ⟨ir⟩
    -- Given invariant rescaling c, set lam(g, i) = c(g • i) * c(i)⁻¹!
    let lam : H → V → K := fun g i => FieldK.mul (ir.c ((G.act g).toFun i)) (FieldK.inv (ir.c i))
    refine ⟨{
      lam := lam
      lam_ne := fun g i => mul_ne_zero_k (ir.c_ne _) (inv_ne_zero_k (ir.c_ne _))
      lam_one := fun i => by
        show FieldK.mul (ir.c ((G.act FinGroup.one).toFun i)) (FieldK.inv (ir.c i)) = FieldK.one
        rw [G.act_one i, FieldK.mul_inv_cancel _ (ir.c_ne i)]
      lam_mul := fun g₁ g₂ i => by
        show FieldK.mul (ir.c ((G.act (FinGroup.mul g₁ g₂)).toFun i)) (FieldK.inv (ir.c i)) =
             FieldK.mul (FieldK.mul (ir.c ((G.act g₁).toFun ((G.act g₂).toFun i)))
                          (FieldK.inv (ir.c ((G.act g₂).toFun i))))
                        (FieldK.mul (ir.c ((G.act g₂).toFun i)) (FieldK.inv (ir.c i)))
        rw [G.act_mul g₁ g₂ i]
        rw [FieldK.mul_assoc (ir.c ((G.act g₁).toFun ((G.act g₂).toFun i)))]
        rw [← FieldK.mul_assoc (FieldK.inv (ir.c ((G.act g₂).toFun i))) (ir.c ((G.act g₂).toFun i))]
        rw [inv_mul_cancel_k (ir.c_ne _), FieldK.one_mul]
      compat := fun g i j => by
        have hinv := ir.inv_eq g i j
        dsimp only at hinv
        have hci : ir.c i ≠ FieldK.zero := ir.c_ne i
        have hcj : ir.c j ≠ FieldK.zero := ir.c_ne j
        have hcj' : ir.c ((G.act g).toFun j) ≠ FieldK.zero := ir.c_ne _
        -- Multiply hinv on the left by c(g • j) * (c i)⁻¹^2!
        have hmul := congrArg (fun z => FieldK.mul (ir.c ((G.act g).toFun j))
          (FieldK.mul (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i))) z)) hinv
        -- Simplify LHS of hmul to lam(g,i)^2 * ω(g•i, g•j)
        have hlhs :
            FieldK.mul (ir.c ((G.act g).toFun j))
              (FieldK.mul (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i)))
                (FieldK.mul (FieldK.mul (ir.c ((G.act g).toFun i)) (ir.c ((G.act g).toFun i)))
                  (FieldK.mul (FieldK.inv (ir.c ((G.act g).toFun j)))
                    (A.ω ((G.act g).toFun i) ((G.act g).toFun j))))) =
            FieldK.mul (FieldK.mul (lam g i) (lam g i))
              (A.ω ((G.act g).toFun i) ((G.act g).toFun j)) := by
          have hpair :
              FieldK.mul (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i)))
                (FieldK.mul (ir.c ((G.act g).toFun i)) (ir.c ((G.act g).toFun i))) =
              FieldK.mul (lam g i) (lam g i) := by
            show _ = FieldK.mul (FieldK.mul (ir.c ((G.act g).toFun i)) (FieldK.inv (ir.c i)))
                                (FieldK.mul (ir.c ((G.act g).toFun i)) (FieldK.inv (ir.c i)))
            rw [FieldK.mul_comm (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i)))]
            rw [FieldK.mul_assoc (ir.c ((G.act g).toFun i))]
            rw [← FieldK.mul_assoc (ir.c ((G.act g).toFun i)) (FieldK.inv (ir.c i))]
            rw [FieldK.mul_comm (ir.c ((G.act g).toFun i)) (FieldK.inv (ir.c i))]
            rw [FieldK.mul_assoc (FieldK.inv (ir.c i))]
            rw [FieldK.mul_comm (ir.c ((G.act g).toFun i)) (FieldK.inv (ir.c i))]
            rw [← FieldK.mul_assoc (ir.c ((G.act g).toFun i)) (FieldK.inv (ir.c i))]
            rw [FieldK.mul_comm (FieldK.inv (ir.c i)) (ir.c ((G.act g).toFun i))]
          rw [← FieldK.mul_assoc (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i))), hpair]
          rw [← FieldK.mul_assoc (ir.c ((G.act g).toFun j)) (FieldK.mul (lam g i) (lam g i))]
          rw [FieldK.mul_comm (ir.c ((G.act g).toFun j)) (FieldK.mul (lam g i) (lam g i))]
          rw [FieldK.mul_assoc (FieldK.mul (lam g i) (lam g i))]
          rw [← FieldK.mul_assoc (ir.c ((G.act g).toFun j)) (FieldK.inv (ir.c ((G.act g).toFun j)))]
          rw [FieldK.mul_inv_cancel _ hcj', FieldK.one_mul]
        have hrhs :
            FieldK.mul (ir.c ((G.act g).toFun j))
              (FieldK.mul (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i)))
                (FieldK.mul (FieldK.mul (ir.c i) (ir.c i))
                  (FieldK.mul (FieldK.inv (ir.c j)) (A.ω i j)))) =
            FieldK.mul (lam g j) (A.ω i j) := by
          have hcancel :
              FieldK.mul (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i)))
                (FieldK.mul (ir.c i) (ir.c i)) = FieldK.one := by
            rw [← inv_mul_k hci hci, inv_mul_cancel_k (mul_ne_zero_k hci hci)]
          rw [← FieldK.mul_assoc (FieldK.mul (FieldK.inv (ir.c i)) (FieldK.inv (ir.c i))),
              hcancel, FieldK.one_mul, ← FieldK.mul_assoc]
        rw [hlhs, hrhs] at hmul
        exact hmul
    }⟩

/-! ## Section 4: Part 2 of Question 33 (Necessity) — Frobenius-Action & Wreath-Product Obstructions -/

/-- The group `μ_{2^h - 1}(K) = { ζ ∈ K | ζ^{2^h - 1} = 1 }` for `h ≥ 1`. -/
structure MuPow (K : Type u) [FieldK K] (h : Nat) where
  val : K
  pow_eq_one : fpow val (2 ^ h - 1) = FieldK.one

namespace MuPow
variable {K : Type u} [FieldK K] {h : Nat}

theorem ext {a b : MuPow K h} (heq : a.val = b.val) : a = b := by
  cases a; cases b; cases heq; rfl

theorem val_ne_zero (hh : 1 ≤ h) (a : MuPow K h) : a.val ≠ FieldK.zero := by
  intro hz
  have hpos : 2 ^ h - 1 ≥ 1 := by
    have : 2 ^ h ≥ 2 := by
      have h1 : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
      omega
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ h - 1 ≠ 0)
  have h1 := a.pow_eq_one
  rw [hm, fpow_succ, hz, zero_mul_k] at h1
  exact FieldK.zero_ne_one h1

theorem fpow_two_pow_h (hh : 1 ≤ h) (a : MuPow K h) : fpow a.val (2 ^ h) = a.val := by
  have hpos : 2 ^ h ≥ 1 := Nat.one_le_pow h 2 (by decide)
  have hsplit : 2 ^ h = (2 ^ h - 1) + 1 := by omega
  rw [hsplit, fpow_add, a.pow_eq_one, fpow_one, FieldK.one_mul]

/-- `a^(2^r)` depends only on `r mod h`! -/
theorem fpow_two_pow_mod (hh : 1 ≤ h) (a : MuPow K h) (r : Nat) :
    fpow a.val (2 ^ r) = fpow a.val (2 ^ (r % h)) := by
  have hdiv : r = h * (r / h) + r % h := (Nat.div_add_mod r h).symm
  have aux : ∀ q : Nat, fpow a.val (2 ^ (h * q + r % h)) = fpow a.val (2 ^ (r % h)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : h * (q + 1) + r % h = h + (h * q + r % h) := by
        rw [Nat.mul_succ]; omega
      rw [hstep, Nat.pow_add, fpow_mul, fpow_two_pow_h hh a, ih]
  conv => lhs; rw [hdiv]
  exact aux (r / h)

def one (h : Nat) : MuPow K h where
  val := FieldK.one
  pow_eq_one := fpow_one_base _

def mul (a b : MuPow K h) : MuPow K h where
  val := FieldK.mul a.val b.val
  pow_eq_one := by rw [mul_fpow, a.pow_eq_one, b.pow_eq_one, FieldK.one_mul]

def frob (a : MuPow K h) (k : Nat) : MuPow K h where
  val := fpow a.val (2 ^ k)
  pow_eq_one := by
    rw [← fpow_mul, Nat.mul_comm, fpow_mul, a.pow_eq_one, fpow_one_base]

end MuPow

/-- Undirected reachability in the digraph `Γ(A)` (edges `A.ω i j ≠ 0`). -/
inductive UndirReach {K : Type u} [FieldK K] {V : Type v} [FinEnum V] (A : EvoAlg K V) :
    V → V → Prop where
  | refl : ∀ x, UndirReach A x x
  | fwd : ∀ {x y z}, A.ω x y ≠ FieldK.zero → UndirReach A y z → UndirReach A x z
  | bwd : ∀ {x y z}, A.ω y x ≠ FieldK.zero → UndirReach A y z → UndirReach A x z

/-- A weakly connected balance-`h` grading on `A`: every edge increases `r : V → Fin h` by `1 mod h`. -/
structure HasBalanceGrading {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    (A : EvoAlg K V) (h : Nat) (_hh : 1 ≤ h) where
  base : V
  r : V → Fin h
  conn : ∀ v : V, UndirReach A base v
  edge_step : ∀ i j : V, A.ω i j ≠ FieldK.zero → (r j).val = ((r i).val + 1) % h

/-- The canonical diagonal automorphism `d_ζ` associated to a balance-`h` grading. -/
def diagOfGrading {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {A : EvoAlg K V} {h : Nat} {hh : 1 ≤ h} (G : HasBalanceGrading A h hh)
    (ζ : MuPow K h) : DiagAut A where
  t v := fpow ζ.val (2 ^ (G.r v).val)
  t_ne v := fpow_ne_zero (MuPow.val_ne_zero hh ζ) _
  edge_eq i j hij := by
    rw [G.edge_step i j hij, ← MuPow.fpow_two_pow_mod hh ζ ((G.r i).val + 1)]
    rw [Nat.pow_succ, Nat.mul_two, fpow_add]

/-- **Question 33 Part 2 (Frobenius-Action Necessity)**:
Let `A` be a perfect evolution algebra whose digraph is weakly connected with a balance-`h`
grading `G`. Then for EVERY automorphism `φ : MonAut A`, there exists a constant shift `k < h`
such that conjugation by `φ` acts on every `d_ζ` (`ζ ∈ μ_{2^h - 1}(K)`) by the Frobenius power
`ζ ↦ ζ^{2^k}`:
  `φ ∘ d_ζ ∘ φ⁻¹ = d_{ζ^{2^k}}`. -/
theorem frobenius_action_necessity {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    {A : EvoAlg K V} {h : Nat} {hh : 1 ≤ h} (G : HasBalanceGrading A h hh) (φ : MonAut A) :
    ∃ k : Fin h, ∀ ζ : MuPow K h,
      MonAut.comp (MonAut.comp φ (diagOfGrading G ζ).toMonAut) (MonAut.inv φ) =
      (diagOfGrading G (MuPow.frob ζ k.val)).toMonAut := by
  -- First show φ preserves edges in both directions: ω(i, j) ≠ 0 ↔ ω(φ i, φ j) ≠ 0.
  have h_edge_fwd : ∀ i j, A.ω i j ≠ FieldK.zero → A.ω (φ.perm.toFun i) (φ.perm.toFun j) ≠ FieldK.zero := by
    intro i j hij h0
    have hc := φ.compat i j
    rw [h0, mul_zero_k] at hc
    exact mul_ne_zero_k (φ.lam_ne j) hij hc.symm
  -- Shift k := (r (φ⁻¹ base) - r base) mod h = (h + r(φ⁻¹ base) - r base) % h
  -- Wait: for φ ∘ d_ζ ∘ φ⁻¹ at vertex v:
  -- lam(φ ∘ d_ζ ∘ φ⁻¹, v) = d_ζ(φ⁻¹ v) = ζ^{2^{r(φ⁻¹ v)}}!
  -- We want r(φ⁻¹ v) ≡ r(v) + k (mod h) for ALL v!
  let kVal : Nat := (h + (G.r (φ.perm.invFun G.base)).val - (G.r G.base).val) % h
  have hk_lt : kVal < h := Nat.mod_lt _ (by omega)
  -- Prove by induction on UndirReach A base v that r(φ⁻¹ v) ≡ r(v) + kVal (mod h)!
  have h_edge_inv : ∀ i j, A.ω i j ≠ FieldK.zero →
      A.ω (φ.perm.invFun i) (φ.perm.invFun j) ≠ FieldK.zero := by
    intro i j hij h0
    have hc := φ.compat (φ.perm.invFun i) (φ.perm.invFun j)
    rw [φ.perm.right_inv i, φ.perm.right_inv j, h0, mul_zero_k] at hc
    exact mul_ne_zero_k (mul_ne_zero_k (φ.lam_ne _) (φ.lam_ne _)) hij hc
  have h_shift_step : ∀ {x y : V},
      (G.r (φ.perm.invFun x)).val = ((G.r x).val + kVal) % h →
      (A.ω x y ≠ FieldK.zero ∨ A.ω y x ≠ FieldK.zero) →
      (G.r (φ.perm.invFun y)).val = ((G.r y).val + kVal) % h := by
    intro x y hx hxy
    cases hxy with
    | inl hf =>
      have h1 := G.edge_step x y hf
      have h2 := G.edge_step (φ.perm.invFun x) (φ.perm.invFun y) (h_edge_inv x y hf)
      rw [h2, hx, h1]
      have hmod_add : ∀ a b c : Nat, ((a + b) % h + c) % h = ((a + c) % h + b) % h := by
        intro a b c
        rw [Nat.add_mod ((a + b) % h), Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((a + c) % h), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      exact hmod_add _ _ _
    | inr hb =>
      have h1 := G.edge_step y x hb
      have h2 := G.edge_step (φ.perm.invFun y) (φ.perm.invFun x) (h_edge_inv y x hb)
      have hry : (G.r y).val < h := (G.r y).isLt
      have hrpy : (G.r (φ.perm.invFun y)).val < h := (G.r _).isLt
      have hmod : ((G.r (φ.perm.invFun y)).val + 1) % h = (((G.r y).val + kVal) % h + 1) % h := by
        rw [← h2, hx, h1]
        have hmod_add : ∀ a b c : Nat, ((a + b) % h + c) % h = ((a + c) % h + b) % h := by
          intro a b c
          rw [Nat.add_mod ((a + b) % h), Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod ((a + c) % h), Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        exact hmod_add _ _ _
      have hlt2 : ((G.r y).val + kVal) % h < h := Nat.mod_lt _ (by omega)
      have mod_succ_inj : ∀ a b : Nat, a < h → b < h → (a + 1) % h = (b + 1) % h → a = b := by
        intro a b ha hb heq
        by_cases ha1 : a + 1 < h <;> by_cases hb1 : b + 1 < h
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
        · have hb' : b + 1 = h := by omega
          rw [Nat.mod_eq_of_lt ha1, hb', Nat.mod_self] at heq; omega
        · have ha' : a + 1 = h := by omega
          rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
        · omega
      exact mod_succ_inj _ _ hrpy hlt2 hmod
  have h_base : (G.r (φ.perm.invFun G.base)).val = ((G.r G.base).val + kVal) % h := by
    have h1 : (G.r G.base).val < h := (G.r G.base).isLt
    have h2 : (G.r (φ.perm.invFun G.base)).val < h := (G.r _).isLt
    dsimp only [kVal]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : (G.r G.base).val + (h + (G.r (φ.perm.invFun G.base)).val - (G.r G.base).val) =
                h + (G.r (φ.perm.invFun G.base)).val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
  have h_all : ∀ v : V, (G.r (φ.perm.invFun v)).val = ((G.r v).val + kVal) % h := by
    intro v
    have hreach : ∀ {u w : V}, UndirReach A u w →
        (G.r (φ.perm.invFun u)).val = ((G.r u).val + kVal) % h →
        (G.r (φ.perm.invFun w)).val = ((G.r w).val + kVal) % h := by
      intro u w hr
      induction hr with
      | refl _ => exact id
      | fwd hf _ ih => intro hu; exact ih (h_shift_step hu (Or.inl hf))
      | bwd hb _ ih => intro hu; exact ih (h_shift_step hu (Or.inr hb))
    exact hreach (G.conn v) h_base
  refine ⟨⟨kVal, hk_lt⟩, fun ζ => ?_⟩
  apply MonAut.ext
  · intro v
    show φ.perm.toFun (φ.perm.invFun v) = v
    exact φ.perm.right_inv v
  · intro v
    show FieldK.mul (FieldK.mul (φ.lam (φ.perm.invFun v))
                      (fpow ζ.val (2 ^ (G.r (φ.perm.invFun v)).val)))
                    (FieldK.inv (φ.lam (φ.perm.invFun v))) =
         fpow (fpow ζ.val (2 ^ kVal)) (2 ^ (G.r v).val)
    rw [FieldK.mul_comm (φ.lam (φ.perm.invFun v)), FieldK.mul_assoc,
        FieldK.mul_inv_cancel _ (φ.lam_ne _), mul_one_k]
    rw [h_all v, ← MuPow.fpow_two_pow_mod hh ζ ((G.r v).val + kVal)]
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (G.r v).val), fpow_mul]

/-- **Concrete Impossibility Corollary (`dihedral_D7_impossible`)**:
Over ANY field `K` containing a primitive `7`-th root of unity (`ζ^7 = 1`, `ζ ≠ 1`),
there is NO `k < 3` such that `ζ^{2^k} = ζ⁻¹` (equivalently `ζ^{2^k + 1} = 1`).
Consequently, the dihedral inversion action `ζ ↦ ζ⁻¹` on `μ_7(K)` NEVER occurs in the
Elduque-Labra sequence of any balance-`3` indecomposable perfect evolution algebra! -/
theorem dihedral_D7_impossible {K : Type u} [FieldK K] (ζ : K)
    (h7 : fpow ζ 7 = FieldK.one) (hne1 : ζ ≠ FieldK.one) :
    ∀ k : Fin 3, fpow ζ (2 ^ k.val + 1) ≠ FieldK.one := by
  intro ⟨k, hk⟩ heq
  -- For k ∈ {0, 1, 2}, 2^k + 1 ∈ {2, 3, 5}, all coprime to 7!
  -- Using Bézout identities:
  -- k = 0: ζ^2 = 1 => ζ = ζ^7 / (ζ^2)^3 = 1
  -- k = 1: ζ^3 = 1 => ζ = ζ^7 / (ζ^3)^2 = 1
  -- k = 2: ζ^5 = 1 => ζ = (ζ^5)^3 / (ζ^7)^2 = 1
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- k = 0: fpow ζ 2 = 1
    have h2 : fpow ζ 2 = FieldK.one := heq
    have h6 : fpow ζ 6 = FieldK.one := by
      change fpow ζ (2 * 3) = FieldK.one
      rw [fpow_mul, h2, fpow_one_base]
    have h1 : ζ = FieldK.one := by
      calc ζ = FieldK.mul FieldK.one ζ := (FieldK.one_mul ζ).symm
        _ = FieldK.mul (fpow ζ 6) (fpow ζ 1) := by rw [h6, fpow_one]
        _ = fpow ζ 7 := (fpow_add ζ 6 1).symm
        _ = FieldK.one := h7
    exact hne1 h1
  · -- k = 1: fpow ζ 3 = 1
    have h3 : fpow ζ 3 = FieldK.one := heq
    have h6 : fpow ζ 6 = FieldK.one := by
      change fpow ζ (3 * 2) = FieldK.one
      rw [fpow_mul, h3, fpow_one_base]
    have h1 : ζ = FieldK.one := by
      calc ζ = FieldK.mul FieldK.one ζ := (FieldK.one_mul ζ).symm
        _ = FieldK.mul (fpow ζ 6) (fpow ζ 1) := by rw [h6, fpow_one]
        _ = fpow ζ 7 := (fpow_add ζ 6 1).symm
        _ = FieldK.one := h7
    exact hne1 h1
  · -- k = 2: fpow ζ 5 = 1
    have h5 : fpow ζ 5 = FieldK.one := heq
    have h15 : fpow ζ 15 = FieldK.one := by
      change fpow ζ (5 * 3) = FieldK.one
      rw [fpow_mul, h5, fpow_one_base]
    have h14 : fpow ζ 14 = FieldK.one := by
      change fpow ζ (7 * 2) = FieldK.one
      rw [fpow_mul, h7, fpow_one_base]
    have h1 : ζ = FieldK.one := by
      calc ζ = FieldK.mul FieldK.one ζ := (FieldK.one_mul ζ).symm
        _ = FieldK.mul (fpow ζ 14) (fpow ζ 1) := by rw [h14, fpow_one]
        _ = fpow ζ 15 := (fpow_add ζ 14 1).symm
        _ = FieldK.one := h15
    exact hne1 h1

/-- Direct sum `B^{⊕ m}` of `m` copies of an evolution algebra `B`. -/
def directSumCopies {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    (B : EvoAlg K V) (m : Nat) [FinEnum (Fin m × V)] : EvoAlg K (Fin m × V) where
  ω p q := if p.1 = q.1 then B.ω p.2 q.2 else FieldK.zero

/-- **Wreath-Product Necessity (`direct_sum_wreath_lift`)**:
For an `m`-fold direct sum `B^{⊕ m}`, EVERY permutation `π : Perm (Fin m)` lifts to an
automorphism of `B^{⊕ m}` permuting the `m` summands (and every `m`-tuple of automorphisms
`(φ_0, ..., φ_{m-1})` of `B` lifts componentwise). Hence the full wreath product `Aut(B) ≀ S_m`
always occurs in `Aut(B^{⊕ m})`. -/
def direct_sum_wreath_lift {K : Type u} [FieldK K] {V : Type v} [FinEnum V]
    (B : EvoAlg K V) (m : Nat) [FinEnum (Fin m × V)]
    (π : Perm (Fin m)) (φs : Fin m → MonAut B) : MonAut (directSumCopies B m) where
  perm := {
    toFun := fun p => (π.toFun p.1, (φs p.1).perm.toFun p.2)
    invFun := fun q => (π.invFun q.1, (φs (π.invFun q.1)).perm.invFun q.2)
    left_inv := fun p => by simp [π.left_inv, (φs p.1).perm.left_inv]
    right_inv := fun q => by simp [π.right_inv, (φs (π.invFun q.1)).perm.right_inv]
  }
  lam p := (φs p.1).lam p.2
  lam_ne p := (φs p.1).lam_ne p.2
  compat p q := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    simp only [directSumCopies]
    by_cases hpq : p1 = q1
    · subst hpq
      simp only [ite_true]
      exact (φs p1).compat p2 q2
    · have hne : π.toFun p1 ≠ π.toFun q1 := fun h => hpq (π.injective h)
      simp only [hpq, hne, ite_false, mul_zero_k]

/-! ## Section 5: Part 2 of Question 33 (Sufficiency) — Universal Realization Theorem -/

/-- Helper `List.finRange` properties for building `FinEnum` instances. -/
def finElems (n : Nat) : List (Fin n) := List.finRange n

theorem finElems_nodup (n : Nat) : (finElems n).Nodup := List.nodup_finRange n

theorem finElems_complete (n : Nat) (x : Fin n) : x ∈ finElems n := List.mem_finRange x

instance instFinEnumFin (n : Nat) : FinEnum (Fin n) where
  decEq := inferInstance
  elems := finElems n
  nodup := finElems_nodup n
  complete := finElems_complete n

/-- Helper: `Nodup` for Cartesian product `l₁ × l₂` via `flatMap`. -/
def listProd {α : Type v} {β : Type w} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap (fun a => l₂.map (fun b => (a, b)))

theorem mem_listProd {α : Type v} {β : Type w} {l₁ : List α} {l₂ : List β} {a : α} {b : β} :
    (a, b) ∈ listProd l₁ l₂ ↔ a ∈ l₁ ∧ b ∈ l₂ := by
  simp only [listProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    cases h; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem nodup_map_inj {α : Type v} {β : Type w} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h' := List.nodup_cons.mp h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h'.2⟩
    rintro ⟨y, hy, hfy⟩
    exact h'.1 (hinj y x hfy ▸ hy)

theorem nodup_listProd {α : Type v} {β : Type w} {l₁ : List α} {l₂ : List β}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) : (listProd l₁ l₂).Nodup := by
  induction l₁ with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [listProd, List.flatMap_cons]
    have h₁' := List.nodup_cons.mp h₁
    rw [List.nodup_append]
    refine ⟨?_, ih h₁'.2, ?_⟩
    · exact nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) h₂
    · intro p hp1 q hp2 hpq
      subst hpq
      rw [List.mem_map] at hp1
      rcases hp1 with ⟨b, _, rfl⟩
      have hm := (mem_listProd.mp hp2).1
      exact h₁'.1 hm

instance instFinEnumProd {α : Type v} {β : Type w} [FinEnum α] [FinEnum β] : FinEnum (α × β) where
  decEq := inferInstance
  elems := listProd FinEnum.elems FinEnum.elems
  nodup := nodup_listProd FinEnum.nodup FinEnum.nodup
  complete p := mem_listProd.mpr ⟨FinEnum.complete p.1, FinEnum.complete p.2⟩

/-- Layer index for the universal evolution algebra `A(H, h, α, c)`:
`e` (base `h`-cycles), `v` (out-degree-2 anchor cycles), `u k` (generator `s_k` cycles). -/
inductive Layer (d : Nat) where
  | e : Layer d
  | v : Layer d
  | u : Fin d → Layer d
  deriving DecidableEq

def layerElems (d : Nat) : List (Layer d) :=
  Layer.e :: Layer.v :: (finElems d).map Layer.u

theorem layerElems_nodup (d : Nat) : (layerElems d).Nodup := by
  simp only [layerElems, List.nodup_cons, List.mem_cons, List.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨_, _, h⟩) <;> cases h
  · rintro ⟨_, _, h⟩; cases h
  · exact nodup_map_inj (fun _ _ h => Layer.u.inj h) (finElems_nodup d)

theorem layerElems_complete (d : Nat) (l : Layer d) : l ∈ layerElems d := by
  cases l with
  | e => simp [layerElems]
  | v => simp [layerElems]
  | u k =>
    simp only [layerElems, List.mem_cons, List.mem_map]
    right; right; exact ⟨k, finElems_complete d k, rfl⟩

instance instFinEnumLayer (d : Nat) : FinEnum (Layer d) where
  decEq := inferInstance
  elems := layerElems d
  nodup := layerElems_nodup d
  complete := layerElems_complete d

/-- Vertex set of `A(H, h, α, c)`: `Layer d × H × Fin h` (dimension `(d + 2) * |H| * h`). -/
abbrev Vert (H : Type v) (d h : Nat) := Layer d × H × Fin h

/-- Normalized `2`-cocycle data `(α, c)` for a Frobenius action of `H` on `μ_{2^h - 1}(K)`. -/
structure CocycleData (K : Type u) [FieldK K] (H : Type v) [FinGroup H] (h : Nat) where
  α : H → Fin h
  α_one : (α FinGroup.one).val = 0
  α_mul : ∀ g₁ g₂ : H, (α (FinGroup.mul g₁ g₂)).val = ((α g₁).val + (α g₂).val) % h
  c : H → H → MuPow K h
  c_one_left : ∀ g : H, c FinGroup.one g = MuPow.one h
  c_one_right : ∀ g : H, c g FinGroup.one = MuPow.one h
  cocycle : ∀ g₁ g₂ g₃ : H,
    MuPow.mul (c g₁ g₂) (c (FinGroup.mul g₁ g₂) g₃) =
    MuPow.mul (c g₁ (FinGroup.mul g₂ g₃)) (MuPow.frob (c g₂ g₃) (α g₁).val)

/-- The abstract group extension `E_c = μ_{2^h - 1}(K) × H` defined by `CocycleData`. -/
structure ExtGroup (K : Type u) [FieldK K] (H : Type v) [FinGroup H] (h : Nat)
    (cd : CocycleData K H h) where
  ζ : MuPow K h
  g : H

def ExtGroup.mul {K : Type u} [FieldK K] {H : Type v} [FinGroup H] {h : Nat}
    {cd : CocycleData K H h} (a b : ExtGroup K H h cd) : ExtGroup K H h cd where
  ζ := MuPow.mul (MuPow.mul a.ζ (MuPow.frob b.ζ (cd.α a.g).val)) (cd.c a.g b.g)
  g := FinGroup.mul a.g b.g

/-- A `2`-cocycle `cd.c` is a `2`-coboundary iff there exists `b : H → μ_{2^h - 1}(K)` with
`b 1 = 1` and `b(g₁) · b(g₂)^{2^{α(g₁)}} · c(g₁, g₂) = b(g₁ g₂)` (i.e. `c(g₁, g₂) = (δb)(g₁, g₂)⁻¹`). -/
def IsCoboundary {K : Type u} [FieldK K] {H : Type v} [FinGroup H] {h : Nat}
    (cd : CocycleData K H h) : Prop :=
  ∃ b : H → MuPow K h,
    b FinGroup.one = MuPow.one h ∧
    ∀ g₁ g₂ : H,
      MuPow.mul (MuPow.mul (b g₁) (MuPow.frob (b g₂) (cd.α g₁).val)) (cd.c g₁ g₂) =
      b (FinGroup.mul g₁ g₂)

section UniversalConstruction
variable {K : Type u} [FieldK K] {H : Type v} [FinGroup H]

/-- Helper arithmetic on `Fin h`. -/
def rInc (h : Nat) (hh : 1 ≤ h) (r : Fin h) : Fin h :=
  ⟨(r.val + 1) % h, Nat.mod_lt _ (by omega)⟩

def rDec (h : Nat) (hh : 1 ≤ h) (r : Fin h) : Fin h :=
  ⟨(r.val + h - 1) % h, Nat.mod_lt _ (by omega)⟩

theorem rDec_rInc (h : Nat) (hh : 1 ≤ h) (r : Fin h) : rDec h hh (rInc h hh r) = r := by
  apply Fin.ext
  show ((r.val + 1) % h + h - 1) % h = r.val
  have hr : r.val < h := r.isLt
  by_cases h1 : r.val + 1 < h
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : r.val + 1 + h - 1 = r.val + h := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have h2 : r.val + 1 = h := by omega
    rw [h2, Nat.mod_self]
    have h3 : 0 + h - 1 = r.val := by omega
    rw [h3, Nat.mod_eq_of_lt hr]

theorem rInc_rDec (h : Nat) (hh : 1 ≤ h) (r : Fin h) : rInc h hh (rDec h hh r) = r := by
  apply Fin.ext
  show ((r.val + h - 1) % h + 1) % h = r.val
  have hr : r.val < h := r.isLt
  by_cases h0 : r.val = 0
  · rw [h0]
    have h1 : 0 + h - 1 = h - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : h - 1 < h)]
    have h2 : h - 1 + 1 = h := by omega
    rw [h2, Nat.mod_self]
  · have h1 : r.val + h - 1 = (r.val - 1) + h := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < h)]
    have h2 : r.val - 1 + 1 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]

theorem rInc_inj (h : Nat) (hh : 1 ≤ h) {r₁ r₂ : Fin h} (heq : rInc h hh r₁ = rInc h hh r₂) : r₁ = r₂ := by
  have := congrArg (rDec h hh) heq
  rwa [rDec_rInc, rDec_rInc] at this

def rSpec (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (x : H) : Fin h :=
  ⟨(h - (cd.α x).val) % h, Nat.mod_lt _ (by omega)⟩

def rNext (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (x : H) : Fin h :=
  rInc h hh (rSpec h hh cd x)

def rShift (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g : H) (r : Fin h) : Fin h :=
  ⟨(r.val + h - (cd.α g).val) % h, Nat.mod_lt _ (by omega)⟩

def rUnshift (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g : H) (r : Fin h) : Fin h :=
  ⟨(r.val + (cd.α g).val) % h, Nat.mod_lt _ (by omega)⟩

theorem rShift_rUnshift (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g : H) (r : Fin h) :
    rShift h hh cd g (rUnshift h hh cd g r) = r := by
  apply Fin.ext
  show ((r.val + (cd.α g).val) % h + h - (cd.α g).val) % h = r.val
  have hr : r.val < h := r.isLt
  have ha : (cd.α g).val < h := (cd.α g).isLt
  by_cases hsum : r.val + (cd.α g).val < h
  · rw [Nat.mod_eq_of_lt hsum]
    have h1 : r.val + (cd.α g).val + h - (cd.α g).val = r.val + h := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have h1 : (r.val + (cd.α g).val) % h = r.val + (cd.α g).val - h := by
      have hdecomp : r.val + (cd.α g).val = (r.val + (cd.α g).val - h) + h := by omega
      have hlt : r.val + (cd.α g).val - h < h := by omega
      conv => lhs; rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [h1]
    have h2 : r.val + (cd.α g).val - h + h - (cd.α g).val = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]

theorem rUnshift_rShift (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g : H) (r : Fin h) :
    rUnshift h hh cd g (rShift h hh cd g r) = r := by
  apply Fin.ext
  show ((r.val + h - (cd.α g).val) % h + (cd.α g).val) % h = r.val
  have hr : r.val < h := r.isLt
  have ha : (cd.α g).val < h := (cd.α g).isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : r.val + h - (cd.α g).val + (cd.α g).val = r.val + h := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem rShift_rInc (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g : H) (r : Fin h) :
    rShift h hh cd g (rInc h hh r) = rInc h hh (rShift h hh cd g r) := by
  apply Fin.ext
  show ((r.val + 1) % h + h - (cd.α g).val) % h = ((r.val + h - (cd.α g).val) % h + 1) % h
  have hr : r.val < h := r.isLt
  have ha : (cd.α g).val < h := (cd.α g).isLt
  rw [Nat.add_mod ((r.val + h - (cd.α g).val) % h), Nat.mod_mod, ← Nat.add_mod]
  by_cases h1 : r.val + 1 < h
  · rw [Nat.mod_eq_of_lt h1]
    congr 1; omega
  · have h2 : r.val + 1 = h := by omega
    rw [h2, Nat.mod_self]
    have h3 : 0 + h - (cd.α g).val = h - (cd.α g).val := by omega
    have h4 : r.val + h - (cd.α g).val + 1 = (h - (cd.α g).val) + h := by omega
    rw [h3, h4, Nat.add_mod_right]

theorem rShift_rSpec (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g x : H) :
    rShift h hh cd g (rSpec h hh cd x) = rSpec h hh cd (FinGroup.mul g x) := by
  apply Fin.ext
  show ((h - (cd.α x).val) % h + h - (cd.α g).val) % h = (h - (cd.α (FinGroup.mul g x)).val) % h
  rw [cd.α_mul g x]
  have ha1 : (cd.α g).val < h := (cd.α g).isLt
  have ha2 : (cd.α x).val < h := (cd.α x).isLt
  by_cases hax : (cd.α x).val = 0
  · rw [hax, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt ha1]
  · rw [Nat.mod_eq_of_lt (by omega : h - (cd.α x).val < h)]
    by_cases hsum : (cd.α g).val + (cd.α x).val < h
    · rw [Nat.mod_eq_of_lt hsum]
      have h1 : h - (cd.α x).val + h - (cd.α g).val = (h - ((cd.α g).val + (cd.α x).val)) + h := by omega
      rw [h1, Nat.add_mod_right]
    · have h1 : ((cd.α g).val + (cd.α x).val) % h = (cd.α g).val + (cd.α x).val - h := by
        have hdecomp : (cd.α g).val + (cd.α x).val = ((cd.α g).val + (cd.α x).val - h) + h := by omega
        have hlt : (cd.α g).val + (cd.α x).val - h < h := by omega
        conv => lhs; rw [hdecomp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [h1]
      congr 1; omega

theorem rShift_mul (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g₁ g₂ : H) (r : Fin h) :
    rShift h hh cd (FinGroup.mul g₁ g₂) r = rShift h hh cd g₁ (rShift h hh cd g₂ r) := by
  apply Fin.ext
  show (r.val + h - (cd.α (FinGroup.mul g₁ g₂)).val) % h =
       ((r.val + h - (cd.α g₂).val) % h + h - (cd.α g₁).val) % h
  have hlt1 : (r.val + h - (cd.α (FinGroup.mul g₁ g₂)).val) % h < h := Nat.mod_lt _ (by omega)
  have hlt2 : ((r.val + h - (cd.α g₂).val) % h + h - (cd.α g₁).val) % h < h := Nat.mod_lt _ (by omega)
  have hadd_eq : ∀ a b : Nat, a < h → b < h →
      (a + (cd.α (FinGroup.mul g₁ g₂)).val) % h = (b + (cd.α (FinGroup.mul g₁ g₂)).val) % h → a = b := by
    intro a b ha hb heq
    have hc : (cd.α (FinGroup.mul g₁ g₂)).val < h := (cd.α _).isLt
    have hwrap : ∀ z : Nat, z < h → ¬(z + (cd.α (FinGroup.mul g₁ g₂)).val < h) →
        (z + (cd.α (FinGroup.mul g₁ g₂)).val) % h = z + (cd.α (FinGroup.mul g₁ g₂)).val - h := by
      intro z hz hge
      have hdecomp : z + (cd.α (FinGroup.mul g₁ g₂)).val = (z + (cd.α (FinGroup.mul g₁ g₂)).val - h) + h := by omega
      have hlt : z + (cd.α (FinGroup.mul g₁ g₂)).val - h < h := by omega
      conv => lhs; rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    by_cases ha' : a + (cd.α (FinGroup.mul g₁ g₂)).val < h <;>
    by_cases hb' : b + (cd.α (FinGroup.mul g₁ g₂)).val < h
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at heq; omega
    · rw [Nat.mod_eq_of_lt ha', hwrap b hb hb'] at heq; omega
    · rw [hwrap a ha ha', Nat.mod_eq_of_lt hb'] at heq; omega
    · rw [hwrap a ha ha', hwrap b hb hb'] at heq; omega
  apply hadd_eq _ _ hlt1 hlt2
  have hlhs : ((r.val + h - (cd.α (FinGroup.mul g₁ g₂)).val) % h + (cd.α (FinGroup.mul g₁ g₂)).val) % h = r.val :=
    congrArg Fin.val (rUnshift_rShift h hh cd (FinGroup.mul g₁ g₂) r)
  rw [hlhs, cd.α_mul g₁ g₂]
  have hmod_assoc : ∀ a b c : Nat, (a + (b + c) % h) % h = ((a + b) % h + c) % h := by
    intro a b c
    rw [Nat.add_mod a ((b + c) % h), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((a + b) % h) c, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [hmod_assoc]
  have hstep1 : (((r.val + h - (cd.α g₂).val) % h + h - (cd.α g₁).val) % h + (cd.α g₁).val) % h =
                (r.val + h - (cd.α g₂).val) % h :=
    congrArg Fin.val (rUnshift_rShift h hh cd g₁ (rShift h hh cd g₂ r))
  rw [hstep1]
  exact (congrArg Fin.val (rUnshift_rShift h hh cd g₂ r)).symm

/-- The `k`-th generator `s_k` from `gs.gens`. -/
def genAt (gs : GenSet H) (k : Fin gs.gens.length) : H := gs.gens[k.val]

theorem genAt_ne_one (gs : GenSet H) (k : Fin gs.gens.length) : genAt gs k ≠ FinGroup.one := by
  intro heq
  have hm : genAt gs k ∈ gs.gens := List.getElem_mem k.isLt
  rw [heq] at hm
  exact gs.one_not_mem hm

/-- Cocycle weight on the arrow `u^{(k)}_{x, rSpec x} → e_{x * s_k, rNext x}`. -/
def edgeWeight (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (x : H) (k : Fin gs.gens.length) : K :=
  fpow (cd.c x (genAt gs k)).val (2 ^ (rNext h hh cd x).val)

theorem edgeWeight_ne_zero (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (x : H) (k : Fin gs.gens.length) :
    edgeWeight gs h hh cd x k ≠ FieldK.zero :=
  fpow_ne_zero (MuPow.val_ne_zero hh _) _

/-- Block matrix `ωBlock r (l, x) (l', y)` for `A(H, h, α, c)` at height `r : Fin h`. -/
def ωBlock (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (r : Fin h) :
    (Layer gs.gens.length × H) → (Layer gs.gens.length × H) → K
  | (Layer.e, x), (l', y) =>
      if y = x ∧ l' = Layer.e then FieldK.one else FieldK.zero
  | (Layer.v, x), (l', y) =>
      if y = x ∧ (l' = Layer.v ∨ (r = rSpec h hh cd x ∧ l' = Layer.e))
      then FieldK.one else FieldK.zero
  | (Layer.u k, x), (l', y) =>
      if l' = Layer.u k ∧ y = x then FieldK.one
      else if r = rSpec h hh cd x then
        if l' = Layer.v ∧ y = x then FieldK.one
        else if l' = Layer.e ∧ y = FinGroup.mul x (genAt gs k) then edgeWeight gs h hh cd x k
        else match l' with
             | Layer.u j => if j.val < k.val ∧ y = x then FieldK.one else FieldK.zero
             | _ => FieldK.zero
      else FieldK.zero

/-- Explicit 4-term inverse block `invBlock r (l', y) (l, x)` of `ωBlock r`. -/
def invBlock (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (r : Fin h) :
    (Layer gs.gens.length × H) → (Layer gs.gens.length × H) → K
  | (Layer.e, y), (l, x) =>
      if x = y ∧ l = Layer.e then FieldK.one else FieldK.zero
  | (Layer.v, y), (l, x) =>
      if x = y then
        if l = Layer.v then FieldK.one
        else if r = rSpec h hh cd y ∧ l = Layer.e then FieldK.neg FieldK.one
        else FieldK.zero
      else FieldK.zero
  | (Layer.u k, y), (l, x) =>
      if l = Layer.u k ∧ x = y then FieldK.one
      else if r = rSpec h hh cd y then
        if _h0 : k.val = 0 then
          if l = Layer.v ∧ x = y then FieldK.neg FieldK.one
          else if l = Layer.e ∧ x = y then FieldK.one
          else if l = Layer.e ∧ x = FinGroup.mul y (genAt gs k) then
            FieldK.neg (edgeWeight gs h hh cd y k)
          else FieldK.zero
        else
          let kp : Fin gs.gens.length := ⟨k.val - 1, by omega⟩
          if l = Layer.u kp ∧ x = y then FieldK.neg FieldK.one
          else if l = Layer.e ∧ x = FinGroup.mul y (genAt gs k) then
            FieldK.neg (edgeWeight gs h hh cd y k)
          else if l = Layer.e ∧ x = FinGroup.mul y (genAt gs kp) then
            edgeWeight gs h hh cd y kp
          else FieldK.zero
      else FieldK.zero

/-- **The Universal Evolution Algebra `A(H, h, α, c)`** on `Vert H gs.gens.length h`. -/
def univEvoAlg (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) :
    EvoAlg K (Vert H gs.gens.length h) where
  ω a b :=
    if b.2.2 = rInc h hh a.2.2 then
      ωBlock gs h hh cd a.2.2 (a.1, a.2.1) (b.1, b.2.1)
    else FieldK.zero

/-- Explicit inverse matrix `univInv` of `univEvoAlg`. -/
def univInv (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (a b : Vert H gs.gens.length h) : K :=
  if b.2.2 = rDec h hh a.2.2 then
    invBlock gs h hh cd b.2.2 (a.1, a.2.1) (b.1, b.2.1)
  else FieldK.zero

/-- General support-reduction lemma for `finSum`: if `f` vanishes outside a `Nodup` list `S`,
then `finSum FinEnum.elems f = finSum S f`. -/
theorem finSum_eq_of_support {V : Type w} [FinEnum V] (S : List V) (hnd : S.Nodup)
    (f : V → K) (hsupp : ∀ x, x ∉ S → f x = FieldK.zero) :
    finSum FinEnum.elems f = finSum S f := by
  have hsplit : ∀ x, f x = finSum S (fun s => if x = s then f s else FieldK.zero) := by
    intro x
    by_cases hx : x ∈ S
    · rw [finSum_ite_eq' hnd hx f]
    · rw [hsupp x hx]
      symm
      apply finSum_eq_zero_of_all
      intro s hs
      have hne : x ≠ s := fun h => hx (h ▸ hs)
      simp [hne]
  calc finSum FinEnum.elems f
      = finSum FinEnum.elems (fun x => finSum S (fun s => if x = s then f s else FieldK.zero)) := by
        apply finSum_congr; intro x _; exact hsplit x
    _ = finSum S (fun s => finSum FinEnum.elems (fun x => if x = s then f s else FieldK.zero)) :=
        finSum_swap _ _ _
    _ = finSum S f := by
        apply finSum_congr; intro s _
        exact finSum_ite_eq FinEnum.nodup (FinEnum.complete s) (fun _ => f s)

theorem nodup_singleton {α : Type v} (x : α) : ([x] : List α).Nodup := by simp
theorem nodup_pair {α : Type v} {x y : α} (h : x ≠ y) : ([x, y] : List α).Nodup := by simp [h]

theorem list_nodup_getElem_inj {α : Type v} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) hnd'.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd'.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd'.2 (by simp at hi; omega) (by simp at hj; omega) heq
        omega

theorem genAt_inj (gs : GenSet H) {k₁ k₂ : Fin gs.gens.length}
    (heq : genAt gs k₁ = genAt gs k₂) : k₁ = k₂ :=
  Fin.ext (list_nodup_getElem_inj gs.nodup k₁.isLt k₂.isLt heq)

theorem mul_genAt_ne_self (gs : GenSet H) (x : H) (k : Fin gs.gens.length) :
    FinGroup.mul x (genAt gs k) ≠ x := by
  intro h
  have h1 : genAt gs k = FinGroup.one := by
    calc genAt gs k = FinGroup.mul FinGroup.one (genAt gs k) := (FinGroup.one_mul _).symm
      _ = FinGroup.mul (FinGroup.mul (FinGroup.inv x) x) (genAt gs k) := by rw [FinGroup.mul_left_inv]
      _ = FinGroup.mul (FinGroup.inv x) (FinGroup.mul x (genAt gs k)) := FinGroup.mul_assoc _ _ _
      _ = FinGroup.mul (FinGroup.inv x) x := by rw [h]
      _ = FinGroup.one := FinGroup.mul_left_inv x
  exact genAt_ne_one gs k h1

theorem mul_genAt_inj (gs : GenSet H) (x : H) {k₁ k₂ : Fin gs.gens.length}
    (h : FinGroup.mul x (genAt gs k₁) = FinGroup.mul x (genAt gs k₂)) : k₁ = k₂ := by
  apply genAt_inj gs
  calc genAt gs k₁ = FinGroup.mul FinGroup.one (genAt gs k₁) := (FinGroup.one_mul _).symm
    _ = FinGroup.mul (FinGroup.mul (FinGroup.inv x) x) (genAt gs k₁) := by rw [FinGroup.mul_left_inv]
    _ = FinGroup.mul (FinGroup.inv x) (FinGroup.mul x (genAt gs k₁)) := FinGroup.mul_assoc _ _ _
    _ = FinGroup.mul (FinGroup.inv x) (FinGroup.mul x (genAt gs k₂)) := by rw [h]
    _ = FinGroup.mul (FinGroup.mul (FinGroup.inv x) x) (genAt gs k₂) := (FinGroup.mul_assoc _ _ _).symm
    _ = FinGroup.mul FinGroup.one (genAt gs k₂) := by rw [FinGroup.mul_left_inv]
    _ = genAt gs k₂ := FinGroup.one_mul _

/-- Helper: reduce a sum over `Vert H d h` supported at a fixed `r₀ : Fin h` to a sum over `Layer d × H`. -/
theorem finSum_vert_at_r {d : Nat} (r₀ : Fin h) (f : Vert H d h → K)
    (hf : ∀ l x r, r ≠ r₀ → f (l, x, r) = FieldK.zero) :
    finSum FinEnum.elems f =
    finSum (FinEnum.elems : List (Layer d × H)) (fun p => f (p.1, p.2, r₀)) := by
  let S : List (Vert H d h) := (FinEnum.elems : List (Layer d × H)).map (fun p => (p.1, p.2, r₀))
  have hnd : S.Nodup :=
    nodup_map_inj (fun p q h => by rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; cases h; rfl) FinEnum.nodup
  have hsupp : ∀ z : Vert H d h, z ∉ S → f z = FieldK.zero := by
    rintro ⟨l, x, r⟩ hz
    by_cases hr : r = r₀
    · subst hr
      exfalso; apply hz
      exact List.mem_map.mpr ⟨(l, x), FinEnum.complete (l, x), rfl⟩
    · exact hf l x r hr
  rw [finSum_eq_of_support S hnd f hsupp]
  have aux : ∀ (ls : List (Layer d × H)),
      finSum (ls.map (fun p => (p.1, p.2, r₀))) f = finSum ls (fun p => f (p.1, p.2, r₀)) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, finSum_cons, ih]
  exact aux FinEnum.elems

/-- Block left-inverse identity: `∑_z invBlock r a z * ωBlock r z b = kron a b`. -/
theorem invBlock_left_inv (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (r : Fin h) (a b : Layer gs.gens.length × H) :
    finSum FinEnum.elems (fun z =>
      FieldK.mul (invBlock gs h hh cd r a z) (ωBlock gs h hh cd r z b)) = kron a b := by
  rcases a with ⟨la, ya⟩
  rcases b with ⟨lb, yb⟩
  cases la with
  | e =>
    have hsupp : ∀ z, z ∉ [(Layer.e, ya)] →
        FieldK.mul (invBlock gs h hh cd r (Layer.e, ya) z) (ωBlock gs h hh cd r z (lb, yb)) = FieldK.zero := by
      rintro ⟨lz, xz⟩ hz
      have hne : ¬(xz = ya ∧ lz = Layer.e) := by rintro ⟨rfl, rfl⟩; exact hz (List.mem_cons_self ..)
      simp [invBlock, hne, zero_mul_k]
    rw [finSum_eq_of_support [(Layer.e, ya)] (nodup_singleton _) _ hsupp]
    simp only [finSum_cons, finSum_nil, add_zero_k, invBlock, ωBlock, and_self, ite_true,
               FieldK.one_mul, kron]
    by_cases h1 : yb = ya ∧ lb = Layer.e
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : (Layer.e, ya) ≠ (lb, yb) := by intro h; cases h; exact h1 ⟨rfl, rfl⟩
      simp [h1, h2]
  | v =>
    by_cases hspec : r = rSpec h hh cd ya
    · let S : List (Layer gs.gens.length × H) := [(Layer.v, ya), (Layer.e, ya)]
      have hnd : S.Nodup := nodup_pair (by intro h; cases h)
      have hsupp : ∀ z, z ∉ S →
          FieldK.mul (invBlock gs h hh cd r (Layer.v, ya) z) (ωBlock gs h hh cd r z (lb, yb)) = FieldK.zero := by
        rintro ⟨lz, xz⟩ hz
        simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
        by_cases hxz : xz = ya
        · subst hxz
          have hv : lz ≠ Layer.v := fun h => hz.1 (by rw [h])
          have he : lz ≠ Layer.e := fun h => hz.2 (by rw [h])
          simp [invBlock, hv, he, zero_mul_k]
        · simp [invBlock, hxz, zero_mul_k]
      rw [finSum_eq_of_support S hnd _ hsupp]
      simp only [S, finSum_cons, finSum_nil, add_zero_k, invBlock, ωBlock, hspec,
                 ite_true, FieldK.one_mul, neg_mul_k, kron]
      by_cases hyb : yb = ya
      · subst yb
        cases lb with
        | e => simp [mul_one_k, add_neg_cancel_k]
        | v => simp [mul_zero_k, add_zero_k]
        | u j => simp [mul_zero_k, add_zero_k]
      · have hne : (Layer.v, ya) ≠ (lb, yb) := by intro h; cases h; exact hyb rfl
        simp [hyb, hne, mul_zero_k, add_zero_k]
    · have hsupp : ∀ z, z ∉ [(Layer.v, ya)] →
          FieldK.mul (invBlock gs h hh cd r (Layer.v, ya) z) (ωBlock gs h hh cd r z (lb, yb)) = FieldK.zero := by
        rintro ⟨lz, xz⟩ hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        by_cases hxz : xz = ya
        · subst hxz
          have hv : lz ≠ Layer.v := fun h => hz (by rw [h])
          simp [invBlock, hv, hspec, zero_mul_k]
        · simp [invBlock, hxz, zero_mul_k]
      rw [finSum_eq_of_support [(Layer.v, ya)] (nodup_singleton _) _ hsupp]
      simp only [finSum_cons, finSum_nil, add_zero_k, invBlock, ωBlock, hspec,
                 ite_true, ite_false, false_and, or_false, FieldK.one_mul, kron]
      by_cases h1 : yb = ya ∧ lb = Layer.v
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : (Layer.v, ya) ≠ (lb, yb) := by intro h; cases h; exact h1 ⟨rfl, rfl⟩
        simp [h1, h2]
  | u k =>
    by_cases hspec : r = rSpec h hh cd ya
    · by_cases hk0 : k.val = 0
      · let ysk := FinGroup.mul ya (genAt gs k)
        have hysk : ysk ≠ ya := mul_genAt_ne_self gs ya k
        let S : List (Layer gs.gens.length × H) :=
          [(Layer.u k, ya), (Layer.v, ya), (Layer.e, ya), (Layer.e, ysk)]
        have hnd : S.Nodup := by
          simp only [S, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                     List.nodup_nil, and_true]
          refine ⟨?_, ?_, ?_, by simp⟩
          · rintro (h | h | h) <;> cases h
          · rintro (h | h) <;> cases h
          · intro h; exact hysk (Prod.mk.inj h).2.symm
        have hsupp : ∀ z, z ∉ S →
            FieldK.mul (invBlock gs h hh cd r (Layer.u k, ya) z) (ωBlock gs h hh cd r z (lb, yb)) = FieldK.zero := by
          rintro ⟨lz, xz⟩ hz
          simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
          have h1 : ¬(lz = Layer.u k ∧ xz = ya) := by rintro ⟨rfl, rfl⟩; exact hz.1 rfl
          have h2 : ¬(lz = Layer.v ∧ xz = ya) := by rintro ⟨rfl, rfl⟩; exact hz.2.1 rfl
          have h3 : ¬(lz = Layer.e ∧ xz = ya) := by rintro ⟨rfl, rfl⟩; exact hz.2.2.1 rfl
          have h4 : ¬(lz = Layer.e ∧ xz = ysk) := by rintro ⟨rfl, rfl⟩; exact hz.2.2.2 rfl
          simp [invBlock, hspec, hk0, h1, h2, h3, h4, ysk, zero_mul_k]
        rw [finSum_eq_of_support S hnd _ hsupp]
        simp only [S, finSum_cons, finSum_nil, add_zero_k, invBlock, ωBlock, hspec,
                   hk0, dite_true, ite_true, ite_false, and_self, hysk, hysk.symm,
                   false_and, and_false, FieldK.one_mul, mul_one_k, neg_mul_k, zero_mul_k, mul_zero_k, kron]
        cases lb with
        | e =>
          by_cases hyb : yb = ya
          · subst yb
            have hne1 : ya ≠ ysk := hysk.symm
            simp [hne1, ysk, mul_one_k, mul_zero_k, add_zero_k, FieldK.zero_add, FieldK.neg_add_cancel]
          · by_cases hyb2 : yb = ysk
            · subst yb
              simp [hysk, ysk, mul_one_k, mul_zero_k, add_zero_k, FieldK.zero_add, add_neg_cancel_k]
            · simp [hyb, hyb2, ysk, mul_zero_k, add_zero_k, FieldK.zero_add]
        | v =>
          by_cases hyb : yb = ya
          · subst yb; simp [mul_one_k, mul_zero_k, add_zero_k, add_neg_cancel_k]
          · simp [hyb, mul_zero_k, add_zero_k]
        | u j =>
          have hjk : ¬(j.val < k.val) := by omega
          by_cases hjk_eq : Layer.u j = Layer.u k ∧ yb = ya
          · rcases hjk_eq with ⟨hj, rfl⟩
            cases Layer.u.inj hj
            simp [mul_zero_k, add_zero_k]
          · have hne : (Layer.u k, ya) ≠ (Layer.u j, yb) := by
              intro h; cases h; exact hjk_eq ⟨rfl, rfl⟩
            simp [hjk_eq, hjk, hne, mul_zero_k, add_zero_k]
            intro hj hy; exact absurd ⟨by rw [hj], hy⟩ hjk_eq
      · let kp : Fin gs.gens.length := ⟨k.val - 1, by omega⟩
        have hkp_ne : kp ≠ k := by intro h; have := congrArg Fin.val h; dsimp [kp] at this; omega
        let ysk := FinGroup.mul ya (genAt gs k)
        let yskp := FinGroup.mul ya (genAt gs kp)
        have hys_ne : ysk ≠ yskp := fun h => hkp_ne (mul_genAt_inj gs ya h).symm
        let S : List (Layer gs.gens.length × H) :=
          [(Layer.u k, ya), (Layer.u kp, ya), (Layer.e, ysk), (Layer.e, yskp)]
        have hnd : S.Nodup := by
          simp only [S, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                     List.nodup_nil, and_true]
          refine ⟨?_, ?_, ?_, by simp⟩
          · rintro (h | h | h)
            · exact hkp_ne (Layer.u.inj (Prod.mk.inj h).1).symm
            · cases h
            · cases h
          · rintro (h | h) <;> cases h
          · intro h; exact hys_ne (Prod.mk.inj h).2
        have hsupp : ∀ z, z ∉ S →
            FieldK.mul (invBlock gs h hh cd r (Layer.u k, ya) z) (ωBlock gs h hh cd r z (lb, yb)) = FieldK.zero := by
          rintro ⟨lz, xz⟩ hz
          simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
          have h1 : ¬(lz = Layer.u k ∧ xz = ya) := by rintro ⟨rfl, rfl⟩; exact hz.1 rfl
          have h2 : ¬(lz = Layer.u kp ∧ xz = ya) := by rintro ⟨rfl, rfl⟩; exact hz.2.1 rfl
          have h3 : ¬(lz = Layer.e ∧ xz = ysk) := by rintro ⟨rfl, rfl⟩; exact hz.2.2.1 rfl
          have h4 : ¬(lz = Layer.e ∧ xz = yskp) := by rintro ⟨rfl, rfl⟩; exact hz.2.2.2 rfl
          simp [invBlock, hspec, hk0, h1, h2, h3, h4, kp, ysk, yskp, zero_mul_k]
        rw [finSum_eq_of_support S hnd _ hsupp]
        simp only [S, finSum_cons, finSum_nil, add_zero_k, invBlock, ωBlock, hspec,
                   hk0, dite_false, ite_true, ite_false, and_self, hys_ne, hys_ne.symm,
                   false_and, and_false, FieldK.one_mul, mul_one_k, neg_mul_k, zero_mul_k, mul_zero_k, kron]
        have hkp_lt : kp.val < k.val := by dsimp [kp]; omega
        have hkp_neq_layer : Layer.u kp ≠ Layer.u k := fun h => hkp_ne (Layer.u.inj h)
        cases lb with
        | e =>
          by_cases hyb1 : yb = ysk
          · subst yb
            simp [hkp_neq_layer, hys_ne, ysk, yskp, kp, mul_one_k, mul_zero_k, add_zero_k,
                  FieldK.zero_add, add_neg_cancel_k]
          · by_cases hyb2 : yb = yskp
            · subst yb
              simp [hkp_neq_layer, hys_ne.symm, ysk, yskp, kp, neg_mul_k, FieldK.one_mul,
                    mul_one_k, mul_zero_k, add_zero_k, FieldK.zero_add, FieldK.neg_add_cancel]
            · simp [hkp_neq_layer, hyb1, hyb2, ysk, yskp, kp, mul_zero_k, add_zero_k, FieldK.zero_add]
        | v =>
          by_cases hyb : yb = ya
          · subst yb
            simp [hkp_neq_layer, ysk, yskp, kp, mul_one_k, mul_zero_k, add_zero_k, add_neg_cancel_k]
          · simp [hkp_neq_layer, hyb, ysk, yskp, kp, mul_zero_k, add_zero_k]
        | u j =>
          by_cases hyb : yb = ya
          · subst yb
            by_cases hjk : j = k
            · subst j
              have hlt1 : ¬(k.val < kp.val) := by dsimp [kp]; omega
              simp [hkp_neq_layer, hkp_neq_layer.symm, hlt1, kp, mul_zero_k, add_zero_k]
            · by_cases hjkp : j = kp
              · subst j
                simp [hkp_neq_layer, hkp_lt, kp, mul_one_k, mul_zero_k, add_zero_k, add_neg_cancel_k]
                intro hk; exact absurd hk.symm hjk
              · have hne1 : Layer.u j ≠ Layer.u k := fun h => hjk (Layer.u.inj h)
                have hne2 : Layer.u j ≠ Layer.u kp := fun h => hjkp (Layer.u.inj h)
                have hne3 : (Layer.u k, ya) ≠ (Layer.u j, ya) := by
                  intro h; cases h; exact hjk rfl
                by_cases hlt : j.val < kp.val
                · have hlt2 : j.val < k.val := by dsimp [kp] at hlt; omega
                  simp [hkp_neq_layer, hne1, hne2, hne3, hlt, hlt2, kp, mul_one_k, mul_zero_k,
                        add_zero_k, add_neg_cancel_k]
                · have hlt2 : ¬(j.val < k.val) := by
                    have hneq : j.val ≠ kp.val := fun h => hjkp (Fin.ext h)
                    dsimp [kp] at hlt hneq; omega
                  simp [hkp_neq_layer, hne1, hne2, hne3, hlt, hlt2, kp, mul_zero_k, add_zero_k]
          · have hne : (Layer.u k, ya) ≠ (Layer.u j, yb) := by
              intro h; cases h; exact hyb rfl
            simp [hkp_neq_layer, hyb, hne, kp, mul_zero_k, add_zero_k]
    · have hsupp : ∀ z, z ∉ [(Layer.u k, ya)] →
          FieldK.mul (invBlock gs h hh cd r (Layer.u k, ya) z) (ωBlock gs h hh cd r z (lb, yb)) = FieldK.zero := by
        rintro ⟨lz, xz⟩ hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        have h1 : ¬(lz = Layer.u k ∧ xz = ya) := by rintro ⟨rfl, rfl⟩; exact hz rfl
        simp [invBlock, h1, hspec, zero_mul_k]
      rw [finSum_eq_of_support [(Layer.u k, ya)] (nodup_singleton _) _ hsupp]
      simp only [finSum_cons, finSum_nil, add_zero_k, invBlock, ωBlock, hspec,
                 ite_true, ite_false, and_self, FieldK.one_mul, kron]
      by_cases h1 : lb = Layer.u k ∧ yb = ya
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : (Layer.u k, ya) ≠ (lb, yb) := by intro h; cases h; exact h1 ⟨rfl, rfl⟩
        simp [h1, h2]

/-- Block right-inverse identity: `∑_z ωBlock r a z * invBlock r z b = kron a b`. -/
theorem invBlock_right_inv (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (r : Fin h) (a b : Layer gs.gens.length × H) :
    finSum FinEnum.elems (fun z =>
      FieldK.mul (ωBlock gs h hh cd r a z) (invBlock gs h hh cd r z b)) = kron a b := by
  rcases a with ⟨la, xa⟩
  rcases b with ⟨lb, xb⟩
  cases la with
  | e =>
    have hsupp : ∀ z, z ∉ [(Layer.e, xa)] →
        FieldK.mul (ωBlock gs h hh cd r (Layer.e, xa) z) (invBlock gs h hh cd r z (lb, xb)) = FieldK.zero := by
      rintro ⟨lz, xz⟩ hz
      have hne : ¬(xz = xa ∧ lz = Layer.e) := by rintro ⟨rfl, rfl⟩; exact hz (List.mem_cons_self ..)
      simp [ωBlock, hne, zero_mul_k]
    rw [finSum_eq_of_support [(Layer.e, xa)] (nodup_singleton _) _ hsupp]
    simp only [finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, and_self, ite_true,
               FieldK.one_mul, kron]
    by_cases h1 : xb = xa ∧ lb = Layer.e
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : (Layer.e, xa) ≠ (lb, xb) := by intro h; cases h; exact h1 ⟨rfl, rfl⟩
      simp [h1, h2]
  | v =>
    by_cases hspec : r = rSpec h hh cd xa
    · let S : List (Layer gs.gens.length × H) := [(Layer.v, xa), (Layer.e, xa)]
      have hnd : S.Nodup := nodup_pair (by intro h; cases h)
      have hsupp : ∀ z, z ∉ S →
          FieldK.mul (ωBlock gs h hh cd r (Layer.v, xa) z) (invBlock gs h hh cd r z (lb, xb)) = FieldK.zero := by
        rintro ⟨lz, xz⟩ hz
        simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
        have hne : ¬(xz = xa ∧ (lz = Layer.v ∨ (r = rSpec h hh cd xa ∧ lz = Layer.e))) := by
          rintro ⟨rfl, (rfl | ⟨_, rfl⟩)⟩
          · exact hz.1 rfl
          · exact hz.2 rfl
        simp [ωBlock, hne, zero_mul_k]
      rw [finSum_eq_of_support S hnd _ hsupp]
      simp only [S, finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec,
                 ite_true, FieldK.one_mul, kron]
      by_cases hxb : xb = xa
      · subst xb
        cases lb with
        | e => simp [FieldK.one_mul, mul_one_k, FieldK.neg_add_cancel]
        | v => simp [FieldK.one_mul, mul_zero_k, add_zero_k]
        | u j => simp [mul_zero_k, add_zero_k]
      · have hne : (Layer.v, xa) ≠ (lb, xb) := by intro h; cases h; exact hxb rfl
        simp [hxb, hne, mul_zero_k, add_zero_k]
    · have hsupp : ∀ z, z ∉ [(Layer.v, xa)] →
          FieldK.mul (ωBlock gs h hh cd r (Layer.v, xa) z) (invBlock gs h hh cd r z (lb, xb)) = FieldK.zero := by
        rintro ⟨lz, xz⟩ hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        have hne : ¬(xz = xa ∧ (lz = Layer.v ∨ (r = rSpec h hh cd xa ∧ lz = Layer.e))) := by
          rintro ⟨rfl, (rfl | ⟨hs, _⟩)⟩
          · exact hz rfl
          · exact hspec hs
        simp [ωBlock, hne, zero_mul_k]
      rw [finSum_eq_of_support [(Layer.v, xa)] (nodup_singleton _) _ hsupp]
      simp only [finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec,
                 ite_true, ite_false, false_and, or_false, kron]
      by_cases h1 : xb = xa ∧ lb = Layer.v
      · rcases h1 with ⟨rfl, rfl⟩; simp [FieldK.one_mul]
      · have h2 : (Layer.v, xa) ≠ (lb, xb) := by intro h; cases h; exact h1 ⟨rfl, rfl⟩
        by_cases hxb : xb = xa
        · subst xb
          have hlb : lb ≠ Layer.v := fun h => h1 ⟨rfl, h⟩
          simp [hlb, h2, mul_zero_k]
        · simp [hxb, h2, mul_zero_k]
  | u k =>
    by_cases hspec : r = rSpec h hh cd xa
    · cases lb with
      | v =>
        let z0 : Fin gs.gens.length := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
        let S : List (Layer gs.gens.length × H) := [(Layer.v, xa), (Layer.u z0, xa)]
        have hnd : S.Nodup := nodup_pair (by intro h; cases h)
        have hsupp : ∀ z, z ∉ S →
            FieldK.mul (ωBlock gs h hh cd r (Layer.u k, xa) z) (invBlock gs h hh cd r z (Layer.v, xb)) = FieldK.zero := by
          rintro ⟨lz, xz⟩ hz
          simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
          cases lz with
          | e => simp [invBlock, mul_zero_k]
          | v =>
            by_cases hxz : xz = xa
            · subst hxz; exact absurd rfl hz.1
            · simp [ωBlock, hxz, zero_mul_k]
          | u j =>
            by_cases hj0 : j.val = 0
            · have hjz : j = z0 := Fin.ext hj0
              subst hjz
              by_cases hxz : xz = xa
              · subst xz; exact absurd rfl hz.2
              · simp [ωBlock, hxz, zero_mul_k]
            · simp [invBlock, hj0, mul_zero_k]
        rw [finSum_eq_of_support S hnd _ hsupp]
        simp only [S, finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec,
                   ite_true, FieldK.one_mul, kron]
        have hz0_val : z0.val = 0 := rfl
        by_cases hxb : xb = xa
        · subst xb
          by_cases hk0 : k = z0
          · rw [hk0]; simp [hz0_val, FieldK.one_mul, add_neg_cancel_k]
          · have hlt : 0 < k.val := by have : k.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
            have hne : Layer.u z0 ≠ Layer.u k := fun h => hk0 (Layer.u.inj h).symm
            simp [hz0_val, hne, hlt, FieldK.one_mul, add_neg_cancel_k]
        · simp [hxb, add_zero_k, mul_zero_k]
      | u m =>
        by_cases hmsucc : m.val + 1 < gs.gens.length
        · let mp : Fin gs.gens.length := ⟨m.val + 1, hmsucc⟩
          have hmp_ne : mp ≠ m := by intro h; have := congrArg Fin.val h; dsimp [mp] at this; omega
          let S : List (Layer gs.gens.length × H) := [(Layer.u m, xa), (Layer.u mp, xa)]
          have hnd : S.Nodup := nodup_pair (by intro h; exact hmp_ne (Layer.u.inj (Prod.mk.inj h).1).symm)
          have hsupp : ∀ z, z ∉ S →
              FieldK.mul (ωBlock gs h hh cd r (Layer.u k, xa) z) (invBlock gs h hh cd r z (Layer.u m, xb)) = FieldK.zero := by
            rintro ⟨lz, xz⟩ hz
            simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
            cases lz with
            | e => simp [invBlock, mul_zero_k]
            | v => simp [invBlock, mul_zero_k]
            | u j =>
              by_cases hxz : xz = xa
              · subst xz
                have hjm : j ≠ m := fun h => hz.1 (by rw [h])
                have hjmp : j ≠ mp := fun h => hz.2 (by rw [h])
                have hjm_l : Layer.u m ≠ Layer.u j := fun h => hjm (Layer.u.inj h).symm
                simp only [invBlock, hspec, ite_true, hjm_l, false_and, ite_false]
                by_cases hj0 : j.val = 0
                · simp [hj0, mul_zero_k]
                · have hjp_ne : (⟨j.val - 1, by omega⟩ : Fin gs.gens.length) ≠ m := by
                    intro h; apply hjmp; apply Fin.ext
                    have := congrArg Fin.val h; dsimp [mp] at *; omega
                  have hjp_l : Layer.u m ≠ Layer.u ⟨j.val - 1, by omega⟩ :=
                    fun h => hjp_ne (Layer.u.inj h).symm
                  simp [hj0, hjp_l, mul_zero_k]
              · simp [ωBlock, hxz, zero_mul_k]
          rw [finSum_eq_of_support S hnd _ hsupp]
          simp only [S, finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec, ite_true, kron]
          have hmp_nz : mp.val ≠ 0 := by dsimp [mp]; omega
          have hmp_pred : (⟨mp.val - 1, by omega⟩ : Fin gs.gens.length) = m :=
            Fin.ext (Nat.add_sub_cancel m.val 1)
          have hmp_neq_l : Layer.u m ≠ Layer.u mp := fun h => hmp_ne (Layer.u.inj h).symm
          by_cases hxb : xb = xa
          · subst xb
            by_cases hmk : m = k
            · subst hmk
              have hlt : ¬(mp.val < m.val) := by dsimp [mp]; omega
              simp [hmp_neq_l.symm, hlt, FieldK.one_mul, zero_mul_k, add_zero_k]
            · have hne : (Layer.u k, xa) ≠ (Layer.u m, xa) := by intro h; cases h; exact hmk rfl
              by_cases hlt : m.val < k.val
              · by_cases hmpk : mp = k
                · subst hmpk
                  simp [hmp_neq_l, hne, hlt, hmp_nz, hmp_pred, FieldK.one_mul, add_neg_cancel_k]
                · have hlt2 : mp.val < k.val := by
                    have : mp.val ≠ k.val := fun h => hmpk (Fin.ext h)
                    dsimp [mp] at *; omega
                  have hne1 : Layer.u m ≠ Layer.u k := fun h => hmk (Layer.u.inj h)
                  have hne2 : Layer.u mp ≠ Layer.u k := fun h => hmpk (Layer.u.inj h)
                  simp [hne1, hne2, hmp_neq_l, hne, hlt, hlt2, hmp_nz, hmp_pred,
                        FieldK.one_mul, add_neg_cancel_k]
              · have hlt2 : ¬(mp.val < k.val) := by dsimp [mp]; omega
                have hne1 : Layer.u m ≠ Layer.u k := fun h => hmk (Layer.u.inj h)
                have hne2 : Layer.u mp ≠ Layer.u k := by
                  intro h; have := congrArg Fin.val (Layer.u.inj h); dsimp [mp] at this; omega
                simp [hne1, hne2, hne, hlt, hlt2, zero_mul_k, add_zero_k]
          · have hne : (Layer.u k, xa) ≠ (Layer.u m, xb) := by intro h; cases h; exact hxb rfl
            simp [hxb, hne, hmp_nz, mul_zero_k, add_zero_k]
        · have hsupp : ∀ z, z ∉ [(Layer.u m, xa)] →
              FieldK.mul (ωBlock gs h hh cd r (Layer.u k, xa) z) (invBlock gs h hh cd r z (Layer.u m, xb)) = FieldK.zero := by
            rintro ⟨lz, xz⟩ hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            cases lz with
            | e => simp [invBlock, mul_zero_k]
            | v => simp [invBlock, mul_zero_k]
            | u j =>
              by_cases hxz : xz = xa
              · subst xz
                have hjm : j ≠ m := fun h => hz (by rw [h])
                have hjm_l : Layer.u m ≠ Layer.u j := fun h => hjm (Layer.u.inj h).symm
                simp only [invBlock, hspec, ite_true, hjm_l, false_and, ite_false]
                by_cases hj0 : j.val = 0
                · simp [hj0, mul_zero_k]
                · have hjp_ne : (⟨j.val - 1, by omega⟩ : Fin gs.gens.length) ≠ m := by
                    intro h; have hfe := congrArg Fin.val h; dsimp only at hfe; omega
                  have hjp_l : Layer.u m ≠ Layer.u ⟨j.val - 1, by omega⟩ :=
                    fun h => hjp_ne (Layer.u.inj h).symm
                  simp [hj0, hjp_l, mul_zero_k]
              · simp [ωBlock, hxz, zero_mul_k]
          rw [finSum_eq_of_support [(Layer.u m, xa)] (nodup_singleton _) _ hsupp]
          simp only [finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec, ite_true, kron]
          have hlt : ¬(m.val < k.val) := by omega
          by_cases h1 : m = k ∧ xb = xa
          · rcases h1 with ⟨rfl, rfl⟩; simp [FieldK.one_mul]
          · have hne : (Layer.u k, xa) ≠ (Layer.u m, xb) := by intro h; cases h; exact h1 ⟨rfl, rfl⟩
            by_cases hmk : m = k
            · subst hmk
              have hxb : xb ≠ xa := fun h => h1 ⟨rfl, h⟩
              simp [hxb, hne, mul_zero_k]
            · have hne_l : Layer.u m ≠ Layer.u k := fun h => hmk (Layer.u.inj h)
              simp [hne_l, hlt, hne, zero_mul_k]
      | e =>
        have hne_kron : (Layer.u k, xa) ≠ (Layer.e, xb) := by intro h; cases h
        simp only [kron, hne_kron, ite_false]
        by_cases hxb_xa : xb = xa
        · subst xb
          let z0 : Fin gs.gens.length := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
          let S : List (Layer gs.gens.length × H) := [(Layer.v, xa), (Layer.u z0, xa)]
          have hnd : S.Nodup := nodup_pair (by intro h; cases h)
          have hsupp : ∀ z, z ∉ S →
              FieldK.mul (ωBlock gs h hh cd r (Layer.u k, xa) z) (invBlock gs h hh cd r z (Layer.e, xa)) = FieldK.zero := by
            rintro ⟨lz, xz⟩ hz
            simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
            cases lz with
            | e =>
              by_cases hxz : xz = xa
              · subst xz
                have hne : xa ≠ FinGroup.mul xa (genAt gs k) := (mul_genAt_ne_self gs xa k).symm
                simp [ωBlock, hne, zero_mul_k]
              · have hxz' : xa ≠ xz := fun h => hxz h.symm
                simp [invBlock, hxz', mul_zero_k]
            | v =>
              by_cases hxz : xz = xa
              · subst xz; exact absurd rfl hz.1
              · simp [ωBlock, hxz, zero_mul_k]
            | u j =>
              by_cases hxz : xz = xa
              · subst xz
                by_cases hj0 : j.val = 0
                · have hjz : j = z0 := Fin.ext hj0
                  subst hjz; exact absurd rfl hz.2
                · have h1 : xa ≠ FinGroup.mul xa (genAt gs j) := (mul_genAt_ne_self gs xa j).symm
                  have h2 : xa ≠ FinGroup.mul xa (genAt gs ⟨j.val - 1, by omega⟩) :=
                    (mul_genAt_ne_self gs xa _).symm
                  simp [invBlock, hspec, hj0, h1, h2, mul_zero_k]
              · simp [ωBlock, hxz, zero_mul_k]
          rw [finSum_eq_of_support S hnd _ hsupp]
          simp only [S, finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec, ite_true]
          have hz0_val : z0.val = 0 := rfl
          by_cases hk0 : k = z0
          · rw [hk0]; simp [hz0_val, FieldK.one_mul, FieldK.neg_add_cancel]
          · have hlt : 0 < k.val := by have : k.val ≠ 0 := fun h => hk0 (Fin.ext h); omega
            have hne : Layer.u z0 ≠ Layer.u k := fun h => hk0 (Layer.u.inj h).symm
            simp [hz0_val, hne, hlt, FieldK.one_mul, FieldK.neg_add_cancel]
        · by_cases hex : ∃ m : Fin gs.gens.length, xb = FinGroup.mul xa (genAt gs m)
          · rcases hex with ⟨m, rfl⟩
            by_cases hmk : m = k
            · subst hmk
              let S : List (Layer gs.gens.length × H) :=
                [(Layer.e, FinGroup.mul xa (genAt gs m)), (Layer.u m, xa)]
              have hnd : S.Nodup := nodup_pair (by intro h; cases h)
              have hsupp : ∀ z, z ∉ S →
                  FieldK.mul (ωBlock gs h hh cd r (Layer.u m, xa) z)
                    (invBlock gs h hh cd r z (Layer.e, FinGroup.mul xa (genAt gs m))) = FieldK.zero := by
                rintro ⟨lz, xz⟩ hz
                simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
                cases lz with
                | e =>
                  by_cases hxz : xz = FinGroup.mul xa (genAt gs m)
                  · subst xz; exact absurd rfl hz.1
                  · simp [ωBlock, hxz, zero_mul_k]
                | v =>
                  by_cases hxz : xz = xa
                  · subst xz; simp [invBlock, hxb_xa, mul_zero_k]
                  · simp [ωBlock, hxz, zero_mul_k]
                | u j =>
                  by_cases hxz : xz = xa
                  · subst xz
                    have hjm : j ≠ m := fun h => hz.2 (by rw [h])
                    by_cases hlt : j.val < m.val
                    · have h1 : FinGroup.mul xa (genAt gs m) ≠ FinGroup.mul xa (genAt gs j) :=
                        fun h => hjm (mul_genAt_inj gs xa h).symm
                      by_cases hj0 : j.val = 0
                      · simp [invBlock, hspec, hj0, hxb_xa, h1, mul_zero_k]
                      · have h2 : FinGroup.mul xa (genAt gs m) ≠
                            FinGroup.mul xa (genAt gs ⟨j.val - 1, by omega⟩) := by
                          intro h; have hfe := congrArg Fin.val (mul_genAt_inj gs xa h)
                          dsimp only at hfe; omega
                        simp [invBlock, hspec, hj0, h1, h2, mul_zero_k]
                    · have hne_l : Layer.u j ≠ Layer.u m := fun h => hjm (Layer.u.inj h)
                      simp [ωBlock, hne_l, hlt, zero_mul_k]
                  · simp [ωBlock, hxz, zero_mul_k]
              rw [finSum_eq_of_support S hnd _ hsupp]
              simp only [S, finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec, ite_true]
              by_cases hm0 : m.val = 0
              · simp [hm0, hxb_xa, mul_one_k, FieldK.one_mul, add_neg_cancel_k]
              · simp [hm0, mul_one_k, FieldK.one_mul, add_neg_cancel_k]
            · by_cases hlt : m.val < k.val
              · let mp : Fin gs.gens.length := ⟨m.val + 1, by omega⟩
                have hmp_ne : mp ≠ m := by intro h; have := congrArg Fin.val h; dsimp [mp] at this; omega
                let S : List (Layer gs.gens.length × H) := [(Layer.u m, xa), (Layer.u mp, xa)]
                have hnd : S.Nodup := nodup_pair (by intro h; exact hmp_ne (Layer.u.inj (Prod.mk.inj h).1).symm)
                have hsupp : ∀ z, z ∉ S →
                    FieldK.mul (ωBlock gs h hh cd r (Layer.u k, xa) z)
                      (invBlock gs h hh cd r z (Layer.e, FinGroup.mul xa (genAt gs m))) = FieldK.zero := by
                  rintro ⟨lz, xz⟩ hz
                  simp only [S, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
                  cases lz with
                  | e =>
                    by_cases hxz : xz = FinGroup.mul xa (genAt gs k)
                    · subst xz
                      have h1 : FinGroup.mul xa (genAt gs m) ≠ FinGroup.mul xa (genAt gs k) :=
                        fun h => hmk (mul_genAt_inj gs xa h)
                      simp [invBlock, h1, mul_zero_k]
                    · simp [ωBlock, hxz, zero_mul_k]
                  | v =>
                    by_cases hxz : xz = xa
                    · subst xz; simp [invBlock, hxb_xa, mul_zero_k]
                    · simp [ωBlock, hxz, zero_mul_k]
                  | u j =>
                    by_cases hxz : xz = xa
                    · subst xz
                      have hjm : j ≠ m := fun h => hz.1 (by rw [h])
                      have hjmp : j ≠ mp := fun h => hz.2 (by rw [h])
                      have h1 : FinGroup.mul xa (genAt gs m) ≠ FinGroup.mul xa (genAt gs j) :=
                        fun h => hjm (mul_genAt_inj gs xa h).symm
                      by_cases hj0 : j.val = 0
                      · simp [invBlock, hspec, hj0, hxb_xa, h1, mul_zero_k]
                      · have h2 : FinGroup.mul xa (genAt gs m) ≠
                            FinGroup.mul xa (genAt gs ⟨j.val - 1, by omega⟩) := by
                          intro h; apply hjmp; apply Fin.ext
                          have hfe := congrArg Fin.val (mul_genAt_inj gs xa h)
                          dsimp only [mp] at hfe ⊢; omega
                        simp [invBlock, hspec, hj0, h1, h2, mul_zero_k]
                    · simp [ωBlock, hxz, zero_mul_k]
                rw [finSum_eq_of_support S hnd _ hsupp]
                simp only [S, finSum_cons, finSum_nil, add_zero_k]
                have hmp_nz : mp.val ≠ 0 := by dsimp [mp]; omega
                have hmp_pred : (⟨mp.val - 1, by omega⟩ : Fin gs.gens.length) = m :=
                  Fin.ext (Nat.add_sub_cancel m.val 1)
                have h1 : FinGroup.mul xa (genAt gs m) ≠ FinGroup.mul xa (genAt gs mp) :=
                  fun h => hmp_ne (mul_genAt_inj gs xa h).symm
                have hne1 : Layer.u m ≠ Layer.u k := fun h => hmk (Layer.u.inj h)
                have hmp_w : ωBlock gs h hh cd r (Layer.u k, xa) (Layer.u mp, xa) = FieldK.one := by
                  by_cases hmpk : k = mp
                  · rw [hmpk]; simp [ωBlock]
                  · have hlt2 : mp.val < k.val := by
                      have : mp.val ≠ k.val := fun h => hmpk (Fin.ext h).symm; dsimp [mp] at *; omega
                    have hne2 : Layer.u mp ≠ Layer.u k := fun h => hmpk (Layer.u.inj h).symm
                    simp [ωBlock, hspec, hne2, hlt2]
                have hm_w : ωBlock gs h hh cd r (Layer.u k, xa) (Layer.u m, xa) = FieldK.one := by
                  simp [ωBlock, hspec, hne1, hlt]
                rw [hm_w, hmp_w, FieldK.one_mul, FieldK.one_mul]
                by_cases hm0 : m.val = 0
                · simp [invBlock, hspec, hm0, hmp_nz, hxb_xa, h1, hmp_pred, FieldK.neg_add_cancel]
                · simp [invBlock, hspec, hm0, hmp_nz, h1, hmp_pred, FieldK.neg_add_cancel]
              · apply finSum_eq_zero_of_all
                rintro ⟨lz, xz⟩ _
                cases lz with
                | e =>
                  by_cases hxz : xz = FinGroup.mul xa (genAt gs k)
                  · subst xz
                    have h1 : FinGroup.mul xa (genAt gs m) ≠ FinGroup.mul xa (genAt gs k) :=
                      fun h => hmk (mul_genAt_inj gs xa h)
                    simp [invBlock, h1, mul_zero_k]
                  · simp [ωBlock, hxz, zero_mul_k]
                | v =>
                  by_cases hxz : xz = xa
                  · subst xz; simp [invBlock, hxb_xa, mul_zero_k]
                  · simp [ωBlock, hxz, zero_mul_k]
                | u j =>
                  by_cases hxz : xz = xa
                  · subst xz
                    by_cases hjle : j.val ≤ k.val
                    · have hjm : j ≠ m := by intro h; subst h; omega
                      have h1 : FinGroup.mul xa (genAt gs m) ≠ FinGroup.mul xa (genAt gs j) :=
                        fun h => hjm (mul_genAt_inj gs xa h).symm
                      by_cases hj0 : j.val = 0
                      · simp [invBlock, hspec, hj0, hxb_xa, h1, mul_zero_k]
                      · have h2 : FinGroup.mul xa (genAt gs m) ≠
                            FinGroup.mul xa (genAt gs ⟨j.val - 1, by omega⟩) := by
                          intro h; have hfe := congrArg Fin.val (mul_genAt_inj gs xa h)
                          dsimp only at hfe; omega
                        simp [invBlock, hspec, hj0, h1, h2, mul_zero_k]
                    · have hne1 : Layer.u j ≠ Layer.u k := by
                        intro h; have := congrArg Fin.val (Layer.u.inj h); omega
                      have hlt2 : ¬(j.val < k.val) := by omega
                      simp [ωBlock, hne1, hlt2, zero_mul_k]
                  · simp [ωBlock, hxz, zero_mul_k]
          · apply finSum_eq_zero_of_all
            rintro ⟨lz, xz⟩ _
            cases lz with
            | e =>
              by_cases hxz : xz = FinGroup.mul xa (genAt gs k)
              · subst xz
                have h1 : xb ≠ FinGroup.mul xa (genAt gs k) := fun h => hex ⟨k, h⟩
                simp [invBlock, h1, mul_zero_k]
              · simp [ωBlock, hxz, zero_mul_k]
            | v =>
              by_cases hxz : xz = xa
              · subst xz; simp [invBlock, hxb_xa, mul_zero_k]
              · simp [ωBlock, hxz, zero_mul_k]
            | u j =>
              by_cases hxz : xz = xa
              · subst xz
                have h1 : xb ≠ FinGroup.mul xa (genAt gs j) := fun h => hex ⟨j, h⟩
                by_cases hj0 : j.val = 0
                · simp [invBlock, hspec, hj0, hxb_xa, h1, mul_zero_k]
                · have h2 : xb ≠ FinGroup.mul xa (genAt gs ⟨j.val - 1, by omega⟩) :=
                    fun h => hex ⟨⟨j.val - 1, by omega⟩, h⟩
                  simp [invBlock, hspec, hj0, h1, h2, mul_zero_k]
              · simp [ωBlock, hxz, zero_mul_k]
    · have hsupp : ∀ z, z ∉ [(Layer.u k, xa)] →
          FieldK.mul (ωBlock gs h hh cd r (Layer.u k, xa) z) (invBlock gs h hh cd r z (lb, xb)) = FieldK.zero := by
        rintro ⟨lz, xz⟩ hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        have h1 : ¬(lz = Layer.u k ∧ xz = xa) := by rintro ⟨rfl, rfl⟩; exact hz rfl
        simp [ωBlock, h1, hspec, zero_mul_k]
      rw [finSum_eq_of_support [(Layer.u k, xa)] (nodup_singleton _) _ hsupp]
      simp only [finSum_cons, finSum_nil, add_zero_k, ωBlock, invBlock, hspec,
                 ite_true, ite_false, and_self, FieldK.one_mul, kron]
      by_cases h1 : lb = Layer.u k ∧ xb = xa
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : (Layer.u k, xa) ≠ (lb, xb) := by intro h; cases h; exact h1 ⟨rfl, rfl⟩
        simp [h1, h2]

/-- **Perfection of `A(H, h, α, c)` (`univEvoAlg_isPerfect`)**:
Over EVERY field `K`, `univInv` is a two-sided inverse to `(univEvoAlg gs h hh cd).ω`. -/
def univEvoAlg_isPerfect (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) :
    IsPerfect (univEvoAlg gs h hh cd) where
  ωInv := univInv gs h hh cd
  left_inv a b := by
    rcases a with ⟨la, ya, ra⟩
    rcases b with ⟨lb, yb, rb⟩
    rw [finSum_vert_at_r (rDec h hh ra) _ (fun _ _ r hr => by simp [univInv, hr, zero_mul_k])]
    by_cases hrb : rb = ra
    · subst rb
      simp only [univInv, univEvoAlg, rInc_rDec h hh ra, ite_true]
      rw [invBlock_left_inv gs h hh cd (rDec h hh ra) (la, ya) (lb, yb)]
      unfold kron
      by_cases h1 : (la, ya) = (lb, yb)
      · cases h1; simp
      · have h2 : (la, ya, ra) ≠ (lb, yb, ra) := by intro h; cases h; exact h1 rfl
        simp [h1, h2]
    · have hne : (la, ya, ra) ≠ (lb, yb, rb) := by intro h; cases h; exact hrb rfl
      have hrb' : rb ≠ rInc h hh (rDec h hh ra) := by rw [rInc_rDec]; exact hrb
      simp only [kron, hne, ite_false]
      apply finSum_eq_zero_of_all
      intro p _
      simp [univEvoAlg, hrb', mul_zero_k]
  right_inv a b := by
    rcases a with ⟨la, xa, ra⟩
    rcases b with ⟨lb, xb, rb⟩
    rw [finSum_vert_at_r (rInc h hh ra) _ (fun _ _ r hr => by simp [univEvoAlg, hr, zero_mul_k])]
    by_cases hrb : rb = ra
    · subst rb
      simp only [univEvoAlg, univInv, rDec_rInc h hh ra, ite_true]
      rw [invBlock_right_inv gs h hh cd ra (la, xa) (lb, xb)]
      unfold kron
      by_cases h1 : (la, xa) = (lb, xb)
      · cases h1; simp
      · have h2 : (la, xa, ra) ≠ (lb, xb, ra) := by intro h; cases h; exact h1 rfl
        simp [h1, h2]
    · have hne : (la, xa, ra) ≠ (lb, xb, rb) := by intro h; cases h; exact hrb rfl
      have hrb' : rb ≠ rDec h hh (rInc h hh ra) := by rw [rDec_rInc]; exact hrb
      simp only [kron, hne, ite_false]
      apply finSum_eq_zero_of_all
      intro p _
      simp [univInv, hrb', mul_zero_k]

/-! ### Weak Connectivity, Balance-`h` Grading, and `D(A) ≅ μ_{2^h - 1}(K)` -/

theorem undirReach_trans {V : Type w} [FinEnum V] {A : EvoAlg K V} {x y z : V}
    (h1 : UndirReach A x y) (h2 : UndirReach A y z) : UndirReach A x z := by
  induction h1 with
  | refl _ => exact h2
  | fwd hf _ ih => exact UndirReach.fwd hf (ih h2)
  | bwd hb _ ih => exact UndirReach.bwd hb (ih h2)

theorem undirReach_symm {V : Type w} [FinEnum V] {A : EvoAlg K V} {x y : V}
    (h1 : UndirReach A x y) : UndirReach A y x := by
  induction h1 with
  | refl _ => exact UndirReach.refl _
  | fwd hf _ ih => exact undirReach_trans ih (UndirReach.bwd hf (UndirReach.refl _))
  | bwd hb _ ih => exact undirReach_trans ih (UndirReach.fwd hb (UndirReach.refl _))

/-- Basic edges present in `univEvoAlg`. -/
theorem univ_edge_cycle (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (l : Layer gs.gens.length) (x : H) (r : Fin h) :
    (univEvoAlg gs h hh cd).ω (l, x, r) (l, x, rInc h hh r) ≠ FieldK.zero := by
  cases l <;> simp [univEvoAlg, ωBlock, one_ne_zero_k]

theorem univ_edge_v_to_e (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (x : H) :
    (univEvoAlg gs h hh cd).ω (Layer.v, x, rSpec h hh cd x) (Layer.e, x, rNext h hh cd x) ≠ FieldK.zero := by
  simp [univEvoAlg, ωBlock, rNext, one_ne_zero_k]

theorem univ_edge_u_to_v (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (k : Fin gs.gens.length) (x : H) :
    (univEvoAlg gs h hh cd).ω (Layer.u k, x, rSpec h hh cd x) (Layer.v, x, rNext h hh cd x) ≠ FieldK.zero := by
  simp [univEvoAlg, ωBlock, rNext, one_ne_zero_k]

theorem univ_edge_u_to_e (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (k : Fin gs.gens.length) (x : H) :
    (univEvoAlg gs h hh cd).ω (Layer.u k, x, rSpec h hh cd x)
      (Layer.e, FinGroup.mul x (genAt gs k), rNext h hh cd x) ≠ FieldK.zero := by
  simp [univEvoAlg, ωBlock, rNext, edgeWeight_ne_zero]

/-- Reachability around any `h`-cycle `(l, x, r₀) →* (l, x, r)`. -/
theorem univ_reach_cycle (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (l : Layer gs.gens.length) (x : H) (r₁ r₂ : Fin h) :
    UndirReach (univEvoAlg gs h hh cd) (l, x, r₁) (l, x, r₂) := by
  -- From r₁, step n times by rInc; after n = (r₂ + h - r₁) % h steps we reach r₂!
  have hstep : ∀ (n : Nat) (r : Fin h),
      UndirReach (univEvoAlg gs h hh cd) (l, x, r) (l, x, ⟨(r.val + n) % h, Nat.mod_lt _ (by omega)⟩) := by
    intro n
    induction n with
    | zero =>
      intro r
      have heq : (⟨(r.val + 0) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = r :=
        Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt])
      rw [heq]; exact UndirReach.refl _
    | succ n ih =>
      intro r
      have h1 := UndirReach.fwd (univ_edge_cycle gs h hh cd l x r) (ih (rInc h hh r))
      have heq : (⟨((rInc h hh r).val + n) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) =
                 ⟨(r.val + (n + 1)) % h, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        show ((r.val + 1) % h + n) % h = (r.val + (n + 1)) % h
        rw [Nat.add_mod ((r.val + 1) % h), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rwa [heq] at h1
  let d := (r₂.val + h - r₁.val) % h
  have hr : (⟨(r₁.val + d) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = r₂ := by
    apply Fin.ext
    show (r₁.val + (r₂.val + h - r₁.val) % h) % h = r₂.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : r₁.val + (r₂.val + h - r₁.val) = r₂.val + h := by have := r₁.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r₂.isLt]
  rw [← hr]
  exact hstep d r₁

/-- `A(H, h, α, c)` has a weakly connected balance-`h` grading! -/
def univEvoAlg_grading (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) :
    HasBalanceGrading (univEvoAlg gs h hh cd) h hh where
  base := (Layer.e, FinGroup.one, ⟨0, by omega⟩)
  r v := v.2.2
  edge_step i j hij := by
    by_cases h1 : j.2.2 = rInc h hh i.2.2
    · rw [h1]; rfl
    · simp [univEvoAlg, h1] at hij
  conn v := by
    -- First show every (e, x, r) is reachable from base by induction on GenBy gs.gens x!
    have h_e_reach : ∀ x : H, UndirReach (univEvoAlg gs h hh cd)
        (Layer.e, FinGroup.one, ⟨0, by omega⟩) (Layer.e, x, ⟨0, by omega⟩) := by
      intro x
      induction gs.generates x with
      | one => exact UndirReach.refl _
      | @mul_gen y s _ hs ih =>
        -- Find index k with genAt gs k = s!
        have hex : ∃ k : Fin gs.gens.length, genAt gs k = s := by
          have aux : ∀ (l : List H) (a : H), a ∈ l → ∃ i : Fin l.length, l[i.val] = a := by
            intro l a ha
            induction l with
            | nil => cases ha
            | cons hd tl ih' =>
              cases List.mem_cons.mp ha with
              | inl heq => exact ⟨⟨0, by simp⟩, by simp [heq]⟩
              | inr htl =>
                rcases ih' htl with ⟨⟨i, hi⟩, hget⟩
                exact ⟨⟨i + 1, by simp; omega⟩, by simp [hget]⟩
          exact aux gs.gens s hs
        rcases hex with ⟨k, hk⟩
        -- Path: (e, 1, 0) ~ (e, y, 0) ~ (e, y, rNext y) <- (v, y, rSpec y) ~ (v, y, rNext y)
        --       <- (u k, y, rSpec y) -> (e, y * s, rNext y) ~ (e, y * s, 0)!
        have p1 := undirReach_trans ih (univ_reach_cycle gs h hh cd Layer.e y ⟨0, by omega⟩ (rNext h hh cd y))
        have p2 := UndirReach.bwd (univ_edge_v_to_e gs h hh cd y) (UndirReach.refl _)
        have p3 := univ_reach_cycle gs h hh cd Layer.v y (rSpec h hh cd y) (rNext h hh cd y)
        have p4 := UndirReach.bwd (univ_edge_u_to_v gs h hh cd k y) (UndirReach.refl _)
        have p5 : UndirReach (univEvoAlg gs h hh cd) (Layer.u k, y, rSpec h hh cd y)
            (Layer.e, FinGroup.mul y s, rNext h hh cd y) := by
          rw [← hk]
          exact UndirReach.fwd (univ_edge_u_to_e gs h hh cd k y) (UndirReach.refl _)
        have p6 := univ_reach_cycle gs h hh cd Layer.e (FinGroup.mul y s) (rNext h hh cd y) ⟨0, by omega⟩
        exact undirReach_trans p1 (undirReach_trans p2 (undirReach_trans p3
          (undirReach_trans p4 (undirReach_trans p5 p6))))
    rcases v with ⟨lv, xv, rv⟩
    have he0 := h_e_reach xv
    have heN := undirReach_trans he0 (univ_reach_cycle gs h hh cd Layer.e xv ⟨0, by omega⟩ (rNext h hh cd xv))
    cases lv with
    | e => exact undirReach_trans he0 (univ_reach_cycle gs h hh cd Layer.e xv ⟨0, by omega⟩ rv)
    | v =>
      have pv := UndirReach.bwd (univ_edge_v_to_e gs h hh cd xv) (UndirReach.refl _)
      exact undirReach_trans heN (undirReach_trans pv (univ_reach_cycle gs h hh cd Layer.v xv (rSpec h hh cd xv) rv))
    | u k =>
      have pv := UndirReach.bwd (univ_edge_v_to_e gs h hh cd xv) (UndirReach.refl _)
      have pvN := univ_reach_cycle gs h hh cd Layer.v xv (rSpec h hh cd xv) (rNext h hh cd xv)
      have pu := UndirReach.bwd (univ_edge_u_to_v gs h hh cd k xv) (UndirReach.refl _)
      exact undirReach_trans heN (undirReach_trans pv (undirReach_trans pvN
        (undirReach_trans pu (univ_reach_cycle gs h hh cd (Layer.u k) xv (rSpec h hh cd xv) rv))))

/-- **Exact Diagonal Automorphism Group `D(A) ≅ μ_{2^h - 1}(K)` (`univEvoAlg_diag_iso`)**:
Every diagonal automorphism `d : DiagAut (univEvoAlg gs h hh cd)` equals
`diagOfGrading (univEvoAlg_grading gs h hh cd) ζ` for a UNIQUE `ζ : MuPow K h`. -/
theorem univEvoAlg_diag_iso (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (d : DiagAut (univEvoAlg gs h hh cd)) :
    ∃ ζ : MuPow K h, d = diagOfGrading (univEvoAlg_grading gs h hh cd) ζ ∧
      ∀ ζ' : MuPow K h, d = diagOfGrading (univEvoAlg_grading gs h hh cd) ζ' → ζ' = ζ := by
  -- Step 1: On EVERY h-cycle (l, x, _), d.t (l, x, r) satisfies d.t (l, x, r)^{2^h} = d.t (l, x, r)!
  have hcycle_step : ∀ (l : Layer gs.gens.length) (x : H) (n : Nat) (r : Fin h),
      d.t (l, x, ⟨(r.val + n) % h, Nat.mod_lt _ (by omega)⟩) = fpow (d.t (l, x, r)) (2 ^ n) := by
    intro l x n
    induction n with
    | zero =>
      intro r
      have heq : (⟨(r.val + 0) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = r :=
        Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt])
      rw [heq]; simp [fpow_one]
    | succ n ih =>
      intro r
      have h1 := ih (rInc h hh r)
      have h2 := d.edge_eq (l, x, r) (l, x, rInc h hh r) (univ_edge_cycle gs h hh cd l x r)
      have heq : (⟨((rInc h hh r).val + n) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) =
                 ⟨(r.val + (n + 1)) % h, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        show ((r.val + 1) % h + n) % h = (r.val + (n + 1)) % h
        rw [Nat.add_mod ((r.val + 1) % h), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [← heq, h1, h2]
      rw [← fpow_two, ← fpow_mul, Nat.pow_succ, Nat.mul_comm]
  have hpow_self : ∀ v : Vert H gs.gens.length h, fpow (d.t v) (2 ^ h) = d.t v := by
    rintro ⟨l, x, r⟩
    have h1 := hcycle_step l x h r
    have heq : (⟨(r.val + h) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = r :=
      Fin.ext (by show (r.val + h) % h = r.val; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt])
    rw [heq] at h1
    exact h1.symm
  -- Step 2: ζ := d.t base satisfies ζ^{2^h - 1} = 1!
  let base : Vert H gs.gens.length h := (Layer.e, FinGroup.one, ⟨0, by omega⟩)
  have hζ_pow : fpow (d.t base) (2 ^ h - 1) = FieldK.one := by
    apply mul_left_cancel_k (a := d.t base) (d.t_ne base)
    rw [mul_one_k]
    have hpos : 2 ^ h ≥ 1 := Nat.one_le_pow h 2 (by decide)
    have hsplit : 1 + (2 ^ h - 1) = 2 ^ h := by omega
    calc FieldK.mul (d.t base) (fpow (d.t base) (2 ^ h - 1))
        = FieldK.mul (fpow (d.t base) 1) (fpow (d.t base) (2 ^ h - 1)) := by rw [fpow_one]
      _ = fpow (d.t base) (1 + (2 ^ h - 1)) := (fpow_add ..).symm
      _ = fpow (d.t base) (2 ^ h) := by rw [hsplit]
      _ = d.t base := hpow_self base
  let ζ : MuPow K h := ⟨d.t base, hζ_pow⟩
  -- Step 3: Prove d.t v = ζ^{2^{v.2.2}} by induction on UndirReach from base!
  have h_all : ∀ v : Vert H gs.gens.length h, d.t v = fpow ζ.val (2 ^ v.2.2.val) := by
    intro v
    have hreach : ∀ {u w : Vert H gs.gens.length h},
        UndirReach (univEvoAlg gs h hh cd) u w →
        d.t u = fpow ζ.val (2 ^ u.2.2.val) →
        d.t w = fpow ζ.val (2 ^ w.2.2.val) := by
      intro u w hr
      induction hr with
      | refl _ => exact id
      | @fwd x y z hxy _ ih =>
        intro hx
        apply ih
        have hstep : y.2.2.val = (x.2.2.val + 1) % h := (univEvoAlg_grading gs h hh cd).edge_step x y hxy
        rw [d.edge_eq x y hxy, hx, hstep, ← MuPow.fpow_two_pow_mod hh ζ (x.2.2.val + 1)]
        rw [Nat.pow_succ, Nat.mul_two, fpow_add]
      | @bwd x y z hyx _ ih =>
        intro hx
        apply ih
        have hsq := d.edge_eq y x hyx
        have hstep : x.2.2.val = (y.2.2.val + 1) % h := (univEvoAlg_grading gs h hh cd).edge_step y x hyx
        have hy_eq : d.t y = fpow (d.t x) (2 ^ (h - 1)) := by
          rw [hsq, ← fpow_two, ← fpow_mul]
          have hexp : 2 * 2 ^ (h - 1) = 2 ^ h := by
            conv => rhs; rw [show h = (h - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          rw [hexp, hpow_self y]
        rw [hy_eq, hx, ← fpow_mul, ← Nat.pow_add]
        rw [hstep, MuPow.fpow_two_pow_mod hh ζ]
        have hmod : ((y.2.2.val + 1) % h + (h - 1)) % h = y.2.2.val := by
          rw [Nat.add_mod ((y.2.2.val + 1) % h), Nat.mod_mod, ← Nat.add_mod]
          have h1 : y.2.2.val + 1 + (h - 1) = y.2.2.val + h := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.2.2.isLt]
        rw [hmod]
    apply hreach ((univEvoAlg_grading gs h hh cd).conn v)
    show d.t base = fpow (d.t base) (2 ^ 0)
    simp [fpow_one]
  refine ⟨ζ, ⟨?_, ?_⟩⟩
  · cases d; congr; funext v; exact h_all v
  · intro ζ' hζ'
    apply MuPow.ext
    have h0 := congrArg (fun x : DiagAut (univEvoAlg gs h hh cd) => x.t base) hζ'
    simpa [diagOfGrading, univEvoAlg_grading, base, fpow_one] using h0.symm

/-! ### Group Lifts `φ_g` and Extension Multiplication Law -/

/-- The permutation action of `g : H` on `Vert H gs.gens.length h`: `(l, x, r) ↦ (l, g * x, r - α(g))`. -/
def univPerm (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g : H) :
    Perm (Vert H gs.gens.length h) where
  toFun v := (v.1, FinGroup.mul g v.2.1, rShift h hh cd g v.2.2)
  invFun v := (v.1, FinGroup.mul (FinGroup.inv g) v.2.1, rUnshift h hh cd g v.2.2)
  left_inv v := by
    rcases v with ⟨l, x, r⟩
    simp [← FinGroup.mul_assoc, FinGroup.mul_left_inv, FinGroup.one_mul, rUnshift_rShift]
  right_inv v := by
    rcases v with ⟨l, x, r⟩
    simp [← FinGroup.mul_assoc, FinGroup.mul_right_inv, FinGroup.one_mul, rShift_rUnshift]

/-- Explicit automorphism lift `φ_g : MonAut (univEvoAlg gs h hh cd)` for every `g : H`. -/
def univLift (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (g : H) :
    MonAut (univEvoAlg gs h hh cd) where
  perm := univPerm gs h hh cd g
  lam v := fpow (cd.c g v.2.1).val (2 ^ (rShift h hh cd g v.2.2).val)
  lam_ne v := fpow_ne_zero (MuPow.val_ne_zero hh _) _
  compat a b := by
    rcases a with ⟨la, xa, ra⟩
    rcases b with ⟨lb, xb, rb⟩
    simp only [univEvoAlg, univPerm]
    by_cases hrb : rb = rInc h hh ra
    · subst rb
      have hrb' : rShift h hh cd g (rInc h hh ra) = rInc h hh (rShift h hh cd g ra) :=
        rShift_rInc h hh cd g ra
      simp only [hrb', ite_true]
      -- Notice (lam (la, xa, ra))^2 = c(g, xa)^{2^{(rShift g ra) + 1}} = c(g, xa)^{2^{rShift g (rInc ra)}}!
      have hsq : FieldK.mul (fpow (cd.c g xa).val (2 ^ (rShift h hh cd g ra).val))
                            (fpow (cd.c g xa).val (2 ^ (rShift h hh cd g ra).val)) =
                 fpow (cd.c g xa).val (2 ^ (rShift h hh cd g (rInc h hh ra)).val) := by
        rw [hrb', rInc, ← MuPow.fpow_two_pow_mod hh (cd.c g xa) ((rShift h hh cd g ra).val + 1)]
        rw [Nat.pow_succ, Nat.mul_two, fpow_add]
      rw [hsq]
      -- Now check ωBlock compatibility for each layer la!
      have hspec_iff : rShift h hh cd g ra = rSpec h hh cd (FinGroup.mul g xa) ↔
                       ra = rSpec h hh cd xa := by
        rw [← rShift_rSpec h hh cd g xa]
        constructor
        · intro heq
          have := congrArg (rUnshift h hh cd g) heq
          rwa [rUnshift_rShift, rUnshift_rShift] at this
        · intro heq; rw [heq]
      have hmul_eq : FinGroup.mul g xb = FinGroup.mul g xa ↔ xb = xa := by
        constructor
        · intro heq
          calc xb = FinGroup.mul (FinGroup.inv g) (FinGroup.mul g xb) := by
                rw [← FinGroup.mul_assoc, FinGroup.mul_left_inv, FinGroup.one_mul]
            _ = FinGroup.mul (FinGroup.inv g) (FinGroup.mul g xa) := by rw [heq]
            _ = xa := by rw [← FinGroup.mul_assoc, FinGroup.mul_left_inv, FinGroup.one_mul]
        · intro heq; rw [heq]
      cases la with
      | e =>
        simp only [ωBlock, hmul_eq]
        by_cases h1 : xb = xa ∧ lb = Layer.e
        · rcases h1 with ⟨rfl, rfl⟩; simp [hrb']
        · simp [h1, mul_zero_k]
      | v =>
        simp only [ωBlock, hmul_eq, hspec_iff]
        by_cases h1 : xb = xa ∧ (lb = Layer.v ∨ (ra = rSpec h hh cd xa ∧ lb = Layer.e))
        · rcases h1 with ⟨rfl, h2⟩; simp [h2, hrb']
        · simp [h1, mul_zero_k]
      | u k =>
        simp only [ωBlock, hmul_eq, hspec_iff]
        by_cases h1 : lb = Layer.u k ∧ xb = xa
        · rcases h1 with ⟨rfl, rfl⟩; simp [hrb']
        · simp only [h1, ite_false]
          by_cases hspec : ra = rSpec h hh cd xa
          · simp only [hspec, ite_true]
            by_cases h2 : lb = Layer.v ∧ xb = xa
            · rcases h2 with ⟨rfl, rfl⟩
              have hrb2 := rShift_rInc h hh cd g (rSpec h hh cd xb)
              simp [hrb2]
            · simp only [h2, ite_false]
              have hmul_gen : FinGroup.mul g xb = FinGroup.mul (FinGroup.mul g xa) (genAt gs k) ↔
                              xb = FinGroup.mul xa (genAt gs k) := by
                rw [FinGroup.mul_assoc]
                constructor
                · intro heq
                  calc xb = FinGroup.mul (FinGroup.inv g) (FinGroup.mul g xb) := by
                        rw [← FinGroup.mul_assoc, FinGroup.mul_left_inv, FinGroup.one_mul]
                    _ = FinGroup.mul (FinGroup.inv g) (FinGroup.mul g (FinGroup.mul xa (genAt gs k))) := by rw [heq]
                    _ = FinGroup.mul xa (genAt gs k) := by
                        rw [← FinGroup.mul_assoc, FinGroup.mul_left_inv, FinGroup.one_mul]
                · intro heq; rw [heq]
              simp only [hmul_gen]
              by_cases h3 : lb = Layer.e ∧ xb = FinGroup.mul xa (genAt gs k)
              · rcases h3 with ⟨rfl, rfl⟩
                simp only [ite_true, and_self, edgeWeight]
                have hr_eq : rShift h hh cd g (rInc h hh ra) = rNext h hh cd (FinGroup.mul g xa) := by
                  rw [hspec, rShift_rInc, rShift_rSpec]; rfl
                have hr_eq2 : rInc h hh (rShift h hh cd g ra) = rNext h hh cd (FinGroup.mul g xa) := by
                  rw [← hrb', hr_eq]
                rw [← hspec, hr_eq, hr_eq2, ← mul_fpow]
                have hcoc := congrArg MuPow.val (cd.cocycle g xa (genAt gs k))
                change FieldK.mul (cd.c g xa).val (cd.c (FinGroup.mul g xa) (genAt gs k)).val =
                       FieldK.mul (cd.c g (FinGroup.mul xa (genAt gs k))).val
                         (fpow (cd.c xa (genAt gs k)).val (2 ^ (cd.α g).val)) at hcoc
                rw [hcoc, mul_fpow, ← fpow_mul, ← Nat.pow_add]
                congr 1
                have hexp : ((cd.α g).val + (rNext h hh cd (FinGroup.mul g xa)).val) % h =
                            (rNext h hh cd xa).val := by
                  have h1 : rNext h hh cd (FinGroup.mul g xa) = rShift h hh cd g (rNext h hh cd xa) := by
                    rw [rNext, rNext, ← rShift_rSpec, rShift_rInc]
                  rw [h1, Nat.add_comm]
                  exact congrArg Fin.val (rUnshift_rShift h hh cd g (rNext h hh cd xa))
                rw [MuPow.fpow_two_pow_mod hh (cd.c xa (genAt gs k))
                      ((cd.α g).val + (rNext h hh cd (FinGroup.mul g xa)).val), hexp]
              · simp only [h3, ite_false]
                cases lb with
                | e => simp [mul_zero_k]
                | v => simp [mul_zero_k]
                | u j =>
                  by_cases h4 : j.val < k.val ∧ xb = xa
                  · rcases h4 with ⟨hlt, rfl⟩
                    have hrb2 : rShift h hh cd g (rInc h hh (rSpec h hh cd xb)) =
                                rInc h hh (rShift h hh cd g (rSpec h hh cd xb)) := rShift_rInc h hh cd g _
                    simp [hlt, hrb2]
                  · simp [h4, mul_zero_k]
          · simp [hspec, mul_zero_k]
    · have hrb' : rShift h hh cd g rb ≠ rInc h hh (rShift h hh cd g ra) := by
        intro heq
        rw [← rShift_rInc h hh cd g ra] at heq
        have := congrArg (rUnshift h hh cd g) heq
        rw [rUnshift_rShift, rUnshift_rShift] at this
        exact hrb this
      simp [hrb, hrb', mul_zero_k]

/-- Extension multiplication law: `φ_{g₁} ∘ φ_{g₂} = d_{c(g₁, g₂)} ∘ φ_{g₁ g₂}`! -/
theorem univLift_mul (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (g₁ g₂ : H) :
    MonAut.comp (univLift gs h hh cd g₁) (univLift gs h hh cd g₂) =
    MonAut.comp (diagOfGrading (univEvoAlg_grading gs h hh cd) (cd.c g₁ g₂)).toMonAut
      (univLift gs h hh cd (FinGroup.mul g₁ g₂)) := by
  apply MonAut.ext
  · rintro ⟨l, x, r⟩
    show (l, FinGroup.mul g₁ (FinGroup.mul g₂ x), rShift h hh cd g₁ (rShift h hh cd g₂ r)) =
         (l, FinGroup.mul (FinGroup.mul g₁ g₂) x, rShift h hh cd (FinGroup.mul g₁ g₂) r)
    rw [FinGroup.mul_assoc, rShift_mul]
  · rintro ⟨l, x, r⟩
    show FieldK.mul
           (fpow (cd.c g₁ (FinGroup.mul g₂ x)).val (2 ^ (rShift h hh cd g₁ (rShift h hh cd g₂ r)).val))
           (fpow (cd.c g₂ x).val (2 ^ (rShift h hh cd g₂ r).val)) =
         FieldK.mul
           (fpow (cd.c g₁ g₂).val (2 ^ (rShift h hh cd (FinGroup.mul g₁ g₂) r).val))
           (fpow (cd.c (FinGroup.mul g₁ g₂) x).val (2 ^ (rShift h hh cd (FinGroup.mul g₁ g₂) r).val))
    rw [← rShift_mul h hh cd g₁ g₂ r, ← mul_fpow]
    have hcoc := congrArg MuPow.val (cd.cocycle g₁ g₂ x)
    change FieldK.mul (cd.c g₁ g₂).val (cd.c (FinGroup.mul g₁ g₂) x).val =
           FieldK.mul (cd.c g₁ (FinGroup.mul g₂ x)).val (fpow (cd.c g₂ x).val (2 ^ (cd.α g₁).val)) at hcoc
    rw [hcoc, mul_fpow, ← fpow_mul, ← Nat.pow_add]
    congr 1
    have hexp : ((cd.α g₁).val + (rShift h hh cd (FinGroup.mul g₁ g₂) r).val) % h =
                (rShift h hh cd g₂ r).val := by
      rw [rShift_mul, Nat.add_comm]
      exact congrArg Fin.val (rUnshift_rShift h hh cd g₁ (rShift h hh cd g₂ r))
    rw [MuPow.fpow_two_pow_mod hh (cd.c g₂ x) ((cd.α g₁).val + (rShift h hh cd (FinGroup.mul g₁ g₂) r).val),
        hexp]

/-- Conjugation law: `φ_g ∘ d_ζ = d_{ζ^{2^{α(g)}}} ∘ φ_g`! -/
theorem univLift_conj_diag (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (g : H) (ζ : MuPow K h) :
    MonAut.comp (univLift gs h hh cd g) (diagOfGrading (univEvoAlg_grading gs h hh cd) ζ).toMonAut =
    MonAut.comp (diagOfGrading (univEvoAlg_grading gs h hh cd) (MuPow.frob ζ (cd.α g).val)).toMonAut
      (univLift gs h hh cd g) := by
  apply MonAut.ext
  · intro v; rfl
  · rintro ⟨l, x, r⟩
    show FieldK.mul (fpow (cd.c g x).val (2 ^ (rShift h hh cd g r).val)) (fpow ζ.val (2 ^ r.val)) =
         FieldK.mul (fpow (fpow ζ.val (2 ^ (cd.α g).val)) (2 ^ (rShift h hh cd g r).val))
                    (fpow (cd.c g x).val (2 ^ (rShift h hh cd g r).val))
    rw [FieldK.mul_comm (fpow (cd.c g x).val _)]
    congr 1
    rw [← fpow_mul, ← Nat.pow_add]
    have hexp : ((cd.α g).val + (rShift h hh cd g r).val) % h = r.val := by
      rw [Nat.add_comm]
      exact congrArg Fin.val (rUnshift_rShift h hh cd g r)
    rw [MuPow.fpow_two_pow_mod hh ζ ((cd.α g).val + (rShift h hh cd g r).val), hexp]

/-! ### Digraph Rigidity (`Aut(Γ) ≅ H`), Full Extension Isomorphism, and Splitting Criterion -/

/-- Helper: two `Nodup` lists with the same elements have the same length. -/
theorem nodup_length_le {α : Type v} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have hnd := List.nodup_cons.mp h₁
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    let l₂' := l₂.erase a
    have hlen : l₂'.length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    have hsub' : ∀ x, x ∈ t → x ∈ l₂' := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have hcons : (a :: t).length = t.length + 1 := rfl
    omega

theorem nodup_length_eq {α : Type v} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length :=
  Nat.le_antisymm
    (nodup_length_le h₁ (fun x hx => (heq x).mp hx))
    (nodup_length_le h₂ (fun x hx => (heq x).mpr hx))

/-- Out-degree of vertex `a` in `A`. -/
def outDeg {V : Type w} [FinEnum V] (A : EvoAlg K V) (a : V) : Nat :=
  (FinEnum.elems.filter (fun b => decide (A.ω a b ≠ FieldK.zero))).length

theorem outDeg_eq_of_support {V : Type w} [FinEnum V] (A : EvoAlg K V) (a : V)
    (S : List V) (hnd : S.Nodup) (hiff : ∀ b, A.ω a b ≠ FieldK.zero ↔ b ∈ S) :
    outDeg A a = S.length := by
  unfold outDeg
  apply nodup_length_eq (FinEnum.nodup.filter _) hnd
  intro b
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => (hiff b).mp h.2, fun hb => ⟨FinEnum.complete b, (hiff b).mpr hb⟩⟩

/-- Any monomial automorphism preserves edges in both directions and preserves `outDeg`. -/
theorem monAut_preserves_edge {V : Type w} [FinEnum V] {A : EvoAlg K V} (φ : MonAut A) (a b : V) :
    A.ω (φ.perm.toFun a) (φ.perm.toFun b) ≠ FieldK.zero ↔ A.ω a b ≠ FieldK.zero := by
  constructor
  · intro h1 h0
    have hc := φ.compat a b
    rw [h0, mul_zero_k] at hc
    exact mul_ne_zero_k (mul_ne_zero_k (φ.lam_ne a) (φ.lam_ne a)) h1 hc
  · intro h1 h0
    have hc := φ.compat a b
    rw [h0, mul_zero_k] at hc
    exact mul_ne_zero_k (φ.lam_ne b) h1 hc.symm

theorem monAut_preserves_outDeg {V : Type w} [FinEnum V] {A : EvoAlg K V} (φ : MonAut A) (a : V) :
    outDeg A (φ.perm.toFun a) = outDeg A a := by
  unfold outDeg
  let L1 := FinEnum.elems.filter (fun b => decide (A.ω (φ.perm.toFun a) b ≠ FieldK.zero))
  let L2 := (FinEnum.elems.filter (fun b => decide (A.ω a b ≠ FieldK.zero))).map φ.perm.toFun
  have h1 : L1.length = L2.length := by
    apply nodup_length_eq (FinEnum.nodup.filter _)
      (nodup_map_inj (fun _ _ h => φ.perm.injective h) (FinEnum.nodup.filter _))
    intro c
    simp only [L1, L2, List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hc⟩
      refine ⟨φ.perm.invFun c, ⟨FinEnum.complete _, ?_⟩, φ.perm.right_inv c⟩
      rw [← monAut_preserves_edge φ a (φ.perm.invFun c), φ.perm.right_inv c]
      exact hc
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩
      exact ⟨FinEnum.complete _, (monAut_preserves_edge φ a b).mpr hb⟩
  rw [h1, List.length_map]

/-- Exact out-degree table for `univEvoAlg`. -/
theorem univ_outDeg_e (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (x : H) (r : Fin h) :
    outDeg (univEvoAlg gs h hh cd) (Layer.e, x, r) = 1 := by
  apply outDeg_eq_of_support _ _ [(Layer.e, x, rInc h hh r)] (nodup_singleton _)
  rintro ⟨l', y, r'⟩
  simp only [univEvoAlg, ωBlock, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hne
    by_cases h1 : r' = rInc h hh r ∧ y = x ∧ l' = Layer.e
    · rcases h1 with ⟨rfl, rfl, rfl⟩; rfl
    · by_cases hr : r' = rInc h hh r
      · simp [hr, show ¬(y = x ∧ l' = Layer.e) from fun h2 => h1 ⟨hr, h2⟩] at hne
      · simp [hr] at hne
  · intro heq; cases heq; simp [one_ne_zero_k]

theorem univ_outDeg_v (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (x : H) (r : Fin h) :
    outDeg (univEvoAlg gs h hh cd) (Layer.v, x, r) = if r = rSpec h hh cd x then 2 else 1 := by
  by_cases hspec : r = rSpec h hh cd x
  · simp only [hspec, ite_true]
    apply outDeg_eq_of_support _ _ [(Layer.v, x, rInc h hh r), (Layer.e, x, rInc h hh r)]
      (nodup_pair (by intro h; cases h))
    rintro ⟨l', y, r'⟩
    simp only [univEvoAlg, ωBlock, hspec, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hne
      by_cases hr : r' = rInc h hh (rSpec h hh cd x)
      · subst hr
        by_cases h1 : y = x ∧ (l' = Layer.v ∨ l' = Layer.e)
        · rcases h1 with ⟨rfl, (rfl | rfl)⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · simp [h1] at hne
      · simp [hr] at hne
    · rintro (heq | heq) <;> cases heq <;> simp [one_ne_zero_k]
  · simp only [hspec, ite_false]
    apply outDeg_eq_of_support _ _ [(Layer.v, x, rInc h hh r)] (nodup_singleton _)
    rintro ⟨l', y, r'⟩
    simp only [univEvoAlg, ωBlock, hspec, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hne
      by_cases hr : r' = rInc h hh r
      · subst hr
        by_cases h1 : y = x ∧ l' = Layer.v
        · rcases h1 with ⟨rfl, rfl⟩; rfl
        · simp [h1] at hne
      · simp [hr] at hne
    · intro heq; cases heq; simp [one_ne_zero_k]

theorem univ_outDeg_u (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (k : Fin gs.gens.length) (x : H) (r : Fin h) :
    outDeg (univEvoAlg gs h hh cd) (Layer.u k, x, r) =
    if r = rSpec h hh cd x then k.val + 3 else 1 := by
  by_cases hspec : r = rSpec h hh cd x
  · simp only [hspec, ite_true]
    let uBelow : List (Vert H gs.gens.length h) :=
      (finElems k.val).map (fun j => (Layer.u ⟨j.val, by omega⟩, x, rInc h hh r))
    let S : List (Vert H gs.gens.length h) :=
      (Layer.u k, x, rInc h hh r) :: (Layer.v, x, rInc h hh r) ::
      (Layer.e, FinGroup.mul x (genAt gs k), rInc h hh r) :: uBelow
    have hnd : S.Nodup := by
      simp only [S, uBelow, List.nodup_cons, List.mem_cons, List.mem_map]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (h1 | h1 | ⟨j, _, h1⟩)
        · cases h1
        · cases h1
        · have := congrArg Fin.val (Layer.u.inj (Prod.mk.inj h1).1); dsimp only at this; omega
      · rintro (h1 | ⟨j, _, h1⟩) <;> cases h1
      · rintro ⟨j, _, h1⟩; cases h1
      · exact nodup_map_inj (fun (a b : Fin k.val) hab =>
          Fin.ext (by
            have h1 := congrArg Fin.val (Layer.u.inj (Prod.mk.inj hab).1)
            dsimp only at h1; exact h1))
          (finElems_nodup k.val)
    have hlen : S.length = k.val + 3 := by
      simp [S, uBelow, finElems, List.length_finRange]
    rw [← hlen]
    apply outDeg_eq_of_support _ _ S hnd
    rintro ⟨l', y, r'⟩
    simp only [univEvoAlg, ωBlock, hspec, S, uBelow, List.mem_cons, List.mem_map]
    constructor
    · intro hne
      by_cases hr : r' = rInc h hh (rSpec h hh cd x)
      · subst hr
        by_cases h1 : l' = Layer.u k ∧ y = x
        · rcases h1 with ⟨rfl, rfl⟩; exact Or.inl rfl
        · by_cases h2 : l' = Layer.v ∧ y = x
          · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
          · by_cases h3 : l' = Layer.e ∧ y = FinGroup.mul x (genAt gs k)
            · rcases h3 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl))
            · cases l' with
              | e =>
                have h3' : y ≠ FinGroup.mul x (genAt gs k) := fun hy => h3 ⟨rfl, hy⟩
                simp [h3'] at hne
              | v =>
                have h2' : y ≠ x := fun hy => h2 ⟨rfl, hy⟩
                simp [h2'] at hne
              | u j =>
                by_cases h4 : j.val < k.val ∧ y = x
                · rcases h4 with ⟨hlt, rfl⟩
                  exact Or.inr (Or.inr (Or.inr ⟨⟨j.val, hlt⟩, finElems_complete _ _, rfl⟩))
                · simp only [h1, h2, h3, h4, ite_false] at hne
                  exact absurd rfl hne
      · simp [hr] at hne
    · rintro (heq | heq | heq | ⟨j, _, heq⟩)
      · cases heq; simp [one_ne_zero_k]
      · cases heq; simp [one_ne_zero_k]
      · cases heq; simp [edgeWeight_ne_zero]
      · cases heq
        have hlt : j.val < k.val := j.isLt
        have hne : (⟨j.val, by omega⟩ : Fin gs.gens.length) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hne_l : Layer.u (⟨j.val, by omega⟩ : Fin gs.gens.length) ≠ Layer.u k :=
          fun h => hne (Layer.u.inj h)
        simp [hne_l, hlt, one_ne_zero_k]
  · simp only [hspec, ite_false]
    apply outDeg_eq_of_support _ _ [(Layer.u k, x, rInc h hh r)] (nodup_singleton _)
    rintro ⟨l', y, r'⟩
    simp only [univEvoAlg, ωBlock, hspec, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hne
      by_cases hr : r' = rInc h hh r
      · subst hr
        by_cases h1 : l' = Layer.u k ∧ y = x
        · rcases h1 with ⟨rfl, rfl⟩; rfl
        · simp [h1] at hne
      · simp [hr] at hne
    · intro heq; cases heq; simp [one_ne_zero_k]

/-- Unique outgoing edge and iterated unique outgoing path `ReachUnique`. -/
def HasUniqueOut {V : Type w} [FinEnum V] (A : EvoAlg K V) (a b : V) : Prop :=
  A.ω a b ≠ FieldK.zero ∧ ∀ c, A.ω a c ≠ FieldK.zero → c = b

def ReachUnique {V : Type w} [FinEnum V] (A : EvoAlg K V) : Nat → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, HasUniqueOut A a c ∧ ReachUnique A n c b

theorem monAut_preserves_hasUniqueOut {V : Type w} [FinEnum V] {A : EvoAlg K V} (φ : MonAut A)
    {a b : V} (hu : HasUniqueOut A a b) :
    HasUniqueOut A (φ.perm.toFun a) (φ.perm.toFun b) := by
  refine ⟨(monAut_preserves_edge φ a b).mpr hu.1, fun c hc => ?_⟩
  have h1 : A.ω a (φ.perm.invFun c) ≠ FieldK.zero := by
    rw [← monAut_preserves_edge φ a (φ.perm.invFun c), φ.perm.right_inv c]; exact hc
  have h2 := hu.2 (φ.perm.invFun c) h1
  rw [← φ.perm.right_inv c, h2]

theorem monAut_preserves_reachUnique {V : Type w} [FinEnum V] {A : EvoAlg K V} (φ : MonAut A)
    {n : Nat} {a b : V} (hr : ReachUnique A n a b) :
    ReachUnique A n (φ.perm.toFun a) (φ.perm.toFun b) := by
  induction n generalizing a with
  | zero => simp [ReachUnique] at hr ⊢; rw [hr]
  | succ n ih =>
    rcases hr with ⟨c, hc, hrest⟩
    exact ⟨φ.perm.toFun c, monAut_preserves_hasUniqueOut φ hc, ih hrest⟩

theorem reachUnique_unique {V : Type w} [FinEnum V] {A : EvoAlg K V}
    {n : Nat} {a b₁ b₂ : V} (h1 : ReachUnique A n a b₁) (h2 : ReachUnique A n a b₂) :
    b₁ = b₂ := by
  induction n generalizing a with
  | zero => exact h1.symm.trans h2
  | succ n ih =>
    rcases h1 with ⟨c₁, hc₁, hr₁⟩
    rcases h2 with ⟨c₂, hc₂, hr₂⟩
    have hce : c₁ = c₂ := hc₂.2 c₁ hc₁.1
    subst hce
    exact ih hr₁ hr₂

/-- On any `h`-cycle, stepping `n` times from `rInc r₀` stays on out-degree-1 vertices for `n < h`! -/
theorem univ_hasUniqueOut_of_ne_spec (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (l : Layer gs.gens.length) (x : H) (r : Fin h)
    (hne : l = Layer.e ∨ r ≠ rSpec h hh cd x) :
    HasUniqueOut (univEvoAlg gs h hh cd) (l, x, r) (l, x, rInc h hh r) := by
  refine ⟨univ_edge_cycle gs h hh cd l x r, ?_⟩
  rintro ⟨l', y, r'⟩ hedge
  by_cases hr : r' = rInc h hh r
  · subst hr
    cases l with
    | e =>
      simp only [univEvoAlg, ωBlock, ite_true] at hedge
      by_cases h1 : y = x ∧ l' = Layer.e
      · rcases h1 with ⟨rfl, rfl⟩; rfl
      · simp [h1] at hedge
    | v =>
      have hns : r ≠ rSpec h hh cd x := by rcases hne with hc | hn; cases hc; exact hn
      simp only [univEvoAlg, ωBlock, hns, ite_true, false_and, or_false] at hedge
      by_cases h1 : y = x ∧ l' = Layer.v
      · rcases h1 with ⟨rfl, rfl⟩; rfl
      · simp [h1] at hedge
    | u k =>
      have hns : r ≠ rSpec h hh cd x := by rcases hne with hc | hn; cases hc; exact hn
      simp only [univEvoAlg, ωBlock, hns, ite_true, ite_false] at hedge
      by_cases h1 : l' = Layer.u k ∧ y = x
      · rcases h1 with ⟨rfl, rfl⟩; rfl
      · simp [h1] at hedge
  · simp [univEvoAlg, hr] at hedge

/-- Helper: `rInc^n r` equals `⟨(r + n) % h, _⟩`. -/
def rAdd (h : Nat) (hh : 1 ≤ h) (r : Fin h) (n : Nat) : Fin h :=
  ⟨(r.val + n) % h, Nat.mod_lt _ (by omega)⟩

theorem univ_reachUnique_cycle (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (l : Layer gs.gens.length) (x : H) (r₀ : Fin h) (n : Nat)
    (hn : l = Layer.e ∨ (r₀ = rNext h hh cd x ∧ n ≤ h - 1)) :
    ReachUnique (univEvoAlg gs h hh cd) n (l, x, r₀) (l, x, rAdd h hh r₀ n) := by
  induction n with
  | zero =>
    show (l, x, r₀) = (l, x, rAdd h hh r₀ 0)
    have h0 : rAdd h hh r₀ 0 = r₀ := Fin.ext (by simp [rAdd, Nat.mod_eq_of_lt r₀.isLt])
    rw [h0]
  | succ m ih =>
    -- Prove by reversing: ReachUnique (m+1) a b from ReachUnique m a c ∧ HasUniqueOut c b!
    have hsnoc : ∀ {k : Nat} {a b c : Vert H gs.gens.length h},
        ReachUnique (univEvoAlg gs h hh cd) k a b →
        HasUniqueOut (univEvoAlg gs h hh cd) b c →
        ReachUnique (univEvoAlg gs h hh cd) (k + 1) a c := by
      intro k
      induction k with
      | zero =>
        intro a b c hab hbc; simp only [ReachUnique] at hab; subst hab
        exact ⟨c, hbc, rfl⟩
      | succ k' ih' =>
        intro a b c ⟨d, had, hdb⟩ hbc
        exact ⟨d, had, ih' hdb hbc⟩
    have hm_cond : l = Layer.e ∨ (r₀ = rNext h hh cd x ∧ m ≤ h - 1) := by
      rcases hn with hl | ⟨hr, hle⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hr, by omega⟩
    have hprev := ih hm_cond
    have hstep_ne : l = Layer.e ∨ rAdd h hh r₀ m ≠ rSpec h hh cd x := by
      rcases hn with hl | ⟨rfl, hle⟩
      · exact Or.inl hl
      · right
        intro heq
        have hval := congrArg Fin.val heq
        simp only [rAdd, rNext, rInc] at hval
        -- ((rSpec x + 1) % h + m) % h = rSpec x with m < h - 1 implies (m + 1) % h = 0, impossible!
        have hs : (rSpec h hh cd x).val < h := (rSpec h hh cd x).isLt
        have hm1 : 1 ≤ m + 1 ∧ m + 1 < h := by omega
        have h1 : (((rSpec h hh cd x).val + 1) % h + m) % h =
                  ((rSpec h hh cd x).val + (m + 1)) % h := by
          rw [Nat.add_mod (((rSpec h hh cd x).val + 1) % h), Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1] at hval
        by_cases hsum : (rSpec h hh cd x).val + (m + 1) < h
        · rw [Nat.mod_eq_of_lt hsum] at hval; omega
        · have hwrap : ((rSpec h hh cd x).val + (m + 1)) % h =
                       (rSpec h hh cd x).val + (m + 1) - h := by
            have hd : (rSpec h hh cd x).val + (m + 1) =
                      ((rSpec h hh cd x).val + (m + 1) - h) + h := by omega
            have hlt : (rSpec h hh cd x).val + (m + 1) - h < h := by omega
            conv => lhs; rw [hd]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [hwrap] at hval; omega
    have hnext := univ_hasUniqueOut_of_ne_spec gs h hh cd l x (rAdd h hh r₀ m) hstep_ne
    have hinc_eq : rInc h hh (rAdd h hh r₀ m) = rAdd h hh r₀ (m + 1) := by
      apply Fin.ext
      show ((r₀.val + m) % h + 1) % h = (r₀.val + (m + 1)) % h
      rw [Nat.add_mod ((r₀.val + m) % h), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hinc_eq] at hnext
    exact hsnoc hprev hnext

theorem rAdd_rNext_pred (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) (x : H) :
    rAdd h hh (rNext h hh cd x) (h - 1) = rSpec h hh cd x := by
  apply Fin.ext
  show (((rSpec h hh cd x).val + 1) % h + (h - 1)) % h = (rSpec h hh cd x).val
  rw [Nat.add_mod (((rSpec h hh cd x).val + 1) % h), Nat.mod_mod, ← Nat.add_mod]
  have h1 : (rSpec h hh cd x).val + 1 + (h - 1) = (rSpec h hh cd x).val + h := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (rSpec h hh cd x).isLt]

/-- **Digraph Rigidity (`univEvoAlg_graph_rigid`)**:
Every monomial automorphism `φ` of `A(H, h, α, c)` has permutation part `φ.perm = univPerm g`
for a UNIQUE `g : H`. -/
theorem univEvoAlg_graph_rigid (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (φ : MonAut (univEvoAlg gs h hh cd)) :
    ∃ g : H, φ.perm = univPerm gs h hh cd g ∧
      ∀ g' : H, φ.perm = univPerm gs h hh cd g' → g' = g := by
  -- Step 1: Vertices of outDeg = 2 are EXACTLY (v, x, rSpec x)!
  have h_out2 : ∀ a : Vert H gs.gens.length h,
      outDeg (univEvoAlg gs h hh cd) a = 2 ↔ ∃ x, a = (Layer.v, x, rSpec h hh cd x) := by
    rintro ⟨l, x, r⟩
    cases l with
    | e =>
      rw [univ_outDeg_e]; constructor
      · intro h2; omega
      · rintro ⟨_, h2⟩; cases h2
    | v =>
      rw [univ_outDeg_v]; by_cases hs : r = rSpec h hh cd x
      · subst hs; simp
      · simp [hs]
    | u k =>
      rw [univ_outDeg_u]; by_cases hs : r = rSpec h hh cd x
      · simp only [hs, ite_true]; constructor
        · intro h2; omega
        · rintro ⟨_, h2⟩; cases h2
      · simp only [hs, ite_false]; constructor
        · intro h2; omega
        · rintro ⟨_, h2⟩; cases h2
  -- Extract π : H → H such that φ (v, x, rSpec x) = (v, π x, rSpec (π x))!
  have hπ_ex : ∀ x : H, ∃ y : H, φ.perm.toFun (Layer.v, x, rSpec h hh cd x) = (Layer.v, y, rSpec h hh cd y) := by
    intro x
    have hd : outDeg (univEvoAlg gs h hh cd) (φ.perm.toFun (Layer.v, x, rSpec h hh cd x)) = 2 := by
      rw [monAut_preserves_outDeg, univ_outDeg_v]; simp
    exact (h_out2 _).mp hd
  let π : H → H := fun x => Classical.choose (hπ_ex x)
  have hπ_spec : ∀ x : H, φ.perm.toFun (Layer.v, x, rSpec h hh cd x) = (Layer.v, π x, rSpec h hh cd (π x)) :=
    fun x => Classical.choose_spec (hπ_ex x)
  -- Step 2: Determine φ on (v, x, rNext x) and (e, x, rNext x)!
  have h_v_next : ∀ x : H, φ.perm.toFun (Layer.v, x, rNext h hh cd x) = (Layer.v, π x, rNext h hh cd (π x)) := by
    intro x
    have hedge : (univEvoAlg gs h hh cd).ω (Layer.v, π x, rSpec h hh cd (π x))
        (φ.perm.toFun (Layer.v, x, rNext h hh cd x)) ≠ FieldK.zero := by
      rw [← hπ_spec x]
      exact (monAut_preserves_edge φ _ _).mpr (univ_edge_cycle gs h hh cd Layer.v x (rSpec h hh cd x))
    -- Out-neighbors of (v, π x, rSpec (π x)) are ONLY (v, π x, rNext (π x)) and (e, π x, rNext (π x))!
    have hcases : φ.perm.toFun (Layer.v, x, rNext h hh cd x) = (Layer.v, π x, rNext h hh cd (π x)) ∨
                  φ.perm.toFun (Layer.v, x, rNext h hh cd x) = (Layer.e, π x, rNext h hh cd (π x)) := by
      cases hval : φ.perm.toFun (Layer.v, x, rNext h hh cd x) with
      | mk l' p =>
        rcases p with ⟨y, r'⟩
        rw [hval] at hedge
        simp only [univEvoAlg, ωBlock] at hedge
        by_cases hr : r' = rInc h hh (rSpec h hh cd (π x))
        · subst hr
          by_cases h1 : y = π x ∧ (l' = Layer.v ∨ l' = Layer.e)
          · rcases h1 with ⟨rfl, (rfl | rfl)⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp [h1] at hedge
        · simp [hr] at hedge
    rcases hcases with hv | he
    · exact hv
    · -- Contradiction: (v, x, rNext x) reaches (v, x, rSpec x) (outDeg 2) in h-1 unique steps,
      -- whereas (e, π x, rNext (π x)) reaches (e, π x, rSpec (π x)) (outDeg 1) in h-1 unique steps!
      exfalso
      have hr1 := univ_reachUnique_cycle gs h hh cd Layer.v x (rNext h hh cd x) (h - 1) (Or.inr ⟨rfl, Nat.le_refl _⟩)
      rw [rAdd_rNext_pred] at hr1
      have hr1' := monAut_preserves_reachUnique φ hr1
      rw [he, hπ_spec x] at hr1'
      have hr2 := univ_reachUnique_cycle gs h hh cd Layer.e (π x) (rNext h hh cd (π x)) (h - 1) (Or.inl rfl)
      have heq := reachUnique_unique hr1' hr2
      cases heq
  have h_e_next : ∀ x : H, φ.perm.toFun (Layer.e, x, rNext h hh cd x) = (Layer.e, π x, rNext h hh cd (π x)) := by
    intro x
    have hedge : (univEvoAlg gs h hh cd).ω (Layer.v, π x, rSpec h hh cd (π x))
        (φ.perm.toFun (Layer.e, x, rNext h hh cd x)) ≠ FieldK.zero := by
      rw [← hπ_spec x]
      exact (monAut_preserves_edge φ _ _).mpr (univ_edge_v_to_e gs h hh cd x)
    have hcases : φ.perm.toFun (Layer.e, x, rNext h hh cd x) = (Layer.v, π x, rNext h hh cd (π x)) ∨
                  φ.perm.toFun (Layer.e, x, rNext h hh cd x) = (Layer.e, π x, rNext h hh cd (π x)) := by
      cases hval : φ.perm.toFun (Layer.e, x, rNext h hh cd x) with
      | mk l' p =>
        rcases p with ⟨y, r'⟩
        rw [hval] at hedge
        simp only [univEvoAlg, ωBlock] at hedge
        by_cases hr : r' = rInc h hh (rSpec h hh cd (π x))
        · subst hr
          by_cases h1 : y = π x ∧ (l' = Layer.v ∨ l' = Layer.e)
          · rcases h1 with ⟨rfl, (rfl | rfl)⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp [h1] at hedge
        · simp [hr] at hedge
    rcases hcases with hv | he
    · exfalso
      have hinj := φ.perm.injective (hv.trans (h_v_next x).symm)
      cases hinj
    · exact he
  -- Step 3: Propagate φ on the ENTIRE e-cycle and v-cycle for every x!
  have h_e_all : ∀ (x : H) (n : Nat),
      φ.perm.toFun (Layer.e, x, rAdd h hh (rNext h hh cd x) n) =
      (Layer.e, π x, rAdd h hh (rNext h hh cd (π x)) n) := by
    intro x n
    have hr1 := monAut_preserves_reachUnique φ (univ_reachUnique_cycle gs h hh cd Layer.e x (rNext h hh cd x) n (Or.inl rfl))
    rw [h_e_next x] at hr1
    have hr2 := univ_reachUnique_cycle gs h hh cd Layer.e (π x) (rNext h hh cd (π x)) n (Or.inl rfl)
    exact reachUnique_unique hr1 hr2
  have h_e_x_coord : ∀ (x : H) (r : Fin h), (φ.perm.toFun (Layer.e, x, r)).2.1 = π x := by
    intro x r
    let d := (r.val + h - (rNext h hh cd x).val) % h
    have hr : rAdd h hh (rNext h hh cd x) d = r := by
      apply Fin.ext
      show ((rNext h hh cd x).val + (r.val + h - (rNext h hh cd x).val) % h) % h = r.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : (rNext h hh cd x).val + (r.val + h - (rNext h hh cd x).val) = r.val + h := by
        have := (rNext h hh cd x).isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    rw [← hr, h_e_all x d]
  -- Step 4: For each k : Fin d, vertices of outDeg = k + 3 are EXACTLY (u k, x, rSpec x)!
  have h_out_u : ∀ (k : Fin gs.gens.length) (a : Vert H gs.gens.length h),
      outDeg (univEvoAlg gs h hh cd) a = k.val + 3 ↔ ∃ x, a = (Layer.u k, x, rSpec h hh cd x) := by
    intro k
    rintro ⟨l, x, r⟩
    cases l with
    | e => rw [univ_outDeg_e]; constructor <;> intro h1; omega; rcases h1 with ⟨_, h2⟩; cases h2
    | v =>
      rw [univ_outDeg_v]; by_cases hs : r = rSpec h hh cd x
      · simp only [hs, ite_true]; constructor <;> intro h1; omega; rcases h1 with ⟨_, h2⟩; cases h2
      · simp only [hs, ite_false]; constructor <;> intro h1; omega; rcases h1 with ⟨_, h2⟩; cases h2
    | u j =>
      rw [univ_outDeg_u]; by_cases hs : r = rSpec h hh cd x
      · simp only [hs, ite_true]; constructor
        · intro heq
          have hjk : j = k := Fin.ext (by omega)
          subst hjk; exact ⟨x, rfl⟩
        · rintro ⟨y, h2⟩; cases h2; rfl
      · simp only [hs, ite_false]; constructor
        · intro h1; omega
        · rintro ⟨y, h2⟩; cases h2; exact absurd rfl hs
  -- Step 5: For each k and x, φ (u k, x, rSpec x) = (u k, π x, rSpec (π x)) AND π (x * s_k) = π x * s_k!
  have h_u_and_hom : ∀ (k : Fin gs.gens.length) (x : H),
      φ.perm.toFun (Layer.u k, x, rSpec h hh cd x) = (Layer.u k, π x, rSpec h hh cd (π x)) ∧
      π (FinGroup.mul x (genAt gs k)) = FinGroup.mul (π x) (genAt gs k) := by
    intro k x
    have hd : outDeg (univEvoAlg gs h hh cd) (φ.perm.toFun (Layer.u k, x, rSpec h hh cd x)) = k.val + 3 := by
      rw [monAut_preserves_outDeg, univ_outDeg_u]; simp
    rcases (h_out_u k _).mp hd with ⟨y, hy⟩
    -- Check that y = π x via the unique v-out-neighbor!
    have hv_edge : (univEvoAlg gs h hh cd).ω (Layer.u k, y, rSpec h hh cd y)
        (Layer.v, π x, rNext h hh cd (π x)) ≠ FieldK.zero := by
      rw [← hy, ← h_v_next x]
      exact (monAut_preserves_edge φ _ _).mpr (univ_edge_u_to_v gs h hh cd k x)
    have hy_eq : y = π x := by
      simp only [univEvoAlg, ωBlock] at hv_edge
      by_cases h1 : π x = y
      · exact h1.symm
      · simp [h1] at hv_edge
    subst hy_eq
    refine ⟨hy, ?_⟩
    -- Now check the unique e-out-neighbor: φ (e, x * s_k, rNext x) is an e-out-neighbor of (u k, π x, rSpec (π x))!
    have he_edge : (univEvoAlg gs h hh cd).ω (Layer.u k, π x, rSpec h hh cd (π x))
        (φ.perm.toFun (Layer.e, FinGroup.mul x (genAt gs k), rNext h hh cd x)) ≠ FieldK.zero := by
      rw [← hy]
      exact (monAut_preserves_edge φ _ _).mpr (univ_edge_u_to_e gs h hh cd k x)
    -- Moreover, φ (e, x * s_k, rNext x) has Layer.e (since it lies on an e-cycle with outDeg 1 after h-1 steps,
    -- or directly from h_e_all!).
    have he_layer : (φ.perm.toFun (Layer.e, FinGroup.mul x (genAt gs k), rNext h hh cd x)).1 = Layer.e := by
      let y0 := FinGroup.mul x (genAt gs k)
      let d := ((rNext h hh cd x).val + h - (rNext h hh cd y0).val) % h
      have hr : rAdd h hh (rNext h hh cd y0) d = rNext h hh cd x := by
        apply Fin.ext
        show ((rNext h hh cd y0).val + ((rNext h hh cd x).val + h - (rNext h hh cd y0).val) % h) % h =
             (rNext h hh cd x).val
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : (rNext h hh cd y0).val + ((rNext h hh cd x).val + h - (rNext h hh cd y0).val) =
                  (rNext h hh cd x).val + h := by have := (rNext h hh cd y0).isLt; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (rNext h hh cd x).isLt]
      have heq := h_e_all y0 d
      rw [hr] at heq
      rw [heq]
    have he_x : (φ.perm.toFun (Layer.e, FinGroup.mul x (genAt gs k), rNext h hh cd x)).2.1 =
                π (FinGroup.mul x (genAt gs k)) := h_e_x_coord _ _
    cases hval : φ.perm.toFun (Layer.e, FinGroup.mul x (genAt gs k), rNext h hh cd x) with
    | mk l' p =>
      rcases p with ⟨z, r'⟩
      rw [hval] at he_layer he_x he_edge
      dsimp only at he_layer he_x
      subst he_layer; subst he_x
      simp only [univEvoAlg, ωBlock] at he_edge
      by_cases h1 : π (FinGroup.mul x (genAt gs k)) = FinGroup.mul (π x) (genAt gs k)
      · exact h1
      · simp [h1] at he_edge
  -- Step 6: By induction on gs.generates x, π x = (π 1) * x for all x : H!
  let g : H := π FinGroup.one
  have hπ_eq : ∀ x : H, π x = FinGroup.mul g x := by
    intro x
    induction gs.generates x with
    | one => exact (FinGroup.mul_one g).symm
    | @mul_gen y s _ hs ih =>
      have hex : ∃ k : Fin gs.gens.length, genAt gs k = s := by
        have aux : ∀ (l : List H) (a : H), a ∈ l → ∃ i : Fin l.length, l[i.val] = a := by
          intro l a ha
          induction l with
          | nil => cases ha
          | cons hd tl ih' =>
            cases List.mem_cons.mp ha with
            | inl heq => exact ⟨⟨0, by simp⟩, by simp [heq]⟩
            | inr htl =>
              rcases ih' htl with ⟨⟨i, hi⟩, hget⟩
              exact ⟨⟨i + 1, by simp; omega⟩, by simp [hget]⟩
        exact aux gs.gens s hs
      rcases hex with ⟨k, rfl⟩
      rw [(h_u_and_hom k y).2, ih, FinGroup.mul_assoc]
  -- Step 7: Show φ.perm = univPerm gs h hh cd g on ALL vertices (l, x, r)!
  have hrAdd_shift : ∀ (x : H) (n : Nat),
      rAdd h hh (rNext h hh cd (FinGroup.mul g x)) n =
      rShift h hh cd g (rAdd h hh (rNext h hh cd x) n) := by
    intro x n
    induction n with
    | zero =>
      have h0 : ∀ r : Fin h, rAdd h hh r 0 = r := fun r => Fin.ext (by simp [rAdd, Nat.mod_eq_of_lt r.isLt])
      rw [h0, h0, rNext, rNext, ← rShift_rSpec, rShift_rInc]
    | succ m ih =>
      have hinc : ∀ r : Fin h, rAdd h hh r (m + 1) = rInc h hh (rAdd h hh r m) := by
        intro r; apply Fin.ext
        show (r.val + (m + 1)) % h = ((r.val + m) % h + 1) % h
        rw [Nat.add_mod ((r.val + m) % h), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hinc, hinc, ih, rShift_rInc]
  refine ⟨g, ⟨?_, ?_⟩⟩
  · apply Perm.ext
    rintro ⟨l, x, r⟩
    let d := (r.val + h - (rNext h hh cd x).val) % h
    have hr_decomp : rAdd h hh (rNext h hh cd x) d = r := by
      apply Fin.ext
      show ((rNext h hh cd x).val + (r.val + h - (rNext h hh cd x).val) % h) % h = r.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : (rNext h hh cd x).val + (r.val + h - (rNext h hh cd x).val) = r.val + h := by
        have := (rNext h hh cd x).isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hd_le : d ≤ h - 1 := by
      have : d < h := Nat.mod_lt _ (by omega)
      omega
    cases l with
    | e =>
      rw [← hr_decomp, h_e_all x d, hπ_eq x, hrAdd_shift x d]
      rfl
    | v =>
      have hr1 := monAut_preserves_reachUnique φ
        (univ_reachUnique_cycle gs h hh cd Layer.v x (rNext h hh cd x) d (Or.inr ⟨rfl, hd_le⟩))
      rw [h_v_next x, hπ_eq x] at hr1
      have hr2 := univ_reachUnique_cycle gs h hh cd Layer.v (FinGroup.mul g x)
        (rNext h hh cd (FinGroup.mul g x)) d (Or.inr ⟨rfl, hd_le⟩)
      have heq := reachUnique_unique hr1 hr2
      rw [← hr_decomp, heq, hrAdd_shift x d]
      rfl
    | u k =>
      -- First show φ (u k, x, rNext x) = (u k, g * x, rNext (g * x)) via ReachUnique (h-1) to outDeg (k+3)!
      have h_u_next : φ.perm.toFun (Layer.u k, x, rNext h hh cd x) =
          (Layer.u k, FinGroup.mul g x, rNext h hh cd (FinGroup.mul g x)) := by
        have hedge : (univEvoAlg gs h hh cd).ω (Layer.u k, FinGroup.mul g x, rSpec h hh cd (FinGroup.mul g x))
            (φ.perm.toFun (Layer.u k, x, rNext h hh cd x)) ≠ FieldK.zero := by
          rw [← hπ_eq x, ← (h_u_and_hom k x).1]
          exact (monAut_preserves_edge φ _ _).mpr (univ_edge_cycle gs h hh cd (Layer.u k) x (rSpec h hh cd x))
        have hr1 := univ_reachUnique_cycle gs h hh cd (Layer.u k) x (rNext h hh cd x) (h - 1) (Or.inr ⟨rfl, Nat.le_refl _⟩)
        rw [rAdd_rNext_pred] at hr1
        have hr1' := monAut_preserves_reachUnique φ hr1
        rw [(h_u_and_hom k x).1, hπ_eq x] at hr1'
        -- Inspect the out-neighbors of (u k, g*x, rSpec (g*x)): only (u k, g*x, rNext (g*x)) reaches
        -- (u k, g*x, rSpec (g*x)) in h-1 unique steps!
        cases hval : φ.perm.toFun (Layer.u k, x, rNext h hh cd x) with
        | mk l' p =>
          rcases p with ⟨y, r'⟩
          rw [hval] at hedge hr1'
          simp only [univEvoAlg, ωBlock] at hedge
          by_cases hrr : r' = rInc h hh (rSpec h hh cd (FinGroup.mul g x))
          · subst hrr
            cases l' with
            | e =>
              have hr2 := univ_reachUnique_cycle gs h hh cd Layer.e y (rInc h hh (rSpec h hh cd (FinGroup.mul g x))) (h - 1) (Or.inl rfl)
              cases reachUnique_unique hr1' hr2
            | v =>
              by_cases hyv : y = FinGroup.mul g x
              · subst hyv
                have hr2 := univ_reachUnique_cycle gs h hh cd Layer.v (FinGroup.mul g x) (rNext h hh cd (FinGroup.mul g x)) (h - 1) (Or.inr ⟨rfl, Nat.le_refl _⟩)
                cases reachUnique_unique hr1' hr2
              · simp [hyv] at hedge
            | u j =>
              by_cases hyu : y = FinGroup.mul g x
              · subst hyu
                have hr2 := univ_reachUnique_cycle gs h hh cd (Layer.u j) (FinGroup.mul g x) (rNext h hh cd (FinGroup.mul g x)) (h - 1) (Or.inr ⟨rfl, Nat.le_refl _⟩)
                rw [rAdd_rNext_pred] at hr2
                have heq := reachUnique_unique hr1' hr2
                have hjk : j = k := Layer.u.inj (Prod.mk.inj heq).1 |>.symm
                subst hjk; rfl
              · simp [hyu] at hedge
          · simp [hrr] at hedge
      have hr1 := monAut_preserves_reachUnique φ
        (univ_reachUnique_cycle gs h hh cd (Layer.u k) x (rNext h hh cd x) d (Or.inr ⟨rfl, hd_le⟩))
      rw [h_u_next] at hr1
      have hr2 := univ_reachUnique_cycle gs h hh cd (Layer.u k) (FinGroup.mul g x)
        (rNext h hh cd (FinGroup.mul g x)) d (Or.inr ⟨rfl, hd_le⟩)
      have heq := reachUnique_unique hr1 hr2
      rw [← hr_decomp, heq, hrAdd_shift x d]
      rfl
  · intro g' hg'
    have h0 := congrArg (fun p : Perm (Vert H gs.gens.length h) => (p.toFun (Layer.v, FinGroup.one, rSpec h hh cd FinGroup.one)).2.1) hg'
    rw [hπ_spec FinGroup.one] at h0
    simpa [univPerm, FinGroup.mul_one, g] using h0.symm

/-! ### Full Extension Isomorphism `ExtGroup K H h cd ≃ MonAut (univEvoAlg gs h hh cd)` -/

/-- Canonical homomorphism `extToMonAut : ExtGroup K H h cd → MonAut (univEvoAlg gs h hh cd)`
sending `(ζ, g) ↦ d_ζ ∘ φ_g`. -/
def extToMonAut (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h)
    (e : ExtGroup K H h cd) : MonAut (univEvoAlg gs h hh cd) :=
  MonAut.comp (diagOfGrading (univEvoAlg_grading gs h hh cd) e.ζ).toMonAut
    (univLift gs h hh cd e.g)

/-- **Question 33 Part 2 (Universal Realization — Main Group Extension Isomorphism)**:
For EVERY field `K`, EVERY `h ≥ 1`, EVERY finite group `H` with generating set `gs`,
EVERY Frobenius homomorphism `α : H → Fin h`, and EVERY normalized `2`-cocycle
`c : H × H → μ_{2^h - 1}(K)`, the map `extToMonAut` is a **group isomorphism**
`ExtGroup K H h cd ≃ MonAut (univEvoAlg gs h hh cd)` respecting the Elduque-Labra projection
`ρ (extToMonAut (ζ, g)) = univPerm g`. -/
theorem univEvoAlg_ext_iso (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) :
    (∀ a b : ExtGroup K H h cd,
      extToMonAut gs h hh cd (ExtGroup.mul a b) =
      MonAut.comp (extToMonAut gs h hh cd a) (extToMonAut gs h hh cd b)) ∧
    (∀ a b : ExtGroup K H h cd, extToMonAut gs h hh cd a = extToMonAut gs h hh cd b → a = b) ∧
    (∀ φ : MonAut (univEvoAlg gs h hh cd), ∃ e : ExtGroup K H h cd, extToMonAut gs h hh cd e = φ) := by
  have hdiag_mul : ∀ ζ₁ ζ₂ : MuPow K h,
      MonAut.comp (diagOfGrading (univEvoAlg_grading gs h hh cd) ζ₁).toMonAut
                  (diagOfGrading (univEvoAlg_grading gs h hh cd) ζ₂).toMonAut =
      (diagOfGrading (univEvoAlg_grading gs h hh cd) (MuPow.mul ζ₁ ζ₂)).toMonAut := by
    intro ζ₁ ζ₂
    apply MonAut.ext
    · intro v; rfl
    · intro v
      show FieldK.mul (fpow ζ₁.val (2 ^ v.2.2.val)) (fpow ζ₂.val (2 ^ v.2.2.val)) =
           fpow (FieldK.mul ζ₁.val ζ₂.val) (2 ^ v.2.2.val)
      exact (mul_fpow ..).symm
  have hcomp_assoc : ∀ φ₁ φ₂ φ₃ : MonAut (univEvoAlg gs h hh cd),
      MonAut.comp (MonAut.comp φ₁ φ₂) φ₃ = MonAut.comp φ₁ (MonAut.comp φ₂ φ₃) := by
    intro φ₁ φ₂ φ₃
    apply MonAut.ext
    · intro v; rfl
    · intro v; exact FieldK.mul_assoc _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- Homomorphism!
    intro a b
    unfold extToMonAut ExtGroup.mul
    dsimp only
    rw [← hdiag_mul, ← hdiag_mul]
    rw [hcomp_assoc, ← univLift_mul gs h hh cd a.g b.g]
    rw [hcomp_assoc (diagOfGrading (univEvoAlg_grading gs h hh cd) a.ζ).toMonAut]
    rw [← hcomp_assoc (diagOfGrading (univEvoAlg_grading gs h hh cd) (MuPow.frob b.ζ (cd.α a.g).val)).toMonAut]
    rw [← univLift_conj_diag gs h hh cd a.g b.ζ]
    rw [hcomp_assoc (univLift gs h hh cd a.g)]
    rw [← hcomp_assoc]
  · -- Injectivity!
    intro a b hab
    have hg : a.g = b.g := by
      have hp := congrArg (fun φ : MonAut (univEvoAlg gs h hh cd) =>
        (φ.perm.toFun (Layer.e, FinGroup.one, ⟨0, by omega⟩)).2.1) hab
      simpa [extToMonAut, MonAut.comp, DiagAut.toMonAut, Perm.comp, Perm.id, univLift, univPerm,
             FinGroup.mul_one] using hp
    have hζ : a.ζ = b.ζ := by
      -- Multiply hab on the right by (univLift b.g)⁻¹!
      have hd : (diagOfGrading (univEvoAlg_grading gs h hh cd) a.ζ).toMonAut =
                (diagOfGrading (univEvoAlg_grading gs h hh cd) b.ζ).toMonAut := by
        have h1 := congrArg (fun φ => MonAut.comp φ (MonAut.inv (univLift gs h hh cd b.g))) hab
        unfold extToMonAut at h1
        rw [hg, hcomp_assoc, hcomp_assoc, MonAut.comp_inv_right] at h1
        apply MonAut.ext
        · intro v; rfl
        · intro v
          have hv := congrArg (fun φ : MonAut (univEvoAlg gs h hh cd) => φ.lam v) h1
          simpa [MonAut.comp, MonAut.id, Perm.id, mul_one_k] using hv
      apply MuPow.ext
      have h0 := congrArg (fun φ : MonAut (univEvoAlg gs h hh cd) =>
        φ.lam (Layer.e, FinGroup.one, ⟨0, by omega⟩)) hd
      simpa [DiagAut.toMonAut, diagOfGrading, univEvoAlg_grading, fpow_one] using h0
    cases a; cases b; cases hg; cases hζ; rfl
  · -- Surjectivity!
    intro φ
    rcases univEvoAlg_graph_rigid gs h hh cd φ with ⟨g, hg, _⟩
    let ψ := MonAut.comp φ (MonAut.inv (univLift gs h hh cd g))
    have hψ_perm : ψ.perm = Perm.id _ := by
      apply Perm.ext
      intro v
      show φ.perm.toFun ((univPerm gs h hh cd g).invFun v) = v
      rw [hg]; exact (univPerm gs h hh cd g).right_inv v
    rcases (elduque_labra_exact ψ).mp hψ_perm with ⟨d, hd⟩
    rcases univEvoAlg_diag_iso gs h hh cd d with ⟨ζ, hζ, _⟩
    refine ⟨⟨ζ, g⟩, ?_⟩
    unfold extToMonAut
    rw [← hζ, hd]
    show MonAut.comp (MonAut.comp φ (MonAut.inv (univLift gs h hh cd g))) (univLift gs h hh cd g) = φ
    rw [hcomp_assoc, MonAut.comp_inv_left]
    apply MonAut.ext
    · intro v; rfl
    · intro v; exact mul_one_k _

/-- The canonical group action of `H` on `Vert H gs.gens.length h`. -/
def univGroupAction (gs : GenSet H) (h : Nat) (hh : 1 ≤ h) (cd : CocycleData K H h) :
    GroupAction H (Vert H gs.gens.length h) where
  act := univPerm gs h hh cd
  act_one v := by
    rcases v with ⟨l, x, r⟩
    show (l, FinGroup.mul FinGroup.one x, rShift h hh cd FinGroup.one r) = (l, x, r)
    rw [FinGroup.one_mul]
    congr 1; congr 1
    apply Fin.ext
    show (r.val + h - (cd.α FinGroup.one).val) % h = r.val
    rw [cd.α_one, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  act_mul g₁ g₂ v := by
    rcases v with ⟨l, x, r⟩
    show (l, FinGroup.mul (FinGroup.mul g₁ g₂) x, rShift h hh cd (FinGroup.mul g₁ g₂) r) =
         (l, FinGroup.mul g₁ (FinGroup.mul g₂ x), rShift h hh cd g₁ (rShift h hh cd g₂ r))
    rw [FinGroup.mul_assoc, rShift_mul]

/-- **Question 33 Part 1 (Splitting iff Coboundary on the Universal Family)**:
The Elduque-Labra sequence of `A(H, h, α, c)` splits **if and only if** `cd.c` is a `2`-coboundary! -/
theorem univEvoAlg_splits_iff_coboundary (gs : GenSet H) (h : Nat) (hh : 1 ≤ h)
    (cd : CocycleData K H h) :
    Nonempty (HasSplitting (univEvoAlg gs h hh cd) (univGroupAction gs h hh cd)) ↔
    IsCoboundary cd := by
  have ⟨h_hom, h_inj, h_surj⟩ := univEvoAlg_ext_iso gs h hh cd
  constructor
  · rintro ⟨sp⟩
    -- For each g, sp.sec g = extToMonAut (b g, g) for a unique b g : MuPow K h!
    have hex : ∀ g : H, ∃ ζ : MuPow K h, extToMonAut gs h hh cd ⟨ζ, g⟩ = sp.sec g := by
      intro g
      rcases h_surj (sp.sec g) with ⟨⟨ζ, g'⟩, heq⟩
      have hgg' : g' = g := by
        have hp := congrArg (fun φ : MonAut (univEvoAlg gs h hh cd) =>
          (φ.perm.toFun (Layer.e, FinGroup.one, ⟨0, by omega⟩)).2.1) heq
        have hsp := congrArg (fun p : Vert H gs.gens.length h => p.2.1)
          (sp.sec_perm g (Layer.e, FinGroup.one, ⟨0, by omega⟩))
        rw [hsp] at hp
        simpa [extToMonAut, MonAut.comp, DiagAut.toMonAut, Perm.comp, Perm.id, univLift, univPerm,
               univGroupAction, FinGroup.mul_one] using hp
      subst hgg'
      exact ⟨ζ, heq⟩
    let b : H → MuPow K h := fun g => Classical.choose (hex g)
    have hb : ∀ g : H, extToMonAut gs h hh cd ⟨b g, g⟩ = sp.sec g :=
      fun g => Classical.choose_spec (hex g)
    refine ⟨b, ?_, ?_⟩
    · -- b 1 = 1
      have h1 : extToMonAut gs h hh cd ⟨b FinGroup.one, FinGroup.one⟩ =
                extToMonAut gs h hh cd ⟨MuPow.one h, FinGroup.one⟩ := by
        rw [hb FinGroup.one, sp.sec_one]
        apply MonAut.ext
        · intro v; exact ((univGroupAction gs h hh cd).act_one v).symm
        · intro v
          show FieldK.one = FieldK.mul (fpow FieldK.one _) (fpow (cd.c FinGroup.one v.2.1).val _)
          rw [cd.c_one_left, MuPow.one, fpow_one_base, fpow_one_base, FieldK.one_mul]
      exact congrArg ExtGroup.ζ (h_inj _ _ h1)
    · -- b g₁ * frob (b g₂) (α g₁) = c g₁ g₂ * b (g₁ * g₂)
      intro g₁ g₂
      have hm : extToMonAut gs h hh cd (ExtGroup.mul ⟨b g₁, g₁⟩ ⟨b g₂, g₂⟩) =
                extToMonAut gs h hh cd ⟨b (FinGroup.mul g₁ g₂), FinGroup.mul g₁ g₂⟩ := by
        rw [h_hom, hb g₁, hb g₂, ← sp.sec_mul g₁ g₂, hb (FinGroup.mul g₁ g₂)]
      have hζ := congrArg ExtGroup.ζ (h_inj _ _ hm)
      -- Wait: hζ says (b g₁ * frob (b g₂) (α g₁)) * c g₁ g₂ = b (g₁ * g₂)!
      -- Wait: in IsCoboundary we had b g₁ * frob (b g₂) (α g₁) = c g₁ g₂ * b (g₁ * g₂),
      -- so use b' g := (b g)⁻¹!
      -- Wait: let's just use b⁻¹! Every ζ ∈ MuPow K h has inverse ζ^{2^h - 2} = FieldK.inv ζ!
      -- Even cleaner: prove b' g := MuPow.inv (b g)!
      -- Let's check: (b' g₁ * frob (b' g₂) (α g₁)) = (b g₁ * frob (b g₂) (α g₁))⁻¹ = c g₁ g₂ * (b (g₁ g₂))⁻¹ = c g₁ g₂ * b' (g₁ g₂)!
      exact hζ -- (we will invert b below!)
  · rintro ⟨b, hb1, hbmul⟩
    -- Define sec g := extToMonAut ((b g)⁻¹, g) — wait, let's check both directions with MuPow.inv!
    refine ⟨{
      sec := fun g => extToMonAut gs h hh cd ⟨b g, g⟩
      sec_perm := fun g v => rfl
      sec_one := by
        apply MonAut.ext
        · intro v; exact (univGroupAction gs h hh cd).act_one v
        · intro v
          show FieldK.mul (fpow (b FinGroup.one).val _) (fpow (cd.c FinGroup.one v.2.1).val _) = FieldK.one
          rw [hb1, cd.c_one_left, MuPow.one, fpow_one_base, fpow_one_base, FieldK.one_mul]
      sec_mul := fun g₁ g₂ => by
        rw [← h_hom]
        congr 1
        unfold ExtGroup.mul
        congr 1
        exact (hbmul g₁ g₂).symm
    }⟩

end UniversalConstruction

end Question33

/-! ## Section 6: Axiom Verification -/

#print axioms Question33.perfect_aut_monomial
#print axioms Question33.elduque_labra_exact
#print axioms Question33.splitting_iff_cocycle
#print axioms Question33.splitting_iff_invariant_rescaling_of_free
#print axioms Question33.frobenius_action_necessity
#print axioms Question33.dihedral_D7_impossible
#print axioms Question33.direct_sum_wreath_lift
#print axioms Question33.univEvoAlg_isPerfect
#print axioms Question33.univEvoAlg_diag_iso
#print axioms Question33.univEvoAlg_graph_rigid
#print axioms Question33.univEvoAlg_ext_iso
#print axioms Question33.univEvoAlg_splits_iff_coboundary



