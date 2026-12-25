/-!
# Complete Resolution of Question 21 (Counting Asymptotics) of arXiv:2610.22248

We prove from first principles in standalone Lean 4 (`Init`-only, zero external imports)
that for every finite field `K` of cardinality `q >= 2`, the number `E_n(K)` of
isomorphism classes of all (not necessarily perfect) `n`-dimensional evolution
`K`-algebras satisfies the asymptotic formula

  `E_n(K) ~ q^(n^2) / (n! * (q - 1)^n)`  as `n -> infinity`.

More precisely, for every rational `eps = epsNum / epsDen > 0`, there exists `N : Nat`
such that for all `n >= N`:
  `(epsDen - epsNum) * q^(n*n) <= epsDen * (n! * (q - 1)^n) * E_n(K)`
and
  `epsDen * (n! * (q - 1)^n) * E_n(K) <= (epsDen + epsNum) * q^(n*n)`.

The proof has two halves:
1. Upper bound via Burnside's lemma on the monomial group `G_n = S_n ⋉ (K^*)^n`,
   using a fixed-point-free functional graph inequality and cycle decomposition on
   off-fixed pairs to bound `∑_{g ≠ 1} |Fix(g)| / q^(n^2) -> 0`.
2. Lower bound via a cardinality-based Minimum-Weight Uniqueness Criterion:
   if `|ker(M)| <= q^r` and every nonzero `w ∈ ker(M)` has Hamming weight `>= r + 2`,
   then the natural basis of `(K^n, *_M)` is unique up to permutation and scaling.
   Row-orthogonality counting and a union bound show that almost all matrices in `M_n(K)`
   satisfy this criterion as `n -> infinity`.
-/

set_option autoImplicit false

namespace EvoAsymptotics

/-! ## Section 1: Elementary `Nat` and `List` Helpers -/

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem natFact_le_pow (n : Nat) : natFact n ≤ n ^ n := by
  induction n with
  | zero => simp [natFact]
  | succ k ih =>
    have h1 : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    have h2 : natFact k ≤ (k + 1) ^ k := Nat.le_trans ih h1
    calc
      natFact (k + 1) = (k + 1) * natFact k := rfl
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left (k + 1) h2
      _ = (k + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

def listSum (l : List Nat) : Nat :=
  l.foldr (· + ·) 0

@[simp] theorem listSum_nil : listSum [] = 0 := rfl
@[simp] theorem listSum_cons (a : Nat) (l : List Nat) : listSum (a :: l) = a + listSum l := rfl

theorem listSum_append (l1 l2 : List Nat) : listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [List.cons_append, listSum_cons, ih, Nat.add_assoc]

theorem listSum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : listSum (l.map f) ≤ listSum (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons]
    have ha : f a ≤ g a := h a (List.Mem.head t)
    have ht : listSum (t.map f) ≤ listSum (t.map g) :=
      ih (fun x hx => h x (List.Mem.tail a hx))
    exact Nat.add_le_add ha ht

theorem listSum_map_const {α : Type} (l : List α) (c : Nat) :
    listSum (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp
  | cons _ t ih =>
    simp only [List.map_cons, listSum_cons, List.length_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm]

theorem listSum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih]
    omega

theorem listSum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih, Nat.mul_add]

theorem listSum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSum (l.map (fun x => f x * c)) = listSum (l.map f) * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih, Nat.add_mul]

theorem listSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    listSum (la.map (fun a => listSum (lb.map (fun b => f a b)))) =
    listSum (lb.map (fun b => listSum (la.map (fun a => f a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, listSum_nil]
    have h0 : listSum (lb.map (fun _ => 0)) = lb.length * 0 := listSum_map_const lb 0
    omega
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [← listSum_map_add]

/-- A finite enumeration of a type `α`. -/
structure FinEnum (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x : α, x ∈ elems

theorem length_le_of_nodup_sub {α : Type} {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have hnot : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha : a ∈ l2 := hsub a (List.Mem.head t)
    -- split l2 at a
    have hsplit : ∃ l2a l2b, l2 = l2a ++ a :: l2b := List.append_of_mem ha
    rcases hsplit with ⟨l2a, l2b, rfl⟩
    have hsub_t : ∀ x ∈ t, x ∈ l2a ++ l2b := by
      intro x hx
      have hx2 : x ∈ l2a ++ a :: l2b := hsub x (List.Mem.tail a hx)
      rcases List.mem_append.mp hx2 with h1 | h2
      · exact List.mem_append_left l2b h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact absurd hx hnot
        · exact List.mem_append_right l2a h3
    have hle := ih hnd_t hsub_t
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

theorem length_eq_of_nodup_equiv {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length :=
  Nat.le_antisymm
    (length_le_of_nodup_sub h1 (fun x hx => (hiff x).mp hx))
    (length_le_of_nodup_sub h2 (fun x hx => (hiff x).mpr hx))

theorem length_le_of_surj {α β : Type} (la : List α) (lb : List β) (f : α → β)
    (hnd : lb.Nodup) (hsurj : ∀ y ∈ lb, ∃ x ∈ la, f x = y) :
    lb.length ≤ la.length := by
  have hsub : ∀ y ∈ lb, y ∈ la.map f := by
    intro y hy
    rcases hsurj y hy with ⟨x, hx, rfl⟩
    exact List.mem_map_of_mem hx
  have h1 := length_le_of_nodup_sub hnd hsub
  rw [List.length_map] at h1
  exact h1

theorem length_le_of_inj {α β : Type} (la : List α) (lb : List β) (f : α → β)
    (hnd : la.Nodup) (hinj : ∀ x1 ∈ la, ∀ x2 ∈ la, f x1 = f x2 → x1 = x2)
    (hmap : ∀ x ∈ la, f x ∈ lb) :
    la.length ≤ lb.length := by
  have hnd_map : (la.map f).Nodup := by
    induction la with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.nodup_cons]
      have hnot : a ∉ t := (List.nodup_cons.mp hnd).1
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      constructor
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
        have hba : b = a := hinj b (List.Mem.tail a hb) a (List.Mem.head t) hfab
        subst hba
        exact hnot hb
      · exact ih hnd_t
          (fun x1 hx1 x2 hx2 h => hinj x1 (List.Mem.tail a hx1) x2 (List.Mem.tail a hx2) h)
          (fun x hx => hmap x (List.Mem.tail a hx))
  have hsub : ∀ y ∈ la.map f, y ∈ lb := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hmap x hx
  have h1 := length_le_of_nodup_sub hnd_map hsub
  rw [List.length_map] at h1
  exact h1

theorem length_filter_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem length_filter_or_le {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter (fun x => p x || q x)).length ≤
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem length_filter_mono {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    have ht := ih (fun x hx => h x (List.Mem.tail a hx))
    cases hpa : p a with
    | false =>
      cases q a <;> simp <;> omega
    | true =>
      have hqa : q a = true := h a (List.Mem.head t) hpa
      rw [hqa]
      simp [ht]

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnot : a ∉ t := (List.nodup_cons.mp h).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp h).2
    simp only [List.filter_cons]
    cases p a with
    | false => simpa using ih hnd_t
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, ih hnd_t⟩

theorem length_filter_eq_sum_ite {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = listSum (l.map (fun x => if p x then 1 else 0)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, listSum_cons]
    cases p a <;> simp [ih] <;> omega

def listProd {α β : Type} (la : List α) (lb : List β) : List (α × β) :=
  la.flatMap (fun a => lb.map (fun b => (a, b)))

theorem mem_listProd {α β : Type} {la : List α} {lb : List β} {a : α} {b : β} :
    (a, b) ∈ listProd la lb ↔ a ∈ la ∧ b ∈ lb := by
  simp only [listProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    cases h
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem length_listProd {α β : Type} (la : List α) (lb : List β) :
    (listProd la lb).length = la.length * lb.length := by
  induction la with
  | nil => simp [listProd]
  | cons a t ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul]
    rw [← listProd, ih, Nat.add_comm]

theorem nodup_listProd {α β : Type} {la : List α} {lb : List β}
    (ha : la.Nodup) (hb : lb.Nodup) : (listProd la lb).Nodup := by
  induction la with
  | nil => simp [listProd]
  | cons a t ih =>
    have hnot : a ∉ t := (List.nodup_cons.mp ha).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp ha).2
    simp only [listProd, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hnd_t, ?_⟩
    · clear ih hnd_t hnot ha
      induction lb with
      | nil => simp
      | cons b tb ihb =>
        have hnb : b ∉ tb := (List.nodup_cons.mp hb).1
        have hnd_tb : tb.Nodup := (List.nodup_cons.mp hb).2
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨b', hb', h⟩
          cases h
          exact hnb hb'
        · exact ihb hnd_tb
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      have h2 := mem_listProd.mp hy
      exact hnot h2.1

/-- Enumeration of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => exact List.Mem.head _
    | succ v' =>
      have hv' : v' < k := Nat.lt_of_succ_lt_succ hv
      have hm : Fin.succ ⟨v', hv'⟩ ∈ (finList k).map Fin.succ :=
        List.mem_map_of_mem (ih ⟨v', hv'⟩)
      exact List.Mem.tail _ hm

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finList, ih]

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnot : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
      have hba : b = a := hinj b a hfab
      subst hba
      exact hnot hb
    · exact ih hnd_t

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ k ih =>
    simp only [finList, List.nodup_cons]
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj
    · exact nodup_map_inj (fun _ _ h => Fin.succ_inj.mp h) ih

/-- Prepend an element to a function on `Fin n`. -/
def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a f

/-- Enumeration of all functions `Fin n → α` from a list of elements of `α`. -/
def allFunList {α : Type} (elems : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    elems.flatMap (fun a => (allFunList elems n).map (finCons a))

theorem length_allFunList {α : Type} (elems : List α) (n : Nat) :
    (allFunList elems n).length = elems.length ^ n := by
  induction n with
  | zero => simp [allFunList]
  | succ k ih =>
    have hstep : ∀ (l : List α),
        (l.flatMap (fun a => (allFunList elems k).map (finCons a))).length =
        l.length * (allFunList elems k).length := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          iht, Nat.succ_mul, Nat.add_comm]
    simp only [allFunList, hstep, ih, Nat.pow_succ, Nat.mul_comm]

theorem mem_allFunList {α : Type} {elems : List α} (hcomp : ∀ x : α, x ∈ elems) :
    ∀ {n : Nat} (f : Fin n → α), f ∈ allFunList elems n := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [allFunList, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro f
    simp only [allFunList, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, hcomp (f 0), fun j => f j.succ, ih (fun j => f j.succ), ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

theorem nodup_allFunList {α : Type} {elems : List α} (hnd : elems.Nodup) (n : Nat) :
    (allFunList elems n).Nodup := by
  induction n with
  | zero => simp [allFunList]
  | succ k ih =>
    simp only [allFunList]
    have haux : ∀ (l : List α), l.Nodup →
        (l.flatMap (fun a => (allFunList elems k).map (finCons a))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t iht =>
        have hnot : a ∉ t := (List.nodup_cons.mp hl).1
        have hnd_t : t.Nodup := (List.nodup_cons.mp hl).2
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, iht hnd_t, ?_⟩
        · exact nodup_map_inj (fun f1 f2 h => by
            funext j
            exact congrFun h j.succ) ih
        · intro x hx y hy hxy
          subst hxy
          rcases List.mem_map.mp hx with ⟨f1, _, rfl⟩
          rcases List.mem_flatMap.mp hy with ⟨b, hb, hy'⟩
          rcases List.mem_map.mp hy' with ⟨f2, _, hEq⟩
          have h0 := congrFun hEq 0
          simp only [finCons, Fin.cases_zero] at h0
          subst h0
          exact hnot hb
    exact haux elems hnd

/-! ## Section 2: Finite Fields (`FinField`) and Basic Linear Algebra -/

class FinField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  zero_ne_one : zero ≠ one
  elems : List K
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : K, x ∈ elems

@[instance_reducible]
instance instDecidableEqFinField {K : Type} [FinField K] : DecidableEq K := FinField.decEq

section FieldProps

variable {K : Type} [FinField K]

abbrev fZero : K := FinField.zero
abbrev fOne : K := FinField.one
abbrev fAdd (a b : K) : K := FinField.add a b
abbrev fNeg (a : K) : K := FinField.neg a
abbrev fSub (a b : K) : K := FinField.add a (FinField.neg b)
abbrev fMul (a b : K) : K := FinField.mul a b
abbrev fInv (a : K) : K := FinField.inv a
abbrev fCard (K : Type) [FinField K] : Nat := (FinField.elems (K := K)).length

theorem fAdd_assoc (a b c : K) : fAdd (fAdd a b) c = fAdd a (fAdd b c) := FinField.add_assoc a b c
theorem fAdd_comm (a b : K) : fAdd a b = fAdd b a := FinField.add_comm a b
theorem fZero_add (a : K) : fAdd fZero a = a := FinField.zero_add a
theorem fAdd_neg (a : K) : fAdd a (fNeg a) = fZero := FinField.add_neg a
theorem fMul_assoc (a b c : K) : fMul (fMul a b) c = fMul a (fMul b c) := FinField.mul_assoc a b c
theorem fMul_comm (a b : K) : fMul a b = fMul b a := FinField.mul_comm a b
theorem fOne_mul (a : K) : fMul fOne a = a := FinField.one_mul a
theorem fLeft_distrib (a b c : K) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) :=
  FinField.left_distrib a b c
theorem fMul_inv (a : K) (ha : a ≠ fZero) : fMul a (fInv a) = fOne := FinField.mul_inv a ha

theorem fAdd_zero (a : K) : fAdd a fZero = a := by
  rw [fAdd_comm, fZero_add]

theorem fNeg_add (a : K) : fAdd (fNeg a) a = fZero := by
  rw [fAdd_comm, fAdd_neg]

theorem fMul_one (a : K) : fMul a fOne = a := by
  rw [fMul_comm, fOne_mul]

theorem fRight_distrib (a b c : K) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fLeft_distrib, fMul_comm c a, fMul_comm c b]

theorem fAdd_left_cancel {a b c : K} (h : fAdd a b = fAdd a c) : b = c := by
  have h1 : fAdd (fNeg a) (fAdd a b) = fAdd (fNeg a) (fAdd a c) := congrArg (fAdd (fNeg a)) h
  rw [← fAdd_assoc, ← fAdd_assoc, fNeg_add, fZero_add, fZero_add] at h1
  exact h1

theorem fZero_mul (a : K) : fMul fZero a = fZero := by
  have h : fAdd (fMul fZero a) (fMul fZero a) = fAdd (fMul fZero a) fZero := by
    rw [← fRight_distrib, fZero_add, fAdd_zero]
  exact fAdd_left_cancel h

theorem fMul_zero (a : K) : fMul a fZero = fZero := by
  rw [fMul_comm, fZero_mul]

theorem fNeg_mul (a b : K) : fMul (fNeg a) b = fNeg (fMul a b) := by
  have h : fAdd (fMul a b) (fMul (fNeg a) b) = fAdd (fMul a b) (fNeg (fMul a b)) := by
    rw [← fRight_distrib, fAdd_neg, fZero_mul, fAdd_neg]
  exact fAdd_left_cancel h

theorem fMul_neg (a b : K) : fMul a (fNeg b) = fNeg (fMul a b) := by
  rw [fMul_comm, fNeg_mul, fMul_comm]

theorem fInv_mul {a : K} (ha : a ≠ fZero) : fMul (fInv a) a = fOne := by
  rw [fMul_comm, fMul_inv a ha]

theorem fMul_ne_zero {a b : K} (ha : a ≠ fZero) (hb : b ≠ fZero) : fMul a b ≠ fZero := by
  intro h
  have h1 : fMul (fInv a) (fMul a b) = fZero := by rw [h, fMul_zero]
  rw [← fMul_assoc, fInv_mul ha, fOne_mul] at h1
  exact hb h1

theorem fInv_ne_zero {a : K} (ha : a ≠ fZero) : fInv a ≠ fZero := by
  intro h
  have h1 := fMul_inv a ha
  rw [h, fMul_zero] at h1
  exact FinField.zero_ne_one h1

theorem fMul_eq_zero {a b : K} (h : fMul a b = fZero) : a = fZero ∨ b = fZero := by
  by_cases ha : a = fZero
  · exact Or.inl ha
  · by_cases hb : b = fZero
    · exact Or.inr hb
    · exact absurd h (fMul_ne_zero ha hb)

theorem fInv_inv {a : K} (ha : a ≠ fZero) : fInv (fInv a) = a := by
  have h1 : fMul (fInv a) (fInv (fInv a)) = fOne := fMul_inv (fInv a) (fInv_ne_zero ha)
  have h2 : fMul a (fMul (fInv a) (fInv (fInv a))) = fMul a fOne := congrArg (fMul a) h1
  rw [← fMul_assoc, fMul_inv a ha, fOne_mul, fMul_one] at h2
  exact h2

theorem fCard_ge_two : 2 ≤ fCard K := by
  have hnd : ([fZero, fOne] : List K).Nodup := by
    simp [FinField.zero_ne_one]
  have hsub : ∀ x ∈ ([fZero, fOne] : List K), x ∈ FinField.elems :=
    fun x _ => FinField.elems_complete x
  exact length_le_of_nodup_sub hnd hsub

def fUnits (K : Type) [FinField K] : List K :=
  (FinField.elems (K := K)).filter (fun x => decide (x ≠ fZero))

theorem mem_fUnits {x : K} : x ∈ fUnits K ↔ x ≠ fZero := by
  simp only [fUnits, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨FinField.elems_complete x, h⟩⟩

theorem nodup_fUnits : (fUnits K).Nodup :=
  nodup_filter _ FinField.elems_nodup

theorem length_fUnits : (fUnits K).length = fCard K - 1 := by
  have hsum := length_filter_add_not (fun x : K => decide (x ≠ fZero)) (FinField.elems (K := K))
  have hzero : ((FinField.elems (K := K)).filter (fun x => !decide (x ≠ fZero))).length = 1 := by
    have heq : ∀ x : K, x ∈ (FinField.elems (K := K)).filter (fun x => !decide (x ≠ fZero)) ↔
        x ∈ ([fZero] : List K) := by
      intro x
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
        Classical.not_not, List.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨FinField.elems_complete x, h⟩⟩
    exact length_eq_of_nodup_equiv (nodup_filter _ FinField.elems_nodup) (by simp) heq
  have hge := fCard_ge_two (K := K)
  dsimp [fUnits, fCard] at *
  omega

/-- Sum over `Fin n` in `K`. -/
def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => fZero
  | n + 1, f => fAdd (f 0) (finSum n (fun i => f i.succ))

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, h 0]
    exact congrArg (fAdd (g 0)) (ih (fun i => h i.succ))

theorem finSum_zero (n : Nat) : finSum n (fun _ => fZero (K := K)) = fZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, fZero_add]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => fAdd (f i) (g i)) = fAdd (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp [finSum, fZero_add]
  | succ k ih =>
    simp only [finSum, ih]
    rw [fAdd_assoc, fAdd_assoc]
    apply congrArg (fAdd (f 0))
    rw [← fAdd_assoc, fAdd_comm (g 0), fAdd_assoc]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => fMul c (f i)) = fMul c (finSum n f) := by
  induction n with
  | zero => simp [finSum, fMul_zero]
  | succ k ih =>
    simp only [finSum, ih, fLeft_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => fMul (f i) c) = fMul (finSum n f) c := by
  induction n with
  | zero => simp [finSum, fZero_mul]
  | succ k ih =>
    simp only [finSum, ih, fRight_distrib]

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → K) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero => simp only [finSum]; exact (finSum_zero m).symm
  | succ k ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

theorem finSum_single {n : Nat} (j : Fin n) (f : Fin n → K)
    (h : ∀ i, i ≠ j → f i = fZero) : finSum n f = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      simp only [finSum]
      have hrest : finSum k (fun i => f i.succ) = fZero := by
        rw [finSum_congr (g := fun _ => fZero) (fun i => h i.succ (Fin.succ_ne_zero i))]
        exact finSum_zero k
      rw [hrest, fAdd_zero]
      rfl
    | succ jv' =>
      simp only [finSum]
      have h0 : f 0 = fZero := h 0 (fun hEq => by cases hEq)
      rw [h0, fZero_add]
      exact ih ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩ (fun i => f i.succ)
        (fun i hi => h i.succ (fun hEq => hi (Fin.succ_inj.mp hEq)))

/-! ## Section 3: Matrices, Evolution Algebras, and Isomorphism Classes -/

abbrev Mat (K : Type) (n : Nat) := Fin n → Fin n → K
abbrev Vec (K : Type) (n : Nat) := Fin n → K

def matId (n : Nat) : Mat K n :=
  fun i j => if i = j then fOne else fZero

def matVec {n : Nat} (M : Mat K n) (x : Vec K n) : Vec K n :=
  fun i => finSum n (fun j => fMul (M i j) (x j))

def matMul {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => finSum n (fun k => fMul (A i k) (B k j))

theorem matVec_id {n : Nat} (x : Vec K n) : matVec (matId n) x = x := by
  funext i
  dsimp [matVec, matId]
  rw [finSum_single i]
  · simp [FinField.one_mul]
  · intro j hji
    have : i ≠ j := fun h => hji h.symm
    simp [this, fZero_mul]

theorem matVec_mul {n : Nat} (A B : Mat K n) (x : Vec K n) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  dsimp [matVec, matMul]
  calc
    finSum n (fun j => fMul (finSum n (fun k => fMul (A i k) (B k j))) (x j))
      = finSum n (fun j => finSum n (fun k => fMul (fMul (A i k) (B k j)) (x j))) := by
          apply finSum_congr; intro j; exact (finSum_mul_right _ _).symm
    _ = finSum n (fun k => finSum n (fun j => fMul (fMul (A i k) (B k j)) (x j))) :=
          finSum_swap _
    _ = finSum n (fun k => finSum n (fun j => fMul (A i k) (fMul (B k j) (x j)))) := by
          apply finSum_congr; intro k; apply finSum_congr; intro j; exact FinField.mul_assoc _ _ _
    _ = finSum n (fun k => fMul (A i k) (finSum n (fun j => fMul (B k j) (x j)))) := by
          apply finSum_congr; intro k; exact finSum_mul_left _ _

theorem matMul_assoc {n : Nat} (A B C : Mat K n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp [matMul]
  calc
    finSum n (fun k => fMul (finSum n (fun r => fMul (A i r) (B r k))) (C k j))
      = finSum n (fun k => finSum n (fun r => fMul (fMul (A i r) (B r k)) (C k j))) := by
          apply finSum_congr; intro k; exact (finSum_mul_right _ _).symm
    _ = finSum n (fun r => finSum n (fun k => fMul (fMul (A i r) (B r k)) (C k j))) :=
          finSum_swap _
    _ = finSum n (fun r => finSum n (fun k => fMul (A i r) (fMul (B r k) (C k j)))) := by
          apply finSum_congr; intro r; apply finSum_congr; intro k; exact FinField.mul_assoc _ _ _
    _ = finSum n (fun r => fMul (A i r) (finSum n (fun k => fMul (B r k) (C k j)))) := by
          apply finSum_congr; intro r; exact finSum_mul_left _ _

theorem matVec_add {n : Nat} (M : Mat K n) (x y : Vec K n) :
    matVec M (fun i => fAdd (x i) (y i)) = fun i => fAdd (matVec M x i) (matVec M y i) := by
  funext i
  dsimp [matVec]
  rw [← finSum_add]
  apply finSum_congr; intro j; exact FinField.left_distrib _ _ _

theorem matVec_smul {n : Nat} (M : Mat K n) (c : K) (x : Vec K n) :
    matVec M (fun i => fMul c (x i)) = fun i => fMul c (matVec M x i) := by
  funext i
  dsimp [matVec]
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  rw [← fMul_assoc, fMul_comm (M i j) c, fMul_assoc]

theorem matVec_zero {n : Nat} (M : Mat K n) :
    matVec M (fun _ => fZero) = fun _ => fZero := by
  funext i
  dsimp [matVec]
  rw [finSum_congr (g := fun _ => fZero) (fun j => fMul_zero _)]
  exact finSum_zero n

/-- Evolution algebra multiplication on `K^n` defined by structure matrix `M`:
    `e_a * e_b = 0` for `a ≠ b`, and `e_a * e_a = ∑_i M_{i,a} e_i`. -/
def evoMul {n : Nat} (M : Mat K n) (x y : Vec K n) : Vec K n :=
  fun i => finSum n (fun j => fMul (M i j) (fMul (x j) (y j)))

/-- Two structure matrices define isomorphic `n`-dimensional evolution `K`-algebras
    iff there exists an invertible `K`-linear map intertwining their products. -/
def AlgIso {n : Nat} (M M' : Mat K n) : Prop :=
  ∃ (P Q : Mat K n),
    matMul P Q = matId n ∧
    matMul Q P = matId n ∧
    ∀ x y : Vec K n, matVec P (evoMul M x y) = evoMul M' (matVec P x) (matVec P y)

theorem algIso_refl {n : Nat} (M : Mat K n) : AlgIso M M :=
  ⟨matId n, matId n, by
    funext i j; dsimp [matMul, matId]
    rw [finSum_single i]
    · simp [FinField.one_mul]
    · intro k hki; have : i ≠ k := fun h => hki h.symm; simp [this, fZero_mul],
   by
    funext i j; dsimp [matMul, matId]
    rw [finSum_single i]
    · simp [FinField.one_mul]
    · intro k hki; have : i ≠ k := fun h => hki h.symm; simp [this, fZero_mul],
   fun x y => by simp [matVec_id]⟩

theorem algIso_symm {n : Nat} {M M' : Mat K n} (h : AlgIso M M') : AlgIso M' M := by
  rcases h with ⟨P, Q, hPQ, hQP, hhom⟩
  refine ⟨Q, P, hQP, hPQ, ?_⟩
  intro x y
  have h1 := hhom (matVec Q x) (matVec Q y)
  rw [← matVec_mul, hPQ, matVec_id, ← matVec_mul, hPQ, matVec_id] at h1
  have h2 := congrArg (matVec Q) h1
  rw [← matVec_mul, hQP, matVec_id] at h2
  exact h2.symm

theorem algIso_trans {n : Nat} {M1 M2 M3 : Mat K n}
    (h12 : AlgIso M1 M2) (h23 : AlgIso M2 M3) : AlgIso M1 M3 := by
  rcases h12 with ⟨P1, Q1, hPQ1, hQP1, hh1⟩
  rcases h23 with ⟨P2, Q2, hPQ2, hQP2, hh2⟩
  refine ⟨matMul P2 P1, matMul Q1 Q2, ?_, ?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc P1 Q1 Q2, hPQ1]
    have hIdQ2 : matMul (matId n) Q2 = Q2 := by
      funext i j; dsimp [matMul, matId]
      rw [finSum_single i]
      · simp [FinField.one_mul]
      · intro k hki; have : i ≠ k := fun h => hki h.symm; simp [this, fZero_mul]
    rw [hIdQ2, hPQ2]
  · rw [matMul_assoc, ← matMul_assoc Q2 P2 P1, hQP2]
    have hIdP1 : matMul (matId n) P1 = P1 := by
      funext i j; dsimp [matMul, matId]
      rw [finSum_single i]
      · simp [FinField.one_mul]
      · intro k hki; have : i ≠ k := fun h => hki h.symm; simp [this, fZero_mul]
    rw [hIdP1, hQP1]
  · intro x y
    rw [matVec_mul, hh1, hh2, ← matVec_mul, ← matVec_mul]

/-- Complete nodup list of all `n × n` matrices over `K`. -/
def allMats (K : Type) [FinField K] (n : Nat) : List (Mat K n) :=
  allFunList (allFunList (FinField.elems (K := K)) n) n

theorem length_allMats (K : Type) [FinField K] (n : Nat) :
    (allMats K n).length = fCard K ^ (n * n) := by
  simp only [allMats, length_allFunList, Nat.pow_mul]

theorem mem_allMats {n : Nat} (M : Mat K n) : M ∈ allMats K n :=
  mem_allFunList (fun v => mem_allFunList FinField.elems_complete v) M

theorem nodup_allMats (K : Type) [FinField K] (n : Nat) : (allMats K n).Nodup :=
  nodup_allFunList (nodup_allFunList FinField.elems_nodup n) n

/-- Deduplicate a list with respect to an equivalence relation `R`. -/
noncomputable def dedupRel {α : Type} (R : α → α → Prop) : List α → List α
  | [] => []
  | a :: t =>
    let rest := dedupRel R t
    @ite _ (∃ b ∈ rest, R a b) (Classical.propDecidable _) rest (a :: rest)

theorem dedupRel_mem_iff {α : Type} (R : α → α → Prop)
    (hrefl : ∀ x, R x x) (l : List α) :
    ∀ x ∈ l, ∃ r ∈ dedupRel R l, R x r := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    dsimp [dedupRel]
    by_cases hex : ∃ b ∈ dedupRel R t, R a b
    · simp only [hex, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hex
      · exact ih x hxt
    · simp only [hex, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ⟨x, List.Mem.head _, hrefl x⟩
      · rcases ih x hxt with ⟨r, hr, hxr⟩
        exact ⟨r, List.Mem.tail a hr, hxr⟩

theorem dedupRel_sub {α : Type} (R : α → α → Prop) (l : List α) :
    ∀ x ∈ dedupRel R l, x ∈ l := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    dsimp [dedupRel] at hx
    by_cases hex : ∃ b ∈ dedupRel R t, R a b
    · simp only [hex, ↓reduceIte] at hx
      exact List.Mem.tail a (ih x hx)
    · simp only [hex, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact List.Mem.head t
      · exact List.Mem.tail a (ih x hxt)

theorem dedupRel_pairwise_not {α : Type} (R : α → α → Prop) (l : List α) :
    (dedupRel R l).Pairwise (fun x y => ¬ R x y) := by
  induction l with
  | nil => simp [dedupRel]
  | cons a t ih =>
    dsimp [dedupRel]
    by_cases hex : ∃ b ∈ dedupRel R t, R a b
    · simp only [hex, ↓reduceIte]; exact ih
    · simp only [hex, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun b hb hab => hex ⟨b, hb, hab⟩, ih⟩

/-- Exact number of isomorphism classes of `n`-dimensional evolution `K`-algebras. -/
noncomputable def evoIsoReps (K : Type) [FinField K] (n : Nat) : List (Mat K n) :=
  dedupRel (AlgIso (K := K) (n := n)) (allMats K n)

noncomputable def evoIsoCount (K : Type) [FinField K] (n : Nat) : Nat :=
  (evoIsoReps K n).length

theorem evoIsoReps_complete {n : Nat} (M : Mat K n) :
    ∃ R ∈ evoIsoReps K n, AlgIso M R :=
  dedupRel_mem_iff AlgIso algIso_refl (allMats K n) M (mem_allMats M)

theorem evoIsoReps_pairwise {n : Nat} :
    (evoIsoReps K n).Pairwise (fun M1 M2 => ¬ AlgIso M1 M2) :=
  dedupRel_pairwise_not AlgIso (allMats K n)

theorem evoIsoReps_nodup {n : Nat} : (evoIsoReps K n).Nodup := by
  have hp := evoIsoReps_pairwise (K := K) (n := n)
  exact hp.imp (fun h hEq => by subst hEq; exact h (algIso_refl _))

/-! ## Section 4: Permutations, Monomial Group `G_n`, and Burnside's Lemma -/

noncomputable def decProp (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem decProp_eq_true {P : Prop} : decProp P = true ↔ P := by
  dsimp [decProp]
  rw [@decide_eq_true_eq P (Classical.propDecidable P)]

theorem decProp_eq_false {P : Prop} : decProp P = false ↔ ¬ P :=
  @decide_eq_false_iff_not P (Classical.propDecidable P)

def isBij {n : Nat} (π : Fin n → Fin n) : Prop :=
  (∀ i j, π i = π j → i = j) ∧ (∀ y, ∃ x, π x = y)

/-- `finSuccAbove p j` inserts a gap at `p : Fin (n + 1)` into `j : Fin n`. -/
def finSuccAbove {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < p.val then ⟨j.val, Nat.lt_trans h p.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem finSuccAbove_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) :
    finSuccAbove p j ≠ p := by
  dsimp [finSuccAbove]
  split
  · rename_i h; intro hEq; have hv := congrArg Fin.val hEq; dsimp at hv; omega
  · rename_i h; intro hEq; have hv := congrArg Fin.val hEq; dsimp at hv; omega

theorem finSuccAbove_inj {n : Nat} (p : Fin (n + 1)) {j1 j2 : Fin n}
    (h : finSuccAbove p j1 = finSuccAbove p j2) : j1 = j2 := by
  dsimp [finSuccAbove] at h
  split at h <;> split at h
  · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
  · have hv := congrArg Fin.val h; dsimp at hv; omega
  · have hv := congrArg Fin.val h; dsimp at hv; omega
  · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

theorem finSuccAbove_surj {n : Nat} (p y : Fin (n + 1)) (hne : y ≠ p) :
    ∃ j : Fin n, finSuccAbove p j = y := by
  by_cases hlt : y.val < p.val
  · refine ⟨⟨y.val, by omega⟩, ?_⟩
    dsimp [finSuccAbove]
    simp [hlt]
  · have hgt : p.val < y.val := by
      have : y.val ≠ p.val := fun h => hne (Fin.ext h)
      omega
    refine ⟨⟨y.val - 1, by omega⟩, ?_⟩
    dsimp [finSuccAbove]
    have hnot : ¬ (y.val - 1 < p.val) := by omega
    simp only [hnot, ↓reduceDIte]
    apply Fin.ext; dsimp; omega

def insertPerm {n : Nat} (p : Fin (n + 1)) (σ : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases p (fun j => finSuccAbove p (σ j))

def allPerms : (n : Nat) → List (Fin n → Fin n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (finList (n + 1)).flatMap (fun p => (allPerms n).map (insertPerm p))

theorem length_allPerms (n : Nat) : (allPerms n).length = natFact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : ∀ (l : List (Fin (k + 1))),
        (l.flatMap (fun p => (allPerms k).map (insertPerm p))).length =
        l.length * (allPerms k).length := by
      intro l
      induction l with
      | nil => simp
      | cons p t iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, iht]
        rw [Nat.succ_mul, Nat.add_comm]
    simp only [allPerms, hstep, length_finList, ih, natFact]

theorem nodup_allPerms (n : Nat) : (allPerms n).Nodup := by
  induction n with
  | zero => simp [allPerms]
  | succ k ih =>
    simp only [allPerms]
    have haux : ∀ (l : List (Fin (k + 1))), l.Nodup →
        (l.flatMap (fun p => (allPerms k).map (insertPerm p))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t iht =>
        have hnot : p ∉ t := (List.nodup_cons.mp hl).1
        have hnd_t : t.Nodup := (List.nodup_cons.mp hl).2
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, iht hnd_t, ?_⟩
        · exact nodup_map_inj (fun σ1 σ2 h => by
            funext j
            have hj := congrFun h j.succ
            exact finSuccAbove_inj p hj) ih
        · intro x hx y hy hxy
          subst hxy
          rcases List.mem_map.mp hx with ⟨σ1, _, rfl⟩
          rcases List.mem_flatMap.mp hy with ⟨q, hq, hy'⟩
          rcases List.mem_map.mp hy' with ⟨σ2, _, hEq⟩
          have h0 := congrFun hEq 0
          simp only [insertPerm, Fin.cases_zero] at h0
          subst h0
          exact hnot hq
    exact haux (finList (k + 1)) (nodup_finList (k + 1))

theorem allPerms_isBij : ∀ {n : Nat} {π : Fin n → Fin n}, π ∈ allPerms n → isBij π := by
  intro n
  induction n with
  | zero =>
    intro π _
    exact ⟨fun i => Fin.elim0 i, fun y => Fin.elim0 y⟩
  | succ k ih =>
    intro π hmem
    simp only [allPerms, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨p, _, σ, hσ, rfl⟩
    have hbij := ih hσ
    constructor
    · intro i1 i2 hEq
      refine Fin.cases (motive := fun i1 => insertPerm p σ i1 = insertPerm p σ i2 → i1 = i2)
        ?_ ?_ i1 hEq
      · refine Fin.cases (motive := fun i2 => insertPerm p σ 0 = insertPerm p σ i2 → 0 = i2)
          (fun _ => rfl) (fun j2 h => absurd h.symm (finSuccAbove_ne p (σ j2))) i2
      · intro j1
        refine Fin.cases (motive := fun i2 => insertPerm p σ j1.succ = insertPerm p σ i2 → j1.succ = i2)
          (fun h => absurd h (finSuccAbove_ne p (σ j1)))
          (fun j2 h => congrArg Fin.succ (hbij.1 _ _ (finSuccAbove_inj p h))) i2
    · intro y
      by_cases hyp : y = p
      · subst hyp; exact ⟨0, rfl⟩
      · rcases finSuccAbove_surj p y hyp with ⟨z, hz⟩
        rcases hbij.2 z with ⟨x, hx⟩
        refine ⟨x.succ, ?_⟩
        simp only [insertPerm, Fin.cases_succ, hx, hz]

theorem mem_allPerms_of_isBij : ∀ {n : Nat} {π : Fin n → Fin n}, isBij π → π ∈ allPerms n := by
  intro n
  induction n with
  | zero =>
    intro π _
    simp only [allPerms, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro π hbij
    let p := π 0
    have hne : ∀ j : Fin k, π j.succ ≠ p := fun j h =>
      Fin.succ_ne_zero j (hbij.1 j.succ 0 h)
    let σ : Fin k → Fin k := fun j => Classical.choose (finSuccAbove_surj p (π j.succ) (hne j))
    have hσ_spec : ∀ j : Fin k, finSuccAbove p (σ j) = π j.succ :=
      fun j => Classical.choose_spec (finSuccAbove_surj p (π j.succ) (hne j))
    have hσ_bij : isBij σ := by
      constructor
      · intro j1 j2 hEq
        have h1 : π j1.succ = π j2.succ := by rw [← hσ_spec j1, ← hσ_spec j2, hEq]
        exact Fin.succ_inj.mp (hbij.1 j1.succ j2.succ h1)
      · intro z
        rcases hbij.2 (finSuccAbove p z) with ⟨x, hx⟩
        refine Fin.cases (motive := fun x => π x = finSuccAbove p z → ∃ j, σ j = z)
          (fun h0 => absurd h0.symm (finSuccAbove_ne p z))
          (fun j hj => ⟨j, finSuccAbove_inj p (by rw [hσ_spec j, hj])⟩) x hx
    have hπ_eq : insertPerm p σ = π := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; exact hσ_spec j
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    exact ⟨p, mem_finList p, σ, ih hσ_bij, hπ_eq⟩

theorem isBij_of_inj {n : Nat} {π : Fin n → Fin n} (hinj : ∀ i j, π i = π j → i = j) : isBij π := by
  refine ⟨hinj, ?_⟩
  intro y
  refine Classical.byContradiction (fun hno => ?_)
  have hsub : ∀ z ∈ (finList n).map π, z ∈ (finList n).filter (fun x => decide (x ≠ y)) := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
    rw [List.mem_filter]
    exact ⟨mem_finList (π i), decide_eq_true (fun h => hno ⟨i, h⟩)⟩
  have hnd : ((finList n).map π).Nodup := nodup_map_inj hinj (nodup_finList n)
  have hle := length_le_of_nodup_sub hnd hsub
  rw [List.length_map, length_finList] at hle
  have hlt : ((finList n).filter (fun x => decide (x ≠ y))).length < n := by
    have hadd := length_filter_add_not (fun x : Fin n => decide (x ≠ y)) (finList n)
    have hy : 1 ≤ ((finList n).filter (fun x => !decide (x ≠ y))).length := by
      have hmem : y ∈ (finList n).filter (fun x => !decide (x ≠ y)) := by
        rw [List.mem_filter]
        exact ⟨mem_finList y, by simp⟩
      exact length_le_of_nodup_sub (by simp : ([y] : List (Fin n)).Nodup)
        (fun z hz => by simp at hz; subst hz; exact hmem)
    rw [length_finList] at hadd
    omega
  omega

/-- Inverse of a bijection on `Fin n`. -/
noncomputable def bijInv {n : Nat} (π : Fin n → Fin n) (h : isBij π) : Fin n → Fin n :=
  fun y => Classical.choose (h.2 y)

theorem bijInv_right {n : Nat} {π : Fin n → Fin n} (h : isBij π) (y : Fin n) :
    π (bijInv π h y) = y := Classical.choose_spec (h.2 y)

theorem bijInv_left {n : Nat} {π : Fin n → Fin n} (h : isBij π) (x : Fin n) :
    bijInv π h (π x) = x := h.1 _ _ (bijInv_right h (π x))

theorem isBij_comp {n : Nat} {π1 π2 : Fin n → Fin n} (h1 : isBij π1) (h2 : isBij π2) :
    isBij (fun i => π2 (π1 i)) :=
  ⟨fun i j h => h1.1 i j (h2.1 _ _ h),
   fun y => let ⟨z, hz⟩ := h2.2 y; let ⟨x, hx⟩ := h1.2 z; ⟨x, by dsimp; rw [hx, hz]⟩⟩

theorem isBij_inv {n : Nat} {π : Fin n → Fin n} (h : isBij π) : isBij (bijInv π h) :=
  ⟨fun i j hEq => by
    have := congrArg π hEq
    rw [bijInv_right h, bijInv_right h] at this
    exact this,
   fun x => ⟨π x, bijInv_left h x⟩⟩

/-- Elements of the monomial group `G_n = S_n ⋉ (K^*)^n` as pairs `(π, λ)`. -/
abbrev MonEl (K : Type) (n : Nat) := (Fin n → Fin n) × (Fin n → K)

def allMonGrp (K : Type) [FinField K] (n : Nat) : List (MonEl K n) :=
  listProd (allPerms n) (allFunList (fUnits K) n)

theorem length_allMonGrp (K : Type) [FinField K] (n : Nat) :
    (allMonGrp K n).length = natFact n * (fCard K - 1) ^ n := by
  simp only [allMonGrp, length_listProd, length_allPerms, length_allFunList, length_fUnits]

theorem nodup_allMonGrp (K : Type) [FinField K] (n : Nat) : (allMonGrp K n).Nodup :=
  nodup_listProd (nodup_allPerms n) (nodup_allFunList nodup_fUnits n)

theorem mem_allMonGrp {n : Nat} {g : MonEl K n} :
    g ∈ allMonGrp K n ↔ isBij g.1 ∧ ∀ i, g.2 i ≠ fZero := by
  rcases g with ⟨π, lam⟩
  simp only [allMonGrp, mem_listProd]
  constructor
  · rintro ⟨hπ, hlam⟩
    refine ⟨allPerms_isBij hπ, ?_⟩
    intro i
    -- lam ∈ allFunList (fUnits K) n implies lam i ∈ fUnits K
    have hmem_unit : ∀ {m : Nat} {l : List K} {f : Fin m → K},
        f ∈ allFunList l m → ∀ j, f j ∈ l := by
      intro m
      induction m with
      | zero => intro _ _ _ j; exact Fin.elim0 j
      | succ k ih =>
        intro l f hf j
        simp only [allFunList, List.mem_flatMap, List.mem_map] at hf
        rcases hf with ⟨a, ha, g, hg, rfl⟩
        refine Fin.cases ha (fun j' => ih hg j') j
    exact mem_fUnits.mp (hmem_unit hlam i)
  · rintro ⟨hπ, hlam⟩
    refine ⟨mem_allPerms_of_isBij hπ, ?_⟩
    have hmem_fun : ∀ {m : Nat} {l : List K} {f : Fin m → K},
        (∀ j, f j ∈ l) → f ∈ allFunList l m := by
      intro m
      induction m with
      | zero =>
        intro l f _
        simp only [allFunList, List.mem_singleton]
        funext j; exact Fin.elim0 j
      | succ k ih =>
        intro l f hf
        simp only [allFunList, List.mem_flatMap, List.mem_map]
        refine ⟨f 0, hf 0, fun j => f j.succ, ih (fun j => hf j.succ), ?_⟩
        funext j
        refine Fin.cases rfl (fun _ => rfl) j
    exact hmem_fun (fun i => mem_fUnits.mpr (hlam i))

/-- Monomial group action on structure matrices:
    `(π, λ) • M` has `(i, j)`-entry `λ_i⁻¹ * λ_j² * M_{π i, π j}`. -/
def monAct {n : Nat} (g : MonEl K n) (M : Mat K n) : Mat K n :=
  fun i j => fMul (fInv (g.2 i)) (fMul (fMul (g.2 j) (g.2 j)) (M (g.1 i) (g.1 j)))

def monId (n : Nat) : MonEl K n := (fun i => i, fun _ => fOne)

def monMul {n : Nat} (g1 g2 : MonEl K n) : MonEl K n :=
  (fun i => g2.1 (g1.1 i), fun i => fMul (g1.2 i) (g2.2 (g1.1 i)))

noncomputable def monInv {n : Nat} (g : MonEl K n) (hg : g ∈ allMonGrp K n) : MonEl K n :=
  let hbij := (mem_allMonGrp.mp hg).1
  (bijInv g.1 hbij, fun i => fInv (g.2 (bijInv g.1 hbij i)))

theorem monId_mem (n : Nat) : monId (K := K) n ∈ allMonGrp K n :=
  mem_allMonGrp.mpr ⟨⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, fun _ => FinField.zero_ne_one.symm⟩

theorem monMul_mem {n : Nat} {g1 g2 : MonEl K n}
    (h1 : g1 ∈ allMonGrp K n) (h2 : g2 ∈ allMonGrp K n) :
    monMul g1 g2 ∈ allMonGrp K n := by
  have h1' := mem_allMonGrp.mp h1
  have h2' := mem_allMonGrp.mp h2
  refine mem_allMonGrp.mpr ?_
  dsimp [monMul]
  exact ⟨isBij_comp h1'.1 h2'.1, fun i => fMul_ne_zero (h1'.2 i) (h2'.2 (g1.1 i))⟩

theorem monInv_mem {n : Nat} {g : MonEl K n} (hg : g ∈ allMonGrp K n) :
    monInv g hg ∈ allMonGrp K n := by
  have hg' := mem_allMonGrp.mp hg
  rw [mem_allMonGrp]
  exact ⟨isBij_inv hg'.1, fun i => fInv_ne_zero (hg'.2 _)⟩

theorem fInv_mul_distrib {a b : K} (ha : a ≠ fZero) (hb : b ≠ fZero) :
    fInv (fMul a b) = fMul (fInv a) (fInv b) := by
  have h1 : fMul (fMul a b) (fMul (fInv a) (fInv b)) = fOne := by
    rw [fMul_assoc, ← fMul_assoc b (fInv a) (fInv b), fMul_comm b (fInv a),
        fMul_assoc (fInv a) b (fInv b), fMul_inv b hb, fMul_one, fMul_inv a ha]
  have h2 : fMul (fInv (fMul a b)) (fMul (fMul a b) (fMul (fInv a) (fInv b))) =
      fMul (fInv (fMul a b)) fOne := congrArg (fMul (fInv (fMul a b))) h1
  rw [← fMul_assoc, fInv_mul (fMul_ne_zero ha hb), fOne_mul, fMul_one] at h2
  exact h2.symm

theorem monAct_id {n : Nat} (M : Mat K n) : monAct (monId n) M = M := by
  funext i j
  dsimp [monAct, monId]
  have hinv1 : fInv (fOne (K := K)) = fOne := by
    have h := fMul_inv (fOne (K := K)) FinField.zero_ne_one.symm
    rw [fOne_mul] at h; exact h
  rw [hinv1, fOne_mul, fOne_mul, fOne_mul]

theorem monAct_mul {n : Nat} {g1 g2 : MonEl K n}
    (h1 : g1 ∈ allMonGrp K n) (h2 : g2 ∈ allMonGrp K n) (M : Mat K n) :
    monAct g1 (monAct g2 M) = monAct (monMul g1 g2) M := by
  have h1' := (mem_allMonGrp.mp h1).2
  have h2' := (mem_allMonGrp.mp h2).2
  funext i j
  dsimp [monAct, monMul]
  rw [fInv_mul_distrib (h1' i) (h2' (g1.1 i))]
  -- Rearrange commutative/associative products in K
  have rearrange : ∀ a b c d e f m : K,
      fMul a (fMul (fMul c c) (fMul b (fMul (fMul d d) m))) =
      fMul (fMul a b) (fMul (fMul (fMul c d) (fMul c d)) m) := by
    intro a b c d _ _ m
    calc
      fMul a (fMul (fMul c c) (fMul b (fMul (fMul d d) m)))
        = fMul a (fMul (fMul c c) (fMul (fMul b (fMul d d)) m)) := by rw [fMul_assoc b]
      _ = fMul a (fMul (fMul (fMul c c) (fMul b (fMul d d))) m) := by rw [← fMul_assoc (fMul c c)]
      _ = fMul (fMul a (fMul (fMul c c) (fMul b (fMul d d)))) m := by rw [← fMul_assoc a]
      _ = fMul (fMul a (fMul b (fMul (fMul c c) (fMul d d)))) m := by
            rw [← fMul_assoc (fMul c c) b, fMul_comm (fMul c c) b, fMul_assoc b]
      _ = fMul (fMul (fMul a b) (fMul (fMul c c) (fMul d d))) m := by rw [← fMul_assoc a b]
      _ = fMul (fMul a b) (fMul (fMul (fMul c c) (fMul d d)) m) := by rw [fMul_assoc (fMul a b)]
      _ = fMul (fMul a b) (fMul (fMul (fMul c d) (fMul c d)) m) := by
            have hcd : fMul (fMul c c) (fMul d d) = fMul (fMul c d) (fMul c d) := by
              calc
                fMul (fMul c c) (fMul d d)
                  = fMul c (fMul c (fMul d d)) := fMul_assoc c c (fMul d d)
                _ = fMul c (fMul (fMul c d) d) := by rw [← fMul_assoc c d d]
                _ = fMul c (fMul d (fMul c d)) := by rw [fMul_comm (fMul c d) d]
                _ = fMul (fMul c d) (fMul c d) := (fMul_assoc c d (fMul c d)).symm
            rw [hcd]
  exact rearrange _ _ _ _ fZero fZero _

theorem monAct_inv_left {n : Nat} {g : MonEl K n} (hg : g ∈ allMonGrp K n) (M : Mat K n) :
    monAct (monInv g hg) (monAct g M) = M := by
  rw [monAct_mul (monInv_mem hg) hg]
  have h1 : monMul (monInv g hg) g = monId n := by
    have hg' := mem_allMonGrp.mp hg
    dsimp [monMul, monInv, monId]
    apply Prod.ext
    · funext i; exact bijInv_right hg'.1 i
    · funext i; dsimp only
      exact fInv_mul (hg'.2 _)
  rw [h1, monAct_id]

theorem monAct_inv_right {n : Nat} {g : MonEl K n} (hg : g ∈ allMonGrp K n) (M : Mat K n) :
    monAct g (monAct (monInv g hg) M) = M := by
  rw [monAct_mul hg (monInv_mem hg)]
  have h1 : monMul g (monInv g hg) = monId n := by
    have hg' := mem_allMonGrp.mp hg
    dsimp [monMul, monInv, monId]
    apply Prod.ext
    · funext i; exact bijInv_left hg'.1 i
    · funext i; dsimp only
      rw [bijInv_left hg'.1 i]
      exact fMul_inv _ (hg'.2 i)
  rw [h1, monAct_id]

theorem monAct_algIso {n : Nat} {g : MonEl K n} (hg : g ∈ allMonGrp K n) (M : Mat K n) :
    AlgIso M (monAct g M) := by
  have hg' := mem_allMonGrp.mp hg
  let π := g.1
  let lam := g.2
  let πInv := bijInv π hg'.1
  let P : Mat K n := fun i j => if π i = j then fInv (lam i) else fZero
  let Q : Mat K n := fun i j => if i = π j then lam j else fZero
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · funext i j
    dsimp [matMul, matId, P, Q]
    rw [finSum_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact fInv_mul (hg'.2 i)
      · have hne : π i ≠ π j := fun h => hij (hg'.1.1 i j h)
        simp [hij, hne, fMul_zero]
    · intro k hki
      have : π i ≠ k := fun h => hki h.symm
      simp [this, fZero_mul]
  · funext i j
    dsimp [matMul, matId, P, Q]
    rw [finSum_single (πInv i)]
    · have hpi : i = π (πInv i) := (bijInv_right hg'.1 i).symm
      by_cases hij : i = j
      · subst hij
        simp only [← hpi, ↓reduceIte]
        exact fMul_inv _ (hg'.2 (πInv i))
      · have hne : π (πInv i) ≠ j := by rw [← hpi]; exact hij
        simp only [hij, hne, ↓reduceIte, fMul_zero]
    · intro k hk
      have hne : i ≠ π k := fun h => hk (by dsimp [πInv]; rw [h]; exact (bijInv_left hg'.1 k).symm)
      simp [hne, fZero_mul]
  · intro x y
    funext i
    dsimp [matVec, evoMul, monAct, P]
    rw [finSum_single (π i)]
    · simp only [↓reduceIte]
      rw [← finSum_mul_left]
      -- Reindex RHS sum over j using π
      have hPx : ∀ j, finSum n (fun k => fMul (if π j = k then fInv (lam j) else fZero) (x k)) =
          fMul (fInv (lam j)) (x (π j)) := by
        intro j
        rw [finSum_single (π j)]
        · simp
        · intro k hk; have : π j ≠ k := fun h => hk h.symm; simp [this, fZero_mul]
      have hPy : ∀ j, finSum n (fun k => fMul (if π j = k then fInv (lam j) else fZero) (y k)) =
          fMul (fInv (lam j)) (y (π j)) := by
        intro j
        rw [finSum_single (π j)]
        · simp
        · intro k hk; have : π j ≠ k := fun h => hk h.symm; simp [this, fZero_mul]
      have hRHS : finSum n (fun j =>
          fMul (fMul (fInv (lam i)) (fMul (fMul (lam j) (lam j)) (M (π i) (π j))))
            (fMul (finSum n (fun k => fMul (if π j = k then fInv (lam j) else fZero) (x k)))
                  (finSum n (fun k => fMul (if π j = k then fInv (lam j) else fZero) (y k))))) =
          finSum n (fun j => fMul (fInv (lam i)) (fMul (M (π i) (π j)) (fMul (x (π j)) (y (π j))))) := by
        apply finSum_congr
        intro j
        rw [hPx j, hPy j]
        have hj := hg'.2 j
        have hcancel : fMul (fMul (lam j) (lam j))
            (fMul (fMul (fInv (lam j)) (x (π j))) (fMul (fInv (lam j)) (y (π j)))) =
            fMul (x (π j)) (y (π j)) := by
          calc
            fMul (fMul (lam j) (lam j))
                (fMul (fMul (fInv (lam j)) (x (π j))) (fMul (fInv (lam j)) (y (π j))))
              = fMul (fMul (lam j) (lam j))
                  (fMul (fMul (fInv (lam j)) (fInv (lam j))) (fMul (x (π j)) (y (π j)))) := by
                    apply congrArg (fMul _)
                    rw [fMul_assoc (fInv (lam j)), ← fMul_assoc (x (π j)) (fInv (lam j)),
                        fMul_comm (x (π j)) (fInv (lam j)), fMul_assoc (fInv (lam j)) (x (π j)),
                        ← fMul_assoc (fInv (lam j)) (fInv (lam j))]
            _ = fMul (fMul (fMul (lam j) (lam j)) (fMul (fInv (lam j)) (fInv (lam j))))
                  (fMul (x (π j)) (y (π j))) := by rw [← fMul_assoc]
            _ = fMul fOne (fMul (x (π j)) (y (π j))) := by
                  have h1 : fMul (fMul (lam j) (lam j)) (fMul (fInv (lam j)) (fInv (lam j))) = fOne := by
                    rw [← fInv_mul_distrib hj hj, fMul_inv _ (fMul_ne_zero hj hj)]
                  rw [h1]
            _ = fMul (x (π j)) (y (π j)) := fOne_mul _
        rw [fMul_assoc (fInv (lam i)), fMul_assoc (fMul (lam j) (lam j)),
            fMul_comm (M (π i) (π j)), ← fMul_assoc (fMul (lam j) (lam j)),
            fMul_comm (fMul (fMul (lam j) (lam j)) _), ← fMul_assoc,
            fMul_assoc (fInv (lam i)), hcancel]
      rw [hRHS]
      -- Now finSum over j of f(π j) equals finSum over j of f(j) since π is bijective
      have finSum_bij : ∀ (f : Fin n → K), finSum n (fun j => f (π j)) = finSum n f := by
        intro f
        have hlist : ∀ (l : List (Fin n)), l.Nodup →
            (∀ x, x ∈ l) →
            l.foldr (fun j acc => fAdd (f j) acc) fZero = finSum n f := by
          intro l hnd hcomp
          -- Prove foldr is invariant under permutation of nodup lists
          have hfin : (finList n).foldr (fun j acc => fAdd (f j) acc) fZero = finSum n f := by
            have hgen : ∀ {m : Nat} (g : Fin m → K),
                (finList m).foldr (fun j acc => fAdd (g j) acc) fZero = finSum m g := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ k ih =>
                intro g
                simp only [finList, List.foldr_cons, List.foldr_map, finSum]
                exact congrArg (fAdd (g 0)) (ih (fun j => g j.succ))
            exact hgen f
          rw [← hfin]
          have hperm : ∀ {α : Type} (g : α → K) {l1 l2 : List α},
              l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
              l1.foldr (fun j acc => fAdd (g j) acc) fZero =
              l2.foldr (fun j acc => fAdd (g j) acc) fZero := by
            intro α g l1
            induction l1 with
            | nil =>
              intro l2 _ _ hiff
              cases l2 with
              | nil => rfl
              | cons b t => exact absurd ((hiff b).mpr (List.Mem.head t)) (by simp)
            | cons a t ih =>
              intro l2 hnd1 hnd2 hiff
              have hnot : a ∉ t := (List.nodup_cons.mp hnd1).1
              have hnd_t : t.Nodup := (List.nodup_cons.mp hnd1).2
              have ha : a ∈ l2 := (hiff a).mp (List.Mem.head t)
              rcases List.append_of_mem ha with ⟨l2a, l2b, rfl⟩
              have hnd_rem : (l2a ++ l2b).Nodup := by
                rw [List.nodup_append] at hnd2 ⊢
                rcases hnd2 with ⟨ha2, hcons, hdisj⟩
                have hb2 := (List.nodup_cons.mp hcons).2
                exact ⟨ha2, hb2, fun x hx y hy => hdisj x hx y (List.Mem.tail a hy)⟩
              have hiff_t : ∀ x, x ∈ t ↔ x ∈ l2a ++ l2b := by
                intro x
                constructor
                · intro hx
                  have hx2 := (hiff x).mp (List.Mem.tail a hx)
                  rcases List.mem_append.mp hx2 with h1 | h2
                  · exact List.mem_append_left l2b h1
                  · rcases List.mem_cons.mp h2 with rfl | h3
                    · exact absurd hx hnot
                    · exact List.mem_append_right l2a h3
                · intro hx
                  have hx2 : x ∈ l2a ++ a :: l2b := by
                    rcases List.mem_append.mp hx with h1 | h2
                    · exact List.mem_append_left _ h1
                    · exact List.mem_append_right _ (List.Mem.tail a h2)
                  rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | ht
                  · exfalso
                    rw [List.nodup_append] at hnd2
                    rcases List.mem_append.mp hx with h1 | h2
                    · exact hnd2.2.2 x h1 x (List.Mem.head l2b) rfl
                    · exact (List.nodup_cons.mp hnd2.2.1).1 h2
                  · exact ht
              have hfold_app : ∀ (u v : List α),
                  (u ++ v).foldr (fun j acc => fAdd (g j) acc) fZero =
                  fAdd (u.foldr (fun j acc => fAdd (g j) acc) fZero)
                       (v.foldr (fun j acc => fAdd (g j) acc) fZero) := by
                intro u v
                induction u with
                | nil => simp [fZero_add]
                | cons c u' ihu => simp only [List.cons_append, List.foldr_cons, ihu, fAdd_assoc]
              simp only [List.foldr_cons]
              rw [ih hnd_t hnd_rem hiff_t, hfold_app l2a l2b, hfold_app l2a (a :: l2b),
                  List.foldr_cons, ← fAdd_assoc, fAdd_comm (g a), fAdd_assoc]
          exact hperm f hnd (nodup_finList n) (fun x => ⟨fun _ => mem_finList x, fun _ => hcomp x⟩)
        have hmap_fold : ((finList n).map π).foldr (fun j acc => fAdd (f j) acc) fZero =
            finSum n (fun j => f (π j)) := by
          rw [List.foldr_map]
          have hfin : ∀ {m : Nat} (g : Fin m → K),
              (finList m).foldr (fun j acc => fAdd (g j) acc) fZero = finSum m g := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ k ih =>
              intro g
              simp only [finList, List.foldr_cons, List.foldr_map, finSum]
              exact congrArg (fAdd (g 0)) (ih (fun j => g j.succ))
          exact hfin (fun j => f (π j))
        rw [← hmap_fold]
        exact hlist ((finList n).map π) (nodup_map_inj hg'.1.1 (nodup_finList n))
          (fun y => let ⟨x, hx⟩ := hg'.1.2 y; hx ▸ List.mem_map_of_mem (mem_finList x))
      exact (finSum_bij (fun j => fMul (fInv (lam i)) (fMul (M (π i) j) (fMul (x j) (y j))))).symm
    · intro k hki
      have : π i ≠ k := fun h => hki h.symm
      simp [this, fZero_mul]

/-- Monomial orbit equivalence on `Mat K n`. -/
def MonEquiv {n : Nat} (M1 M2 : Mat K n) : Prop :=
  ∃ g ∈ allMonGrp K n, monAct g M1 = M2

theorem monEquiv_refl {n : Nat} (M : Mat K n) : MonEquiv M M :=
  ⟨monId n, monId_mem n, monAct_id M⟩

theorem monEquiv_symm {n : Nat} {M1 M2 : Mat K n} (h : MonEquiv M1 M2) : MonEquiv M2 M1 := by
  rcases h with ⟨g, hg, rfl⟩
  exact ⟨monInv g hg, monInv_mem hg, monAct_inv_left hg M1⟩

theorem monEquiv_trans {n : Nat} {M1 M2 M3 : Mat K n}
    (h12 : MonEquiv M1 M2) (h23 : MonEquiv M2 M3) : MonEquiv M1 M3 := by
  rcases h12 with ⟨g1, hg1, rfl⟩
  rcases h23 with ⟨g2, hg2, rfl⟩
  exact ⟨monMul g2 g1, monMul_mem hg2 hg1, (monAct_mul hg2 hg1 M1).symm⟩

/-- Burnside's lemma on `MonGrp K n` acting on `Mat K n`:
    `(|G_n|) * evoIsoCount K n <= ∑_{g ∈ G_n} |Fix(g)|`. -/
noncomputable def fixCount {n : Nat} (g : MonEl K n) : Nat :=
  ((allMats K n).filter (fun M => decProp (monAct g M = M))).length

theorem burnside_upper_bound (K : Type) [FinField K] (n : Nat) :
    (allMonGrp K n).length * evoIsoCount K n ≤
    listSum ((allMonGrp K n).map (fixCount (K := K) (n := n))) := by
  let stabCount : Mat K n → Nat := fun M =>
    ((allMonGrp K n).filter (fun g => decProp (monAct g M = M))).length
  have hdouble : listSum ((allMonGrp K n).map (fixCount (K := K) (n := n))) =
      listSum ((allMats K n).map stabCount) := by
    have h1 : ∀ g, fixCount (K := K) (n := n) g =
        listSum ((allMats K n).map (fun M => if decProp (monAct g M = M) then 1 else 0)) :=
      fun g => length_filter_eq_sum_ite _ (allMats K n)
    have h2 : ∀ M, stabCount M =
        listSum ((allMonGrp K n).map (fun g => if decProp (monAct g M = M) then 1 else 0)) :=
      fun M => length_filter_eq_sum_ite _ (allMonGrp K n)
    calc
      listSum ((allMonGrp K n).map (fixCount (K := K) (n := n)))
        = listSum ((allMonGrp K n).map (fun g =>
            listSum ((allMats K n).map (fun M =>
              if decProp (monAct g M = M) then 1 else 0)))) := by
            congr 1; apply List.map_congr_left; intro g _; exact h1 g
      _ = listSum ((allMats K n).map (fun M =>
            listSum ((allMonGrp K n).map (fun g =>
              if decProp (monAct g M = M) then 1 else 0)))) :=
            listSum_swap _ _ _
      _ = listSum ((allMats K n).map stabCount) := by
            congr 1; apply List.map_congr_left; intro M _; exact (h2 M).symm
  rw [hdouble]
  have horb : ∀ R : Mat K n,
      (allMonGrp K n).length =
      listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map stabCount) := by
    intro R
    have hfib : ∀ M : Mat K n, MonEquiv R M →
        ((allMonGrp K n).filter (fun g => decProp (monAct g R = M))).length =
        stabCount M := by
      intro M hRM
      rcases hRM with ⟨g0, hg0, rfl⟩
      let L1 := (allMonGrp K n).filter (fun g => decProp (monAct g R = monAct g0 R))
      let L2 := (allMonGrp K n).filter (fun h => decProp (monAct h (monAct g0 R) = monAct g0 R))
      have hnd1 : L1.Nodup := nodup_filter _ (nodup_allMonGrp K n)
      have hnd2 : L2.Nodup := nodup_filter _ (nodup_allMonGrp K n)
      apply Nat.le_antisymm
      · refine length_le_of_inj L1 L2 (fun g => monMul g (monInv g0 hg0)) hnd1 ?_ ?_
        · intro g1 hg1 g2 hg2 hEq
          have hg1m := (List.mem_filter.mp hg1).1
          have hg2m := (List.mem_filter.mp hg2).1
          have hmul : ∀ g ∈ allMonGrp K n, monMul (monMul g (monInv g0 hg0)) g0 = g := by
            intro g _
            have hg0' := mem_allMonGrp.mp hg0
            dsimp [monMul, monInv]
            apply Prod.ext
            · funext i; exact bijInv_right hg0'.1 (g.1 i)
            · funext i; dsimp only
              rw [fMul_assoc, fInv_mul (hg0'.2 _), fMul_one]
          have hc := congrArg (fun x => monMul x g0) hEq
          rw [hmul g1 hg1m, hmul g2 hg2m] at hc
          exact hc
        · intro g hg
          have hg_mem := (List.mem_filter.mp hg).1
          have hg_eq : monAct g R = monAct g0 R := decProp_eq_true.mp (List.mem_filter.mp hg).2
          rw [List.mem_filter]
          refine ⟨monMul_mem hg_mem (monInv_mem hg0), decProp_eq_true.mpr ?_⟩
          rw [← monAct_mul hg_mem (monInv_mem hg0), monAct_inv_left hg0 R, hg_eq]
      · refine length_le_of_inj L2 L1 (fun h => monMul h g0) hnd2 ?_ ?_
        · intro h1 hh1 h2 hh2 hEq
          have hh1m := (List.mem_filter.mp hh1).1
          have hh2m := (List.mem_filter.mp hh2).1
          have hmul : ∀ h ∈ allMonGrp K n, monMul (monMul h g0) (monInv g0 hg0) = h := by
            intro h _
            have hg0' := mem_allMonGrp.mp hg0
            dsimp [monMul, monInv]
            apply Prod.ext
            · funext i; exact bijInv_left hg0'.1 (h.1 i)
            · funext i; dsimp only
              rw [bijInv_left hg0'.1 (h.1 i), fMul_assoc, fMul_inv _ (hg0'.2 _), fMul_one]
          have hc := congrArg (fun x => monMul x (monInv g0 hg0)) hEq
          rw [hmul h1 hh1m, hmul h2 hh2m] at hc
          exact hc
        · intro h hh
          have hh_mem := (List.mem_filter.mp hh).1
          have hh_eq : monAct h (monAct g0 R) = monAct g0 R := decProp_eq_true.mp (List.mem_filter.mp hh).2
          rw [List.mem_filter]
          refine ⟨monMul_mem hh_mem hg0, decProp_eq_true.mpr ?_⟩
          rw [← monAct_mul hh_mem hg0, hh_eq]
    have hpart : (allMonGrp K n).length =
        listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map
          (fun M => ((allMonGrp K n).filter (fun g => decProp (monAct g R = M))).length)) := by
      have h1 : ∀ M,
          ((allMonGrp K n).filter (fun g => decProp (monAct g R = M))).length =
          listSum ((allMonGrp K n).map (fun g => if decProp (monAct g R = M) then 1 else 0)) :=
        fun M => length_filter_eq_sum_ite _ (allMonGrp K n)
      have hsum_eq : listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map
            (fun M => ((allMonGrp K n).filter (fun g => decProp (monAct g R = M))).length)) =
          listSum ((allMonGrp K n).map (fun g =>
            listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map
              (fun M => if decProp (monAct g R = M) then 1 else 0)))) := by
        rw [← listSum_swap]
        congr 1; apply List.map_congr_left; intro M _; exact h1 M
      rw [hsum_eq]
      have hone : ∀ g ∈ allMonGrp K n,
          listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map
            (fun M => if decProp (monAct g R = M) then 1 else 0)) = 1 := by
        intro g hg
        rw [← length_filter_eq_sum_ite]
        have hiff : ∀ M, M ∈ ((allMats K n).filter (fun M => decProp (MonEquiv R M))).filter
            (fun M => decProp (monAct g R = M)) ↔ M ∈ [monAct g R] := by
          intro M
          simp only [List.mem_filter, List.mem_singleton]
          constructor
          · rintro ⟨_, hEq⟩; exact (decProp_eq_true.mp hEq).symm
          · rintro rfl
            exact ⟨⟨mem_allMats _, decProp_eq_true.mpr ⟨g, hg, rfl⟩⟩, decProp_eq_true.mpr rfl⟩
        exact length_eq_of_nodup_equiv
          (nodup_filter _ (nodup_filter _ (nodup_allMats K n))) (by simp) hiff
      have h2 : listSum ((allMonGrp K n).map (fun g =>
            listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map
              (fun M => if decProp (monAct g R = M) then 1 else 0)))) =
          listSum ((allMonGrp K n).map (fun _ => 1)) := by
        congr 1; apply List.map_congr_left; exact hone
      rw [h2, listSum_map_const, Nat.mul_one]
    rw [hpart]
    congr 1; apply List.map_congr_left
    intro M hM
    exact hfib M (decProp_eq_true.mp (List.mem_filter.mp hM).2)
  have hsum_reps : (allMonGrp K n).length * evoIsoCount K n =
      listSum ((evoIsoReps K n).map (fun R =>
        listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map stabCount))) := by
    dsimp [evoIsoCount]
    rw [Nat.mul_comm, ← listSum_map_const (evoIsoReps K n) (allMonGrp K n).length]
    congr 1; apply List.map_congr_left; intro R _; exact horb R
  rw [hsum_reps]
  have hrew : ∀ R,
      listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map stabCount) =
      listSum ((allMats K n).map (fun M =>
        if decProp (MonEquiv R M) then stabCount M else 0)) := by
    intro R
    induction (allMats K n) with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, listSum_cons]
      cases decProp (MonEquiv R a) <;> simp [ih]
  calc
    listSum ((evoIsoReps K n).map (fun R =>
        listSum (((allMats K n).filter (fun M => decProp (MonEquiv R M))).map stabCount)))
      = listSum ((evoIsoReps K n).map (fun R =>
          listSum ((allMats K n).map (fun M =>
            if decProp (MonEquiv R M) then stabCount M else 0)))) := by
          congr 1; apply List.map_congr_left; intro R _; exact hrew R
    _ = listSum ((allMats K n).map (fun M =>
          listSum ((evoIsoReps K n).map (fun R =>
            if decProp (MonEquiv R M) then stabCount M else 0)))) :=
          listSum_swap _ _ _
    _ ≤ listSum ((allMats K n).map stabCount) := by
          apply listSum_map_le
          intro M _
          have hdisj : ∀ (l : List (Mat K n)),
              l.Pairwise (fun R1 R2 => ¬ AlgIso R1 R2) →
              listSum (l.map (fun R =>
                if decProp (MonEquiv R M) then stabCount M else 0)) ≤ stabCount M := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons a t ih =>
              intro hp
              have ha := (List.pairwise_cons.mp hp).1
              have ht := (List.pairwise_cons.mp hp).2
              simp only [List.map_cons, listSum_cons]
              by_cases hMa : MonEquiv a M
              · have hdec : decProp (MonEquiv a M) = true := decProp_eq_true.mpr hMa
                have hzero : listSum (t.map (fun R =>
                    if decProp (MonEquiv R M) then stabCount M else 0)) = 0 := by
                  have hall0 : ∀ R ∈ t,
                      (if decProp (MonEquiv R M) then stabCount M else 0) = 0 := by
                    intro R hR
                    by_cases hMR : MonEquiv R M
                    · exfalso
                      have haR : MonEquiv a R := monEquiv_trans hMa (monEquiv_symm hMR)
                      rcases haR with ⟨g, hg, rfl⟩
                      exact ha (monAct g a) hR (monAct_algIso hg a)
                    · simp [decProp_eq_false.mpr hMR]
                  have hmap0 : t.map (fun R =>
                      if decProp (MonEquiv R M) then stabCount M else 0) =
                      t.map (fun _ => 0) := List.map_congr_left hall0
                  rw [hmap0, listSum_map_const]; omega
                simp [hdec, hzero]
              · simp [decProp_eq_false.mpr hMa, ih ht]
          exact hdisj (evoIsoReps K n) evoIsoReps_pairwise

/-! ## Section 5: Minimum-Weight Uniqueness Criterion and Lower-Bound Fiber Lemma -/

def allVecs (K : Type) [FinField K] (n : Nat) : List (Vec K n) :=
  allFunList (FinField.elems (K := K)) n

theorem length_allVecs (K : Type) [FinField K] (n : Nat) :
    (allVecs K n).length = fCard K ^ n := length_allFunList _ n

theorem mem_allVecs {n : Nat} (v : Vec K n) : v ∈ allVecs K n :=
  mem_allFunList FinField.elems_complete v

theorem nodup_allVecs (K : Type) [FinField K] (n : Nat) : (allVecs K n).Nodup :=
  nodup_allFunList FinField.elems_nodup n

def vecZero {n : Nat} : Vec K n := fun _ => fZero

noncomputable def kerList {n : Nat} (M : Mat K n) : List (Vec K n) :=
  (allVecs K n).filter (fun w => decProp (matVec M w = vecZero))

def hammingWeight {n : Nat} (w : Vec K n) : Nat :=
  ((finList n).filter (fun i => decide (w i ≠ fZero))).length

def basisVec {n : Nat} (k : Fin n) : Vec K n :=
  fun i => if i = k then fOne else fZero

theorem matVec_basisVec {n : Nat} (Q : Mat K n) (k : Fin n) :
    matVec Q (basisVec k) = fun i => Q i k := by
  funext i
  dsimp [matVec, basisVec]
  rw [finSum_single k]
  · simp [fMul_one]
  · intro j hjk; simp [hjk, fMul_zero]

theorem evoMul_basisVec_ne {n : Nat} (M' : Mat K n) {k l : Fin n} (hkl : k ≠ l) :
    evoMul M' (basisVec k) (basisVec l) = vecZero := by
  funext i
  dsimp [evoMul, basisVec, vecZero]
  rw [finSum_congr (g := fun _ => fZero)]
  · exact finSum_zero n
  · intro j
    by_cases hjk : j = k
    · subst hjk; simp [hkl, fMul_zero]
    · simp [hjk, fZero_mul, fMul_zero]

theorem hadamard_in_ker {n : Nat} {M M' P Q : Mat K n}
    (hPQ : matMul P Q = matId n) (hQP : matMul Q P = matId n)
    (hhom : ∀ x y : Vec K n, matVec P (evoMul M x y) = evoMul M' (matVec P x) (matVec P y))
    {k l : Fin n} (hkl : k ≠ l) :
    matVec M (fun i => fMul (Q i k) (Q i l)) = vecZero := by
  have h1 := hhom (matVec Q (basisVec k)) (matVec Q (basisVec l))
  rw [← matVec_mul, hPQ, matVec_id, ← matVec_mul, hPQ, matVec_id,
      evoMul_basisVec_ne M' hkl] at h1
  have h2 := congrArg (matVec Q) h1
  rw [← matVec_mul, hQP, matVec_id] at h2
  have hQz : matVec Q vecZero = vecZero := matVec_zero Q
  rw [hQz] at h2
  have h3 : evoMul M (matVec Q (basisVec k)) (matVec Q (basisVec l)) =
      matVec M (fun i => fMul (Q i k) (Q i l)) := by
    rw [matVec_basisVec, matVec_basisVec]
    funext i
    rfl
  rw [← h3]
  exact h2

theorem uniqueness_of_natural_basis {n r : Nat} {M M' : Mat K n}
    (hker : (kerList M).length ≤ fCard K ^ r)
    (hwt : ∀ w : Vec K n, w ≠ vecZero → matVec M w = vecZero → r + 2 ≤ hammingWeight w)
    (hiso : AlgIso M M') :
    MonEquiv M M' := by
  rcases hiso with ⟨P, Q, hPQ, hQP, hhom⟩
  have hrow_at_most_one : ∀ (i0 k l : Fin n), Q i0 k ≠ fZero → Q i0 l ≠ fZero → k = l := by
    intro i0 k l hk hl
    refine Classical.byContradiction (fun hkl => ?_)
    let v : Vec K n := fun i => fMul (Q i k) (Q i l)
    have hv_ker : matVec M v = vecZero := hadamard_in_ker hPQ hQP hhom hkl
    have hv_ne : v ≠ vecZero := by
      intro hEq
      have hi0 := congrFun hEq i0
      exact fMul_ne_zero hk hl hi0
    let S : List (Fin n) := (finList n).filter (fun i => decide (v i ≠ fZero))
    have hS_len : r + 2 ≤ S.length := hwt v hv_ne hv_ker
    have hS_nd : S.Nodup := nodup_filter _ (nodup_finList n)
    have hQik_ne : ∀ i ∈ S, Q i k ≠ fZero := by
      intro i hi
      have hvi : fMul (Q i k) (Q i l) ≠ fZero := of_decide_eq_true (List.mem_filter.mp hi).2
      intro hz; apply hvi; rw [hz, fZero_mul]
    let Phi : K × Vec K n → (Fin S.length → K) := fun cw idx =>
      let i := S.get idx
      fAdd (fMul cw.1 (Q i k)) (fMul (fInv (Q i k)) (cw.2 i))
    have hsurj : ∀ y ∈ allVecs K S.length,
        ∃ cw ∈ listProd (FinField.elems (K := K)) (kerList M), Phi cw = y := by
      intro y _
      let ytilde : Vec K n := fun i =>
        match S.idxOf? i with
        | some idx =>
          if hlt : idx < S.length then y ⟨idx, hlt⟩ else fZero
        | none => fZero
      have hytilde : ∀ idx : Fin S.length, ytilde (S.get idx) = y idx := by
        intro idx
        dsimp [ytilde]
        have hidx_gen : ∀ (L : List (Fin n)), L.Nodup →
            ∀ j : Fin L.length, L.idxOf? (L.get j) = some j.val := by
          intro L
          induction L with
          | nil => intro _ j; exact Fin.elim0 j
          | cons a t ih =>
            intro hnd j
            have hnot : a ∉ t := (List.nodup_cons.mp hnd).1
            have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
            rcases j with ⟨iv, hiv⟩
            cases iv with
            | zero => simp [List.idxOf?_cons]
            | succ iv' =>
              have hne : a ≠ t.get ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ := by
                intro hEq; apply hnot; rw [hEq]; exact List.get_mem t _
              have hbeq : (a == t.get ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩) = false :=
                beq_false_of_ne hne
              simp only [List.get_cons_succ, List.idxOf?_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
              rw [ih hnd_t ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩]
              rfl
        have hidx : S.idxOf? (S[idx.val]) = some idx.val := hidx_gen S hS_nd idx
        rw [hidx]
        simp [idx.isLt]
      let x : Vec K n := matVec P ytilde
      have hQx : matVec Q x = ytilde := by rw [← matVec_mul, hQP, matVec_id]
      let c : K := x k
      let w : Vec K n := fun i =>
        finSum n (fun m => if m = k then fZero else fMul (x m) (fMul (Q i k) (Q i m)))
      have hw_ker : matVec M w = vecZero := by
        funext r0
        dsimp [matVec, w, vecZero]
        calc
          finSum n (fun j => fMul (M r0 j) (finSum n (fun m => if m = k then fZero else fMul (x m) (fMul (Q j k) (Q j m)))))
            = finSum n (fun j => finSum n (fun m => fMul (M r0 j) (if m = k then fZero else fMul (x m) (fMul (Q j k) (Q j m))))) := by
                apply finSum_congr; intro j; exact (finSum_mul_left _ _).symm
          _ = finSum n (fun m => finSum n (fun j => fMul (M r0 j) (if m = k then fZero else fMul (x m) (fMul (Q j k) (Q j m))))) :=
                finSum_swap _
          _ = finSum n (fun _ => fZero) := by
                apply finSum_congr; intro m
                by_cases hmk : m = k
                · simp only [hmk, ↓reduceIte]
                  rw [finSum_congr (g := fun _ => fZero) (fun j => fMul_zero _)]
                  exact finSum_zero n
                · simp only [hmk, ↓reduceIte]
                  have hkm : k ≠ m := fun h => hmk h.symm
                  have h0 := congrFun (hadamard_in_ker hPQ hQP hhom hkm) r0
                  dsimp [matVec, vecZero] at h0
                  have hpull : finSum n (fun j => fMul (M r0 j) (fMul (x m) (fMul (Q j k) (Q j m)))) =
                      fMul (x m) (finSum n (fun j => fMul (M r0 j) (fMul (Q j k) (Q j m)))) := by
                    rw [← finSum_mul_left]
                    apply finSum_congr; intro j
                    rw [← fMul_assoc, fMul_comm (M r0 j) (x m), fMul_assoc]
                  rw [hpull, h0, fMul_zero]
          _ = fZero := finSum_zero n
      refine ⟨(c, w), mem_listProd.mpr ⟨FinField.elems_complete c,
        List.mem_filter.mpr ⟨mem_allVecs w, decProp_eq_true.mpr hw_ker⟩⟩, ?_⟩
      funext idx
      let i := S.get idx
      have hi_mem : i ∈ S := List.get_mem S idx
      have hqne : Q i k ≠ fZero := hQik_ne i hi_mem
      change fAdd (fMul c (Q i k)) (fMul (fInv (Q i k)) (w i)) = y idx
      dsimp [c, w]
      rw [← finSum_mul_left]
      have hterm : finSum n (fun m =>
          fMul (fInv (Q i k)) (if m = k then fZero else fMul (x m) (fMul (Q i k) (Q i m)))) =
          finSum n (fun m => if m = k then fZero else fMul (Q i m) (x m)) := by
        apply finSum_congr; intro m
        by_cases hmk : m = k
        · simp [hmk, fMul_zero]
        · simp only [hmk, ↓reduceIte]
          rw [← fMul_assoc (fInv (Q i k)) (x m), fMul_comm (fInv (Q i k)) (x m),
              fMul_assoc (x m), ← fMul_assoc (fInv (Q i k)) (Q i k),
              fInv_mul hqne, fOne_mul, fMul_comm (x m)]
      rw [hterm]
      have hadd_k : fAdd (fMul (x k) (Q i k))
          (finSum n (fun m => if m = k then fZero else fMul (Q i m) (x m))) =
          finSum n (fun m => fMul (Q i m) (x m)) := by
        have hsingle : fMul (x k) (Q i k) =
            finSum n (fun m => if m = k then fMul (Q i m) (x m) else fZero) := by
          rw [finSum_single k]
          · simp [fMul_comm]
          · intro m hm; simp [hm]
        rw [hsingle, ← finSum_add]
        apply finSum_congr; intro m
        by_cases hmk : m = k
        · simp [hmk, fAdd_zero]
        · simp [hmk, fZero_add]
      rw [hadd_k]
      have hQxi : finSum n (fun m => fMul (Q i m) (x m)) = ytilde i := congrFun hQx i
      rw [hQxi, hytilde idx]
    have hcard := length_le_of_surj
      (listProd (FinField.elems (K := K)) (kerList M)) (allVecs K S.length)
      Phi (nodup_allVecs K S.length) hsurj
    rw [length_allVecs, length_listProd] at hcard
    change fCard K ^ S.length ≤ fCard K * (kerList M).length at hcard
    have hq2 : 2 ≤ fCard K := fCard_ge_two (K := K)
    have hpow1 : fCard K ^ (r + 2) ≤ fCard K ^ S.length :=
      Nat.pow_le_pow_right (by omega) hS_len
    have hpow2 : fCard K * (kerList M).length ≤ fCard K ^ (r + 1) := by
      calc
        fCard K * (kerList M).length ≤ fCard K * fCard K ^ r := Nat.mul_le_mul_left _ hker
        _ = fCard K ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : fCard K ^ (r + 1) < fCard K ^ (r + 2) := by
      have hpos : 0 < fCard K ^ (r + 1) := Nat.pow_pos (by omega)
      have hmul : fCard K ^ (r + 1) * 1 < fCard K ^ (r + 1) * fCard K :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      rw [Nat.mul_one] at hmul
      calc
        fCard K ^ (r + 1) < fCard K ^ (r + 1) * fCard K := hmul
        _ = fCard K ^ (r + 2) := (Nat.pow_succ (fCard K) (r + 1)).symm
    omega
  have hcol_ne : ∀ j : Fin n, ∃ i : Fin n, Q i j ≠ fZero := by
    intro j
    refine Classical.byContradiction (fun hall => ?_)
    have hQj0 : matVec Q (basisVec j) = vecZero := by
      funext i
      rw [matVec_basisVec]
      exact Classical.byContradiction (fun hne => hall ⟨i, hne⟩)
    have h1 := congrArg (matVec P) hQj0
    rw [← matVec_mul, hPQ, matVec_id] at h1
    have hPz : matVec P vecZero = vecZero := matVec_zero P
    rw [hPz] at h1
    have hj := congrFun h1 j
    dsimp [basisVec, vecZero] at hj
    simp only [↓reduceIte] at hj
    exact FinField.zero_ne_one hj.symm
  let π : Fin n → Fin n := fun j => Classical.choose (hcol_ne j)
  have hπ_ne : ∀ j : Fin n, Q (π j) j ≠ fZero := fun j => Classical.choose_spec (hcol_ne j)
  have hπ_inj : ∀ j1 j2, π j1 = π j2 → j1 = j2 := by
    intro j1 j2 hEq
    have h1 := hπ_ne j1
    have h2 := hπ_ne j2
    rw [hEq] at h1
    exact hrow_at_most_one (π j2) j1 j2 h1 h2
  have hπ_bij : isBij π := isBij_of_inj hπ_inj
  have hQ_zero : ∀ i j : Fin n, i ≠ π j → Q i j = fZero := by
    intro i j hne
    refine Classical.byContradiction (fun hnz => ?_)
    rcases hπ_bij.2 i with ⟨j', rfl⟩
    have hjj' : j = j' := hrow_at_most_one (π j') j j' hnz (hπ_ne j')
    subst hjj'
    exact hne rfl
  let lam : Fin n → K := fun j => Q (π j) j
  let g : MonEl K n := (π, lam)
  have hg_mem : g ∈ allMonGrp K n := mem_allMonGrp.mpr ⟨hπ_bij, hπ_ne⟩
  refine ⟨g, hg_mem, ?_⟩
  have hP_basis : ∀ i : Fin n, matVec P (basisVec (π i)) = fun r0 => if r0 = i then fInv (lam i) else fZero := by
    intro i
    have hQei : matVec Q (basisVec i) = fun r0 => fMul (lam i) (basisVec (π i) r0) := by
      funext r0
      rw [matVec_basisVec]
      dsimp [basisVec]
      by_cases hr : r0 = π i
      · subst hr; simp [lam, fMul_one]
      · simp [hr, hQ_zero r0 i hr, fMul_zero]
    have h1 : matVec P (matVec Q (basisVec i)) = basisVec i := by
      rw [← matVec_mul, hPQ, matVec_id]
    rw [hQei, matVec_smul] at h1
    funext r0
    have hr0 := congrFun h1 r0
    have h2 := congrArg (fMul (fInv (lam i))) hr0
    rw [← fMul_assoc, fInv_mul (hπ_ne i), fOne_mul] at h2
    rw [h2]
    dsimp [basisVec]
    by_cases hri : r0 = i
    · subst hri; simp [fMul_one]
    · simp [hri, fMul_zero]
  funext i j
  have h1 := hhom (matVec Q (basisVec j)) (matVec Q (basisVec j))
  rw [← matVec_mul, hPQ, matVec_id] at h1
  have hRHS : evoMul M' (basisVec j) (basisVec j) i = M' i j := by
    dsimp [evoMul, basisVec]
    rw [finSum_single j]
    · simp [fMul_one]
    · intro k hk; simp [hk, fMul_zero]
  have hLHS_mul : evoMul M (matVec Q (basisVec j)) (matVec Q (basisVec j)) =
      fun r0 => fMul (fMul (lam j) (lam j)) (M r0 (π j)) := by
    rw [matVec_basisVec]
    funext r0
    dsimp [evoMul]
    rw [finSum_single (π j)]
    · rw [fMul_comm (M r0 (π j))]
    · intro k hk
      rw [hQ_zero k j hk, fZero_mul, fMul_zero]
  have hLHS_P : matVec P (evoMul M (matVec Q (basisVec j)) (matVec Q (basisVec j))) i =
      monAct g M i j := by
    rw [hLHS_mul]
    dsimp [matVec, monAct, g]
    have hP_entry : ∀ r0 : Fin n, P i r0 = if r0 = π i then fInv (lam i) else fZero := by
      intro r0
      rcases hπ_bij.2 r0 with ⟨k, rfl⟩
      have hk := congrFun (hP_basis k) i
      rw [matVec_basisVec] at hk
      dsimp only at hk
      rw [hk]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : π k ≠ π i := fun h => hik (hπ_inj k i h).symm
        simp [hik, hne]
    rw [finSum_single (π i)]
    · rw [hP_entry (π i)]; simp
    · intro r0 hr0
      rw [hP_entry r0]; simp [hr0, fZero_mul]
  have hi := congrFun h1 i
  rw [hLHS_P, hRHS] at hi
  exact hi

noncomputable def goodMats (K : Type) [FinField K] (n r0 : Nat) : List (Mat K n) :=
  (allMats K n).filter (fun M =>
    decProp ((kerList M).length ≤ fCard K ^ (r0 - 1) ∧
      ∀ w : Vec K n, w ≠ vecZero → matVec M w = vecZero → r0 + 1 ≤ hammingWeight w))

theorem lower_bound_goodMats (K : Type) [FinField K] (n r0 : Nat) (hr0 : 1 ≤ r0) :
    (goodMats K n r0).length ≤ (allMonGrp K n).length * evoIsoCount K n := by
  have hfib_le : ∀ R ∈ evoIsoReps K n,
      ((goodMats K n r0).filter (fun M => decProp (AlgIso M R))).length ≤
      (allMonGrp K n).length := by
    intro R _
    let F := (goodMats K n r0).filter (fun M => decProp (AlgIso M R))
    change F.length ≤ (allMonGrp K n).length
    cases hF : F with
    | nil => exact Nat.zero_le _
    | cons M0 rest =>
      have hM0_mem : M0 ∈ F := by rw [hF]; exact List.Mem.head rest
      have hM0_good := decProp_eq_true.mp (List.mem_filter.mp (List.mem_filter.mp hM0_mem).1).2
      have hM0_iso : AlgIso M0 R := decProp_eq_true.mp (List.mem_filter.mp hM0_mem).2
      have hsurj : ∀ M ∈ F, ∃ g ∈ allMonGrp K n, monAct g M0 = M := by
        intro M hM
        have hM_iso : AlgIso M R := decProp_eq_true.mp (List.mem_filter.mp hM).2
        have hM0M : AlgIso M0 M := algIso_trans hM0_iso (algIso_symm hM_iso)
        have hr_eq : (r0 - 1) + 2 = r0 + 1 := by omega
        exact uniqueness_of_natural_basis hM0_good.1 (fun w hne hker => hr_eq ▸ hM0_good.2 w hne hker) hM0M
      have hnd_F : F.Nodup := nodup_filter _ (nodup_filter _ (nodup_allMats K n))
      rw [← hF]
      exact length_le_of_surj (allMonGrp K n) F (fun g => monAct g M0) hnd_F hsurj
  have hcover : (goodMats K n r0).length ≤
      listSum ((evoIsoReps K n).map (fun R =>
        ((goodMats K n r0).filter (fun M => decProp (AlgIso M R))).length)) := by
    have hrew : listSum ((evoIsoReps K n).map (fun R =>
          ((goodMats K n r0).filter (fun M => decProp (AlgIso M R))).length)) =
        listSum ((goodMats K n r0).map (fun M =>
          listSum ((evoIsoReps K n).map (fun R =>
            if decProp (AlgIso M R) then 1 else 0)))) := by
      rw [← listSum_swap]
      congr 1; apply List.map_congr_left
      intro R _; exact length_filter_eq_sum_ite _ (goodMats K n r0)
    rw [hrew]
    calc
      (goodMats K n r0).length = (goodMats K n r0).length * 1 := (Nat.mul_one _).symm
      _ = listSum ((goodMats K n r0).map (fun _ => 1)) := (listSum_map_const _ 1).symm
      _ ≤ listSum ((goodMats K n r0).map (fun M =>
            listSum ((evoIsoReps K n).map (fun R =>
              if decProp (AlgIso M R) then 1 else 0)))) := by
            apply listSum_map_le
            intro M _
            rcases evoIsoReps_complete M with ⟨R, hR, hMR⟩
            rw [← length_filter_eq_sum_ite]
            have hmem : R ∈ (evoIsoReps K n).filter (fun R => decProp (AlgIso M R)) :=
              List.mem_filter.mpr ⟨hR, decProp_eq_true.mpr hMR⟩
            exact length_le_of_nodup_sub (by simp : ([R] : List (Mat K n)).Nodup)
              (fun x hx => by simp at hx; subst hx; exact hmem)
  calc
    (goodMats K n r0).length
      ≤ listSum ((evoIsoReps K n).map (fun R =>
          ((goodMats K n r0).filter (fun M => decProp (AlgIso M R))).length)) := hcover
    _ ≤ listSum ((evoIsoReps K n).map (fun _ => (allMonGrp K n).length)) :=
          listSum_map_le _ _ _ hfib_le
    _ = evoIsoCount K n * (allMonGrp K n).length := listSum_map_const _ _
    _ = (allMonGrp K n).length * evoIsoCount K n := Nat.mul_comm _ _

/-! ## Section 6: Row-Orthogonality Counting and Bad-Matrix Bounds -/

def dotProd {n : Nat} (u v : Vec K n) : K :=
  finSum n (fun j => fMul (u j) (v j))

def linComb {n r : Nat} (c : Fin r → K) (vs : Fin r → Vec K n) : Vec K n :=
  fun j => finSum r (fun t => fMul (c t) (vs t j))

def isLinIndep {n r : Nat} (vs : Fin r → Vec K n) : Prop :=
  ∀ c : Fin r → K, linComb c vs = vecZero → ∀ t : Fin r, c t = fZero

theorem finSum_split_at {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → K) :
    finSum (n + 1) f = fAdd (f p) (finSum n (fun j => f (finSuccAbove p j))) := by
  -- Use permutation invariance of foldr on nodup lists!
  have hfold : ∀ {m : Nat} (g : Fin m → K),
      (finList m).foldr (fun j acc => fAdd (g j) acc) fZero = finSum m g := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      simp only [finList, List.foldr_cons, List.foldr_map, finSum]
      exact congrArg (fAdd (g 0)) (ih (fun j => g j.succ))
  have hperm : ∀ {α : Type} (g : α → K) {l1 l2 : List α},
      l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      l1.foldr (fun j acc => fAdd (g j) acc) fZero =
      l2.foldr (fun j acc => fAdd (g j) acc) fZero := by
    intro α g l1
    induction l1 with
    | nil =>
      intro l2 _ _ hiff
      cases l2 with
      | nil => rfl
      | cons b t => exact absurd ((hiff b).mpr (List.Mem.head t)) (by simp)
    | cons a t ih =>
      intro l2 hnd1 hnd2 hiff
      have hnot : a ∉ t := (List.nodup_cons.mp hnd1).1
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd1).2
      have ha : a ∈ l2 := (hiff a).mp (List.Mem.head t)
      rcases List.append_of_mem ha with ⟨l2a, l2b, rfl⟩
      have hnd_rem : (l2a ++ l2b).Nodup := by
        rw [List.nodup_append] at hnd2 ⊢
        rcases hnd2 with ⟨ha2, hcons, hdisj⟩
        have hb2 := (List.nodup_cons.mp hcons).2
        exact ⟨ha2, hb2, fun x hx y hy => hdisj x hx y (List.Mem.tail a hy)⟩
      have hiff_t : ∀ x, x ∈ t ↔ x ∈ l2a ++ l2b := by
        intro x
        constructor
        · intro hx
          have hx2 := (hiff x).mp (List.Mem.tail a hx)
          rcases List.mem_append.mp hx2 with h1 | h2
          · exact List.mem_append_left l2b h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact absurd hx hnot
            · exact List.mem_append_right l2a h3
        · intro hx
          have hx2 : x ∈ l2a ++ a :: l2b := by
            rcases List.mem_append.mp hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.Mem.tail a h2)
          rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | ht
          · exfalso
            rw [List.nodup_append] at hnd2
            rcases List.mem_append.mp hx with h1 | h2
            · exact hnd2.2.2 x h1 x (List.Mem.head l2b) rfl
            · exact (List.nodup_cons.mp hnd2.2.1).1 h2
          · exact ht
      have hfold_app : ∀ (u v : List α),
          (u ++ v).foldr (fun j acc => fAdd (g j) acc) fZero =
          fAdd (u.foldr (fun j acc => fAdd (g j) acc) fZero)
               (v.foldr (fun j acc => fAdd (g j) acc) fZero) := by
        intro u v
        induction u with
        | nil => simp [fZero_add]
        | cons c u' ihu => simp only [List.cons_append, List.foldr_cons, ihu, fAdd_assoc]
      simp only [List.foldr_cons]
      rw [ih hnd_t hnd_rem hiff_t, hfold_app l2a l2b, hfold_app l2a (a :: l2b),
          List.foldr_cons, ← fAdd_assoc, fAdd_comm (g a), fAdd_assoc]
  rw [← hfold f, ← hfold (fun j => f (finSuccAbove p j))]
  have hmap_fold : (finList n).foldr (fun j acc => fAdd (f (finSuccAbove p j)) acc) fZero =
      ((finList n).map (finSuccAbove p)).foldr (fun j acc => fAdd (f j) acc) fZero := by
    rw [List.foldr_map]
  rw [hmap_fold]
  have hcons : fAdd (f p) (((finList n).map (finSuccAbove p)).foldr (fun j acc => fAdd (f j) acc) fZero) =
      (p :: (finList n).map (finSuccAbove p)).foldr (fun j acc => fAdd (f j) acc) fZero := rfl
  rw [hcons]
  apply hperm f (nodup_finList (n + 1))
  · rw [List.nodup_cons]
    refine ⟨?_, nodup_map_inj (fun _ _ h => finSuccAbove_inj p h) (nodup_finList n)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨j, _, hj⟩
    exact finSuccAbove_ne p j hj
  · intro x
    constructor
    · intro _
      by_cases hxp : x = p
      · subst hxp; exact List.Mem.head _
      · rcases finSuccAbove_surj p x hxp with ⟨j, rfl⟩
        exact List.Mem.tail p (List.mem_map_of_mem (mem_finList j))
    · intro _; exact mem_finList x

/-- Row-orthogonality count: for `r` linearly independent vectors in `K^n`,
    the number of vectors in `K^n` orthogonal to all of them is `q^(n - r)`. -/
theorem orthoCount_eq : ∀ (r n : Nat) (vs : Fin r → Vec K n),
    isLinIndep vs → r ≤ n →
    ((allVecs K n).filter (fun u => decProp (∀ t : Fin r, dotProd u (vs t) = fZero))).length =
    fCard K ^ (n - r) := by
  intro r
  induction r with
  | zero =>
    intro n vs _ _
    have hfilt : (allVecs K n).filter (fun u => decProp (∀ t : Fin 0, dotProd u (vs t) = fZero)) =
        allVecs K n := by
      have hall : ∀ u ∈ allVecs K n, decProp (∀ t : Fin 0, dotProd u (vs t) = fZero) = true :=
        fun _ _ => decProp_eq_true.mpr (fun t => Fin.elim0 t)
      have hgen : ∀ (l : List (Vec K n)),
          (∀ u ∈ l, decProp (∀ t : Fin 0, dotProd u (vs t) = fZero) = true) →
          l.filter (fun u => decProp (∀ t : Fin 0, dotProd u (vs t) = fZero)) = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a t ih =>
          intro h
          simp only [List.filter_cons, h a (List.Mem.head t), ↓reduceIte]
          exact congrArg (a :: ·) (ih (fun u hu => h u (List.Mem.tail a hu)))
      exact hgen (allVecs K n) hall
    rw [hfilt, length_allVecs, Nat.sub_zero]
  | succ k ih =>
    intro n vs hind hle
    cases n with
    | zero => omega
    | succ m =>
      have hv0_ne : ∃ j0 : Fin (m + 1), vs 0 j0 ≠ fZero := by
        refine Classical.byContradiction (fun hall => ?_)
        have hc : linComb (basisVec (0 : Fin (k + 1))) vs = vecZero := by
          funext j
          dsimp [linComb, basisVec, vecZero]
          rw [finSum_single (0 : Fin (k + 1))]
          · simp only [↓reduceIte, fOne_mul]
            exact Classical.byContradiction (fun hne => hall ⟨j, hne⟩)
          · intro t ht; simp [ht, fZero_mul]
        have h0 := hind (basisVec (0 : Fin (k + 1))) hc 0
        dsimp [basisVec] at h0
        change (if (0 : Fin (k + 1)) = 0 then fOne else fZero) = fZero at h0
        simp only [↓reduceIte] at h0
        exact FinField.zero_ne_one h0.symm
      rcases hv0_ne with ⟨j0, hj0⟩
      let alpha : Fin k → K := fun t => fMul (vs t.succ j0) (fInv (vs 0 j0))
      let vs' : Fin k → Vec K m := fun t j =>
        let j' := finSuccAbove j0 j
        fAdd (vs t.succ j') (fNeg (fMul (alpha t) (vs 0 j')))
      have hind' : isLinIndep vs' := by
        intro c hc
        let c0 : K := fNeg (finSum k (fun t => fMul (c t) (alpha t)))
        let cfull : Fin (k + 1) → K := Fin.cases c0 c
        have hfull : linComb cfull vs = vecZero := by
          funext j
          dsimp [linComb, cfull, vecZero]
          simp only [finSum, Fin.cases_zero, Fin.cases_succ]
          by_cases hjj0 : j = j0
          · rw [hjj0]
            dsimp [c0]
            rw [fNeg_mul, ← finSum_mul_right]
            have hterm : finSum k (fun t => fMul (fMul (c t) (alpha t)) (vs 0 j0)) =
                finSum k (fun t => fMul (c t) (vs t.succ j0)) := by
              apply finSum_congr; intro t
              dsimp [alpha]
              rw [fMul_assoc (c t), fMul_assoc (vs t.succ j0), fInv_mul hj0, fMul_one]
            rw [hterm, fNeg_add]
          · rcases finSuccAbove_surj j0 j hjj0 with ⟨j', rfl⟩
            have hcj' := congrFun hc j'
            dsimp [linComb, vs', vecZero] at hcj'
            have hexp : finSum k (fun t => fMul (c t) (fAdd (vs t.succ (finSuccAbove j0 j'))
                (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j')))))) =
                fAdd (finSum k (fun t => fMul (c t) (vs t.succ (finSuccAbove j0 j'))))
                     (fMul c0 (vs 0 (finSuccAbove j0 j'))) := by
              calc
                finSum k (fun t => fMul (c t) (fAdd (vs t.succ (finSuccAbove j0 j'))
                    (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j'))))))
                  = finSum k (fun t => fAdd (fMul (c t) (vs t.succ (finSuccAbove j0 j')))
                      (fMul (c t) (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j')))))) := by
                        apply finSum_congr; intro t; exact fLeft_distrib _ _ _
                _ = fAdd (finSum k (fun t => fMul (c t) (vs t.succ (finSuccAbove j0 j'))))
                      (finSum k (fun t => fMul (c t) (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j')))))) :=
                        finSum_add _ _
                _ = fAdd (finSum k (fun t => fMul (c t) (vs t.succ (finSuccAbove j0 j'))))
                      (fMul c0 (vs 0 (finSuccAbove j0 j'))) := by
                        apply congrArg (fAdd _)
                        dsimp [c0]
                        rw [fNeg_mul, ← finSum_mul_right]
                        have hneg_sum : ∀ {p : Nat} (f : Fin p → K),
                            fNeg (finSum p f) = finSum p (fun i => fNeg (f i)) := by
                          intro p
                          induction p with
                          | zero =>
                            intro _; simp only [finSum]
                            have h0 : fAdd fZero (fNeg (fZero (K := K))) = fAdd fZero fZero := by
                              rw [fAdd_neg, fZero_add]
                            exact fAdd_left_cancel h0
                          | succ p' ihp =>
                            intro f
                            simp only [finSum, ← ihp]
                            have hneg_add : ∀ a b : K, fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
                              intro a b
                              have h1 : fAdd (fAdd a b) (fNeg (fAdd a b)) =
                                  fAdd (fAdd a b) (fAdd (fNeg a) (fNeg b)) := by
                                rw [fAdd_neg, fAdd_assoc a b, ← fAdd_assoc b (fNeg a),
                                    fAdd_comm b (fNeg a), fAdd_assoc (fNeg a) b, fAdd_neg,
                                    fAdd_zero, fAdd_neg]
                              exact fAdd_left_cancel h1
                            exact hneg_add _ _
                        rw [hneg_sum]
                        apply finSum_congr; intro t
                        rw [fMul_neg, ← fMul_assoc (c t) (alpha t)]
            rw [fAdd_comm, ← hexp]
            exact hcj'
        intro t
        exact hind cfull hfull t.succ
      -- Bijection between ortho(vs) in K^{m+1} and ortho(vs') in K^m!
      let L1 := (allVecs K (m + 1)).filter (fun u => decProp (∀ t : Fin (k + 1), dotProd u (vs t) = fZero))
      let L2 := (allVecs K m).filter (fun u' => decProp (∀ t : Fin k, dotProd u' (vs' t) = fZero))
      have hL2 : L2.length = fCard K ^ (m - k) := ih m vs' hind' (by omega)
      have hsub_eq : m + 1 - (k + 1) = m - k := by omega
      rw [hsub_eq, ← hL2]
      let proj : Vec K (m + 1) → Vec K m := fun u j => u (finSuccAbove j0 j)
      let lift : Vec K m → Vec K (m + 1) := fun u' j =>
        if h : j = j0 then
          fMul (fNeg (finSum m (fun i => fMul (u' i) (vs 0 (finSuccAbove j0 i))))) (fInv (vs 0 j0))
        else
          u' (Classical.choose (finSuccAbove_surj j0 j h))
      have hlift_succ : ∀ (u' : Vec K m) (i : Fin m), lift u' (finSuccAbove j0 i) = u' i := by
        intro u' i
        dsimp [lift]
        have hne : finSuccAbove j0 i ≠ j0 := finSuccAbove_ne j0 i
        simp only [hne, ↓reduceDIte]
        have hspec := Classical.choose_spec (finSuccAbove_surj j0 (finSuccAbove j0 i) hne)
        rw [finSuccAbove_inj j0 hspec]
      have hdot0 : ∀ (u : Vec K (m + 1)), dotProd u (vs 0) = fZero →
          u j0 = fMul (fNeg (finSum m (fun i => fMul (u (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i)))))
                      (fInv (vs 0 j0)) := by
        intro u hu
        dsimp [dotProd] at hu
        rw [finSum_split_at j0] at hu
        have h1 : fMul (u j0) (vs 0 j0) =
            fNeg (finSum m (fun i => fMul (u (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i)))) := by
          have h2 : fAdd (finSum m (fun i => fMul (u (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i))))
              (fMul (u j0) (vs 0 j0)) =
              fAdd (finSum m (fun i => fMul (u (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i))))
              (fNeg (finSum m (fun i => fMul (u (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i))))) := by
            rw [fAdd_comm, hu, fAdd_neg]
          exact fAdd_left_cancel h2
        have h3 := congrArg (fun x => fMul x (fInv (vs 0 j0))) h1
        rw [fMul_assoc, fMul_inv _ hj0, fMul_one] at h3
        exact h3
      have hdot_rel : ∀ (u : Vec K (m + 1)) (t : Fin k), dotProd u (vs 0) = fZero →
          dotProd (proj u) (vs' t) = dotProd u (vs t.succ) := by
        intro u t hu0
        dsimp [dotProd, proj, vs']
        calc
          finSum m (fun j => fMul (u (finSuccAbove j0 j))
              (fAdd (vs t.succ (finSuccAbove j0 j)) (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j))))))
            = finSum m (fun j => fAdd (fMul (u (finSuccAbove j0 j)) (vs t.succ (finSuccAbove j0 j)))
                (fMul (u (finSuccAbove j0 j)) (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j)))))) := by
                  apply finSum_congr; intro j; exact fLeft_distrib _ _ _
          _ = fAdd (finSum m (fun j => fMul (u (finSuccAbove j0 j)) (vs t.succ (finSuccAbove j0 j))))
                (finSum m (fun j => fMul (u (finSuccAbove j0 j)) (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j)))))) :=
                  finSum_add _ _
          _ = fAdd (finSum m (fun j => fMul (u (finSuccAbove j0 j)) (vs t.succ (finSuccAbove j0 j))))
                (fMul (u j0) (vs t.succ j0)) := by
                  apply congrArg (fAdd _)
                  have hterm : finSum m (fun j => fMul (u (finSuccAbove j0 j))
                      (fNeg (fMul (alpha t) (vs 0 (finSuccAbove j0 j))))) =
                      fMul (fNeg (alpha t))
                        (finSum m (fun j => fMul (u (finSuccAbove j0 j)) (vs 0 (finSuccAbove j0 j)))) := by
                    rw [← finSum_mul_left]
                    apply finSum_congr; intro j
                    rw [fMul_neg, fNeg_mul, ← fMul_assoc, fMul_comm (u (finSuccAbove j0 j)) (alpha t), fMul_assoc]
                  rw [hterm, hdot0 u hu0]
                  dsimp [alpha]
                  rw [fNeg_mul, fNeg_mul, fNeg_mul]
                  apply congrArg fNeg
                  calc
                    fMul (fMul (vs t.succ j0) (fInv (vs 0 j0)))
                        (finSum m (fun j => fMul (u (finSuccAbove j0 j)) (vs 0 (finSuccAbove j0 j))))
                      = fMul (finSum m (fun j => fMul (u (finSuccAbove j0 j)) (vs 0 (finSuccAbove j0 j))))
                          (fMul (fInv (vs 0 j0)) (vs t.succ j0)) := by
                            rw [fMul_comm (vs t.succ j0) (fInv (vs 0 j0)), fMul_comm]
                    _ = fMul (fMul (finSum m (fun j => fMul (u (finSuccAbove j0 j)) (vs 0 (finSuccAbove j0 j))))
                          (fInv (vs 0 j0))) (vs t.succ j0) := (fMul_assoc _ _ _).symm
          _ = finSum (m + 1) (fun j => fMul (u j) (vs t.succ j)) := by
                rw [finSum_split_at j0, fAdd_comm]
      apply Nat.le_antisymm
      · refine length_le_of_inj L1 L2 proj (nodup_filter _ (nodup_allVecs K (m + 1))) ?_ ?_
        · intro u1 hu1 u2 hu2 hEq
          have h1 := decProp_eq_true.mp (List.mem_filter.mp hu1).2 0
          have h2 := decProp_eq_true.mp (List.mem_filter.mp hu2).2 0
          funext j
          by_cases hjj0 : j = j0
          · rw [hjj0, hdot0 u1 h1, hdot0 u2 h2]
            have hsum : finSum m (fun i => fMul (u1 (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i))) =
                finSum m (fun i => fMul (u2 (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i))) := by
              apply finSum_congr; intro i
              have hi := congrFun hEq i
              dsimp [proj] at hi; rw [hi]
            rw [hsum]
          · rcases finSuccAbove_surj j0 j hjj0 with ⟨i, rfl⟩
            exact congrFun hEq i
        · intro u hu
          have hu' := decProp_eq_true.mp (List.mem_filter.mp hu).2
          rw [List.mem_filter]
          refine ⟨mem_allVecs _, decProp_eq_true.mpr (fun t => ?_)⟩
          rw [hdot_rel u t (hu' 0)]
          exact hu' t.succ
      · refine length_le_of_inj L2 L1 lift (nodup_filter _ (nodup_allVecs K m)) ?_ ?_
        · intro u1 _ u2 _ hEq
          funext i
          have hi := congrFun hEq (finSuccAbove j0 i)
          rw [hlift_succ, hlift_succ] at hi
          exact hi
        · intro u' hu'
          have hu'' := decProp_eq_true.mp (List.mem_filter.mp hu').2
          rw [List.mem_filter]
          refine ⟨mem_allVecs _, decProp_eq_true.mpr ?_⟩
          have hl0 : dotProd (lift u') (vs 0) = fZero := by
            dsimp [dotProd]
            rw [finSum_split_at j0]
            have h1 : lift u' j0 =
                fMul (fNeg (finSum m (fun i => fMul (u' i) (vs 0 (finSuccAbove j0 i)))))
                     (fInv (vs 0 j0)) := by dsimp [lift]; simp
            rw [h1, fMul_assoc, fInv_mul hj0, fMul_one]
            have h2 : finSum m (fun i => fMul (lift u' (finSuccAbove j0 i)) (vs 0 (finSuccAbove j0 i))) =
                finSum m (fun i => fMul (u' i) (vs 0 (finSuccAbove j0 i))) := by
              apply finSum_congr; intro i; rw [hlift_succ]
            rw [h2, fNeg_add]
          intro t
          refine Fin.cases hl0 (fun t' => ?_) t
          have hrel := hdot_rel (lift u') t' hl0
          have hproj : proj (lift u') = u' := by funext i; exact hlift_succ u' i
          rw [hproj] at hrel
          rw [← hrel]
          exact hu'' t'

/-- Number of matrices `M ∈ M_n(K)` annihilating `r` linearly independent vectors is `q^(n*(n - r))`. -/
theorem mats_annihilating_tuple {n r : Nat} (vs : Fin r → Vec K n)
    (hind : isLinIndep vs) (hle : r ≤ n) :
    ((allMats K n).filter (fun M => decProp (∀ t : Fin r, matVec M (vs t) = vecZero))).length =
    fCard K ^ (n * (n - r)) := by
  let O := (allVecs K n).filter (fun u => decProp (∀ t : Fin r, dotProd u (vs t) = fZero))
  have hO_len : O.length = fCard K ^ (n - r) := orthoCount_eq r n vs hind hle
  have hO_nd : O.Nodup := nodup_filter _ (nodup_allVecs K n)
  let L := allFunList O n
  have hL_len : L.length = fCard K ^ (n * (n - r)) := by
    rw [length_allFunList, hO_len, ← Nat.pow_mul, Nat.mul_comm]
  have hL_nd : L.Nodup := nodup_allFunList hO_nd n
  rw [← hL_len]
  apply length_eq_of_nodup_equiv (nodup_filter _ (nodup_allMats K n)) hL_nd
  intro M
  simp only [List.mem_filter, decProp_eq_true]
  constructor
  · rintro ⟨_, hM⟩
    have hrows : ∀ i : Fin n, M i ∈ O := by
      intro i
      rw [List.mem_filter]
      refine ⟨mem_allVecs (M i), decProp_eq_true.mpr (fun t => ?_)⟩
      exact congrFun (hM t) i
    -- Prove ∀ m, (∀ i, f i ∈ O) → f ∈ allFunList O m
    have hmem_fun : ∀ {m : Nat} {f : Fin m → Vec K n},
        (∀ i, f i ∈ O) → f ∈ allFunList O m := by
      intro m
      induction m with
      | zero =>
        intro f _; simp only [allFunList, List.mem_singleton]; funext i; exact Fin.elim0 i
      | succ k ih =>
        intro f hf
        simp only [allFunList, List.mem_flatMap, List.mem_map]
        refine ⟨f 0, hf 0, fun i => f i.succ, ih (fun i => hf i.succ), ?_⟩
        funext i; refine Fin.cases rfl (fun _ => rfl) i
    exact hmem_fun hrows
  · intro hML
    refine ⟨mem_allMats M, ?_⟩
    have hmem_row : ∀ {m : Nat} {f : Fin m → Vec K n},
        f ∈ allFunList O m → ∀ i, f i ∈ O := by
      intro m
      induction m with
      | zero => intro _ _ i; exact Fin.elim0 i
      | succ k ih =>
        intro f hf i
        simp only [allFunList, List.mem_flatMap, List.mem_map] at hf
        rcases hf with ⟨a, ha, g, hg, rfl⟩
        refine Fin.cases ha (fun j => ih hg j) i
    intro t
    funext i
    exact decProp_eq_true.mp (List.mem_filter.mp (hmem_row hML i)).2 t

/-- Number of linearly independent `r`-tuples inside `ker(M)` when `|ker(M)| > q^(r - 1)`. -/
def allTuples (K : Type) [FinField K] (n r : Nat) : List (Fin r → Vec K n) :=
  allFunList (allVecs K n) r

theorem length_allTuples (K : Type) [FinField K] (n r : Nat) :
    (allTuples K n r).length = fCard K ^ (n * r) := by
  simp only [allTuples, length_allFunList, length_allVecs, Nat.pow_mul]

theorem mem_allTuples {n r : Nat} (vs : Fin r → Vec K n) : vs ∈ allTuples K n r :=
  mem_allFunList mem_allVecs vs

theorem nodup_allTuples (K : Type) [FinField K] (n r : Nat) : (allTuples K n r).Nodup :=
  nodup_allFunList (nodup_allVecs K n) r

/-- Product `∏_{t=0}^{r-1} (q^r - q^t)` satisfies `2^r * prod ≥ q^(r*r)`. -/
def indepProd (q r : Nat) : (k : Nat) → Nat
  | 0 => 1
  | k + 1 => (q ^ r - q ^ k) * indepProd q r k

theorem indepProd_bound (q r : Nat) (hq : 2 ≤ q) :
    ∀ k ≤ r, q ^ (r * k) ≤ 2 ^ k * indepProd q r k := by
  intro k
  induction k with
  | zero => intro _; simp [indepProd]
  | succ j ih =>
    intro hj
    have hstep : q ^ r ≤ 2 * (q ^ r - q ^ j) := by
      have h1 : q ^ j * q ≤ q ^ r := by
        calc
          q ^ j * q = q ^ (j + 1) := (Nat.pow_succ q j).symm
          _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) hj
      have h2 : 2 * q ^ j ≤ q ^ r := by
        have : q ^ j * 2 ≤ q ^ j * q := Nat.mul_le_mul_left _ hq
        omega
      omega
    have ih' := ih (by omega)
    calc
      q ^ (r * (j + 1)) = q ^ (r * j + r) := by rw [Nat.mul_succ]
      _ = q ^ (r * j) * q ^ r := Nat.pow_add q (r * j) r
      _ ≤ (2 ^ j * indepProd q r j) * (2 * (q ^ r - q ^ j)) := Nat.mul_le_mul ih' hstep
      _ = (2 ^ j * 2) * ((q ^ r - q ^ j) * indepProd q r j) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (indepProd q r j) 2,
                Nat.mul_comm (indepProd q r j) 2, Nat.mul_assoc 2,
                ← Nat.mul_assoc (2 ^ j) 2, Nat.mul_comm (indepProd q r j)]
      _ = 2 ^ (j + 1) * indepProd q r (j + 1) := by rw [← Nat.pow_succ]; rfl

/-- If `|ker(M)| > q^(r - 1)` (with `r ≥ 1`), then `|ker(M)| ≥ q^r`. -/
theorem ker_card_jump {n r : Nat} (M : Mat K n) (hr : 1 ≤ r)
    (hgt : fCard K ^ (r - 1) < (kerList M).length) :
    fCard K ^ r ≤ (kerList M).length := by
  -- Build r linearly independent vectors in ker(M) by induction on k ≤ r
  have hex : ∀ k ≤ r, ∃ vs : Fin k → Vec K n,
      (∀ t, matVec M (vs t) = vecZero) ∧ isLinIndep vs := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun _ _ t => Fin.elim0 t⟩
    | succ j ih =>
      intro hj
      rcases ih (by omega) with ⟨vs, hvs_ker, hvs_ind⟩
      let spanList : List (Vec K n) := (allVecs K j).map (fun c => linComb c vs)
      have hspan_len : spanList.length ≤ fCard K ^ (r - 1) := by
        rw [List.length_map, length_allVecs]
        exact Nat.pow_le_pow_right (by have := fCard_ge_two (K := K); omega) (by omega)
      -- Since spanList.length < (kerList M).length and kerList M is Nodup, ∃ v ∈ kerList M, v ∉ spanList!
      have hv_ex : ∃ v ∈ kerList M, v ∉ spanList := by
        refine Classical.byContradiction (fun hall => ?_)
        have hsub : ∀ v ∈ kerList M, v ∈ spanList :=
          fun v hv => Classical.byContradiction (fun hnot => hall ⟨v, hv, hnot⟩)
        have hle := length_le_of_nodup_sub (nodup_filter _ (nodup_allVecs K n)) hsub
        change (kerList M).length ≤ spanList.length at hle
        omega
      rcases hv_ex with ⟨v, hv_mem, hv_not⟩
      have hv_ker : matVec M v = vecZero := decProp_eq_true.mp (List.mem_filter.mp hv_mem).2
      let vs' : Fin (j + 1) → Vec K n := Fin.cases v vs
      refine ⟨vs', fun t => Fin.cases hv_ker hvs_ker t, ?_⟩
      intro c hc
      by_cases hc0 : c 0 = fZero
      · have hc_rest : linComb (fun t => c t.succ) vs = vecZero := by
          funext i
          have hi := congrFun hc i
          dsimp [linComb, vs', vecZero] at hi ⊢
          simp only [finSum, Fin.cases_zero, Fin.cases_succ, hc0, fZero_mul, fZero_add] at hi
          exact hi
        intro t
        refine Fin.cases hc0 (fun t' => hvs_ind (fun s => c s.succ) hc_rest t') t
      · exfalso
        -- Then v = linComb (fun t => -c(t.succ) / c 0) vs ∈ spanList!
        let c' : Fin j → K := fun t => fMul (fNeg (fInv (c 0))) (c t.succ)
        have hv_eq : v = linComb c' vs := by
          funext i
          have hi := congrFun hc i
          dsimp [linComb, vs', vecZero] at hi
          simp only [finSum, Fin.cases_zero, Fin.cases_succ] at hi
          have h1 : fMul (c 0) (v i) = fNeg (finSum j (fun t => fMul (c t.succ) (vs t i))) := by
            have h2 : fAdd (finSum j (fun t => fMul (c t.succ) (vs t i))) (fMul (c 0) (v i)) =
                fAdd (finSum j (fun t => fMul (c t.succ) (vs t i)))
                     (fNeg (finSum j (fun t => fMul (c t.succ) (vs t i)))) := by
              rw [fAdd_comm, hi, fAdd_neg]
            exact fAdd_left_cancel h2
          have h3 := congrArg (fMul (fInv (c 0))) h1
          rw [← fMul_assoc, fInv_mul hc0, fOne_mul] at h3
          rw [h3, fMul_neg, ← fNeg_mul, ← finSum_mul_left]
          dsimp [linComb, c']
          apply finSum_congr; intro t
          rw [fMul_assoc]
        apply hv_not
        rw [hv_eq]
        exact List.mem_map_of_mem (mem_allVecs c')
  rcases hex r (Nat.le_refl r) with ⟨vs, hvs_ker, hvs_ind⟩
  have hinj : ∀ c1 ∈ allVecs K r, ∀ c2 ∈ allVecs K r, linComb c1 vs = linComb c2 vs → c1 = c2 := by
    intro c1 _ c2 _ hEq
    have hdiff : linComb (fun t => fAdd (c1 t) (fNeg (c2 t))) vs = vecZero := by
      funext j
      dsimp [linComb, vecZero]
      have h1 : finSum r (fun t => fMul (fAdd (c1 t) (fNeg (c2 t))) (vs t j)) =
          fAdd (finSum r (fun t => fMul (c1 t) (vs t j)))
               (fNeg (finSum r (fun t => fMul (c2 t) (vs t j)))) := by
        have hneg_sum : ∀ {p : Nat} (f : Fin p → K),
            fNeg (finSum p f) = finSum p (fun i => fNeg (f i)) := by
          intro p
          induction p with
          | zero =>
            intro _; simp only [finSum]
            exact fAdd_left_cancel (a := fZero) (by rw [fAdd_neg, fZero_add])
          | succ p' ihp =>
            intro f; simp only [finSum, ← ihp]
            exact fAdd_left_cancel (a := fAdd (f 0) (finSum p' (fun i => f i.succ))) (by
              rw [fAdd_neg, fAdd_assoc (f 0), ← fAdd_assoc (finSum p' _),
                  fAdd_comm (finSum p' _) (fNeg (f 0)), fAdd_assoc (fNeg (f 0)),
                  fAdd_neg, fAdd_zero, fAdd_neg])
        rw [hneg_sum, ← finSum_add]
        apply finSum_congr; intro t
        rw [fRight_distrib, fNeg_mul]
      rw [h1]
      have hj := congrFun hEq j
      dsimp [linComb] at hj
      rw [hj, fAdd_neg]
    funext t
    have ht := hvs_ind _ hdiff t
    have h2 : fAdd (c2 t) (fAdd (c1 t) (fNeg (c2 t))) = fAdd (c2 t) fZero := congrArg (fAdd (c2 t)) ht
    rw [fAdd_zero, fAdd_comm (c1 t), ← fAdd_assoc, fAdd_neg, fZero_add] at h2
    exact h2
  have hmap : ∀ c ∈ allVecs K r, linComb c vs ∈ kerList M := by
    intro c _
    dsimp [kerList]
    rw [List.mem_filter]
    refine ⟨mem_allVecs _, decProp_eq_true.mpr ?_⟩
    funext i
    dsimp [matVec, linComb, vecZero]
    calc
      finSum n (fun j => fMul (M i j) (finSum r (fun t => fMul (c t) (vs t j))))
        = finSum n (fun j => finSum r (fun t => fMul (M i j) (fMul (c t) (vs t j)))) := by
            apply finSum_congr; intro j; exact (finSum_mul_left _ _).symm
      _ = finSum r (fun t => finSum n (fun j => fMul (M i j) (fMul (c t) (vs t j)))) :=
            finSum_swap _
      _ = finSum r (fun _ => fZero) := by
            apply finSum_congr; intro t
            have ht := congrFun (hvs_ker t) i
            dsimp [matVec, vecZero] at ht
            have hpull : finSum n (fun j => fMul (M i j) (fMul (c t) (vs t j))) =
                fMul (c t) (finSum n (fun j => fMul (M i j) (vs t j))) := by
              rw [← finSum_mul_left]
              apply finSum_congr; intro j
              rw [← fMul_assoc, fMul_comm (M i j) (c t), fMul_assoc]
            rw [hpull, ht, fMul_zero]
      _ = fZero := finSum_zero r
  have hle := length_le_of_inj (allVecs K r) (kerList M) (fun c => linComb c vs)
    (nodup_allVecs K r) hinj hmap
  rw [length_allVecs] at hle
  exact hle

/-- If `|ker(M)| ≥ q^r`, then `ker(M)` contains at least `indepProd q r k` linearly independent `k`-tuples. -/
theorem ker_indep_tuples_lower {n r : Nat} (M : Mat K n) (hcard : fCard K ^ r ≤ (kerList M).length) :
    ∀ k ≤ r, indepProd (fCard K) r k ≤
      ((allTuples K n k).filter (fun vs =>
        decProp ((∀ t, matVec M (vs t) = vecZero) ∧ isLinIndep vs))).length := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [indepProd]
    have hmem : (fun t : Fin 0 => Fin.elim0 t) ∈
        (allTuples K n 0).filter (fun vs =>
          decProp ((∀ t, matVec M (vs t) = vecZero) ∧ isLinIndep vs)) := by
      rw [List.mem_filter]
      exact ⟨mem_allTuples _, decProp_eq_true.mpr ⟨fun t => Fin.elim0 t, fun _ _ t => Fin.elim0 t⟩⟩
    exact length_le_of_nodup_sub (by simp : ([fun t : Fin 0 => Fin.elim0 t] : List _).Nodup)
      (fun x hx => by simp at hx; subst hx; exact hmem)
  | succ j ih =>
    intro hj
    let prev := (allTuples K n j).filter (fun vs =>
      decProp ((∀ t, matVec M (vs t) = vecZero) ∧ isLinIndep vs))
    let curr := (allTuples K n (j + 1)).filter (fun vs =>
      decProp ((∀ t, matVec M (vs t) = vecZero) ∧ isLinIndep vs))
    have hprev : indepProd (fCard K) r j ≤ prev.length := ih (by omega)
    -- Each vs ∈ prev can be extended by any v ∈ ker(M) \ span(vs) (at least q^r - q^j choices!)
    let extOf : (Fin j → Vec K n) → List (Vec K n) := fun vs =>
      let sp := (allVecs K j).map (fun c => linComb c vs)
      (kerList M).filter (fun v => decProp (v ∉ sp))
    have hext_len : ∀ vs ∈ prev, fCard K ^ r - fCard K ^ j ≤ (extOf vs).length := by
      intro vs _
      let sp := (allVecs K j).map (fun c => linComb c vs)
      have hadd := length_filter_add_not (fun v => decProp (v ∉ sp)) (kerList M)
      have hin : ((kerList M).filter (fun v => !decProp (v ∉ sp))).length ≤ sp.length := by
        apply length_le_of_nodup_sub (nodup_filter _ (nodup_filter _ (nodup_allVecs K n)))
        intro v hv
        have hnot := (List.mem_filter.mp hv).2
        simp only [Bool.not_eq_true'] at hnot
        exact Classical.byContradiction (decProp_eq_false.mp hnot)
      have hsp : sp.length = fCard K ^ j := by rw [List.length_map, length_allVecs]
      change fCard K ^ r - fCard K ^ j ≤ ((kerList M).filter (fun v => decProp (v ∉ sp))).length
      omega
    -- Construct the disjoint list of extensions: prev.flatMap (fun vs => (extOf vs).map (fun v => Fin.cases v vs))
    let built : List (Fin (j + 1) → Vec K n) :=
      prev.flatMap (fun vs => (extOf vs).map (fun v => finCons v vs))
    have hbuilt_len : (fCard K ^ r - fCard K ^ j) * prev.length ≤ built.length := by
      have haux : ∀ (l : List (Fin j → Vec K n)),
          (∀ vs ∈ l, fCard K ^ r - fCard K ^ j ≤ (extOf vs).length) →
          (fCard K ^ r - fCard K ^ j) * l.length ≤
          (l.flatMap (fun vs => (extOf vs).map (fun v => finCons v vs))).length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t iht =>
          intro h
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [Nat.mul_succ, Nat.add_comm]
          exact Nat.add_le_add (h a (List.Mem.head t)) (iht (fun x hx => h x (List.Mem.tail a hx)))
      exact haux prev hext_len
    have hbuilt_nd : built.Nodup := by
      have hprev_nd : prev.Nodup := nodup_filter _ (nodup_allTuples K n j)
      have haux : ∀ (l : List (Fin j → Vec K n)), l.Nodup →
          (l.flatMap (fun vs => (extOf vs).map (fun v => finCons v vs))).Nodup := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t iht =>
          intro hl
          have hnot : a ∉ t := (List.nodup_cons.mp hl).1
          have hnd_t : t.Nodup := (List.nodup_cons.mp hl).2
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, iht hnd_t, ?_⟩
          · exact nodup_map_inj (fun v1 v2 h => congrFun h 0)
              (nodup_filter _ (nodup_filter _ (nodup_allVecs K n)))
          · intro x hx y hy hxy
            subst hxy
            rcases List.mem_map.mp hx with ⟨v1, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨b, hb, hy'⟩
            rcases List.mem_map.mp hy' with ⟨v2, _, hEq⟩
            have hab : a = b := by
              funext s
              have hs := congrFun hEq s.succ
              exact hs.symm
            subst hab
            exact hnot hb
      exact haux prev hprev_nd
    have hbuilt_sub : ∀ x ∈ built, x ∈ curr := by
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨vs, hvs, hx'⟩
      rcases List.mem_map.mp hx' with ⟨v, hv, rfl⟩
      have hvs_ok := decProp_eq_true.mp (List.mem_filter.mp hvs).2
      have hv_ker := decProp_eq_true.mp (List.mem_filter.mp (List.mem_filter.mp hv).1).2
      have hv_not := decProp_eq_true.mp (List.mem_filter.mp hv).2
      rw [List.mem_filter]
      refine ⟨mem_allTuples _, decProp_eq_true.mpr ⟨fun t => Fin.cases hv_ker hvs_ok.1 t, ?_⟩⟩
      intro c hc
      by_cases hc0 : c 0 = fZero
      · have hc_rest : linComb (fun t => c t.succ) vs = vecZero := by
          funext i
          have hi := congrFun hc i
          dsimp [linComb, finCons, vecZero] at hi ⊢
          simp only [finSum, Fin.cases_zero, Fin.cases_succ, hc0, fZero_mul, fZero_add] at hi
          exact hi
        intro t
        refine Fin.cases hc0 (fun t' => hvs_ok.2 (fun s => c s.succ) hc_rest t') t
      · exfalso
        let c' : Fin j → K := fun t => fMul (fNeg (fInv (c 0))) (c t.succ)
        have hv_eq : v = linComb c' vs := by
          funext i
          have hi := congrFun hc i
          dsimp [linComb, finCons, vecZero] at hi
          simp only [finSum, Fin.cases_zero, Fin.cases_succ] at hi
          have h1 : fMul (c 0) (v i) = fNeg (finSum j (fun t => fMul (c t.succ) (vs t i))) :=
            fAdd_left_cancel (a := finSum j (fun t => fMul (c t.succ) (vs t i)))
              (by rw [fAdd_comm, hi, fAdd_neg])
          have h3 := congrArg (fMul (fInv (c 0))) h1
          rw [← fMul_assoc, fInv_mul hc0, fOne_mul] at h3
          rw [h3, fMul_neg, ← fNeg_mul, ← finSum_mul_left]
          dsimp [linComb, c']
          apply finSum_congr; intro t; rw [fMul_assoc]
        apply hv_not
        rw [hv_eq]
        exact List.mem_map_of_mem (mem_allVecs c')
    have hle := length_le_of_nodup_sub hbuilt_nd hbuilt_sub
    have hmul : (fCard K ^ r - fCard K ^ j) * indepProd (fCard K) r j ≤
        (fCard K ^ r - fCard K ^ j) * prev.length := Nat.mul_le_mul_left _ hprev
    exact Nat.le_trans hmul (Nat.le_trans hbuilt_len hle)

/-- Bound on matrices with `|ker(M)| > q^(r0 - 1)`:
    `badRankMats.length * q^(r0 * r0) <= 2^r0 * q^(n * n)`. -/
noncomputable def badRankMats (K : Type) [FinField K] (n r0 : Nat) : List (Mat K n) :=
  (allMats K n).filter (fun M => decProp (fCard K ^ (r0 - 1) < (kerList M).length))

theorem badRankMats_bound (K : Type) [FinField K] (n r0 : Nat) (hr0 : 1 ≤ r0) (hle : r0 ≤ n) :
    (badRankMats K n r0).length * fCard K ^ (r0 * r0) ≤ 2 ^ r0 * fCard K ^ (n * n) := by
  let P : Mat K n → (Fin r0 → Vec K n) → Bool := fun M vs =>
    decProp ((∀ t, matVec M (vs t) = vecZero) ∧ isLinIndep vs)
  -- Double count pairs (M, vs) with P M vs = true!
  -- Lower bound: sum over M ∈ badRankMats of #{vs : P M vs} >= badRankMats.length * indepProd q r0 r0
  have hlow : (badRankMats K n r0).length * indepProd (fCard K) r0 r0 ≤
      listSum ((allMats K n).map (fun M => listSum ((allTuples K n r0).map (fun vs => if P M vs then 1 else 0)))) := by
    have hfilt_le : listSum ((badRankMats K n r0).map (fun M =>
          listSum ((allTuples K n r0).map (fun vs => if P M vs then 1 else 0)))) ≤
        listSum ((allMats K n).map (fun M =>
          listSum ((allTuples K n r0).map (fun vs => if P M vs then 1 else 0)))) := by
      have hgen : ∀ (l : List (Mat K n)) (p : Mat K n → Bool) (f : Mat K n → Nat),
          listSum ((l.filter p).map f) ≤ listSum (l.map f) := by
        intro l p f
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          cases p a <;> simp <;> omega
      exact hgen _ _ _
    have hterm : (badRankMats K n r0).length * indepProd (fCard K) r0 r0 ≤
        listSum ((badRankMats K n r0).map (fun M =>
          listSum ((allTuples K n r0).map (fun vs => if P M vs then 1 else 0)))) := by
      rw [← listSum_map_const (badRankMats K n r0) (indepProd (fCard K) r0 r0)]
      apply listSum_map_le
      intro M hM
      rw [← length_filter_eq_sum_ite]
      have hgt := decProp_eq_true.mp (List.mem_filter.mp hM).2
      exact ker_indep_tuples_lower M (ker_card_jump M hr0 hgt) r0 (Nat.le_refl r0)
    exact Nat.le_trans hterm hfilt_le
  -- Upper bound: swap sum -> sum over vs ∈ allTuples of #{M : P M vs} <= q^(n*r0) * q^(n*(n-r0)) = q^(n*n)
  have hhigh : listSum ((allMats K n).map (fun M =>
        listSum ((allTuples K n r0).map (fun vs => if P M vs then 1 else 0)))) ≤
      fCard K ^ (n * n) := by
    rw [listSum_swap]
    have hper : ∀ vs ∈ allTuples K n r0,
        listSum ((allMats K n).map (fun M => if P M vs then 1 else 0)) ≤ fCard K ^ (n * (n - r0)) := by
      intro vs _
      rw [← length_filter_eq_sum_ite]
      by_cases hind : isLinIndep vs
      · have heq : ((allMats K n).filter (fun M => P M vs)).length =
            ((allMats K n).filter (fun M => decProp (∀ t, matVec M (vs t) = vecZero))).length := by
          apply length_eq_of_nodup_equiv (nodup_filter _ (nodup_allMats K n))
            (nodup_filter _ (nodup_allMats K n))
          intro M
          simp only [List.mem_filter, P, decProp_eq_true]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hind⟩⟩
        rw [heq, mats_annihilating_tuple vs hind hle]
        exact Nat.le_refl _
      · have hzero : (allMats K n).filter (fun M => P M vs) = [] := by
          have hall : ∀ M ∈ allMats K n, P M vs = false :=
            fun M _ => decProp_eq_false.mpr (fun h => hind h.2)
          have hgen : ∀ (l : List (Mat K n)), (∀ M ∈ l, P M vs = false) → l.filter (fun M => P M vs) = [] := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a t ih =>
              intro h
              simp only [List.filter_cons, h a (List.Mem.head t)]
              exact ih (fun M hM => h M (List.Mem.tail a hM))
          exact hgen (allMats K n) hall
        rw [hzero]; exact Nat.zero_le _
    calc
      listSum ((allTuples K n r0).map (fun vs =>
          listSum ((allMats K n).map (fun M => if P M vs then 1 else 0))))
        ≤ listSum ((allTuples K n r0).map (fun _ => fCard K ^ (n * (n - r0)))) :=
            listSum_map_le _ _ _ hper
      _ = (allTuples K n r0).length * fCard K ^ (n * (n - r0)) := listSum_map_const _ _
      _ = fCard K ^ (n * r0) * fCard K ^ (n * (n - r0)) := by rw [length_allTuples]
      _ = fCard K ^ (n * r0 + n * (n - r0)) := (Nat.pow_add _ _ _).symm
      _ = fCard K ^ (n * n) := by
            have hadd : n * r0 + n * (n - r0) = n * n := by
              rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
            rw [hadd]
  have hcomb : (badRankMats K n r0).length * indepProd (fCard K) r0 r0 ≤ fCard K ^ (n * n) :=
    Nat.le_trans hlow hhigh
  have hprod := indepProd_bound (fCard K) r0 (fCard_ge_two (K := K)) r0 (Nat.le_refl r0)
  calc
    (badRankMats K n r0).length * fCard K ^ (r0 * r0)
      ≤ (badRankMats K n r0).length * (2 ^ r0 * indepProd (fCard K) r0 r0) :=
          Nat.mul_le_mul_left _ hprod
    _ = 2 ^ r0 * ((badRankMats K n r0).length * indepProd (fCard K) r0 r0) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ((badRankMats K n r0).length) (2 ^ r0), Nat.mul_assoc]
    _ ≤ 2 ^ r0 * fCard K ^ (n * n) := Nat.mul_le_mul_left _ hcomb

/-- Bound on matrices with a nonzero low-weight kernel vector (`hammingWeight w <= r0`):
    `badWeightMats.length * q^n <= (n * q)^r0 * q^(n * n)`. -/
noncomputable def badWeightMats (K : Type) [FinField K] (n r0 : Nat) : List (Mat K n) :=
  (allMats K n).filter (fun M =>
    decProp (∃ w : Vec K n, w ≠ vecZero ∧ matVec M w = vecZero ∧ hammingWeight w ≤ r0))

theorem badWeightMats_bound (K : Type) [FinField K] (n r0 : Nat) (hn : 1 ≤ n) :
    (badWeightMats K n r0).length * fCard K ^ n ≤ (n * fCard K) ^ r0 * fCard K ^ (n * n) := by
  let lowVecs := (allVecs K n).filter (fun w => decProp (w ≠ vecZero ∧ hammingWeight w ≤ r0))
  -- Step 1: |lowVecs| <= (n * q)^r0 via surjection from (Fin r0 → Fin n) × (Fin r0 → K)
  have hlow_card : lowVecs.length ≤ (n * fCard K) ^ r0 := by
    let dom := listProd (allFunList (finList n) r0) (allFunList (FinField.elems (K := K)) r0)
    have hdom_len : dom.length = (n * fCard K) ^ r0 := by
      rw [length_listProd, length_allFunList, length_allFunList, length_finList, ← Nat.mul_pow]
    rw [← hdom_len]
    let mkVec : (Fin r0 → Fin n) × (Fin r0 → K) → Vec K n := fun p i =>
      match (finList r0).find? (fun t => decide (p.1 t = i)) with
      | some t => p.2 t
      | none => fZero
    refine length_le_of_surj dom lowVecs mkVec (nodup_filter _ (nodup_allVecs K n)) ?_
    intro w hw
    have hw_ok := decProp_eq_true.mp (List.mem_filter.mp hw).2
    let S := (finList n).filter (fun i => decide (w i ≠ fZero))
    have hS_le : S.length ≤ r0 := hw_ok.2
    have hS_pos : 0 < S.length := by
      -- Since w ≠ vecZero, ∃ i0, w i0 ≠ fZero
      have hex : ∃ i0 : Fin n, w i0 ≠ fZero := Classical.byContradiction (fun hall =>
        hw_ok.1 (funext (fun i => Classical.byContradiction (fun hne => hall ⟨i, hne⟩))))
      rcases hex with ⟨i0, hi0⟩
      have hmem : i0 ∈ S := List.mem_filter.mpr ⟨mem_finList i0, decide_eq_true hi0⟩
      exact length_le_of_nodup_sub (by simp : ([i0] : List (Fin n)).Nodup)
        (fun x hx => by simp at hx; subst hx; exact hmem)
    let iDefault : Fin n := S.get ⟨0, hS_pos⟩
    let idx : Fin r0 → Fin n := fun t =>
      if h : t.val < S.length then S.get ⟨t.val, h⟩ else iDefault
    let vals : Fin r0 → K := fun t => w (idx t)
    refine ⟨(idx, vals), mem_listProd.mpr ⟨mem_allFunList mem_finList idx,
      mem_allFunList FinField.elems_complete vals⟩, ?_⟩
    funext i
    dsimp [mkVec]
    cases hfind : (finList r0).find? (fun t => decide (idx t = i)) with
    | some t =>
      have ht : idx t = i := of_decide_eq_true (List.find?_some (p := fun t => decide (idx t = i)) hfind)
      dsimp [vals]; rw [ht]
    | none =>
      by_cases hwi : w i = fZero
      · exact hwi.symm
      · exfalso
        have hiS : i ∈ S := List.mem_filter.mpr ⟨mem_finList i, decide_eq_true hwi⟩
        -- Get index of i in S
        have hex_j : ∃ j : Fin S.length, S.get j = i := by
          have hgen : ∀ (L : List (Fin n)), i ∈ L → ∃ j : Fin L.length, L.get j = i := by
            intro L
            induction L with
            | nil => intro hm; cases hm
            | cons a t ih =>
              intro hm
              rcases List.mem_cons.mp hm with rfl | ht
              · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
              · rcases ih ht with ⟨j, hj⟩
                exact ⟨j.succ, hj⟩
          exact hgen S hiS
        rcases hex_j with ⟨j, hj⟩
        let t0 : Fin r0 := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hS_le⟩
        have hidx_t0 : idx t0 = i := by
          dsimp [idx, t0]
          simp only [j.isLt, ↓reduceDIte]
          exact hj
        have hnone := List.find?_eq_none.mp hfind t0 (mem_finList t0)
        exact hnone (decide_eq_true hidx_t0)
  -- Step 2: For each w ∈ lowVecs, #{M : M w = 0} = q^(n * (n - 1))
  have hper_w : ∀ w ∈ lowVecs,
      ((allMats K n).filter (fun M => decProp (matVec M w = vecZero))).length =
      fCard K ^ (n * (n - 1)) := by
    intro w hw
    have hw_ne : w ≠ vecZero := (decProp_eq_true.mp (List.mem_filter.mp hw).2).1
    let vs : Fin 1 → Vec K n := fun _ => w
    have hind : isLinIndep vs := by
      intro c hc t
      have ht0 : t = 0 := Fin.ext (by omega)
      subst ht0
      refine Classical.byContradiction (fun hc0 => ?_)
      apply hw_ne
      funext j
      have hj := congrFun hc j
      dsimp [linComb, vs, vecZero] at hj
      simp only [finSum, fAdd_zero] at hj
      rcases fMul_eq_zero hj with h1 | h2
      · exact absurd h1 hc0
      · exact h2
    have heq := mats_annihilating_tuple vs hind hn
    have hiff : ∀ M, M ∈ (allMats K n).filter (fun M => decProp (matVec M w = vecZero)) ↔
        M ∈ (allMats K n).filter (fun M => decProp (∀ t : Fin 1, matVec M (vs t) = vecZero)) := by
      intro M
      simp only [List.mem_filter, decProp_eq_true]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 0⟩⟩
    rw [length_eq_of_nodup_equiv (nodup_filter _ (nodup_allMats K n))
          (nodup_filter _ (nodup_allMats K n)) hiff]
    exact heq
  -- Step 3: Union bound |badWeightMats| <= sum_{w ∈ lowVecs} #{M : M w = 0}
  have hunion : (badWeightMats K n r0).length ≤
      listSum (lowVecs.map (fun w => ((allMats K n).filter (fun M => decProp (matVec M w = vecZero))).length)) := by
    have hrew : listSum (lowVecs.map (fun w =>
          ((allMats K n).filter (fun M => decProp (matVec M w = vecZero))).length)) =
        listSum ((allMats K n).map (fun M =>
          listSum (lowVecs.map (fun w => if decProp (matVec M w = vecZero) then 1 else 0)))) := by
      rw [← listSum_swap]
      congr 1; apply List.map_congr_left; intro w _; exact length_filter_eq_sum_ite _ (allMats K n)
    rw [hrew]
    rw [badWeightMats, length_filter_eq_sum_ite]
    apply listSum_map_le
    intro M _
    by_cases hex : ∃ w : Vec K n, w ≠ vecZero ∧ matVec M w = vecZero ∧ hammingWeight w ≤ r0
    · simp only [decProp_eq_true.mpr hex, ↓reduceIte]
      rcases hex with ⟨w, hne, hker, hwt⟩
      rw [← length_filter_eq_sum_ite]
      have hw_mem : w ∈ lowVecs.filter (fun w => decProp (matVec M w = vecZero)) := by
        rw [List.mem_filter]
        exact ⟨List.mem_filter.mpr ⟨mem_allVecs w, decProp_eq_true.mpr ⟨hne, hwt⟩⟩, decProp_eq_true.mpr hker⟩
      exact length_le_of_nodup_sub (by simp : ([w] : List (Vec K n)).Nodup)
        (fun x hx => by simp at hx; subst hx; exact hw_mem)
    · simp only [decProp_eq_false.mpr hex, Bool.false_eq_true, ↓reduceIte]
      exact Nat.zero_le _
  have hsum_le : (badWeightMats K n r0).length ≤ (n * fCard K) ^ r0 * fCard K ^ (n * (n - 1)) := by
    calc
      (badWeightMats K n r0).length
        ≤ listSum (lowVecs.map (fun w =>
            ((allMats K n).filter (fun M => decProp (matVec M w = vecZero))).length)) := hunion
      _ ≤ listSum (lowVecs.map (fun _ => fCard K ^ (n * (n - 1)))) :=
            listSum_map_le _ _ _ (fun w hw => Nat.le_of_eq (hper_w w hw))
      _ = lowVecs.length * fCard K ^ (n * (n - 1)) := listSum_map_const _ _
      _ ≤ (n * fCard K) ^ r0 * fCard K ^ (n * (n - 1)) := Nat.mul_le_mul_right _ hlow_card
  calc
    (badWeightMats K n r0).length * fCard K ^ n
      ≤ ((n * fCard K) ^ r0 * fCard K ^ (n * (n - 1))) * fCard K ^ n := Nat.mul_le_mul_right _ hsum_le
    _ = (n * fCard K) ^ r0 * (fCard K ^ (n * (n - 1)) * fCard K ^ n) := Nat.mul_assoc _ _ _
    _ = (n * fCard K) ^ r0 * fCard K ^ (n * (n - 1) + n) := by rw [Nat.pow_add]
    _ = (n * fCard K) ^ r0 * fCard K ^ (n * n) := by
          have hmul : n * (n - 1) + n = n * n := by
            calc
              n * (n - 1) + n = n * (n - 1) + n * 1 := by rw [Nat.mul_one]
              _ = n * ((n - 1) + 1) := (Nat.mul_add n (n - 1) 1).symm
              _ = n * n := by rw [Nat.sub_add_cancel hn]
          rw [hmul]

/-- Complement decomposition: `q^(n*n) <= goodMats.length + badRankMats.length + badWeightMats.length`. -/
theorem allMats_le_good_plus_bad (K : Type) [FinField K] (n r0 : Nat) :
    fCard K ^ (n * n) ≤ (goodMats K n r0).length + (badRankMats K n r0).length + (badWeightMats K n r0).length := by
  rw [← length_allMats K n]
  have hadd := length_filter_add_not
    (fun M => decProp ((kerList M).length ≤ fCard K ^ (r0 - 1) ∧
      ∀ w : Vec K n, w ≠ vecZero → matVec M w = vecZero → r0 + 1 ≤ hammingWeight w))
    (allMats K n)
  have hbad : ((allMats K n).filter (fun M => !decProp ((kerList M).length ≤ fCard K ^ (r0 - 1) ∧
      ∀ w : Vec K n, w ≠ vecZero → matVec M w = vecZero → r0 + 1 ≤ hammingWeight w))).length ≤
      (badRankMats K n r0).length + (badWeightMats K n r0).length := by
    have hmono : ((allMats K n).filter (fun M => !decProp ((kerList M).length ≤ fCard K ^ (r0 - 1) ∧
        ∀ w : Vec K n, w ≠ vecZero → matVec M w = vecZero → r0 + 1 ≤ hammingWeight w))).length ≤
        ((allMats K n).filter (fun M =>
          decProp (fCard K ^ (r0 - 1) < (kerList M).length) ||
          decProp (∃ w : Vec K n, w ≠ vecZero ∧ matVec M w = vecZero ∧ hammingWeight w ≤ r0))).length := by
      apply length_filter_mono
      intro M _ hnot
      simp only [Bool.not_eq_true'] at hnot
      have hneg := decProp_eq_false.mp hnot
      by_cases hr : fCard K ^ (r0 - 1) < (kerList M).length
      · simp [decProp_eq_true.mpr hr]
      · have hle : (kerList M).length ≤ fCard K ^ (r0 - 1) := by omega
        have hex : ∃ w : Vec K n, w ≠ vecZero ∧ matVec M w = vecZero ∧ hammingWeight w ≤ r0 := by
          refine Classical.byContradiction (fun hno => hneg ⟨hle, fun w hne hker => ?_⟩)
          refine Classical.byContradiction (fun hlt => hno ⟨w, hne, hker, by omega⟩)
        simp [decProp_eq_true.mpr hex]
    exact Nat.le_trans hmono (length_filter_or_le _ _ (allMats K n))
  change (allMats K n).length ≤
    ((allMats K n).filter (fun M => decProp ((kerList M).length ≤ fCard K ^ (r0 - 1) ∧
      ∀ w : Vec K n, w ≠ vecZero → matVec M w = vecZero → r0 + 1 ≤ hammingWeight w))).length +
    (badRankMats K n r0).length + (badWeightMats K n r0).length
  omega

/-! ## Section 7: Fixed-Point Bounds for the Monomial Group Action -/

/-- Fixed-point-free functional graph inequality:
    For any nodup list `S`, any `f : α → α` with `∀ x ∈ S, f x ≠ x`, and any `a : α → Nat`:
    `2 * ∑_{x ∈ S, f x ∈ S} a x * a (f x) ≤ (∑_{x ∈ S} a x)^2`. -/
theorem fpf_func_graph_ineq {α : Type} [DecidableEq α] (f : α → α) (a : α → Nat) :
    ∀ (k : Nat) (S : List α), S.length ≤ k → S.Nodup → (∀ x ∈ S, f x ≠ x) →
    2 * listSum (S.map (fun x => if f x ∈ S then a x * a (f x) else 0)) ≤
    listSum (S.map a) * listSum (S.map a) := by
  intro k
  induction k with
  | zero =>
    intro S hlen _ _
    cases S with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro S hlen hnd hfpf
    cases S with
    | nil => simp
    | cons x rest =>
      have hx_not : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hfx_ne : f x ≠ x := hfpf x (List.Mem.head rest)
      by_cases h2cyc : f x ∈ rest ∧ f (f x) = x
      · -- Case 1: {x, y = f x} is a 2-cycle! Remove both x and y.
        let y := f x
        have hy_mem : y ∈ rest := h2cyc.1
        have hfy : f y = x := h2cyc.2
        let S' := rest.filter (fun u => decide (u ≠ y))
        have hS'_nd : S'.Nodup := nodup_filter _ hrest_nd
        have hS'_sub : ∀ u ∈ S', u ∈ x :: rest := fun u hu =>
          List.Mem.tail x (List.mem_filter.mp hu).1
        have hS'_len : S'.length + 1 = rest.length := by
          have hadd := length_filter_add_not (fun u : α => decide (u ≠ y)) rest
          have hy1 : (rest.filter (fun u => !decide (u ≠ y))).length = 1 := by
            have hiff : ∀ u, u ∈ rest.filter (fun u => !decide (u ≠ y)) ↔ u ∈ [y] := by
              intro u
              simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
                Classical.not_not, List.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hy_mem, h⟩⟩
            exact length_eq_of_nodup_equiv (nodup_filter _ hrest_nd) (by simp) hiff
          change (rest.filter (fun u => decide (u ≠ y))).length + 1 = rest.length
          omega
        have hS'_le_k : S'.length ≤ k := by simp only [List.length_cons] at hlen; omega
        have hIH := ih S' hS'_le_k hS'_nd (fun u hu => hfpf u (hS'_sub u hu))
        have hsum_a : listSum ((x :: rest).map a) = a x + a y + listSum (S'.map a) := by
          simp only [List.map_cons, listSum_cons]
          have hrest_split : listSum (rest.map a) = a y + listSum (S'.map a) := by
            have hgen : ∀ (l : List α), l.Nodup → y ∈ l →
                listSum (l.map a) = a y + listSum ((l.filter (fun u => decide (u ≠ y))).map a) := by
              intro l
              induction l with
              | nil => intro _ hm; cases hm
              | cons c t iht =>
                intro hl hm
                have hc_not : c ∉ t := (List.nodup_cons.mp hl).1
                have ht_nd : t.Nodup := (List.nodup_cons.mp hl).2
                simp only [List.map_cons, listSum_cons, List.filter_cons]
                by_cases hcy : c = y
                · subst hcy
                  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hfilt_t : t.filter (fun u => decide (u ≠ y)) = t := by
                    have hgen2 : ∀ (l2 : List α), y ∉ l2 → l2.filter (fun u => decide (u ≠ y)) = l2 := by
                      intro l2
                      induction l2 with
                      | nil => intro _; rfl
                      | cons d t2 ih2 =>
                        intro hny
                        have hdy : d ≠ y := fun h => hny (h ▸ List.Mem.head t2)
                        simp only [List.filter_cons, decide_eq_true hdy, ↓reduceIte]
                        exact congrArg (d :: ·) (ih2 (fun hm2 => hny (List.Mem.tail d hm2)))
                    exact hgen2 t hc_not
                  rw [hfilt_t]
                · simp only [decide_eq_true hcy, ↓reduceIte, List.map_cons, listSum_cons]
                  rcases List.mem_cons.mp hm with rfl | hmt
                  · exact absurd rfl hcy
                  · rw [iht ht_nd hmt]; omega
            exact hgen rest hrest_nd hy_mem
          rw [hrest_split]; omega
        let termAll : α → Nat := fun u => if f u ∈ x :: rest then a u * a (f u) else 0
        have hterm_split : listSum ((x :: rest).map termAll) =
            a x * a y + a y * a x + listSum (S'.map termAll) := by
          simp only [List.map_cons, listSum_cons]
          have hx_t : termAll x = a x * a y := by
            have hm : f x ∈ x :: rest := List.Mem.tail x hy_mem
            dsimp [termAll, y]; simp only [hm, ↓reduceIte]
          have hy_t : termAll y = a y * a x := by
            dsimp [termAll]; rw [hfy]; simp only [List.mem_cons_self, ↓reduceIte]
          have hrest_split : listSum (rest.map termAll) = termAll y + listSum (S'.map termAll) := by
            have hgen : ∀ (l : List α), l.Nodup → y ∈ l →
                listSum (l.map termAll) = termAll y + listSum ((l.filter (fun u => decide (u ≠ y))).map termAll) := by
              intro l
              induction l with
              | nil => intro _ hm; cases hm
              | cons c t iht =>
                intro hl hm
                have hc_not : c ∉ t := (List.nodup_cons.mp hl).1
                have ht_nd : t.Nodup := (List.nodup_cons.mp hl).2
                simp only [List.map_cons, listSum_cons, List.filter_cons]
                by_cases hcy : c = y
                · subst hcy
                  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hfilt_t : t.filter (fun u => decide (u ≠ y)) = t := by
                    have hgen2 : ∀ (l2 : List α), y ∉ l2 → l2.filter (fun u => decide (u ≠ y)) = l2 := by
                      intro l2
                      induction l2 with
                      | nil => intro _; rfl
                      | cons d t2 ih2 =>
                        intro hny
                        have hdy : d ≠ y := fun h => hny (h ▸ List.Mem.head t2)
                        simp only [List.filter_cons, decide_eq_true hdy, ↓reduceIte]
                        exact congrArg (d :: ·) (ih2 (fun hm2 => hny (List.Mem.tail d hm2)))
                    exact hgen2 t hc_not
                  rw [hfilt_t]
                · simp only [decide_eq_true hcy, ↓reduceIte, List.map_cons, listSum_cons]
                  rcases List.mem_cons.mp hm with rfl | hmt
                  · exact absurd rfl hcy
                  · rw [iht ht_nd hmt]; omega
            exact hgen rest hrest_nd hy_mem
          rw [hx_t, hrest_split, hy_t]; omega
        have hS'_bound : listSum (S'.map termAll) ≤
            (a x + a y) * listSum (S'.map a) +
            listSum (S'.map (fun u => if f u ∈ S' then a u * a (f u) else 0)) := by
          rw [← listSum_map_mul_left, ← listSum_map_add]
          apply listSum_map_le
          intro u _
          dsimp [termAll]
          by_cases hfu : f u ∈ x :: rest
          · simp only [hfu, ↓reduceIte]
            by_cases hfxu : f u = x
            · rw [hfxu]
              have hle1 : a u * a x ≤ (a x + a y) * a u := by
                rw [Nat.add_mul, Nat.mul_comm (a x) (a u)]; omega
              omega
            · by_cases hfyu : f u = y
              · rw [hfyu]
                have hle1 : a u * a y ≤ (a x + a y) * a u := by
                  rw [Nat.add_mul, Nat.mul_comm (a y) (a u)]; omega
                omega
              · have hfuS' : f u ∈ S' := by
                  rcases List.mem_cons.mp hfu with h1 | h2
                  · exact absurd h1 hfxu
                  · exact List.mem_filter.mpr ⟨h2, decide_eq_true hfyu⟩
                simp only [hfuS', ↓reduceIte]
                omega
          · simp only [hfu, ↓reduceIte]; exact Nat.zero_le _
        rw [hterm_split, hsum_a]
        have h4 : 4 * (a x * a y) ≤ (a x + a y) * (a x + a y) := by
          have h1 : (a x + a y) * (a x + a y) = a x * a x + 2 * (a x * a y) + a y * a y := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a y) (a x)]; omega
          have h2 : ∀ p q : Nat, 2 * (p * q) ≤ p * p + q * q := by
            intro p q
            by_cases hle' : p ≤ q
            · have hq : q = p + (q - p) := (Nat.add_sub_cancel' hle').symm
              have hstep : 2 * (p * (p + (q - p))) ≤ p * p + (p + (q - p)) * (p + (q - p)) := by
                rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (q - p) p]
                omega
              rw [← hq] at hstep; exact hstep
            · have hge' : q ≤ p := by omega
              have hp : p = q + (p - q) := (Nat.add_sub_cancel' hge').symm
              have hstep : 2 * ((q + (p - q)) * q) ≤ (q + (p - q)) * (q + (p - q)) + q * q := by
                rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (p - q) q]
                omega
              rw [← hp] at hstep; exact hstep
          have h2xy := h2 (a x) (a y)
          omega
        have hexp_rhs : (a x + a y + listSum (S'.map a)) * (a x + a y + listSum (S'.map a)) =
            (a x + a y) * (a x + a y) + 2 * ((a x + a y) * listSum (S'.map a)) +
            listSum (S'.map a) * listSum (S'.map a) := by
          have hsq : ∀ u v : Nat, (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
            intro u v; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm v u]; omega
          exact hsq (a x + a y) (listSum (S'.map a))
        have hcomm : a y * a x = a x * a y := Nat.mul_comm _ _
        rw [hcomm, hexp_rhs]
        omega
      · -- Case 2: x is NOT in a 2-cycle! Remove only x.
        have hrest_le : rest.length ≤ k := by simp at hlen; omega
        have hIH := ih rest hrest_le hrest_nd (fun u hu => hfpf u (List.Mem.tail x hu))
        simp only [List.map_cons, listSum_cons]
        -- Split rest sum into {u : f u = x} and {u : f u ∈ rest}
        have hrest_bound :
            (if f x ∈ x :: rest then a x * a (f x) else 0) +
            listSum (rest.map (fun u => if f u ∈ x :: rest then a u * a (f u) else 0)) ≤
            a x * listSum (rest.map a) +
            listSum (rest.map (fun u => if f u ∈ rest then a u * a (f u) else 0)) := by
          have h1 : listSum (rest.map (fun u => if f u ∈ x :: rest then a u * a (f u) else 0)) ≤
              listSum (rest.map (fun u => if f u = x then a x * a u else 0)) +
              listSum (rest.map (fun u => if f u ∈ rest then a u * a (f u) else 0)) := by
            rw [← listSum_map_add]
            apply listSum_map_le
            intro u _
            by_cases hfu : f u ∈ x :: rest
            · simp only [hfu, ↓reduceIte]
              rcases List.mem_cons.mp hfu with h1 | h2
              · simp [h1, Nat.mul_comm]
              · simp [h2]
            · simp [hfu]
          have h2 : (if f x ∈ x :: rest then a x * a (f x) else 0) +
              listSum (rest.map (fun u => if f u = x then a x * a u else 0)) ≤
              a x * listSum (rest.map a) := by
            rw [← listSum_map_mul_left]
            by_cases hfxr : f x ∈ rest
            · have hfx_in : f x ∈ x :: rest := List.Mem.tail x hfxr
              simp only [hfx_in, ↓reduceIte]
              -- Since ¬ (f x ∈ rest ∧ f (f x) = x), we have f (f x) ≠ x!
              have hffx : f (f x) ≠ x := fun h => h2cyc ⟨hfxr, h⟩
              -- For u ∈ rest: u = f x and f u = x are mutually exclusive!
              have hadd_le : a x * a (f x) +
                  listSum (rest.map (fun u => if f u = x then a x * a u else 0)) =
                  listSum (rest.map (fun u => if u = f x ∨ f u = x then a x * a u else 0)) := by
                have hgen : ∀ (l : List α), l.Nodup → f x ∈ l →
                    a x * a (f x) + listSum (l.map (fun u => if f u = x then a x * a u else 0)) =
                    listSum (l.map (fun u => if u = f x ∨ f u = x then a x * a u else 0)) := by
                  intro l
                  induction l with
                  | nil => intro _ hm; cases hm
                  | cons c t iht =>
                    intro hl hm
                    have hc_not : c ∉ t := (List.nodup_cons.mp hl).1
                    have ht_nd : t.Nodup := (List.nodup_cons.mp hl).2
                    simp only [List.map_cons, listSum_cons]
                    by_cases hcfx : c = f x
                    · subst hcfx
                      simp only [hffx, ↓reduceIte, true_or]
                      have hrest_eq : t.map (fun u => if f u = x then a x * a u else 0) =
                          t.map (fun u => if u = f x ∨ f u = x then a x * a u else 0) := by
                        apply List.map_congr_left
                        intro u hu
                        have hne : u ≠ f x := fun h => hc_not (h ▸ hu)
                        simp [hne]
                      rw [hrest_eq, Nat.zero_add]
                    · rcases List.mem_cons.mp hm with rfl | hmt
                      · exact absurd rfl hcfx
                      · simp only [hcfx, false_or]
                        rw [← iht ht_nd hmt]; omega
                exact hgen rest hrest_nd hfxr
              rw [hadd_le]
              apply listSum_map_le
              intro u _
              by_cases h : u = f x ∨ f u = x <;> simp [h]
            · have hfx_out : f x ∉ x :: rest := by
                intro hm
                rcases List.mem_cons.mp hm with h1 | h2
                · exact hfx_ne h1
                · exact hfxr h2
              simp only [hfx_out, ↓reduceIte, Nat.zero_add]
              apply listSum_map_le
              intro u _
              by_cases h : f u = x <;> simp [h]
          omega
        have hexp_rhs : (a x + listSum (rest.map a)) * (a x + listSum (rest.map a)) =
            a x * a x + 2 * (a x * listSum (rest.map a)) +
            listSum (rest.map a) * listSum (rest.map a) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (listSum (rest.map a)) (a x)]
          omega
        rw [hexp_rhs]
        omega

/-- Fixed points of `π` and non-identity count of `λ` on `fixPts π`. -/
def fixPts {n : Nat} (π : Fin n → Fin n) : List (Fin n) :=
  (finList n).filter (fun i => decide (π i = i))

def movPts {n : Nat} (π : Fin n → Fin n) : List (Fin n) :=
  (finList n).filter (fun i => decide (π i ≠ i))

theorem fixPts_add_movPts {n : Nat} (π : Fin n → Fin n) :
    (fixPts π).length + (movPts π).length = n := by
  have hadd := length_filter_add_not (fun i : Fin n => decide (π i = i)) (finList n)
  rw [length_finList] at hadd
  have heq : (movPts π).length = ((finList n).filter (fun i => !decide (π i = i))).length := by
    apply length_eq_of_nodup_equiv (nodup_filter _ (nodup_finList n)) (nodup_filter _ (nodup_finList n))
    intro i; simp
  rw [heq]; exact hadd

def nonOneOnFix {n : Nat} (g : MonEl K n) : Nat :=
  ((fixPts g.1).filter (fun i => decide (g.2 i ≠ fOne))).length

def allowedFix {n : Nat} (g : MonEl K n) : Nat :=
  ((listProd (fixPts g.1) (fixPts g.1)).filter (fun p => decide (g.2 p.1 = fMul (g.2 p.2) (g.2 p.2)))).length

def forcedZeroFix {n : Nat} (g : MonEl K n) : Nat :=
  (fixPts g.1).length * (fixPts g.1).length - allowedFix g

theorem allowedFix_le {n : Nat} (g : MonEl K n) :
    allowedFix g ≤ (fixPts g.1).length * (fixPts g.1).length := by
  dsimp [allowedFix]
  have h := length_filter_le (fun p : Fin n × Fin n => decide (g.2 p.1 = fMul (g.2 p.2) (g.2 p.2)))
    (listProd (fixPts g.1) (fixPts g.1))
  rw [length_listProd] at h
  exact h

/-- Key diagonal bound: `2 * forcedZeroFix g ≥ (fixPts g.1).length * nonOneOnFix g`. -/
theorem forcedZeroFix_ge {n : Nat} (g : MonEl K n) (hg : g ∈ allMonGrp K n) :
    (fixPts g.1).length * nonOneOnFix g ≤ 2 * forcedZeroFix g := by
  have hlam_ne : ∀ i : Fin n, g.2 i ≠ fZero := (mem_allMonGrp.mp hg).2
  let F := fixPts g.1
  let f := F.length
  let k := nonOneOnFix g
  let cnt : K → Nat := fun v => (F.filter (fun i => decide (g.2 i = v))).length
  -- Express allowedFix g = sum_{v ∈ fUnits K} cnt v * cnt (v * v)
  have hsum_all : listSum ((fUnits K).map cnt) = f := by
    have h1 : listSum ((fUnits K).map cnt) =
        listSum (F.map (fun i => listSum ((fUnits K).map (fun v => if decide (g.2 i = v) then 1 else 0)))) := by
      rw [← listSum_swap]
      congr 1; apply List.map_congr_left; intro v _; exact length_filter_eq_sum_ite _ F
    rw [h1]
    have hone : ∀ i ∈ F, listSum ((fUnits K).map (fun v => if decide (g.2 i = v) then 1 else 0)) = 1 := by
      intro i _
      rw [← length_filter_eq_sum_ite]
      have hiff : ∀ v, v ∈ (fUnits K).filter (fun v => decide (g.2 i = v)) ↔ v ∈ [g.2 i] := by
        intro v
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ mem_fUnits.mpr (hlam_ne i), h.symm⟩⟩
      exact length_eq_of_nodup_equiv (nodup_filter _ nodup_fUnits) (by simp) hiff
    have h2 : F.map (fun i => listSum ((fUnits K).map (fun v => if decide (g.2 i = v) then 1 else 0))) =
        F.map (fun _ => 1) := List.map_congr_left hone
    rw [h2, listSum_map_const, Nat.mul_one]
  have hallow_eq : allowedFix g = listSum ((fUnits K).map (fun v => cnt v * cnt (fMul v v))) := by
    -- Partition allowed pairs (i, j) by v = g.2 j ∈ fUnits K: then g.2 i = v * v!
    have h1 : listSum ((fUnits K).map (fun v => cnt v * cnt (fMul v v))) =
        listSum ((listProd F F).map (fun p =>
          listSum ((fUnits K).map (fun v => if decide (g.2 p.2 = v ∧ g.2 p.1 = fMul v v) then 1 else 0)))) := by
      rw [← listSum_swap]
      congr 1; apply List.map_congr_left
      intro v _
      rw [← length_filter_eq_sum_ite]
      -- Bijection between {(i, j) ∈ F×F : g.2 j = v ∧ g.2 i = v^2} and (F.filter (g.2 = v^2)) × (F.filter (g.2 = v))
      let A := (listProd F F).filter (fun p => decide (g.2 p.2 = v ∧ g.2 p.1 = fMul v v))
      let B := listProd (F.filter (fun i => decide (g.2 i = fMul v v)))
                        (F.filter (fun j => decide (g.2 j = v)))
      have hndA : A.Nodup := nodup_filter _ (nodup_listProd (nodup_filter _ (nodup_finList n))
        (nodup_filter _ (nodup_finList n)))
      have hndB : B.Nodup := nodup_listProd (nodup_filter _ (nodup_filter _ (nodup_finList n)))
        (nodup_filter _ (nodup_filter _ (nodup_finList n)))
      have hiff : ∀ p, p ∈ A ↔ p ∈ B := by
        intro ⟨i, j⟩
        simp only [A, B, List.mem_filter, mem_listProd, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hi, hj⟩, h1, h2⟩; exact ⟨⟨hi, h2⟩, ⟨hj, h1⟩⟩
        · rintro ⟨⟨hi, h2⟩, ⟨hj, h1⟩⟩; exact ⟨⟨hi, hj⟩, h1, h2⟩
      have hlen := length_eq_of_nodup_equiv hndA hndB hiff
      rw [length_listProd] at hlen
      rw [Nat.mul_comm]
      exact hlen.symm
    rw [h1, allowedFix, length_filter_eq_sum_ite]
    congr 1; apply List.map_congr_left
    intro p _
    rw [← length_filter_eq_sum_ite]
    by_cases heq : g.2 p.1 = fMul (g.2 p.2) (g.2 p.2)
    · simp only [decide_eq_true heq, ↓reduceIte]
      have hiff : ∀ v, v ∈ (fUnits K).filter (fun v => decide (g.2 p.2 = v ∧ g.2 p.1 = fMul v v)) ↔
          v ∈ [g.2 p.2] := by
        intro v
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        exact ⟨fun h => h.2.1.symm, fun h => ⟨h ▸ mem_fUnits.mpr (hlam_ne p.2), h.symm, h ▸ heq⟩⟩
      exact (length_eq_of_nodup_equiv (nodup_filter _ nodup_fUnits) (by simp) hiff).symm
    · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte]
      have hiff : ∀ v, v ∈ (fUnits K).filter (fun v => decide (g.2 p.2 = v ∧ g.2 p.1 = fMul v v)) ↔
          v ∈ ([] : List K) := by
        intro v
        simp only [List.mem_filter, decide_eq_true_eq, List.not_mem_nil, iff_false]
        rintro ⟨_, h1, h2⟩; subst h1; exact heq h2
      exact (length_eq_of_nodup_equiv (nodup_filter _ nodup_fUnits) (by simp) hiff).symm
  -- Split fUnits K into {1}, S_neg = {v ≠ 1, v^2 = 1}, and S_rest = {v ≠ 1, v^2 ≠ 1}
  let S_neg := (fUnits K).filter (fun v => decide (v ≠ fOne ∧ fMul v v = fOne))
  let S_rest := (fUnits K).filter (fun v => decide (v ≠ fOne ∧ fMul v v ≠ fOne))
  let d := cnt fOne
  let b := listSum (S_neg.map cnt)
  let c := listSum (S_rest.map cnt)
  -- Helper: partition listSum over fUnits K into three disjoint subsets!
  have hpart_sum : ∀ (h : K → Nat),
      listSum ((fUnits K).map h) = h fOne + listSum (S_neg.map h) + listSum (S_rest.map h) := by
    intro h
    have hsplit1 : ∀ (l : List K) (p : K → Bool),
        listSum (l.map h) = listSum ((l.filter p).map h) + listSum ((l.filter (fun x => !p x)).map h) := by
      intro l p
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, listSum_cons, List.filter_cons]
        cases p a <;> simp <;> omega
    have h1 := hsplit1 (fUnits K) (fun v => decide (v = fOne))
    have h1_one : listSum (((fUnits K).filter (fun v => decide (v = fOne))).map h) = h fOne := by
      have hiff : ∀ v, v ∈ (fUnits K).filter (fun v => decide (v = fOne)) ↔ v ∈ [fOne] := by
        intro v; simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_fUnits.mpr FinField.zero_ne_one.symm, h⟩⟩
      have hlen : ((fUnits K).filter (fun v => decide (v = fOne))).length = 1 :=
        length_eq_of_nodup_equiv (nodup_filter _ nodup_fUnits) (by simp) hiff
      cases hL : (fUnits K).filter (fun v => decide (v = fOne)) with
      | nil => rw [hL] at hlen; cases hlen
      | cons u t =>
        rw [hL] at hlen; simp at hlen
        subst hlen
        have hu : u = fOne := List.mem_singleton.mp ((hiff u).mp (by rw [hL]; exact List.Mem.head []))
        subst hu; simp
    have hne1 := hsplit1 ((fUnits K).filter (fun v => !decide (v = fOne))) (fun v => decide (fMul v v = fOne))
    have hfilt_neg : ((fUnits K).filter (fun v => !decide (v = fOne))).filter (fun v => decide (fMul v v = fOne)) = S_neg := by
      dsimp [S_neg]
      clear h1 h1_one hne1 hsplit1
      induction (fUnits K) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons]
        by_cases ha1 : a = fOne
        · simp [ha1, ih]
        · by_cases ha2 : fMul a a = fOne
          · simp [ha1, ha2, ih]
          · simp [ha1, ha2, ih]
    have hfilt_rest : ((fUnits K).filter (fun v => !decide (v = fOne))).filter (fun v => !decide (fMul v v = fOne)) = S_rest := by
      dsimp [S_rest]
      clear h1 h1_one hne1 hsplit1 hfilt_neg
      induction (fUnits K) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons]
        by_cases ha1 : a = fOne
        · simp [ha1, ih]
        · by_cases ha2 : fMul a a = fOne
          · simp [ha1, ha2, ih]
          · simp [ha1, ha2, ih]
    rw [h1, h1_one, hne1, hfilt_neg, hfilt_rest]; omega
  have hdbc : d + b + c = f := by
    have h := hpart_sum cnt
    rw [hsum_all] at h
    exact h.symm
  have hd_k : d + k = f := by
    have hadd := length_filter_add_not (fun i : Fin n => decide (g.2 i = fOne)) F
    have hk_eq : k = (F.filter (fun i => !decide (g.2 i = fOne))).length := by
      apply length_eq_of_nodup_equiv (nodup_filter _ (nodup_filter _ (nodup_finList n)))
        (nodup_filter _ (nodup_filter _ (nodup_finList n)))
      intro i; simp
    rw [← hk_eq] at hadd; exact hadd
  -- Now bound each of the 3 parts of allowedFix g!
  have hallow_parts := hpart_sum (fun v => cnt v * cnt (fMul v v))
  rw [← hallow_eq] at hallow_parts
  -- Part 1: v = fOne gives d * d
  have hp1 : cnt fOne * cnt (fMul fOne fOne) = d * d := by rw [fOne_mul]
  -- Part 2: v ∈ S_neg gives v * v = fOne, so sum = b * d
  have hp2 : listSum (S_neg.map (fun v => cnt v * cnt (fMul v v))) = b * d := by
    have heq : S_neg.map (fun v => cnt v * cnt (fMul v v)) = S_neg.map (fun v => cnt v * d) := by
      apply List.map_congr_left
      intro v hv
      have hv2 := (of_decide_eq_true (List.mem_filter.mp hv).2).2
      rw [hv2]
    rw [heq, listSum_map_mul_right]
  -- Part 3: apply fpf_func_graph_ineq to S_non1 = {v ∈ fUnits K : v ≠ 1} (sum = k)!
  -- For every v ∈ S_rest, v^2 ≠ 0 and v^2 ≠ 1, so v^2 ∈ S_non1!
  let S_non1 := (fUnits K).filter (fun v => decide (v ≠ fOne))
  have hS_non1_sum : listSum (S_non1.map cnt) = k := by
    have hsplit1 : listSum ((fUnits K).map cnt) =
        cnt fOne + listSum (S_non1.map cnt) := by
      have hsp := length_filter_add_not (fun v : K => decide (v = fOne)) (fUnits K)
      -- Split listSum over fUnits K into v = 1 and v ≠ 1
      have hgen : ∀ (l : List K) (p : K → Bool),
          listSum (l.map cnt) = listSum ((l.filter p).map cnt) + listSum ((l.filter (fun x => !p x)).map cnt) := by
        intro l p
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, listSum_cons, List.filter_cons]
          cases p a <;> simp <;> omega
      have h1 := hgen (fUnits K) (fun v => decide (v = fOne))
      have h1_one : listSum (((fUnits K).filter (fun v => decide (v = fOne))).map cnt) = cnt fOne := by
        have hiff : ∀ v, v ∈ (fUnits K).filter (fun v => decide (v = fOne)) ↔ v ∈ [fOne] := by
          intro v; simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_fUnits.mpr FinField.zero_ne_one.symm, h⟩⟩
        have hlen : ((fUnits K).filter (fun v => decide (v = fOne))).length = 1 :=
          length_eq_of_nodup_equiv (nodup_filter _ nodup_fUnits) (by simp) hiff
        cases hL : (fUnits K).filter (fun v => decide (v = fOne)) with
        | nil => rw [hL] at hlen; cases hlen
        | cons u t =>
          rw [hL] at hlen; simp at hlen
          subst hlen
          have hu : u = fOne := List.mem_singleton.mp ((hiff u).mp (by rw [hL]; exact List.Mem.head []))
          subst hu; simp
      have hne_eq : (fUnits K).filter (fun v => !decide (v = fOne)) = S_non1 := by
        dsimp [S_non1]
        clear h1 h1_one hgen hsp
        induction (fUnits K) with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons]
          by_cases ha1 : a = fOne <;> simp [ha1, ih]
      rw [h1, h1_one, hne_eq]
    rw [hsum_all] at hsplit1
    omega
  have hp3 : 2 * listSum (S_rest.map (fun v => cnt v * cnt (fMul v v))) ≤ k * k := by
    have hfpf : ∀ v ∈ S_non1, fMul v v ≠ v := by
      intro v hv hEq
      have hv_ne0 : v ≠ fZero := mem_fUnits.mp (List.mem_filter.mp hv).1
      have hv_ne1 : v ≠ fOne := of_decide_eq_true (List.mem_filter.mp hv).2
      have h1 := congrArg (fMul (fInv v)) hEq
      rw [← fMul_assoc, fInv_mul hv_ne0, fOne_mul] at h1
      exact hv_ne1 h1
    have hsub_sum : listSum (S_rest.map (fun v => cnt v * cnt (fMul v v))) ≤
        listSum (S_non1.map (fun v => if fMul v v ∈ S_non1 then cnt v * cnt (fMul v v) else 0)) := by
      -- S_rest = S_non1.filter (fun v => decide (fMul v v ≠ fOne))
      have hfilt : S_rest = S_non1.filter (fun v => decide (fMul v v ≠ fOne)) := by
        dsimp [S_rest, S_non1]
        have hgen : ∀ (l : List K),
            l.filter (fun v => decide (v ≠ fOne ∧ fMul v v ≠ fOne)) =
            (l.filter (fun v => decide (v ≠ fOne))).filter (fun v => decide (fMul v v ≠ fOne)) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            simp only [List.filter_cons]
            by_cases ha1 : a = fOne
            · simp only [ha1, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ih
            · by_cases ha2 : fMul a a = fOne
              · simp only [ha1, ha2, ne_eq, not_false_eq_true, not_true_eq_false, and_false,
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                exact ih
              · simp only [ha1, ha2, ne_eq, not_false_eq_true, and_self, decide_true, ↓reduceIte,
                  List.filter_cons]
                exact congrArg (a :: ·) ih
        exact hgen (fUnits K)
      rw [hfilt]
      have hgen : ∀ (l : List K), (∀ v ∈ l, v ∈ S_non1) →
          listSum ((l.filter (fun v => decide (fMul v v ≠ fOne))).map (fun v => cnt v * cnt (fMul v v))) ≤
          listSum (l.map (fun v => if fMul v v ∈ S_non1 then cnt v * cnt (fMul v v) else 0)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro hl
          have ha_mem : a ∈ S_non1 := hl a (List.Mem.head t)
          have ha_ne0 : a ≠ fZero := mem_fUnits.mp (List.mem_filter.mp ha_mem).1
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          by_cases ha2 : fMul a a ≠ fOne
          · have ha2_mem : fMul a a ∈ S_non1 :=
              List.mem_filter.mpr ⟨mem_fUnits.mpr (fMul_ne_zero ha_ne0 ha_ne0), decide_eq_true ha2⟩
            simp only [decide_eq_true ha2, ↓reduceIte, List.map_cons, listSum_cons, ha2_mem]
            exact Nat.add_le_add_left (ih (fun v hv => hl v (List.Mem.tail a hv))) _
          · simp only [decide_eq_false ha2, Bool.false_eq_true, ↓reduceIte]
            have hih := ih (fun v hv => hl v (List.Mem.tail a hv))
            omega
      exact hgen S_non1 (fun _ hv => hv)
    have hgraph := fpf_func_graph_ineq (fun v => fMul v v) cnt S_non1.length S_non1 (Nat.le_refl _)
      (nodup_filter _ nodup_fUnits) hfpf
    rw [hS_non1_sum] at hgraph
    omega
  have hb_le_k : b ≤ k := by omega
  have h1 : 2 * allowedFix g ≤ 2 * (d * d) + 2 * (k * d) + k * k := by
    have hbd : b * d ≤ k * d := Nat.mul_le_mul_right d hb_le_k
    rw [hallow_parts, hp1, hp2]; omega
  -- Pure Nat identity: 2 d^2 + 2 k d + k^2 + (d + k) k = 2 d^2 + 3 k d + 2 k^2 <= 2 (d + k)^2 = 2 f^2!
  have halg : 2 * (d * d) + 2 * (k * d) + k * k + f * k ≤ 2 * (f * f) := by
    rw [← hd_k]
    have hL : (d + k) * k = k * d + k * k := by rw [Nat.add_mul, Nat.mul_comm d k]
    have hR : (d + k) * (d + k) = d * d + 2 * (k * d) + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d k]; omega
    rw [hL, hR]; omega
  have hall_le := allowedFix_le g
  change f * k ≤ 2 * (f * f - allowedFix g)
  omega

/-- Iterate a function `σ : α → α` `t` times. -/
def iterFun {α : Type} (σ : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => σ (iterFun σ t x)

/-- Every fixed-point-free permutation on a nodup list `S` has a set of orbit
    representatives `R` of size `≤ S.length / 2` that generates all of `S` by iterating `σ`. -/
theorem fpf_orbit_reps {α : Type} [DecidableEq α] (σ : α → α) :
    ∀ (bound : Nat) (S : List α), S.length ≤ bound → S.Nodup →
    (∀ x ∈ S, σ x ∈ S) →
    (∀ x ∈ S, ∀ y ∈ S, σ x = σ y → x = y) →
    (∀ x ∈ S, σ x ≠ x) →
    ∃ R : List α, (∀ r ∈ R, r ∈ S) ∧ R.length ≤ S.length / 2 ∧
      ∀ p ∈ S, ∃ r ∈ R, ∃ t : Nat, iterFun σ t r = p := by
  intro bound
  induction bound with
  | zero =>
    intro S hlen _ _ _ _
    cases S with
    | nil => exact ⟨[], fun _ h => h, Nat.zero_le _, fun _ h => by cases h⟩
    | cons _ _ => simp at hlen
  | succ b ih =>
    intro S hlen hnd hinv hinj hfpf
    cases S with
    | nil => exact ⟨[], fun _ h => h, Nat.zero_le _, fun _ h => by cases h⟩
    | cons p rest =>
      let L := p :: rest
      have hp_mem : p ∈ L := List.Mem.head rest
      have hiter_mem : ∀ t : Nat, iterFun σ t p ∈ L := by
        intro t
        induction t with
        | zero => exact hp_mem
        | succ t' iht => exact hinv _ iht
      -- By pigeonhole on t = 0, ..., L.length, ∃ t1 < t2 ≤ L.length with σ^t1 p = σ^t2 p;
      -- by injectivity, σ^(t2 - t1) p = p with 1 ≤ t2 - t1 ≤ L.length!
      have hper : ∃ d : Nat, 1 ≤ d ∧ d ≤ L.length ∧ iterFun σ d p = p := by
        let pts := (finList (L.length + 1)).map (fun i : Fin (L.length + 1) => iterFun σ i.val p)
        have hnot_nd : ¬ pts.Nodup := by
          intro hnd_pts
          have hsub : ∀ x ∈ pts, x ∈ L := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
            exact hiter_mem i.val
          have hle := length_le_of_nodup_sub hnd_pts hsub
          rw [List.length_map, length_finList] at hle
          omega
        -- Non-nodup map of nodup finList gives two distinct indices with equal images!
        have hex_dup : ∃ i j : Fin (L.length + 1), i ≠ j ∧ iterFun σ i.val p = iterFun σ j.val p := by
          refine Classical.byContradiction (fun hno => hnot_nd ?_)
          exact nodup_map_inj (fun i j hEq => Classical.byContradiction (fun hne => hno ⟨i, j, hne, hEq⟩))
            (nodup_finList (L.length + 1))
        rcases hex_dup with ⟨i, j, hne, hEq⟩
        -- Without loss of generality a < b
        have hab : ∃ a b : Nat, a < b ∧ b ≤ L.length ∧ iterFun σ a p = iterFun σ b p := by
          by_cases hlt : i.val < j.val
          · exact ⟨i.val, j.val, hlt, by omega, hEq⟩
          · have hgt : j.val < i.val := by
              have : i.val ≠ j.val := fun h => hne (Fin.ext h)
              omega
            exact ⟨j.val, i.val, hgt, by omega, hEq.symm⟩
        rcases hab with ⟨a, b, hlt, hble, hEq'⟩
        -- Cancel a applications of σ using injectivity on L
        have hcancel : ∀ k : Nat, ∀ m : Nat, iterFun σ k p = iterFun σ (k + m) p → iterFun σ m p = p := by
          intro k
          induction k with
          | zero => intro m h; simp [iterFun] at h; exact h.symm
          | succ k' ihk =>
            intro m h
            have hadd : k' + 1 + m = (k' + m) + 1 := by omega
            rw [hadd] at h
            dsimp [iterFun] at h
            exact ihk m (hinj _ (hiter_mem k') _ (hiter_mem (k' + m)) h)
        have hEq'' : iterFun σ a p = iterFun σ (a + (b - a)) p := by
          have : a + (b - a) = b := by omega
          rw [this]; exact hEq'
        exact ⟨b - a, by omega, by omega, hcancel a (b - a) hEq''⟩
      rcases hper with ⟨d, hd1, hdle, hper_eq⟩
      let C := (finList L.length).map (fun i : Fin L.length => iterFun σ i.val p)
      have hC_p : p ∈ C := by
        have h0 : 0 < L.length := by simp [L]
        exact List.mem_map.mpr ⟨⟨0, h0⟩, mem_finList _, rfl⟩
      have hC_sp : σ p ∈ C := by
        -- L.length ≥ 2 since p ∈ L, σ p ∈ L, and σ p ≠ p
        have hL2 : 2 ≤ L.length := by
          have hnd2 : ([p, σ p] : List α).Nodup := by
            simp [Ne.symm (hfpf p hp_mem)]
          have hsub2 : ∀ x ∈ ([p, σ p] : List α), x ∈ L := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hp_mem
            · exact hinv p hp_mem
          exact length_le_of_nodup_sub hnd2 hsub2
        exact List.mem_map.mpr ⟨⟨1, by omega⟩, mem_finList _, rfl⟩
      let S' := L.filter (fun q => decide (q ∉ C))
      have hS'_sub : ∀ q ∈ S', q ∈ L := fun q hq => (List.mem_filter.mp hq).1
      have hS'_nd : S'.Nodup := nodup_filter _ hnd
      have hS'_len : S'.length + 2 ≤ L.length := by
        have hadd := length_filter_add_not (fun q : α => decide (q ∉ C)) L
        have h2 : 2 ≤ (L.filter (fun q => !decide (q ∉ C))).length := by
          have hnd2 : ([p, σ p] : List α).Nodup := by simp [Ne.symm (hfpf p hp_mem)]
          have hsub2 : ∀ x ∈ ([p, σ p] : List α), x ∈ L.filter (fun q => !decide (q ∉ C)) := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_filter.mpr ⟨hp_mem, by simp [hC_p]⟩
            · exact List.mem_filter.mpr ⟨hinv p hp_mem, by simp [hC_sp]⟩
          exact length_le_of_nodup_sub hnd2 hsub2
        dsimp [S']; omega
      have hS'_inv : ∀ q ∈ S', σ q ∈ S' := by
        intro q hq
        have hqL : q ∈ L := (List.mem_filter.mp hq).1
        have hqC : q ∉ C := of_decide_eq_true (List.mem_filter.mp hq).2
        rw [List.mem_filter]
        refine ⟨hinv q hqL, decide_eq_true (fun hsqC => ?_)⟩
        rcases List.mem_map.mp hsqC with ⟨i, _, hi⟩
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
          -- σ q = p = σ (iterFun σ (d - 1) p)
          have hd_eq : (d - 1) + 1 = d := by omega
          have hsp : σ (iterFun σ (d - 1) p) = p := by
            have := hper_eq; rw [← hd_eq] at this; exact this
          have hq_eq : q = iterFun σ (d - 1) p :=
            hinj q hqL _ (hiter_mem (d - 1)) (by
              have hi0 : p = σ q := hi
              rw [← hi0, hsp])
          apply hqC
          rw [hq_eq]
          exact List.mem_map.mpr ⟨⟨d - 1, by omega⟩, mem_finList _, rfl⟩
        | succ iv' =>
          have hq_eq : q = iterFun σ iv' p :=
            hinj q hqL _ (hiter_mem iv') hi.symm
          apply hqC
          rw [hq_eq]
          exact List.mem_map.mpr ⟨⟨iv', by omega⟩, mem_finList _, rfl⟩
      have hS'_le_b : S'.length ≤ b := by
        have hL_eq : L.length = rest.length + 1 := rfl
        simp only [List.length_cons] at hlen; omega
      rcases ih S' hS'_le_b hS'_nd hS'_inv
        (fun x hx y hy => hinj x (hS'_sub x hx) y (hS'_sub y hy))
        (fun x hx => hfpf x (hS'_sub x hx)) with ⟨R', hR'sub, hR'len, hR'cov⟩
      refine ⟨p :: R', ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hp_mem
        · exact hS'_sub r (hR'sub r hr')
      · have hL_eq : L.length = rest.length + 1 := rfl
        simp only [List.length_cons]; omega
      · intro q hq
        by_cases hqC : q ∈ C
        · rcases List.mem_map.mp hqC with ⟨i, _, hi⟩
          exact ⟨p, List.Mem.head R', i.val, hi⟩
        · have hqS' : q ∈ S' := List.mem_filter.mpr ⟨hq, decide_eq_true hqC⟩
          rcases hR'cov q hqS' with ⟨r, hr, t, ht⟩
          exact ⟨r, List.Mem.tail p hr, t, ht⟩

/-- Fixed-point upper bound for any `g ∈ allMonGrp K n`:
    `fixCount g ≤ q^(allowedFix g + (n*n - f*f) / 2)`. -/
theorem fixCount_le {n : Nat} (g : MonEl K n) (hg : g ∈ allMonGrp K n) :
    fixCount g ≤ fCard K ^ (allowedFix g + (n * n - (fixPts g.1).length * (fixPts g.1).length) / 2) := by
  have hg' := mem_allMonGrp.mp hg
  let π := g.1
  let lam := g.2
  let allPairs := listProd (finList n) (finList n)
  let fixPairs := listProd (fixPts π) (fixPts π)
  let allowPairs := fixPairs.filter (fun p => decide (lam p.1 = fMul (lam p.2) (lam p.2)))
  let offPairs := allPairs.filter (fun p => decide (¬ (π p.1 = p.1 ∧ π p.2 = p.2)))
  have hoff_len : offPairs.length = n * n - (fixPts π).length * (fixPts π).length := by
    have hadd := length_filter_add_not (fun p : Fin n × Fin n => decide (π p.1 = p.1 ∧ π p.2 = p.2)) allPairs
    rw [length_listProd, length_finList] at hadd
    have hfix_eq : (allPairs.filter (fun p => decide (π p.1 = p.1 ∧ π p.2 = p.2))).length = fixPairs.length := by
      apply length_eq_of_nodup_equiv
        (nodup_filter _ (nodup_listProd (nodup_finList n) (nodup_finList n)))
        (nodup_listProd (nodup_filter _ (nodup_finList n)) (nodup_filter _ (nodup_finList n)))
      intro ⟨i, j⟩
      simp only [List.mem_filter, mem_listProd, decide_eq_true_eq]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
             fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩
    have hoff_eq : offPairs.length = (allPairs.filter (fun p => !decide (π p.1 = p.1 ∧ π p.2 = p.2))).length := by
      apply length_eq_of_nodup_equiv
        (nodup_filter _ (nodup_listProd (nodup_finList n) (nodup_finList n)))
        (nodup_filter _ (nodup_listProd (nodup_finList n) (nodup_finList n)))
      intro p; simp
    rw [hfix_eq, length_listProd] at hadd
    rw [hoff_eq]; omega
  let σ : Fin n × Fin n → Fin n × Fin n := fun p => (π p.1, π p.2)
  have hσ_nd : offPairs.Nodup := nodup_filter _ (nodup_listProd (nodup_finList n) (nodup_finList n))
  have hσ_inv : ∀ p ∈ offPairs, σ p ∈ offPairs := by
    intro p hp
    have hne : ¬ (π p.1 = p.1 ∧ π p.2 = p.2) := of_decide_eq_true (List.mem_filter.mp hp).2
    rw [List.mem_filter]
    refine ⟨mem_listProd.mpr ⟨mem_finList _, mem_finList _⟩, decide_eq_true ?_⟩
    rintro ⟨h1, h2⟩
    exact hne ⟨hg'.1.1 _ _ h1, hg'.1.1 _ _ h2⟩
  have hσ_inj : ∀ p ∈ offPairs, ∀ q ∈ offPairs, σ p = σ q → p = q := by
    intro p _ q _ hEq
    exact Prod.ext (hg'.1.1 _ _ (congrArg Prod.fst hEq)) (hg'.1.1 _ _ (congrArg Prod.snd hEq))
  have hσ_fpf : ∀ p ∈ offPairs, σ p ≠ p := by
    intro p hp hEq
    have hne : ¬ (π p.1 = p.1 ∧ π p.2 = p.2) := of_decide_eq_true (List.mem_filter.mp hp).2
    exact hne ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  rcases fpf_orbit_reps σ offPairs.length offPairs (Nat.le_refl _) hσ_nd hσ_inv hσ_inj hσ_fpf
    with ⟨R, _, hRlen, hRcov⟩
  let keys := allowPairs ++ R
  have hkeys_len : keys.length ≤ allowedFix g + (n * n - (fixPts π).length * (fixPts π).length) / 2 := by
    rw [List.length_append]
    change allowPairs.length + R.length ≤ allowedFix g + (n * n - (fixPts π).length * (fixPts π).length) / 2
    rw [← hoff_len]
    exact Nat.add_le_add_left hRlen _
  let eval : Mat K n → Vec K keys.length := fun M idx => M (keys.get idx).1 (keys.get idx).2
  -- Show eval is injective on Fix(g)!
  have heval_inj : ∀ M1 ∈ (allMats K n).filter (fun M => decProp (monAct g M = M)),
      ∀ M2 ∈ (allMats K n).filter (fun M => decProp (monAct g M = M)),
      eval M1 = eval M2 → M1 = M2 := by
    intro M1 hM1 M2 hM2 hEq
    have hfix1 : monAct g M1 = M1 := decProp_eq_true.mp (List.mem_filter.mp hM1).2
    have hfix2 : monAct g M2 = M2 := decProp_eq_true.mp (List.mem_filter.mp hM2).2
    have hkey_eq : ∀ p ∈ keys, M1 p.1 p.2 = M2 p.1 p.2 := by
      intro p hp
      have hex_idx : ∃ idx : Fin keys.length, keys.get idx = p := by
        have hgen : ∀ (L : List (Fin n × Fin n)), p ∈ L → ∃ idx : Fin L.length, L.get idx = p := by
          intro L
          induction L with
          | nil => intro hm; cases hm
          | cons a t ih =>
            intro hm
            rcases List.mem_cons.mp hm with rfl | ht
            · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
            · rcases ih ht with ⟨j, hj⟩; exact ⟨j.succ, hj⟩
        exact hgen keys hp
      rcases hex_idx with ⟨idx, hidx⟩
      have hi : M1 (keys.get idx).1 (keys.get idx).2 = M2 (keys.get idx).1 (keys.get idx).2 := congrFun hEq idx
      rw [hidx] at hi
      exact hi
    -- Step relation: M (σ p) = lam p.1 * (lam p.2)^(-2) * M p
    have hstep : ∀ (M : Mat K n), monAct g M = M → ∀ p : Fin n × Fin n,
        M (σ p).1 (σ p).2 = fMul (lam p.1) (fMul (fInv (fMul (lam p.2) (lam p.2))) (M p.1 p.2)) := by
      intro M hfix p
      have hp := congrFun (congrFun hfix p.1) p.2
      dsimp [monAct, σ] at hp ⊢
      have h1 := congrArg (fMul (lam p.1)) hp
      rw [← fMul_assoc, fMul_inv _ (hg'.2 p.1), fOne_mul] at h1
      have h2 := congrArg (fMul (fInv (fMul (lam p.2) (lam p.2)))) h1
      rw [← fMul_assoc, fInv_mul (fMul_ne_zero (hg'.2 p.2) (hg'.2 p.2)), fOne_mul] at h2
      rw [h2, ← fMul_assoc, fMul_comm (fInv _) (lam p.1), fMul_assoc]
    funext i j
    by_cases hfix_ij : π i = i ∧ π j = j
    · by_cases hlam : lam i = fMul (lam j) (lam j)
      · have hmem : (i, j) ∈ keys := List.mem_append_left R (List.mem_filter.mpr
          ⟨mem_listProd.mpr ⟨List.mem_filter.mpr ⟨mem_finList i, decide_eq_true hfix_ij.1⟩,
                             List.mem_filter.mpr ⟨mem_finList j, decide_eq_true hfix_ij.2⟩⟩,
           decide_eq_true hlam⟩)
        exact hkey_eq (i, j) hmem
      · -- Both M1 i j and M2 i j must be fZero!
        have hzero : ∀ (M : Mat K n), monAct g M = M → M i j = fZero := by
          intro M hfix
          have hp := congrFun (congrFun hfix i) j
          change fMul (fInv (lam i)) (fMul (fMul (lam j) (lam j)) (M (π i) (π j))) = M i j at hp
          rw [hfix_ij.1, hfix_ij.2] at hp
          have h1 := congrArg (fMul (lam i)) hp
          rw [← fMul_assoc, fMul_inv _ (hg'.2 i), fOne_mul] at h1
          -- lam_j^2 * M i j = lam_i * M i j => (lam_i - lam_j^2) * M i j = 0
          have hdiff : fMul (fAdd (lam i) (fNeg (fMul (lam j) (lam j)))) (M i j) = fZero := by
            rw [fRight_distrib, fNeg_mul, h1, fAdd_neg]
          rcases fMul_eq_zero hdiff with h0 | hM0
          · exfalso
            have h2 := congrArg (fAdd (fMul (lam j) (lam j))) h0
            rw [fAdd_zero, fAdd_comm (lam i), ← fAdd_assoc, fAdd_neg, fZero_add] at h2
            exact hlam h2
          · exact hM0
        rw [hzero M1 hfix1, hzero M2 hfix2]
    · have hoff : (i, j) ∈ offPairs := List.mem_filter.mpr
        ⟨mem_listProd.mpr ⟨mem_finList i, mem_finList j⟩, decide_eq_true hfix_ij⟩
      rcases hRcov (i, j) hoff with ⟨r, hr, t, ht⟩
      have hiter_eq : ∀ s : Nat, M1 (iterFun σ s r).1 (iterFun σ s r).2 =
          M2 (iterFun σ s r).1 (iterFun σ s r).2 := by
        intro s
        induction s with
        | zero => exact hkey_eq r (List.mem_append_right allowPairs hr)
        | succ s' ihs =>
          dsimp [iterFun]
          rw [hstep M1 hfix1 _, hstep M2 hfix2 _, ihs]
      have hres := hiter_eq t
      rw [ht] at hres
      exact hres
  have hle := length_le_of_inj
    ((allMats K n).filter (fun M => decProp (monAct g M = M)))
    (allVecs K keys.length) eval
    (nodup_filter _ (nodup_allMats K n)) heval_inj (fun _ _ => mem_allVecs _)
  rw [length_allVecs] at hle
  have hq_pos : 0 < fCard K := by have := fCard_ge_two (K := K); omega
  have hpow := Nat.pow_le_pow_right hq_pos hkeys_len
  exact Nat.le_trans hle hpow

/-! ## Section 8: Three-Regime Burnside Tail Bound and Main Asymptotic Theorem -/

/-- Every `x : Nat` satisfies `x ≤ 2 ^ x`. -/
theorem nat_le_two_pow (x : Nat) : x ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
    omega

/-- Elementary polynomial-vs-exponential bound:
    for all `C d : Nat`, there exists `N` such that for all `n ≥ N`, `C * n ^ d ≤ 2 ^ n`. -/
theorem poly_le_two_pow (C d : Nat) : ∃ N : Nat, ∀ n : Nat, N ≤ n → C * n ^ d ≤ 2 ^ n := by
  cases d with
  | zero =>
    refine ⟨C, fun n hn => ?_⟩
    rw [Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (nat_le_two_pow C) (Nat.pow_le_pow_right (by omega) hn)
  | succ d' =>
    let d := d' + 1
    let k := 2 * d
    let B := C * k ^ d * 2 ^ d
    refine ⟨2 * B, fun n hn => ?_⟩
    have hn_le : n ≤ k * (n / k + 1) := by
      have hdiv := Nat.div_add_mod n k
      have hmod : n % k < k := Nat.mod_lt n (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hpow_step : n ^ d ≤ k ^ d * 2 ^ ((n / k + 1) * d) := by
      have h1 : n ≤ k * 2 ^ (n / k + 1) :=
        Nat.le_trans hn_le (Nat.mul_le_mul_left k (nat_le_two_pow (n / k + 1)))
      calc
        n ^ d ≤ (k * 2 ^ (n / k + 1)) ^ d := Nat.pow_le_pow_left h1 d
        _ = k ^ d * (2 ^ (n / k + 1)) ^ d := Nat.mul_pow k _ d
        _ = k ^ d * 2 ^ ((n / k + 1) * d) := by rw [← Nat.pow_mul]
    have hexp : (n / k + 1) * d ≤ n / 2 + d := by
      have h1 : 2 * ((n / k) * d) ≤ n := by
        have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
        have h3 : 2 * ((n / k) * d) = k * (n / k) := by
          dsimp [k]
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (n / (2 * d)), Nat.mul_assoc,
              Nat.mul_comm (n / (2 * d)) (2 * d)]
        omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow2 : n ^ d ≤ k ^ d * 2 ^ d * 2 ^ (n / 2) := by
      calc
        n ^ d ≤ k ^ d * 2 ^ ((n / k + 1) * d) := hpow_step
        _ ≤ k ^ d * 2 ^ (n / 2 + d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
        _ = k ^ d * (2 ^ (n / 2) * 2 ^ d) := by rw [Nat.pow_add 2 (n / 2) d]
        _ = k ^ d * 2 ^ d * 2 ^ (n / 2) := by
              rw [Nat.mul_comm (2 ^ (n / 2)) (2 ^ d), ← Nat.mul_assoc]
    have hB : B ≤ 2 ^ (n / 2) :=
      Nat.le_trans (by omega : B ≤ n / 2) (nat_le_two_pow (n / 2))
    calc
      C * n ^ d ≤ C * (k ^ d * 2 ^ d * 2 ^ (n / 2)) := Nat.mul_le_mul_left C hpow2
      _ = B * 2 ^ (n / 2) := by dsimp [B]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_le_mul_right _ hB
      _ = 2 ^ (n / 2 + n / 2) := (Nat.pow_add 2 (n / 2) (n / 2)).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)

/-- Variant for `2 ^ (n / 4)`: for all `C d : Nat`, `∃ N, ∀ n ≥ N, C * n ^ d ≤ 2 ^ (n / 4)`. -/
theorem poly_le_two_pow_quarter (C d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → C * n ^ d ≤ 2 ^ (n / 4) := by
  rcases poly_le_two_pow (C * 8 ^ d) d with ⟨M, hM⟩
  refine ⟨4 * M + 4, fun n hn => ?_⟩
  have hq : M ≤ n / 4 := by omega
  have h1 := hM (n / 4) hq
  have hn_le : n ≤ 8 * (n / 4) := by omega
  calc
    C * n ^ d ≤ C * (8 * (n / 4)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn_le d)
    _ = C * (8 ^ d * (n / 4) ^ d) := by rw [Nat.mul_pow]
    _ = C * 8 ^ d * (n / 4) ^ d := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2 ^ (n / 4) := h1

/-- Number of permutations `π ∈ allPerms n` with `(movPts π).length = m` is at most `n^(2*m)`. -/
theorem perms_with_moved_le (n m : Nat) :
    ((allPerms n).filter (fun π => decide ((movPts π).length = m))).length ≤ n ^ (2 * m) := by
  let dom := listProd (allFunList (finList n) m) (allFunList (finList n) m)
  have hdom_len : dom.length = n ^ (2 * m) := by
    rw [length_listProd, length_allFunList, length_finList, ← Nat.pow_add, Nat.two_mul]
  rw [← hdom_len]
  let mkPerm : (Fin m → Fin n) × (Fin m → Fin n) → (Fin n → Fin n) := fun p i =>
    match (finList m).find? (fun t => decide (p.1 t = i)) with
    | some t => p.2 t
    | none => i
  refine length_le_of_surj dom
    ((allPerms n).filter (fun π => decide ((movPts π).length = m)))
    mkPerm (nodup_filter _ (nodup_allPerms n)) ?_
  intro π hπ
  have hm : (movPts π).length = m := of_decide_eq_true (List.mem_filter.mp hπ).2
  let M := movPts π
  have hM_len : M.length = m := hm
  let idx : Fin m → Fin n := fun t => M.get ⟨t.val, hM_len.symm ▸ t.isLt⟩
  let img : Fin m → Fin n := fun t => π (idx t)
  refine ⟨(idx, img), mem_listProd.mpr ⟨mem_allFunList mem_finList idx,
    mem_allFunList mem_finList img⟩, ?_⟩
  funext i
  dsimp [mkPerm]
  cases hfind : (finList m).find? (fun t => decide (idx t = i)) with
  | some t =>
    have ht : idx t = i := of_decide_eq_true (List.find?_some (p := fun t => decide (idx t = i)) hfind)
    dsimp [img]; rw [ht]
  | none =>
    by_cases hfix : π i = i
    · exact hfix.symm
    · exfalso
      have hiM : i ∈ M := List.mem_filter.mpr ⟨mem_finList i, decide_eq_true hfix⟩
      have hex_j : ∃ j : Fin M.length, M.get j = i := by
        have hgen : ∀ (L : List (Fin n)), i ∈ L → ∃ j : Fin L.length, L.get j = i := by
          intro L
          induction L with
          | nil => intro h; cases h
          | cons a t ih =>
            intro h
            rcases List.mem_cons.mp h with rfl | ht
            · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
            · rcases ih ht with ⟨j, hj⟩; exact ⟨j.succ, hj⟩
        exact hgen M hiM
      rcases hex_j with ⟨j, hj⟩
      let t0 : Fin m := ⟨j.val, hM_len ▸ j.isLt⟩
      have hidx_t0 : idx t0 = i := by dsimp [idx, t0]; exact hj
      have hnone := List.find?_eq_none.mp hfind t0 (mem_finList t0)
      exact hnone (decide_eq_true hidx_t0)

/-- Number of `lam ∈ allFunList (fUnits K) n` with at most `s` non-1 entries is at most `(n * q)^s`. -/
theorem units_with_nonOne_le (K : Type) [FinField K] (n s : Nat) (hn : 1 ≤ n) :
    ((allFunList (fUnits K) n).filter (fun lam =>
      decide (((finList n).filter (fun i => decide (lam i ≠ fOne))).length ≤ s))).length ≤
    (n * fCard K) ^ s := by
  let dom := listProd (allFunList (finList n) s) (allFunList (FinField.elems (K := K)) s)
  have hdom_len : dom.length = (n * fCard K) ^ s := by
    rw [length_listProd, length_allFunList, length_allFunList, length_finList, ← Nat.mul_pow]
  rw [← hdom_len]
  let mkLam : (Fin s → Fin n) × (Fin s → K) → (Fin n → K) := fun p i =>
    match (finList s).find? (fun t => decide (p.1 t = i)) with
    | some t => p.2 t
    | none => fOne
  refine length_le_of_surj dom
    ((allFunList (fUnits K) n).filter (fun lam =>
      decide (((finList n).filter (fun i => decide (lam i ≠ fOne))).length ≤ s)))
    mkLam (nodup_filter _ (nodup_allFunList nodup_fUnits n)) ?_
  intro lam hlam
  have hle : ((finList n).filter (fun i => decide (lam i ≠ fOne))).length ≤ s :=
    of_decide_eq_true (List.mem_filter.mp hlam).2
  let S := (finList n).filter (fun i => decide (lam i ≠ fOne))
  let i0 : Fin n := ⟨0, by omega⟩
  let idx : Fin s → Fin n := fun t =>
    if h : t.val < S.length then S.get ⟨t.val, h⟩ else i0
  let vals : Fin s → K := fun t => lam (idx t)
  refine ⟨(idx, vals), mem_listProd.mpr ⟨mem_allFunList mem_finList idx,
    mem_allFunList FinField.elems_complete vals⟩, ?_⟩
  funext i
  dsimp [mkLam]
  cases hfind : (finList s).find? (fun t => decide (idx t = i)) with
  | some t =>
    have ht : idx t = i := of_decide_eq_true (List.find?_some (p := fun t => decide (idx t = i)) hfind)
    dsimp [vals]; rw [ht]
  | none =>
    by_cases h1 : lam i = fOne
    · exact h1.symm
    · exfalso
      have hiS : i ∈ S := List.mem_filter.mpr ⟨mem_finList i, decide_eq_true h1⟩
      have hex_j : ∃ j : Fin S.length, S.get j = i := by
        have hgen : ∀ (L : List (Fin n)), i ∈ L → ∃ j : Fin L.length, L.get j = i := by
          intro L
          induction L with
          | nil => intro h; cases h
          | cons a t ih =>
            intro h
            rcases List.mem_cons.mp h with rfl | ht
            · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
            · rcases ih ht with ⟨j, hj⟩; exact ⟨j.succ, hj⟩
        exact hgen S hiS
      rcases hex_j with ⟨j, hj⟩
      let t0 : Fin s := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩
      have hidx_t0 : idx t0 = i := by
        dsimp [idx, t0]
        simp only [j.isLt, ↓reduceDIte]
        exact hj
      have hnone := List.find?_eq_none.mp hfind t0 (mem_finList t0)
      exact hnone (decide_eq_true hidx_t0)

/-- Number of `g ∈ allMonGrp K n` with `(movPts g.1).length = m` and `nonOneOnFix g = k`
    is at most `(n * n * n * q)^(m + k)`. -/
theorem monGrp_bucket_le (K : Type) [FinField K] (n m k : Nat) (hn : 1 ≤ n) :
    ((allMonGrp K n).filter (fun g =>
      decide ((movPts g.1).length = m ∧ nonOneOnFix g = k))).length ≤
    (n * n * n * fCard K) ^ (m + k) := by
  let P_m := (allPerms n).filter (fun π => decide ((movPts π).length = m))
  let U_mk := (allFunList (fUnits K) n).filter (fun lam =>
    decide (((finList n).filter (fun i => decide (lam i ≠ fOne))).length ≤ m + k))
  have hsub : ∀ g ∈ (allMonGrp K n).filter (fun g =>
      decide ((movPts g.1).length = m ∧ nonOneOnFix g = k)), g ∈ listProd P_m U_mk := by
    intro g hg
    have hg_mem := (List.mem_filter.mp hg).1
    have hg_mk := of_decide_eq_true (List.mem_filter.mp hg).2
    have hπ : g.1 ∈ allPerms n := (mem_listProd.mp hg_mem).1
    have hlam : g.2 ∈ allFunList (fUnits K) n := (mem_listProd.mp hg_mem).2
    refine mem_listProd.mpr ⟨List.mem_filter.mpr ⟨hπ, decide_eq_true hg_mk.1⟩,
      List.mem_filter.mpr ⟨hlam, decide_eq_true ?_⟩⟩
    -- Non-1 entries of g.2 on Fin n split into movPts g.1 (<= m) and fixPts g.1 (= k)!
    have hsplit : ((finList n).filter (fun i => decide (g.2 i ≠ fOne))).length ≤
        (movPts g.1).length + nonOneOnFix g := by
      have hmono : ((finList n).filter (fun i => decide (g.2 i ≠ fOne))).length ≤
          ((finList n).filter (fun i => decide (g.1 i ≠ i) || decide (g.1 i = i ∧ g.2 i ≠ fOne))).length := by
        apply length_filter_mono
        intro i _ hne
        by_cases hfix : g.1 i = i
        · simp [hfix, of_decide_eq_true hne]
        · simp [hfix]
      have hor := length_filter_or_le (fun i : Fin n => decide (g.1 i ≠ i))
        (fun i : Fin n => decide (g.1 i = i ∧ g.2 i ≠ fOne)) (finList n)
      have hfix_non1 : ((finList n).filter (fun i => decide (g.1 i = i ∧ g.2 i ≠ fOne))).length =
          nonOneOnFix g := by
        apply length_eq_of_nodup_equiv (nodup_filter _ (nodup_finList n))
          (nodup_filter _ (nodup_filter _ (nodup_finList n)))
        intro i
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
      exact Nat.le_trans hmono (by rw [← hfix_non1]; exact hor)
    omega
  have hle := length_le_of_nodup_sub (nodup_filter _ (nodup_allMonGrp K n)) hsub
  rw [length_listProd] at hle
  have hP := perms_with_moved_le n m
  have hU := units_with_nonOne_le K n (m + k) hn
  have hpow1 : n ^ (2 * m) ≤ (n * n) ^ (m + k) := by
    rw [← Nat.pow_two, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right hn (by omega)
  calc
    ((allMonGrp K n).filter (fun g => decide ((movPts g.1).length = m ∧ nonOneOnFix g = k))).length
      ≤ P_m.length * U_mk.length := hle
    _ ≤ n ^ (2 * m) * (n * fCard K) ^ (m + k) := Nat.mul_le_mul hP hU
    _ ≤ (n * n) ^ (m + k) * (n * fCard K) ^ (m + k) := Nat.mul_le_mul_right _ hpow1
    _ = (n * n * (n * fCard K)) ^ (m + k) := (Nat.mul_pow _ _ _).symm
    _ = (n * n * n * fCard K) ^ (m + k) := by rw [Nat.mul_assoc (n * n) n (fCard K)]

/-- Burnside tail bound: for any `epsNum, epsDen > 0`, there exists `N` such that for all `n ≥ N`,
    `epsDen * ∑_{g ∈ G_n \ {1}} fixCount g ≤ epsNum * q^(n*n)`. -/
theorem burnside_tail_bound (K : Type) [FinField K] (epsNum epsDen : Nat)
    (hNum : 0 < epsNum) (hDen : 0 < epsDen) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      epsDen * listSum (((allMonGrp K n).filter (fun g => decProp (g ≠ monId n))).map
        (fixCount (K := K) (n := n))) ≤
      epsNum * fCard K ^ (n * n) := by
  let q := fCard K
  have hq2 : 2 ≤ q := fCard_ge_two (K := K)
  -- Pick N1 so that for all n ≥ N1:
  -- (a) n^3 * q ≤ 2^(n/4) ≤ q^(n/4)
  -- (b) 2 * epsDen * (n + 1)^2 * (n^3 * q) ≤ 2^(n/4) ≤ q^(n/4)
  -- (c) 2 * epsDen * (n * q) ≤ 2^(n/4) ≤ q^(n/4) (for m > n/2 regime!)
  rcases poly_le_two_pow_quarter (2 * epsDen * 4 * q) 5 with ⟨N1, hN1⟩
  refine ⟨max N1 8, fun n hn => ?_⟩
  have hnN1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn8 : 8 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hq_pow : ∀ a : Nat, 2 ^ a ≤ q ^ a := fun a => Nat.pow_le_pow_left hq2 a
  have hbase : 2 * epsDen * 4 * q * n ^ 5 ≤ q ^ (n / 4) :=
    Nat.le_trans (hN1 n hnN1) (hq_pow (n / 4))
  have hsmall1 : n * n * n * q ≤ q ^ (n / 4) := by
    have h1 : n * n * n * q ≤ 2 * epsDen * 4 * q * n ^ 5 := by
      have hnp : n * n * n ≤ n ^ 5 := by
        have h3 : n * n * n = n ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
        rw [h3]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : n * n * n * q ≤ q * n ^ 5 := by
        rw [Nat.mul_comm q (n ^ 5)]
        exact Nat.mul_le_mul_right q hnp
      have h2 : 1 ≤ 2 * epsDen * 4 := by omega
      have h3 : 1 * (q * n ^ 5) ≤ (2 * epsDen * 4) * (q * n ^ 5) := Nat.mul_le_mul_right _ h2
      rw [Nat.one_mul, ← Nat.mul_assoc] at h3
      exact Nat.le_trans hmul h3
    exact Nat.le_trans h1 hbase
  -- Split G_n \ {1} into Low (movPts <= n/2) and High (movPts > n/2)
  let nonId := (allMonGrp K n).filter (fun g => decProp (g ≠ monId n))
  let lowG := nonId.filter (fun g => decide ((movPts g.1).length ≤ n / 2))
  let highG := nonId.filter (fun g => !decide ((movPts g.1).length ≤ n / 2))
  have hsplit_sum : listSum (nonId.map (fixCount (K := K) (n := n))) =
      listSum (lowG.map (fixCount (K := K) (n := n))) +
      listSum (highG.map (fixCount (K := K) (n := n))) := by
    have hgen : ∀ (l : List (MonEl K n)) (p : MonEl K n → Bool),
        listSum (l.map (fixCount (K := K) (n := n))) =
        listSum ((l.filter p).map (fixCount (K := K) (n := n))) +
        listSum ((l.filter (fun x => !p x)).map (fixCount (K := K) (n := n))) := by
      intro l p
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, listSum_cons, List.filter_cons]
        cases p a <;> simp <;> omega
    exact hgen nonId _
  -- Part A: High regime (m > n / 2)
  -- For every g ∈ highG, fixCount g * q^(n * (n / 4)) ≤ q^(n * n)!
  have hhigh_each : ∀ g ∈ highG, fixCount g * q ^ (n * (n / 4)) ≤ q ^ (n * n) := by
    intro g hg
    have hg_nonId : g ∈ nonId := (List.mem_filter.mp hg).1
    have hg_mem : g ∈ allMonGrp K n := (List.mem_filter.mp hg_nonId).1
    have hgt : n / 2 < (movPts g.1).length := by
      have hnot := (List.mem_filter.mp hg).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
      omega
    have hf_le : (fixPts g.1).length ≤ n / 2 := by
      have := fixPts_add_movPts g.1; omega
    have hfix := fixCount_le g hg_mem
    have hallow := allowedFix_le g
    -- allowedFix g + (n*n - f*f)/2 + n*(n/4) ≤ n*n!
    -- Since f ≤ n/2, 4 * f^2 ≤ n^2, so (n^2 - f^2) ≥ 3 n^2 / 4,
    -- hence f^2 + (n^2 - f^2)/2 + n*(n/4) ≤ n^2!
    have hexp_ok : allowedFix g + (n * n - (fixPts g.1).length * (fixPts g.1).length) / 2 +
        n * (n / 4) ≤ n * n := by
      let f := (fixPts g.1).length
      have hf2 : 4 * (f * f) ≤ n * n := by
        have h2f : 2 * f ≤ n := by omega
        have hsq : (2 * f) * (2 * f) ≤ n * n := Nat.mul_le_mul h2f h2f
        have heq : (2 * f) * (2 * f) = 4 * (f * f) := by
          rw [Nat.mul_assoc 2 f, ← Nat.mul_assoc f 2 f, Nat.mul_comm f 2,
              Nat.mul_assoc 2 f f, ← Nat.mul_assoc 2 2]
        omega
      have hq4 : 4 * (n * (n / 4)) ≤ n * n := by
        have h4 : 4 * (n / 4) ≤ n := by omega
        calc
          4 * (n * (n / 4)) = n * (4 * (n / 4)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 4 n, Nat.mul_assoc]
          _ ≤ n * n := Nat.mul_le_mul_left n h4
      have hff : f * f ≤ n * n := by omega
      change allowedFix g + (n * n - f * f) / 2 + n * (n / 4) ≤ n * n
      have hallow_f : allowedFix g ≤ f * f := hallow
      omega
    calc
      fixCount g * q ^ (n * (n / 4))
        ≤ q ^ (allowedFix g + (n * n - (fixPts g.1).length * (fixPts g.1).length) / 2) *
          q ^ (n * (n / 4)) := Nat.mul_le_mul_right _ hfix
      _ = q ^ (allowedFix g + (n * n - (fixPts g.1).length * (fixPts g.1).length) / 2 +
          n * (n / 4)) := (Nat.pow_add q _ _).symm
      _ ≤ q ^ (n * n) := Nat.pow_le_pow_right (by omega) hexp_ok
  have hhigh_bound : 2 * epsDen * listSum (highG.map (fixCount (K := K) (n := n))) ≤ q ^ (n * n) := by
    have hmul_sum : listSum (highG.map (fixCount (K := K) (n := n))) * q ^ (n * (n / 4)) ≤
        highG.length * q ^ (n * n) := by
      rw [← listSum_map_mul_right, ← listSum_map_const highG (q ^ (n * n))]
      exact listSum_map_le highG _ _ hhigh_each
    have hlen_le : highG.length ≤ (n * q) ^ n := by
      have h1 : highG.length ≤ (allMonGrp K n).length :=
        Nat.le_trans (length_filter_le _ _) (length_filter_le _ _)
      rw [length_allMonGrp] at h1
      have h2 : natFact n * (q - 1) ^ n ≤ n ^ n * q ^ n :=
        Nat.mul_le_mul (natFact_le_pow n) (Nat.pow_le_pow_left (by omega) n)
      rw [← Nat.mul_pow] at h2
      exact Nat.le_trans h1 h2
    -- Show 2 * epsDen * (n * q)^n ≤ q^(n * (n / 4))!
    have hbeat : 2 * epsDen * (n * q) ^ n ≤ q ^ (n * (n / 4)) := by
      have h1 : 2 * epsDen * (n * q) ≤ q ^ (n / 4) := by
        have hle : 2 * epsDen * (n * q) ≤ 2 * epsDen * 4 * q * n ^ 5 := by
          have hn1 : n ≤ n ^ 5 := by
            calc n = n ^ 1 := (Nat.pow_one n).symm
              _ ≤ n ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : n * q ≤ 4 * q * n ^ 5 := by
            have hstep : 1 * (q * n) ≤ 4 * (q * n ^ 5) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left q hn1)
            rw [Nat.one_mul, Nat.mul_comm q n, ← Nat.mul_assoc] at hstep
            exact hstep
          have h3 := Nat.mul_le_mul_left (2 * epsDen) h2
          rw [← Nat.mul_assoc (2 * epsDen) (4 * q) (n ^ 5), ← Nat.mul_assoc (2 * epsDen) 4 q] at h3
          exact h3
        exact Nat.le_trans hle hbase
      have h2 : n * q ≤ q ^ (n / 4) := Nat.le_trans (by
        have : 1 * (n * q) ≤ (2 * epsDen) * (n * q) := Nat.mul_le_mul_right _ (by omega)
        omega) h1
      have hn1 : 1 ≤ n := by omega
      calc
        2 * epsDen * (n * q) ^ n
          = 2 * epsDen * ((n * q) * (n * q) ^ (n - 1)) := by
              have hpow_n : (n * q) ^ n = (n * q) * (n * q) ^ (n - 1) := by
                have hsub : n = (n - 1) + 1 := by omega
                have h1 := Nat.pow_succ (n * q) (n - 1)
                change (n * q) ^ ((n - 1) + 1) = (n * q) ^ (n - 1) * (n * q) at h1
                rw [← hsub, Nat.mul_comm ((n * q) ^ (n - 1)) (n * q)] at h1
                exact h1
              rw [hpow_n]
        _ = (2 * epsDen * (n * q)) * (n * q) ^ (n - 1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ q ^ (n / 4) * (q ^ (n / 4)) ^ (n - 1) :=
              Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 (n - 1))
        _ = q ^ (n / 4) * q ^ ((n / 4) * (n - 1)) := by rw [← Nat.pow_mul]
        _ = q ^ (n / 4 + (n / 4) * (n - 1)) := (Nat.pow_add q _ _).symm
        _ = q ^ (n * (n / 4)) := by
              have hsum : n / 4 + (n / 4) * (n - 1) = n * (n / 4) := by
                calc
                  n / 4 + (n / 4) * (n - 1) = (n / 4) * 1 + (n / 4) * (n - 1) := by rw [Nat.mul_one]
                  _ = (n / 4) * (1 + (n - 1)) := (Nat.mul_add _ _ _).symm
                  _ = (n / 4) * n := by rw [Nat.add_comm 1 (n - 1), Nat.sub_add_cancel hn1]
                  _ = n * (n / 4) := Nat.mul_comm _ _
              rw [hsum]
    have hq_pos : 0 < q ^ (n * (n / 4)) := Nat.pow_pos (by omega)
    have hmul2 : (2 * epsDen * listSum (highG.map (fixCount (K := K) (n := n)))) * q ^ (n * (n / 4)) ≤
        q ^ (n * n) * q ^ (n * (n / 4)) := by
      calc
        (2 * epsDen * listSum (highG.map (fixCount (K := K) (n := n)))) * q ^ (n * (n / 4))
          = 2 * epsDen * (listSum (highG.map (fixCount (K := K) (n := n))) * q ^ (n * (n / 4))) :=
              Nat.mul_assoc _ _ _
        _ ≤ 2 * epsDen * (highG.length * q ^ (n * n)) := Nat.mul_le_mul_left _ hmul_sum
        _ = (2 * epsDen * highG.length) * q ^ (n * n) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 * epsDen * (n * q) ^ n) * q ^ (n * n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen_le)
        _ ≤ q ^ (n * (n / 4)) * q ^ (n * n) := Nat.mul_le_mul_right _ hbeat
        _ = q ^ (n * n) * q ^ (n * (n / 4)) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul2 hq_pos
  -- Part B: Low regime (m ≤ n / 2, m + k ≥ 1)
  -- For every g ∈ lowG with (movPts g.1).length = m and nonOneOnFix g = k:
  -- 1) m + k ≥ 1 (since g ≠ monId n!)
  -- 2) fixCount g * q^((m + k) * (n / 4)) ≤ q^(n * n)!
  have hlow_each : ∀ g ∈ lowG,
      1 ≤ (movPts g.1).length + nonOneOnFix g ∧
      fixCount g * q ^ (((movPts g.1).length + nonOneOnFix g) * (n / 4)) ≤ q ^ (n * n) := by
    intro g hg
    have hg_nonId : g ∈ nonId := (List.mem_filter.mp hg).1
    have hg_mem : g ∈ allMonGrp K n := (List.mem_filter.mp hg_nonId).1
    have hg_ne : g ≠ monId n := decProp_eq_true.mp (List.mem_filter.mp hg_nonId).2
    have hm_le : (movPts g.1).length ≤ n / 2 := of_decide_eq_true (List.mem_filter.mp hg).2
    let m := (movPts g.1).length
    let f := (fixPts g.1).length
    let k := nonOneOnFix g
    have hfm : f + m = n := fixPts_add_movPts g.1
    have hmk_pos : 1 ≤ m + k := by
      refine Classical.byContradiction (fun h0 => ?_)
      have hm0 : m = 0 := by omega
      have hk0 : k = 0 := by omega
      apply hg_ne
      apply Prod.ext
      · funext i
        refine Classical.byContradiction (fun hne => ?_)
        have him : i ∈ movPts g.1 := List.mem_filter.mpr ⟨mem_finList i, decide_eq_true hne⟩
        have h1 : 1 ≤ m := length_le_of_nodup_sub (by simp : ([i] : List (Fin n)).Nodup)
          (fun x hx => by simp at hx; subst hx; exact him)
        omega
      · funext i
        refine Classical.byContradiction (fun hne => ?_)
        have hfix : g.1 i = i := Classical.byContradiction (fun hne' => by
          have him : i ∈ movPts g.1 := List.mem_filter.mpr ⟨mem_finList i, decide_eq_true hne'⟩
          have h1 : 1 ≤ m := length_le_of_nodup_sub (by simp : ([i] : List (Fin n)).Nodup)
            (fun x hx => by simp at hx; subst hx; exact him)
          omega)
        have hik : i ∈ (fixPts g.1).filter (fun j => decide (g.2 j ≠ fOne)) :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_finList i, decide_eq_true hfix⟩, decide_eq_true hne⟩
        have h1 : 1 ≤ k := length_le_of_nodup_sub (by simp : ([i] : List (Fin n)).Nodup)
          (fun x hx => by simp at hx; subst hx; exact hik)
        omega
    refine ⟨hmk_pos, ?_⟩
    have hfix := fixCount_le g hg_mem
    have hfz := forcedZeroFix_ge g hg_mem
    have hall_le := allowedFix_le g
    -- Need: allowedFix g + (n*n - f*f)/2 + (m + k) * (n / 4) ≤ n * n!
    -- Check:
    -- (1) forcedZeroFix g = f*f - allowedFix g ≥ (f * k) / 2 ≥ k * (n / 4) (since f ≥ n/2 => f ≥ 2*(n/4)!)
    -- (2) (n*n - f*f) - (n*n - f*f)/2 = (n*n - f*f + 1)/2 ≥ m * (n / 2) ≥ m * (n / 4)!
    -- Together: allowedFix g + (n*n - f*f)/2 + m*(n/4) + k*(n/4)
    --   = f*f - forcedZeroFix g + (n*n - f*f)/2 + m*(n/4) + k*(n/4) ≤ n*n!
    have hexp_ok : allowedFix g + (n * n - f * f) / 2 + (m + k) * (n / 4) ≤ n * n := by
      have hf_ge : 2 * (n / 4) ≤ f := by omega
      have hkf : 2 * (k * (n / 4)) ≤ f * k := by
        calc
          2 * (k * (n / 4)) = k * (2 * (n / 4)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 k, Nat.mul_assoc]
          _ ≤ k * f := Nat.mul_le_mul_left k hf_ge
          _ = f * k := Nat.mul_comm k f
      have hk_fz : k * (n / 4) ≤ f * f - allowedFix g := by
        change f * k ≤ 2 * (f * f - allowedFix g) at hfz
        omega
      have hff : f * f ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      have hoff_ge : 2 * (m * (n / 4)) ≤ n * n - f * f := by
        -- n*n - f*f = m * (n + f) ≥ m * n ≥ 2 * (m * (n / 4))!
        have hdiff : n * n - f * f = m * (n + f) := by
          have h1 : n * n = f * f + m * (n + f) := by
            have hn_eq : n = f + m := hfm.symm
            calc
              n * n = (f + m) * (f + m) := by rw [← hn_eq]
              _ = f * f + f * m + m * (f + m) := by rw [Nat.add_mul, Nat.mul_add]
              _ = f * f + m * f + m * n := by rw [Nat.mul_comm f m, ← hn_eq]
              _ = f * f + m * (n + f) := by rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_comm f n]
          omega
        rw [hdiff]
        have hnf : 2 * (n / 4) ≤ n + f := by omega
        calc
          2 * (m * (n / 4)) = m * (2 * (n / 4)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc]
          _ ≤ m * (n + f) := Nat.mul_le_mul_left m hnf
      have hall_f : allowedFix g ≤ f * f := hall_le
      rw [Nat.add_mul]
      omega
    calc
      fixCount g * q ^ ((m + k) * (n / 4))
        ≤ q ^ (allowedFix g + (n * n - f * f) / 2) * q ^ ((m + k) * (n / 4)) :=
            Nat.mul_le_mul_right _ hfix
      _ = q ^ (allowedFix g + (n * n - f * f) / 2 + (m + k) * (n / 4)) := (Nat.pow_add q _ _).symm
      _ ≤ q ^ (n * n) := Nat.pow_le_pow_right (by omega) hexp_ok
  -- Partition lowG by bucket (m, k) ∈ Fin (n + 1) × Fin (n + 1) with 1 ≤ m + k!
  have hlow_bound : 2 * epsDen * listSum (lowG.map (fixCount (K := K) (n := n))) ≤ q ^ (n * n) := by
    let pairs := listProd (finList (n + 1)) (finList (n + 1))
    let bucket : Fin (n + 1) × Fin (n + 1) → List (MonEl K n) := fun mk =>
      lowG.filter (fun g => decide ((movPts g.1).length = mk.1.val ∧ nonOneOnFix g = mk.2.val))
    -- Each g ∈ lowG falls into a unique bucket (m, k)
    have hsum_buckets : listSum (lowG.map (fixCount (K := K) (n := n))) =
        listSum (pairs.map (fun mk => listSum ((bucket mk).map (fixCount (K := K) (n := n))))) := by
      have hrew : ∀ mk,
          listSum ((bucket mk).map (fixCount (K := K) (n := n))) =
          listSum (lowG.map (fun g =>
            if decide ((movPts g.1).length = mk.1.val ∧ nonOneOnFix g = mk.2.val) then fixCount g else 0)) := by
        intro mk
        have hgen : ∀ (l : List (MonEl K n)) (p : MonEl K n → Bool),
            listSum ((l.filter p).map (fixCount (K := K) (n := n))) =
            listSum (l.map (fun g => if p g then fixCount g else 0)) := by
          intro l p
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.filter_cons, List.map_cons, listSum_cons]
            cases p a <;> simp [ih]
        exact hgen lowG _
      have h1 : listSum (pairs.map (fun mk => listSum ((bucket mk).map (fixCount (K := K) (n := n))))) =
          listSum (lowG.map (fun g =>
            listSum (pairs.map (fun mk =>
              if decide ((movPts g.1).length = mk.1.val ∧ nonOneOnFix g = mk.2.val) then fixCount g else 0)))) := by
        rw [← listSum_swap]
        congr 1; apply List.map_congr_left; intro mk _; exact hrew mk
      rw [h1]
      congr 1; apply List.map_congr_left
      intro g _
      let m := (movPts g.1).length
      let k := nonOneOnFix g
      have hm_lt : m < n + 1 := by have := fixPts_add_movPts g.1; omega
      have hk_lt : k < n + 1 := by
        have h1' : k ≤ (fixPts g.1).length := length_filter_le _ _
        have h2' := fixPts_add_movPts g.1; omega
      let target : Fin (n + 1) × Fin (n + 1) := (⟨m, hm_lt⟩, ⟨k, hk_lt⟩)
      have hsingle : ∀ (l : List (Fin (n + 1) × Fin (n + 1))), l.Nodup → target ∈ l →
          listSum (l.map (fun mk =>
            if decide (m = mk.1.val ∧ k = mk.2.val) then fixCount g else 0)) = fixCount g := by
        intro l
        induction l with
        | nil => intro _ hm; cases hm
        | cons a t ih =>
          intro hnd hm
          have ha_not : a ∉ t := (List.nodup_cons.mp hnd).1
          have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
          simp only [List.map_cons, listSum_cons]
          by_cases hat : a = target
          · subst hat
            simp only [target, and_self, decide_true, ↓reduceIte]
            have hrest0 : listSum (t.map (fun mk =>
                if decide (m = mk.1.val ∧ k = mk.2.val) then fixCount g else 0)) = 0 := by
              have hall0 : ∀ mk ∈ t, (if decide (m = mk.1.val ∧ k = mk.2.val) then fixCount g else 0) = 0 := by
                intro mk hmk
                have hne : ¬ (m = mk.1.val ∧ k = mk.2.val) := by
                  rintro ⟨h1'', h2''⟩
                  apply ha_not
                  have heq : target = mk := Prod.ext (Fin.ext h1'') (Fin.ext h2'')
                  rw [heq]; exact hmk
                simp [hne]
              rw [List.map_congr_left hall0, listSum_map_const]; omega
            omega
          · have hne : ¬ (m = a.1.val ∧ k = a.2.val) := by
              rintro ⟨h1'', h2''⟩
              exact hat (Prod.ext (Fin.ext h1''.symm) (Fin.ext h2''.symm))
            simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rcases List.mem_cons.mp hm with rfl | hmt
            · exact absurd rfl hat
            · exact ih ht_nd hmt
      exact (hsingle pairs (nodup_listProd (nodup_finList (n + 1)) (nodup_finList (n + 1)))
        (mem_listProd.mpr ⟨mem_finList _, mem_finList _⟩)).symm
    -- Bound each bucket mk: bucket_sum * q^(n/4) ≤ (n^3 * q) * q^(n*n)!
    have hbucket_bound : ∀ mk ∈ pairs,
        listSum ((bucket mk).map (fixCount (K := K) (n := n))) * q ^ (n / 4) ≤
        (n * n * n * q) * q ^ (n * n) := by
      intro mk _
      let m := mk.1.val
      let k := mk.2.val
      cases hmk : m + k with
      | zero =>
        -- bucket mk is empty because every g ∈ lowG has 1 ≤ m + k!
        have hemp : bucket mk = [] := by
          have hall : ∀ g ∈ lowG, decide ((movPts g.1).length = m ∧ nonOneOnFix g = k) = false := by
            intro g hg
            refine decide_eq_false (fun ⟨h1, h2⟩ => ?_)
            have hpos := (hlow_each g hg).1
            omega
          have hgen : ∀ (l : List (MonEl K n)),
              (∀ g ∈ l, decide ((movPts g.1).length = m ∧ nonOneOnFix g = k) = false) →
              l.filter (fun g => decide ((movPts g.1).length = m ∧ nonOneOnFix g = k)) = [] := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a t ih =>
              intro h
              simp only [List.filter_cons, h a (List.Mem.head t)]
              exact ih (fun g hg => h g (List.Mem.tail a hg))
          exact hgen lowG hall
        rw [hemp]; simp
      | succ t =>
        -- m + k = t + 1 ≥ 1!
        -- Every g ∈ bucket mk satisfies fixCount g * q^((t+1) * (n/4)) ≤ q^(n*n)
        have hlen : (bucket mk).length ≤ (n * n * n * q) ^ (t + 1) := by
          have hsub : ∀ g ∈ bucket mk, g ∈ (allMonGrp K n).filter (fun g =>
              decide ((movPts g.1).length = m ∧ nonOneOnFix g = k)) := by
            intro g hg
            have hg1 := (List.mem_filter.mp hg).1
            have hg2 := (List.mem_filter.mp hg).2
            have hg_mem := (List.mem_filter.mp (List.mem_filter.mp hg1).1).1
            exact List.mem_filter.mpr ⟨hg_mem, hg2⟩
          have hle := length_le_of_nodup_sub (nodup_filter _ (nodup_filter _ (nodup_filter _ (nodup_allMonGrp K n)))) hsub
          have hbuck := monGrp_bucket_le K n m k (by omega)
          rw [hmk] at hbuck
          exact Nat.le_trans hle hbuck
        have hsum_mul : listSum ((bucket mk).map (fixCount (K := K) (n := n))) * q ^ ((t + 1) * (n / 4)) ≤
            (bucket mk).length * q ^ (n * n) := by
          rw [← listSum_map_mul_right, ← listSum_map_const (bucket mk) (q ^ (n * n))]
          apply listSum_map_le
          intro g hg
          have hg_low := (List.mem_filter.mp hg).1
          have hg_mk := of_decide_eq_true (List.mem_filter.mp hg).2
          have h := (hlow_each g hg_low).2
          rw [hg_mk.1, hg_mk.2, hmk] at h
          exact h
        have ht_le : (n * n * n * q) ^ t ≤ q ^ (t * (n / 4)) := by
          rw [Nat.mul_comm t (n / 4), Nat.pow_mul]
          exact Nat.pow_le_pow_left hsmall1 t
        have hq_pos : 0 < q ^ (t * (n / 4)) := Nat.pow_pos (by omega)
        have hstep : (listSum ((bucket mk).map (fixCount (K := K) (n := n))) * q ^ (n / 4)) * q ^ (t * (n / 4)) ≤
            ((n * n * n * q) * q ^ (n * n)) * q ^ (t * (n / 4)) := by
          calc
            (listSum ((bucket mk).map (fixCount (K := K) (n := n))) * q ^ (n / 4)) * q ^ (t * (n / 4))
              = listSum ((bucket mk).map (fixCount (K := K) (n := n))) * (q ^ (n / 4) * q ^ (t * (n / 4))) :=
                  Nat.mul_assoc _ _ _
            _ = listSum ((bucket mk).map (fixCount (K := K) (n := n))) * q ^ ((t + 1) * (n / 4)) := by
                  rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
            _ ≤ (bucket mk).length * q ^ (n * n) := hsum_mul
            _ ≤ (n * n * n * q) ^ (t + 1) * q ^ (n * n) := Nat.mul_le_mul_right _ hlen
            _ = ((n * n * n * q) * (n * n * n * q) ^ t) * q ^ (n * n) := by
                  rw [Nat.pow_succ, Nat.mul_comm ((n * n * n * q) ^ t) (n * n * n * q)]
            _ = ((n * n * n * q) * q ^ (n * n)) * (n * n * n * q) ^ t := by
                  rw [Nat.mul_assoc, Nat.mul_comm ((n * n * n * q) ^ t) (q ^ (n * n)), ← Nat.mul_assoc]
            _ ≤ ((n * n * n * q) * q ^ (n * n)) * q ^ (t * (n / 4)) := Nat.mul_le_mul_left _ ht_le
        exact Nat.le_of_mul_le_mul_right hstep hq_pos
    -- Sum hbucket_bound over all (n + 1)^2 pairs!
    have htotal : listSum (lowG.map (fixCount (K := K) (n := n))) * q ^ (n / 4) ≤
        ((n + 1) * (n + 1)) * (n * n * n * q) * q ^ (n * n) := by
      rw [hsum_buckets, ← listSum_map_mul_right]
      calc
        listSum (pairs.map (fun mk => listSum ((bucket mk).map (fixCount (K := K) (n := n))) * q ^ (n / 4)))
          ≤ listSum (pairs.map (fun _ => (n * n * n * q) * q ^ (n * n))) :=
              listSum_map_le pairs _ _ hbucket_bound
        _ = pairs.length * ((n * n * n * q) * q ^ (n * n)) := listSum_map_const _ _
        _ = ((n + 1) * (n + 1)) * (n * n * n * q) * q ^ (n * n) := by
              rw [length_listProd, length_finList, ← Nat.mul_assoc]
    -- Show 2 * epsDen * (n + 1)^2 * (n^3 * q) ≤ q^(n/4) from hbase!
    have hcoeff : 2 * epsDen * ((n + 1) * (n + 1) * (n * n * n * q)) ≤ q ^ (n / 4) := by
      have hn1_le : n + 1 ≤ 2 * n := by omega
      have hsq : (n + 1) * (n + 1) ≤ 4 * (n * n) := by
        have h1 := Nat.mul_le_mul hn1_le hn1_le
        have h2 : (2 * n) * (2 * n) = 4 * (n * n) := by
          rw [Nat.mul_assoc 2 n, ← Nat.mul_assoc n 2 n, Nat.mul_comm n 2,
              Nat.mul_assoc 2 n n, ← Nat.mul_assoc 2 2]
        omega
      have hprod : (n + 1) * (n + 1) * (n * n * n * q) ≤ 4 * q * n ^ 5 := by
        have h5 : n * n * (n * n * n) = n ^ 5 := by
          simp [Nat.pow_succ, Nat.mul_assoc]
        calc
          (n + 1) * (n + 1) * (n * n * n * q)
            ≤ 4 * (n * n) * (n * n * n * q) := Nat.mul_le_mul_right _ hsq
          _ = 4 * q * (n * n * (n * n * n)) := by
                rw [Nat.mul_assoc 4 (n * n), ← Nat.mul_assoc (n * n) (n * n * n) q,
                    Nat.mul_comm (n * n * (n * n * n)) q, ← Nat.mul_assoc 4 q]
          _ = 4 * q * n ^ 5 := by rw [h5]
      have hmul := Nat.mul_le_mul_left (2 * epsDen) hprod
      rw [← Nat.mul_assoc (2 * epsDen) (4 * q) (n ^ 5), ← Nat.mul_assoc (2 * epsDen) 4 q] at hmul
      exact Nat.le_trans hmul hbase
    have hq_pos : 0 < q ^ (n / 4) := Nat.pow_pos (by omega)
    have hstep : (2 * epsDen * listSum (lowG.map (fixCount (K := K) (n := n)))) * q ^ (n / 4) ≤
        q ^ (n * n) * q ^ (n / 4) := by
      calc
        (2 * epsDen * listSum (lowG.map (fixCount (K := K) (n := n)))) * q ^ (n / 4)
          = 2 * epsDen * (listSum (lowG.map (fixCount (K := K) (n := n))) * q ^ (n / 4)) :=
              Nat.mul_assoc _ _ _
        _ ≤ 2 * epsDen * (((n + 1) * (n + 1)) * (n * n * n * q) * q ^ (n * n)) :=
              Nat.mul_le_mul_left _ htotal
        _ = (2 * epsDen * ((n + 1) * (n + 1) * (n * n * n * q))) * q ^ (n * n) :=
              (Nat.mul_assoc (2 * epsDen) ((n + 1) * (n + 1) * (n * n * n * q)) (q ^ (n * n))).symm
        _ ≤ q ^ (n / 4) * q ^ (n * n) := Nat.mul_le_mul_right _ hcoeff
        _ = q ^ (n * n) * q ^ (n / 4) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hstep hq_pos
  -- Combine Low + High!
  rw [hsplit_sum]
  have h1 : 2 * (epsDen * (listSum (lowG.map (fixCount (K := K) (n := n))) +
      listSum (highG.map (fixCount (K := K) (n := n))))) ≤ 2 * q ^ (n * n) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have h2 : epsDen * (listSum (lowG.map (fixCount (K := K) (n := n))) +
      listSum (highG.map (fixCount (K := K) (n := n)))) ≤ q ^ (n * n) := by omega
  have h3 : q ^ (n * n) ≤ epsNum * q ^ (n * n) := by
    have : 1 * q ^ (n * n) ≤ epsNum * q ^ (n * n) := Nat.mul_le_mul_right _ hNum
    omega
  exact Nat.le_trans h2 h3

/-- **Main Theorem (Complete Resolution of Question 21 of arXiv:2610.22248)**:
    For every finite field `K` of cardinality `q = fCard K ≥ 2`, the number `E_n(K) = evoIsoCount K n`
    of isomorphism classes of all (not necessarily perfect) `n`-dimensional evolution `K`-algebras
    satisfies the exact asymptotic formula
      `E_n(K) ~ q^(n^2) / (n! * (q - 1)^n)`  as `n → ∞`,
    expressed in exact cross-multiplied rational `ε`-`N` form with zero rounding loss. -/
theorem question21_asymptotic (K : Type) [FinField K] :
    ∀ (epsNum epsDen : Nat), 0 < epsNum → 0 < epsDen →
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      (epsDen - epsNum) * fCard K ^ (n * n) ≤
        epsDen * (natFact n * (fCard K - 1) ^ n) * evoIsoCount K n ∧
      epsDen * (natFact n * (fCard K - 1) ^ n) * evoIsoCount K n ≤
        (epsDen + epsNum) * fCard K ^ (n * n) := by
  intro epsNum epsDen hNum hDen
  let q := fCard K
  have hq2 : 2 ≤ q := fCard_ge_two (K := K)
  -- 1. Pick fixed r0 ≥ 2 such that 2 * epsDen * 2^r0 ≤ q^(r0 * r0)
  let r0 := 2 * epsDen + 3
  have hr0_ge : 3 ≤ r0 := by omega
  have hr0_bound : 2 * epsDen * 2 ^ r0 ≤ q ^ (r0 * r0) := by
    have h1 : 2 * epsDen ≤ 2 ^ r0 := Nat.le_trans (by omega) (nat_le_two_pow r0)
    have h2 : 2 ^ (r0 + r0) ≤ q ^ (r0 * r0) := by
      calc
        2 ^ (r0 + r0) ≤ 2 ^ (r0 * r0) := Nat.pow_le_pow_right (by omega) (by
          have : 2 * r0 ≤ r0 * r0 := Nat.mul_le_mul_right r0 (by omega)
          omega)
        _ ≤ q ^ (r0 * r0) := Nat.pow_le_pow_left hq2 _
    calc
      2 * epsDen * 2 ^ r0 ≤ 2 ^ r0 * 2 ^ r0 := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (r0 + r0) := (Nat.pow_add 2 r0 r0).symm
      _ ≤ q ^ (r0 * r0) := h2
  -- 2. Pick N_wt so that for all n ≥ N_wt: 2 * epsDen * (n * q)^r0 ≤ q^n
  rcases poly_le_two_pow (2 * epsDen * q ^ r0) r0 with ⟨N_wt, hN_wt⟩
  -- 3. Pick N_up from burnside_tail_bound
  rcases burnside_tail_bound K epsNum epsDen hNum hDen with ⟨N_up, hN_up⟩
  refine ⟨max (max r0 N_wt) N_up, fun n hn => ?_⟩
  have hn_r0 : r0 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
  have hn_wt : N_wt ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
  have hn_up : N_up ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  constructor
  · -- LOWER BOUND: (epsDen - epsNum) * q^(n*n) ≤ epsDen * |G_n| * E_n(K)
    have hgood := lower_bound_goodMats K n r0 (by omega)
    rw [length_allMonGrp] at hgood
    have hcomp := allMats_le_good_plus_bad K n r0
    have hbr := badRankMats_bound K n r0 (by omega) hn_r0
    have hbw := badWeightMats_bound K n r0 (by omega)
    -- Show 2 * epsDen * badRankMats.length ≤ q^(n*n)
    have hbr_small : 2 * epsDen * (badRankMats K n r0).length ≤ q ^ (n * n) := by
      have hq_pos : 0 < q ^ (r0 * r0) := Nat.pow_pos (by omega)
      have hstep : (2 * epsDen * (badRankMats K n r0).length) * q ^ (r0 * r0) ≤
          q ^ (n * n) * q ^ (r0 * r0) := by
        calc
          (2 * epsDen * (badRankMats K n r0).length) * q ^ (r0 * r0)
            = 2 * epsDen * ((badRankMats K n r0).length * q ^ (r0 * r0)) := Nat.mul_assoc _ _ _
          _ ≤ 2 * epsDen * (2 ^ r0 * q ^ (n * n)) := Nat.mul_le_mul_left _ hbr
          _ = (2 * epsDen * 2 ^ r0) * q ^ (n * n) := (Nat.mul_assoc _ _ _).symm
          _ ≤ q ^ (r0 * r0) * q ^ (n * n) := Nat.mul_le_mul_right _ hr0_bound
          _ = q ^ (n * n) * q ^ (r0 * r0) := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hstep hq_pos
    -- Show 2 * epsDen * badWeightMats.length ≤ q^(n*n)
    have hbw_small : 2 * epsDen * (badWeightMats K n r0).length ≤ q ^ (n * n) := by
      have hq_pos : 0 < q ^ n := Nat.pow_pos (by omega)
      have hwt_coeff : 2 * epsDen * (n * q) ^ r0 ≤ q ^ n := by
        calc
          2 * epsDen * (n * q) ^ r0 = 2 * epsDen * (n ^ r0 * q ^ r0) := by rw [Nat.mul_pow]
          _ = 2 * epsDen * q ^ r0 * n ^ r0 := by
                rw [Nat.mul_comm (n ^ r0) (q ^ r0), ← Nat.mul_assoc]
          _ ≤ 2 ^ n := hN_wt n hn_wt
          _ ≤ q ^ n := Nat.pow_le_pow_left hq2 n
      have hstep : (2 * epsDen * (badWeightMats K n r0).length) * q ^ n ≤
          q ^ (n * n) * q ^ n := by
        calc
          (2 * epsDen * (badWeightMats K n r0).length) * q ^ n
            = 2 * epsDen * ((badWeightMats K n r0).length * q ^ n) := Nat.mul_assoc _ _ _
          _ ≤ 2 * epsDen * ((n * q) ^ r0 * q ^ (n * n)) := Nat.mul_le_mul_left _ hbw
          _ = (2 * epsDen * (n * q) ^ r0) * q ^ (n * n) := (Nat.mul_assoc _ _ _).symm
          _ ≤ q ^ n * q ^ (n * n) := Nat.mul_le_mul_right _ hwt_coeff
          _ = q ^ (n * n) * q ^ n := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hstep hq_pos
    have hbad_sum : epsDen * ((badRankMats K n r0).length + (badWeightMats K n r0).length) ≤
        q ^ (n * n) := by
      have : 2 * (epsDen * ((badRankMats K n r0).length + (badWeightMats K n r0).length)) ≤
          2 * q ^ (n * n) := by
        rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      omega
    have hbad_eps : epsDen * ((badRankMats K n r0).length + (badWeightMats K n r0).length) ≤
        epsNum * q ^ (n * n) := by
      have : 1 * q ^ (n * n) ≤ epsNum * q ^ (n * n) := Nat.mul_le_mul_right _ hNum
      omega
    have hmul_comp : epsDen * q ^ (n * n) ≤
        epsDen * (goodMats K n r0).length +
        epsDen * ((badRankMats K n r0).length + (badWeightMats K n r0).length) := by
      rw [← Nat.mul_add]
      have hcomp' : q ^ (n * n) ≤ (goodMats K n r0).length +
          ((badRankMats K n r0).length + (badWeightMats K n r0).length) := by
        change fCard K ^ (n * n) ≤ _
        omega
      exact Nat.mul_le_mul_left epsDen hcomp'
    have hgood_eps : epsDen * (goodMats K n r0).length ≤
        epsDen * (natFact n * (q - 1) ^ n) * evoIsoCount K n := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left epsDen hgood
    change (epsDen - epsNum) * q ^ (n * n) ≤ epsDen * (natFact n * (q - 1) ^ n) * evoIsoCount K n
    by_cases hle : epsNum ≤ epsDen
    · have hsub : (epsDen - epsNum) * q ^ (n * n) + epsNum * q ^ (n * n) = epsDen * q ^ (n * n) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      omega
    · have hzero : epsDen - epsNum = 0 := by omega
      rw [hzero, Nat.zero_mul]
      exact Nat.zero_le _
  · -- UPPER BOUND: epsDen * |G_n| * E_n(K) ≤ (epsDen + epsNum) * q^(n*n)
    have hburn := burnside_upper_bound K n
    rw [length_allMonGrp] at hburn
    -- Split ∑_{g ∈ allMonGrp} fixCount g into g = monId n (gives q^(n*n)) + g ≠ monId n!
    have hsplit : listSum ((allMonGrp K n).map (fixCount (K := K) (n := n))) =
        q ^ (n * n) +
        listSum (((allMonGrp K n).filter (fun g => decProp (g ≠ monId n))).map
          (fixCount (K := K) (n := n))) := by
      have hgen : ∀ (l : List (MonEl K n)) (p : MonEl K n → Bool),
          listSum (l.map (fixCount (K := K) (n := n))) =
          listSum ((l.filter p).map (fixCount (K := K) (n := n))) +
          listSum ((l.filter (fun x => !p x)).map (fixCount (K := K) (n := n))) := by
        intro l p
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, listSum_cons, List.filter_cons]
          cases p a <;> simp <;> omega
      have h1 := hgen (allMonGrp K n) (fun g => decProp (g ≠ monId n))
      have hid_list : (allMonGrp K n).filter (fun g => !decProp (g ≠ monId n)) = [monId n] := by
        have hiff : ∀ g, g ∈ (allMonGrp K n).filter (fun g => !decProp (g ≠ monId n)) ↔ g ∈ [monId n] := by
          intro g
          simp only [List.mem_filter, Bool.not_eq_true', List.mem_singleton]
          constructor
          · rintro ⟨_, hnot⟩
            exact Classical.byContradiction (decProp_eq_false.mp hnot)
          · rintro rfl
            exact ⟨monId_mem n, decProp_eq_false.mpr (fun h => h rfl)⟩
        have hlen := length_eq_of_nodup_equiv (nodup_filter _ (nodup_allMonGrp K n)) (by simp) hiff
        cases hL : (allMonGrp K n).filter (fun g => !decProp (g ≠ monId n)) with
        | nil => rw [hL] at hlen; cases hlen
        | cons u t =>
          rw [hL] at hlen; simp at hlen
          subst hlen
          have hu : u = monId n := List.mem_singleton.mp ((hiff u).mp (by rw [hL]; exact List.Mem.head []))
          subst hu; rfl
      have hfix_id : fixCount (K := K) (n := n) (monId n) = q ^ (n * n) := by
        dsimp [fixCount]
        have hfilt : (allMats K n).filter (fun M => decProp (monAct (monId n) M = M)) = allMats K n := by
          have hall : ∀ M ∈ allMats K n, decProp (monAct (monId n) M = M) = true :=
            fun M _ => decProp_eq_true.mpr (monAct_id M)
          have hgen2 : ∀ (l : List (Mat K n)), (∀ M ∈ l, decProp (monAct (monId n) M = M) = true) →
              l.filter (fun M => decProp (monAct (monId n) M = M)) = l := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a t ih =>
              intro h
              simp only [List.filter_cons, h a (List.Mem.head t), ↓reduceIte]
              exact congrArg (a :: ·) (ih (fun M hM => h M (List.Mem.tail a hM)))
          exact hgen2 (allMats K n) hall
        rw [hfilt, length_allMats]
      rw [h1, hid_list, List.map_cons, List.map_nil, listSum_cons, listSum_nil, Nat.add_zero,
          hfix_id, Nat.add_comm]
    have htail := hN_up n hn_up
    calc
      epsDen * (natFact n * (q - 1) ^ n) * evoIsoCount K n
        = epsDen * (natFact n * (q - 1) ^ n * evoIsoCount K n) := Nat.mul_assoc _ _ _
      _ ≤ epsDen * listSum ((allMonGrp K n).map (fixCount (K := K) (n := n))) :=
            Nat.mul_le_mul_left epsDen hburn
      _ = epsDen * q ^ (n * n) +
          epsDen * listSum (((allMonGrp K n).filter (fun g => decProp (g ≠ monId n))).map
            (fixCount (K := K) (n := n))) := by rw [hsplit, Nat.mul_add]
      _ ≤ epsDen * q ^ (n * n) + epsNum * q ^ (n * n) := Nat.add_le_add_left htail _
      _ = (epsDen + epsNum) * q ^ (n * n) := (Nat.add_mul epsDen epsNum _).symm

end FieldProps

end EvoAsymptotics

#print axioms EvoAsymptotics.uniqueness_of_natural_basis
#print axioms EvoAsymptotics.burnside_upper_bound
#print axioms EvoAsymptotics.question21_asymptotic
