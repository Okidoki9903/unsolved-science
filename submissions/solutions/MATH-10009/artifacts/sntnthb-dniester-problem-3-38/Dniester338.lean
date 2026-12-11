/-
  Dniester338.lean
  Complete, self-contained Lean 4 (v4.36.0, Init-only) resolution of
  Problem 3.38 (A. E. Zalessky) from The Dniester Notebook (4th ed., 1993).

  Statement (Problem 3.38):
    Let P be a field of characteristic p > 0, and A an associative algebra over P
    graded by a finite Abelian group of order k. Assume that the zero component A_0
    is commutative. Is it true that A satisfies the standard identity of degree kp?

  Resolution: YES (proved in fact for any finite group G of order k, not necessarily
  Abelian, and any non-unital or unital associative G-graded algebra A over a field P
  of characteristic p > 0 whose identity component A_e is commutative).
-/

namespace Dniester338

universe u v w

/-! ## Section 1: Basic Algebraic Structures -/

/-- Natural number scalar multiplication on an additive structure. -/
def nsmulGen {M : Type u} (zero : M) (add : M → M → M) : Nat → M → M
  | 0, _ => zero
  | n + 1, x => add (nsmulGen zero add n x) x

/-- Integer scalar multiplication on an additive group. -/
def zsmulGen {M : Type u} (zero : M) (add : M → M → M) (neg : M → M) : Int → M → M
  | Int.ofNat n, x => nsmulGen zero add n x
  | Int.negSucc n, x => neg (nsmulGen zero add (n + 1) x)

/-- A finite group of order `order > 0` with an explicit bijection to `Fin order`. -/
structure FiniteGroup (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  decEq : DecidableEq G
  order : Nat
  order_pos : 0 < order
  toFin : G → Fin order
  fromFin : Fin order → G
  toFin_fromFin : ∀ i : Fin order, toFin (fromFin i) = i
  fromFin_toFin : ∀ g : G, fromFin (toFin g) = g

/-- A finite Abelian group of order `order > 0`. -/
structure FiniteAbelianGroup (G : Type u) extends FiniteGroup G where
  mul_comm : ∀ a b : G, mul a b = mul b a

/-- A field of characteristic `p > 0`. -/
structure FieldCharP (P : Type u) (p : Nat) where
  zero : P
  one : P
  add : P → P → P
  neg : P → P
  mul : P → P → P
  inv : P → P
  add_assoc : ∀ a b c : P, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : P, add a b = add b a
  zero_add : ∀ a : P, add zero a = a
  neg_add : ∀ a : P, add (neg a) a = zero
  mul_assoc : ∀ a b c : P, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : P, mul a b = mul b a
  one_mul : ∀ a : P, mul one a = a
  left_distrib : ∀ a b c : P, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : P, a ≠ zero → mul a (inv a) = one
  p_pos : 0 < p
  char_p : nsmulGen zero add p one = zero

/-- Sum of a list of elements in an additive structure. -/
def sumList {A : Type w} (zero : A) (add : A → A → A) : List A → A
  | [] => zero
  | a :: as => add a (sumList zero add as)

/-- An associative (not necessarily unital) `P`-algebra `A` graded by a finite group `G`,
    with commutative identity component `A_e`. -/
structure GradedAssocAlgebra {P : Type u} {p : Nat} (F : FieldCharP P p)
    {G : Type v} (Gr : FiniteGroup G) (A : Type w) where
  zero : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  smul : P → A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  neg_add : ∀ a : A, add (neg a) a = zero
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c : A, mul (add a b) c = add (mul a c) (mul b c)
  one_smul : ∀ a : A, smul F.one a = a
  zero_smul : ∀ a : A, smul F.zero a = zero
  add_smul : ∀ r s : P, ∀ a : A, smul (F.add r s) a = add (smul r a) (smul s a)
  smul_add : ∀ r : P, ∀ a b : A, smul r (add a b) = add (smul r a) (smul r b)
  smul_mul : ∀ r s : P, ∀ a : A, smul (F.mul r s) a = smul r (smul s a)
  smul_mul_left : ∀ r : P, ∀ a b : A, mul (smul r a) b = smul r (mul a b)
  smul_mul_right : ∀ r : P, ∀ a b : A, mul a (smul r b) = smul r (mul a b)
  inComp : G → A → Prop
  inComp_zero : ∀ g : G, inComp g zero
  inComp_add : ∀ g : G, ∀ a b : A, inComp g a → inComp g b → inComp g (add a b)
  inComp_mul : ∀ g h : G, ∀ a b : A, inComp g a → inComp h b → inComp (Gr.mul g h) (mul a b)
  decomp : ∀ a : A, ∃ f : G → A,
    (∀ g : G, inComp g (f g)) ∧
    a = sumList zero add ((List.finRange Gr.order).map (fun i => f (Gr.fromFin i)))
  zero_comp_comm : ∀ a b : A, inComp Gr.one a → inComp Gr.one b → mul a b = mul b a

/-! ### Basic Additive & Characteristic-p Lemmas -/

section AlgBasic

variable {P : Type u} {p : Nat} {F : FieldCharP P p}
variable {G : Type v} {Gr : FiniteGroup G}
variable {A : Type w} (Alg : GradedAssocAlgebra F Gr A)

theorem add_zero (a : A) : Alg.add a Alg.zero = a := by
  rw [Alg.add_comm, Alg.zero_add]

theorem add_neg (a : A) : Alg.add a (Alg.neg a) = Alg.zero := by
  rw [Alg.add_comm, Alg.neg_add]

theorem add_left_cancel {a b c : A} (h : Alg.add a b = Alg.add a c) : b = c := by
  have h1 : Alg.add (Alg.neg a) (Alg.add a b) = Alg.add (Alg.neg a) (Alg.add a c) :=
    congrArg (Alg.add (Alg.neg a)) h
  rw [← Alg.add_assoc, ← Alg.add_assoc, Alg.neg_add, Alg.zero_add, Alg.zero_add] at h1
  exact h1

theorem neg_zero : Alg.neg Alg.zero = Alg.zero := by
  apply add_left_cancel Alg (a := Alg.zero)
  rw [add_neg, Alg.zero_add]

theorem neg_add_dist (a b : A) : Alg.neg (Alg.add a b) = Alg.add (Alg.neg a) (Alg.neg b) := by
  apply add_left_cancel Alg (a := Alg.add a b)
  rw [add_neg]
  have h : Alg.add (Alg.add a b) (Alg.add (Alg.neg a) (Alg.neg b)) =
      Alg.add (Alg.add a (Alg.neg a)) (Alg.add b (Alg.neg b)) := by
    rw [Alg.add_assoc, Alg.add_assoc]
    congr 1
    rw [← Alg.add_assoc, Alg.add_comm b (Alg.neg a), Alg.add_assoc]
  rw [h, add_neg, add_neg, Alg.zero_add]

theorem neg_neg (a : A) : Alg.neg (Alg.neg a) = a := by
  apply add_left_cancel Alg (a := Alg.neg a)
  rw [add_neg, Alg.neg_add]

theorem mul_zero (a : A) : Alg.mul a Alg.zero = Alg.zero := by
  apply add_left_cancel Alg (a := Alg.mul a Alg.zero)
  rw [← Alg.mul_add, Alg.zero_add, add_zero]

theorem zero_mul (a : A) : Alg.mul Alg.zero a = Alg.zero := by
  apply add_left_cancel Alg (a := Alg.mul Alg.zero a)
  rw [← Alg.add_mul, Alg.zero_add, add_zero]

theorem nsmul_eq_smul (n : Nat) (a : A) :
    nsmulGen Alg.zero Alg.add n a = Alg.smul (nsmulGen F.zero F.add n F.one) a := by
  induction n with
  | zero => simp [nsmulGen, Alg.zero_smul]
  | succ k ih =>
    simp [nsmulGen, ih, Alg.add_smul, Alg.one_smul]

theorem char_p_nsmul (a : A) : nsmulGen Alg.zero Alg.add p a = Alg.zero := by
  rw [nsmul_eq_smul, F.char_p, Alg.zero_smul]

theorem nsmul_add_nat (m n : Nat) (a : A) :
    nsmulGen Alg.zero Alg.add (m + n) a =
      Alg.add (nsmulGen Alg.zero Alg.add m a) (nsmulGen Alg.zero Alg.add n a) := by
  induction n with
  | zero => simp [nsmulGen, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [nsmulGen]
    rw [ih, Alg.add_assoc]

theorem nsmul_mul_nat (m n : Nat) (a : A) :
    nsmulGen Alg.zero Alg.add (m * n) a =
      nsmulGen Alg.zero Alg.add n (nsmulGen Alg.zero Alg.add m a) := by
  induction n with
  | zero => simp [nsmulGen]
  | succ k ih =>
    rw [Nat.mul_succ, nsmul_add_nat, ih]
    rfl

theorem nsmul_zero_elem (n : Nat) : nsmulGen Alg.zero Alg.add n Alg.zero = Alg.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [nsmulGen, ih, Alg.zero_add]

theorem nsmul_add_elem (n : Nat) (a b : A) :
    nsmulGen Alg.zero Alg.add n (Alg.add a b) =
      Alg.add (nsmulGen Alg.zero Alg.add n a) (nsmulGen Alg.zero Alg.add n b) := by
  induction n with
  | zero => simp [nsmulGen, Alg.zero_add]
  | succ k ih =>
    simp only [nsmulGen, ih]
    rw [Alg.add_assoc, Alg.add_assoc]
    congr 1
    rw [← Alg.add_assoc, Alg.add_comm (nsmulGen Alg.zero Alg.add k b) a, Alg.add_assoc]

theorem zsmul_zero_int (a : A) :
    zsmulGen Alg.zero Alg.add Alg.neg 0 a = Alg.zero := rfl

theorem zsmul_one_int (a : A) :
    zsmulGen Alg.zero Alg.add Alg.neg 1 a = a := by
  change Alg.add Alg.zero a = a
  exact Alg.zero_add a

theorem zsmul_neg_one_int (a : A) :
    zsmulGen Alg.zero Alg.add Alg.neg (-1) a = Alg.neg a := by
  change Alg.neg (Alg.add Alg.zero a) = Alg.neg a
  rw [Alg.zero_add]

theorem zsmul_neg_int (z : Int) (a : A) :
    zsmulGen Alg.zero Alg.add Alg.neg (-z) a = Alg.neg (zsmulGen Alg.zero Alg.add Alg.neg z a) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (neg_zero Alg).symm
    | succ k => rfl
  | negSucc n =>
    change nsmulGen Alg.zero Alg.add (n + 1) a = Alg.neg (Alg.neg (nsmulGen Alg.zero Alg.add (n + 1) a))
    exact (neg_neg Alg _).symm

theorem nsmul_sub_eq {m n : Nat} (h : n ≤ m) (a : A) :
    Alg.add (nsmulGen Alg.zero Alg.add m a) (Alg.neg (nsmulGen Alg.zero Alg.add n a)) =
      nsmulGen Alg.zero Alg.add (m - n) a := by
  have hmn : m = (m - n) + n := (Nat.sub_add_cancel h).symm
  conv => lhs; rw [hmn]
  rw [nsmul_add_nat, Alg.add_assoc, add_neg, add_zero]

theorem zsmul_subNatNat (m n : Nat) (a : A) :
    zsmulGen Alg.zero Alg.add Alg.neg (Int.subNatNat m n) a =
      Alg.add (nsmulGen Alg.zero Alg.add m a) (Alg.neg (nsmulGen Alg.zero Alg.add n a)) := by
  unfold Int.subNatNat
  split
  · rename_i hlt
    have hle : n ≤ m := by omega
    simp only [zsmulGen]
    exact (nsmul_sub_eq Alg hle a).symm
  · rename_i k hk
    have hle : m ≤ n := by omega
    have hsub : n - m = k + 1 := hk
    simp only [zsmulGen]
    rw [← hsub, ← nsmul_sub_eq Alg hle a, neg_add_dist, neg_neg, Alg.add_comm]

theorem zsmul_add_int (z w : Int) (a : A) :
    zsmulGen Alg.zero Alg.add Alg.neg (z + w) a =
      Alg.add (zsmulGen Alg.zero Alg.add Alg.neg z a) (zsmulGen Alg.zero Alg.add Alg.neg w a) := by
  cases z with
  | ofNat m =>
    cases w with
    | ofNat n => exact nsmul_add_nat Alg m n a
    | negSucc n => exact zsmul_subNatNat Alg m (n + 1) a
  | negSucc m =>
    cases w with
    | ofNat n =>
      rw [Int.add_comm, Alg.add_comm]
      exact zsmul_subNatNat Alg n (m + 1) a
    | negSucc n =>
      change Alg.neg (nsmulGen Alg.zero Alg.add (m + n + 2) a) =
        Alg.add (Alg.neg (nsmulGen Alg.zero Alg.add (m + 1) a)) (Alg.neg (nsmulGen Alg.zero Alg.add (n + 1) a))
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, nsmul_add_nat, neg_add_dist]

theorem zsmul_of_dvd_p {z : Int} (hdvd : (p : Int) ∣ z) (a : A) :
    zsmulGen Alg.zero Alg.add Alg.neg z a = Alg.zero := by
  rcases hdvd with ⟨q, rfl⟩
  cases q with
  | ofNat m =>
    change nsmulGen Alg.zero Alg.add (p * m) a = Alg.zero
    rw [nsmul_mul_nat, char_p_nsmul, nsmul_zero_elem]
  | negSucc m =>
    have hmul : (p : Int) * Int.negSucc m = -((p * (m + 1) : Nat) : Int) := by
      have : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      rw [this, Int.mul_neg]
      rfl
    rw [hmul, zsmul_neg_int]
    change Alg.neg (nsmulGen Alg.zero Alg.add (p * (m + 1)) a) = Alg.zero
    rw [nsmul_mul_nat, char_p_nsmul, nsmul_zero_elem, neg_zero]

theorem zsmul_add_elem (z : Int) (a b : A) :
    zsmulGen Alg.zero Alg.add Alg.neg z (Alg.add a b) =
      Alg.add (zsmulGen Alg.zero Alg.add Alg.neg z a) (zsmulGen Alg.zero Alg.add Alg.neg z b) := by
  cases z with
  | ofNat n => exact nsmul_add_elem Alg n a b
  | negSucc n =>
    simp only [zsmulGen]
    rw [nsmul_add_elem, neg_add_dist]

theorem zsmul_zero_elem (z : Int) :
    zsmulGen Alg.zero Alg.add Alg.neg z Alg.zero = Alg.zero := by
  cases z with
  | ofNat n => exact nsmul_zero_elem Alg n
  | negSucc n =>
    simp only [zsmulGen]
    rw [nsmul_zero_elem, neg_zero]

theorem sumList_append (l₁ l₂ : List A) :
    sumList Alg.zero Alg.add (l₁ ++ l₂) =
      Alg.add (sumList Alg.zero Alg.add l₁) (sumList Alg.zero Alg.add l₂) := by
  induction l₁ with
  | nil => simp [sumList, Alg.zero_add]
  | cons x xs ih => simp [sumList, ih, Alg.add_assoc]

theorem sumList_perm {l₁ l₂ : List A} (h : l₁.Perm l₂) :
    sumList Alg.zero Alg.add l₁ = sumList Alg.zero Alg.add l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l =>
    simp only [sumList]
    rw [← Alg.add_assoc, Alg.add_comm y x, Alg.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sumList_zero_all {α : Type _} (l : List α) (f : α → A) (h : ∀ x ∈ l, f x = Alg.zero) :
    sumList Alg.zero Alg.add (l.map f) = Alg.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, sumList]
    rw [h x (List.mem_cons_self ..), Alg.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sumList_zsmul_const {α : Type _} (l : List α) (c : α → Int) (v : A) :
    sumList Alg.zero Alg.add (l.map (fun x => zsmulGen Alg.zero Alg.add Alg.neg (c x) v)) =
      zsmulGen Alg.zero Alg.add Alg.neg (sumList (0 : Int) (· + ·) (l.map c)) v := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, sumList]
    rw [ih, zsmul_add_int]

end AlgBasic

/-! ## Section 2: Permutations, Inversion Counts, and Standard Polynomial -/

/-- Factorial on `Nat`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem dvd_natFact {p m : Nat} (hp : 0 < p) (hpm : p ≤ m) : p ∣ natFact m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases h : p ≤ k
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left (natFact k) (k + 1))
    · have heq : p = k + 1 := by omega
      rw [heq]
      exact Nat.dvd_mul_right (k + 1) (natFact k)

theorem nodup_map_of_inj {α β : Type _} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hxy⟩
    exact h.1 ((hinj y x hxy) ▸ hy)

theorem nodup_of_map {α β : Type _} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx2 : x ∈ l₂ := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hle := ih hnd.2 hsub'
    have herase : (l₂.erase x).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hx2]
      have hpos : 0 < l₂.length := List.length_pos_of_mem hx2
      omega
    simp only [List.length_cons]
    omega

theorem nodup_flatMap_of {α β : Type _} {l : List α} {f : α → List β}
    (h1 : ∀ a ∈ l, (f a).Nodup)
    (h2 : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j →
      ∀ b, b ∈ f l[i] → b ∈ f l[j] → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 x (List.mem_cons_self ..), ?_, ?_⟩
    · apply ih (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
      intro i j hi hj hij b hb1 hb2
      exact h2 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) b hb1 hb2
    · intro b hb1 c hc hbc
      subst hbc
      rcases List.mem_flatMap.mp hc with ⟨y, hy, hby⟩
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      exact h2 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j) b hb1 hby

/-- Insert `x` at every position in `l`. -/
def insertEverywhere {α : Type _} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

theorem insertEverywhere_length {α : Type _} (x : α) (l : List α) :
    (insertEverywhere x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [insertEverywhere, ih]

theorem mem_insertEverywhere_iff {α : Type _} (x : α) (l l' : List α) :
    l' ∈ insertEverywhere x l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l' = l₁ ++ x :: l₂ := by
  induction l generalizing l' with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton]
    constructor
    · intro h; exact ⟨[], [], rfl, h⟩
    · rintro ⟨l₁, l₂, h1, h2⟩
      cases l₁ with
      | nil => cases l₂ with | nil => exact h2 | cons _ _ => simp at h1
      | cons _ _ => simp at h1
  | cons y ys ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · rcases (ih r).mp hr with ⟨l₁, l₂, rfl, rfl⟩
        exact ⟨y :: l₁, l₂, rfl, rfl⟩
    · rintro ⟨l₁, l₂, h1, h2⟩
      cases l₁ with
      | nil =>
        left
        simp only [List.nil_append] at h1 h2
        rw [h2, ← h1]
      | cons z zs =>
        right
        simp only [List.cons_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨zs ++ x :: l₂, (ih _).mpr ⟨zs, l₂, rfl, rfl⟩, by simp [h2]⟩

theorem insertEverywhere_nodup {α : Type _} {x : α} {l : List α} (hx : x ∉ l) :
    (insertEverywhere x l).Nodup := by
  induction l with
  | nil => simp [insertEverywhere]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [insertEverywhere, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨_, _, heq⟩
      exact hxy (List.cons.inj heq).1.symm
    · exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (ih hxys)

/-- List of all permutations of `Fin n`, represented as `Nodup` lists of length `n`. -/
def allPerms : (n : Nat) → List (List (Fin n))
  | 0 => [[]]
  | n + 1 =>
    (allPerms n).flatMap (fun l =>
      insertEverywhere ⟨n, Nat.lt_succ_self n⟩ (l.map Fin.castSucc))

theorem allPerms_mem_length_nodup (n : Nat) :
    ∀ l ∈ allPerms n, l.length = n ∧ l.Nodup := by
  induction n with
  | zero =>
    intro l hl
    simp only [allPerms, List.mem_singleton] at hl
    subst hl
    exact ⟨rfl, List.nodup_nil⟩
  | succ k ih =>
    intro l hl
    simp only [allPerms, List.mem_flatMap] at hl
    rcases hl with ⟨l₀, hl₀, hl'⟩
    rcases ih l₀ hl₀ with ⟨hlen, hnd⟩
    rcases (mem_insertEverywhere_iff ..).mp hl' with ⟨l₁, l₂, h1, rfl⟩
    have hlen12 : l₁.length + l₂.length = k := by
      have := congrArg List.length h1
      simp only [List.length_map, List.length_append] at this
      omega
    refine ⟨by simp [List.length_append]; omega, ?_⟩
    have hnd12 : (l₁ ++ l₂).Nodup := by
      rw [← h1]
      exact nodup_map_of_inj (fun (a b : Fin k) (h : a.castSucc = b.castSucc) =>
        Fin.ext (by have := congrArg Fin.val h; exact this)) hnd
    have hnotmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ l₁ ++ l₂ := by
      rw [← h1, List.mem_map]
      rintro ⟨a, _, ha⟩
      have hval : a.val = k := congrArg Fin.val ha
      omega
    rw [List.nodup_append] at hnd12 ⊢
    rcases hnd12 with ⟨hnd1, hnd2, hdisj⟩
    refine ⟨hnd1, List.nodup_cons.mpr ⟨fun h => hnotmem (List.mem_append_right _ h), hnd2⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · intro hab; subst hab; exact hnotmem (List.mem_append_left _ ha)
    · exact hdisj a ha b hb

theorem mem_allPerms_of_length_nodup (n : Nat) :
    ∀ l : List (Fin n), l.length = n → l.Nodup → l ∈ allPerms n := by
  induction n with
  | zero =>
    intro l hlen _
    cases l with
    | nil => simp [allPerms]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hnd
    have htop_mem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ l := by
      apply Classical.byContradiction
      intro hnot
      have hsub : ∀ x ∈ l, x ∈ (List.finRange k).map Fin.castSucc := by
        intro x hx
        rw [List.mem_map]
        have hne : x.val ≠ k := fun h => hnot (by
          have : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
          rwa [← this])
        exact ⟨⟨x.val, by omega⟩, List.mem_finRange _, Fin.ext rfl⟩
      have hle : l.length ≤ ((List.finRange k).map Fin.castSucc).length :=
        nodup_length_le_of_subset hnd hsub
      simp [List.length_finRange] at hle
      omega
    rcases List.append_of_mem htop_mem with ⟨l₁, l₂, rfl⟩
    have hnd_split := List.nodup_append.mp hnd
    have hnot1 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ l₁ := by
      intro h
      exact hnd_split.2.2 _ h _ (List.mem_cons_self ..) rfl
    have hnot2 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ l₂ :=
      (List.nodup_cons.mp hnd_split.2.1).1
    have hlt : ∀ x ∈ l₁ ++ l₂, x.val < k := by
      intro x hx
      have hne : x ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro heq; subst heq
        rcases List.mem_append.mp hx with h | h
        · exact hnot1 h
        · exact hnot2 h
      have hvalne : x.val ≠ k := fun hv => hne (Fin.ext hv)
      omega
    have hex : ∀ (m : List (Fin (k + 1))), (∀ x ∈ m, x.val < k) →
        ∃ m₀ : List (Fin k), m₀.map Fin.castSucc = m := by
      intro m
      induction m with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons y ys ihm =>
        intro hy
        rcases ihm (fun z hz => hy z (List.mem_cons_of_mem _ hz)) with ⟨ys₀, hys₀⟩
        exact ⟨⟨y.val, hy y (List.mem_cons_self ..)⟩ :: ys₀, by
          simp [hys₀]⟩
    rcases hex (l₁ ++ l₂) hlt with ⟨l₀, hl₀⟩
    have hl₀_len : l₀.length = k := by
      have h1 := congrArg List.length hl₀
      simp only [List.length_map, List.length_append] at h1
      simp only [List.length_append, List.length_cons] at hlen
      omega
    have hl₀_nd : l₀.Nodup := by
      have hnd12 : (l₁ ++ l₂).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_split.1, (List.nodup_cons.mp hnd_split.2.1).2, ?_⟩
        intro a ha b hb
        exact hnd_split.2.2 a ha b (List.mem_cons_of_mem _ hb)
      rw [← hl₀] at hnd12
      exact nodup_of_map Fin.castSucc hnd12
    simp only [allPerms, List.mem_flatMap]
    refine ⟨l₀, ih l₀ hl₀_len hl₀_nd, ?_⟩
    rw [mem_insertEverywhere_iff]
    exact ⟨l₁, l₂, hl₀, rfl⟩

theorem mem_allPerms_iff (n : Nat) (l : List (Fin n)) :
    l ∈ allPerms n ↔ l.length = n ∧ l.Nodup :=
  ⟨allPerms_mem_length_nodup n l, fun ⟨h1, h2⟩ => mem_allPerms_of_length_nodup n l h1 h2⟩

theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup := by
  induction n with
  | zero => simp [allPerms]
  | succ k ih =>
    simp only [allPerms]
    apply nodup_flatMap_of
    · intro l _
      apply insertEverywhere_nodup
      rw [List.mem_map]
      rintro ⟨a, _, ha⟩
      have hval : a.val = k := congrArg Fin.val ha
      omega
    · intro i j hi hj hij l hl₁ hl₂
      rcases (mem_insertEverywhere_iff ..).mp hl₁ with ⟨a₁, a₂, ha, rfl⟩
      rcases (mem_insertEverywhere_iff ..).mp hl₂ with ⟨b₁, b₂, hb, heq⟩
      have hnota : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ a₁ ++ a₂ := by
        rw [← ha, List.mem_map]
        rintro ⟨x, _, hx⟩
        have hval : x.val = k := congrArg Fin.val hx
        omega
      have hnotb : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ b₁ ++ b₂ := by
        rw [← hb, List.mem_map]
        rintro ⟨x, _, hx⟩
        have hval : x.val = k := congrArg Fin.val hx
        omega
      have hfilt := congrArg (List.filter (fun x : Fin (k + 1) => decide (x.val ≠ k))) heq
      have hfa : (a₁ ++ ⟨k, Nat.lt_succ_self k⟩ :: a₂).filter (fun x : Fin (k + 1) => decide (x.val ≠ k)) = a₁ ++ a₂ := by
        rw [List.filter_append, List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hf1 : a₁.filter (fun x : Fin (k + 1) => decide (x.val ≠ k)) = a₁ := by
          apply List.filter_eq_self.mpr
          intro x hx
          simp only [decide_eq_true_eq]
          intro hv
          have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hv
          exact hnota (List.mem_append_left _ (hxk ▸ hx))
        have hf2 : a₂.filter (fun x : Fin (k + 1) => decide (x.val ≠ k)) = a₂ := by
          apply List.filter_eq_self.mpr
          intro x hx
          simp only [decide_eq_true_eq]
          intro hv
          have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hv
          exact hnota (List.mem_append_right _ (hxk ▸ hx))
        rw [hf1, hf2]
      have hfb : (b₁ ++ ⟨k, Nat.lt_succ_self k⟩ :: b₂).filter (fun x : Fin (k + 1) => decide (x.val ≠ k)) = b₁ ++ b₂ := by
        rw [List.filter_append, List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hf1 : b₁.filter (fun x : Fin (k + 1) => decide (x.val ≠ k)) = b₁ := by
          apply List.filter_eq_self.mpr
          intro x hx
          simp only [decide_eq_true_eq]
          intro hv
          have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hv
          exact hnotb (List.mem_append_left _ (hxk ▸ hx))
        have hf2 : b₂.filter (fun x : Fin (k + 1) => decide (x.val ≠ k)) = b₂ := by
          apply List.filter_eq_self.mpr
          intro x hx
          simp only [decide_eq_true_eq]
          intro hv
          have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hv
          exact hnotb (List.mem_append_right _ (hxk ▸ hx))
        rw [hf1, hf2]
      rw [hfa, hfb, ← ha, ← hb] at hfilt
      have hmap_inj : ∀ {l₁ l₂ : List (Fin k)}, l₁.map Fin.castSucc = l₂.map Fin.castSucc → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => simp at h
        | cons x xs ihL =>
          intro l₂ h
          cases l₂ with
          | nil => simp at h
          | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at h
            have hval : x.val = y.val := by simpa using congrArg Fin.val h.1
            rw [Fin.ext hval, ihL h.2]
      have heq_ij : (allPerms k)[i] = (allPerms k)[j] := hmap_inj hfilt
      have hne_ij : (allPerms k)[i] ≠ (allPerms k)[j] :=
        (List.pairwise_iff_getElem.mp ih) i j hi hj hij
      exact hne_ij heq_ij

theorem allPerms_length (n : Nat) : (allPerms n).length = natFact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allPerms, List.length_flatMap]
    have hmap : ((allPerms k).map (fun l =>
        (insertEverywhere ⟨k, Nat.lt_succ_self k⟩ (l.map Fin.castSucc)).length)) =
        (allPerms k).map (fun _ => k + 1) := by
      apply List.map_congr_left
      intro l hl
      rw [insertEverywhere_length, List.length_map, (allPerms_mem_length_nodup k l hl).1]
    rw [hmap]
    have hsum : ∀ (L : List (List (Fin k))) (c : Nat), (L.map (fun _ => c)).sum = L.length * c := by
      intro L c
      induction L with
      | nil => simp
      | cons _ xs ihL => simp [ihL, Nat.succ_mul, Nat.add_comm]
    rw [hsum, ih, natFact, Nat.mul_comm]

/-! ### Inversion Counts and Adjacent Block Swaps -/

/-- Number of inversions in a list of `Fin n`. -/
def invCount {n : Nat} : List (Fin n) → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => decide (y.val < x.val))).length + invCount xs

/-- Number of cross-inversions `(x, y)` with `x ∈ u`, `y ∈ v`, and `y < x`. -/
def crossInv {n : Nat} : List (Fin n) → List (Fin n) → Nat
  | [], _ => 0
  | x :: xs, v => (v.filter (fun y => decide (y.val < x.val))).length + crossInv xs v

theorem crossInv_nil_right {n : Nat} (u : List (Fin n)) : crossInv u [] = 0 := by
  induction u with
  | nil => rfl
  | cons _ xs ih => simp [crossInv, ih]

theorem invCount_append {n : Nat} (u v : List (Fin n)) :
    invCount (u ++ v) = invCount u + invCount v + crossInv u v := by
  induction u with
  | nil => simp [invCount, crossInv]
  | cons x xs ih =>
    simp only [List.cons_append, invCount, crossInv, List.filter_append, List.length_append, ih]
    omega

theorem crossInv_append_left {n : Nat} (u₁ u₂ v : List (Fin n)) :
    crossInv (u₁ ++ u₂) v = crossInv u₁ v + crossInv u₂ v := by
  induction u₁ with
  | nil => simp [crossInv]
  | cons x xs ih => simp only [List.cons_append, crossInv, ih]; omega

theorem crossInv_append_right {n : Nat} (u v₁ v₂ : List (Fin n)) :
    crossInv u (v₁ ++ v₂) = crossInv u v₁ + crossInv u v₂ := by
  induction u with
  | nil => simp [crossInv]
  | cons x xs ih =>
    simp only [crossInv, List.filter_append, List.length_append, ih]
    omega

theorem filter_lt_add_gt {n : Nat} (x : Fin n) (v : List (Fin n)) (hx : ∀ y ∈ v, x ≠ y) :
    (v.filter (fun y => decide (y.val < x.val))).length +
      (v.filter (fun y => decide (x.val < y.val))).length = v.length := by
  induction v with
  | nil => simp
  | cons y ys ih =>
    have hxy : x ≠ y := hx y (List.mem_cons_self ..)
    have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hys := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    simp only [List.filter_cons, List.length_cons]
    by_cases hlt : y.val < x.val
    · have hgt : ¬ (x.val < y.val) := by omega
      simp [hlt, hgt]; omega
    · have hgt : x.val < y.val := by omega
      simp [hlt, hgt]; omega

theorem crossInv_cons_right {n : Nat} (u : List (Fin n)) (y : Fin n) (ys : List (Fin n)) :
    crossInv u (y :: ys) = (u.filter (fun x => decide (y.val < x.val))).length + crossInv u ys := by
  induction u with
  | nil => simp [crossInv]
  | cons x xs ih =>
    simp only [crossInv, List.filter_cons, ih]
    by_cases h : y.val < x.val
    · simp [h]; omega
    · simp [h]; omega

theorem crossInv_symm_disjoint {n : Nat} (u v : List (Fin n)) (hdisj : ∀ x ∈ u, ∀ y ∈ v, x ≠ y) :
    crossInv u v + crossInv v u = u.length * v.length := by
  induction u with
  | nil => simp [crossInv, crossInv_nil_right]
  | cons x xs ih =>
    have h1 : ∀ y ∈ v, x ≠ y := fun y hy => hdisj x (List.mem_cons_self ..) y hy
    have h2 : ∀ a ∈ xs, ∀ y ∈ v, a ≠ y := fun a ha y hy => hdisj a (List.mem_cons_of_mem _ ha) y hy
    rw [crossInv, crossInv_cons_right, List.length_cons, Nat.succ_mul]
    have hfg := filter_lt_add_gt x v h1
    have ih' := ih h2
    omega

theorem invCount_swap_adj {n : Nat} (pre u v suf : List (Fin n))
    (hdisj : ∀ x ∈ u, ∀ y ∈ v, x ≠ y) :
    (invCount (pre ++ u ++ v ++ suf) + invCount (pre ++ v ++ u ++ suf)) % 2 =
      (u.length * v.length) % 2 := by
  have hL : invCount (pre ++ u ++ v ++ suf) =
      invCount pre + invCount u + invCount v + invCount suf +
      crossInv pre u + crossInv pre v + crossInv pre suf +
      crossInv u v + crossInv u suf + crossInv v suf := by
    simp only [invCount_append, crossInv_append_left]
    omega
  have hR : invCount (pre ++ v ++ u ++ suf) =
      invCount pre + invCount v + invCount u + invCount suf +
      crossInv pre v + crossInv pre u + crossInv pre suf +
      crossInv v u + crossInv v suf + crossInv u suf := by
    simp only [invCount_append, crossInv_append_left]
    omega
  rw [hL, hR]
  have hsym := crossInv_symm_disjoint u v hdisj
  omega

theorem invCount_swap_odd {n : Nat} (pre u M v suf : List (Fin n))
    (huM : ∀ x ∈ u, ∀ y ∈ M, x ≠ y)
    (huv : ∀ x ∈ u, ∀ y ∈ v, x ≠ y)
    (hMv : ∀ x ∈ M, ∀ y ∈ v, x ≠ y)
    (hu : u.length % 2 = 1) (hv : v.length % 2 = 1) :
    (invCount (pre ++ u ++ M ++ v ++ suf) + invCount (pre ++ v ++ M ++ u ++ suf)) % 2 = 1 := by
  have h1 := invCount_swap_adj pre u M (v ++ suf) huM
  have h2 := invCount_swap_adj (pre ++ M) u v suf huv
  have h3 := invCount_swap_adj pre M v (u ++ suf) hMv
  simp only [List.append_assoc] at h1 h2 h3 ⊢
  have hmul : (u.length * M.length + u.length * v.length + M.length * v.length) % 2 = 1 := by
    have h1' : (u.length * M.length) % 2 = M.length % 2 := by
      rw [Nat.mul_mod, hu, Nat.one_mul, Nat.mod_mod]
    have h2' : (u.length * v.length) % 2 = 1 := by
      rw [Nat.mul_mod, hu, hv]
    have h3' : (M.length * v.length) % 2 = M.length % 2 := by
      rw [Nat.mul_mod, hv, Nat.mul_one, Nat.mod_mod]
    omega
  omega

/-- Sign of a permutation list: `+1` if even number of inversions, `-1` if odd. -/
def permSign {n : Nat} (l : List (Fin n)) : Int :=
  if invCount l % 2 = 0 then 1 else -1

theorem permSign_eq_of_mod2_eq {n : Nat} {l₁ l₂ : List (Fin n)}
    (h : invCount l₁ % 2 = invCount l₂ % 2) : permSign l₁ = permSign l₂ := by
  simp [permSign, h]

theorem permSign_neg_of_sum_mod2_one {n : Nat} {l₁ l₂ : List (Fin n)}
    (h : (invCount l₁ + invCount l₂) % 2 = 1) : permSign l₁ = - permSign l₂ := by
  unfold permSign
  split <;> split <;> omega

/-- Evaluate the product of `x` along a list of indices (without requiring a unit element). -/
def evalWord {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w}
    (Alg : GradedAssocAlgebra F Gr A) {n : Nat} (x : Fin n → A) : List (Fin n) → A
  | [] => Alg.zero
  | [i] => x i
  | i :: j :: rest => Alg.mul (x i) (evalWord Alg x (j :: rest))

theorem evalWord_append {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w}
    (Alg : GradedAssocAlgebra F Gr A) {n : Nat} (x : Fin n → A)
    {l₁ l₂ : List (Fin n)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    evalWord Alg x (l₁ ++ l₂) = Alg.mul (evalWord Alg x l₁) (evalWord Alg x l₂) := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a as ih =>
    cases as with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons b bs => rfl
    | cons b bs =>
      have hne : b :: bs ≠ [] := fun h => by cases h
      show Alg.mul (x a) (evalWord Alg x ((b :: bs) ++ l₂)) =
        Alg.mul (Alg.mul (x a) (evalWord Alg x (b :: bs))) (evalWord Alg x l₂)
      rw [ih hne, Alg.mul_assoc]

/-- The standard polynomial of degree `n`:
    `S_n(x_1, ..., x_n) = ∑_{σ ∈ S_n} sgn(σ) x_{σ(1)} ⋯ x_{σ(n)}`. -/
def standardPoly {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w}
    (Alg : GradedAssocAlgebra F Gr A) (n : Nat) (x : Fin n → A) : A :=
  sumList Alg.zero Alg.add
    ((allPerms n).map (fun l => zsmulGen Alg.zero Alg.add Alg.neg (permSign l) (evalWord Alg x l)))

/-! ## Section 3: Block Permutations, Orbit Sign Sum Divisibility, and Commutative Evaluation -/

/-- Rebuild a word by permuting a list of blocks `B` according to `τ`, flanked by `P` and `Q`. -/
def rebuild {n : Nat} (P Q : List (Fin n)) (B : List (List (Fin n)))
    (τ : List (Fin B.length)) : List (Fin n) :=
  P ++ (τ.map (fun j => B[j])).flatten ++ Q

/-- Pairwise disjointness of a list of blocks. -/
def BlocksDisjoint {n : Nat} (B : List (List (Fin n))) : Prop :=
  ∀ (i j : Fin B.length), i ≠ j → ∀ x ∈ B[i], ∀ y ∈ B[j], x ≠ y

/-- Helper: integer list sum. -/
def sumInt (l : List Int) : Int :=
  sumList (0 : Int) (· + ·) l

theorem sumInt_append (l₁ l₂ : List Int) : sumInt (l₁ ++ l₂) = sumInt l₁ + sumInt l₂ := by
  induction l₁ with
  | nil => simp [sumInt, sumList]
  | cons x xs ih => simp only [List.cons_append, sumInt, sumList] at ih ⊢; omega

theorem sumInt_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : sumInt l₁ = sumInt l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumInt, sumList] at ih ⊢; omega
  | swap x y l => simp only [sumInt, sumList]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sumInt_map_neg {α : Type _} (l : List α) (f : α → Int) :
    sumInt (l.map (fun x => - f x)) = - sumInt (l.map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumInt, sumList] at ih ⊢; omega

theorem sumInt_map_const {α : Type _} (l : List α) (c : Int) :
    sumInt (l.map (fun _ => c)) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt, sumList]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, sumInt, sumList] at ih ⊢
    rw [ih]
    have : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
    omega

/-- Two `Nodup` lists with the same elements are permutations of each other. -/
theorem perm_of_nodup_iff {α : Type _} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons y _ => exact absurd ((hiff y).mpr (List.mem_cons_self ..)) (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at h₁
    have hx2 : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
    have hperm2 : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx2
    have hnd_er : (l₂.erase x).Nodup := h₂.erase x
    have hiff' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => h₁.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr ((hiff y).mp (List.mem_cons_of_mem _ hy))
      · intro hy
        have hne : y ≠ x := by
          intro h; subst h
          have hnd2 := (List.Perm.nodup_iff hperm2).mp h₂
          exact (List.nodup_cons.mp hnd2).1 hy
        have hy2 : y ∈ l₂ := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((hiff y).mpr hy2) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
    exact List.Perm.trans (List.Perm.cons x (ih h₁.2 hnd_er hiff')) hperm2.symm

/-- Swap two values `a, b` in `Fin m`. -/
def swapElem {m : Nat} (a b j : Fin m) : Fin m :=
  if j = a then b else if j = b then a else j

theorem swapElem_involutive {m : Nat} (a b j : Fin m) :
    swapElem a b (swapElem a b j) = j := by
  unfold swapElem
  by_cases hja : j = a
  · rw [hja]; by_cases hab : b = a <;> simp [hab]
  · by_cases hjb : j = b
    · rw [hjb]; simp
    · simp [hja, hjb]

/-- Swap two values `a, b` in a list of `Fin m`. -/
def swapTwo {m : Nat} (a b : Fin m) (τ : List (Fin m)) : List (Fin m) :=
  τ.map (swapElem a b)

theorem swapTwo_involutive {m : Nat} (a b : Fin m) (τ : List (Fin m)) :
    swapTwo a b (swapTwo a b τ) = τ := by
  unfold swapTwo
  rw [List.map_map]
  have hfn : (swapElem a b ∘ swapElem a b) = id := by
    funext j; exact swapElem_involutive a b j
  rw [hfn, List.map_id]

theorem swapTwo_mem_allPerms {m : Nat} (a b : Fin m) {τ : List (Fin m)}
    (hτ : τ ∈ allPerms m) : swapTwo a b τ ∈ allPerms m := by
  rw [mem_allPerms_iff] at hτ ⊢
  refine ⟨by simp [swapTwo, hτ.1], ?_⟩
  apply nodup_map_of_inj _ hτ.2
  intro x y hxy
  have h1 := congrArg (swapElem a b) hxy
  rwa [swapElem_involutive, swapElem_involutive] at h1

theorem mem_allPerms_mem_elem {m : Nat} {τ : List (Fin m)} (hτ : τ ∈ allPerms m) (a : Fin m) :
    a ∈ τ := by
  rw [mem_allPerms_iff] at hτ
  apply Classical.byContradiction
  intro hnot
  have hsub : ∀ x ∈ τ, x ∈ (List.finRange m).erase a := by
    intro x hx
    have hne : x ≠ a := fun h => hnot (h ▸ hx)
    exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange x)
  have hle := nodup_length_le_of_subset hτ.2 hsub
  have her : ((List.finRange m).erase a).length + 1 = m := by
    rw [List.length_erase_of_mem (List.mem_finRange a), List.length_finRange]
    have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    omega
  omega

theorem split_two_distinct {α : Type _} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    (∃ l₁ l₂ l₃, l = l₁ ++ (a :: (l₂ ++ b :: l₃))) ∨
    (∃ l₁ l₂ l₃, l = l₁ ++ (b :: (l₂ ++ a :: l₃))) := by
  rcases List.append_of_mem ha with ⟨l₁, r, rfl⟩
  rcases List.mem_append.mp hb with hb1 | hbr
  · rcases List.append_of_mem hb1 with ⟨u₁, u₂, rfl⟩
    right
    exact ⟨u₁, u₂, r, by simp [List.append_assoc]⟩
  · simp only [List.mem_cons] at hbr
    rcases hbr with rfl | hb2
    · exact absurd rfl hab
    · rcases List.append_of_mem hb2 with ⟨u₂, u₃, rfl⟩
      left
      exact ⟨l₁, u₂, u₃, by simp⟩

theorem swapTwo_eq_self_of_not_mem {m : Nat} {a b : Fin m} {l : List (Fin m)}
    (ha : a ∉ l) (hb : b ∉ l) : swapTwo a b l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hxa : x ≠ a := fun h => ha (h ▸ List.mem_cons_self ..)
    have hxb : x ≠ b := fun h => hb (h ▸ List.mem_cons_self ..)
    simp only [swapTwo, swapElem, List.map_cons, hxa, hxb, ↓reduceIte]
    exact congrArg (x :: ·) (ih (fun h => ha (List.mem_cons_of_mem _ h)) (fun h => hb (List.mem_cons_of_mem _ h)))

theorem permSign_rebuild_swapTwo {n : Nat} (P Q : List (Fin n)) (B : List (List (Fin n)))
    (hdisj : BlocksDisjoint B) {a b : Fin B.length} (hab : a ≠ b)
    (ha_odd : B[a].length % 2 = 1) (hb_odd : B[b].length % 2 = 1)
    {τ : List (Fin B.length)} (hτ : τ ∈ allPerms B.length) :
    permSign (rebuild P Q B (swapTwo a b τ)) = - permSign (rebuild P Q B τ) := by
  have hnd := (mem_allPerms_iff _ _).mp hτ |>.2
  have ha_mem : a ∈ τ := mem_allPerms_mem_elem hτ a
  have hb_mem : b ∈ τ := mem_allPerms_mem_elem hτ b
  have hcore : ∀ (u v : Fin B.length) (l₁ l₂ l₃ : List (Fin B.length)),
      τ = l₁ ++ (u :: (l₂ ++ v :: l₃)) →
      ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
      permSign (rebuild P Q B (swapTwo a b τ)) = - permSign (rebuild P Q B τ) := by
    intro u v l₁ l₂ l₃ hsplit huv_case
    have hu_ne_v : u ≠ v := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
    have hu_odd : B[u].length % 2 = 1 := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hv_odd : B[v].length % 2 = 1 := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hnd_s : (l₁ ++ (u :: (l₂ ++ v :: l₃))).Nodup := hsplit ▸ hnd
    have hnot_l₁ : u ∉ l₁ ∧ v ∉ l₁ := by
      have h1 := (List.nodup_append.mp hnd_s).2.2
      refine ⟨fun h => h1 u h u (List.mem_cons_self ..) rfl, fun h => h1 v h v ?_ rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))
    have hnot_l₂ : u ∉ l₂ ∧ v ∉ l₂ := by
      have hnd_r := (List.nodup_append.mp hnd_s).2.1
      have hu_not_r := (List.nodup_cons.mp hnd_r).1
      have hnd_r2 := (List.nodup_cons.mp hnd_r).2
      have hv_not_l2 := (List.nodup_append.mp hnd_r2).2.2
      exact ⟨fun h => hu_not_r (List.mem_append_left _ h),
             fun h => hv_not_l2 v h v (List.mem_cons_self ..) rfl⟩
    have hnot_l₃ : u ∉ l₃ ∧ v ∉ l₃ := by
      have hnd_r := (List.nodup_append.mp hnd_s).2.1
      have hu_not_r := (List.nodup_cons.mp hnd_r).1
      have hnd_r2 := (List.nodup_cons.mp hnd_r).2
      have hnd_r3 := (List.nodup_append.mp hnd_r2).2.1
      have hv_not_l3 := (List.nodup_cons.mp hnd_r3).1
      exact ⟨fun h => hu_not_r (List.mem_append_right _ (List.mem_cons_of_mem _ h)), hv_not_l3⟩
    have hnot_ab_l1 : a ∉ l₁ ∧ b ∉ l₁ := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnot_l₁; exact ⟨hnot_l₁.2, hnot_l₁.1⟩
    have hnot_ab_l2 : a ∉ l₂ ∧ b ∉ l₂ := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnot_l₂; exact ⟨hnot_l₂.2, hnot_l₂.1⟩
    have hnot_ab_l3 : a ∉ l₃ ∧ b ∉ l₃ := by rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnot_l₃; exact ⟨hnot_l₃.2, hnot_l₃.1⟩
    have hswap_eq : swapTwo a b τ = l₁ ++ (v :: (l₂ ++ u :: l₃)) := by
      rw [hsplit]
      have hsw_u : swapElem a b u = v := by
        unfold swapElem
        rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [hab.symm]
      have hsw_v : swapElem a b v = u := by
        unfold swapElem
        rcases huv_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hab.symm]
        · simp
      simp only [swapTwo, List.map_append, List.map_cons, hsw_u, hsw_v]
      change swapTwo a b l₁ ++ (v :: (swapTwo a b l₂ ++ u :: swapTwo a b l₃)) =
        l₁ ++ (v :: (l₂ ++ u :: l₃))
      rw [swapTwo_eq_self_of_not_mem hnot_ab_l1.1 hnot_ab_l1.2,
          swapTwo_eq_self_of_not_mem hnot_ab_l2.1 hnot_ab_l2.2,
          swapTwo_eq_self_of_not_mem hnot_ab_l3.1 hnot_ab_l3.2]
    let pre := P ++ (l₁.map (fun j => B[j])).flatten
    let M := (l₂.map (fun j => B[j])).flatten
    let suf := (l₃.map (fun j => B[j])).flatten ++ Q
    have hreb1 : rebuild P Q B τ = pre ++ B[u] ++ M ++ B[v] ++ suf := by
      simp only [rebuild, hsplit, pre, M, suf, List.map_append, List.map_cons, List.flatten_append,
        List.flatten_cons, List.append_assoc]
    have hreb2 : rebuild P Q B (swapTwo a b τ) = pre ++ B[v] ++ M ++ B[u] ++ suf := by
      simp only [rebuild, hswap_eq, pre, M, suf, List.map_append, List.map_cons, List.flatten_append,
        List.flatten_cons, List.append_assoc]
    have huM : ∀ x ∈ B[u], ∀ y ∈ M, x ≠ y := by
      intro x hx y hy
      rcases List.mem_flatten.mp hy with ⟨blk, hblk, hyb⟩
      rcases List.mem_map.mp hblk with ⟨j, hj, rfl⟩
      have huj : u ≠ j := fun h => hnot_l₂.1 (h ▸ hj)
      exact hdisj u j huj x hx y hyb
    have hMv : ∀ x ∈ M, ∀ y ∈ B[v], x ≠ y := by
      intro x hx y hy
      rcases List.mem_flatten.mp hx with ⟨blk, hblk, hxb⟩
      rcases List.mem_map.mp hblk with ⟨j, hj, rfl⟩
      have hjv : j ≠ v := fun h => hnot_l₂.2 (h ▸ hj)
      exact hdisj j v hjv x hxb y hy
    have hsum1 : (invCount (rebuild P Q B (swapTwo a b τ)) + invCount (rebuild P Q B τ)) % 2 = 1 := by
      rw [hreb1, hreb2, Nat.add_comm]
      exact invCount_swap_odd pre B[u] M B[v] suf huM (hdisj u v hu_ne_v) hMv hu_odd hv_odd
    exact permSign_neg_of_sum_mod2_one hsum1
  rcases split_two_distinct ha_mem hb_mem hab with ⟨l₁, l₂, l₃, h⟩ | ⟨l₁, l₂, l₃, h⟩
  · exact hcore a b l₁ l₂ l₃ h (Or.inl ⟨rfl, rfl⟩)
  · exact hcore b a l₁ l₂ l₃ h (Or.inr ⟨rfl, rfl⟩)

theorem sumInt_orbit_case1 {n : Nat} (P Q : List (Fin n)) (B : List (List (Fin n)))
    (hdisj : BlocksDisjoint B) {a b : Fin B.length} (hab : a ≠ b)
    (ha_odd : B[a].length % 2 = 1) (hb_odd : B[b].length % 2 = 1) :
    sumInt ((allPerms B.length).map (fun τ => permSign (rebuild P Q B τ))) = 0 := by
  let S := sumInt ((allPerms B.length).map (fun τ => permSign (rebuild P Q B τ)))
  have hperm : ((allPerms B.length).map (swapTwo a b)).Perm (allPerms B.length) := by
    apply perm_of_nodup_iff
    · apply nodup_map_of_inj _ (allPerms_nodup B.length)
      intro x y hxy
      have := congrArg (swapTwo a b) hxy
      rwa [swapTwo_involutive, swapTwo_involutive] at this
    · exact allPerms_nodup B.length
    · intro τ
      constructor
      · intro h
        rcases List.mem_map.mp h with ⟨τ₀, hτ₀, rfl⟩
        exact swapTwo_mem_allPerms a b hτ₀
      · intro hτ
        exact List.mem_map.mpr ⟨swapTwo a b τ, swapTwo_mem_allPerms a b hτ, swapTwo_involutive a b τ⟩
  have h1 : S = sumInt ((allPerms B.length).map (fun τ => permSign (rebuild P Q B (swapTwo a b τ)))) := by
    have hmap := List.Perm.map (fun τ => permSign (rebuild P Q B τ)) hperm
    rw [List.map_map] at hmap
    exact (sumInt_perm hmap).symm
  have h2 : (allPerms B.length).map (fun τ => permSign (rebuild P Q B (swapTwo a b τ))) =
      (allPerms B.length).map (fun τ => - permSign (rebuild P Q B τ)) := by
    apply List.map_congr_left
    intro τ hτ
    exact permSign_rebuild_swapTwo P Q B hdisj hab ha_odd hb_odd hτ
  rw [h2, sumInt_map_neg] at h1
  omega

/-- If `invCount l = 0` and `l ∈ allPerms m`, then `l = List.finRange m`. -/
theorem eq_finRange_of_invCount_zero {m : Nat} {l : List (Fin m)}
    (hl : l ∈ allPerms m) (hinv : invCount l = 0) : l = List.finRange m := by
  have hlen := (mem_allPerms_iff m l).mp hl |>.1
  have hnd := (mem_allPerms_iff m l).mp hl |>.2
  -- Show l is strictly increasing: for i < j, l[i].val < l[j].val
  have hsorted : ∀ (xs : List (Fin m)), xs.Nodup → invCount xs = 0 →
      ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i].val < xs[j].val := by
    intro xs
    induction xs with
    | nil => intro _ _ i _ hi; simp at hi
    | cons x rest ih =>
      intro hnd' hinv' i j hi hj hij
      simp only [invCount] at hinv'
      have hfilt0 : (rest.filter (fun y => decide (y.val < x.val))).length = 0 := by omega
      have hinv_rest : invCount rest = 0 := by omega
      have hnd_c := List.nodup_cons.mp hnd'
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
          have hne : rest[j'] ≠ x := fun h => hnd_c.1 (h ▸ hmem)
          have hnotlt : ¬ (rest[j'].val < x.val) := by
            intro hlt
            have hmemf : rest[j'] ∈ rest.filter (fun y => decide (y.val < x.val)) :=
              List.mem_filter.mpr ⟨hmem, decide_eq_true hlt⟩
            have hpos := List.length_pos_of_mem hmemf
            omega
          have hvalne : rest[j'].val ≠ x.val := fun hv => hne (Fin.ext hv)
          omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih hnd_c.2 hinv_rest i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hij)
  have hinc := hsorted l hnd hinv
  -- A strictly increasing list of length m in Fin m must satisfy l[i].val = i
  have hge : ∀ i (hi : i < l.length), i ≤ l[i].val := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ k ihk =>
      intro hk
      have hk0 : k < l.length := by omega
      have h1 := ihk hk0
      have h2 := hinc k (k + 1) hk0 hk (Nat.lt_succ_self k)
      omega
  have hle : ∀ i (hi : i < l.length), l[i].val ≤ i := by
    intro i hi
    have hback : ∀ d (hd : i + d < l.length), l[i].val + d ≤ l[i + d].val := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d' ihd =>
        intro hd
        have h1 := ihd (by omega)
        have h2 := hinc (i + d') (i + (d' + 1)) (by omega) hd (by omega)
        omega
    by_cases hlast : i + 1 < m
    · have hbd : i + (m - 1 - i) < l.length := by omega
      have hd := hback (m - 1 - i) hbd
      have hltm : l[i + (m - 1 - i)].val < m := l[i + (m - 1 - i)].isLt
      omega
    · have hltm : l[i].val < m := l[i].isLt
      omega
  apply List.ext_getElem
  · rw [hlen, List.length_finRange]
  · intro i hi1 hi2
    have h1 := hge i hi1
    have h2 := hle i hi1
    apply Fin.ext
    simp only [List.getElem_finRange, Fin.val_cast]
    omega

/-- If `invCount l > 0` and `l.Nodup`, there is an adjacent inverted pair `x > y` in `l`. -/
theorem exists_adj_inv {m : Nat} {l : List (Fin m)} (hnd : l.Nodup) (hpos : 0 < invCount l) :
    ∃ l₁ x y l₂, l = l₁ ++ x :: y :: l₂ ∧ y.val < x.val := by
  induction l with
  | nil => simp [invCount] at hpos
  | cons a rest ih =>
    cases rest with
    | nil => simp [invCount] at hpos
    | cons b bs =>
      by_cases hab : b.val < a.val
      · exact ⟨[], a, b, bs, rfl, hab⟩
      · have hnd_c := List.nodup_cons.mp hnd
        have hinv_rest : 0 < invCount (b :: bs) := by
          apply Classical.byContradiction
          intro hzero
          have h0 : invCount (b :: bs) = 0 := by omega
          have hpos' : 0 < ((b :: bs).filter (fun y => decide (y.val < a.val))).length + invCount (b :: bs) := hpos
          have hfpos : 0 < ((b :: bs).filter (fun y => decide (y.val < a.val))).length := by omega
          have hnonempty : (b :: bs).filter (fun y => decide (y.val < a.val)) ≠ [] := by
            intro heq; rw [heq] at hfpos; simp at hfpos
          rcases List.exists_mem_of_ne_nil _ hnonempty with ⟨c, hc⟩
          rw [List.mem_filter] at hc
          have hca : c.val < a.val := of_decide_eq_true hc.2
          rcases List.mem_cons.mp hc.1 with rfl | hcbs
          · exact hab hca
          · have hcb : c.val < b.val := by omega
            have hcmem : c ∈ bs.filter (fun y => decide (y.val < b.val)) :=
              List.mem_filter.mpr ⟨hcbs, decide_eq_true hcb⟩
            have hlenpos := List.length_pos_of_mem hcmem
            have h0' : (bs.filter (fun y => decide (y.val < b.val))).length + invCount bs = 0 := h0
            omega
        rcases ih hnd_c.2 hinv_rest with ⟨l₁, x, y, l₂, heq, hxy⟩
        exact ⟨a :: l₁, x, y, l₂, by simp [heq], hxy⟩

theorem invCount_swap_adj_elem {m : Nat} (l₁ : List (Fin m)) (x y : Fin m) (l₂ : List (Fin m))
    (hxy : y.val < x.val) :
    invCount (l₁ ++ y :: x :: l₂) + 1 = invCount (l₁ ++ x :: y :: l₂) := by
  have hL : invCount (l₁ ++ y :: x :: l₂) =
      invCount l₁ + invCount (y :: x :: l₂) + crossInv l₁ (y :: x :: l₂) := invCount_append ..
  have hR : invCount (l₁ ++ x :: y :: l₂) =
      invCount l₁ + invCount (x :: y :: l₂) + crossInv l₁ (x :: y :: l₂) := invCount_append ..
  have hcross : crossInv l₁ (y :: x :: l₂) = crossInv l₁ (x :: y :: l₂) := by
    rw [crossInv_cons_right, crossInv_cons_right, crossInv_cons_right, crossInv_cons_right]
    omega
  have hxy_inv : invCount (y :: x :: l₂) + 1 = invCount (x :: y :: l₂) := by
    simp only [invCount, List.filter_cons]
    have hnot : ¬ (x.val < y.val) := by omega
    simp only [hxy, hnot, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  omega

theorem permSign_rebuild_even_blocks {n : Nat} (P Q : List (Fin n)) (B : List (List (Fin n)))
    (hdisj : BlocksDisjoint B)
    (heven : ∀ (i j : Fin B.length), i ≠ j → (B[i].length * B[j].length) % 2 = 0) :
    ∀ τ ∈ allPerms B.length,
      invCount (rebuild P Q B τ) % 2 = invCount (rebuild P Q B (List.finRange B.length)) % 2 := by
  suffices h : ∀ k (τ : List (Fin B.length)), τ ∈ allPerms B.length → invCount τ = k →
      invCount (rebuild P Q B τ) % 2 = invCount (rebuild P Q B (List.finRange B.length)) % 2 by
    intro τ hτ; exact h (invCount τ) τ hτ rfl
  intro k
  induction k with
  | zero =>
    intro τ hτ h0
    rw [eq_finRange_of_invCount_zero hτ h0]
  | succ k' ih =>
    intro τ hτ hinv
    have hnd := (mem_allPerms_iff _ _).mp hτ |>.2
    have hlen := (mem_allPerms_iff _ _).mp hτ |>.1
    rcases exists_adj_inv hnd (by omega) with ⟨l₁, x, y, l₂, rfl, hxy⟩
    have hinv' : invCount (l₁ ++ y :: x :: l₂) = k' := by
      have := invCount_swap_adj_elem l₁ x y l₂ hxy
      omega
    have hperm_τ : (l₁ ++ y :: x :: l₂).Perm (l₁ ++ x :: y :: l₂) :=
      List.Perm.append_left l₁ (List.Perm.swap x y l₂)
    have hτ' : (l₁ ++ y :: x :: l₂) ∈ allPerms B.length := by
      rw [mem_allPerms_iff]
      exact ⟨by rw [hperm_τ.length_eq]; exact hlen, (hperm_τ.nodup_iff).mpr hnd⟩
    have hne : x ≠ y := fun h => by subst h; omega
    have hmod : (invCount (rebuild P Q B (l₁ ++ x :: y :: l₂)) +
        invCount (rebuild P Q B (l₁ ++ y :: x :: l₂))) % 2 = 0 := by
      have hreb1 : rebuild P Q B (l₁ ++ x :: y :: l₂) =
          (P ++ (l₁.map (fun j => B[j])).flatten) ++ B[x] ++ B[y] ++
          ((l₂.map (fun j => B[j])).flatten ++ Q) := by
        simp only [rebuild, List.map_append, List.map_cons, List.flatten_append,
          List.flatten_cons, List.append_assoc]
      have hreb2 : rebuild P Q B (l₁ ++ y :: x :: l₂) =
          (P ++ (l₁.map (fun j => B[j])).flatten) ++ B[y] ++ B[x] ++
          ((l₂.map (fun j => B[j])).flatten ++ Q) := by
        simp only [rebuild, List.map_append, List.map_cons, List.flatten_append,
          List.flatten_cons, List.append_assoc]
      rw [hreb1, hreb2, invCount_swap_adj _ _ _ _ (hdisj x y hne), heven x y hne]
    have ih' := ih (l₁ ++ y :: x :: l₂) hτ' hinv'
    omega

theorem orbit_sign_sum_dvd {n p : Nat} (hp : 0 < p) (P Q : List (Fin n)) (B : List (List (Fin n)))
    (hdisj : BlocksDisjoint B) (hm : p ≤ B.length) :
    (p : Int) ∣ sumInt ((allPerms B.length).map (fun τ => permSign (rebuild P Q B τ))) := by
  by_cases hodd : ∃ a b : Fin B.length, a ≠ b ∧ B[a].length % 2 = 1 ∧ B[b].length % 2 = 1
  · rcases hodd with ⟨a, b, hab, ha, hb⟩
    rw [sumInt_orbit_case1 P Q B hdisj hab ha hb]
    exact Int.dvd_zero _
  · have heven : ∀ (i j : Fin B.length), i ≠ j → (B[i].length * B[j].length) % 2 = 0 := by
      intro i j hij
      by_cases hi : B[i].length % 2 = 0
      · rw [Nat.mul_mod, hi, Nat.zero_mul]
      · by_cases hj : B[j].length % 2 = 0
        · rw [Nat.mul_mod, hj, Nat.mul_zero]
        · exfalso
          exact hodd ⟨i, j, hij, by omega, by omega⟩
    have hconst : (allPerms B.length).map (fun τ => permSign (rebuild P Q B τ)) =
        (allPerms B.length).map (fun _ => permSign (rebuild P Q B (List.finRange B.length))) := by
      apply List.map_congr_left
      intro τ hτ
      exact permSign_eq_of_mod2_eq (permSign_rebuild_even_blocks P Q B hdisj heven τ hτ)
    rw [hconst, sumInt_map_const, allPerms_length]
    rcases dvd_natFact hp hm with ⟨q, hq⟩
    refine ⟨(q : Int) * permSign (rebuild P Q B (List.finRange B.length)), ?_⟩
    have hq_int : (natFact B.length : Int) = (p : Int) * (q : Int) := by
      rw [hq]; rfl
    rw [hq_int, Int.mul_assoc]

/-! ### Commutative Evaluation of Permuted Blocks in `A_e` -/

theorem evalWord_flatten_inComp_one {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w}
    (Alg : GradedAssocAlgebra F Gr A) {n : Nat} (x : Fin n → A)
    (bs : List (List (Fin n))) (hne_bs : bs ≠ [])
    (hne : ∀ b ∈ bs, b ≠ [])
    (hcomp : ∀ b ∈ bs, Alg.inComp Gr.one (evalWord Alg x b)) :
    Alg.inComp Gr.one (evalWord Alg x bs.flatten) := by
  induction bs with
  | nil => exact absurd rfl hne_bs
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact hcomp b (List.mem_cons_self ..)
    | cons b₂ rest₂ =>
      have hne_b : b ≠ [] := hne b (List.mem_cons_self ..)
      have hne_r : (b₂ :: rest₂).flatten ≠ [] := by
        intro h
        have hb2 : b₂ ≠ [] := hne b₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [List.flatten_cons, List.append_eq_nil_iff] at h
        exact hb2 h.1
      rw [List.flatten_cons, evalWord_append Alg x hne_b hne_r]
      have h1 := hcomp b (List.mem_cons_self ..)
      have h2 := ih (fun h => by cases h)
        (fun c hc => hne c (List.mem_cons_of_mem _ hc))
        (fun c hc => hcomp c (List.mem_cons_of_mem _ hc))
      have hmul := Alg.inComp_mul Gr.one Gr.one _ _ h1 h2
      rwa [Gr.one_mul] at hmul

theorem evalWord_flatten_perm {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w}
    (Alg : GradedAssocAlgebra F Gr A) {n : Nat} (x : Fin n → A)
    {bs₁ bs₂ : List (List (Fin n))} (hperm : bs₁.Perm bs₂)
    (hne : ∀ b ∈ bs₁, b ≠ [])
    (hcomp : ∀ b ∈ bs₁, Alg.inComp Gr.one (evalWord Alg x b)) :
    evalWord Alg x bs₁.flatten = evalWord Alg x bs₂.flatten := by
  induction hperm with
  | nil => rfl
  | cons b hperm' ih =>
    rename_i l₁ l₂
    cases l₁ with
    | nil =>
      have hl2 : l₂ = [] := List.Perm.nil_eq hperm' |>.symm
      subst hl2; rfl
    | cons c cs =>
      have hl2_ne : l₂ ≠ [] := by
        intro h; subst h
        have := hperm'.length_eq
        simp at this
      have hne_b : b ≠ [] := hne b (List.mem_cons_self ..)
      have hne_l1 : (c :: cs).flatten ≠ [] := by
        intro h; simp only [List.flatten_cons, List.append_eq_nil_iff] at h
        exact hne c (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h.1
      have hne_l2 : l₂.flatten ≠ [] := by
        cases l₂ with
        | nil => exact absurd rfl hl2_ne
        | cons d ds =>
          intro h; simp only [List.flatten_cons, List.append_eq_nil_iff] at h
          have hd_mem : d ∈ c :: cs := hperm'.mem_iff.mpr (List.mem_cons_self ..)
          exact hne d (List.mem_cons_of_mem _ hd_mem) h.1
      show evalWord Alg x (b ++ (c :: cs).flatten) = evalWord Alg x (b ++ l₂.flatten)
      rw [evalWord_append Alg x hne_b hne_l1, evalWord_append Alg x hne_b hne_l2]
      rw [ih (fun u hu => hne u (List.mem_cons_of_mem _ hu))
             (fun u hu => hcomp u (List.mem_cons_of_mem _ hu))]
  | swap b₁ b₂ l =>
    have hne1 : b₁ ≠ [] := hne b₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hne2 : b₂ ≠ [] := hne b₂ (List.mem_cons_self ..)
    have hc1 : Alg.inComp Gr.one (evalWord Alg x b₁) :=
      hcomp b₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc2 : Alg.inComp Gr.one (evalWord Alg x b₂) :=
      hcomp b₂ (List.mem_cons_self ..)
    cases l with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [evalWord_append Alg x hne2 hne1, evalWord_append Alg x hne1 hne2]
      exact Alg.zero_comp_comm _ _ hc2 hc1
    | cons c cs =>
      have hne_l : (c :: cs).flatten ≠ [] := by
        intro h; simp only [List.flatten_cons, List.append_eq_nil_iff] at h
        exact hne c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h.1
      have hne1l : b₁ ++ (c :: cs).flatten ≠ [] := fun h => hne1 (List.append_eq_nil_iff.mp h).1
      have hne2l : b₂ ++ (c :: cs).flatten ≠ [] := fun h => hne2 (List.append_eq_nil_iff.mp h).1
      show evalWord Alg x (b₂ ++ (b₁ ++ (c :: cs).flatten)) = evalWord Alg x (b₁ ++ (b₂ ++ (c :: cs).flatten))
      rw [evalWord_append Alg x hne2 hne1l, evalWord_append Alg x hne1 hne_l,
          evalWord_append Alg x hne1 hne2l, evalWord_append Alg x hne2 hne_l,
          ← Alg.mul_assoc, ← Alg.mul_assoc, Alg.zero_comp_comm _ _ hc2 hc1]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    have hne' : ∀ b ∈ _, b ≠ [] := fun b hb => hne b (hp₁.mem_iff.mpr hb)
    have hcomp' : ∀ b ∈ _, Alg.inComp Gr.one (evalWord Alg x b) :=
      fun b hb => hcomp b (hp₁.mem_iff.mpr hb)
    exact (ih₁ hne hcomp).trans (ih₂ hne' hcomp')

theorem evalWord_rebuild_const {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w}
    (Alg : GradedAssocAlgebra F Gr A) {n : Nat} (x : Fin n → A)
    (Pr Q : List (Fin n)) (B : List (List (Fin n))) (hBne : B ≠ [])
    (hne : ∀ b ∈ B, b ≠ [])
    (hcomp : ∀ b ∈ B, Alg.inComp Gr.one (evalWord Alg x b))
    {τ : List (Fin B.length)} (hτ : τ ∈ allPerms B.length) :
    evalWord Alg x (rebuild Pr Q B τ) = evalWord Alg x (rebuild Pr Q B (List.finRange B.length)) := by
  have hpos : 0 < B.length := by
    cases B with
    | nil => exact absurd rfl hBne
    | cons _ _ => exact Nat.zero_lt_succ _
  have hperm_τ : τ.Perm (List.finRange B.length) := by
    apply perm_of_nodup_iff ((mem_allPerms_iff _ _).mp hτ).2 (List.nodup_finRange _)
    intro j
    exact ⟨fun _ => List.mem_finRange j, fun _ => mem_allPerms_mem_elem hτ j⟩
  have hperm_B : (τ.map (fun j => B[j])).Perm ((List.finRange B.length).map (fun j => B[j])) :=
    hperm_τ.map (fun j => B[j])
  have hne_τ : ∀ b ∈ τ.map (fun j => B[j]), b ≠ [] := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact hne B[j] (List.getElem_mem _)
  have hcomp_τ : ∀ b ∈ τ.map (fun j => B[j]), Alg.inComp Gr.one (evalWord Alg x b) := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact hcomp B[j] (List.getElem_mem _)
  have hmid : evalWord Alg x (τ.map (fun j => B[j])).flatten =
      evalWord Alg x ((List.finRange B.length).map (fun j => B[j])).flatten :=
    evalWord_flatten_perm Alg x hperm_B hne_τ hcomp_τ
  have hne_mid1 : (τ.map (fun j => B[j])).flatten ≠ [] := by
    have h0 : (⟨0, hpos⟩ : Fin B.length) ∈ τ := mem_allPerms_mem_elem hτ ⟨0, hpos⟩
    intro h
    have hb0 : B[0] ∈ τ.map (fun j => B[j]) := List.mem_map.mpr ⟨⟨0, hpos⟩, h0, rfl⟩
    have hne0 := hne B[0] (List.getElem_mem _)
    rcases List.exists_mem_of_ne_nil _ hne0 with ⟨e, he⟩
    have hem : e ∈ (τ.map (fun j => B[j])).flatten := List.mem_flatten.mpr ⟨B[0], hb0, he⟩
    rw [h] at hem; simp at hem
  have hne_mid2 : ((List.finRange B.length).map (fun j => B[j])).flatten ≠ [] := by
    intro h
    have hb0 : B[0] ∈ (List.finRange B.length).map (fun j => B[j]) :=
      List.mem_map.mpr ⟨⟨0, hpos⟩, List.mem_finRange _, rfl⟩
    have hne0 := hne B[0] (List.getElem_mem _)
    rcases List.exists_mem_of_ne_nil _ hne0 with ⟨e, he⟩
    have hem : e ∈ ((List.finRange B.length).map (fun j => B[j])).flatten :=
      List.mem_flatten.mpr ⟨B[0], hb0, he⟩
    rw [h] at hem; simp at hem
  unfold rebuild
  -- Handle P empty/nonempty and Q empty/nonempty cleanly
  have hwrap : ∀ (u₁ u₂ : List (Fin n)), u₁ ≠ [] → u₂ ≠ [] →
      evalWord Alg x u₁ = evalWord Alg x u₂ →
      evalWord Alg x (Pr ++ u₁ ++ Q) = evalWord Alg x (Pr ++ u₂ ++ Q) := by
    intro u₁ u₂ hu₁ hu₂ heq
    cases Pr with
    | nil =>
      cases Q with
      | nil => simpa using heq
      | cons q qs =>
        simp only [List.nil_append]
        rw [evalWord_append Alg x hu₁ (fun h => by cases h),
            evalWord_append Alg x hu₂ (fun h => by cases h), heq]
    | cons pr prs =>
      cases Q with
      | nil =>
        simp only [List.append_nil]
        rw [evalWord_append Alg x (fun h => by cases h) hu₁,
            evalWord_append Alg x (fun h => by cases h) hu₂, heq]
      | cons q qs =>
        have h1 : (pr :: prs) ++ u₁ ≠ [] := fun h => by simp at h
        have h2 : (pr :: prs) ++ u₂ ≠ [] := fun h => by simp at h
        rw [evalWord_append Alg x h1 (fun h => by cases h),
            evalWord_append Alg x h2 (fun h => by cases h),
            evalWord_append Alg x (fun h => by cases h) hu₁,
            evalWord_append Alg x (fun h => by cases h) hu₂, heq]
  exact hwrap _ _ hne_mid1 hne_mid2 hmid

/-! ## Section 4: Prefix-Product Walk, Pigeonhole, and Canonical Return Decomposition -/

section PrefixWalk

variable {G : Type v} (Gr : FiniteGroup G)

/-- Total `G`-degree of a word of indices. -/
def wordDeg {n : Nat} (deg : Fin n → G) : List (Fin n) → G
  | [] => Gr.one
  | i :: rest => Gr.mul (deg i) (wordDeg deg rest)

theorem wordDeg_append {n : Nat} (deg : Fin n → G) (u v : List (Fin n)) :
    wordDeg Gr deg (u ++ v) = Gr.mul (wordDeg Gr deg u) (wordDeg Gr deg v) := by
  induction u with
  | nil => simp [wordDeg, Gr.one_mul]
  | cons i rest ih => simp [wordDeg, ih, Gr.mul_assoc]

/-- Left cancellation in a group. -/
theorem group_mul_left_cancel {a b c : G} (h : Gr.mul a b = Gr.mul a c) : b = c := by
  have h1 := congrArg (Gr.mul (Gr.inv a)) h
  rw [← Gr.mul_assoc, ← Gr.mul_assoc, Gr.inv_mul, Gr.one_mul, Gr.one_mul] at h1
  exact h1

/-- Non-initial prefix products starting from `cur`. -/
def prefixTail {n : Nat} (deg : Fin n → G) (cur : G) : List (Fin n) → List G
  | [] => []
  | i :: rest => Gr.mul cur (deg i) :: prefixTail deg (Gr.mul cur (deg i)) rest

/-- Full list of prefix products starting from `cur` (length = `l.length + 1`). -/
def prefixProds {n : Nat} (deg : Fin n → G) (cur : G) (l : List (Fin n)) : List G :=
  cur :: prefixTail Gr deg cur l

theorem prefixTail_length {n : Nat} (deg : Fin n → G) (cur : G) (l : List (Fin n)) :
    (prefixTail Gr deg cur l).length = l.length := by
  induction l generalizing cur with
  | nil => rfl
  | cons i rest ih => simp [prefixTail, ih]

theorem prefixProds_length {n : Nat} (deg : Fin n → G) (cur : G) (l : List (Fin n)) :
    (prefixProds Gr deg cur l).length = l.length + 1 := by
  simp [prefixProds, prefixTail_length]

theorem prefixTail_append {n : Nat} (deg : Fin n → G) (cur : G) (u v : List (Fin n)) :
    prefixTail Gr deg cur (u ++ v) =
      prefixTail Gr deg cur u ++ prefixTail Gr deg (Gr.mul cur (wordDeg Gr deg u)) v := by
  induction u generalizing cur with
  | nil => simp [prefixTail, wordDeg, Gr.mul_one]
  | cons i rest ih =>
    simp only [List.cons_append, prefixTail, wordDeg, ih, Gr.mul_assoc]

theorem prefixTail_flatten_unit {n : Nat} (deg : Fin n → G) (h : G) (bs : List (List (Fin n)))
    (hunit : ∀ b ∈ bs, wordDeg Gr deg b = Gr.one) :
    prefixTail Gr deg h bs.flatten = (bs.map (prefixTail Gr deg h)).flatten := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [List.flatten_cons, prefixTail_append, hunit b (List.mem_cons_self ..), Gr.mul_one]
    rw [ih (fun c hc => hunit c (List.mem_cons_of_mem _ hc))]
    rfl

theorem wordDeg_flatten_unit {n : Nat} (deg : Fin n → G) (bs : List (List (Fin n)))
    (hunit : ∀ b ∈ bs, wordDeg Gr deg b = Gr.one) :
    wordDeg Gr deg bs.flatten = Gr.one := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [List.flatten_cons, wordDeg_append, hunit b (List.mem_cons_self ..), Gr.one_mul]
    exact ih (fun c hc => hunit c (List.mem_cons_of_mem _ hc))

/-- Count occurrences of `g` in a list of group elements (using `Gr.toFin` for decidability). -/
def countG (g : G) (l : List G) : Nat :=
  (l.filter (fun x => decide (Gr.toFin x = Gr.toFin g))).length

theorem toFin_eq_iff (a b : G) : Gr.toFin a = Gr.toFin b ↔ a = b := by
  constructor
  · intro h
    have := congrArg Gr.fromFin h
    rwa [Gr.fromFin_toFin, Gr.fromFin_toFin] at this
  · intro h; rw [h]

theorem countG_append (g : G) (l₁ l₂ : List G) :
    countG Gr g (l₁ ++ l₂) = countG Gr g l₁ + countG Gr g l₂ := by
  simp [countG, List.filter_append, List.length_append]

theorem countG_perm (g : G) {l₁ l₂ : List G} (h : l₁.Perm l₂) :
    countG Gr g l₁ = countG Gr g l₂ := by
  unfold countG
  exact (h.filter _).length_eq

theorem sum_countG (l : List G) :
    ((List.finRange Gr.order).map (fun j => countG Gr (Gr.fromFin j) l)).sum = l.length := by
  induction l with
  | nil =>
    have h0 : ∀ (js : List (Fin Gr.order)), (js.map (fun j => countG Gr (Gr.fromFin j) [])).sum = 0 := by
      intro js
      induction js with
      | nil => rfl
      | cons _ rest ihj =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihj]
        rfl
    exact h0 _
  | cons x xs ih =>
    have hstep : ∀ (js : List (Fin Gr.order)), js.Nodup →
        (js.map (fun j => countG Gr (Gr.fromFin j) (x :: xs))).sum =
          (if Gr.toFin x ∈ js then 1 else 0) +
            (js.map (fun j => countG Gr (Gr.fromFin j) xs)).sum := by
      intro js
      induction js with
      | nil => intro _; simp
      | cons j rest ihj =>
        intro hnd
        have hndc := List.nodup_cons.mp hnd
        have ih' := ihj hndc.2
        simp only [List.map_cons, List.sum_cons]
        rw [ih']
        have hhead : countG Gr (Gr.fromFin j) (x :: xs) =
            (if Gr.toFin x = j then 1 else 0) + countG Gr (Gr.fromFin j) xs := by
          unfold countG
          simp only [List.filter_cons, Gr.toFin_fromFin]
          by_cases hxj : Gr.toFin x = j
          · simp [hxj]; omega
          · simp [hxj]
        rw [hhead]
        by_cases hxj : Gr.toFin x = j
        · simp only [hxj, ↓reduceIte, List.mem_cons, true_or, hndc.1]
          omega
        · simp only [hxj, ↓reduceIte, List.mem_cons, false_or]
          omega
    rw [hstep (List.finRange Gr.order) (List.nodup_finRange _)]
    simp only [List.mem_finRange, ↓reduceIte, ih, List.length_cons]
    omega

/-- Discrete pigeonhole principle on a list of natural numbers. -/
theorem pigeonhole_nat_list (L : List Nat) (p : Nat) (h : L.length * p < L.sum) :
    ∃ i, ∃ (hi : i < L.length), p + 1 ≤ L[i] := by
  induction L with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul] at h
    by_cases ha : p + 1 ≤ a
    · exact ⟨0, Nat.zero_lt_succ _, ha⟩
    · have hrest : rest.length * p < rest.sum := by omega
      rcases ih hrest with ⟨i, hi, hle⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi, hle⟩

/-- Find the first index `j : Fin Gr.order` with `countG Gr (Gr.fromFin j) l ≥ p + 1`. -/
def findHeavyAux (p : Nat) (l : List G) : List (Fin Gr.order) → Fin Gr.order
  | [] => ⟨0, Gr.order_pos⟩
  | j :: rest =>
    if p + 1 ≤ countG Gr (Gr.fromFin j) l then j else findHeavyAux p l rest

def firstHeavyIdx (p : Nat) (l : List G) : Fin Gr.order :=
  findHeavyAux Gr p l (List.finRange Gr.order)

theorem findHeavyAux_perm (p : Nat) {l₁ l₂ : List G} (hp : l₁.Perm l₂) (js : List (Fin Gr.order)) :
    findHeavyAux Gr p l₁ js = findHeavyAux Gr p l₂ js := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    simp only [findHeavyAux, countG_perm Gr (Gr.fromFin j) hp, ih]

theorem firstHeavyIdx_perm (p : Nat) {l₁ l₂ : List G} (hp : l₁.Perm l₂) :
    firstHeavyIdx Gr p l₁ = firstHeavyIdx Gr p l₂ :=
  findHeavyAux_perm Gr p hp (List.finRange Gr.order)

theorem firstHeavyIdx_spec (p : Nat) (l : List G) (hlen : Gr.order * p < l.length) :
    p + 1 ≤ countG Gr (Gr.fromFin (firstHeavyIdx Gr p l)) l := by
  have hsum : ((List.finRange Gr.order).map (fun j => countG Gr (Gr.fromFin j) l)).sum = l.length :=
    sum_countG Gr l
  have hlen' : ((List.finRange Gr.order).map (fun j => countG Gr (Gr.fromFin j) l)).length * p <
      ((List.finRange Gr.order).map (fun j => countG Gr (Gr.fromFin j) l)).sum := by
    rw [List.length_map, List.length_finRange, hsum]; exact hlen
  rcases pigeonhole_nat_list _ p hlen' with ⟨i, hi, hle⟩
  rw [List.length_map, List.length_finRange] at hi
  rw [List.getElem_map, List.getElem_finRange] at hle
  have hex : ∃ j ∈ List.finRange Gr.order, p + 1 ≤ countG Gr (Gr.fromFin j) l :=
    ⟨⟨i, hi⟩, List.mem_finRange _, hle⟩
  have haux : ∀ (js : List (Fin Gr.order)), (∃ j ∈ js, p + 1 ≤ countG Gr (Gr.fromFin j) l) →
      p + 1 ≤ countG Gr (Gr.fromFin (findHeavyAux Gr p l js)) l := by
    intro js
    induction js with
    | nil => rintro ⟨_, h, _⟩; simp at h
    | cons j rest ih =>
      rintro ⟨j₀, hj₀, hge⟩
      simp only [findHeavyAux]
      by_cases hj : p + 1 ≤ countG Gr (Gr.fromFin j) l
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        rcases List.mem_cons.mp hj₀ with rfl | hrest
        · exact absurd hge hj
        · exact ih ⟨j₀, hrest, hge⟩
  exact haux (List.finRange Gr.order) hex

/-! ### Canonical Splitting at Visits to `h` -/

/-- Split off the prefix before the first visit to `h` starting from `cur`. -/
def splitPrefix {n : Nat} (deg : Fin n → G) (h : G) (cur : G) :
    List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | i :: rest =>
    if Gr.toFin cur = Gr.toFin h then ([], i :: rest)
    else
      let (pr, r) := splitPrefix deg h (Gr.mul cur (deg i)) rest
      (i :: pr, r)

theorem prefixTail_mem_last {n : Nat} (deg : Fin n → G) (c : G) (u : List (Fin n)) (hu : u ≠ []) :
    Gr.mul c (wordDeg Gr deg u) ∈ prefixTail Gr deg c u := by
  induction u generalizing c with
  | nil => exact absurd rfl hu
  | cons a as iha =>
    cases as with
    | nil => simp [prefixTail, wordDeg, Gr.mul_one]
    | cons b bs =>
      have h1 := iha (Gr.mul c (deg a)) (fun h0 => by cases h0)
      show Gr.mul c (Gr.mul (deg a) (wordDeg Gr deg (b :: bs))) ∈
        Gr.mul c (deg a) :: prefixTail Gr deg (Gr.mul c (deg a)) (b :: bs)
      rw [← Gr.mul_assoc]
      exact List.mem_cons_of_mem _ h1

theorem countG_prefixProds_cons_ne {n : Nat} (deg : Fin n → G) (h cur : G)
    (i : Fin n) (rest : List (Fin n)) (hch : Gr.toFin cur ≠ Gr.toFin h) :
    countG Gr h (prefixProds Gr deg cur (i :: rest)) =
      countG Gr h (prefixProds Gr deg (Gr.mul cur (deg i)) rest) := by
  show (List.filter (fun x => decide (Gr.toFin x = Gr.toFin h))
      (cur :: prefixProds Gr deg (Gr.mul cur (deg i)) rest)).length =
    (List.filter (fun x => decide (Gr.toFin x = Gr.toFin h))
      (prefixProds Gr deg (Gr.mul cur (deg i)) rest)).length
  simp [hch]

theorem splitPrefix_spec {n : Nat} (deg : Fin n → G) (h cur : G) (l : List (Fin n))
    (hvis : 1 ≤ countG Gr h (prefixProds Gr deg cur l)) :
    let (pr, r) := splitPrefix Gr deg h cur l
    pr ++ r = l ∧ Gr.mul cur (wordDeg Gr deg pr) = h ∧
    countG Gr h (prefixProds Gr deg cur pr) = 1 := by
  induction l generalizing cur with
  | nil =>
    simp only [splitPrefix, List.nil_append, wordDeg, Gr.mul_one]
    simp only [prefixProds, prefixTail, countG, List.filter_cons, List.filter_nil] at hvis ⊢
    by_cases hch : Gr.toFin cur = Gr.toFin h
    · simp only [hch, decide_true, ↓reduceIte, List.length_cons, List.length_nil]
      exact ⟨trivial, (toFin_eq_iff Gr cur h).mp hch, trivial⟩
    · simp [hch] at hvis
  | cons i rest ih =>
    simp only [splitPrefix]
    by_cases hch : Gr.toFin cur = Gr.toFin h
    · simp only [hch, ↓reduceIte, List.nil_append, wordDeg, Gr.mul_one, prefixProds, prefixTail,
        countG, List.filter_cons, List.filter_nil, decide_true, List.length_cons, List.length_nil]
      exact ⟨trivial, (toFin_eq_iff Gr cur h).mp hch, trivial⟩
    · simp only [hch, ↓reduceIte]
      have hvis' : 1 ≤ countG Gr h (prefixProds Gr deg (Gr.mul cur (deg i)) rest) := by
        rwa [countG_prefixProds_cons_ne Gr deg h cur i rest hch] at hvis
      have ih' := ih (Gr.mul cur (deg i)) hvis'
      rcases hsp : splitPrefix Gr deg h (Gr.mul cur (deg i)) rest with ⟨pr, r⟩
      rw [hsp] at ih'
      rcases ih' with ⟨happ, hdeg, hcnt⟩
      refine ⟨by simp [happ], ?_, ?_⟩
      · simp only [wordDeg, ← Gr.mul_assoc, hdeg]
      · rw [countG_prefixProds_cons_ne Gr deg h cur i pr hch]
        exact hcnt

theorem splitPrefix_unique {n : Nat} (deg : Fin n → G) (h cur : G) (pr r : List (Fin n))
    (hdeg : Gr.mul cur (wordDeg Gr deg pr) = h)
    (hcnt : countG Gr h (prefixProds Gr deg cur pr) = 1) :
    splitPrefix Gr deg h cur (pr ++ r) = (pr, r) := by
  induction pr generalizing cur with
  | nil =>
    simp only [wordDeg, Gr.mul_one] at hdeg
    have hch : Gr.toFin cur = Gr.toFin h := by rw [hdeg]
    cases r with
    | nil => rfl
    | cons _ _ => simp [splitPrefix, hch]
  | cons i rest ih =>
    have hch : Gr.toFin cur ≠ Gr.toFin h := by
      intro heq
      have hlast : h ∈ prefixTail Gr deg cur (i :: rest) := by
        rw [← hdeg]
        exact prefixTail_mem_last Gr deg cur (i :: rest) (fun h0 => by cases h0)
      have hpos : 1 ≤ countG Gr h (prefixTail Gr deg cur (i :: rest)) := by
        have hf : h ∈ (prefixTail Gr deg cur (i :: rest)).filter (fun x => decide (Gr.toFin x = Gr.toFin h)) :=
          List.mem_filter.mpr ⟨hlast, decide_eq_true rfl⟩
        exact List.length_pos_of_mem hf
      simp only [prefixProds, countG, List.filter_cons, heq, decide_true, ↓reduceIte, List.length_cons] at hcnt
      unfold countG at hpos
      omega
    simp only [List.cons_append, splitPrefix, hch, ↓reduceIte]
    have hdeg' : Gr.mul (Gr.mul cur (deg i)) (wordDeg Gr deg rest) = h := by
      simpa [wordDeg, Gr.mul_assoc] using hdeg
    have hcnt' : countG Gr h (prefixProds Gr deg (Gr.mul cur (deg i)) rest) = 1 := by
      rwa [countG_prefixProds_cons_ne Gr deg h cur i rest hch] at hcnt
    rw [ih (Gr.mul cur (deg i)) hdeg' hcnt']

/-- Peel off the first nonempty primitive return to `h` from `cur`. -/
def splitReturn {n : Nat} (deg : Fin n → G) (h : G) (acc : List (Fin n)) (cur : G) :
    List (Fin n) → Option (List (Fin n) × List (Fin n))
  | [] => none
  | i :: rest =>
    let nxt := Gr.mul cur (deg i)
    if Gr.toFin nxt = Gr.toFin h then some (acc ++ [i], rest)
    else splitReturn deg h (acc ++ [i]) nxt rest

theorem splitReturn_some_spec {n : Nat} (deg : Fin n → G) (h : G)
    (acc : List (Fin n)) (cur : G) (l blk rest : List (Fin n))
    (hsome : splitReturn Gr deg h acc cur l = some (blk, rest)) :
    ∃ u : List (Fin n), u ≠ [] ∧ blk = acc ++ u ∧ u ++ rest = l ∧
      Gr.mul cur (wordDeg Gr deg u) = h ∧
      countG Gr h (prefixTail Gr deg cur u) = 1 := by
  induction l generalizing acc cur with
  | nil => simp [splitReturn] at hsome
  | cons i rs ih =>
    unfold splitReturn at hsome
    by_cases hEq : Gr.toFin (Gr.mul cur (deg i)) = Gr.toFin h
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      refine ⟨[i], (fun h0 => by cases h0), rfl, rfl, ?_, ?_⟩
      · simp only [wordDeg, Gr.mul_one]
        exact (toFin_eq_iff Gr _ _).mp hEq
      · simp only [prefixTail, countG, List.filter_cons, List.filter_nil, hEq, decide_true, ↓reduceIte,
          List.length_cons, List.length_nil]
    · simp only [hEq, ↓reduceIte] at hsome
      rcases ih (acc ++ [i]) (Gr.mul cur (deg i)) hsome with ⟨u, hune, hblk, happ, hdeg, hcnt⟩
      refine ⟨i :: u, (fun h0 => by cases h0), by simp [hblk], by simp [happ], ?_, ?_⟩
      · simp only [wordDeg, ← Gr.mul_assoc, hdeg]
      · simp only [prefixTail, countG, List.filter_cons, hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hcnt

theorem splitReturn_none_spec {n : Nat} (deg : Fin n → G) (h : G)
    (acc : List (Fin n)) (cur : G) (l : List (Fin n))
    (hnone : splitReturn Gr deg h acc cur l = none) :
    countG Gr h (prefixTail Gr deg cur l) = 0 := by
  induction l generalizing acc cur with
  | nil => rfl
  | cons i rs ih =>
    unfold splitReturn at hnone
    by_cases hEq : Gr.toFin (Gr.mul cur (deg i)) = Gr.toFin h
    · simp [hEq] at hnone
    · simp only [hEq, ↓reduceIte] at hnone
      simp only [prefixTail, countG, List.filter_cons, hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (acc ++ [i]) (Gr.mul cur (deg i)) hnone

theorem splitReturn_unique {n : Nat} (deg : Fin n → G) (h : G)
    (acc : List (Fin n)) (cur : G) (u rest : List (Fin n))
    (hune : u ≠ []) (hdeg : Gr.mul cur (wordDeg Gr deg u) = h)
    (hcnt : countG Gr h (prefixTail Gr deg cur u) = 1) :
    splitReturn Gr deg h acc cur (u ++ rest) = some (acc ++ u, rest) := by
  induction u generalizing acc cur with
  | nil => exact absurd rfl hune
  | cons i rs ih =>
    simp only [List.cons_append]
    unfold splitReturn
    cases rs with
    | nil =>
      simp only [wordDeg, Gr.mul_one] at hdeg
      have hEq : Gr.toFin (Gr.mul cur (deg i)) = Gr.toFin h := by rw [hdeg]
      simp [hEq]
    | cons j js =>
      have hne : Gr.toFin (Gr.mul cur (deg i)) ≠ Gr.toFin h := by
        intro hEq
        have hlast : h ∈ prefixTail Gr deg (Gr.mul cur (deg i)) (j :: js) := by
          have hdeg' : Gr.mul (Gr.mul cur (deg i)) (wordDeg Gr deg (j :: js)) = h := by
            simpa [wordDeg, Gr.mul_assoc] using hdeg
          rw [← hdeg']
          exact prefixTail_mem_last Gr deg _ (j :: js) (fun h0 => by cases h0)
        have hpos : 1 ≤ countG Gr h (prefixTail Gr deg (Gr.mul cur (deg i)) (j :: js)) := by
          have hf : h ∈ (prefixTail Gr deg (Gr.mul cur (deg i)) (j :: js)).filter
              (fun x => decide (Gr.toFin x = Gr.toFin h)) :=
            List.mem_filter.mpr ⟨hlast, decide_eq_true rfl⟩
          exact List.length_pos_of_mem hf
        have hcnt1 : countG Gr h (Gr.mul cur (deg i) :: prefixTail Gr deg (Gr.mul cur (deg i)) (j :: js)) = 1 := hcnt
        unfold countG at hcnt1 hpos
        simp only [List.filter_cons, hEq, decide_true, ↓reduceIte, List.length_cons] at hcnt1
        omega
      simp only [hne, ↓reduceIte]
      have hdeg' : Gr.mul (Gr.mul cur (deg i)) (wordDeg Gr deg (j :: js)) = h := by
        simpa [wordDeg, Gr.mul_assoc] using hdeg
      have hcnt' : countG Gr h (prefixTail Gr deg (Gr.mul cur (deg i)) (j :: js)) = 1 := by
        have hcnt1 : countG Gr h (Gr.mul cur (deg i) :: prefixTail Gr deg (Gr.mul cur (deg i)) (j :: js)) = 1 := hcnt
        unfold countG at hcnt1 ⊢
        simp only [List.filter_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnt1
        exact hcnt1
      have ih' := ih (acc ++ [i]) (Gr.mul cur (deg i)) (fun h0 => by cases h0) hdeg' hcnt'
      simpa [List.append_assoc] using ih'

theorem splitReturn_none_of_zero {n : Nat} (deg : Fin n → G) (h : G)
    (acc : List (Fin n)) (cur : G) (q : List (Fin n))
    (hcnt : countG Gr h (prefixTail Gr deg cur q) = 0) :
    splitReturn Gr deg h acc cur q = none := by
  induction q generalizing acc cur with
  | nil => rfl
  | cons i rs ih =>
    unfold splitReturn
    have hne : Gr.toFin (Gr.mul cur (deg i)) ≠ Gr.toFin h := by
      intro hEq
      have hcnt1 : countG Gr h (Gr.mul cur (deg i) :: prefixTail Gr deg (Gr.mul cur (deg i)) rs) = 0 := hcnt
      unfold countG at hcnt1
      simp only [List.filter_cons, hEq, decide_true, ↓reduceIte, List.length_cons] at hcnt1
      omega
    simp only [hne, ↓reduceIte]
    have hcnt' : countG Gr h (prefixTail Gr deg (Gr.mul cur (deg i)) rs) = 0 := by
      have hcnt1 : countG Gr h (Gr.mul cur (deg i) :: prefixTail Gr deg (Gr.mul cur (deg i)) rs) = 0 := hcnt
      unfold countG at hcnt1 ⊢
      simp only [List.filter_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hcnt1
      exact hcnt1
    exact ih (acc ++ [i]) (Gr.mul cur (deg i)) hcnt'

/-- Fuel-bounded primitive return splitter (structurally recursive on `fuel`). -/
def splitBlocksAux {n : Nat} (deg : Fin n → G) (h : G) :
    Nat → List (Fin n) → List (List (Fin n)) × List (Fin n)
  | 0, l => ([], l)
  | fuel + 1, l =>
    match splitReturn Gr deg h [] h l with
    | none => ([], l)
    | some (blk, rest) =>
      let (blks, q) := splitBlocksAux deg h fuel rest
      (blk :: blks, q)

/-- Repeatedly peel off all primitive returns to `h`, returning `(blocks, suffix)`. -/
def splitBlocks {n : Nat} (deg : Fin n → G) (h : G) (l : List (Fin n)) :
    List (List (Fin n)) × List (Fin n) :=
  splitBlocksAux Gr deg h l.length l

/-- Predicate characterizing a valid primitive return block to `h`. -/
def IsPrimReturn {n : Nat} (deg : Fin n → G) (h : G) (b : List (Fin n)) : Prop :=
  b ≠ [] ∧ wordDeg Gr deg b = Gr.one ∧ countG Gr h (prefixTail Gr deg h b) = 1

theorem splitBlocksAux_spec {n : Nat} (deg : Fin n → G) (h : G) (fuel : Nat) (l : List (Fin n))
    (hle : l.length ≤ fuel) :
    let (bs, q) := splitBlocksAux Gr deg h fuel l
    bs.flatten ++ q = l ∧
    (∀ b ∈ bs, IsPrimReturn Gr deg h b) ∧
    countG Gr h (prefixTail Gr deg h q) = 0 ∧
    bs.length = countG Gr h (prefixTail Gr deg h l) := by
  induction fuel generalizing l with
  | zero =>
    cases l with
    | nil => simp [splitBlocksAux, countG, prefixTail]
    | cons _ _ => simp at hle
  | succ f ih =>
    simp only [splitBlocksAux]
    cases hres : splitReturn Gr deg h [] h l with
    | none =>
      have h0 := splitReturn_none_spec Gr deg h [] h l hres
      exact ⟨by simp, fun _ hm => by simp at hm, h0, by simp [h0]⟩
    | some pair =>
      rcases pair with ⟨blk, rest⟩
      dsimp only
      rcases splitReturn_some_spec Gr deg h [] h l blk rest hres with ⟨u, hune, hblk, happ, hdeg, hcnt⟩
      simp only [List.nil_append] at hblk
      subst hblk
      have hulen : 0 < blk.length := by cases blk with | nil => exact absurd rfl hune | cons _ _ => exact Nat.zero_lt_succ _
      have hrest_le : rest.length ≤ f := by
        have := congrArg List.length happ
        simp only [List.length_append] at this
        omega
      have ih' := ih rest hrest_le
      rcases hsb : splitBlocksAux Gr deg h f rest with ⟨blks, q⟩
      rw [hsb] at ih'
      dsimp only at ih' ⊢
      rcases ih' with ⟨happ_r, hprim_r, hq0, hlen_r⟩
      have hunit_u : wordDeg Gr deg blk = Gr.one := by
        apply group_mul_left_cancel Gr (a := h)
        rw [hdeg, Gr.mul_one]
      refine ⟨by simp [List.flatten_cons, happ_r, happ], ?_, hq0, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hbr
        · exact ⟨hune, hunit_u, hcnt⟩
        · exact hprim_r b hbr
      · rw [← happ, prefixTail_append, hunit_u, Gr.mul_one, countG_append, hcnt, ← hlen_r]
        simp [Nat.add_comm]

theorem splitBlocks_spec {n : Nat} (deg : Fin n → G) (h : G) (l : List (Fin n)) :
    let (bs, q) := splitBlocks Gr deg h l
    bs.flatten ++ q = l ∧
    (∀ b ∈ bs, IsPrimReturn Gr deg h b) ∧
    countG Gr h (prefixTail Gr deg h q) = 0 ∧
    bs.length = countG Gr h (prefixTail Gr deg h l) :=
  splitBlocksAux_spec Gr deg h l.length l (Nat.le_refl _)

theorem splitBlocksAux_unique {n : Nat} (deg : Fin n → G) (h : G) (fuel : Nat)
    (bs : List (List (Fin n))) (q : List (Fin n))
    (hle : (bs.flatten ++ q).length ≤ fuel)
    (hprim : ∀ b ∈ bs, IsPrimReturn Gr deg h b)
    (hq : countG Gr h (prefixTail Gr deg h q) = 0) :
    splitBlocksAux Gr deg h fuel (bs.flatten ++ q) = (bs, q) := by
  induction bs generalizing fuel with
  | nil =>
    simp only [List.flatten_nil, List.nil_append]
    cases fuel with
    | zero => rfl
    | succ f =>
      simp only [splitBlocksAux, splitReturn_none_of_zero Gr deg h [] h q hq]
  | cons b rest ih =>
    rcases hprim b (List.mem_cons_self ..) with ⟨hbne, hunit, hcnt⟩
    have hblen : 0 < b.length := by cases b with | nil => exact absurd rfl hbne | cons _ _ => exact Nat.zero_lt_succ _
    cases fuel with
    | zero =>
      simp only [List.flatten_cons, List.length_append] at hle
      omega
    | succ f =>
      rw [List.flatten_cons, List.append_assoc]
      simp only [splitBlocksAux]
      have hdeg : Gr.mul h (wordDeg Gr deg b) = h := by rw [hunit, Gr.mul_one]
      have hsome := splitReturn_unique Gr deg h [] h b (rest.flatten ++ q) hbne hdeg hcnt
      simp only [List.nil_append] at hsome
      rw [hsome]
      dsimp only
      have hle' : (rest.flatten ++ q).length ≤ f := by
        simp only [List.flatten_cons, List.length_append] at hle ⊢
        omega
      rw [ih f hle' (fun c hc => hprim c (List.mem_cons_of_mem _ hc))]

theorem splitBlocks_unique {n : Nat} (deg : Fin n → G) (h : G)
    (bs : List (List (Fin n))) (q : List (Fin n))
    (hprim : ∀ b ∈ bs, IsPrimReturn Gr deg h b)
    (hq : countG Gr h (prefixTail Gr deg h q) = 0) :
    splitBlocks Gr deg h (bs.flatten ++ q) = (bs, q) :=
  splitBlocksAux_unique Gr deg h (bs.flatten ++ q).length bs q (Nat.le_refl _) hprim hq

end PrefixWalk

/-! ## Section 5: Canonical Block Sorting, Orbit Partition, Multilinearity, and Main Theorems -/

/-- Head value of a block (used to canonically sort pairwise disjoint nonempty blocks). -/
def headVal {n : Nat} : List (Fin n) → Nat
  | [] => 0
  | x :: _ => x.val

/-- Insertion sort step for blocks by `headVal`. -/
def insertBlock {n : Nat} (b : List (Fin n)) : List (List (Fin n)) → List (List (Fin n))
  | [] => [b]
  | c :: cs => if headVal b ≤ headVal c then b :: c :: cs else c :: insertBlock b cs

/-- Canonical sorting of blocks by `headVal`. -/
def sortBlocks {n : Nat} : List (List (Fin n)) → List (List (Fin n))
  | [] => []
  | b :: bs => insertBlock b (sortBlocks bs)

theorem insertBlock_perm {n : Nat} (b : List (Fin n)) (bs : List (List (Fin n))) :
    (insertBlock b bs).Perm (b :: bs) := by
  induction bs with
  | nil => exact List.Perm.refl _
  | cons c cs ih =>
    simp only [insertBlock]
    split
    · exact List.Perm.refl _
    · exact List.Perm.trans (List.Perm.cons c ih) (List.Perm.swap b c cs)

theorem sortBlocks_perm {n : Nat} (bs : List (List (Fin n))) :
    (sortBlocks bs).Perm bs := by
  induction bs with
  | nil => exact List.Perm.nil
  | cons b bs ih =>
    exact List.Perm.trans (insertBlock_perm b (sortBlocks bs)) (List.Perm.cons b ih)

theorem insertBlock_sorted {n : Nat} (b : List (Fin n)) (bs : List (List (Fin n)))
    (hsort : bs.Pairwise (fun x y => headVal x < headVal y))
    (hdist : ∀ c ∈ bs, headVal b ≠ headVal c) :
    (insertBlock b bs).Pairwise (fun x y => headVal x < headVal y) := by
  induction bs with
  | nil => simp [insertBlock]
  | cons c cs ih =>
    simp only [insertBlock]
    have hpc := List.pairwise_cons.mp hsort
    have hbc : headVal b ≠ headVal c := hdist c (List.mem_cons_self ..)
    split
    · rename_i hle
      have hlt : headVal b < headVal c := by omega
      rw [List.pairwise_cons]
      refine ⟨?_, hsort⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hycs
      · exact hlt
      · exact Nat.lt_trans hlt (hpc.1 y hycs)
    · rename_i hgt
      have hlt : headVal c < headVal b := by omega
      rw [List.pairwise_cons]
      refine ⟨?_, ih hpc.2 (fun d hd => hdist d (List.mem_cons_of_mem _ hd))⟩
      intro y hy
      have hy' : y ∈ b :: cs := (insertBlock_perm b cs).mem_iff.mp hy
      rcases List.mem_cons.mp hy' with rfl | hycs
      · exact hlt
      · exact hpc.1 y hycs

theorem sortBlocks_sorted {n : Nat} (bs : List (List (Fin n)))
    (hdist : bs.Pairwise (fun x y => headVal x ≠ headVal y)) :
    (sortBlocks bs).Pairwise (fun x y => headVal x < headVal y) := by
  induction bs with
  | nil => simp [sortBlocks]
  | cons b rest ih =>
    have hpc := List.pairwise_cons.mp hdist
    apply insertBlock_sorted b (sortBlocks rest) (ih hpc.2)
    intro c hc
    exact hpc.1 c ((sortBlocks_perm rest).mem_iff.mp hc)

theorem eq_of_perm_sorted_blocks {n : Nat} {bs₁ bs₂ : List (List (Fin n))}
    (hperm : bs₁.Perm bs₂)
    (hs₁ : bs₁.Pairwise (fun x y => headVal x < headVal y))
    (hs₂ : bs₂.Pairwise (fun x y => headVal x < headVal y)) :
    bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil => exact List.Perm.nil_eq hperm
  | cons a rest₁ ih =>
    cases bs₂ with
    | nil => exact absurd hperm.symm (by intro h; have := h.length_eq; simp at this)
    | cons b rest₂ =>
      have hp1 := List.pairwise_cons.mp hs₁
      have hp2 := List.pairwise_cons.mp hs₂
      have hab : a = b := by
        have ha_in : a ∈ b :: rest₂ := hperm.mem_iff.mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: rest₁ := hperm.mem_iff.mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_r2
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_r1
          · rfl
          · have h1 : headVal b < headVal a := hp2.1 a ha_r2
            have h2 : headVal a < headVal b := hp1.1 b hb_r1
            omega
      subst hab
      exact congrArg (a :: ·) (ih (List.Perm.cons_inv hperm) hp1.2 hp2.2)

theorem sortBlocks_eq_of_perm {n : Nat} {bs₁ bs₂ : List (List (Fin n))}
    (hperm : bs₁.Perm bs₂)
    (hdist₁ : bs₁.Pairwise (fun x y => headVal x ≠ headVal y))
    (hdist₂ : bs₂.Pairwise (fun x y => headVal x ≠ headVal y)) :
    sortBlocks bs₁ = sortBlocks bs₂ := by
  apply eq_of_perm_sorted_blocks
  · exact List.Perm.trans (sortBlocks_perm bs₁) (List.Perm.trans hperm (sortBlocks_perm bs₂).symm)
  · exact sortBlocks_sorted bs₁ hdist₁
  · exact sortBlocks_sorted bs₂ hdist₂

theorem nodup_flatten_blocks_disjoint {n : Nat} (B : List (List (Fin n)))
    (hnd : B.flatten.Nodup) : BlocksDisjoint B := by
  induction B with
  | nil => intro i; exact Fin.elim0 i
  | cons b rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    intro i j hij x hx y hy
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    cases iv with
    | zero =>
      cases jv with
      | zero => exact absurd rfl hij
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        have hmem_flat : y ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest[j'], List.getElem_mem hj', hy⟩
        exact hnd.2.2 x hx y hmem_flat
    | succ i' =>
      cases jv with
      | zero =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hmem_flat : x ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest[i'], List.getElem_mem hi', hx⟩
        exact fun h => hnd.2.2 y hy x hmem_flat h.symm
      | succ j' =>
        have hij' : (⟨i', Nat.lt_of_succ_lt_succ hi⟩ : Fin rest.length) ≠
            ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := fun h => hij (Fin.ext (congrArg (· + 1) (congrArg Fin.val h)))
        exact ih hnd.2.1 ⟨i', _⟩ ⟨j', _⟩ hij' x hx y hy

theorem nodup_flatten_headVal_pairwise {n : Nat} (B : List (List (Fin n)))
    (hne : ∀ b ∈ B, b ≠ []) (hnd : B.flatten.Nodup) :
    B.Pairwise (fun x y => headVal x ≠ headVal y) := by
  induction B with
  | nil => exact List.Pairwise.nil
  | cons b rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rw [List.pairwise_cons]
    refine ⟨?_, ih (fun c hc => hne c (List.mem_cons_of_mem _ hc)) hnd.2.1⟩
    intro c hc
    have hnb : b ≠ [] := hne b (List.mem_cons_self ..)
    have hnc : c ≠ [] := hne c (List.mem_cons_of_mem _ hc)
    cases b with
    | nil => exact absurd rfl hnb
    | cons x xs =>
      cases c with
      | nil => exact absurd rfl hnc
      | cons y ys =>
        intro heq
        have hxy : x = y := Fin.ext heq
        have hy_flat : y ∈ rest.flatten := List.mem_flatten.mpr ⟨y :: ys, hc, List.mem_cons_self ..⟩
        exact hnd.2.2 x (List.mem_cons_self ..) y hy_flat hxy

/-! ### Orbit Key and Orbit Characterization -/

/-- Canonical orbit key identifying an `S_m`-orbit of permutations. -/
structure OrbitKey (n k : Nat) where
  hIdx : Fin k
  pr : List (Fin n)
  blocks : List (List (Fin n))
  suf : List (Fin n)
  deriving DecidableEq

/-- Compute the canonical orbit key of a permutation `l`. -/
def orbitKey {G : Type v} (Gr : FiniteGroup G) (p : Nat) {n : Nat}
    (deg : Fin n → G) (l : List (Fin n)) : OrbitKey n Gr.order :=
  let hIdx := firstHeavyIdx Gr p (prefixProds Gr deg Gr.one l)
  let h := Gr.fromFin hIdx
  let (pr, r) := splitPrefix Gr deg h Gr.one l
  let (bs, suf) := splitBlocks Gr deg h r
  ⟨hIdx, pr, sortBlocks bs, suf⟩

theorem flatten_perm_of_perm {α : Type _} {l₁ l₂ : List (List α)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact List.Perm.append_left x ih
  | swap x y l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact List.Perm.append_right l.flatten List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem orbit_rebuild_props {G : Type v} (Gr : FiniteGroup G) (p : Nat)
    (deg : Fin (Gr.order * p) → G) {l₀ pr suf : List (Fin (Gr.order * p))}
    {bs : List (List (Fin (Gr.order * p)))} {hIdx : Fin Gr.order}
    (hl₀ : l₀ ∈ allPerms (Gr.order * p))
    (hhIdx : hIdx = firstHeavyIdx Gr p (prefixProds Gr deg Gr.one l₀))
    (hpr_deg : Gr.mul Gr.one (wordDeg Gr deg pr) = Gr.fromFin hIdx)
    (hpr_cnt : countG Gr (Gr.fromFin hIdx) (prefixProds Gr deg Gr.one pr) = 1)
    (hbs_prim : ∀ b ∈ bs, IsPrimReturn Gr deg (Gr.fromFin hIdx) b)
    (hsuf_cnt : countG Gr (Gr.fromFin hIdx) (prefixTail Gr deg (Gr.fromFin hIdx) suf) = 0)
    (hl₀_eq : pr ++ bs.flatten ++ suf = l₀)
    {τ : List (Fin (sortBlocks bs).length)} (hτ : τ ∈ allPerms (sortBlocks bs).length) :
    rebuild pr suf (sortBlocks bs) τ ∈ allPerms (Gr.order * p) ∧
    orbitKey Gr p deg (rebuild pr suf (sortBlocks bs) τ) =
      ⟨hIdx, pr, sortBlocks bs, suf⟩ := by
  let h := Gr.fromFin hIdx
  let B := sortBlocks bs
  have hl₀_len : l₀.length = Gr.order * p := ((mem_allPerms_iff _ l₀).mp hl₀).1
  have hl₀_nd : l₀.Nodup := ((mem_allPerms_iff _ l₀).mp hl₀).2
  have hB_prim : ∀ b ∈ B, IsPrimReturn Gr deg h b :=
    fun b hb => hbs_prim b ((sortBlocks_perm bs).mem_iff.mp hb)
  have hB_ne : ∀ b ∈ B, b ≠ [] := fun b hb => (hB_prim b hb).1
  have hB_unit : ∀ b ∈ B, wordDeg Gr deg b = Gr.one := fun b hb => (hB_prim b hb).2.1
  have hB_flat_perm : B.flatten.Perm bs.flatten := flatten_perm_of_perm (sortBlocks_perm bs)
  have hB_flat_nd : B.flatten.Nodup := by
    have hnd_bs : bs.flatten.Nodup := by
      rw [← hl₀_eq] at hl₀_nd
      exact (List.nodup_append.mp (List.nodup_append.mp hl₀_nd).1).2.1
    exact (hB_flat_perm.nodup_iff).mpr hnd_bs
  have hB_head_pw : B.Pairwise (fun x y => headVal x ≠ headVal y) :=
    nodup_flatten_headVal_pairwise B hB_ne hB_flat_nd
  have hperm_τ : τ.Perm (List.finRange B.length) := by
    apply perm_of_nodup_iff ((mem_allPerms_iff _ _).mp hτ).2 (List.nodup_finRange _)
    intro j; exact ⟨fun _ => List.mem_finRange j, fun _ => mem_allPerms_mem_elem hτ j⟩
  have hB_fin : (List.finRange B.length).map (fun j => B[j]) = B := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro i hi1 hi2; simp [List.getElem_finRange]
  have hperm_Bτ : (τ.map (fun j => B[j])).Perm B :=
    List.Perm.trans (hperm_τ.map (fun j => B[j])) (List.Perm.of_eq hB_fin)
  have hperm_Bτ_bs : (τ.map (fun j => B[j])).Perm bs :=
    hperm_Bτ.trans (sortBlocks_perm bs)
  have hperm_word : (rebuild pr suf B τ).Perm l₀ := by
    rw [← hl₀_eq]
    unfold rebuild
    exact List.Perm.append_right suf (List.Perm.append_left pr (flatten_perm_of_perm hperm_Bτ_bs))
  have hmem_n : rebuild pr suf B τ ∈ allPerms (Gr.order * p) := by
    rw [mem_allPerms_iff]
    exact ⟨by rw [hperm_word.length_eq, hl₀_len], (hperm_word.nodup_iff).mpr hl₀_nd⟩
  have hBτ_unit : ∀ b ∈ τ.map (fun j => B[j]), wordDeg Gr deg b = Gr.one :=
    fun b hb => hB_unit b (hperm_Bτ.mem_iff.mp hb)
  have hbs_unit : ∀ b ∈ bs, wordDeg Gr deg b = Gr.one := fun b hb => (hbs_prim b hb).2.1
  have hpp_l₀ : prefixProds Gr deg Gr.one l₀ =
      prefixProds Gr deg Gr.one pr ++ (bs.map (prefixTail Gr deg h)).flatten ++ prefixTail Gr deg h suf := by
    rw [← hl₀_eq]
    simp only [prefixProds, List.cons_append, List.append_assoc, prefixTail_append, hpr_deg]
    rw [prefixTail_flatten_unit Gr deg h bs hbs_unit, wordDeg_flatten_unit Gr deg bs hbs_unit, Gr.mul_one]
  have hpp_reb : prefixProds Gr deg Gr.one (rebuild pr suf B τ) =
      prefixProds Gr deg Gr.one pr ++ ((τ.map (fun j => B[j])).map (prefixTail Gr deg h)).flatten ++
        prefixTail Gr deg h suf := by
    unfold rebuild
    simp only [prefixProds, List.cons_append, List.append_assoc, prefixTail_append, hpr_deg]
    rw [prefixTail_flatten_unit Gr deg h _ hBτ_unit, wordDeg_flatten_unit Gr deg _ hBτ_unit, Gr.mul_one]
  have hpp_perm : (prefixProds Gr deg Gr.one (rebuild pr suf B τ)).Perm (prefixProds Gr deg Gr.one l₀) := by
    rw [hpp_reb, hpp_l₀]
    exact List.Perm.append_right _ (List.Perm.append_left _ (flatten_perm_of_perm (hperm_Bτ_bs.map _)))
  have hheavy_eq : firstHeavyIdx Gr p (prefixProds Gr deg Gr.one (rebuild pr suf B τ)) = hIdx := by
    rw [hhIdx]; exact firstHeavyIdx_perm Gr p hpp_perm
  have hsp_reb : splitPrefix Gr deg h Gr.one (rebuild pr suf B τ) =
      (pr, (τ.map (fun j => B[j])).flatten ++ suf) := by
    unfold rebuild
    rw [List.append_assoc]
    exact splitPrefix_unique Gr deg h Gr.one pr _ hpr_deg hpr_cnt
  have hBτ_prim : ∀ b ∈ τ.map (fun j => B[j]), IsPrimReturn Gr deg h b :=
    fun b hb => hB_prim b (hperm_Bτ.mem_iff.mp hb)
  have hsb_reb : splitBlocks Gr deg h ((τ.map (fun j => B[j])).flatten ++ suf) =
      (τ.map (fun j => B[j]), suf) :=
    splitBlocks_unique Gr deg h (τ.map (fun j => B[j])) suf hBτ_prim hsuf_cnt
  have hBτ_nd_flat : (τ.map (fun j => B[j])).flatten.Nodup :=
    ((flatten_perm_of_perm hperm_Bτ).nodup_iff).mpr hB_flat_nd
  have hBτ_head_pw : (τ.map (fun j => B[j])).Pairwise (fun x y => headVal x ≠ headVal y) :=
    nodup_flatten_headVal_pairwise _ (fun b hb => (hBτ_prim b hb).1) hBτ_nd_flat
  have hsort_eq : sortBlocks (τ.map (fun j => B[j])) = B := by
    have h1 := sortBlocks_eq_of_perm hperm_Bτ hBτ_head_pw hB_head_pw
    have hB_idem : sortBlocks B = B := by
      apply eq_of_perm_sorted_blocks (sortBlocks_perm B) (sortBlocks_sorted B hB_head_pw)
      exact sortBlocks_sorted bs (nodup_flatten_headVal_pairwise bs (fun b hb => (hbs_prim b hb).1)
        ((hB_flat_perm.nodup_iff).mp hB_flat_nd))
    rw [h1, hB_idem]
  refine ⟨hmem_n, ?_⟩
  change orbitKey Gr p deg (rebuild pr suf B τ) = ⟨hIdx, pr, B, suf⟩
  unfold orbitKey
  dsimp only
  rw [hheavy_eq]
  change OrbitKey.mk hIdx (splitPrefix Gr deg h Gr.one (rebuild pr suf B τ)).1
    (sortBlocks (splitBlocks Gr deg h (splitPrefix Gr deg h Gr.one (rebuild pr suf B τ)).2).1)
    (splitBlocks Gr deg h (splitPrefix Gr deg h Gr.one (rebuild pr suf B τ)).2).2 = ⟨hIdx, pr, B, suf⟩
  rw [hsp_reb, hsb_reb, hsort_eq]

theorem orbit_rebuild_inj {G : Type v} (Gr : FiniteGroup G) {n : Nat}
    (deg : Fin n → G) (h : G) (pr suf : List (Fin n)) (B : List (List (Fin n)))
    (hpr_deg : Gr.mul Gr.one (wordDeg Gr deg pr) = h)
    (hpr_cnt : countG Gr h (prefixProds Gr deg Gr.one pr) = 1)
    (hB_prim : ∀ b ∈ B, IsPrimReturn Gr deg h b)
    (hB_disj : BlocksDisjoint B)
    (hsuf_cnt : countG Gr h (prefixTail Gr deg h suf) = 0)
    {τ₁ τ₂ : List (Fin B.length)}
    (heq : rebuild pr suf B τ₁ = rebuild pr suf B τ₂) : τ₁ = τ₂ := by
  have hB_ne : ∀ b ∈ B, b ≠ [] := fun b hb => (hB_prim b hb).1
  have hprim₁ : ∀ b ∈ τ₁.map (fun j => B[j]), IsPrimReturn Gr deg h b := by
    intro b hb; rcases List.mem_map.mp hb with ⟨j, _, rfl⟩; exact hB_prim B[j] (List.getElem_mem _)
  have hprim₂ : ∀ b ∈ τ₂.map (fun j => B[j]), IsPrimReturn Gr deg h b := by
    intro b hb; rcases List.mem_map.mp hb with ⟨j, _, rfl⟩; exact hB_prim B[j] (List.getElem_mem _)
  have hsp₁ : splitPrefix Gr deg h Gr.one (rebuild pr suf B τ₁) = (pr, (τ₁.map (fun j => B[j])).flatten ++ suf) := by
    unfold rebuild; rw [List.append_assoc]; exact splitPrefix_unique Gr deg h Gr.one pr _ hpr_deg hpr_cnt
  have hsp₂ : splitPrefix Gr deg h Gr.one (rebuild pr suf B τ₂) = (pr, (τ₂.map (fun j => B[j])).flatten ++ suf) := by
    unfold rebuild; rw [List.append_assoc]; exact splitPrefix_unique Gr deg h Gr.one pr _ hpr_deg hpr_cnt
  have hr_eq : (τ₁.map (fun j => B[j])).flatten ++ suf = (τ₂.map (fun j => B[j])).flatten ++ suf := by
    have := congrArg (fun l => (splitPrefix Gr deg h Gr.one l).2) heq
    rwa [hsp₁, hsp₂] at this
  have hsb₁ := splitBlocks_unique Gr deg h (τ₁.map (fun j => B[j])) suf hprim₁ hsuf_cnt
  have hsb₂ := splitBlocks_unique Gr deg h (τ₂.map (fun j => B[j])) suf hprim₂ hsuf_cnt
  have hmap_eq : τ₁.map (fun j => B[j]) = τ₂.map (fun j => B[j]) := by
    have := congrArg (fun l => (splitBlocks Gr deg h l).1) hr_eq
    rwa [hsb₁, hsb₂] at this
  have hB_inj : ∀ i j : Fin B.length, B[i] = B[j] → i = j := by
    intro i j hBij
    apply Classical.byContradiction
    intro hne
    have hne_i : B[i] ≠ [] := hB_ne B[i] (List.getElem_mem _)
    rcases List.exists_mem_of_ne_nil _ hne_i with ⟨x, hx⟩
    exact hB_disj i j hne x hx x (hBij ▸ hx) rfl
  have hlist_inj : ∀ (u v : List (Fin B.length)), u.map (fun j => B[j]) = v.map (fun j => B[j]) → u = v := by
    intro u
    induction u with
    | nil => intro v hv; cases v with | nil => rfl | cons _ _ => simp at hv
    | cons a as ihu =>
      intro v hv
      cases v with
      | nil => simp at hv
      | cons c cs =>
        simp only [List.map_cons, List.cons.injEq] at hv
        rw [hB_inj a c hv.1, ihu cs hv.2]
  exact hlist_inj τ₁ τ₂ hmap_eq

theorem orbit_filter_perm {G : Type v} (Gr : FiniteGroup G) (p : Nat)
    (deg : Fin (Gr.order * p) → G) {l₀ : List (Fin (Gr.order * p))}
    (hl₀ : l₀ ∈ allPerms (Gr.order * p)) :
    let K := orbitKey Gr p deg l₀
    p ≤ K.blocks.length ∧
    BlocksDisjoint K.blocks ∧
    (∀ b ∈ K.blocks, IsPrimReturn Gr deg (Gr.fromFin K.hIdx) b) ∧
    ((allPerms (Gr.order * p)).filter (fun l => decide (orbitKey Gr p deg l = K))).Perm
      ((allPerms K.blocks.length).map (rebuild K.pr K.suf K.blocks)) := by
  let hIdx := firstHeavyIdx Gr p (prefixProds Gr deg Gr.one l₀)
  let h := Gr.fromFin hIdx
  rcases hsp : splitPrefix Gr deg h Gr.one l₀ with ⟨pr, r⟩
  rcases hsb : splitBlocks Gr deg h r with ⟨bs, suf⟩
  let B := sortBlocks bs
  have hK_eq : orbitKey Gr p deg l₀ = ⟨hIdx, pr, B, suf⟩ := by
    simp only [orbitKey, hIdx, h, hsp, hsb, B]
  have hl₀_len : l₀.length = Gr.order * p := ((mem_allPerms_iff _ l₀).mp hl₀).1
  have hl₀_nd : l₀.Nodup := ((mem_allPerms_iff _ l₀).mp hl₀).2
  have hheavy : p + 1 ≤ countG Gr h (prefixProds Gr deg Gr.one l₀) := by
    apply firstHeavyIdx_spec Gr p (prefixProds Gr deg Gr.one l₀)
    rw [prefixProds_length, hl₀_len]
    omega
  have hsp_spec := splitPrefix_spec Gr deg h Gr.one l₀ (by omega)
  rw [hsp] at hsp_spec
  rcases hsp_spec with ⟨hpr_app, hpr_deg, hpr_cnt⟩
  have hsb_spec := splitBlocks_spec Gr deg h r
  rw [hsb] at hsb_spec
  rcases hsb_spec with ⟨hbs_app, hbs_prim, hsuf_cnt, hbs_len⟩
  have hcnt_total : countG Gr h (prefixProds Gr deg Gr.one l₀) = 1 + bs.length := by
    have hpp : prefixProds Gr deg Gr.one l₀ =
        prefixProds Gr deg Gr.one pr ++ prefixTail Gr deg h r := by
      rw [← hpr_app]
      simp only [prefixProds, List.cons_append, prefixTail_append, hpr_deg]
    rw [hpp, countG_append, hpr_cnt, hbs_len]
  have hm_ge : p ≤ B.length := by
    rw [(sortBlocks_perm bs).length_eq]; omega
  have hB_prim : ∀ b ∈ B, IsPrimReturn Gr deg h b :=
    fun b hb => hbs_prim b ((sortBlocks_perm bs).mem_iff.mp hb)
  have hB_ne : ∀ b ∈ B, b ≠ [] := fun b hb => (hB_prim b hb).1
  have hB_flat_perm : B.flatten.Perm bs.flatten := flatten_perm_of_perm (sortBlocks_perm bs)
  have hl₀_eq : pr ++ bs.flatten ++ suf = l₀ := by
    rw [List.append_assoc, hbs_app, hpr_app]
  have hB_flat_nd : B.flatten.Nodup := by
    have hnd_bs : bs.flatten.Nodup := by
      rw [← hl₀_eq] at hl₀_nd
      exact (List.nodup_append.mp (List.nodup_append.mp hl₀_nd).1).2.1
    exact (hB_flat_perm.nodup_iff).mpr hnd_bs
  have hB_disj : BlocksDisjoint B := nodup_flatten_blocks_disjoint B hB_flat_nd
  have hB_head_pw : B.Pairwise (fun x y => headVal x ≠ headVal y) :=
    nodup_flatten_headVal_pairwise B hB_ne hB_flat_nd
  rw [hK_eq]
  refine ⟨hm_ge, hB_disj, hB_prim, ?_⟩
  apply perm_of_nodup_iff
  · exact (allPerms_nodup _).filter _
  · have hnd_map : ∀ (L : List (List (Fin B.length))), L.Nodup →
        (∀ x ∈ L, x ∈ allPerms B.length) → (L.map (rebuild pr suf B)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a as ihL =>
        intro hndL hsubL
        rw [List.nodup_cons] at hndL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ihL hndL.2 (fun y hy => hsubL y (List.mem_cons_of_mem _ hy))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨c, hc, hca⟩
        have heq := orbit_rebuild_inj Gr deg h pr suf B hpr_deg hpr_cnt hB_prim hB_disj hsuf_cnt hca
        exact hndL.1 (heq ▸ hc)
    exact hnd_map (allPerms B.length) (allPerms_nodup B.length) (fun _ h => h)
  · intro l
    constructor
    · intro hl
      rw [List.mem_filter] at hl
      rcases hl with ⟨hl_mem, hkey_dec⟩
      have hkey : orbitKey Gr p deg l = ⟨hIdx, pr, B, suf⟩ := of_decide_eq_true hkey_dec
      unfold orbitKey at hkey
      dsimp only at hkey
      rcases hsp_l : splitPrefix Gr deg (Gr.fromFin (firstHeavyIdx Gr p (prefixProds Gr deg Gr.one l))) Gr.one l with ⟨pr_l, r_l⟩
      rcases hsb_l : splitBlocks Gr deg (Gr.fromFin (firstHeavyIdx Gr p (prefixProds Gr deg Gr.one l))) r_l with ⟨bs_l, suf_l⟩
      rw [hsp_l, hsb_l] at hkey
      simp only [OrbitKey.mk.injEq] at hkey
      rcases hkey with ⟨hh_l, hpr_l, hbs_l_sort, hsuf_l⟩
      have hheavy_l : p + 1 ≤ countG Gr (Gr.fromFin (firstHeavyIdx Gr p (prefixProds Gr deg Gr.one l)))
          (prefixProds Gr deg Gr.one l) := by
        apply firstHeavyIdx_spec Gr p _
        rw [prefixProds_length, ((mem_allPerms_iff _ l).mp hl_mem).1]; omega
      have hsp_l_spec := splitPrefix_spec Gr deg _ Gr.one l
        (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le p)) hheavy_l)
      rw [hsp_l] at hsp_l_spec
      have hsb_l_spec := splitBlocks_spec Gr deg (Gr.fromFin (firstHeavyIdx Gr p (prefixProds Gr deg Gr.one l))) r_l
      rw [hsb_l] at hsb_l_spec
      have hl_recon : pr ++ bs_l.flatten ++ suf = l := by
        rw [← hpr_l, ← hsuf_l, List.append_assoc, hsb_l_spec.1, hsp_l_spec.1]
      have hperm_bsl_B : bs_l.Perm B := by
        rw [← hbs_l_sort]
        exact (sortBlocks_perm bs_l).symm
      have hex_idx : ∀ (xs : List (List (Fin (Gr.order * p)))), (∀ b ∈ xs, b ∈ B) →
          ∃ idxs : List (Fin B.length), idxs.map (fun j => B[j]) = xs := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons u us ihx =>
          intro hsub
          rcases List.getElem_of_mem (hsub u (List.mem_cons_self ..)) with ⟨idx, hidx, hu_eq⟩
          rcases ihx (fun v hv => hsub v (List.mem_cons_of_mem _ hv)) with ⟨rest_i, hrest_eq⟩
          exact ⟨⟨idx, hidx⟩ :: rest_i, by rw [List.map_cons, hrest_eq]; exact congrArg (· :: us) hu_eq⟩
      rcases hex_idx bs_l (fun b hb => hperm_bsl_B.mem_iff.mp hb) with ⟨τ, hτ_map⟩
      have hτ_len : τ.length = B.length := by
        have h1 := congrArg List.length hτ_map
        rw [List.length_map] at h1
        rw [h1, hperm_bsl_B.length_eq]
      have hτ_nd : τ.Nodup := by
        have hB_nd : B.Nodup :=
          List.Pairwise.imp (fun {a b} (hne : headVal a ≠ headVal b) (hEq : a = b) => hne (by rw [hEq])) hB_head_pw
        have hbsl_nd : bs_l.Nodup := (hperm_bsl_B.nodup_iff).mpr hB_nd
        rw [← hτ_map] at hbsl_nd
        exact nodup_of_map (fun j : Fin B.length => B[j]) hbsl_nd
      have hτ_mem : τ ∈ allPerms B.length := (mem_allPerms_iff _ _).mpr ⟨hτ_len, hτ_nd⟩
      exact List.mem_map.mpr ⟨τ, hτ_mem, by unfold rebuild; rw [hτ_map, hl_recon]⟩
    · intro hl
      rcases List.mem_map.mp hl with ⟨τ, hτ, rfl⟩
      rcases orbit_rebuild_props Gr p deg hl₀ rfl hpr_deg hpr_cnt hbs_prim hsuf_cnt hl₀_eq hτ with ⟨hmem, hkey⟩
      exact List.mem_filter.mpr ⟨hmem, decide_eq_true hkey⟩

/-! ### Partition Summation & Homogeneous Vanishing -/

theorem sumList_eq_zero_of_key_partition {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {α κ : Type _} [DecidableEq κ] (L : List α) (key : α → κ) (f : α → A)
    (horbit : ∀ x ∈ L,
      sumList Alg.zero Alg.add ((L.filter (fun y => decide (key y = key x))).map f) = Alg.zero) :
    sumList Alg.zero Alg.add (L.map f) = Alg.zero := by
  suffices hgen : ∀ m (L : List α), L.length ≤ m →
      (∀ x ∈ L, sumList Alg.zero Alg.add ((L.filter (fun y => decide (key y = key x))).map f) = Alg.zero) →
      sumList Alg.zero Alg.add (L.map f) = Alg.zero by
    exact hgen L.length L (Nat.le_refl _) horbit
  intro m
  induction m with
  | zero =>
    intro L hlen _
    cases L with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ m' ih =>
    intro L hlen horb
    cases L with
    | nil => rfl
    | cons x xs =>
      let L_eq := (x :: xs).filter (fun y => decide (key y = key x))
      let L_ne := (x :: xs).filter (fun y => decide (key y ≠ key x))
      have hperm_split : (x :: xs).Perm (L_eq ++ L_ne) := by
        -- Standard filter partition lemma
        have hfp : ∀ (xs' : List α), xs'.Perm
            (xs'.filter (fun y => decide (key y = key x)) ++ xs'.filter (fun y => decide (key y ≠ key x))) := by
          intro xs'
          induction xs' with
          | nil => exact List.Perm.nil
          | cons a as iha =>
            simp only [List.filter_cons]
            by_cases hka : key a = key x
            · simp only [hka, decide_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.cons_append]
              exact List.Perm.cons a iha
            · simp only [hka, decide_false, Bool.false_eq_true, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              exact List.Perm.trans (List.Perm.cons a iha) List.perm_middle.symm
        exact hfp (x :: xs)
      have hsum_eq : sumList Alg.zero Alg.add ((x :: xs).map f) =
          Alg.add (sumList Alg.zero Alg.add (L_eq.map f)) (sumList Alg.zero Alg.add (L_ne.map f)) := by
        rw [sumList_perm Alg (hperm_split.map f), List.map_append, sumList_append Alg]
      have h1 : sumList Alg.zero Alg.add (L_eq.map f) = Alg.zero := horb x (List.mem_cons_self ..)
      have hlen_ne : L_ne.length ≤ m' := by
        have hx_in : x ∈ L_eq := List.mem_filter.mpr ⟨List.mem_cons_self .., decide_eq_true rfl⟩
        have hpos_eq : 1 ≤ L_eq.length := List.length_pos_of_mem hx_in
        have htot := hperm_split.length_eq
        rw [List.length_append] at htot
        omega
      have h2 : sumList Alg.zero Alg.add (L_ne.map f) = Alg.zero := by
        apply ih L_ne hlen_ne
        intro y hy
        have hy_mem : y ∈ x :: xs := (List.mem_filter.mp hy).1
        have hy_ne : key y ≠ key x := of_decide_eq_true (List.mem_filter.mp hy).2
        have hfilt_eq : L_ne.filter (fun z => decide (key z = key y)) =
            (x :: xs).filter (fun z => decide (key z = key y)) := by
          simp only [L_ne, List.filter_filter]
          apply List.filter_congr
          intro z _
          by_cases hzy : key z = key y
          · simp [hzy, hy_ne]
          · simp [hzy]
        rw [hfilt_eq]
        exact horb y hy_mem
      rw [hsum_eq, h1, h2, Alg.zero_add]

theorem evalWord_inComp_wordDeg {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {n : Nat} (x : Fin n → A) (deg : Fin n → G) (hdeg : ∀ i, Alg.inComp (deg i) (x i))
    (l : List (Fin n)) (hl : l ≠ []) :
    Alg.inComp (wordDeg Gr deg l) (evalWord Alg x l) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp only [wordDeg, Gr.mul_one, evalWord]
      exact hdeg i
    | cons j js =>
      simp only [wordDeg, evalWord]
      exact Alg.inComp_mul (deg i) (wordDeg Gr deg (j :: js)) (x i) (evalWord Alg x (j :: js))
        (hdeg i) (ih (fun h0 => by cases h0))

/-- Standard identity of degree `kp` vanishes on any homogeneous tuple. -/
theorem standardPoly_homogeneous_eq_zero {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    (x : Fin (Gr.order * p) → A) (deg : Fin (Gr.order * p) → G)
    (hdeg : ∀ i, Alg.inComp (deg i) (x i)) :
    standardPoly Alg (Gr.order * p) x = Alg.zero := by
  unfold standardPoly
  apply sumList_eq_zero_of_key_partition Alg (allPerms (Gr.order * p)) (orbitKey Gr p deg)
  intro l₀ hl₀
  have horb := orbit_filter_perm Gr p deg hl₀
  let K := orbitKey Gr p deg l₀
  rcases horb with ⟨hm_ge, hB_disj, hB_prim, hperm⟩
  rw [sumList_perm Alg (hperm.map _), List.map_map]
  have hB_ne_nil : K.blocks ≠ [] := by
    intro h; rw [h] at hm_ge; simp at hm_ge; have := F.p_pos; omega
  have hB_elem_ne : ∀ b ∈ K.blocks, b ≠ [] := fun b hb => (hB_prim b hb).1
  have hB_comp : ∀ b ∈ K.blocks, Alg.inComp Gr.one (evalWord Alg x b) := by
    intro b hb
    have hc := evalWord_inComp_wordDeg Alg x deg hdeg b (hB_elem_ne b hb)
    rwa [(hB_prim b hb).2.1] at hc
  let vK := evalWord Alg x (rebuild K.pr K.suf K.blocks (List.finRange K.blocks.length))
  have hmap_const : (allPerms K.blocks.length).map
      ((fun l => zsmulGen Alg.zero Alg.add Alg.neg (permSign l) (evalWord Alg x l)) ∘
        rebuild K.pr K.suf K.blocks) =
      (allPerms K.blocks.length).map
        (fun τ => zsmulGen Alg.zero Alg.add Alg.neg (permSign (rebuild K.pr K.suf K.blocks τ)) vK) := by
    apply List.map_congr_left
    intro τ hτ
    simp only [Function.comp]
    rw [evalWord_rebuild_const Alg x K.pr K.suf K.blocks hB_ne_nil hB_elem_ne hB_comp hτ]
  rw [hmap_const, sumList_zsmul_const Alg]
  have hdvd : (p : Int) ∣ sumInt ((allPerms K.blocks.length).map (fun τ => permSign (rebuild K.pr K.suf K.blocks τ))) :=
    orbit_sign_sum_dvd F.p_pos K.pr K.suf K.blocks hB_disj hm_ge
  exact zsmul_of_dvd_p Alg hdvd vK

/-! ### Multilinearity of `standardPoly` -/

/-- Update a tuple `x : Fin n → A` at coordinate `idx`. -/
def updateFn {n : Nat} {A : Type w} (x : Fin n → A) (idx : Fin n) (v : A) : Fin n → A :=
  fun j => if j = idx then v else x j

theorem evalWord_update_not_mem {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {n : Nat} (x : Fin n → A) (idx : Fin n) (v : A) (l : List (Fin n)) (hnot : idx ∉ l) :
    evalWord Alg (updateFn x idx v) l = evalWord Alg x l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have hne : a ≠ idx := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : idx ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    cases rest with
    | nil => simp [evalWord, updateFn, hne]
    | cons b bs =>
      simp only [evalWord, updateFn, hne, ↓reduceIte]
      exact congrArg (Alg.mul (x a)) (ih hnot')

theorem evalWord_update_add {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {n : Nat} (x : Fin n → A) (idx : Fin n) (v w : A) (l : List (Fin n))
    (hnd : l.Nodup) (hmem : idx ∈ l) :
    evalWord Alg (updateFn x idx (Alg.add v w)) l =
      Alg.add (evalWord Alg (updateFn x idx v) l) (evalWord Alg (updateFn x idx w) l) := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    have hndc := List.nodup_cons.mp hnd
    cases rest with
    | nil =>
      have hai : a = idx := (List.mem_singleton.mp hmem).symm
      subst hai
      simp [evalWord, updateFn]
    | cons b bs =>
      by_cases hai : a = idx
      · subst hai
        have hnot : a ∉ b :: bs := hndc.1
        simp only [evalWord, updateFn, ↓reduceIte]
        rw [evalWord_update_not_mem Alg x a (Alg.add v w) (b :: bs) hnot,
            evalWord_update_not_mem Alg x a v (b :: bs) hnot,
            evalWord_update_not_mem Alg x a w (b :: bs) hnot,
            Alg.add_mul]
      · have hmem' : idx ∈ b :: bs := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hai
          · exact h
        simp only [evalWord, updateFn, hai, ↓reduceIte]
        rw [ih hndc.2 hmem', Alg.mul_add]

theorem evalWord_update_zero {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {n : Nat} (x : Fin n → A) (idx : Fin n) (l : List (Fin n))
    (hnd : l.Nodup) (hmem : idx ∈ l) :
    evalWord Alg (updateFn x idx Alg.zero) l = Alg.zero := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    have hndc := List.nodup_cons.mp hnd
    cases rest with
    | nil =>
      have hai : a = idx := (List.mem_singleton.mp hmem).symm
      subst hai
      simp [evalWord, updateFn]
    | cons b bs =>
      by_cases hai : a = idx
      · subst hai
        simp only [evalWord, updateFn, ↓reduceIte]
        exact zero_mul Alg _
      · have hmem' : idx ∈ b :: bs := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hai
          · exact h
        simp only [evalWord, updateFn, hai, ↓reduceIte]
        rw [ih hndc.2 hmem', mul_zero Alg]

theorem sumList_map_add {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {α : Type _} (L : List α) (f g : α → A) :
    sumList Alg.zero Alg.add (L.map (fun y => Alg.add (f y) (g y))) =
      Alg.add (sumList Alg.zero Alg.add (L.map f)) (sumList Alg.zero Alg.add (L.map g)) := by
  induction L with
  | nil => simp [sumList, Alg.zero_add]
  | cons y ys ih =>
    simp only [List.map_cons, sumList, ih]
    rw [Alg.add_assoc, Alg.add_assoc]
    congr 1
    rw [← Alg.add_assoc, Alg.add_comm (g y) _, Alg.add_assoc]

theorem standardPoly_update_zero {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {n : Nat} (x : Fin n → A) (idx : Fin n) :
    standardPoly Alg n (updateFn x idx Alg.zero) = Alg.zero := by
  unfold standardPoly
  apply sumList_zero_all Alg
  intro l hl
  have hnd := ((mem_allPerms_iff n l).mp hl).2
  have hmem := mem_allPerms_mem_elem hl idx
  rw [evalWord_update_zero Alg x idx l hnd hmem, zsmul_zero_elem Alg]

theorem standardPoly_update_add {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {n : Nat} (x : Fin n → A) (idx : Fin n) (v w : A) :
    standardPoly Alg n (updateFn x idx (Alg.add v w)) =
      Alg.add (standardPoly Alg n (updateFn x idx v)) (standardPoly Alg n (updateFn x idx w)) := by
  unfold standardPoly
  have hmap : (allPerms n).map (fun l => zsmulGen Alg.zero Alg.add Alg.neg (permSign l)
        (evalWord Alg (updateFn x idx (Alg.add v w)) l)) =
      (allPerms n).map (fun l => Alg.add
        (zsmulGen Alg.zero Alg.add Alg.neg (permSign l) (evalWord Alg (updateFn x idx v) l))
        (zsmulGen Alg.zero Alg.add Alg.neg (permSign l) (evalWord Alg (updateFn x idx w) l))) := by
    apply List.map_congr_left
    intro l hl
    have hnd := ((mem_allPerms_iff n l).mp hl).2
    have hmem := mem_allPerms_mem_elem hl idx
    rw [evalWord_update_add Alg x idx v w l hnd hmem, zsmul_add_elem Alg]
  rw [hmap, sumList_map_add Alg]

theorem standardPoly_update_sumList {P : Type u} {p : Nat} {F : FieldCharP P p}
    {G : Type v} {Gr : FiniteGroup G} {A : Type w} (Alg : GradedAssocAlgebra F Gr A)
    {n : Nat} (x : Fin n → A) (idx : Fin n) (vs : List A) :
    standardPoly Alg n (updateFn x idx (sumList Alg.zero Alg.add vs)) =
      sumList Alg.zero Alg.add (vs.map (fun v => standardPoly Alg n (updateFn x idx v))) := by
  induction vs with
  | nil => exact standardPoly_update_zero Alg x idx
  | cons v rest ih =>
    simp only [sumList, List.map_cons]
    rw [standardPoly_update_add Alg x idx v _, ih]

theorem updateFn_self {n : Nat} {A : Type w} (x : Fin n → A) (idx : Fin n) :
    updateFn x idx (x idx) = x := by
  funext j
  unfold updateFn
  by_cases h : j = idx
  · subst h; simp
  · simp [h]

/-! ### Main Theorems: Complete Affirmative Resolution of Dniester Notebook Problem 3.38 -/

/-- **General Theorem (Non-Abelian Finite Group Version):**
    Let `P` be a field of characteristic `p > 0`, `G` any finite group of order `k`,
    and `A` an associative `P`-algebra graded by `G` whose identity component `A_e`
    is commutative. Then `A` satisfies the standard identity of degree `k * p`. -/
theorem dniester_3_38_general {P : Type u} {p : Nat} (F : FieldCharP P p)
    {G : Type v} (Gr : FiniteGroup G) {A : Type w} (Alg : GradedAssocAlgebra F Gr A) :
    ∀ a : Fin (Gr.order * p) → A, standardPoly Alg (Gr.order * p) a = Alg.zero := by
  -- Induction on r: all coordinates i with i.val ≥ r are homogeneous
  suffices hstep : ∀ (r : Nat), r ≤ Gr.order * p →
      ∀ (a : Fin (Gr.order * p) → A),
        (∀ i : Fin (Gr.order * p), r ≤ i.val → ∃ g : G, Alg.inComp g (a i)) →
        standardPoly Alg (Gr.order * p) a = Alg.zero by
    intro a
    exact hstep (Gr.order * p) (Nat.le_refl _) a (fun i hi => by omega)
  intro r
  induction r with
  | zero =>
    intro _ a hhom
    let deg : Fin (Gr.order * p) → G := fun i => Classical.choose (hhom i (Nat.zero_le _))
    have hdeg : ∀ i, Alg.inComp (deg i) (a i) := fun i => Classical.choose_spec (hhom i (Nat.zero_le _))
    exact standardPoly_homogeneous_eq_zero Alg a deg hdeg
  | succ r' ih =>
    intro hr a hhom
    let idx : Fin (Gr.order * p) := ⟨r', by omega⟩
    rcases Alg.decomp (a idx) with ⟨f, hf_comp, hf_eq⟩
    have ha_eq : a = updateFn a idx (sumList Alg.zero Alg.add
        ((List.finRange Gr.order).map (fun j => f (Gr.fromFin j)))) := by
      rw [← hf_eq, updateFn_self]
    rw [ha_eq, standardPoly_update_sumList Alg, List.map_map]
    apply sumList_zero_all Alg
    intro j _
    simp only [Function.comp]
    apply ih (by omega)
    intro i hi
    unfold updateFn
    by_cases hij : i = idx
    · subst hij
      simp only [↓reduceIte]
      exact ⟨Gr.fromFin j, hf_comp (Gr.fromFin j)⟩
    · simp only [hij, ↓reduceIte]
      have hne : i.val ≠ r' := fun hv => hij (Fin.ext hv)
      exact hhom i (by omega)

/-- **Dniester Notebook Problem 3.38 (A. E. Zalessky, 1993):**
    Let `P` be a field of characteristic `p > 0`, `G` a finite Abelian group of order `k`,
    and `A` an associative algebra over `P` graded by `G`. Assume that the zero component
    `A_0` is commutative. Then `A` satisfies the standard identity of degree `k * p`. -/
theorem dniester_3_38 {P : Type u} {p : Nat} (F : FieldCharP P p)
    {G : Type v} (Gr : FiniteAbelianGroup G) {A : Type w}
    (Alg : GradedAssocAlgebra F Gr.toFiniteGroup A) :
    ∀ a : Fin (Gr.order * p) → A, standardPoly Alg (Gr.order * p) a = Alg.zero :=
  dniester_3_38_general F Gr.toFiniteGroup Alg

end Dniester338

#print axioms Dniester338.dniester_3_38_general
#print axioms Dniester338.dniester_3_38
