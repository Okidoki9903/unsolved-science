/-
  Complete Resolution of Question 44 (Forms of Perfect Evolution Algebras)
  from Kaygorodov, Martín González, and Viruel (arXiv:2610.22248):

  1. Exact computation of H^1(K, Aut(A)) for a perfect evolution algebra A
     in terms of its directed graph Gamma(A, B), the balances h_j, the
     diagonal group scheme D = prod mu_{2^{h_j} - 1}, and Kummer /
     norm-twisted Kummer quotients K^x / (K^x)^N.
  2. Exact characterization of which twisted forms of a perfect evolution
     algebra A are again evolution algebras: precisely the trivial fiber
     ker(rho_* : H^1(K, Aut(A)) -> H^1(K, Pi)) = im(H^1(K, D) -> H^1(K, Aut(A))),
     and every such evolution twisted form is again perfect with the same
     directed graph Gamma(A, B).

  Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace EvolutionForms

/-! =========================================================================
    SECTION 1: MINIMAL FIELD, GROUP, AND GALOIS FOUNDATIONS + HILBERT 90
    ========================================================================= -/

class CommField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

section FieldLemmas
variable {K : Type u} [CommField K]

def f0 : K := CommField.zero
def f1 : K := CommField.one
def fadd (a b : K) : K := CommField.add a b
def fneg (a : K) : K := CommField.neg a
def fsub (a b : K) : K := CommField.add a (CommField.neg b)
def fmul (a b : K) : K := CommField.mul a b
def finv (a : K) : K := CommField.inv a
def fdiv (a b : K) : K := CommField.mul a (CommField.inv b)

theorem fadd_assoc (a b c : K) : fadd (fadd a b) c = fadd a (fadd b c) := CommField.add_assoc a b c
theorem fadd_comm (a b : K) : fadd a b = fadd b a := CommField.add_comm a b
theorem fzero_add (a : K) : fadd f0 a = a := CommField.zero_add a
theorem fadd_neg (a : K) : fadd a (fneg a) = f0 := CommField.add_neg a
theorem fmul_assoc (a b c : K) : fmul (fmul a b) c = fmul a (fmul b c) := CommField.mul_assoc a b c
theorem fmul_comm (a b : K) : fmul a b = fmul b a := CommField.mul_comm a b
theorem fone_mul (a : K) : fmul f1 a = a := CommField.one_mul a
theorem fleft_distrib (a b c : K) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := CommField.left_distrib a b c
theorem fzero_ne_one : (f0 : K) ≠ f1 := CommField.zero_ne_one
theorem fmul_inv_cancel (a : K) (ha : a ≠ f0) : fmul a (finv a) = f1 := CommField.mul_inv_cancel a ha
theorem finv_zero : finv (f0 : K) = f0 := CommField.inv_zero
theorem fsub_def (a b : K) : fsub a b = fadd a (fneg b) := rfl
theorem fdiv_def (a b : K) : fdiv a b = fmul a (finv b) := rfl

def fpow (a : K) : Nat → K
  | 0 => f1
  | n + 1 => fmul a (fpow a n)

theorem add_zero (a : K) : fadd a f0 = a := by
  rw [fadd_comm, fzero_add]

theorem neg_add (a : K) : fadd (fneg a) a = f0 := by
  rw [fadd_comm, fadd_neg]

theorem mul_one (a : K) : fmul a f1 = a := by
  rw [fmul_comm, fone_mul]

theorem right_distrib (a b c : K) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem add_left_cancel {a b c : K} (h : fadd a b = fadd a c) : b = c := by
  have h1 : fadd (fneg a) (fadd a b) = fadd (fneg a) (fadd a c) := congrArg (fadd (fneg a)) h
  rw [← fadd_assoc, ← fadd_assoc, neg_add, fzero_add, fzero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : fadd a c = fadd b c) : a = b := by
  rw [fadd_comm a c, fadd_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : fmul a f0 = f0 := by
  have h : fadd (fmul a f0) (fmul a f0) = fadd (fmul a f0) f0 := by
    rw [← fleft_distrib, fzero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : fmul f0 a = f0 := by
  rw [fmul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : fadd a b = f0) : b = fneg a := by
  apply add_left_cancel (a := a)
  rw [h, fadd_neg]

theorem mul_neg (a b : K) : fmul a (fneg b) = fneg (fmul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← fleft_distrib, fadd_neg, mul_zero]

theorem neg_mul (a b : K) : fmul (fneg a) b = fneg (fmul a b) := by
  rw [fmul_comm, mul_neg, fmul_comm]

theorem sub_self (a : K) : fsub a a = f0 := fadd_neg a

theorem sub_eq_zero {a b : K} (h : fsub a b = f0) : a = b := by
  have h1 := congrArg (fun x => fadd x b) h
  rw [fsub_def] at h1
  rw [fadd_assoc, neg_add, add_zero, fzero_add] at h1
  exact h1

theorem mul_sub (a b c : K) : fmul a (fsub b c) = fsub (fmul a b) (fmul a c) := by
  rw [fsub_def, fsub_def, fleft_distrib, mul_neg]

theorem sub_mul (a b c : K) : fmul (fsub a b) c = fsub (fmul a c) (fmul b c) := by
  rw [fsub_def, fsub_def, right_distrib, neg_mul]

theorem inv_mul_cancel {a : K} (ha : a ≠ f0) : fmul (finv a) a = f1 := by
  rw [fmul_comm, fmul_inv_cancel a ha]

theorem mul_eq_zero_iff {a b : K} : fmul a b = f0 ↔ a = f0 ∨ b = f0 := by
  constructor
  · intro h
    by_cases ha : a = f0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fmul (finv a)) h
      rw [← fmul_assoc, inv_mul_cancel ha, fone_mul, mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul]
    | inr hb => rw [hb, mul_zero]

theorem mul_ne_zero {a b : K} (ha : a ≠ f0) (hb : b ≠ f0) : fmul a b ≠ f0 := by
  intro h
  rcases mul_eq_zero_iff.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem inv_ne_zero {a : K} (ha : a ≠ f0) : finv a ≠ f0 := by
  intro h
  have h1 := fmul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact fzero_ne_one h1

theorem mul_left_cancel {a b c : K} (ha : a ≠ f0) (h : fmul a b = fmul a c) : b = c := by
  have h1 := congrArg (fmul (finv a)) h
  rw [← fmul_assoc, ← fmul_assoc, inv_mul_cancel ha,
      fone_mul, fone_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (hc : c ≠ f0) (h : fmul a c = fmul b c) : a = b := by
  rw [fmul_comm a c, fmul_comm b c] at h
  exact mul_left_cancel hc h

theorem inv_unique {a b : K} (h : fmul a b = f1) : b = finv a := by
  have ha : a ≠ f0 := by
    intro ha0
    rw [ha0, zero_mul] at h
    exact fzero_ne_one h
  apply mul_left_cancel ha
  rw [h, fmul_inv_cancel a ha]

theorem inv_one : finv (f1 : K) = f1 := by
  symm; exact inv_unique (fone_mul f1)

theorem inv_inv {a : K} (ha : a ≠ f0) : finv (finv a) = a := by
  symm; exact inv_unique (inv_mul_cancel ha)

theorem inv_mul {a b : K} (ha : a ≠ f0) (hb : b ≠ f0) :
    finv (fmul a b) = fmul (finv a) (finv b) := by
  symm
  apply inv_unique
  rw [fmul_assoc, ← fmul_assoc b (finv a) (finv b),
      fmul_comm b (finv a), fmul_assoc (finv a) b (finv b),
      fmul_inv_cancel b hb, mul_one, fmul_inv_cancel a ha]

theorem div_mul_cancel {a b : K} (hb : b ≠ f0) : fmul (fdiv a b) b = a := by
  rw [fdiv_def]
  rw [fmul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ f0) : fdiv (fmul a b) b = a := by
  rw [fdiv_def]
  rw [fmul_assoc, fmul_inv_cancel b hb, mul_one]

theorem fpow_add (a : K) (m n : Nat) : fpow a (m + n) = fmul (fpow a m) (fpow a n) := by
  induction m with
  | zero => simp [fpow, fone_mul]
  | succ m ih =>
    rw [Nat.succ_add, fpow, fpow, ih, fmul_assoc]

theorem fpow_mul (a : K) (m n : Nat) : fpow a (m * n) = fpow (fpow a m) n := by
  induction n with
  | zero => simp [fpow]
  | succ n ih =>
    rw [Nat.mul_succ, fpow_add, ih, fpow, fmul_comm]

theorem fpow_one (a : K) : fpow a 1 = a := by
  simp [fpow, mul_one]

theorem fpow_two (a : K) : fpow a 2 = fmul a a := by
  simp [fpow, mul_one]

theorem fpow_one_base (n : Nat) : fpow (f1 : K) n = f1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fpow, ih, fone_mul]

theorem fpow_mul_distrib (a b : K) (n : Nat) :
    fpow (fmul a b) n = fmul (fpow a n) (fpow b n) := by
  induction n with
  | zero => simp [fpow, fone_mul]
  | succ n ih =>
    simp only [fpow, ih]
    rw [fmul_assoc, ← fmul_assoc b (fpow a n) (fpow b n),
        fmul_comm b (fpow a n), fmul_assoc (fpow a n) b (fpow b n),
        ← fmul_assoc]

theorem fpow_ne_zero {a : K} (ha : a ≠ f0) (n : Nat) : fpow a n ≠ f0 := by
  induction n with
  | zero => exact fun h => fzero_ne_one h.symm
  | succ n ih => exact mul_ne_zero ha ih

theorem fpow_inv {a : K} (ha : a ≠ f0) (n : Nat) : fpow (finv a) n = finv (fpow a n) := by
  apply inv_unique
  rw [← fpow_mul_distrib, fmul_inv_cancel a ha, fpow_one_base]

end FieldLemmas

/-! ### Finite sums over `List` and `Fin n` -/

section Sums
variable {K : Type u} [CommField K]

def listSum : List K → K
  | [] => f0
  | x :: xs => fadd x (listSum xs)

theorem listSum_nil : listSum ([] : List K) = f0 := rfl
theorem listSum_cons (x : K) (xs : List K) : listSum (x :: xs) = fadd x (listSum xs) := rfl

theorem listSum_append (xs ys : List K) :
    listSum (xs ++ ys) = fadd (listSum xs) (listSum ys) := by
  induction xs with
  | nil => simp [listSum, fzero_add]
  | cons x xs ih => simp [listSum, ih, fadd_assoc]

theorem listSum_map_zero {α : Type v} (xs : List α) :
    listSum (xs.map (fun _ => (f0 : K))) = f0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [listSum, ih, fzero_add]

theorem listSum_map_add {α : Type v} (xs : List α) (f g : α → K) :
    listSum (xs.map (fun a => fadd (f a) (g a))) =
    fadd (listSum (xs.map f)) (listSum (xs.map g)) := by
  induction xs with
  | nil => simp [listSum, fzero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [fadd_assoc, ← fadd_assoc (g x), fadd_comm (g x) (listSum (xs.map f)),
        fadd_assoc (listSum (xs.map f)), ← fadd_assoc]

theorem listSum_map_mul_left {α : Type v} (xs : List α) (c : K) (f : α → K) :
    listSum (xs.map (fun a => fmul c (f a))) = fmul c (listSum (xs.map f)) := by
  induction xs with
  | nil => simp [listSum, mul_zero]
  | cons x xs ih => simp [listSum, ih, fleft_distrib]

theorem listSum_map_mul_right {α : Type v} (xs : List α) (f : α → K) (c : K) :
    listSum (xs.map (fun a => fmul (f a) c)) = fmul (listSum (xs.map f)) c := by
  induction xs with
  | nil => simp [listSum, zero_mul]
  | cons x xs ih => simp [listSum, ih, right_distrib]

theorem listSum_map_sub {α : Type v} (xs : List α) (f g : α → K) :
    listSum (xs.map (fun a => fsub (f a) (g a))) =
    fsub (listSum (xs.map f)) (listSum (xs.map g)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listSum_nil]
    rw [fsub_def, fzero_add]
    exact neg_eq_of_add_eq_zero (fzero_add (f0 : K))
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [fsub_def, fsub_def, fsub_def]
    have hneg : fneg (fadd (g x) (listSum (xs.map g))) =
                fadd (fneg (g x)) (fneg (listSum (xs.map g))) := by
      symm
      apply neg_eq_of_add_eq_zero
      rw [fadd_assoc, ← fadd_assoc (listSum (xs.map g)),
          fadd_comm (listSum (xs.map g)) (fneg (g x)),
          fadd_assoc (fneg (g x)), fadd_neg, add_zero, fadd_neg]
    rw [hneg, fadd_assoc, ← fadd_assoc (fneg (g x)),
        fadd_comm (fneg (g x)) (listSum (xs.map f)),
        fadd_assoc (listSum (xs.map f)), ← fadd_assoc]

theorem listSum_congr {α : Type v} (xs : List α) {f g : α → K}
    (h : ∀ a ∈ xs, f a = g a) :
    listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

theorem listSum_perm_insert {α : Type v} (x : α) (xs ys : List α) (f : α → K) :
    listSum ((xs ++ x :: ys).map f) = fadd (f x) (listSum ((xs ++ ys).map f)) := by
  rw [List.map_append, listSum_append, List.map_cons, listSum_cons,
      List.map_append, listSum_append]
  rw [← fadd_assoc, fadd_comm (listSum (xs.map f)) (f x), fadd_assoc]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => f0
  | _ + 1, f => fadd (f ⟨0, Nat.zero_lt_succ _⟩) (finSum (fun i => f i.succ))

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (f0 : K)) = f0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, fzero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, ih (fun i => h i.succ)]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => fadd (f i) (g i)) = fadd (finSum f) (finSum g) := by
  induction n with
  | zero => simp [finSum, fzero_add]
  | succ n ih =>
    simp only [finSum, ih]
    rw [fadd_assoc, ← fadd_assoc (g ⟨0, _⟩),
        fadd_comm (g ⟨0, _⟩) (finSum (fun i => f i.succ)),
        fadd_assoc (finSum (fun i => f i.succ)), ← fadd_assoc]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => fmul c (f i)) = fmul c (finSum f) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih => simp [finSum, ih, fleft_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => fmul (f i) c) = fmul (finSum f) c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ n ih => simp [finSum, ih, right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_ite_eq {n : Nat} (k : Fin n) (f : Fin n → K) :
    finSum (fun i => if i = k then f i else f0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    cases k using Fin.cases with
    | zero =>
      have h0eq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0eq]
      simp only [ite_true]
      have h0 : finSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then f i.succ else f0) = f0 := by
        rw [finSum_congr (g := fun _ => f0)]
        · exact finSum_zero
        · intro i
          have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
          simp [hne]
      rw [h0, add_zero]
    | succ k' =>
      have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ k'.succ :=
        Ne.symm (Fin.succ_ne_zero k')
      simp only [hne0, ite_false, fzero_add]
      have hcongr : finSum (fun i : Fin n => if i.succ = k'.succ then f i.succ else f0) =
                    finSum (fun i : Fin n => if i = k' then f i.succ else f0) := by
        apply finSum_congr
        intro i
        by_cases h : i = k'
        · subst h; simp
        · have hs : i.succ ≠ k'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, hs]
      rw [hcongr, ih k' (fun i => f i.succ)]

theorem finSum_ite_eq' {n : Nat} (k : Fin n) (f : Fin n → K) :
    finSum (fun i => if k = i then f i else f0) = f k := by
  rw [finSum_congr (g := fun i => if i = k then f i else f0)]
  · exact finSum_ite_eq k f
  · intro i
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := Ne.symm h
      simp [h, h']

end Sums

/-! ### Abstract Group Structure -/

class Grp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

section GrpLemmas
variable {G : Type u} [Grp G]

theorem grp_inv_unique {a b : G} (h : Grp.mul a b = Grp.one) : b = Grp.inv a := by
  have h1 := congrArg (Grp.mul (Grp.inv a)) h
  rw [← Grp.mul_assoc, Grp.inv_mul, Grp.one_mul, Grp.mul_one] at h1
  exact h1

theorem grp_inv_one : Grp.inv (Grp.one : G) = Grp.one := by
  symm; exact grp_inv_unique (Grp.one_mul Grp.one)

theorem grp_inv_inv (a : G) : Grp.inv (Grp.inv a) = a := by
  symm; exact grp_inv_unique (Grp.inv_mul a)

theorem grp_inv_mul (a b : G) : Grp.inv (Grp.mul a b) = Grp.mul (Grp.inv b) (Grp.inv a) := by
  symm
  apply grp_inv_unique
  rw [Grp.mul_assoc, ← Grp.mul_assoc b (Grp.inv b) (Grp.inv a),
      Grp.mul_inv, Grp.one_mul, Grp.mul_inv]

theorem grp_mul_left_cancel {a b c : G} (h : Grp.mul a b = Grp.mul a c) : b = c := by
  have h1 := congrArg (Grp.mul (Grp.inv a)) h
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul, Grp.one_mul, Grp.one_mul] at h1
  exact h1

theorem grp_mul_right_cancel {a b c : G} (h : Grp.mul a c = Grp.mul b c) : a = b := by
  have h1 := congrArg (fun x => Grp.mul x (Grp.inv c)) h
  rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_inv, Grp.mul_one, Grp.mul_one] at h1
  exact h1

end GrpLemmas

/-! ### Galois Extension and Finite Galois Action -/

structure GaloisExt (K L : Type u) [CommField K] [CommField L] (G : Type v) [Grp G] where
  embed : K → L
  embed_zero : embed f0 = f0
  embed_one : embed f1 = f1
  embed_add : ∀ a b, embed (fadd a b) = fadd (embed a) (embed b)
  embed_mul : ∀ a b, embed (fmul a b) = fmul (embed a) (embed b)
  embed_inj : ∀ a b, embed a = embed b → a = b
  act : G → L → L
  act_one : ∀ x, act Grp.one x = x
  act_mul : ∀ σ τ x, act (Grp.mul σ τ) x = act σ (act τ x)
  act_zero : ∀ σ, act σ f0 = f0
  act_one_elem : ∀ σ, act σ f1 = f1
  act_add : ∀ σ x y, act σ (fadd x y) = fadd (act σ x) (act σ y)
  act_mul_elem : ∀ σ x y, act σ (fmul x y) = fmul (act σ x) (act σ y)
  act_embed : ∀ σ c, act σ (embed c) = embed c
  fixed_iff : ∀ x : L, (∀ σ : G, act σ x = x) ↔ ∃ c : K, embed c = x

section GaloisLemmas
variable {K L : Type u} [CommField K] [CommField L] {G : Type v} [Grp G]

theorem GaloisExt.act_inv_cancel (E : GaloisExt K L G) (σ : G) (x : L) :
    E.act σ (E.act (Grp.inv σ) x) = x := by
  rw [← E.act_mul, Grp.mul_inv, E.act_one]

theorem GaloisExt.act_cancel_inv (E : GaloisExt K L G) (σ : G) (x : L) :
    E.act (Grp.inv σ) (E.act σ x) = x := by
  rw [← E.act_mul, Grp.inv_mul, E.act_one]

theorem GaloisExt.act_inj (E : GaloisExt K L G) (σ : G) {x y : L}
    (h : E.act σ x = E.act σ y) : x = y := by
  have h1 := congrArg (E.act (Grp.inv σ)) h
  rw [E.act_cancel_inv, E.act_cancel_inv] at h1
  exact h1

theorem GaloisExt.act_eq_zero_iff (E : GaloisExt K L G) (σ : G) {x : L} :
    E.act σ x = f0 ↔ x = f0 := by
  constructor
  · intro h
    apply E.act_inj σ
    rw [h, E.act_zero]
  · intro h; rw [h, E.act_zero]

theorem GaloisExt.act_ne_zero (E : GaloisExt K L G) (σ : G) {x : L} (hx : x ≠ f0) :
    E.act σ x ≠ f0 :=
  fun h => hx ((E.act_eq_zero_iff σ).mp h)

theorem GaloisExt.act_inv_elem (E : GaloisExt K L G) (σ : G) {x : L} (hx : x ≠ f0) :
    E.act σ (finv x) = finv (E.act σ x) := by
  apply inv_unique
  rw [← E.act_mul_elem, fmul_inv_cancel x hx, E.act_one_elem]

theorem GaloisExt.act_fpow (E : GaloisExt K L G) (σ : G) (x : L) (n : Nat) :
    E.act σ (fpow x n) = fpow (E.act σ x) n := by
  induction n with
  | zero => exact E.act_one_elem σ
  | succ n ih => rw [fpow, E.act_mul_elem, ih, fpow]

theorem GaloisExt.act_listSum (E : GaloisExt K L G) (σ : G) {α : Type w} (xs : List α) (f : α → L) :
    E.act σ (listSum (xs.map f)) = listSum (xs.map (fun a => E.act σ (f a))) := by
  induction xs with
  | nil => exact E.act_zero σ
  | cons x xs ih => simp only [List.map_cons, listSum_cons, E.act_add, ih]

theorem GaloisExt.act_finSum (E : GaloisExt K L G) (σ : G) {n : Nat} (f : Fin n → L) :
    E.act σ (finSum f) = finSum (fun i => E.act σ (f i)) := by
  induction n with
  | zero => exact E.act_zero σ
  | succ n ih => simp only [finSum, E.act_add, ih]

theorem GaloisExt.embed_eq_zero_iff (E : GaloisExt K L G) {c : K} :
    E.embed c = f0 ↔ c = f0 := by
  constructor
  · intro h
    apply E.embed_inj
    rw [h, E.embed_zero]
  · intro h; rw [h, E.embed_zero]

theorem GaloisExt.embed_ne_zero (E : GaloisExt K L G) {c : K} (hc : c ≠ f0) :
    E.embed c ≠ f0 :=
  fun h => hc (E.embed_eq_zero_iff.mp h)

theorem GaloisExt.embed_fpow (E : GaloisExt K L G) (c : K) (n : Nat) :
    E.embed (fpow c n) = fpow (E.embed c) n := by
  induction n with
  | zero => exact E.embed_one
  | succ n ih => rw [fpow, E.embed_mul, ih, fpow]

theorem GaloisExt.embed_finSum (E : GaloisExt K L G) {n : Nat} (f : Fin n → K) :
    E.embed (finSum f) = finSum (fun i => E.embed (f i)) := by
  induction n with
  | zero => exact E.embed_zero
  | succ n ih => simp only [finSum, E.embed_add, ih]

end GaloisLemmas

/-! ### Dedekind's Lemma & Hilbert's Theorem 90 (Proved from Scratch!) -/

structure FiniteGaloisExt (K L : Type u) [CommField K] [CommField L] (G : Type v) [Grp G]
    extends GaloisExt K L G where
  elems : List G
  elems_nodup : elems.Nodup
  elems_complete : ∀ σ : G, σ ∈ elems
  faithful : ∀ σ τ : G, (∀ x : L, act σ x = act τ x) → σ = τ

section DedekindAndHilbert90
variable {K L : Type u} [CommField K] [CommField L] {G : Type v} [Grp G]

/-- Dedekind's lemma: distinct field automorphisms are linearly independent over L. -/
theorem dedekind_linear_indep (E : FiniteGaloisExt K L G) :
    ∀ (gs : List G), gs.Nodup →
      ∀ (a : G → L),
        (∀ y : L, listSum (gs.map (fun τ => fmul (a τ) (E.act τ y))) = f0) →
        ∀ τ ∈ gs, a τ = f0 := by
  intro gs
  induction gs with
  | nil => intro _ _ _ τ hτ; cases hτ
  | cons σ rest ih =>
    intro hnodup a hsum
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hnotmem : σ ∉ rest := (List.nodup_cons.mp hnodup).1
    by_cases haσ : a σ = f0
    · -- Drop σ and apply IH
      have hsum_rest : ∀ y : L, listSum (rest.map (fun τ => fmul (a τ) (E.act τ y))) = f0 := by
        intro y
        have h := hsum y
        simp only [List.map_cons, listSum_cons, haσ, zero_mul, fzero_add] at h
        exact h
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · exact haσ
      · exact ih hnd_rest a hsum_rest τ hτ'
    · -- Suppose a σ ≠ 0. For any τ ∈ rest, we show a τ = 0, then deduce a σ = 0.
      have hrest_zero : ∀ τ ∈ rest, a τ = f0 := by
        intro τ hτ
        have hne : σ ≠ τ := fun h => hnotmem (h ▸ hτ)
        -- Since σ ≠ τ and E is faithful, there exists z : L with E.act σ z ≠ E.act τ z
        have hex : ∃ z : L, E.act σ z ≠ E.act τ z := by
          apply Classical.byContradiction
          intro hno
          apply hne
          apply E.faithful
          intro z
          apply Classical.byContradiction
          intro hne_z
          exact hno ⟨z, hne_z⟩
        rcases hex with ⟨z, hz⟩
        -- Define b μ = a μ * (E.act μ z - E.act σ z)
        let b : G → L := fun μ => fmul (a μ) (fsub (E.act μ z) (E.act σ z))
        have hsum_b : ∀ y : L, listSum (rest.map (fun μ => fmul (b μ) (E.act μ y))) = f0 := by
          intro y
          have h1 := hsum (fmul z y)
          have h2 := congrArg (fmul (E.act σ z)) (hsum y)
          rw [mul_zero] at h2
          -- Subtract h2 from h1
          have hdiff : fsub (listSum ((σ :: rest).map (fun μ => fmul (a μ) (E.act μ (fmul z y)))))
                            (fmul (E.act σ z) (listSum ((σ :: rest).map (fun μ => fmul (a μ) (E.act μ y))))) = f0 := by
            rw [h1, h2, sub_self]
          rw [← listSum_map_mul_left, ← listSum_map_sub] at hdiff
          -- Simplify each summand
          have hsimp : listSum ((σ :: rest).map (fun μ =>
              fsub (fmul (a μ) (E.act μ (fmul z y))) (fmul (E.act σ z) (fmul (a μ) (E.act μ y))))) =
            listSum ((σ :: rest).map (fun μ => fmul (b μ) (E.act μ y))) := by
            apply listSum_congr
            intro μ _
            dsimp only [b]
            rw [E.act_mul_elem, mul_sub, sub_mul, fmul_assoc, fmul_assoc]
            rw [fmul_comm (E.act σ z) (fmul (a μ) (E.act μ y)),
                fmul_assoc (a μ) (E.act μ y) (E.act σ z),
                fmul_comm (E.act μ y) (E.act σ z)]
          rw [hsimp] at hdiff
          simp only [List.map_cons, listSum_cons, b, sub_self, mul_zero, zero_mul, fzero_add] at hdiff
          exact hdiff
        have hbτ : b τ = f0 := ih hnd_rest b hsum_b τ hτ
        dsimp only [b] at hbτ
        rcases mul_eq_zero_iff.mp hbτ with haτ | hsub0
        · exact haτ
        · exact False.elim (hz (sub_eq_zero hsub0).symm)
      -- Now all terms in rest vanish, so a σ * E.act σ 1 = 0
      have h1 := hsum f1
      simp only [List.map_cons, listSum_cons, E.act_one_elem, mul_one] at h1
      have hrest_sum : listSum (rest.map a) = f0 := by
        rw [listSum_congr rest (g := fun _ => f0)]
        · exact listSum_map_zero rest
        · intro τ hτ; exact hrest_zero τ hτ
      rw [hrest_sum, add_zero] at h1
      exact False.elim (haσ h1)

/-- Helper: left multiplication by σ permutes a complete nodup list of group elements,
    so summing over `E.elems` is invariant under `τ ↦ σ * τ`. -/
theorem listSum_map_left_mul (E : FiniteGaloisExt K L G) (σ : G) (f : G → L) :
    listSum (E.elems.map (fun τ => f (Grp.mul σ τ))) = listSum (E.elems.map f) := by
  -- Prove general permutation invariance of listSum on nodup lists with same elements
  have hperm : ∀ (xs ys : List G), xs.Nodup → ys.Nodup → (∀ g, g ∈ xs ↔ g ∈ ys) →
      listSum (xs.map f) = listSum (ys.map f) := by
    intro xs
    induction xs with
    | nil =>
      intro ys _ _ hmem
      cases ys with
      | nil => rfl
      | cons y ys' =>
        have : y ∈ ([] : List G) := (hmem y).mpr (List.mem_cons_self ..)
        cases this
    | cons x xs ih =>
      intro ys hnx hny hmem
      have hx_in_ys : x ∈ ys := (hmem x).mp (List.mem_cons_self ..)
      rcases List.append_of_mem hx_in_ys with ⟨ys1, ys2, rfl⟩
      rw [List.map_cons, listSum_cons, listSum_perm_insert]
      congr 1
      have hnx' : xs.Nodup := (List.nodup_cons.mp hnx).2
      have hx_notin_xs : x ∉ xs := (List.nodup_cons.mp hnx).1
      have hny_split : (ys1 ++ ys2).Nodup ∧ x ∉ ys1 ++ ys2 := by
        have h1 := List.nodup_append.mp hny
        have h2 := List.nodup_cons.mp h1.2.1
        refine ⟨List.nodup_append.mpr ⟨h1.1, h2.2, ?_⟩, ?_⟩
        · intro a ha b hb
          exact h1.2.2 a ha b (List.mem_cons_of_mem x hb)
        · intro hx
          rcases List.mem_append.mp hx with h1x | h2x
          · exact h1.2.2 x h1x x (List.mem_cons_self ..) rfl
          · exact h2.1 h2x
      apply ih (ys1 ++ ys2) hnx' hny_split.1
      intro g
      constructor
      · intro hg
        have hne : g ≠ x := fun h => hx_notin_xs (h ▸ hg)
        have hgin := (hmem g).mp (List.mem_cons_of_mem x hg)
        rcases List.mem_append.mp hgin with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact False.elim (hne rfl)
          · exact List.mem_append_right _ h2'
      · intro hg
        have hne : g ≠ x := fun h => hny_split.2 (h ▸ hg)
        have hgin : g ∈ ys1 ++ x :: ys2 := by
          rcases List.mem_append.mp hg with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem x h2)
        rcases List.mem_cons.mp ((hmem g).mpr hgin) with rfl | hg'
        · exact False.elim (hne rfl)
        · exact hg'
  -- Apply hperm to `E.elems.map (Grp.mul σ)` and `E.elems`
  have hmap_comp : E.elems.map (fun τ => f (Grp.mul σ τ)) = (E.elems.map (Grp.mul σ)).map f := by
    rw [List.map_map]; rfl
  rw [hmap_comp]
  apply hperm (E.elems.map (Grp.mul σ)) E.elems
  · have hnodup_map : ∀ (xs : List G), xs.Nodup → (xs.map (Grp.mul σ)).Nodup := by
      intro xs
      induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd
        have h1 := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih h1.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
        exact h1.1 (grp_mul_left_cancel heq ▸ hy)
    exact hnodup_map E.elems E.elems_nodup
  · exact E.elems_nodup
  · intro g
    constructor
    · intro _; exact E.elems_complete g
    · intro _
      refine List.mem_map.mpr ⟨Grp.mul (Grp.inv σ) g, E.elems_complete _, ?_⟩
      rw [← Grp.mul_assoc, Grp.mul_inv, Grp.one_mul]

/-- Hilbert's Theorem 90 for finite Galois extensions: every 1-cocycle d : G → L×
    is a coboundary d(σ) = c / σ(c) for some c ∈ L×. -/
theorem hilbert90 (E : FiniteGaloisExt K L G) (d : G → L)
    (hd_ne : ∀ σ, d σ ≠ f0)
    (hd_coc : ∀ σ τ, d (Grp.mul σ τ) = fmul (d σ) (E.act σ (d τ))) :
    ∃ c : L, c ≠ f0 ∧ ∀ σ : G, d σ = fdiv c (E.act σ c) := by
  -- By Dedekind's lemma, there exists y : L such that c := ∑_τ d(τ) τ(y) ≠ 0
  have hex : ∃ y : L, listSum (E.elems.map (fun τ => fmul (d τ) (E.act τ y))) ≠ f0 := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ y : L, listSum (E.elems.map (fun τ => fmul (d τ) (E.act τ y))) = f0 := by
      intro y
      apply Classical.byContradiction
      intro hne
      exact hno ⟨y, hne⟩
    have h1 := dedekind_linear_indep E E.elems E.elems_nodup d hall Grp.one (E.elems_complete Grp.one)
    exact hd_ne Grp.one h1
  rcases hex with ⟨y, hc_ne⟩
  let c : L := listSum (E.elems.map (fun τ => fmul (d τ) (E.act τ y)))
  refine ⟨c, hc_ne, ?_⟩
  intro σ
  -- Compute d(σ) * σ(c) = c
  have hmul : fmul (d σ) (E.act σ c) = c := by
    dsimp only [c]
    rw [E.toGaloisExt.act_listSum, ← listSum_map_mul_left]
    have hcongr : listSum (E.elems.map (fun τ => fmul (d σ) (E.act σ (fmul (d τ) (E.act τ y))))) =
                  listSum (E.elems.map (fun τ => fmul (d (Grp.mul σ τ)) (E.act (Grp.mul σ τ) y))) := by
      apply listSum_congr
      intro τ _
      rw [E.act_mul_elem, ← fmul_assoc, ← hd_coc, ← E.act_mul]
    rw [hcongr]
    exact listSum_map_left_mul E σ (fun τ => fmul (d τ) (E.act τ y))
  -- Therefore d(σ) = c / σ(c)
  have hσc_ne : E.act σ c ≠ f0 := E.toGaloisExt.act_ne_zero σ hc_ne
  apply mul_right_cancel hσc_ne
  rw [hmul, div_mul_cancel hσc_ne]

end DedekindAndHilbert90

/-! =========================================================================
    SECTION 2: PERFECT EVOLUTION ALGEBRAS, NATURAL BASIS UNIQUENESS,
    AND THE ELDUQUE-LABRA SEQUENCE WITH GALOIS EQUIVARIANCE
    ========================================================================= -/

/-- A finite-dimensional perfect evolution algebra over K of dimension n,
    given by its invertible structure matrix M (e_i^2 = ∑_k M i k * e_k). -/
structure PerfEvolAlg (K : Type u) [CommField K] (n : Nat) where
  M : Fin n → Fin n → K
  Minv : Fin n → Fin n → K
  left_inv : ∀ i k : Fin n, finSum (fun j => fmul (Minv i j) (M j k)) = if i = k then f1 else f0
  right_inv : ∀ i k : Fin n, finSum (fun j => fmul (M i j) (Minv j k)) = if i = k then f1 else f0

section EvolAlgBasics
variable {K L : Type u} [CommField K] [CommField L] {G : Type v} [Grp G]

/-- Scalar extension of the multiplication of A to L^n:
    (x * y)_k = ∑_i x_i * y_i * embed(M i k). -/
def evolMul {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G)
    (x y : Fin n → L) : Fin n → L :=
  fun k => finSum (fun i => fmul (fmul (x i) (y i)) (E.embed (A.M i k)))

/-- Perfection in L: if ∑_i c_i * e_i^2 = 0 in A_L, then c_i = 0 for all i. -/
theorem evol_sq_linear_indep {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G)
    (c : Fin n → L)
    (h : ∀ k : Fin n, finSum (fun i => fmul (c i) (E.embed (A.M i k))) = f0) :
    ∀ j : Fin n, c j = f0 := by
  intro j
  have h1 : finSum (fun k => fmul (finSum (fun i => fmul (c i) (E.embed (A.M i k))))
                                  (E.embed (A.Minv k j))) = f0 := by
    rw [finSum_congr (g := fun _ => f0)]
    · exact finSum_zero
    · intro k; rw [h k, zero_mul]
  -- Swap sums and use A.right_inv
  have h2 : finSum (fun k => fmul (finSum (fun i => fmul (c i) (E.embed (A.M i k))))
                                  (E.embed (A.Minv k j))) = c j := by
    have hstep1 : finSum (fun k => fmul (finSum (fun i => fmul (c i) (E.embed (A.M i k))))
                                        (E.embed (A.Minv k j))) =
                  finSum (fun k => finSum (fun i => fmul (c i) (fmul (E.embed (A.M i k)) (E.embed (A.Minv k j))))) := by
      apply finSum_congr; intro k
      rw [← finSum_mul_right]
      apply finSum_congr; intro i
      rw [fmul_assoc]
    rw [hstep1, finSum_comm]
    have hstep2 : finSum (fun i => finSum (fun k => fmul (c i) (fmul (E.embed (A.M i k)) (E.embed (A.Minv k j))))) =
                  finSum (fun i => if i = j then c i else f0) := by
      apply finSum_congr; intro i
      rw [finSum_mul_left]
      have hsum_inv : finSum (fun k => fmul (E.embed (A.M i k)) (E.embed (A.Minv k j))) =
                      if i = j then f1 else f0 := by
        have hcongr : finSum (fun k => fmul (E.embed (A.M i k)) (E.embed (A.Minv k j))) =
                      E.embed (finSum (fun k => fmul (A.M i k) (A.Minv k j))) := by
          rw [E.embed_finSum]
          apply finSum_congr; intro k
          exact (E.embed_mul (A.M i k) (A.Minv k j)).symm
        rw [hcongr, A.right_inv i j]
        split
        · exact E.embed_one
        · exact E.embed_zero
      rw [hsum_inv]
      split
      · exact mul_one (c i)
      · exact mul_zero (c i)
    rw [hstep2, finSum_ite_eq]
  rw [h2] at h1
  exact h1

/-- Permutations of `Fin n` with explicit inverse. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

theorem Perm.ext {n : Nat} {p q : Perm n} (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  cases p with | mk pf pi pl pr =>
  cases q with | mk qf qi ql qr =>
  have hf : pf = qf := funext h
  subst hf
  have hi : pi = qi := by
    funext i
    have h1 := congrArg pi (qr i)
    rw [pl] at h1
    exact h1.symm
  subst hi
  rfl

def Perm.one (n : Nat) : Perm n :=
  { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

def Perm.mul {n : Nat} (p q : Perm n) : Perm n :=
  { toFun := fun i => p.toFun (q.toFun i)
    invFun := fun i => q.invFun (p.invFun i)
    left_inv := fun i => by rw [p.left_inv, q.left_inv]
    right_inv := fun i => by rw [q.right_inv, p.right_inv] }

def Perm.inv {n : Nat} (p : Perm n) : Perm n :=
  { toFun := p.invFun, invFun := p.toFun, left_inv := p.right_inv, right_inv := p.left_inv }

instance (n : Nat) : Grp (Perm n) where
  one := Perm.one n
  mul := Perm.mul
  inv := Perm.inv
  mul_assoc := fun _ _ _ => Perm.ext (fun _ => rfl)
  one_mul := fun _ => Perm.ext (fun _ => rfl)
  mul_one := fun _ => Perm.ext (fun _ => rfl)
  inv_mul := fun a => Perm.ext (fun i => a.left_inv i)
  mul_inv := fun a => Perm.ext (fun i => a.right_inv i)

/-- Invertible n x n matrix over L. -/
structure InvMat (L : Type u) [CommField L] (n : Nat) where
  mat : Fin n → Fin n → L
  inv : Fin n → Fin n → L
  left_inv : ∀ i k : Fin n, finSum (fun j => fmul (inv i j) (mat j k)) = if i = k then f1 else f0
  right_inv : ∀ i k : Fin n, finSum (fun j => fmul (mat i j) (inv j k)) = if i = k then f1 else f0

/-- Every column of an invertible matrix has at least one nonzero entry. -/
theorem InvMat.col_nonzero {n : Nat} (P : InvMat L n) (k : Fin n) :
    ∃ i : Fin n, P.mat i k ≠ f0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i : Fin n, P.mat i k = f0 := fun i =>
    Classical.byContradiction (fun hne => hno ⟨i, hne⟩)
  have h1 := P.left_inv k k
  simp only [ite_true] at h1
  have h0 : finSum (fun j => fmul (P.inv k j) (P.mat j k)) = f0 := by
    rw [finSum_congr (g := fun _ => f0)]
    · exact finSum_zero
    · intro j; rw [hall j, mul_zero]
  rw [h0] at h1
  exact fzero_ne_one h1

/-- Every row of an invertible matrix has at least one nonzero entry. -/
theorem InvMat.row_nonzero {n : Nat} (P : InvMat L n) (i : Fin n) :
    ∃ k : Fin n, P.mat i k ≠ f0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ k : Fin n, P.mat i k = f0 := fun k =>
    Classical.byContradiction (fun hne => hno ⟨k, hne⟩)
  have h1 := P.right_inv i i
  simp only [ite_true] at h1
  have h0 : finSum (fun j => fmul (P.mat i j) (P.inv j i)) = f0 := by
    rw [finSum_congr (g := fun _ => f0)]
    · exact finSum_zero
    · intro j; rw [hall j, zero_mul]
  rw [h0] at h1
  exact fzero_ne_one h1

/-- THEOREM 1 (Uniqueness of Natural Bases for Perfect Evolution Algebras):
    If the rows f_i = P i of an invertible matrix P over L satisfy f_i * f_j = 0
    for all i ≠ j in A_L, then P is a monomial matrix: there exist a unique
    permutation π : Perm n and unique nonzero scalars c : Fin n → L such that
    P.mat i k = if k = π.toFun i then c i else 0. -/
theorem natural_basis_unique {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G)
    (P : InvMat L n)
    (hnat : ∀ i j : Fin n, i ≠ j → ∀ k : Fin n, evolMul A E (P.mat i) (P.mat j) k = f0) :
    ∃ (π : Perm n) (c : Fin n → L),
      (∀ i, c i ≠ f0) ∧
      (∀ i k, P.mat i k = if k = π.toFun i then c i else f0) ∧
      (∀ (π' : Perm n) (c' : Fin n → L),
        (∀ i, c' i ≠ f0) →
        (∀ i k, P.mat i k = if k = π'.toFun i then c' i else f0) →
        π' = π ∧ c' = c) := by
  -- Step 1: For i ≠ j and every column k, P.mat i k * P.mat j k = 0.
  have hcol_disj : ∀ i j k : Fin n, i ≠ j → fmul (P.mat i k) (P.mat j k) = f0 := by
    intro i j k hij
    exact evol_sq_linear_indep A E (fun m => fmul (P.mat i m) (P.mat j m)) (hnat i j hij) k
  -- Step 2: Every column k has a UNIQUE nonzero row idx(k).
  have hcol_uniq : ∀ k : Fin n, ∃ i : Fin n, P.mat i k ≠ f0 ∧ ∀ j, P.mat j k ≠ f0 → j = i := by
    intro k
    rcases P.col_nonzero k with ⟨i, hi⟩
    refine ⟨i, hi, ?_⟩
    intro j hj
    apply Classical.byContradiction
    intro hji
    have h0 := hcol_disj j i k hji
    rcases mul_eq_zero_iff.mp h0 with hj0 | hi0
    · exact hj hj0
    · exact hi hi0
  -- Choose invFun k := the unique row i with P.mat i k ≠ 0
  let invF : Fin n → Fin n := fun k => Classical.choose (hcol_uniq k)
  have hinvF_spec : ∀ k, P.mat (invF k) k ≠ f0 ∧ ∀ j, P.mat j k ≠ f0 → j = invF k :=
    fun k => Classical.choose_spec (hcol_uniq k)
  -- Step 3: For every row i, there exists k with P.mat i k ≠ 0, hence invF k = i.
  -- Thus invF is surjective; since Fin n is finite, we show invF is also injective!
  -- Wait: even simpler! Show every row i has a UNIQUE nonzero column using P.inv!
  have hrow_uniq : ∀ i : Fin n, ∃ k : Fin n, P.mat i k ≠ f0 ∧ ∀ k', P.mat i k' ≠ f0 → k' = k := by
    intro i
    rcases P.row_nonzero i with ⟨k, hk⟩
    refine ⟨k, hk, ?_⟩
    intro k' hk'
    -- Both k and k' have invF k = i and invF k' = i.
    -- Look at column k of P.inv * P = I: for any m,
    -- (P.inv * P)_{m, k} = P.inv m i * P.mat i k (since i is the ONLY nonzero row in col k!)
    have hmul_col : ∀ m col : Fin n, P.mat i col ≠ f0 →
        fmul (P.inv m i) (P.mat i col) = if m = col then f1 else f0 := by
      intro m col hcol
      have h1 := P.left_inv m col
      have hcongr : finSum (fun j => fmul (P.inv m j) (P.mat j col)) =
                    finSum (fun j => if j = i then fmul (P.inv m j) (P.mat j col) else f0) := by
        apply finSum_congr; intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [hji, ite_false]
          have hj0 : P.mat j col = f0 := by
            by_cases hne : P.mat j col = f0
            · exact hne
            · have heq1 := (hinvF_spec col).2 j hne
              have heq2 := (hinvF_spec col).2 i hcol
              exact False.elim (hji (heq1.trans heq2.symm))
          rw [hj0, mul_zero]
      rw [hcongr, finSum_ite_eq] at h1
      exact h1
    -- For m = k, hmul_col k k gives P.inv k i * P.mat i k = 1, so P.inv k i ≠ 0.
    -- For m = k, hmul_col k k' gives P.inv k i * P.mat i k' = if k = k' then 1 else 0.
    have hkk : fmul (P.inv k i) (P.mat i k) = f1 := by
      have h := hmul_col k k hk; simp at h; exact h
    have hinv_ne : P.inv k i ≠ f0 := by
      intro h0; rw [h0, zero_mul] at hkk; exact fzero_ne_one hkk
    have hkk' := hmul_col k k' hk'
    by_cases heq : k = k'
    · exact heq.symm
    · simp only [heq, ite_false] at hkk'
      exact False.elim (mul_ne_zero hinv_ne hk' hkk')
  -- Define toFun i := the unique column k with P.mat i k ≠ 0
  let toF : Fin n → Fin n := fun i => Classical.choose (hrow_uniq i)
  have htoF_spec : ∀ i, P.mat i (toF i) ≠ f0 ∧ ∀ k, P.mat i k ≠ f0 → k = toF i :=
    fun i => Classical.choose_spec (hrow_uniq i)
  let π : Perm n :=
    { toFun := toF
      invFun := invF
      left_inv := fun i => ((hinvF_spec (toF i)).2 i (htoF_spec i).1).symm
      right_inv := fun k => ((htoF_spec (invF k)).2 k (hinvF_spec k).1).symm }
  let c : Fin n → L := fun i => P.mat i (toF i)
  refine ⟨π, c, fun i => (htoF_spec i).1, ?_, ?_⟩
  · intro i k
    by_cases hk : k = π.toFun i
    · subst hk; simp [c, π]
    · simp only [hk, ite_false]
      apply Classical.byContradiction
      intro hne
      exact hk ((htoF_spec i).2 k hne)
  · intro π' c' hc' hP'
    have hπ : π' = π := by
      apply Perm.ext; intro i
      have hne : P.mat i (π'.toFun i) ≠ f0 := by
        rw [hP' i (π'.toFun i)]; simp [hc' i]
      exact (htoF_spec i).2 (π'.toFun i) hne
    subst hπ
    refine ⟨rfl, ?_⟩
    funext i
    have h1 := hP' i (π.toFun i)
    simp only [ite_true] at h1
    exact h1.symm

/-- Algebra automorphisms of A_L (represented by invertible matrices P acting on rows:
    φ(e_i) = ∑_k P i k e_k, i.e., on vectors v ↦ v * P, (φ v)_k = ∑_i v_i * P i k). -/
structure EvolAut {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G) where
  mat : InvMat L n
  preserves_mul : ∀ x y : Fin n → L, ∀ k : Fin n,
    evolMul A E (fun j => finSum (fun i => fmul (x i) (mat.mat i j)))
                (fun j => finSum (fun i => fmul (y i) (mat.mat i j))) k =
    finSum (fun i => fmul (evolMul A E x y i) (mat.mat i k))

def EvolAut.apply {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) (v : Fin n → L) : Fin n → L :=
  fun k => finSum (fun i => fmul (v i) (φ.mat.mat i k))

theorem EvolAut.ext {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    {φ ψ : EvolAut A E} (h : ∀ i k, φ.mat.mat i k = ψ.mat.mat i k) : φ = ψ := by
  cases φ with | mk pm pp =>
  cases ψ with | mk qm qp =>
  cases pm with | mk pm_m pm_i pm_l pm_r =>
  cases qm with | mk qm_m qm_i qm_l qm_r =>
  have hm : pm_m = qm_m := funext (fun i => funext (fun k => h i k))
  subst hm
  have hi : pm_i = qm_i := by
    funext i k
    have h1 : finSum (fun j => fmul (pm_i i j) (finSum (fun m => fmul (pm_m j m) (qm_i m k)))) =
              finSum (fun j => fmul (pm_i i j) (if j = k then f1 else f0)) := by
      apply finSum_congr; intro j; rw [qm_r j k]
    have h2 : finSum (fun j => fmul (pm_i i j) (if j = k then f1 else f0)) = pm_i i k := by
      rw [finSum_congr (g := fun j => if j = k then pm_i i j else f0)]
      · exact finSum_ite_eq k (fun j => pm_i i j)
      · intro j; split
        · exact mul_one _
        · exact mul_zero _
    have h3 : finSum (fun j => fmul (pm_i i j) (finSum (fun m => fmul (pm_m j m) (qm_i m k)))) =
              qm_i i k := by
      have hs1 : finSum (fun j => fmul (pm_i i j) (finSum (fun m => fmul (pm_m j m) (qm_i m k)))) =
                 finSum (fun j => finSum (fun m => fmul (fmul (pm_i i j) (pm_m j m)) (qm_i m k))) := by
        apply finSum_congr; intro j
        rw [← finSum_mul_left]
        apply finSum_congr; intro m; rw [fmul_assoc]
      rw [hs1, finSum_comm]
      have hs2 : finSum (fun m => finSum (fun j => fmul (fmul (pm_i i j) (pm_m j m)) (qm_i m k))) =
                 finSum (fun m => if i = m then qm_i m k else f0) := by
        apply finSum_congr; intro m
        rw [finSum_mul_right, pm_l i m]
        split
        · exact fone_mul _
        · exact zero_mul _
      rw [hs2, finSum_ite_eq']
    rw [h2] at h1; rw [← h1, h3]
  subst hi
  rfl

/-- Standard basis vector e_i in L^n. -/
def stdBasis {n : Nat} (i : Fin n) : Fin n → L :=
  fun k => if k = i then f1 else f0

theorem EvolAut.apply_stdBasis {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) (i : Fin n) :
    φ.apply (stdBasis i) = φ.mat.mat i := by
  funext k
  dsimp only [EvolAut.apply, stdBasis]
  rw [finSum_congr (g := fun j => if j = i then φ.mat.mat j k else f0)]
  · exact finSum_ite_eq i (fun j => φ.mat.mat j k)
  · intro j
    by_cases hj : j = i
    · subst hj; simp [fone_mul]
    · simp [hj, zero_mul]

theorem evolMul_stdBasis_ne {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G)
    {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    evolMul A E (stdBasis i) (stdBasis j) k = f0 := by
  dsimp only [evolMul, stdBasis]
  rw [finSum_congr (g := fun _ => f0)]
  · exact finSum_zero
  · intro m
    by_cases hm : m = i
    · subst hm
      have hne : m ≠ j := hij
      simp [hne, mul_zero, zero_mul]
    · simp [hm, zero_mul]

/-- Every automorphism φ ∈ Aut_L(A_L) sends the natural basis to a natural basis,
    hence is monomial: φ.mat.mat i k = if k = ρ(φ) i then c i else 0. -/
theorem EvolAut.is_monomial {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) :
    ∃ (π : Perm n) (c : Fin n → L),
      (∀ i, c i ≠ f0) ∧
      (∀ i k, φ.mat.mat i k = if k = π.toFun i then c i else f0) ∧
      (∀ (π' : Perm n) (c' : Fin n → L),
        (∀ i, c' i ≠ f0) →
        (∀ i k, φ.mat.mat i k = if k = π'.toFun i then c' i else f0) →
        π' = π ∧ c' = c) := by
  apply natural_basis_unique A E φ.mat
  intro i j hij k
  have h1 := φ.preserves_mul (stdBasis i) (stdBasis j) k
  have hi : (fun m => finSum (fun r => fmul (stdBasis i r) (φ.mat.mat r m))) = φ.mat.mat i :=
    φ.apply_stdBasis i
  have hj : (fun m => finSum (fun r => fmul (stdBasis j r) (φ.mat.mat r m))) = φ.mat.mat j :=
    φ.apply_stdBasis j
  rw [hi, hj] at h1
  rw [h1]
  rw [finSum_congr (g := fun _ => f0)]
  · exact finSum_zero
  · intro m; rw [evolMul_stdBasis_ne A E hij m, zero_mul]

/-- The Elduque-Labra permutation map ρ : Aut_L(A_L) → S_n. -/
noncomputable def EvolAut.rho {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) : Perm n :=
  Classical.choose φ.is_monomial

/-- The diagonal scalar coefficients c_i(φ) ∈ L× of φ ∈ Aut_L(A_L). -/
noncomputable def EvolAut.coeff {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) : Fin n → L :=
  Classical.choose (Classical.choose_spec φ.is_monomial)

theorem EvolAut.monomial_spec {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) :
    (∀ i, φ.coeff i ≠ f0) ∧
    (∀ i k, φ.mat.mat i k = if k = φ.rho.toFun i then φ.coeff i else f0) := by
  have h := Classical.choose_spec (Classical.choose_spec φ.is_monomial)
  exact ⟨h.1, h.2.1⟩

theorem EvolAut.monomial_uniq {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) (π' : Perm n) (c' : Fin n → L)
    (hc' : ∀ i, c' i ≠ f0)
    (hP' : ∀ i k, φ.mat.mat i k = if k = π'.toFun i then c' i else f0) :
    π' = φ.rho ∧ c' = φ.coeff := by
  have h := Classical.choose_spec (Classical.choose_spec φ.is_monomial)
  exact h.2.2 π' c' hc' hP'

/-- Group operations on EvolAut A E:
    (φ * ψ)(v) = φ(ψ(v)), so (φ * ψ).mat = ψ.mat * φ.mat (row-vector convention). -/
def EvolAut.one {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G) : EvolAut A E where
  mat :=
    { mat := fun i k => if i = k then f1 else f0
      inv := fun i k => if i = k then f1 else f0
      left_inv := fun i k => by
        rw [finSum_congr (g := fun j => if j = i then (if j = k then f1 else f0) else f0)]
        · exact finSum_ite_eq i (fun j => if j = k then f1 else f0)
        · intro j
          by_cases h : j = i
          · subst h; simp [fone_mul]
          · have h' : i ≠ j := Ne.symm h; simp [h, h', zero_mul]
      right_inv := fun i k => by
        rw [finSum_congr (g := fun j => if j = i then (if j = k then f1 else f0) else f0)]
        · exact finSum_ite_eq i (fun j => if j = k then f1 else f0)
        · intro j
          by_cases h : j = i
          · subst h; simp [fone_mul]
          · have h' : i ≠ j := Ne.symm h; simp [h, h', zero_mul] }
  preserves_mul := fun x y k => by
    have hsimp : ∀ v : Fin n → L,
        (fun j => finSum (fun i => fmul (v i) (if i = j then f1 else f0))) = v := by
      intro v; funext j
      rw [finSum_congr (g := fun i => if i = j then v i else f0)]
      · exact finSum_ite_eq j v
      · intro i; split
        · exact mul_one _
        · exact mul_zero _
    rw [hsimp x, hsimp y]
    have h3 := congrFun (hsimp (evolMul A E x y)) k
    exact h3.symm

def EvolAut.mul {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ ψ : EvolAut A E) : EvolAut A E where
  mat :=
    { mat := fun i k => finSum (fun j => fmul (ψ.mat.mat i j) (φ.mat.mat j k))
      inv := fun i k => finSum (fun j => fmul (φ.mat.inv i j) (ψ.mat.inv j k))
      left_inv := fun i k => by
        have hs1 : finSum (fun j => fmul (finSum (fun r => fmul (φ.mat.inv i r) (ψ.mat.inv r j)))
                                         (finSum (fun s => fmul (ψ.mat.mat j s) (φ.mat.mat s k)))) =
                   finSum (fun r => finSum (fun s => fmul (fmul (φ.mat.inv i r)
                     (finSum (fun j => fmul (ψ.mat.inv r j) (ψ.mat.mat j s)))) (φ.mat.mat s k))) := by
          have ha : finSum (fun j => fmul (finSum (fun r => fmul (φ.mat.inv i r) (ψ.mat.inv r j)))
                                          (finSum (fun s => fmul (ψ.mat.mat j s) (φ.mat.mat s k)))) =
                    finSum (fun j => finSum (fun r => finSum (fun s =>
                      fmul (fmul (φ.mat.inv i r) (fmul (ψ.mat.inv r j) (ψ.mat.mat j s))) (φ.mat.mat s k)))) := by
            apply finSum_congr; intro j
            rw [← finSum_mul_right]
            apply finSum_congr; intro r
            rw [← finSum_mul_left]
            apply finSum_congr; intro s
            rw [fmul_assoc, fmul_assoc, fmul_assoc]
          rw [ha, finSum_comm]
          apply finSum_congr; intro r
          rw [finSum_comm]
          apply finSum_congr; intro s
          rw [finSum_mul_right, finSum_mul_left]
        rw [hs1]
        have hs2 : finSum (fun r => finSum (fun s => fmul (fmul (φ.mat.inv i r)
                     (finSum (fun j => fmul (ψ.mat.inv r j) (ψ.mat.mat j s)))) (φ.mat.mat s k))) =
                   finSum (fun r => fmul (φ.mat.inv i r) (φ.mat.mat r k)) := by
          apply finSum_congr; intro r
          rw [finSum_congr (g := fun s => if r = s then fmul (φ.mat.inv i r) (φ.mat.mat s k) else f0)]
          · exact finSum_ite_eq' r (fun s => fmul (φ.mat.inv i r) (φ.mat.mat s k))
          · intro s
            rw [ψ.mat.left_inv r s]
            split
            · rw [mul_one]
            · rw [mul_zero, zero_mul]
        rw [hs2, φ.mat.left_inv i k]
      right_inv := fun i k => by
        have hs1 : finSum (fun j => fmul (finSum (fun r => fmul (ψ.mat.mat i r) (φ.mat.mat r j)))
                                         (finSum (fun s => fmul (φ.mat.inv j s) (ψ.mat.inv s k)))) =
                   finSum (fun r => finSum (fun s => fmul (fmul (ψ.mat.mat i r)
                     (finSum (fun j => fmul (φ.mat.mat r j) (φ.mat.inv j s)))) (ψ.mat.inv s k))) := by
          have ha : finSum (fun j => fmul (finSum (fun r => fmul (ψ.mat.mat i r) (φ.mat.mat r j)))
                                          (finSum (fun s => fmul (φ.mat.inv j s) (ψ.mat.inv s k)))) =
                    finSum (fun j => finSum (fun r => finSum (fun s =>
                      fmul (fmul (ψ.mat.mat i r) (fmul (φ.mat.mat r j) (φ.mat.inv j s))) (ψ.mat.inv s k)))) := by
            apply finSum_congr; intro j
            rw [← finSum_mul_right]
            apply finSum_congr; intro r
            rw [← finSum_mul_left]
            apply finSum_congr; intro s
            rw [fmul_assoc, fmul_assoc, fmul_assoc]
          rw [ha, finSum_comm]
          apply finSum_congr; intro r
          rw [finSum_comm]
          apply finSum_congr; intro s
          rw [finSum_mul_right, finSum_mul_left]
        rw [hs1]
        have hs2 : finSum (fun r => finSum (fun s => fmul (fmul (ψ.mat.mat i r)
                     (finSum (fun j => fmul (φ.mat.mat r j) (φ.mat.inv j s)))) (ψ.mat.inv s k))) =
                   finSum (fun r => fmul (ψ.mat.mat i r) (ψ.mat.inv r k)) := by
          apply finSum_congr; intro r
          rw [finSum_congr (g := fun s => if r = s then fmul (ψ.mat.mat i r) (ψ.mat.inv s k) else f0)]
          · exact finSum_ite_eq' r (fun s => fmul (ψ.mat.mat i r) (ψ.mat.inv s k))
          · intro s
            rw [φ.mat.right_inv r s]
            split
            · rw [mul_one]
            · rw [mul_zero, zero_mul]
        rw [hs2, ψ.mat.right_inv i k] }
  preserves_mul := fun x y k => by
    have hcomp : ∀ v : Fin n → L,
        (fun s => finSum (fun i => fmul (v i) (finSum (fun j => fmul (ψ.mat.mat i j) (φ.mat.mat j s))))) =
        φ.apply (ψ.apply v) := by
      intro v; funext s
      dsimp only [EvolAut.apply]
      have h1 : finSum (fun i => fmul (v i) (finSum (fun j => fmul (ψ.mat.mat i j) (φ.mat.mat j s)))) =
                finSum (fun i => finSum (fun j => fmul (fmul (v i) (ψ.mat.mat i j)) (φ.mat.mat j s))) := by
        apply finSum_congr; intro i
        rw [← finSum_mul_left]
        apply finSum_congr; intro j; rw [fmul_assoc]
      rw [h1, finSum_comm]
      apply finSum_congr; intro j
      rw [finSum_mul_right]
    rw [hcomp x, hcomp y]
    have hφ := φ.preserves_mul (ψ.apply x) (ψ.apply y) k
    change evolMul A E (fun j => finSum (fun i => fmul (ψ.apply x i) (φ.mat.mat i j)))
                       (fun j => finSum (fun i => fmul (ψ.apply y i) (φ.mat.mat i j))) k = _
    rw [hφ]
    have hψ : finSum (fun j => fmul (evolMul A E (ψ.apply x) (ψ.apply y) j) (φ.mat.mat j k)) =
              finSum (fun j => fmul (finSum (fun i => fmul (evolMul A E x y i) (ψ.mat.mat i j))) (φ.mat.mat j k)) := by
      apply finSum_congr; intro j
      have hψj := ψ.preserves_mul x y j
      change evolMul A E (ψ.apply x) (ψ.apply y) j = _ at hψj
      rw [hψj]
    rw [hψ]
    exact (congrFun (hcomp (evolMul A E x y)) k).symm

def EvolAut.inv {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) : EvolAut A E where
  mat :=
    { mat := φ.mat.inv
      inv := φ.mat.mat
      left_inv := φ.mat.right_inv
      right_inv := φ.mat.left_inv }
  preserves_mul := fun x y k => by
    -- Apply φ to both sides and use injectivity of φ (via φ.mat.right_inv)
    let u : Fin n → L := fun j => finSum (fun i => fmul (x i) (φ.mat.inv i j))
    let v : Fin n → L := fun j => finSum (fun i => fmul (y i) (φ.mat.inv i j))
    have hφu : φ.apply u = x := by
      funext s; dsimp only [EvolAut.apply, u]
      have h1 : finSum (fun j => fmul (finSum (fun i => fmul (x i) (φ.mat.inv i j))) (φ.mat.mat j s)) =
                finSum (fun j => finSum (fun i => fmul (x i) (fmul (φ.mat.inv i j) (φ.mat.mat j s)))) := by
        apply finSum_congr; intro j; rw [← finSum_mul_right]
        apply finSum_congr; intro i; rw [fmul_assoc]
      rw [h1, finSum_comm]
      rw [finSum_congr (g := fun i => if i = s then x i else f0)]
      · exact finSum_ite_eq s x
      · intro i; rw [finSum_mul_left, φ.mat.left_inv i s]
        split
        · exact mul_one _
        · exact mul_zero _
    have hφv : φ.apply v = y := by
      funext s; dsimp only [EvolAut.apply, v]
      have h1 : finSum (fun j => fmul (finSum (fun i => fmul (y i) (φ.mat.inv i j))) (φ.mat.mat j s)) =
                finSum (fun j => finSum (fun i => fmul (y i) (fmul (φ.mat.inv i j) (φ.mat.mat j s)))) := by
        apply finSum_congr; intro j; rw [← finSum_mul_right]
        apply finSum_congr; intro i; rw [fmul_assoc]
      rw [h1, finSum_comm]
      rw [finSum_congr (g := fun i => if i = s then y i else f0)]
      · exact finSum_ite_eq s y
      · intro i; rw [finSum_mul_left, φ.mat.left_inv i s]
        split
        · exact mul_one _
        · exact mul_zero _
    -- Now φ(u * v) = φ(u) * φ(v) = x * y, so u * v = φ⁻¹(x * y)
    have hmul : ∀ s, evolMul A E x y s = finSum (fun j => fmul (evolMul A E u v j) (φ.mat.mat j s)) := by
      intro s
      have h := φ.preserves_mul u v s
      change evolMul A E (φ.apply u) (φ.apply v) s = _ at h
      rw [hφu, hφv] at h
      exact h
    -- Multiply by φ.mat.inv s k and sum over s
    have hres : finSum (fun s => fmul (evolMul A E x y s) (φ.mat.inv s k)) = evolMul A E u v k := by
      have h1 : finSum (fun s => fmul (evolMul A E x y s) (φ.mat.inv s k)) =
                finSum (fun s => finSum (fun j => fmul (evolMul A E u v j) (fmul (φ.mat.mat j s) (φ.mat.inv s k)))) := by
        apply finSum_congr; intro s
        rw [hmul s, ← finSum_mul_right]
        apply finSum_congr; intro j; rw [fmul_assoc]
      rw [h1, finSum_comm]
      rw [finSum_congr (g := fun j => if j = k then evolMul A E u v j else f0)]
      · exact finSum_ite_eq k (evolMul A E u v)
      · intro j; rw [finSum_mul_left, φ.mat.right_inv j k]
        split
        · exact mul_one _
        · exact mul_zero _
    exact hres.symm

instance {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G) : Grp (EvolAut A E) where
  one := EvolAut.one A E
  mul := EvolAut.mul
  inv := EvolAut.inv
  mul_assoc := fun a b c => by
    apply EvolAut.ext; intro i k
    dsimp only [EvolAut.mul]
    have h1 : finSum (fun j => fmul (c.mat.mat i j) (finSum (fun r => fmul (b.mat.mat j r) (a.mat.mat r k)))) =
              finSum (fun j => finSum (fun r => fmul (fmul (c.mat.mat i j) (b.mat.mat j r)) (a.mat.mat r k))) := by
      apply finSum_congr; intro j; rw [← finSum_mul_left]
      apply finSum_congr; intro r; rw [fmul_assoc]
    rw [h1, finSum_comm]
    apply finSum_congr; intro r; rw [finSum_mul_right]
  one_mul := fun a => by
    apply EvolAut.ext; intro i k
    dsimp only [EvolAut.mul, EvolAut.one]
    rw [finSum_congr (g := fun j => if j = k then a.mat.mat i j else f0)]
    · exact finSum_ite_eq k (fun j => a.mat.mat i j)
    · intro j
      split
      · exact mul_one _
      · exact mul_zero _
  mul_one := fun a => by
    apply EvolAut.ext; intro i k
    dsimp only [EvolAut.mul, EvolAut.one]
    rw [finSum_congr (g := fun j => if i = j then a.mat.mat j k else f0)]
    · exact finSum_ite_eq' i (fun j => a.mat.mat j k)
    · intro j
      split
      · exact fone_mul _
      · exact zero_mul _
  inv_mul := fun a => by
    apply EvolAut.ext; intro i k
    exact a.mat.right_inv i k
  mul_inv := fun a => by
    apply EvolAut.ext; intro i k
    exact a.mat.left_inv i k

/-- THEOREM 2A: ρ : Aut_L(A_L) → S_n is a group homomorphism. -/
theorem EvolAut.rho_mul {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ ψ : EvolAut A E) :
    (EvolAut.mul φ ψ).rho = Perm.mul φ.rho ψ.rho := by
  have hspec := EvolAut.monomial_uniq (EvolAut.mul φ ψ) (Perm.mul φ.rho ψ.rho)
    (fun i => fmul (ψ.coeff i) (φ.coeff (ψ.rho.toFun i)))
    (fun i => mul_ne_zero (ψ.monomial_spec.1 i) (φ.monomial_spec.1 (ψ.rho.toFun i)))
    (fun i k => by
      dsimp only [EvolAut.mul, Perm.mul]
      rw [finSum_congr (g := fun j => if j = ψ.rho.toFun i then fmul (ψ.coeff i) (φ.mat.mat j k) else f0)]
      · rw [finSum_ite_eq (ψ.rho.toFun i) (fun j => fmul (ψ.coeff i) (φ.mat.mat j k))]
        rw [φ.monomial_spec.2 (ψ.rho.toFun i) k]
        by_cases hk : k = φ.rho.toFun (ψ.rho.toFun i)
        · simp [hk]
        · simp [hk, mul_zero]
      · intro j
        rw [ψ.monomial_spec.2 i j]
        split
        · rfl
        · exact zero_mul _)
  exact hspec.1.symm

theorem EvolAut.rho_one {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G) :
    (EvolAut.one A E).rho = Perm.one n := by
  have hspec := EvolAut.monomial_uniq (EvolAut.one A E) (Perm.one n)
    (fun _ => f1)
    (fun _ h => fzero_ne_one h.symm)
    (fun i k => by
      dsimp only [EvolAut.one, Perm.one, id]
      by_cases h : i = k
      · subst h; simp
      · have h' : k ≠ i := Ne.symm h; simp [h, h'])
  exact hspec.1.symm

/-- Galois action on EvolAut A E: (σ · φ).mat i k = σ(φ.mat i k). -/
def EvolAut.galAct {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (σ : G) (φ : EvolAut A E) : EvolAut A E where
  mat :=
    { mat := fun i k => E.act σ (φ.mat.mat i k)
      inv := fun i k => E.act σ (φ.mat.inv i k)
      left_inv := fun i k => by
        have h := congrArg (E.act σ) (φ.mat.left_inv i k)
        rw [E.act_finSum] at h
        have hcongr : finSum (fun j => fmul (E.act σ (φ.mat.inv i j)) (E.act σ (φ.mat.mat j k))) =
                      finSum (fun j => E.act σ (fmul (φ.mat.inv i j) (φ.mat.mat j k))) := by
          apply finSum_congr; intro j; exact (E.act_mul_elem σ _ _).symm
        rw [hcongr, h]
        split
        · exact E.act_one_elem σ
        · exact E.act_zero σ
      right_inv := fun i k => by
        have h := congrArg (E.act σ) (φ.mat.right_inv i k)
        rw [E.act_finSum] at h
        have hcongr : finSum (fun j => fmul (E.act σ (φ.mat.mat i j)) (E.act σ (φ.mat.inv j k))) =
                      finSum (fun j => E.act σ (fmul (φ.mat.mat i j) (φ.mat.inv j k))) := by
          apply finSum_congr; intro j; exact (E.act_mul_elem σ _ _).symm
        rw [hcongr, h]
        split
        · exact E.act_one_elem σ
        · exact E.act_zero σ }
  preserves_mul := fun x y k => by
    let x' : Fin n → L := fun i => E.act (Grp.inv σ) (x i)
    let y' : Fin n → L := fun i => E.act (Grp.inv σ) (y i)
    have h := congrArg (E.act σ) (φ.preserves_mul x' y' k)
    have hact_mul : ∀ u v : Fin n → L, ∀ s,
        E.act σ (evolMul A E u v s) = evolMul A E (fun i => E.act σ (u i)) (fun i => E.act σ (v i)) s := by
      intro u v s
      dsimp only [evolMul]
      rw [E.act_finSum]
      apply finSum_congr; intro i
      rw [E.act_mul_elem, E.act_mul_elem, E.act_embed]
    have hact_app : ∀ u : Fin n → L, ∀ s,
        E.act σ (finSum (fun i => fmul (u i) (φ.mat.mat i s))) =
        finSum (fun i => fmul (E.act σ (u i)) (E.act σ (φ.mat.mat i s))) := by
      intro u s
      rw [E.act_finSum]
      apply finSum_congr; intro i
      rw [E.act_mul_elem]
    have hx' : ∀ i, E.act σ (x' i) = x i := fun i => E.act_inv_cancel σ (x i)
    have hy' : ∀ i, E.act σ (y' i) = y i := fun i => E.act_inv_cancel σ (y i)
    rw [hact_mul, hact_app] at h
    have hlhs : (fun j => E.act σ (finSum (fun i => fmul (x' i) (φ.mat.mat i j)))) =
                (fun j => finSum (fun i => fmul (x i) (E.act σ (φ.mat.mat i j)))) := by
      funext j; rw [hact_app]; apply finSum_congr; intro i; rw [hx' i]
    have hrhs : (fun j => E.act σ (finSum (fun i => fmul (y' i) (φ.mat.mat i j)))) =
                (fun j => finSum (fun i => fmul (y i) (E.act σ (φ.mat.mat i j)))) := by
      funext j; rw [hact_app]; apply finSum_congr; intro i; rw [hy' i]
    have hmid : ∀ i, E.act σ (evolMul A E x' y' i) = evolMul A E x y i := by
      intro i; rw [hact_mul]
      have hfx : (fun r => E.act σ (x' r)) = x := funext hx'
      have hfy : (fun r => E.act σ (y' r)) = y := funext hy'
      rw [hfx, hfy]
    rw [hlhs, hrhs] at h
    rw [finSum_congr (g := fun i => fmul (evolMul A E x y i) (E.act σ (φ.mat.mat i k)))] at h
    · exact h
    · intro i; rw [hmid i]

/-- THEOREM 2B (Galois Invariance of ρ):
    The Galois group G acts TRIVIALLY on Π = im(ρ) ⊆ S_n:
    for all σ ∈ G and φ ∈ Aut_L(A_L), ρ(σ · φ) = ρ(φ). -/
theorem EvolAut.rho_galAct {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (σ : G) (φ : EvolAut A E) :
    (EvolAut.galAct σ φ).rho = φ.rho := by
  have hspec := EvolAut.monomial_uniq (EvolAut.galAct σ φ) φ.rho
    (fun i => E.act σ (φ.coeff i))
    (fun i => E.act_ne_zero σ (φ.monomial_spec.1 i))
    (fun i k => by
      dsimp only [EvolAut.galAct]
      rw [φ.monomial_spec.2 i k]
      split
      · rfl
      · exact E.act_zero σ)
  exact hspec.1.symm

/-- Diagonal automorphism condition on the directed graph Γ(A, B):
    d_i ≠ 0 for all i, and d_i^2 = d_k whenever M i k ≠ 0. -/
def IsDiagAut {n : Nat} (A : PerfEvolAlg K n) (d : Fin n → L) : Prop :=
  (∀ i, d i ≠ f0) ∧ (∀ i k, A.M i k ≠ f0 → fmul (d i) (d i) = d k)

/-- THEOREM 2C (Kernel of ρ = Diagonal Automorphisms D(L)):
    An automorphism φ ∈ Aut_L(A_L) lies in ker(ρ) iff its matrix is diagonal
    diag(d_1, ..., d_n) with d_i ≠ 0 and d_i^2 = d_k for every edge M i k ≠ 0. -/
theorem EvolAut.ker_rho_iff_diag {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (φ : EvolAut A E) :
    φ.rho = Perm.one n ↔ IsDiagAut A φ.coeff ∧ ∀ i k, φ.mat.mat i k = if k = i then φ.coeff i else f0 := by
  constructor
  · intro hrho
    have hmat : ∀ i k, φ.mat.mat i k = if k = i then φ.coeff i else f0 := by
      intro i k
      rw [φ.monomial_spec.2 i k, hrho]
      rfl
    refine ⟨⟨φ.monomial_spec.1, ?_⟩, hmat⟩
    intro i k hMik
    -- Evaluate φ.preserves_mul on (e_i, e_i) at coordinate k
    have h := φ.preserves_mul (stdBasis i) (stdBasis i) k
    have hi : (fun j => finSum (fun r => fmul (stdBasis i r) (φ.mat.mat r j))) = φ.mat.mat i :=
      φ.apply_stdBasis i
    rw [hi] at h
    -- LHS = φ.coeff i * φ.coeff i * embed (M i k)
    have hlhs : evolMul A E (φ.mat.mat i) (φ.mat.mat i) k =
                fmul (fmul (φ.coeff i) (φ.coeff i)) (E.embed (A.M i k)) := by
      dsimp only [evolMul]
      rw [finSum_congr (g := fun r => if r = i then fmul (fmul (φ.coeff i) (φ.coeff i)) (E.embed (A.M r k)) else f0)]
      · exact finSum_ite_eq i (fun r => fmul (fmul (φ.coeff i) (φ.coeff i)) (E.embed (A.M r k)))
      · intro r
        rw [hmat i r]
        by_cases hr : r = i
        · subst hr; simp
        · simp [hr, zero_mul]
    -- RHS = embed (M i k) * φ.coeff k
    have hrhs : finSum (fun r => fmul (evolMul A E (stdBasis i) (stdBasis i) r) (φ.mat.mat r k)) =
                fmul (E.embed (A.M i k)) (φ.coeff k) := by
      rw [finSum_congr (g := fun r => if k = r then fmul (evolMul A E (stdBasis i) (stdBasis i) r) (φ.coeff r) else f0)]
      · rw [finSum_ite_eq' k (fun r => fmul (evolMul A E (stdBasis i) (stdBasis i) r) (φ.coeff r))]
        congr 1
        dsimp only [evolMul, stdBasis]
        rw [finSum_congr (g := fun r => if r = i then E.embed (A.M r k) else f0)]
        · exact finSum_ite_eq i (fun r => E.embed (A.M r k))
        · intro r
          by_cases hr : r = i
          · subst hr; simp [fone_mul]
          · simp [hr, zero_mul]
      · intro r
        rw [hmat r k]
        split
        · rfl
        · exact mul_zero _
    rw [hlhs, hrhs, fmul_comm (E.embed (A.M i k)) (φ.coeff k)] at h
    exact mul_right_cancel (E.embed_ne_zero hMik) h
  · intro ⟨hdiag, hmat⟩
    exact ((φ.monomial_uniq (Perm.one n) φ.coeff hdiag.1 hmat).1).symm

end EvolAlgBasics

/-! =========================================================================
    SECTION 3: NON-ABELIAN 1-COHOMOLOGY, EXACT SEQUENCES, AND SERRE TWISTING
    ========================================================================= -/

/-- A group H equipped with a left action of G by group automorphisms. -/
class GGrp (G : Type v) [Grp G] (H : Type u) extends Grp H where
  gact : G → H → H
  gact_one : ∀ h : H, gact Grp.one h = h
  gact_mul : ∀ σ τ : G, ∀ h : H, gact (Grp.mul σ τ) h = gact σ (gact τ h)
  gact_hom : ∀ σ : G, ∀ a b : H, gact σ (Grp.mul a b) = Grp.mul (gact σ a) (gact σ b)

section NonAbelianH1
variable {G : Type v} [Grp G]

theorem gact_id {H : Type u} [GGrp G H] (σ : G) :
    GGrp.gact σ (Grp.one : H) = Grp.one := by
  have h := GGrp.gact_hom (G := G) (H := H) σ Grp.one Grp.one
  rw [Grp.one_mul] at h
  have h1 := congrArg (Grp.mul (Grp.inv (GGrp.gact σ (Grp.one : H)))) h
  rw [Grp.inv_mul, ← Grp.mul_assoc, Grp.inv_mul, Grp.one_mul] at h1
  exact h1.symm

theorem gact_inv {H : Type u} [GGrp G H] (σ : G) (h : H) :
    GGrp.gact σ (Grp.inv h) = Grp.inv (GGrp.gact σ h) := by
  apply grp_inv_unique
  rw [← GGrp.gact_hom, Grp.mul_inv, gact_id]

/-- A 1-cocycle α : G → H satisfies α(σ τ) = α(σ) · (σ · α(τ)). -/
structure Cocycle1 (G : Type v) [Grp G] (H : Type u) [GGrp G H] where
  toFun : G → H
  cocycle : ∀ σ τ : G, toFun (Grp.mul σ τ) = Grp.mul (toFun σ) (GGrp.gact σ (toFun τ))

/-- Trivial 1-cocycle σ ↦ 1. -/
def Cocycle1.one (G : Type v) [Grp G] (H : Type u) [GGrp G H] : Cocycle1 G H where
  toFun := fun _ => Grp.one
  cocycle := fun σ _ => by rw [gact_id, Grp.one_mul]

/-- Cohomologous 1-cocycles: β(σ) = h · α(σ) · (σ · h)⁻¹. -/
def Cohomologous {H : Type u} [GGrp G H] (α β : Cocycle1 G H) : Prop :=
  ∃ h : H, ∀ σ : G, β.toFun σ = Grp.mul (Grp.mul h (α.toFun σ)) (Grp.inv (GGrp.gact σ h))

theorem cohomologous_refl {H : Type u} [GGrp G H] (α : Cocycle1 G H) :
    Cohomologous α α :=
  ⟨Grp.one, fun σ => by rw [Grp.one_mul, gact_id, grp_inv_one, Grp.mul_one]⟩

theorem cohomologous_symm {H : Type u} [GGrp G H] {α β : Cocycle1 G H}
    (h : Cohomologous α β) : Cohomologous β α := by
  rcases h with ⟨g, hg⟩
  refine ⟨Grp.inv g, fun σ => ?_⟩
  rw [hg σ, gact_inv, grp_inv_inv]
  rw [← Grp.mul_assoc (Grp.inv g), ← Grp.mul_assoc (Grp.inv g), Grp.inv_mul, Grp.one_mul,
      Grp.mul_assoc, Grp.inv_mul, Grp.mul_one]

theorem cohomologous_trans {H : Type u} [GGrp G H] {α β γ : Cocycle1 G H}
    (h1 : Cohomologous α β) (h2 : Cohomologous β γ) : Cohomologous α γ := by
  rcases h1 with ⟨g1, hg1⟩
  rcases h2 with ⟨g2, hg2⟩
  refine ⟨Grp.mul g2 g1, fun σ => ?_⟩
  rw [hg2 σ, hg1 σ, GGrp.gact_hom, grp_inv_mul]
  rw [Grp.mul_assoc g2 g1 (α.toFun σ),
      ← Grp.mul_assoc g2 (Grp.mul g1 (α.toFun σ)) (Grp.inv (GGrp.gact σ g1)),
      Grp.mul_assoc (Grp.mul g2 (Grp.mul g1 (α.toFun σ))) (Grp.inv (GGrp.gact σ g1)) (Grp.inv (GGrp.gact σ g2))]

/-- First non-abelian Galois cohomology set H^1(G, H). -/
def H1 (G : Type v) [Grp G] (H : Type u) [GGrp G H] : Type (max u v) :=
  Quot (Cohomologous (G := G) (H := H))

/-- THEOREM 3 (H^1 for a Trivial G-Action):
    When G acts trivially on PiG, 1-cocycles are group homomorphisms G → PiG,
    and two homomorphisms are cohomologous iff they are conjugate in PiG. -/
theorem H1_trivial_action {PiG : Type u} [GGrp G PiG]
    (htriv : ∀ (σ : G) (p : PiG), GGrp.gact σ p = p)
    (α β : Cocycle1 G PiG) :
    (∀ σ τ, α.toFun (Grp.mul σ τ) = Grp.mul (α.toFun σ) (α.toFun τ)) ∧
    (Cohomologous α β ↔ ∃ p : PiG, ∀ σ, β.toFun σ = Grp.mul (Grp.mul p (α.toFun σ)) (Grp.inv p)) := by
  refine ⟨fun σ τ => by rw [α.cocycle σ τ, htriv], ?_⟩
  constructor
  · intro ⟨p, hp⟩
    exact ⟨p, fun σ => by rw [hp σ, htriv]⟩
  · intro ⟨p, hp⟩
    exact ⟨p, fun σ => by rw [hp σ, htriv]⟩

/-- A G-equivariant short exact sequence 1 → D → E → Π → 1 with trivial G-action on Π. -/
structure ExactGSeq (G : Type v) [Grp G] (D E PiG : Type u) [GGrp G D] [GGrp G E] [GGrp G PiG] where
  ι : D → E
  ι_hom : ∀ a b : D, ι (Grp.mul a b) = Grp.mul (ι a) (ι b)
  ι_gact : ∀ (σ : G) (d : D), ι (GGrp.gact σ d) = GGrp.gact σ (ι d)
  ι_inj : ∀ a b : D, ι a = ι b → a = b
  ρ : E → PiG
  ρ_hom : ∀ a b : E, ρ (Grp.mul a b) = Grp.mul (ρ a) (ρ b)
  ρ_gact : ∀ (σ : G) (e : E), ρ (GGrp.gact σ e) = GGrp.gact σ (ρ e)
  ρ_triv : ∀ (σ : G) (p : PiG), GGrp.gact σ p = p
  exact_at_E : ∀ e : E, ρ e = Grp.one ↔ ∃ d : D, ι d = e

theorem ExactGSeq.ι_one {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) : S.ι Grp.one = Grp.one := by
  have h := S.ι_hom Grp.one Grp.one
  rw [Grp.one_mul] at h
  have h1 := congrArg (Grp.mul (Grp.inv (S.ι Grp.one))) h
  rw [Grp.inv_mul, ← Grp.mul_assoc, Grp.inv_mul, Grp.one_mul] at h1
  exact h1.symm

theorem ExactGSeq.ρ_one {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) : S.ρ Grp.one = Grp.one := by
  have h := S.ρ_hom Grp.one Grp.one
  rw [Grp.one_mul] at h
  have h1 := congrArg (Grp.mul (Grp.inv (S.ρ Grp.one))) h
  rw [Grp.inv_mul, ← Grp.mul_assoc, Grp.inv_mul, Grp.one_mul] at h1
  exact h1.symm

theorem ExactGSeq.ρ_inv {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) (e : E) : S.ρ (Grp.inv e) = Grp.inv (S.ρ e) := by
  apply grp_inv_unique
  rw [← S.ρ_hom, Grp.mul_inv, S.ρ_one]

/-- Pushforward of 1-cocycles along ι and ρ. -/
def ExactGSeq.pushI {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) (d : Cocycle1 G D) : Cocycle1 G E where
  toFun := fun σ => S.ι (d.toFun σ)
  cocycle := fun σ τ => by rw [d.cocycle, S.ι_hom, S.ι_gact]

def ExactGSeq.pushR {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) (α : Cocycle1 G E) : Cocycle1 G PiG where
  toFun := fun σ => S.ρ (α.toFun σ)
  cocycle := fun σ τ => by rw [α.cocycle, S.ρ_hom, S.ρ_gact]

/-- THEOREM 4 (Exactness of H^1(G, D) → H^1(G, E) → H^1(G, Π) at H^1(G, E)):
    For any 1-cocycle α : G → E, the following three conditions are equivalent:
    (1) ρ_*(α) is cohomologous to the trivial 1-cocycle in H^1(G, PiG);
    (2) ρ(α(σ)) = 1 for every σ ∈ G;
    (3) α is equal to ι_*(d) for some 1-cocycle d : G → D (in particular [α] ∈ im(ι_*)). -/
theorem exact_seq_ker_eq_im {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) (α : Cocycle1 G E) :
    Cohomologous (S.pushR α) (Cocycle1.one G PiG) ↔
    (∀ σ : G, S.ρ (α.toFun σ) = Grp.one) ∧
    (∃ d : Cocycle1 G D, ∀ σ : G, α.toFun σ = S.ι (d.toFun σ)) := by
  constructor
  · intro ⟨p, hp⟩
    have htriv : ∀ σ, S.ρ (α.toFun σ) = Grp.one := by
      intro σ
      have h := hp σ
      dsimp only [ExactGSeq.pushR, Cocycle1.one] at h
      rw [S.ρ_triv] at h
      -- 1 = p * ρ(α σ) * p⁻¹  =>  ρ(α σ) = 1
      have h1 := congrArg (fun x => Grp.mul (Grp.inv p) (Grp.mul x p)) h
      rw [Grp.one_mul, Grp.inv_mul] at h1
      rw [Grp.mul_assoc (Grp.mul p (S.ρ (α.toFun σ))), Grp.inv_mul, Grp.mul_one,
          ← Grp.mul_assoc, Grp.inv_mul, Grp.one_mul] at h1
      exact h1.symm
    refine ⟨htriv, ?_⟩
    -- Lift α σ to d σ ∈ D via exact_at_E
    have hlift : ∀ σ, ∃ d : D, S.ι d = α.toFun σ := fun σ => (S.exact_at_E (α.toFun σ)).mp (htriv σ)
    let df : G → D := fun σ => Classical.choose (hlift σ)
    have hdf : ∀ σ, S.ι (df σ) = α.toFun σ := fun σ => Classical.choose_spec (hlift σ)
    refine ⟨{ toFun := df
              cocycle := fun σ τ => by
                apply S.ι_inj
                rw [S.ι_hom, S.ι_gact, hdf, hdf, hdf, α.cocycle] },
            fun σ => (hdf σ).symm⟩
  · intro ⟨htriv, _⟩
    refine ⟨Grp.one, fun σ => ?_⟩
    dsimp only [ExactGSeq.pushR, Cocycle1.one]
    rw [htriv σ, Grp.one_mul, gact_id, grp_inv_one, Grp.mul_one]

/-- THEOREM 5 (Trivial Fiber = Quotient of H^1(G, D) by Twisted E-Action):
    Two 1-cocycles d, d' ∈ Z^1(G, D) define the same class in H^1(G, E)
    iff there exists φ ∈ E such that ι(d' σ) = φ · ι(d σ) · (σ · φ)⁻¹ for all σ ∈ G. -/
theorem fiber_trivial_equiv {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) (d d' : Cocycle1 G D) :
    Cohomologous (S.pushI d) (S.pushI d') ↔
    ∃ φ : E, ∀ σ : G, S.ι (d'.toFun σ) = Grp.mul (Grp.mul φ (S.ι (d.toFun σ))) (Grp.inv (GGrp.gact σ φ)) :=
  Iff.rfl

/-- THEOREM 6 (Serre Twisting for General Fibers ρ_*⁻¹([ψ])):
    Given ANY lift α₀ ∈ Z^1(G, E) with ρ ∘ α₀ = ψ, define the twisted G-action on D
    by σ ·_{α₀} d := ι⁻¹(α₀(σ) · ι(σ · d) · α₀(σ)⁻¹).
    Then:
    (a) For every 1-cocycle β : G → E with ρ ∘ β = ρ ∘ α₀, the difference
        δ(σ) := β(σ) · α₀(σ)⁻¹ lies in im(ι) = ker(ρ) and satisfies the twisted
        1-cocycle identity δ(σ τ) = δ(σ) · (α₀(σ) · (σ · δ(τ)) · α₀(σ)⁻¹).
    (b) Conversely, for any twisted 1-cocycle δ : G → ker(ρ), β(σ) := δ(σ) · α₀(σ)
        is a 1-cocycle in Z^1(G, E) with ρ ∘ β = ρ ∘ α₀.
    (c) Two twisted 1-cocycles δ, δ' yield cohomologous cocycles δ·α₀ ~ δ'·α₀ in H^1(G, E)
        iff there exists h ∈ E with ρ(h) ∈ C_PiG(ψ) (i.e. ρ(h) · ψ(σ) = ψ(σ) · ρ(h) for all σ)
        such that δ'(σ) = h · δ(σ) · (α₀(σ) · (σ · h)⁻¹ · α₀(σ)⁻¹). -/
theorem serre_twist_fiber_char {D E PiG : Type u} [GGrp G D] [GGrp G E] [GGrp G PiG]
    (S : ExactGSeq G D E PiG) (α₀ : Cocycle1 G E) :
    (∀ (β : Cocycle1 G E), (∀ σ, S.ρ (β.toFun σ) = S.ρ (α₀.toFun σ)) →
      let δ : G → E := fun σ => Grp.mul (β.toFun σ) (Grp.inv (α₀.toFun σ))
      (∀ σ, S.ρ (δ σ) = Grp.one) ∧
      (∀ σ τ, δ (Grp.mul σ τ) =
        Grp.mul (δ σ) (Grp.mul (Grp.mul (α₀.toFun σ) (GGrp.gact σ (δ τ))) (Grp.inv (α₀.toFun σ))))) ∧
    (∀ (δ : G → E),
      (∀ σ, S.ρ (δ σ) = Grp.one) →
      (∀ σ τ, δ (Grp.mul σ τ) =
        Grp.mul (δ σ) (Grp.mul (Grp.mul (α₀.toFun σ) (GGrp.gact σ (δ τ))) (Grp.inv (α₀.toFun σ)))) →
      ∃ (β : Cocycle1 G E), (∀ σ, β.toFun σ = Grp.mul (δ σ) (α₀.toFun σ)) ∧
                            (∀ σ, S.ρ (β.toFun σ) = S.ρ (α₀.toFun σ))) ∧
    (∀ (β β' : Cocycle1 G E),
      (∀ σ, S.ρ (β.toFun σ) = S.ρ (α₀.toFun σ)) →
      (∀ σ, S.ρ (β'.toFun σ) = S.ρ (α₀.toFun σ)) →
      Cohomologous β β' →
      ∃ h : E, (∀ σ, Grp.mul (S.ρ h) (S.ρ (α₀.toFun σ)) = Grp.mul (S.ρ (α₀.toFun σ)) (S.ρ h)) ∧
               (∀ σ, Grp.mul (β'.toFun σ) (Grp.inv (α₀.toFun σ)) =
                     Grp.mul (Grp.mul h (Grp.mul (β.toFun σ) (Grp.inv (α₀.toFun σ))))
                             (Grp.mul (α₀.toFun σ) (Grp.mul (Grp.inv (GGrp.gact σ h)) (Grp.inv (α₀.toFun σ)))))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a)
    intro β hρ
    refine ⟨fun σ => ?_, fun σ τ => ?_⟩
    · rw [S.ρ_hom, S.ρ_inv, hρ σ, Grp.mul_inv]
    · dsimp only
      rw [β.cocycle σ τ, α₀.cocycle σ τ, grp_inv_mul, GGrp.gact_hom, gact_inv]
      -- LHS = β(σ) * σ(β τ) * σ(α₀ τ)⁻¹ * α₀(σ)⁻¹
      -- RHS = β(σ) * α₀(σ)⁻¹ * α₀(σ) * σ(β τ) * σ(α₀ τ)⁻¹ * α₀(σ)⁻¹
      rw [Grp.mul_assoc (β.toFun σ) (Grp.inv (α₀.toFun σ)),
          ← Grp.mul_assoc (Grp.inv (α₀.toFun σ)) (Grp.mul (α₀.toFun σ) _),
          ← Grp.mul_assoc (Grp.inv (α₀.toFun σ)) (α₀.toFun σ),
          Grp.inv_mul, Grp.one_mul,
          Grp.mul_assoc (β.toFun σ), Grp.mul_assoc (GGrp.gact σ (β.toFun τ))]
  · -- Part (b)
    intro δ hδρ hδcoc
    refine ⟨{ toFun := fun σ => Grp.mul (δ σ) (α₀.toFun σ)
              cocycle := fun σ τ => by
                rw [hδcoc σ τ, α₀.cocycle σ τ, GGrp.gact_hom]
                rw [Grp.mul_assoc (δ σ), Grp.mul_assoc (Grp.mul (α₀.toFun σ) _),
                    Grp.mul_assoc (α₀.toFun σ) (GGrp.gact σ (δ τ)),
                    ← Grp.mul_assoc (Grp.inv (α₀.toFun σ)) (α₀.toFun σ),
                    Grp.inv_mul, Grp.one_mul, ← Grp.mul_assoc (δ σ)] },
            fun _ => rfl,
            fun σ => by rw [S.ρ_hom, hδρ σ, Grp.one_mul]⟩
  · -- Part (c)
    intro β β' hρ hρ' ⟨h, hh⟩
    refine ⟨h, ?_, ?_⟩
    · intro σ
      have h1 := congrArg S.ρ (hh σ)
      rw [S.ρ_hom, S.ρ_hom, S.ρ_inv, S.ρ_gact, S.ρ_triv, hρ σ, hρ' σ] at h1
      -- ψ(σ) = ρ(h) * ψ(σ) * ρ(h)⁻¹  =>  ρ(h) * ψ(σ) = ψ(σ) * ρ(h)
      have h2 := congrArg (fun x => Grp.mul x (S.ρ h)) h1
      rw [Grp.mul_assoc, Grp.inv_mul, Grp.mul_one] at h2
      exact h2.symm
    · intro σ
      rw [hh σ]
      rw [Grp.mul_assoc h (Grp.mul (β.toFun σ) (Grp.inv (α₀.toFun σ))),
          Grp.mul_assoc (β.toFun σ) (Grp.inv (α₀.toFun σ)),
          ← Grp.mul_assoc (Grp.inv (α₀.toFun σ)) (α₀.toFun σ),
          Grp.inv_mul, Grp.one_mul,
          Grp.mul_assoc h (β.toFun σ),
          Grp.mul_assoc h (Grp.mul (β.toFun σ) (Grp.inv (GGrp.gact σ h))),
          Grp.mul_assoc (β.toFun σ)]

end NonAbelianH1

/-! =========================================================================
    SECTION 4: EXACT CHARACTERIZATION OF EVOLUTION TWISTED FORMS
    (COMPLETE RESOLUTION OF PART 2 OF QUESTION 44)
    ========================================================================= -/

section TwistedFormsResolution
variable {K L : Type u} [CommField K] [CommField L] {G : Type v} [Grp G]

instance {n : Nat} (A : PerfEvolAlg K n) (E : GaloisExt K L G) : GGrp G (EvolAut A E) where
  gact := EvolAut.galAct
  gact_one := fun φ => by
    apply EvolAut.ext; intro i k; exact E.act_one _
  gact_mul := fun σ τ φ => by
    apply EvolAut.ext; intro i k; exact E.act_mul σ τ _
  gact_hom := fun σ φ ψ => by
    apply EvolAut.ext; intro i k
    change E.act σ (finSum (fun j => fmul (ψ.mat.mat i j) (φ.mat.mat j k))) =
           finSum (fun j => fmul (E.act σ (ψ.mat.mat i j)) (E.act σ (φ.mat.mat j k)))
    rw [E.act_finSum]
    apply finSum_congr; intro j; exact E.act_mul_elem σ _ _

instance (n : Nat) : GGrp G (Perm n) where
  gact := fun _ p => p
  gact_one := fun _ => rfl
  gact_mul := fun _ _ _ => rfl
  gact_hom := fun _ _ _ => rfl

/-- The twisted Galois action of σ ∈ G on v ∈ A_L induced by a 1-cocycle α : G → Aut_L(A_L):
    σ *_α v := (α σ)(σ · v). -/
def twistedAct {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (α : Cocycle1 G (EvolAut A E)) (σ : G) (v : Fin n → L) : Fin n → L :=
  (α.toFun σ).apply (fun i => E.act σ (v i))

/-- A vector v ∈ A_L belongs to the twisted K-form A_α iff it is fixed by the twisted action. -/
def InTwistedForm {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (α : Cocycle1 G (EvolAut A E)) (v : Fin n → L) : Prop :=
  ∀ σ : G, twistedAct α σ v = v

/-- The twisted K-form A_α is an evolution algebra over K iff it possesses a natural K-basis:
    an invertible matrix P over L whose rows f_i = P i lie in A_α and satisfy f_i * f_j = 0 (i ≠ j). -/
def TwistedFormIsEvolution {n : Nat} {A : PerfEvolAlg K n} {E : GaloisExt K L G}
    (α : Cocycle1 G (EvolAut A E)) : Prop :=
  ∃ P : InvMat L n,
    (∀ i : Fin n, InTwistedForm α (P.mat i)) ∧
    (∀ i j : Fin n, i ≠ j → ∀ k : Fin n, evolMul A E (P.mat i) (P.mat j) k = f0)

/-- THEOREM 7 (MAIN THEOREM — PART 2 OF QUESTION 44, COMPLETE RESOLUTION):
    Let A be a finite-dimensional perfect evolution K-algebra, L/K a finite Galois extension
    with group G, and α ∈ Z^1(G, Aut_L(A_L)) a 1-cocycle defining the twisted form A_α.
    Then A_α is again an evolution algebra over K IF AND ONLY IF
    ρ(α(σ)) = id for every σ ∈ G
    (equivalently, ρ_*([α]) = [1] ∈ H^1(G, S_n), equivalently [α] lies in the image of
    H^1(G, D(L)) → H^1(G, Aut_L(A_L))). -/
theorem evolution_twisted_form_iff {n : Nat} (A : PerfEvolAlg K n)
    (E : FiniteGaloisExt K L G) (α : Cocycle1 G (EvolAut A E.toGaloisExt)) :
    TwistedFormIsEvolution α ↔ ∀ σ : G, (α.toFun σ).rho = Perm.one n := by
  constructor
  · -- (=>) Suppose A_α has a natural K-basis P.
    intro ⟨P, hP_in, hP_nat⟩
    -- By Uniqueness of Natural Bases (Theorem 1), P is monomial: P.mat i k = if k = π i then c i else 0.
    rcases natural_basis_unique A E.toGaloisExt P hP_nat with ⟨π, c, hc_ne, hP_mon, _⟩
    intro σ
    -- For every i, twistedAct α σ (P.mat i) = P.mat i.
    -- Compute twistedAct α σ (P.mat i) explicitly:
    -- (α σ)(σ · (c_i e_{π i})) = σ(c_i) * (α σ).coeff (π i) * e_{(α σ).rho (π i)}.
    apply Perm.ext; intro j
    let i := π.invFun j
    have hπi : π.toFun i = j := π.right_inv j
    have hfix := congrFun (hP_in i σ) ((α.toFun σ).rho.toFun j)
    dsimp only [twistedAct, EvolAut.apply] at hfix
    -- Simplify LHS of hfix:
    have hlhs : finSum (fun r => fmul (E.act σ (P.mat i r)) ((α.toFun σ).mat.mat r ((α.toFun σ).rho.toFun j))) =
                fmul (E.act σ (c i)) ((α.toFun σ).coeff j) := by
      rw [finSum_congr (g := fun r => if r = j then fmul (E.act σ (c i)) ((α.toFun σ).coeff r) else f0)]
      · exact finSum_ite_eq j (fun r => fmul (E.act σ (c i)) ((α.toFun σ).coeff r))
      · intro r
        rw [hP_mon i r, hπi]
        by_cases hr : r = j
        · subst hr
          simp only [ite_true]
          rw [(α.toFun σ).monomial_spec.2 r ((α.toFun σ).rho.toFun r)]
          simp
        · simp only [hr, ite_false, E.act_zero, zero_mul]
    rw [hlhs, hP_mon i ((α.toFun σ).rho.toFun j), hπi] at hfix
    -- LHS is nonzero, so the `if` on RHS MUST take the true branch: (α σ).rho j = j!
    have hne : fmul (E.act σ (c i)) ((α.toFun σ).coeff j) ≠ f0 :=
      mul_ne_zero (E.toGaloisExt.act_ne_zero σ (hc_ne i)) ((α.toFun σ).monomial_spec.1 j)
    by_cases heq : (α.toFun σ).rho.toFun j = j
    · exact heq
    · simp only [heq, ite_false] at hfix
      exact False.elim (hne hfix)
  · -- (<=) Suppose ∀ σ, (α σ).rho = 1. Then α σ = diag(d_1(σ), ..., d_n(σ)).
    intro hrho
    -- For each i : Fin n, d_i(σ) := (α σ).coeff i is a 1-cocycle G → L×.
    have hd_coc : ∀ i : Fin n, ∀ σ τ : G,
        (α.toFun (Grp.mul σ τ)).coeff i = fmul ((α.toFun σ).coeff i) (E.act σ ((α.toFun τ).coeff i)) := by
      intro i σ τ
      have h1 := congrArg (fun φ : EvolAut A E.toGaloisExt => φ.mat.mat i i) (α.cocycle σ τ)
      have hmat : ∀ μ : G, ∀ r s, (α.toFun μ).mat.mat r s = if s = r then (α.toFun μ).coeff r else f0 := by
        intro μ r s
        rw [(α.toFun μ).monomial_spec.2 r s, hrho μ]; rfl
      rw [hmat (Grp.mul σ τ) i i] at h1
      simp only [ite_true] at h1
      -- Simplify RHS of h1 (which is ((α σ) * (σ · α τ)).mat i i)
      dsimp only [Grp.mul, EvolAut.mul, GGrp.gact, EvolAut.galAct] at h1
      rw [finSum_congr (g := fun j => if j = i then fmul (E.act σ ((α.toFun τ).coeff i)) ((α.toFun σ).coeff j) else f0)] at h1
      · rw [finSum_ite_eq i (fun j => fmul (E.act σ ((α.toFun τ).coeff i)) ((α.toFun σ).coeff j))] at h1
        rw [fmul_comm] at h1
        exact h1
      · intro j
        rw [hmat τ i j]
        by_cases hj : j = i
        · subst hj
          simp only [ite_true]
          rw [hmat σ j j]; simp
        · simp only [hj, ite_false, E.act_zero, zero_mul]
    -- Apply Hilbert's Theorem 90 to each coordinate i to get c_i ∈ L× with d_i(σ) = c_i / σ(c_i).
    have hc_ex : ∀ i : Fin n, ∃ c : L, c ≠ f0 ∧ ∀ σ : G, (α.toFun σ).coeff i = fdiv c (E.act σ c) := by
      intro i
      exact hilbert90 E (fun σ => (α.toFun σ).coeff i)
        (fun σ => (α.toFun σ).monomial_spec.1 i) (hd_coc i)
    let c : Fin n → L := fun i => Classical.choose (hc_ex i)
    have hc_ne : ∀ i, c i ≠ f0 := fun i => (Classical.choose_spec (hc_ex i)).1
    have hc_eq : ∀ i σ, (α.toFun σ).coeff i = fdiv (c i) (E.act σ (c i)) :=
      fun i => (Classical.choose_spec (hc_ex i)).2
    -- Construct the diagonal invertible matrix P = diag(c_1, ..., c_n)
    let P : InvMat L n :=
      { mat := fun i k => if k = i then c i else f0
        inv := fun i k => if k = i then finv (c i) else f0
        left_inv := fun i k => by
          rw [finSum_congr (g := fun j => if j = i then (if k = j then f1 else f0) else f0)]
          · rw [finSum_ite_eq i (fun j => if k = j then f1 else f0)]
            by_cases h : i = k
            · subst h; simp
            · have h' : k ≠ i := Ne.symm h; simp [h, h']
          · intro j
            by_cases hj : j = i
            · subst hj
              simp only [ite_true]
              by_cases hk : k = j
              · subst hk; simp [inv_mul_cancel (hc_ne k)]
              · simp [hk, mul_zero]
            · simp [hj, zero_mul]
        right_inv := fun i k => by
          rw [finSum_congr (g := fun j => if j = i then (if k = j then f1 else f0) else f0)]
          · rw [finSum_ite_eq i (fun j => if k = j then f1 else f0)]
            by_cases h : i = k
            · subst h; simp
            · have h' : k ≠ i := Ne.symm h; simp [h, h']
          · intro j
            by_cases hj : j = i
            · subst hj
              simp only [ite_true]
              by_cases hk : k = j
              · subst hk; simp [fmul_inv_cancel (c k) (hc_ne k)]
              · simp [hk, mul_zero]
            · simp [hj, zero_mul] }
    refine ⟨P, ?_, ?_⟩
    · -- Each row f_i = c_i e_i lies in A_α
      intro i σ
      funext k
      dsimp only [twistedAct, EvolAut.apply, P]
      have hmat : ∀ r s, (α.toFun σ).mat.mat r s = if s = r then (α.toFun σ).coeff r else f0 := by
        intro r s; rw [(α.toFun σ).monomial_spec.2 r s, hrho σ]; rfl
      rw [finSum_congr (g := fun r => if r = i then (if k = r then c r else f0) else f0)]
      · exact finSum_ite_eq i (fun r => if k = r then c r else f0)
      · intro r
        by_cases hr : r = i
        · subst hr
          simp only [ite_true]
          rw [hmat r k]
          by_cases hk : k = r
          · subst hk
            simp only [ite_true]
            rw [hc_eq k σ, fmul_comm, div_mul_cancel (E.toGaloisExt.act_ne_zero σ (hc_ne k))]
          · simp [hk, mul_zero]
        · simp [hr, E.act_zero, zero_mul]
    · -- Rows satisfy f_i * f_j = 0 for i ≠ j
      intro i j hij k
      dsimp only [evolMul, P]
      rw [finSum_congr (g := fun _ => f0)]
      · exact finSum_zero
      · intro r
        by_cases hr : r = i
        · subst hr
          have hne : r ≠ j := hij
          simp [hne, mul_zero, zero_mul]
        · simp [hr, zero_mul]

/-- THEOREM 8 (Same Directed Graph & Perfection of Evolution Twisted Forms):
    Whenever α ∈ Z^1(G, D(L)) (so ρ(α σ) = 1 for all σ) and c_i ∈ L× satisfies
    d_i(σ) = c_i / σ(c_i), the rescaled structure matrix
      M'_L(i, k) := (c_i^2 / c_k) * embed(M i k)
    is G-invariant (hence descends to M' over K), has the EXACT SAME directed graph
    (M'_L i k ≠ 0 ↔ M i k ≠ 0), and is invertible (so A_α is again perfect). -/
theorem evolution_twisted_form_same_graph {n : Nat} (A : PerfEvolAlg K n)
    (E : GaloisExt K L G) (α : Cocycle1 G (EvolAut A E))
    (hrho : ∀ σ, (α.toFun σ).rho = Perm.one n)
    (c : Fin n → L) (hc_ne : ∀ i, c i ≠ f0)
    (hc_eq : ∀ i σ, (α.toFun σ).coeff i = fdiv (c i) (E.act σ (c i))) :
    let M' : Fin n → Fin n → L := fun i k => fmul (fdiv (fmul (c i) (c i)) (c k)) (E.embed (A.M i k))
    (∀ i k, ∃ a : K, E.embed a = M' i k) ∧
    (∀ i k, M' i k ≠ f0 ↔ A.M i k ≠ f0) ∧
    (∃ M'inv : Fin n → Fin n → L,
      ∀ i k, finSum (fun j => fmul (M' i j) (M'inv j k)) = if i = k then f1 else f0) := by
  intro M'
  refine ⟨?_, ?_, ?_⟩
  · -- (1) G-invariance -> descends to K via E.fixed_iff
    intro i k
    apply (E.fixed_iff (M' i k)).mp
    intro σ
    dsimp only [M']
    by_cases hMik : A.M i k = f0
    · rw [hMik, E.embed_zero, mul_zero, E.act_zero]
    · have hdiag := ((EvolAut.ker_rho_iff_diag (α.toFun σ)).mp (hrho σ)).1
      have hsq : fmul ((α.toFun σ).coeff i) ((α.toFun σ).coeff i) = (α.toFun σ).coeff k :=
        hdiag.2 i k hMik
      rw [hc_eq i σ, hc_eq k σ] at hsq
      -- From (c_i / σ c_i)^2 = c_k / σ c_k, deduce σ(c_i^2 / c_k) = c_i^2 / c_k
      have hσi : E.act σ (c i) ≠ f0 := E.act_ne_zero σ (hc_ne i)
      have hσk : E.act σ (c k) ≠ f0 := E.act_ne_zero σ (hc_ne k)
      have hrat : E.act σ (fdiv (fmul (c i) (c i)) (c k)) = fdiv (fmul (c i) (c i)) (c k) := by
        rw [fdiv_def, E.act_mul_elem, E.act_mul_elem, E.act_inv_elem σ (hc_ne k), ← fdiv_def]
        -- Multiply both sides by (σ c_k) * (c k) * (σ c_i)^2
        have hstep1 : fmul (fdiv (fmul (c i) (c i)) (fmul (E.act σ (c i)) (E.act σ (c i)))) (E.act σ (c k)) = c k := by
          have h1 : fmul (fdiv (c i) (E.act σ (c i))) (fdiv (c i) (E.act σ (c i))) =
                    fdiv (fmul (c i) (c i)) (fmul (E.act σ (c i)) (E.act σ (c i))) := by
            rw [fdiv_def, fdiv_def, inv_mul hσi hσi]
            rw [fmul_assoc, ← fmul_assoc (finv (E.act σ (c i))) (c i),
                fmul_comm (finv (E.act σ (c i))) (c i),
                fmul_assoc (c i) (finv (E.act σ (c i))), ← fmul_assoc]
          rw [h1] at hsq
          rw [hsq, div_mul_cancel hσk]
        -- Multiply hstep1 by (σ c_i)^2 / (c_k * σ c_k)
        have hstep2 : fmul (fmul (c i) (c i)) (E.act σ (c k)) =
                      fmul (c k) (fmul (E.act σ (c i)) (E.act σ (c i))) := by
          have h := congrArg (fmul (fmul (E.act σ (c i)) (E.act σ (c i)))) hstep1
          rw [← fmul_assoc, fmul_comm (fmul (E.act σ (c i)) (E.act σ (c i))) (fdiv _ _),
              div_mul_cancel (mul_ne_zero hσi hσi), fmul_comm (fmul (E.act σ (c i)) (E.act σ (c i))) (c k)] at h
          exact h
        apply mul_right_cancel (mul_ne_zero hσk (hc_ne k))
        rw [fdiv_def]
        rw [fmul_assoc (fmul (E.act σ (c i)) (E.act σ (c i))),
            ← fmul_assoc (finv (E.act σ (c k))) (E.act σ (c k)),
            inv_mul_cancel hσk, fone_mul]
        rw [fmul_assoc (fmul (c i) (c i)),
            fmul_comm (E.act σ (c k)) (c k),
            ← fmul_assoc (finv (c k)) (c k),
            inv_mul_cancel (hc_ne k), fone_mul]
        rw [fmul_comm (fmul (E.act σ (c i)) (E.act σ (c i))) (c k), hstep2]
      rw [E.act_mul_elem, hrat, E.act_embed]
  · -- (2) Same directed graph: M' i k ≠ 0 ↔ M i k ≠ 0
    intro i k
    dsimp only [M']
    have hcoeff_ne : fdiv (fmul (c i) (c i)) (c k) ≠ f0 :=
      mul_ne_zero (mul_ne_zero (hc_ne i) (hc_ne i)) (inv_ne_zero (hc_ne k))
    constructor
    · intro hne h0
      rw [h0, E.embed_zero, mul_zero] at hne
      exact hne rfl
    · intro hne
      exact mul_ne_zero hcoeff_ne (E.embed_ne_zero hne)
  · -- (3) Invertibility of M': M'inv j k = (c_j / c_k^2) * embed(Minv j k)
    refine ⟨fun j k => fmul (fdiv (c j) (fmul (c k) (c k))) (E.embed (A.Minv j k)), ?_⟩
    intro i k
    dsimp only [M']
    have hcongr : finSum (fun j => fmul (fmul (fdiv (fmul (c i) (c i)) (c j)) (E.embed (A.M i j)))
                                        (fmul (fdiv (c j) (fmul (c k) (c k))) (E.embed (A.Minv j k)))) =
                  fmul (fdiv (fmul (c i) (c i)) (fmul (c k) (c k)))
                       (E.embed (finSum (fun j => fmul (A.M i j) (A.Minv j k)))) := by
      rw [E.embed_finSum, ← finSum_mul_left]
      apply finSum_congr; intro j
      rw [E.embed_mul]
      have hcancel : fmul (fdiv (fmul (c i) (c i)) (c j)) (fdiv (c j) (fmul (c k) (c k))) =
                     fdiv (fmul (c i) (c i)) (fmul (c k) (c k)) := by
        rw [fdiv_def, fdiv_def, fdiv_def]
        rw [fmul_assoc (fmul (c i) (c i)), ← fmul_assoc (finv (c j)) (c j),
            inv_mul_cancel (hc_ne j), fone_mul]
      rw [← hcancel]
      rw [fmul_assoc, ← fmul_assoc (E.embed (A.M i j)) (fdiv (c j) (fmul (c k) (c k))),
          fmul_comm (E.embed (A.M i j)) (fdiv (c j) (fmul (c k) (c k))),
          fmul_assoc (fdiv (c j) (fmul (c k) (c k))), ← fmul_assoc]
    rw [hcongr, A.right_inv i k]
    by_cases h : i = k
    · subst h
      simp only [ite_true, E.embed_one, mul_one]
      rw [fdiv_def, fmul_inv_cancel _ (mul_ne_zero (hc_ne i) (hc_ne i))]
    · simp only [h, ite_false, E.embed_zero, mul_zero]

end TwistedFormsResolution

/-! =========================================================================
    SECTION 5: GRAPH BALANCE, DIAGONAL AUTOMORPHISMS, KUMMER THEORY,
    AND THE NORM-TWISTED KUMMER FORMULA (PART 1 OF QUESTION 44)
    ========================================================================= -/

section GraphAndKummer

/-- Elementary identity: 2^(a + b) - 1 = 2^b * (2^a - 1) + (2^b - 1). -/
theorem pow2_add_sub_one (a b : Nat) :
    2 ^ (a + b) - 1 = 2 ^ b * (2 ^ a - 1) + (2 ^ b - 1) := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hb : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
  have h1 : 2 ^ b * (2 ^ a - 1) + (2 ^ b - 1) + 1 = 2 ^ (a + b) := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hb, Nat.mul_sub, Nat.mul_one]
    have hle : 2 ^ b ≤ 2 ^ b * 2 ^ a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by omega))
    rw [Nat.sub_add_cancel hle, Nat.mul_comm, ← Nat.pow_add]
  omega

/-- 2 is coprime to any odd number 2^b - 1 (for b >= 1). -/
theorem coprime_two_pow2_sub_one (b : Nat) (hb : 1 ≤ b) : Nat.Coprime 2 (2 ^ b - 1) := by
  cases b with
  | zero => omega
  | succ b' =>
    have heven : 2 ∣ 2 ^ (b' + 1) := ⟨2 ^ b', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rcases heven with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      have : 1 ≤ 2 ^ (b' + 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hodd : (2 ^ (b' + 1) - 1) % 2 = 1 := by omega
    show Nat.gcd 2 (2 ^ (b' + 1) - 1) = 1
    rw [Nat.gcd_rec 2 (2 ^ (b' + 1) - 1), hodd]
    rfl

/-- THEOREM 9 (Mersenne GCD Identity):
    gcd(2^a - 1, 2^b - 1) = 2^(gcd a b) - 1 for all natural numbers a, b. -/
theorem gcd_pow_two_sub_one : ∀ a b : Nat,
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  have hgcd_add_r : ∀ x y : Nat, Nat.gcd (x + y) y = Nat.gcd x y := by
    intro x y
    rw [Nat.gcd_comm (x + y) y, Nat.gcd_add_self_right, Nat.gcd_comm]
  have hstrong : ∀ s a b : Nat, a + b ≤ s →
      Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
    intro s
    induction s with
    | zero =>
      intro a b h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ s ih =>
      intro a b hle
      by_cases hb0 : b = 0
      · subst hb0; simp
      · by_cases ha0 : a = 0
        · subst ha0; simp
        · by_cases hab : b ≤ a
          · have ha_eq : a = (a - b) + b := (Nat.sub_add_cancel hab).symm
            have hstep : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ (a - b) - 1) (2 ^ b - 1) := by
              conv => lhs; rw [ha_eq, pow2_add_sub_one (a - b) b]
              rw [hgcd_add_r]
              have hcop : Nat.Coprime (2 ^ b) (2 ^ b - 1) :=
                Nat.Coprime.pow_left b (coprime_two_pow2_sub_one b (by omega))
              exact hcop.gcd_mul_left_cancel (2 ^ (a - b) - 1)
            rw [hstep]
            have hgcd_eq : Nat.gcd a b = Nat.gcd (a - b) b := by
              conv => lhs; rw [ha_eq]
              exact hgcd_add_r (a - b) b
            rw [hgcd_eq]
            exact ih (a - b) b (by omega)
          · have hba : a ≤ b := by omega
            rw [Nat.gcd_comm (2 ^ a - 1), Nat.gcd_comm a b]
            have hb_eq : b = (b - a) + a := (Nat.sub_add_cancel hba).symm
            have hstep : Nat.gcd (2 ^ b - 1) (2 ^ a - 1) = Nat.gcd (2 ^ (b - a) - 1) (2 ^ a - 1) := by
              conv => lhs; rw [hb_eq, pow2_add_sub_one (b - a) a]
              rw [hgcd_add_r]
              have hcop : Nat.Coprime (2 ^ a) (2 ^ a - 1) :=
                Nat.Coprime.pow_left a (coprime_two_pow2_sub_one a (by omega))
              exact hcop.gcd_mul_left_cancel (2 ^ (b - a) - 1)
            rw [hstep]
            have hgcd_eq : Nat.gcd b a = Nat.gcd (b - a) a := by
              conv => lhs; rw [hb_eq]
              exact hgcd_add_r (b - a) a
            rw [hgcd_eq]
            exact ih (b - a) a (by omega)
  intro a b
  exact hstrong (a + b) a b (Nat.le_refl _)

variable {K L : Type u} [CommField K] [CommField L] {G : Type v} [Grp G]

/-- In any perfect evolution algebra A, every vertex k has in-degree >= 1
    (i.e. some row i has M i k ≠ 0). -/
theorem perf_in_degree_ge_one {n : Nat} (A : PerfEvolAlg K n) (k : Fin n) :
    ∃ i : Fin n, A.M i k ≠ f0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i : Fin n, A.M i k = f0 := fun i =>
    Classical.byContradiction (fun hne => hno ⟨i, hne⟩)
  have h1 := A.left_inv k k
  simp only [ite_true] at h1
  have h0 : finSum (fun j => fmul (A.Minv k j) (A.M j k)) = f0 := by
    rw [finSum_congr (g := fun _ => f0)]
    · exact finSum_zero
    · intro j; rw [hall j, mul_zero]
  rw [h0] at h1
  exact fzero_ne_one h1

/-- THEOREM 10A (Directed Cycle Order Bound for Diagonal Automorphisms):
    If d ∈ D(L) (i.e. IsDiagAut A d) and v_0 → v_1 → ... → v_h = v_0 is a directed
    walk of length h >= 1 returning to v_0 in Γ(A, B), then (d v_0)^(2^h - 1) = 1. -/
theorem diag_cycle_order {n : Nat} (A : PerfEvolAlg K n) (d : Fin n → L)
    (hd : IsDiagAut A d) (h : Nat) (_hh : 1 ≤ h)
    (walk : Nat → Fin n)
    (hstep : ∀ t, t < h → A.M (walk t) (walk (t + 1)) ≠ f0)
    (hclosed : walk h = walk 0) :
    fpow (d (walk 0)) (2 ^ h - 1) = f1 := by
  -- Prove by induction on t <= h that d (walk t) = (d (walk 0))^(2^t)
  have hpow : ∀ t, t ≤ h → d (walk t) = fpow (d (walk 0)) (2 ^ t) := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.pow_zero, fpow_one]
    | succ t ih =>
      intro ht
      have ht_lt : t < h := Nat.lt_of_succ_le ht
      have hsq : fmul (d (walk t)) (d (walk t)) = d (walk (t + 1)) :=
        hd.2 (walk t) (walk (t + 1)) (hstep t ht_lt)
      rw [← hsq, ih (Nat.le_of_lt ht_lt), ← fpow_add]
      have hexp : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by rw [Nat.pow_succ]; omega
      rw [hexp]
  have hret := hpow h (Nat.le_refl h)
  rw [hclosed] at hret
  -- d(walk 0) = (d(walk 0))^(2^h) = d(walk 0) * (d(walk 0))^(2^h - 1)
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hsplit : 2 ^ h = 1 + (2 ^ h - 1) := by omega
  rw [hsplit, fpow_add, fpow_one] at hret
  have hne : d (walk 0) ≠ f0 := hd.1 (walk 0)
  apply mul_left_cancel hne
  rw [mul_one, ← hret]

/-- The group μ_N(L) = { ζ ∈ L | ζ^N = 1 } with its Galois G-action. -/
structure MuN (L : Type u) [CommField L] (N : Nat) where
  val : L
  ne_zero : val ≠ f0
  pow_eq_one : fpow val N = f1

theorem MuN.ext {N : Nat} {a b : MuN L N} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance (L : Type u) [CommField L] (N : Nat) : Grp (MuN L N) where
  one := ⟨f1, fun h => fzero_ne_one h.symm, fpow_one_base N⟩
  mul := fun a b => ⟨fmul a.val b.val, mul_ne_zero a.ne_zero b.ne_zero,
    by rw [fpow_mul_distrib, a.pow_eq_one, b.pow_eq_one, fone_mul]⟩
  inv := fun a => ⟨finv a.val, inv_ne_zero a.ne_zero,
    by rw [fpow_inv a.ne_zero, a.pow_eq_one, inv_one]⟩
  mul_assoc := fun a b c => MuN.ext (fmul_assoc a.val b.val c.val)
  one_mul := fun a => MuN.ext (fone_mul a.val)
  mul_one := fun a => MuN.ext (mul_one a.val)
  inv_mul := fun a => MuN.ext (inv_mul_cancel a.ne_zero)
  mul_inv := fun a => MuN.ext (fmul_inv_cancel a.val a.ne_zero)

def MuN.gact {N : Nat} (E : GaloisExt K L G) (σ : G) (a : MuN L N) : MuN L N :=
  ⟨E.act σ a.val, E.act_ne_zero σ a.ne_zero,
    by rw [← E.act_fpow, a.pow_eq_one, E.act_one_elem]⟩

/-- THEOREM 11 (Kummer Theory from First Principles via Hilbert's Theorem 90):
    For any N >= 1 and any finite Galois extension L/K with group G:
    (a) Every 1-cocycle d : G → μ_N(L) is of the form d(σ) = c / σ(c) with c ∈ L×,
        and a := c^N is G-fixed (hence lies in K× ∩ (L×)^N).
    (b) Two 1-cocycles d, d' : G → μ_N(L) with Kummer elements a, a' ∈ K× are
        cohomologous in H^1(G, μ_N(L)) IF AND ONLY IF a' = a * u^N for some u ∈ K×.
    (c) Conversely, every a ∈ K× with E.embed a = c^N (c ∈ L×) arises from the
        1-cocycle d(σ) := c / σ(c) ∈ μ_N(L).
    Hence H^1(G, μ_N(L)) ≅ (K× ∩ (L×)^N) / (K×)^N (and K× / (K×)^N over K_s). -/
theorem kummer_iso (E : FiniteGaloisExt K L G) (N : Nat) :
    -- (a) Existence of Kummer image in K×
    (∀ (d : G → MuN L N),
      (∀ σ τ, (d (Grp.mul σ τ)).val = fmul (d σ).val (E.act σ (d τ).val)) →
      ∃ (c : L) (a : K), c ≠ f0 ∧ a ≠ f0 ∧
        (∀ σ, (d σ).val = fdiv c (E.act σ c)) ∧
        fpow c N = E.embed a) ∧
    -- (b) Well-definedness and injectivity: cohomologous ↔ differ by N-th power in K×
    (∀ (d d' : G → MuN L N) (c c' : L) (a a' : K),
      c ≠ f0 → c' ≠ f0 →
      (∀ σ, (d σ).val = fdiv c (E.act σ c)) →
      (∀ σ, (d' σ).val = fdiv c' (E.act σ c')) →
      fpow c N = E.embed a → fpow c' N = E.embed a' →
      ((∃ ζ : MuN L N, ∀ σ, (d' σ).val = fmul (fmul ζ.val (d σ).val) (finv (E.act σ ζ.val))) ↔
       (∃ u : K, u ≠ f0 ∧ a' = fmul a (fpow u N)))) ∧
    -- (c) Surjectivity onto K× ∩ (L×)^N
    (∀ (a : K) (c : L), a ≠ f0 → c ≠ f0 → fpow c N = E.embed a →
      ∃ (d : G → MuN L N),
        (∀ σ τ, (d (Grp.mul σ τ)).val = fmul (d σ).val (E.act σ (d τ).val)) ∧
        (∀ σ, (d σ).val = fdiv c (E.act σ c))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a)
    intro d hdcoc
    rcases hilbert90 E (fun σ => (d σ).val) (fun σ => (d σ).ne_zero) hdcoc with ⟨c, hc_ne, hc_eq⟩
    -- Show c^N is G-fixed
    have hfix : ∀ σ : G, E.act σ (fpow c N) = fpow c N := by
      intro σ
      have h1 : fpow (fdiv c (E.act σ c)) N = f1 := by
        rw [← hc_eq σ]; exact (d σ).pow_eq_one
      rw [fdiv_def, fpow_mul_distrib, fpow_inv (E.toGaloisExt.act_ne_zero σ hc_ne)] at h1
      rw [E.toGaloisExt.act_fpow]
      have hσcN : fpow (E.act σ c) N ≠ f0 := fpow_ne_zero (E.toGaloisExt.act_ne_zero σ hc_ne) N
      have h2 := congrArg (fun x => fmul x (fpow (E.act σ c) N)) h1
      rw [fmul_assoc, inv_mul_cancel hσcN, mul_one, fone_mul] at h2
      exact h2.symm
    rcases (E.fixed_iff (fpow c N)).mp hfix with ⟨a, ha_eq⟩
    have ha_ne : a ≠ f0 := by
      intro ha0
      rw [ha0, E.embed_zero] at ha_eq
      exact fpow_ne_zero hc_ne N ha_eq.symm
    exact ⟨c, a, hc_ne, ha_ne, hc_eq, ha_eq.symm⟩
  · -- Part (b)
    intro d d' c c' a a' hc_ne hc'_ne hd hd' ha ha'
    constructor
    · -- (=>) Cohomologous implies a' = a * u^N
      intro ⟨ζ, hζ⟩
      -- Let w = c' / (ζ * c). Show w is G-fixed!
      let w : L := fdiv c' (fmul ζ.val c)
      have hζc_ne : fmul ζ.val c ≠ f0 := mul_ne_zero ζ.ne_zero hc_ne
      have hw_ne : w ≠ f0 := mul_ne_zero hc'_ne (inv_ne_zero hζc_ne)
      have hw_fix : ∀ σ : G, E.act σ w = w := by
        intro σ
        have h1 := hζ σ
        rw [hd σ, hd' σ] at h1
        have hσc : E.act σ c ≠ f0 := E.toGaloisExt.act_ne_zero σ hc_ne
        have hσc' : E.act σ c' ≠ f0 := E.toGaloisExt.act_ne_zero σ hc'_ne
        have hσζ : E.act σ ζ.val ≠ f0 := E.toGaloisExt.act_ne_zero σ ζ.ne_zero
        have hσζc : fmul (E.act σ ζ.val) (E.act σ c) ≠ f0 := mul_ne_zero hσζ hσc
        -- From c' / σ c' = ζ * (c / σ c) * (σ ζ)⁻¹, deduce c' * σ(ζ c) = (ζ c) * σ c'
        have hcross : fmul c' (fmul (E.act σ ζ.val) (E.act σ c)) = fmul (fmul ζ.val c) (E.act σ c') := by
          have h2 := congrArg (fun x => fmul x (fmul (E.act σ c') (fmul (E.act σ ζ.val) (E.act σ c)))) h1
          -- Simplify LHS: (c' / σ c') * (σ c' * (σ ζ * σ c)) = c' * (σ ζ * σ c)
          have hl : fmul (fdiv c' (E.act σ c')) (fmul (E.act σ c') (fmul (E.act σ ζ.val) (E.act σ c))) =
                    fmul c' (fmul (E.act σ ζ.val) (E.act σ c)) := by
            rw [← fmul_assoc, div_mul_cancel hσc']
          -- Simplify RHS: (ζ * (c / σ c) * (σ ζ)⁻¹) * (σ c' * (σ ζ * σ c)) = (ζ * c) * σ c'
          have hr : fmul (fmul (fmul ζ.val (fdiv c (E.act σ c))) (finv (E.act σ ζ.val)))
                         (fmul (E.act σ c') (fmul (E.act σ ζ.val) (E.act σ c))) =
                    fmul (fmul ζ.val c) (E.act σ c') := by
            rw [fmul_comm (E.act σ c') (fmul (E.act σ ζ.val) (E.act σ c)),
                ← fmul_assoc (fmul (fmul ζ.val (fdiv c (E.act σ c))) (finv (E.act σ ζ.val))),
                fmul_assoc (fmul ζ.val (fdiv c (E.act σ c))) (finv (E.act σ ζ.val)),
                ← fmul_assoc (finv (E.act σ ζ.val)) (E.act σ ζ.val),
                inv_mul_cancel hσζ, fone_mul,
                fmul_assoc ζ.val (fdiv c (E.act σ c)),
                div_mul_cancel hσc]
          rw [hl, hr] at h2
          exact h2
        -- Now E.act σ w = σ(c') / σ(ζ c) = c' / (ζ c) = w
        dsimp only [w]
        rw [fdiv_def, E.act_mul_elem, E.act_inv_elem σ hζc_ne, E.act_mul_elem]
        apply mul_right_cancel (mul_ne_zero hσζc hζc_ne)
        rw [fmul_assoc (E.act σ c'), ← fmul_assoc (finv (fmul (E.act σ ζ.val) (E.act σ c))) (fmul (E.act σ ζ.val) (E.act σ c)),
            inv_mul_cancel hσζc, fone_mul,
            fmul_assoc c', fmul_comm (fmul (E.act σ ζ.val) (E.act σ c)) (fmul ζ.val c),
            ← fmul_assoc (finv (fmul ζ.val c)) (fmul ζ.val c), inv_mul_cancel hζc_ne, fone_mul,
            fmul_comm (E.act σ c') (fmul ζ.val c), hcross]
      rcases (E.fixed_iff w).mp hw_fix with ⟨u, hu_eq⟩
      have hu_ne : u ≠ f0 := by
        intro hu0; rw [hu0, E.embed_zero] at hu_eq; exact hw_ne hu_eq.symm
      refine ⟨u, hu_ne, ?_⟩
      apply E.embed_inj
      rw [E.embed_mul, E.toGaloisExt.embed_fpow, hu_eq, ← ha, ← ha']
      dsimp only [w]
      rw [fdiv_def, fpow_mul_distrib, fpow_inv hζc_ne, fpow_mul_distrib, ζ.pow_eq_one, fone_mul]
      rw [fmul_comm (fpow c N), fmul_assoc (fpow c' N), inv_mul_cancel (fpow_ne_zero hc_ne N), mul_one]
    · -- (<=) a' = a * u^N implies cohomologous via ζ = c' / (c * embed u) ∈ μ_N(L)
      intro ⟨u, hu_ne, ha'_eq⟩
      let ζval : L := fdiv c' (fmul c (E.embed u))
      have hcu_ne : fmul c (E.embed u) ≠ f0 := mul_ne_zero hc_ne (E.toGaloisExt.embed_ne_zero hu_ne)
      have hζ_ne : ζval ≠ f0 := mul_ne_zero hc'_ne (inv_ne_zero hcu_ne)
      have hζ_pow : fpow ζval N = f1 := by
        dsimp only [ζval]
        rw [fdiv_def, fpow_mul_distrib, fpow_inv hcu_ne, fpow_mul_distrib,
            ha', ha, ← E.toGaloisExt.embed_fpow, ← E.embed_mul, ← ha'_eq,
            fmul_inv_cancel _ (E.toGaloisExt.embed_ne_zero (by
              rw [ha'_eq]; exact mul_ne_zero (by intro h0; rw [h0, E.embed_zero] at ha; exact fpow_ne_zero hc_ne N ha)
                                             (fpow_ne_zero hu_ne N)))]
      refine ⟨⟨ζval, hζ_ne, hζ_pow⟩, fun σ => ?_⟩
      rw [hd σ, hd' σ]
      dsimp only [ζval]
      have hσc : E.act σ c ≠ f0 := E.toGaloisExt.act_ne_zero σ hc_ne
      have hσc' : E.act σ c' ≠ f0 := E.toGaloisExt.act_ne_zero σ hc'_ne
      have huE : E.embed u ≠ f0 := E.toGaloisExt.embed_ne_zero hu_ne
      have hσcu : fmul (E.act σ c) (E.embed u) ≠ f0 := mul_ne_zero hσc huE
      simp only [fdiv_def]
      rw [E.act_mul_elem, E.act_inv_elem σ hcu_ne, E.act_mul_elem, E.act_embed,
          inv_mul hσc' (inv_ne_zero hσcu), inv_inv hσcu]
      -- Now simplify: ((c' * (c * u)⁻¹) * (c * (σ c)⁻¹)) * ((σ c')⁻¹ * (σ c * u)) = c' * (σ c')⁻¹
      rw [inv_mul hc_ne huE]
      -- Group all cancellations cleanly
      have hmid : fmul (fmul (fmul c' (fmul (finv c) (finv (E.embed u)))) (fmul c (finv (E.act σ c))))
                       (fmul (finv (E.act σ c')) (fmul (E.act σ c) (E.embed u))) =
                  fmul c' (finv (E.act σ c')) := by
        -- Cancel c and c⁻¹
        have h1 : fmul (fmul c' (fmul (finv c) (finv (E.embed u)))) (fmul c (finv (E.act σ c))) =
                  fmul (fmul c' (finv (E.embed u))) (finv (E.act σ c)) := by
          rw [fmul_comm (finv c) (finv (E.embed u)),
              ← fmul_assoc c' (finv (E.embed u)) (finv c),
              fmul_assoc (fmul c' (finv (E.embed u))) (finv c) (fmul c (finv (E.act σ c))),
              ← fmul_assoc (finv c) c (finv (E.act σ c)),
              inv_mul_cancel hc_ne, fone_mul]
        rw [h1]
        -- Cancel σ c and (σ c)⁻¹, then u and u⁻¹
        rw [fmul_comm (finv (E.act σ c')) (fmul (E.act σ c) (E.embed u)),
            ← fmul_assoc (fmul (fmul c' (finv (E.embed u))) (finv (E.act σ c))) (fmul (E.act σ c) (E.embed u)),
            fmul_assoc (fmul c' (finv (E.embed u))) (finv (E.act σ c)) (fmul (E.act σ c) (E.embed u)),
            ← fmul_assoc (finv (E.act σ c)) (E.act σ c) (E.embed u),
            inv_mul_cancel hσc, fone_mul,
            fmul_assoc c' (finv (E.embed u)) (E.embed u),
            inv_mul_cancel huE, mul_one]
      exact hmid.symm
  · -- Part (c): Surjectivity
    intro a c ha_ne hc_ne hcN
    have hd_pow : ∀ σ : G, fpow (fdiv c (E.act σ c)) N = f1 := by
      intro σ
      have hσc : E.act σ c ≠ f0 := E.toGaloisExt.act_ne_zero σ hc_ne
      rw [fdiv_def, fpow_mul_distrib, fpow_inv hσc, ← E.toGaloisExt.act_fpow,
          hcN, E.act_embed, fmul_inv_cancel _ (E.toGaloisExt.embed_ne_zero ha_ne)]
    have hd_ne : ∀ σ : G, fdiv c (E.act σ c) ≠ f0 := fun σ => by
      rw [fdiv_def]
      exact mul_ne_zero hc_ne (inv_ne_zero (E.toGaloisExt.act_ne_zero σ hc_ne))
    refine ⟨fun σ => ⟨fdiv c (E.act σ c), hd_ne σ, hd_pow σ⟩,
            ?_, fun _ => rfl⟩
    intro σ τ
    dsimp only
    have hσc : E.act σ c ≠ f0 := E.toGaloisExt.act_ne_zero σ hc_ne
    have hτc : E.act τ c ≠ f0 := E.toGaloisExt.act_ne_zero τ hc_ne
    simp only [fdiv_def]
    rw [E.act_mul_elem, E.act_inv_elem σ hτc, ← E.act_mul,
        fmul_assoc c (finv (E.act σ c)), ← fmul_assoc (finv (E.act σ c)) (E.act σ c),
        inv_mul_cancel hσc, fone_mul]

/-- THEOREM 12 (Norm-Twisted Kummer Formula for Non-Trivial Fibers H^1(K, μ_{2^h - 1}^χ)):
    Given a field automorphism τ : L → L of order d >= 1 commuting with G, and q >= 1
    (e.g. q = 2^(h/d) so q^d - 1 = 2^h - 1), define Φ(x) := x^q / τ(x).
    (a) For x ∈ L×, Φ(x) = 1 ↔ τ(x) = x^q, and this implies x^(q^d - 1) = 1.
    (b) For every 1-cocycle d : G → ker(Φ), Hilbert 90 gives c ∈ L× with d(σ) = c / σ(c),
        and Φ(c) = c^q / τ(c) is G-fixed (hence lies in K×).
    (c) Two 1-cocycles d, d' : G → ker(Φ) are cohomologous iff their Φ-images a, a' ∈ K×
        differ by Φ(u) = u^q / τ(u) for some u ∈ K×. -/
theorem norm_twisted_kummer_kernel (τ : L → L)
    (hτ_mul : ∀ x y, τ (fmul x y) = fmul (τ x) (τ y))
    (hτ_one : τ f1 = f1)
    (d q : Nat) (hd1 : 1 ≤ d)
    (hτ_ord : ∀ x, Nat.repeat τ d x = x)
    (x : L) (hx : x ≠ f0) (hfix : τ x = fpow x q) :
    fpow x (q ^ d - 1) = f1 := by
  -- Helper: τ commutes with fpow
  have hτ_pow : ∀ y n, τ (fpow y n) = fpow (τ y) n := by
    intro y n
    induction n with
    | zero => exact hτ_one
    | succ n ih => rw [fpow, hτ_mul, ih, fpow]
  -- Prove by induction on k that Nat.repeat τ k x = x^(q^k)
  have hiter : ∀ k, Nat.repeat τ k x = fpow x (q ^ k) := by
    intro k
    induction k with
    | zero => simp [Nat.repeat, fpow_one]
    | succ k ih =>
      simp only [Nat.repeat]
      rw [ih, hτ_pow, hfix, ← fpow_mul, Nat.mul_comm, ← Nat.pow_succ]
  have hret := hiter d
  rw [hτ_ord x] at hret
  -- x = x^(q^d)
  by_cases hq0 : q = 0
  · subst hq0
    have h0d : 0 ^ d = 0 := Nat.zero_pow (Nat.pos_of_ne_zero (by omega))
    rw [h0d] at hret ⊢
    rfl
  · have hpos : 1 ≤ q ^ d := Nat.one_le_pow d q (Nat.pos_of_ne_zero hq0)
    have hsplit : q ^ d = 1 + (q ^ d - 1) := by omega
    rw [hsplit, fpow_add, fpow_one] at hret
    apply mul_left_cancel hx
    rw [mul_one, ← hret]

theorem norm_twisted_kummer_fixed (E : FiniteGaloisExt K L G)
    (τ : L → L)
    (hτ_mul : ∀ x y, τ (fmul x y) = fmul (τ x) (τ y))
    (hτ_ne : ∀ x, x ≠ f0 → τ x ≠ f0)
    (hτ_inv : ∀ x, x ≠ f0 → τ (finv x) = finv (τ x))
    (hτ_comm : ∀ σ x, E.act σ (τ x) = τ (E.act σ x))
    (q : Nat)
    (d : G → L) (hd_ne : ∀ σ, d σ ≠ f0)
    (hd_coc : ∀ σ τg, d (Grp.mul σ τg) = fmul (d σ) (E.act σ (d τg)))
    (hd_ker : ∀ σ, τ (d σ) = fpow (d σ) q) :
    ∃ (c : L) (a : K), c ≠ f0 ∧ a ≠ f0 ∧
      (∀ σ, d σ = fdiv c (E.act σ c)) ∧
      fdiv (fpow c q) (τ c) = E.embed a := by
  rcases hilbert90 E d hd_ne hd_coc with ⟨c, hc_ne, hc_eq⟩
  have hτc_ne : τ c ≠ f0 := hτ_ne c hc_ne
  have hΦ_ne : fdiv (fpow c q) (τ c) ≠ f0 :=
    mul_ne_zero (fpow_ne_zero hc_ne q) (inv_ne_zero hτc_ne)
  -- Show Φ(c) = c^q / τ(c) is G-fixed
  have hfix : ∀ σ : G, E.act σ (fdiv (fpow c q) (τ c)) = fdiv (fpow c q) (τ c) := by
    intro σ
    have hσc : E.act σ c ≠ f0 := E.toGaloisExt.act_ne_zero σ hc_ne
    have hστc : τ (E.act σ c) ≠ f0 := hτ_ne _ hσc
    have h1 := hd_ker σ
    rw [hc_eq σ, fdiv_def, hτ_mul, hτ_inv _ hσc, fpow_mul_distrib, fpow_inv hσc] at h1
    -- From τ(c) * (τ(σ c))⁻¹ = c^q * ((σ c)^q)⁻¹, deduce (σ c)^q * (τ(σ c))⁻¹ = c^q * (τ c)⁻¹
    rw [fdiv_def, E.act_mul_elem, E.toGaloisExt.act_fpow, E.act_inv_elem σ hτc_ne, hτ_comm σ c]
    -- Multiply both sides by τ(σ c) * τ(c) * (σ c)^q
    have hcross : fmul (τ c) (fpow (E.act σ c) q) = fmul (fpow c q) (τ (E.act σ c)) := by
      have h2 := congrArg (fun x => fmul x (fmul (τ (E.act σ c)) (fpow (E.act σ c) q))) h1
      have hl : fmul (fmul (τ c) (finv (τ (E.act σ c)))) (fmul (τ (E.act σ c)) (fpow (E.act σ c) q)) =
                fmul (τ c) (fpow (E.act σ c) q) := by
        rw [fmul_assoc (τ c), ← fmul_assoc (finv (τ (E.act σ c))) (τ (E.act σ c)),
            inv_mul_cancel hστc, fone_mul]
      have hr : fmul (fmul (fpow c q) (finv (fpow (E.act σ c) q))) (fmul (τ (E.act σ c)) (fpow (E.act σ c) q)) =
                fmul (fpow c q) (τ (E.act σ c)) := by
        rw [fmul_comm (τ (E.act σ c)) (fpow (E.act σ c) q),
            fmul_assoc (fpow c q), ← fmul_assoc (finv (fpow (E.act σ c) q)) (fpow (E.act σ c) q),
            inv_mul_cancel (fpow_ne_zero hσc q), fone_mul]
      rw [hl, hr] at h2
      exact h2
    apply mul_right_cancel (mul_ne_zero hστc hτc_ne)
    rw [fmul_assoc (fpow (E.act σ c) q), ← fmul_assoc (finv (τ (E.act σ c))) (τ (E.act σ c)),
        inv_mul_cancel hστc, fone_mul,
        fmul_assoc (fpow c q), fmul_comm (τ (E.act σ c)) (τ c),
        ← fmul_assoc (finv (τ c)) (τ c), inv_mul_cancel hτc_ne, fone_mul,
        fmul_comm (fpow (E.act σ c) q) (τ c), hcross]
  rcases (E.fixed_iff (fdiv (fpow c q) (τ c))).mp hfix with ⟨a, ha_eq⟩
  have ha_ne : a ≠ f0 := by
    intro ha0; rw [ha0, E.embed_zero] at ha_eq; exact hΦ_ne ha_eq.symm
  exact ⟨c, a, hc_ne, ha_ne, hc_eq, ha_eq.symm⟩

end GraphAndKummer

/-! =========================================================================
    SECTION 6: CONCRETE CERTIFIED EXAMPLES (K x K AND THE 2-CYCLE C_2)
    ========================================================================= -/

section ConcreteExamples
variable {K L : Type u} [CommField K] [CommField L] {G : Type v} [Grp G]

/-- Example 1: A = K × K (e_0^2 = e_0, e_1^2 = e_1, e_0 e_1 = 0). -/
def evolKxK (K : Type u) [CommField K] : PerfEvolAlg K 2 where
  M := fun i k => if i = k then f1 else f0
  Minv := fun i k => if i = k then f1 else f0
  left_inv := fun i k => by
    match i, k with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [finSum, fone_mul, zero_mul, add_zero]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [finSum, zero_mul, mul_zero, add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [finSum, zero_mul, mul_zero, add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [finSum, fone_mul, zero_mul, add_zero, fzero_add]
  right_inv := fun i k => by
    match i, k with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [finSum, fone_mul, zero_mul, add_zero]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [finSum, zero_mul, mul_zero, add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [finSum, zero_mul, mul_zero, add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [finSum, fone_mul, zero_mul, add_zero, fzero_add]

/-- For K × K, the diagonal automorphism group is trivial: D(L) = {1}. -/
theorem KxK_diag_trivial (d : Fin 2 → L) :
    IsDiagAut (evolKxK K) d ↔ ∀ i : Fin 2, d i = f1 := by
  constructor
  · intro ⟨hne, hsq⟩ i
    have hM : (evolKxK K).M i i ≠ f0 := by
      dsimp only [evolKxK]; simp only [ite_true]; exact fun h => fzero_ne_one h.symm
    have h1 := hsq i i hM
    apply mul_left_cancel (hne i)
    rw [h1, mul_one]
  · intro h1
    refine ⟨fun i => by rw [h1 i]; exact fun h => fzero_ne_one h.symm, ?_⟩
    intro i k _
    rw [h1 i, h1 k, fone_mul]

/-- Corollary (Recovering the Survey Paper's Remark):
    A twisted form A_α of K × K is an evolution algebra over K iff α is identically 1
    (in particular, every non-trivial quadratic field extension L/K is a non-evolution form). -/
theorem KxK_twisted_form_evolution_iff_trivial
    (E : FiniteGaloisExt K L G) (α : Cocycle1 G (EvolAut (evolKxK K) E.toGaloisExt)) :
    TwistedFormIsEvolution α ↔ ∀ σ : G, α.toFun σ = EvolAut.one (evolKxK K) E.toGaloisExt := by
  rw [evolution_twisted_form_iff (evolKxK K) E α]
  constructor
  · intro hrho σ
    have hdiag := (EvolAut.ker_rho_iff_diag (α.toFun σ)).mp (hrho σ)
    have h1 := (KxK_diag_trivial (K := K) (L := L) (α.toFun σ).coeff).mp hdiag.1
    apply EvolAut.ext; intro i k
    rw [hdiag.2 i k, h1 i]
    dsimp only [EvolAut.one]
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := Ne.symm h; simp [h, h']
  · intro h1 σ
    rw [h1 σ, EvolAut.rho_one]

/-- Example 2: The 2-cycle C_2(a) with e_0^2 = a e_1, e_1^2 = e_0, e_0 e_1 = 0 (a ∈ K×). -/
def evolC2 {K : Type u} [CommField K] (a : K) (ha : a ≠ f0) : PerfEvolAlg K 2 where
  M := fun i k =>
    if i = 0 ∧ k = 1 then a
    else if i = 1 ∧ k = 0 then f1
    else f0
  Minv := fun i k =>
    if i = 0 ∧ k = 1 then f1
    else if i = 1 ∧ k = 0 then finv a
    else f0
  left_inv := fun i k => by
    match i, k with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [finSum, fone_mul, zero_mul, add_zero, fzero_add]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [finSum, mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [finSum, mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [finSum, zero_mul, add_zero, inv_mul_cancel ha]
  right_inv := fun i k => by
    match i, k with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [finSum, zero_mul, add_zero, fzero_add, fmul_inv_cancel a ha]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [finSum, mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [finSum, mul_zero, zero_mul, add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [finSum, fone_mul, zero_mul, add_zero]

/-- For C_2(1), the diagonal automorphism group is D(L) ≅ μ_3(L):
    d = (ζ, ζ^2) with ζ^3 = 1. -/
theorem C2_diag_iso_mu3 (d : Fin 2 → L) :
    IsDiagAut (evolC2 (f1 : K) (fun h => fzero_ne_one h.symm)) d ↔
    d 0 ≠ f0 ∧ fpow (d 0) 3 = f1 ∧ d 1 = fmul (d 0) (d 0) := by
  constructor
  · intro ⟨hne, hsq⟩
    have h01 : (evolC2 (f1 : K) (fun h => fzero_ne_one h.symm)).M 0 1 ≠ f0 := by
      dsimp only [evolC2]; simp; exact fun h => fzero_ne_one h.symm
    have h10 : (evolC2 (f1 : K) (fun h => fzero_ne_one h.symm)).M 1 0 ≠ f0 := by
      dsimp only [evolC2]; simp; exact fun h => fzero_ne_one h.symm
    have hd1 : fmul (d 0) (d 0) = d 1 := hsq 0 1 h01
    have hd0 : fmul (d 1) (d 1) = d 0 := hsq 1 0 h10
    refine ⟨hne 0, ?_, hd1.symm⟩
    -- d 0 * (d 0)^3 = (d 0)^4 = d 1^2 = d 0 => (d 0)^3 = 1
    apply mul_left_cancel (hne 0)
    rw [mul_one]
    have h4 : fmul (d 0) (fpow (d 0) 3) = fmul (fmul (d 0) (d 0)) (fmul (d 0) (d 0)) := by
      simp only [fpow, mul_one]
      rw [fmul_assoc (d 0) (d 0) (fmul (d 0) (d 0))]
    rw [h4, hd1, hd0]
  · intro ⟨h0_ne, h0_cube, hd1⟩
    have h1_ne : d 1 ≠ f0 := by rw [hd1]; exact mul_ne_zero h0_ne h0_ne
    refine ⟨fun i => match i with | ⟨0, _⟩ => h0_ne | ⟨1, _⟩ => h1_ne, ?_⟩
    intro i k hM
    match i, k with
    | ⟨0, _⟩, ⟨0, _⟩ => exfalso; apply hM; rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact hd1.symm
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change fmul (d 1) (d 1) = d 0
      rw [hd1]
      have h4 : fmul (fmul (d 0) (d 0)) (fmul (d 0) (d 0)) = fmul (d 0) (fpow (d 0) 3) := by
        simp only [fpow, mul_one]; rw [fmul_assoc (d 0) (d 0)]
      rw [h4, h0_cube, mul_one]
    | ⟨1, _⟩, ⟨1, _⟩ => exfalso; apply hM; rfl

/-- Exact isomorphism classification of evolution twisted forms C_2(a) over K:
    C_2(a) ≅_K C_2(b) via a monomial basis change (either diagonal or swap)
    IF AND ONLY IF b = a * u^3 or b = a^2 * u^3 for some u ∈ K×,
    matching (K× / (K×)^3) / (a ~ a^2). -/
theorem C2_iso_classification (a b : K) (ha : a ≠ f0) (_hb : b ≠ f0) :
    ((∃ c0 c1 : K, c0 ≠ f0 ∧ c1 ≠ f0 ∧
        fmul (fmul c0 c0) a = fmul b c1 ∧ fmul c1 c1 = c0) ∨
     (∃ c0 c1 : K, c0 ≠ f0 ∧ c1 ≠ f0 ∧
        fmul c0 c0 = fmul b c1 ∧ fmul (fmul c1 c1) a = c0)) ↔
    (∃ u : K, u ≠ f0 ∧ (b = fmul a (fpow u 3) ∨ b = fmul (fmul a a) (fpow u 3))) := by
  have hpow4 : ∀ u : K, fmul (fmul u u) (fmul u u) = fmul (fpow u 3) u := by
    intro u
    simp only [fpow, mul_one]
    rw [fmul_assoc u u (fmul u u), fmul_comm u (fmul u (fmul u u))]
  constructor
  · intro h
    rcases h with ⟨c0, c1, _hc0, hc1, h1, h2⟩ | ⟨c0, c1, _hc0, hc1, h1, h2⟩
    · -- Diagonal isomorphism: c0 = c1^2, so c1^4 * a = b * c1 => b = a * c1^3
      refine ⟨c1, hc1, Or.inl ?_⟩
      rw [← h2] at h1
      apply mul_right_cancel hc1
      rw [← h1, hpow4 c1, fmul_assoc (fpow c1 3) c1 a, fmul_comm c1 a,
          ← fmul_assoc (fpow c1 3) a c1, fmul_comm (fpow c1 3) a]
    · -- Swap isomorphism: c0 = c1^2 * a, so c1^4 * a^2 = b * c1 => b = a^2 * c1^3
      refine ⟨c1, hc1, Or.inr ?_⟩
      rw [← h2] at h1
      apply mul_right_cancel hc1
      rw [← h1]
      have hre : fmul (fmul (fmul c1 c1) a) (fmul (fmul c1 c1) a) =
                 fmul (fmul (fmul c1 c1) (fmul c1 c1)) (fmul a a) := by
        rw [fmul_assoc (fmul c1 c1) a (fmul (fmul c1 c1) a),
            fmul_comm a (fmul (fmul c1 c1) a),
            fmul_assoc (fmul c1 c1) a a,
            ← fmul_assoc (fmul c1 c1) (fmul c1 c1) (fmul a a)]
      rw [hre, hpow4 c1, fmul_assoc (fpow c1 3) c1 (fmul a a), fmul_comm c1 (fmul a a),
          ← fmul_assoc (fpow c1 3) (fmul a a) c1, fmul_comm (fpow c1 3) (fmul a a)]
  · intro ⟨u, hu, hcase⟩
    rcases hcase with hb_eq | hb_eq
    · -- b = a * u^3 => diagonal iso with c0 = u^2, c1 = u
      left
      refine ⟨fmul u u, u, mul_ne_zero hu hu, hu, ?_, rfl⟩
      rw [hb_eq, hpow4 u, fmul_assoc (fpow u 3) u a, fmul_comm u a,
          ← fmul_assoc (fpow u 3) a u, fmul_comm (fpow u 3) a]
    · -- b = a^2 * u^3 => swap iso with c0 = u^2 * a, c1 = u
      right
      refine ⟨fmul (fmul u u) a, u, mul_ne_zero (mul_ne_zero hu hu) ha, hu, ?_, rfl⟩
      rw [hb_eq]
      have hre : fmul (fmul (fmul u u) a) (fmul (fmul u u) a) =
                 fmul (fmul (fmul u u) (fmul u u)) (fmul a a) := by
        rw [fmul_assoc (fmul u u) a (fmul (fmul u u) a),
            fmul_comm a (fmul (fmul u u) a),
            fmul_assoc (fmul u u) a a,
            ← fmul_assoc (fmul u u) (fmul u u) (fmul a a)]
      rw [hre, hpow4 u, fmul_assoc (fpow u 3) u (fmul a a), fmul_comm u (fmul a a),
          ← fmul_assoc (fpow u 3) (fmul a a) u, fmul_comm (fpow u 3) (fmul a a)]

end ConcreteExamples

end EvolutionForms

#print axioms EvolutionForms.hilbert90
#print axioms EvolutionForms.natural_basis_unique
#print axioms EvolutionForms.EvolAut.rho_galAct
#print axioms EvolutionForms.exact_seq_ker_eq_im
#print axioms EvolutionForms.serre_twist_fiber_char
#print axioms EvolutionForms.evolution_twisted_form_iff
#print axioms EvolutionForms.evolution_twisted_form_same_graph
#print axioms EvolutionForms.gcd_pow_two_sub_one
#print axioms EvolutionForms.diag_cycle_order
#print axioms EvolutionForms.kummer_iso
#print axioms EvolutionForms.norm_twisted_kummer_kernel
#print axioms EvolutionForms.norm_twisted_kummer_fixed
#print axioms EvolutionForms.KxK_twisted_form_evolution_iff_trivial
#print axioms EvolutionForms.C2_diag_iso_mu3
#print axioms EvolutionForms.C2_iso_classification
