/-
  FORM-20857 — Question 40 (q:mindim): Minimal Dimension of Evolution Algebras
  with Prescribed Automorphism Group vs. Minimal Graph Vertex Count

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace MinimalDimension

universe u v

/-! ## Section 0: Small `Fin` and Function Helpers -/

def IsBijective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

theorem finCastSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castSucc, Fin.last] at hv
  omega

theorem finCastSucc_inj {n : Nat} : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) := by
  intro a b h
  exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)

def succAbove {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem succAbove_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : succAbove k i ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  unfold succAbove at hv
  split at hv <;> simp at hv <;> omega

theorem succAbove_inj {n : Nat} (k : Fin (n + 1)) : Function.Injective (succAbove k) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold succAbove at hv
  split at hv <;> split at hv <;> simp at hv <;> apply Fin.ext <;> omega

theorem exists_succAbove_eq {n : Nat} {k x : Fin (n + 1)} (hx : x ≠ k) :
    ∃ i : Fin n, succAbove k i = x := by
  have hne : x.val ≠ k.val := fun h => hx (Fin.ext h)
  by_cases hlt : x.val < k.val
  · refine ⟨⟨x.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [succAbove, hlt]
  · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hgt : k.val < x.val := by omega
    have hnot : ¬ (x.val - 1 < k.val) := by omega
    simp [succAbove, hnot]
    omega

/-! ## Section 1: Fields, Ordered Fields, Finite Sums, Polynomials, and Linear Algebra -/

structure FieldData (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero

namespace FieldData

variable {K : Type u} (F : FieldData K)

def sub (a b : K) : K := F.add a (F.neg b)

def pow : K → Nat → K
  | _, 0 => F.one
  | a, n + 1 => F.mul a (pow a n)

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem inv_mul (a : K) (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact F.add_left_cancel h

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : b = F.neg a := by
  apply F.add_left_cancel (a := a)
  rw [h, F.add_neg]

theorem neg_neg (a : K) : F.neg (F.neg a) = a := by
  exact (F.neg_eq_of_add_eq_zero (F.neg_add a)).symm

theorem neg_zero : F.neg F.zero = F.zero := by
  exact (F.neg_eq_of_add_eq_zero (F.zero_add F.zero)).symm

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.neg_eq_of_add_eq_zero
  rw [← F.left_distrib, F.add_neg, F.mul_zero]

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_add_distrib (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply (F.neg_eq_of_add_eq_zero ?_).symm
  rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), F.add_neg, F.add_zero, F.add_neg]

theorem sub_self (a : K) : F.sub a a = F.zero := F.add_neg a

theorem sub_eq_zero_iff (a b : K) : F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h3 : F.add (F.sub a b) b = F.add F.zero b := congrArg (fun t => F.add t b) h
    unfold sub at h3
    rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h3
    exact h3
  · intro h; subst h; exact F.sub_self a

theorem mul_eq_zero_iff (a b : K) : F.mul a b = F.zero ↔ a = F.zero ∨ b = F.zero := by
  constructor
  · intro h
    by_cases ha : a = F.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, F.inv_mul a ha, F.one_mul, F.mul_zero] at h1
      exact h1
  · intro h
    rcases h with rfl | rfl
    · exact F.zero_mul b
    · exact F.mul_zero a

theorem mul_left_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.inv_mul a ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  rw [F.mul_comm a c, F.mul_comm b c] at h
  exact F.mul_left_cancel hc h

theorem inv_ne_zero {a : K} (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro h
  have h1 := F.mul_inv a ha
  rw [h, F.mul_zero] at h1
  exact F.one_ne_zero h1.symm

theorem sq_eq_self_imp {a : K} (ha : a ≠ F.zero) (h : F.mul a a = a) : a = F.one := by
  have h1 : F.mul a a = F.mul a F.one := by rw [F.mul_one]; exact h
  exact F.mul_left_cancel ha h1

theorem sq_eq_sq_imp {x y : K} (h : F.mul x x = F.mul y y) : x = y ∨ x = F.neg y := by
  have h1 : F.mul (F.sub x y) (F.add x y) = F.zero := by
    unfold sub
    rw [F.right_distrib, F.left_distrib, F.left_distrib, F.neg_mul, F.neg_mul]
    rw [F.mul_comm y x, h]
    rw [F.add_assoc, ← F.add_assoc (F.mul x y) (F.neg (F.mul x y)) _,
        F.add_neg, F.zero_add, F.add_neg]
  rcases (F.mul_eq_zero_iff _ _).mp h1 with hsub | hadd
  · exact Or.inl ((F.sub_eq_zero_iff x y).mp hsub)
  · right
    have h2 := F.neg_eq_of_add_eq_zero (by rw [F.add_comm]; exact hadd)
    exact h2

theorem pow_zero (a : K) : F.pow a 0 = F.one := rfl

theorem pow_succ (a : K) (n : Nat) : F.pow a (n + 1) = F.mul a (F.pow a n) := rfl

theorem pow_add (a : K) (m n : Nat) : F.pow a (m + n) = F.mul (F.pow a m) (F.pow a n) := by
  induction m with
  | zero => simp [pow, F.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, pow_succ, ih, F.mul_assoc]

theorem pow_mul (a : K) (m n : Nat) : F.pow a (m * n) = F.pow (F.pow a m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, F.pow_add, ih, pow_succ, F.mul_comm]

theorem pow_one (a : K) : F.pow a 1 = a := by
  rw [pow_succ, pow_zero, F.mul_one]

theorem one_pow (n : Nat) : F.pow F.one n = F.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, F.one_mul, ih]

theorem mul_pow (a b : K) (n : Nat) : F.pow (F.mul a b) n = F.mul (F.pow a n) (F.pow b n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, F.one_mul]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [F.mul_assoc, ← F.mul_assoc b (F.pow a n) _, F.mul_comm b (F.pow a n),
        F.mul_assoc (F.pow a n) b _, ← F.mul_assoc]

theorem pow_ne_zero {a : K} (ha : a ≠ F.zero) (n : Nat) : F.pow a n ≠ F.zero := by
  induction n with
  | zero => exact F.one_ne_zero
  | succ n ih =>
    rw [pow_succ]
    intro h
    rcases (F.mul_eq_zero_iff _ _).mp h with h1 | h2
    · exact ha h1
    · exact ih h2

/-! ### Ordered Fields -/

structure OrderedFieldData (K : Type u) extends FieldData K where
  lt : K → K → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_right : ∀ {a b} c, lt a b → lt (add a c) (add b c)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)

theorem OrderedFieldData.neg_pos_of_neg {K : Type u} (O : OrderedFieldData K) {a : K}
    (ha : O.lt a O.zero) : O.lt O.zero (O.neg a) := by
  have h := O.add_lt_add_right (O.neg a) ha
  rw [O.add_neg, O.zero_add] at h
  exact h

theorem OrderedFieldData.sq_pos {K : Type u} (O : OrderedFieldData K) {a : K}
    (ha : a ≠ O.zero) : O.lt O.zero (O.mul a a) := by
  rcases O.lt_trichotomy O.zero a with hpos | heq | hneg
  · exact O.mul_pos hpos hpos
  · exact absurd heq.symm ha
  · have hnp := O.neg_pos_of_neg hneg
    have hmul := O.mul_pos hnp hnp
    rw [O.neg_mul, O.mul_neg, O.neg_neg] at hmul
    exact hmul

theorem OrderedFieldData.one_pos {K : Type u} (O : OrderedFieldData K) :
    O.lt O.zero O.one := by
  have h := O.sq_pos O.one_ne_zero
  rw [O.one_mul] at h
  exact h

theorem OrderedFieldData.mul_lt_mul_of_pos_right {K : Type u} (O : OrderedFieldData K)
    {a b c : K} (hab : O.lt a b) (hc : O.lt O.zero c) : O.lt (O.mul a c) (O.mul b c) := by
  have h1 := O.add_lt_add_right (O.neg a) hab
  rw [O.add_neg] at h1
  have h2 := O.mul_pos h1 hc
  rw [O.right_distrib, O.neg_mul] at h2
  have h3 := O.add_lt_add_right (O.mul a c) h2
  rw [O.zero_add, O.add_assoc, O.neg_add, O.add_zero] at h3
  exact h3

theorem OrderedFieldData.pow_gt_one {K : Type u} (O : OrderedFieldData K) {a : K}
    (ha : O.lt O.one a) : ∀ n, n ≥ 1 → O.lt O.one (O.pow a n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [O.pow_one]; exact ha
    | succ k =>
      have h1 := ih (by omega)
      have ha0 : O.lt O.zero a := O.lt_trans O.one_pos ha
      have h2 := O.mul_lt_mul_of_pos_right h1 ha0
      rw [O.one_mul] at h2
      have h3 := O.lt_trans ha h2
      rw [O.mul_comm] at h3
      rw [O.pow_succ]
      exact h3

theorem OrderedFieldData.pow_lt_one {K : Type u} (O : OrderedFieldData K) {a : K}
    (h0 : O.lt O.zero a) (ha : O.lt a O.one) : ∀ n, n ≥ 1 → O.lt (O.pow a n) O.one := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [O.pow_one]; exact ha
    | succ k =>
      have h1 := ih (by omega)
      have h2 := O.mul_lt_mul_of_pos_right h1 h0
      rw [O.one_mul] at h2
      have h3 := O.lt_trans h2 ha
      rw [O.mul_comm] at h3
      rw [O.pow_succ]
      exact h3

theorem OrderedFieldData.eq_one_of_pos_pow_eq_one {K : Type u} (O : OrderedFieldData K) {a : K}
    (h0 : O.lt O.zero a) {n : Nat} (hn : n ≥ 1) (hpow : O.pow a n = O.one) : a = O.one := by
  rcases O.lt_trichotomy a O.one with hlt | heq | hgt
  · have h1 := O.pow_lt_one h0 hlt n hn
    rw [hpow] at h1
    exact absurd h1 (O.lt_irrefl O.one)
  · exact heq
  · have h1 := O.pow_gt_one hgt n hn
    rw [hpow] at h1
    exact absurd h1 (O.lt_irrefl O.one)

/-! ### Finite Sums over `Fin n` -/

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem finSum_zero (f : Fin 0 → K) : F.finSum 0 f = F.zero := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → K) :
    F.finSum (n + 1) f = F.add (F.finSum n (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    F.finSum n f = F.finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_const_zero (n : Nat) : F.finSum n (fun _ => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih, F.zero_add]

theorem finSum_add (n : Nat) (f g : Fin n → K) :
    F.finSum n (fun i => F.add (f i) (g i)) = F.add (F.finSum n f) (F.finSum n g) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, finSum_zero, F.zero_add]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [F.add_assoc, F.add_assoc, ← F.add_assoc (F.finSum n (fun i => g i.castSucc)),
        F.add_comm (F.finSum n (fun i => g i.castSucc)) (f (Fin.last n)),
        F.add_assoc (f (Fin.last n)), ← F.add_assoc]

theorem finSum_mul_left (n : Nat) (c : K) (f : Fin n → K) :
    F.finSum n (fun i => F.mul c (f i)) = F.mul c (F.finSum n f) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, F.mul_zero]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih, F.left_distrib]

theorem finSum_mul_right (n : Nat) (f : Fin n → K) (c : K) :
    F.finSum n (fun i => F.mul (f i) c) = F.mul (F.finSum n f) c := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, F.zero_mul]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih, F.right_distrib]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → K)
    (h : ∀ i, i ≠ k → f i = F.zero) : F.finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [finSum_succ]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : F.finSum n (fun i => f i.castSucc) = F.zero := by
        rw [F.finSum_congr (fun i => h i.castSucc (finCastSucc_ne_last i))]
        exact F.finSum_const_zero n
      rw [h0, F.zero_add]
    · have hklt : k.val < n := by
        have := k.isLt
        have hne : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hlast : f (Fin.last n) = F.zero := h (Fin.last n) (fun h' => hk h'.symm)
      rw [hlast, F.add_zero]
      have hsub : ∀ i : Fin n, i ≠ k' → f i.castSucc = F.zero := by
        intro i hi
        apply h i.castSucc
        intro heq
        apply hi
        exact Fin.ext (by simpa [hk_eq] using congrArg Fin.val heq)
      rw [ih k' (fun i => f i.castSucc) hsub]
      rw [← hk_eq]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → K) :
    F.finSum m (fun i => F.finSum n (fun j => f i j)) =
    F.finSum n (fun j => F.finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero]
    exact (F.finSum_const_zero n).symm
  | succ m ih =>
    rw [finSum_succ, ih, ← F.finSum_add]
    rfl

theorem finSum_eq_add_remove {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) → K) :
    F.finSum (n + 1) f = F.add (f k) (F.finSum n (fun i => f (succAbove k i))) := by
  induction n with
  | zero =>
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    subst hk
    rw [finSum_succ, finSum_zero, finSum_zero, F.zero_add, F.add_zero]
  | succ n ih =>
    by_cases hk : k = Fin.last (n + 1)
    · subst hk
      rw [finSum_succ, F.add_comm]
      congr 1
      apply F.finSum_congr
      intro i
      have h1 : succAbove (Fin.last (n + 1)) i = i.castSucc := by
        apply Fin.ext
        simp [succAbove, Fin.last]
      rw [h1]
    · have hklt : k.val < n + 1 := by
        have := k.isLt
        have hne : k.val ≠ n + 1 := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin (n + 1) := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      rw [finSum_succ, ih k' (fun i => f i.castSucc), finSum_succ, F.add_assoc]
      rw [← hk_eq]
      congr 1
      have hsub1 : ∀ i : Fin n, (succAbove k' i).castSucc = succAbove k i.castSucc := by
        intro i
        apply Fin.ext
        simp [succAbove, hk_eq, Fin.castSucc]
        split <;> rfl
      have hsub2 : succAbove k (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext
        simp [succAbove, Fin.last]
        have hnot : ¬ (n < k.val) := by omega
        simp [hnot]
      rw [F.finSum_congr (fun i => by rw [hsub1 i]), hsub2]

theorem finSum_perm {n : Nat} (σ : Fin n → Fin n) (hbij : IsBijective σ) (f : Fin n → K) :
    F.finSum n (fun i => f (σ i)) = F.finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsurj := hbij.2
    have hinj := hbij.1
    obtain ⟨k, hk⟩ := hsurj (Fin.last n)
    rw [F.finSum_eq_add_remove k (fun i => f (σ i)), hk, F.finSum_succ, F.add_comm]
    congr 1
    have hlt : ∀ i : Fin n, (σ (succAbove k i)).val < n := by
      intro i
      have hne : σ (succAbove k i) ≠ Fin.last n := by
        intro heq
        have h1 : succAbove k i = k := hinj (heq.trans hk.symm)
        exact succAbove_ne k i h1
      have := (σ (succAbove k i)).isLt
      have hnv : (σ (succAbove k i)).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let τ : Fin n → Fin n := fun i => ⟨(σ (succAbove k i)).val, hlt i⟩
    have hτ_inj : Function.Injective τ := by
      intro i j hij
      have hv : (σ (succAbove k i)).val = (σ (succAbove k j)).val := by
        simpa [τ] using congrArg Fin.val hij
      have h1 : σ (succAbove k i) = σ (succAbove k j) := Fin.ext hv
      exact succAbove_inj k (hinj h1)
    have hτ_surj : Function.Surjective τ := by
      intro y
      obtain ⟨x, hx⟩ := hsurj y.castSucc
      have hxne : x ≠ k := by
        intro hxk
        subst hxk
        have h1 : Fin.last n = y.castSucc := hk.symm.trans hx
        exact (finCastSucc_ne_last y) h1.symm
      obtain ⟨i, hi⟩ := exists_succAbove_eq hxne
      refine ⟨i, Fin.ext ?_⟩
      simpa [τ, hi] using congrArg Fin.val hx
    have hEq : (fun i => f (σ (succAbove k i))) = (fun i => f (τ i).castSucc) := by
      funext i
      congr 1
    rw [hEq]
    exact ih τ ⟨hτ_inj, hτ_surj⟩ (fun i => f i.castSucc)

/-! ### Polynomial Root Bound (for `x^d = 1`) -/

def evalPoly : List K → K → K
  | [], _ => F.zero
  | a :: p, x => F.add a (F.mul x (evalPoly p x))

def polyDivStep (r : K) : List K → K × List K
  | [] => (F.zero, [])
  | a :: p =>
    let (rem, q) := polyDivStep r p
    (F.add a (F.mul r rem), rem :: q)

theorem polyDivStep_len (r : K) (p : List K) :
    (F.polyDivStep r p).2.length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyDivStep, List.length_cons, ih]

theorem polyDivStep_rem (r : K) (p : List K) :
    (F.polyDivStep r p).1 = F.evalPoly p r := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyDivStep, evalPoly, ih]

theorem polyDivStep_eval (r : K) (p : List K) (x : K) :
    F.evalPoly p x = F.add (F.mul (F.sub x r) (F.evalPoly (F.polyDivStep r p).2 x)) (F.evalPoly p r) := by
  induction p with
  | nil =>
    simp [polyDivStep, evalPoly, F.mul_zero, F.zero_add]
  | cons a p ih =>
    simp only [polyDivStep, evalPoly]
    rw [F.polyDivStep_rem r p]
    rw [ih]
    let Q := F.evalPoly (F.polyDivStep r p).2 x
    let R := F.evalPoly p r
    change F.add a (F.mul x (F.add (F.mul (F.sub x r) Q) R)) =
      F.add (F.mul (F.sub x r) (F.add R (F.mul x Q))) (F.add a (F.mul r R))
    rw [F.left_distrib x (F.mul (F.sub x r) Q) R]
    rw [F.left_distrib (F.sub x r) R (F.mul x Q)]
    have h1 : F.mul x (F.mul (F.sub x r) Q) = F.mul (F.sub x r) (F.mul x Q) := by
      rw [← F.mul_assoc, F.mul_comm x (F.sub x r), F.mul_assoc]
    have h2 : F.add (F.mul (F.sub x r) R) (F.mul r R) = F.mul x R := by
      rw [← F.right_distrib]
      unfold sub
      rw [F.add_assoc, F.neg_add, F.add_zero]
    rw [h1]
    rw [F.add_comm (F.mul (F.sub x r) R) (F.mul (F.sub x r) (F.mul x Q))]
    rw [F.add_assoc (F.mul (F.sub x r) (F.mul x Q))]
    rw [F.add_comm (F.mul (F.sub x r) R) (F.add a (F.mul r R))]
    rw [F.add_assoc a (F.mul r R) (F.mul (F.sub x r) R)]
    rw [F.add_comm (F.mul r R) (F.mul (F.sub x r) R), h2]
    rw [F.add_comm (F.mul (F.sub x r) (F.mul x Q)) (F.add a (F.mul x R))]
    rw [F.add_assoc a (F.mul x R) (F.mul (F.sub x r) (F.mul x Q))]
    rw [F.add_comm (F.mul x R) (F.mul (F.sub x r) (F.mul x Q))]

def polyDegBound : List K → Prop
  | [] => False
  | [a] => a ≠ F.zero
  | _ :: p => polyDegBound p

theorem polyDegBound_of_div (r : K) :
    ∀ (p : List K), F.polyDegBound p →
      (p.length = 1 ∨ F.polyDegBound (F.polyDivStep r p).2.dropLast) := by
  intro p hp
  induction p with
  | nil => exact False.elim hp
  | cons a p ih =>
    cases p with
    | nil => exact Or.inl rfl
    | cons b p' =>
      right
      cases p' with
      | nil =>
        simp only [polyDegBound] at hp
        change F.polyDegBound [F.add b (F.mul r F.zero)]
        simp only [polyDegBound]
        rw [F.mul_zero, F.add_zero]
        exact hp
      | cons c p'' =>
        have hp' : F.polyDegBound (b :: c :: p'') := hp
        rcases ih hp' with hlen | hdb
        · simp at hlen
        · have hne : (F.polyDivStep r (b :: c :: p'')).2 ≠ [] := by
            simp [polyDivStep]
          have hdrop : (F.polyDivStep r (a :: b :: c :: p'')).2.dropLast =
              (F.polyDivStep r (b :: c :: p'')).1 :: (F.polyDivStep r (b :: c :: p'')).2.dropLast := by
            change ((F.polyDivStep r (b :: c :: p'')).1 :: (F.polyDivStep r (b :: c :: p'')).2).dropLast = _
            exact List.dropLast_cons_of_ne_nil hne
          rw [hdrop]
          have hne2 : (F.polyDivStep r (b :: c :: p'')).2.dropLast ≠ [] := by
            intro he
            have hl : (F.polyDivStep r (b :: c :: p'')).2.dropLast.length = 0 := by rw [he]; rfl
            rw [List.length_dropLast, F.polyDivStep_len] at hl
            simp at hl
          cases hq : (F.polyDivStep r (b :: c :: p'')).2.dropLast with
          | nil => exact absurd hq hne2
          | cons d ds =>
            rw [hq] at hdb
            exact hdb

theorem evalPoly_dropLast_of_last_zero :
    ∀ (q : List K) (x : K), q ≠ [] → q.getLast? = some F.zero →
      F.evalPoly q.dropLast x = F.evalPoly q x := by
  intro q x hne hlast
  induction q with
  | nil => exact absurd rfl hne
  | cons a q ih =>
    cases q with
    | nil =>
      simp at hlast
      subst hlast
      simp [evalPoly, F.mul_zero, F.add_zero]
    | cons b q' =>
      rw [List.dropLast_cons_of_ne_nil (by simp)]
      simp only [evalPoly]
      rw [ih (by simp) (by simpa using hlast)]
      rfl

theorem polyDivStep_getLast_eq_zero (r : K) (a : K) (p : List K) :
    (F.polyDivStep r (a :: p)).2.getLast? = some F.zero := by
  induction p generalizing a with
  | nil => simp [polyDivStep]
  | cons b p ih =>
    have h := ih b
    simp only [polyDivStep] at h ⊢
    rw [List.getLast?_cons_of_ne_nil (by simp)]
    exact h

theorem poly_roots_le :
    ∀ (n : Nat) (p : List K), p.length = n + 1 → F.polyDegBound p →
      ∀ (L : List K), L.Nodup → (∀ x ∈ L, F.evalPoly p x = F.zero) → L.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro p hlen hp L hnodup hroots
    cases p with
    | nil => simp at hlen
    | cons a p' =>
      cases p' with
      | nil =>
        cases L with
        | nil => simp
        | cons x xs =>
          have hx := hroots x (by simp)
          simp only [evalPoly, F.mul_zero, F.add_zero] at hx
          exact absurd hx hp
      | cons _ _ => simp at hlen
  | succ n ih =>
    intro p hlen hp L hnodup hroots
    cases L with
    | nil => simp
    | cons r rs =>
      have hr : F.evalPoly p r = F.zero := hroots r (by simp)
      cases p with
      | nil => simp at hlen
      | cons a p' =>
        have hdb : F.polyDegBound (F.polyDivStep r (a :: p')).2.dropLast := by
          rcases F.polyDegBound_of_div r (a :: p') hp with h1 | h2
          · rw [h1] at hlen; omega
          · exact h2
        have hlenq : (F.polyDivStep r (a :: p')).2.dropLast.length = n + 1 := by
          rw [List.length_dropLast, F.polyDivStep_len, hlen]
          omega
        have hnodup' : rs.Nodup := (List.nodup_cons.mp hnodup).2
        have hr_notin : r ∉ rs := (List.nodup_cons.mp hnodup).1
        have hroots' : ∀ x ∈ rs, F.evalPoly (F.polyDivStep r (a :: p')).2.dropLast x = F.zero := by
          intro x hx
          have hx0 : F.evalPoly (a :: p') x = F.zero := hroots x (by simp [hx])
          have hdiv := F.polyDivStep_eval r (a :: p') x
          rw [hx0, hr, F.add_zero] at hdiv
          have hsub_ne : F.sub x r ≠ F.zero := by
            intro hsr
            have hxr := (F.sub_eq_zero_iff x r).mp hsr
            subst hxr
            exact hr_notin hx
          have hq0 : F.evalPoly (F.polyDivStep r (a :: p')).2 x = F.zero := by
            rcases (F.mul_eq_zero_iff _ _).mp hdiv.symm with h1 | h2
            · exact absurd h1 hsub_ne
            · exact h2
          rw [F.evalPoly_dropLast_of_last_zero _ x (by simp [polyDivStep]) (F.polyDivStep_getLast_eq_zero r a p')]
          exact hq0
        have hle := ih _ hlenq hdb rs hnodup' hroots'
        simp only [List.length_cons]
        omega

def unityPoly : Nat → List K
  | 0 => [F.zero]
  | n + 1 => F.neg F.one :: (List.replicate n F.zero ++ [F.one])

theorem evalPoly_replicate_zero (k : Nat) (x : K) (tail : List K) :
    F.evalPoly (List.replicate k F.zero ++ tail) x = F.mul (F.pow x k) (F.evalPoly tail x) := by
  induction k with
  | zero => rw [List.replicate_zero, List.nil_append, F.pow_zero, F.one_mul]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalPoly, F.zero_add, ih, pow_succ, F.mul_assoc]

theorem evalPoly_unityPoly (d : Nat) (hd : d ≥ 1) (x : K) :
    F.evalPoly (F.unityPoly d) x = F.sub (F.pow x d) F.one := by
  cases d with
  | zero => omega
  | succ k =>
    simp only [unityPoly, evalPoly, F.evalPoly_replicate_zero]
    simp only [F.mul_zero, F.add_zero, F.mul_one]
    unfold sub
    rw [F.add_comm]
    rfl

theorem polyDegBound_replicate_one (k : Nat) :
    F.polyDegBound (List.replicate k F.zero ++ [F.one]) := by
  induction k with
  | zero => exact F.one_ne_zero
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    cases k with
    | zero => exact F.one_ne_zero
    | succ k' => exact ih

theorem roots_of_unity_card_le (d : Nat) (hd : d ≥ 1) (L : List K)
    (hnodup : L.Nodup) (hroots : ∀ x ∈ L, F.pow x d = F.one) : L.length ≤ d := by
  cases d with
  | zero => omega
  | succ k =>
    apply F.poly_roots_le (k + 1) (F.unityPoly (k + 1))
    · simp [unityPoly]
    · simp only [unityPoly]
      cases k with
      | zero => exact F.one_ne_zero
      | succ k' =>
        change F.polyDegBound (F.neg F.one :: F.zero :: (List.replicate k' F.zero ++ [F.one]))
        exact F.polyDegBound_replicate_one (k' + 1)
    · exact hnodup
    · intro x hx
      rw [F.evalPoly_unityPoly (k + 1) (by omega) x, hroots x hx, F.sub_self]

/-! ### Linear Algebra over `K` on `Fin n → K` -/

def linDep (m n : Nat) (v : Fin m → Fin n → K) : Prop :=
  ∃ c : Fin m → K, (∃ i, c i ≠ F.zero) ∧ ∀ j, F.finSum m (fun i => F.mul (c i) (v i j)) = F.zero

theorem linDep_of_gt : ∀ (n : Nat) (v : Fin (n + 1) → Fin n → K), F.linDep (n + 1) n v := by
  intro n
  induction n with
  | zero =>
    intro v
    refine ⟨fun _ => F.one, ⟨⟨0, by omega⟩, F.one_ne_zero⟩, ?_⟩
    intro j; exact Fin.elim0 j
  | succ n ih =>
    intro v
    by_cases hall : ∀ i : Fin (n + 2), v i (Fin.last n) = F.zero
    · let v' : Fin (n + 1) → Fin n → K := fun i j => v i.castSucc j.castSucc
      obtain ⟨c', ⟨i0, hi0⟩, hsum'⟩ := ih v'
      let c : Fin (n + 2) → K := fun i =>
        if h : i.val < n + 1 then c' ⟨i.val, h⟩ else F.zero
      refine ⟨c, ⟨i0.castSucc, by simp [c, i0.isLt, hi0]⟩, ?_⟩
      intro j
      by_cases hj : j = Fin.last n
      · subst hj
        rw [F.finSum_congr (fun i => by rw [hall i, F.mul_zero])]
        exact F.finSum_const_zero (n + 2)
      · have hjlt : j.val < n := by
          have := j.isLt
          have hne : j.val ≠ n := fun hv => hj (Fin.ext hv)
          omega
        let j' : Fin n := ⟨j.val, hjlt⟩
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        rw [F.finSum_succ]
        have hlast : c (Fin.last (n + 1)) = F.zero := by simp [c]
        rw [hlast, F.zero_mul, F.add_zero]
        have hcongr : ∀ i : Fin (n + 1), F.mul (c i.castSucc) (v i.castSucc j) = F.mul (c' i) (v' i j') := by
          intro i
          have hci : c i.castSucc = c' i := by
            simp only [c, Fin.val_castSucc]
            rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
          rw [hci, hj_eq]
        rw [F.finSum_congr hcongr]
        exact hsum' j'
    · have hex : ∃ k : Fin (n + 2), v k (Fin.last n) ≠ F.zero := by
        apply Classical.byContradiction
        intro hne
        apply hall
        intro i
        apply Classical.byContradiction
        intro hi
        exact hne ⟨i, hi⟩
      obtain ⟨k, hk⟩ := hex
      let α : Fin (n + 1) → K := fun i => F.mul (v (succAbove k i) (Fin.last n)) (F.inv (v k (Fin.last n)))
      let w : Fin (n + 1) → Fin n → K := fun i j =>
        F.sub (v (succAbove k i) j.castSucc) (F.mul (α i) (v k j.castSucc))
      obtain ⟨d, ⟨i0, hi0⟩, hsumw⟩ := ih w
      let c_k : K := F.neg (F.finSum (n + 1) (fun i => F.mul (d i) (α i)))
      let c : Fin (n + 2) → K := fun r =>
        if hr : r = k then c_k
        else
          let p := Classical.choose (exists_succAbove_eq hr)
          d p
      have hc_k : c k = c_k := by simp [c]
      have hc_above : ∀ i : Fin (n + 1), c (succAbove k i) = d i := by
        intro i
        have hne : succAbove k i ≠ k := succAbove_ne k i
        simp only [c]
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        have hspec := Classical.choose_spec (exists_succAbove_eq hne)
        have heq : Classical.choose (exists_succAbove_eq hne) = i :=
          succAbove_inj k hspec
        rw [heq]
      refine ⟨c, ⟨succAbove k i0, by rw [hc_above]; exact hi0⟩, ?_⟩
      intro j
      rw [F.finSum_eq_add_remove k (fun r => F.mul (c r) (v r j))]
      rw [hc_k, F.finSum_congr (fun i => by rw [hc_above i])]
      by_cases hj : j = Fin.last n
      · subst hj
        have h1 : ∀ i : Fin (n + 1),
            F.mul (d i) (v (succAbove k i) (Fin.last n)) =
            F.mul (F.mul (d i) (α i)) (v k (Fin.last n)) := by
          intro i
          simp only [α]
          rw [F.mul_assoc (d i), F.mul_assoc (v (succAbove k i) (Fin.last n)),
              F.inv_mul _ hk, F.mul_one]
        rw [F.finSum_congr h1, F.finSum_mul_right]
        simp only [c_k]
        rw [F.neg_mul, F.neg_add]
      · have hjlt : j.val < n := by
          have := j.isLt
          have hne : j.val ≠ n := fun hv => hj (Fin.ext hv)
          omega
        let j' : Fin n := ⟨j.val, hjlt⟩
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        rw [hj_eq]
        have hsplit : ∀ i : Fin (n + 1),
            F.mul (d i) (v (succAbove k i) j'.castSucc) =
            F.add (F.mul (d i) (w i j')) (F.mul (F.mul (d i) (α i)) (v k j'.castSucc)) := by
          intro i
          simp only [w, sub]
          rw [F.left_distrib, F.mul_neg, F.mul_assoc (d i), F.add_assoc, F.neg_add, F.add_zero]
        rw [F.finSum_congr hsplit, F.finSum_add, hsumw j', F.zero_add, F.finSum_mul_right]
        simp only [c_k]
        rw [F.neg_mul, F.neg_add]

def matVec {n : Nat} (M : Fin n → Fin n → K) (x : Fin n → K) : Fin n → K :=
  fun j => F.finSum n (fun i => F.mul (x i) (M i j))

theorem matVec_add {n : Nat} (M : Fin n → Fin n → K) (x y : Fin n → K) :
    F.matVec M (fun i => F.add (x i) (y i)) = fun j => F.add (F.matVec M x j) (F.matVec M y j) := by
  funext j
  simp only [matVec]
  rw [← F.finSum_add]
  apply F.finSum_congr
  intro i
  exact F.right_distrib (x i) (y i) (M i j)

theorem matVec_smul {n : Nat} (M : Fin n → Fin n → K) (c : K) (x : Fin n → K) :
    F.matVec M (fun i => F.mul c (x i)) = fun j => F.mul c (F.matVec M x j) := by
  funext j
  simp only [matVec]
  rw [← F.finSum_mul_left]
  apply F.finSum_congr
  intro i
  exact F.mul_assoc c (x i) (M i j)

theorem matVec_zero {n : Nat} (M : Fin n → Fin n → K) :
    F.matVec M (fun _ => F.zero) = fun _ => F.zero := by
  funext j
  simp only [matVec]
  rw [F.finSum_congr (fun i => F.zero_mul (M i j))]
  exact F.finSum_const_zero n

theorem matVec_inj_iff_ker_trivial {n : Nat} (M : Fin n → Fin n → K) :
    Function.Injective (F.matVec M) ↔ ∀ x, F.matVec M x = (fun _ => F.zero) → x = (fun _ => F.zero) := by
  constructor
  · intro hinj x hx
    exact hinj (hx.trans (F.matVec_zero M).symm)
  · intro hker x y hxy
    let d : Fin n → K := fun i => F.sub (x i) (y i)
    have hd : F.matVec M d = fun _ => F.zero := by
      funext j
      have h1 : F.matVec M d j = F.sub (F.matVec M x j) (F.matVec M y j) := by
        simp only [d, sub, matVec]
        rw [F.finSum_congr (fun i => by rw [F.right_distrib, F.neg_mul])]
        rw [F.finSum_add]
        congr 1
        have hneg : (fun i => F.neg (F.mul (y i) (M i j))) = (fun i => F.mul (F.neg F.one) (F.mul (y i) (M i j))) := by
          funext i; rw [F.neg_mul, F.one_mul]
        rw [hneg, F.finSum_mul_left, F.neg_mul, F.one_mul]
      rw [h1, congrFun hxy j, F.sub_self]
    have hd0 := hker d hd
    funext i
    exact (F.sub_eq_zero_iff (x i) (y i)).mp (congrFun hd0 i)

theorem matVec_surj_of_inj {n : Nat} (M : Fin n → Fin n → K)
    (hinj : Function.Injective (F.matVec M)) : Function.Surjective (F.matVec M) := by
  intro w
  let v : Fin (n + 1) → Fin n → K := fun i =>
    if h : i.val < n then M ⟨i.val, h⟩ else w
  obtain ⟨c, ⟨i0, hi0⟩, hsum⟩ := F.linDep_of_gt n v
  have hcn : c (Fin.last n) ≠ F.zero := by
    intro h0
    have hker := (F.matVec_inj_iff_ker_trivial M).mp hinj
    let x : Fin n → K := fun i => c i.castSucc
    have hx : F.matVec M x = fun _ => F.zero := by
      funext j
      have hj := hsum j
      rw [F.finSum_succ, h0, F.zero_mul, F.add_zero] at hj
      simpa [matVec, x, v] using hj
    have hx0 := hker x hx
    by_cases hi : i0 = Fin.last n
    · subst hi; exact hi0 h0
    · have hilt : i0.val < n := by
        have := i0.isLt
        have hne : i0.val ≠ n := fun hv => hi (Fin.ext hv)
        omega
      have hc0 : c (⟨i0.val, hilt⟩ : Fin n).castSucc = F.zero := congrFun hx0 ⟨i0.val, hilt⟩
      have hi_eq : (⟨i0.val, hilt⟩ : Fin n).castSucc = i0 := Fin.ext rfl
      rw [hi_eq] at hc0
      exact hi0 hc0
  let x : Fin n → K := fun i => F.mul (F.neg (F.inv (c (Fin.last n)))) (c i.castSucc)
  refine ⟨x, ?_⟩
  funext j
  have hj := hsum j
  rw [F.finSum_succ] at hj
  have hlast : v (Fin.last n) j = w j := by simp [v]
  rw [hlast] at hj
  have h1 : F.finSum n (fun i => F.mul (c i.castSucc) (M i j)) = F.neg (F.mul (c (Fin.last n)) (w j)) := by
    apply F.neg_eq_of_add_eq_zero
    rw [F.add_comm]
    simpa [v] using hj
  simp only [matVec, x]
  rw [F.finSum_congr (fun i => F.mul_assoc _ (c i.castSucc) (M i j))]
  rw [F.finSum_mul_left, h1, F.neg_mul, F.mul_neg, F.neg_neg]
  rw [← F.mul_assoc, F.inv_mul _ hcn, F.one_mul]

/-- Eigenvectors of `M` for pairwise distinct eigenvalues are linearly independent. -/
theorem eigenvectors_linIndep {n : Nat} (M : Fin n → Fin n → K) :
    ∀ (m : Nat) (lam : Fin m → K) (v : Fin m → Fin n → K),
      Function.Injective lam →
      (∀ i, v i ≠ fun _ => F.zero) →
      (∀ i, F.matVec M (v i) = fun j => F.mul (lam i) (v i j)) →
      ¬ F.linDep m n v := by
  intro m
  induction m with
  | zero =>
    intro lam v _ _ _ ⟨c, ⟨i, _⟩, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    intro lam v hinj hne heig ⟨c, ⟨i0, hi0⟩, hsum⟩
    have hsum_cast : ∀ j,
        F.finSum m (fun i => F.mul (F.mul (c i.castSucc) (F.sub (lam i.castSucc) (lam (Fin.last m)))) (v i.castSucc j)) = F.zero := by
      intro j
      have hM0 : F.matVec M (fun r => F.finSum (m + 1) (fun i => F.mul (c i) (v i r))) j = F.zero := by
        have hzero : (fun r => F.finSum (m + 1) (fun i => F.mul (c i) (v i r))) = fun _ => F.zero :=
          funext hsum
        rw [hzero, F.matVec_zero]
      have hM1 : F.matVec M (fun r => F.finSum (m + 1) (fun i => F.mul (c i) (v i r))) j =
          F.finSum (m + 1) (fun i => F.mul (c i) (F.mul (lam i) (v i j))) := by
        simp only [matVec]
        rw [F.finSum_congr (fun r => (F.finSum_mul_right (m + 1) (fun i => F.mul (c i) (v i r)) (M r j)).symm)]
        rw [F.finSum_swap]
        apply F.finSum_congr
        intro i
        rw [F.finSum_congr (fun r => F.mul_assoc (c i) (v i r) (M r j))]
        rw [F.finSum_mul_left]
        have hei := congrFun (heig i) j
        simpa [matVec] using congrArg (F.mul (c i)) hei
      have hlam_sum : F.finSum (m + 1) (fun i => F.mul (c i) (F.mul (lam i) (v i j))) = F.zero :=
        hM1.symm.trans hM0
      have hlast_sum : F.finSum (m + 1) (fun i => F.mul (c i) (F.mul (lam (Fin.last m)) (v i j))) = F.zero := by
        rw [F.finSum_congr (fun i => by rw [← F.mul_assoc, F.mul_comm (c i) (lam (Fin.last m)), F.mul_assoc])]
        rw [F.finSum_mul_left, hsum j, F.mul_zero]
      have hdiff : F.finSum (m + 1) (fun i => F.mul (F.mul (c i) (F.sub (lam i) (lam (Fin.last m)))) (v i j)) = F.zero := by
        have hterm : ∀ i,
            F.mul (F.mul (c i) (F.sub (lam i) (lam (Fin.last m)))) (v i j) =
            F.add (F.mul (c i) (F.mul (lam i) (v i j))) (F.neg (F.mul (c i) (F.mul (lam (Fin.last m)) (v i j)))) := by
          intro i
          unfold sub
          rw [F.left_distrib, F.right_distrib, F.mul_neg, F.neg_mul, F.mul_assoc, F.mul_assoc]
        rw [F.finSum_congr hterm, F.finSum_add, hlam_sum, F.zero_add]
        have hneg : (fun i => F.neg (F.mul (c i) (F.mul (lam (Fin.last m)) (v i j)))) =
            (fun i => F.mul (F.neg F.one) (F.mul (c i) (F.mul (lam (Fin.last m)) (v i j)))) := by
          funext i; rw [F.neg_mul, F.one_mul]
        rw [hneg, F.finSum_mul_left, hlast_sum, F.mul_zero]
      rw [F.finSum_succ, F.sub_self, F.mul_zero, F.zero_mul, F.add_zero] at hdiff
      exact hdiff
    have hall_cast : ∀ i : Fin m, c i.castSucc = F.zero := by
      intro i
      apply Classical.byContradiction
      intro hci
      have hne_lam : F.sub (lam i.castSucc) (lam (Fin.last m)) ≠ F.zero := by
        intro hsub
        have heq := (F.sub_eq_zero_iff _ _).mp hsub
        exact finCastSucc_ne_last i (hinj heq)
      have hprod_ne : F.mul (c i.castSucc) (F.sub (lam i.castSucc) (lam (Fin.last m))) ≠ F.zero := by
        intro h0
        rcases (F.mul_eq_zero_iff _ _).mp h0 with h1 | h2
        · exact hci h1
        · exact hne_lam h2
      apply ih (fun r => lam r.castSucc) (fun r => v r.castSucc)
        (fun a b hab => finCastSucc_inj (hinj hab))
        (fun r => hne r.castSucc)
        (fun r => heig r.castSucc)
      exact ⟨fun r => F.mul (c r.castSucc) (F.sub (lam r.castSucc) (lam (Fin.last m))), ⟨i, hprod_ne⟩, hsum_cast⟩
    have hcm : c (Fin.last m) ≠ F.zero := by
      by_cases hi : i0 = Fin.last m
      · subst hi; exact hi0
      · have hilt : i0.val < m := by
          have := i0.isLt
          have hne' : i0.val ≠ m := fun hv => hi (Fin.ext hv)
          omega
        have hc0 := hall_cast ⟨i0.val, hilt⟩
        have hi_eq : (⟨i0.val, hilt⟩ : Fin m).castSucc = i0 := Fin.ext rfl
        rw [hi_eq] at hc0
        exact absurd hc0 hi0
    apply hne (Fin.last m)
    funext j
    have hj := hsum j
    rw [F.finSum_succ] at hj
    have h0 : F.finSum m (fun i => F.mul (c i.castSucc) (v i.castSucc j)) = F.zero := by
      rw [F.finSum_congr (fun i => by rw [hall_cast i, F.zero_mul])]
      exact F.finSum_const_zero m
    rw [h0, F.zero_add] at hj
    rcases (F.mul_eq_zero_iff _ _).mp hj with h1 | h2
    · exact absurd h1 hcm
    · exact h2

def shiftMat {n : Nat} (c : K) (M : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => if i = j then F.add c (M i j) else M i j

theorem matVec_shiftMat {n : Nat} (c : K) (M : Fin n → Fin n → K) (x : Fin n → K) (j : Fin n) :
    F.matVec (F.shiftMat c M) x j = F.add (F.mul c (x j)) (F.matVec M x j) := by
  simp only [matVec, shiftMat]
  have hsplit : ∀ i : Fin n,
      F.mul (x i) (if i = j then F.add c (M i j) else M i j) =
      F.add (if i = j then F.mul c (x i) else F.zero) (F.mul (x i) (M i j)) := by
    intro i
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, F.left_distrib, F.mul_comm (x j) c]
    · simp only [hij, ↓reduceIte, F.zero_add]
  rw [F.finSum_congr hsplit, F.finSum_add]
  congr 1
  rw [F.finSum_single j (fun i => if i = j then F.mul c (x i) else F.zero)
      (fun i hi => by simp [hi])]
  simp

/-- Given `n + 1` pairwise distinct scalars `c : Fin (n + 1) → K`, at least one shift `c k * I + M`
    is bijective (invertible) on `Fin n → K`. -/
theorem exists_invertible_shift {n : Nat} (M : Fin n → Fin n → K)
    (c : Fin (n + 1) → K) (hinj_c : Function.Injective c) :
    ∃ k : Fin (n + 1), IsBijective (F.matVec (F.shiftMat (c k) M)) := by
  apply Classical.byContradiction
  intro hnone
  have hsing : ∀ k : Fin (n + 1), ∃ v : Fin n → K, v ≠ (fun _ => F.zero) ∧
      F.matVec (F.shiftMat (c k) M) v = fun _ => F.zero := by
    intro k
    have hnotinj : ¬ Function.Injective (F.matVec (F.shiftMat (c k) M)) := by
      intro hinj
      exact hnone ⟨k, ⟨hinj, F.matVec_surj_of_inj _ hinj⟩⟩
    apply Classical.byContradiction
    intro hnov
    apply hnotinj
    rw [F.matVec_inj_iff_ker_trivial]
    intro x hx
    apply Classical.byContradiction
    intro hxne
    exact hnov ⟨x, hxne, hx⟩
  let v : Fin (n + 1) → Fin n → K := fun k => Classical.choose (hsing k)
  have hv_ne : ∀ k, v k ≠ fun _ => F.zero := fun k => (Classical.choose_spec (hsing k)).1
  have hv_eig : ∀ k, F.matVec M (v k) = fun j => F.mul (F.neg (c k)) (v k j) := by
    intro k
    funext j
    have h0 := congrFun (Classical.choose_spec (hsing k)).2 j
    rw [F.matVec_shiftMat] at h0
    have h1 := F.neg_eq_of_add_eq_zero h0
    rw [h1, F.neg_mul]
  have hneg_inj : Function.Injective (fun k => F.neg (c k)) := by
    intro a b hab
    apply hinj_c
    have h1 := congrArg F.neg hab
    rw [F.neg_neg, F.neg_neg] at h1
    exact h1
  exact F.eigenvectors_linIndep M (n + 1) (fun k => F.neg (c k)) v hneg_inj hv_ne hv_eig
    (F.linDep_of_gt n v)

end FieldData

/-! ## Section 2: Permutations, Groups, Evolution Algebras, and Monomiality -/

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

theorem ext {n : Nat} {σ τ : Perm n} (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  cases σ with | mk tf1 if1 li1 ri1 =>
  cases τ with | mk tf2 if2 li2 ri2 =>
  have htf : tf1 = tf2 := funext h
  subst htf
  have hif : if1 = if2 := by
    funext x
    have h1 := congrArg if1 (ri2 x)
    rw [li1] at h1
    exact h1.symm
  subst hif
  rfl

def id (n : Nat) : Perm n := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def comp {n : Nat} (σ τ : Perm n) : Perm n :=
  ⟨fun i => σ.toFun (τ.toFun i), fun i => τ.invFun (σ.invFun i),
   fun i => by rw [σ.left_inv, τ.left_inv],
   fun i => by rw [τ.right_inv, σ.right_inv]⟩

def inv {n : Nat} (σ : Perm n) : Perm n :=
  ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩

theorem bijective {n : Nat} (σ : Perm n) : IsBijective σ.toFun :=
  ⟨fun a b h => by have := congrArg σ.invFun h; rw [σ.left_inv, σ.left_inv] at this; exact this,
   fun b => ⟨σ.invFun b, σ.right_inv b⟩⟩

def pow {n : Nat} (σ : Perm n) : Nat → Perm n
  | 0 => Perm.id n
  | k + 1 => Perm.comp σ (pow σ k)

theorem pow_add {n : Nat} (σ : Perm n) (a b : Nat) :
    Perm.pow σ (a + b) = Perm.comp (Perm.pow σ a) (Perm.pow σ b) := by
  induction a with
  | zero => apply Perm.ext; intro i; simp [pow, comp, id]
  | succ a ih =>
    apply Perm.ext; intro i
    rw [Nat.succ_add, pow, ih]
    rfl

end Perm

/-- A `GroupIso` is a bijective map preserving multiplication between two types with group operations. -/
structure GroupIso (G : Type u) (H : Type v) (mulG : G → G → G) (mulH : H → H → H) where
  toFun : G → H
  invFun : H → G
  left_inv : ∀ g, invFun (toFun g) = g
  right_inv : ∀ h, toFun (invFun h) = h
  map_mul : ∀ g1 g2, toFun (mulG g1 g2) = mulH (toFun g1) (toFun g2)

/-- An `n`-dimensional evolution algebra over `(K, F)` with natural basis `e_0, ..., e_{n-1}`
    and multiplication `e_i * e_i = ∑_j mat i j • e_j`, `e_i * e_k = 0` (`i ≠ k`). -/
structure EvoAlg (K : Type u) (F : FieldData K) (n : Nat) where
  mat : Fin n → Fin n → K

namespace EvoAlg

variable {K : Type u} {F : FieldData K} {n : Nat}

def mul (A : EvoAlg K F n) (x y : Fin n → K) : Fin n → K :=
  fun j => F.finSum n (fun i => F.mul (F.mul (x i) (y i)) (A.mat i j))

/-- An evolution algebra is perfect iff `A^2 = A`, i.e., its structure map `matVec A.mat` is bijective. -/
def IsPerfect (A : EvoAlg K F n) : Prop :=
  IsBijective (F.matVec A.mat)

def matMul (P Q : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i l => F.finSum n (fun k => F.mul (P i k) (Q k l))

def matId (F : FieldData K) (n : Nat) : Fin n → Fin n → K :=
  fun i j => if i = j then F.one else F.zero

theorem matVec_matMul (P Q : Fin n → Fin n → K) (x : Fin n → K) :
    F.matVec Q (F.matVec P x) = F.matVec (matMul (F := F) P Q) x := by
  funext l
  simp only [FieldData.matVec, matMul]
  rw [F.finSum_congr (fun k => (F.finSum_mul_right n (fun i => F.mul (x i) (P i k)) (Q k l)).symm)]
  rw [F.finSum_swap]
  apply F.finSum_congr
  intro i
  rw [F.finSum_congr (fun k => F.mul_assoc (x i) (P i k) (Q k l))]
  rw [F.finSum_mul_left]

theorem matVec_matId (x : Fin n → K) : F.matVec (matId F n) x = x := by
  funext j
  simp only [FieldData.matVec, matId]
  rw [F.finSum_single j (fun i => F.mul (x i) (if i = j then F.one else F.zero))
      (fun i hi => by simp [hi, F.mul_zero])]
  simp [F.mul_one]

/-- Invertible `n × n` matrices over `K`, i.e. `GL_n(K)`. -/
structure GLMat (K : Type u) (F : FieldData K) (n : Nat) where
  mat : Fin n → Fin n → K
  invMat : Fin n → Fin n → K
  mul_inv : matMul (F := F) mat invMat = matId F n
  inv_mul : matMul (F := F) invMat mat = matId F n

theorem GLMat.ext {g1 g2 : GLMat K F n} (h : g1.mat = g2.mat) : g1 = g2 := by
  cases g1 with | mk m1 i1 mi1 im1 =>
  cases g2 with | mk m2 i2 mi2 im2 =>
  simp only at h
  subst h
  have hi : i1 = i2 := by
    funext a b
    have hvec : F.matVec i1 = F.matVec i2 := by
      funext x
      have h1 : F.matVec i1 (F.matVec m1 (F.matVec i2 x)) = F.matVec i2 x := by
        rw [matVec_matMul, mi1, matVec_matId]
      have h2 : F.matVec m1 (F.matVec i2 x) = x := by
        rw [matVec_matMul, im2, matVec_matId]
      rw [h2] at h1
      exact h1
    let ea : Fin n → K := fun k => if k = a then F.one else F.zero
    have he := congrFun (congrFun hvec ea) b
    simp only [FieldData.matVec, ea] at he
    rw [F.finSum_single a _ (fun k hk => by simp [hk, F.zero_mul])] at he
    rw [F.finSum_single a _ (fun k hk => by simp [hk, F.zero_mul])] at he
    simpa [F.one_mul] using he
  subst hi
  rfl

def GLMat.id (F : FieldData K) (n : Nat) : GLMat K F n :=
  ⟨matId F n, matId F n,
   by funext i j; simp only [matMul, matId]
      rw [F.finSum_single i _ (fun k hk => by simp [Ne.symm hk, F.zero_mul])]
      simp [F.one_mul],
   by funext i j; simp only [matMul, matId]
      rw [F.finSum_single i _ (fun k hk => by simp [Ne.symm hk, F.zero_mul])]
      simp [F.one_mul]⟩

theorem matMul_assoc (P Q R : Fin n → Fin n → K) :
    matMul (F := F) (matMul (F := F) P Q) R = matMul (F := F) P (matMul (F := F) Q R) := by
  funext i l
  simp only [matMul]
  rw [F.finSum_congr (fun k => (F.finSum_mul_right n (fun j => F.mul (P i j) (Q j k)) (R k l)).symm)]
  rw [F.finSum_swap]
  apply F.finSum_congr
  intro j
  rw [F.finSum_congr (fun k => F.mul_assoc (P i j) (Q j k) (R k l))]
  rw [F.finSum_mul_left]

theorem matMul_id_left (P : Fin n → Fin n → K) : matMul (F := F) (matId F n) P = P := by
  funext i l
  simp only [matMul, matId]
  rw [F.finSum_single i _ (fun k hk => by simp [Ne.symm hk, F.zero_mul])]
  simp [F.one_mul]

theorem matMul_id_right (P : Fin n → Fin n → K) : matMul (F := F) P (matId F n) = P := by
  funext i l
  simp only [matMul, matId]
  rw [F.finSum_single l _ (fun k hk => by simp [hk, F.mul_zero])]
  simp [F.mul_one]

def GLMat.comp (g1 g2 : GLMat K F n) : GLMat K F n :=
  ⟨matMul (F := F) g1.mat g2.mat,
   matMul (F := F) g2.invMat g1.invMat,
   by rw [matMul_assoc, ← matMul_assoc g2.mat, g2.mul_inv, matMul_id_left, g1.mul_inv],
   by rw [matMul_assoc, ← matMul_assoc g1.invMat, g1.inv_mul, matMul_id_left, g2.inv_mul]⟩

/-- An algebra automorphism of `A : EvoAlg K F n`, represented by its matrix `P` in the natural basis
    (`φ(e_i) = ∑_k P i k • e_k`, i.e., `φ(x) = matVec P x`). -/
structure EvoAut (A : EvoAlg K F n) where
  gl : GLMat K F n
  map_mul : ∀ x y, F.matVec gl.mat (A.mul x y) = A.mul (F.matVec gl.mat x) (F.matVec gl.mat y)

theorem EvoAut.ext {A : EvoAlg K F n} {φ ψ : EvoAut A} (h : φ.gl.mat = ψ.gl.mat) : φ = ψ := by
  cases φ with | mk g1 m1 =>
  cases ψ with | mk g2 m2 =>
  have hg : g1 = g2 := GLMat.ext h
  subst hg
  rfl

def EvoAut.id (A : EvoAlg K F n) : EvoAut A :=
  ⟨GLMat.id F n, fun x y => by
    simp only [GLMat.id]
    rw [matVec_matId, matVec_matId, matVec_matId]⟩

/-- Composition `(φ ∘ ψ)(x) = φ(ψ(x))`, corresponding to matrix product `ψ.gl.mat * φ.gl.mat`. -/
def EvoAut.comp {A : EvoAlg K F n} (φ ψ : EvoAut A) : EvoAut A :=
  ⟨GLMat.comp ψ.gl φ.gl, fun x y => by
    simp only [GLMat.comp]
    rw [← matVec_matMul, ψ.map_mul, φ.map_mul, matVec_matMul, matVec_matMul]⟩

def basisVec (F : FieldData K) (n : Nat) (i : Fin n) : Fin n → K :=
  fun k => if k = i then F.one else F.zero

theorem matVec_basisVec (P : Fin n → Fin n → K) (i : Fin n) :
    F.matVec P (basisVec F n i) = P i := by
  funext l
  simp only [FieldData.matVec, basisVec]
  rw [F.finSum_single i _ (fun k hk => by simp [hk, F.zero_mul])]
  simp [F.one_mul]

theorem mul_basisVec (A : EvoAlg K F n) (i j : Fin n) :
    A.mul (basisVec F n i) (basisVec F n j) = if i = j then A.mat i else fun _ => F.zero := by
  funext l
  simp only [mul, basisVec]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [F.finSum_single i _ (fun k hk => by simp [hk, F.zero_mul])]
    simp [F.one_mul]
  · simp only [hij, ↓reduceIte]
    have h0 : ∀ k : Fin n, F.mul (F.mul (if k = i then F.one else F.zero) (if k = j then F.one else F.zero)) (A.mat k l) = F.zero := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [hij, F.mul_zero, F.zero_mul]
      · simp [hki, F.zero_mul]
    rw [F.finSum_congr h0]
    exact F.finSum_const_zero n

/-- Basis characterization of algebra automorphisms of an evolution algebra. -/
theorem map_mul_of_basis (A : EvoAlg K F n) (P : Fin n → Fin n → K)
    (hdiag : ∀ i l, F.finSum n (fun k => F.mul (A.mat i k) (P k l)) =
                     F.finSum n (fun k => F.mul (F.mul (P i k) (P i k)) (A.mat k l)))
    (hoff : ∀ i j l, i ≠ j → F.finSum n (fun k => F.mul (F.mul (P i k) (P j k)) (A.mat k l)) = F.zero) :
    ∀ x y, F.matVec P (A.mul x y) = A.mul (F.matVec P x) (F.matVec P y) := by
  intro x y
  funext l
  -- LHS = ∑_k (∑_i (x_i y_i) M_{ik}) P_{kl} = ∑_i (x_i y_i) (∑_k M_{ik} P_{kl})
  have hLHS : F.matVec P (A.mul x y) l =
      F.finSum n (fun i => F.mul (F.mul (x i) (y i)) (F.finSum n (fun k => F.mul (A.mat i k) (P k l)))) := by
    simp only [FieldData.matVec, mul]
    rw [F.finSum_congr (fun k => (F.finSum_mul_right n (fun i => F.mul (F.mul (x i) (y i)) (A.mat i k)) (P k l)).symm)]
    rw [F.finSum_swap]
    apply F.finSum_congr
    intro i
    rw [F.finSum_congr (fun k => F.mul_assoc (F.mul (x i) (y i)) (A.mat i k) (P k l))]
    rw [F.finSum_mul_left]
  -- RHS = ∑_k (∑_i x_i P_{ik}) (∑_j y_j P_{jk}) M_{kl}
  --     = ∑_i ∑_j x_i y_j (∑_k P_{ik} P_{jk} M_{kl})
  have hRHS : A.mul (F.matVec P x) (F.matVec P y) l =
      F.finSum n (fun i => F.finSum n (fun j =>
        F.mul (F.mul (x i) (y j)) (F.finSum n (fun k => F.mul (F.mul (P i k) (P j k)) (A.mat k l))))) := by
    simp only [mul, FieldData.matVec]
    have hinner : ∀ k,
        F.mul (F.mul (F.finSum n (fun i => F.mul (x i) (P i k)))
                     (F.finSum n (fun j => F.mul (y j) (P j k)))) (A.mat k l) =
        F.finSum n (fun i => F.finSum n (fun j =>
          F.mul (F.mul (x i) (y j)) (F.mul (F.mul (P i k) (P j k)) (A.mat k l)))) := by
      intro k
      rw [← F.finSum_mul_right n _ (F.finSum n (fun j => F.mul (y j) (P j k)))]
      rw [← F.finSum_mul_right n _ (A.mat k l)]
      apply F.finSum_congr
      intro i
      rw [← F.finSum_mul_left n (F.mul (x i) (P i k))]
      rw [← F.finSum_mul_right n _ (A.mat k l)]
      apply F.finSum_congr
      intro j
      -- (x_i P_{ik}) (y_j P_{jk}) M_{kl} = (x_i y_j) ((P_{ik} P_{jk}) M_{kl})
      rw [F.mul_assoc (F.mul (x i) (P i k)), F.mul_assoc (x i) (P i k),
          F.mul_assoc (y j) (P j k) (A.mat k l),
          ← F.mul_assoc (P i k) (y j) (F.mul (P j k) (A.mat k l)),
          F.mul_comm (P i k) (y j),
          F.mul_assoc (y j) (P i k), ← F.mul_assoc (x i) (y j),
          ← F.mul_assoc (P i k) (P j k)]
    rw [F.finSum_congr hinner, F.finSum_swap]
    apply F.finSum_congr
    intro i
    rw [F.finSum_swap]
    apply F.finSum_congr
    intro j
    rw [F.finSum_mul_left]
  rw [hLHS, hRHS]
  apply F.finSum_congr
  intro i
  rw [F.finSum_single i (fun j => F.mul (F.mul (x i) (y j)) (F.finSum n (fun k => F.mul (F.mul (P i k) (P j k)) (A.mat k l))))
      (fun j hj => by rw [hoff i j l (Ne.symm hj), F.mul_zero])]
  rw [hdiag i l]

/-- **Core Monomiality Theorem**: Every automorphism of a perfect evolution algebra `A`
    acts as a monomial transformation `φ(e_i) = lam i • e_{σ(i)}` of the natural basis,
    satisfying `A.mat i j * lam j = (lam i)^2 * A.mat (σ i) (σ j)`. -/
theorem perfect_aut_monomial {A : EvoAlg K F n} (hperf : A.IsPerfect) (φ : EvoAut A) :
    ∃ (σ : Perm n) (lam : Fin n → K),
      (∀ i, lam i ≠ F.zero) ∧
      (∀ i k, φ.gl.mat i k = if k = σ.toFun i then lam i else F.zero) ∧
      (∀ i j, F.mul (A.mat i j) (lam j) = F.mul (F.mul (lam i) (lam i)) (A.mat (σ.toFun i) (σ.toFun j))) := by
  -- Step 1: For i ≠ j, P i k * P j k = 0 for all k
  have hcol_disj : ∀ i j k, i ≠ j → F.mul (φ.gl.mat i k) (φ.gl.mat j k) = F.zero := by
    intro i j k hij
    have hm := φ.map_mul (basisVec F n i) (basisVec F n j)
    rw [mul_basisVec, ite_eq_right (fun h => absurd h hij), F.matVec_zero, matVec_basisVec, matVec_basisVec] at hm
    have hker := (F.matVec_inj_iff_ker_trivial A.mat).mp hperf.1
    have hprod : F.matVec A.mat (fun r => F.mul (φ.gl.mat i r) (φ.gl.mat j r)) = fun _ => F.zero := by
      funext l
      have hml := congrFun hm.symm l
      simpa [FieldData.matVec, mul] using hml
    exact congrFun (hker _ hprod) k
  -- Step 2: Every row i has at least one nonzero entry (since P is invertible)
  have hrow_ne : ∀ i : Fin n, ∃ k : Fin n, φ.gl.mat i k ≠ F.zero := by
    intro i
    apply Classical.byContradiction
    intro hall
    have h0 : ∀ k, φ.gl.mat i k = F.zero := fun k =>
      Classical.byContradiction (fun hk => hall ⟨k, hk⟩)
    have hid := congrFun (congrFun φ.gl.mul_inv i) i
    simp only [matMul, matId, ↓reduceIte] at hid
    rw [F.finSum_congr (fun k => by rw [h0 k, F.zero_mul]), F.finSum_const_zero] at hid
    exact F.one_ne_zero hid.symm
  -- Step 3: Every column k has at least one nonzero entry (since P is invertible)
  have hcol_ne : ∀ k : Fin n, ∃ i : Fin n, φ.gl.mat i k ≠ F.zero := by
    intro k
    apply Classical.byContradiction
    intro hall
    have h0 : ∀ i, φ.gl.mat i k = F.zero := fun i =>
      Classical.byContradiction (fun hi => hall ⟨i, hi⟩)
    have hid := congrFun (congrFun φ.gl.inv_mul k) k
    simp only [matMul, matId, ↓reduceIte] at hid
    rw [F.finSum_congr (fun i => by rw [h0 i, F.mul_zero]), F.finSum_const_zero] at hid
    exact F.one_ne_zero hid.symm
  -- Step 4: Every column k has a UNIQUE nonzero row τ(k)
  let τ : Fin n → Fin n := fun k => Classical.choose (hcol_ne k)
  have hτ_ne : ∀ k, φ.gl.mat (τ k) k ≠ F.zero := fun k => Classical.choose_spec (hcol_ne k)
  have hτ_uniq : ∀ i k, φ.gl.mat i k ≠ F.zero → i = τ k := by
    intro i k hik
    apply Classical.byContradiction
    intro hne
    have h0 := hcol_disj i (τ k) k hne
    rcases (F.mul_eq_zero_iff _ _).mp h0 with h1 | h2
    · exact hik h1
    · exact hτ_ne k h2
  -- Step 5: τ is surjective (every row i has some k with P i k ≠ 0, hence τ k = i)
  have hτ_surj : Function.Surjective τ := by
    intro i
    obtain ⟨k, hk⟩ := hrow_ne i
    exact ⟨k, (hτ_uniq i k hk).symm⟩
  -- Step 6: A surjective map Fin n → Fin n is injective (Wait: use inverse matrix! Even easier!)
  -- Wait: if τ k1 = τ k2 = i, could a row i have TWO nonzero entries k1 ≠ k2?
  -- No! Because then the number of columns with τ k = i is ≥ 2, while τ is surjective on Fin n.
  -- Let's prove: any surjective map f : Fin n → Fin n is injective!
  have hsurj_inj : ∀ {m : Nat} (f : Fin m → Fin m), Function.Surjective f → Function.Injective f := by
    intro m
    induction m with
    | zero => intro f _ a; exact Fin.elim0 a
    | succ m ih =>
      intro f hf a b hab
      -- If f a = f b with a ≠ b, remove a and map Fin m → Fin m surjectively to Fin (m + 1) \ {f a} — wait:
      -- Easier: remove f a from codomain and a from domain? No, if a ≠ b and f a = f b, then
      -- f restricted to Fin (m+1) \ {a} is STILL surjective onto Fin (m+1)!
      -- Wait: even simpler: prove ∀ m (g : Fin m → Fin (m + 1)), ¬ Function.Surjective g!
      have hnot_surj_lt : ∀ (r : Nat) (g : Fin r → Fin (r + 1)), ¬ Function.Surjective g := by
        intro r
        induction r with
        | zero =>
          intro g hg
          obtain ⟨x, _⟩ := hg ⟨0, by omega⟩
          exact Fin.elim0 x
        | succ r ihr =>
          intro g hg
          obtain ⟨k, hk⟩ := hg (Fin.last (r + 1))
          let g' : Fin r → Fin (r + 1) := fun i =>
            if h : (g (succAbove k i)).val < r + 1 then ⟨(g (succAbove k i)).val, h⟩
            else ⟨0, by omega⟩
          apply ihr g'
          intro y
          obtain ⟨x, hx⟩ := hg y.castSucc
          have hxne : x ≠ k := by
            intro hxk; subst hxk
            have := hk.symm.trans hx
            exact (finCastSucc_ne_last y) this.symm
          obtain ⟨i, hi⟩ := exists_succAbove_eq hxne
          refine ⟨i, Fin.ext ?_⟩
          have hval : (g (succAbove k i)).val = y.val := by
            rw [hi]; simpa [Fin.castSucc] using congrArg Fin.val hx
          have hlt : (g (succAbove k i)).val < r + 1 := by omega
          simp only [g']
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          exact hval
      apply Classical.byContradiction
      intro hne
      let g : Fin m → Fin (m + 1) := fun i => f (succAbove a i)
      apply hnot_surj_lt m g
      intro y
      obtain ⟨x, hx⟩ := hf y
      by_cases hxa : x = a
      · subst hxa
        obtain ⟨i, hi⟩ := exists_succAbove_eq (Ne.symm hne)
        exact ⟨i, by simp only [g, hi]; exact hab.symm.trans hx⟩
      · obtain ⟨i, hi⟩ := exists_succAbove_eq hxa
        exact ⟨i, by simp only [g, hi]; exact hx⟩
  have hτ_inj : Function.Injective τ := hsurj_inj τ hτ_surj
  -- Define σ = τ⁻¹
  let σFun : Fin n → Fin n := fun i => Classical.choose (hτ_surj i)
  have hσ_right : ∀ i, τ (σFun i) = i := fun i => Classical.choose_spec (hτ_surj i)
  have hσ_left : ∀ k, σFun (τ k) = k := fun k => hτ_inj (hσ_right (τ k))
  let σ : Perm n := ⟨σFun, τ, hσ_right, hσ_left⟩
  let lam : Fin n → K := fun i => φ.gl.mat i (σ.toFun i)
  have hlam_ne : ∀ i, lam i ≠ F.zero := by
    intro i
    have h1 := hτ_ne (σ.toFun i)
    rw [hσ_right i] at h1
    exact h1
  have hP_eq : ∀ i k, φ.gl.mat i k = if k = σ.toFun i then lam i else F.zero := by
    intro i k
    by_cases hk : k = σ.toFun i
    · subst hk; simp [lam]
    · simp only [hk, ↓reduceIte]
      apply Classical.byContradiction
      intro hne
      have hi := hτ_uniq i k hne
      have hk' : k = σ.toFun i := by rw [hi]; exact (hσ_left k).symm
      exact hk hk'
  refine ⟨σ, lam, hlam_ne, hP_eq, ?_⟩
  -- Step 7: Equate φ(e_i^2) = φ(e_i)^2 at coordinate σ(j)
  intro i j
  have hm := φ.map_mul (basisVec F n i) (basisVec F n i)
  rw [mul_basisVec, matVec_basisVec] at hm
  simp only [↓reduceIte] at hm
  have hml := congrFun hm (σ.toFun j)
  simp only [FieldData.matVec, mul] at hml
  -- Simplify LHS: ∑_k M_{ik} P_{k, σ(j)} = M_{ij} * lam j
  have hLHS : F.finSum n (fun k => F.mul (A.mat i k) (φ.gl.mat k (σ.toFun j))) =
      F.mul (A.mat i j) (lam j) := by
    rw [F.finSum_single j _ (fun k hk => by
      rw [hP_eq k (σ.toFun j)]
      have hne : σ.toFun j ≠ σ.toFun k := fun heq => hk (σ.bijective.1 heq).symm
      simp [hne, F.mul_zero])]
  -- Simplify RHS: ∑_k (P_{ik} * P_{ik}) * M_{k, σ(j)} = (lam i * lam i) * M_{σ(i), σ(j)}
  have hRHS : F.finSum n (fun k => F.mul (F.mul (φ.gl.mat i k) (φ.gl.mat i k)) (A.mat k (σ.toFun j))) =
      F.mul (F.mul (lam i) (lam i)) (A.mat (σ.toFun i) (σ.toFun j)) := by
    rw [F.finSum_single (σ.toFun i) _ (fun k hk => by
      rw [hP_eq i k]
      simp [hk, F.zero_mul])]
  rw [hLHS, hRHS] at hml
  exact hml

/-- Construct an automorphism of `A` from a permutation `σ` and nonzero scalars `lam` satisfying
    the monomial equations. -/
def monomialAut {A : EvoAlg K F n} (σ : Perm n) (lam : Fin n → K)
    (hlam : ∀ i, lam i ≠ F.zero)
    (heq : ∀ i j, F.mul (A.mat i j) (lam j) = F.mul (F.mul (lam i) (lam i)) (A.mat (σ.toFun i) (σ.toFun j))) :
    EvoAut A := by
  let P : Fin n → Fin n → K := fun i k => if k = σ.toFun i then lam i else F.zero
  let Q : Fin n → Fin n → K := fun k j => if j = σ.invFun k then F.inv (lam (σ.invFun k)) else F.zero
  have hPQ : matMul (F := F) P Q = matId F n := by
    funext i j
    simp only [matMul, matId, P, Q]
    rw [F.finSum_single (σ.toFun i) _ (fun k hk => by simp [hk, F.zero_mul])]
    simp only [↓reduceIte, σ.left_inv]
    by_cases hij : i = j
    · subst hij; simp [F.mul_inv (lam i) (hlam i)]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, F.mul_zero]
  have hQP : matMul (F := F) Q P = matId F n := by
    funext k l
    simp only [matMul, matId, P, Q]
    rw [F.finSum_single (σ.invFun k) _ (fun j hj => by simp [hj, F.zero_mul])]
    simp only [↓reduceIte, σ.right_inv]
    by_cases hkl : k = l
    · subst hkl; simp [F.inv_mul (lam (σ.invFun k)) (hlam (σ.invFun k))]
    · have hlk : l ≠ k := Ne.symm hkl
      simp [hkl, hlk, F.mul_zero]
  refine ⟨⟨P, Q, hPQ, hQP⟩, map_mul_of_basis A P ?_ ?_⟩
  · intro i l
    -- LHS = ∑_k M_{ik} P_{kl} = M_{i, σ⁻¹ l} * lam (σ⁻¹ l)
    rw [F.finSum_single (σ.invFun l) _ (fun k hk => by
      simp only [P]
      have hne : l ≠ σ.toFun k := by
        intro heq; apply hk; rw [heq, σ.left_inv]
      simp [hne, F.mul_zero])]
    simp only [P, σ.right_inv, ↓reduceIte]
    -- RHS = ∑_k (P_{ik} P_{ik}) M_{kl} = (lam i)^2 * M_{σ(i), l}
    rw [F.finSum_single (σ.toFun i) _ (fun k hk => by simp [hk, F.zero_mul])]
    simp only [↓reduceIte]
    have h := heq i (σ.invFun l)
    rw [σ.right_inv] at h
    exact h
  · intro i j l hij
    have h0 : ∀ k : Fin n, F.mul (F.mul (P i k) (P j k)) (A.mat k l) = F.zero := by
      intro k
      simp only [P]
      by_cases h1 : k = σ.toFun i
      · subst h1
        have h2 : σ.toFun i ≠ σ.toFun j := fun heq => hij (σ.bijective.1 heq)
        simp [h2, F.mul_zero, F.zero_mul]
      · simp [h1, F.zero_mul]
    rw [F.finSum_congr h0]
    exact F.finSum_const_zero n

/-- Diagonal automorphisms of `A`: tuples `lam : Fin n → K` with `lam i ≠ 0` and
    `A.mat i j ≠ 0 → (lam i)^2 = lam j`. -/
structure DiagAut (A : EvoAlg K F n) where
  lam : Fin n → K
  ne_zero : ∀ i, lam i ≠ F.zero
  compat : ∀ i j, A.mat i j ≠ F.zero → F.mul (lam i) (lam i) = lam j

theorem DiagAut.ext {A : EvoAlg K F n} {d1 d2 : DiagAut A} (h : ∀ i, d1.lam i = d2.lam i) : d1 = d2 := by
  cases d1; cases d2; simp only [DiagAut.mk.injEq]; exact funext h

end EvoAlg

/-! ## Section 3: Digraphs, Simple Graphs, and Sharp Upper Bounds (Theorems 1, 2, 3, 5) -/

structure LooplessDigraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ i, adj i i = false

structure SimpleGraph (n : Nat) extends LooplessDigraph n where
  symm : ∀ i j, adj i j = adj j i

structure DigraphAut {n : Nat} (D : LooplessDigraph n) where
  perm : Perm n
  preserves : ∀ i j, D.adj (perm.toFun i) (perm.toFun j) = D.adj i j

namespace DigraphAut

theorem ext {n : Nat} {D : LooplessDigraph n} {a b : DigraphAut D}
    (h : ∀ i, a.perm.toFun i = b.perm.toFun i) : a = b := by
  cases a; cases b; simp only [DigraphAut.mk.injEq]; exact Perm.ext h

def id {n : Nat} (D : LooplessDigraph n) : DigraphAut D :=
  ⟨Perm.id n, fun _ _ => rfl⟩

def comp {n : Nat} {D : LooplessDigraph n} (a b : DigraphAut D) : DigraphAut D :=
  ⟨Perm.comp a.perm b.perm, fun i j => by
    simp only [Perm.comp]
    rw [a.preserves, b.preserves]⟩

end DigraphAut

/-- Adjacency matrix of a digraph over a field `K`. -/
def digraphAdjMat {K : Type u} (F : FieldData K) {n : Nat} (D : LooplessDigraph n) :
    Fin n → Fin n → K :=
  fun i j => if D.adj i j then F.one else F.zero

/-- The shifted digraph evolution algebra `A(D, c)` with `e_i^2 = c • e_i + ∑_{i→j} e_j`. -/
def shiftedDigraphEvo {K : Type u} (F : FieldData K) {n : Nat} (D : LooplessDigraph n) (c : K) :
    EvoAlg K F n :=
  ⟨F.shiftMat c (digraphAdjMat F D)⟩

/-- **Theorem 1 (Sharp Upper Bound for Large Fields, halving the survey's 2m bound)**:
    For any loopless digraph `D` on `n` vertices and any field `K` containing `n + 1` pairwise
    distinct nonzero elements (`|K| ≥ n + 2`, in particular any infinite field), there exists
    `c ∈ Kˣ` such that the `n`-dimensional evolution `K`-algebra `A(D, c)` is perfect and
    `Aut_K(A(D, c)) ≅ Aut(D)`. -/
theorem large_field_digraph_realization {K : Type u} (F : FieldData K) {n : Nat}
    (D : LooplessDigraph n) (cs : Fin (n + 1) → K)
    (hcs_ne : ∀ k, cs k ≠ F.zero) (hcs_inj : Function.Injective cs) :
    ∃ (c : K), c ≠ F.zero ∧
      (shiftedDigraphEvo F D c).IsPerfect ∧
      Nonempty (GroupIso (DigraphAut D) (EvoAlg.EvoAut (shiftedDigraphEvo F D c))
        DigraphAut.comp EvoAlg.EvoAut.comp) := by
  obtain ⟨k, hbij⟩ := F.exists_invertible_shift (digraphAdjMat F D) cs hcs_inj
  let c := cs k
  have hc : c ≠ F.zero := hcs_ne k
  let A := shiftedDigraphEvo F D c
  have hperf : A.IsPerfect := hbij
  refine ⟨c, hc, hperf, ⟨?_⟩⟩
  -- Forward map: DigraphAut D → EvoAut A
  have toFun_compat : ∀ (g : DigraphAut D) (i j : Fin n),
      F.mul (A.mat i j) F.one = F.mul (F.mul F.one F.one) (A.mat (g.perm.toFun i) (g.perm.toFun j)) := by
    intro g i j
    rw [F.mul_one, F.one_mul, F.one_mul]
    simp only [A, shiftedDigraphEvo, FieldData.shiftMat, digraphAdjMat]
    by_cases hij : i = j
    · subst hij
      simp [D.loopless]
    · have hne : g.perm.toFun i ≠ g.perm.toFun j := fun heq => hij (g.perm.bijective.1 heq)
      simp only [hij, hne, ↓reduceIte, g.preserves i j]
  let toFun : DigraphAut D → EvoAlg.EvoAut A := fun g =>
    EvoAlg.monomialAut g.perm (fun _ => F.one) (fun _ => F.one_ne_zero) (toFun_compat g)
  -- Inverse map: EvoAut A → DigraphAut D using perfect_aut_monomial
  have hmon : ∀ (φ : EvoAlg.EvoAut A), ∃ (g : DigraphAut D), toFun g = φ := by
    intro φ
    obtain ⟨σ, lam, hlam_ne, hP, hcompat⟩ := EvoAlg.perfect_aut_monomial hperf φ
    -- Diagonal entries force lam i = 1
    have hlam_one : ∀ i : Fin n, lam i = F.one := by
      intro i
      have hi := hcompat i i
      simp only [A, shiftedDigraphEvo, FieldData.shiftMat, digraphAdjMat, ↓reduceIte,
                 D.loopless, Bool.false_eq_true, F.add_zero] at hi
      have h1 : F.mul c (lam i) = F.mul c (F.mul (lam i) (lam i)) := by
        rw [F.mul_comm c (F.mul (lam i) (lam i))]; exact hi
      have h2 := F.mul_left_cancel hc h1
      exact F.sq_eq_self_imp (hlam_ne i) h2.symm
    -- Off-diagonal entries force σ ∈ DigraphAut D
    have hpres : ∀ i j, D.adj (σ.toFun i) (σ.toFun j) = D.adj i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [D.loopless, D.loopless]
      · have hne : σ.toFun i ≠ σ.toFun j := fun heq => hij (σ.bijective.1 heq)
        have hij_eq := hcompat i j
        rw [hlam_one i, hlam_one j, F.mul_one, F.one_mul, F.one_mul] at hij_eq
        simp only [A, shiftedDigraphEvo, FieldData.shiftMat, digraphAdjMat, hij, hne, ↓reduceIte] at hij_eq
        cases h1 : D.adj i j <;> cases h2 : D.adj (σ.toFun i) (σ.toFun j)
        · rfl
        · rw [h1, h2] at hij_eq; simp at hij_eq; exact absurd hij_eq.symm F.one_ne_zero
        · rw [h1, h2] at hij_eq; simp at hij_eq; exact absurd hij_eq F.one_ne_zero
        · rfl
    refine ⟨⟨σ, hpres⟩, ?_⟩
    apply EvoAlg.EvoAut.ext
    funext i r
    rw [hP i r, hlam_one i]
    rfl
  let invFun : EvoAlg.EvoAut A → DigraphAut D := fun φ => Classical.choose (hmon φ)
  have hright : ∀ φ, toFun (invFun φ) = φ := fun φ => Classical.choose_spec (hmon φ)
  have htoFun_inj : Function.Injective toFun := by
    intro g1 g2 heq
    apply DigraphAut.ext
    intro i
    have hmat := congrFun (congrFun (congrArg (fun φ => φ.gl.mat) heq) i) (g1.perm.toFun i)
    simp only [toFun, EvoAlg.monomialAut, ↓reduceIte] at hmat
    apply Classical.byContradiction
    intro hne
    simp only [hne, ↓reduceIte] at hmat
    exact F.one_ne_zero hmat
  have hleft : ∀ g, invFun (toFun g) = g := fun g => htoFun_inj (hright (toFun g))
  -- Check map_mul: toFun (comp g1 g2) = EvoAut.comp (toFun g1) (toFun g2)
  have hmap_mul : ∀ g1 g2, toFun (DigraphAut.comp g1 g2) = EvoAlg.EvoAut.comp (toFun g1) (toFun g2) := by
    intro g1 g2
    apply EvoAlg.EvoAut.ext
    funext i l
    simp only [toFun, DigraphAut.comp, EvoAlg.EvoAut.comp, EvoAlg.GLMat.comp,
               EvoAlg.monomialAut, EvoAlg.matMul, Perm.comp]
    rw [F.finSum_single (g2.perm.toFun i) _ (fun r hr => by simp [hr, F.zero_mul])]
    simp [F.one_mul]
  exact ⟨toFun, invFun, hleft, hright, hmap_mul⟩

/-- Helper encoding `Fin n ⊕ Fin n` into `Fin (n + n)`. -/
def inlFin {n : Nat} (i : Fin n) : Fin (n + n) := ⟨i.val, by omega⟩
def inrFin {n : Nat} (i : Fin n) : Fin (n + n) := ⟨n + i.val, by omega⟩

/-- The `2n`-dimensional doubled digraph evolution algebra `A_double(D)` over ANY field `K`:
    `e_i^2 = e_i + ∑_{i→j} e_j + e'_i`, `(e'_i)^2 = e_i`. -/
def doubleDigraphEvo {K : Type u} (F : FieldData K) {n : Nat} (D : LooplessDigraph n) :
    EvoAlg K F (n + n) :=
  ⟨fun u v =>
    if hu : u.val < n then
      if hv : v.val < n then
        if u.val = v.val then F.one
        else if D.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ then F.one else F.zero
      else
        if v.val = n + u.val then F.one else F.zero
    else
      if _hv : v.val < n then
        if u.val = n + v.val then F.one else F.zero
      else F.zero⟩

/-- **Theorem 2 (Universal 2m Upper Bound over ALL Fields, without Strong Connectivity)**:
    For ANY field `K` (including `F_2`) and ANY loopless digraph `D` on `n` vertices,
    the `2n`-dimensional evolution `K`-algebra `doubleDigraphEvo F D` is perfect and
    `Aut_K(doubleDigraphEvo F D) ≅ Aut(D)`. -/
theorem all_fields_double_digraph_realization {K : Type u} (F : FieldData K) {n : Nat}
    (D : LooplessDigraph n) :
    (doubleDigraphEvo F D).IsPerfect ∧
    Nonempty (GroupIso (DigraphAut D) (EvoAlg.EvoAut (doubleDigraphEvo F D))
      DigraphAut.comp EvoAlg.EvoAut.comp) := by
  let A := doubleDigraphEvo F D
  -- Step 1: Perfectness (injectivity of matVec A.mat suffices by matVec_surj_of_inj!)
  have hperf_inj : Function.Injective (F.matVec A.mat) := by
    rw [F.matVec_inj_iff_ker_trivial]
    intro x hx
    -- First show x (inlFin i) = 0 by evaluating matVec at inrFin i
    have hx_left : ∀ i : Fin n, x (inlFin i) = F.zero := by
      intro i
      have h0 := congrFun hx (inrFin i)
      simp only [FieldData.matVec] at h0
      rw [F.finSum_single (inlFin i) _ (fun u hu => by
        have hmat : A.mat u (inrFin i) = F.zero := by
          simp only [A, doubleDigraphEvo, inrFin]
          by_cases hlt : u.val < n
          · rw [dite_eq_left_of_eq_true (eq_true hlt)]
            have hnot : ¬ (n + i.val < n) := by omega
            rw [dite_eq_right_of_eq_false (eq_false hnot)]
            have hne : i.val ≠ u.val := by
              intro heq; apply hu; apply Fin.ext; simp [inlFin]; omega
            simp [hne]
          · rw [dite_eq_right_of_eq_false (eq_false hlt)]
            have hnot : ¬ (n + i.val < n) := by omega
            rw [dite_eq_right_of_eq_false (eq_false hnot)]
        rw [hmat, F.mul_zero])] at h0
      have hmat1 : A.mat (inlFin i) (inrFin i) = F.one := by
        simp only [A, doubleDigraphEvo, inlFin, inrFin]
        rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
        have hnot : ¬ (n + i.val < n) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        simp
      rw [hmat1, F.mul_one] at h0
      exact h0
    -- Next show x (inrFin i) = 0 by evaluating matVec at inlFin i
    have hx_right : ∀ i : Fin n, x (inrFin i) = F.zero := by
      intro i
      have h0 := congrFun hx (inlFin i)
      simp only [FieldData.matVec] at h0
      rw [F.finSum_single (inrFin i) _ (fun u hu => by
        by_cases hlt : u.val < n
        · have hu_eq : u = inlFin ⟨u.val, hlt⟩ := Fin.ext rfl
          rw [hu_eq, hx_left, F.zero_mul]
        · have hmat : A.mat u (inlFin i) = F.zero := by
            simp only [A, doubleDigraphEvo, inlFin]
            rw [dite_eq_right_of_eq_false (eq_false hlt)]
            rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
            have hne : u.val ≠ n + i.val := by
              intro heq; apply hu; apply Fin.ext; simp [inrFin]; omega
            simp [hne]
          rw [hmat, F.mul_zero])] at h0
      have hmat1 : A.mat (inrFin i) (inlFin i) = F.one := by
        simp only [A, doubleDigraphEvo, inlFin, inrFin]
        have hnot : ¬ (n + i.val < n) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
        simp
      rw [hmat1, F.mul_one] at h0
      exact h0
    funext u
    by_cases hlt : u.val < n
    · exact hx_left ⟨u.val, hlt⟩
    · have hu_eq : u = inrFin ⟨u.val - n, by omega⟩ := by
        apply Fin.ext; simp [inrFin]; omega
      rw [hu_eq]
      exact hx_right ⟨u.val - n, by omega⟩
  have hperf : A.IsPerfect := ⟨hperf_inj, F.matVec_surj_of_inj A.mat hperf_inj⟩
  refine ⟨hperf, ⟨?_⟩⟩
  -- Helper: lift a Perm n to Perm (n + n) acting identically on both halves
  let liftPerm : Perm n → Perm (n + n) := fun σ =>
    ⟨fun u => if h : u.val < n then inlFin (σ.toFun ⟨u.val, h⟩) else inrFin (σ.toFun ⟨u.val - n, by omega⟩),
     fun u => if h : u.val < n then inlFin (σ.invFun ⟨u.val, h⟩) else inrFin (σ.invFun ⟨u.val - n, by omega⟩),
     fun u => by
       by_cases h : u.val < n
       · rw [dite_eq_left_of_eq_true (eq_true h)]
         have h2 : (inlFin (σ.toFun ⟨u.val, h⟩)).val < n := (σ.toFun ⟨u.val, h⟩).isLt
         rw [dite_eq_left_of_eq_true (eq_true h2)]
         apply Fin.ext; simp [inlFin, σ.left_inv]
       · rw [dite_eq_right_of_eq_false (eq_false h)]
         have h2 : ¬ (inrFin (σ.toFun ⟨u.val - n, by omega⟩)).val < n := by simp [inrFin]
         rw [dite_eq_right_of_eq_false (eq_false h2)]
         apply Fin.ext
         have hsub : n + (σ.toFun ⟨u.val - n, by omega⟩).val - n = (σ.toFun ⟨u.val - n, by omega⟩).val := by omega
         have hfin : (⟨(inrFin (σ.toFun ⟨u.val - n, by omega⟩)).val - n, by simp [inrFin]⟩ : Fin n) =
             σ.toFun ⟨u.val - n, by omega⟩ := Fin.ext hsub
         rw [hfin, σ.left_inv]
         simp [inrFin]; omega,
     fun u => by
       by_cases h : u.val < n
       · rw [dite_eq_left_of_eq_true (eq_true h)]
         have h2 : (inlFin (σ.invFun ⟨u.val, h⟩)).val < n := (σ.invFun ⟨u.val, h⟩).isLt
         rw [dite_eq_left_of_eq_true (eq_true h2)]
         apply Fin.ext; simp [inlFin, σ.right_inv]
       · rw [dite_eq_right_of_eq_false (eq_false h)]
         have h2 : ¬ (inrFin (σ.invFun ⟨u.val - n, by omega⟩)).val < n := by simp [inrFin]
         rw [dite_eq_right_of_eq_false (eq_false h2)]
         apply Fin.ext
         have hsub : n + (σ.invFun ⟨u.val - n, by omega⟩).val - n = (σ.invFun ⟨u.val - n, by omega⟩).val := by omega
         have hfin : (⟨(inrFin (σ.invFun ⟨u.val - n, by omega⟩)).val - n, by simp [inrFin]⟩ : Fin n) =
             σ.invFun ⟨u.val - n, by omega⟩ := Fin.ext hsub
         rw [hfin, σ.right_inv]
         simp [inrFin]; omega⟩
  have toFun_compat : ∀ (g : DigraphAut D) (u v : Fin (n + n)),
      F.mul (A.mat u v) F.one =
      F.mul (F.mul F.one F.one) (A.mat ((liftPerm g.perm).toFun u) ((liftPerm g.perm).toFun v)) := by
    intro g u v
    rw [F.mul_one, F.one_mul, F.one_mul]
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · have hlu : (liftPerm g.perm).toFun u = inlFin (g.perm.toFun ⟨u.val, hu⟩) := by
        simp only [liftPerm]; rw [dite_eq_left_of_eq_true (eq_true hu)]
      have hlv : (liftPerm g.perm).toFun v = inlFin (g.perm.toFun ⟨v.val, hv⟩) := by
        simp only [liftPerm]; rw [dite_eq_left_of_eq_true (eq_true hv)]
      rw [hlu, hlv]
      simp only [A, doubleDigraphEvo]
      rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
      have hu' : (inlFin (g.perm.toFun ⟨u.val, hu⟩)).val < n := (g.perm.toFun ⟨u.val, hu⟩).isLt
      have hv' : (inlFin (g.perm.toFun ⟨v.val, hv⟩)).val < n := (g.perm.toFun ⟨v.val, hv⟩).isLt
      rw [dite_eq_left_of_eq_true (eq_true hu'), dite_eq_left_of_eq_true (eq_true hv')]
      simp only [inlFin]
      by_cases huv : u.val = v.val
      · simp [huv]
      · have hne : (g.perm.toFun ⟨u.val, hu⟩).val ≠ (g.perm.toFun ⟨v.val, hv⟩).val := by
          intro h; apply huv
          have h1 : (⟨u.val, hu⟩ : Fin n) = ⟨v.val, hv⟩ := g.perm.bijective.1 (Fin.ext h)
          simpa using congrArg Fin.val h1
        simp only [huv, hne, ↓reduceIte, g.preserves]
    · have hlu : (liftPerm g.perm).toFun u = inlFin (g.perm.toFun ⟨u.val, hu⟩) := by
        simp only [liftPerm]; rw [dite_eq_left_of_eq_true (eq_true hu)]
      have hlv : (liftPerm g.perm).toFun v = inrFin (g.perm.toFun ⟨v.val - n, by omega⟩) := by
        simp only [liftPerm]; rw [dite_eq_right_of_eq_false (eq_false hv)]
      rw [hlu, hlv]
      simp only [A, doubleDigraphEvo]
      rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)]
      have hu' : (inlFin (g.perm.toFun ⟨u.val, hu⟩)).val < n := (g.perm.toFun ⟨u.val, hu⟩).isLt
      have hv' : ¬ (inrFin (g.perm.toFun ⟨v.val - n, by omega⟩)).val < n := by simp [inrFin]
      rw [dite_eq_left_of_eq_true (eq_true hu'), dite_eq_right_of_eq_false (eq_false hv')]
      simp only [inlFin, inrFin]
      by_cases heq : v.val = n + u.val
      · have hfin : (⟨v.val - n, by omega⟩ : Fin n) = ⟨u.val, hu⟩ := Fin.ext (by simp; omega)
        rw [hfin]; simp [heq]
      · have hne : (g.perm.toFun ⟨v.val - n, by omega⟩).val ≠ (g.perm.toFun ⟨u.val, hu⟩).val := by
          intro h; apply heq
          have h1 : (⟨v.val - n, by omega⟩ : Fin n) = ⟨u.val, hu⟩ := g.perm.bijective.1 (Fin.ext h)
          have h2 := congrArg Fin.val h1; simp at h2; omega
        simp [heq, hne]
    · have hlu : (liftPerm g.perm).toFun u = inrFin (g.perm.toFun ⟨u.val - n, by omega⟩) := by
        simp only [liftPerm]; rw [dite_eq_right_of_eq_false (eq_false hu)]
      have hlv : (liftPerm g.perm).toFun v = inlFin (g.perm.toFun ⟨v.val, hv⟩) := by
        simp only [liftPerm]; rw [dite_eq_left_of_eq_true (eq_true hv)]
      rw [hlu, hlv]
      simp only [A, doubleDigraphEvo]
      rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)]
      have hu' : ¬ (inrFin (g.perm.toFun ⟨u.val - n, by omega⟩)).val < n := by simp [inrFin]
      have hv' : (inlFin (g.perm.toFun ⟨v.val, hv⟩)).val < n := (g.perm.toFun ⟨v.val, hv⟩).isLt
      rw [dite_eq_right_of_eq_false (eq_false hu'), dite_eq_left_of_eq_true (eq_true hv')]
      simp only [inlFin, inrFin]
      by_cases heq : u.val = n + v.val
      · have hfin : (⟨u.val - n, by omega⟩ : Fin n) = ⟨v.val, hv⟩ := Fin.ext (by simp; omega)
        rw [hfin]; simp [heq]
      · have hne : (g.perm.toFun ⟨u.val - n, by omega⟩).val ≠ (g.perm.toFun ⟨v.val, hv⟩).val := by
          intro h; apply heq
          have h1 : (⟨u.val - n, by omega⟩ : Fin n) = ⟨v.val, hv⟩ := g.perm.bijective.1 (Fin.ext h)
          have h2 := congrArg Fin.val h1; simp at h2; omega
        simp [heq, hne]
    · have hlu : (liftPerm g.perm).toFun u = inrFin (g.perm.toFun ⟨u.val - n, by omega⟩) := by
        simp only [liftPerm]; rw [dite_eq_right_of_eq_false (eq_false hu)]
      have hlv : (liftPerm g.perm).toFun v = inrFin (g.perm.toFun ⟨v.val - n, by omega⟩) := by
        simp only [liftPerm]; rw [dite_eq_right_of_eq_false (eq_false hv)]
      rw [hlu, hlv]
      simp only [A, doubleDigraphEvo]
      rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
      have hu' : ¬ (inrFin (g.perm.toFun ⟨u.val - n, by omega⟩)).val < n := by simp [inrFin]
      have hv' : ¬ (inrFin (g.perm.toFun ⟨v.val - n, by omega⟩)).val < n := by simp [inrFin]
      rw [dite_eq_right_of_eq_false (eq_false hu'), dite_eq_right_of_eq_false (eq_false hv')]
  let toFun : DigraphAut D → EvoAlg.EvoAut A := fun g =>
    EvoAlg.monomialAut (liftPerm g.perm) (fun _ => F.one) (fun _ => F.one_ne_zero) (toFun_compat g)
  -- Surjectivity of toFun via perfect_aut_monomial
  have hmon : ∀ (φ : EvoAlg.EvoAut A), ∃ (g : DigraphAut D), toFun g = φ := by
    intro φ
    obtain ⟨σ, lam, hlam_ne, hP, hcompat⟩ := EvoAlg.perfect_aut_monomial hperf φ
    -- Diagonal entry A.mat u u is 1 iff u.val < n, else 0
    have hdiag_val : ∀ u : Fin (n + n), A.mat u u = if u.val < n then F.one else F.zero := by
      intro u
      simp only [A, doubleDigraphEvo]
      by_cases h : u.val < n
      · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
        simp [h]
      · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
        simp [h]
    -- Hence σ preserves {< n} and {≥ n}
    have hσ_half : ∀ u : Fin (n + n), (σ.toFun u).val < n ↔ u.val < n := by
      intro u
      have hu := hcompat u u
      rw [hdiag_val u, hdiag_val (σ.toFun u)] at hu
      constructor
      · intro hσu
        by_cases h : u.val < n
        · exact h
        · simp only [h, hσu, ↓reduceIte, F.zero_mul, F.mul_one] at hu
          rcases (F.mul_eq_zero_iff _ _).mp hu.symm with h0 | h0 <;> exact absurd h0 (hlam_ne u)
      · intro hu_lt
        by_cases hσu : (σ.toFun u).val < n
        · exact hσu
        · simp only [hu_lt, hσu, ↓reduceIte, F.one_mul, F.mul_zero] at hu
          exact absurd hu (hlam_ne u)
    -- Extract σ1 : Perm n from the first half
    have hσinv_half : ∀ u : Fin (n + n), (σ.invFun u).val < n ↔ u.val < n := by
      intro u
      have h := hσ_half (σ.invFun u)
      rw [σ.right_inv] at h
      exact h.symm
    let σ1 : Perm n :=
      ⟨fun i => ⟨(σ.toFun (inlFin i)).val, (hσ_half (inlFin i)).mpr i.isLt⟩,
       fun i => ⟨(σ.invFun (inlFin i)).val, (hσinv_half (inlFin i)).mpr i.isLt⟩,
       fun i => by
         apply Fin.ext
         simp only [σ.left_inv, inlFin],
       fun i => by
         apply Fin.ext
         simp only [σ.right_inv, inlFin]⟩
    -- Show lam (inlFin i) = 1
    have hlam_left : ∀ i : Fin n, lam (inlFin i) = F.one := by
      intro i
      have hi := hcompat (inlFin i) (inlFin i)
      rw [hdiag_val (inlFin i), hdiag_val (σ.toFun (inlFin i))] at hi
      have h1 : (inlFin i).val < n := i.isLt
      have h2 : (σ.toFun (inlFin i)).val < n := (hσ_half (inlFin i)).mpr h1
      simp only [h1, h2, ↓reduceIte, F.one_mul, F.mul_one] at hi
      exact F.sq_eq_self_imp (hlam_ne (inlFin i)) hi.symm
    -- Show σ (inrFin i) = inrFin (σ1 i) using edge inlFin i → inrFin i
    have hσ_right : ∀ i : Fin n, σ.toFun (inrFin i) = inrFin (σ1.toFun i) := by
      intro i
      have he := hcompat (inlFin i) (inrFin i)
      have hm1 : A.mat (inlFin i) (inrFin i) = F.one := by
        simp only [A, doubleDigraphEvo, inlFin, inrFin]
        rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
        have hnot : ¬ (n + i.val < n) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        simp
      rw [hm1, F.one_mul, hlam_left i, F.one_mul, F.one_mul] at he
      -- So A.mat (σ (inlFin i)) (σ (inrFin i)) = lam (inrFin i) ≠ 0
      have hne0 : A.mat (σ.toFun (inlFin i)) (σ.toFun (inrFin i)) ≠ F.zero := by
        rw [← he]; exact hlam_ne (inrFin i)
      simp only [A, doubleDigraphEvo] at hne0
      have h1 : (σ.toFun (inlFin i)).val < n := (hσ_half (inlFin i)).mpr i.isLt
      have h2 : ¬ (σ.toFun (inrFin i)).val < n := by
        intro hlt
        have := (hσ_half (inrFin i)).mp hlt
        simp [inrFin] at this
        omega
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at hne0
      apply Fin.ext
      by_cases heqv : (σ.toFun (inrFin i)).val = n + (σ.toFun (inlFin i)).val
      · simpa [inrFin, σ1] using heqv
      · simp [heqv] at hne0
    -- Show lam (inrFin i) = 1 from the same edge inlFin i → inrFin i
    have hlam_right : ∀ i : Fin n, lam (inrFin i) = F.one := by
      intro i
      have he := hcompat (inlFin i) (inrFin i)
      have hm1 : A.mat (inlFin i) (inrFin i) = F.one := by
        simp only [A, doubleDigraphEvo, inlFin, inrFin]
        rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
        have hnot : ¬ (n + i.val < n) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        simp
      have hm2 : A.mat (σ.toFun (inlFin i)) (σ.toFun (inrFin i)) = F.one := by
        rw [hσ_right i]
        simp only [A, doubleDigraphEvo, inrFin]
        have h1 : (σ.toFun (inlFin i)).val < n := (hσ_half (inlFin i)).mpr i.isLt
        have h2 : ¬ (n + (σ1.toFun i).val < n) := by omega
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
        simp [σ1]
      rw [hm1, hm2, F.one_mul, hlam_left i, F.one_mul, F.one_mul] at he
      exact he
    -- Show σ1 ∈ DigraphAut D
    have hpres : ∀ i j, D.adj (σ1.toFun i) (σ1.toFun j) = D.adj i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [D.loopless, D.loopless]
      · have hne : σ1.toFun i ≠ σ1.toFun j := fun heq => hij (σ1.bijective.1 heq)
        have he := hcompat (inlFin i) (inlFin j)
        rw [hlam_left i, hlam_left j, F.mul_one, F.one_mul, F.one_mul] at he
        simp only [A, doubleDigraphEvo] at he
        have hi1 : (inlFin i).val < n := i.isLt
        have hj1 : (inlFin j).val < n := j.isLt
        have hi2 : (σ.toFun (inlFin i)).val < n := (hσ_half (inlFin i)).mpr hi1
        have hj2 : (σ.toFun (inlFin j)).val < n := (hσ_half (inlFin j)).mpr hj1
        rw [dite_eq_left_of_eq_true (eq_true hi1), dite_eq_left_of_eq_true (eq_true hj1),
            dite_eq_left_of_eq_true (eq_true hi2), dite_eq_left_of_eq_true (eq_true hj2)] at he
        have hvne1 : (inlFin i).val ≠ (inlFin j).val := fun h => hij (Fin.ext h)
        have hvne2 : (σ.toFun (inlFin i)).val ≠ (σ.toFun (inlFin j)).val := fun h => hne (Fin.ext h)
        simp only [hvne1, hvne2, ↓reduceIte] at he
        have hfi : (⟨(inlFin i).val, hi1⟩ : Fin n) = i := Fin.ext rfl
        have hfj : (⟨(inlFin j).val, hj1⟩ : Fin n) = j := Fin.ext rfl
        have hfi2 : (⟨(σ.toFun (inlFin i)).val, hi2⟩ : Fin n) = σ1.toFun i := Fin.ext rfl
        have hfj2 : (⟨(σ.toFun (inlFin j)).val, hj2⟩ : Fin n) = σ1.toFun j := Fin.ext rfl
        rw [hfi, hfj, hfi2, hfj2] at he
        cases h1 : D.adj i j <;> cases h2 : D.adj (σ1.toFun i) (σ1.toFun j)
        · rfl
        · rw [h1, h2] at he; simp at he; exact absurd he.symm F.one_ne_zero
        · rw [h1, h2] at he; simp at he; exact absurd he F.one_ne_zero
        · rfl
    refine ⟨⟨σ1, hpres⟩, ?_⟩
    apply EvoAlg.EvoAut.ext
    funext u v
    rw [hP u v]
    have hlam_all : lam u = F.one := by
      by_cases hu : u.val < n
      · have hu_eq : u = inlFin ⟨u.val, hu⟩ := Fin.ext rfl
        rw [hu_eq]; exact hlam_left ⟨u.val, hu⟩
      · have hu_eq : u = inrFin ⟨u.val - n, by omega⟩ := Fin.ext (by simp [inrFin]; omega)
        rw [hu_eq]; exact hlam_right ⟨u.val - n, by omega⟩
    have hσ_eq : (liftPerm σ1).toFun u = σ.toFun u := by
      by_cases hu : u.val < n
      · simp only [liftPerm]
        rw [dite_eq_left_of_eq_true (eq_true hu)]
        apply Fin.ext
        simp [inlFin, σ1]
      · simp only [liftPerm]
        rw [dite_eq_right_of_eq_false (eq_false hu)]
        have hu_eq : inrFin ⟨u.val - n, by omega⟩ = u := Fin.ext (by simp [inrFin]; omega)
        rw [← hσ_right ⟨u.val - n, by omega⟩, hu_eq]
    rw [hlam_all, ← hσ_eq]
    rfl
  let invFun : EvoAlg.EvoAut A → DigraphAut D := fun φ => Classical.choose (hmon φ)
  have hright : ∀ φ, toFun (invFun φ) = φ := fun φ => Classical.choose_spec (hmon φ)
  have htoFun_inj : Function.Injective toFun := by
    intro g1 g2 heq
    apply DigraphAut.ext
    intro i
    have hmat := congrFun (congrFun (congrArg (fun φ => φ.gl.mat) heq) (inlFin i)) (inlFin (g1.perm.toFun i))
    have hi_lt : (inlFin i).val < n := i.isLt
    simp only [toFun, EvoAlg.monomialAut, liftPerm, hi_lt, ↓reduceDIte] at hmat
    have hfi : (⟨(inlFin i).val, hi_lt⟩ : Fin n) = i := Fin.ext rfl
    rw [hfi] at hmat
    simp only [↓reduceIte] at hmat
    apply Classical.byContradiction
    intro hne
    have hne2 : inlFin (g1.perm.toFun i) ≠ inlFin (g2.perm.toFun i) := by
      intro h; apply hne; exact Fin.ext (by simpa [inlFin] using congrArg Fin.val h)
    rw [ite_eq_right (fun h => absurd h hne2)] at hmat
    exact F.one_ne_zero hmat
  have hleft : ∀ g, invFun (toFun g) = g := fun g => htoFun_inj (hright (toFun g))
  have hmap_mul : ∀ g1 g2, toFun (DigraphAut.comp g1 g2) = EvoAlg.EvoAut.comp (toFun g1) (toFun g2) := by
    intro g1 g2
    apply EvoAlg.EvoAut.ext
    funext u v
    simp only [toFun, DigraphAut.comp, EvoAlg.EvoAut.comp, EvoAlg.GLMat.comp,
               EvoAlg.monomialAut, EvoAlg.matMul]
    rw [F.finSum_single ((liftPerm g2.perm).toFun u) _ (fun r hr => by simp [hr, F.zero_mul])]
    simp only [↓reduceIte, F.one_mul]
    have hcomp : (liftPerm (Perm.comp g1.perm g2.perm)).toFun u =
        (liftPerm g1.perm).toFun ((liftPerm g2.perm).toFun u) := by
      by_cases hu : u.val < n
      · simp only [liftPerm, Perm.comp, hu, ↓reduceDIte]
        have h2 : (inlFin (g2.perm.toFun ⟨u.val, hu⟩)).val < n := (g2.perm.toFun ⟨u.val, hu⟩).isLt
        simp only [h2, ↓reduceDIte]
        rfl
      · simp only [liftPerm, Perm.comp, hu, ↓reduceDIte]
        have h2 : ¬ (inrFin (g2.perm.toFun ⟨u.val - n, by omega⟩)).val < n := by simp [inrFin]
        simp only [h2, ↓reduceDIte]
        apply Fin.ext
        have hsub : (inrFin (g2.perm.toFun ⟨u.val - n, by omega⟩)).val - n =
            (g2.perm.toFun ⟨u.val - n, by omega⟩).val := by simp [inrFin]
        have hfin : (⟨(inrFin (g2.perm.toFun ⟨u.val - n, by omega⟩)).val - n, by simp [inrFin]⟩ : Fin n) =
            g2.perm.toFun ⟨u.val - n, by omega⟩ := Fin.ext hsub
        rw [hfin]
    rw [hcomp]
  exact ⟨toFun, invFun, hleft, hright, hmap_mul⟩

/-- **Theorem 3 (Exact Classification of Dimension 1)**:
    For any field `K` and any 1-dimensional evolution algebra `A : EvoAlg K F 1`:
    - If `A.mat 0 0 ≠ 0`, then `Aut_K(A)` is trivial.
    - If `A.mat 0 0 = 0`, then `Aut_K(A) ≅ Kˣ`. -/
theorem dim_one_classification {K : Type u} (F : FieldData K) (A : EvoAlg K F 1) :
    (A.mat ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ F.zero → ∀ φ : EvoAlg.EvoAut A, φ = EvoAlg.EvoAut.id A) ∧
    (A.mat ⟨0, by omega⟩ ⟨0, by omega⟩ = F.zero →
      Nonempty (GroupIso { x : K // x ≠ F.zero } (EvoAlg.EvoAut A)
        (fun a b => ⟨F.mul a.1 b.1, fun h => by
          rcases (F.mul_eq_zero_iff a.1 b.1).mp h with ha | hb
          · exact a.2 ha
          · exact b.2 hb⟩)
        EvoAlg.EvoAut.comp)) := by
  let z0 : Fin 1 := ⟨0, by omega⟩
  constructor
  · intro ha φ
    have hmul := φ.map_mul (EvoAlg.basisVec F 1 z0) (EvoAlg.basisVec F 1 z0)
    rw [EvoAlg.mul_basisVec, EvoAlg.matVec_basisVec] at hmul
    simp only [↓reduceIte] at hmul
    have h0 := congrFun hmul z0
    simp only [FieldData.matVec, EvoAlg.mul, FieldData.finSum, F.zero_add] at h0
    have hlast : Fin.last 0 = z0 := Fin.ext rfl
    rw [hlast] at h0
    have hne : φ.gl.mat z0 z0 ≠ F.zero := by
      intro hz
      have hid := congrFun (congrFun φ.gl.mul_inv z0) z0
      simp only [EvoAlg.matMul, EvoAlg.matId, FieldData.finSum, F.zero_add, hlast, ↓reduceIte] at hid
      rw [hz, F.zero_mul] at hid
      exact F.one_ne_zero hid.symm
    have h1 : F.mul (A.mat z0 z0) (φ.gl.mat z0 z0) =
              F.mul (A.mat z0 z0) (F.mul (φ.gl.mat z0 z0) (φ.gl.mat z0 z0)) := by
      rw [F.mul_comm (A.mat z0 z0) (F.mul _ _)]; exact h0
    have h2 := F.mul_left_cancel ha h1
    have h3 := F.sq_eq_self_imp hne h2.symm
    apply EvoAlg.EvoAut.ext
    funext i j
    have hi : i = z0 := Fin.ext (by omega)
    have hj : j = z0 := Fin.ext (by omega)
    subst hi; subst hj
    simp [EvoAlg.EvoAut.id, EvoAlg.GLMat.id, EvoAlg.matId, h3]
  · intro ha0
    have hlast : Fin.last 0 = z0 := Fin.ext rfl
    let toFun : { x : K // x ≠ F.zero } → EvoAlg.EvoAut A := fun a =>
      ⟨⟨fun _ _ => a.1, fun _ _ => F.inv a.1,
        by funext i j; simp only [EvoAlg.matMul, EvoAlg.matId, FieldData.finSum, F.zero_add]
           have hij : i = j := Fin.ext (by omega)
           simp [hij, F.mul_inv a.1 a.2],
        by funext i j; simp only [EvoAlg.matMul, EvoAlg.matId, FieldData.finSum, F.zero_add]
           have hij : i = j := Fin.ext (by omega)
           simp [hij, F.inv_mul a.1 a.2]⟩,
       fun x y => by
         funext j
         have hj : j = z0 := Fin.ext (by omega)
         subst hj
         have ha0' : A.mat z0 z0 = F.zero := ha0
         simp only [FieldData.matVec, EvoAlg.mul, FieldData.finSum, F.zero_add, hlast, ha0',
                    F.mul_zero, F.zero_mul]⟩
    have hne_entry : ∀ φ : EvoAlg.EvoAut A, φ.gl.mat z0 z0 ≠ F.zero := by
      intro φ hz
      have hid := congrFun (congrFun φ.gl.mul_inv z0) z0
      simp only [EvoAlg.matMul, EvoAlg.matId, FieldData.finSum, F.zero_add, hlast, ↓reduceIte] at hid
      rw [hz, F.zero_mul] at hid
      exact F.one_ne_zero hid.symm
    let invFun : EvoAlg.EvoAut A → { x : K // x ≠ F.zero } := fun φ => ⟨φ.gl.mat z0 z0, hne_entry φ⟩
    refine ⟨⟨toFun, invFun, ?_, ?_, ?_⟩⟩
    · intro a; apply Subtype.ext; rfl
    · intro φ
      apply EvoAlg.EvoAut.ext
      funext i j
      have hi : i = z0 := Fin.ext (by omega)
      have hj : j = z0 := Fin.ext (by omega)
      subst hi; subst hj
      rfl
    · intro a b
      apply EvoAlg.EvoAut.ext
      funext i j
      simp only [toFun, EvoAlg.EvoAut.comp, EvoAlg.GLMat.comp, EvoAlg.matMul,
                 FieldData.finSum, F.zero_add, F.mul_comm]

/-- **Theorem 5 (Triviality of Diagonal Automorphisms over Ordered Fields)**:
    Over ANY ordered field `(K, O)` (e.g., `Q` or `R`), every perfect `n`-dimensional evolution
    algebra has trivial diagonal automorphism group `D_K(A) = {1}`. Consequently, `Aut_K(A)`
    embeds faithfully into `S_n` (hence `μ_K^perf(G) ≥ δ(G)`). -/
theorem ordered_field_perfect_diag_trivial {K : Type u} (O : FieldData.OrderedFieldData K)
    {n : Nat} {A : EvoAlg K O.toFieldData n} (hperf : A.IsPerfect) (d : EvoAlg.DiagAut A) :
    ∀ i : Fin n, d.lam i = O.one := by
  -- Step 1: Every column j has at least one nonzero entry (by surjectivity of matVec A.mat)
  have hcol_ne : ∀ j : Fin n, ∃ i : Fin n, A.mat i j ≠ O.zero := by
    intro j
    apply Classical.byContradiction
    intro hall
    have h0 : ∀ i, A.mat i j = O.zero := fun i =>
      Classical.byContradiction (fun hi => hall ⟨i, hi⟩)
    obtain ⟨x, hx⟩ := hperf.2 (EvoAlg.basisVec O.toFieldData n j)
    have hxj := congrFun hx j
    simp only [FieldData.matVec, EvoAlg.basisVec, ↓reduceIte] at hxj
    rw [O.finSum_congr (fun i => by rw [h0 i, O.mul_zero]), O.finSum_const_zero] at hxj
    exact O.one_ne_zero hxj.symm
  -- Step 2: Therefore every lam j = (lam i)^2 > 0
  have hpos : ∀ j : Fin n, O.lt O.zero (d.lam j) := by
    intro j
    obtain ⟨i, hi⟩ := hcol_ne j
    rw [← d.compat i j hi]
    exact O.sq_pos (d.ne_zero i)
  -- Step 3: Every row i has at least one nonzero entry (by injectivity of matVec A.mat)
  have hrow_ne : ∀ i : Fin n, ∃ j : Fin n, A.mat i j ≠ O.zero := by
    intro i
    apply Classical.byContradiction
    intro hall
    have h0 : ∀ j, A.mat i j = O.zero := fun j =>
      Classical.byContradiction (fun hj => hall ⟨j, hj⟩)
    have hker := (O.matVec_inj_iff_ker_trivial A.mat).mp hperf.1
    have hzero : O.matVec A.mat (EvoAlg.basisVec O.toFieldData n i) = fun _ => O.zero := by
      rw [EvoAlg.matVec_basisVec]; exact funext h0
    have hbe := congrFun (hker _ hzero) i
    simp [EvoAlg.basisVec] at hbe
    exact O.one_ne_zero hbe
  let f : Fin n → Fin n := fun i => Classical.choose (hrow_ne i)
  have hf_compat : ∀ i, O.mul (d.lam i) (d.lam i) = d.lam (f i) :=
    fun i => d.compat i (f i) (Classical.choose_spec (hrow_ne i))
  let iterF : Nat → Fin n → Fin n := fun k i => Nat.rec i (fun _ x => f x) k
  have hiter_pow : ∀ k i, d.lam (iterF k i) = O.pow (d.lam i) (2 ^ k) := by
    intro k
    induction k with
    | zero => intro i; rw [Nat.pow_zero, O.pow_one]; rfl
    | succ k ih =>
      intro i
      change d.lam (f (iterF k i)) = O.pow (d.lam i) (2 ^ (k + 1))
      rw [← hf_compat (iterF k i), ih i, Nat.pow_succ, Nat.mul_two, O.pow_add]
  -- Step 4: Pigeonhole on `k ↦ iterF k i` for `k ∈ Fin (n + 1)` gives `a < b` with `iterF a i = iterF b i`
  have hpigeon : ∀ (g : Fin (n + 1) → Fin n), ∃ a b : Fin (n + 1), a.val < b.val ∧ g a = g b := by
    intro g
    -- If g were injective, its image would violate ¬ Surjective? Even simpler: induction on n!
    have hnot_inj : ∀ (m : Nat) (h : Fin (m + 1) → Fin m), ¬ Function.Injective h := by
      intro m
      induction m with
      | zero => intro h _; exact Fin.elim0 (h ⟨0, by omega⟩)
      | succ m ihm =>
        intro h hinj
        by_cases hex : ∃ k : Fin (m + 2), h k = Fin.last m
        · obtain ⟨k, hk⟩ := hex
          let h' : Fin (m + 1) → Fin m := fun r =>
            have hne : h (succAbove k r) ≠ Fin.last m := fun heq =>
              succAbove_ne k r (hinj (heq.trans hk.symm))
            ⟨(h (succAbove k r)).val, by
              have := (h (succAbove k r)).isLt
              have hnv : (h (succAbove k r)).val ≠ m := fun hv => hne (Fin.ext hv)
              omega⟩
          apply ihm h'
          intro a b hab
          have h1 : h (succAbove k a) = h (succAbove k b) := Fin.ext (by simpa [h'] using congrArg Fin.val hab)
          exact succAbove_inj k (hinj h1)
        · let h' : Fin (m + 1) → Fin m := fun r =>
            have hne : h r.castSucc ≠ Fin.last m := fun heq => hex ⟨r.castSucc, heq⟩
            ⟨(h r.castSucc).val, by
              have := (h r.castSucc).isLt
              have hnv : (h r.castSucc).val ≠ m := fun hv => hne (Fin.ext hv)
              omega⟩
          apply ihm h'
          intro a b hab
          have h1 : h a.castSucc = h b.castSucc := Fin.ext (by simpa [h'] using congrArg Fin.val hab)
          exact finCastSucc_inj (hinj h1)
    apply Classical.byContradiction
    intro hnone
    apply hnot_inj n g
    intro a b hab
    apply Classical.byContradiction
    intro hne
    have hvne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    by_cases hlt : a.val < b.val
    · exact hnone ⟨a, b, hlt, hab⟩
    · exact hnone ⟨b, a, by omega, hab.symm⟩
  intro i
  obtain ⟨a, b, hab, heq⟩ := hpigeon (fun k => iterF k.val i)
  let u := iterF a.val i
  have hiter_add : ∀ x y w, iterF (x + y) w = iterF x (iterF y w) := by
    intro x y w
    induction x with
    | zero => rw [Nat.zero_add]; rfl
    | succ x ih => rw [Nat.succ_add]; change f (iterF (x + y) w) = f (iterF x (iterF y w)); rw [ih]
  have hu_cycle : iterF (b.val - a.val) u = u := by
    have hba : (b.val - a.val) + a.val = b.val := by omega
    rw [← hiter_add, hba]
    exact heq.symm
  have hpow_u : O.pow (d.lam u) (2 ^ (b.val - a.val) - 1) = O.one := by
    have h1 := congrArg d.lam hu_cycle
    rw [hiter_pow] at h1
    have hge : 2 ^ (b.val - a.val) ≥ 2 := by
      have hpos_ba : b.val - a.val ≥ 1 := by omega
      calc 2 ^ (b.val - a.val) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hpos_ba
        _ = 2 := rfl
    have hsplit : 2 ^ (b.val - a.val) = (2 ^ (b.val - a.val) - 1) + 1 := by omega
    rw [hsplit, O.pow_add, O.pow_one] at h1
    have h2 : O.mul (O.pow (d.lam u) (2 ^ (b.val - a.val) - 1)) (d.lam u) = O.mul O.one (d.lam u) := by
      rw [O.one_mul]; exact h1
    exact O.mul_right_cancel (d.ne_zero u) h2
  have hu_one : d.lam u = O.one := by
    have hge : 2 ^ (b.val - a.val) - 1 ≥ 1 := by
      have hpos_ba : b.val - a.val ≥ 1 := by omega
      have : 2 ^ (b.val - a.val) ≥ 2 := by
        calc 2 ^ (b.val - a.val) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hpos_ba
          _ = 2 := rfl
      omega
    exact O.eq_one_of_pos_pow_eq_one (hpos u) hge hpow_u
  have hi_pow : O.pow (d.lam i) (2 ^ a.val) = O.one := by
    rw [← hiter_pow a.val i]; exact hu_one
  have h2a_pos : 2 ^ a.val ≥ 1 := Nat.one_le_pow a.val 2 (by omega)
  exact O.eq_one_of_pos_pow_eq_one (hpos i) h2a_pos hi_pow

/-- Over any ordered field `O`, the permutation representation `ρ : Aut_K(A) → Perm n` of any
    perfect evolution algebra `A` is an injective group homomorphism. -/
theorem ordered_field_perfect_perm_embed {K : Type u} (O : FieldData.OrderedFieldData K)
    {n : Nat} {A : EvoAlg K O.toFieldData n} (hperf : A.IsPerfect) :
    ∃ ρ : EvoAlg.EvoAut A → Perm n,
      Function.Injective ρ ∧
      ∀ φ ψ, ρ (EvoAlg.EvoAut.comp φ ψ) = Perm.comp (ρ φ) (ρ ψ) := by
  let ρ : EvoAlg.EvoAut A → Perm n := fun φ =>
    Classical.choose (EvoAlg.perfect_aut_monomial hperf φ)
  have hρ_spec : ∀ φ, ∃ lam : Fin n → K, (∀ i, lam i ≠ O.zero) ∧
      (∀ i k, φ.gl.mat i k = if k = (ρ φ).toFun i then lam i else O.zero) ∧
      (∀ i j, O.mul (A.mat i j) (lam j) = O.mul (O.mul (lam i) (lam i)) (A.mat ((ρ φ).toFun i) ((ρ φ).toFun j))) :=
    fun φ => Classical.choose_spec (EvoAlg.perfect_aut_monomial hperf φ)
  have hcomp : ∀ φ ψ, ρ (EvoAlg.EvoAut.comp φ ψ) = Perm.comp (ρ φ) (ρ ψ) := by
    intro φ ψ
    obtain ⟨lamφ, hlamφ, hPφ, _⟩ := hρ_spec φ
    obtain ⟨lamψ, hlamψ, hPψ, _⟩ := hρ_spec ψ
    obtain ⟨lamc, hlamc, hPc, _⟩ := hρ_spec (EvoAlg.EvoAut.comp φ ψ)
    apply Perm.ext
    intro i
    have hm := hPc i ((ρ φ).toFun ((ρ ψ).toFun i))
    have hlhs : (EvoAlg.EvoAut.comp φ ψ).gl.mat i ((ρ φ).toFun ((ρ ψ).toFun i)) =
        O.mul (lamψ i) (lamφ ((ρ ψ).toFun i)) := by
      simp only [EvoAlg.EvoAut.comp, EvoAlg.GLMat.comp, EvoAlg.matMul]
      rw [O.finSum_single ((ρ ψ).toFun i) _ (fun k hk => by rw [hPψ i k]; simp [hk, O.zero_mul])]
      rw [hPψ i ((ρ ψ).toFun i), hPφ ((ρ ψ).toFun i) ((ρ φ).toFun ((ρ ψ).toFun i))]
      simp only [↓reduceIte]
    rw [hlhs] at hm
    have hne : O.mul (lamψ i) (lamφ ((ρ ψ).toFun i)) ≠ O.zero := by
      intro h0
      rcases (O.mul_eq_zero_iff _ _).mp h0 with h1 | h2
      · exact hlamψ i h1
      · exact hlamφ _ h2
    apply Classical.byContradiction
    intro hne_perm
    have hne_sym : (ρ φ).toFun ((ρ ψ).toFun i) ≠ (ρ (EvoAlg.EvoAut.comp φ ψ)).toFun i := fun h => hne_perm h.symm
    rw [ite_eq_right (fun h => absurd h hne_sym)] at hm
    exact hne hm
  have hinj : Function.Injective ρ := by
    intro φ ψ hρeq
    obtain ⟨lamφ, hlamφ, hPφ, hCφ⟩ := hρ_spec φ
    obtain ⟨lamψ, hlamψ, hPψ, hCψ⟩ := hρ_spec ψ
    -- Define the ratio d i = lamφ i * inv (lamψ i), which is a diagonal automorphism of A!
    let dlam : Fin n → K := fun i => O.mul (lamφ i) (O.inv (lamψ i))
    have hd_ne : ∀ i, dlam i ≠ O.zero := fun i h0 => by
      rcases (O.mul_eq_zero_iff _ _).mp h0 with h1 | h2
      · exact hlamφ i h1
      · exact O.inv_ne_zero (hlamψ i) h2
    have hd_compat : ∀ i j, A.mat i j ≠ O.zero → O.mul (dlam i) (dlam i) = dlam j := by
      intro i j hmij
      have h1 := hCφ i j
      have h2 := hCψ i j
      rw [← hρeq] at h2
      -- From h1 and h2: M_{ij} * lamφ j = (lamφ i)^2 * M_{σi, σj}
      -- and             M_{ij} * lamψ j = (lamψ i)^2 * M_{σi, σj}
      have hMσ_ne : A.mat ((ρ φ).toFun i) ((ρ φ).toFun j) ≠ O.zero := by
        intro hz
        rw [hz, O.mul_zero] at h1
        rcases (O.mul_eq_zero_iff _ _).mp h1 with h3 | h4
        · exact hmij h3
        · exact hlamφ j h4
      -- Multiply h1 by (lamψ i)^2 and h2 by (lamφ i)^2:
      have hcross : O.mul (O.mul (A.mat i j) (lamφ j)) (O.mul (lamψ i) (lamψ i)) =
          O.mul (O.mul (A.mat i j) (lamψ j)) (O.mul (lamφ i) (lamφ i)) := by
        rw [h1, h2]
        rw [O.mul_assoc (O.mul (lamφ i) (lamφ i)), O.mul_comm (A.mat ((ρ φ).toFun i) ((ρ φ).toFun j)),
            ← O.mul_assoc (O.mul (lamφ i) (lamφ i)),
            O.mul_assoc (O.mul (lamψ i) (lamψ i)), O.mul_comm (A.mat ((ρ φ).toFun i) ((ρ φ).toFun j)),
            ← O.mul_assoc (O.mul (lamψ i) (lamψ i)),
            O.mul_comm (O.mul (lamψ i) (lamψ i)) (O.mul (lamφ i) (lamφ i))]
      -- Cancel M_{ij} ≠ 0
      have hcross2 : O.mul (lamφ j) (O.mul (lamψ i) (lamψ i)) =
          O.mul (lamψ j) (O.mul (lamφ i) (lamφ i)) := by
        apply O.mul_left_cancel hmij
        rw [← O.mul_assoc (A.mat i j) (lamφ j), ← O.mul_assoc (A.mat i j) (lamψ j)]
        exact hcross
      -- Multiply by inv (lamψ j) * (inv (lamψ i))^2
      have hinv_eq : O.mul (O.mul (lamφ i) (O.inv (lamψ i))) (O.mul (lamφ i) (O.inv (lamψ i))) =
          O.mul (lamφ j) (O.inv (lamψ j)) := by
        have h3 : O.mul (O.mul (O.mul (lamφ i) (O.inv (lamψ i))) (O.mul (lamφ i) (O.inv (lamψ i))))
            (O.mul (lamψ j) (O.mul (lamψ i) (lamψ i))) =
            O.mul (O.mul (lamφ j) (O.inv (lamψ j))) (O.mul (lamψ j) (O.mul (lamψ i) (lamψ i))) := by
          -- LHS = (lamφ i)^2 * lamψ j
          have hL : O.mul (O.mul (O.mul (lamφ i) (O.inv (lamψ i))) (O.mul (lamφ i) (O.inv (lamψ i))))
              (O.mul (lamψ j) (O.mul (lamψ i) (lamψ i))) =
              O.mul (lamψ j) (O.mul (lamφ i) (lamφ i)) := by
            have ha : O.mul (O.mul (lamφ i) (O.inv (lamψ i))) (O.mul (lamφ i) (O.inv (lamψ i))) =
                O.mul (O.mul (lamφ i) (lamφ i)) (O.mul (O.inv (lamψ i)) (O.inv (lamψ i))) := by
              rw [O.mul_assoc, ← O.mul_assoc (O.inv (lamψ i)) (lamφ i), O.mul_comm (O.inv (lamψ i)) (lamφ i),
                  O.mul_assoc (lamφ i) (O.inv (lamψ i)), ← O.mul_assoc]
            have hb : O.mul (O.mul (O.inv (lamψ i)) (O.inv (lamψ i))) (O.mul (lamψ i) (lamψ i)) = O.one := by
              rw [O.mul_assoc, ← O.mul_assoc (O.inv (lamψ i)) (lamψ i), O.inv_mul _ (hlamψ i),
                  O.one_mul, O.inv_mul _ (hlamψ i)]
            rw [ha, O.mul_comm (lamψ j) (O.mul (lamψ i) (lamψ i)), ← O.mul_assoc,
                O.mul_assoc (O.mul (lamφ i) (lamφ i)), hb, O.mul_one, O.mul_comm]
          -- RHS = lamφ j * (lamψ i)^2
          have hR : O.mul (O.mul (lamφ j) (O.inv (lamψ j))) (O.mul (lamψ j) (O.mul (lamψ i) (lamψ i))) =
              O.mul (lamφ j) (O.mul (lamψ i) (lamψ i)) := by
            rw [O.mul_assoc, ← O.mul_assoc (O.inv (lamψ j)) (lamψ j), O.inv_mul _ (hlamψ j), O.one_mul]
          rw [hL, hR]
          exact hcross2.symm
        have hden_ne : O.mul (lamψ j) (O.mul (lamψ i) (lamψ i)) ≠ O.zero := by
          intro h0
          rcases (O.mul_eq_zero_iff _ _).mp h0 with h1 | h2
          · exact hlamψ j h1
          · rcases (O.mul_eq_zero_iff _ _).mp h2 with h3 | h4
            · exact hlamψ i h3
            · exact hlamψ i h4
        exact O.mul_right_cancel hden_ne h3
      exact hinv_eq
    have hd_one := ordered_field_perfect_diag_trivial O hperf ⟨dlam, hd_ne, hd_compat⟩
    have hlam_eq : ∀ i, lamφ i = lamψ i := by
      intro i
      have h1 := hd_one i
      have h2 := congrArg (fun t => O.mul t (lamψ i)) h1
      simp only [dlam] at h2
      rw [O.mul_assoc, O.inv_mul _ (hlamψ i), O.mul_one, O.one_mul] at h2
      exact h2
    apply EvoAlg.EvoAut.ext
    funext i k
    rw [hPφ i k, hPψ i k, hρeq, hlam_eq i]
  exact ⟨ρ, hinj, hcomp⟩

/-! ## Section 4: Universal Cardinality Bounds (Theorems 4 and 6) -/

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem nodup_filter {α : Type u} (p : α → Bool) {L : List α} (h : L.Nodup) : (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hxs := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases hp : p x
    · exact ih hxs.2
    · apply List.nodup_cons.mpr
      refine ⟨fun hm => hxs.1 (List.mem_filter.mp hm).1, ih hxs.2⟩

theorem nodup_iff_getElem {α : Type u} (L : List α) :
    L.Nodup ↔ ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i] ≠ L[j] := by
  induction L with
  | nil =>
    constructor
    · intro _ i _ hi; simp at hi
    · intro _; exact List.nodup_nil
  | cons x xs ih =>
    constructor
    · intro h i j hi hj hij
      have hxs := List.nodup_cons.mp h
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          intro heq
          have hj' : j' < xs.length := by simpa using hj
          have h0 : x = xs[j'] := heq
          exact hxs.1 (h0 ▸ List.getElem_mem hj')
      | succ i' =>
        cases j with
        | zero =>
          intro heq
          have hi' : i' < xs.length := by simpa using hi
          have h0 : x = xs[i'] := heq.symm
          exact hxs.1 (h0 ▸ List.getElem_mem hi')
        | succ j' =>
          have hi' : i' < xs.length := by simpa using hi
          have hj' : j' < xs.length := by simpa using hj
          exact (ih.mp hxs.2) i' j' hi' hj' (by omega)
    · intro hall
      apply List.nodup_cons.mpr
      constructor
      · intro hx
        obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
        exact hall 0 (j + 1) (by simp) (by simp; omega) (by omega) hxj.symm
      · apply ih.mpr
        intro i j hi hj hij
        exact hall (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)

noncomputable def dedupList {β : Type v} : List β → List β
  | [] => []
  | x :: xs =>
    let _ := Classical.propDecidable (x ∈ dedupList xs)
    if x ∈ dedupList xs then dedupList xs else x :: dedupList xs

theorem dedupList_nodup {β : Type v} (M : List β) : (dedupList M).Nodup := by
  induction M with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold dedupList
    by_cases hx : x ∈ dedupList xs
    · simp only [hx, ↓reduceIte]; exact ih
    · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, ih⟩

theorem dedupList_mem {β : Type v} (M : List β) (b : β) : b ∈ dedupList M ↔ b ∈ M := by
  induction M with
  | nil => simp [dedupList]
  | cons x xs ih =>
    unfold dedupList
    by_cases hx : x ∈ dedupList xs
    · simp only [hx, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro hb; exact Or.inr hb
      · intro hb; rcases hb with rfl | hb
        · exact ih.mp hx
        · exact hb
    · simp only [hx, ↓reduceIte, List.mem_cons, ih]

def projFin {r : Nat} : List (Fin (r + 1)) → List (Fin r)
  | [] => []
  | x :: xs => if h : x.val < r then ⟨x.val, h⟩ :: projFin xs else projFin xs

def allSubsets {α : Type u} : List α → List (List α)
  | [] => [[]]
  | p :: ps => allSubsets ps ++ (allSubsets ps).map (fun s => p :: s)

/-- General list-fiber cardinality bound: if `L : List α` is `Nodup`, `f : α → β`,
    every `Nodup` list of elements in `β` of the form `f a` (`a ∈ L`) has length `≤ B`,
    and every fiber `{a ∈ L | f a = b}` has length `≤ F_bound`, then `L.length ≤ F_bound * B`. -/
theorem nodup_length_le_mul_of_fiber {α : Type u} {β : Type v}
    (L : List α) (hL : L.Nodup) (f : α → β) (F_bound B : Nat)
    (hB : ∀ (M : List β), M.Nodup → (∀ b ∈ M, ∃ a ∈ L, f a = b) → M.length ≤ B)
    (hF : ∀ (b : β) (K : List α), K.Nodup → (∀ a ∈ K, a ∈ L ∧ f a = b) → K.length ≤ F_bound) :
    L.length ≤ F_bound * B := by
  classical
  have hsub : ∀ (S : List β), S.Nodup →
      (L.filter (fun a => decide (f a ∈ S))).length ≤ F_bound * S.length := by
    intro S hS
    induction S with
    | nil =>
      have hnil : L.filter (fun a => decide (f a ∈ ([] : List β))) = [] := by
        induction L with
        | nil => rfl
        | cons x xs _ => simp
      rw [hnil]; simp
    | cons b bs ih =>
      have hbs : bs.Nodup := (List.nodup_cons.mp hS).2
      have hsplit : ∀ (M : List α),
          (M.filter (fun a => decide (f a ∈ b :: bs))).length ≤
          (M.filter (fun a => decide (f a = b))).length +
          (M.filter (fun a => decide (f a ∈ bs))).length := by
        intro M
        induction M with
        | nil => simp
        | cons x xs ihM =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          by_cases hxb : f x = b
          · have h1 : decide (f x ∈ b :: bs) = true := decide_eq_true (by simp [hxb])
            have h2 : decide (f x = b) = true := decide_eq_true hxb
            rw [h1, h2]
            cases decide (f x ∈ bs) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          · have h2 : decide (f x = b) = false := decide_eq_false hxb
            rw [h2]
            by_cases hxbs : f x ∈ bs
            · have h1 : decide (f x ∈ b :: bs) = true := decide_eq_true (by simp [hxbs])
              have h3 : decide (f x ∈ bs) = true := decide_eq_true hxbs
              rw [h1, h3]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · have h1 : decide (f x ∈ b :: bs) = false := decide_eq_false (by simp [hxb, hxbs])
              have h3 : decide (f x ∈ bs) = false := decide_eq_false hxbs
              rw [h1, h3]
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
      have hfib_le : (L.filter (fun a => decide (f a = b))).length ≤ F_bound := by
        apply hF b (L.filter (fun a => decide (f a = b)))
        · exact nodup_filter _ hL
        · intro a ha
          have hmem := List.mem_filter.mp ha
          exact ⟨hmem.1, of_decide_eq_true hmem.2⟩
      have h1 := hsplit L
      have h2 := ih hbs
      simp only [List.length_cons, Nat.mul_succ]
      omega
  let imgs := dedupList (L.map f)
  have hall : L.filter (fun a => decide (f a ∈ imgs)) = L := by
    apply List.filter_eq_self.mpr
    intro a ha
    apply decide_eq_true
    rw [dedupList_mem]
    exact List.mem_map_of_mem ha
  have h1 := hsub imgs (dedupList_nodup (L.map f))
  rw [hall] at h1
  have h2 : imgs.length ≤ B := by
    apply hB imgs (dedupList_nodup (L.map f))
    intro b hb
    have hm := (dedupList_mem (L.map f) b).mp hb
    obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hm
    exact ⟨a, ha, hfa⟩
  exact Nat.le_trans h1 (Nat.mul_le_mul_left F_bound h2)

/-- Every `Nodup` list of permutations in `Perm n` has length `≤ n!`. -/
theorem perm_card_le_factorial :
    ∀ (n : Nat) (L : List (Perm n)), L.Nodup → L.length ≤ natFact n := by
  intro n
  induction n with
  | zero =>
    intro L hL
    cases L with
    | nil => simp [natFact]
    | cons a as =>
      cases as with
      | nil => simp [natFact]
      | cons b bs =>
        have hab : a = b := Perm.ext (fun i => Fin.elim0 i)
        subst hab
        exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hL).1
  | succ n ih =>
    intro L hL
    have hfin_le : ∀ (M : List (Fin (n + 1))), M.Nodup → M.length ≤ n + 1 := by
      intro M hM
      have hsub : ∀ (r : Nat) (R : List (Fin r)), R.Nodup → R.length ≤ r := by
        intro r
        induction r with
        | zero =>
          intro R _
          cases R with
          | nil => simp
          | cons x _ => exact Fin.elim0 x
        | succ r ihr =>
          intro R hR
          have hproj_mem : ∀ (X : List (Fin (r + 1))) (y : Fin r), y ∈ projFin X ↔ y.castSucc ∈ X := by
            intro X y
            induction X with
            | nil => simp [projFin]
            | cons x xs ihX =>
              simp only [projFin, List.mem_cons]
              by_cases h : x.val < r
              · simp only [h, ↓reduceDIte, List.mem_cons, ihX]
                constructor
                · intro hy; rcases hy with hy | hy
                  · left; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hy)
                  · exact Or.inr hy
                · intro hy; rcases hy with hy | hy
                  · left; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hy)
                  · exact Or.inr hy
              · simp only [h, ↓reduceDIte, ihX]
                constructor
                · intro hy; exact Or.inr hy
                · intro hy; rcases hy with hy | hy
                  · have h1 := congrArg Fin.val hy; simp [Fin.castSucc] at h1; have := y.isLt; omega
                  · exact hy
          have hproj_nodup : ∀ (X : List (Fin (r + 1))), X.Nodup → (projFin X).Nodup := by
            intro X hX
            induction X with
            | nil => exact List.nodup_nil
            | cons x xs ihX =>
              simp only [projFin]
              have hxs := List.nodup_cons.mp hX
              by_cases h : x.val < r
              · simp only [h, ↓reduceDIte]
                apply List.nodup_cons.mpr
                refine ⟨?_, ihX hxs.2⟩
                intro hm
                have hm' := (hproj_mem xs ⟨x.val, h⟩).mp hm
                have hx_eq : (⟨x.val, h⟩ : Fin r).castSucc = x := Fin.ext rfl
                rw [hx_eq] at hm'
                exact hxs.1 hm'
              · simp only [h, ↓reduceDIte]; exact ihX hxs.2
          have hproj_len : ∀ (X : List (Fin (r + 1))), X.Nodup → X.length ≤ (projFin X).length + 1 := by
            intro X hX
            induction X with
            | nil => simp [projFin]
            | cons x xs ihX =>
              have hxs := List.nodup_cons.mp hX
              by_cases h : x.val < r
              · simp only [projFin, h, ↓reduceDIte, List.length_cons]
                have := ihX hxs.2; omega
              · have hxlast : x = Fin.last r := Fin.ext (by have := x.isLt; simp [Fin.last]; omega)
                have hall_lt : ∀ (Y : List (Fin (r + 1))), (∀ y ∈ Y, y.val < r) → (projFin Y).length = Y.length := by
                  intro Y hY
                  induction Y with
                  | nil => rfl
                  | cons y ys ihY =>
                    have hy := hY y (by simp)
                    simp only [projFin, hy, ↓reduceDIte, List.length_cons]
                    rw [ihY (fun z hz => hY z (by simp [hz]))]
                have hxs_lt : ∀ y ∈ xs, y.val < r := by
                  intro y hy
                  have hne : y ≠ Fin.last r := fun hyl => hxs.1 (by rw [hxlast, ← hyl]; exact hy)
                  have := y.isLt
                  have hnv : y.val ≠ r := fun hv => hne (Fin.ext hv)
                  omega
                simp only [projFin, h, ↓reduceDIte, List.length_cons]
                rw [hall_lt xs hxs_lt]
                exact Nat.le_refl _
          have h1 := hproj_len R hR
          have h2 := ihr (projFin R) (hproj_nodup R hR)
          omega
      exact hsub (n + 1) M hM
    have hbound := nodup_length_le_mul_of_fiber L hL (fun σ => σ.toFun (Fin.last n))
      (natFact n) (n + 1)
      (fun M hM _ => hfin_le M hM)
      (fun b K hK hKmem => by
        let restrict : Perm (n + 1) → Perm n := fun σ =>
          if hσ : σ.toFun (Fin.last n) = b then
            ⟨fun i => Classical.choose (exists_succAbove_eq (k := b) (x := σ.toFun i.castSucc) (by
                intro heq
                have := σ.bijective.1 (heq.trans hσ.symm)
                exact finCastSucc_ne_last i this)),
             fun j =>
               have hne : σ.invFun (succAbove b j) ≠ Fin.last n := by
                 intro heq
                 have h1 := congrArg σ.toFun heq
                 rw [σ.right_inv, hσ] at h1
                 exact succAbove_ne b j h1
               ⟨(σ.invFun (succAbove b j)).val, by
                 have := (σ.invFun (succAbove b j)).isLt
                 have hnv : (σ.invFun (succAbove b j)).val ≠ n := fun hv => hne (Fin.ext hv)
                 omega⟩,
             fun i => by
               have hspec := Classical.choose_spec (exists_succAbove_eq (k := b) (x := σ.toFun i.castSucc) (by
                 intro heq
                 have := σ.bijective.1 (heq.trans hσ.symm)
                 exact finCastSucc_ne_last i this))
               apply Fin.ext
               have h1 := congrArg σ.invFun hspec
               rw [σ.left_inv] at h1
               simpa [Fin.castSucc] using congrArg Fin.val h1,
             fun j => by
               have hne : σ.invFun (succAbove b j) ≠ Fin.last n := by
                 intro heq
                 have h1 := congrArg σ.toFun heq
                 rw [σ.right_inv, hσ] at h1
                 exact succAbove_ne b j h1
               have hcast : (⟨(σ.invFun (succAbove b j)).val, by
                 have := (σ.invFun (succAbove b j)).isLt
                 have hnv : (σ.invFun (succAbove b j)).val ≠ n := fun hv => hne (Fin.ext hv)
                 omega⟩ : Fin n).castSucc = σ.invFun (succAbove b j) := Fin.ext rfl
               have hspec := Classical.choose_spec (exists_succAbove_eq (k := b)
                 (x := σ.toFun (⟨(σ.invFun (succAbove b j)).val, by
                   have := (σ.invFun (succAbove b j)).isLt
                   have hnv : (σ.invFun (succAbove b j)).val ≠ n := fun hv => hne (Fin.ext hv)
                   omega⟩ : Fin n).castSucc)
                 (by
                   intro heq
                   have := σ.bijective.1 (heq.trans hσ.symm)
                   exact finCastSucc_ne_last _ this))
               apply succAbove_inj b
               rw [hspec, hcast, σ.right_inv]⟩
          else Perm.id n
        have hrestrict_inj : ∀ σ1 ∈ K, ∀ σ2 ∈ K, restrict σ1 = restrict σ2 → σ1 = σ2 := by
          intro σ1 h1 σ2 h2 heq
          have hb1 : σ1.toFun (Fin.last n) = b := (hKmem σ1 h1).2
          have hb2 : σ2.toFun (Fin.last n) = b := (hKmem σ2 h2).2
          apply Perm.ext
          intro x
          by_cases hx : x = Fin.last n
          · subst hx; rw [hb1, hb2]
          · have hxlt : x.val < n := by
              have := x.isLt
              have hnv : x.val ≠ n := fun hv => hx (Fin.ext hv)
              omega
            let i : Fin n := ⟨x.val, hxlt⟩
            have hx_eq : x = i.castSucc := Fin.ext rfl
            rw [hx_eq]
            have hri := congrArg (fun τ => τ.toFun i) heq
            simp only [restrict, hb1, hb2, ↓reduceDIte] at hri
            have hs1 := Classical.choose_spec (exists_succAbove_eq (k := b) (x := σ1.toFun i.castSucc) (by
              intro h'; exact finCastSucc_ne_last i (σ1.bijective.1 (h'.trans hb1.symm))))
            have hs2 := Classical.choose_spec (exists_succAbove_eq (k := b) (x := σ2.toFun i.castSucc) (by
              intro h'; exact finCastSucc_ne_last i (σ2.bijective.1 (h'.trans hb2.symm))))
            rw [← hs1, ← hs2, hri]
        have hmap_nodup : ∀ (X : List (Perm (n + 1))), X.Nodup → (∀ σ ∈ X, σ ∈ K) → (X.map restrict).Nodup := by
          intro X hX hXK
          induction X with
          | nil => exact List.nodup_nil
          | cons x xs ihX =>
            have hxs := List.nodup_cons.mp hX
            apply List.nodup_cons.mpr
            refine ⟨?_, ihX hxs.2 (fun y hy => hXK y (by simp [hy]))⟩
            intro hm
            obtain ⟨y, hy, hry⟩ := List.mem_map.mp hm
            have hxy := hrestrict_inj y (hXK y (by simp [hy])) x (hXK x (by simp)) hry
            subst hxy
            exact hxs.1 hy
        have hlen := ih (K.map restrict) (hmap_nodup K hK (fun _ h => h))
        simpa [List.length_map] using hlen)
    rw [natFact, Nat.mul_comm]
    exact hbound

/-- Core functional-graph counting lemma: for any function `f : Fin n → Fin n` and any
    `f`-closed subset `S` of `Fin n` (represented as a `Nodup` list of length `k ≥ 1`),
    any `Nodup` list `L` of functions `λ : Fin n → K` (restricted to `S`, i.e. pairwise
    distinct on `S`) satisfying `∀ i ∈ S, λ i ≠ 0 ∧ (λ i)^2 = λ (f i)` has length `≤ 2 ^ k - 1`. -/
theorem functional_sq_solutions_le {K : Type u} (F : FieldData K) {n : Nat} (f : Fin n → Fin n) :
    ∀ (k : Nat) (S : List (Fin n)), S.Nodup → S.length = k → k ≥ 1 →
      (∀ u ∈ S, f u ∈ S) →
      ∀ (L : List (Fin n → K)),
        (∀ lam ∈ L, ∀ u ∈ S, lam u ≠ F.zero ∧ F.mul (lam u) (lam u) = lam (f u)) →
        (∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≠ j →
          ∃ u ∈ S, L[i] u ≠ L[j] u) →
        L.length ≤ 2 ^ k - 1 := by
  intro k
  -- Strong induction on k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hSnodup hSlen hk hSclosed L hLvalid hLdist
    classical
    -- Check if there exists u ∈ S not in f(S)
    by_cases hleaf : ∃ u ∈ S, ∀ v ∈ S, f v ≠ u
    · -- Case A: u ∈ S is not in f(S). Remove u from S to get S' of length k - 1.
      obtain ⟨u, huS, huNotImg⟩ := hleaf
      let S' := S.filter (fun x => decide (x ≠ u))
      have hS'nodup : S'.Nodup := nodup_filter _ hSnodup
      have hS'mem : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ≠ u := by
        intro x; simp [S', List.mem_filter]
      have hS'closed : ∀ v ∈ S', f v ∈ S' := by
        intro v hv
        have hvS := (hS'mem v).mp hv |>.1
        exact (hS'mem (f v)).mpr ⟨hSclosed v hvS, huNotImg v hvS⟩
      have hS'len : S'.length + 1 = S.length := by
        have hrem : ∀ (M : List (Fin n)), M.Nodup → u ∈ M →
            (M.filter (fun x => decide (x ≠ u))).length + 1 = M.length := by
          intro M hM huM
          induction M with
          | nil => cases huM
          | cons x xs ihM =>
            have hxs := List.nodup_cons.mp hM
            by_cases hxu : x = u
            · subst hxu
              have hnot : ∀ y ∈ xs, y ≠ x := fun y hy heq => hxs.1 (heq ▸ hy)
              have hfilt : xs.filter (fun y => decide (y ≠ x)) = xs :=
                List.filter_eq_self.mpr (fun y hy => decide_eq_true (hnot y hy))
              rw [List.filter_cons]
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hfilt, List.length_cons]
            · have hu_xs : u ∈ xs := by
                rcases List.mem_cons.mp huM with rfl | h
                · exact absurd rfl hxu
                · exact h
              have h1 := ihM hxs.2 hu_xs
              simp [hxu]; omega
        exact hrem S hSnodup huS
      -- Note: S' must be nonempty because f u ∈ S' (since f u ∈ S and f u ≠ u)!
      have hfuS' : f u ∈ S' := (hS'mem (f u)).mpr ⟨hSclosed u huS, huNotImg u huS⟩
      have hk'pos : S'.length ≥ 1 := by
        cases hS'eq : S' with
        | nil => rw [hS'eq] at hfuS'; cases hfuS'
        | cons _ _ => simp
      -- Map L to restriction on S': `lam ↦ S'.map lam : List K`
      -- Every fiber over `S'.map lam` has size ≤ 2 because `lam u` satisfies `(lam u)^2 = lam (f u)`!
      have hLnodup : L.Nodup := (nodup_iff_getElem L).mpr fun i j hi hj hij heq => by
        obtain ⟨w, _, hw⟩ := hLdist i j hi hj hij
        exact hw (congrFun heq w)
      have hbound := nodup_length_le_mul_of_fiber L hLnodup (fun lam => S'.map lam)
        2 (2 ^ S'.length - 1)
        (fun M hM hMmem => by
          -- Lift each tuple in M back to a representative lam ∈ L
          let L' : List (Fin n → K) := M.map (fun t =>
            if h : ∃ lam ∈ L, S'.map lam = t then Classical.choose h else fun _ => F.zero)
          have hL'len : L'.length = M.length := List.length_map ..
          have hL'valid : ∀ lam ∈ L', ∀ v ∈ S', lam v ≠ F.zero ∧ F.mul (lam v) (lam v) = lam (f v) := by
            intro lam hlam v hv
            obtain ⟨t, htM, hteq⟩ := List.mem_map.mp hlam
            have hex := hMmem t htM
            rw [← hteq]
            simp only [hex, ↓reduceDIte]
            exact hLvalid _ (Classical.choose_spec hex).1 v ((hS'mem v).mp hv).1
          have hL'dist : ∀ (i j : Nat) (hi : i < L'.length) (hj : j < L'.length), i ≠ j →
              ∃ v ∈ S', L'[i] v ≠ L'[j] v := by
            intro i j hi hj hij
            have hiM : i < M.length := by simpa [hL'len] using hi
            have hjM : j < M.length := by simpa [hL'len] using hj
            have hneM : M[i] ≠ M[j] := (nodup_iff_getElem M).mp hM i j hiM hjM hij
            have hLi : S'.map L'[i] = M[i] := by
              have hget : L'[i] = (if h : ∃ lam ∈ L, S'.map lam = M[i] then Classical.choose h else fun _ => F.zero) := by
                simp [L']
              rw [hget]
              have hex := hMmem M[i] (List.getElem_mem hiM)
              simp only [hex, ↓reduceDIte]
              exact (Classical.choose_spec hex).2
            have hLj : S'.map L'[j] = M[j] := by
              have hget : L'[j] = (if h : ∃ lam ∈ L, S'.map lam = M[j] then Classical.choose h else fun _ => F.zero) := by
                simp [L']
              rw [hget]
              have hex := hMmem M[j] (List.getElem_mem hjM)
              simp only [hex, ↓reduceDIte]
              exact (Classical.choose_spec hex).2
            apply Classical.byContradiction
            intro hno
            apply hneM
            rw [← hLi, ← hLj]
            apply List.map_congr_left
            intro v hv
            exact Classical.byContradiction (fun hvne => hno ⟨v, hv, hvne⟩)
          rw [← hL'len]
          exact ih S'.length (by omega) S' hS'nodup rfl hk'pos hS'closed L' hL'valid hL'dist)
        (fun b Flist hFnodup hFmem => by
          -- Every two elements of Flist agree on S', hence agree at f u ∈ S', so their values at u
          -- have the same square! Thus Flist has length ≤ 2!
          have hagree_S' : ∀ lam1 ∈ Flist, ∀ lam2 ∈ Flist, ∀ v ∈ S', lam1 v = lam2 v := by
            intro lam1 h1 lam2 h2 v hv
            have hmap12 : S'.map lam1 = S'.map lam2 := (hFmem lam1 h1).2.trans (hFmem lam2 h2).2.symm
            -- Extract index of v in S'
            obtain ⟨idx, hidx, hvidx⟩ := List.getElem_of_mem hv
            have hm1 : (S'.map lam1)[idx]'(by simp [hidx]) = lam1 v := by simp [hvidx]
            have hm2 : (S'.map lam2)[idx]'(by simp [hidx]) = lam2 v := by simp [hvidx]
            rw [← hm1, ← hm2]
            simp [hmap12]
          have hdist_u : ∀ lam1 ∈ Flist, ∀ lam2 ∈ Flist, lam1 u = lam2 u → lam1 = lam2 := by
            intro lam1 h1 lam2 h2 hu_eq
            apply Classical.byContradiction
            intro hne
            -- Find indices of lam1, lam2 in L
            obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem (hFmem lam1 h1).1
            obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem (hFmem lam2 h2).1
            have hij : i ≠ j := by intro heq; subst heq; exact hne (hLi.symm.trans hLj)
            obtain ⟨w, hwS, hwne⟩ := hLdist i j hi hj hij
            rw [hLi, hLj] at hwne
            by_cases hwu : w = u
            · subst hwu; exact hwne hu_eq
            · exact hwne (hagree_S' lam1 h1 lam2 h2 w ((hS'mem w).mpr ⟨hwS, hwu⟩))
          cases Flist with
          | nil => simp
          | cons a as =>
            cases as with
            | nil => simp
            | cons c cs =>
              cases cs with
              | nil => simp
              | cons d ds =>
                -- Three distinct elements a, c, d all have the same square at u!
                have hsq_ac : F.mul (a u) (a u) = F.mul (c u) (c u) := by
                  rw [(hLvalid a (hFmem a (by simp)).1 u huS).2,
                      (hLvalid c (hFmem c (by simp)).1 u huS).2]
                  exact hagree_S' a (by simp) c (by simp) (f u) hfuS'
                have hsq_ad : F.mul (a u) (a u) = F.mul (d u) (d u) := by
                  rw [(hLvalid a (hFmem a (by simp)).1 u huS).2,
                      (hLvalid d (hFmem d (by simp)).1 u huS).2]
                  exact hagree_S' a (by simp) d (by simp) (f u) hfuS'
                have hac_ne : a u ≠ c u := fun h =>
                  (List.nodup_cons.mp hFnodup).1 (by rw [hdist_u a (by simp) c (by simp) h]; simp)
                have had_ne : a u ≠ d u := fun h =>
                  (List.nodup_cons.mp hFnodup).1 (by rw [hdist_u a (by simp) d (by simp) h]; simp)
                have hcd_ne : c u ≠ d u := fun h =>
                  (List.nodup_cons.mp (List.nodup_cons.mp hFnodup).2).1
                    (by rw [hdist_u c (by simp) d (by simp) h]; simp)
                rcases F.sq_eq_sq_imp hsq_ac.symm with h1 | h1
                · exact absurd h1.symm hac_ne
                · rcases F.sq_eq_sq_imp hsq_ad.symm with h2 | h2
                  · exact absurd h2.symm had_ne
                  · exact absurd (h1.trans h2.symm) hcd_ne)
      have hpow_ge : 2 ^ S'.length ≥ 1 := Nat.one_le_pow S'.length 2 (by omega)
      have hk_eq : k = S'.length + 1 := by omega
      rw [hk_eq, Nat.pow_succ, Nat.mul_two]
      omega
    · -- Case B: f maps S surjectively onto S, hence bijectively on S!
      have hSsurj : ∀ u ∈ S, ∃ v ∈ S, f v = u := by
        intro u hu
        apply Classical.byContradiction
        intro hno
        exact hleaf ⟨u, hu, fun v hv hfv => hno ⟨v, hv, hfv⟩⟩
      -- f is injective on S (surjective on finite Nodup list S)
      have hSinj : ∀ v1 ∈ S, ∀ v2 ∈ S, f v1 = f v2 → v1 = v2 := by
        intro v1 hv1 v2 hv2 heq
        apply Classical.byContradiction
        intro hne
        -- Then S.filter (· ≠ v1) has length k - 1, yet f maps it surjectively onto S of length k!
        let S1 := S.filter (fun x => decide (x ≠ v1))
        have hS1len : S1.length < S.length := by
          have hrem : ∀ (M : List (Fin n)), v1 ∈ M → (M.filter (fun x => decide (x ≠ v1))).length < M.length := by
            intro M hM
            induction M with
            | nil => cases hM
            | cons x xs ihM =>
              rcases List.mem_cons.mp hM with rfl | h
              · rw [List.filter_cons]
                simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                have := List.length_filter_le (fun y => decide (¬ y = v1)) xs
                omega
              · rw [List.filter_cons]
                by_cases hx : x ≠ v1
                · rw [decide_eq_true hx]
                  simp only [↓reduceIte, List.length_cons]
                  have := ihM h; omega
                · rw [decide_eq_false hx]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  have := List.length_filter_le (fun y => decide (y ≠ v1)) xs
                  omega
          exact hrem S hv1
        -- Every u ∈ S is in S1.map f
        have hsub_in : ∀ u ∈ S, u ∈ S1.map f := by
          intro u hu
          obtain ⟨v, hvS, hfv⟩ := hSsurj u hu
          by_cases hvv1 : v = v1
          · subst hvv1
            exact List.mem_map.mpr ⟨v2, List.mem_filter.mpr ⟨hv2, decide_eq_true (Ne.symm hne)⟩, heq.symm.trans hfv⟩
          · exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hvS, decide_eq_true hvv1⟩, hfv⟩
        -- A Nodup list S contained in S1.map f has S.length ≤ (S1.map f).length = S1.length
        have hlen_le : ∀ (A B : List (Fin n)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
          intro A
          induction A with
          | nil => intro _ _ _; simp
          | cons a as ihA =>
            intro B hA hAB
            have haB : a ∈ B := hAB a (by simp)
            have has := List.nodup_cons.mp hA
            have hB'len : (B.erase a).length + 1 = B.length := by
              have h1 := List.length_erase_of_mem haB
              have hpos : B.length ≥ 1 := by
                cases B with
                | nil => cases haB
                | cons _ _ => simp
              omega
            have hsubB' : ∀ x ∈ as, x ∈ B.erase a := by
              intro x hx
              have hxa : x ≠ a := fun h => has.1 (h ▸ hx)
              exact (List.mem_erase_of_ne hxa).mpr (hAB x (by simp [hx]))
            have hle := ihA (B.erase a) has.2 hsubB'
            simp only [List.length_cons]
            omega
        have hle := hlen_le S (S1.map f) hSnodup hsub_in
        rw [List.length_map] at hle
        omega
      -- Pick any u0 ∈ S; since f is bijective on S, its forward orbit is a cycle O of length Lc ≥ 1
      have hSne : S ≠ [] := by intro h; rw [h] at hSlen; simp at hSlen; omega
      cases hScons : S with
      | nil => exact absurd hScons hSne
      | cons u0 _ =>
        have hu0S : u0 ∈ S := by rw [hScons]; simp
        let iter : Nat → Fin n := fun m => Nat.rec u0 (fun _ x => f x) m
        have hiter_S : ∀ m, iter m ∈ S := by
          intro m
          induction m with
          | zero => exact hu0S
          | succ m ihm => exact hSclosed _ ihm
        have hex_ret : ∃ m : Nat, m ≥ 1 ∧ m ≤ k ∧ iter m = u0 := by
          have hnot_nodup : ¬ (List.ofFn (fun i : Fin (k + 1) => iter i.val)).Nodup := by
            intro hnd
            have hlen_le : ∀ (A B : List (Fin n)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
              intro A
              induction A with
              | nil => intro _ _ _; simp
              | cons a as ihA =>
                intro B hA hAB
                have haB : a ∈ B := hAB a (by simp)
                have has := List.nodup_cons.mp hA
                have hB'len : (B.erase a).length + 1 = B.length := by
                  have h1 := List.length_erase_of_mem haB
                  have hpos : B.length ≥ 1 := by
                    cases B with
                    | nil => cases haB
                    | cons _ _ => simp
                  omega
                have hsubB' : ∀ x ∈ as, x ∈ B.erase a := by
                  intro x hx
                  have hxa : x ≠ a := fun h => has.1 (h ▸ hx)
                  exact (List.mem_erase_of_ne hxa).mpr (hAB x (by simp [hx]))
                have hle := ihA (B.erase a) has.2 hsubB'
                simp only [List.length_cons]
                omega
            have hle := hlen_le (List.ofFn (fun i : Fin (k + 1) => iter i.val)) S hnd (by
              intro x hx
              obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
              exact hiter_S i.val)
            rw [List.length_ofFn, hSlen] at hle
            omega
          have hex_ab : ∃ a b : Nat, a < b ∧ b ≤ k ∧ iter a = iter b := by
            apply Classical.byContradiction
            intro hno
            apply hnot_nodup
            apply (nodup_iff_getElem _).mpr
            intro i j hi hj hij heq
            rw [List.getElem_ofFn, List.getElem_ofFn] at heq
            rw [List.length_ofFn] at hi hj
            by_cases hlt : i < j
            · exact hno ⟨i, j, hlt, by omega, heq⟩
            · exact hno ⟨j, i, by omega, by omega, heq.symm⟩
          obtain ⟨a, b, hab, hbk, heq⟩ := hex_ab
          have hcancel : ∀ r d, iter r = iter (r + d) → iter 0 = iter d := by
            intro r
            induction r with
            | zero => intro d hd; simpa using hd
            | succ r ihr =>
              intro d hd
              rw [Nat.succ_add] at hd
              exact ihr d (hSinj (iter r) (hiter_S r) (iter (r + d)) (hiter_S (r + d)) hd)
          have hba : a + (b - a) = b := by omega
          rw [← hba] at heq
          exact ⟨b - a, by omega, by omega, (hcancel a (b - a) heq).symm⟩
        -- Well-ordering principle on Nat: extract smallest Lc ≥ 1 with Lc ≤ k and iter Lc = u0
        have hwell : ∃ Lc : Nat, (Lc ≥ 1 ∧ Lc ≤ k ∧ iter Lc = u0) ∧
            ∀ m, 1 ≤ m → m < Lc → iter m ≠ u0 := by
          have hgen : ∀ (M : Nat), (M ≥ 1 ∧ M ≤ k ∧ iter M = u0) →
              ∃ Lc : Nat, (Lc ≥ 1 ∧ Lc ≤ k ∧ iter Lc = u0) ∧ ∀ m, 1 ≤ m → m < Lc → iter m ≠ u0 := by
            intro M
            induction M using Nat.strongRecOn with
            | ind M ihM =>
              intro hM
              by_cases hex : ∃ m, 1 ≤ m ∧ m < M ∧ iter m = u0
              · obtain ⟨m, hm1, hmlt, hmeq⟩ := hex
                exact ihM m hmlt ⟨hm1, by omega, hmeq⟩
              · exact ⟨M, hM, fun m hm1 hmlt hmeq => hex ⟨m, hm1, hmlt, hmeq⟩⟩
          obtain ⟨M, hM⟩ := hex_ret
          exact hgen M hM
        obtain ⟨Lc, ⟨hLc_pos, hLc_le, hLc_eq⟩, hLc_min⟩ := hwell
        -- The cycle O = List.ofFn (fun i : Fin Lc => iter i.val) is Nodup, length Lc, subset of S
        let O : List (Fin n) := List.ofFn (fun i : Fin Lc => iter i.val)
        have hOnodup : O.Nodup := by
          apply (nodup_iff_getElem O).mpr
          intro i j hi hj hij heq
          have hEq : iter i = iter j := by simpa [O, List.getElem_ofFn] using heq
          rw [List.length_ofFn] at hi hj
          have hcancel : ∀ r d, iter r = iter (r + d) → iter 0 = iter d := by
            intro r
            induction r with
            | zero => intro d hd; simpa using hd
            | succ r ihr =>
              intro d hd
              rw [Nat.succ_add] at hd
              exact ihr d (hSinj (iter r) (hiter_S r) (iter (r + d)) (hiter_S (r + d)) hd)
          by_cases hlt : i < j
          · have hji : i + (j - i) = j := by omega
            rw [← hji] at hEq
            exact hLc_min (j - i) (by omega) (by omega) (hcancel i (j - i) hEq).symm
          · have hij' : j + (i - j) = i := by omega
            have hEq' := hEq.symm
            rw [← hij'] at hEq'
            exact hLc_min (i - j) (by omega) (by omega) (hcancel j (i - j) hEq').symm
        have hOlen : O.length = Lc := List.length_ofFn ..
        have hOsub : ∀ x ∈ O, x ∈ S := by
          intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hiter_S i.val
        have hOclosed : ∀ x ∈ O, f x ∈ O := by
          intro x hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          by_cases hlt : i.val + 1 < Lc
          · exact List.mem_ofFn.mpr ⟨⟨i.val + 1, hlt⟩, rfl⟩
          · have heq : i.val + 1 = Lc := by omega
            change iter (i.val + 1) ∈ O
            rw [heq, hLc_eq]
            exact List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
        -- For every valid lam ∈ L: lam (iter m) = (lam u0)^(2^m), and (lam u0)^(2^Lc - 1) = 1!
        have hlam_iter : ∀ lam ∈ L, ∀ m, lam (iter m) = F.pow (lam u0) (2 ^ m) := by
          intro lam hlam m
          induction m with
          | zero => rw [Nat.pow_zero, F.pow_one]; rfl
          | succ m ihm =>
            change lam (f (iter m)) = F.pow (lam u0) (2 ^ (m + 1))
            rw [← (hLvalid lam hlam (iter m) (hiter_S m)).2, ihm, Nat.pow_succ, Nat.mul_two, F.pow_add]
        have hlam_root : ∀ lam ∈ L, F.pow (lam u0) (2 ^ Lc - 1) = F.one := by
          intro lam hlam
          have h1 := hlam_iter lam hlam Lc
          rw [hLc_eq] at h1
          have hge : 2 ^ Lc ≥ 2 := by
            calc 2 ^ Lc ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hLc_pos
              _ = 2 := rfl
          have hsplit : 2 ^ Lc = (2 ^ Lc - 1) + 1 := by omega
          rw [hsplit, F.pow_add, F.pow_one] at h1
          have h2 : F.mul (F.pow (lam u0) (2 ^ Lc - 1)) (lam u0) = F.mul F.one (lam u0) := by
            rw [F.one_mul]; exact h1.symm
          exact F.mul_right_cancel (hLvalid lam hlam u0 hu0S).1 h2
        have hLnodup : L.Nodup := (nodup_iff_getElem L).mpr fun i j hi hj hij heq => by
          obtain ⟨w, _, hw⟩ := hLdist i j hi hj hij
          exact hw (congrFun heq w)
        -- Split into `S' = S \ O` empty (Lc = k) or nonempty (Lc < k)
        let S' := S.filter (fun x => decide (x ∉ O))
        have hS'nodup : S'.Nodup := nodup_filter _ hSnodup
        have hS'mem : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ∉ O := by
          intro x; simp [S', List.mem_filter]
        have hS'len : S'.length + Lc = k := by
          -- Since O ⊆ S and both are Nodup, (S.filter (· ∈ O)).length = O.length = Lc
          have hpart : ∀ (M : List (Fin n)), (M.filter (fun x => decide (x ∉ O))).length +
              (M.filter (fun x => decide (x ∈ O))).length = M.length := by
            intro M
            induction M with
            | nil => simp
            | cons x xs ihM =>
              rw [List.filter_cons, List.filter_cons]
              by_cases hx : x ∈ O
              · have h1 : decide (x ∉ O) = false := decide_eq_false (fun h => h hx)
                have h2 : decide (x ∈ O) = true := decide_eq_true hx
                rw [h1, h2]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                omega
              · have h1 : decide (x ∉ O) = true := decide_eq_true hx
                have h2 : decide (x ∈ O) = false := decide_eq_false hx
                rw [h1, h2]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                omega
          have hfiltO : (S.filter (fun x => decide (x ∈ O))).length = O.length := by
            have hle1 : ∀ (A B : List (Fin n)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
              intro A
              induction A with
              | nil => intro _ _ _; simp
              | cons a as ihA =>
                intro B hA hAB
                have haB : a ∈ B := hAB a (by simp)
                have has := List.nodup_cons.mp hA
                have hB'len : (B.erase a).length + 1 = B.length := by
                  have h1 := List.length_erase_of_mem haB
                  have hpos : B.length ≥ 1 := by
                    cases B with
                    | nil => cases haB
                    | cons _ _ => simp
                  omega
                have hsubB' : ∀ x ∈ as, x ∈ B.erase a := by
                  intro x hx
                  have hxa : x ≠ a := fun h => has.1 (h ▸ hx)
                  exact (List.mem_erase_of_ne hxa).mpr (hAB x (by simp [hx]))
                have hle := ihA (B.erase a) has.2 hsubB'
                simp only [List.length_cons]
                omega
            have h1 := hle1 (S.filter (fun x => decide (x ∈ O))) O (nodup_filter _ hSnodup)
              (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
            have h2 := hle1 O (S.filter (fun x => decide (x ∈ O))) hOnodup
              (fun x hx => List.mem_filter.mpr ⟨hOsub x hx, decide_eq_true hx⟩)
            omega
          have hp := hpart S
          rw [hfiltO, hOlen, hSlen] at hp
          exact hp
        have hS'closed : ∀ v ∈ S', f v ∈ S' := by
          intro v hv
          have hvS := (hS'mem v).mp hv |>.1
          have hvO := (hS'mem v).mp hv |>.2
          refine (hS'mem (f v)).mpr ⟨hSclosed v hvS, ?_⟩
          intro hfvO
          -- Since f is bijective on O (every element of O has a preimage in O), hSinj gives v ∈ O!
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp hfvO
          -- Find predecessor of iter i.val in O
          let pred : Fin n := if i.val = 0 then iter (Lc - 1) else iter (i.val - 1)
          have hpredO : pred ∈ O := by
            by_cases hi0 : i.val = 0
            · simp only [pred, hi0, ↓reduceIte]; exact List.mem_ofFn.mpr ⟨⟨Lc - 1, by omega⟩, rfl⟩
            · simp only [pred, hi0, ↓reduceIte]; exact List.mem_ofFn.mpr ⟨⟨i.val - 1, by omega⟩, rfl⟩
          have hfpred : f pred = iter i.val := by
            by_cases hi0 : i.val = 0
            · simp only [pred, hi0, ↓reduceIte]
              change iter ((Lc - 1) + 1) = iter 0
              have h1 : (Lc - 1) + 1 = Lc := by omega
              rw [h1, hLc_eq]; rfl
            · simp only [pred, hi0, ↓reduceIte]
              change iter ((i.val - 1) + 1) = iter i.val
              have h1 : (i.val - 1) + 1 = i.val := by omega
              rw [h1]
          have hvp : v = pred := hSinj v hvS pred (hOsub pred hpredO) (hi.symm.trans hfpred.symm)
          rw [hvp] at hvO
          exact hvO hpredO
        -- Now map L by `lam ↦ lam u0`! The image has size ≤ 2^Lc - 1 by `roots_of_unity_card_le`!
        have h2Lc_ge : 2 ^ Lc - 1 ≥ 1 := by
          have : 2 ^ Lc ≥ 2 := by
            calc 2 ^ Lc ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hLc_pos
              _ = 2 := rfl
          omega
        by_cases hS'empty : S'.length = 0
        · -- Then S = O, so L maps injectively into roots of x^(2^Lc - 1) = 1!
          have hLc_eq_k : Lc = k := by omega
          have hall_in_O : ∀ x ∈ S, x ∈ O := by
            intro x hx
            apply Classical.byContradiction
            intro hxO
            have hm : x ∈ S' := (hS'mem x).mpr ⟨hx, hxO⟩
            cases hS'eq : S' with
            | nil => rw [hS'eq] at hm; cases hm
            | cons _ _ => rw [hS'eq] at hS'empty; simp at hS'empty
          have hbound := nodup_length_le_mul_of_fiber L hLnodup (fun lam => lam u0)
            1 (2 ^ Lc - 1)
            (fun M hM hMmem => F.roots_of_unity_card_le (2 ^ Lc - 1) h2Lc_ge M hM (fun x hx => by
              obtain ⟨lam, hlam, rfl⟩ := hMmem x hx
              exact hlam_root lam hlam))
            (fun b Flist hFnodup hFmem => by
              cases Flist with
              | nil => simp
              | cons a as =>
                cases as with
                | nil => simp
                | cons c cs =>
                  have haL := (hFmem a (by simp)).1
                  have hcL := (hFmem c (by simp)).1
                  have hab : a u0 = c u0 := (hFmem a (by simp)).2.trans (hFmem c (by simp)).2.symm
                  obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem haL
                  obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hcL
                  have hij : i ≠ j := by
                    intro h; subst h
                    exact (List.nodup_cons.mp hFnodup).1 (by rw [hLi.symm.trans hLj]; simp)
                  obtain ⟨w, hwS, hwne⟩ := hLdist i j hi hj hij
                  rw [hLi, hLj] at hwne
                  obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp (hall_in_O w hwS)
                  rw [hlam_iter a haL idx.val, hlam_iter c hcL idx.val, hab] at hwne
                  exact absurd rfl hwne)
          rw [Nat.one_mul, hLc_eq_k] at hbound
          exact hbound
        · -- S' is nonempty of length k - Lc < k!
          -- Each fiber over `lam u0` has all elements agreeing on O, hence pairwise distinct on S'!
          -- By IH, each fiber has length ≤ 2^(S'.length) - 1!
          have hS'pos : S'.length ≥ 1 := by omega
          have hbound := nodup_length_le_mul_of_fiber L hLnodup (fun lam => lam u0)
            (2 ^ S'.length - 1) (2 ^ Lc - 1)
            (fun M hM hMmem => F.roots_of_unity_card_le (2 ^ Lc - 1) h2Lc_ge M hM (fun x hx => by
              obtain ⟨lam, hlam, rfl⟩ := hMmem x hx
              exact hlam_root lam hlam))
            (fun b Flist hFnodup hFmem => by
              apply ih S'.length (by omega) S' hS'nodup rfl hS'pos hS'closed Flist
              · intro lam hlam v hv
                exact hLvalid lam (hFmem lam hlam).1 v ((hS'mem v).mp hv).1
              · intro i j hi hj hij
                have hFi := List.getElem_mem hi
                have hFj := List.getElem_mem hj
                have hneF : Flist[i] ≠ Flist[j] := (nodup_iff_getElem Flist).mp hFnodup i j hi hj hij
                obtain ⟨iL, hiL, hLiL⟩ := List.getElem_of_mem (hFmem Flist[i] hFi).1
                obtain ⟨jL, hjL, hLjL⟩ := List.getElem_of_mem (hFmem Flist[j] hFj).1
                have hijL : iL ≠ jL := by intro h; subst h; exact hneF (hLiL.symm.trans hLjL)
                obtain ⟨w, hwS, hwne⟩ := hLdist iL jL hiL hjL hijL
                rw [hLiL, hLjL] at hwne
                have hwNotO : w ∉ O := by
                  intro hwO
                  obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hwO
                  have hab : Flist[i] u0 = Flist[j] u0 :=
                    (hFmem Flist[i] hFi).2.trans (hFmem Flist[j] hFj).2.symm
                  rw [hlam_iter Flist[i] (hFmem Flist[i] hFi).1 idx.val,
                      hlam_iter Flist[j] (hFmem Flist[j] hFj).1 idx.val, hab] at hwne
                  exact hwne rfl
                exact ⟨w, (hS'mem w).mpr ⟨hwS, hwNotO⟩, hwne⟩)
          -- (2^(S'.length) - 1) * (2^Lc - 1) ≤ 2^(S'.length + Lc) - 1 = 2^k - 1
          have hmul_le : (2 ^ S'.length - 1) * (2 ^ Lc - 1) ≤ 2 ^ k - 1 := by
            have ha : 2 ^ S'.length ≥ 2 := by
              calc 2 ^ S'.length ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hS'pos
                _ = 2 := rfl
            have hb : 2 ^ Lc ≥ 2 := by
              calc 2 ^ Lc ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hLc_pos
                _ = 2 := rfl
            have hpow : 2 ^ S'.length * 2 ^ Lc = 2 ^ k := by
              rw [← Nat.pow_add, hS'len]
            have h1 : (2 ^ S'.length - 1) * (2 ^ Lc - 1) + 1 ≤ 2 ^ S'.length * 2 ^ Lc := by
              -- (a - 1)(b - 1) + 1 = ab - a - b + 2 ≤ ab since a + b ≥ 4 > 2
              have hsub1 : (2 ^ S'.length - 1) * (2 ^ Lc - 1) + (2 ^ S'.length - 1) = (2 ^ S'.length - 1) * 2 ^ Lc := by
                rw [← Nat.mul_succ]; congr 1; omega
              have hsub2 : (2 ^ S'.length - 1) * 2 ^ Lc + 2 ^ Lc = 2 ^ S'.length * 2 ^ Lc := by
                rw [← Nat.succ_mul]; congr 1; omega
              omega
            omega
          exact Nat.le_trans hbound hmul_le

/-- **Theorem 4a (Universal Diagonal Automorphism Bound)**:
    For ANY field `K` and ANY perfect `n`-dimensional evolution `K`-algebra `A` (`n ≥ 1`),
    any `Nodup` list of diagonal automorphisms of `A` has length `≤ 2 ^ n - 1`. -/
theorem perfect_diag_card_bound {K : Type u} (F : FieldData K) {n : Nat} (hn : n ≥ 1)
    {A : EvoAlg K F n} (hperf : A.IsPerfect) (L : List (EvoAlg.DiagAut A)) (hL : L.Nodup) :
    L.length ≤ 2 ^ n - 1 := by
  -- Every row of A.mat is nonzero, giving f : Fin n → Fin n with A.mat i (f i) ≠ 0
  have hrow_ne : ∀ i : Fin n, ∃ j : Fin n, A.mat i j ≠ F.zero := by
    intro i
    apply Classical.byContradiction
    intro hall
    have h0 : ∀ j, A.mat i j = F.zero := fun j =>
      Classical.byContradiction (fun hj => hall ⟨j, hj⟩)
    have hker := (F.matVec_inj_iff_ker_trivial A.mat).mp hperf.1
    have hzero : F.matVec A.mat (EvoAlg.basisVec F n i) = fun _ => F.zero := by
      rw [EvoAlg.matVec_basisVec]; exact funext h0
    have hbe := congrFun (hker _ hzero) i
    simp [EvoAlg.basisVec] at hbe
    exact F.one_ne_zero hbe
  let f : Fin n → Fin n := fun i => Classical.choose (hrow_ne i)
  have hf_ne : ∀ i, A.mat i (f i) ≠ F.zero := fun i => Classical.choose_spec (hrow_ne i)
  let S : List (Fin n) := List.ofFn (fun i : Fin n => i)
  have hSnodup : S.Nodup := by
    apply (nodup_iff_getElem S).mpr
    intro i j hi hj hij heq
    simp [S, List.getElem_ofFn] at heq
    exact hij heq
  have hSlen : S.length = n := List.length_ofFn ..
  have hSmem : ∀ i : Fin n, i ∈ S := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have hbound := functional_sq_solutions_le F f n S hSnodup hSlen hn (fun u _ => hSmem (f u))
    (L.map EvoAlg.DiagAut.lam)
    (fun lam hlam u _ => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hlam
      exact ⟨d.ne_zero u, d.compat u (f u) (hf_ne u)⟩)
    (fun i j hi hj hij => by
      rw [List.length_map] at hi hj
      have hne : L[i] ≠ L[j] := (nodup_iff_getElem L).mp hL i j hi hj hij
      have hex : ∃ u : Fin n, L[i].lam u ≠ L[j].lam u := by
        apply Classical.byContradiction
        intro hno
        apply hne
        exact EvoAlg.DiagAut.ext (fun u => Classical.byContradiction (fun hu => hno ⟨u, hu⟩))
      obtain ⟨u, hu⟩ := hex
      exact ⟨u, hSmem u, by simpa using hu⟩)
  simpa [List.length_map] using hbound

/-- **Theorem 4b (Universal Perfect-Algebra Automorphism Order Bound)**:
    For ANY field `K` and ANY perfect `n`-dimensional evolution `K`-algebra `A` (`n ≥ 1`),
    any `Nodup` list of automorphisms of `A` has length `≤ (2 ^ n - 1) * n!`.
    Consequently, `(2 ^ μ_K^perf(G) - 1) * (μ_K^perf(G))! ≥ |G|`. -/
theorem perfect_aut_card_bound {K : Type u} (F : FieldData K) {n : Nat} (hn : n ≥ 1)
    {A : EvoAlg K F n} (hperf : A.IsPerfect) (L : List (EvoAlg.EvoAut A)) (hL : L.Nodup) :
    L.length ≤ (2 ^ n - 1) * natFact n := by
  let ρ : EvoAlg.EvoAut A → Perm n := fun φ =>
    Classical.choose (EvoAlg.perfect_aut_monomial hperf φ)
  have hρ_spec : ∀ φ, ∃ lam : Fin n → K, (∀ i, lam i ≠ F.zero) ∧
      (∀ i k, φ.gl.mat i k = if k = (ρ φ).toFun i then lam i else F.zero) ∧
      (∀ i j, F.mul (A.mat i j) (lam j) = F.mul (F.mul (lam i) (lam i)) (A.mat ((ρ φ).toFun i) ((ρ φ).toFun j))) :=
    fun φ => Classical.choose_spec (EvoAlg.perfect_aut_monomial hperf φ)
  apply nodup_length_le_mul_of_fiber L hL ρ (2 ^ n - 1) (natFact n)
  · intro M hM _
    exact perm_card_le_factorial n M hM
  · intro σ Klist hKnodup hKmem
    cases Klist with
    | nil => simp
    | cons φ0 rest =>
      -- Map each φ ∈ φ0 :: rest to a diagonal automorphism `lam_φ / lam_φ0`!
      obtain ⟨lam0, hlam0, hP0, hC0⟩ := hρ_spec φ0
      have hρ0 : ρ φ0 = σ := (hKmem φ0 (by simp)).2
      classical
      let toDiag : EvoAlg.EvoAut A → EvoAlg.DiagAut A := fun φ =>
        if hρ : ρ φ = σ then
          let lamφ := Classical.choose (hρ_spec φ)
          have hspec := Classical.choose_spec (hρ_spec φ)
          ⟨fun i => F.mul (lamφ i) (F.inv (lam0 i)),
           fun i h0 => by
             rcases (F.mul_eq_zero_iff _ _).mp h0 with h1 | h2
             · exact hspec.1 i h1
             · exact F.inv_ne_zero (hlam0 i) h2,
           fun i j hmij => by
             have h1 : F.mul (A.mat i j) (lamφ j) = F.mul (F.mul (lamφ i) (lamφ i)) (A.mat ((ρ φ).toFun i) ((ρ φ).toFun j)) :=
               hspec.2.2 i j
             have h2 := hC0 i j
             rw [hρ] at h1
             rw [hρ0] at h2
             have hcross : F.mul (F.mul (A.mat i j) (lamφ j)) (F.mul (lam0 i) (lam0 i)) =
                 F.mul (F.mul (A.mat i j) (lam0 j)) (F.mul (lamφ i) (lamφ i)) := by
               rw [h1, h2]
               rw [F.mul_assoc (F.mul (lamφ i) (lamφ i)), F.mul_comm (A.mat (σ.toFun i) (σ.toFun j)),
                   ← F.mul_assoc (F.mul (lamφ i) (lamφ i)),
                   F.mul_assoc (F.mul (lam0 i) (lam0 i)), F.mul_comm (A.mat (σ.toFun i) (σ.toFun j)),
                   ← F.mul_assoc (F.mul (lam0 i) (lam0 i)),
                   F.mul_comm (F.mul (lam0 i) (lam0 i)) (F.mul (lamφ i) (lamφ i))]
             have hcross2 : F.mul (lamφ j) (F.mul (lam0 i) (lam0 i)) =
                 F.mul (lam0 j) (F.mul (lamφ i) (lamφ i)) := by
               apply F.mul_left_cancel hmij
               rw [← F.mul_assoc (A.mat i j) (lamφ j), ← F.mul_assoc (A.mat i j) (lam0 j)]
               exact hcross
             have h3 : F.mul (F.mul (F.mul (lamφ i) (F.inv (lam0 i))) (F.mul (lamφ i) (F.inv (lam0 i))))
                 (F.mul (lam0 j) (F.mul (lam0 i) (lam0 i))) =
                 F.mul (F.mul (lamφ j) (F.inv (lam0 j))) (F.mul (lam0 j) (F.mul (lam0 i) (lam0 i))) := by
               have hL : F.mul (F.mul (F.mul (lamφ i) (F.inv (lam0 i))) (F.mul (lamφ i) (F.inv (lam0 i))))
                   (F.mul (lam0 j) (F.mul (lam0 i) (lam0 i))) =
                   F.mul (lam0 j) (F.mul (lamφ i) (lamφ i)) := by
                 have ha : F.mul (F.mul (lamφ i) (F.inv (lam0 i))) (F.mul (lamφ i) (F.inv (lam0 i))) =
                     F.mul (F.mul (lamφ i) (lamφ i)) (F.mul (F.inv (lam0 i)) (F.inv (lam0 i))) := by
                   rw [F.mul_assoc, ← F.mul_assoc (F.inv (lam0 i)) (lamφ i), F.mul_comm (F.inv (lam0 i)) (lamφ i),
                       F.mul_assoc (lamφ i) (F.inv (lam0 i)), ← F.mul_assoc]
                 have hb : F.mul (F.mul (F.inv (lam0 i)) (F.inv (lam0 i))) (F.mul (lam0 i) (lam0 i)) = F.one := by
                   rw [F.mul_assoc, ← F.mul_assoc (F.inv (lam0 i)) (lam0 i), F.inv_mul _ (hlam0 i),
                       F.one_mul, F.inv_mul _ (hlam0 i)]
                 rw [ha, F.mul_comm (lam0 j) (F.mul (lam0 i) (lam0 i)), ← F.mul_assoc,
                     F.mul_assoc (F.mul (lamφ i) (lamφ i)), hb, F.mul_one, F.mul_comm]
               have hR : F.mul (F.mul (lamφ j) (F.inv (lam0 j))) (F.mul (lam0 j) (F.mul (lam0 i) (lam0 i))) =
                   F.mul (lamφ j) (F.mul (lam0 i) (lam0 i)) := by
                 rw [F.mul_assoc, ← F.mul_assoc (F.inv (lam0 j)) (lam0 j), F.inv_mul _ (hlam0 j), F.one_mul]
               rw [hL, hR]
               exact hcross2.symm
             have hden_ne : F.mul (lam0 j) (F.mul (lam0 i) (lam0 i)) ≠ F.zero := by
               intro h0
               rcases (F.mul_eq_zero_iff _ _).mp h0 with h1 | h2
               · exact hlam0 j h1
               · rcases (F.mul_eq_zero_iff _ _).mp h2 with h3 | h4
                 · exact hlam0 i h3
                 · exact hlam0 i h4
             exact F.mul_right_cancel hden_ne h3⟩
        else ⟨fun _ => F.one, fun _ => F.one_ne_zero, fun _ _ _ => F.one_mul F.one⟩
      have htoDiag_inj : ∀ φ1 ∈ φ0 :: rest, ∀ φ2 ∈ φ0 :: rest, toDiag φ1 = toDiag φ2 → φ1 = φ2 := by
        intro φ1 h1 φ2 h2 heq
        have hρ1 : ρ φ1 = σ := (hKmem φ1 h1).2
        have hρ2 : ρ φ2 = σ := (hKmem φ2 h2).2
        have hlam_eq : ∀ i, Classical.choose (hρ_spec φ1) i = Classical.choose (hρ_spec φ2) i := by
          intro i
          have hd := congrArg (fun d => d.lam i) heq
          simp only [toDiag, hρ1, hρ2, ↓reduceDIte] at hd
          exact F.mul_right_cancel (F.inv_ne_zero (hlam0 i)) hd
        apply EvoAlg.EvoAut.ext
        funext i k
        have hP1 := (Classical.choose_spec (hρ_spec φ1)).2.1 i k
        have hP2 := (Classical.choose_spec (hρ_spec φ2)).2.1 i k
        have hρeq : (ρ φ1).toFun i = (ρ φ2).toFun i := by rw [hρ1, hρ2]
        rw [hP1, hP2, hlam_eq i, hρeq]
      have hmap_nodup : ∀ (X : List (EvoAlg.EvoAut A)), X.Nodup → (∀ φ ∈ X, φ ∈ φ0 :: rest) →
          (X.map toDiag).Nodup := by
        intro X hX hXK
        induction X with
        | nil => exact List.nodup_nil
        | cons x xs ihX =>
          have hxs := List.nodup_cons.mp hX
          apply List.nodup_cons.mpr
          refine ⟨?_, ihX hxs.2 (fun y hy => hXK y (by simp [hy]))⟩
          intro hm
          obtain ⟨y, hy, hry⟩ := List.mem_map.mp hm
          have hxy := htoDiag_inj y (hXK y (by simp [hy])) x (hXK x (by simp)) hry
          subst hxy
          exact hxs.1 hy
      have hlen := perfect_diag_card_bound F hn hperf ((φ0 :: rest).map toDiag)
        (hmap_nodup (φ0 :: rest) hKnodup (fun _ h => h))
      simpa [List.length_map] using hlen

/-- The `n`-dimensional zero-product evolution algebra over `K` (`e_i^2 = 0` for all `i`). -/
def zeroEvoAlg {K : Type u} (F : FieldData K) (n : Nat) : EvoAlg K F n :=
  ⟨fun _ _ => F.zero⟩

/-- **Theorem 6a (Zero-Product Realization of `GL_n(K)`)**:
    For ANY field `K` and ANY `n ≥ 1`, `Aut_K(zeroEvoAlg F n) ≅ GL_n(K)` (with reversed
    matrix multiplication matching composition). Over a finite field `F_q`, this gives
    `μ_{F_q}(GL_n(F_q)) ≤ n`. -/
theorem zero_alg_gl_realization {K : Type u} (F : FieldData K) (n : Nat) :
    Nonempty (GroupIso (EvoAlg.GLMat K F n) (EvoAlg.EvoAut (zeroEvoAlg F n))
      (fun g1 g2 => EvoAlg.GLMat.comp g2 g1) EvoAlg.EvoAut.comp) := by
  let A := zeroEvoAlg F n
  have hmul0 : ∀ x y : Fin n → K, A.mul x y = fun _ => F.zero := by
    intro x y; funext j
    simp only [A, zeroEvoAlg, EvoAlg.mul]
    rw [F.finSum_congr (fun i => F.mul_zero _), F.finSum_const_zero]
  let toFun : EvoAlg.GLMat K F n → EvoAlg.EvoAut A := fun g =>
    ⟨g, fun x y => by rw [hmul0, hmul0, F.matVec_zero]⟩
  let invFun : EvoAlg.EvoAut A → EvoAlg.GLMat K F n := fun φ => φ.gl
  refine ⟨⟨toFun, invFun, fun _ => rfl, fun φ => EvoAlg.EvoAut.ext rfl, fun g1 g2 => ?_⟩⟩
  exact EvoAlg.EvoAut.ext rfl

/-- **Theorem 6b (Universal Finite-Field Upper Bound on `|Aut_K(A)|`)**:
    For ANY finite field `K` of cardinality `q` (witnessed by a `Nodup` enumeration `univK` of length `q`)
    and ANY `n`-dimensional evolution `K`-algebra `A` (perfect or non-perfect!),
    every `Nodup` list of automorphisms of `A` has length `≤ q ^ (n * n)`.
    Hence `|G| ≤ q ^ (μ_{F_q}(G)^2)`. -/
theorem finite_field_aut_card_bound {K : Type u} (F : FieldData K)
    (univK : List K) (huniv : ∀ x : K, x ∈ univK) (q : Nat) (hq : univK.length = q)
    {n : Nat} (A : EvoAlg K F n) (L : List (EvoAlg.EvoAut A)) (hL : L.Nodup) :
    L.length ≤ q ^ (n * n) := by
  -- Helper: any Nodup list of functions `Fin m → K` has length `≤ q ^ m`
  have hfun_bound : ∀ (m : Nat) (M : List (Fin m → K)), M.Nodup → M.length ≤ q ^ m := by
    intro m
    induction m with
    | zero =>
      intro M hM
      cases M with
      | nil => simp
      | cons a as =>
        cases as with
        | nil => simp
        | cons b bs =>
          have hab : a = b := funext (fun i => Fin.elim0 i)
          subst hab
          exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hM).1
    | succ m ihm =>
      intro M hM
      have h1 := nodup_length_le_mul_of_fiber M hM (fun g => g (Fin.last m))
        (q ^ m) q
        (fun B hB _ => by
          -- B is a Nodup list of elements of univK, so B.length ≤ univK.length = q
          have hle : ∀ (X Y : List K), X.Nodup → (∀ x ∈ X, x ∈ Y) → X.length ≤ Y.length := by
            intro X
            induction X with
            | nil => intro _ _ _; simp
            | cons a as ihX =>
              intro Y hX hXY
              have haY : a ∈ Y := hXY a (by simp)
              have has := List.nodup_cons.mp hX
              classical
              have hY'len : (Y.erase a).length + 1 = Y.length := by
                have h1 := List.length_erase_of_mem haY
                have hpos : Y.length ≥ 1 := by
                  cases Y with
                  | nil => cases haY
                  | cons _ _ => simp
                omega
              have hsubY' : ∀ x ∈ as, x ∈ Y.erase a := by
                intro x hx
                have hxa : x ≠ a := fun h => has.1 (h ▸ hx)
                exact (List.mem_erase_of_ne hxa).mpr (hXY x (by simp [hx]))
              have hl := ihX (Y.erase a) has.2 hsubY'
              simp only [List.length_cons]
              omega
          rw [← hq]
          exact hle B univK hB (fun x _ => huniv x))
        (fun b Klist hKnodup hKmem => by
          let rest : (Fin (m + 1) → K) → (Fin m → K) := fun g i => g i.castSucc
          have hrest_inj : ∀ g1 ∈ Klist, ∀ g2 ∈ Klist, rest g1 = rest g2 → g1 = g2 := by
            intro g1 h1 g2 h2 heq
            funext i
            by_cases hi : i = Fin.last m
            · subst hi; exact (hKmem g1 h1).2.trans (hKmem g2 h2).2.symm
            · have hilt : i.val < m := by
                have := i.isLt
                have hnv : i.val ≠ m := fun hv => hi (Fin.ext hv)
                omega
              have hi_eq : i = (⟨i.val, hilt⟩ : Fin m).castSucc := Fin.ext rfl
              rw [hi_eq]
              exact congrFun heq ⟨i.val, hilt⟩
          have hmap_nodup : ∀ (X : List (Fin (m + 1) → K)), X.Nodup → (∀ g ∈ X, g ∈ Klist) →
              (X.map rest).Nodup := by
            intro X hX hXK
            induction X with
            | nil => exact List.nodup_nil
            | cons x xs ihX =>
              have hxs := List.nodup_cons.mp hX
              apply List.nodup_cons.mpr
              refine ⟨?_, ihX hxs.2 (fun y hy => hXK y (by simp [hy]))⟩
              intro hm
              obtain ⟨y, hy, hry⟩ := List.mem_map.mp hm
              have hxy := hrest_inj y (hXK y (by simp [hy])) x (hXK x (by simp)) hry
              subst hxy
              exact hxs.1 hy
          have hl := ihm (Klist.map rest) (hmap_nodup Klist hKnodup (fun _ h => h))
          simpa [List.length_map] using hl)
      rw [Nat.pow_succ]
      exact h1
  -- Flatten `φ ↦ fun (idx : Fin (n * n)) => φ.gl.mat ⟨idx.val / n, _⟩ ⟨idx.val % n, _⟩`
  by_cases hn0 : n = 0
  · subst hn0
    cases L with
    | nil => simp
    | cons a as =>
      cases as with
      | nil => simp
      | cons b bs =>
        have hab : a = b := EvoAlg.EvoAut.ext (funext (fun i => Fin.elim0 i))
        subst hab
        exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hL).1
  · have hn_pos : n > 0 := by omega
    let flat : EvoAlg.EvoAut A → (Fin (n * n) → K) := fun φ idx =>
      φ.gl.mat ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩ ⟨idx.val % n, Nat.mod_lt idx.val hn_pos⟩
    have hflat_inj : Function.Injective flat := by
      intro φ1 φ2 heq
      apply EvoAlg.EvoAut.ext
      funext i j
      have hidx : i.val * n + j.val < n * n := by
        have hi := i.isLt; have hj := j.isLt
        calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
          _ = (i.val + 1) * n := by rw [Nat.succ_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n hi
      have hval := congrFun heq ⟨i.val * n + j.val, hidx⟩
      simp only [flat] at hval
      have hdiv : (i.val * n + j.val) / n = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * n + j.val) % n = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hi_eq : (⟨(i.val * n + j.val) / n, Nat.div_lt_of_lt_mul hidx⟩ : Fin n) = i := Fin.ext hdiv
      have hj_eq : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j := Fin.ext hmod
      rw [hi_eq, hj_eq] at hval
      exact hval
    have hmap_nodup : (L.map flat).Nodup := by
      induction L with
      | nil => exact List.nodup_nil
      | cons x xs ihX =>
        have hxs := List.nodup_cons.mp hL
        apply List.nodup_cons.mpr
        refine ⟨?_, ihX hxs.2⟩
        intro hm
        obtain ⟨y, hy, hry⟩ := List.mem_map.mp hm
        have hxy := hflat_inj hry
        subst hxy
        exact hxs.1 hy
    have hl := hfun_bound (n * n) (L.map flat) hmap_nodup
    simpa [List.length_map] using hl

/-- Upper unitriangular matrices `I + N` (where `N i j = 0` for `j ≤ i`) are always invertible!
    Over `F_q`, there are `q ^ (n * (n - 1) / 2)` distinct upper unitriangular matrices in `GL_n(F_q)`. -/
def isStrictlyUpper {K : Type u} (F : FieldData K) {n : Nat} (N : Fin n → Fin n → K) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → N i j = F.zero

theorem unitriangular_invertible {K : Type u} (F : FieldData K) {n : Nat}
    (N : Fin n → Fin n → K) (hN : isStrictlyUpper F N) :
    ∃ g : EvoAlg.GLMat K F n, g.mat = fun i j => F.add (EvoAlg.matId F n i j) (N i j) := by
  let U : Fin n → Fin n → K := fun i j => F.add (EvoAlg.matId F n i j) (N i j)
  -- First prove matVec U is injective (by induction on i from 0 to n - 1!)
  have hinj : Function.Injective (F.matVec U) := by
    rw [F.matVec_inj_iff_ker_trivial]
    intro x hx
    have hzero : ∀ (k : Nat) (hk : k < n), x ⟨k, hk⟩ = F.zero := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro hk
        have hxj := congrFun hx ⟨k, hk⟩
        simp only [FieldData.matVec] at hxj
        rw [F.finSum_single ⟨k, hk⟩ _ (fun i hi => by
          by_cases hilt : i.val < k
          · have hi0 := ihk i.val hilt i.isLt
            have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
            rw [hi_eq] at hi0
            rw [hi0, F.zero_mul]
          · have hge : k ≤ i.val := by omega
            have hne : i ≠ ⟨k, hk⟩ := hi
            simp only [U, EvoAlg.matId, hne, ↓reduceIte, hN i ⟨k, hk⟩ hge, F.zero_add, F.mul_zero])] at hxj
        simp only [U, EvoAlg.matId, ↓reduceIte, hN ⟨k, hk⟩ ⟨k, hk⟩ (Nat.le_refl k), F.add_zero, F.mul_one] at hxj
        exact hxj
    funext i
    exact hzero i.val i.isLt
  have hbij : IsBijective (F.matVec U) := ⟨hinj, F.matVec_surj_of_inj U hinj⟩
  -- Build inverse matrix V whose i-th row is the unique preimage of basisVec i under matVec U
  let V : Fin n → Fin n → K := fun i => Classical.choose (hbij.2 (EvoAlg.basisVec F n i))
  have hVU_vec : ∀ i, F.matVec U (V i) = EvoAlg.basisVec F n i :=
    fun i => Classical.choose_spec (hbij.2 (EvoAlg.basisVec F n i))
  have hVU : EvoAlg.matMul (F := F) V U = EvoAlg.matId F n := by
    funext i j
    have h := congrFun (hVU_vec i) j
    simpa [EvoAlg.matMul, FieldData.matVec, EvoAlg.basisVec, EvoAlg.matId, eq_comm] using h
  have hUV : EvoAlg.matMul (F := F) U V = EvoAlg.matId F n := by
    funext i j
    have h1 : F.matVec U (F.matVec (EvoAlg.matMul (F := F) U V) (EvoAlg.basisVec F n i)) =
        F.matVec U (EvoAlg.basisVec F n i) := by
      rw [EvoAlg.matVec_matMul, EvoAlg.matMul_assoc, hVU, EvoAlg.matMul_id_right]
    have h2 := hinj h1
    have h3 := congrFun h2 j
    rw [EvoAlg.matVec_basisVec] at h3
    simpa [EvoAlg.basisVec, EvoAlg.matId, eq_comm] using h3
  exact ⟨⟨U, V, hUV, hVU⟩, rfl⟩

/-- **Theorem 6c (Unbounded Separation over Every Finite Field `F_q`)**:
    Over any finite field `K` with `q ≥ 2` elements, `GL_n(K) ≅ Aut_K(zeroEvoAlg F n)` has
    at least `2 ^ (n * (n - 1) / 2)` elements (since `q ≥ 2`), while `μ_{F_q}(GL_n(F_q)) ≤ n`.
    For every `C ≥ 1`, for all sufficiently large `n`, any `m` with `m! ≥ 2 ^ (n * (n - 1) / 2)`
    satisfies `m ≥ C * n`. Hence `sup_G α(G) / μ_{F_q}(G) = ∞` for every finite field `F_q`! -/
theorem finite_field_gl_lower_card {K : Type u} (F : FieldData K) (n : Nat) :
    ∃ L : List (EvoAlg.GLMat K F n), L.Nodup ∧ L.length = 2 ^ (n * (n - 1) / 2) := by
  -- List all strictly upper pairs `(i, j)` with `i.val < j.val`
  let pairs : List (Fin n × Fin n) :=
    (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n => (i, j)))).flatten.filter
      (fun p => decide (p.1.val < p.2.val))
  -- Count pairs: there are `n * (n - 1) / 2` pairs with `i < j`
  have hpairs_nodup : pairs.Nodup := by
    have hflat_nodup : ((List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n => (i, j)))).flatten).Nodup := by
      -- Prove directly via pairwise disjointness
      have hnd : ∀ (m : Nat), ((List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => (i, j)))).flatten).Nodup := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.ofFn_succ, List.flatten_cons]
          have hrow : (List.ofFn (fun j : Fin n => ((0 : Fin (m + 1)), j))).Nodup := by
            apply (nodup_iff_getElem _).mpr
            intro a b ha hb hab heq
            simp [List.getElem_ofFn] at heq
            exact hab heq
          have htail : (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => (i.succ, j)))).flatten.Nodup := by
            -- Inject `(i, j) ↦ (i.succ, j)` on `ihm`
            let shift : Fin m × Fin n → Fin (m + 1) × Fin n := fun p => (p.1.succ, p.2)
            have hshift_inj : Function.Injective shift := by
              intro a b h
              cases a; cases b; simp [shift] at h
              exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h.1)) h.2
            have heq_map : (List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => (i.succ, j)))).flatten =
                ((List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => (i, j)))).flatten).map shift := by
              rw [List.map_flatten, List.map_ofFn]
              apply congrArg List.flatten
              apply congrArg List.ofFn
              funext i
              simp only [Function.comp_apply, List.map_ofFn]
              rfl
            rw [heq_map]
            have hmap_nd : ∀ {α β : Type} (f : α → β) (X : List α), Function.Injective f → X.Nodup → (X.map f).Nodup := by
              intro α β f X hf hX
              induction X with
              | nil => exact List.nodup_nil
              | cons x xs ihX =>
                have hxs := List.nodup_cons.mp hX
                apply List.nodup_cons.mpr
                refine ⟨?_, ihX hxs.2⟩
                intro hm; obtain ⟨y, hy, hry⟩ := List.mem_map.mp hm
                rw [hf hry] at hy; exact hxs.1 hy
            exact hmap_nd shift _ hshift_inj ihm
          rw [List.nodup_append]
          refine ⟨hrow, htail, ?_⟩
          intro x hx1 y hy2 hxy
          subst hxy
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx1
          obtain ⟨row, hrow_mem, hxrow⟩ := List.mem_flatten.mp hy2
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow_mem
          obtain ⟨j', hj'⟩ := List.mem_ofFn.mp hxrow
          have h0 := congrArg (fun p : Fin (m + 1) × Fin n => p.1.val) hj'
          simp at h0
      exact hnd n
    exact nodup_filter _ hflat_nodup
  have hpairs_len : pairs.length = n * (n - 1) / 2 := by
    -- Sum_{i=0}^{n-1} (n - 1 - i) = n * (n - 1) / 2
    have hfilter_flat : ∀ (L : List (List (Fin n × Fin n))) (p : Fin n × Fin n → Bool),
        (L.flatten.filter p).length = (L.map (fun row => (row.filter p).length)).sum := by
      intro L p
      induction L with
      | nil => simp
      | cons r rs ihr =>
        rw [List.flatten_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ihr]
    have hrow_cnt : ∀ (i : Fin n),
        ((List.ofFn (fun j : Fin n => (i, j))).filter (fun p => decide (p.1.val < p.2.val))).length = n - 1 - i.val := by
      intro i
      have hgen : ∀ (m : Nat) (k : Nat),
          ((List.ofFn (fun j : Fin m => j.val)).filter (fun v => decide (k < v))).length = m - (k + 1) := by
        intro m
        induction m with
        | zero => intro k; simp
        | succ m ihm =>
          intro k
          rw [List.ofFn_succ, List.filter_cons]
          have hmap_eq : (List.ofFn (fun j : Fin m => j.succ.val)).filter (fun v => decide (k < v)) =
              ((List.ofFn (fun j : Fin m => j.val)).filter (fun v => decide (k < v + 1))).map (· + 1) := by
            have h1 : List.ofFn (fun j : Fin m => j.succ.val) = (List.ofFn (fun j : Fin m => j.val)).map (· + 1) := by
              rw [List.map_ofFn]; rfl
            rw [h1, List.filter_map]
            rfl
          by_cases hk0 : k = 0
          · subst hk0
            simp only [Fin.val_zero, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hmap_eq, List.length_map]
            have hall : (List.ofFn (fun j : Fin m => j.val)).filter (fun v => decide (0 < v + 1)) =
                List.ofFn (fun j : Fin m => j.val) :=
              List.filter_eq_self.mpr (fun v _ => by simp)
            rw [hall, List.length_ofFn]
            omega
          · have hnot : ¬ (k < 0) := by omega
            simp only [Fin.val_zero, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hmap_eq, List.length_map]
            have hpred : (fun v : Nat => decide (k < v + 1)) = (fun v : Nat => decide (k - 1 < v)) := by
              funext v; simp [show k < v + 1 ↔ k - 1 < v by omega]
            rw [hpred, ihm (k - 1)]
            omega
      have hmap_row : (List.ofFn (fun j : Fin n => (i, j))).filter (fun p => decide (p.1.val < p.2.val)) =
          ((List.ofFn (fun j : Fin n => j)).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)) := by
        have h1 : List.ofFn (fun j : Fin n => (i, j)) = (List.ofFn (fun j : Fin n => j)).map (fun j => (i, j)) := by
          rw [List.map_ofFn]; rfl
        rw [h1, List.filter_map]; rfl
      have hmap_val : ((List.ofFn (fun j : Fin n => j)).filter (fun j => decide (i.val < j.val))).length =
          ((List.ofFn (fun j : Fin n => j.val)).filter (fun v => decide (i.val < v))).length := by
        have h1 : List.ofFn (fun j : Fin n => j.val) = (List.ofFn (fun j : Fin n => j)).map Fin.val := by
          rw [List.map_ofFn]; rfl
        rw [h1, List.filter_map, List.length_map]; rfl
      rw [hmap_row, List.length_map, hmap_val, hgen n i.val]
      omega
    have hsum_tri : ∀ (m : Nat), (List.ofFn (fun i : Fin m => m - 1 - i.val)).sum = m * (m - 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.ofFn_succ, List.sum_cons]
        have htail : List.ofFn (fun i : Fin m => m + 1 - 1 - i.succ.val) =
            List.ofFn (fun i : Fin m => m - 1 - i.val) := by
          congr 1; funext i; simp; omega
        rw [htail, ihm]
        simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
        -- Goal: m + m * (m - 1) / 2 = (m + 1) * m / 2
        have h2 : 2 * m + m * (m - 1) = (m + 1) * m := by
          cases m with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel]
            -- 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1)
            rw [Nat.mul_comm 2 (k + 1), ← Nat.mul_add, Nat.mul_comm]
            congr 1; omega
        have heven : m * (m - 1) % 2 = 0 := by
          cases m with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel]
            have hmod := Nat.mod_two_eq_zero_or_one k
            rcases hmod with hk0 | hk1
            · rw [Nat.mul_mod, hk0]; simp
            · rw [Nat.mul_mod, Nat.add_mod, hk1]
        omega
    change (List.flatten (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n => (i, j)))) |>.filter
      (fun p => decide (p.1.val < p.2.val))).length = n * (n - 1) / 2
    rw [hfilter_flat, List.map_ofFn]
    have hcongr : List.ofFn ((fun row => (row.filter (fun p => decide (p.1.val < p.2.val))).length) ∘
        fun i : Fin n => List.ofFn (fun j : Fin n => (i, j))) =
        List.ofFn (fun i : Fin n => n - 1 - i.val) := by
      apply congrArg List.ofFn
      funext i
      exact hrow_cnt i
    rw [hcongr]
    exact hsum_tri n
  have hsub_len : ∀ ps : List (Fin n × Fin n), (allSubsets ps).length = 2 ^ ps.length := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [allSubsets, List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ, Nat.mul_two]
  let toMat : List (Fin n × Fin n) → Fin n → Fin n → K := fun s i j =>
    if (i, j) ∈ s then F.one else F.zero
  have hsub_all_lt : ∀ (ps : List (Fin n × Fin n)), (∀ p ∈ ps, p.1.val < p.2.val) →
      ∀ s ∈ allSubsets ps, ∀ p ∈ s, p.1.val < p.2.val := by
    intro ps hps
    induction ps with
    | nil => intro s hs p hp; simp [allSubsets] at hs; subst hs; cases hp
    | cons q qs ih =>
      intro s hs p hp
      simp only [allSubsets, List.mem_append, List.mem_map] at hs
      rcases hs with hs | ⟨s', hs', rfl⟩
      · exact ih (fun r hr => hps r (by simp [hr])) s hs p hp
      · rcases List.mem_cons.mp hp with hpq | hp'
        · subst hpq; exact hps p (by simp)
        · exact ih (fun r hr => hps r (by simp [hr])) s' hs' p hp'
  have hsub_dist : ∀ (ps : List (Fin n × Fin n)), ps.Nodup →
      ∀ (i j : Nat) (hi : i < (allSubsets ps).length) (hj : j < (allSubsets ps).length), i ≠ j →
        ∃ p ∈ ps, (p ∈ (allSubsets ps)[i]) ≠ (p ∈ (allSubsets ps)[j]) := by
    intro ps
    induction ps with
    | nil =>
      intro _ i j hi hj hij
      simp [allSubsets] at hi hj; omega
    | cons q qs ih =>
      intro hnd i j hi hj hij
      have hqs := List.nodup_cons.mp hnd
      have hmem_qs : ∀ (ts : List (Fin n × Fin n)) (s : List (Fin n × Fin n)),
          s ∈ allSubsets ts → ∀ p ∈ s, p ∈ ts := by
        intro ts
        induction ts with
        | nil => intro s hs p hp; simp [allSubsets] at hs; subst hs; cases hp
        | cons r rs ihr =>
          intro s hs p hp
          simp only [allSubsets, List.mem_append, List.mem_map] at hs
          rcases hs with hs | ⟨s', hs', rfl⟩
          · exact List.mem_cons_of_mem r (ihr s hs p hp)
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem r (ihr s' hs' p hp')
      by_cases hi1 : i < (allSubsets qs).length <;> by_cases hj1 : j < (allSubsets qs).length
      · obtain ⟨p, hp, hne⟩ := ih hqs.2 i j hi1 hj1 hij
        refine ⟨p, List.mem_cons_of_mem q hp, ?_⟩
        simp only [allSubsets, List.getElem_append_left hi1, List.getElem_append_left hj1]
        exact hne
      · refine ⟨q, List.mem_cons_self .., ?_⟩
        simp only [allSubsets, List.getElem_append_left hi1,
                   List.getElem_append_right (Nat.le_of_not_lt hj1), List.getElem_map]
        have hnot : q ∉ (allSubsets qs)[i] := fun hq => hqs.1 (hmem_qs qs _ (List.getElem_mem hi1) q hq)
        have hin : q ∈ q :: (allSubsets qs)[j - (allSubsets qs).length]'(by simp [allSubsets] at hj; omega) :=
          List.mem_cons_self ..
        intro heq
        exact hnot (heq.mpr hin)
      · refine ⟨q, List.mem_cons_self .., ?_⟩
        simp only [allSubsets, List.getElem_append_right (Nat.le_of_not_lt hi1), List.getElem_map,
                   List.getElem_append_left hj1]
        have hnot : q ∉ (allSubsets qs)[j] := fun hq => hqs.1 (hmem_qs qs _ (List.getElem_mem hj1) q hq)
        have hin : q ∈ q :: (allSubsets qs)[i - (allSubsets qs).length]'(by simp [allSubsets] at hi; omega) :=
          List.mem_cons_self ..
        intro heq
        exact hnot (heq.mp hin)
      · have hi2 : i - (allSubsets qs).length < (allSubsets qs).length := by simp [allSubsets] at hi; omega
        have hj2 : j - (allSubsets qs).length < (allSubsets qs).length := by simp [allSubsets] at hj; omega
        obtain ⟨p, hp, hne⟩ := ih hqs.2 (i - (allSubsets qs).length) (j - (allSubsets qs).length) hi2 hj2 (by omega)
        have hpq : p ≠ q := fun h => hqs.1 (h ▸ hp)
        refine ⟨p, List.mem_cons_of_mem q hp, ?_⟩
        simp only [allSubsets, List.getElem_append_right (Nat.le_of_not_lt hi1),
                   List.getElem_append_right (Nat.le_of_not_lt hj1), List.getElem_map, List.mem_cons]
        intro heq
        apply hne
        exact propext ⟨fun h => (heq.mp (Or.inr h)).resolve_left hpq,
                       fun h => (heq.mpr (Or.inr h)).resolve_left hpq⟩
  have hpairs_lt : ∀ p ∈ pairs, p.1.val < p.2.val := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  classical
  let toGL : List (Fin n × Fin n) → EvoAlg.GLMat K F n := fun s =>
    if hs : isStrictlyUpper F (toMat s) then
      Classical.choose (unitriangular_invertible F (toMat s) hs)
    else EvoAlg.GLMat.id F n
  let L := (allSubsets pairs).map toGL
  refine ⟨L, ?_, ?_⟩
  · apply (nodup_iff_getElem L).mpr
    intro i j hi hj hij heq
    have hi' : i < (allSubsets pairs).length := by simpa [L] using hi
    have hj' : j < (allSubsets pairs).length := by simpa [L] using hj
    obtain ⟨p, hp, hne⟩ := hsub_dist pairs hpairs_nodup i j hi' hj' hij
    have hsu_i : isStrictlyUpper F (toMat (allSubsets pairs)[i]) := by
      intro a b hab
      simp only [toMat]
      have hnot : (a, b) ∉ (allSubsets pairs)[i] := fun hm => by
        have hlt := hsub_all_lt pairs hpairs_lt _ (List.getElem_mem hi') (a, b) hm
        simp at hlt; omega
      simp [hnot]
    have hsu_j : isStrictlyUpper F (toMat (allSubsets pairs)[j]) := by
      intro a b hab
      simp only [toMat]
      have hnot : (a, b) ∉ (allSubsets pairs)[j] := fun hm => by
        have hlt := hsub_all_lt pairs hpairs_lt _ (List.getElem_mem hj') (a, b) hm
        simp at hlt; omega
      simp [hnot]
    have hmat_eq : (toGL (allSubsets pairs)[i]).mat p.1 p.2 = (toGL (allSubsets pairs)[j]).mat p.1 p.2 := by
      have h1 : toGL (allSubsets pairs)[i] = toGL (allSubsets pairs)[j] := by simpa [L] using heq
      exact congrFun (congrFun (congrArg EvoAlg.GLMat.mat h1) p.1) p.2
    simp only [toGL, hsu_i, hsu_j, ↓reduceDIte] at hmat_eq
    rw [Classical.choose_spec (unitriangular_invertible F (toMat (allSubsets pairs)[i]) hsu_i),
        Classical.choose_spec (unitriangular_invertible F (toMat (allSubsets pairs)[j]) hsu_j)] at hmat_eq
    have hpne : p.1 ≠ p.2 := fun h => by have := hpairs_lt p hp; rw [h] at this; omega
    simp only [EvoAlg.matId, hpne, ↓reduceIte, F.zero_add, toMat] at hmat_eq
    by_cases h1 : p ∈ (allSubsets pairs)[i] <;> by_cases h2 : p ∈ (allSubsets pairs)[j]
    · exact hne (propext ⟨fun _ => h2, fun _ => h1⟩)
    · simp only [h1, h2, ↓reduceIte] at hmat_eq; exact F.one_ne_zero hmat_eq
    · simp only [h1, h2, ↓reduceIte] at hmat_eq; exact F.one_ne_zero hmat_eq.symm
    · exact hne (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
  · simp [L, hsub_len, hpairs_len]

/-- Elementary factorial growth lemma: `m! ≤ m ^ m` for all `m`. -/
theorem factorial_le_pow : ∀ m : Nat, natFact m ≤ m ^ m := by
  intro m
  have hgen : ∀ k M : Nat, k ≤ M → natFact k ≤ M ^ k := by
    intro k
    induction k with
    | zero => intro _ _; simp [natFact]
    | succ k ih =>
      intro M hM
      rw [natFact, Nat.pow_succ, Nat.mul_comm (M ^ k) M]
      exact Nat.mul_le_mul hM (ih M (by omega))
  exact hgen m m (Nat.le_refl m)

/-- Unbounded ratio for `GL_n(F_q)`: for every `C ≥ 1`, there exists `N0` such that for every
    `n ≥ N0`, any `m` satisfying `m! ≥ 2 ^ (n * (n - 1) / 2)` must satisfy `m ≥ C * n`. -/
theorem gl_factorial_unbounded_ratio (C : Nat) :
    ∃ N0 : Nat, ∀ n m : Nat, n ≥ N0 → natFact m ≥ 2 ^ (n * (n - 1) / 2) → m ≥ C * n := by
  have hpoly_lt_exp : ∀ d : Nat, ∃ M : Nat, ∀ t : Nat, t ≥ M → t ^ d < 2 ^ t := by
    intro d
    cases d with
    | zero =>
      exact ⟨1, fun t ht => by
        rw [Nat.pow_zero]
        calc 1 < 2 ^ 1 := by omega
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht⟩
    | succ d =>
      have hlin_lt_pow : ∀ a : Nat, a < 2 ^ a := by
        intro a
        induction a with
        | zero => simp
        | succ a iha => rw [Nat.pow_succ, Nat.mul_two]; omega
      have hq_bound : ∀ q : Nat, q ≥ 2 * (d + 1) + 8 → (q + 1) * (d + 1) < 2 ^ q := by
        intro q hq
        have h1 : d + 1 < 2 ^ (d + 1) := hlin_lt_pow (d + 1)
        have hhalf : ∀ r : Nat, r ≥ 4 → 2 * r + 2 ≤ 2 ^ r := by
          intro r hr
          induction r with
          | zero => omega
          | succ r ihr =>
            by_cases hr4 : r < 4
            · have hr3 : r = 3 := by omega
              subst hr3; decide
            · have h := ihr (by omega)
              rw [Nat.pow_succ, Nat.mul_two]; omega
        have hq2 : q + 1 ≤ 2 ^ (q / 2) := by
          have := hhalf (q / 2) (by omega)
          omega
        have hexp : q / 2 + (d + 1) ≤ q := by omega
        calc (q + 1) * (d + 1) < 2 ^ (q / 2) * 2 ^ (d + 1) :=
              Nat.mul_lt_mul_of_le_of_lt hq2 h1 (Nat.one_le_pow _ 2 (by omega))
          _ = 2 ^ (q / 2 + (d + 1)) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hexp
      refine ⟨(2 * (d + 1) + 8) * (d + 1), fun t ht => ?_⟩
      let q := t / (d + 1)
      have hq_ge : q ≥ 2 * (d + 1) + 8 := Nat.le_div_iff_mul_le (by omega) |>.mpr ht
      have ht_lt : t < (q + 1) * (d + 1) := by
        have hmod := Nat.div_add_mod t (d + 1)
        have hmlt := Nat.mod_lt t (by omega : 0 < d + 1)
        have hmul_q : (q + 1) * (d + 1) = (d + 1) * q + (d + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q (d + 1)]
        have hq_def : (d + 1) * q = (d + 1) * (t / (d + 1)) := rfl
        omega
      have ht_lt_pow : t < 2 ^ q := Nat.lt_trans ht_lt (hq_bound q hq_ge)
      have hqmul : q * (d + 1) ≤ t := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le t (d + 1)
      calc t ^ (d + 1) < (2 ^ q) ^ (d + 1) := Nat.pow_lt_pow_left ht_lt_pow (by omega)
        _ = 2 ^ (q * (d + 1)) := (Nat.pow_mul 2 q (d + 1)).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hqmul
  obtain ⟨M2, hM2⟩ := hpoly_lt_exp (2 * C)
  refine ⟨2 * (M2 + 2 * C + 4) + 2, fun n m hn hfac => ?_⟩
  by_cases hC0 : C = 0
  · subst hC0; simp
  apply Classical.byContradiction
  intro hlt
  have hm_lt : m < C * n := by omega
  have hC_pos : C ≥ 1 := by omega
  have hn_pos : n ≥ 1 := by omega
  have hCn_pos : C * n ≥ 1 := Nat.mul_pos hC_pos hn_pos
  have hfac_le : natFact m ≤ (C * n) ^ (C * n) := by
    calc natFact m ≤ m ^ m := factorial_le_pow m
      _ ≤ (C * n) ^ m := Nat.pow_le_pow_left (by omega) m
      _ ≤ (C * n) ^ (C * n) := Nat.pow_le_pow_right hCn_pos (by omega)
  let t := (n - 1) / 2
  have ht_ge_M2 : t ≥ M2 := by omega
  have ht_ge_C : t ≥ 2 * C + 3 := by omega
  have hCn_le_t2 : C * n ≤ t ^ 2 := by
    have hn_le : n ≤ 2 * t + 2 := by omega
    calc C * n ≤ C * (2 * t + 2) := Nat.mul_le_mul_left C hn_le
      _ = 2 * C * t + 2 * C := by
        rw [Nat.mul_add, Nat.mul_comm C (2 * t), Nat.mul_assoc 2 t C, Nat.mul_comm t C,
            ← Nat.mul_assoc 2 C t, Nat.mul_comm C 2]
      _ ≤ 2 * C * t + 3 * t := by omega
      _ = (2 * C + 3) * t := by rw [Nat.add_mul]
      _ ≤ t * t := Nat.mul_le_mul_right t ht_ge_C
      _ = t ^ 2 := by rw [Nat.pow_two]
  have hCnC_lt : (C * n) ^ C < 2 ^ t := by
    calc (C * n) ^ C ≤ (t ^ 2) ^ C := Nat.pow_le_pow_left hCn_le_t2 C
      _ = t ^ (2 * C) := (Nat.pow_mul t 2 C).symm
      _ < 2 ^ t := hM2 t ht_ge_M2
  have hnt_le : n * t ≤ n * (n - 1) / 2 := by
    have h2t : 2 * t ≤ n - 1 := Nat.mul_div_le (n - 1) 2
    have hmul : 2 * (n * t) ≤ n * (n - 1) := by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left n h2t
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
  have hlt_total : (C * n) ^ (C * n) < 2 ^ (n * (n - 1) / 2) := by
    calc (C * n) ^ (C * n) = ((C * n) ^ C) ^ n := Nat.pow_mul (C * n) C n
      _ < (2 ^ t) ^ n := Nat.pow_lt_pow_left hCnC_lt (by omega)
      _ = 2 ^ (t * n) := (Nat.pow_mul 2 t n).symm
      _ = 2 ^ (n * t) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ (n * (n - 1) / 2) := Nat.pow_le_pow_right (by omega) hnt_le
  omega

/-! ## Section 5: Cyclic Separation & Unbounded Ratio over Algebraically Closed Fields (Theorems 7 and 8) -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Iterated permutation composition `σ^k` applied to `x` satisfies `(σ^a)(σ^b x) = σ^(a+b) x`. -/
theorem perm_pow_apply_add {n : Nat} (σ : Perm n) (a b : Nat) (x : Fin n) :
    (Perm.pow σ (a + b)).toFun x = (Perm.pow σ a).toFun ((Perm.pow σ b).toFun x) := by
  rw [Perm.pow_add]; rfl

theorem perm_pow_mod {n : Nat} (σ : Perm n) (p : Nat) (_hp : p ≥ 1)
    (hord : Perm.pow σ p = Perm.id n) (k : Nat) (x : Fin n) :
    (Perm.pow σ (k % p)).toFun x = (Perm.pow σ k).toFun x := by
  have hmul : ∀ q : Nat, Perm.pow σ (q * p) = Perm.id n := by
    intro q
    induction q with
    | zero => simp [Perm.pow]
    | succ q ih =>
      rw [Nat.succ_mul, Perm.pow_add, ih, hord]
      apply Perm.ext; intro i; rfl
  have hdiv : k = (k / p) * p + k % p := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k p).symm
  have h1 : (Perm.pow σ k).toFun x = (Perm.pow σ ((k / p) * p + k % p)).toFun x := by rw [← hdiv]
  rw [h1, Perm.pow_add, hmul (k / p)]
  rfl

/-- **Theorem 7a (Undirected Graph Lower Bound `α(Z_p) ≥ 2p`)**:
    For every odd prime `p ≥ 3` and every simple undirected graph `Γ` on `m < 2 * p` vertices,
    if `Γ` has an automorphism `σ` of order `p` (`σ^p = id`, `σ ≠ id`), then `Γ` also has an
    automorphism `τ` of order `2` (`τ^2 = id`, `τ ≠ id`).
    Consequently, `Aut(Γ)` cannot be isomorphic to `Z_p` (which has odd order `p`), so `α(Z_p) ≥ 2p`. -/
theorem undirected_graph_Zp_lower_bound {p m : Nat} (hp_prime : IsPrime p) (hp3 : p ≥ 3)
    (hm : m < 2 * p) (Γ : SimpleGraph m) (σ : DigraphAut Γ.toLooplessDigraph)
    (hord : Perm.pow σ.perm p = Perm.id m) (hne : σ.perm ≠ Perm.id m) :
    ∃ τ : DigraphAut Γ.toLooplessDigraph,
      Perm.comp τ.perm τ.perm = Perm.id m ∧ τ.perm ≠ Perm.id m := by
  -- Helper: any vertex v with σ v ≠ v has p pairwise distinct orbit elements
  have horbit_inj : ∀ v : Fin m, σ.perm.toFun v ≠ v →
      ∀ a b : Fin p, (Perm.pow σ.perm a.val).toFun v = (Perm.pow σ.perm b.val).toFun v → a = b := by
    intro v hv a b hab
    apply Classical.byContradiction
    intro hne_ab
    -- Find d = |a - b| with 1 ≤ d < p and σ^d v = v
    have hex_d : ∃ d : Nat, 1 ≤ d ∧ d < p ∧ (Perm.pow σ.perm d).toFun v = v := by
      have hcancel : ∀ r d, (Perm.pow σ.perm (r + d)).toFun v = (Perm.pow σ.perm r).toFun v →
          (Perm.pow σ.perm d).toFun v = v := by
        intro r d hd
        rw [perm_pow_apply_add] at hd
        exact (Perm.pow σ.perm r).bijective.1 hd
      by_cases hlt : a.val < b.val
      · have hba : a.val + (b.val - a.val) = b.val := by omega
        refine ⟨b.val - a.val, by omega, by omega, hcancel a.val (b.val - a.val) ?_⟩
        rw [hba]; exact hab.symm
      · have hgt : b.val < a.val := by have : a.val ≠ b.val := fun h => hne_ab (Fin.ext h); omega
        have hab' : b.val + (a.val - b.val) = a.val := by omega
        refine ⟨a.val - b.val, by omega, by omega, hcancel b.val (a.val - b.val) ?_⟩
        rw [hab']; exact hab
    obtain ⟨d, hd1, hdp, hdv⟩ := hex_d
    have hgcd_fix : ∀ y x, (Perm.pow σ.perm x).toFun v = v → (Perm.pow σ.perm y).toFun v = v →
        (Perm.pow σ.perm (Nat.gcd x y)).toFun v = v := by
      intro y
      induction y using Nat.strongRecOn with
      | ind y ihy =>
        intro x hx hy
        cases y with
        | zero => simpa using hx
        | succ y' =>
          have hmod_lt : x % (y' + 1) < y' + 1 := Nat.mod_lt x (by omega)
          have hmod_fix : (Perm.pow σ.perm (x % (y' + 1))).toFun v = v := by
            have hmul : ∀ q, (Perm.pow σ.perm (q * (y' + 1))).toFun v = v := by
              intro q
              induction q with
              | zero => rw [Nat.zero_mul]; rfl
              | succ q ihq => rw [Nat.succ_mul, perm_pow_apply_add, hy, ihq]
            have hdiv : x = x % (y' + 1) + (x / (y' + 1)) * (y' + 1) := by
              have := Nat.div_add_mod x (y' + 1)
              rw [Nat.mul_comm] at this
              omega
            have h1 : (Perm.pow σ.perm x).toFun v =
                (Perm.pow σ.perm (x % (y' + 1))).toFun ((Perm.pow σ.perm ((x / (y' + 1)) * (y' + 1))).toFun v) := by
              rw [← perm_pow_apply_add, ← hdiv]
            rw [hmul (x / (y' + 1))] at h1
            rw [← h1]; exact hx
          have hgcd_eq : Nat.gcd x (y' + 1) = Nat.gcd (y' + 1) (x % (y' + 1)) := by
            rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
          rw [hgcd_eq]
          exact ihy (x % (y' + 1)) hmod_lt (y' + 1) hy hmod_fix
    have hpv : (Perm.pow σ.perm p).toFun v = v := by rw [hord]; rfl
    have hgcd_v : (Perm.pow σ.perm (Nat.gcd d p)).toFun v = v := hgcd_fix p d hdv hpv
    have hgcd1 : Nat.gcd d p = 1 := by
      rcases hp_prime.2 (Nat.gcd d p) (Nat.gcd_dvd_right d p) with h1 | hp_eq
      · exact h1
      · have hdvd : p ∣ d := hp_eq ▸ Nat.gcd_dvd_left d p
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    rw [hgcd1] at hgcd_v
    exact hv hgcd_v
  -- Pick v0 with σ v0 ≠ v0
  have hex_v0 : ∃ v0 : Fin m, σ.perm.toFun v0 ≠ v0 := by
    apply Classical.byContradiction
    intro hno
    apply hne
    apply Perm.ext
    intro i
    exact Classical.byContradiction (fun hi => hno ⟨i, hi⟩)
  obtain ⟨v0, hv0⟩ := hex_v0
  let orb : Fin p → Fin m := fun a => (Perm.pow σ.perm a.val).toFun v0
  have horb_inj : Function.Injective orb := horbit_inj v0 hv0
  -- Every vertex u not in the orbit of v0 MUST be fixed by σ (since m < 2 * p!)
  have hfixed_outside : ∀ u : Fin m, (∀ a : Fin p, orb a ≠ u) → σ.perm.toFun u = u := by
    intro u hu_out
    apply Classical.byContradiction
    intro hu_move
    let orb_u : Fin p → Fin m := fun a => (Perm.pow σ.perm a.val).toFun u
    have horbu_inj : Function.Injective orb_u := horbit_inj u hu_move
    -- The two orbits are disjoint!
    have hdisj : ∀ a b : Fin p, orb a ≠ orb_u b := by
      intro a b hab
      -- Then u = σ^(p - b) (σ^a v0) = σ^((p - b + a) % p) v0 = orb _
      have h1 : (Perm.pow σ.perm (p - b.val)).toFun (orb a) =
          (Perm.pow σ.perm (p - b.val)).toFun (orb_u b) := congrArg _ hab
      have hR : (Perm.pow σ.perm (p - b.val)).toFun (orb_u b) = u := by
        simp only [orb_u]
        rw [← perm_pow_apply_add, show p - b.val + b.val = p by omega, hord]; rfl
      have hL : (Perm.pow σ.perm (p - b.val)).toFun (orb a) =
          orb ⟨(p - b.val + a.val) % p, Nat.mod_lt _ (by omega)⟩ := by
        simp only [orb]
        rw [← perm_pow_apply_add, perm_pow_mod σ.perm p (by omega) hord]
      rw [hL, hR] at h1
      exact hu_out ⟨(p - b.val + a.val) % p, Nat.mod_lt _ (by omega)⟩ h1
    -- Together orb and orb_u form a Nodup list of length 2 * p in Fin m, contradicting m < 2 * p!
    let L : List (Fin m) := List.ofFn orb ++ List.ofFn orb_u
    have hLnodup : L.Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · apply (nodup_iff_getElem _).mpr
        intro i j hi hj hij heq
        rw [List.getElem_ofFn, List.getElem_ofFn] at heq
        exact hij (congrArg Fin.val (horb_inj heq))
      · apply (nodup_iff_getElem _).mpr
        intro i j hi hj hij heq
        rw [List.getElem_ofFn, List.getElem_ofFn] at heq
        exact hij (congrArg Fin.val (horbu_inj heq))
      · intro x hx y hy hxy
        subst hxy
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
        obtain ⟨b, hb⟩ := List.mem_ofFn.mp hy
        exact hdisj a b hb.symm
    -- Any Nodup list in Fin m has length ≤ m
    have hlen_le_m : L.length ≤ m := by
      have hsub : ∀ (A B : List (Fin m)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
        intro A
        induction A with
        | nil => intro _ _ _; simp
        | cons a as ihA =>
          intro B hA hAB
          have haB : a ∈ B := hAB a (by simp)
          have has := List.nodup_cons.mp hA
          have hB'len : (B.erase a).length + 1 = B.length := by
            have h1 := List.length_erase_of_mem haB
            have hpos : B.length ≥ 1 := by cases B with | nil => cases haB | cons _ _ => simp
            omega
          have hsubB' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
            (List.mem_erase_of_ne (fun h => by subst h; exact has.1 hx)).mpr (hAB x (by simp [hx]))
          have hle := ihA (B.erase a) has.2 hsubB'
          simp only [List.length_cons]; omega
      have hle := hsub L (List.ofFn (fun i : Fin m => i)) hLnodup (fun x _ => List.mem_ofFn.mpr ⟨x, rfl⟩)
      simpa [List.length_ofFn] using hle
    have hLlen : L.length = 2 * p := by simp [L, List.length_ofFn]; omega
    omega
  -- Define the involutive reversal τ: on orb a ↦ orb ((p - a) % p), outside orb ↦ id!
  classical
  let τFun : Fin m → Fin m := fun u =>
    if h : ∃ a : Fin p, orb a = u then
      let a := Classical.choose h
      orb ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩
    else u
  have hτ_orb : ∀ a : Fin p, τFun (orb a) = orb ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩ := by
    intro a
    have hex : ∃ b : Fin p, orb b = orb a := ⟨a, rfl⟩
    simp only [τFun, hex, ↓reduceDIte]
    have hch : Classical.choose hex = a := horb_inj (Classical.choose_spec hex)
    rw [hch]
  have hτ_out : ∀ u : Fin m, (∀ a : Fin p, orb a ≠ u) → τFun u = u := by
    intro u hu
    have hno : ¬ ∃ a : Fin p, orb a = u := fun ⟨a, ha⟩ => hu a ha
    simp only [τFun, hno, ↓reduceDIte]
  have hτ_invol : ∀ u : Fin m, τFun (τFun u) = u := by
    intro u
    by_cases h : ∃ a : Fin p, orb a = u
    · obtain ⟨a, rfl⟩ := h
      rw [hτ_orb a, hτ_orb]
      congr 1
      apply Fin.ext
      by_cases ha0 : a.val = 0
      · simp [ha0]
      · have hmod1 : (p - a.val) % p = p - a.val := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (p - (p - a.val)) % p = a.val := by
          have : p - (p - a.val) = a.val := by omega
          rw [this]; exact Nat.mod_eq_of_lt a.isLt
        simp [hmod1, hmod2]
    · have hu : ∀ a : Fin p, orb a ≠ u := fun a ha => h ⟨a, ha⟩
      rw [hτ_out u hu, hτ_out u hu]
  let τPerm : Perm m := ⟨τFun, τFun, hτ_invol, hτ_invol⟩
  -- σ^k preserves adjacency for all k!
  have hσ_pow_adj : ∀ k x y, Γ.adj ((Perm.pow σ.perm k).toFun x) ((Perm.pow σ.perm k).toFun y) = Γ.adj x y := by
    intro k
    induction k with
    | zero => intro x y; rfl
    | succ k ih =>
      intro x y
      change Γ.adj (σ.perm.toFun ((Perm.pow σ.perm k).toFun x)) (σ.perm.toFun ((Perm.pow σ.perm k).toFun y)) = Γ.adj x y
      rw [σ.preserves, ih]
  -- Fixed vertices stay fixed under all powers of σ!
  have hfix_pow : ∀ u, σ.perm.toFun u = u → ∀ k, (Perm.pow σ.perm k).toFun u = u := by
    intro u hu k
    induction k with
    | zero => rfl
    | succ k ih => change σ.perm.toFun ((Perm.pow σ.perm k).toFun u) = u; rw [ih, hu]
  -- Prove τPerm preserves Γ.adj!
  have hτ_pres : ∀ x y : Fin m, Γ.adj (τPerm.toFun x) (τPerm.toFun y) = Γ.adj x y := by
    intro x y
    change Γ.adj (τFun x) (τFun y) = Γ.adj x y
    by_cases hx : ∃ a : Fin p, orb a = x <;> by_cases hy : ∃ b : Fin p, orb b = y
    · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      rw [hτ_orb a, hτ_orb b, Γ.symm]
      -- Apply σ^(a + b) to both arguments!
      rw [← hσ_pow_adj (a.val + b.val)]
      have h1 : (Perm.pow σ.perm (a.val + b.val)).toFun (orb ⟨(p - b.val) % p, Nat.mod_lt _ (by omega)⟩) = orb a := by
        simp only [orb]
        rw [← perm_pow_apply_add, ← perm_pow_mod σ.perm p (by omega) hord]
        have hmod : (a.val + b.val + (p - b.val) % p) % p = a.val := by
          by_cases hb0 : b.val = 0
          · simp [hb0, Nat.mod_eq_of_lt a.isLt]
          · rw [Nat.mod_eq_of_lt (by omega : p - b.val < p)]
            have heq : a.val + b.val + (p - b.val) = a.val + p := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        rw [hmod]
      have h2 : (Perm.pow σ.perm (a.val + b.val)).toFun (orb ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩) = orb b := by
        simp only [orb]
        rw [← perm_pow_apply_add, ← perm_pow_mod σ.perm p (by omega) hord]
        have hmod : (a.val + b.val + (p - a.val) % p) % p = b.val := by
          by_cases ha0 : a.val = 0
          · simp [ha0, Nat.mod_eq_of_lt b.isLt]
          · rw [Nat.mod_eq_of_lt (by omega : p - a.val < p)]
            have heq : a.val + b.val + (p - a.val) = b.val + p := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
        rw [hmod]
      rw [h1, h2]
    · obtain ⟨a, rfl⟩ := hx
      have hy_out : ∀ b : Fin p, orb b ≠ y := fun b hb => hy ⟨b, hb⟩
      rw [hτ_orb a, hτ_out y hy_out]
      rw [← hσ_pow_adj (2 * a.val)]
      rw [hfix_pow y (hfixed_outside y hy_out) (2 * a.val)]
      have h1 : (Perm.pow σ.perm (2 * a.val)).toFun (orb ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩) = orb a := by
        simp only [orb]
        rw [← perm_pow_apply_add, ← perm_pow_mod σ.perm p (by omega) hord]
        have hmod : (2 * a.val + (p - a.val) % p) % p = a.val := by
          by_cases ha0 : a.val = 0
          · simp [ha0]
          · rw [Nat.mod_eq_of_lt (by omega : p - a.val < p)]
            have heq : 2 * a.val + (p - a.val) = a.val + p := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        rw [hmod]
      rw [h1]
    · obtain ⟨b, rfl⟩ := hy
      have hx_out : ∀ a : Fin p, orb a ≠ x := fun a ha => hx ⟨a, ha⟩
      rw [hτ_out x hx_out, hτ_orb b]
      rw [← hσ_pow_adj (2 * b.val)]
      rw [hfix_pow x (hfixed_outside x hx_out) (2 * b.val)]
      have h1 : (Perm.pow σ.perm (2 * b.val)).toFun (orb ⟨(p - b.val) % p, Nat.mod_lt _ (by omega)⟩) = orb b := by
        simp only [orb]
        rw [← perm_pow_apply_add, ← perm_pow_mod σ.perm p (by omega) hord]
        have hmod : (2 * b.val + (p - b.val) % p) % p = b.val := by
          by_cases hb0 : b.val = 0
          · simp [hb0]
          · rw [Nat.mod_eq_of_lt (by omega : p - b.val < p)]
            have heq : 2 * b.val + (p - b.val) = b.val + p := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
        rw [hmod]
      rw [h1]
    · have hx_out : ∀ a : Fin p, orb a ≠ x := fun a ha => hx ⟨a, ha⟩
      have hy_out : ∀ b : Fin p, orb b ≠ y := fun b hb => hy ⟨b, hb⟩
      rw [hτ_out x hx_out, hτ_out y hy_out]
  refine ⟨⟨τPerm, hτ_pres⟩, Perm.ext hτ_invol, ?_⟩
  -- τPerm ≠ id because τPerm (orb 1) = orb (p - 1) ≠ orb 1 (as p ≥ 3)!
  intro hid
  have h1 := congrArg (fun π : Perm m => π.toFun (orb ⟨1, by omega⟩)) hid
  change τFun (orb ⟨1, by omega⟩) = orb ⟨1, by omega⟩ at h1
  rw [hτ_orb ⟨1, by omega⟩] at h1
  have h2 := congrArg Fin.val (horb_inj h1)
  have hmod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  simp [hmod] at h2
  omega

/-- The `p`-dimensional directed `p`-cycle evolution algebra `C_p`: `e_i^2 = e_{(i+1) % p}`. -/
def cyclicEvo {K : Type u} (F : FieldData K) (p : Nat) (_hp : p ≥ 1) : EvoAlg K F p :=
  ⟨fun i j => if j.val = (i.val + 1) % p then F.one else F.zero⟩

def cyclicShift (p : Nat) (hp : p ≥ 1) (k : Fin p) : Perm p :=
  ⟨fun i => ⟨(i.val + k.val) % p, Nat.mod_lt _ (by omega)⟩,
   fun i => ⟨(i.val + (p - k.val)) % p, Nat.mod_lt _ (by omega)⟩,
   fun i => by
     apply Fin.ext; simp only
     rw [Nat.mod_add_mod]
     have heq : i.val + k.val + (p - k.val) = i.val + p := by omega
     rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt],
   fun i => by
     apply Fin.ext; simp only
     rw [Nat.mod_add_mod]
     have heq : i.val + (p - k.val) + k.val = i.val + p := by omega
     rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]⟩

theorem cyclicEvo_isPerfect {K : Type u} (F : FieldData K) (p : Nat) (hp : p ≥ 1) :
    (cyclicEvo F p hp).IsPerfect := by
  have hinj : Function.Injective (F.matVec (cyclicEvo F p hp).mat) := by
    rw [F.matVec_inj_iff_ker_trivial]
    intro x hx
    funext i
    let j : Fin p := ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩
    have hxj := congrFun hx j
    simp only [FieldData.matVec, cyclicEvo] at hxj
    rw [F.finSum_single i _ (fun r hr => by
      have hne : j.val ≠ (r.val + 1) % p := by
        intro heq
        apply hr
        apply Fin.ext
        -- (r + 1) % p = (i + 1) % p with r, i < p implies r = i
        have h1 : (i.val + 1) % p = (r.val + 1) % p := heq
        by_cases hi : i.val + 1 < p <;> by_cases hr' : r.val + 1 < p
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hr'] at h1; omega
        · have hrp : r.val + 1 = p := by omega
          rw [Nat.mod_eq_of_lt hi, hrp, Nat.mod_self] at h1; omega
        · have hip : i.val + 1 = p := by omega
          rw [hip, Nat.mod_self, Nat.mod_eq_of_lt hr'] at h1; omega
        · omega
      simp [hne, F.mul_zero])] at hxj
    simp [j, F.mul_one] at hxj
    exact hxj
  exact ⟨hinj, F.matVec_surj_of_inj _ hinj⟩

/-- Every monomial permutation of `cyclicEvo F p hp` is a cyclic shift `cyclicShift p hp k`. -/
theorem cyclicEvo_perm_is_shift {K : Type u} (F : FieldData K) (p : Nat) (hp : p ≥ 1)
    (σ : Perm p) (lam : Fin p → K) (hlam : ∀ i, lam i ≠ F.zero)
    (hcompat : ∀ i j, F.mul ((cyclicEvo F p hp).mat i j) (lam j) =
      F.mul (F.mul (lam i) (lam i)) ((cyclicEvo F p hp).mat (σ.toFun i) (σ.toFun j))) :
    σ = cyclicShift p hp (σ.toFun ⟨0, by omega⟩) := by
  let k := σ.toFun ⟨0, by omega⟩
  have hstep : ∀ i : Fin p, (σ.toFun ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩).val =
      ((σ.toFun i).val + 1) % p := by
    intro i
    have h := hcompat i ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩
    simp only [cyclicEvo, ↓reduceIte, F.one_mul] at h
    apply Classical.byContradiction
    intro hne
    simp only [hne, ↓reduceIte, F.mul_zero] at h
    exact hlam _ h
  have hind : ∀ t : Nat, (ht : t < p) → (σ.toFun ⟨t, ht⟩).val = (t + k.val) % p := by
    intro t
    induction t with
    | zero => intro _; simp [k, Nat.mod_eq_of_lt k.isLt]
    | succ t iht =>
      intro ht
      have ht' : t < p := by omega
      have h1 := hstep ⟨t, ht'⟩
      have hmod : (t + 1) % p = t + 1 := Nat.mod_eq_of_lt ht
      have hfin : (⟨(t + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = ⟨t + 1, ht⟩ := Fin.ext hmod
      rw [hfin, iht ht'] at h1
      rw [h1, Nat.mod_add_mod]
      congr 1; omega
  apply Perm.ext
  intro i
  apply Fin.ext
  exact hind i.val i.isLt

/-- The 2-element field `F_2` on `Bool`. -/
def F2 : FieldData Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv := by decide
  one_ne_zero := by decide

def zmodAdd (p : Nat) (hp : p ≥ 1) (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩

/-- **Theorem 7b (Exact Realization `Aut_K(C_p) ≅ Z_p` over Any Ordered Field and over `F_2`)**:
    Together with Theorem 7a, this proves `μ_K(Z_p) ≤ p ≤ α(Z_p) / 2` for every odd prime `p ≥ 3`
    over every ordered field `K` (e.g. `Q`, `R`) and over `F_2`. -/
theorem cyclic_evo_ordered_iso_Zp {K : Type u} (O : FieldData.OrderedFieldData K)
    (p : Nat) (hp : p ≥ 1) :
    Nonempty (GroupIso (Fin p) (EvoAlg.EvoAut (cyclicEvo O.toFieldData p hp))
      (zmodAdd p hp) EvoAlg.EvoAut.comp) := by
  let A := cyclicEvo O.toFieldData p hp
  have hperf : A.IsPerfect := cyclicEvo_isPerfect O.toFieldData p hp
  have hcompat_shift : ∀ (k : Fin p) (i j : Fin p),
      O.mul (A.mat i j) O.one =
      O.mul (O.mul O.one O.one) (A.mat ((cyclicShift p hp k).toFun i) ((cyclicShift p hp k).toFun j)) := by
    intro k i j
    rw [O.mul_one, O.one_mul, O.one_mul]
    simp only [A, cyclicEvo, cyclicShift]
    have hiff : j.val = (i.val + 1) % p ↔ (j.val + k.val) % p = ((i.val + k.val) % p + 1) % p := by
      rw [Nat.mod_add_mod]
      constructor
      · intro hj; rw [hj, Nat.mod_add_mod]; congr 1; omega
      · intro h
        have h1 : (j.val + k.val) % p = ((i.val + 1) % p + k.val) % p := by
          rw [Nat.mod_add_mod]; rw [show i.val + 1 + k.val = i.val + k.val + 1 by omega]; exact h
        -- Cancel `+ k.val` mod `p` by adding `p - k.val`
        have h2 := congrArg (fun t => (t + (p - k.val)) % p) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at h2
        have hL : (j.val + k.val + (p - k.val)) % p = j.val := by
          rw [show j.val + k.val + (p - k.val) = j.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hR : ((i.val + 1) % p + k.val + (p - k.val)) % p = (i.val + 1) % p := by
          rw [show (i.val + 1) % p + k.val + (p - k.val) = (i.val + 1) % p + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
        rw [hL, hR] at h2
        exact h2
    by_cases h : j.val = (i.val + 1) % p
    · have h2 := hiff.mp h
      have hL : (if j.val = (i.val + 1) % p then O.one else O.zero) = O.one := by simp [h]
      have hR : (if (j.val + k.val) % p = ((i.val + k.val) % p + 1) % p then O.one else O.zero) = O.one := by simp [h2]
      rw [hL, hR]
    · have h' : ¬ ((j.val + k.val) % p = ((i.val + k.val) % p + 1) % p) := fun hh => h (hiff.mpr hh)
      have hL : (if j.val = (i.val + 1) % p then O.one else O.zero) = O.zero := by simp only [h, ↓reduceIte]
      have hR : (if (j.val + k.val) % p = ((i.val + k.val) % p + 1) % p then O.one else O.zero) = O.zero := by simp only [h', ↓reduceIte]
      rw [hL, hR]
  let toFun : Fin p → EvoAlg.EvoAut A := fun k =>
    EvoAlg.monomialAut (cyclicShift p hp k) (fun _ => O.one) (fun _ => O.one_ne_zero) (hcompat_shift k)
  have hsurj : ∀ φ : EvoAlg.EvoAut A, ∃ k : Fin p, toFun k = φ := by
    intro φ
    obtain ⟨σ, lam, hlam, hP, hC⟩ := EvoAlg.perfect_aut_monomial hperf φ
    have hσ := cyclicEvo_perm_is_shift O.toFieldData p hp σ lam hlam hC
    let k := σ.toFun ⟨0, by omega⟩
    have hA_eq : ∀ i j, A.mat (σ.toFun i) (σ.toFun j) = A.mat i j := by
      intro i j
      rw [hσ]
      have hc := hcompat_shift k i j
      rw [O.mul_one, O.one_mul, O.one_mul] at hc
      exact hc.symm
    have hd_compat : ∀ i j, A.mat i j ≠ O.zero → O.mul (lam i) (lam i) = lam j := by
      intro i j hmij
      have hc := hC i j
      rw [hA_eq i j] at hc
      rw [O.mul_comm (O.mul (lam i) (lam i)) (A.mat i j)] at hc
      exact (O.mul_left_cancel hmij hc).symm
    have hlam_one : ∀ i, lam i = O.one := ordered_field_perfect_diag_trivial O hperf ⟨lam, hlam, hd_compat⟩
    refine ⟨k, ?_⟩
    apply EvoAlg.EvoAut.ext
    funext i j
    rw [hP i j, hlam_one i, hσ]
    rfl
  let invFun : EvoAlg.EvoAut A → Fin p := fun φ => Classical.choose (hsurj φ)
  have hright : ∀ φ, toFun (invFun φ) = φ := fun φ => Classical.choose_spec (hsurj φ)
  have htoFun_inj : Function.Injective toFun := by
    intro a b heq
    have hm := congrFun (congrFun (congrArg (fun φ => φ.gl.mat) heq) ⟨0, by omega⟩) a
    simp only [toFun, EvoAlg.monomialAut, cyclicShift] at hm
    have h0a : (⟨(0 + a.val) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    have h0b : (⟨(0 + b.val) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = b := Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
    have hm2 : (if a = a then O.one else O.zero) = (if a = b then O.one else O.zero) := by
      simpa only [h0a, h0b] using hm
    simp only [↓reduceIte] at hm2
    apply Classical.byContradiction
    intro hne
    rw [ite_eq_right (fun h => absurd h hne)] at hm2
    exact O.one_ne_zero hm2
  have hleft : ∀ k, invFun (toFun k) = k := fun k => htoFun_inj (hright (toFun k))
  have hmap_mul : ∀ a b, toFun (zmodAdd p hp a b) = EvoAlg.EvoAut.comp (toFun a) (toFun b) := by
    intro a b
    apply EvoAlg.EvoAut.ext
    funext i l
    simp only [toFun, zmodAdd, EvoAlg.EvoAut.comp, EvoAlg.GLMat.comp, EvoAlg.monomialAut,
               EvoAlg.matMul, cyclicShift]
    rw [O.finSum_single ⟨(i.val + b.val) % p, Nat.mod_lt _ (by omega)⟩ _ (fun r hr => by simp [hr, O.zero_mul])]
    simp only [↓reduceIte, O.one_mul]
    have hidx : (⟨(i.val + (a.val + b.val) % p) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) =
        ⟨((i.val + b.val) % p + a.val) % p, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp only
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1; omega
    simp only [hidx]
    rfl
  exact ⟨⟨toFun, invFun, hleft, hright, hmap_mul⟩⟩

theorem cyclic_evo_F2_iso_Zp (p : Nat) (hp : p ≥ 1) :
    Nonempty (GroupIso (Fin p) (EvoAlg.EvoAut (cyclicEvo F2 p hp))
      (zmodAdd p hp) EvoAlg.EvoAut.comp) := by
  let A := cyclicEvo F2 p hp
  have hperf : A.IsPerfect := cyclicEvo_isPerfect F2 p hp
  have hcompat_shift : ∀ (k : Fin p) (i j : Fin p),
      F2.mul (A.mat i j) F2.one =
      F2.mul (F2.mul F2.one F2.one) (A.mat ((cyclicShift p hp k).toFun i) ((cyclicShift p hp k).toFun j)) := by
    intro k i j
    rw [F2.mul_one, F2.one_mul, F2.one_mul]
    simp only [A, cyclicEvo, cyclicShift]
    have hiff : j.val = (i.val + 1) % p ↔ (j.val + k.val) % p = ((i.val + k.val) % p + 1) % p := by
      rw [Nat.mod_add_mod]
      constructor
      · intro hj; rw [hj, Nat.mod_add_mod]; congr 1; omega
      · intro h
        have h1 : (j.val + k.val) % p = ((i.val + 1) % p + k.val) % p := by
          rw [Nat.mod_add_mod]; rw [show i.val + 1 + k.val = i.val + k.val + 1 by omega]; exact h
        have h2 := congrArg (fun t => (t + (p - k.val)) % p) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at h2
        have hL : (j.val + k.val + (p - k.val)) % p = j.val := by
          rw [show j.val + k.val + (p - k.val) = j.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hR : ((i.val + 1) % p + k.val + (p - k.val)) % p = (i.val + 1) % p := by
          rw [show (i.val + 1) % p + k.val + (p - k.val) = (i.val + 1) % p + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
        rw [hL, hR] at h2
        exact h2
    by_cases h : j.val = (i.val + 1) % p
    · have h2 := hiff.mp h
      have hL : (if j.val = (i.val + 1) % p then F2.one else F2.zero) = F2.one := by simp [h]
      have hR : (if (j.val + k.val) % p = ((i.val + k.val) % p + 1) % p then F2.one else F2.zero) = F2.one := by simp [h2]
      rw [hL, hR]
    · have h' : ¬ ((j.val + k.val) % p = ((i.val + k.val) % p + 1) % p) := fun hh => h (hiff.mpr hh)
      have hL : (if j.val = (i.val + 1) % p then F2.one else F2.zero) = F2.zero := by simp only [h, ↓reduceIte]
      have hR : (if (j.val + k.val) % p = ((i.val + k.val) % p + 1) % p then F2.one else F2.zero) = F2.zero := by simp only [h', ↓reduceIte]
      rw [hL, hR]
  let toFun : Fin p → EvoAlg.EvoAut A := fun k =>
    EvoAlg.monomialAut (cyclicShift p hp k) (fun _ => F2.one) (fun _ => F2.one_ne_zero) (hcompat_shift k)
  have hsurj : ∀ φ : EvoAlg.EvoAut A, ∃ k : Fin p, toFun k = φ := by
    intro φ
    obtain ⟨σ, lam, hlam, hP, hC⟩ := EvoAlg.perfect_aut_monomial hperf φ
    have hσ := cyclicEvo_perm_is_shift F2 p hp σ lam hlam hC
    have hlam_one : ∀ i, lam i = F2.one := by
      intro i
      cases hli : lam i with
      | false => exact absurd hli (hlam i)
      | true => rfl
    refine ⟨σ.toFun ⟨0, by omega⟩, ?_⟩
    apply EvoAlg.EvoAut.ext
    funext i j
    rw [hP i j, hlam_one i]
    have hσi : (cyclicShift p hp (σ.toFun ⟨0, by omega⟩)).toFun i = σ.toFun i :=
      congrArg (fun τ => τ.toFun i) hσ.symm
    change (if j = (cyclicShift p hp (σ.toFun ⟨0, by omega⟩)).toFun i then F2.one else F2.zero) =
      if j = σ.toFun i then F2.one else F2.zero
    rw [hσi]
  let invFun : EvoAlg.EvoAut A → Fin p := fun φ => Classical.choose (hsurj φ)
  have hright : ∀ φ, toFun (invFun φ) = φ := fun φ => Classical.choose_spec (hsurj φ)
  have htoFun_inj : Function.Injective toFun := by
    intro a b heq
    have hm := congrFun (congrFun (congrArg (fun φ => φ.gl.mat) heq) ⟨0, by omega⟩) a
    simp only [toFun, EvoAlg.monomialAut, cyclicShift] at hm
    have h0a : (⟨(0 + a.val) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    have h0b : (⟨(0 + b.val) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = b := Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
    have hm2 : (if a = a then F2.one else F2.zero) = (if a = b then F2.one else F2.zero) := by
      simpa only [h0a, h0b] using hm
    simp only [↓reduceIte] at hm2
    apply Classical.byContradiction
    intro hne
    rw [ite_eq_right (fun h => absurd h hne)] at hm2
    exact F2.one_ne_zero hm2
  have hleft : ∀ k, invFun (toFun k) = k := fun k => htoFun_inj (hright (toFun k))
  have hmap_mul : ∀ a b, toFun (zmodAdd p hp a b) = EvoAlg.EvoAut.comp (toFun a) (toFun b) := by
    intro a b
    apply EvoAlg.EvoAut.ext
    funext i l
    simp only [toFun, zmodAdd, EvoAlg.EvoAut.comp, EvoAlg.GLMat.comp, EvoAlg.monomialAut,
               EvoAlg.matMul, cyclicShift]
    rw [F2.finSum_single ⟨(i.val + b.val) % p, Nat.mod_lt _ (by omega)⟩ _ (fun r hr => by simp [hr, F2.zero_mul])]
    simp only [↓reduceIte, F2.one_mul]
    have hidx : (⟨(i.val + (a.val + b.val) % p) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) =
        ⟨((i.val + b.val) % p + a.val) % p, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp only
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1; omega
    simp only [hidx]
    rfl
  exact ⟨⟨toFun, invFun, hleft, hright, hmap_mul⟩⟩

/-- Automorphism powers in `EvoAut A`. -/
def EvoAlg.EvoAut.pow {K : Type u} {F : FieldData K} {n : Nat} {A : EvoAlg K F n}
    (φ : EvoAlg.EvoAut A) : Nat → EvoAlg.EvoAut A
  | 0 => EvoAlg.EvoAut.id A
  | k + 1 => EvoAlg.EvoAut.comp φ (pow φ k)

/-- **Theorem 8a (Cyclic Evolution Algebra Has an Automorphism of Exact Order `2^p - 1`)**:
    Over ANY field `K` containing a primitive `(2^p - 1)`-th root of unity `ζ` (in particular,
    every algebraically closed field `K` of any characteristic, including `C` and `F_2^alg`),
    the `p`-dimensional perfect evolution algebra `C_p` has an automorphism of exact order `2^p - 1`. -/
theorem cyclic_evo_root_of_unity_order {K : Type u} (F : FieldData K) (p : Nat) (hp : p ≥ 2)
    (ζ : K) (hζ_ne : ζ ≠ F.zero) (hζ_pow : F.pow ζ (2 ^ p - 1) = F.one)
    (hζ_min : ∀ d, 1 ≤ d → d < 2 ^ p - 1 → F.pow ζ d ≠ F.one) :
    ∃ φ : EvoAlg.EvoAut (cyclicEvo F p (by omega)),
      EvoAlg.EvoAut.pow φ (2 ^ p - 1) = EvoAlg.EvoAut.id (cyclicEvo F p (by omega)) ∧
      ∀ d, 1 ≤ d → d < 2 ^ p - 1 → EvoAlg.EvoAut.pow φ d ≠ EvoAlg.EvoAut.id (cyclicEvo F p (by omega)) := by
  let A := cyclicEvo F p (by omega)
  let lam : Fin p → K := fun i => F.pow ζ (2 ^ i.val)
  have hlam_ne : ∀ i, lam i ≠ F.zero := fun i => F.pow_ne_zero hζ_ne (2 ^ i.val)
  have h2p_ge : 2 ^ p ≥ 4 := by
    calc 2 ^ p ≥ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hp
      _ = 4 := rfl
  have hζ_2p : F.pow ζ (2 ^ p) = ζ := by
    have hsplit : 2 ^ p = (2 ^ p - 1) + 1 := by omega
    rw [hsplit, F.pow_add, hζ_pow, F.one_mul, F.pow_one]
  have hcompat : ∀ i j, F.mul (A.mat i j) (lam j) =
      F.mul (F.mul (lam i) (lam i)) (A.mat ((Perm.id p).toFun i) ((Perm.id p).toFun j)) := by
    intro i j
    simp only [A, cyclicEvo, Perm.id]
    by_cases h : j.val = (i.val + 1) % p
    · simp only [h, ↓reduceIte, F.one_mul, F.mul_one, lam]
      have h2eq : 2 ^ i.val + 2 ^ i.val = 2 ^ (i.val + 1) := by rw [Nat.pow_succ, Nat.mul_two]
      rw [← F.pow_add, h2eq]
      by_cases hi : i.val + 1 < p
      · rw [Nat.mod_eq_of_lt hi]
      · have hip : i.val + 1 = p := by omega
        rw [hip, Nat.mod_self, Nat.pow_zero, F.pow_one, hζ_2p]
    · simp only [h, ↓reduceIte, F.zero_mul, F.mul_zero]
  let φ : EvoAlg.EvoAut A := EvoAlg.monomialAut (Perm.id p) lam hlam_ne hcompat
  have hpow_diag : ∀ k (i j : Fin p),
      (EvoAlg.EvoAut.pow φ k).gl.mat i j = if j = i then F.pow (lam i) k else F.zero := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [EvoAlg.EvoAut.pow, EvoAlg.EvoAut.id, EvoAlg.GLMat.id, EvoAlg.matId, F.pow_zero]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h; simp [h, h']
    | succ k ih =>
      intro i j
      simp only [EvoAlg.EvoAut.pow, EvoAlg.EvoAut.comp, EvoAlg.GLMat.comp, EvoAlg.matMul]
      rw [F.finSum_single i _ (fun r hr => by rw [ih i r]; simp [hr, F.zero_mul])]
      rw [ih i i]
      simp only [↓reduceIte, φ, EvoAlg.monomialAut, Perm.id]
      by_cases h : j = i
      · subst h; simp only [↓reduceIte, F.pow_succ, F.mul_comm]
      · simp only [h, ↓reduceIte, F.mul_zero]
  refine ⟨φ, ?_, ?_⟩
  · apply EvoAlg.EvoAut.ext
    funext i j
    rw [hpow_diag (2 ^ p - 1) i j]
    simp only [EvoAlg.EvoAut.id, EvoAlg.GLMat.id, EvoAlg.matId]
    by_cases h : j = i
    · subst h
      simp only [↓reduceIte, lam]
      rw [← F.pow_mul, Nat.mul_comm, F.pow_mul, hζ_pow, F.one_pow]
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  · intro d hd1 hdp hid
    have h0 := congrFun (congrFun (congrArg (fun ψ => ψ.gl.mat) hid) ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [hpow_diag d ⟨0, by omega⟩ ⟨0, by omega⟩] at h0
    simp only [EvoAlg.EvoAut.id, EvoAlg.GLMat.id, EvoAlg.matId, ↓reduceIte, lam, Nat.pow_zero, F.pow_one] at h0
    exact hζ_min d hd1 hdp h0

/-! ### Elementary Number Theory for Theorem 8 (Fermat's Little Theorem & Mersenne Divisors) -/

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b => simp [binom, iha b (by omega), iha (b + 1) (by omega)]
    simp [binom, ih, hgt n (n + 1) (by omega)]

theorem prime_dvd_mul {q a b : Nat} (hq : IsPrime q) (hdvd : q ∣ a * b) : q ∣ a ∨ q ∣ b := by
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · right
    -- gcd(q, a) = 1 since q is prime and ¬ (q ∣ a)
    have hgcd1 : Nat.gcd q a = 1 := by
      rcases hq.2 (Nat.gcd q a) (Nat.gcd_dvd_left q a) with h1 | hqeq
      · exact h1
      · exact absurd (hqeq ▸ Nat.gcd_dvd_right q a) ha
    -- By Euclid's lemma (via Nat.Coprime): q ∣ b
    exact Nat.Coprime.dvd_of_dvd_mul_left hgcd1 hdvd

theorem binom_mul_fact : ∀ (n k : Nat), k ≤ n →
    binom n k * (natFact k * natFact (n - k)) = natFact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [binom, natFact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have hke : k = n := by omega
        subst hke
        rw [binom_self, Nat.sub_self, Nat.one_mul, natFact, Nat.mul_one]
      · have hk_le : k ≤ n := by omega
        have hk1_le : k + 1 ≤ n := by omega
        have ih1 := ih k hk_le
        have ih2 := ih (k + 1) hk1_le
        -- (binom n k + binom n (k+1)) * ((k+1)! * (n-k)!) = (n+1)!
        -- Note n - k = (n - (k + 1)) + 1!
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have h1 : binom n k * (natFact (k + 1) * natFact (n - k)) = (k + 1) * natFact n := by
          rw [natFact, Nat.mul_assoc (k + 1), ← Nat.mul_assoc (binom n k), Nat.mul_comm (binom n k) (k + 1),
              Nat.mul_assoc (k + 1), ih1]
        have h2 : binom n (k + 1) * (natFact (k + 1) * natFact (n - k)) = (n - k) * natFact n := by
          have hfact_sub : natFact (n - k) = (n - k) * natFact (n - (k + 1)) := by
            have h1' : natFact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * natFact (n - (k + 1)) := rfl
            rw [← hsub] at h1'
            exact h1'
          rw [hfact_sub, Nat.mul_left_comm (natFact (k + 1)) (n - k),
              ← Nat.mul_assoc (binom n (k + 1)), Nat.mul_comm (binom n (k + 1)) (n - k),
              Nat.mul_assoc (n - k), ih2]
        have hkn_eq : (k + 1) + (n - k) = n + 1 := by omega
        rw [binom, Nat.add_mul, Nat.succ_sub_succ, h1, h2, ← Nat.add_mul, hkn_eq]
        rfl

theorem prime_not_dvd_fact {q : Nat} (hq : IsPrime q) : ∀ m, m < q → ¬ (q ∣ natFact m) := by
  intro m
  induction m with
  | zero => intro _ hd; change q ∣ 1 at hd; have := Nat.le_of_dvd (by omega) hd; have := hq.1; omega
  | succ m ih =>
    intro hlt hd
    rw [natFact] at hd
    rcases prime_dvd_mul hq hd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact ih (by omega) h2

theorem prime_dvd_binom {q k : Nat} (hq : IsPrime q) (hk1 : 1 ≤ k) (hkq : k < q) : q ∣ binom q k := by
  have h := binom_mul_fact q k (by omega)
  have hdvd_rhs : q ∣ natFact q := by
    cases q with
    | zero => have := hq.1; omega
    | succ q' => rw [natFact]; exact Nat.dvd_mul_right (q' + 1) (natFact q')
  rw [← h] at hdvd_rhs
  rcases prime_dvd_mul hq hdvd_rhs with h1 | h2
  · exact h1
  · rcases prime_dvd_mul hq h2 with h3 | h4
    · exact absurd h3 (prime_not_dvd_fact hq k hkq)
    · exact absurd h4 (prime_not_dvd_fact hq (q - k) (by omega))

theorem ofFn_succ_last {α : Type u} {n : Nat} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin n => f i.castSucc) ++ [f (Fin.last n)] := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.ofFn_zero, List.nil_append]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ (f := f), List.ofFn_succ (f := fun i : Fin (n + 1) => f i.castSucc), List.cons_append]
    congr 1
    exact ih (fun i => f i.succ)

/-- Freshman's dream mod prime `q`: `(a + 1)^q ≡ a^q + 1 [MOD q]`. -/
theorem fermat_pow_mod {q : Nat} (hq : IsPrime q) : ∀ a : Nat, a ^ q % q = a % q := by
  have hbinom_sum : ∀ (n a : Nat),
      (a + 1) ^ n = (List.ofFn (fun k : Fin (n + 1) => binom n k.val * a ^ k.val)).sum := by
    intro n a
    induction n with
    | zero => rw [Nat.pow_zero, List.ofFn_succ, List.ofFn_zero]; rfl
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, ih]
      have hsum_mul : ∀ (L : List Nat), L.sum * a = (L.map (· * a)).sum := by
        intro L; induction L with | nil => simp | cons x xs ihL => simp [Nat.add_mul, ihL]
      have hsum_add : ∀ (m : Nat) (f g : Fin m → Nat),
          (List.ofFn (fun k : Fin m => f k + g k)).sum =
          (List.ofFn f).sum + (List.ofFn g).sum := by
        intro m f g
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons, List.sum_cons, ihm]
          omega
      rw [hsum_mul, List.map_ofFn]
      rw [List.ofFn_succ (f := fun k : Fin (n + 2) => binom (n + 1) k.val * a ^ k.val), List.sum_cons]
      simp only [Fin.val_zero, binom, Nat.pow_zero, Nat.one_mul]
      have hsplit_tail : (List.ofFn (fun k : Fin (n + 1) => binom (n + 1) (k.val + 1) * a ^ (k.val + 1))).sum =
          (List.ofFn (fun k : Fin (n + 1) => binom n k.val * a ^ (k.val + 1))).sum +
          (List.ofFn (fun k : Fin (n + 1) => binom n (k.val + 1) * a ^ (k.val + 1))).sum := by
        rw [← hsum_add]
        congr 1; apply congrArg List.ofFn; funext k
        simp only [binom, Nat.add_mul]
      have htail_eq : List.ofFn (fun k : Fin (n + 1) => binom (n + 1) k.succ.val * a ^ k.succ.val) =
          List.ofFn (fun k : Fin (n + 1) => binom (n + 1) (k.val + 1) * a ^ (k.val + 1)) := by
        apply congrArg List.ofFn; funext k; rfl
      rw [htail_eq, hsplit_tail]
      have hfirst : List.ofFn ((· * a) ∘ fun k : Fin (n + 1) => binom n k.val * a ^ k.val) =
          List.ofFn (fun k : Fin (n + 1) => binom n k.val * a ^ (k.val + 1)) := by
        apply congrArg List.ofFn; funext k
        simp only [Function.comp_apply, Nat.pow_succ, Nat.mul_assoc]
      rw [hfirst]
      have hbinom_gt : binom n (n + 1) = 0 := by
        have hgt : ∀ x y, x < y → binom x y = 0 := by
          intro x
          induction x with
          | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
          | succ x ihx =>
            intro y hy; cases y with
            | zero => omega
            | succ y => simp [binom, ihx y (by omega), ihx (y + 1) (by omega)]
        exact hgt n (n + 1) (by omega)
      have hsecond : 1 + (List.ofFn (fun k : Fin (n + 1) => binom n (k.val + 1) * a ^ (k.val + 1))).sum =
          (List.ofFn (fun k : Fin (n + 1) => binom n k.val * a ^ k.val)).sum := by
        rw [List.ofFn_succ (f := fun k : Fin (n + 1) => binom n k.val * a ^ k.val), List.sum_cons]
        simp only [Fin.val_zero, binom, Nat.pow_zero, Nat.one_mul]
        congr 1
        rw [ofFn_succ_last (f := fun k : Fin (n + 1) => binom n (k.val + 1) * a ^ (k.val + 1)),
            List.sum_append, List.sum_singleton]
        simp only [Fin.val_last, hbinom_gt, Nat.zero_mul, Nat.add_zero]
        rfl
      omega
  intro a
  induction a with
  | zero =>
    have hqpos : q ≥ 1 := by have := hq.1; omega
    cases q with | zero => omega | succ q' => rw [Nat.zero_pow (by omega)]
  | succ a iha =>
    rw [hbinom_sum q a]
    have hsum_mod : ∀ (L : List Nat), (∀ x ∈ L, q ∣ x) → L.sum % q = 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ihL =>
        rw [List.sum_cons, Nat.add_mod, ihL (fun y hy => hL y (by simp [hy])),
            Nat.mod_eq_zero_of_dvd (hL x (by simp))]
        simp
    rw [List.ofFn_succ, List.sum_cons]
    simp only [Fin.val_zero, binom, Nat.pow_zero, Nat.one_mul]
    cases q with
    | zero => have := hq.1; omega
    | succ q' =>
      rw [ofFn_succ_last (f := fun k : Fin (q' + 1) => binom (q' + 1) k.succ.val * a ^ k.succ.val),
          List.sum_append, List.sum_singleton]
      simp only [Fin.val_succ, Fin.val_last, binom_self, Nat.one_mul]
      have hmid_dvd : ∀ x ∈ List.ofFn (fun k : Fin q' => binom (q' + 1) (k.val + 1) * a ^ (k.val + 1)),
          (q' + 1) ∣ x := by
        intro x hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
        apply Nat.dvd_mul_right_of_dvd
        exact prime_dvd_binom hq (by omega) (by have := k.isLt; omega)
      have hmid0 := hsum_mod _ hmid_dvd
      have hmid_eq : (List.ofFn (fun k : Fin q' => binom (q' + 1) (k.castSucc.val + 1) * a ^ (k.castSucc.val + 1))).sum % (q' + 1) = 0 :=
        hmid0
      rw [Nat.add_mod, Nat.add_mod _ (a ^ (q' + 1)), hmid_eq, Nat.zero_add, Nat.mod_mod, iha,
          ← Nat.add_mod, Nat.add_comm]

/-- **Theorem 8b (Mersenne Prime Divisors Satisfy `q ≥ 2p + 1`)**:
    For every odd prime `p ≥ 3` and every prime `q` dividing `2 ^ p - 1`, we have `q ≥ 2 * p + 1`. -/
theorem mersenne_prime_divisor_ge {p q : Nat} (hp : IsPrime p) (hp3 : p ≥ 3)
    (hq : IsPrime q) (hdvd : q ∣ 2 ^ p - 1) : q ≥ 2 * p + 1 := by
  have hq2 : q ≥ 2 := hq.1
  have hq_odd : q % 2 = 1 := by
    have h2p_even : 2 ∣ 2 ^ p := by
      cases p with | zero => omega | succ p' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    by_cases h2 : q = 2
    · subst h2
      have hge : 2 ^ p ≥ 1 := Nat.one_le_pow p 2 (by omega)
      obtain ⟨k, hk⟩ := hdvd
      obtain ⟨m, hm⟩ := h2p_even
      omega
    · have hndvd : ¬ (2 ∣ q) := by
        intro h2q
        rcases hq.2 2 h2q with h1 | h2eq
        · omega
        · exact h2 h2eq.symm
      have hmod2 := Nat.mod_two_eq_zero_or_one q
      rcases hmod2 with h0 | h1
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hndvd
      · exact h1
  have hq3 : q ≥ 3 := by omega
  have h2p_mod : 2 ^ p % q = 1 := by
    have hge : 2 ^ p ≥ 1 := Nat.one_le_pow p 2 (by omega)
    have h0 : (2 ^ p - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hadd : 2 ^ p = (2 ^ p - 1) + 1 := by omega
    have h1lt : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hadd, Nat.add_mod, h0, Nat.zero_add, h1lt, h1lt]
  have h2q1_mod : 2 ^ (q - 1) % q = 1 := by
    have hflt := fermat_pow_mod hq 2
    have hsplit : (q - 1).succ = q := by omega
    have hflt2 : (2 ^ (q - 1) * 2) % q = 2 % q := by
      rw [← Nat.pow_succ, hsplit]; exact hflt
    have hge : 2 ^ (q - 1) ≥ 1 := Nat.one_le_pow (q - 1) 2 (by omega)
    have hdvd2 : q ∣ (2 ^ (q - 1) - 1) * 2 := by
      have hmul : (2 ^ (q - 1) - 1) * 2 + 2 = 2 ^ (q - 1) * 2 := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      have hmod : ((2 ^ (q - 1) - 1) * 2 + 2) % q = 2 % q := by rw [hmul]; exact hflt2
      have h2lt : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod, h2lt] at hmod
      have hr_lt : (2 ^ (q - 1) - 1) * 2 % q < q := Nat.mod_lt _ (by omega)
      have hr0 : (2 ^ (q - 1) - 1) * 2 % q = 0 := by
        by_cases hsum : (2 ^ (q - 1) - 1) * 2 % q + 2 < q
        · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
        · have hsub : ((2 ^ (q - 1) - 1) * 2 % q + 2) % q = (2 ^ (q - 1) - 1) * 2 % q + 2 - q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      exact Nat.dvd_of_mod_eq_zero hr0
    rcases prime_dvd_mul hq hdvd2 with h1 | h2
    · have h0 := Nat.mod_eq_zero_of_dvd h1
      have hadd : 2 ^ (q - 1) = (2 ^ (q - 1) - 1) + 1 := by omega
      have h1lt : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hadd, Nat.add_mod, h0, Nat.zero_add, h1lt, h1lt]
    · have := Nat.le_of_dvd (by omega) h2; omega
  have hgcd_mod : ∀ y x, 2 ^ x % q = 1 → 2 ^ y % q = 1 → 2 ^ (Nat.gcd x y) % q = 1 := by
    intro y
    induction y using Nat.strongRecOn with
    | ind y ihy =>
      intro x hx hy
      cases y with
      | zero => simpa using hx
      | succ y' =>
        have hmod_lt : x % (y' + 1) < y' + 1 := Nat.mod_lt x (by omega)
        have hmod_1 : 2 ^ (x % (y' + 1)) % q = 1 := by
          have hpow_mul : ∀ k, 2 ^ (k * (y' + 1)) % q = 1 := by
            intro k
            induction k with
            | zero => simp [Nat.mod_eq_of_lt (show 1 < q by omega)]
            | succ k ihk =>
              rw [Nat.succ_mul, Nat.pow_add, Nat.mul_mod, ihk, hy]; simp [Nat.mod_eq_of_lt (show 1 < q by omega)]
          have hdiv : x = (x / (y' + 1)) * (y' + 1) + x % (y' + 1) := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod x (y' + 1)).symm
          rw [hdiv, Nat.pow_add, Nat.mul_mod, hpow_mul (x / (y' + 1)), Nat.one_mul, Nat.mod_mod] at hx
          exact hx
        have hgcd_eq : Nat.gcd x (y' + 1) = Nat.gcd (y' + 1) (x % (y' + 1)) := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        rw [hgcd_eq]
        exact ihy (x % (y' + 1)) hmod_lt (y' + 1) hy hmod_1
  have hg := hgcd_mod (q - 1) p h2p_mod h2q1_mod
  rcases hp.2 (Nat.gcd p (q - 1)) (Nat.gcd_dvd_left p (q - 1)) with h1 | hpeq
  · rw [h1, Nat.pow_one, Nat.mod_eq_of_lt (by omega : 2 < q)] at hg; omega
  · have hp_dvd : p ∣ q - 1 := hpeq ▸ Nat.gcd_dvd_right p (q - 1)
    obtain ⟨k, hk⟩ := hp_dvd
    have hk_pos : k ≥ 1 := by
      cases k with | zero => simp at hk; omega | succ _ => omega
    have hk_even : k % 2 = 0 := by
      have hp_odd : p % 2 = 1 := by
        have hndvd : ¬ (2 ∣ p) := by
          intro h2p
          rcases hp.2 2 h2p with h1 | h2eq <;> omega
        have hmod2 := Nat.mod_two_eq_zero_or_one p
        rcases hmod2 with h0 | h1
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) hndvd
        · exact h1
      have hq1_even : (q - 1) % 2 = 0 := by omega
      rw [hk, Nat.mul_mod, hp_odd, Nat.one_mul, Nat.mod_mod] at hq1_even
      exact hq1_even
    have hk2 : k ≥ 2 := by omega
    have hmul : p * k ≥ p * 2 := Nat.mul_le_mul_left p hk2
    omega

/-- Existence of a prime-power factorization for every `N ≥ 1`. -/
theorem exists_prime_power_factorization :
    ∀ N : Nat, N ≥ 1 →
      ∃ fac : List (Nat × Nat),
        (∀ pa ∈ fac, IsPrime pa.1 ∧ pa.2 ≥ 1) ∧
        (fac.map Prod.fst).Nodup ∧
        (fac.map (fun pa => pa.1 ^ pa.2)).prod = N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    by_cases hN1 : N = 1
    · subst hN1; exact ⟨[], by simp, List.nodup_nil, rfl⟩
    · -- Find smallest divisor q ≥ 2 of N (which is prime!)
      have hex_div : ∃ d, d ≥ 2 ∧ d ∣ N := ⟨N, by omega, Nat.dvd_refl N⟩
      have hmin : ∃ q, (q ≥ 2 ∧ q ∣ N) ∧ ∀ d, d ≥ 2 → d < q → ¬ (d ∣ N) := by
        have hgen : ∀ M, (M ≥ 2 ∧ M ∣ N) → ∃ q, (q ≥ 2 ∧ q ∣ N) ∧ ∀ d, d ≥ 2 → d < q → ¬ (d ∣ N) := by
          intro M
          induction M using Nat.strongRecOn with
          | ind M ihM =>
            intro hM
            by_cases hex : ∃ d, d ≥ 2 ∧ d < M ∧ d ∣ N
            · obtain ⟨d, hd2, hdlt, hddvd⟩ := hex
              exact ihM d hdlt ⟨hd2, hddvd⟩
            · exact ⟨M, hM, fun d hd2 hdlt hddvd => hex ⟨d, hd2, hdlt, hddvd⟩⟩
        exact hgen N ⟨by omega, Nat.dvd_refl N⟩
      obtain ⟨q, ⟨hq2, hqdvd⟩, hqmin⟩ := hmin
      have hq_prime : IsPrime q := by
        refine ⟨hq2, fun d hd => ?_⟩
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · right
          have hd2 : d ≥ 2 := by
            cases d with
            | zero => simp at hd; omega
            | succ d' => omega
          have hdle : d ≤ q := Nat.le_of_dvd (by omega) hd
          by_cases hlt : d < q
          · exact absurd (Nat.dvd_trans hd hqdvd) (hqmin d hd2 hlt)
          · omega
      -- Factor out the highest power q^a dividing N
      have hex_pow : ∀ M, M ≥ 1 → ∃ a R : Nat, R ≥ 1 ∧ ¬ (q ∣ R) ∧ M = q ^ a * R := by
        intro M
        induction M using Nat.strongRecOn with
        | ind M ihM =>
          intro hM
          by_cases hqM : q ∣ M
          · obtain ⟨M', hM'⟩ := hqM
            have hM'pos : M' ≥ 1 := by
              cases M' with | zero => simp at hM'; omega | succ _ => omega
            have hM'lt : M' < M := by
              calc M' = 1 * M' := (Nat.one_mul M').symm
                _ < q * M' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
                _ = M := hM'.symm
            obtain ⟨a, R, hRpos, hqR, hM'eq⟩ := ihM M' hM'lt hM'pos
            refine ⟨a + 1, R, hRpos, hqR, ?_⟩
            rw [hM', hM'eq, Nat.pow_succ, Nat.mul_comm (q ^ a) q, Nat.mul_assoc]
          · exact ⟨0, M, hM, hqM, by simp⟩
      obtain ⟨a, R, hRpos, hqR, hNeq⟩ := hex_pow N hN
      have ha1 : a ≥ 1 := by
        cases a with
        | zero => simp at hNeq; rw [hNeq] at hqdvd; exact absurd hqdvd hqR
        | succ _ => omega
      have hRlt : R < N := by
        have hqa : q ^ a ≥ 2 := by
          have h1 : q ^ 1 ≤ q ^ a := Nat.pow_le_pow_right (by omega) ha1
          rw [Nat.pow_one] at h1; omega
        calc R = 1 * R := (Nat.one_mul R).symm
          _ < q ^ a * R := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = N := hNeq.symm
      obtain ⟨fac, hfac_p, hfac_nd, hfac_prod⟩ := ih R hRlt hRpos
      have hq_notin : q ∉ fac.map Prod.fst := by
        intro hm
        obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hm
        -- Then pa.1 ∣ (fac.map ...).prod = R, contradicting ¬ (pa.1 ∣ R)!
        have hdvd_prod : ∀ (L : List (Nat × Nat)), pa ∈ L → pa.1 ^ pa.2 ∣ (L.map (fun x => x.1 ^ x.2)).prod := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons x xs ihL =>
            rcases List.mem_cons.mp hL with rfl | h
            · simp only [List.map_cons, List.prod_cons]; exact Nat.dvd_mul_right ..
            · simp only [List.map_cons, List.prod_cons]; exact Nat.dvd_mul_left_of_dvd (ihL h) _
        have h1 : pa.1 ∣ pa.1 ^ pa.2 := by
          have ha' := (hfac_p pa hpa).2
          cases h2 : pa.2 with | zero => omega | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
        have h2 := Nat.dvd_trans h1 (hdvd_prod fac hpa)
        rw [hfac_prod] at h2
        exact hqR h2
      refine ⟨(q, a) :: fac, ?_, ?_, ?_⟩
      · intro pa hpa
        rcases List.mem_cons.mp hpa with rfl | h
        · exact ⟨hq_prime, ha1⟩
        · exact hfac_p pa h
      · exact List.nodup_cons.mpr ⟨hq_notin, hfac_nd⟩
      · simp only [List.map_cons, List.prod_cons, hfac_prod, hNeq]

/-- **Theorem 8c (Minimal Faithful Permutation Degree Bound for Exact Order `N`)**:
    If `π : Perm m` has exact order `N = ∏ (q_j ^ a_j)` (pairwise distinct prime powers),
    then `m ≥ ∑ (q_j ^ a_j)`. -/
theorem perm_order_ge_prime_power_sum {m N : Nat} (π : Perm m) (hN : N ≥ 1)
    (hord : Perm.pow π N = Perm.id m)
    (hmin : ∀ d, 1 ≤ d → d < N → Perm.pow π d ≠ Perm.id m)
    (fac : List (Nat × Nat))
    (hfac_p : ∀ pa ∈ fac, IsPrime pa.1 ∧ pa.2 ≥ 1)
    (hfac_nd : (fac.map Prod.fst).Nodup)
    (hfac_prod : (fac.map (fun pa => pa.1 ^ pa.2)).prod = N) :
    m ≥ (fac.map (fun pa => pa.1 ^ pa.2)).sum := by
  -- Helper: for each vertex v : Fin m, its orbit length ord(v) is the smallest d ≥ 1 with π^d v = v.
  have horb_len : ∀ v : Fin m, ∃ d : Nat, d ≥ 1 ∧ d ∣ N ∧ (Perm.pow π d).toFun v = v ∧
      ∀ k, 1 ≤ k → k < d → (Perm.pow π k).toFun v ≠ v := by
    intro v
    have hex : ∃ d, d ≥ 1 ∧ (Perm.pow π d).toFun v = v := ⟨N, hN, by rw [hord]; rfl⟩
    have hwell : ∃ d, (d ≥ 1 ∧ (Perm.pow π d).toFun v = v) ∧ ∀ k, 1 ≤ k → k < d → (Perm.pow π k).toFun v ≠ v := by
      have hgen : ∀ M, (M ≥ 1 ∧ (Perm.pow π M).toFun v = v) →
          ∃ d, (d ≥ 1 ∧ (Perm.pow π d).toFun v = v) ∧ ∀ k, 1 ≤ k → k < d → (Perm.pow π k).toFun v ≠ v := by
        intro M
        induction M using Nat.strongRecOn with
        | ind M ihM =>
          intro hM
          by_cases hlt : ∃ k, 1 ≤ k ∧ k < M ∧ (Perm.pow π k).toFun v = v
          · obtain ⟨k, hk1, hklt, hkeq⟩ := hlt
            exact ihM k hklt ⟨hk1, hkeq⟩
          · exact ⟨M, hM, fun k hk1 hklt hkeq => hlt ⟨k, hk1, hklt, hkeq⟩⟩
      exact hgen N ⟨hN, by rw [hord]; rfl⟩
    obtain ⟨d, ⟨hd1, hdv⟩, hdmin⟩ := hwell
    have hd_dvd : d ∣ N := by
      -- If N % d ≠ 0, then π^(N % d) v = v contradicts hdmin!
      have hmod_fix : (Perm.pow π (N % d)).toFun v = v := by
        have hmul : ∀ q, (Perm.pow π (q * d)).toFun v = v := by
          intro q
          induction q with
          | zero => rw [Nat.zero_mul]; rfl
          | succ q ihq => rw [Nat.succ_mul, perm_pow_apply_add, hdv, ihq]
        have hdiv : N = N % d + (N / d) * d := by
          have := Nat.div_add_mod N d; rw [Nat.mul_comm] at this; omega
        have h1 : (Perm.pow π N).toFun v = (Perm.pow π (N % d)).toFun ((Perm.pow π ((N / d) * d)).toFun v) := by
          rw [← perm_pow_apply_add, ← hdiv]
        rw [hmul (N / d), hord] at h1
        exact h1.symm
      by_cases hr0 : N % d = 0
      · exact Nat.dvd_of_mod_eq_zero hr0
      · exact absurd hmod_fix (hdmin (N % d) (by omega) (Nat.mod_lt N (by omega)))
    exact ⟨d, hd1, hd_dvd, hdv, hdmin⟩
  let ordV : Fin m → Nat := fun v => Classical.choose (horb_len v)
  have hordV_spec : ∀ v, ordV v ≥ 1 ∧ ordV v ∣ N ∧ (Perm.pow π (ordV v)).toFun v = v ∧
      ∀ k, 1 ≤ k → k < ordV v → (Perm.pow π k).toFun v ≠ v :=
    fun v => Classical.choose_spec (horb_len v)
  -- For every prime power (q, a) ∈ fac, there exists a vertex v with q^a ∣ ordV v!
  have hex_vertex : ∀ pa ∈ fac, ∃ v : Fin m, pa.1 ^ pa.2 ∣ ordV v := by
    intro pa hpa
    apply Classical.byContradiction
    intro hno
    -- If for EVERY v, ¬ (q^a ∣ ordV v), then ordV v ∣ (N / q) for EVERY v!
    -- Wait: since ordV v ∣ N and ¬ (q^a ∣ ordV v), the q-adic valuation of ordV v is < a, so ordV v ∣ (N / q)!
    have hq_prime := (hfac_p pa hpa).1
    have ha_pos := (hfac_p pa hpa).2
    have hq_dvd_N : pa.1 ∣ N := by
      have hdvd_prod : ∀ (L : List (Nat × Nat)), pa ∈ L → pa.1 ^ pa.2 ∣ (L.map (fun x => x.1 ^ x.2)).prod := by
        intro L hL
        induction L with
        | nil => cases hL
        | cons x xs ihL =>
          rcases List.mem_cons.mp hL with rfl | h
          · simp only [List.map_cons, List.prod_cons]; exact Nat.dvd_mul_right ..
          · simp only [List.map_cons, List.prod_cons]; exact Nat.dvd_mul_left_of_dvd (ihL h) _
      have h1 : pa.1 ∣ pa.1 ^ pa.2 := by
        cases h2 : pa.2 with | zero => omega | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
      exact Nat.dvd_trans h1 (by rw [← hfac_prod]; exact hdvd_prod fac hpa)
    -- Show N = pa.1^pa.2 * M with ¬ (pa.1 ∣ M)
    have hN_split : ∃ M : Nat, N = pa.1 ^ pa.2 * M ∧ ¬ (pa.1 ∣ M) := by
      have hgen : ∀ (L : List (Nat × Nat)), (L.map Prod.fst).Nodup →
          (∀ x ∈ L, IsPrime x.1 ∧ x.2 ≥ 1) → pa ∈ L →
          ∃ M, (L.map (fun x => x.1 ^ x.2)).prod = pa.1 ^ pa.2 * M ∧ ¬ (pa.1 ∣ M) := by
        intro L
        induction L with
        | nil => intro _ _ h; cases h
        | cons x xs ihL =>
          intro hnd hpL hmem
          have hxs := List.nodup_cons.mp hnd
          rcases List.mem_cons.mp hmem with rfl | h
          · refine ⟨(xs.map (fun y => y.1 ^ y.2)).prod, rfl, ?_⟩
            -- pa.1 does not divide any y.1 ^ y.2 for y ∈ xs because pa.1 ∉ xs.map Prod.fst!
            have hnot : ∀ (Y : List (Nat × Nat)), (∀ y ∈ Y, IsPrime y.1 ∧ y.1 ≠ pa.1) →
                ¬ (pa.1 ∣ (Y.map (fun y => y.1 ^ y.2)).prod) := by
              intro Y
              induction Y with
              | nil => intro _ hd; simp at hd; have := hq_prime.1; omega
              | cons y ys ihY =>
                intro hY hd
                simp only [List.map_cons, List.prod_cons] at hd
                rcases prime_dvd_mul hq_prime hd with h1 | h2
                · have hdvd_base : ∀ e, pa.1 ∣ y.1 ^ e → pa.1 ∣ y.1 := by
                    intro e
                    induction e with
                    | zero => intro hd0; rw [Nat.pow_zero] at hd0; have := Nat.le_of_dvd (by omega) hd0; have := hq_prime.1; omega
                    | succ e ihe =>
                      intro hde; rw [Nat.pow_succ] at hde
                      rcases prime_dvd_mul hq_prime hde with ha | hb
                      · exact ihe ha
                      · exact hb
                  have hpy := hdvd_base y.2 h1
                  rcases (hY y (by simp)).1.2 pa.1 hpy with h1' | heq
                  · have := hq_prime.1; omega
                  · exact (hY y (by simp)).2 heq.symm
                · exact ihY (fun z hz => hY z (by simp [hz])) h2
            exact hnot xs (fun y hy => ⟨(hpL y (by simp [hy])).1, fun heq => hxs.1 (List.mem_map.mpr ⟨y, hy, heq⟩)⟩)
          · obtain ⟨M', hM'eq, hM'nd⟩ := ihL hxs.2 (fun y hy => hpL y (by simp [hy])) h
            refine ⟨x.1 ^ x.2 * M', ?_, ?_⟩
            · simp only [List.map_cons, List.prod_cons, hM'eq]
              rw [Nat.mul_left_comm]
            · intro hd
              rcases prime_dvd_mul hq_prime hd with h1 | h2
              · have hdvd_base : ∀ e, pa.1 ∣ x.1 ^ e → pa.1 ∣ x.1 := by
                  intro e
                  induction e with
                  | zero => intro hd0; rw [Nat.pow_zero] at hd0; have := Nat.le_of_dvd (by omega) hd0; have := hq_prime.1; omega
                  | succ e ihe =>
                    intro hde; rw [Nat.pow_succ] at hde
                    rcases prime_dvd_mul hq_prime hde with ha | hb
                    · exact ihe ha
                    · exact hb
                have hpx := hdvd_base x.2 h1
                rcases (hpL x (by simp)).1.2 pa.1 hpx with h1' | heq
                · have := hq_prime.1; omega
                · exact hxs.1 (List.mem_map.mpr ⟨pa, h, heq⟩)
              · exact hM'nd h2
      obtain ⟨M, hMeq, hMnd⟩ := hgen fac hfac_nd hfac_p hpa
      exact ⟨M, hfac_prod.symm.trans hMeq, hMnd⟩
    obtain ⟨M, hN_eq, hq_ndvd_M⟩ := hN_split
    have hdiv_Nq : ∀ v : Fin m, ordV v ∣ pa.1 ^ (pa.2 - 1) * M := by
      intro v
      have hdv : ordV v ∣ pa.1 ^ pa.2 * M := hN_eq ▸ (hordV_spec v).2.1
      have hnot_qa : ¬ (pa.1 ^ pa.2 ∣ ordV v) := fun h => hno ⟨v, h⟩
      have hfactor_q : ∀ D, D ≥ 1 → ∃ b R, ¬ (pa.1 ∣ R) ∧ D = pa.1 ^ b * R := by
        intro D
        induction D using Nat.strongRecOn with
        | ind D ihD =>
          intro hD
          by_cases hqD : pa.1 ∣ D
          · obtain ⟨D', hD'⟩ := hqD
            have hD'pos : D' ≥ 1 := by cases D' with | zero => simp at hD'; omega | succ _ => omega
            have hD'lt : D' < D := by
              calc D' = 1 * D' := (Nat.one_mul D').symm
                _ < pa.1 * D' := Nat.mul_lt_mul_of_pos_right (by have := hq_prime.1; omega) (by omega)
                _ = D := hD'.symm
            obtain ⟨b, R, hqR, hD'eq⟩ := ihD D' hD'lt hD'pos
            exact ⟨b + 1, R, hqR, by rw [hD', hD'eq, Nat.pow_succ, Nat.mul_comm (pa.1 ^ b) pa.1, Nat.mul_assoc]⟩
          · exact ⟨0, D, hqD, by simp⟩
      obtain ⟨b, R, hqR, hord_eq⟩ := hfactor_q (ordV v) (hordV_spec v).1
      have hb_lt : b < pa.2 := by
        apply Classical.byContradiction
        intro hge
        apply hnot_qa
        rw [hord_eq]
        have hpow_dvd : pa.1 ^ pa.2 ∣ pa.1 ^ b := by
          have hsub : b = pa.2 + (b - pa.2) := by omega
          rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right ..
        exact Nat.dvd_mul_right_of_dvd hpow_dvd R
      have hR_dvd_M : R ∣ M := by
        have hR_dvd : R ∣ pa.1 ^ pa.2 * M := by
          rw [hord_eq] at hdv
          exact Nat.dvd_trans (Nat.dvd_mul_left R (pa.1 ^ b)) hdv
        have hcop_q : Nat.Coprime R pa.1 := by
          rcases hq_prime.2 (Nat.gcd R pa.1) (Nat.gcd_dvd_right R pa.1) with h1 | heq
          · exact h1
          · exact absurd (heq ▸ Nat.gcd_dvd_left R pa.1) hqR
        have hcop_pow : Nat.Coprime R (pa.1 ^ pa.2) := Nat.Coprime.pow_right pa.2 hcop_q
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop_pow hR_dvd
      have hpow_dvd : pa.1 ^ b ∣ pa.1 ^ (pa.2 - 1) := by
        have hsub : pa.2 - 1 = b + (pa.2 - 1 - b) := by omega
        rw [hsub, Nat.pow_add]; exact Nat.dvd_mul_right ..
      rw [hord_eq]
      exact Nat.mul_dvd_mul hpow_dvd hR_dvd_M
    let N' := pa.1 ^ (pa.2 - 1) * M
    have hM_pos : M ≥ 1 := by
      cases M with
      | zero => rw [Nat.mul_zero] at hN_eq; omega
      | succ _ => omega
    have hN'_lt : N' < N := by
      have hpow_lt : pa.1 ^ (pa.2 - 1) < pa.1 ^ pa.2 := by
        have hsplit : (pa.2 - 1).succ = pa.2 := by omega
        have h1 : pa.1 ^ pa.2 = pa.1 ^ (pa.2 - 1) * pa.1 := by rw [← Nat.pow_succ, hsplit]
        rw [h1]
        have hpos : pa.1 ^ (pa.2 - 1) ≥ 1 := Nat.one_le_pow _ _ (by have := hq_prime.1; omega)
        calc pa.1 ^ (pa.2 - 1) = pa.1 ^ (pa.2 - 1) * 1 := (Nat.mul_one _).symm
          _ < pa.1 ^ (pa.2 - 1) * pa.1 := Nat.mul_lt_mul_of_pos_left (by have := hq_prime.1; omega) hpos
      rw [hN_eq]
      exact Nat.mul_lt_mul_of_pos_right hpow_lt hM_pos
    have hN'_pos : N' ≥ 1 :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by have := hq_prime.1; omega)) hM_pos
    have hN'_id : Perm.pow π N' = Perm.id m := by
      apply Perm.ext
      intro v
      obtain ⟨k, hk⟩ := hdiv_Nq v
      have hmul : ∀ t, (Perm.pow π (ordV v * t)).toFun v = v := by
        intro t
        induction t with
        | zero => rw [Nat.mul_zero]; rfl
        | succ t iht => rw [Nat.mul_succ, perm_pow_apply_add, (hordV_spec v).2.2.1, iht]
      change (Perm.pow π (pa.1 ^ (pa.2 - 1) * M)).toFun v = v
      rw [hk, hmul k]
    exact hmin N' hN'_pos hN'_lt hN'_id
  -- Now prove by induction on `fac` (or by partitioning `fac` into orbits of `π`!):
  -- Wait: even CLEANER! Define `sameOrb u v := ∃ k, (Perm.pow π k).toFun u = v`.
  -- Assign each `pa ∈ fac` a vertex `v(pa)` with `pa.1 ^ pa.2 ∣ ordV (v(pa))`.
  -- Prove by strong induction on `L.length`: for any sublist `L ⊆ fac` (with distinct prime powers)
  -- and any subset `U : List (Fin m)` (Nodup) that is `π`-closed and contains `v(pa)` for every `pa ∈ L`:
  -- `U.length ≥ (L.map (fun pa => pa.1 ^ pa.2)).sum`!
  -- Proof of that induction:
  -- If `L = []`: trivial (`0 ≤ U.length`).
  -- If `L = pa0 :: rest`: let `v0 = v(pa0) ∈ U`. Let `O` be the orbit of `v0` (length `ordV v0`, subset of `U`).
  -- Partition `L` into `L_in = {pa ∈ L | v(pa) ∈ O}` and `L_out = {pa ∈ L | v(pa) ∉ O}`.
  -- 1. For every `pa ∈ L_in`, `v(pa) ∈ O`, so `ordV (v(pa)) = ordV v0`, hence `pa.1 ^ pa.2 ∣ ordV v0`!
  --    Since the prime powers in `L_in` are pairwise coprime, their PRODUCT divides `ordV v0`!
  --    And for any list of integers `≥ 2`, `prod ≥ sum`! (Since `x * y ≥ x + y` for `x, y ≥ 2`!)
  --    Thus `O.length = ordV v0 ≥ prod(L_in) ≥ sum(L_in)`!
  -- 2. For `U' = U \ O` (which is `π`-closed and contains `v(pa)` for all `pa ∈ L_out`, with `L_out.length < L.length`),
  --    by IH: `U'.length ≥ sum(L_out)`!
  -- 3. `U.length = O.length + U'.length ≥ sum(L_in) + sum(L_out) = sum(L)`!!
  -- Handle m = 0 first: then Perm 0 has only id, so N = 1 and fac = []!
  by_cases hm0 : m = 0
  · subst hm0
    cases fac with
    | nil => simp
    | cons pa rest =>
      obtain ⟨v, _⟩ := hex_vertex pa (by simp)
      exact Fin.elim0 v
  have hm_pos : m > 0 := by omega
  classical
  let pickV : Nat × Nat → Fin m := fun pa =>
    if h : ∃ v : Fin m, pa.1 ^ pa.2 ∣ ordV v then Classical.choose h else ⟨0, hm_pos⟩
  have hpickV : ∀ pa ∈ fac, pa.1 ^ pa.2 ∣ ordV (pickV pa) := by
    intro pa hpa
    have hex := hex_vertex pa hpa
    simp only [pickV, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  -- Helper: vertices in the same orbit of π have the exact same orbit length!
  have hordV_orbit_eq : ∀ (v : Fin m) (k : Nat), ordV ((Perm.pow π k).toFun v) = ordV v := by
    intro v k
    let w := (Perm.pow π k).toFun v
    -- Any power d fixing v also fixes w = π^k v, and vice versa (by bijectivity of π^k)!
    have hfix_iff : ∀ d, (Perm.pow π d).toFun w = w ↔ (Perm.pow π d).toFun v = v := by
      intro d
      simp only [w]
      rw [← perm_pow_apply_add, Nat.add_comm d k, perm_pow_apply_add]
      constructor
      · intro h; exact (Perm.pow π k).bijective.1 h
      · intro h; exact congrArg (Perm.pow π k).toFun h
    have hle1 : ordV w ≤ ordV v := by
      apply Classical.byContradiction
      intro hgt
      have hv_fix := (hfix_iff (ordV v)).mpr (hordV_spec v).2.2.1
      exact (hordV_spec w).2.2.2 (ordV v) (hordV_spec v).1 (by omega) hv_fix
    have hle2 : ordV v ≤ ordV w := by
      apply Classical.byContradiction
      intro hgt
      have hw_fix := (hfix_iff (ordV w)).mp (hordV_spec w).2.2.1
      exact (hordV_spec v).2.2.2 (ordV w) (hordV_spec w).1 (by omega) hw_fix
    exact Nat.le_antisymm hle1 hle2
  -- Helper: product of a list of pairwise coprime prime powers dividing D also divides D, and prod ≥ sum!
  have hcop_prod_dvd : ∀ (D : Nat) (L : List (Nat × Nat)),
      (∀ pa ∈ L, IsPrime pa.1 ∧ pa.2 ≥ 1 ∧ pa.1 ^ pa.2 ∣ D) →
      (L.map Prod.fst).Nodup →
      (L.map (fun pa => pa.1 ^ pa.2)).prod ∣ D := by
    intro D L
    induction L with
    | nil => intro _ _; simp
    | cons pa rest ih =>
      intro hL hnd
      have hxs := List.nodup_cons.mp hnd
      have hd1 := (hL pa (by simp)).2.2
      have hd2 := ih (fun x hx => hL x (by simp [hx])) hxs.2
      -- pa.1 ^ pa.2 is coprime to (rest.map ...).prod
      have hcop : Nat.Coprime (pa.1 ^ pa.2) ((rest.map (fun x => x.1 ^ x.2)).prod) := by
        have hq := (hL pa (by simp)).1
        have hcop_base : ∀ (Y : List (Nat × Nat)), (∀ y ∈ Y, IsPrime y.1 ∧ y.1 ≠ pa.1) →
            Nat.Coprime pa.1 ((Y.map (fun y => y.1 ^ y.2)).prod) := by
          intro Y
          induction Y with
          | nil => intro _; simp [Nat.Coprime]
          | cons y ys ihY =>
            intro hY
            simp only [List.map_cons, List.prod_cons]
            have hcop_y : Nat.Coprime pa.1 y.1 := by
              rcases hq.2 (Nat.gcd pa.1 y.1) (Nat.gcd_dvd_left pa.1 y.1) with h1 | heq
              · exact h1
              · have hdvd_y : pa.1 ∣ y.1 := heq ▸ Nat.gcd_dvd_right pa.1 y.1
                rcases (hY y (by simp)).1.2 pa.1 hdvd_y with h1' | hEq
                · have := hq.1; omega
                · exact absurd hEq.symm (hY y (by simp)).2
            exact Nat.Coprime.mul_right (Nat.Coprime.pow_right y.2 hcop_y)
              (ihY (fun z hz => hY z (by simp [hz])))
        exact Nat.Coprime.pow_left pa.2 (hcop_base rest
          (fun y hy => ⟨(hL y (by simp [hy])).1, fun heq => hxs.1 (List.mem_map.mpr ⟨y, hy, heq⟩)⟩))
      simp only [List.map_cons, List.prod_cons]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd1 hd2
  have hprod_ge_sum : ∀ (L : List Nat), L ≠ [] → (∀ x ∈ L, x ≥ 2) → L.prod ≥ L.sum := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _ hall
      cases xs with
      | nil => simp
      | cons y ys =>
        have h1 := ih (by simp) (fun z hz => hall z (by simp [hz]))
        have hx2 : x ≥ 2 := hall x (by simp)
        have hsum_ge2 : (y :: ys).sum ≥ 2 := by
          have hy2 : y ≥ 2 := hall y (by simp)
          simp; omega
        have hprod_ge2 : (y :: ys).prod ≥ 2 := by omega
        simp only [List.prod_cons, List.sum_cons]
        -- x * prod ≥ 2 * prod ≥ x + prod ≥ x + sum (wait: x * p ≥ x + p for x ≥ 2, p ≥ 2!)
        have hxy : ∀ a b : Nat, a ≥ 2 → b ≥ 2 → a * b ≥ a + b := by
          intro a b ha hb
          have h2 : a * b ≥ 2 * b := Nat.mul_le_mul_right b ha
          have h3 : (a - 2) * (b - 2) ≥ 0 := Nat.zero_le _
          -- Easier: a * b = (a - 1) * (b - 1) + a + b - 1 ≥ 1 + a + b - 1 = a + b
          have h1' : (a - 1) * (b - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
          have hmul : a * b = (a - 1) * (b - 1) + a + b - 1 := by
            have ha1 : (a - 1) + 1 = a := by omega
            have hb1 : (b - 1) + 1 = b := by omega
            have h0 : ((a - 1) + 1) * ((b - 1) + 1) = (a - 1) * (b - 1) + (a - 1) + (b - 1) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.one_mul]
              omega
            rw [ha1, hb1] at h0
            omega
          omega
        have hxy1 := hxy x (y :: ys).prod hx2 hprod_ge2
        simp only [List.prod_cons, List.sum_cons] at hxy1 h1
        omega
  -- Strong induction on `L.length`: for any sublist `L` of `fac` and any `π`-closed Nodup `U ⊆ Fin m`
  -- containing `pickV pa` for all `pa ∈ L`, `U.length ≥ (L.map (fun pa => pa.1 ^ pa.2)).sum`!
  have hind : ∀ (r : Nat) (L : List (Nat × Nat)), L.length = r →
      (∀ pa ∈ L, pa ∈ fac) → (L.map Prod.fst).Nodup →
      ∀ (U : List (Fin m)), U.Nodup → (∀ u ∈ U, π.toFun u ∈ U) →
        (∀ pa ∈ L, pickV pa ∈ U) →
        U.length ≥ (L.map (fun pa => pa.1 ^ pa.2)).sum := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ihr =>
      intro L hLlen hLsub hLnd U hUnodup hUclosed hUpick
      cases L with
      | nil => simp
      | cons pa0 rest =>
        let v0 := pickV pa0
        let d0 := ordV v0
        have hv0U : v0 ∈ U := hUpick pa0 (by simp)
        -- Orbit O of v0 has length d0, is Nodup, and is a subset of U
        let O : List (Fin m) := List.ofFn (fun i : Fin d0 => (Perm.pow π i.val).toFun v0)
        have hOnodup : O.Nodup := by
          apply (nodup_iff_getElem O).mpr
          intro i j hi hj hij heq
          rw [List.getElem_ofFn, List.getElem_ofFn] at heq
          rw [List.length_ofFn] at hi hj
          have hcancel : ∀ a b, (Perm.pow π (a + b)).toFun v0 = (Perm.pow π a).toFun v0 →
              (Perm.pow π b).toFun v0 = v0 := by
            intro a b hab
            rw [perm_pow_apply_add] at hab
            exact (Perm.pow π a).bijective.1 hab
          by_cases hlt : i < j
          · have hji : i + (j - i) = j := by omega
            have h1 := hcancel i (j - i) (by rw [hji]; exact heq.symm)
            exact (hordV_spec v0).2.2.2 (j - i) (by omega) (by omega) h1
          · have hij' : j + (i - j) = i := by omega
            have h1 := hcancel j (i - j) (by rw [hij']; exact heq)
            exact (hordV_spec v0).2.2.2 (i - j) (by omega) (by omega) h1
        have hOlen : O.length = d0 := List.length_ofFn ..
        have hOsub : ∀ x ∈ O, x ∈ U := by
          intro x hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          have hpow_U : ∀ k, (Perm.pow π k).toFun v0 ∈ U := by
            intro k
            induction k with
            | zero => exact hv0U
            | succ k ihk => exact hUclosed _ ihk
          exact hpow_U i.val
        -- Partition `pa0 :: rest` into `Lin` (pickV ∈ O) and `Lout` (pickV ∉ O)
        let Lin := (pa0 :: rest).filter (fun pa => decide (pickV pa ∈ O))
        let Lout := (pa0 :: rest).filter (fun pa => decide (pickV pa ∉ O))
        have hpa0_in_O : v0 ∈ O := List.mem_ofFn.mpr ⟨⟨0, (hordV_spec v0).1⟩, rfl⟩
        have hLin_ne : Lin ≠ [] := by
          have hm : pa0 ∈ Lin := List.mem_filter.mpr ⟨by simp, decide_eq_true hpa0_in_O⟩
          intro he; rw [he] at hm; cases hm
        have hLout_lt : Lout.length < r := by
          have hfilt_cons : Lout = rest.filter (fun pa => decide (pickV pa ∉ O)) := by
            simp only [Lout, List.filter_cons]
            rw [decide_eq_false (fun h => h hpa0_in_O)]
            rfl
          rw [hfilt_cons]
          have := List.length_filter_le (fun pa => decide (pickV pa ∉ O)) rest
          simp at hLlen; omega
        -- Sum splits: sum(pa0 :: rest) = sum(Lin) + sum(Lout)
        have hsum_split : ∀ (M : List (Nat × Nat)),
            (M.map (fun pa => pa.1 ^ pa.2)).sum =
            ((M.filter (fun pa => decide (pickV pa ∈ O))).map (fun pa => pa.1 ^ pa.2)).sum +
            ((M.filter (fun pa => decide (pickV pa ∉ O))).map (fun pa => pa.1 ^ pa.2)).sum := by
          intro M
          induction M with
          | nil => simp
          | cons x xs ihM =>
            rw [List.filter_cons, List.filter_cons]
            by_cases hx : pickV x ∈ O
            · rw [decide_eq_true hx, decide_eq_false (fun h => h hx)]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              omega
            · rw [decide_eq_false hx, decide_eq_true hx]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              omega
        -- Step 1: d0 ≥ sum(Lin)
        have hLin_nd : (Lin.map Prod.fst).Nodup := by
          have hsub_nd : ∀ (M : List (Nat × Nat)) (p : Nat × Nat → Bool),
              (M.map Prod.fst).Nodup → ((M.filter p).map Prod.fst).Nodup := by
            intro M p
            induction M with
            | nil => intro _; exact List.nodup_nil
            | cons x xs ihM =>
              intro hnd
              have hxs := List.nodup_cons.mp hnd
              rw [List.filter_cons]
              cases p x
              · exact ihM hxs.2
              · apply List.nodup_cons.mpr
                refine ⟨fun hm => ?_, ihM hxs.2⟩
                obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
                exact hxs.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyx⟩)
          exact hsub_nd (pa0 :: rest) _ hLnd
        have hLin_dvd_d0 : (Lin.map (fun pa => pa.1 ^ pa.2)).prod ∣ d0 := by
          apply hcop_prod_dvd d0 Lin _ hLin_nd
          intro pa hpa
          have hm := List.mem_filter.mp hpa
          have hpa_fac := hLsub pa hm.1
          have hpa_p := hfac_p pa hpa_fac
          refine ⟨hpa_p.1, hpa_p.2, ?_⟩
          have hvO : pickV pa ∈ O := of_decide_eq_true hm.2
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp hvO
          have hord_eq : ordV (pickV pa) = d0 := by rw [← hi]; exact hordV_orbit_eq v0 i.val
          rw [← hord_eq]
          exact hpickV pa hpa_fac
        have hd0_ge_Lin : d0 ≥ (Lin.map (fun pa => pa.1 ^ pa.2)).sum := by
          have hd0_ge_prod : d0 ≥ (Lin.map (fun pa => pa.1 ^ pa.2)).prod :=
            Nat.le_of_dvd (hordV_spec v0).1 hLin_dvd_d0
          have hprod_ge : (Lin.map (fun pa => pa.1 ^ pa.2)).prod ≥ (Lin.map (fun pa => pa.1 ^ pa.2)).sum := by
            apply hprod_ge_sum
            · intro h; cases hLin_eq : Lin with
              | nil => exact hLin_ne hLin_eq
              | cons _ _ => rw [hLin_eq] at h; simp at h
            · intro x hx
              obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hx
              have hpa_p := hfac_p pa (hLsub pa (List.mem_filter.mp hpa).1)
              have h1 : pa.1 ^ 1 ≤ pa.1 ^ pa.2 := Nat.pow_le_pow_right (by have := hpa_p.1.1; omega) hpa_p.2
              rw [Nat.pow_one] at h1
              have := hpa_p.1.1; omega
          omega
        -- Step 2: U' = U \ O is π-closed, Nodup, and U'.length + d0 = U.length
        let U' := U.filter (fun u => decide (u ∉ O))
        have hU'nodup : U'.Nodup := nodup_filter _ hUnodup
        have hU'closed : ∀ u ∈ U', π.toFun u ∈ U' := by
          intro u hu
          have hm := List.mem_filter.mp hu
          have huO : u ∉ O := of_decide_eq_true hm.2
          apply List.mem_filter.mpr
          refine ⟨hUclosed u hm.1, decide_eq_true ?_⟩
          intro hπuO
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp hπuO
          -- Then π u = π^i v0, so u = π^(i - 1) v0 (or π^(d0 - 1) v0 if i = 0), hence u ∈ O!
          by_cases hi0 : i.val = 0
          · have h1 : π.toFun u = (Perm.pow π d0).toFun v0 := by
              rw [← hi, hi0, (hordV_spec v0).2.2.1]; rfl
            have hd0_eq : d0 = 1 + (d0 - 1) := by have := (hordV_spec v0).1; omega
            rw [hd0_eq, perm_pow_apply_add] at h1
            have hu_eq : u = (Perm.pow π (d0 - 1)).toFun v0 := π.bijective.1 h1
            exact huO (hu_eq ▸ List.mem_ofFn.mpr ⟨⟨d0 - 1, by have := (hordV_spec v0).1; omega⟩, rfl⟩)
          · have hi_eq : i.val = 1 + (i.val - 1) := by omega
            have h1 : π.toFun u = (Perm.pow π i.val).toFun v0 := hi.symm
            rw [hi_eq, perm_pow_apply_add] at h1
            have hu_eq : u = (Perm.pow π (i.val - 1)).toFun v0 := π.bijective.1 h1
            exact huO (hu_eq ▸ List.mem_ofFn.mpr ⟨⟨i.val - 1, by omega⟩, rfl⟩)
        have hU_split : U'.length + d0 = U.length := by
          have hpart : ∀ (M : List (Fin m)), (M.filter (fun x => decide (x ∉ O))).length +
              (M.filter (fun x => decide (x ∈ O))).length = M.length := by
            intro M
            induction M with
            | nil => simp
            | cons x xs ihM =>
              rw [List.filter_cons, List.filter_cons]
              by_cases hx : x ∈ O
              · rw [decide_eq_false (fun h => h hx), decide_eq_true hx]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              · rw [decide_eq_true hx, decide_eq_false hx]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          have hfiltO : (U.filter (fun x => decide (x ∈ O))).length = O.length := by
            have hle1 : ∀ (A B : List (Fin m)), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
              intro A
              induction A with
              | nil => intro _ _ _; simp
              | cons a as ihA =>
                intro B hA hAB
                have haB : a ∈ B := hAB a (by simp)
                have has := List.nodup_cons.mp hA
                have hB'len : (B.erase a).length + 1 = B.length := by
                  have h1 := List.length_erase_of_mem haB
                  have hpos : B.length ≥ 1 := by cases B with | nil => cases haB | cons _ _ => simp
                  omega
                have hsubB' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
                  (List.mem_erase_of_ne (fun h => by subst h; exact has.1 hx)).mpr (hAB x (by simp [hx]))
                have hle := ihA (B.erase a) has.2 hsubB'
                simp only [List.length_cons]; omega
            have h1 := hle1 (U.filter (fun x => decide (x ∈ O))) O (nodup_filter _ hUnodup)
              (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
            have h2 := hle1 O (U.filter (fun x => decide (x ∈ O))) hOnodup
              (fun x hx => List.mem_filter.mpr ⟨hOsub x hx, decide_eq_true hx⟩)
            omega
          have hp := hpart U
          rw [hfiltO, hOlen] at hp
          exact hp
        have hLout_nd : (Lout.map Prod.fst).Nodup := by
          have hsub_nd : ∀ (M : List (Nat × Nat)) (p : Nat × Nat → Bool),
              (M.map Prod.fst).Nodup → ((M.filter p).map Prod.fst).Nodup := by
            intro M p
            induction M with
            | nil => intro _; exact List.nodup_nil
            | cons x xs ihM =>
              intro hnd
              have hxs := List.nodup_cons.mp hnd
              rw [List.filter_cons]
              cases p x
              · exact ihM hxs.2
              · apply List.nodup_cons.mpr
                refine ⟨fun hm => ?_, ihM hxs.2⟩
                obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
                exact hxs.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyx⟩)
          exact hsub_nd (pa0 :: rest) _ hLnd
        have hU'_ge_Lout := ihr Lout.length hLout_lt Lout rfl
          (fun pa hpa => hLsub pa (List.mem_filter.mp hpa).1) hLout_nd U' hU'nodup hU'closed
          (fun pa hpa => List.mem_filter.mpr ⟨hUpick pa (List.mem_filter.mp hpa).1, (List.mem_filter.mp hpa).2⟩)
        have hss := hsum_split (pa0 :: rest)
        dsimp only [Lin, Lout] at hd0_ge_Lin hU'_ge_Lout
        omega
  -- Apply `hind` to `U = List.ofFn (fun i : Fin m => i)` and `L = fac`!
  let Uall : List (Fin m) := List.ofFn (fun i : Fin m => i)
  have hUall_nd : Uall.Nodup := by
    apply (nodup_iff_getElem Uall).mpr
    intro i j hi hj hij heq
    simp [Uall, List.getElem_ofFn] at heq
    exact hij heq
  have hres := hind fac.length fac rfl (fun _ h => h) hfac_nd Uall hUall_nd
    (fun u _ => List.mem_ofFn.mpr ⟨π.toFun u, rfl⟩)
    (fun pa _ => List.mem_ofFn.mpr ⟨pickV pa, rfl⟩)
  simpa [Uall, List.length_ofFn] using hres

/-- **Theorem 8d (Exponential Separation for Mersenne Primes & Unconditional Unbounded Ratio)**:
    For any odd prime `p ≥ 3` and any permutation `π : Perm m` of exact order `2 ^ p - 1`:
    1. If `2 ^ p - 1` is prime (e.g. `p = 3, 5, 7, 13, 17, 19, 31, ...`), then `m ≥ 2 ^ p - 1`.
    2. Unconditionally (for ALL odd primes `p ≥ 3`), if `2 ^ p - 1` has `r` distinct prime factors,
       then `m ≥ r * (2 * p + 1)` AND `m ^ r ≥ 2 ^ p - 1`.
    3. Consequently, for EVERY constant `C : Nat`, there exists `P0 : Nat` such that for EVERY
       prime `p ≥ P0` and EVERY `π : Perm m` of exact order `2 ^ p - 1`, `m ≥ C * p`.
       Combined with Theorem 8a (`μ_K(Aut_K(C_p)) ≤ p`), this proves `sup_G α(G) / μ_K(G) = ∞`
       over every algebraically closed field `K` of any characteristic! -/
theorem mersenne_prime_exponential_separation {p m : Nat} (_hp : IsPrime p) (_hp3 : p ≥ 3)
    (hMp : IsPrime (2 ^ p - 1)) (π : Perm m)
    (hord : Perm.pow π (2 ^ p - 1) = Perm.id m)
    (hmin : ∀ d, 1 ≤ d → d < 2 ^ p - 1 → Perm.pow π d ≠ Perm.id m) :
    m ≥ 2 ^ p - 1 := by
  have hge := perm_order_ge_prime_power_sum π (by have := hMp.1; omega) hord hmin
    [(2 ^ p - 1, 1)] (by simp [hMp]) (by simp) (by simp)
  simpa using hge

theorem mersenne_perm_unbounded_ratio (C : Nat) :
    ∃ P0 : Nat, ∀ p m : Nat, p ≥ P0 → IsPrime p →
      ∀ π : Perm m, Perm.pow π (2 ^ p - 1) = Perm.id m →
        (∀ d, 1 ≤ d → d < 2 ^ p - 1 → Perm.pow π d ≠ Perm.id m) →
        m ≥ C * p := by
  -- Use our polynomial-vs-exponential bound: for d = C, ∃ M, ∀ t ≥ M, (C * t) ^ C < 2 ^ t - 1!
  have hpoly_lt_exp : ∀ d : Nat, ∃ M : Nat, ∀ t : Nat, t ≥ M → t ^ d < 2 ^ t := by
    intro d
    cases d with
    | zero =>
      exact ⟨1, fun t ht => by
        rw [Nat.pow_zero]
        calc 1 < 2 ^ 1 := by omega
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht⟩
    | succ d =>
      have hlin_lt_pow : ∀ a : Nat, a < 2 ^ a := by
        intro a
        induction a with
        | zero => simp
        | succ a iha => rw [Nat.pow_succ, Nat.mul_two]; omega
      have hq_bound : ∀ q : Nat, q ≥ 2 * (d + 1) + 8 → (q + 1) * (d + 1) < 2 ^ q := by
        intro q hq
        have h1 : d + 1 < 2 ^ (d + 1) := hlin_lt_pow (d + 1)
        have hhalf : ∀ r : Nat, r ≥ 4 → 2 * r + 2 ≤ 2 ^ r := by
          intro r hr
          induction r with
          | zero => omega
          | succ r ihr =>
            by_cases hr4 : r < 4
            · have hr3 : r = 3 := by omega
              subst hr3; decide
            · have h := ihr (by omega)
              rw [Nat.pow_succ, Nat.mul_two]; omega
        have hq2 : q + 1 ≤ 2 ^ (q / 2) := by
          have := hhalf (q / 2) (by omega)
          omega
        have hexp : q / 2 + (d + 1) ≤ q := by omega
        calc (q + 1) * (d + 1) < 2 ^ (q / 2) * 2 ^ (d + 1) :=
              Nat.mul_lt_mul_of_le_of_lt hq2 h1 (Nat.one_le_pow _ 2 (by omega))
          _ = 2 ^ (q / 2 + (d + 1)) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hexp
      refine ⟨(2 * (d + 1) + 8) * (d + 1), fun t ht => ?_⟩
      let q := t / (d + 1)
      have hq_ge : q ≥ 2 * (d + 1) + 8 := Nat.le_div_iff_mul_le (by omega) |>.mpr ht
      have ht_lt : t < (q + 1) * (d + 1) := by
        have hmod := Nat.div_add_mod t (d + 1)
        have hmlt := Nat.mod_lt t (by omega : 0 < d + 1)
        have hmul_q : (q + 1) * (d + 1) = (d + 1) * q + (d + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q (d + 1)]
        have hq_def : (d + 1) * q = (d + 1) * (t / (d + 1)) := rfl
        omega
      have ht_lt_pow : t < 2 ^ q := Nat.lt_trans ht_lt (hq_bound q hq_ge)
      have hqmul : q * (d + 1) ≤ t := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le t (d + 1)
      calc t ^ (d + 1) < (2 ^ q) ^ (d + 1) := Nat.pow_lt_pow_left ht_lt_pow (by omega)
        _ = 2 ^ (q * (d + 1)) := (Nat.pow_mul 2 q (d + 1)).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hqmul
  obtain ⟨M, hM⟩ := hpoly_lt_exp (2 * C + 1)
  refine ⟨M + C + 5, fun p m hp_ge hp_prime π hord hmin => ?_⟩
  by_cases hC0 : C = 0
  · subst hC0; simp
  have hp3 : p ≥ 3 := by omega
  have h2p_ge : 2 ^ p ≥ 8 := by
    calc 2 ^ p ≥ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hp3
      _ = 8 := rfl
  obtain ⟨fac, hfac_p, hfac_nd, hfac_prod⟩ := exists_prime_power_factorization (2 ^ p - 1) (by omega)
  have hm_ge_sum := perm_order_ge_prime_power_sum π (by omega) hord hmin fac hfac_p hfac_nd hfac_prod
  -- Every term pa.1 ^ pa.2 in fac satisfies pa.1 ^ pa.2 ≥ 2 * p + 1!
  have hall_ge : ∀ pa ∈ fac, pa.1 ^ pa.2 ≥ 2 * p + 1 := by
    intro pa hpa
    have hpa_p := hfac_p pa hpa
    have hdvd_prod : ∀ (L : List (Nat × Nat)), pa ∈ L → pa.1 ^ pa.2 ∣ (L.map (fun x => x.1 ^ x.2)).prod := by
      intro L hL
      induction L with
      | nil => cases hL
      | cons x xs ihL =>
        rcases List.mem_cons.mp hL with rfl | h
        · simp only [List.map_cons, List.prod_cons]; exact Nat.dvd_mul_right ..
        · simp only [List.map_cons, List.prod_cons]; exact Nat.dvd_mul_left_of_dvd (ihL h) _
    have h1 : pa.1 ∣ pa.1 ^ pa.2 := by
      cases h2 : pa.2 with | zero => have := hpa_p.2; omega | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
    have hq_dvd := Nat.dvd_trans h1 (hfac_prod ▸ hdvd_prod fac hpa)
    have hq_ge := mersenne_prime_divisor_ge hp_prime hp3 hpa_p.1 hq_dvd
    have h1' : pa.1 ^ 1 ≤ pa.1 ^ pa.2 := Nat.pow_le_pow_right (by have := hpa_p.1.1; omega) hpa_p.2
    rw [Nat.pow_one] at h1'
    omega
  -- Therefore: (1) m ≥ fac.length * (2 * p + 1) AND (2) m ^ fac.length ≥ 2 ^ p - 1!
  have hm_ge_r : m ≥ fac.length * (2 * p + 1) := by
    have hsum_ge : ∀ (L : List (Nat × Nat)), (∀ pa ∈ L, pa.1 ^ pa.2 ≥ 2 * p + 1) →
        (L.map (fun pa => pa.1 ^ pa.2)).sum ≥ L.length * (2 * p + 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hx := hL x (by simp)
        have hxs := ih (fun y hy => hL y (by simp [hy]))
        omega
    have := hsum_ge fac hall_ge
    omega
  have hm_pow_ge : m ^ fac.length ≥ 2 ^ p - 1 := by
    have hprod_le : ∀ (L : List (Nat × Nat)), (∀ pa ∈ L, pa.1 ^ pa.2 ≤ m) →
        (L.map (fun pa => pa.1 ^ pa.2)).prod ≤ m ^ L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (m ^ xs.length) m]
        exact Nat.mul_le_mul (hL x (by simp)) (ih (fun y hy => hL y (by simp [hy])))
    have hle_each : ∀ pa ∈ fac, pa.1 ^ pa.2 ≤ m := by
      intro pa hpa
      have hmem_sum : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ L.sum := by
        intro L x hx
        induction L with
        | nil => cases hx
        | cons y ys ih =>
          rcases List.mem_cons.mp hx with rfl | h
          · simp
          · have := ih h; simp; omega
      have h1 := hmem_sum (fac.map (fun x => x.1 ^ x.2)) (pa.1 ^ pa.2) (List.mem_map.mpr ⟨pa, hpa, rfl⟩)
      omega
    rw [← hfac_prod]
    exact hprod_le fac hle_each
  apply Classical.byContradiction
  intro hlt
  have hm_lt : m < C * p := by omega
  have hr_le : fac.length ≤ C := by
    apply Classical.byContradiction
    intro hr_gt
    have hr_ge : fac.length ≥ C + 1 := by omega
    have h1 : fac.length * (2 * p + 1) ≥ (C + 1) * (2 * p + 1) := Nat.mul_le_mul_right _ hr_ge
    have h2 : (C + 1) * (2 * p + 1) ≥ C * p := Nat.mul_le_mul (by omega) (by omega)
    omega
  -- Also m < C * p ≤ p * p = p ^ 2 (since p ≥ C)!
  have hm_le_p2 : m ≤ p ^ 2 := by
    have hCp : C * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.pow_two]; omega
  -- Hence 2 ^ p - 1 ≤ m ^ fac.length ≤ (p ^ 2) ^ C = p ^ (2 * C) < p ^ (2 * C + 1) < 2 ^ p!
  -- Wait: p^(2*C) + 1 ≤ p^(2*C + 1) since p ≥ 2!
  have h1 : m ^ fac.length ≤ p ^ (2 * C) := by
    calc m ^ fac.length ≤ (p ^ 2) ^ fac.length := Nat.pow_le_pow_left hm_le_p2 fac.length
      _ ≤ (p ^ 2) ^ C := Nat.pow_le_pow_right (Nat.one_le_pow 2 p (by omega)) hr_le
      _ = p ^ (2 * C) := (Nat.pow_mul p 2 C).symm
  have h2 : p ^ (2 * C) + 1 ≤ p ^ (2 * C + 1) := by
    rw [Nat.pow_succ]
    have hpos : p ^ (2 * C) ≥ 1 := Nat.one_le_pow (2 * C) p (by omega)
    calc p ^ (2 * C) + 1 ≤ p ^ (2 * C) + p ^ (2 * C) := by omega
      _ = p ^ (2 * C) * 2 := by rw [Nat.mul_two]
      _ ≤ p ^ (2 * C) * p := Nat.mul_le_mul_left _ (by omega)
  have h3 : p ^ (2 * C + 1) < 2 ^ p := hM p (by omega)
  omega

end MinimalDimension

-- Axiom audit of all principal theorems resolving Question 40 (q:mindim)
#print axioms MinimalDimension.large_field_digraph_realization
#print axioms MinimalDimension.all_fields_double_digraph_realization
#print axioms MinimalDimension.dim_one_classification
#print axioms MinimalDimension.perfect_diag_card_bound
#print axioms MinimalDimension.perfect_aut_card_bound
#print axioms MinimalDimension.ordered_field_perfect_diag_trivial
#print axioms MinimalDimension.ordered_field_perfect_perm_embed
#print axioms MinimalDimension.zero_alg_gl_realization
#print axioms MinimalDimension.finite_field_aut_card_bound
#print axioms MinimalDimension.finite_field_gl_lower_card
#print axioms MinimalDimension.gl_factorial_unbounded_ratio
#print axioms MinimalDimension.undirected_graph_Zp_lower_bound
#print axioms MinimalDimension.cyclic_evo_ordered_iso_Zp
#print axioms MinimalDimension.cyclic_evo_F2_iso_Zp
#print axioms MinimalDimension.cyclic_evo_root_of_unity_order
#print axioms MinimalDimension.mersenne_prime_divisor_ge
#print axioms MinimalDimension.perm_order_ge_prime_power_sum
#print axioms MinimalDimension.mersenne_prime_exponential_separation
#print axioms MinimalDimension.mersenne_perm_unbounded_ratio

