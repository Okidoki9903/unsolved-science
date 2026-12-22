/-!
# Complete Constructive Resolution of Open Problem 34 (Basheer, Ahmad, & Ali, 2022)

**Source:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
*"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*,
Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022),
DOI `10.54216/jnfs.030204`.

**Open Problem 34:** *"Find an algorithm to solve a system of linear n-cyclic refined
neutrosophic algebraic equations."*

This file gives a complete, self-contained, `Init`-only Lean 4 (`v4.36.0`) formalization of:
1. The n-cyclic refined neutrosophic ring `CRNR K n` over an arbitrary field `K`
   (arbitrary characteristic, including the modular case `char(K) | n`).
2. The universal ring isomorphism `CRNR K n ≃ K × K[C_n]` and exact matrix-level
   block-circulant decoupling for arbitrary rectangular `m × p` systems `A X = B`.
3. A fully verified constructive Gauss–Jordan (RREF) solver over any field `K`,
   returning either an explicit Farkas inconsistency certificate or a particular
   solution together with a linearly independent basis of the nullspace.
4. Lifting the solver and certificates back to `CRNR K n`:
   - Exact Farkas consistency dichotomy inside `CRNR K n`,
   - Complete affine solution-space parameterization with unique coordinates,
   - Exact uniqueness characterization.
5. Bonus: Spectral DFT decoupling (`CRNR K n ≃ K^(n+1)`) whenever `K` has a
   primitive n-th root of unity and `n · 1_K ≠ 0`.
-/

set_option autoImplicit false

universe u v

namespace CRNRLinear

/-! ## Section 1: Field Class and Finite Sums -/

class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  decEq : DecidableEq K

attribute [instance_reducible, instance] Field.decEq

namespace Field

variable {K : Type u} [Field K]

def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : K) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel (a : K) (h : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a h]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : K) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : K) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : K) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_right_neg, add_zero, add_right_neg]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_self (a : K) : sub a a = zero := add_right_neg a

theorem sub_zero (a : K) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem add_sub_cancel (a b : K) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : K) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, add_left_neg, add_zero]

theorem sub_eq_zero_iff (a b : K) : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x b) h
    rw [sub_add_cancel, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem mul_sub_left (a b c : K) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem mul_sub_right (a b c : K) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem mul_left_cancel {a b c : K} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have h1 := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel a ha, one_mul, one_mul] at h1
  exact h1

theorem mul_eq_zero_iff (a b : K) : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · right
      have h1 : mul a b = mul a zero := by rw [h, mul_zero]
      exact mul_left_cancel ha h1
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul]
    | inr hb => rw [hb, mul_zero]

def pow (a : K) : Nat → K
  | 0 => one
  | k + 1 => mul (pow a k) a

theorem pow_zero (a : K) : pow a 0 = one := rfl

theorem pow_add (a : K) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow, ih, pow, mul_assoc]

theorem pow_mul (a : K) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow]

def natCast : Nat → K
  | 0 => zero
  | k + 1 => add (natCast k) one

end Field

/-! ### Finite Sums over `Fin k` -/

def finSum {K : Type u} [Field K] : {k : Nat} → (Fin k → K) → K
  | 0, _ => Field.zero
  | k + 1, f => Field.add (finSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k))

theorem finSum_congr {K : Type u} [Field K] {k : Nat} {f g : Fin k → K}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero {K : Type u} [Field K] {k : Nat} :
    finSum (fun _ : Fin k => (Field.zero : K)) = Field.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, Field.zero_add]

theorem finSum_add {K : Type u} [Field K] {k : Nat} (f g : Fin k → K) :
    finSum (fun i => Field.add (f i) (g i)) = Field.add (finSum f) (finSum g) := by
  induction k with
  | zero => simp only [finSum, Field.zero_add]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Field.add_assoc, Field.add_assoc]
    congr 1
    rw [← Field.add_assoc, Field.add_comm (finSum (fun i => g i.castSucc)), Field.add_assoc]

theorem finSum_neg {K : Type u} [Field K] {k : Nat} (f : Fin k → K) :
    finSum (fun i => Field.neg (f i)) = Field.neg (finSum f) := by
  induction k with
  | zero => simp only [finSum, Field.neg_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih, Field.neg_add]

theorem finSum_sub {K : Type u} [Field K] {k : Nat} (f g : Fin k → K) :
    finSum (fun i => Field.sub (f i) (g i)) = Field.sub (finSum f) (finSum g) := by
  unfold Field.sub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {K : Type u} [Field K] {k : Nat} (c : K) (f : Fin k → K) :
    Field.mul c (finSum f) = finSum (fun i => Field.mul c (f i)) := by
  induction k with
  | zero => simp only [finSum, Field.mul_zero]
  | succ k ih =>
    simp only [finSum]
    rw [Field.left_distrib, ih]

theorem finSum_mul_right {K : Type u} [Field K] {k : Nat} (f : Fin k → K) (c : K) :
    Field.mul (finSum f) c = finSum (fun i => Field.mul (f i) c) := by
  rw [Field.mul_comm, finSum_mul_left]
  exact finSum_congr (fun i => Field.mul_comm c (f i))

theorem finSum_comm {K : Type u} [Field K] {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_single {K : Type u} [Field K] {k : Nat} (i0 : Fin k) (v : K) :
    finSum (fun i : Fin k => if i = i0 then v else Field.zero) = v := by
  induction k with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [finSum]
    by_cases h : i0 = Fin.last k
    · subst h
      have h0 : finSum (fun i : Fin k =>
          if i.castSucc = Fin.last k then v else Field.zero) = Field.zero := by
        have hc : finSum (fun i : Fin k =>
            if i.castSucc = Fin.last k then v else Field.zero) =
            finSum (fun _ : Fin k => (Field.zero : K)) := by
          apply finSum_congr
          intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro heq
            have hv : i.val = k := congrArg Fin.val heq
            exact Nat.ne_of_lt i.isLt hv
          simp [hne]
        rw [hc, finSum_zero]
      rw [h0, Field.zero_add]
      simp
    · have hlt : i0.val < k := by
        have hle := Nat.lt_succ_iff.mp i0.isLt
        rcases Nat.lt_or_eq_of_le hle with h1 | h2
        · exact h1
        · exfalso; apply h; exact Fin.ext h2
      let j0 : Fin k := ⟨i0.val, hlt⟩
      have hj0 : j0.castSucc = i0 := Fin.ext rfl
      have hne_last : Fin.last k ≠ i0 := fun heq => h heq.symm
      simp only [hne_last, ↓reduceIte, Field.add_zero]
      have hcong : finSum (fun i : Fin k =>
          if i.castSucc = i0 then v else Field.zero) =
          finSum (fun i : Fin k => if i = j0 then v else Field.zero) := by
        apply finSum_congr
        intro i
        have hiff : (i.castSucc = i0) ↔ (i = j0) := by
          constructor
          · intro heq
            have hv : i.castSucc.val = i0.val := congrArg Fin.val heq
            exact Fin.ext hv
          · intro heq; rw [heq]; exact hj0
        by_cases hi : i = j0
        · subst hi; simp [hj0]
        · have hni : i.castSucc ≠ i0 := fun h' => hi (hiff.mp h')
          simp [hi, hni]
      rw [hcong, ih j0]

theorem finSum_eq_single_add_rest {K : Type u} [Field K] {k : Nat} (i0 : Fin k) (f : Fin k → K) :
    finSum f = Field.add (f i0) (finSum (fun i => if i = i0 then Field.zero else f i)) := by
  have h1 : finSum f = finSum (fun i => Field.add (if i = i0 then f i0 else Field.zero)
      (if i = i0 then Field.zero else f i)) := by
    apply finSum_congr
    intro i
    by_cases hi : i = i0
    · subst hi; simp [Field.add_zero]
    · simp [hi, Field.zero_add]
  rw [h1, finSum_add, finSum_single]

/-- Bijection reindexing of `finSum` over `Fin k`. -/
theorem finSum_bij {K : Type u} [Field K] {k : Nat} (σ τ : Fin k → Fin k)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin k → K) :
    finSum (fun i => f (σ i)) = finSum f := by
  have hstep : ∀ (m : Nat) (g : Fin k → K),
      (∀ i : Fin k, i.val ≥ m → g i = Field.zero) →
      finSum (fun i => g (σ i)) = finSum g := by
    intro m
    induction m with
    | zero =>
      intro g hg
      have h1 : finSum (fun i => g (σ i)) = Field.zero := by
        rw [finSum_congr (fun i => hg (σ i) (Nat.zero_le _)), finSum_zero]
      have h2 : finSum g = Field.zero := by
        rw [finSum_congr (fun i => hg i (Nat.zero_le _)), finSum_zero]
      rw [h1, h2]
    | succ m ih =>
      intro g hg
      by_cases hm : m < k
      · let j0 : Fin k := ⟨m, hm⟩
        let g' : Fin k → K := fun i => if i = j0 then Field.zero else g i
        have hg' : ∀ i : Fin k, i.val ≥ m → g' i = Field.zero := by
          intro i hi
          by_cases heq : i = j0
          · simp [g', heq]
          · have hgt : i.val ≥ m + 1 := by
              rcases Nat.eq_or_lt_of_le hi with he | hlt
              · exfalso; exact heq (Fin.ext he.symm)
              · exact hlt
            simp [g', heq, hg i hgt]
        have hL := finSum_eq_single_add_rest (τ j0) (fun i => g (σ i))
        have hR := finSum_eq_single_add_rest j0 g
        rw [hL, hR, hστ j0]
        congr 1
        have hrest : (fun i => if i = τ j0 then Field.zero else g (σ i)) =
            (fun i => g' (σ i)) := by
          funext i
          simp only [g']
          by_cases hi : i = τ j0
          · subst hi; simp [hστ j0]
          · have hne : σ i ≠ j0 := fun heq => hi (by rw [← hτσ i, heq])
            simp [hi, hne]
        rw [hrest]
        exact ih g' hg'
      · exact ih g (fun i hi => hg i (by
          have : i.val < m := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hm)
          exact absurd hi (Nat.not_le_of_gt this)))
  exact hstep k f (fun i hi => absurd i.isLt (Nat.not_lt_of_ge hi))

/-- Flattening `Fin m × Fin n ≃ Fin (m * n)`. -/
def pairFin {m n : Nat} (i : Fin m) (r : Fin n) : Fin (m * n) :=
  ⟨i.val * n + r.val, by
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i.val * n)) h2⟩

def unpairFst {m n : Nat} (hn : 0 < n) (t : Fin (m * n)) : Fin m :=
  ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr t.isLt⟩

def unpairSnd {m n : Nat} (hn : 0 < n) (t : Fin (m * n)) : Fin n :=
  ⟨t.val % n, Nat.mod_lt t.val hn⟩

theorem unpair_pair_fst {m n : Nat} (hn : 0 < n) (i : Fin m) (r : Fin n) :
    unpairFst hn (pairFin i r) = i := by
  apply Fin.ext
  simp only [unpairFst, pairFin]
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, Nat.add_zero]

theorem unpair_pair_snd {m n : Nat} (hn : 0 < n) (i : Fin m) (r : Fin n) :
    unpairSnd hn (pairFin i r) = r := by
  apply Fin.ext
  simp only [unpairSnd, pairFin]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

theorem pair_unpair {m n : Nat} (hn : 0 < n) (t : Fin (m * n)) :
    pairFin (unpairFst hn t) (unpairSnd hn t) = t := by
  apply Fin.ext
  simp only [pairFin, unpairFst, unpairSnd]
  rw [Nat.mul_comm (t.val / n) n]
  exact Nat.div_add_mod t.val n

theorem finSum_add_split {K : Type u} [Field K] {a b : Nat} (f : Fin (a + b) → K) :
    finSum f = Field.add
      (finSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
      (finSum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
    simp only [finSum, Field.add_zero]
    apply finSum_congr; intro i; rfl
  | succ b ih =>
    have h1 : finSum f = Field.add
        (finSum (fun x : Fin (a + b) => f x.castSucc))
        (f (Fin.last (a + b))) := rfl
    rw [h1, ih (fun x => f x.castSucc)]
    simp only [finSum]
    rw [Field.add_assoc]
    congr 1

theorem finSum_cast {K : Type u} [Field K] {a b : Nat} (heq : a = b)
    (f1 : Fin a → K) (f2 : Fin b → K)
    (h : ∀ (x : Nat) (h1 : x < a) (h2 : x < b), f1 ⟨x, h1⟩ = f2 ⟨x, h2⟩) :
    finSum f1 = finSum f2 := by
  subst heq
  exact finSum_congr (fun i => h i.val i.isLt i.isLt)

theorem finSum_prod {K : Type u} [Field K] {m n : Nat} (f : Fin (m * n) → K) :
    finSum f = finSum (fun i : Fin m => finSum (fun r : Fin n => f (pairFin i r))) := by
  induction m with
  | zero =>
    have h0 : 0 * n = 0 := Nat.zero_mul n
    rw [finSum_cast h0 f (fun _ => Field.zero) (fun _ _ h2 => absurd h2 (Nat.not_lt_zero _))]
    rfl
  | succ m ih =>
    have hmul : (m + 1) * n = m * n + n := Nat.succ_mul m n
    let g : Fin (m * n + n) → K := fun t => f ⟨t.val, hmul.symm ▸ t.isLt⟩
    have hfg : finSum f = finSum g :=
      finSum_cast hmul f g (fun _ _ _ => rfl)
    rw [hfg, finSum_add_split]
    simp only [finSum]
    rw [ih (fun t => g ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right (m * n) n)⟩)]
    rfl

/-! ## Section 2: Cyclic Group Ring `K[C_n]` and n-Cyclic Refined Neutrosophic Ring `CRNR K n` -/

def finAdd {n : Nat} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩

def finNeg {n : Nat} (hn : 0 < n) (a : Fin n) : Fin n :=
  ⟨(n - a.val % n) % n, Nat.mod_lt _ hn⟩

def finSub {n : Nat} (hn : 0 < n) (a b : Fin n) : Fin n :=
  finAdd hn a (finNeg hn b)

theorem finAdd_comm {n : Nat} (hn : 0 < n) (a b : Fin n) :
    finAdd hn a b = finAdd hn b a := by
  apply Fin.ext; simp [finAdd, Nat.add_comm]

theorem finAdd_zero {n : Nat} (hn : 0 < n) (a : Fin n) :
    finAdd hn a ⟨0, hn⟩ = a := by
  apply Fin.ext; simp [finAdd, Nat.mod_eq_of_lt a.isLt]

theorem finZero_add {n : Nat} (hn : 0 < n) (a : Fin n) :
    finAdd hn ⟨0, hn⟩ a = a := by
  rw [finAdd_comm, finAdd_zero]

theorem finAdd_assoc {n : Nat} (hn : 0 < n) (a b c : Fin n) :
    finAdd hn (finAdd hn a b) c = finAdd hn a (finAdd hn b c) := by
  apply Fin.ext
  simp only [finAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem finNeg_neg {n : Nat} (hn : 0 < n) (a : Fin n) :
    finNeg hn (finNeg hn a) = a := by
  apply Fin.ext
  simp only [finNeg]
  rw [Nat.mod_eq_of_lt a.isLt]
  by_cases ha : a.val = 0
  · simp [ha, Nat.mod_self]
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero ha
    have hlt : n - a.val < n := Nat.sub_lt hn hpos
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    rw [Nat.sub_sub_self (Nat.le_of_lt a.isLt), Nat.mod_eq_of_lt a.isLt]

theorem finAdd_neg_self {n : Nat} (hn : 0 < n) (a : Fin n) :
    finAdd hn a (finNeg hn a) = ⟨0, hn⟩ := by
  apply Fin.ext
  simp only [finAdd, finNeg]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt, Nat.add_sub_of_le (Nat.le_of_lt a.isLt),
      Nat.mod_self]

theorem finSub_self {n : Nat} (hn : 0 < n) (a : Fin n) :
    finSub hn a a = ⟨0, hn⟩ := finAdd_neg_self hn a

theorem finSub_add_cancel {n : Nat} (hn : 0 < n) (a b : Fin n) :
    finAdd hn (finSub hn a b) b = a := by
  unfold finSub
  rw [finAdd_assoc, finAdd_comm hn (finNeg hn b) b, finAdd_neg_self, finAdd_zero]

theorem finSub_sub_cancel {n : Nat} (hn : 0 < n) (r j : Fin n) :
    finSub hn r (finSub hn r j) = j := by
  unfold finSub
  have hneg_add : ∀ x y : Fin n, finNeg hn (finAdd hn x y) = finAdd hn (finNeg hn x) (finNeg hn y) := by
    intro x y
    have hsum : finAdd hn (finAdd hn x y) (finAdd hn (finNeg hn x) (finNeg hn y)) = ⟨0, hn⟩ := by
      rw [finAdd_assoc, ← finAdd_assoc hn y, finAdd_comm hn y (finNeg hn x),
          finAdd_assoc hn (finNeg hn x), finAdd_neg_self, finAdd_zero, finAdd_neg_self]
    have h2 := congrArg (finAdd hn (finNeg hn (finAdd hn x y))) hsum
    rw [← finAdd_assoc, finAdd_comm hn (finNeg hn _), finAdd_neg_self, finZero_add, finAdd_zero] at h2
    exact h2.symm
  rw [hneg_add, finNeg_neg, ← finAdd_assoc, finAdd_neg_self, finZero_add]

theorem finSub_zero {n : Nat} (hn : 0 < n) (a : Fin n) :
    finSub hn a ⟨0, hn⟩ = a := by
  unfold finSub finNeg
  simp [Nat.zero_mod, Nat.sub_zero, Nat.mod_self, finAdd, Nat.mod_eq_of_lt a.isLt]

theorem finZero_sub {n : Nat} (hn : 0 < n) (a : Fin n) :
    finSub hn ⟨0, hn⟩ a = finNeg hn a := finZero_add hn (finNeg hn a)

/-- The cyclic group ring `K[C_n]`. -/
abbrev CycRing (K : Type u) (n : Nat) := Fin n → K

namespace CycRing

variable {K : Type u} [Field K] {n : Nat} (hn : 0 < n)

def zero : CycRing K n := fun _ => Field.zero

def one : CycRing K n := fun k => if k.val = 0 then Field.one else Field.zero

def add (u v : CycRing K n) : CycRing K n := fun k => Field.add (u k) (v k)

def neg (u : CycRing K n) : CycRing K n := fun k => Field.neg (u k)

def smul (c : K) (u : CycRing K n) : CycRing K n := fun k => Field.mul c (u k)

def mul (u v : CycRing K n) : CycRing K n :=
  fun r => finSum (fun j : Fin n => Field.mul (u (finSub hn r j)) (v j))

theorem mul_comm (u v : CycRing K n) : mul hn u v = mul hn v u := by
  funext r
  unfold mul
  rw [← finSum_bij (fun j => finSub hn r j) (fun j => finSub hn r j)
        (fun j => finSub_sub_cancel hn r j) (fun j => finSub_sub_cancel hn r j)]
  apply finSum_congr
  intro j
  rw [finSub_sub_cancel hn r j, Field.mul_comm]

theorem mul_add (u v w : CycRing K n) :
    mul hn u (add v w) = add (mul hn u v) (mul hn u w) := by
  funext r
  unfold mul add
  rw [← finSum_add]
  exact finSum_congr (fun j => Field.left_distrib _ _ _)

theorem add_mul (u v w : CycRing K n) :
    mul hn (add u v) w = add (mul hn u w) (mul hn v w) := by
  rw [mul_comm, mul_add, mul_comm hn w u, mul_comm hn w v]

theorem one_mul (u : CycRing K n) : mul hn one u = u := by
  funext r
  unfold mul one
  have h : finSum (fun j : Fin n =>
      Field.mul (if (finSub hn r j).val = 0 then Field.one else Field.zero) (u j)) =
      finSum (fun j : Fin n => if j = r then u r else Field.zero) := by
    apply finSum_congr
    intro j
    by_cases hj : j = r
    · subst hj
      have h0 : (finSub hn j j).val = 0 := congrArg Fin.val (finSub_self hn j)
      simp [h0, Field.one_mul]
    · have hne : (finSub hn r j).val ≠ 0 := by
        intro h0
        have heq : finSub hn r j = ⟨0, hn⟩ := Fin.ext h0
        have h2 := congrArg (fun x => finAdd hn x j) heq
        rw [finSub_add_cancel, finZero_add] at h2
        exact hj h2.symm
      simp [hne, hj, Field.zero_mul]
  rw [h, finSum_single]

end CycRing

/-- The n-cyclic refined neutrosophic ring `K_n(I)` over a field `K`.
    An element `a_0 + ∑_{k=1}^n a_k I_k` is represented by `a0 : K` and `ind : Fin n → K`,
    where `ind 0` is the coefficient of `I_n` (the cyclic identity `I_n^2 = I_n`)
    and `ind k` (`1 ≤ k < n`) is the coefficient of `I_k`. -/
structure CRNR (K : Type u) (n : Nat) where
  a0 : K
  ind : Fin n → K

namespace CRNR

variable {K : Type u} [Field K] {n : Nat}

omit [Field K] in
@[ext]
theorem ext {x y : CRNR K n} (h0 : x.a0 = y.a0) (hi : x.ind = y.ind) : x = y := by
  cases x; cases y; simp only at h0 hi; subst h0; subst hi; rfl

def zero : CRNR K n := ⟨Field.zero, fun _ => Field.zero⟩

def one : CRNR K n := ⟨Field.one, fun _ => Field.zero⟩

def add (x y : CRNR K n) : CRNR K n :=
  ⟨Field.add x.a0 y.a0, fun k => Field.add (x.ind k) (y.ind k)⟩

def neg (x : CRNR K n) : CRNR K n :=
  ⟨Field.neg x.a0, fun k => Field.neg (x.ind k)⟩

def smul (c : K) (x : CRNR K n) : CRNR K n :=
  ⟨Field.mul c x.a0, fun k => Field.mul c (x.ind k)⟩

def mul (hn : 0 < n) (x y : CRNR K n) : CRNR K n :=
  ⟨Field.mul x.a0 y.a0,
   fun r => Field.add (Field.add (Field.mul x.a0 (y.ind r)) (Field.mul (x.ind r) y.a0))
                      (CycRing.mul hn x.ind y.ind r)⟩

/-- Basis indeterminacy `I_k` (with `k = 0` representing `I_n`, and `1 ≤ k < n` representing `I_k`). -/
def genI (k : Fin n) : CRNR K n :=
  ⟨Field.zero, fun r => if r = k then Field.one else Field.zero⟩

/-- Verification of the n-cyclic multiplication law `I_i * I_j = I_{(i + j) mod n}`. -/
theorem genI_mul (hn : 0 < n) (i j : Fin n) :
    mul hn (genI (K := K) i) (genI (K := K) j) = genI (K := K) (finAdd hn i j) := by
  apply ext
  · simp [mul, genI, Field.zero_mul]
  · funext r
    simp only [mul, genI, Field.zero_mul, Field.mul_zero, Field.zero_add, CycRing.mul]
    have h1 : finSum (fun t : Fin n =>
        Field.mul (if finSub hn r t = i then (Field.one : K) else Field.zero)
                  (if t = j then Field.one else Field.zero)) =
        finSum (fun t : Fin n =>
        if t = j then (if r = finAdd hn i j then (Field.one : K) else Field.zero) else Field.zero) := by
      apply finSum_congr
      intro t
      by_cases ht : t = j
      · subst ht
        simp only [↓reduceIte, Field.mul_one]
        have heq : (finSub hn r t = i) ↔ (r = finAdd hn i t) := by
          constructor
          · intro h; rw [← h, finSub_add_cancel]
          · intro h
            rw [h]
            unfold finSub
            rw [finAdd_assoc, finAdd_neg_self, finAdd_zero]
        by_cases hr : r = finAdd hn i t
        · have hsub : finSub hn r t = i := heq.mpr hr
          rw [hsub]
          simp [hr]
        · have hnr : finSub hn r t ≠ i := fun h => hr (heq.mp h)
          simp [hr, hnr]
      · simp [ht, Field.mul_zero]
    rw [h1, finSum_single]

/-- Universal Ring Isomorphism `Φ : K_n(I) → K × K[C_n]`. -/
def phiFwd (x : CRNR K n) : K × CycRing K n :=
  (x.a0, fun k => if k.val = 0 then Field.add x.a0 (x.ind k) else x.ind k)

/-- Inverse isomorphism `Φ⁻¹ : K × K[C_n] → K_n(I)`. -/
def phiInv (p : K × CycRing K n) : CRNR K n :=
  ⟨p.1, fun k => if k.val = 0 then Field.sub (p.2 k) p.1 else p.2 k⟩

theorem phi_left_inv (x : CRNR K n) : phiInv (phiFwd x) = x := by
  apply ext
  · rfl
  · funext k
    simp only [phiInv, phiFwd]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; rw [Field.add_comm, Field.add_sub_cancel]
    · simp [hk]

theorem phi_right_inv (p : K × CycRing K n) : phiFwd (phiInv p) = p := by
  cases p with
  | mk c u =>
    simp only [phiFwd, phiInv]
    congr 1
    funext k
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; rw [Field.add_comm, Field.sub_add_cancel]
    · simp [hk]

theorem phiFwd_zero : phiFwd (zero : CRNR K n) = (Field.zero, CycRing.zero) := by
  apply Prod.ext
  · rfl
  · funext k
    simp only [phiFwd, zero]
    change (if k.val = 0 then Field.add Field.zero Field.zero else Field.zero) = Field.zero
    by_cases hk : k.val = 0
    · simp [hk, Field.zero_add]
    · simp [hk]

theorem phiFwd_one : phiFwd (one : CRNR K n) = (Field.one, CycRing.one) := by
  apply Prod.ext
  · rfl
  · funext k
    simp only [phiFwd, one]
    change (if k.val = 0 then Field.add Field.one Field.zero else Field.zero) =
           (if k.val = 0 then Field.one else Field.zero)
    by_cases hk : k.val = 0
    · simp [hk, Field.add_zero]
    · simp [hk]

theorem phiFwd_add (x y : CRNR K n) :
    phiFwd (add x y) = (Field.add (phiFwd x).1 (phiFwd y).1,
                        CycRing.add (phiFwd x).2 (phiFwd y).2) := by
  apply Prod.ext
  · rfl
  · funext k
    simp only [phiFwd, add]
    change (if k.val = 0 then Field.add (Field.add x.a0 y.a0) (Field.add (x.ind k) (y.ind k))
            else Field.add (x.ind k) (y.ind k)) =
           Field.add (if k.val = 0 then Field.add x.a0 (x.ind k) else x.ind k)
                     (if k.val = 0 then Field.add y.a0 (y.ind k) else y.ind k)
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]
      rw [Field.add_assoc, Field.add_assoc]
      congr 1
      rw [← Field.add_assoc, Field.add_comm y.a0 (x.ind k), Field.add_assoc]
    · simp [hk]

theorem phiFwd_neg (x : CRNR K n) :
    phiFwd (neg x) = (Field.neg (phiFwd x).1, CycRing.neg (phiFwd x).2) := by
  apply Prod.ext
  · rfl
  · funext k
    simp only [phiFwd, neg]
    change (if k.val = 0 then Field.add (Field.neg x.a0) (Field.neg (x.ind k))
            else Field.neg (x.ind k)) =
           Field.neg (if k.val = 0 then Field.add x.a0 (x.ind k) else x.ind k)
    by_cases hk : k.val = 0
    · simp [hk, Field.neg_add]
    · simp [hk]

theorem phiFwd_smul (c : K) (x : CRNR K n) :
    phiFwd (smul c x) = (Field.mul c (phiFwd x).1, CycRing.smul c (phiFwd x).2) := by
  apply Prod.ext
  · rfl
  · funext k
    simp only [phiFwd, smul]
    change (if k.val = 0 then Field.add (Field.mul c x.a0) (Field.mul c (x.ind k))
            else Field.mul c (x.ind k)) =
           Field.mul c (if k.val = 0 then Field.add x.a0 (x.ind k) else x.ind k)
    by_cases hk : k.val = 0
    · simp [hk, Field.left_distrib]
    · simp [hk]

/-- Key ring-homomorphism identity: `Φ(x · y) = (x.a0 · y.a0, Φ(x).2 * Φ(y).2)`. -/
theorem phiFwd_mul (hn : 0 < n) (x y : CRNR K n) :
    phiFwd (mul hn x y) = (Field.mul (phiFwd x).1 (phiFwd y).1,
                           CycRing.mul hn (phiFwd x).2 (phiFwd y).2) := by
  have hx : (phiFwd x).2 = CycRing.add (CycRing.smul x.a0 CycRing.one) x.ind := by
    funext k
    simp only [phiFwd, CycRing.add, CycRing.smul, CycRing.one]
    by_cases hk : k.val = 0
    · simp [hk, Field.mul_one]
    · simp [hk, Field.mul_zero, Field.zero_add]
  have hy : (phiFwd y).2 = CycRing.add (CycRing.smul y.a0 CycRing.one) y.ind := by
    funext k
    simp only [phiFwd, CycRing.add, CycRing.smul, CycRing.one]
    by_cases hk : k.val = 0
    · simp [hk, Field.mul_one]
    · simp [hk, Field.mul_zero, Field.zero_add]
  have hsmul_mul : ∀ (c : K) (u : CycRing K n),
      CycRing.mul hn (CycRing.smul c CycRing.one) u = CycRing.smul c u := by
    intro c u
    funext r
    simp only [CycRing.mul, CycRing.smul]
    have h := CycRing.one_mul hn u
    have hr := congrFun h r
    simp only [CycRing.mul] at hr
    rw [← hr, finSum_mul_left]
    apply finSum_congr
    intro j
    rw [Field.mul_assoc]
  have hmul_smul : ∀ (u : CycRing K n) (c : K),
      CycRing.mul hn u (CycRing.smul c CycRing.one) = CycRing.smul c u := by
    intro u c
    rw [CycRing.mul_comm, hsmul_mul]
  have hconv : CycRing.mul hn (phiFwd x).2 (phiFwd y).2 =
      CycRing.add (CycRing.smul (Field.mul x.a0 y.a0) CycRing.one)
        (CycRing.add (CycRing.add (CycRing.smul x.a0 y.ind) (CycRing.smul y.a0 x.ind))
                     (CycRing.mul hn x.ind y.ind)) := by
    rw [hx, hy, CycRing.add_mul, CycRing.mul_add, CycRing.mul_add]
    rw [hsmul_mul, hsmul_mul, hmul_smul]
    funext r
    simp only [CycRing.add, CycRing.smul, Field.mul_assoc]
    rw [Field.add_assoc, Field.add_assoc]
  apply Prod.ext
  · rfl
  · rw [hconv]
    funext r
    simp only [phiFwd, mul, CycRing.add, CycRing.smul, CycRing.one]
    by_cases hr : r.val = 0
    · simp [hr, Field.mul_one, Field.mul_comm y.a0 (x.ind r)]
    · simp [hr, Field.mul_zero, Field.zero_add, Field.mul_comm y.a0 (x.ind r)]

end CRNR

/-! ## Section 3: Matrix-Vector Operations and Exact Block-Circulant Decoupling -/

section Decoupling

variable {K : Type u} [Field K]

def dot {k : Nat} (u v : Fin k → K) : K :=
  finSum (fun i => Field.mul (u i) (v i))

def matVec {R C : Nat} (M : Fin R → Fin C → K) (x : Fin C → K) : Fin R → K :=
  fun r => dot (M r) x

def vecMat {R C : Nat} (y : Fin R → K) (M : Fin R → Fin C → K) : Fin C → K :=
  fun c => finSum (fun r => Field.mul (y r) (M r c))

theorem dot_matVec_assoc {R C : Nat} (y : Fin R → K) (M : Fin R → Fin C → K) (x : Fin C → K) :
    dot y (matVec M x) = dot (vecMat y M) x := by
  change finSum (fun r => Field.mul (y r) (finSum (fun c => Field.mul (M r c) (x c)))) =
         finSum (fun c => Field.mul (finSum (fun r => Field.mul (y r) (M r c))) (x c))
  have hL : finSum (fun r => Field.mul (y r) (finSum (fun c => Field.mul (M r c) (x c)))) =
            finSum (fun r => finSum (fun c => Field.mul (y r) (Field.mul (M r c) (x c)))) :=
    finSum_congr (fun r => finSum_mul_left _ _)
  have hR : finSum (fun c => Field.mul (finSum (fun r => Field.mul (y r) (M r c))) (x c)) =
            finSum (fun c => finSum (fun r => Field.mul (Field.mul (y r) (M r c)) (x c))) :=
    finSum_congr (fun c => finSum_mul_right _ _)
  rw [hL, hR, finSum_comm]
  apply finSum_congr; intro c
  apply finSum_congr; intro r
  rw [Field.mul_assoc]

def crnrSum {n : Nat} : {k : Nat} → (Fin k → CRNR K n) → CRNR K n
  | 0, _ => CRNR.zero
  | k + 1, f => CRNR.add (crnrSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k))

theorem phiFwd_crnrSum {n k : Nat} (f : Fin k → CRNR K n) :
    CRNR.phiFwd (crnrSum f) =
      (finSum (fun i => (CRNR.phiFwd (f i)).1),
       fun r => finSum (fun i => (CRNR.phiFwd (f i)).2 r)) := by
  induction k with
  | zero =>
    simp only [crnrSum, finSum, CRNR.phiFwd_zero]
    rfl
  | succ k ih =>
    simp only [crnrSum, finSum, CRNR.phiFwd_add, ih]
    rfl

def crnrMatVec {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (X : Fin p → CRNR K n) : Fin m → CRNR K n :=
  fun i => crnrSum (fun j => CRNR.mul hn (A i j) (X j))

def crnrVecMat {n m p : Nat} (hn : 0 < n)
    (Y : Fin m → CRNR K n) (A : Fin m → Fin p → CRNR K n) : Fin p → CRNR K n :=
  fun j => crnrSum (fun i => CRNR.mul hn (Y i) (A i j))

def crnrDot {n m : Nat} (hn : 0 < n)
    (U V : Fin m → CRNR K n) : CRNR K n :=
  crnrSum (fun i => CRNR.mul hn (U i) (V i))

def scalarMat {n m p : Nat} (A : Fin m → Fin p → CRNR K n) : Fin m → Fin p → K :=
  fun i j => (CRNR.phiFwd (A i j)).1

def scalarVec {n m : Nat} (V : Fin m → CRNR K n) : Fin m → K :=
  fun i => (CRNR.phiFwd (V i)).1

def circMat {n m p : Nat} (hn : 0 < n) (A : Fin m → Fin p → CRNR K n) :
    Fin (m * n) → Fin (p * n) → K :=
  fun tr ts =>
    let i := unpairFst hn tr
    let r := unpairSnd hn tr
    let j := unpairFst hn ts
    let s := unpairSnd hn ts
    (CRNR.phiFwd (A i j)).2 (finSub hn r s)

def circVec {n m : Nat} (hn : 0 < n) (V : Fin m → CRNR K n) : Fin (m * n) → K :=
  fun tr =>
    let i := unpairFst hn tr
    let r := unpairSnd hn tr
    (CRNR.phiFwd (V i)).2 r

def unvecCRNR {n p : Nat} (x0 : Fin p → K) (xc : Fin (p * n) → K) : Fin p → CRNR K n :=
  fun j => CRNR.phiInv (x0 j, fun r => xc (pairFin j r))

theorem scalarVec_unvecCRNR {n p : Nat} (x0 : Fin p → K) (xc : Fin (p * n) → K) :
    scalarVec (unvecCRNR x0 xc) = x0 := by
  funext j
  simp [scalarVec, unvecCRNR, CRNR.phi_right_inv]

theorem circVec_unvecCRNR {n p : Nat} (hn : 0 < n) (x0 : Fin p → K) (xc : Fin (p * n) → K) :
    circVec hn (unvecCRNR x0 xc) = xc := by
  funext t
  simp only [circVec, unvecCRNR, CRNR.phi_right_inv]
  rw [pair_unpair hn t]

theorem unvecCRNR_inv {n p : Nat} (hn : 0 < n) (X : Fin p → CRNR K n) :
    unvecCRNR (scalarVec X) (circVec hn X) = X := by
  funext j
  simp only [unvecCRNR, scalarVec, circVec]
  have h : (fun r => (CRNR.phiFwd (X (unpairFst hn (pairFin j r)))).2
             (unpairSnd hn (pairFin j r))) = (CRNR.phiFwd (X j)).2 := by
    funext r
    rw [unpair_pair_fst hn j r, unpair_pair_snd hn j r]
  rw [h, CRNR.phi_left_inv]

/-- Theorem 1 & 2 (Exact Split + Block-Circulant Equivalence):
    A vector `X ∈ (K_n(I))^p` solves `A X = B` if and only if its scalar part solves
    `A^(0) X^(0) = B^(0)` over `K` AND its cyclic part solves the `(mn)×(pn)`
    block-circulant system `C(A^(cyc)) vec(X^(cyc)) = vec(B^(cyc))` over `K`. -/
theorem crnr_system_iff_decoupled {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (X : Fin p → CRNR K n) (B : Fin m → CRNR K n) :
    crnrMatVec hn A X = B ↔
      (matVec (scalarMat A) (scalarVec X) = scalarVec B ∧
       matVec (circMat hn A) (circVec hn X) = circVec hn B) := by
  have hcoord : ∀ (i : Fin m),
      CRNR.phiFwd (crnrMatVec hn A X i) =
        (matVec (scalarMat A) (scalarVec X) i,
         fun r => matVec (circMat hn A) (circVec hn X) (pairFin i r)) := by
    intro i
    simp only [crnrMatVec, phiFwd_crnrSum, CRNR.phiFwd_mul]
    congr 1
    funext r
    simp only [matVec, dot, circMat, circVec]
    rw [finSum_prod]
    apply finSum_congr; intro j
    simp only [CycRing.mul]
    apply finSum_congr; intro s
    rw [unpair_pair_fst hn i r, unpair_pair_snd hn i r,
        unpair_pair_fst hn j s, unpair_pair_snd hn j s]
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrArg (fun v => (CRNR.phiFwd (v i)).1) h
      rw [hcoord i] at hi
      exact hi
    · funext tr
      have hi := congrArg (fun v => (CRNR.phiFwd (v (unpairFst hn tr))).2 (unpairSnd hn tr)) h
      rw [hcoord (unpairFst hn tr)] at hi
      simp only at hi
      rw [pair_unpair hn tr] at hi
      exact hi
  · intro ⟨h0, hc⟩
    funext i
    have hphi : CRNR.phiFwd (crnrMatVec hn A X i) = CRNR.phiFwd (B i) := by
      rw [hcoord i]
      have h1 : matVec (scalarMat A) (scalarVec X) i = (CRNR.phiFwd (B i)).1 := congrFun h0 i
      have h2 : (fun r => matVec (circMat hn A) (circVec hn X) (pairFin i r)) =
          (CRNR.phiFwd (B i)).2 := by
        funext r
        have h3 := congrFun hc (pairFin i r)
        simp only [circVec, unpair_pair_fst, unpair_pair_snd] at h3
        exact h3
      exact Prod.ext h1 h2
    rw [← CRNR.phi_left_inv (crnrMatVec hn A X i), hphi, CRNR.phi_left_inv]

/-- Soundness of a `CRNR K n` Farkas inconsistency certificate. -/
theorem crnr_farkas_sound {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (B : Fin m → CRNR K n)
    (Y : Fin m → CRNR K n)
    (hYA : crnrVecMat hn Y A = fun _ => CRNR.zero)
    (hYB : crnrDot hn Y B ≠ CRNR.zero) :
    ¬ ∃ X : Fin p → CRNR K n, crnrMatVec hn A X = B := by
  intro ⟨X, hAX⟩
  have h1 : crnrDot hn Y B = crnrDot hn Y (crnrMatVec hn A X) := by rw [hAX]
  -- Compare via `phiFwd`!
  have hphi : CRNR.phiFwd (crnrDot hn Y (crnrMatVec hn A X)) =
              CRNR.phiFwd (crnrDot hn (crnrVecMat hn Y A) X) := by
    simp only [crnrDot, crnrMatVec, crnrVecMat, phiFwd_crnrSum, CRNR.phiFwd_mul]
    apply Prod.ext
    · simp only [finSum_mul_left, finSum_mul_right]
      rw [finSum_comm]
      apply finSum_congr; intro j
      apply finSum_congr; intro i
      rw [Field.mul_assoc]
    · funext r
      simp only [CycRing.mul]
      have hL : finSum (fun i => finSum (fun s =>
          Field.mul ((CRNR.phiFwd (Y i)).2 (finSub hn r s))
                    (finSum (fun j => finSum (fun t =>
                      Field.mul ((CRNR.phiFwd (A i j)).2 (finSub hn s t))
                                ((CRNR.phiFwd (X j)).2 t)))))) =
          finSum (fun j => finSum (fun t =>
            Field.mul (finSum (fun i => finSum (fun u =>
              Field.mul ((CRNR.phiFwd (Y i)).2 (finSub hn (finSub hn r t) u))
                        ((CRNR.phiFwd (A i j)).2 u))))
                      ((CRNR.phiFwd (X j)).2 t))) := by
        have step1 : ∀ i, finSum (fun s =>
            Field.mul ((CRNR.phiFwd (Y i)).2 (finSub hn r s))
                      (finSum (fun j => finSum (fun t =>
                        Field.mul ((CRNR.phiFwd (A i j)).2 (finSub hn s t))
                                  ((CRNR.phiFwd (X j)).2 t))))) =
            finSum (fun j => finSum (fun t =>
              Field.mul (finSum (fun s =>
                Field.mul ((CRNR.phiFwd (Y i)).2 (finSub hn r s))
                          ((CRNR.phiFwd (A i j)).2 (finSub hn s t))))
                        ((CRNR.phiFwd (X j)).2 t))) := by
          intro i
          simp only [finSum_mul_left]
          rw [finSum_comm]
          apply finSum_congr; intro j
          rw [finSum_comm]
          apply finSum_congr; intro t
          rw [finSum_mul_right]
          apply finSum_congr; intro s
          rw [Field.mul_assoc]
        rw [finSum_congr step1, finSum_comm]
        apply finSum_congr; intro j
        rw [finSum_comm]
        apply finSum_congr; intro t
        rw [finSum_mul_right]
        apply finSum_congr; intro i
        rw [finSum_mul_right, finSum_mul_right]
        rw [← finSum_bij (fun u => finAdd hn u t) (fun s => finSub hn s t)
              (fun s => finSub_add_cancel hn s t)
              (fun u => by unfold finSub; rw [finAdd_assoc, finAdd_neg_self, finAdd_zero])]
        apply finSum_congr; intro u
        have hsub1 : finSub hn (finAdd hn u t) t = u := by
          unfold finSub; rw [finAdd_assoc, finAdd_neg_self, finAdd_zero]
        have hsub2 : finSub hn r (finAdd hn u t) = finSub hn (finSub hn r t) u := by
          unfold finSub
          have hneg : finNeg hn (finAdd hn u t) = finAdd hn (finNeg hn t) (finNeg hn u) := by
            have hsum : finAdd hn (finAdd hn u t) (finAdd hn (finNeg hn t) (finNeg hn u)) = ⟨0, hn⟩ := by
              rw [finAdd_assoc, ← finAdd_assoc hn t, finAdd_neg_self, finZero_add, finAdd_neg_self]
            have h2 := congrArg (finAdd hn (finNeg hn (finAdd hn u t))) hsum
            rw [← finAdd_assoc, finAdd_comm hn (finNeg hn _), finAdd_neg_self, finZero_add, finAdd_zero] at h2
            exact h2.symm
          rw [hneg, finAdd_assoc]
        rw [hsub1, hsub2]
      exact hL
  have hzero : crnrDot hn (crnrVecMat hn Y A) X = CRNR.zero := by
    rw [hYA]
    have : CRNR.phiFwd (crnrDot hn (fun _ => (CRNR.zero : CRNR K n)) X) = CRNR.phiFwd CRNR.zero := by
      simp only [crnrDot, phiFwd_crnrSum, CRNR.phiFwd_mul, CRNR.phiFwd_zero]
      apply Prod.ext
      · simp only [Field.zero_mul]; exact finSum_zero
      · funext r
        simp only [CycRing.mul]
        have h0 : finSum (fun i => finSum (fun j =>
            Field.mul (CycRing.zero (finSub hn r j)) ((CRNR.phiFwd (X i)).2 j))) =
            finSum (fun _ : Fin p => (Field.zero : K)) := by
          apply finSum_congr; intro i
          have h1 : finSum (fun j => Field.mul (CycRing.zero (finSub hn r j)) ((CRNR.phiFwd (X i)).2 j)) =
              finSum (fun _ : Fin n => (Field.zero : K)) :=
            finSum_congr (fun j => Field.zero_mul _)
          rw [h1, finSum_zero]
        rw [h0, finSum_zero]
        rfl
    rw [← CRNR.phi_left_inv (crnrDot hn _ X), this, CRNR.phi_left_inv]
  rw [hzero] at hphi
  rw [← CRNR.phi_left_inv (crnrDot hn Y (crnrMatVec hn A X)), hphi, CRNR.phi_left_inv] at h1
  exact hYB h1

/-- Lifting a scalar-block Farkas certificate to `CRNR K n`. -/
def liftScalarCert {n m : Nat} (y0 : Fin m → K) : Fin m → CRNR K n :=
  fun i => CRNR.phiInv (y0 i, CycRing.zero)

theorem liftScalarCert_valid {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (B : Fin m → CRNR K n)
    (y0 : Fin m → K)
    (hyA : vecMat y0 (scalarMat A) = fun _ => Field.zero)
    (hyB : dot y0 (scalarVec B) ≠ Field.zero) :
    crnrVecMat hn (liftScalarCert y0) A = (fun _ => CRNR.zero) ∧
    crnrDot hn (liftScalarCert y0) B ≠ CRNR.zero := by
  constructor
  · funext j
    have hphi : CRNR.phiFwd (crnrVecMat hn (liftScalarCert y0) A j) = CRNR.phiFwd CRNR.zero := by
      simp only [crnrVecMat, liftScalarCert, phiFwd_crnrSum, CRNR.phiFwd_mul,
                 CRNR.phi_right_inv, CRNR.phiFwd_zero]
      apply Prod.ext
      · exact congrFun hyA j
      · funext r
        simp only [CycRing.mul, CycRing.zero, Field.zero_mul]
        rw [finSum_congr (fun _ => finSum_zero), finSum_zero]
    rw [← CRNR.phi_left_inv (crnrVecMat hn _ A j), hphi, CRNR.phi_left_inv]
  · intro h
    have h1 := congrArg (fun x => (CRNR.phiFwd x).1) h
    simp only [crnrDot, liftScalarCert, phiFwd_crnrSum, CRNR.phiFwd_mul,
               CRNR.phi_right_inv, CRNR.phiFwd_zero] at h1
    exact hyB h1

/-- Lifting a block-circulant Farkas certificate to `CRNR K n`. -/
def liftCircCert {n m : Nat} (hn : 0 < n) (yc : Fin (m * n) → K) : Fin m → CRNR K n :=
  fun i => CRNR.phiInv (Field.zero, fun k => yc (pairFin i (finNeg hn k)))

theorem liftCircCert_valid {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (B : Fin m → CRNR K n)
    (yc : Fin (m * n) → K)
    (hyA : vecMat yc (circMat hn A) = fun _ => Field.zero)
    (hyB : dot yc (circVec hn B) ≠ Field.zero) :
    crnrVecMat hn (liftCircCert hn yc) A = (fun _ => CRNR.zero) ∧
    crnrDot hn (liftCircCert hn yc) B ≠ CRNR.zero := by
  constructor
  · funext j
    have hphi : CRNR.phiFwd (crnrVecMat hn (liftCircCert hn yc) A j) = CRNR.phiFwd CRNR.zero := by
      simp only [crnrVecMat, liftCircCert, phiFwd_crnrSum, CRNR.phiFwd_mul,
                 CRNR.phi_right_inv, CRNR.phiFwd_zero]
      apply Prod.ext
      · simp only [Field.zero_mul]; exact finSum_zero
      · funext r
        simp only [CycRing.mul, CycRing.zero]
        -- Target is `vecMat yc (circMat hn A) (pairFin j (finNeg hn r)) = 0`!
        have ht := congrFun hyA (pairFin j (finNeg hn r))
        simp only [vecMat, circMat] at ht
        rw [finSum_prod] at ht
        have hEq : finSum (fun i => finSum (fun s =>
            Field.mul (yc (pairFin i (finNeg hn (finSub hn r s)))) ((CRNR.phiFwd (A i j)).2 s))) =
            finSum (fun i => finSum (fun t =>
              Field.mul (yc (pairFin i t))
                        ((CRNR.phiFwd (A (unpairFst hn (pairFin i t))
                                         (unpairFst hn (pairFin j (finNeg hn r))))).2
                          (finSub hn (unpairSnd hn (pairFin i t))
                                     (unpairSnd hn (pairFin j (finNeg hn r))))))) := by
          apply finSum_congr; intro i
          -- Reindex s ↦ t = finNeg hn (finSub hn r s) = finSub hn s r
          -- Inverse: s = finAdd hn t r
          rw [← finSum_bij (fun t => finAdd hn t r) (fun s => finSub hn s r)
                (fun s => finSub_add_cancel hn s r)
                (fun t => by unfold finSub; rw [finAdd_assoc, finAdd_neg_self, finAdd_zero])]
          apply finSum_congr; intro t
          rw [unpair_pair_fst hn i t, unpair_pair_snd hn i t,
              unpair_pair_fst hn j (finNeg hn r), unpair_pair_snd hn j (finNeg hn r)]
          have h1 : finNeg hn (finSub hn r (finAdd hn t r)) = t := by
            unfold finSub
            have hneg_add : finNeg hn (finAdd hn t r) = finAdd hn (finNeg hn r) (finNeg hn t) := by
              have hsum : finAdd hn (finAdd hn t r) (finAdd hn (finNeg hn r) (finNeg hn t)) = ⟨0, hn⟩ := by
                rw [finAdd_assoc, ← finAdd_assoc hn r, finAdd_neg_self, finZero_add, finAdd_neg_self]
              have h2 := congrArg (finAdd hn (finNeg hn (finAdd hn t r))) hsum
              rw [← finAdd_assoc, finAdd_comm hn (finNeg hn _), finAdd_neg_self, finZero_add, finAdd_zero] at h2
              exact h2.symm
            rw [hneg_add, ← finAdd_assoc, finAdd_neg_self, finZero_add, finNeg_neg]
          have h2 : finSub hn t (finNeg hn r) = finAdd hn t r := by
            unfold finSub; rw [finNeg_neg]
          rw [h1, h2]
        rw [hEq, ht]
    rw [← CRNR.phi_left_inv (crnrVecMat hn _ A j), hphi, CRNR.phi_left_inv]
  · intro h
    have h0 := congrArg (fun x => (CRNR.phiFwd x).2 ⟨0, hn⟩) h
    simp only [crnrDot, liftCircCert, phiFwd_crnrSum, CRNR.phiFwd_mul,
               CRNR.phi_right_inv, CRNR.phiFwd_zero, CycRing.zero, CycRing.mul] at h0
    have hdot : dot yc (circVec hn B) =
        finSum (fun i => finSum (fun s =>
          Field.mul (yc (pairFin i (finNeg hn (finSub hn ⟨0, hn⟩ s))))
                    ((CRNR.phiFwd (B i)).2 s))) := by
      unfold dot circVec
      rw [finSum_prod]
      apply finSum_congr; intro i
      apply finSum_congr; intro s
      rw [unpair_pair_fst hn i s, unpair_pair_snd hn i s, finZero_sub, finNeg_neg]
    rw [← hdot] at h0
    exact hyB h0

end Decoupling

/-! ## Section 4: Constructive Gauss–Jordan (RREF) Solver over an Arbitrary Field `K` -/

section RREF

variable {K : Type u} [Field K]

/-- Elementary row-swap on a function `Fin R → α`. -/
def swapRows {R : Nat} {α : Type v} (r1 r2 : Fin R) (f : Fin R → α) : Fin R → α :=
  fun r => if r = r1 then f r2 else if r = r2 then f r1 else f r

/-- Elementary row-scaling on row `r0` by `s`. -/
def scaleRow {R : Nat} (r0 : Fin R) (s : K) (f : Fin R → K) : Fin R → K :=
  fun r => if r = r0 then Field.mul s (f r0) else f r

def scaleMatRow {R C : Nat} (r0 : Fin R) (s : K) (M : Fin R → Fin C → K) : Fin R → Fin C → K :=
  fun r c => if r = r0 then Field.mul s (M r0 c) else M r c

/-- Elementary row-elimination: subtract `factor r` times row `r0` from every row `r ≠ r0`. -/
def elimVec {R : Nat} (r0 : Fin R) (factor : Fin R → K) (b : Fin R → K) : Fin R → K :=
  fun r => if r = r0 then b r else Field.sub (b r) (Field.mul (factor r) (b r0))

def elimMat {R C : Nat} (r0 : Fin R) (factor : Fin R → K) (M : Fin R → Fin C → K) :
    Fin R → Fin C → K :=
  fun r c => if r = r0 then M r c else Field.sub (M r c) (Field.mul (factor r) (M r0 c))

/-- Gauss–Jordan state maintaining `(M, b, P, nextRow, pivCol, pivRow)`. -/
structure RREFState (K : Type u) (R C : Nat) where
  M : Fin R → Fin C → K
  b : Fin R → K
  P : Fin R → Fin R → K
  nextRow : Nat
  pivCol : Fin R → Option (Fin C)
  pivRow : Fin C → Option (Fin R)

def initState {R C : Nat} (M : Fin R → Fin C → K) (b : Fin R → K) : RREFState K R C where
  M := M
  b := b
  P := fun r k => if r = k then Field.one else Field.zero
  nextRow := 0
  pivCol := fun _ => none
  pivRow := fun _ => none

/-- Full invariant for Gauss–Jordan elimination after processing columns `< colBound`. -/
structure RREFInv {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K)
    (st : RREFState K R C) (colBound : Nat) : Prop where
  nextRow_le : st.nextRow ≤ R
  trackM : ∀ r c, dot (st.P r) (fun k => M0 k c) = st.M r c
  trackb : ∀ r, dot (st.P r) b0 = st.b r
  solEquiv : ∀ x, matVec M0 x = b0 ↔ matVec st.M x = st.b
  pivBij : ∀ r c, st.pivCol r = some c ↔ st.pivRow c = some r
  pivDom : ∀ r, (st.pivCol r).isSome ↔ r.val < st.nextRow
  pivBound : ∀ r c, st.pivCol r = some c → c.val < colBound
  pivOne : ∀ r c, st.pivCol r = some c → st.M r c = Field.one
  pivZero : ∀ r c, st.pivCol r = some c → ∀ r', r' ≠ r → st.M r' c = Field.zero
  tailZero : ∀ r, st.nextRow ≤ r.val → ∀ c : Fin C, c.val < colBound → st.M r c = Field.zero

theorem initState_inv {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K) :
    RREFInv M0 b0 (initState M0 b0) 0 where
  nextRow_le := Nat.zero_le R
  trackM := fun r c => by
    unfold initState dot
    simp only
    have h : finSum (fun k : Fin R => Field.mul (if r = k then Field.one else Field.zero) (M0 k c)) =
             finSum (fun k : Fin R => if k = r then M0 r c else Field.zero) := by
      apply finSum_congr; intro k
      by_cases hk : k = r
      · subst hk; simp [Field.one_mul]
      · have hne : r ≠ k := fun h => hk h.symm
        simp [hk, hne, Field.zero_mul]
    rw [h, finSum_single]
  trackb := fun r => by
    unfold initState dot
    simp only
    have h : finSum (fun k : Fin R => Field.mul (if r = k then Field.one else Field.zero) (b0 k)) =
             finSum (fun k : Fin R => if k = r then b0 r else Field.zero) := by
      apply finSum_congr; intro k
      by_cases hk : k = r
      · subst hk; simp [Field.one_mul]
      · have hne : r ≠ k := fun h => hk h.symm
        simp [hk, hne, Field.zero_mul]
    rw [h, finSum_single]
  solEquiv := fun _ => Iff.rfl
  pivBij := fun _ _ => by simp [initState]
  pivDom := fun r => by simp [initState]
  pivBound := fun _ _ h => by simp [initState] at h
  pivOne := fun _ _ h => by simp [initState] at h
  pivZero := fun _ _ h => by simp [initState] at h
  tailZero := fun _ _ c hc => absurd hc (Nat.not_lt_zero _)

/-- Search for a row `r` with `r.val ≥ start` such that `M r col ≠ 0`. -/
def findPivotAux {R C : Nat} (M : Fin R → Fin C → K) (col : Fin C) :
    (k : Nat) → k ≤ R → Option (Fin R)
  | 0, _ => none
  | k + 1, hk =>
    match findPivotAux M col k (Nat.le_of_lt hk) with
    | some r => some r
    | none =>
      let r : Fin R := ⟨k, hk⟩
      if M r col ≠ Field.zero then some r else none

def findPivot {R C : Nat} (M : Fin R → Fin C → K) (start : Nat) (col : Fin C) : Option (Fin R) :=
  let rec go : Nat → Nat → Option (Fin R)
    | 0, _ => none
    | fuel + 1, k =>
      if hlt : k < R then
        let r : Fin R := ⟨k, hlt⟩
        if M r col ≠ Field.zero then some r
        else go fuel (k + 1)
      else none
  go (R - start) start

theorem findPivot_go_spec {R C : Nat} (M : Fin R → Fin C → K) (col : Fin C) :
    ∀ (fuel k : Nat), k + fuel = R →
      (∀ r, findPivot.go M col fuel k = some r → k ≤ r.val ∧ M r col ≠ Field.zero) ∧
      (findPivot.go M col fuel k = none → ∀ r : Fin R, k ≤ r.val → M r col = Field.zero) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    unfold findPivot.go
    constructor
    · intro r hr; cases hr
    · intro _ r hr; omega
  | succ d ih =>
    intro k hk
    have hlt : k < R := by omega
    unfold findPivot.go
    simp only [hlt, ↓reduceDIte]
    by_cases hnz : M ⟨k, hlt⟩ col ≠ Field.zero
    · rw [ite_eq_left_iff.mpr (fun h => absurd hnz h)]
      constructor
      · intro r hr
        injection hr with hr'
        subst hr'
        exact ⟨Nat.le_refl k, hnz⟩
      · intro hnone; cases hnone
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)]
      have h0 : M ⟨k, hlt⟩ col = Field.zero := by
        by_cases he : M ⟨k, hlt⟩ col = Field.zero
        · exact he
        · exact absurd he hnz
      have ⟨hsome, hnone⟩ := ih (k + 1) (by omega)
      constructor
      · intro r hr
        have ⟨hge, hne⟩ := hsome r hr
        exact ⟨Nat.le_of_succ_le hge, hne⟩
      · intro hn r hr
        rcases Nat.eq_or_lt_of_le hr with heq | hgt
        · have hr_eq : r = ⟨k, hlt⟩ := Fin.ext heq.symm
          rw [hr_eq]; exact h0
        · exact hnone hn r hgt

/-- Process column `col` in Gauss–Jordan elimination. -/
def stepCol {R C : Nat} (st : RREFState K R C) (col : Fin C) : RREFState K R C :=
  match findPivot st.M st.nextRow col with
  | none => st
  | some piv =>
    if hlt : st.nextRow < R then
      let r0 : Fin R := ⟨st.nextRow, hlt⟩
      -- 1. Swap rows r0 and piv
      let M1 := swapRows r0 piv st.M
      let b1 := swapRows r0 piv st.b
      let P1 := swapRows r0 piv st.P
      -- 2. Scale row r0 by (M1 r0 col)⁻¹
      let s := Field.inv (M1 r0 col)
      let M2 := scaleMatRow r0 s M1
      let b2 := scaleRow r0 s b1
      let P2 := scaleMatRow r0 s P1
      -- 3. Eliminate column col in all other rows
      let factor := fun r => M2 r col
      let M3 := elimMat r0 factor M2
      let b3 := elimVec r0 factor b2
      let P3 := elimMat r0 factor P2
      { M := M3
        b := b3
        P := P3
        nextRow := st.nextRow + 1
        pivCol := fun r => if r = r0 then some col else st.pivCol r
        pivRow := fun c => if c = col then some r0 else st.pivRow c }
    else st

theorem stepCol_inv {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K)
    (st : RREFState K R C) (col : Fin C) (hinv : RREFInv M0 b0 st col.val) :
    RREFInv M0 b0 (stepCol st col) (col.val + 1) := by
  unfold stepCol
  have hle : st.nextRow ≤ R := hinv.nextRow_le
  have hfp_eq : findPivot st.M st.nextRow col = findPivot.go st.M col (R - st.nextRow) st.nextRow := rfl
  have ⟨hsome, hnone⟩ := findPivot_go_spec st.M col (R - st.nextRow) st.nextRow (Nat.add_sub_of_le hle)
  rw [hfp_eq]
  cases hres : findPivot.go st.M col (R - st.nextRow) st.nextRow with
  | none =>
    -- No pivot in column `col`: state unchanged, all rows ≥ nextRow have M r col = 0
    exact
      { nextRow_le := hinv.nextRow_le
        trackM := hinv.trackM
        trackb := hinv.trackb
        solEquiv := hinv.solEquiv
        pivBij := hinv.pivBij
        pivDom := hinv.pivDom
        pivBound := fun r c h => Nat.lt_succ_of_lt (hinv.pivBound r c h)
        pivOne := hinv.pivOne
        pivZero := hinv.pivZero
        tailZero := fun r hr c hc => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hlt | heq
          · exact hinv.tailZero r hr c hlt
          · have hc_eq : c = col := Fin.ext heq
            rw [hc_eq]
            exact hnone hres r hr }
  | some piv =>
    have ⟨hpiv_ge, hpiv_nz⟩ := hsome piv hres
    have hlt : st.nextRow < R := Nat.lt_of_le_of_lt hpiv_ge piv.isLt
    simp only [hlt, ↓reduceDIte]
    let r0 : Fin R := ⟨st.nextRow, hlt⟩
    let M1 := swapRows r0 piv st.M
    let b1 := swapRows r0 piv st.b
    let P1 := swapRows r0 piv st.P
    have hM1_r0_col : M1 r0 col = st.M piv col := by
      simp [M1, swapRows]
    have hM1_nz : M1 r0 col ≠ Field.zero := by rw [hM1_r0_col]; exact hpiv_nz
    let s := Field.inv (M1 r0 col)
    let M2 := scaleMatRow r0 s M1
    let b2 := scaleRow r0 s b1
    let P2 := scaleMatRow r0 s P1
    let factor := fun r => M2 r col
    let M3 := elimMat r0 factor M2
    let b3 := elimVec r0 factor b2
    let P3 := elimMat r0 factor P2
    -- Helper: row r0 of M1, M2, M3 is 0 on columns < col
    have hM1_r0_lt : ∀ c : Fin C, c.val < col.val → M1 r0 c = Field.zero := by
      intro c hc
      simp only [M1, swapRows, ↓reduceIte]
      exact hinv.tailZero piv hpiv_ge c hc
    have hM2_r0_lt : ∀ c : Fin C, c.val < col.val → M2 r0 c = Field.zero := by
      intro c hc
      simp only [M2, scaleMatRow, ↓reduceIte]
      rw [hM1_r0_lt c hc, Field.mul_zero]
    have hM2_r0_col : M2 r0 col = Field.one := by
      simp only [M2, scaleMatRow, ↓reduceIte, s]
      exact Field.inv_mul_cancel (M1 r0 col) hM1_nz
    -- Step 1 invariants (swap)
    have htrackM1 : ∀ r c, dot (P1 r) (fun k => M0 k c) = M1 r c := by
      intro r c; simp only [P1, M1, swapRows]
      by_cases h1 : r = r0
      · subst h1; simp [hinv.trackM piv c]
      · by_cases h2 : r = piv
        · subst h2; simp [h1, hinv.trackM r0 c]
        · simp [h1, h2, hinv.trackM r c]
    have htrackb1 : ∀ r, dot (P1 r) b0 = b1 r := by
      intro r; simp only [P1, b1, swapRows]
      by_cases h1 : r = r0
      · subst h1; simp [hinv.trackb piv]
      · by_cases h2 : r = piv
        · subst h2; simp [h1, hinv.trackb r0]
        · simp [h1, h2, hinv.trackb r]
    have hsol1 : ∀ x, matVec st.M x = st.b ↔ matVec M1 x = b1 := by
      intro x
      constructor
      · intro h; funext r; simp only [matVec, M1, b1, swapRows]
        by_cases h1 : r = r0
        · subst h1; simp only [↓reduceIte]; exact congrFun h piv
        · by_cases h2 : r = piv
          · subst h2; simp only [h1, ↓reduceIte]; exact congrFun h r0
          · simp only [h1, h2, ↓reduceIte]; exact congrFun h r
      · intro h; funext r
        by_cases h1 : r = r0
        · subst h1
          have hp := congrFun h piv
          simp only [matVec, M1, b1, swapRows] at hp
          by_cases hpr : piv = r0
          · subst hpr; simp only [↓reduceIte] at hp; exact hp
          · simp only [hpr, ↓reduceIte] at hp; exact hp
        · by_cases h2 : r = piv
          · subst h2
            have hr0 := congrFun h r0
            simp only [matVec, M1, b1, swapRows, ↓reduceIte] at hr0
            exact hr0
          · have hr := congrFun h r
            simp only [matVec, M1, b1, swapRows, h1, h2, ↓reduceIte] at hr
            exact hr
    -- Step 2 invariants (scale)
    have htrackM2 : ∀ r c, dot (P2 r) (fun k => M0 k c) = M2 r c := by
      intro r c
      by_cases h1 : r = r0
      · subst h1
        have hP : P2 r0 = fun k => Field.mul s (P1 r0 k) := by
          funext k; simp [P2, scaleMatRow]
        have hM : M2 r0 c = Field.mul s (M1 r0 c) := by simp [M2, scaleMatRow]
        rw [hP, hM]
        unfold dot
        have h : finSum (fun k => Field.mul (Field.mul s (P1 r0 k)) (M0 k c)) =
                 Field.mul s (finSum (fun k => Field.mul (P1 r0 k) (M0 k c))) := by
          rw [finSum_mul_left]
          exact finSum_congr (fun k => Field.mul_assoc s (P1 r0 k) (M0 k c))
        rw [h]; exact congrArg (Field.mul s) (htrackM1 r0 c)
      · have hP : P2 r = P1 r := by funext k; simp [P2, scaleMatRow, h1]
        have hM : M2 r c = M1 r c := by simp [M2, scaleMatRow, h1]
        rw [hP, hM]; exact htrackM1 r c
    have htrackb2 : ∀ r, dot (P2 r) b0 = b2 r := by
      intro r
      by_cases h1 : r = r0
      · subst h1
        have hP : P2 r0 = fun k => Field.mul s (P1 r0 k) := by
          funext k; simp [P2, scaleMatRow]
        have hb : b2 r0 = Field.mul s (b1 r0) := by simp [b2, scaleRow]
        rw [hP, hb]
        unfold dot
        have h : finSum (fun k => Field.mul (Field.mul s (P1 r0 k)) (b0 k)) =
                 Field.mul s (finSum (fun k => Field.mul (P1 r0 k) (b0 k))) := by
          rw [finSum_mul_left]
          exact finSum_congr (fun k => Field.mul_assoc s (P1 r0 k) (b0 k))
        rw [h]; exact congrArg (Field.mul s) (htrackb1 r0)
      · have hP : P2 r = P1 r := by funext k; simp [P2, scaleMatRow, h1]
        have hb : b2 r = b1 r := by simp [b2, scaleRow, h1]
        rw [hP, hb]; exact htrackb1 r
    have hs_nz : s ≠ Field.zero := by
      intro hs0
      have h1 : Field.mul s (M1 r0 col) = Field.one := Field.inv_mul_cancel _ hM1_nz
      rw [hs0, Field.zero_mul] at h1
      exact Field.zero_ne_one h1
    have hsol2 : ∀ x, matVec M1 x = b1 ↔ matVec M2 x = b2 := by
      intro x
      have hM2_r0 : matVec M2 x r0 = Field.mul s (matVec M1 x r0) := by
        unfold matVec dot
        rw [finSum_mul_left]
        apply finSum_congr; intro c
        simp only [M2, scaleMatRow, ↓reduceIte]
        exact Field.mul_assoc s (M1 r0 c) (x c)
      have hM2_ne : ∀ r, r ≠ r0 → matVec M2 x r = matVec M1 x r := by
        intro r hr
        unfold matVec dot
        apply finSum_congr; intro c
        simp [M2, scaleMatRow, hr]
      constructor
      · intro h; funext r
        by_cases h1 : r = r0
        · subst h1; rw [hM2_r0]; simp only [b2, scaleRow, ↓reduceIte]; rw [congrFun h r0]
        · rw [hM2_ne r h1]; simp only [b2, scaleRow, h1, ↓reduceIte]; exact congrFun h r
      · intro h; funext r
        have hr := congrFun h r
        by_cases h1 : r = r0
        · subst h1; rw [hM2_r0] at hr; simp only [b2, scaleRow, ↓reduceIte] at hr
          exact Field.mul_left_cancel hs_nz hr
        · rw [hM2_ne r h1] at hr; simp only [b2, scaleRow, h1, ↓reduceIte] at hr
          exact hr
    -- Step 3 invariants (eliminate)
    have htrackM3 : ∀ r c, dot (P3 r) (fun k => M0 k c) = M3 r c := by
      intro r c
      by_cases h1 : r = r0
      · subst h1
        have hP : P3 r0 = P2 r0 := by funext k; simp [P3, elimMat]
        have hM : M3 r0 c = M2 r0 c := by simp [M3, elimMat]
        rw [hP, hM]; exact htrackM2 r0 c
      · have hP : P3 r = fun k => Field.sub (P2 r k) (Field.mul (factor r) (P2 r0 k)) := by
          funext k; simp [P3, elimMat, h1]
        have hM : M3 r c = Field.sub (M2 r c) (Field.mul (factor r) (M2 r0 c)) := by
          simp [M3, elimMat, h1]
        rw [hP, hM]
        unfold dot
        have hsub : finSum (fun k => Field.mul (Field.sub (P2 r k) (Field.mul (factor r) (P2 r0 k))) (M0 k c)) =
            Field.sub (finSum (fun k => Field.mul (P2 r k) (M0 k c)))
                      (Field.mul (factor r) (finSum (fun k => Field.mul (P2 r0 k) (M0 k c)))) := by
          rw [finSum_mul_left, ← finSum_sub]
          apply finSum_congr; intro k
          rw [Field.mul_sub_right, Field.mul_assoc]
        rw [hsub]
        have hA := htrackM2 r c
        have hB := htrackM2 r0 c
        unfold dot at hA hB
        rw [hA, hB]
    have htrackb3 : ∀ r, dot (P3 r) b0 = b3 r := by
      intro r
      by_cases h1 : r = r0
      · subst h1
        have hP : P3 r0 = P2 r0 := by funext k; simp [P3, elimMat]
        have hb : b3 r0 = b2 r0 := by simp [b3, elimVec]
        rw [hP, hb]; exact htrackb2 r0
      · have hP : P3 r = fun k => Field.sub (P2 r k) (Field.mul (factor r) (P2 r0 k)) := by
          funext k; simp [P3, elimMat, h1]
        have hb : b3 r = Field.sub (b2 r) (Field.mul (factor r) (b2 r0)) := by
          simp [b3, elimVec, h1]
        rw [hP, hb]
        unfold dot
        have hsub : finSum (fun k => Field.mul (Field.sub (P2 r k) (Field.mul (factor r) (P2 r0 k))) (b0 k)) =
            Field.sub (finSum (fun k => Field.mul (P2 r k) (b0 k)))
                      (Field.mul (factor r) (finSum (fun k => Field.mul (P2 r0 k) (b0 k)))) := by
          rw [finSum_mul_left, ← finSum_sub]
          apply finSum_congr; intro k
          rw [Field.mul_sub_right, Field.mul_assoc]
        rw [hsub]
        have hA := htrackb2 r
        have hB := htrackb2 r0
        unfold dot at hA hB
        rw [hA, hB]
    have hsol3 : ∀ x, matVec M2 x = b2 ↔ matVec M3 x = b3 := by
      intro x
      have hrow_r0 : matVec M3 x r0 = matVec M2 x r0 ∧ b3 r0 = b2 r0 := by
        constructor
        · unfold matVec dot; apply finSum_congr; intro c; simp [M3, elimMat]
        · simp [b3, elimVec]
      have hrow_ne : ∀ r, r ≠ r0 →
          matVec M3 x r = Field.sub (matVec M2 x r) (Field.mul (factor r) (matVec M2 x r0)) := by
        intro r hr
        unfold matVec dot
        rw [finSum_mul_left, ← finSum_sub]
        apply finSum_congr; intro c
        simp only [M3, elimMat, hr, ↓reduceIte]
        rw [Field.mul_sub_right, Field.mul_assoc]
      constructor
      · intro h; funext r
        by_cases h1 : r = r0
        · subst h1; rw [hrow_r0.1, hrow_r0.2]; exact congrFun h r0
        · rw [hrow_ne r h1]; simp only [b3, elimVec, h1, ↓reduceIte]
          rw [congrFun h r, congrFun h r0]
      · intro h; funext r
        have hr0 : matVec M2 x r0 = b2 r0 := by
          have := congrFun h r0; rw [hrow_r0.1, hrow_r0.2] at this; exact this
        by_cases h1 : r = r0
        · subst h1; exact hr0
        · have hr := congrFun h r
          rw [hrow_ne r h1, hr0] at hr
          simp only [b3, elimVec, h1, ↓reduceIte] at hr
          have hadd := congrArg (fun v => Field.add v (Field.mul (factor r) (b2 r0))) hr
          rw [Field.sub_add_cancel, Field.sub_add_cancel] at hadd
          exact hadd
    -- Preservation of entries in columns < col for rows < nextRow (and rows ≥ nextRow remain 0!)
    have hM3_lt_col : ∀ r : Fin R, ∀ c : Fin C, c.val < col.val →
        (r.val < st.nextRow → M3 r c = st.M r c) ∧ (st.nextRow ≤ r.val → M3 r c = Field.zero) := by
      intro r c hc
      have hM1_r : (r.val < st.nextRow → M1 r c = st.M r c) ∧ (st.nextRow ≤ r.val → M1 r c = Field.zero) := by
        constructor
        · intro hr_lt
          have hne1 : r ≠ r0 := fun heq => Nat.ne_of_lt hr_lt (congrArg Fin.val heq)
          have hne2 : r ≠ piv := fun heq => Nat.not_le_of_gt hr_lt (by rw [heq]; exact hpiv_ge)
          simp [M1, swapRows, hne1, hne2]
        · intro hr_ge
          simp only [M1, swapRows]
          by_cases h1 : r = r0
          · subst h1; simp [hinv.tailZero piv hpiv_ge c hc]
          · by_cases h2 : r = piv
            · subst h2; simp [h1, hinv.tailZero r0 (Nat.le_refl _) c hc]
            · simp [h1, h2, hinv.tailZero r hr_ge c hc]
      have hM2_r : (r.val < st.nextRow → M2 r c = st.M r c) ∧ (st.nextRow ≤ r.val → M2 r c = Field.zero) := by
        constructor
        · intro hr_lt
          have hne1 : r ≠ r0 := fun heq => Nat.ne_of_lt hr_lt (congrArg Fin.val heq)
          simp [M2, scaleMatRow, hne1, hM1_r.1 hr_lt]
        · intro hr_ge
          by_cases h1 : r = r0
          · subst h1; exact hM2_r0_lt c hc
          · simp [M2, scaleMatRow, h1, hM1_r.2 hr_ge]
      constructor
      · intro hr_lt
        have hne1 : r ≠ r0 := fun heq => Nat.ne_of_lt hr_lt (congrArg Fin.val heq)
        simp only [M3, elimMat, hne1, ↓reduceIte]
        rw [hM2_r.1 hr_lt, hM2_r0_lt c hc, Field.mul_zero, Field.sub_zero]
      · intro hr_ge
        by_cases h1 : r = r0
        · subst h1; simp only [M3, elimMat, ↓reduceIte]; exact hM2_r0_lt c hc
        · simp only [M3, elimMat, h1, ↓reduceIte]
          rw [hM2_r.2 hr_ge, hM2_r0_lt c hc, Field.mul_zero, Field.sub_zero]
    -- Column `col` in M3: 1 at r0, 0 everywhere else
    have hM3_col_r0 : M3 r0 col = Field.one := by
      simp only [M3, elimMat, ↓reduceIte]; exact hM2_r0_col
    have hM3_col_ne : ∀ r', r' ≠ r0 → M3 r' col = Field.zero := by
      intro r' hr'
      simp only [M3, elimMat, hr', ↓reduceIte, factor]
      rw [hM2_r0_col, Field.mul_one, Field.sub_self]
    -- Old pivot col is never equal to `col`, and old pivot row is never equal to `r0`
    have hold_col_ne : ∀ r c, st.pivCol r = some c → c ≠ col := fun r c h heq => by
      have hltc := hinv.pivBound r c h
      rw [heq] at hltc
      exact Nat.lt_irrefl col.val hltc
    have hold_row_ne : ∀ r c, st.pivCol r = some c → r ≠ r0 := fun r c h heq => by
      have hdom := (hinv.pivDom r).mp (by rw [h]; rfl)
      rw [heq] at hdom
      exact Nat.lt_irrefl st.nextRow hdom
    exact
      { nextRow_le := hlt
        trackM := htrackM3
        trackb := htrackb3
        solEquiv := fun x => (hinv.solEquiv x).trans ((hsol1 x).trans ((hsol2 x).trans (hsol3 x)))
        pivBij := fun r c => by
          change (if r = r0 then some col else st.pivCol r) = some c ↔
                 (if c = col then some r0 else st.pivRow c) = some r
          by_cases hr : r = r0
          · subst hr
            by_cases hc : c = col
            · subst hc; simp
            · simp only [↓reduceIte, hc]
              constructor
              · intro h; injection h with h'; exact absurd h'.symm hc
              · intro h
                have h2 := (hinv.pivBij r0 c).mpr h
                exact absurd rfl (hold_row_ne r0 c h2)
          · by_cases hc : c = col
            · subst hc
              simp only [hr, ↓reduceIte]
              constructor
              · intro h; exact absurd rfl (hold_col_ne r c h)
              · intro h; injection h with h'; exact absurd h'.symm hr
            · simp only [hr, hc, ↓reduceIte]
              exact hinv.pivBij r c
        pivDom := fun r => by
          change (if r = r0 then some col else st.pivCol r).isSome ↔ r.val < st.nextRow + 1
          by_cases hr : r = r0
          · subst hr
            simp only [↓reduceIte, Option.isSome_some, true_iff]
            exact Nat.lt_succ_self st.nextRow
          · simp only [hr, ↓reduceIte]
            rw [hinv.pivDom r]
            constructor
            · exact Nat.lt_succ_of_lt
            · intro hlt'
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt') with h1 | h2
              · exact h1
              · exact absurd (Fin.ext h2) hr
        pivBound := fun r c h => by
          change (if r = r0 then some col else st.pivCol r) = some c at h
          by_cases hr : r = r0
          · subst hr; simp only [↓reduceIte] at h
            injection h with hc; rw [← hc]; exact Nat.lt_succ_self col.val
          · simp only [hr, ↓reduceIte] at h
            exact Nat.lt_succ_of_lt (hinv.pivBound r c h)
        pivOne := fun r c h => by
          change (if r = r0 then some col else st.pivCol r) = some c at h
          change M3 r c = Field.one
          by_cases hr : r = r0
          · subst hr; simp only [↓reduceIte] at h
            injection h with hc; rw [← hc]; exact hM3_col_r0
          · simp only [hr, ↓reduceIte] at h
            have hr_lt : r.val < st.nextRow := (hinv.pivDom r).mp (by rw [h]; rfl)
            have hc_lt : c.val < col.val := hinv.pivBound r c h
            rw [(hM3_lt_col r c hc_lt).1 hr_lt]
            exact hinv.pivOne r c h
        pivZero := fun r c h r' hr' => by
          change (if r = r0 then some col else st.pivCol r) = some c at h
          change M3 r' c = Field.zero
          by_cases hr : r = r0
          · subst hr; simp only [↓reduceIte] at h
            injection h with hc; rw [← hc]; exact hM3_col_ne r' hr'
          · simp only [hr, ↓reduceIte] at h
            have hc_lt : c.val < col.val := hinv.pivBound r c h
            by_cases hr'_lt : r'.val < st.nextRow
            · rw [(hM3_lt_col r' c hc_lt).1 hr'_lt]
              exact hinv.pivZero r c h r' hr'
            · exact (hM3_lt_col r' c hc_lt).2 (Nat.le_of_not_lt hr'_lt)
        tailZero := fun r hr c hc => by
          change st.nextRow + 1 ≤ r.val at hr
          change M3 r c = Field.zero
          have hr_ge : st.nextRow ≤ r.val := Nat.le_of_succ_le hr
          have hr_ne : r ≠ r0 := fun heq => by
            have hv : r.val = st.nextRow := congrArg Fin.val heq
            omega
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hltc | heqc
          · exact (hM3_lt_col r c hltc).2 hr_ge
          · have hc_eq : c = col := Fin.ext heqc
            rw [hc_eq]; exact hM3_col_ne r hr_ne }

/-- Run Gauss–Jordan elimination across columns `0, ..., k - 1`. -/
def runRREFAux {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K) :
    (k : Nat) → k ≤ C → RREFState K R C
  | 0, _ => initState M0 b0
  | k + 1, hk => stepCol (runRREFAux M0 b0 k (Nat.le_of_lt hk)) ⟨k, hk⟩

theorem runRREFAux_inv {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K) :
    ∀ (k : Nat) (hk : k ≤ C), RREFInv M0 b0 (runRREFAux M0 b0 k hk) k
  | 0, _ => initState_inv M0 b0
  | k + 1, hk => stepCol_inv M0 b0 (runRREFAux M0 b0 k (Nat.le_of_lt hk)) ⟨k, hk⟩
      (runRREFAux_inv M0 b0 k (Nat.le_of_lt hk))

def runRREF {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K) : RREFState K R C :=
  runRREFAux M0 b0 C (Nat.le_refl C)

theorem runRREF_inv {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K) :
    RREFInv M0 b0 (runRREF M0 b0) C :=
  runRREFAux_inv M0 b0 C (Nat.le_refl C)

/-- Search for an inconsistent row `r` with `r.val ≥ nextRow` and `b r ≠ 0`. -/
def findInconsistentRow {R : Nat} (b : Fin R → K) (start : Nat) : Option (Fin R) :=
  let rec go : Nat → Nat → Option (Fin R)
    | 0, _ => none
    | fuel + 1, k =>
      if hlt : k < R then
        let r : Fin R := ⟨k, hlt⟩
        if b r ≠ Field.zero then some r
        else go fuel (k + 1)
      else none
  go (R - start) start

theorem findInconsistentRow_go_spec {R : Nat} (b : Fin R → K) :
    ∀ (fuel k : Nat), k + fuel = R →
      (∀ r, findInconsistentRow.go b fuel k = some r → k ≤ r.val ∧ b r ≠ Field.zero) ∧
      (findInconsistentRow.go b fuel k = none → ∀ r : Fin R, k ≤ r.val → b r = Field.zero) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    unfold findInconsistentRow.go
    constructor
    · intro r hr; cases hr
    · intro _ r hr; omega
  | succ d ih =>
    intro k hk
    have hlt : k < R := by omega
    unfold findInconsistentRow.go
    simp only [hlt, ↓reduceDIte]
    by_cases hnz : b ⟨k, hlt⟩ ≠ Field.zero
    · rw [ite_eq_left_iff.mpr (fun h => absurd hnz h)]
      constructor
      · intro r hr; injection hr with hr'; subst hr'; exact ⟨Nat.le_refl k, hnz⟩
      · intro hnone; cases hnone
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)]
      have h0 : b ⟨k, hlt⟩ = Field.zero := by
        by_cases he : b ⟨k, hlt⟩ = Field.zero
        · exact he
        · exact absurd he hnz
      have ⟨hsome, hnone⟩ := ih (k + 1) (by omega)
      constructor
      · intro r hr
        have ⟨hge, hne⟩ := hsome r hr
        exact ⟨Nat.le_of_succ_le hge, hne⟩
      · intro hn r hr
        rcases Nat.eq_or_lt_of_le hr with heq | hgt
        · have hr_eq : r = ⟨k, hlt⟩ := Fin.ext heq.symm
          rw [hr_eq]; exact h0
        · exact hnone hn r hgt

/-- Particular solution extracted from consistent RREF state. -/
def rrefParticular {R C : Nat} (st : RREFState K R C) : Fin C → K :=
  fun c => match st.pivRow c with
    | some r => st.b r
    | none => Field.zero

/-- Homogeneous basis vector corresponding to free column `f`. -/
def rrefBasisVec {R C : Nat} (st : RREFState K R C) (f : Fin C) : Fin C → K :=
  fun c =>
    if c = f then Field.one
    else match st.pivRow c with
      | some r => Field.neg (st.M r f)
      | none => Field.zero

/-- All free columns of `st` as a list. -/
def rrefFreeCols {R C : Nat} (st : RREFState K R C) : List (Fin C) :=
  (List.finRange C).filter (fun c => (st.pivRow c).isNone)

/-- Result of solving a classical linear system `M x = b` over `K`. -/
inductive LinSol (K : Type u) (R C : Nat) where
  | inconsistent (cert : Fin R → K)
  | consistent (xPart : Fin C → K) (freeCols : List (Fin C)) (basis : List (Fin C → K))

def solveLinear {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K) : LinSol K R C :=
  let st := runRREF M0 b0
  match findInconsistentRow st.b st.nextRow with
  | some r => LinSol.inconsistent (st.P r)
  | none =>
    let freeCols := rrefFreeCols st
    LinSol.consistent (rrefParticular st) freeCols (freeCols.map (rrefBasisVec st))

/-- Sum of `c_f • v_f` over free columns (expressed cleanly via `finSum` over `Fin C`!). -/
def rrefFreeComb {R C : Nat} (st : RREFState K R C) (coeffs : Fin C → K) : Fin C → K :=
  fun c => finSum (fun f : Fin C =>
    if (st.pivRow f).isNone then Field.mul (coeffs f) (rrefBasisVec st f c) else Field.zero)

theorem rref_consistent_particular {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K)
    (st : RREFState K R C) (hinv : RREFInv M0 b0 st C)
    (htailb : ∀ r : Fin R, st.nextRow ≤ r.val → st.b r = Field.zero) :
    matVec M0 (rrefParticular st) = b0 := by
  rw [hinv.solEquiv]
  funext r
  unfold matVec dot
  by_cases hr : r.val < st.nextRow
  · have hsome := (hinv.pivDom r).mpr hr
    cases hpc : st.pivCol r with
    | none => simp [hpc] at hsome
    | some c0 =>
      have hpr0 : st.pivRow c0 = some r := (hinv.pivBij r c0).mp hpc
      have h1 : finSum (fun c : Fin C => Field.mul (st.M r c) (rrefParticular st c)) =
                finSum (fun c : Fin C => if c = c0 then st.b r else Field.zero) := by
        apply finSum_congr; intro c
        by_cases hc : c = c0
        · subst hc
          simp only [↓reduceIte, rrefParticular, hpr0]
          rw [hinv.pivOne r c hpc, Field.one_mul]
        · simp only [hc, ↓reduceIte, rrefParticular]
          cases hprc : st.pivRow c with
          | none => exact Field.mul_zero _
          | some r' =>
            have hpc' : st.pivCol r' = some c := (hinv.pivBij r' c).mpr hprc
            have hne : r ≠ r' := fun heq => by
              rw [heq, hpc'] at hpc
              injection hpc with hcc
              exact hc hcc
            rw [hinv.pivZero r' c hpc' r hne, Field.zero_mul]
      rw [h1, finSum_single]
  · have hge : st.nextRow ≤ r.val := Nat.le_of_not_lt hr
    have h0 : finSum (fun c : Fin C => Field.mul (st.M r c) (rrefParticular st c)) =
              finSum (fun _ : Fin C => (Field.zero : K)) := by
      apply finSum_congr; intro c
      rw [hinv.tailZero r hge c c.isLt, Field.zero_mul]
    rw [h0, finSum_zero, htailb r hge]

theorem matVec_add {R C : Nat} (M : Fin R → Fin C → K) (x y : Fin C → K) :
    matVec M (fun c => Field.add (x c) (y c)) =
    fun r => Field.add (matVec M x r) (matVec M y r) := by
  funext r
  unfold matVec dot
  rw [← finSum_add]
  exact finSum_congr (fun c => Field.left_distrib (M r c) (x c) (y c))

theorem rref_basisVec_ker_st {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K)
    (st : RREFState K R C) (hinv : RREFInv M0 b0 st C)
    (f : Fin C) (hf : st.pivRow f = none) :
    matVec st.M (rrefBasisVec st f) = fun _ => Field.zero := by
  funext r
  unfold matVec dot
  by_cases hr : r.val < st.nextRow
  · have hsome := (hinv.pivDom r).mpr hr
    cases hpc : st.pivCol r with
    | none => simp [hpc] at hsome
    | some c0 =>
      have hpr0 : st.pivRow c0 = some r := (hinv.pivBij r c0).mp hpc
      have hne_c0_f : c0 ≠ f := fun heq => by
        rw [heq, hf] at hpr0; cases hpr0
      have h1 : finSum (fun c : Fin C => Field.mul (st.M r c) (rrefBasisVec st f c)) =
                finSum (fun c : Fin C =>
                  Field.add (if c = c0 then Field.neg (st.M r f) else Field.zero)
                            (if c = f then st.M r f else Field.zero)) := by
        apply finSum_congr; intro c
        by_cases hc0 : c = c0
        · subst hc0
          simp only [↓reduceIte, hne_c0_f, Field.add_zero, rrefBasisVec, hpr0]
          rw [hinv.pivOne r c hpc, Field.one_mul]
        · by_cases hcf : c = f
          · subst hcf
            simp only [hc0, ↓reduceIte, Field.zero_add, rrefBasisVec, Field.mul_one]
          · simp only [hc0, hcf, ↓reduceIte, Field.add_zero, rrefBasisVec]
            cases hprc : st.pivRow c with
            | none => exact Field.mul_zero _
            | some r' =>
              have hpc' : st.pivCol r' = some c := (hinv.pivBij r' c).mpr hprc
              have hne : r ≠ r' := fun heq => by
                rw [heq, hpc'] at hpc
                injection hpc with hcc
                exact hc0 hcc
              rw [hinv.pivZero r' c hpc' r hne, Field.zero_mul]
      rw [h1, finSum_add, finSum_single, finSum_single, Field.add_left_neg]
  · have hge : st.nextRow ≤ r.val := Nat.le_of_not_lt hr
    have h0 : finSum (fun c : Fin C => Field.mul (st.M r c) (rrefBasisVec st f c)) =
              finSum (fun _ : Fin C => (Field.zero : K)) := by
      apply finSum_congr; intro c
      rw [hinv.tailZero r hge c c.isLt, Field.zero_mul]
    rw [h0, finSum_zero]

theorem rref_basisVec_ker {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K)
    (st : RREFState K R C) (hinv : RREFInv M0 b0 st C)
    (htailb : ∀ r : Fin R, st.nextRow ≤ r.val → st.b r = Field.zero)
    (f : Fin C) (hf : st.pivRow f = none) :
    matVec M0 (rrefBasisVec st f) = fun _ => Field.zero := by
  have hx0 : matVec M0 (rrefParticular st) = b0 :=
    rref_consistent_particular M0 b0 st hinv htailb
  have hst0 : matVec st.M (rrefParticular st) = st.b := (hinv.solEquiv _).mp hx0
  have hstf : matVec st.M (rrefBasisVec st f) = fun _ => Field.zero :=
    rref_basisVec_ker_st M0 b0 st hinv f hf
  have hsum_st : matVec st.M (fun c => Field.add (rrefParticular st c) (rrefBasisVec st f c)) = st.b := by
    rw [matVec_add, hst0, hstf]
    funext r; exact Field.add_zero (st.b r)
  have hsum_M0 : matVec M0 (fun c => Field.add (rrefParticular st c) (rrefBasisVec st f c)) = b0 :=
    (hinv.solEquiv _).mpr hsum_st
  rw [matVec_add, hx0] at hsum_M0
  funext r
  have hr := congrFun hsum_M0 r
  have hr2 : Field.add (b0 r) (matVec M0 (rrefBasisVec st f) r) = Field.add (b0 r) Field.zero := by
    rw [hr, Field.add_zero]
  exact Field.add_left_cancel hr2

theorem rref_freeComb_eval_free {R C : Nat} (st : RREFState K R C) (coeffs : Fin C → K)
    (f0 : Fin C) (hf0 : st.pivRow f0 = none) :
    rrefFreeComb st coeffs f0 = coeffs f0 := by
  unfold rrefFreeComb
  have h : finSum (fun f : Fin C =>
      if (st.pivRow f).isNone then Field.mul (coeffs f) (rrefBasisVec st f f0) else Field.zero) =
      finSum (fun f : Fin C => if f = f0 then coeffs f0 else Field.zero) := by
    apply finSum_congr; intro f
    by_cases hff : f = f0
    · subst hff
      simp [hf0, rrefBasisVec, Field.mul_one]
    · have hne : f0 ≠ f := fun h => hff h.symm
      by_cases hn : (st.pivRow f).isNone
      · simp [hff, hne, hn, rrefBasisVec, hf0, Field.mul_zero]
      · simp [hff, hn]
  rw [h, finSum_single]

theorem rref_solution_iff_affine {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K)
    (st : RREFState K R C) (hinv : RREFInv M0 b0 st C)
    (htailb : ∀ r : Fin R, st.nextRow ≤ r.val → st.b r = Field.zero)
    (x : Fin C → K) :
    matVec M0 x = b0 ↔
      x = fun c => Field.add (rrefParticular st c) (rrefFreeComb st x c) := by
  constructor
  · intro hM0
    have hst : matVec st.M x = st.b := (hinv.solEquiv x).mp hM0
    funext c
    cases hpc : st.pivRow c with
    | none =>
      simp only [rrefParticular, hpc, Field.zero_add]
      exact (rref_freeComb_eval_free st x c hpc).symm
    | some r =>
      simp only [rrefParticular, hpc]
      have hpc_col : st.pivCol r = some c := (hinv.pivBij r c).mpr hpc
      have hrow : dot (st.M r) x = st.b r := congrFun hst r
      -- Split `dot (st.M r) x` into pivot `c` + free columns!
      have hsplit : dot (st.M r) x =
          Field.add (x c) (finSum (fun f : Fin C =>
            if (st.pivRow f).isNone then Field.mul (st.M r f) (x f) else Field.zero)) := by
        unfold dot
        rw [finSum_eq_single_add_rest c]
        rw [hinv.pivOne r c hpc_col, Field.one_mul]
        congr 1
        apply finSum_congr; intro f
        by_cases hfc : f = c
        · subst hfc; simp [hpc]
        · simp only [hfc, ↓reduceIte]
          cases hpf : st.pivRow f with
          | none => simp
          | some r' =>
            have hpc' : st.pivCol r' = some f := (hinv.pivBij r' f).mpr hpf
            have hne : r ≠ r' := fun heq => by
              rw [heq, hpc'] at hpc_col
              injection hpc_col with hcc
              exact hfc hcc
            rw [hinv.pivZero r' f hpc' r hne, Field.zero_mul]
            simp
      have hcomb : rrefFreeComb st x c =
          Field.neg (finSum (fun f : Fin C =>
            if (st.pivRow f).isNone then Field.mul (st.M r f) (x f) else Field.zero)) := by
        unfold rrefFreeComb
        rw [← finSum_neg]
        apply finSum_congr; intro f
        by_cases hfn : (st.pivRow f).isNone
        · have hne : c ≠ f := fun heq => by rw [← heq, hpc] at hfn; simp at hfn
          simp only [hfn, ↓reduceIte, rrefBasisVec, hne, hpc]
          rw [Field.mul_neg, Field.mul_comm]
        · simp [hfn, Field.neg_zero]
      rw [hcomb, ← hrow, hsplit, Field.add_assoc, Field.add_right_neg, Field.add_zero]
  · intro hx
    rw [hx, hinv.solEquiv, matVec_add]
    have hx0 : matVec st.M (rrefParticular st) = st.b :=
      (hinv.solEquiv _).mp (rref_consistent_particular M0 b0 st hinv htailb)
    have hker : matVec st.M (rrefFreeComb st x) = fun _ => Field.zero := by
      funext r
      unfold matVec dot rrefFreeComb
      have h1 : finSum (fun c => Field.mul (st.M r c)
          (finSum (fun f => if (st.pivRow f).isNone then Field.mul (x f) (rrefBasisVec st f c) else Field.zero))) =
          finSum (fun f => if (st.pivRow f).isNone
            then Field.mul (x f) (matVec st.M (rrefBasisVec st f) r) else Field.zero) := by
        have h2 : finSum (fun c => Field.mul (st.M r c)
            (finSum (fun f => if (st.pivRow f).isNone then Field.mul (x f) (rrefBasisVec st f c) else Field.zero))) =
            finSum (fun c => finSum (fun f =>
              Field.mul (st.M r c) (if (st.pivRow f).isNone then Field.mul (x f) (rrefBasisVec st f c) else Field.zero))) :=
          finSum_congr (fun c => finSum_mul_left _ _)
        rw [h2, finSum_comm]
        apply finSum_congr; intro f
        by_cases hfn : (st.pivRow f).isNone
        · simp only [hfn, ↓reduceIte, matVec, dot, finSum_mul_left]
          apply finSum_congr; intro c
          rw [← Field.mul_assoc, Field.mul_comm (st.M r c) (x f), Field.mul_assoc]
        · have hfnF : (st.pivRow f).isNone = false := by
            cases hb : (st.pivRow f).isNone
            · rfl
            · exact absurd hb hfn
          simp only [hfnF, Bool.false_eq_true, ↓reduceIte, Field.mul_zero]
          exact finSum_zero
      rw [h1]
      have h3 : finSum (fun f : Fin C => if (st.pivRow f).isNone
          then Field.mul (x f) (matVec st.M (rrefBasisVec st f) r) else Field.zero) =
          finSum (fun _ : Fin C => (Field.zero : K)) := by
        apply finSum_congr; intro f
        cases hpf : st.pivRow f with
        | none =>
          simp only [Option.isNone_none, ↓reduceIte]
          rw [congrFun (rref_basisVec_ker_st M0 b0 st hinv f hpf) r, Field.mul_zero]
        | some _ => simp
      rw [h3, finSum_zero]
    rw [hx0, hker]
    funext r; exact Field.add_zero (st.b r)

theorem rref_solution_unique_coords {R C : Nat} (st : RREFState K R C)
    (c1 c2 : Fin C → K)
    (heq : (fun c => Field.add (rrefParticular st c) (rrefFreeComb st c1 c)) =
           (fun c => Field.add (rrefParticular st c) (rrefFreeComb st c2 c)))
    (f : Fin C) (hf : st.pivRow f = none) :
    c1 f = c2 f := by
  have h1 := congrFun heq f
  simp only [rrefParticular, hf, Field.zero_add] at h1
  rw [rref_freeComb_eval_free st c1 f hf, rref_freeComb_eval_free st c2 f hf] at h1
  exact h1

theorem rref_inconsistent_cert {R C : Nat} (M0 : Fin R → Fin C → K) (b0 : Fin R → K)
    (st : RREFState K R C) (hinv : RREFInv M0 b0 st C)
    (r : Fin R) (hr_ge : st.nextRow ≤ r.val) (hb_nz : st.b r ≠ Field.zero) :
    vecMat (st.P r) M0 = (fun _ => Field.zero) ∧ dot (st.P r) b0 ≠ Field.zero := by
  constructor
  · funext c
    have h1 : vecMat (st.P r) M0 c = dot (st.P r) (fun k => M0 k c) := rfl
    rw [h1, hinv.trackM r c, hinv.tailZero r hr_ge c c.isLt]
  · rw [hinv.trackb r]; exact hb_nz

end RREF

/-! ## Section 5: Complete Resolution of Open Problem 34 (`solveCRNRSystem`) -/

section OpenProblem34

variable {K : Type u} [Field K]

/-- Result of solving a system of linear `n`-cyclic refined neutrosophic algebraic equations
    `A X = B` over `K_n(I)` (`A ∈ M_{m×p}(K_n(I))`, `B ∈ (K_n(I))^m`). -/
inductive CRNRSolution (K : Type u) (n m p : Nat) where
  /-- System is inconsistent, witnessed by an explicit `K_n(I)`-Farkas certificate `Y ∈ (K_n(I))^m`
      satisfying `Y^T A = 0` and `Y^T B ≠ 0`. -/
  | inconsistent (cert : Fin m → CRNR K n)
  /-- System is consistent, witnessed by:
      - `xPart : Fin p → CRNR K n` (particular solution),
      - `st0 : RREFState K m p` (scalar-block RREF),
      - `stC : RREFState K (m * n) (p * n)` (block-circulant RREF),
      - `basis : List (Fin p → CRNR K n)` (explicit `K`-basis of `ker A`). -/
  | consistent
      (xPart : Fin p → CRNR K n)
      (st0 : RREFState K m p)
      (stC : RREFState K (m * n) (p * n))
      (basis : List (Fin p → CRNR K n))

/-- Constructive algorithm resolving Open Problem 34 over ANY field `K`, ANY `n ≥ 1`,
    and ANY rectangular dimensions `m, p`. -/
def solveCRNRSystem {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (B : Fin m → CRNR K n) : CRNRSolution K n m p :=
  let st0 := runRREF (scalarMat A) (scalarVec B)
  match findInconsistentRow st0.b st0.nextRow with
  | some r0 =>
    CRNRSolution.inconsistent (liftScalarCert (st0.P r0))
  | none =>
    let stC := runRREF (circMat hn A) (circVec hn B)
    match findInconsistentRow stC.b stC.nextRow with
    | some rC =>
      CRNRSolution.inconsistent (liftCircCert hn (stC.P rC))
    | none =>
      let xPart := unvecCRNR (rrefParticular st0) (rrefParticular stC)
      let basis0 := (rrefFreeCols st0).map (fun f =>
        unvecCRNR (rrefBasisVec st0 f) (fun _ => Field.zero))
      let basisC := (rrefFreeCols stC).map (fun f =>
        unvecCRNR (fun _ => Field.zero) (rrefBasisVec stC f))
      CRNRSolution.consistent xPart st0 stC (basis0 ++ basisC)

/-- Lift an affine combination `(c0, cC)` over the free columns of `st0` and `stC` into `(K_n(I))^p`. -/
def crnrAffinePoint {n m p : Nat}
    (st0 : RREFState K m p) (stC : RREFState K (m * n) (p * n))
    (c0 : Fin p → K) (cC : Fin (p * n) → K) : Fin p → CRNR K n :=
  unvecCRNR
    (fun j => Field.add (rrefParticular st0 j) (rrefFreeComb st0 c0 j))
    (fun t => Field.add (rrefParticular stC t) (rrefFreeComb stC cC t))

/-- Helper: if `findInconsistentRow st.b st.nextRow = none` and `st.nextRow ≤ R`,
    then every tail row has `st.b r = 0`. -/
theorem findInconsistentRow_none_tail {R : Nat} (b : Fin R → K) (start : Nat)
    (hle : start ≤ R) (hnone : findInconsistentRow b start = none) :
    ∀ r : Fin R, start ≤ r.val → b r = Field.zero :=
  (findInconsistentRow_go_spec b (R - start) start (Nat.add_sub_of_le hle)).2 hnone

theorem findInconsistentRow_some_spec {R : Nat} (b : Fin R → K) (start : Nat)
    (hle : start ≤ R) (r : Fin R) (hsome : findInconsistentRow b start = some r) :
    start ≤ r.val ∧ b r ≠ Field.zero :=
  (findInconsistentRow_go_spec b (R - start) start (Nat.add_sub_of_le hle)).1 r hsome

/-- **MAIN THEOREM 1 (Complete Resolution of Open Problem 34 — Farkas Dichotomy,
    Soundness, Nullspace Basis, Complete Affine Parameterization, and Unique Coordinates):**
    For EVERY field `K`, EVERY `n ≥ 1`, EVERY `m, p : Nat`, EVERY matrix `A ∈ M_{m×p}(K_n(I))`,
    and EVERY `B ∈ (K_n(I))^m`:
    - If `solveCRNRSystem hn A B = .inconsistent Y`, then `Y` is a valid `K_n(I)`-Farkas
      certificate (`Y^T A = 0 ∧ Y^T B ≠ 0`) and NO solution `X ∈ (K_n(I))^p` exists.
    - If `solveCRNRSystem hn A B = .consistent X0 st0 stC basis`, then:
      1. `A X0 = B` (exact particular solution),
      2. Every `V ∈ basis` satisfies `A V = 0` (exact homogeneous nullspace basis),
      3. For EVERY `X ∈ (K_n(I))^p`:
         `A X = B ↔ X = crnrAffinePoint st0 stC (scalarVec X) (circVec hn X)`,
      4. Unique coordinates on all free columns of `st0` and `stC`! -/
theorem open_problem_34_complete {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (B : Fin m → CRNR K n) :
    match solveCRNRSystem hn A B with
    | CRNRSolution.inconsistent Y =>
        crnrVecMat hn Y A = (fun _ => CRNR.zero) ∧
        crnrDot hn Y B ≠ CRNR.zero ∧
        ¬ ∃ X : Fin p → CRNR K n, crnrMatVec hn A X = B
    | CRNRSolution.consistent X0 st0 stC basis =>
        crnrMatVec hn A X0 = B ∧
        (∀ V ∈ basis, crnrMatVec hn A V = fun _ => CRNR.zero) ∧
        (∀ X : Fin p → CRNR K n,
          crnrMatVec hn A X = B ↔
            X = crnrAffinePoint st0 stC (scalarVec X) (circVec hn X)) ∧
        (∀ (c0 c0' : Fin p → K) (cC cC' : Fin (p * n) → K),
          crnrAffinePoint st0 stC c0 cC = crnrAffinePoint st0 stC c0' cC' →
          (∀ f : Fin p, st0.pivRow f = none → c0 f = c0' f) ∧
          (∀ f : Fin (p * n), stC.pivRow f = none → cC f = cC' f)) := by
  unfold solveCRNRSystem
  dsimp only
  let st0 := runRREF (scalarMat A) (scalarVec B)
  have hinv0 : RREFInv (scalarMat A) (scalarVec B) st0 p :=
    runRREF_inv (scalarMat A) (scalarVec B)
  cases hinc0 : findInconsistentRow st0.b st0.nextRow with
  | some r0 =>
    simp only
    have ⟨hr0_ge, hb0_nz⟩ := findInconsistentRow_some_spec st0.b st0.nextRow hinv0.nextRow_le r0 hinc0
    have ⟨hyA, hyB⟩ := rref_inconsistent_cert (scalarMat A) (scalarVec B) st0 hinv0 r0 hr0_ge hb0_nz
    have ⟨hYA, hYB⟩ := liftScalarCert_valid hn A B (st0.P r0) hyA hyB
    exact ⟨hYA, hYB, crnr_farkas_sound hn A B (liftScalarCert (st0.P r0)) hYA hYB⟩
  | none =>
    simp only
    have htail0 : ∀ r : Fin m, st0.nextRow ≤ r.val → st0.b r = Field.zero :=
      findInconsistentRow_none_tail st0.b st0.nextRow hinv0.nextRow_le hinc0
    let stC := runRREF (circMat hn A) (circVec hn B)
    have hinvC : RREFInv (circMat hn A) (circVec hn B) stC (p * n) :=
      runRREF_inv (circMat hn A) (circVec hn B)
    cases hincC : findInconsistentRow stC.b stC.nextRow with
    | some rC =>
      simp only
      have ⟨hrC_ge, hbC_nz⟩ := findInconsistentRow_some_spec stC.b stC.nextRow hinvC.nextRow_le rC hincC
      have ⟨hyA, hyB⟩ := rref_inconsistent_cert (circMat hn A) (circVec hn B) stC hinvC rC hrC_ge hbC_nz
      have ⟨hYA, hYB⟩ := liftCircCert_valid hn A B (stC.P rC) hyA hyB
      exact ⟨hYA, hYB, crnr_farkas_sound hn A B (liftCircCert hn (stC.P rC)) hYA hYB⟩
    | none =>
      simp only
      have htailC : ∀ r : Fin (m * n), stC.nextRow ≤ r.val → stC.b r = Field.zero :=
        findInconsistentRow_none_tail stC.b stC.nextRow hinvC.nextRow_le hincC
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- 1. Particular solution satisfies `A X0 = B`
        rw [crnr_system_iff_decoupled hn]
        rw [scalarVec_unvecCRNR, circVec_unvecCRNR hn]
        exact ⟨rref_consistent_particular (scalarMat A) (scalarVec B) st0 hinv0 htail0,
               rref_consistent_particular (circMat hn A) (circVec hn B) stC hinvC htailC⟩
      · -- 2. Every basis vector lies in `ker A`
        intro V hV
        rw [List.mem_append] at hV
        have hzero0 : scalarVec (fun _ : Fin m => (CRNR.zero : CRNR K n)) = fun _ => Field.zero := by
          funext i; simp [scalarVec, CRNR.phiFwd_zero]
        have hzeroC : circVec hn (fun _ : Fin m => (CRNR.zero : CRNR K n)) = fun _ => Field.zero := by
          funext t; simp [circVec, CRNR.phiFwd_zero, CycRing.zero]
        rw [crnr_system_iff_decoupled hn, hzero0, hzeroC]
        cases hV with
        | inl hV0 =>
          rw [List.mem_map] at hV0
          rcases hV0 with ⟨f, hf_mem, rfl⟩
          rw [rrefFreeCols, List.mem_filter] at hf_mem
          have hf_none : st0.pivRow f = none := by
            have h2 := hf_mem.2
            cases h : st0.pivRow f with
            | none => rfl
            | some v =>
              change (st0.pivRow f).isNone = true at h2
              rw [h] at h2; cases h2
          rw [scalarVec_unvecCRNR, circVec_unvecCRNR hn]
          refine ⟨rref_basisVec_ker (scalarMat A) (scalarVec B) st0 hinv0 htail0 f hf_none, ?_⟩
          funext tr; unfold matVec dot
          rw [finSum_congr (fun _ => Field.mul_zero _), finSum_zero]
        | inr hVC =>
          rw [List.mem_map] at hVC
          rcases hVC with ⟨f, hf_mem, rfl⟩
          rw [rrefFreeCols, List.mem_filter] at hf_mem
          have hf_none : stC.pivRow f = none := by
            have h2 := hf_mem.2
            cases h : stC.pivRow f with
            | none => rfl
            | some v =>
              change (stC.pivRow f).isNone = true at h2
              rw [h] at h2; cases h2
          rw [scalarVec_unvecCRNR, circVec_unvecCRNR hn]
          refine ⟨?_, rref_basisVec_ker (circMat hn A) (circVec hn B) stC hinvC htailC f hf_none⟩
          funext i; unfold matVec dot
          rw [finSum_congr (fun _ => Field.mul_zero _), finSum_zero]
      · -- 3. Complete affine parameterization
        intro X
        rw [crnr_system_iff_decoupled hn]
        rw [rref_solution_iff_affine (scalarMat A) (scalarVec B) st0 hinv0 htail0 (scalarVec X)]
        rw [rref_solution_iff_affine (circMat hn A) (circVec hn B) stC hinvC htailC (circVec hn X)]
        constructor
        · intro ⟨h0, hC⟩
          unfold crnrAffinePoint
          rw [← h0, ← hC, unvecCRNR_inv hn]
        · intro hX
          constructor
          · have h := congrArg scalarVec hX
            unfold crnrAffinePoint at h
            rw [scalarVec_unvecCRNR] at h
            exact h
          · have h := congrArg (circVec hn) hX
            unfold crnrAffinePoint at h
            rw [circVec_unvecCRNR hn] at h
            exact h
      · -- 4. Unique coordinates on all free columns
        intro c0 c0' cC cC' heq
        have h0 : (fun j => Field.add (rrefParticular st0 j) (rrefFreeComb st0 c0 j)) =
                  (fun j => Field.add (rrefParticular st0 j) (rrefFreeComb st0 c0' j)) := by
          have h := congrArg scalarVec heq
          unfold crnrAffinePoint at h
          rw [scalarVec_unvecCRNR, scalarVec_unvecCRNR] at h
          exact h
        have hC : (fun t => Field.add (rrefParticular stC t) (rrefFreeComb stC cC t)) =
                  (fun t => Field.add (rrefParticular stC t) (rrefFreeComb stC cC' t)) := by
          have h := congrArg (circVec hn) heq
          unfold crnrAffinePoint at h
          rw [circVec_unvecCRNR hn, circVec_unvecCRNR hn] at h
          exact h
        exact ⟨rref_solution_unique_coords st0 c0 c0' h0,
               rref_solution_unique_coords stC cC cC' hC⟩

/-- **MAIN THEOREM 2 (Exact Uniqueness Criterion for `A X = B` over `K_n(I)`):**
    The system `A X = B` has a UNIQUE solution in `(K_n(I))^p` if and only if
    `solveCRNRSystem hn A B` returns `.consistent X0 st0 stC []` (empty nullspace basis). -/
theorem open_problem_34_uniqueness_iff {n m p : Nat} (hn : 0 < n)
    (A : Fin m → Fin p → CRNR K n) (B : Fin m → CRNR K n) :
    (∃ X0 : Fin p → CRNR K n, crnrMatVec hn A X0 = B ∧ ∀ X, crnrMatVec hn A X = B → X = X0) ↔
    (∃ X0 st0 stC, solveCRNRSystem hn A B = CRNRSolution.consistent X0 st0 stC []) := by
  have hmain := open_problem_34_complete hn A B
  cases hsol : solveCRNRSystem hn A B with
  | inconsistent Y =>
    rw [hsol] at hmain
    constructor
    · intro ⟨X0, hAX0, _⟩
      exact absurd ⟨X0, hAX0⟩ hmain.2.2
    · intro ⟨_, _, _, h⟩; cases h
  | consistent X0 st0 stC basis =>
    rw [hsol] at hmain
    rcases hmain with ⟨hAX0, hker, hparam, _⟩
    constructor
    · intro ⟨X1, hAX1, huniq⟩
      have hX0_eq : X0 = X1 := huniq X0 hAX0
      -- Show `basis = []`: if any `V ∈ basis`, then `X0 + V` is another solution,
      -- contradicting uniqueness since `V ≠ 0`!
      have hbasis_nil : basis = [] := by
        cases hbl : basis with
        | nil => rfl
        | cons V rest =>
          exfalso
          -- `V` came from `solveCRNRSystem`, so `V` has a `1` at its free column, hence `V ≠ 0`!
          -- Even simpler: prove `X0 + V` solves `A (X0 + V) = B`, so `X0 + V = X0`, so `V = 0`,
          -- and show every element of `basis` is nonzero!
          have hAV : crnrMatVec hn A V = fun _ => CRNR.zero :=
            hker V (by rw [hbl]; exact List.mem_cons_self)
          have hsum : crnrMatVec hn A (fun j => CRNR.add (X0 j) (V j)) = B := by
            rw [crnr_system_iff_decoupled hn]
            have hX0' := (crnr_system_iff_decoupled hn A X0 B).mp hAX0
            have hV' := (crnr_system_iff_decoupled hn A V (fun _ => CRNR.zero)).mp hAV
            have hsc_add : scalarVec (fun j => CRNR.add (X0 j) (V j)) =
                           fun j => Field.add (scalarVec X0 j) (scalarVec V j) := by
              funext j; simp [scalarVec, CRNR.phiFwd_add]
            have hci_add : circVec hn (fun j => CRNR.add (X0 j) (V j)) =
                           fun t => Field.add (circVec hn X0 t) (circVec hn V t) := by
              funext t; simp [circVec, CRNR.phiFwd_add, CycRing.add]
            have hzero0 : scalarVec (fun _ : Fin m => (CRNR.zero : CRNR K n)) = fun _ => Field.zero := by
              funext i; simp [scalarVec, CRNR.phiFwd_zero]
            have hzeroC : circVec hn (fun _ : Fin m => (CRNR.zero : CRNR K n)) = fun _ => Field.zero := by
              funext t; simp [circVec, CRNR.phiFwd_zero, CycRing.zero]
            rw [hsc_add, hci_add, matVec_add, matVec_add, hX0'.1, hX0'.2, hV'.1, hV'.2, hzero0, hzeroC]
            constructor <;> (funext _; exact Field.add_zero _)
          have hadd_eq : (fun j => CRNR.add (X0 j) (V j)) = X0 := by
            rw [huniq _ hsum, hX0_eq]
          have hV_zero : V = fun _ => CRNR.zero := by
            funext j
            have hj := congrFun hadd_eq j
            have h0 : (CRNR.phiFwd (V j)).1 = Field.zero := by
              have h1 := congrArg (fun x => (CRNR.phiFwd x).1) hj
              simp only [CRNR.phiFwd_add] at h1
              have h2 : Field.add (CRNR.phiFwd (X0 j)).1 (CRNR.phiFwd (V j)).1 =
                        Field.add (CRNR.phiFwd (X0 j)).1 Field.zero := by
                rw [h1, Field.add_zero]
              exact Field.add_left_cancel h2
            have hc : (CRNR.phiFwd (V j)).2 = CycRing.zero := by
              funext r
              have h1 := congrArg (fun x => (CRNR.phiFwd x).2 r) hj
              simp only [CRNR.phiFwd_add, CycRing.add] at h1
              have h2 : Field.add ((CRNR.phiFwd (X0 j)).2 r) ((CRNR.phiFwd (V j)).2 r) =
                        Field.add ((CRNR.phiFwd (X0 j)).2 r) Field.zero := by
                rw [h1, Field.add_zero]
              exact Field.add_left_cancel h2
            have hphi : CRNR.phiFwd (V j) = CRNR.phiFwd CRNR.zero := by
              rw [CRNR.phiFwd_zero]; exact Prod.ext h0 hc
            rw [← CRNR.phi_left_inv (V j), hphi, CRNR.phi_left_inv]
          -- Now contradict `V = 0` using the definition of `basis` from `solveCRNRSystem`!
          dsimp only [solveCRNRSystem] at hsol
          cases hinc0 : findInconsistentRow (runRREF (scalarMat A) (scalarVec B)).b
              (runRREF (scalarMat A) (scalarVec B)).nextRow with
          | some _ => rw [hinc0] at hsol; cases hsol
          | none =>
            rw [hinc0] at hsol
            dsimp only at hsol
            cases hincC : findInconsistentRow (runRREF (circMat hn A) (circVec hn B)).b
                (runRREF (circMat hn A) (circVec hn B)).nextRow with
            | some _ => rw [hincC] at hsol; cases hsol
            | none =>
              rw [hincC] at hsol
              dsimp only at hsol
              injection hsol with _ _ _ hbasis_eq
              have hV_in : V ∈ (rrefFreeCols (runRREF (scalarMat A) (scalarVec B))).map
                  (fun f => unvecCRNR (rrefBasisVec (runRREF (scalarMat A) (scalarVec B)) f) (fun _ => Field.zero)) ++
                  (rrefFreeCols (runRREF (circMat hn A) (circVec hn B))).map
                  (fun f => unvecCRNR (fun _ => Field.zero) (rrefBasisVec (runRREF (circMat hn A) (circVec hn B)) f)) := by
                rw [hbasis_eq, hbl]; exact List.mem_cons_self
              rw [List.mem_append] at hV_in
              cases hV_in with
              | inl h0 =>
                rw [List.mem_map] at h0
                rcases h0 with ⟨f, _, hVf⟩
                have hf1 : scalarVec V f = Field.one := by
                  rw [← hVf, scalarVec_unvecCRNR]; simp [rrefBasisVec]
                have hf0 : scalarVec V f = Field.zero := by
                  rw [hV_zero]; simp [scalarVec, CRNR.phiFwd_zero]
                exact Field.zero_ne_one (hf0.symm.trans hf1)
              | inr hC =>
                rw [List.mem_map] at hC
                rcases hC with ⟨f, _, hVf⟩
                have hf1 : circVec hn V f = Field.one := by
                  rw [← hVf, circVec_unvecCRNR hn]; simp [rrefBasisVec]
                have hf0 : circVec hn V f = Field.zero := by
                  rw [hV_zero]; simp [circVec, CRNR.phiFwd_zero, CycRing.zero]
                exact Field.zero_ne_one (hf0.symm.trans hf1)
      subst hbasis_nil
      exact ⟨X0, st0, stC, rfl⟩
    · intro ⟨X0', st0', stC', hcons⟩
      injection hcons with hX0' hst0' hstC' hbasis_nil
      subst hX0'; subst hst0'; subst hstC'; subst hbasis_nil
      refine ⟨X0, hAX0, ?_⟩
      intro X hAX
      -- Since `basis = []`, both `rrefFreeCols st0` and `rrefFreeCols stC` are empty,
      -- so every column is a pivot column, hence `rrefFreeComb = 0`, so `X = X0`!
      dsimp only [solveCRNRSystem] at hsol
      cases hinc0 : findInconsistentRow (runRREF (scalarMat A) (scalarVec B)).b
          (runRREF (scalarMat A) (scalarVec B)).nextRow with
      | some _ => rw [hinc0] at hsol; cases hsol
      | none =>
        rw [hinc0] at hsol
        dsimp only at hsol
        cases hincC : findInconsistentRow (runRREF (circMat hn A) (circVec hn B)).b
            (runRREF (circMat hn A) (circVec hn B)).nextRow with
        | some _ => rw [hincC] at hsol; cases hsol
        | none =>
          rw [hincC] at hsol
          dsimp only at hsol
          injection hsol with hX0_def hst0_def hstC_def hbasis_eq
          have hnil0 : rrefFreeCols st0 = [] := by
            rw [← hst0_def]
            have h1 := List.append_eq_nil_iff.mp hbasis_eq
            exact List.map_eq_nil_iff.mp h1.1
          have hnilC : rrefFreeCols stC = [] := by
            rw [← hstC_def]
            have h1 := List.append_eq_nil_iff.mp hbasis_eq
            exact List.map_eq_nil_iff.mp h1.2
          have hno0 : ∀ f : Fin p, (st0.pivRow f).isNone = false := by
            intro f
            cases hb : (st0.pivRow f).isNone with
            | false => rfl
            | true =>
              exfalso
              have hmem : f ∈ rrefFreeCols st0 := by
                unfold rrefFreeCols
                rw [List.mem_filter]
                exact ⟨List.mem_finRange f, hb⟩
              rw [hnil0] at hmem; cases hmem
          have hnoC : ∀ f : Fin (p * n), (stC.pivRow f).isNone = false := by
            intro f
            cases hb : (stC.pivRow f).isNone with
            | false => rfl
            | true =>
              exfalso
              have hmem : f ∈ rrefFreeCols stC := by
                unfold rrefFreeCols
                rw [List.mem_filter]
                exact ⟨List.mem_finRange f, hb⟩
              rw [hnilC] at hmem; cases hmem
          rw [(hparam X).mp hAX]
          unfold crnrAffinePoint
          have hcomb0 : ∀ j, rrefFreeComb st0 (scalarVec X) j = Field.zero := by
            intro j; unfold rrefFreeComb
            have h : finSum (fun f : Fin p =>
                if (st0.pivRow f).isNone then Field.mul (scalarVec X f) (rrefBasisVec st0 f j) else Field.zero) =
                finSum (fun _ : Fin p => (Field.zero : K)) := by
              apply finSum_congr; intro f; simp [hno0 f]
            rw [h, finSum_zero]
          have hcombC : ∀ t, rrefFreeComb stC (circVec hn X) t = Field.zero := by
            intro t; unfold rrefFreeComb
            have h : finSum (fun f : Fin (p * n) =>
                if (stC.pivRow f).isNone then Field.mul (circVec hn X f) (rrefBasisVec stC f t) else Field.zero) =
                finSum (fun _ : Fin (p * n) => (Field.zero : K)) := by
              apply finSum_congr; intro f; simp [hnoC f]
            rw [h, finSum_zero]
          have h1 : (fun j => Field.add (rrefParticular st0 j) (rrefFreeComb st0 (scalarVec X) j)) =
                    rrefParticular st0 := by
            funext j; rw [hcomb0 j, Field.add_zero]
          have h2 : (fun t => Field.add (rrefParticular stC t) (rrefFreeComb stC (circVec hn X) t)) =
                    rrefParticular stC := by
            funext t; rw [hcombC t, Field.add_zero]
          rw [h1, h2, ← hst0_def, ← hstC_def, hX0_def]

end OpenProblem34

/-! ## Section 6: Bonus — Spectral DFT Decoupling Theorem (Semisimple Case) -/

section SpectralDFT

variable {K : Type u} [Field K]

/-- `ζ ∈ K` is a primitive `n`-th root of unity in `K` with `n · 1_K ≠ 0`. -/
structure IsPrimRootOfUnity (K : Type u) [Field K] (n : Nat) (ζ : K) : Prop where
  pow_n : Field.pow ζ n = Field.one
  n_ne_zero : Field.natCast (K := K) n ≠ Field.zero
  orthog : ∀ r : Fin n, r.val ≠ 0 →
    finSum (fun k : Fin n => Field.pow ζ (k.val * r.val)) = Field.zero

theorem pow_mod_n {n : Nat} {ζ : K} (hζ : Field.pow ζ n = Field.one) (e : Nat) :
    Field.pow ζ e = Field.pow ζ (e % n) := by
  have hone : ∀ k : Nat, Field.pow (Field.one : K) k = Field.one := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Field.pow, ih, Field.one_mul]
  have hdiv : e = n * (e / n) + e % n := (Nat.div_add_mod e n).symm
  have h := congrArg (Field.pow ζ) hdiv
  rw [Field.pow_add, Field.pow_mul, hζ, hone, Field.one_mul] at h
  exact h

theorem finSum_const_one {n : Nat} :
    finSum (fun _ : Fin n => (Field.one : K)) = Field.natCast n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, Field.natCast, ih]

/-- Forward Discrete Fourier Transform `F_ζ : K[C_n] → (Fin n → K)`. -/
def dftFwd {n : Nat} (ζ : K) (u : CycRing K n) : Fin n → K :=
  fun t => finSum (fun k : Fin n => Field.mul (u k) (Field.pow ζ (k.val * t.val)))

/-- Inverse Discrete Fourier Transform `F_ζ⁻¹ : (Fin n → K) → K[C_n]`. -/
def dftInv {n : Nat} (hn : 0 < n) (ζ : K) (w : Fin n → K) : CycRing K n :=
  fun k => Field.mul (Field.inv (Field.natCast n))
    (finSum (fun t : Fin n => Field.mul (w t) (Field.pow ζ ((finNeg hn k).val * t.val))))

theorem dft_left_inv {n : Nat} (hn : 0 < n) {ζ : K} (hζ : IsPrimRootOfUnity K n ζ)
    (u : CycRing K n) : dftInv hn ζ (dftFwd ζ u) = u := by
  funext k
  unfold dftInv dftFwd
  have hinner : finSum (fun t : Fin n =>
      Field.mul (finSum (fun j : Fin n => Field.mul (u j) (Field.pow ζ (j.val * t.val))))
                (Field.pow ζ ((finNeg hn k).val * t.val))) =
      finSum (fun j : Fin n => Field.mul (u j)
        (finSum (fun t : Fin n => Field.pow ζ (t.val * (finSub hn j k).val)))) := by
    have h1 : finSum (fun t : Fin n =>
        Field.mul (finSum (fun j : Fin n => Field.mul (u j) (Field.pow ζ (j.val * t.val))))
                  (Field.pow ζ ((finNeg hn k).val * t.val))) =
        finSum (fun t : Fin n => finSum (fun j : Fin n =>
          Field.mul (Field.mul (u j) (Field.pow ζ (j.val * t.val)))
                    (Field.pow ζ ((finNeg hn k).val * t.val)))) :=
      finSum_congr (fun t => finSum_mul_right _ _)
    rw [h1, finSum_comm]
    apply finSum_congr; intro j
    rw [finSum_mul_left]
    apply finSum_congr; intro t
    rw [Field.mul_assoc, ← Field.pow_add, ← Nat.add_mul]
    congr 1
    rw [pow_mod_n hζ.pow_n ((j.val + (finNeg hn k).val) * t.val),
        pow_mod_n hζ.pow_n (t.val * (finSub hn j k).val)]
    congr 1
    simp only [finSub, finAdd]
    rw [Nat.mul_comm t.val, Nat.mod_mul_mod]
  rw [hinner]
  have hdelta : finSum (fun j : Fin n => Field.mul (u j)
      (finSum (fun t : Fin n => Field.pow ζ (t.val * (finSub hn j k).val)))) =
      finSum (fun j : Fin n => if j = k then Field.mul (u k) (Field.natCast n) else Field.zero) := by
    apply finSum_congr; intro j
    by_cases hjk : j = k
    · subst hjk
      have h0 : (finSub hn j j).val = 0 := congrArg Fin.val (finSub_self hn j)
      simp only [↓reduceIte, h0, Nat.mul_zero, Field.pow_zero, finSum_const_one]
    · have hne : (finSub hn j k).val ≠ 0 := by
        intro h0
        have heq : finSub hn j k = ⟨0, hn⟩ := Fin.ext h0
        have h2 := congrArg (fun x => finAdd hn x k) heq
        rw [finSub_add_cancel, finZero_add] at h2
        exact hjk h2
      simp only [hjk, ↓reduceIte]
      rw [hζ.orthog (finSub hn j k) hne, Field.mul_zero]
  rw [hdelta, finSum_single, Field.mul_comm (u k), ← Field.mul_assoc,
      Field.inv_mul_cancel _ hζ.n_ne_zero, Field.one_mul]

/-- Convolution Theorem: `F_ζ(u * v)(t) = F_ζ(u)(t) · F_ζ(v)(t)`. -/
theorem dft_mul {n : Nat} (hn : 0 < n) {ζ : K} (hζ : IsPrimRootOfUnity K n ζ)
    (u v : CycRing K n) (t : Fin n) :
    dftFwd ζ (CycRing.mul hn u v) t = Field.mul (dftFwd ζ u t) (dftFwd ζ v t) := by
  unfold dftFwd CycRing.mul
  have hR : Field.mul (finSum (fun a : Fin n => Field.mul (u a) (Field.pow ζ (a.val * t.val))))
                      (finSum (fun b : Fin n => Field.mul (v b) (Field.pow ζ (b.val * t.val)))) =
      finSum (fun b : Fin n => finSum (fun a : Fin n =>
        Field.mul (Field.mul (u a) (v b)) (Field.pow ζ ((finAdd hn a b).val * t.val)))) := by
    rw [finSum_mul_left]
    apply finSum_congr; intro b
    rw [finSum_mul_right]
    apply finSum_congr; intro a
    rw [Field.mul_assoc, Field.mul_comm (Field.pow ζ (a.val * t.val)),
        Field.mul_assoc (v b), Field.mul_comm (Field.pow ζ (b.val * t.val)),
        ← Field.pow_add, ← Field.mul_assoc, ← Nat.add_mul]
    congr 1
    rw [pow_mod_n hζ.pow_n ((a.val + b.val) * t.val),
        pow_mod_n hζ.pow_n ((finAdd hn a b).val * t.val)]
    congr 1
    simp only [finAdd, Nat.mod_mul_mod]
  rw [hR]
  have hL : finSum (fun r : Fin n =>
      Field.mul (finSum (fun b : Fin n => Field.mul (u (finSub hn r b)) (v b)))
                (Field.pow ζ (r.val * t.val))) =
      finSum (fun b : Fin n => finSum (fun r : Fin n =>
        Field.mul (Field.mul (u (finSub hn r b)) (v b)) (Field.pow ζ (r.val * t.val)))) := by
    have h1 := finSum_congr (fun r : Fin n =>
      finSum_mul_right (fun b : Fin n => Field.mul (u (finSub hn r b)) (v b)) (Field.pow ζ (r.val * t.val)))
    rw [h1, finSum_comm]
  rw [hL]
  apply finSum_congr; intro b
  -- Reindex `a ↦ r = finAdd hn a b` (inverse `a = finSub hn r b`)
  rw [← finSum_bij (fun a => finAdd hn a b) (fun r => finSub hn r b)
        (fun r => finSub_add_cancel hn r b)
        (fun a => by unfold finSub; rw [finAdd_assoc, finAdd_neg_self, finAdd_zero])]
  apply finSum_congr; intro a
  have hsub : finSub hn (finAdd hn a b) b = a := by
    unfold finSub; rw [finAdd_assoc, finAdd_neg_self, finAdd_zero]
  rw [hsub]

/-- Spectral DFT matrix and vector at frequency `t : Fin n`. -/
def dftMat {n m p : Nat} (ζ : K) (A : Fin m → Fin p → CRNR K n) (t : Fin n) :
    Fin m → Fin p → K :=
  fun i j => dftFwd ζ (CRNR.phiFwd (A i j)).2 t

def dftVec {n m : Nat} (ζ : K) (V : Fin m → CRNR K n) (t : Fin n) : Fin m → K :=
  fun i => dftFwd ζ (CRNR.phiFwd (V i)).2 t

/-- **BONUS THEOREM (Spectral DFT Decoupling in the Semisimple Case):**
    When `K` contains a primitive `n`-th root of unity `ζ` with `n · 1_K ≠ 0`,
    the `m × p` system `A X = B` over `K_n(I)` decouples into `n + 1` independent
    `m × p` classical linear systems over `K`:
    the scalar block `A^(0) X^(0) = B^(0)` plus `n` spectral blocks
    `Â(t) X̂(t) = B̂(t)` (`t = 0, ..., n - 1`). -/
theorem crnr_spectral_decoupling {n m p : Nat} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimRootOfUnity K n ζ)
    (A : Fin m → Fin p → CRNR K n) (X : Fin p → CRNR K n) (B : Fin m → CRNR K n) :
    crnrMatVec hn A X = B ↔
      (matVec (scalarMat A) (scalarVec X) = scalarVec B ∧
       ∀ t : Fin n, matVec (dftMat ζ A t) (dftVec ζ X t) = dftVec ζ B t) := by
  have hdft_row : ∀ (i : Fin m) (t : Fin n),
      dftFwd ζ (CRNR.phiFwd (crnrMatVec hn A X i)).2 t =
      matVec (dftMat ζ A t) (dftVec ζ X t) i := by
    intro i t
    simp only [crnrMatVec, phiFwd_crnrSum, CRNR.phiFwd_mul, dftFwd, matVec, dot, dftMat, dftVec]
    have h1 : finSum (fun k : Fin n =>
        Field.mul (finSum (fun j : Fin p => CycRing.mul hn (CRNR.phiFwd (A i j)).2 (CRNR.phiFwd (X j)).2 k))
                  (Field.pow ζ (k.val * t.val))) =
        finSum (fun j : Fin p =>
          dftFwd ζ (CycRing.mul hn (CRNR.phiFwd (A i j)).2 (CRNR.phiFwd (X j)).2) t) := by
      have h2 := finSum_congr (fun k : Fin n =>
        finSum_mul_right (fun j : Fin p => CycRing.mul hn (CRNR.phiFwd (A i j)).2 (CRNR.phiFwd (X j)).2 k)
                         (Field.pow ζ (k.val * t.val)))
      rw [h2, finSum_comm]
      rfl
    rw [h1]
    apply finSum_congr; intro j
    exact dft_mul hn hζ _ _ t
  constructor
  · intro h
    refine ⟨((crnr_system_iff_decoupled hn A X B).mp h).1, ?_⟩
    intro t; funext i
    rw [← hdft_row i t, h]
    rfl
  · intro ⟨h0, hdft⟩
    funext i
    have hphi1 : (CRNR.phiFwd (crnrMatVec hn A X i)).1 = (CRNR.phiFwd (B i)).1 := by
      have hi := congrFun h0 i
      simp only [crnrMatVec, phiFwd_crnrSum, CRNR.phiFwd_mul]
      exact hi
    have hphi2 : (CRNR.phiFwd (crnrMatVec hn A X i)).2 = (CRNR.phiFwd (B i)).2 := by
      rw [← dft_left_inv hn hζ (CRNR.phiFwd (crnrMatVec hn A X i)).2,
          ← dft_left_inv hn hζ (CRNR.phiFwd (B i)).2]
      congr 1
      funext t
      rw [hdft_row i t, congrFun (hdft t) i]
      rfl
    have hphi : CRNR.phiFwd (crnrMatVec hn A X i) = CRNR.phiFwd (B i) := Prod.ext hphi1 hphi2
    rw [← CRNR.phi_left_inv (crnrMatVec hn A X i), hphi, CRNR.phi_left_inv]

end SpectralDFT

/-! ## Section 7: Concrete Field Instances (`F_2` Modular & `F_5` Semisimple) and Kernel-Verified Examples -/

section ConcreteInstances

/-- The finite field `F_2` (`char = 2`), demonstrating our algorithm works in the
    modular / non-semisimple case `char(K) | n` (e.g. `n = 2`) where DFT does not exist. -/
instance instFieldFin2 : Field (Fin 2) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by omega)⟩
  neg a := a
  mul a b := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by omega)⟩
  inv a := a
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  decEq := inferInstance

/-- The finite field `F_5`, which contains the primitive 4th root of unity `ζ = 2`. -/
instance instFieldFin5 : Field (Fin 5) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by omega)⟩
  inv a := match a.val with
    | 1 => ⟨1, by omega⟩
    | 2 => ⟨3, by omega⟩
    | 3 => ⟨2, by omega⟩
    | 4 => ⟨4, by omega⟩
    | _ => ⟨0, by omega⟩
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  decEq := inferInstance

/-- Witness that `ζ = 2 ∈ F_5` is a primitive 4th root of unity with `4 · 1 ≠ 0` in `F_5`. -/
theorem f5_prim_root_4 : IsPrimRootOfUnity (Fin 5) 4 ⟨2, by omega⟩ where
  pow_n := by decide
  n_ne_zero := by decide
  orthog := by decide

/-- Modular example over `F_2` with `n = 2` (`char(F_2) = 2 | 2`, non-semisimple!):
    The 1×1 equation `(1 + I_1) X = I_1 + I_2` in `(F_2)_2(I)` is CONSISTENT with
    non-trivial nullspace (since `I_1 + I_2` is nilpotent in `F_2[C_2]`, `(1 + I_1)^2 = 1 + I_2`)! -/
def modExA : Fin 1 → Fin 1 → CRNR (Fin 2) 2 :=
  fun _ _ => ⟨⟨1, by omega⟩, fun k => if k.val = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩⟩

def modExB : Fin 1 → CRNR (Fin 2) 2 :=
  fun _ => ⟨⟨0, by omega⟩, fun _ => ⟨1, by omega⟩⟩

theorem modEx_consistent :
    ∃ X0 st0 stC basis,
      solveCRNRSystem (n := 2) (by omega) modExA modExB =
        CRNRSolution.consistent X0 st0 stC basis ∧
      crnrMatVec (n := 2) (by omega) modExA X0 = modExB ∧
      basis.length = 1 := by
  have hmain := open_problem_34_complete (n := 2) (by omega) modExA modExB
  cases hsol : solveCRNRSystem (n := 2) (by omega) modExA modExB with
  | inconsistent Y =>
    exfalso
    rw [hsol] at hmain
    -- Witness an explicit solution `X = I_1`? Let's check `(1 + I_1) * I_1 = I_1 + I_2`!
    have hX : crnrMatVec (n := 2) (by omega) modExA
        (fun _ => CRNR.genI ⟨1, by omega⟩) = modExB := by
      funext i; apply CRNR.ext
      · revert i; decide
      · funext k; revert i k; decide
    exact hmain.2.2 ⟨fun _ => CRNR.genI ⟨1, by omega⟩, hX⟩
  | consistent X0 st0 stC basis =>
    rw [hsol] at hmain
    refine ⟨X0, st0, stC, basis, rfl, hmain.1, ?_⟩
    -- Confirm `basis.length = 1` directly by kernel reduction
    have hlen : (match solveCRNRSystem (n := 2) (by omega) modExA modExB with
                 | CRNRSolution.inconsistent _ => 0
                 | CRNRSolution.consistent _ _ _ b => b.length) = 1 := by decide
    rw [hsol] at hlen
    exact hlen

end ConcreteInstances

end CRNRLinear

/-! ## Axiom Audit -/
#print axioms CRNRLinear.CRNR.phiFwd_mul
#print axioms CRNRLinear.crnr_system_iff_decoupled
#print axioms CRNRLinear.open_problem_34_complete
#print axioms CRNRLinear.open_problem_34_uniqueness_iff
#print axioms CRNRLinear.crnr_spectral_decoupling
#print axioms CRNRLinear.modEx_consistent


