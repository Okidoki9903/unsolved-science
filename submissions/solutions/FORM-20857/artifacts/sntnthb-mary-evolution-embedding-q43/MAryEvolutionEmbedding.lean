/-!
# Complete Resolution of the m-ary Evolution Algebra Embedding Problem

This standalone Lean 4 (`Init`-only, zero external imports) formalization
completely resolves the embedding question for finite-dimensional commutative
`m`-ary algebras into `m`-ary evolution algebras:

- Question 43 (first part, `\label{q:mary}`) of I. Kaygorodov,
  C. Martin Gonzalez, and A. Viruel, *"Evolution algebras: a survey of results
  and a list of open problems"*, arXiv:2610.22248 (October 2026);
- Question 4.7 of C. Costoya, A. Fernandez Ouaridi, and A. Viruel,
  *"Commutative algebras are ideals of evolution algebras"*, arXiv:2609.32784.

## Main Results

Let `K` be an arbitrary field (of arbitrary characteristic), `m >= 2`, `n >= 1`.

1. **Universal Ideal Embedding (`mary_ideal_embedding`)**:
   If `|K| >= m` (in particular, if `K` is infinite of any characteristic,
   or finite with `|K| >= m`), then every `n`-dimensional commutative `m`-ary
   `K`-algebra `A` embeds as an ideal into a finite-dimensional `m`-ary
   evolution `K`-algebra `E` of dimension `choose (n + m - 1) m`, with
   `E^{[m]} ⊆ ι(A)`. For `m = 2`, every field satisfies `|K| >= 2`, recovering
   the binary embedding theorem with dimension bound `n(n+1)/2` over all fields
   including characteristic `2`.

2. **Sharp Cardinality Obstruction (`mary_evo_universal_identity`,
   `mary_nonembeddable_counterexample`)**:
   If `K` is a finite field of cardinality `q < m`, then every `m`-ary
   evolution `K`-algebra `E` (of arbitrary finite or infinite dimension)
   satisfies the universal identity
   `μ_E(x, ..., x [q times], y, ..., y [m-q times]) = μ_E(x, y, ..., y [m-1 times])`.
   For every `n >= 2`, there is an explicit `n`-dimensional commutative `m`-ary
   `K`-algebra violating this identity, which therefore embeds into no `m`-ary
   evolution `K`-algebra of any dimension.

3. **Complete Dichotomy (`mary_embedding_iff`, `mary_embedding_arb_iff`)**:
   For `m >= 2` and `n >= 2`, every `n`-dimensional commutative `m`-ary
   `K`-algebra embeds into an `m`-ary evolution `K`-algebra (finite-dimensional
   as an ideal, or arbitrary-dimensional) if and only if `|K| >= m`.
   For `n = 1`, every `1`-dimensional commutative `m`-ary `K`-algebra is
   already a `1`-dimensional `m`-ary evolution algebra (`mary_dim_one_always_embeds`).
-/

namespace MAryEvolutionEmbedding

/-! ## Section 1: Fields, Powers, Finite Sums and Products -/

class KField (K : Type u) where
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
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one

private theorem kIfPos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem kIfNeg {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem kDifPos {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by simp [h]

private theorem kDifNeg {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by simp [h]

theorem castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castSucc, Fin.last] at hv
  omega

def finSuccAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem finSuccAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : finSuccAbove p i ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  unfold finSuccAbove at hv
  split at hv <;> simp at hv <;> omega

theorem finSuccAbove_inj {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : finSuccAbove p i = finSuccAbove p j) : i = j := by
  have hv := congrArg Fin.val h
  unfold finSuccAbove at hv
  apply Fin.ext
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val <;> simp [hi, hj] at hv <;> omega

theorem finSuccAbove_surj_ne {n : Nat} (p k : Fin (n + 1)) (hkp : k ≠ p) :
    ∃ i : Fin n, finSuccAbove p i = k := by
  have hne : k.val ≠ p.val := fun hv => hkp (Fin.ext hv)
  by_cases hlt : k.val < p.val
  · refine ⟨⟨k.val, by omega⟩, Fin.ext ?_⟩
    simp [finSuccAbove, hlt]
  · refine ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
    unfold finSuccAbove
    have hnot : ¬ (k.val - 1 < p.val) := by omega
    simp [hnot]
    omega

section FieldLemmas
open Classical in
attribute [local instance] Classical.propDecidable
variable {K : Type u} [KField K]

local notation "𝟘" => KField.zero
local notation "𝟙" => KField.one
local infixl:65 " +ₖ " => KField.add
local prefix:75 "-ₖ" => KField.neg
local infixl:70 " *ₖ " => KField.mul

def ksub (a b : K) : K := a +ₖ (-ₖb)
local infixl:65 " -ₖ " => ksub

theorem add_zero (a : K) : a +ₖ 𝟘 = a := by
  rw [KField.add_comm, KField.zero_add]

theorem neg_add (a : K) : (-ₖa) +ₖ a = 𝟘 := by
  rw [KField.add_comm, KField.add_neg]

theorem add_left_cancel {a b c : K} (h : a +ₖ b = a +ₖ c) : b = c := by
  have h1 : (-ₖa) +ₖ (a +ₖ b) = (-ₖa) +ₖ (a +ₖ c) := congrArg (KField.add (-ₖa)) h
  rw [← KField.add_assoc, ← KField.add_assoc, neg_add, KField.zero_add, KField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : b +ₖ a = c +ₖ a) : b = c := by
  rw [KField.add_comm b a, KField.add_comm c a] at h
  exact add_left_cancel h

theorem mul_one (a : K) : a *ₖ 𝟙 = a := by
  rw [KField.mul_comm, KField.one_mul]

theorem right_distrib (a b c : K) : (a +ₖ b) *ₖ c = (a *ₖ c) +ₖ (b *ₖ c) := by
  rw [KField.mul_comm, KField.left_distrib, KField.mul_comm c a, KField.mul_comm c b]

theorem mul_zero (a : K) : a *ₖ 𝟘 = 𝟘 := by
  have h : (a *ₖ 𝟘) +ₖ (a *ₖ 𝟘) = (a *ₖ 𝟘) +ₖ 𝟘 := by
    rw [← KField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 𝟘 *ₖ a = 𝟘 := by
  rw [KField.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a +ₖ b = 𝟘) : b = -ₖa := by
  apply add_left_cancel (a := a)
  rw [h, KField.add_neg]

theorem neg_zero : (-ₖ(𝟘 : K)) = 𝟘 := by
  symm
  exact neg_eq_of_add_eq_zero (add_zero 𝟘)

theorem neg_neg (a : K) : -ₖ(-ₖa) = a := by
  symm
  exact neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_distrib (a b : K) : -ₖ(a +ₖ b) = (-ₖa) +ₖ (-ₖb) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc (a +ₖ b) +ₖ ((-ₖa) +ₖ (-ₖb))
      = (a +ₖ (-ₖa)) +ₖ (b +ₖ (-ₖb)) := by
        rw [KField.add_assoc, ← KField.add_assoc b (-ₖa) (-ₖb), KField.add_comm b (-ₖa),
            KField.add_assoc (-ₖa) b (-ₖb), ← KField.add_assoc]
    _ = 𝟘 +ₖ 𝟘 := by rw [KField.add_neg, KField.add_neg]
    _ = 𝟘 := add_zero 𝟘

theorem mul_neg (a b : K) : a *ₖ (-ₖb) = -ₖ(a *ₖ b) := by
  apply neg_eq_of_add_eq_zero
  rw [← KField.left_distrib, KField.add_neg, mul_zero]

theorem neg_mul (a b : K) : (-ₖa) *ₖ b = -ₖ(a *ₖ b) := by
  rw [KField.mul_comm, mul_neg, KField.mul_comm]

theorem inv_mul {a : K} (ha : a ≠ 𝟘) : KField.inv a *ₖ a = 𝟙 := by
  rw [KField.mul_comm, KField.mul_inv a ha]

theorem mul_eq_zero {a b : K} (h : a *ₖ b = 𝟘) : a = 𝟘 ∨ b = 𝟘 := by
  by_cases ha : a = 𝟘
  · exact Or.inl ha
  · right
    have h1 : KField.inv a *ₖ (a *ₖ b) = KField.inv a *ₖ 𝟘 :=
      congrArg (KField.mul (KField.inv a)) h
    rw [← KField.mul_assoc, inv_mul ha, KField.one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a *ₖ b ≠ 𝟘 := by
  intro h
  rcases mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem mul_left_cancel {a b c : K} (ha : a ≠ 𝟘) (h : a *ₖ b = a *ₖ c) : b = c := by
  have h1 : KField.inv a *ₖ (a *ₖ b) = KField.inv a *ₖ (a *ₖ c) :=
    congrArg (KField.mul (KField.inv a)) h
  rw [← KField.mul_assoc, ← KField.mul_assoc, inv_mul ha, KField.one_mul, KField.one_mul] at h1
  exact h1

theorem sub_self (a : K) : a -ₖ a = 𝟘 := KField.add_neg a

theorem sub_eq_zero {a b : K} (h : a -ₖ b = 𝟘) : a = b := by
  have h1 : (a -ₖ b) +ₖ b = 𝟘 +ₖ b := congrArg (fun x => x +ₖ b) h
  unfold ksub at h1
  rw [KField.add_assoc, neg_add, add_zero, KField.zero_add] at h1
  exact h1

theorem sub_ne_zero {a b : K} (h : a ≠ b) : a -ₖ b ≠ 𝟘 := by
  intro h0
  exact h (sub_eq_zero h0)

def kpow (a : K) : Nat → K
  | 0 => 𝟙
  | n + 1 => kpow a n *ₖ a

theorem kpow_zero (a : K) : kpow a 0 = 𝟙 := rfl
theorem kpow_succ (a : K) (n : Nat) : kpow a (n + 1) = kpow a n *ₖ a := rfl
theorem kpow_one (a : K) : kpow a 1 = a := KField.one_mul a

theorem kpow_add (a : K) (m n : Nat) : kpow a (m + n) = kpow a m *ₖ kpow a n := by
  induction n with
  | zero => rw [Nat.add_zero, kpow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, kpow_succ, kpow_succ, ih, KField.mul_assoc]

theorem kpow_mul_base (a b : K) (n : Nat) : kpow (a *ₖ b) n = kpow a n *ₖ kpow b n := by
  induction n with
  | zero => simp [kpow_zero, mul_one]
  | succ n ih =>
    rw [kpow_succ, kpow_succ, kpow_succ, ih]
    rw [KField.mul_assoc, ← KField.mul_assoc (kpow b n) a b,
        KField.mul_comm (kpow b n) a, KField.mul_assoc a (kpow b n) b, ← KField.mul_assoc]

theorem zero_kpow {n : Nat} (hn : n ≥ 1) : kpow (𝟘 : K) n = 𝟘 := by
  cases n with
  | zero => omega
  | succ k => rw [kpow_succ, mul_zero]

theorem one_kpow (n : Nat) : kpow (𝟙 : K) n = 𝟙 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kpow_succ, ih, mul_one]

theorem kpow_eq_zero {a : K} {n : Nat} (h : kpow a n = 𝟘) : a = 𝟘 := by
  induction n with
  | zero => exact absurd h (Ne.symm KField.zero_ne_one)
  | succ n ih =>
    rw [kpow_succ] at h
    rcases mul_eq_zero h with h1 | h2
    · exact ih h1
    · exact h2

/-! ### Finite Sums and Products over `Fin n` -/

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 𝟘
  | n + 1, f => finSum n (fun i => f i.castSucc) +ₖ f (Fin.last n)

def finProd : (n : Nat) → (Fin n → K) → K
  | 0, _ => 𝟙
  | n + 1, f => finProd n (fun i => f i.castSucc) *ₖ f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (𝟘 : K)) = 𝟘 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i +ₖ g i) = finSum n f +ₖ finSum n g := by
  induction n with
  | zero => symm; exact add_zero 𝟘
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [KField.add_assoc, ← KField.add_assoc (finSum n (fun i => g i.castSucc)) (f (Fin.last n)),
        KField.add_comm (finSum n (fun i => g i.castSucc)) (f (Fin.last n)),
        KField.add_assoc (f (Fin.last n)), ← KField.add_assoc]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c *ₖ f i) = c *ₖ finSum n f := by
  induction n with
  | zero => symm; exact mul_zero c
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), KField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i *ₖ c) = finSum n f *ₖ c := by
  induction n with
  | zero => symm; exact zero_mul c
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum n (fun i => -ₖ(f i)) = -ₖ(finSum n f) := by
  induction n with
  | zero => symm; exact neg_zero
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), neg_add_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_ite_eq {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum n (fun i => if i = j then f i else 𝟘) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    cases j using Fin.lastCases with
    | last =>
      have h0 : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 𝟘) = 𝟘 := by
        rw [finSum_congr (g := fun _ => 𝟘)]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := castSucc_ne_last i
          simp [hne]
      rw [h0, KField.zero_add]
      simp
    | cast j' =>
      have hne : Fin.last n ≠ j'.castSucc := Ne.symm (castSucc_ne_last j')
      have h1 : finSum n (fun i : Fin n => if i.castSucc = j'.castSucc then f i.castSucc else 𝟘) =
          finSum n (fun i : Fin n => if i = j' then f i.castSucc else 𝟘) := by
        apply finSum_congr
        intro i
        have : (i.castSucc = j'.castSucc) ↔ (i = j') :=
          ⟨fun h => Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h), fun h => h ▸ rfl⟩
        by_cases hij : i = j'
        · subst hij; simp
        · have hij' : i.castSucc ≠ j'.castSucc := fun h => hij (this.mp h)
          simp [hij, hij']
      rw [h1, ih j' (fun i => f i.castSucc)]
      simp [hne, add_zero]

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (f : Fin n → K) :
    finSum n (fun i => if j = i then f i else 𝟘) = f j := by
  rw [finSum_congr (g := fun i => if i = j then f i else 𝟘)]
  · exact finSum_ite_eq j f
  · intro i
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']

theorem finSum_succAbove {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → K) :
    finSum (n + 1) f = f p +ₖ finSum n (fun i => f (finSuccAbove p i)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp
    simp [finSum, KField.zero_add, add_zero]
  | succ n ih =>
    cases p using Fin.lastCases with
    | last =>
      rw [finSum]
      rw [KField.add_comm]
      congr 1
      apply finSum_congr
      intro i
      congr 1
      apply Fin.ext
      have hi : i.val < n + 1 := i.isLt
      simp [finSuccAbove, Fin.last, Fin.castSucc, hi]
    | cast p' =>
      rw [finSum, ih p' (fun i => f i.castSucc), KField.add_assoc]
      congr 1
      rw [KField.add_comm, finSum, KField.add_comm (f (Fin.last (n + 1)))]
      congr 1
      · apply finSum_congr
        intro i
        congr 1
        apply Fin.ext
        unfold finSuccAbove
        simp only [Fin.castSucc]
        by_cases h : i.val < p'.val <;> simp [h]
      · congr 1
        apply Fin.ext
        unfold finSuccAbove
        have hnot : ¬ (n < p'.val) := by have := p'.isLt; omega
        simp [Fin.last, Fin.castSucc, hnot]

theorem finProd_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finProd n f = finProd n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finProd_one (n : Nat) : finProd n (fun _ => (𝟙 : K)) = 𝟙 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finProd]
    rw [ih, mul_one]

theorem finProd_const (n : Nat) (c : K) : finProd n (fun _ => c) = kpow c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finProd, kpow_succ]
    rw [ih]

theorem finProd_mul {n : Nat} (f g : Fin n → K) :
    finProd n (fun i => f i *ₖ g i) = finProd n f *ₖ finProd n g := by
  induction n with
  | zero => symm; exact mul_one 𝟙
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [KField.mul_assoc, ← KField.mul_assoc (finProd n (fun i => g i.castSucc)) (f (Fin.last n)),
        KField.mul_comm (finProd n (fun i => g i.castSucc)) (f (Fin.last n)),
        KField.mul_assoc (f (Fin.last n)), ← KField.mul_assoc]

theorem finProd_ne_zero {n : Nat} {f : Fin n → K} (h : ∀ i, f i ≠ 𝟘) :
    finProd n f ≠ 𝟘 := by
  induction n with
  | zero => exact Ne.symm KField.zero_ne_one
  | succ n ih =>
    simp only [finProd]
    exact mul_ne_zero (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finProd_eq_zero_of_exists {n : Nat} {f : Fin n → K} (j : Fin n) (hj : f j = 𝟘) :
    finProd n f = 𝟘 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finProd]
    cases j using Fin.lastCases with
    | last => rw [hj, mul_zero]
    | cast j' => rw [ih j' hj, zero_mul]

theorem finProd_succAbove {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → K) :
    finProd (n + 1) f = f p *ₖ finProd n (fun i => f (finSuccAbove p i)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp
    simp [finProd, KField.one_mul, mul_one]
  | succ n ih =>
    cases p using Fin.lastCases with
    | last =>
      rw [finProd, KField.mul_comm]
      congr 1
      apply finProd_congr
      intro i
      congr 1
      apply Fin.ext
      have hi : i.val < n + 1 := i.isLt
      simp [finSuccAbove, Fin.last, Fin.castSucc, hi]
    | cast p' =>
      rw [finProd, ih p' (fun i => f i.castSucc), KField.mul_assoc]
      congr 1
      rw [KField.mul_comm, finProd, KField.mul_comm (f (Fin.last (n + 1)))]
      congr 1
      · apply finProd_congr
        intro i
        congr 1
        apply Fin.ext
        unfold finSuccAbove
        simp only [Fin.castSucc]
        by_cases h : i.val < p'.val <;> simp [h]
      · congr 1
        apply Fin.ext
        unfold finSuccAbove
        have hnot : ¬ (n < p'.val) := by have := p'.isLt; omega
        simp [Fin.last, Fin.castSucc, hnot]

/-- Product over `Fin n` is invariant under bijections. -/
theorem finProd_bij {n : Nat} (f : Fin n → K) (σ : Fin n → Fin n)
    (hinj : ∀ i j, σ i = σ j → i = j) (hsurj : ∀ j, ∃ i, σ i = j) :
    finProd n (fun i => f (σ i)) = finProd n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p, hp⟩ := hsurj (Fin.last n)
    rw [finProd_succAbove p (fun i => f (σ i)), hp]
    simp only [finProd]
    rw [KField.mul_comm (f (Fin.last n))]
    congr 1
    have hlt : ∀ i : Fin n, (σ (finSuccAbove p i)).val < n := by
      intro i
      have hne : σ (finSuccAbove p i) ≠ Fin.last n := by
        intro h
        have := hinj _ _ (h.trans hp.symm)
        exact finSuccAbove_ne p i this
      have hval := (σ (finSuccAbove p i)).isLt
      have hne' : (σ (finSuccAbove p i)).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let τ : Fin n → Fin n := fun i => ⟨(σ (finSuccAbove p i)).val, hlt i⟩
    have hτ_inj : ∀ i j, τ i = τ j → i = j := by
      intro i j h
      have h1 : σ (finSuccAbove p i) = σ (finSuccAbove p j) :=
        Fin.ext (by simpa [τ] using congrArg Fin.val h)
      exact finSuccAbove_inj p (hinj _ _ h1)
    have hτ_surj : ∀ j : Fin n, ∃ i : Fin n, τ i = j := by
      intro j
      obtain ⟨k, hk⟩ := hsurj j.castSucc
      have hkp : k ≠ p := by
        intro h
        subst h
        rw [hp] at hk
        exact (castSucc_ne_last j) hk.symm
      obtain ⟨i, hi⟩ := finSuccAbove_surj_ne p k hkp
      refine ⟨i, Fin.ext ?_⟩
      simp [τ, hi, hk, Fin.castSucc]
    have hfun : (fun i : Fin n => f (σ (finSuccAbove p i))) =
        (fun i : Fin n => f (τ i).castSucc) := by
      funext i
      congr 1
    rw [hfun]
    exact ih (fun j => f j.castSucc) τ hτ_inj hτ_surj

/-! ### Cardinality Predicates and Fermat's Little Theorem for Finite Fields -/

def HasAtLeast (K : Type u) (m : Nat) : Prop :=
  Nonempty { f : Fin m → K // ∀ i j, f i = f j → i = j }

def HasCard (K : Type u) (q : Nat) : Prop :=
  Nonempty { f : Fin q → K // (∀ i j, f i = f j → i = j) ∧ (∀ x : K, ∃ i, f i = x) }

theorem hasAtLeast_two (K : Type u) [KField K] : HasAtLeast K 2 := by
  refine ⟨⟨fun i => if i.val = 0 then 𝟘 else 𝟙, ?_⟩⟩
  intro i j h
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact absurd h KField.zero_ne_one
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd h.symm KField.zero_ne_one
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

/-- If `K` does not have at least `m` elements, then `K` has finite cardinality `q < m`. -/
theorem not_hasAtLeast_exists_hasCard {K : Type u} {m : Nat} (h : ¬ HasAtLeast K m) :
    ∃ q, q < m ∧ HasCard K q := by
  suffices ∀ d, d ≤ m → HasAtLeast K (m - d) → ∃ q, q < m ∧ HasCard K q by
    exact this m (Nat.le_refl m) ⟨⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega)⟩⟩
  intro d
  induction d with
  | zero =>
    intro _ hge
    simp at hge
    exact absurd hge h
  | succ d ih =>
    intro hle ⟨⟨f, hf⟩⟩
    by_cases hsurj : ∀ x : K, ∃ i : Fin (m - (d + 1)), f i = x
    · exact ⟨m - (d + 1), by omega, ⟨⟨f, hf, hsurj⟩⟩⟩
    · apply ih (by omega)
      have hex : ∃ x : K, ∀ i : Fin (m - (d + 1)), f i ≠ x :=
        Classical.byContradiction fun hne => hsurj fun x =>
          Classical.byContradiction fun hnx => hne ⟨x, fun i hi => hnx ⟨i, hi⟩⟩
      obtain ⟨x, hx⟩ := hex
      have hsucc : m - d = (m - (d + 1)) + 1 := by omega
      rw [hsucc]
      refine ⟨⟨fun i => if hlt : i.val < m - (d + 1) then f ⟨i.val, hlt⟩ else x, ?_⟩⟩
      intro i j hij
      by_cases hi : i.val < m - (d + 1) <;> by_cases hj : j.val < m - (d + 1)
      · simp [hi, hj] at hij
        have hEq := hf ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        exact Fin.ext (by simpa using congrArg (fun x : Fin _ => x.val) hEq)
      · simp [hi, hj] at hij
        exact absurd hij (hx ⟨i.val, hi⟩)
      · simp [hi, hj] at hij
        exact absurd hij.symm (hx ⟨j.val, hj⟩)
      · apply Fin.ext
        have := i.isLt
        have := j.isLt
        omega

/-- Every finite field has cardinality `q ≥ 2`. -/
theorem hasCard_ge_two {q : Nat} (hq : HasCard K q) : q ≥ 2 := by
  obtain ⟨⟨f, _, hsurj⟩⟩ := hq
  obtain ⟨i0, hi0⟩ := hsurj 𝟘
  obtain ⟨i1, hi1⟩ := hsurj 𝟙
  have hne : i0 ≠ i1 := by
    intro h
    rw [h, hi1] at hi0
    exact KField.zero_ne_one hi0.symm
  have := i0.isLt
  have := i1.isLt
  have : i0.val ≠ i1.val := fun hv => hne (Fin.ext hv)
  omega

/-- Fermat's Little Theorem for any finite field: `a ^ (q - 1) = 1` for `a ≠ 0`. -/
theorem field_pow_card_sub_one {q : Nat} (hq : HasCard K q) {a : K} (ha : a ≠ 𝟘) :
    kpow a (q - 1) = 𝟙 := by
  have hq2 : q ≥ 2 := hasCard_ge_two hq
  obtain ⟨⟨f, hinj, hsurj⟩⟩ := hq
  obtain ⟨i0, hi0⟩ := hsurj 𝟘
  let q1 := q - 1
  let i0' : Fin (q1 + 1) := ⟨i0.val, by omega⟩
  let g : Fin q1 → K := fun j =>
    f ⟨(finSuccAbove i0' j).val, by have := (finSuccAbove i0' j).isLt; omega⟩
  have hg_ne_zero : ∀ j : Fin q1, g j ≠ 𝟘 := by
    intro j h0
    have h1 := hinj _ _ (h0.trans hi0.symm)
    have h2 : finSuccAbove i0' j = i0' := Fin.ext (by simpa [i0'] using congrArg (fun x : Fin _ => x.val) h1)
    exact finSuccAbove_ne i0' j h2
  have hg_inj : ∀ j1 j2 : Fin q1, g j1 = g j2 → j1 = j2 := by
    intro j1 j2 h
    have h1 := hinj _ _ h
    have h2 : finSuccAbove i0' j1 = finSuccAbove i0' j2 :=
      Fin.ext (by simpa using congrArg (fun x : Fin _ => x.val) h1)
    exact finSuccAbove_inj i0' h2
  have hg_surj : ∀ x : K, x ≠ 𝟘 → ∃ j : Fin q1, g j = x := by
    intro x hx
    obtain ⟨k, hk⟩ := hsurj x
    have hk0 : k ≠ i0 := by
      intro h; rw [h, hi0] at hk; exact hx hk.symm
    let k' : Fin (q1 + 1) := ⟨k.val, by omega⟩
    have hk0' : k' ≠ i0' := fun h => hk0 (Fin.ext (by simpa [k', i0'] using congrArg (fun x : Fin _ => x.val) h))
    obtain ⟨j, hj⟩ := finSuccAbove_surj_ne i0' k' hk0'
    refine ⟨j, ?_⟩
    show f _ = x
    rw [← hk]
    congr 1; exact Fin.ext (by simpa [k'] using congrArg (fun x : Fin _ => x.val) hj)
  have hex : ∀ j : Fin q1, ∃ j' : Fin q1, g j' = a *ₖ g j :=
    fun j => hg_surj (a *ₖ g j) (mul_ne_zero ha (hg_ne_zero j))
  let σ : Fin q1 → Fin q1 := fun j => Classical.choose (hex j)
  have hσ : ∀ j : Fin q1, g (σ j) = a *ₖ g j := fun j => Classical.choose_spec (hex j)
  have hσ_inj : ∀ j1 j2, σ j1 = σ j2 → j1 = j2 := by
    intro j1 j2 h
    have h1 : g (σ j1) = g (σ j2) := congrArg g h
    rw [hσ, hσ] at h1
    exact hg_inj _ _ (mul_left_cancel ha h1)
  have hσ_surj : ∀ j' : Fin q1, ∃ j : Fin q1, σ j = j' := by
    intro j'
    have hinv_ne : KField.inv a *ₖ g j' ≠ 𝟘 := by
      apply mul_ne_zero
      · intro h0
        have := KField.mul_inv a ha
        rw [h0, mul_zero] at this
        exact KField.zero_ne_one this
      · exact hg_ne_zero j'
    obtain ⟨j, hj⟩ := hg_surj (KField.inv a *ₖ g j') hinv_ne
    refine ⟨j, hg_inj _ _ ?_⟩
    rw [hσ, hj, ← KField.mul_assoc, KField.mul_inv a ha, KField.one_mul]
  have hprod : finProd q1 (fun j => g (σ j)) = finProd q1 g :=
    finProd_bij g σ hσ_inj hσ_surj
  have hprod2 : finProd q1 (fun j => g (σ j)) = kpow a q1 *ₖ finProd q1 g := by
    rw [finProd_congr hσ, finProd_mul, finProd_const]
  rw [hprod2] at hprod
  have hPne : finProd q1 g ≠ 𝟘 := finProd_ne_zero hg_ne_zero
  have h1 : finProd q1 g *ₖ kpow a q1 = finProd q1 g *ₖ 𝟙 := by
    rw [KField.mul_comm, mul_one]; exact hprod
  exact mul_left_cancel hPne h1

/-- Universal Frobenius identity in a finite field of order `q`: `a^q = a`. -/
theorem field_pow_card {q : Nat} (hq : HasCard K q) (a : K) :
    kpow a q = a := by
  have hq2 : q ≥ 2 := hasCard_ge_two hq
  by_cases ha : a = 𝟘
  · subst ha; exact zero_kpow (by omega)
  · have hqeq : q = (q - 1) + 1 := by omega
    rw [hqeq, kpow_succ, field_pow_card_sub_one hq ha, KField.one_mul]

/-- Key exponent identity for finite fields of order `q < m`:
    `a^q * b^(m - q) = a * b^(m - 1)` for all `a, b : K`. -/
theorem field_pow_obstruction {q m : Nat} (hq : HasCard K q) (hjm : q < m) (a b : K) :
    kpow a q *ₖ kpow b (m - q) = a *ₖ kpow b (m - 1) := by
  have hq2 : q ≥ 2 := hasCard_ge_two hq
  rw [field_pow_card hq a]
  congr 1
  by_cases hb : b = 𝟘
  · subst hb
    rw [zero_kpow (by omega), zero_kpow (by omega)]
  · have hexp : m - 1 = (m - q) + (q - 1) := by omega
    rw [hexp, kpow_add, field_pow_card_sub_one hq hb, mul_one]

/-! ## Section 2: Finite-Dimensional Linear Algebra over `K` -/

/-- Any `M > D` vectors in `K^D` are linearly dependent. -/
theorem linDep_of_gt : ∀ (D M : Nat), M > D → ∀ (v : Fin M → Fin D → K),
    ∃ c : Fin M → K, (∃ i, c i ≠ 𝟘) ∧ ∀ j : Fin D, finSum M (fun i => c i *ₖ v i j) = 𝟘 := by
  intro D
  induction D with
  | zero =>
    intro M hM v
    refine ⟨fun _ => 𝟙, ⟨⟨0, hM⟩, Ne.symm KField.zero_ne_one⟩, fun j => Fin.elim0 j⟩
  | succ D ih =>
    intro M hM v
    by_cases hall : ∀ i : Fin M, v i (Fin.last D) = 𝟘
    · obtain ⟨c, hcne, hc0⟩ := ih M (by omega) (fun i j => v i j.castSucc)
      refine ⟨c, hcne, fun j => ?_⟩
      cases j using Fin.lastCases with
      | last =>
        rw [finSum_congr (g := fun _ => 𝟘) (fun i => by rw [hall i, mul_zero])]
        exact finSum_zero M
      | cast j' => exact hc0 j'
    · have hex : ∃ p : Fin M, v p (Fin.last D) ≠ 𝟘 :=
        Classical.byContradiction fun hne => hall fun i =>
          Classical.byContradiction fun hi => hne ⟨i, hi⟩
      obtain ⟨p, hp⟩ := hex
      let M' := M - 1
      have hMeq : M = M' + 1 := by omega
      let p' : Fin (M' + 1) := ⟨p.val, by omega⟩
      let idx : Fin M' → Fin M := fun k =>
        ⟨(finSuccAbove p' k).val, by have := (finSuccAbove p' k).isLt; omega⟩
      let alpha : Fin M' → K := fun k => v (idx k) (Fin.last D) *ₖ KField.inv (v p (Fin.last D))
      let w : Fin M' → Fin D → K := fun k j =>
        v (idx k) j.castSucc -ₖ (alpha k *ₖ v p j.castSucc)
      obtain ⟨d, ⟨k0, hk0⟩, hd0⟩ := ih M' (by omega) w
      have hidx_ne : ∀ k : Fin M', idx k ≠ p := by
        intro k h
        exact finSuccAbove_ne p' k (Fin.ext (by simpa [idx, p'] using congrArg (fun x : Fin _ => x.val) h))
      let c : Fin M → K := fun i =>
        if _ : i = p then
          -ₖ(finSum M' (fun k => d k *ₖ alpha k))
        else if hlt : i.val < p.val then
          d ⟨i.val, by omega⟩
        else
          d ⟨i.val - 1, by omega⟩
      have hc_p : c p = -ₖ(finSum M' (fun k => d k *ₖ alpha k)) := by
        simp [c]
      have hc_idx : ∀ k : Fin M', c (idx k) = d k := by
        intro k
        have hne := hidx_ne k
        simp only [c, hne, ↓reduceDIte]
        by_cases hlt : k.val < p'.val
        · have h1 : (idx k).val = k.val := by simp [idx, finSuccAbove, hlt]
          have h2 : (idx k).val < p.val := by rw [h1]; exact hlt
          simp only [h2, ↓reduceDIte]
          congr 1; exact Fin.ext h1
        · have h1 : (idx k).val = k.val + 1 := by simp [idx, finSuccAbove, hlt]
          have h2 : ¬ ((idx k).val < p.val) := by rw [h1]; simp [p'] at hlt; omega
          simp only [h2, ↓reduceDIte]
          congr 1; apply Fin.ext; simp [h1]
      have hsplit : ∀ g : Fin M → K, finSum M g = g p +ₖ finSum M' (fun k => g (idx k)) := by
        intro g
        have hcast : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
            (∀ (i : Fin a) (j : Fin b), i.val = j.val → f1 i = f2 j) →
            finSum a f1 = finSum b f2 := by
          intro a b hab
          subst hab
          intro f1 f2 h
          exact finSum_congr (fun i => h i i rfl)
        let g' : Fin (M' + 1) → K := fun i => g ⟨i.val, by omega⟩
        have hg_eq : finSum M g = finSum (M' + 1) g' :=
          hcast M (M' + 1) hMeq g g' (fun i j hij => congrArg g (Fin.ext hij))
        rw [hg_eq, finSum_succAbove p' g']
      refine ⟨c, ⟨idx k0, by rw [hc_idx]; exact hk0⟩, fun j => ?_⟩
      rw [hsplit (fun i => c i *ₖ v i j)]
      rw [hc_p, finSum_congr (f := fun k => c (idx k) *ₖ v (idx k) j)
          (g := fun k => d k *ₖ v (idx k) j) (fun k => by rw [hc_idx k])]
      cases j using Fin.lastCases with
      | last =>
        rw [neg_mul, ← finSum_mul_right]
        have hterm : ∀ k : Fin M',
            (d k *ₖ alpha k) *ₖ v p (Fin.last D) = d k *ₖ v (idx k) (Fin.last D) := by
          intro k
          simp only [alpha]
          rw [KField.mul_assoc, KField.mul_assoc, inv_mul hp, mul_one]
        rw [finSum_congr hterm, neg_add]
      | cast j' =>
        have hterm : ∀ k : Fin M',
            d k *ₖ w k j' = (d k *ₖ v (idx k) j'.castSucc) +ₖ -ₖ((d k *ₖ alpha k) *ₖ v p j'.castSucc) := by
          intro k
          simp only [w, ksub]
          rw [KField.left_distrib, mul_neg, ← KField.mul_assoc]
        have h0 := hd0 j'
        rw [finSum_congr hterm, finSum_add, finSum_neg, finSum_mul_right] at h0
        rw [neg_mul, KField.add_comm]
        exact h0

/-- For square matrices over `K`, a left inverse is also a right inverse. -/
theorem right_inv_of_left_inv {D : Nat} (A V : Fin D → Fin D → K)
    (hAV : ∀ i j, finSum D (fun k => A i k *ₖ V k j) = if i = j then 𝟙 else 𝟘) :
    ∀ i j, finSum D (fun k => V i k *ₖ A k j) = if i = j then 𝟙 else 𝟘 := by
  have hsurj : ∀ j : Fin D, ∃ b : Fin D → K,
      ∀ i : Fin D, finSum D (fun k => V i k *ₖ b k) = if i = j then 𝟙 else 𝟘 := by
    intro j
    let vecs : Fin (D + 1) → Fin D → K := fun r i =>
      if h : r.val < D then V i ⟨r.val, h⟩ else if i = j then 𝟙 else 𝟘
    obtain ⟨c, ⟨r0, hr0⟩, hc0⟩ := linDep_of_gt D (D + 1) (Nat.lt_succ_self D) vecs
    have hsplit_last : ∀ i : Fin D,
        finSum D (fun k => c k.castSucc *ₖ V i k) +ₖ (c (Fin.last D) *ₖ (if i = j then 𝟙 else 𝟘)) = 𝟘 := by
      intro i
      have hi := hc0 i
      simp only [finSum] at hi
      have h1 : finSum D (fun k : Fin D => c k.castSucc *ₖ vecs k.castSucc i) =
          finSum D (fun k : Fin D => c k.castSucc *ₖ V i k) := by
        apply finSum_congr; intro k
        simp [vecs, Fin.castSucc, k.isLt]
      have h2 : vecs (Fin.last D) i = if i = j then 𝟙 else 𝟘 := by
        simp [vecs, Fin.last]
      rw [h1, h2] at hi
      exact hi
    have hclast : c (Fin.last D) ≠ 𝟘 := by
      intro h0
      have hVc : ∀ i : Fin D, finSum D (fun k => V i k *ₖ c k.castSucc) = 𝟘 := by
        intro i
        have hi := hsplit_last i
        rw [h0, zero_mul, add_zero] at hi
        rw [finSum_congr (fun k => KField.mul_comm (V i k) (c k.castSucc))]
        exact hi
      have hcinit : ∀ m : Fin D, c m.castSucc = 𝟘 := by
        intro m
        have h1 : finSum D (fun i => A m i *ₖ finSum D (fun k => V i k *ₖ c k.castSucc)) = 𝟘 := by
          rw [finSum_congr (g := fun _ => 𝟘) (fun i => by rw [hVc i, mul_zero])]
          exact finSum_zero D
        have h2 : finSum D (fun i => A m i *ₖ finSum D (fun k => V i k *ₖ c k.castSucc)) =
            c m.castSucc := by
          rw [finSum_congr (fun i => (finSum_mul_left (A m i) _).symm)]
          rw [finSum_comm]
          have h3 : ∀ k : Fin D,
              finSum D (fun i => A m i *ₖ (V i k *ₖ c k.castSucc)) =
              (if m = k then 𝟙 else 𝟘) *ₖ c k.castSucc := by
            intro k
            rw [finSum_congr (fun i => (KField.mul_assoc (A m i) (V i k) (c k.castSucc)).symm)]
            rw [finSum_mul_right, hAV m k]
          rw [finSum_congr h3]
          rw [finSum_congr (g := fun k => if m = k then c k.castSucc else 𝟘) (fun k => by
            by_cases hmk : m = k
            · simp [hmk, KField.one_mul]
            · simp [hmk, zero_mul])]
          exact finSum_ite_eq' m (fun k => c k.castSucc)
        rw [h2] at h1
        exact h1
      cases r0 using Fin.lastCases with
      | last => exact hr0 h0
      | cast r0' => exact hr0 (hcinit r0')
    let invL := KField.inv (c (Fin.last D))
    refine ⟨fun k => -ₖ(invL *ₖ c k.castSucc), fun i => ?_⟩
    have hi := hsplit_last i
    have h1 : finSum D (fun k => V i k *ₖ (-ₖ(invL *ₖ c k.castSucc))) =
        -ₖ(invL *ₖ finSum D (fun k => c k.castSucc *ₖ V i k)) := by
      rw [← finSum_mul_left, ← finSum_neg]
      apply finSum_congr; intro k
      rw [mul_neg, KField.mul_comm (V i k), KField.mul_assoc, KField.mul_comm (c k.castSucc)]
    rw [h1]
    have h2 : finSum D (fun k => c k.castSucc *ₖ V i k) =
        -ₖ(c (Fin.last D) *ₖ (if i = j then 𝟙 else 𝟘)) := by
      rw [KField.add_comm] at hi
      exact neg_eq_of_add_eq_zero hi
    rw [h2, mul_neg, neg_neg, ← KField.mul_assoc, inv_mul hclast, KField.one_mul]
  let B : Fin D → Fin D → K := fun k j => Classical.choose (hsurj j) k
  have hVB : ∀ i j, finSum D (fun k => V i k *ₖ B k j) = if i = j then 𝟙 else 𝟘 :=
    fun i j => Classical.choose_spec (hsurj j) i
  have hBA : ∀ k j, B k j = A k j := by
    intro k j
    have hL : finSum D (fun r => A k r *ₖ finSum D (fun s => V r s *ₖ B s j)) = A k j := by
      rw [finSum_congr (fun r => by rw [hVB r j])]
      rw [finSum_congr (g := fun r => if r = j then A k r else 𝟘) (fun r => by
        by_cases hrj : r = j
        · simp [hrj, mul_one]
        · simp [hrj, mul_zero])]
      exact finSum_ite_eq j (fun r => A k r)
    have hR : finSum D (fun r => A k r *ₖ finSum D (fun s => V r s *ₖ B s j)) = B k j := by
      rw [finSum_congr (fun r => (finSum_mul_left (A k r) _).symm)]
      rw [finSum_comm]
      have h3 : ∀ s : Fin D,
          finSum D (fun r => A k r *ₖ (V r s *ₖ B s j)) =
          (if k = s then 𝟙 else 𝟘) *ₖ B s j := by
        intro s
        rw [finSum_congr (fun r => (KField.mul_assoc (A k r) (V r s) (B s j)).symm)]
        rw [finSum_mul_right, hAV k s]
      rw [finSum_congr h3]
      rw [finSum_congr (g := fun s => if k = s then B s j else 𝟘) (fun s => by
        by_cases hks : k = s
        · simp [hks, KField.one_mul]
        · simp [hks, zero_mul])]
      exact finSum_ite_eq' k (fun s => B s j)
    exact hR.symm.trans hL
  intro i j
  rw [finSum_congr (fun k => by rw [← hBA k j])]
  exact hVB i j

/-- Basis extraction: if `U * V = I_D` with `U : D × M` and `V : M × D`, then
    there exist `D` rows of `V` (indexed by `idx : Fin D → Fin M`) and a `D × D`
    matrix `U'` such that `U' * (V ∘ idx) = I_D`. -/
theorem basis_extract {D : Nat} : ∀ (M : Nat) (U : Fin D → Fin M → K) (V : Fin M → Fin D → K),
    (∀ a b : Fin D, finSum M (fun r => U a r *ₖ V r b) = if a = b then 𝟙 else 𝟘) →
    ∃ (idx : Fin D → Fin M) (U' : Fin D → Fin D → K),
      ∀ a b : Fin D, finSum D (fun r => U' a r *ₖ V (idx r) b) = if a = b then 𝟙 else 𝟘 := by
  intro M
  induction M with
  | zero =>
    intro U V hUV
    cases D with
    | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ D' =>
      have h0 := hUV ⟨0, Nat.zero_lt_succ D'⟩ ⟨0, Nat.zero_lt_succ D'⟩
      simp [finSum] at h0
      exact absurd h0 KField.zero_ne_one
  | succ M ih =>
    intro U V hUV
    by_cases hgt : M + 1 > D
    · obtain ⟨c, ⟨p, hp⟩, hc0⟩ := linDep_of_gt D (M + 1) hgt V
      let invP := KField.inv (c p)
      let coeff : Fin M → K := fun k => -ₖ(invP *ₖ c (finSuccAbove p k))
      have hVp : ∀ b : Fin D, V p b = finSum M (fun k => coeff k *ₖ V (finSuccAbove p k) b) := by
        intro b
        have hb := hc0 b
        rw [finSum_succAbove p (fun i => c i *ₖ V i b)] at hb
        have h1 : c p *ₖ V p b = -ₖ(finSum M (fun k => c (finSuccAbove p k) *ₖ V (finSuccAbove p k) b)) := by
          rw [KField.add_comm] at hb
          exact neg_eq_of_add_eq_zero hb
        have h2 : V p b = invP *ₖ (c p *ₖ V p b) := by
          rw [← KField.mul_assoc, inv_mul hp, KField.one_mul]
        rw [h2, h1, mul_neg, ← finSum_mul_left, ← finSum_neg]
        apply finSum_congr; intro k
        simp only [coeff, neg_mul, KField.mul_assoc]
      let U1 : Fin D → Fin M → K := fun a k => U a (finSuccAbove p k) +ₖ (U a p *ₖ coeff k)
      let V1 : Fin M → Fin D → K := fun k b => V (finSuccAbove p k) b
      have hU1V1 : ∀ a b : Fin D,
          finSum M (fun k => U1 a k *ₖ V1 k b) = if a = b then 𝟙 else 𝟘 := by
        intro a b
        have hab := hUV a b
        rw [finSum_succAbove p (fun r => U a r *ₖ V r b), hVp b, ← finSum_mul_left] at hab
        rw [KField.add_comm, ← finSum_add] at hab
        rw [← hab]
        apply finSum_congr; intro k
        simp only [U1, V1, right_distrib, KField.mul_assoc]
      obtain ⟨idx1, U', hU'⟩ := ih U1 V1 hU1V1
      exact ⟨fun r => finSuccAbove p (idx1 r), U', hU'⟩
    · by_cases heq : M + 1 = D
      · subst heq
        exact ⟨id, U, hUV⟩
      · have hlt : D > M + 1 := by omega
        obtain ⟨c, ⟨a0, ha0⟩, hc0⟩ := linDep_of_gt (M + 1) D hlt U
        have h1 : finSum (M + 1) (fun r => finSum D (fun a => c a *ₖ U a r) *ₖ V r a0) = 𝟘 := by
          rw [finSum_congr (g := fun _ => 𝟘) (fun r => by rw [hc0 r, zero_mul])]
          exact finSum_zero (M + 1)
        have h2 : finSum (M + 1) (fun r => finSum D (fun a => c a *ₖ U a r) *ₖ V r a0) = c a0 := by
          rw [finSum_congr (fun r => (finSum_mul_right _ (V r a0)).symm)]
          rw [finSum_comm]
          have h3 : ∀ a : Fin D,
              finSum (M + 1) (fun r => (c a *ₖ U a r) *ₖ V r a0) =
              c a *ₖ (if a = a0 then 𝟙 else 𝟘) := by
            intro a
            rw [finSum_congr (fun r => KField.mul_assoc (c a) (U a r) (V r a0))]
            rw [finSum_mul_left, hUV a a0]
          rw [finSum_congr h3]
          rw [finSum_congr (g := fun a => if a = a0 then c a else 𝟘) (fun a => by
            by_cases ha : a = a0
            · simp [ha, mul_one]
            · simp [ha, mul_zero])]
          exact finSum_ite_eq a0 c
        rw [h2] at h1
        exact absurd h1 ha0

/-! ## Section 3: Univariate Lagrange Interpolation, Multi-Indices, and Monomial Spanning -/

/-- Evaluation of a polynomial `p : Fin (d + 1) → K` of degree `≤ d` at `x : K`. -/
def polyEval (d : Nat) (p : Fin (d + 1) → K) (x : K) : K :=
  finSum (d + 1) (fun i => p i *ₖ kpow x i.val)

/-- Multiply a polynomial `p` of degree `≤ d` by a linear factor `(a * X + b)`. -/
def polyMulLin (d : Nat) (p : Fin (d + 1) → K) (a b : K) : Fin (d + 2) → K :=
  fun i =>
    if h0 : i.val = 0 then
      b *ₖ p ⟨0, Nat.zero_lt_succ d⟩
    else if hlt : i.val ≤ d then
      (a *ₖ p ⟨i.val - 1, by omega⟩) +ₖ (b *ₖ p ⟨i.val, by omega⟩)
    else
      a *ₖ p ⟨d, Nat.lt_succ_self d⟩

theorem polyEval_mulLin (d : Nat) (p : Fin (d + 1) → K) (a b x : K) :
    polyEval (d + 1) (polyMulLin d p a b) x = (a *ₖ x +ₖ b) *ₖ polyEval d p x := by
  unfold polyEval
  -- Split `polyEval d p x` into `a * x * polyEval d p x + b * polyEval d p x`
  rw [right_distrib]
  -- Left part: `∑_{i : Fin (d+1)} (a * p i) * x^(i+1)`
  have hL : (a *ₖ x) *ₖ finSum (d + 1) (fun i => p i *ₖ kpow x i.val) =
      finSum (d + 2) (fun i =>
        if h0 : i.val = 0 then 𝟘 else (a *ₖ p ⟨i.val - 1, by omega⟩) *ₖ kpow x i.val) := by
    rw [← finSum_mul_left]
    -- Peel off index 0 on RHS via `finSum_succAbove` at `p = 0`
    rw [finSum_succAbove ⟨0, Nat.zero_lt_succ (d + 1)⟩]
    simp only [↓reduceDIte, KField.zero_add]
    apply finSum_congr; intro i
    have hval : (finSuccAbove ⟨0, Nat.zero_lt_succ (d + 1)⟩ i).val = i.val + 1 := by
      unfold finSuccAbove; simp
    have hne0 : ¬ ((finSuccAbove ⟨0, Nat.zero_lt_succ (d + 1)⟩ i).val = 0) := by omega
    simp only [hne0, ↓reduceDIte]
    have hidx : (⟨(finSuccAbove ⟨0, Nat.zero_lt_succ (d + 1)⟩ i).val - 1, by omega⟩ : Fin (d + 1)) = i :=
      Fin.ext (by change (finSuccAbove ⟨0, Nat.zero_lt_succ (d + 1)⟩ i).val - 1 = i.val; omega)
    rw [hidx, hval, kpow_succ]
    rw [KField.mul_assoc, ← KField.mul_assoc x (p i) (kpow x i.val),
        KField.mul_comm x (p i), KField.mul_assoc (p i) x (kpow x i.val),
        KField.mul_comm x (kpow x i.val), ← KField.mul_assoc]
  -- Right part: `∑_{i : Fin (d+1)} (b * p i) * x^i`
  have hR : b *ₖ finSum (d + 1) (fun i => p i *ₖ kpow x i.val) =
      finSum (d + 2) (fun i =>
        if hlt : i.val ≤ d then (b *ₖ p ⟨i.val, by omega⟩) *ₖ kpow x i.val else 𝟘) := by
    rw [← finSum_mul_left]
    symm
    rw [finSum]
    have hlast : ¬ ((Fin.last (d + 1)).val ≤ d) := Nat.not_le.mpr (Nat.lt_succ_self d)
    simp only [hlast, ↓reduceDIte, add_zero]
    apply finSum_congr; intro i
    have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
    change (if hlt : i.val ≤ d then (b *ₖ p ⟨i.val, by omega⟩) *ₖ kpow x i.val else 𝟘) =
      b *ₖ (p i *ₖ kpow x i.val)
    simp only [hi, ↓reduceDIte, KField.mul_assoc]
  rw [hL, hR, ← finSum_add]
  apply finSum_congr; intro i
  unfold polyMulLin
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte, KField.zero_add]
    have hle0 : (0 : Nat) ≤ d := Nat.zero_le d
    simp only [hle0, ↓reduceDIte]
  · by_cases hle : i.val ≤ d
    · simp only [h0, hle, ↓reduceDIte, right_distrib]
    · have hi : i.val = d + 1 := by have := i.isLt; omega
      simp only [h0, hle, ↓reduceDIte, add_zero]
      have hidx : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by change d = i.val - 1; omega)
      rw [hidx]

/-- Product of `k` linear factors `∏_{j < k} (a j * X + b j)`, of degree `≤ k`. -/
def polyProdLin : (k : Nat) → (Fin k → K) → (Fin k → K) → (Fin (k + 1) → K)
  | 0, _, _ => fun _ => 𝟙
  | k + 1, a, b =>
    polyMulLin k (polyProdLin k (fun i => a i.castSucc) (fun i => b i.castSucc))
      (a (Fin.last k)) (b (Fin.last k))

theorem polyEval_prodLin : ∀ (k : Nat) (a b : Fin k → K) (x : K),
    polyEval k (polyProdLin k a b) x = finProd k (fun i => a i *ₖ x +ₖ b i) := by
  intro k
  induction k with
  | zero =>
    intro a b x
    simp [polyEval, polyProdLin, finSum, finProd, KField.zero_add, kpow_zero, mul_one]
  | succ k ih =>
    intro a b x
    simp only [polyProdLin]
    rw [polyEval_mulLin, ih, finProd, KField.mul_comm]

/-- The `k`-th Lagrange basis polynomial for `t : Fin (d + 1) → K`, of degree `≤ d`. -/
def lagrangePoly {d : Nat} (t : Fin (d + 1) → K) (k : Fin (d + 1)) : Fin (d + 1) → K :=
  polyProdLin d
    (fun j => KField.inv (t k -ₖ t (finSuccAbove k j)))
    (fun j => -ₖ(t (finSuccAbove k j) *ₖ KField.inv (t k -ₖ t (finSuccAbove k j))))

theorem polyEval_lagrange {d : Nat} (t : Fin (d + 1) → K) (ht : ∀ i j, t i = t j → i = j)
    (k r : Fin (d + 1)) :
    polyEval d (lagrangePoly t k) (t r) = if k = r then 𝟙 else 𝟘 := by
  unfold lagrangePoly
  rw [polyEval_prodLin]
  have hfactor : ∀ j : Fin d,
      KField.inv (t k -ₖ t (finSuccAbove k j)) *ₖ t r +ₖ
      -ₖ(t (finSuccAbove k j) *ₖ KField.inv (t k -ₖ t (finSuccAbove k j))) =
      (t r -ₖ t (finSuccAbove k j)) *ₖ KField.inv (t k -ₖ t (finSuccAbove k j)) := by
    intro j
    unfold ksub
    rw [right_distrib, neg_mul, KField.mul_comm (KField.inv _) (t r)]
  rw [finProd_congr hfactor]
  by_cases hkr : k = r
  · subst hkr
    simp only [↓reduceIte]
    rw [finProd_congr (g := fun _ => 𝟙)]
    · exact finProd_one d
    · intro j
      have hne : t k ≠ t (finSuccAbove k j) := fun h =>
        finSuccAbove_ne k j (ht _ _ h).symm
      exact KField.mul_inv _ (sub_ne_zero hne)
  · simp only [hkr, ↓reduceIte]
    obtain ⟨j, hj⟩ := finSuccAbove_surj_ne k r (Ne.symm hkr)
    apply finProd_eq_zero_of_exists j
    rw [hj, sub_self, zero_mul]

/-- Orthogonality of Lagrange coefficients against powers of `t`:
    `∑_k (t k)^e * (lagrangePoly t k d) = δ_{e, d}` for all `e, d : Fin (d0 + 1)`. -/
theorem lagrange_orth {d0 : Nat} (t : Fin (d0 + 1) → K) (ht : ∀ i j, t i = t j → i = j)
    (e d : Fin (d0 + 1)) :
    finSum (d0 + 1) (fun k => kpow (t k) e.val *ₖ lagrangePoly t k d) =
      if e = d then 𝟙 else 𝟘 := by
  let A : Fin (d0 + 1) → Fin (d0 + 1) → K := fun k i => lagrangePoly t k i
  let V : Fin (d0 + 1) → Fin (d0 + 1) → K := fun i r => kpow (t r) i.val
  have hAV : ∀ k r, finSum (d0 + 1) (fun i => A k i *ₖ V i r) = if k = r then 𝟙 else 𝟘 := by
    intro k r
    exact polyEval_lagrange t ht k r
  exact right_inv_of_left_inv A V hAV e d

/-! ### Multi-Indices and `natChoose` -/

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat n f = finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumNat_le_of_mem {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ finSumNat n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finSumNat]
    cases i using Fin.lastCases with
    | last => omega
    | cast i' =>
      have := ih (fun j => f j.castSucc) i'
      omega

theorem finSumNat_eq_iff_zero_others {n : Nat} (f : Fin n → Nat) (p : Fin n) (m : Nat)
    (hsum : finSumNat n f = m) (hp : f p = m) :
    ∀ j : Fin n, j ≠ p → f j = 0 := by
  induction n generalizing m with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    simp only [finSumNat] at hsum
    cases p using Fin.lastCases with
    | last =>
      have h0 : finSumNat n (fun i => f i.castSucc) = 0 := by omega
      intro j hjp
      cases j using Fin.lastCases with
      | last => exact absurd rfl hjp
      | cast j' =>
        have := finSumNat_le_of_mem (fun i => f i.castSucc) j'
        omega
    | cast p' =>
      have hle := finSumNat_le_of_mem (fun i => f i.castSucc) p'
      have hlast0 : f (Fin.last n) = 0 := by omega
      have hsub : finSumNat n (fun i => f i.castSucc) = m := by omega
      intro j hjp
      cases j using Fin.lastCases with
      | last => exact hlast0
      | cast j' =>
        have hne : j' ≠ p' := fun h => hjp (h ▸ rfl)
        exact ih (fun i => f i.castSucc) p' m hsub hp j' hne

/-- List of all multi-indices `α : Fin n → Nat` with `finSumNat n α = m`. -/
def multiIdxList : (n m : Nat) → List (Fin n → Nat)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | 1, m => [fun _ => m]
  | n + 2, 0 => [fun _ => 0]
  | n + 2, m + 1 =>
    (multiIdxList (n + 1) (m + 1)).map (fun α => fun i =>
      if h : i.val < n + 1 then α ⟨i.val, h⟩ else 0) ++
    (multiIdxList (n + 2) m).map (fun α => fun i =>
      if i = Fin.last (n + 1) then α i + 1 else α i)

theorem multiIdxList_length : ∀ (n m : Nat), n ≥ 1 →
    (multiIdxList n m).length = natChoose (n + m - 1) m := by
  intro n
  induction n with
  | zero => intro m hn; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro m _
      unfold multiIdxList
      rw [List.length_singleton]
      have hself : ∀ k, natChoose k k = 1 := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [natChoose, ihk]
          have hgt : ∀ a b, a < b → natChoose a b = 0 := by
            intro a; induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a iha =>
              intro b hb; cases b with
              | zero => omega
              | succ b => simp [natChoose, iha b (by omega), iha (b + 1) (by omega)]
          rw [hgt k (k + 1) (Nat.lt_succ_self k)]
      have hm : 0 + 1 + m - 1 = m := by omega
      rw [hm, hself m]
    | succ n' =>
      intro m _
      induction m with
      | zero =>
        unfold multiIdxList
        rw [List.length_singleton, natChoose]
      | succ m ihm =>
        simp only [multiIdxList, List.length_append, List.length_map]
        rw [ih (m + 1) (by omega), ihm]
        have h1 : n' + 1 + (m + 1) - 1 = n' + 1 + m := by omega
        have h2 : n' + 2 + m - 1 = n' + 1 + m := by omega
        have h3 : n' + 2 + (m + 1) - 1 = (n' + 1 + m) + 1 := by omega
        rw [h1, h2, h3, natChoose, Nat.add_comm]

theorem multiIdxList_sum : ∀ (n m : Nat) (α : Fin n → Nat),
    α ∈ multiIdxList n m → finSumNat n α = m := by
  intro n
  induction n with
  | zero =>
    intro m α h
    cases m with
    | zero => rfl
    | succ m =>
      unfold multiIdxList at h
      exact absurd h List.not_mem_nil
  | succ n ih =>
    cases n with
    | zero =>
      intro m α h
      unfold multiIdxList at h
      rcases List.mem_singleton.mp h with rfl
      simp [finSumNat]
    | succ n' =>
      intro m
      induction m with
      | zero =>
        intro α h
        unfold multiIdxList at h
        rcases List.mem_singleton.mp h with rfl
        have hz : ∀ k, finSumNat k (fun _ => 0) = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => simp [finSumNat, ihk]
        exact hz (n' + 2)
      | succ m ihm =>
        intro α h
        simp only [multiIdxList, List.mem_append, List.mem_map] at h
        rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
        · rw [finSumNat]
          have hlast : ¬ ((Fin.last (n' + 1)).val < n' + 1) := Nat.not_lt.mpr (Nat.le_refl _)
          simp only [hlast, ↓reduceDIte, Nat.add_zero]
          have heq : finSumNat (n' + 1) (fun i => if h : i.castSucc.val < n' + 1 then β ⟨i.castSucc.val, h⟩ else 0) =
              finSumNat (n' + 1) β := by
            apply finSumNat_congr; intro i
            simp [Fin.castSucc, i.isLt]
          rw [heq]
          exact ih (m + 1) β hβ
        · rw [finSumNat]
          simp only [↓reduceIte]
          have heq : finSumNat (n' + 1) (fun i => if i.castSucc = Fin.last (n' + 1) then β i.castSucc + 1 else β i.castSucc) =
              finSumNat (n' + 1) (fun i => β i.castSucc) := by
            apply finSumNat_congr; intro i
            have hne := castSucc_ne_last i
            simp [hne]
          rw [heq]
          have hsum := ihm β hβ
          rw [finSumNat] at hsum
          omega

theorem multiIdxList_complete : ∀ (n m : Nat) (α : Fin n → Nat),
    finSumNat n α = m → α ∈ multiIdxList n m := by
  intro n
  induction n with
  | zero =>
    intro m α h
    cases m with
    | zero =>
      rw [multiIdxList, List.mem_singleton]
      funext i; exact Fin.elim0 i
    | succ m =>
      change 0 = m + 1 at h; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro m α h
      rw [multiIdxList, List.mem_singleton]
      change 0 + α (Fin.last 0) = m at h
      funext i
      have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.last]; omega)
      rw [hi]
      omega
    | succ n' =>
      intro m
      induction m with
      | zero =>
        intro α h
        rw [multiIdxList, List.mem_singleton]
        funext i
        have := finSumNat_le_of_mem α i
        omega
      | succ m ihm =>
        intro α h
        simp only [multiIdxList, List.mem_append, List.mem_map]
        by_cases hlast : α (Fin.last (n' + 1)) = 0
        · left
          refine ⟨fun i => α i.castSucc, ih (m + 1) (fun i => α i.castSucc) ?_, ?_⟩
          · rw [finSumNat] at h; omega
          · funext i
            by_cases hi : i.val < n' + 1
            · simp only [hi, ↓reduceDIte]; congr 1
            · have hlasti : i = Fin.last (n' + 1) := Fin.ext (by have := i.isLt; simp only [Fin.last]; omega)
              simp only [hi, ↓reduceDIte]
              rw [hlasti, hlast]
        · right
          let β : Fin (n' + 2) → Nat := fun i =>
            if i = Fin.last (n' + 1) then α i - 1 else α i
          refine ⟨β, ihm β ?_, ?_⟩
          · rw [finSumNat]
            simp only [β, ↓reduceIte]
            have heq : finSumNat (n' + 1) (fun i => if i.castSucc = Fin.last (n' + 1) then α i.castSucc - 1 else α i.castSucc) =
                finSumNat (n' + 1) (fun i => α i.castSucc) := by
              apply finSumNat_congr; intro i
              simp [castSucc_ne_last i]
            rw [heq]
            rw [finSumNat] at h
            omega
          · funext i
            simp only [β]
            by_cases hi : i = Fin.last (n' + 1)
            · subst hi; simp only [↓reduceIte]; omega
            · simp only [hi, ↓reduceIte]

def ListNoDup {α : Type u} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ ListNoDup l

theorem listNoDup_map {α β : Type u} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, ListNoDup l → ListNoDup (l.map f)
  | [], _ => trivial
  | a :: l, ⟨hmem, hnd⟩ => by
    constructor
    · intro h
      rw [List.mem_map] at h
      obtain ⟨x, hx, hfx⟩ := h
      exact hmem (hf x a hfx ▸ hx)
    · exact listNoDup_map hf hnd

theorem listNoDup_append {α : Type u} : ∀ {l1 l2 : List α},
    ListNoDup l1 → ListNoDup l2 → (∀ x, x ∈ l1 → x ∉ l2) → ListNoDup (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, ⟨h1a, h1t⟩, h2, hdisj => by
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact h1a h
      · exact hdisj a (List.mem_cons_self ..) h
    · exact listNoDup_append h1t h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))

theorem listNoDup_get_inj {α : Type u} : ∀ {l : List α}, ListNoDup l →
    ∀ (i j : Fin l.length), l[i] = l[j] → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | a :: l, ⟨hmem, hnd⟩, i, j, hij => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨j' + 1, hj⟩ =>
      have hj' : j' < l.length := Nat.lt_of_succ_lt_succ hj
      change a = l[j'] at hij
      exact absurd (hij ▸ List.getElem_mem hj') hmem
    | ⟨i' + 1, hi⟩, ⟨0, _⟩ =>
      have hi' : i' < l.length := Nat.lt_of_succ_lt_succ hi
      change l[i'] = a at hij
      exact absurd (hij.symm ▸ List.getElem_mem hi') hmem
    | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ =>
      have hi' : i' < l.length := Nat.lt_of_succ_lt_succ hi
      have hj' : j' < l.length := Nat.lt_of_succ_lt_succ hj
      change l[i'] = l[j'] at hij
      have h := listNoDup_get_inj hnd ⟨i', hi'⟩ ⟨j', hj'⟩ hij
      exact Fin.ext (by simpa using congrArg (fun x : Fin _ => x.val + 1) h)

theorem multiIdxList_nodup : ∀ (n m : Nat), ListNoDup (multiIdxList n m) := by
  intro n
  induction n with
  | zero =>
    intro m; cases m with
    | zero => simp [multiIdxList, ListNoDup]
    | succ _ => simp [multiIdxList, ListNoDup]
  | succ n ih =>
    cases n with
    | zero => intro m; simp [multiIdxList, ListNoDup]
    | succ n' =>
      intro m
      induction m with
      | zero => simp [multiIdxList, ListNoDup]
      | succ m ihm =>
        simp only [multiIdxList]
        apply listNoDup_append
        · apply listNoDup_map _ (ih (m + 1))
          intro α β h
          funext i
          have hi := congrFun h i.castSucc
          simp [Fin.castSucc, i.isLt] at hi
          exact hi
        · apply listNoDup_map _ ihm
          intro α β h
          funext i
          have hi := congrFun h i
          by_cases hlast : i = Fin.last (n' + 1)
          · subst hlast
            simp only [↓reduceIte] at hi
            exact Nat.add_right_cancel hi
          · simp only [hlast, ↓reduceIte] at hi; exact hi
        · intro x hx1 hx2
          rw [List.mem_map] at hx1 hx2
          obtain ⟨α, _, rfl⟩ := hx1
          obtain ⟨β, _, hEq⟩ := hx2
          have hlast := congrFun hEq (Fin.last (n' + 1))
          have hnot : ¬ ((Fin.last (n' + 1)).val < n' + 1) := Nat.not_lt.mpr (Nat.le_refl _)
          simp only [hnot, ↓reduceDIte, ↓reduceIte] at hlast
          exact absurd hlast.symm (Nat.zero_ne_add_one _)

/-! ### Monomial Evaluation and Grid Orthogonality -/

def monomEval {n : Nat} (c : Fin n → K) (α : Fin n → Nat) : K :=
  finProd n (fun i => kpow (c i) (α i))

def stdVec (n : Nat) (p : Fin n) : Fin n → K :=
  fun i => if i = p then 𝟙 else 𝟘

/-- Standard basis vector `e_p` evaluates monomial `β` (of total degree `m ≥ 1`)
    to `1` iff `β p = m`, and `0` otherwise. -/
theorem monomEval_stdVec {n m : Nat} (_hm : m ≥ 1) (p : Fin n) (β : Fin n → Nat)
    (hβ : finSumNat n β = m) :
    monomEval (stdVec (K := K) n p) β = if β p = m then 𝟙 else 𝟘 := by
  unfold monomEval stdVec
  by_cases hpm : β p = m
  · simp only [hpm, ↓reduceIte]
    have h0 := finSumNat_eq_iff_zero_others β p m hβ hpm
    rw [finProd_congr (g := fun _ => 𝟙)]
    · exact finProd_one n
    · intro i
      by_cases hip : i = p
      · subst hip; simp [one_kpow]
      · simp [hip, h0 i hip, kpow_zero]
  · simp only [hpm, ↓reduceIte]
    -- There exists `j ≠ p` with `β j ≥ 1`, since `∑ β = m` and `β p < m`.
    have hex : ∃ j : Fin n, j ≠ p ∧ β j ≥ 1 := by
      apply Classical.byContradiction
      intro hno
      have hall0 : ∀ j : Fin n, j ≠ p → β j = 0 := by
        intro j hjp
        apply Classical.byContradiction
        intro hne
        exact hno ⟨j, hjp, by omega⟩
      -- If all `j ≠ p` have `β j = 0`, then `finSumNat n β = β p`.
      have hsum_eq : ∀ (k : Nat) (f : Fin k → Nat) (q : Fin k),
          (∀ j, j ≠ q → f j = 0) → finSumNat k f = f q := by
        intro k; induction k with
        | zero => intro f q; exact Fin.elim0 q
        | succ k ihk =>
          intro f q hq
          simp only [finSumNat]
          cases q using Fin.lastCases with
          | last =>
            have hz : finSumNat k (fun i => f i.castSucc) = 0 := by
              rw [finSumNat_congr (g := fun _ => 0) (fun i => hq i.castSucc (castSucc_ne_last i))]
              clear ihk hq f
              induction k with | zero => rfl | succ k ih => simp [finSumNat, ih]
            omega
          | cast q' =>
            have hl : f (Fin.last k) = 0 := hq (Fin.last k) (Ne.symm (castSucc_ne_last q'))
            have h1 := ihk (fun i => f i.castSucc) q' (fun j hj => hq j.castSucc (fun h => hj (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))))
            omega
      have := hsum_eq n β p hall0
      omega
    obtain ⟨j, hjp, hj1⟩ := hex
    apply finProd_eq_zero_of_exists j
    simp only [hjp, ↓reduceIte]
    exact zero_kpow hj1

/-- Grid point indexing `Fin (m ^ n) → Fin n → Fin m` via base-`m` digits. -/
def gridDigit (m : Nat) (hm : m ≥ 1) : (n : Nat) → Fin (m ^ n) → Fin n → Fin m
  | 0, _, i => Fin.elim0 i
  | n + 1, k, i =>
    if h : i.val < n then
      gridDigit m hm n ⟨k.val / m, by
        have hk : k.val < m * m ^ n := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; exact k.isLt
        exact Nat.div_lt_of_lt_mul hk⟩ ⟨i.val, h⟩
    else
      ⟨k.val % m, Nat.mod_lt _ (by omega)⟩

/-- Helper: summing over `Fin (a * b)` splits into nested sums over `Fin a` and `Fin b`. -/
theorem finSum_mul_split (a b : Nat) (f : Fin (a * b) → K) :
    finSum (a * b) f =
      finSum a (fun i => finSum b (fun j => f ⟨i.val * b + j.val, by
        have hi := i.isLt; have hj := j.isLt
        have : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
        rw [Nat.add_mul, Nat.one_mul] at this; omega⟩)) := by
  induction a with
  | zero =>
    have h0 : 0 * b = 0 := Nat.zero_mul b
    have hcast : ∀ (x y : Nat) (hxy : x = y) (g1 : Fin x → K) (g2 : Fin y → K),
        (∀ (i : Fin x) (j : Fin y), i.val = j.val → g1 i = g2 j) →
        finSum x g1 = finSum y g2 := by
      intro x y hxy; subst hxy; intro g1 g2 h; exact finSum_congr (fun i => h i i rfl)
    rw [hcast (0 * b) 0 h0 f Fin.elim0 (fun _ j => Fin.elim0 j)]
    rfl
  | succ a ih =>
    have hmul : (a + 1) * b = a * b + b := by rw [Nat.add_mul, Nat.one_mul]
    have hadd : ∀ (p q : Nat) (g : Fin (p + q) → K),
        finSum (p + q) g =
          finSum p (fun i => g ⟨i.val, by omega⟩) +ₖ
          finSum q (fun j => g ⟨p + j.val, by omega⟩) := by
      intro p q; induction q with
      | zero =>
        intro g; simp [finSum, add_zero]
      | succ q ihq =>
        intro g
        have h1 : finSum (p + (q + 1)) g =
            finSum (p + q) (fun i => g ⟨i.val, by omega⟩) +ₖ g ⟨p + q, by omega⟩ := by
          simp only [finSum]
          rfl
        rw [h1, ihq (fun i => g ⟨i.val, by omega⟩), KField.add_assoc]
        rfl
    have hcast : ∀ (x y : Nat) (hxy : x = y) (g1 : Fin x → K) (g2 : Fin y → K),
        (∀ (i : Fin x) (j : Fin y), i.val = j.val → g1 i = g2 j) →
        finSum x g1 = finSum y g2 := by
      intro x y hxy; subst hxy; intro g1 g2 h; exact finSum_congr (fun i => h i i rfl)
    let f' : Fin (a * b + b) → K := fun k => f ⟨k.val, by omega⟩
    rw [hcast ((a + 1) * b) (a * b + b) hmul f f' (fun i j hij => congrArg f (Fin.ext hij))]
    rw [hadd (a * b) b f']
    rw [ih (fun k => f' ⟨k.val, by omega⟩)]
    simp only [finSum]
    rfl

/-- Multivariate grid orthogonality: for `α, β : Fin n → Nat` with all coords `< m`,
    `∑_{k : Fin (m^n)} (∏_i L (digit k i) (α i)) * (∏_i (t (digit k i))^(β i)) = δ_{α, β}`. -/
theorem grid_orth {d0 : Nat} (t : Fin (d0 + 1) → K) (ht : ∀ i j, t i = t j → i = j) :
    ∀ (n : Nat) (α β : Fin n → Nat)
      (hα : ∀ i, α i < d0 + 1) (_hβ : ∀ i, β i < d0 + 1),
      finSum ((d0 + 1) ^ n) (fun k =>
        finProd n (fun i => lagrangePoly t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k i) ⟨α i, hα i⟩) *ₖ
        monomEval (fun i => t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k i)) β) =
      if α = β then 𝟙 else 𝟘 := by
  intro n
  induction n with
  | zero =>
    intro α β _ _
    have heq : α = β := funext (fun i => Fin.elim0 i)
    simp [heq, finSum, finProd, monomEval, KField.zero_add, mul_one]
  | succ n ih =>
    intro α β hα hβ
    let m := d0 + 1
    have hm : m ≥ 1 := Nat.zero_lt_succ d0
    have hpow : m ^ (n + 1) = m ^ n * m := Nat.pow_succ m n
    have hcast : ∀ (x y : Nat) (hxy : x = y) (g1 : Fin x → K) (g2 : Fin y → K),
        (∀ (i : Fin x) (j : Fin y), i.val = j.val → g1 i = g2 j) →
        finSum x g1 = finSum y g2 := by
      intro x y hxy; subst hxy; intro g1 g2 h; exact finSum_congr (fun i => h i i rfl)
    let F : Fin (m ^ n * m) → K := fun k =>
      finProd (n + 1) (fun i => lagrangePoly t (gridDigit m hm (n + 1) ⟨k.val, by rw [hpow]; exact k.isLt⟩ i) ⟨α i, hα i⟩) *ₖ
      monomEval (fun i => t (gridDigit m hm (n + 1) ⟨k.val, by rw [hpow]; exact k.isLt⟩ i)) β
    rw [hcast (m ^ (n + 1)) (m ^ n * m) hpow _ F (fun i j hij => by
      have hidx : (⟨j.val, by rw [hpow]; exact j.isLt⟩ : Fin (m ^ (n + 1))) = i := Fin.ext hij.symm
      dsimp only [F]
      rw [hidx])]
    rw [finSum_mul_split (m ^ n) m F]
    -- Factor each term `(i, j)` into `(prefix on n) * (last coord j)`
    have hterm : ∀ (k1 : Fin (m ^ n)) (k2 : Fin m),
        F ⟨k1.val * m + k2.val, by
          have := k1.isLt; have := k2.isLt
          have : (k1.val + 1) * m ≤ m ^ n * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega⟩ =
        (finProd n (fun i => lagrangePoly t (gridDigit m hm n k1 i) ⟨α i.castSucc, hα i.castSucc⟩) *ₖ
         monomEval (fun i => t (gridDigit m hm n k1 i)) (fun i => β i.castSucc)) *ₖ
        (kpow (t k2) (β (Fin.last n)) *ₖ lagrangePoly t k2 ⟨α (Fin.last n), hα (Fin.last n)⟩) := by
      intro k1 k2
      have hdiv : (k1.val * m + k2.val) / m = k1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k2.isLt, Nat.add_zero]
      have hmod : (k1.val * m + k2.val) % m = k2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k2.isLt]
      simp only [F, monomEval]
      rw [finProd, finProd]
      have hk12 : k1.val * m + k2.val < m ^ (n + 1) := by
        rw [hpow]
        have := k1.isLt; have := k2.isLt
        have : (k1.val + 1) * m ≤ m ^ n * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hp1 : finProd n (fun i => lagrangePoly t (gridDigit m hm (n + 1) ⟨k1.val * m + k2.val, hk12⟩ i.castSucc) ⟨α i.castSucc, hα i.castSucc⟩) =
          finProd n (fun i => lagrangePoly t (gridDigit m hm n k1 i) ⟨α i.castSucc, hα i.castSucc⟩) := by
        apply finProd_congr; intro i
        have hi : i.castSucc.val < n := i.isLt
        simp only [gridDigit, hi, ↓reduceDIte]
        congr 2; exact Fin.ext hdiv
      have hp2 : finProd n (fun i => kpow (t (gridDigit m hm (n + 1) ⟨k1.val * m + k2.val, hk12⟩ i.castSucc)) (β i.castSucc)) =
          finProd n (fun i => kpow (t (gridDigit m hm n k1 i)) (β i.castSucc)) := by
        apply finProd_congr; intro i
        have hi : i.castSucc.val < n := i.isLt
        simp only [gridDigit, hi, ↓reduceDIte]
        congr 3; exact Fin.ext hdiv
      have hlast : gridDigit m hm (n + 1) ⟨k1.val * m + k2.val, hk12⟩ (Fin.last n) = k2 := by
        have hnot : ¬ ((Fin.last n).val < n) := by simp [Fin.last]
        simp only [gridDigit, hnot, ↓reduceDIte]
        exact Fin.ext hmod
      rw [hp1, hp2, hlast]
      -- Rearrange `(A * L) * (B * P) = (A * B) * (P * L)`
      rw [KField.mul_assoc, ← KField.mul_assoc (lagrangePoly t k2 _),
          KField.mul_comm (lagrangePoly t k2 _), KField.mul_assoc,
          KField.mul_comm (lagrangePoly t k2 _) (kpow (t k2) _), ← KField.mul_assoc]
    rw [finSum_congr (fun k1 => finSum_congr (fun k2 => hterm k1 k2))]
    rw [finSum_congr (fun k1 => finSum_mul_left _ _)]
    rw [finSum_mul_right]
    have hinner : finSum m (fun k2 =>
        kpow (t k2) (β (Fin.last n)) *ₖ lagrangePoly t k2 ⟨α (Fin.last n), hα (Fin.last n)⟩) =
        if (⟨β (Fin.last n), hβ (Fin.last n)⟩ : Fin m) = ⟨α (Fin.last n), hα (Fin.last n)⟩ then 𝟙 else 𝟘 :=
      lagrange_orth t ht ⟨β (Fin.last n), hβ (Fin.last n)⟩ ⟨α (Fin.last n), hα (Fin.last n)⟩
    rw [hinner]
    rw [ih (fun i => α i.castSucc) (fun i => β i.castSucc)
        (fun i => hα i.castSucc) (fun i => hβ i.castSucc)]
    by_cases hEq : α = β
    · subst hEq; simp [mul_one]
    · simp only [hEq, ↓reduceIte]
      by_cases hlastEq : β (Fin.last n) = α (Fin.last n)
      · have hprefNe : (fun i : Fin n => α i.castSucc) ≠ (fun i : Fin n => β i.castSucc) := by
          intro h
          apply hEq
          funext i
          cases i using Fin.lastCases with
          | last => exact hlastEq.symm
          | cast i' => exact congrFun h i'
        simp [hprefNe, zero_mul]
      · have hne : (⟨β (Fin.last n), hβ (Fin.last n)⟩ : Fin m) ≠ ⟨α (Fin.last n), hα (Fin.last n)⟩ :=
          fun h => hlastEq (congrArg Fin.val h)
        simp [hne, mul_zero]

/-- Monomial Spanning & Basis Extraction Theorem:
    For any field `K` with `|K| ≥ m` (`m ≥ 1`, `n ≥ 1`), setting `D = (multiIdxList n m).length`
    (which equals `natChoose (n + m - 1) m`), there exist `D` points `pts : Fin D → Fin n → K`
    and a `D × D` dual matrix `dual : Fin D → Fin D → K` such that
    `∑_r dual a r * monomEval (pts r) (L[b]) = δ_{a, b}`. -/
theorem monomial_dual_basis {m n : Nat} (hm : m ≥ 1) (hn : n ≥ 1) (hK : HasAtLeast K m) :
    let L := multiIdxList n m
    ∃ (pts : Fin L.length → Fin n → K) (dual : Fin L.length → Fin L.length → K),
      ∀ a b : Fin L.length,
        finSum L.length (fun r => dual a r *ₖ monomEval (pts r) L[b]) =
          if a = b then 𝟙 else 𝟘 := by
  intro L
  obtain ⟨⟨t0, ht0⟩⟩ := hK
  let d0 := m - 1
  have hmeq : m = d0 + 1 := by omega
  let t : Fin (d0 + 1) → K := fun i => t0 ⟨i.val, by omega⟩
  have ht : ∀ i j, t i = t j → i = j := by
    intro i j h
    exact Fin.ext (by simpa using congrArg (fun x : Fin _ => x.val) (ht0 _ _ h))
  -- Build the `M = (d0 + 1)^n + n` points: grid points followed by standard basis vectors `stdVec n i`.
  let G := (d0 + 1) ^ n
  let M := G + n
  let allPts : Fin M → Fin n → K := fun r =>
    if hr : r.val < G then
      fun i => t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n ⟨r.val, hr⟩ i)
    else
      stdVec n ⟨r.val - G, by omega⟩
  -- For each multi-index `α = L[a]`, check if `∃ p, α p = m` (pure power) or `∀ i, α i < m`.
  have hpure_or_lt : ∀ a : Fin L.length,
      (∃ p : Fin n, L[a] p = m) ∨ (∀ i : Fin n, L[a] i < d0 + 1) := by
    intro a
    by_cases hex : ∃ p : Fin n, L[a] p = m
    · exact Or.inl hex
    · right
      intro i
      have hsum := multiIdxList_sum n m L[a] (List.getElem_mem a.isLt)
      have hle := finSumNat_le_of_mem L[a] i
      have hne : L[a] i ≠ m := fun h => hex ⟨i, h⟩
      omega
  -- Construct `U : Fin L.length → Fin M → K`
  let U : Fin L.length → Fin M → K := fun a r =>
    if hex : ∃ p : Fin n, L[a] p = m then
      let p := Classical.choose hex
      if r.val = G + p.val then 𝟙 else 𝟘
    else
      have hlt : ∀ i : Fin n, L[a] i < d0 + 1 := (hpure_or_lt a).resolve_left hex
      if hr : r.val < G then
        finProd n (fun i => lagrangePoly t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n ⟨r.val, hr⟩ i) ⟨L[a] i, hlt i⟩)
      else
        let p : Fin n := ⟨r.val - G, by omega⟩
        (-ₖ(finSum G (fun k =>
          finProd n (fun i => lagrangePoly t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k i) ⟨L[a] i, hlt i⟩) *ₖ
          kpow (t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k p)) m)))
  let V : Fin M → Fin L.length → K := fun r b => monomEval (allPts r) L[b]
  -- Helper: splitting `finSum (G + n)` into `finSum G + finSum n`
  have hsplitGn : ∀ g : Fin M → K,
      finSum M g = finSum G (fun k => g ⟨k.val, by omega⟩) +ₖ finSum n (fun p => g ⟨G + p.val, by omega⟩) := by
    intro g
    have hadd : ∀ (p q : Nat) (h : Fin (p + q) → K),
        finSum (p + q) h =
          finSum p (fun i => h ⟨i.val, by omega⟩) +ₖ
          finSum q (fun j => h ⟨p + j.val, by omega⟩) := by
      intro p q; induction q with
      | zero => intro h; simp [finSum, add_zero]
      | succ q ihq =>
        intro h
        have h1 : finSum (p + (q + 1)) h =
            finSum (p + q) (fun i => h ⟨i.val, by omega⟩) +ₖ h ⟨p + q, by omega⟩ := by
          simp only [finSum]; rfl
        rw [h1, ihq (fun i => h ⟨i.val, by omega⟩), KField.add_assoc]; rfl
    exact hadd G n g
  have hUV : ∀ a b : Fin L.length, finSum M (fun r => U a r *ₖ V r b) = if a = b then 𝟙 else 𝟘 := by
    intro a b
    have hsum_a := multiIdxList_sum n m L[a] (List.getElem_mem a.isLt)
    have hsum_b := multiIdxList_sum n m L[b] (List.getElem_mem b.isLt)
    rw [hsplitGn]
    by_cases hex : ∃ p : Fin n, L[a] p = m
    · -- Case 1: `L[a]` is a pure power `m * e_p`
      let p := Classical.choose hex
      have hp : L[a] p = m := Classical.choose_spec hex
      have hG0 : finSum G (fun k => U a ⟨k.val, by omega⟩ *ₖ V ⟨k.val, by omega⟩ b) = 𝟘 := by
        rw [finSum_congr (g := fun _ => 𝟘)]
        · exact finSum_zero G
        · intro k
          have hne : k.val ≠ G + p.val := by have := k.isLt; omega
          dsimp only [U]
          rw [kDifPos hex, kIfNeg hne, zero_mul]
      have hN : finSum n (fun q => U a ⟨G + q.val, by omega⟩ *ₖ V ⟨G + q.val, by omega⟩ b) =
          if L[b] p = m then 𝟙 else 𝟘 := by
        have hterm : ∀ q : Fin n,
            U a ⟨G + q.val, by omega⟩ *ₖ V ⟨G + q.val, by omega⟩ b =
            if q = p then (if L[b] q = m then 𝟙 else 𝟘) else 𝟘 := by
          intro q
          have hnot : ¬ (G + q.val < G) := by omega
          have hsub : G + q.val - G = q.val := by omega
          have hVq : V ⟨G + q.val, by omega⟩ b = if L[b] q = m then 𝟙 else 𝟘 := by
            simp only [V, allPts, hnot, ↓reduceDIte]
            have hqeq : (⟨G + q.val - G, by omega⟩ : Fin n) = q := Fin.ext hsub
            rw [hqeq]
            exact monomEval_stdVec hm q L[b] hsum_b
          rw [hVq]
          by_cases hqp : q = p
          · subst hqp
            dsimp only [U]
            rw [kDifPos hex, kIfPos rfl, kIfPos rfl, KField.one_mul]
          · have hne : G + q.val ≠ G + p.val := fun hv => hqp (Fin.ext (by omega))
            dsimp only [U]
            rw [kDifPos hex, kIfNeg hne, kIfNeg hqp, zero_mul]
        rw [finSum_congr hterm, finSum_ite_eq p]
      rw [hG0, KField.zero_add, hN]
      by_cases hab : a = b
      · subst hab; rw [kIfPos hp, kIfPos rfl]
      · rw [kIfNeg hab]
        have hne : L[b] p ≠ m := by
          intro hbpm
          have ha0 := finSumNat_eq_iff_zero_others L[a] p m hsum_a hp
          have hb0 := finSumNat_eq_iff_zero_others L[b] p m hsum_b hbpm
          have heq : L[a] = L[b] := by
            funext i
            by_cases hip : i = p
            · subst hip; rw [hp, hbpm]
            · rw [ha0 i hip, hb0 i hip]
          exact hab (listNoDup_get_inj (multiIdxList_nodup n m) a b heq)
        rw [kIfNeg hne]
    · -- Case 2: `∀ i, L[a] i < m`
      have hlt_a : ∀ i : Fin n, L[a] i < d0 + 1 := (hpure_or_lt a).resolve_left hex
      by_cases hex_b : ∃ q : Fin n, L[b] q = m
      · -- Subcase 2a: `L[b]` is a pure power `m * e_q` (so `a ≠ b`, and grid sum cancels with `stdVec q`)
        obtain ⟨q, hq⟩ := hex_b
        have hab : a ≠ b := by
          intro h; subst h; exact hex ⟨q, hq⟩
        rw [kIfNeg hab]
        have hb0 := finSumNat_eq_iff_zero_others L[b] q m hsum_b hq
        have hmonom_b : ∀ c : Fin n → K, monomEval c L[b] = kpow (c q) m := by
          intro c
          unfold monomEval
          have hprod_eq : ∀ (k : Nat) (f : Fin k → K) (p0 : Fin k),
              (∀ j, j ≠ p0 → f j = 𝟙) → finProd k f = f p0 := by
            intro k; induction k with
            | zero => intro f p0; exact Fin.elim0 p0
            | succ k ihk =>
              intro f p0 hp0
              rw [finProd_succAbove p0]
              rw [finProd_congr (g := fun _ => 𝟙) (fun i => hp0 _ (finSuccAbove_ne p0 i)),
                  finProd_one, mul_one]
          rw [hprod_eq n _ q]
          · rw [hq]
          · intro j hj; rw [hb0 j hj, kpow_zero]
        have hG : finSum G (fun k => U a ⟨k.val, by omega⟩ *ₖ V ⟨k.val, by omega⟩ b) =
            finSum G (fun k =>
              finProd n (fun i => lagrangePoly t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k i) ⟨L[a] i, hlt_a i⟩) *ₖ
              kpow (t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k q)) m) := by
          apply finSum_congr; intro k
          dsimp only [U, V, allPts]
          rw [kDifNeg hex, kDifPos k.isLt, kDifPos k.isLt, hmonom_b]
        have hN : finSum n (fun p => U a ⟨G + p.val, by omega⟩ *ₖ V ⟨G + p.val, by omega⟩ b) =
            -ₖ(finSum G (fun k =>
              finProd n (fun i => lagrangePoly t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k i) ⟨L[a] i, hlt_a i⟩) *ₖ
              kpow (t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k q)) m)) := by
          have hterm : ∀ p : Fin n,
              U a ⟨G + p.val, by omega⟩ *ₖ V ⟨G + p.val, by omega⟩ b =
              if p = q then U a ⟨G + p.val, by omega⟩ else 𝟘 := by
            intro p
            have hnot : ¬ (G + p.val < G) := by omega
            have hsub : G + p.val - G = p.val := by omega
            have hVp : V ⟨G + p.val, by omega⟩ b = if L[b] p = m then 𝟙 else 𝟘 := by
              simp only [V, allPts, hnot, ↓reduceDIte]
              have hpeq : (⟨G + p.val - G, by omega⟩ : Fin n) = p := Fin.ext hsub
              rw [hpeq]
              exact monomEval_stdVec hm p L[b] hsum_b
            rw [hVp]
            by_cases hpq : p = q
            · subst hpq; rw [kIfPos hq, kIfPos rfl, mul_one]
            · have hne : L[b] p ≠ m := by rw [hb0 p hpq]; omega
              rw [kIfNeg hne, kIfNeg hpq, mul_zero]
          rw [finSum_congr hterm, finSum_ite_eq q]
          have hnot : ¬ (G + q.val < G) := by omega
          dsimp only [U]
          rw [kDifNeg hex, kDifNeg hnot]
          have hqeq : (⟨G + q.val - G, by omega⟩ : Fin n) = q := Fin.ext (by change G + q.val - G = q.val; omega)
          rw [hqeq]
        rw [hG, hN, KField.add_neg]
      · -- Subcase 2b: `∀ i, L[b] i < m`; `stdVec` terms vanish and `grid_orth` gives `δ_{a, b}`!
        have hlt_b : ∀ i : Fin n, L[b] i < d0 + 1 := (hpure_or_lt b).resolve_left hex_b
        have hN0 : finSum n (fun p => U a ⟨G + p.val, by omega⟩ *ₖ V ⟨G + p.val, by omega⟩ b) = 𝟘 := by
          rw [finSum_congr (g := fun _ => 𝟘)]
          · exact finSum_zero n
          · intro p
            have hnot : ¬ (G + p.val < G) := by omega
            have hsub : G + p.val - G = p.val := by omega
            have hVp : V ⟨G + p.val, by omega⟩ b = 𝟘 := by
              simp only [V, allPts, hnot, ↓reduceDIte]
              have hpeq : (⟨G + p.val - G, by omega⟩ : Fin n) = p := Fin.ext hsub
              rw [hpeq, monomEval_stdVec hm p L[b] hsum_b]
              have hne : L[b] p ≠ m := by have := hlt_b p; omega
              rw [kIfNeg hne]
            rw [hVp, mul_zero]
        rw [hN0, add_zero]
        have hG : finSum G (fun k => U a ⟨k.val, by omega⟩ *ₖ V ⟨k.val, by omega⟩ b) =
            finSum G (fun k =>
              finProd n (fun i => lagrangePoly t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k i) ⟨L[a] i, hlt_a i⟩) *ₖ
              monomEval (fun i => t (gridDigit (d0 + 1) (Nat.zero_lt_succ d0) n k i)) L[b]) := by
          apply finSum_congr; intro k
          dsimp only [U, V, allPts]
          rw [kDifNeg hex, kDifPos k.isLt, kDifPos k.isLt]
        rw [hG, grid_orth t ht n L[a] L[b] hlt_a hlt_b]
        by_cases hab : a = b
        · subst hab; rw [kIfPos rfl, kIfPos rfl]
        · have hne : L[a] ≠ L[b] := fun h => hab (listNoDup_get_inj (multiIdxList_nodup n m) a b h)
          rw [kIfNeg hne, kIfNeg hab]
  -- Apply `basis_extract` to reduce `M` points down to `L.length = natChoose (n + m - 1) m` points!
  obtain ⟨idx, U', hU'⟩ := basis_extract M U V hUV
  exact ⟨fun r => allPts (idx r), U', hU'⟩

/-! ## Section 4: Commutative m-ary Algebras and m-ary Evolution Algebras -/

/-- Sum over `Fin n` is invariant under bijections. -/
theorem finSum_bij {n : Nat} (f : Fin n → K) (σ : Fin n → Fin n)
    (hinj : ∀ i j, σ i = σ j → i = j) (hsurj : ∀ j, ∃ i, σ i = j) :
    finSum n (fun i => f (σ i)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p, hp⟩ := hsurj (Fin.last n)
    rw [finSum_succAbove p (fun i => f (σ i)), hp]
    rw [finSum, KField.add_comm (f (Fin.last n))]
    congr 1
    have hlt : ∀ i : Fin n, (σ (finSuccAbove p i)).val < n := by
      intro i
      have hne : σ (finSuccAbove p i) ≠ Fin.last n := by
        intro h
        exact finSuccAbove_ne p i (hinj _ _ (h.trans hp.symm))
      have hval := (σ (finSuccAbove p i)).isLt
      have hne' : (σ (finSuccAbove p i)).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let τ : Fin n → Fin n := fun i => ⟨(σ (finSuccAbove p i)).val, hlt i⟩
    have hτ_inj : ∀ i j, τ i = τ j → i = j := by
      intro i j h
      have h1 : σ (finSuccAbove p i) = σ (finSuccAbove p j) :=
        Fin.ext (by simpa [τ] using congrArg Fin.val h)
      exact finSuccAbove_inj p (hinj _ _ h1)
    have hτ_surj : ∀ j : Fin n, ∃ i : Fin n, τ i = j := by
      intro j
      obtain ⟨k, hk⟩ := hsurj j.castSucc
      have hkp : k ≠ p := by
        intro h; subst h; rw [hp] at hk; exact castSucc_ne_last j hk.symm
      obtain ⟨i, hi⟩ := finSuccAbove_surj_ne p k hkp
      refine ⟨i, Fin.ext ?_⟩
      simp [τ, hi, hk, Fin.castSucc]
    have hfun : (fun i : Fin n => f (σ (finSuccAbove p i))) =
        (fun i : Fin n => f (τ i).castSucc) := by
      funext i; congr 1
    rw [hfun]
    exact ih (fun j => f j.castSucc) τ hτ_inj hτ_surj

/-! ### Vector Space Operations on `Fin n → K` -/

def vecZero (n : Nat) : Fin n → K := fun _ => 𝟘
def vecAdd {n : Nat} (u v : Fin n → K) : Fin n → K := fun i => u i +ₖ v i
def vecSmul {n : Nat} (c : K) (u : Fin n → K) : Fin n → K := fun i => c *ₖ u i

def vecUpdate {m : Nat} {α : Type w} (x : Fin m → α) (k : Fin m) (v : α) : Fin m → α :=
  fun i => if i = k then v else x i

/-- An `n`-dimensional commutative (symmetric) `m`-ary algebra over `K`. -/
structure CommMAryAlg (K : Type u) [KField K] (m n : Nat) where
  mul : (Fin m → (Fin n → K)) → (Fin n → K)
  mul_add : ∀ (x : Fin m → (Fin n → K)) (k : Fin m) (u v : Fin n → K),
    mul (vecUpdate x k (vecAdd u v)) =
      vecAdd (mul (vecUpdate x k u)) (mul (vecUpdate x k v))
  mul_smul : ∀ (x : Fin m → (Fin n → K)) (k : Fin m) (c : K) (u : Fin n → K),
    mul (vecUpdate x k (vecSmul c u)) = vecSmul c (mul (vecUpdate x k u))
  mul_comm : ∀ (x : Fin m → (Fin n → K)) (σ : Fin m → Fin m),
    (∀ i j, σ i = σ j → i = j) → (∀ j, ∃ i, σ i = j) →
    mul (fun k => x (σ k)) = mul x

/-- A finite-dimensional `m`-ary evolution algebra of dimension `N` over `K`:
    a commutative `m`-ary algebra whose standard basis is a natural basis. -/
structure FinMAryEvoAlg (K : Type u) [KField K] (m N : Nat) where
  toAlg : CommMAryAlg K m N
  is_evolution : ∀ f : Fin m → Fin N, (∃ k1 k2 : Fin m, f k1 ≠ f k2) →
    toAlg.mul (fun k => stdVec N (f k)) = vecZero N

/-- Construct an `N`-dimensional `m`-ary evolution algebra from structure vectors
    `w : Fin N → (Fin N → K)`, where `e_r^{[m]} = w r`. -/
def mkFinMAryEvoAlg {m N : Nat} (w : Fin N → Fin N → K) : FinMAryEvoAlg K m N where
  toAlg := {
    mul := fun x j => finSum N (fun r => finProd m (fun k => x k r) *ₖ w r j)
    mul_add := fun x k u v => by
      funext j
      unfold vecAdd
      rw [← finSum_add]
      apply finSum_congr; intro r
      rw [← right_distrib]
      congr 1
      cases m with
      | zero => exact Fin.elim0 k
      | succ m' =>
        rw [finProd_succAbove k, finProd_succAbove k, finProd_succAbove k]
        simp only [vecUpdate, ↓reduceIte]
        rw [right_distrib]
        congr 1
        · congr 1; apply finProd_congr; intro i
          simp only [finSuccAbove_ne k i, ↓reduceIte]
        · congr 1; apply finProd_congr; intro i
          simp only [finSuccAbove_ne k i, ↓reduceIte]
    mul_smul := fun x k c u => by
      funext j
      unfold vecSmul
      rw [← finSum_mul_left]
      apply finSum_congr; intro r
      rw [← KField.mul_assoc]
      congr 1
      cases m with
      | zero => exact Fin.elim0 k
      | succ m' =>
        rw [finProd_succAbove k, finProd_succAbove k]
        simp only [vecUpdate, ↓reduceIte, KField.mul_assoc]
        congr 2; apply finProd_congr; intro i
        simp only [finSuccAbove_ne k i, ↓reduceIte]
    mul_comm := fun x σ hinj hsurj => by
      funext j
      apply finSum_congr; intro r
      congr 1
      exact finProd_bij (fun k => x k r) σ hinj hsurj
  }
  is_evolution := fun f ⟨k1, k2, hne⟩ => by
    funext j
    show finSum N (fun r => finProd m (fun k => stdVec N (f k) r) *ₖ w r j) = 𝟘
    rw [finSum_congr (g := fun _ => 𝟘)]
    · exact finSum_zero N
    · intro r
      by_cases h1 : r = f k1
      · have h2 : r ≠ f k2 := by rw [h1]; exact hne
        have hp : finProd m (fun k => stdVec N (f k) r) = 𝟘 :=
          finProd_eq_zero_of_exists k2 (by show (if r = f k2 then (𝟙 : K) else 𝟘) = 𝟘; simp [h2])
        rw [hp, zero_mul]
      · have hp : finProd m (fun k => stdVec N (f k) r) = 𝟘 :=
          finProd_eq_zero_of_exists k1 (by show (if r = f k1 then (𝟙 : K) else 𝟘) = 𝟘; simp [h1])
        rw [hp, zero_mul]

/-- Embedding of a commutative `m`-ary algebra `A` as an ideal of a finite-dimensional
    `m`-ary evolution algebra `E`, with `E^{[m]} ⊆ ι(A)`. -/
structure EmbedsAsIdeal {m n N : Nat} (A : CommMAryAlg K m n) (E : FinMAryEvoAlg K m N) where
  toFun : (Fin n → K) → (Fin N → K)
  map_add : ∀ u v, toFun (vecAdd u v) = vecAdd (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (vecSmul c u) = vecSmul c (toFun u)
  injective : ∀ u v, toFun u = toFun v → u = v
  map_mul : ∀ x : Fin m → (Fin n → K),
    E.toAlg.mul (fun k => toFun (x k)) = toFun (A.mul x)
  ideal_range : ∀ y : Fin m → (Fin N → K), ∃ a : Fin n → K, E.toAlg.mul y = toFun a

/-! ### Arbitrary-Dimensional (Possibly Infinite-Dimensional) `m`-ary Evolution Algebras -/

/-- Finitely supported functions `R → K`, representing vectors in a `K`-vector space
    with basis `{e_r}_{r : R}` of arbitrary (possibly infinite) cardinality. -/
structure FinSupp (R : Type v) (K : Type u) [KField K] where
  coeff : R → K
  supp : List R
  nodup : ListNoDup supp
  mem_of_ne_zero : ∀ r, coeff r ≠ 𝟘 → r ∈ supp

def listSum {α : Type v} : List α → (α → K) → K
  | [], _ => 𝟘
  | a :: l, f => f a +ₖ listSum l f

theorem listSum_congr {α : Type v} {l : List α} {f g : α → K} (h : ∀ a ∈ l, f a = g a) :
    listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listSum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_zero {α : Type v} (l : List α) : listSum l (fun _ => (𝟘 : K)) = 𝟘 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listSum, ih, add_zero]

/-- Arbitrary-dimensional `m`-ary evolution algebra (`m ≥ 1`) with natural basis `{e_r}_{r : R}`
    and structure vectors `w r` (`e_r^{[m]} = w r`). -/
structure ArbMAryEvoAlg (K : Type u) [KField K] (m : Nat) (R : Type v) where
  hm : m ≥ 1
  w : R → FinSupp R K

/-- Product coordinate `(μ_E x)_s` in an arbitrary-dimensional `m`-ary evolution algebra. -/
def ArbMAryEvoAlg.mulCoord {m : Nat} {R : Type v} (E : ArbMAryEvoAlg K m R)
    (x : Fin m → FinSupp R K) (s : R) : K :=
  listSum (x ⟨0, E.hm⟩).supp (fun r => finProd m (fun k => (x k).coeff r) *ₖ (E.w r).coeff s)

/-- Basis vector `e_r` in `FinSupp R K`. -/
noncomputable def finSuppBasis {R : Type v} (r0 : R) : FinSupp R K where
  coeff := fun r => if r = r0 then 𝟙 else 𝟘
  supp := [r0]
  nodup := ⟨List.not_mem_nil, trivial⟩
  mem_of_ne_zero := fun r h => by
    by_cases heq : r = r0
    · subst heq; exact List.mem_cons_self ..
    · exact absurd (by simp [heq]) h

/-- Verification that `{e_r}_{r : R}` is a natural basis of `ArbMAryEvoAlg`. -/
theorem arbMAryEvoAlg_is_evolution {m : Nat} {R : Type v} (E : ArbMAryEvoAlg K m R)
    (f : Fin m → R) (hne : ∃ k1 k2 : Fin m, f k1 ≠ f k2) (s : R) :
    E.mulCoord (fun k => finSuppBasis (f k)) s = 𝟘 := by
  unfold ArbMAryEvoAlg.mulCoord finSuppBasis
  simp only [listSum, add_zero]
  obtain ⟨k1, k2, h12⟩ := hne
  by_cases h1 : f ⟨0, E.hm⟩ = f k1
  · have h2 : f ⟨0, E.hm⟩ ≠ f k2 := by rw [h1]; exact h12
    have hp : finProd m (fun k => if f ⟨0, E.hm⟩ = f k then (𝟙 : K) else 𝟘) = 𝟘 :=
      finProd_eq_zero_of_exists k2 (by simp [h2])
    rw [hp, zero_mul]
  · have hp : finProd m (fun k => if f ⟨0, E.hm⟩ = f k then (𝟙 : K) else 𝟘) = 𝟘 :=
      finProd_eq_zero_of_exists k1 (by simp [h1])
    rw [hp, zero_mul]

/-- An injective `m`-ary algebra homomorphism from `A` into an arbitrary-dimensional
    `m`-ary evolution algebra `E`. -/
structure EmbedsIntoArb {m n : Nat} {R : Type v}
    (A : CommMAryAlg K m n) (E : ArbMAryEvoAlg K m R) where
  toFun : (Fin n → K) → FinSupp R K
  injective : ∀ u v, (∀ r, (toFun u).coeff r = (toFun v).coeff r) → u = v
  map_mul : ∀ (x : Fin m → (Fin n → K)) (s : R),
    E.mulCoord (fun k => toFun (x k)) s = (toFun (A.mul x)).coeff s

/-! ### Tuple Types, Permutations, and Multilinear Expansion -/

def countFin : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, p => countFin m (fun k => p k.castSucc) + if p (Fin.last m) then 1 else 0

def tupleType {m n : Nat} (f : Fin m → Fin n) : Fin n → Nat :=
  fun i => countFin m (fun k => decide (f k = i))

theorem countFin_congr {m : Nat} {p q : Fin m → Bool} (h : ∀ k, p k = q k) :
    countFin m p = countFin m q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [countFin]
    rw [ih (fun k => h k.castSucc), h (Fin.last m)]

theorem countFin_succAbove {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → Bool) :
    countFin (m + 1) f =
      (if f p then 1 else 0) + countFin m (fun k => f (finSuccAbove p k)) := by
  induction m with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp
    simp [countFin]
  | succ m ih =>
    cases p using Fin.lastCases with
    | last =>
      rw [countFin, Nat.add_comm]
      congr 1
      apply countFin_congr; intro k; congr 1
      apply Fin.ext
      have hk : k.val < m + 1 := k.isLt
      simp [finSuccAbove, Fin.last, Fin.castSucc, hk]
    | cast p' =>
      rw [countFin, ih p' (fun k => f k.castSucc), Nat.add_assoc]
      congr 1
      rw [Nat.add_comm, countFin, Nat.add_comm (if f (Fin.last (m + 1)) then 1 else 0)]
      congr 1
      · apply countFin_congr; intro k; congr 1
        apply Fin.ext; unfold finSuccAbove; simp only [Fin.castSucc]
        by_cases h : k.val < p'.val <;> simp [h]
      · have hlast : finSuccAbove p'.castSucc (Fin.last m) = Fin.last (m + 1) := by
          apply Fin.ext; unfold finSuccAbove
          have hnot : ¬ (m < p'.val) := Nat.not_lt.mpr (Nat.le_of_lt_succ p'.isLt)
          change (if h : m < p'.val then (⟨m, _⟩ : Fin (m + 2)) else ⟨m + 1, _⟩).val = m + 1
          simp [hnot]
        rw [hlast]

theorem countFin_bij {m : Nat} (f : Fin m → Bool) (σ : Fin m → Fin m)
    (hinj : ∀ i j, σ i = σ j → i = j) (hsurj : ∀ j, ∃ i, σ i = j) :
    countFin m (fun k => f (σ k)) = countFin m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨p, hp⟩ := hsurj (Fin.last m)
    rw [countFin_succAbove p (fun k => f (σ k)), hp]
    rw [countFin, Nat.add_comm (if f (Fin.last m) then 1 else 0)]
    congr 1
    have hlt : ∀ i : Fin m, (σ (finSuccAbove p i)).val < m := by
      intro i
      have hne : σ (finSuccAbove p i) ≠ Fin.last m := fun h =>
        finSuccAbove_ne p i (hinj _ _ (h.trans hp.symm))
      have hval := (σ (finSuccAbove p i)).isLt
      have hne' : (σ (finSuccAbove p i)).val ≠ m := fun hv => hne (Fin.ext hv)
      omega
    let τ : Fin m → Fin m := fun i => ⟨(σ (finSuccAbove p i)).val, hlt i⟩
    have hτ_inj : ∀ i j, τ i = τ j → i = j := fun i j h =>
      finSuccAbove_inj p (hinj _ _ (Fin.ext (by simpa [τ] using congrArg Fin.val h)))
    have hτ_surj : ∀ j : Fin m, ∃ i : Fin m, τ i = j := by
      intro j
      obtain ⟨k, hk⟩ := hsurj j.castSucc
      have hkp : k ≠ p := fun h => by subst h; rw [hp] at hk; exact castSucc_ne_last j hk.symm
      obtain ⟨i, hi⟩ := finSuccAbove_surj_ne p k hkp
      exact ⟨i, Fin.ext (by simp [τ, hi, hk, Fin.castSucc])⟩
    have hfun : (fun i : Fin m => f (σ (finSuccAbove p i))) =
        (fun i : Fin m => f (τ i).castSucc) := by
      funext i; congr 1
    rw [hfun]
    exact ih (fun j => f j.castSucc) τ hτ_inj hτ_surj

theorem tupleType_comp_bij {m n : Nat} (f : Fin m → Fin n) (σ : Fin m → Fin m)
    (hinj : ∀ i j, σ i = σ j → i = j) (hsurj : ∀ j, ∃ i, σ i = j) :
    tupleType (fun k => f (σ k)) = tupleType f := by
  funext i
  exact countFin_bij (fun k => decide (f k = i)) σ hinj hsurj

theorem countFin_pos_exists {m : Nat} {p : Fin m → Bool} (h : countFin m p > 0) :
    ∃ k : Fin m, p k = true := by
  induction m with
  | zero => simp [countFin] at h
  | succ m ih =>
    simp only [countFin] at h
    by_cases hlast : p (Fin.last m) = true
    · exact ⟨Fin.last m, hlast⟩
    · have hfalse : p (Fin.last m) = false := by cases hb : p (Fin.last m) <;> simp_all
      rw [hfalse] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨k, hk⟩ := ih h
      exact ⟨k.castSucc, hk⟩

/-- Two tuples `f, g : Fin m → Fin n` with the same `tupleType` differ by a permutation `σ`. -/
theorem exists_bij_of_tupleType_eq : ∀ {m n : Nat} (f g : Fin m → Fin n),
    tupleType f = tupleType g →
    ∃ σ : Fin m → Fin m, (∀ i j, σ i = σ j → i = j) ∧ (∀ j, ∃ i, σ i = j) ∧
      ∀ k, f (σ k) = g k := by
  intro m
  induction m with
  | zero =>
    intro n f g _
    exact ⟨id, fun _ _ h => h, fun j => ⟨j, rfl⟩, fun k => Fin.elim0 k⟩
  | succ m ih =>
    intro n f g hEq
    -- `g (Fin.last m)` has positive count in `tupleType g = tupleType f`.
    have hpos : tupleType f (g (Fin.last m)) > 0 := by
      rw [hEq]
      unfold tupleType
      rw [countFin]
      simp
    obtain ⟨p, hp⟩ := countFin_pos_exists hpos
    have hfp : f p = g (Fin.last m) := of_decide_eq_true hp
    -- Remaining tuples `f' = f ∘ finSuccAbove p` and `g' = g ∘ castSucc` have equal `tupleType`.
    let f' : Fin m → Fin n := fun k => f (finSuccAbove p k)
    let g' : Fin m → Fin n := fun k => g k.castSucc
    have hEq' : tupleType f' = tupleType g' := by
      funext i
      have hi := congrFun hEq i
      unfold tupleType at hi ⊢
      rw [countFin_succAbove p] at hi
      rw [countFin] at hi
      rw [hfp] at hi
      by_cases hgi : g (Fin.last m) = i
      · simp only [hgi, decide_true, ↓reduceIte] at hi
        rw [Nat.add_comm 1] at hi
        exact Nat.add_right_cancel hi
      · simp only [hgi, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hi
        exact hi
    obtain ⟨τ, hτ_inj, hτ_surj, hτ_eq⟩ := ih f' g' hEq'
    let σ : Fin (m + 1) → Fin (m + 1) := fun k =>
      if h : k.val < m then finSuccAbove p (τ ⟨k.val, h⟩) else p
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [σ, hi, hj, ↓reduceDIte] at hij
        have h1 := hτ_inj _ _ (finSuccAbove_inj p hij)
        exact Fin.ext (by simpa using congrArg (fun x : Fin _ => x.val) h1)
      · simp only [σ, hi, hj, ↓reduceDIte] at hij
        exact absurd hij (finSuccAbove_ne p _)
      · simp only [σ, hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (finSuccAbove_ne p _)
      · apply Fin.ext; have := i.isLt; have := j.isLt; omega
    · intro j
      by_cases hjp : j = p
      · subst hjp
        refine ⟨Fin.last m, ?_⟩
        have hnot : ¬ ((Fin.last m).val < m) := Nat.not_lt.mpr (Nat.le_refl m)
        simp only [σ, hnot, ↓reduceDIte]
      · obtain ⟨k, hk⟩ := finSuccAbove_surj_ne p j hjp
        obtain ⟨i, hi⟩ := hτ_surj k
        refine ⟨i.castSucc, ?_⟩
        have hilt : i.castSucc.val < m := i.isLt
        simp only [σ, hilt, ↓reduceDIte]
        have : (⟨i.castSucc.val, hilt⟩ : Fin m) = i := Fin.ext rfl
        rw [this, hi, hk]
    · intro k
      by_cases hk : k.val < m
      · simp only [σ, hk, ↓reduceDIte]
        have := hτ_eq ⟨k.val, hk⟩
        simpa [f', g', Fin.castSucc] using this
      · simp only [σ, hk, ↓reduceDIte]
        have hlast : k = Fin.last m := Fin.ext (by have := k.isLt; simp only [Fin.last]; omega)
        rw [hlast, hfp]

theorem tupleType_sum {m n : Nat} (f : Fin m → Fin n) :
    finSumNat n (tupleType f) = m := by
  induction m with
  | zero =>
    have hz : ∀ k, finSumNat k (fun _ => 0) = 0 := by
      intro k; induction k with | zero => rfl | succ k ih => simp [finSumNat, ih]
    exact hz n
  | succ m ih =>
    have hstep : ∀ i : Fin n,
        tupleType f i = tupleType (fun k : Fin m => f k.castSucc) i +
          if f (Fin.last m) = i then 1 else 0 := by
      intro i
      unfold tupleType
      rw [countFin]
      by_cases h : f (Fin.last m) = i <;> simp [h]
    rw [finSumNat_congr hstep]
    -- Split `finSumNat n (a + b) = finSumNat n a + finSumNat n b`
    have hadd : ∀ (k : Nat) (a b : Fin k → Nat),
        finSumNat k (fun i => a i + b i) = finSumNat k a + finSumNat k b := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ihk =>
        intro a b; simp only [finSumNat]
        rw [ihk (fun i => a i.castSucc) (fun i => b i.castSucc)]; omega
    rw [hadd, ih]
    -- `finSumNat n (fun i => if f (Fin.last m) = i then 1 else 0) = 1`
    have hone : ∀ (k : Nat) (p : Fin k),
        finSumNat k (fun i => if p = i then 1 else 0) = 1 := by
      intro k; induction k with
      | zero => intro p; exact Fin.elim0 p
      | succ k ihk =>
        intro p; simp only [finSumNat]
        cases p using Fin.lastCases with
        | last =>
          have hz : finSumNat k (fun i => if Fin.last k = i.castSucc then 1 else 0) = 0 := by
            rw [finSumNat_congr (g := fun _ => 0) (fun i => by simp [Ne.symm (castSucc_ne_last i)])]
            clear ihk; induction k with | zero => rfl | succ k ih => simp [finSumNat, ih]
          simp [hz]
        | cast p' =>
          have hne : p'.castSucc ≠ Fin.last k := castSucc_ne_last p'
          have h1 : finSumNat k (fun i => if p'.castSucc = i.castSucc then 1 else 0) =
              finSumNat k (fun i => if p' = i then 1 else 0) := by
            apply finSumNat_congr; intro i
            by_cases h : p' = i
            · subst h; simp
            · have h' : p'.castSucc ≠ i.castSucc := fun hv => h (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hv))
              simp [h, h']
          rw [h1, ihk p']
          simp [hne]
    rw [hone n (f (Fin.last m))]

/-- Product of `c (f k)` over `k : Fin m` equals `monomEval c (tupleType f)`. -/
theorem finProd_eq_monomEval {m n : Nat} (c : Fin n → K) (f : Fin m → Fin n) :
    finProd m (fun k => c (f k)) = monomEval c (tupleType f) := by
  induction m with
  | zero =>
    unfold finProd monomEval tupleType countFin
    symm
    rw [finProd_congr (g := fun _ => 𝟙) (fun _ => kpow_zero _)]
    exact finProd_one n
  | succ m ih =>
    rw [finProd, ih (fun k => f k.castSucc)]
    unfold monomEval
    -- Multiply `∏_i (c i)^(α i)` by `c (f (Fin.last m))`
    let p := f (Fin.last m)
    have hstep : ∀ i : Fin n,
        kpow (c i) (tupleType f i) =
          kpow (c i) (tupleType (fun k : Fin m => f k.castSucc) i) *ₖ
          (if i = p then c p else 𝟙) := by
      intro i
      unfold tupleType
      rw [countFin]
      by_cases hip : i = p
      · subst hip; simp [p, kpow_succ]
      · have hne : p ≠ i := Ne.symm hip
        simp [p, hip, hne, mul_one]
    rw [finProd_congr hstep, finProd_mul]
    congr 1
    -- `∏_i (if i = p then c p else 1) = c p`
    have hprod_ite : ∀ (k : Nat) (q : Fin k) (val : K),
        finProd k (fun i => if i = q then val else 𝟙) = val := by
      intro k; induction k with
      | zero => intro q; exact Fin.elim0 q
      | succ k ihk =>
        intro q val
        rw [finProd_succAbove q]
        simp only [↓reduceIte]
        rw [finProd_congr (g := fun _ => 𝟙) (fun i => by simp [finSuccAbove_ne q i]),
            finProd_one, mul_one]
    exact (hprod_ite n p (c p)).symm

/-- Product of linear forms expands over all `n ^ m` tuples `Fin m → Fin n`:
    `∏_{k : Fin m} (∑_{i : Fin n} c i * x k i) =
     ∑_{idx : Fin (n^m)} monomEval c (tupleType f_idx) * ∏_{k : Fin m} x k (f_idx k)`. -/
theorem prod_linear_expand {n : Nat} (hn : n ≥ 1) (c : Fin n → K) :
    ∀ (m : Nat) (x : Fin m → Fin n → K),
      finProd m (fun k => finSum n (fun i => c i *ₖ x k i)) =
      finSum (n ^ m) (fun idx =>
        monomEval c (tupleType (gridDigit n hn m idx)) *ₖ
        finProd m (fun k => x k (gridDigit n hn m idx k))) := by
  intro m
  induction m with
  | zero =>
    intro x
    simp [finProd, finSum, KField.zero_add, monomEval, tupleType, countFin,
          kpow_zero, finProd_one, mul_one]
  | succ m ih =>
    intro x
    rw [finProd, ih (fun k => x k.castSucc)]
    -- Rewrite LHS as `∑_{k1 : Fin (n^m)} ∑_{k2 : Fin n} (...)`
    rw [← finSum_mul_right]
    have hL : finSum (n ^ m) (fun k1 =>
        (monomEval c (tupleType (gridDigit n hn m k1)) *ₖ
         finProd m (fun k => x k.castSucc (gridDigit n hn m k1 k))) *ₖ
        finSum n (fun i => c i *ₖ x (Fin.last m) i)) =
        finSum (n ^ m) (fun k1 => finSum n (fun k2 =>
          (monomEval c (tupleType (gridDigit n hn m k1)) *ₖ
           finProd m (fun k => x k.castSucc (gridDigit n hn m k1 k))) *ₖ
          (c k2 *ₖ x (Fin.last m) k2))) := by
      apply finSum_congr; intro k1
      rw [← finSum_mul_left]
    rw [hL]
    -- Split RHS `finSum (n ^ (m + 1))` via `finSum_mul_split (n ^ m) n`
    have hpow : n ^ (m + 1) = n ^ m * n := Nat.pow_succ n m
    have hcast : ∀ (a b : Nat) (hab : a = b) (g1 : Fin a → K) (g2 : Fin b → K),
        (∀ (i : Fin a) (j : Fin b), i.val = j.val → g1 i = g2 j) →
        finSum a g1 = finSum b g2 := by
      intro a b hab; subst hab; intro g1 g2 h; exact finSum_congr (fun i => h i i rfl)
    let F : Fin (n ^ m * n) → K := fun idx =>
      monomEval c (tupleType (gridDigit n hn (m + 1) ⟨idx.val, by rw [hpow]; exact idx.isLt⟩)) *ₖ
      finProd (m + 1) (fun k => x k (gridDigit n hn (m + 1) ⟨idx.val, by rw [hpow]; exact idx.isLt⟩ k))
    symm
    rw [hcast (n ^ (m + 1)) (n ^ m * n) hpow _ F (fun i j hij => by
      have hidx : (⟨j.val, by rw [hpow]; exact j.isLt⟩ : Fin (n ^ (m + 1))) = i := Fin.ext hij.symm
      dsimp only [F]; rw [hidx])]
    rw [finSum_mul_split (n ^ m) n F]
    apply finSum_congr; intro k1
    apply finSum_congr; intro k2
    have hk12 : k1.val * n + k2.val < n ^ (m + 1) := by
      rw [hpow]
      have := k1.isLt; have := k2.isLt
      have : (k1.val + 1) * n ≤ n ^ m * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hdiv : (k1.val * n + k2.val) / n = k1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k2.isLt, Nat.add_zero]
    have hmod : (k1.val * n + k2.val) % n = k2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k2.isLt]
    dsimp only [F]
    rw [← finProd_eq_monomEval, ← finProd_eq_monomEval]
    rw [finProd, finProd]
    have hpref : ∀ k : Fin m,
        gridDigit n hn (m + 1) ⟨k1.val * n + k2.val, hk12⟩ k.castSucc = gridDigit n hn m k1 k := by
      intro k
      have hk : k.castSucc.val < m := k.isLt
      simp only [gridDigit, hk, ↓reduceDIte]
      congr 1; exact Fin.ext hdiv
    have hlast : gridDigit n hn (m + 1) ⟨k1.val * n + k2.val, hk12⟩ (Fin.last m) = k2 := by
      have hnot : ¬ ((Fin.last m).val < m) := Nat.not_lt.mpr (Nat.le_refl m)
      simp only [gridDigit, hnot, ↓reduceDIte]
      exact Fin.ext hmod
    rw [finProd_congr (fun k => congrArg c (hpref k)),
        finProd_congr (fun k => congrArg (x k.castSucc) (hpref k)), hlast]
    -- `(A * c k2) * (B * x_last k2) = (A * B) * (c k2 * x_last k2)`
    rw [KField.mul_assoc, ← KField.mul_assoc (c k2), KField.mul_comm (c k2),
        KField.mul_assoc, ← KField.mul_assoc]

/-- Multilinear expansion of any `CommMAryAlg K m n` over all `n ^ m` basis tuples. -/
theorem commMAryAlg_expand {m n : Nat} (hn : n ≥ 1) (A : CommMAryAlg K m n)
    (x : Fin m → Fin n → K) (j : Fin n) :
    A.mul x j =
      finSum (n ^ m) (fun idx =>
        finProd m (fun k => x k (gridDigit n hn m idx k)) *ₖ
        A.mul (fun k => stdVec n (gridDigit n hn m idx k)) j) := by
  -- Expand coordinates `0, 1, ..., d - 1` by induction on `d ≤ m`.
  -- More simply: prove for `x` replaced on indices `< d` by basis tuples!
  have hvec : ∀ (u : Fin n → K),
      u = fun i => finSum n (fun p => u p *ₖ stdVec n p i) := by
    intro u; funext i
    rw [finSum_congr (g := fun p => if i = p then u p else 𝟘) (fun p => by
      by_cases h : i = p
      · subst h; simp [stdVec, mul_one]
      · simp [stdVec, h, mul_zero])]
    exact (finSum_ite_eq' i u).symm
  -- Linearity of `A.mul` in coordinate `k0` over a finite sum `∑_{p : Fin n} c p • stdVec n p`:
  have hmul_lin : ∀ (y : Fin m → Fin n → K) (k0 : Fin m) (u : Fin n → K) (j : Fin n),
      A.mul (vecUpdate y k0 u) j =
      finSum n (fun p => u p *ₖ A.mul (vecUpdate y k0 (stdVec n p)) j) := by
    intro y k0 u j
    -- Prove by induction on `r ≤ n` for partial sums `partVec r i = if i < r then u i else 0`.
    have hpart : ∀ (r : Nat) (hr : r ≤ n),
        A.mul (vecUpdate y k0 (fun i => if i.val < r then u i else 𝟘)) j =
        finSum r (fun p => u ⟨p.val, by omega⟩ *ₖ A.mul (vecUpdate y k0 (stdVec n ⟨p.val, by omega⟩)) j) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hz : (fun i : Fin n => if i.val < 0 then u i else 𝟘) = vecSmul 𝟘 (vecZero n) := by
          funext i; simp [vecSmul, vecZero, mul_zero]
        rw [hz, A.mul_smul]
        simp [vecSmul, zero_mul, finSum]
      | succ r ihr =>
        intro hr
        have hdecomp : (fun i : Fin n => if i.val < r + 1 then u i else 𝟘) =
            vecAdd (fun i : Fin n => if i.val < r then u i else 𝟘)
                   (vecSmul (u ⟨r, by omega⟩) (stdVec n ⟨r, by omega⟩)) := by
          funext i
          unfold vecAdd vecSmul stdVec
          by_cases hlt : i.val < r
          · have hlt1 : i.val < r + 1 := by omega
            have hne : i ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp [hlt, hlt1, hne, mul_zero, add_zero]
          · by_cases heq : i.val = r
            · have hlt1 : i.val < r + 1 := by omega
              have hi : i = ⟨r, by omega⟩ := Fin.ext heq
              simp only [hlt, hlt1, ↓reduceIte]
              rw [hi]
              simp only [↓reduceIte, mul_one, KField.zero_add]
            · have hnot1 : ¬ (i.val < r + 1) := by omega
              have hne : i ≠ ⟨r, by omega⟩ := fun h => heq (congrArg Fin.val h)
              simp [hlt, hnot1, hne, mul_zero, add_zero]
        rw [hdecomp, A.mul_add, A.mul_smul]
        unfold vecAdd vecSmul
        rw [ihr (by omega), finSum]
        rfl
    have hfull : (fun i : Fin n => if i.val < n then u i else 𝟘) = u := by
      funext i; simp [i.isLt]
    have h := hpart n (Nat.le_refl n)
    rw [hfull] at h
    exact h
  -- Now expand all `m` arguments by induction on `d ≤ m` (keeping coords `≥ d` as `x`, coords `< d` summed).
  have hstep : ∀ (d : Nat) (hd : d ≤ m),
      A.mul x j =
      finSum (n ^ d) (fun idx =>
        finProd d (fun k => x ⟨k.val, by omega⟩ (gridDigit n hn d idx k)) *ₖ
        A.mul (fun k => if hk : k.val < d then stdVec n (gridDigit n hn d idx ⟨k.val, hk⟩) else x k) j) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.pow_zero, finSum, finProd, KField.zero_add, KField.one_mul]
      have h0 : (fun k : Fin m => if hk : k.val < 0 then stdVec n (gridDigit n hn 0 (Fin.last 0) ⟨k.val, hk⟩) else x k) = x := by
        funext k; simp
      rw [h0]
    | succ d ihd =>
      intro hd
      rw [ihd (by omega)]
      -- Expand coordinate `k0 = ⟨d, hd⟩` inside each summand using `hmul_lin`!
      let k0 : Fin m := ⟨d, hd⟩
      have hexp1 : ∀ idx : Fin (n ^ d),
          A.mul (fun k => if hk : k.val < d then stdVec n (gridDigit n hn d idx ⟨k.val, hk⟩) else x k) j =
          finSum n (fun p => x k0 p *ₖ
            A.mul (fun k =>
              if hk : k.val < d + 1 then
                if hk' : k.val < d then stdVec n (gridDigit n hn d idx ⟨k.val, hk'⟩) else stdVec n p
              else x k) j) := by
        intro idx
        let y : Fin m → Fin n → K := fun k =>
          if hk : k.val < d then stdVec n (gridDigit n hn d idx ⟨k.val, hk⟩) else x k
        have hy : y = vecUpdate y k0 (x k0) := by
          funext k; unfold vecUpdate
          by_cases hkk : k = k0
          · subst hkk
            have hnot : ¬ (k0.val < d) := Nat.not_lt.mpr (Nat.le_refl d)
            simp [y, hnot]
          · simp [hkk]
        change A.mul y j = _
        rw [hy, hmul_lin y k0 (x k0) j]
        apply finSum_congr; intro p
        congr 2; funext k
        unfold vecUpdate y
        by_cases hkk : k = k0
        · subst hkk
          have hlt1 : k0.val < d + 1 := Nat.lt_succ_self d
          have hnot : ¬ (k0.val < d) := Nat.not_lt.mpr (Nat.le_refl d)
          simp [hlt1, hnot]
        · have hne : k.val ≠ d := fun hv => hkk (Fin.ext hv)
          by_cases hk' : k.val < d
          · have hlt1 : k.val < d + 1 := by omega
            simp [hkk, hk', hlt1]
          · have hnot1 : ¬ (k.val < d + 1) := by omega
            simp [hkk, hk', hnot1]
      rw [finSum_congr (fun idx => by rw [hexp1 idx, ← finSum_mul_left])]
      -- Match with `finSum_mul_split (n ^ d) n` on RHS!
      have hpow : n ^ (d + 1) = n ^ d * n := Nat.pow_succ n d
      have hcast : ∀ (a b : Nat) (hab : a = b) (g1 : Fin a → K) (g2 : Fin b → K),
          (∀ (i : Fin a) (j : Fin b), i.val = j.val → g1 i = g2 j) →
          finSum a g1 = finSum b g2 := by
        intro a b hab; subst hab; intro g1 g2 h; exact finSum_congr (fun i => h i i rfl)
      let F : Fin (n ^ d * n) → K := fun idx =>
        finProd (d + 1) (fun k => x ⟨k.val, by omega⟩ (gridDigit n hn (d + 1) ⟨idx.val, by rw [hpow]; exact idx.isLt⟩ k)) *ₖ
        A.mul (fun k => if hk : k.val < d + 1 then stdVec n (gridDigit n hn (d + 1) ⟨idx.val, by rw [hpow]; exact idx.isLt⟩ ⟨k.val, hk⟩) else x k) j
      symm
      rw [hcast (n ^ (d + 1)) (n ^ d * n) hpow _ F (fun i l hil => by
        have hidx : (⟨l.val, by rw [hpow]; exact l.isLt⟩ : Fin (n ^ (d + 1))) = i := Fin.ext hil.symm
        dsimp only [F]; rw [hidx])]
      rw [finSum_mul_split (n ^ d) n F]
      apply finSum_congr; intro k1
      apply finSum_congr; intro k2
      have hk12 : k1.val * n + k2.val < n ^ (d + 1) := by
        rw [hpow]
        have := k1.isLt; have := k2.isLt
        have : (k1.val + 1) * n ≤ n ^ d * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hdiv : (k1.val * n + k2.val) / n = k1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k2.isLt, Nat.add_zero]
      have hmod : (k1.val * n + k2.val) % n = k2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k2.isLt]
      dsimp only [F]
      rw [finProd, KField.mul_assoc]
      congr 1
      · apply finProd_congr; intro k
        have hk : k.castSucc.val < d := k.isLt
        simp only [gridDigit, hk, ↓reduceDIte]
        congr 2; exact Fin.ext hdiv
      · have hlast : gridDigit n hn (d + 1) ⟨k1.val * n + k2.val, hk12⟩ (Fin.last d) = k2 := by
          have hnot : ¬ ((Fin.last d).val < d) := Nat.not_lt.mpr (Nat.le_refl d)
          simp only [gridDigit, hnot, ↓reduceDIte]
          exact Fin.ext hmod
        rw [hlast]
        congr 1
        congr 2; funext k
        by_cases hk : k.val < d + 1
        · simp only [hk, ↓reduceDIte]
          by_cases hk' : k.val < d
          · simp only [gridDigit, hk', ↓reduceDIte]
            congr 2; exact Fin.ext hdiv
          · simp only [gridDigit, hk', ↓reduceDIte]
            congr 1; exact Fin.ext hmod
        · simp only [hk, ↓reduceDIte]
  have h := hstep m (Nat.le_refl m)
  rw [h]
  apply finSum_congr; intro idx
  congr 1
  congr 2; funext k; simp [k.isLt]

/-! ### Top-Level Helpers for `gridDigit` Bijection and Finite-to-Arbitrary Conversion -/

theorem gridDigit_surj {n : Nat} (hn : n ≥ 1) :
    ∀ (m : Nat) (f : Fin m → Fin n), ∃ idx : Fin (n ^ m), gridDigit n hn m idx = f := by
  intro m
  induction m with
  | zero => intro f; exact ⟨⟨0, Nat.zero_lt_one⟩, funext (fun k => Fin.elim0 k)⟩
  | succ m' ihm =>
    intro f
    obtain ⟨idx', hidx'⟩ := ihm (fun k => f k.castSucc)
    let d := f (Fin.last m')
    have hlt : idx'.val * n + d.val < n ^ (m' + 1) := by
      rw [Nat.pow_succ]
      have := idx'.isLt; have := d.isLt
      have : (idx'.val + 1) * n ≤ n ^ m' * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    refine ⟨⟨idx'.val * n + d.val, hlt⟩, ?_⟩
    funext k
    have hdiv : (idx'.val * n + d.val) / n = idx'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt d.isLt, Nat.add_zero]
    have hmod : (idx'.val * n + d.val) % n = d.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
    by_cases hk : k.val < m'
    · simp only [gridDigit, hk, ↓reduceDIte]
      have heq : (⟨(idx'.val * n + d.val) / n, by
        have h1 : idx'.val * n + d.val < n * n ^ m' := by
          rw [Nat.pow_succ] at hlt
          rw [Nat.mul_comm n (n ^ m')]
          exact hlt
        exact Nat.div_lt_of_lt_mul h1⟩ : Fin (n ^ m')) = idx' := Fin.ext hdiv
      rw [heq]; simpa [Fin.castSucc] using congrFun hidx' ⟨k.val, hk⟩
    · simp only [gridDigit, hk, ↓reduceDIte]
      have hlast : k = Fin.last m' := Fin.ext (by have := k.isLt; simp only [Fin.last]; omega)
      rw [hlast]; exact Fin.ext hmod

theorem gridDigit_inj {n : Nat} (hn : n ≥ 1) :
    ∀ (m : Nat) (a b : Fin (n ^ m)), gridDigit n hn m a = gridDigit n hn m b → a = b := by
  intro m
  induction m with
  | zero => intro a b _; apply Fin.ext; have := a.isLt; have := b.isLt; simp at *; omega
  | succ m' ihm =>
    intro a b hab
    have hmod : a.val % n = b.val % n := by
      have hlast := congrFun hab (Fin.last m')
      have hnot : ¬ ((Fin.last m').val < m') := Nat.not_lt.mpr (Nat.le_refl m')
      simp only [gridDigit, hnot, ↓reduceDIte] at hlast
      exact congrArg Fin.val hlast
    have hdiv : a.val / n = b.val / n := by
      have ha' : a.val / n < n ^ m' := by
        have h1 : a.val < n * n ^ m' := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact a.isLt
        exact Nat.div_lt_of_lt_mul h1
      have hb' : b.val / n < n ^ m' := by
        have h1 : b.val < n * n ^ m' := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact b.isLt
        exact Nat.div_lt_of_lt_mul h1
      have hpref : gridDigit n hn m' ⟨a.val / n, ha'⟩ = gridDigit n hn m' ⟨b.val / n, hb'⟩ := by
        funext k
        have hk := congrFun hab k.castSucc
        have hlt : k.castSucc.val < m' := k.isLt
        simp only [gridDigit, hlt, ↓reduceDIte] at hk
        exact hk
      exact congrArg Fin.val (ihm ⟨a.val / n, ha'⟩ ⟨b.val / n, hb'⟩ hpref)
    apply Fin.ext
    have ha_eq : n * (a.val / n) + a.val % n = a.val := Nat.div_add_mod a.val n
    have hb_eq : n * (b.val / n) + b.val % n = b.val := Nat.div_add_mod b.val n
    rw [← ha_eq, ← hb_eq, hdiv, hmod]

def allFinGo (k : Nat) : (r : Nat) → r ≤ k → List (Fin k)
  | 0, _ => []
  | r + 1, hr => ⟨r, hr⟩ :: allFinGo k r (by omega)

def allFin (k : Nat) : List (Fin k) := allFinGo k k (Nat.le_refl k)

theorem allFin_mem (k : Nat) (x : Fin k) : x ∈ allFin k := by
  suffices ∀ (r : Nat) (hr : r ≤ k), x.val < r → x ∈ allFinGo k r hr by
    exact this k (Nat.le_refl k) x.isLt
  intro r; induction r with
  | zero => intro _ hx; omega
  | succ r ihr =>
    intro hr hx; simp only [allFinGo]
    by_cases hxr : x.val = r
    · have hx' : x = ⟨r, hr⟩ := Fin.ext hxr; subst hx'; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ihr (by omega) (by omega))

theorem allFin_nodup (k : Nat) : ListNoDup (allFin k) := by
  suffices ∀ (r : Nat) (hr : r ≤ k), ListNoDup (allFinGo k r hr) ∧
      ∀ x ∈ allFinGo k r hr, x.val < r by
    exact (this k (Nat.le_refl k)).1
  intro r; induction r with
  | zero => intro _; exact ⟨trivial, fun _ h => absurd h List.not_mem_nil⟩
  | succ r ihr =>
    intro hr; obtain ⟨hnd, hlt⟩ := ihr (by omega)
    refine ⟨⟨fun hmem => ?_, hnd⟩, fun x hx => ?_⟩
    · have := hlt ⟨r, hr⟩ hmem; simp at this
    · rcases List.mem_cons.mp hx with rfl | htail
      · exact Nat.lt_succ_self r
      · have := hlt x htail; omega

theorem listSum_allFin (k : Nat) (f : Fin k → K) : listSum (allFin k) f = finSum k f := by
  suffices ∀ (r : Nat) (hr : r ≤ k),
      listSum (allFinGo k r hr) f = finSum r (fun i => f ⟨i.val, by omega⟩) by
    exact this k (Nat.le_refl k)
  intro r; induction r with
  | zero => intro _; rfl
  | succ r ihr =>
    intro hr
    simp only [allFinGo, listSum, finSum]
    rw [ihr (by omega), KField.add_comm]
    rfl

/-- Convert any finite-dimensional `FinMAryEvoAlg K m N` (`m ≥ 1`) into an `ArbMAryEvoAlg K m (Fin N)`
    preserving multiplication on `Fin N → K`. -/
theorem finMAryEvo_to_arb {m n N : Nat} (hm : m ≥ 1)
    {A : CommMAryAlg K m n} {E : FinMAryEvoAlg K m N} (emb : EmbedsAsIdeal A E) :
    ∃ E_arb : ArbMAryEvoAlg K m (Fin N), Nonempty (EmbedsIntoArb A E_arb) := by
  let mkFS : (Fin N → K) → FinSupp (Fin N) K := fun v =>
    ⟨v, allFin N, allFin_nodup N, fun r _ => allFin_mem N r⟩
  let E_arb : ArbMAryEvoAlg K m (Fin N) :=
    ⟨hm, fun r => mkFS (E.toAlg.mul (fun _ => stdVec N r))⟩
  refine ⟨E_arb, ⟨{
    toFun := fun u => mkFS (emb.toFun u)
    injective := fun u v huv => emb.injective u v (funext huv)
    map_mul := fun x s => by
      cases N with
      | zero => exact Fin.elim0 s
      | succ N' =>
        unfold ArbMAryEvoAlg.mulCoord
        simp only [mkFS, E_arb]
        rw [listSum_allFin (N' + 1), ← emb.map_mul x]
        let y : Fin m → Fin (N' + 1) → K := fun k => emb.toFun (x k)
        rw [commMAryAlg_expand (Nat.zero_lt_succ N') E.toAlg y s]
        let cIdx : Fin (N' + 1) → Fin ((N' + 1) ^ m) := fun r =>
          Classical.choose (gridDigit_surj (Nat.zero_lt_succ N') m (fun _ => r))
        have hcIdx : ∀ r, gridDigit (N' + 1) (Nat.zero_lt_succ N') m (cIdx r) = fun _ => r :=
          fun r => Classical.choose_spec (gridDigit_surj (Nat.zero_lt_succ N') m (fun _ => r))
        have hL_rew : finSum (N' + 1) (fun r => finProd m (fun k => y k r) *ₖ E.toAlg.mul (fun _ => stdVec (N' + 1) r) s) =
            finSum (N' + 1) (fun r => finSum ((N' + 1) ^ m) (fun idx =>
              if idx = cIdx r then
                finProd m (fun k => y k (gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx k)) *ₖ
                E.toAlg.mul (fun k => stdVec (N' + 1) (gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx k)) s
              else 𝟘)) := by
          apply finSum_congr; intro r
          rw [finSum_ite_eq (cIdx r), hcIdx r]
        rw [hL_rew, finSum_comm]
        apply finSum_congr; intro idx
        by_cases hconst : ∃ r : Fin (N' + 1), gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx = fun _ => r
        · obtain ⟨r0, hr0⟩ := hconst
          have hidx_eq : idx = cIdx r0 :=
            gridDigit_inj (Nat.zero_lt_succ N') m idx (cIdx r0) (hr0.trans (hcIdx r0).symm)
          rw [finSum_congr (g := fun r => if r = r0 then
              finProd m (fun k => y k (gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx k)) *ₖ
              E.toAlg.mul (fun k => stdVec (N' + 1) (gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx k)) s else 𝟘) (fun r => by
            by_cases hrr : r = r0
            · subst hrr; simp [hidx_eq]
            · have hne : idx ≠ cIdx r := fun h => hrr (by
                have h1 := congrFun (hr0.symm.trans (h ▸ hcIdx r)) ⟨0, hm⟩
                exact h1.symm)
              simp [hne, hrr])]
          exact finSum_ite_eq r0 _
        · have hne : ∃ k1 k2 : Fin m,
              gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx k1 ≠
              gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx k2 := by
            apply Classical.byContradiction; intro hno
            apply hconst
            refine ⟨gridDigit (N' + 1) (Nat.zero_lt_succ N') m idx ⟨0, hm⟩, funext fun k => ?_⟩
            apply Classical.byContradiction; intro hk
            exact hno ⟨k, ⟨0, hm⟩, hk⟩
          have hz := congrFun (E.is_evolution _ hne) s
          rw [hz, vecZero, mul_zero]
          rw [finSum_congr (g := fun _ => 𝟘) (fun r => by
            have hne' : idx ≠ cIdx r := fun h => hconst ⟨r, h ▸ hcIdx r⟩
            simp [hne'])]
          exact finSum_zero (N' + 1)
  }⟩⟩

/-! ## Section 5: Main Theorems -/

/-- **Theorem 1 (Universal Ideal Embedding for `|K| ≥ m`)**:
    Over ANY field `K` (of arbitrary characteristic) with `|K| ≥ m` (`m ≥ 1`, `n ≥ 1`),
    every `n`-dimensional commutative `m`-ary `K`-algebra `A` embeds as an ideal into
    a finite-dimensional `m`-ary evolution `K`-algebra `E` of dimension
    `N = natChoose (n + m - 1) m`, with `E^{[m]} ⊆ ι(A)`. -/
theorem mary_ideal_embedding {m n : Nat} (hm : m ≥ 1) (hn : n ≥ 1)
    (hK : HasAtLeast K m) (A : CommMAryAlg K m n) :
    ∃ E : FinMAryEvoAlg K m (natChoose (n + m - 1) m), Nonempty (EmbedsAsIdeal A E) := by
  let L := multiIdxList n m
  have hlen : L.length = natChoose (n + m - 1) m := multiIdxList_length n m hn
  obtain ⟨pts0, dual0, hdual0⟩ := monomial_dual_basis (K := K) hm hn hK
  -- Transport indices along `hlen : L.length = N`
  let N := natChoose (n + m - 1) m
  let toL : Fin N → Fin L.length := fun r => ⟨r.val, by omega⟩
  let fromL : Fin L.length → Fin N := fun r => ⟨r.val, by omega⟩
  let pts : Fin N → Fin n → K := fun r => pts0 (toL r)
  let dual : Fin N → Fin N → K := fun a r => dual0 (toL a) (toL r)
  have hdual : ∀ a b : Fin N,
      finSum N (fun r => dual a r *ₖ monomEval (pts r) L[toL b]) = if a = b then 𝟙 else 𝟘 := by
    intro a b
    have hcast : ∀ (x y : Nat) (hxy : x = y) (g1 : Fin x → K) (g2 : Fin y → K),
        (∀ (i : Fin x) (j : Fin y), i.val = j.val → g1 i = g2 j) →
        finSum x g1 = finSum y g2 := by
      intro x y hxy; subst hxy; intro g1 g2 h; exact finSum_congr (fun i => h i i rfl)
    have h1 := hdual0 (toL a) (toL b)
    rw [hcast N L.length hlen.symm
      (fun r => dual a r *ₖ monomEval (pts r) L[toL b])
      (fun r => dual0 (toL a) r *ₖ monomEval (pts0 r) L[toL b])
      (fun i j hij => by
        have : toL i = j := Fin.ext hij
        simp only [dual, pts, this])]
    rw [h1]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : toL a ≠ toL b := fun h => hab (Fin.ext (by simpa [toL] using congrArg Fin.val h))
      simp [hab, hne]
  have hex_tuple : ∀ (α : Fin n → Nat), finSumNat n α = m →
      ∃ f : Fin m → Fin n, tupleType f = α := by
    intro α hsum
    clear hdual dual pts fromL toL N hdual0 dual0 pts0 hlen L A hK hm
    induction m generalizing α with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      funext i
      have hle := finSumNat_le_of_mem α i
      have : α i = 0 := by omega
      rw [this]; rfl
    | succ m' ihm =>
      have hexp : ∃ p : Fin n, α p ≥ 1 := by
        apply Classical.byContradiction; intro hno
        have hall0 : ∀ p : Fin n, α p = 0 := fun p =>
          Classical.byContradiction fun hne => hno ⟨p, by omega⟩
        have hz : finSumNat n α = 0 := by
          rw [finSumNat_congr (g := fun _ => 0) hall0]
          clear hn ihm hsum hno hall0 α; induction n with | zero => rfl | succ k ih => simp [finSumNat, ih]
        omega
      obtain ⟨p, hp⟩ := hexp
      let α' : Fin n → Nat := fun i => if i = p then α i - 1 else α i
      have hsum' : finSumNat n α' = m' := by
        have hstep : ∀ i : Fin n, α i = α' i + if i = p then 1 else 0 := by
          intro i; simp only [α']
          by_cases hip : i = p
          · subst hip; simp; omega
          · simp [hip]
        have hadd : ∀ (k : Nat) (a b : Fin k → Nat),
            finSumNat k (fun i => a i + b i) = finSumNat k a + finSumNat k b := by
          intro k; induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
            intro a b; simp only [finSumNat]
            rw [ihk (fun i => a i.castSucc) (fun i => b i.castSucc)]; omega
        have hone : ∀ (k : Nat) (q : Fin k),
            finSumNat k (fun i => if i = q then 1 else 0) = 1 := by
          intro k; induction k with
          | zero => intro q; exact Fin.elim0 q
          | succ k ihk =>
            intro q; simp only [finSumNat]
            cases q using Fin.lastCases with
            | last =>
              have hz : finSumNat k (fun i => if i.castSucc = Fin.last k then 1 else 0) = 0 := by
                rw [finSumNat_congr (g := fun _ => 0) (fun i => by simp [castSucc_ne_last i])]
                clear ihk; induction k with | zero => rfl | succ k ih => simp [finSumNat, ih]
              simp [hz]
            | cast q' =>
              have hne : Fin.last k ≠ q'.castSucc := Ne.symm (castSucc_ne_last q')
              have h1 : finSumNat k (fun i => if i.castSucc = q'.castSucc then 1 else 0) =
                  finSumNat k (fun i => if i = q' then 1 else 0) := by
                apply finSumNat_congr; intro i
                by_cases h : i = q'
                · subst h; simp
                · have h' : i.castSucc ≠ q'.castSucc := fun hv => h (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hv))
                  simp [h, h']
              rw [h1, ihk q']; simp [hne]
        rw [finSumNat_congr hstep, hadd, hone n p] at hsum
        omega
      obtain ⟨f', hf'⟩ := ihm α' hsum'
      let f : Fin (m' + 1) → Fin n := fun k =>
        if hk : k.val < m' then f' ⟨k.val, hk⟩ else p
      refine ⟨f, ?_⟩
      funext i
      unfold tupleType
      rw [countFin]
      have hpref : countFin m' (fun k => decide (f k.castSucc = i)) = α' i := by
        rw [← hf']; unfold tupleType
        apply countFin_congr; intro k
        simp [f, Fin.castSucc, k.isLt]
      have hlast : f (Fin.last m') = p := by
        simp [f]
      rw [hpref, hlast]
      simp only [α']
      by_cases hip : i = p
      · subst hip; simp; omega
      · have hne : p ≠ i := Ne.symm hip
        simp [hip, hne]
  let repTuple : Fin N → Fin m → Fin n := fun a =>
    Classical.choose (hex_tuple L[toL a] (multiIdxList_sum n m L[toL a] (List.getElem_mem (toL a).isLt)))
  have hrepTuple : ∀ a : Fin N, tupleType (repTuple a) = L[toL a] := fun a =>
    Classical.choose_spec (hex_tuple L[toL a] (multiIdxList_sum n m L[toL a] (List.getElem_mem (toL a).isLt)))
  let repVal : Fin N → Fin n → K := fun a => A.mul (fun k => stdVec n (repTuple a k))
  -- For ANY tuple `f : Fin m → Fin n`, if `tupleType f = L[toL b]`, then `A.mul (stdVec ∘ f) = repVal b`!
  have hmul_eq_rep : ∀ (f : Fin m → Fin n) (b : Fin N),
      tupleType f = L[toL b] → A.mul (fun k => stdVec n (f k)) = repVal b := by
    intro f b htb
    have hEq : tupleType (repTuple b) = tupleType f := (hrepTuple b).trans htb.symm
    obtain ⟨σ, hinj, hsurj, hσ⟩ := exists_bij_of_tupleType_eq (repTuple b) f hEq
    have h1 := A.mul_comm (fun k => stdVec n (repTuple b k)) σ hinj hsurj
    have h2 : (fun k => stdVec (K := K) n (repTuple b (σ k))) = (fun k => stdVec (K := K) n (f k)) := by
      funext k; rw [hσ k]
    rw [h2] at h1
    exact h1
  -- Define linear embedding `ι : (Fin n → K) → (Fin N → K)` by `ι u r = ∑_i pts r i * u i`.
  let ι : (Fin n → K) → (Fin N → K) := fun u r => finSum n (fun i => pts r i *ₖ u i)
  -- Define structure vectors `w : Fin N → Fin N → K` by `w r = ι (∑_a dual a r • repVal a)`.
  let preW : Fin N → Fin n → K := fun r j => finSum N (fun a => dual a r *ₖ repVal a j)
  let w : Fin N → Fin N → K := fun r => ι (preW r)
  let E : FinMAryEvoAlg K m N := mkFinMAryEvoAlg w
  refine ⟨E, ⟨{
    toFun := ι
    map_add := fun u v => by
      funext r; simp only [ι, vecAdd]
      rw [finSum_congr (fun i => KField.left_distrib (pts r i) (u i) (v i)), finSum_add]
    map_smul := fun c u => by
      funext r; simp only [ι, vecSmul]
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rw [← KField.mul_assoc, KField.mul_comm (pts r i) c, KField.mul_assoc]
    injective := fun u v huv => by
      -- Since `ι u = ι v`, `ι (u - v) = 0`, so `(u i - v i)^m = 0`, hence `u i = v i`!
      funext i
      let diff : Fin n → K := fun j => u j -ₖ v j
      have hι0 : ∀ r : Fin N, ι diff r = 𝟘 := by
        intro r
        have hr := congrFun huv r
        simp only [ι, diff, ksub]
        rw [finSum_congr (fun j => KField.left_distrib (pts r j) (u j) (-ₖ(v j))),
            finSum_add, finSum_congr (fun j => mul_neg (pts r j) (v j)), finSum_neg]
        change ι u r +ₖ -ₖ(ι v r) = 𝟘
        rw [hr, KField.add_neg]
      -- Find index `a_i : Fin N` for the pure power multi-index `α_i = m * e_i`.
      let αi : Fin n → Nat := fun j => if j = i then m else 0
      have hsum_αi : finSumNat n αi = m := by
        have hsum_ite : ∀ (k : Nat) (q : Fin k) (val : Nat),
            finSumNat k (fun j => if j = q then val else 0) = val := by
          intro k; induction k with
          | zero => intro q; exact Fin.elim0 q
          | succ k ihk =>
            intro q val; simp only [finSumNat]
            cases q using Fin.lastCases with
            | last =>
              have hz : finSumNat k (fun j => if j.castSucc = Fin.last k then val else 0) = 0 := by
                rw [finSumNat_congr (g := fun _ => 0) (fun j => by simp [castSucc_ne_last j])]
                clear ihk; induction k with | zero => rfl | succ k ih => simp [finSumNat, ih]
              simp [hz]
            | cast q' =>
              have hne : Fin.last k ≠ q'.castSucc := Ne.symm (castSucc_ne_last q')
              have h1 : finSumNat k (fun j => if j.castSucc = q'.castSucc then val else 0) =
                  finSumNat k (fun j => if j = q' then val else 0) := by
                apply finSumNat_congr; intro j
                by_cases h : j = q'
                · subst h; simp
                · have h' : j.castSucc ≠ q'.castSucc := fun hv => h (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hv))
                  simp [h, h']
              rw [h1, ihk q']; simp [hne]
        exact hsum_ite n i m
      have hmem := multiIdxList_complete n m αi hsum_αi
      obtain ⟨idxL, hidxL⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨hidxLt, hidxEq⟩ := hidxL
      let ai : Fin N := fromL ⟨idxL, hidxLt⟩
      have hai : L[toL ai] = αi := by
        change L[idxL] = αi
        exact hidxEq
      -- Compute `0 = ∑_r dual ai r * (ι diff r)^m = (diff i)^m`!
      have hpow0 : finSum N (fun r => dual ai r *ₖ kpow (ι diff r) m) = 𝟘 := by
        rw [finSum_congr (g := fun _ => 𝟘) (fun r => by rw [hι0 r, zero_kpow hm, mul_zero])]
        exact finSum_zero N
      have hpow_expand : finSum N (fun r => dual ai r *ₖ kpow (ι diff r) m) = kpow (diff i) m := by
        have hprod : ∀ r : Fin N,
            kpow (ι diff r) m =
            finSum (n ^ m) (fun idx =>
              monomEval (pts r) (tupleType (gridDigit n hn m idx)) *ₖ
              finProd m (fun k => diff (gridDigit n hn m idx k))) := by
          intro r
          rw [← finProd_const m (ι diff r)]
          exact prod_linear_expand hn (pts r) m (fun _ => diff)
        rw [finSum_congr (fun r => by rw [hprod r, ← finSum_mul_left])]
        rw [finSum_comm]
        -- For each `idx : Fin (n^m)`, find `b_idx : Fin N` with `L[toL b_idx] = tupleType (gridDigit n hn m idx)`.
        have hinner : ∀ idx : Fin (n ^ m),
            finSum N (fun r => dual ai r *ₖ (monomEval (pts r) (tupleType (gridDigit n hn m idx)) *ₖ
              finProd m (fun k => diff (gridDigit n hn m idx k)))) =
            if gridDigit n hn m idx = (fun _ => i) then kpow (diff i) m else 𝟘 := by
          intro idx
          rw [finSum_congr (fun r => (KField.mul_assoc (dual ai r) _ _).symm), finSum_mul_right]
          have hmem_b := multiIdxList_complete n m (tupleType (gridDigit n hn m idx)) (tupleType_sum _)
          obtain ⟨jL, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hmem_b
          let bi : Fin N := fromL ⟨jL, hjLt⟩
          have hbi : L[toL bi] = tupleType (gridDigit n hn m idx) := hjEq
          rw [← hbi, hdual ai bi]
          by_cases hconst : gridDigit n hn m idx = (fun _ => i)
          · have haeq : ai = bi := by
              have hL_eq : L[toL ai] = L[toL bi] := by
                rw [hai, hbi, hconst]
                funext j
                unfold αi tupleType
                by_cases hji : j = i
                · subst hji
                  have hall : ∀ k : Fin m, decide (j = j) = true := fun _ => by simp
                  rw [countFin_congr hall]
                  have hct : ∀ d, countFin d (fun _ => true) = d := by
                    intro d; induction d with | zero => rfl | succ d ih => simp [countFin, ih]
                  simp [hct m]
                · have hne : i ≠ j := Ne.symm hji
                  have hnone : ∀ k : Fin m, decide (i = j) = false := fun _ => by simp [hne]
                  rw [countFin_congr hnone]
                  have hcf : ∀ d, countFin d (fun _ => false) = 0 := by
                    intro d; induction d with | zero => rfl | succ d ih => simp [countFin, ih]
                  simp [hji, hcf m]
              have h1 := listNoDup_get_inj (multiIdxList_nodup n m) (toL ai) (toL bi) hL_eq
              exact Fin.ext (by simpa [toL] using congrArg Fin.val h1)
            rw [kIfPos haeq, kIfPos hconst, KField.one_mul, hconst, finProd_const]
          · have hane : ai ≠ bi := by
              intro h
              have hEqL : L[toL ai] = L[toL bi] := congrArg (fun x : Fin N => L[toL x]) h
              have ht_eq : tupleType (gridDigit n hn m idx) = αi :=
                hbi.symm.trans (hEqL.symm.trans hai)
              apply hconst; funext k
              apply Classical.byContradiction; intro hne
              have hpos : tupleType (gridDigit n hn m idx) (gridDigit n hn m idx k) > 0 := by
                unfold tupleType
                cases m with
                | zero => exact Fin.elim0 k
                | succ m' =>
                  rw [countFin_succAbove k]
                  simp only [decide_true, ↓reduceIte]
                  omega
              rw [ht_eq] at hpos
              simp [αi, hne] at hpos
            rw [kIfNeg hane, kIfNeg hconst, zero_mul]
        rw [finSum_congr hinner]
        obtain ⟨idx0, hidx0⟩ := gridDigit_surj hn m (fun _ => i)
        rw [finSum_congr (g := fun idx => if idx = idx0 then kpow (diff i) m else 𝟘) (fun idx => by
          by_cases h : idx = idx0
          · subst h; rw [kIfPos hidx0, kIfPos rfl]
          · have hne : gridDigit n hn m idx ≠ fun _ => i := fun hEq =>
              h (gridDigit_inj hn m idx idx0 (hEq.trans hidx0.symm))
            rw [kIfNeg hne, kIfNeg h])]
        exact finSum_ite_eq idx0 (fun _ => kpow (diff i) m)
      rw [hpow_expand] at hpow0
      exact sub_eq_zero (kpow_eq_zero hpow0)
    map_mul := fun x => by
      funext s
      show finSum N (fun r => finProd m (fun k => ι (x k) r) *ₖ ι (preW r) s) = ι (A.mul x) s
      -- Pull `ι _ s = ∑_j pts s j * _` outside!
      have h1 : finSum N (fun r => finProd m (fun k => ι (x k) r) *ₖ ι (preW r) s) =
          finSum n (fun j => pts s j *ₖ
            finSum N (fun r => finProd m (fun k => ι (x k) r) *ₖ preW r j)) := by
        simp only [ι]
        rw [finSum_congr (fun r => (finSum_mul_left _ _).symm), finSum_comm]
        apply finSum_congr; intro j
        rw [← finSum_mul_left]
        apply finSum_congr; intro r
        rw [← KField.mul_assoc, KField.mul_comm (finProd _ _) (pts s j), KField.mul_assoc]
      rw [h1]
      simp only [ι]
      apply finSum_congr; intro j
      congr 1
      -- Prove `∑_r (∏_k ι (x k) r) * preW r j = A.mul x j`!
      rw [finSum_congr (g := fun r =>
          finSum (n ^ m) (fun idx =>
            (monomEval (pts r) (tupleType (gridDigit n hn m idx)) *ₖ
             finProd m (fun k => x k (gridDigit n hn m idx k))) *ₖ preW r j)) (fun r => by
        rw [prod_linear_expand hn (pts r) m x, ← finSum_mul_right])]
      rw [finSum_comm]
      rw [commMAryAlg_expand hn A x j]
      apply finSum_congr; intro idx
      -- For each `idx`, compute `∑_r (monomEval (pts r) (tupleType f) * ∏_k x k (f k)) * (∑_a dual a r * repVal a j)`
      have hmem_b := multiIdxList_complete n m (tupleType (gridDigit n hn m idx)) (tupleType_sum _)
      obtain ⟨jL, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hmem_b
      let bi : Fin N := fromL ⟨jL, hjLt⟩
      have hbi : L[toL bi] = tupleType (gridDigit n hn m idx) := hjEq
      have hrearr : finSum N (fun r =>
          (monomEval (pts r) (tupleType (gridDigit n hn m idx)) *ₖ
           finProd m (fun k => x k (gridDigit n hn m idx k))) *ₖ
          finSum N (fun a => dual a r *ₖ repVal a j)) =
          finProd m (fun k => x k (gridDigit n hn m idx k)) *ₖ
          finSum N (fun a =>
            finSum N (fun r => dual a r *ₖ monomEval (pts r) L[toL bi]) *ₖ repVal a j) := by
        rw [← hbi]
        rw [finSum_congr (fun r => (finSum_mul_left _ _).symm), finSum_comm]
        rw [← finSum_mul_left]
        apply finSum_congr; intro a
        rw [← finSum_mul_right, ← finSum_mul_left]
        apply finSum_congr; intro r
        let M := monomEval (pts r) L[toL bi]
        let P := finProd m (fun k => x k (gridDigit n hn m idx k))
        let D := dual a r
        let R := repVal a j
        change (M *ₖ P) *ₖ (D *ₖ R) = P *ₖ ((D *ₖ M) *ₖ R)
        calc (M *ₖ P) *ₖ (D *ₖ R)
            = (P *ₖ M) *ₖ (D *ₖ R) := by rw [KField.mul_comm M P]
          _ = P *ₖ (M *ₖ (D *ₖ R)) := KField.mul_assoc P M (D *ₖ R)
          _ = P *ₖ ((M *ₖ D) *ₖ R) := by rw [← KField.mul_assoc M D R]
          _ = P *ₖ ((D *ₖ M) *ₖ R) := by rw [KField.mul_comm M D]
      rw [hrearr]
      congr 1
      rw [finSum_congr (fun a => by rw [hdual a bi])]
      rw [finSum_congr (g := fun a => if a = bi then repVal a j else 𝟘) (fun a => by
        by_cases h : a = bi
        · rw [kIfPos h, kIfPos h, KField.one_mul]
        · rw [kIfNeg h, kIfNeg h, zero_mul])]
      rw [finSum_ite_eq bi (fun a => repVal a j)]
      exact (congrFun (hmul_eq_rep (gridDigit n hn m idx) bi hbi.symm) j).symm
    ideal_range := fun y => by
      -- `E.mul y = ∑_r (∏_k y k r) • ι (preW r) = ι (∑_r (∏_k y k r) • preW r)`!
      refine ⟨fun j => finSum N (fun r => finProd m (fun k => y k r) *ₖ preW r j), ?_⟩
      funext s
      show finSum N (fun r => finProd m (fun k => y k r) *ₖ ι (preW r) s) =
        ι (fun j => finSum N (fun r => finProd m (fun k => y k r) *ₖ preW r j)) s
      simp only [ι]
      rw [finSum_congr (fun r => (finSum_mul_left _ _).symm), finSum_comm]
      apply finSum_congr; intro j
      rw [← finSum_mul_left]
      apply finSum_congr; intro r
      rw [← KField.mul_assoc, KField.mul_comm (finProd _ _) (pts s j), KField.mul_assoc]
  }⟩⟩

/-- **Corollary (Binary Embedding over ALL Fields, Including Characteristic 2)**:
    Every `n`-dimensional commutative algebra (`m = 2`, `n ≥ 1`) over ANY field `K`
    embeds as an ideal into a finite-dimensional evolution algebra of dimension
    `natChoose (n + 1) 2 = n(n+1)/2`. -/
theorem binary_ideal_embedding_all_fields {n : Nat} (hn : n ≥ 1) (A : CommMAryAlg K 2 n) :
    ∃ E : FinMAryEvoAlg K 2 (natChoose (n + 1) 2), Nonempty (EmbedsAsIdeal A E) :=
  mary_ideal_embedding (K := K) (by omega) hn (hasAtLeast_two K) A

/-! ### Sharp Cardinality Obstruction when `|K| < m` -/

/-- Tuple with `q` copies of `u` followed by `m - q` copies of `v`. -/
def qCopies {α : Type w} (m q : Nat) (u v : α) : Fin m → α :=
  fun k => if k.val < q then u else v

/-- Tuple with `1` copy of `u` followed by `m - 1` copies of `v`. -/
def oneCopy {α : Type w} (m : Nat) (u v : α) : Fin m → α :=
  fun k => if k.val = 0 then u else v

theorem finProd_qCopies {m q : Nat} (hqm : q ≤ m) (a b : K) :
    finProd m (fun k => if k.val < q then a else b) = kpow a q *ₖ kpow b (m - q) := by
  induction m with
  | zero =>
    have hq0 : q = 0 := by omega
    subst hq0; simp [finProd, kpow_zero, mul_one]
  | succ m ih =>
    rw [finProd]
    by_cases hlt : m < q
    · have hqm' : q = m + 1 := by omega
      subst hqm'
      have h1 : (Fin.last m).val < m + 1 := Nat.lt_succ_self m
      rw [kIfPos h1]
      have h2 : finProd m (fun i => if i.castSucc.val < m + 1 then a else b) = kpow a m := by
        rw [finProd_congr (g := fun _ => a) (fun i => kIfPos (by simp [Fin.castSucc]; omega))]
        exact finProd_const m a
      rw [h2, Nat.sub_self, kpow_zero, mul_one, kpow_succ]
    · have hqm' : q ≤ m := by omega
      have hnot : ¬ ((Fin.last m).val < q) := by simp only [Fin.last]; omega
      rw [kIfNeg hnot]
      have h2 : finProd m (fun i => if i.castSucc.val < q then a else b) =
          finProd m (fun i => if i.val < q then a else b) := rfl
      rw [h2, ih hqm', KField.mul_assoc]
      have hsub : m + 1 - q = (m - q) + 1 := by omega
      rw [hsub, kpow_succ]

theorem finProd_oneCopy {m : Nat} (hm : m ≥ 1) (a b : K) :
    finProd m (fun k => if k.val = 0 then a else b) = a *ₖ kpow b (m - 1) := by
  have h : (fun k : Fin m => if k.val = 0 then a else b) =
      (fun k : Fin m => if k.val < 1 then a else b) := by
    funext k
    by_cases h0 : k.val = 0
    · simp [h0]
    · have h1 : ¬ (k.val < 1) := by omega
      simp [h0, h1]
  rw [h, finProd_qCopies hm a b, kpow_one]

/-- **Theorem 2 (Universal Identity of `m`-ary Evolution Algebras over `|K| = q < m`)**:
    Over a finite field `K` of cardinality `q < m`, EVERY `m`-ary evolution algebra `E`
    (of arbitrary finite or infinite dimension) satisfies
    `μ_E(x, ..., x [q times], y, ..., y [m-q times]) = μ_E(x, y, ..., y [m-1 times])`
    for all `x, y ∈ E`. -/
theorem mary_evo_universal_identity {q m : Nat} {R : Type v}
    (hq : HasCard K q) (hqm : q < m) (E : ArbMAryEvoAlg K m R)
    (x y : FinSupp R K) (s : R) :
    E.mulCoord (qCopies m q x y) s = E.mulCoord (oneCopy m x y) s := by
  have hq2 : q ≥ 2 := hasCard_ge_two hq
  unfold ArbMAryEvoAlg.mulCoord
  have h0q : (qCopies m q x y) ⟨0, E.hm⟩ = x := by
    unfold qCopies
    have hlt : (⟨0, E.hm⟩ : Fin m).val < q := by show 0 < q; omega
    simp [hlt]
  have h01 : (oneCopy m x y) ⟨0, E.hm⟩ = x := by
    unfold oneCopy; simp
  rw [h0q, h01]
  apply listSum_congr; intro r _
  congr 1
  have hL : finProd m (fun k => (qCopies m q x y k).coeff r) =
      kpow (x.coeff r) q *ₖ kpow (y.coeff r) (m - q) := by
    rw [finProd_congr (g := fun k => if k.val < q then x.coeff r else y.coeff r) (fun k => by
      unfold qCopies; by_cases h : k.val < q <;> simp [h])]
    exact finProd_qCopies (by omega) (x.coeff r) (y.coeff r)
  have hR : finProd m (fun k => (oneCopy m x y k).coeff r) =
      x.coeff r *ₖ kpow (y.coeff r) (m - 1) := by
    rw [finProd_congr (g := fun k => if k.val = 0 then x.coeff r else y.coeff r) (fun k => by
      unfold oneCopy; by_cases h : k.val = 0 <;> simp [h])]
    exact finProd_oneCopy E.hm (x.coeff r) (y.coeff r)
  rw [hL, hR]
  exact field_pow_obstruction hq hqm (x.coeff r) (y.coeff r)

/-- Explicit `n`-dimensional (`n ≥ 2`) commutative `m`-ary `K`-algebra violating the
    `q`-copy vs `1`-copy identity when `2 ≤ q < m`. -/
noncomputable def counterexampleAlg (m q n : Nat) (hn : n ≥ 2) : CommMAryAlg K m n where
  mul := fun x j =>
    if j.val = 0 then
      let target : Fin n → Nat := fun i => if i.val = 0 then q else if i.val = 1 then m - q else 0
      finSum (n ^ m) (fun idx =>
        if tupleType (gridDigit n (by omega) m idx) = target then
          finProd m (fun k => x k (gridDigit n (by omega) m idx k))
        else 𝟘)
    else 𝟘
  mul_add := fun x k u v => by
    funext j; unfold vecAdd
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      rw [← finSum_add]
      apply finSum_congr; intro idx
      by_cases ht : tupleType (gridDigit n (by omega) m idx) =
          (fun i : Fin n => if i.val = 0 then q else if i.val = 1 then m - q else 0)
      · rw [kIfPos ht, kIfPos ht, kIfPos ht]
        cases m with
        | zero => exact Fin.elim0 k
        | succ m' =>
          rw [finProd_succAbove k, finProd_succAbove k, finProd_succAbove k]
          simp only [vecUpdate, ↓reduceIte]
          rw [right_distrib]
          congr 1
          · congr 1; apply finProd_congr; intro i; simp [finSuccAbove_ne k i]
          · congr 1; apply finProd_congr; intro i; simp [finSuccAbove_ne k i]
      · rw [kIfNeg ht, kIfNeg ht, kIfNeg ht, add_zero]
    · simp only [hj, ↓reduceIte, add_zero]
  mul_smul := fun x k c u => by
    funext j; unfold vecSmul
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      rw [← finSum_mul_left]
      apply finSum_congr; intro idx
      by_cases ht : tupleType (gridDigit n (by omega) m idx) =
          (fun i : Fin n => if i.val = 0 then q else if i.val = 1 then m - q else 0)
      · rw [kIfPos ht, kIfPos ht]
        cases m with
        | zero => exact Fin.elim0 k
        | succ m' =>
          rw [finProd_succAbove k, finProd_succAbove k]
          simp only [vecUpdate, ↓reduceIte, KField.mul_assoc]
          congr 2; apply finProd_congr; intro i; simp [finSuccAbove_ne k i]
      · rw [kIfNeg ht, kIfNeg ht, mul_zero]
    · simp only [hj, ↓reduceIte, mul_zero]
  mul_comm := fun x σ hinj hsurj => by
    funext j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      have hn1 : n ≥ 1 := by omega
      let σinv : Fin m → Fin m := fun k => Classical.choose (hsurj k)
      have hσinv_r : ∀ k, σ (σinv k) = k := fun k => Classical.choose_spec (hsurj k)
      have hσinv_l : ∀ k, σinv (σ k) = k := fun k => hinj _ _ (hσinv_r (σ k))
      let π : Fin (n ^ m) → Fin (n ^ m) := fun idx =>
        Classical.choose (gridDigit_surj hn1 m (fun k => gridDigit n hn1 m idx (σinv k)))
      have hπ : ∀ idx, gridDigit n hn1 m (π idx) = fun k => gridDigit n hn1 m idx (σinv k) :=
        fun idx => Classical.choose_spec (gridDigit_surj hn1 m _)
      have hπ_inj : ∀ a b, π a = π b → a = b := by
        intro a b hab
        apply gridDigit_inj hn1 m; funext k
        have h1 := congrFun (hπ a) (σ k)
        have h2 := congrFun (hπ b) (σ k)
        rw [hab] at h1
        rw [hσinv_l] at h1 h2
        exact h1.symm.trans h2
      have hπ_surj : ∀ b, ∃ a, π a = b := by
        intro b
        obtain ⟨a, ha⟩ := gridDigit_surj hn1 m (fun k => gridDigit n hn1 m b (σ k))
        refine ⟨a, gridDigit_inj hn1 m _ _ ?_⟩
        funext k
        have h1 := congrFun (hπ a) k
        rw [h1, ha]
        dsimp only
        rw [hσinv_r]
      symm
      rw [← finSum_bij _ π hπ_inj hπ_surj]
      apply finSum_congr; intro idx
      have htype : tupleType (gridDigit n hn1 m (π idx)) = tupleType (gridDigit n hn1 m idx) := by
        rw [hπ idx]
        exact tupleType_comp_bij _ σinv
          (fun i j h => by rw [← hσinv_r i, ← hσinv_r j, h])
          (fun j => ⟨σ j, hσinv_l j⟩)
      rw [htype]
      congr 1
      rw [hπ idx]
      symm
      exact finProd_bij (fun k => x k (gridDigit n hn1 m idx (σinv k))) σ hinj hsurj |> fun h => by
        simpa [hσinv_l] using h
    · simp only [hj, ↓reduceIte]

/-- **Theorem 3 (Sharp Non-Embeddability when `|K| = q < m`, `n ≥ 2`)**:
    Over a finite field `K` of cardinality `q < m` and for any dimension `n ≥ 2`,
    `counterexampleAlg m q n hn` does NOT embed into ANY `m`-ary evolution `K`-algebra
    (of arbitrary finite or infinite dimension). -/
theorem mary_nonembeddable_counterexample {q m n : Nat}
    (hq : HasCard K q) (hqm : q < m) (hn : n ≥ 2) :
    ∀ (R : Type v) (E : ArbMAryEvoAlg K m R),
      ¬ Nonempty (EmbedsIntoArb (counterexampleAlg (K := K) m q n hn) E) := by
  intro R E ⟨emb⟩
  have hq2 : q ≥ 2 := hasCard_ge_two hq
  have hn1 : n ≥ 1 := by omega
  let e0 : Fin n → K := stdVec n ⟨0, by omega⟩
  let e1 : Fin n → K := stdVec n ⟨1, by omega⟩
  let A := counterexampleAlg (K := K) m q n hn
  have hEq : A.mul (qCopies m q e0 e1) = A.mul (oneCopy m e0 e1) := by
    apply emb.injective
    intro s
    rw [← emb.map_mul (qCopies m q e0 e1) s, ← emb.map_mul (oneCopy m e0 e1) s]
    have h1 : (fun k => emb.toFun (qCopies m q e0 e1 k)) = qCopies m q (emb.toFun e0) (emb.toFun e1) := by
      funext k; unfold qCopies; by_cases h : k.val < q <;> simp [h]
    have h2 : (fun k => emb.toFun (oneCopy m e0 e1 k)) = oneCopy m (emb.toFun e0) (emb.toFun e1) := by
      funext k; unfold oneCopy; by_cases h : k.val = 0 <;> simp [h]
    rw [h1, h2]
    exact mary_evo_universal_identity hq hqm E (emb.toFun e0) (emb.toFun e1) s
  have h0 := congrFun hEq ⟨0, by omega⟩
  let target : Fin n → Nat := fun i => if i.val = 0 then q else if i.val = 1 then m - q else 0
  -- Compute LHS = 1
  have hLHS : A.mul (qCopies m q e0 e1) ⟨0, by omega⟩ = 𝟙 := by
    change (if (⟨0, by omega⟩ : Fin n).val = 0 then _ else 𝟘) = 𝟙
    simp only [↓reduceIte]
    let f0 : Fin m → Fin n := fun k => if k.val < q then ⟨0, by omega⟩ else ⟨1, by omega⟩
    obtain ⟨idx0, hidx0⟩ := gridDigit_surj hn1 m f0
    have hf0_type : tupleType f0 = target := by
      funext i
      unfold tupleType target f0
      have hcnt_lt : ∀ (d : Nat), countFin d (fun k => decide (k.val < q)) = if d ≤ q then d else q := by
        intro d; induction d with
        | zero => simp [countFin]
        | succ d ihd =>
          rw [countFin]
          have hpref : countFin d (fun k : Fin d => decide (k.castSucc.val < q)) = if d ≤ q then d else q := ihd
          rw [hpref]
          by_cases h1 : d < q
          · have h2 : d ≤ q := by omega
            have h3 : d + 1 ≤ q := by omega
            simp [Fin.last, h1, h2, h3]
          · have h2 : ¬ (d + 1 ≤ q) := by omega
            by_cases h3 : d ≤ q
            · have : d = q := by omega
              simp [Fin.last, this]
            · simp [Fin.last, h1, h2, h3]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp only [hi0, ↓reduceIte]
        rw [hi]
        have hfun : (fun k : Fin m => decide ((if k.val < q then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) = ⟨0, by omega⟩)) =
            (fun k : Fin m => decide (k.val < q)) := by
          funext k; by_cases hk : k.val < q <;> simp [hk]
        rw [hfun, hcnt_lt m]
        have hnot : ¬ (m ≤ q) := by omega
        simp [hnot]
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          simp only [hi1, ↓reduceIte]
          rw [hi]
          have hcnt_ge : ∀ (d : Nat), countFin d (fun k => decide (¬ (k.val < q))) = d - q := by
            intro d; induction d with
            | zero => simp [countFin]
            | succ d ihd =>
              rw [countFin]
              have hpref : countFin d (fun k : Fin d => decide (¬ (k.castSucc.val < q))) = d - q := ihd
              rw [hpref]
              by_cases h1 : d < q <;> simp [Fin.last, h1] <;> omega
          have hfun : (fun k : Fin m => decide ((if k.val < q then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) = ⟨1, by omega⟩)) =
              (fun k : Fin m => decide (¬ (k.val < q))) := by
            funext k; by_cases hk : k.val < q <;> simp [hk]
          rw [hfun, hcnt_ge m]
        · simp only [hi1, ↓reduceIte]
          have hfun : (fun k : Fin m => decide ((if k.val < q then (⟨0, by omega⟩ : Fin n) else ⟨1, by omega⟩) = i)) =
              (fun _ => false) := by
            funext k
            by_cases hk : k.val < q
            · simp only [hk, ↓reduceIte, decide_eq_false_iff_not]
              intro h; exact hi0 (congrArg Fin.val h).symm
            · simp only [hk, ↓reduceIte, decide_eq_false_iff_not]
              intro h; exact hi1 (congrArg Fin.val h).symm
          rw [hfun]
          clear hfun hi1 hi0 hcnt_lt hidx0 idx0 f0 target h0 hEq emb E R hq2 hqm hq A
          induction m with | zero => rfl | succ k ih => simp [countFin, ih]
    show finSum (n ^ m) (fun idx =>
      if tupleType (gridDigit n hn1 m idx) = target then
        finProd m (fun k => qCopies m q e0 e1 k (gridDigit n hn1 m idx k))
      else 𝟘) = 𝟙
    rw [finSum_congr (g := fun idx => if idx = idx0 then 𝟙 else 𝟘) (fun idx => by
      by_cases h : idx = idx0
      · subst h
        simp only [↓reduceIte, hidx0, hf0_type]
        rw [finProd_congr (g := fun _ => 𝟙) (fun k => by
          unfold qCopies f0 e0 e1 stdVec
          by_cases hk : k.val < q <;> simp [hk])]
        exact finProd_one m
      · simp only [h, ↓reduceIte]
        by_cases ht : tupleType (gridDigit n hn1 m idx) = target
        · simp only [ht, ↓reduceIte]
          have hne : gridDigit n hn1 m idx ≠ f0 := fun hEq =>
            h (gridDigit_inj hn1 m idx idx0 (hEq.trans hidx0.symm))
          have hex : ∃ k : Fin m, gridDigit n hn1 m idx k ≠ f0 k :=
            Classical.byContradiction fun hno => hne (funext fun k =>
              Classical.byContradiction fun hk => hno ⟨k, hk⟩)
          obtain ⟨k, hk⟩ := hex
          apply finProd_eq_zero_of_exists k
          unfold f0 at hk
          unfold qCopies e0 e1 stdVec
          by_cases hkq : k.val < q
          · simp only [hkq, ↓reduceIte] at hk ⊢
            simp [hk]
          · simp only [hkq, ↓reduceIte] at hk ⊢
            simp [hk]
        · simp only [ht, ↓reduceIte])]
    exact finSum_ite_eq idx0 (fun _ => 𝟙)
  -- Compute RHS = 0
  have hRHS : A.mul (oneCopy m e0 e1) ⟨0, by omega⟩ = 𝟘 := by
    change (if (⟨0, by omega⟩ : Fin n).val = 0 then _ else 𝟘) = 𝟘
    simp only [↓reduceIte]
    show finSum (n ^ m) (fun idx =>
      if tupleType (gridDigit n hn1 m idx) = target then
        finProd m (fun k => oneCopy m e0 e1 k (gridDigit n hn1 m idx k))
      else 𝟘) = 𝟘
    rw [finSum_congr (g := fun _ => 𝟘)]
    · exact finSum_zero (n ^ m)
    · intro idx
      by_cases ht : tupleType (gridDigit n hn1 m idx) = target
      · simp only [ht, ↓reduceIte]
        have hex : ∃ k : Fin m, k.val ≠ 0 ∧ gridDigit n hn1 m idx k = ⟨0, by omega⟩ := by
          have hcnt : countFin m (fun k => decide (gridDigit n hn1 m idx k = ⟨0, by omega⟩)) = q := by
            have := congrFun ht ⟨0, by omega⟩
            simpa [tupleType, target] using this
          cases m with
          | zero => omega
          | succ m' =>
            rw [countFin_succAbove ⟨0, Nat.zero_lt_succ m'⟩] at hcnt
            have hpos : countFin m' (fun k => decide (gridDigit n hn1 (m' + 1) idx (finSuccAbove ⟨0, Nat.zero_lt_succ m'⟩ k) = ⟨0, by omega⟩)) > 0 := by
              split at hcnt <;> omega
            obtain ⟨k', hk'⟩ := countFin_pos_exists hpos
            refine ⟨finSuccAbove ⟨0, Nat.zero_lt_succ m'⟩ k', ?_, of_decide_eq_true hk'⟩
            intro h0
            exact finSuccAbove_ne ⟨0, Nat.zero_lt_succ m'⟩ k' (Fin.ext h0)
        obtain ⟨k, hk0, hkf⟩ := hex
        apply finProd_eq_zero_of_exists k
        unfold oneCopy e1 stdVec
        simp only [hk0, ↓reduceIte, hkf]
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        simp [hne]
      · simp only [ht, ↓reduceIte]
  rw [hLHS, hRHS] at h0
  exact KField.zero_ne_one h0.symm

/-- **Theorem 4a (Complete Dichotomy — Finite-Dimensional Ideal Embedding)**:
    For ANY field `K` (of arbitrary characteristic), arity `m ≥ 2`, and dimension `n ≥ 2`:
    every `n`-dimensional commutative `m`-ary `K`-algebra embeds as an ideal into a
    finite-dimensional `m`-ary evolution `K`-algebra **if and only if** `|K| ≥ m`. -/
theorem mary_embedding_iff {m n : Nat} (hm : m ≥ 2) (hn : n ≥ 2) :
    HasAtLeast K m ↔
      ∀ A : CommMAryAlg K m n,
        ∃ (N : Nat) (E : FinMAryEvoAlg K m N), Nonempty (EmbedsAsIdeal A E) := by
  constructor
  · intro hK A
    obtain ⟨E, emb⟩ := mary_ideal_embedding (K := K) (by omega) (by omega) hK A
    exact ⟨natChoose (n + m - 1) m, E, emb⟩
  · intro hall
    apply Classical.byContradiction
    intro hnot
    obtain ⟨q, hqm, hq⟩ := not_hasAtLeast_exists_hasCard hnot
    obtain ⟨N, E, ⟨emb⟩⟩ := hall (counterexampleAlg (K := K) m q n hn)
    obtain ⟨E_arb, emb_arb⟩ := finMAryEvo_to_arb (by omega) emb
    exact mary_nonembeddable_counterexample hq hqm hn (Fin N) E_arb emb_arb

/-- **Theorem 4b (Complete Dichotomy — Arbitrary-Dimensional Embedding)**:
    For ANY field `K`, arity `m ≥ 2`, and dimension `n ≥ 2`, allowing arbitrary
    (even infinite-dimensional) `m`-ary evolution algebras does NOT change the threshold:
    every `n`-dimensional commutative `m`-ary `K`-algebra embeds into some `m`-ary
    evolution `K`-algebra **if and only if** `|K| ≥ m`. -/
theorem mary_embedding_arb_iff {m n : Nat} (hm : m ≥ 2) (hn : n ≥ 2) :
    HasAtLeast K m ↔
      ∀ A : CommMAryAlg K m n,
        ∃ (R : Type) (E : ArbMAryEvoAlg K m R), Nonempty (EmbedsIntoArb A E) := by
  constructor
  · intro hK A
    obtain ⟨E, ⟨emb⟩⟩ := mary_ideal_embedding (K := K) (by omega) (by omega) hK A
    obtain ⟨E_arb, emb_arb⟩ := finMAryEvo_to_arb (by omega) emb
    exact ⟨Fin (natChoose (n + m - 1) m), E_arb, emb_arb⟩
  · intro hall
    apply Classical.byContradiction
    intro hnot
    obtain ⟨q, hqm, hq⟩ := not_hasAtLeast_exists_hasCard hnot
    obtain ⟨R, E, emb⟩ := hall (counterexampleAlg (K := K) m q n hn)
    exact mary_nonembeddable_counterexample hq hqm hn R E emb

/-- **Theorem 5 (Dimension-1 Edge Case)**:
    Every `1`-dimensional commutative `m`-ary algebra over ANY field `K` is already
    a `1`-dimensional `m`-ary evolution algebra (and embeds as an ideal into itself). -/
theorem mary_dim_one_always_embeds {m : Nat} (A : CommMAryAlg K m 1) :
    ∃ E : FinMAryEvoAlg K m 1, Nonempty (EmbedsAsIdeal A E) := by
  let E : FinMAryEvoAlg K m 1 := {
    toAlg := A
    is_evolution := fun f ⟨k1, k2, hne⟩ => by
      have h1 : f k1 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := (f k1).isLt; omega)
      have h2 : f k2 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := (f k2).isLt; omega)
      exact absurd (h1.trans h2.symm) hne
  }
  exact ⟨E, ⟨{
    toFun := id
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    injective := fun _ _ h => h
    map_mul := fun _ => rfl
    ideal_range := fun y => ⟨A.mul y, rfl⟩
  }⟩⟩

end FieldLemmas

#print axioms mary_ideal_embedding
#print axioms binary_ideal_embedding_all_fields
#print axioms mary_evo_universal_identity
#print axioms mary_nonembeddable_counterexample
#print axioms mary_embedding_iff
#print axioms mary_embedding_arb_iff
#print axioms mary_dim_one_always_embeds

end MAryEvolutionEmbedding
