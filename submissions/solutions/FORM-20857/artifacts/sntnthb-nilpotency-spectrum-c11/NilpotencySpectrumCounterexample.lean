/-!
# Refutation of Conjecture 11 (`c:nilindex`) of arXiv:2610.22248

We refute Conjecture 11 ("Spectrum of nilpotency indices") from:
  I. Kaygorodov, C. Martín González, and A. Viruel,
  "Evolution algebras: a survey of results and a list of open problems",
  arXiv:2610.22248 (October 2026).

Conjecture 11 asserts that over an infinite field `K`, an `n`-dimensional
nilpotent evolution `K`-algebra of nilpotency index `k + 1` exists if and only if
either `k = 2^a` with `0 ≤ a ≤ n - 1`, or `s_2(k) ≥ 2` and
`⌊log_2 k⌋ + s_2(k) ≤ n - 1`, where `s_2(k)` is the binary digit sum (popcount) of `k`.

We construct an explicit 11-dimensional strictly upper triangular evolution algebra
`E_11(K)` with structure constants in `{-1, 0, 1}` over ANY field `K` (of arbitrary
characteristic, finite or infinite) and prove:
  1. `E_11(K)` has nilpotency index `64 = 63 + 1` (`A^63 ≠ 0` and `A^64 = 0`),
     whereas `63` is not a power of `2` and `⌊log_2 63⌋ + s_2(63) = 5 + 6 = 11 > 10 = 11 - 1`.
  2. By an explicit general Doubling Lemma, for every dimension `n ≥ 11` and every
     field `K`, there exists an `n`-dimensional nilpotent evolution `K`-algebra of
     nilpotency index `63 * 2^(n - 11) + 1`, violating Conjecture 11 in every
     dimension `n ≥ 11`.

Self-contained pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms).
-/

namespace EvolutionNilpotencySpectrum

/-! ## Section 1: Commutative Rings, Fields, and Finite Sums -/

class CommRingK (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)

class FieldK (K : Type) extends CommRingK K where
  zero_ne_one : zero ≠ one
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

section RingLemmas
variable {K : Type} [CommRingK K]

abbrev zeroK : K := CommRingK.zero
abbrev oneK : K := CommRingK.one
abbrev addK (a b : K) : K := CommRingK.add a b
abbrev negK (a : K) : K := CommRingK.neg a
abbrev subK (a b : K) : K := CommRingK.add a (CommRingK.neg b)
abbrev mulK (a b : K) : K := CommRingK.mul a b

theorem addK_assoc (a b c : K) : addK (addK a b) c = addK a (addK b c) := CommRingK.add_assoc a b c
theorem addK_comm (a b : K) : addK a b = addK b a := CommRingK.add_comm a b
theorem zero_addK (a : K) : addK zeroK a = a := CommRingK.zero_add a
theorem addK_left_neg (a : K) : addK (negK a) a = zeroK := CommRingK.add_left_neg a
theorem mulK_assoc (a b c : K) : mulK (mulK a b) c = mulK a (mulK b c) := CommRingK.mul_assoc a b c
theorem mulK_comm (a b : K) : mulK a b = mulK b a := CommRingK.mul_comm a b
theorem one_mulK (a : K) : mulK oneK a = a := CommRingK.one_mul a
theorem left_distribK (a b c : K) : mulK a (addK b c) = addK (mulK a b) (mulK a c) := CommRingK.left_distrib a b c

theorem addK_zero (a : K) : addK a zeroK = a := by
  rw [addK_comm, zero_addK]

theorem addK_right_neg (a : K) : addK a (negK a) = zeroK := by
  rw [addK_comm, addK_left_neg]

theorem subK_self (a : K) : subK a a = zeroK := addK_right_neg a

theorem mulK_one (a : K) : mulK a oneK = a := by
  rw [mulK_comm, one_mulK]

theorem right_distribK (a b c : K) : mulK (addK a b) c = addK (mulK a c) (mulK b c) := by
  rw [mulK_comm, left_distribK, mulK_comm c a, mulK_comm c b]

theorem add_left_cancelK {a b c : K} (h : addK a b = addK a c) : b = c := by
  have h1 : addK (negK a) (addK a b) = addK (negK a) (addK a c) := congrArg (addK (negK a)) h
  rw [← addK_assoc, ← addK_assoc, addK_left_neg, zero_addK, zero_addK] at h1
  exact h1

theorem mulK_zero (a : K) : mulK a zeroK = zeroK := by
  have h : addK (mulK a zeroK) (mulK a zeroK) = addK (mulK a zeroK) zeroK := by
    rw [← left_distribK, zero_addK, addK_zero]
  exact add_left_cancelK h

theorem zero_mulK (a : K) : mulK zeroK a = zeroK := by
  rw [mulK_comm, mulK_zero]

theorem negK_eq_of_add_eq_zero {a b : K} (h : addK a b = zeroK) : negK a = b := by
  have h1 : addK a (negK a) = addK a b := by rw [addK_right_neg, h]
  exact add_left_cancelK h1

theorem negK_zero : negK (zeroK : K) = zeroK := by
  exact negK_eq_of_add_eq_zero (zero_addK zeroK)

theorem negK_neg (a : K) : negK (negK a) = a := by
  exact negK_eq_of_add_eq_zero (addK_left_neg a)

theorem mulK_neg (a b : K) : mulK a (negK b) = negK (mulK a b) := by
  symm
  apply negK_eq_of_add_eq_zero
  rw [← left_distribK, addK_right_neg, mulK_zero]

theorem negK_mul (a b : K) : mulK (negK a) b = negK (mulK a b) := by
  rw [mulK_comm, mulK_neg, mulK_comm]

theorem negK_mul_neg (a b : K) : mulK (negK a) (negK b) = mulK a b := by
  rw [negK_mul, mulK_neg, negK_neg]

theorem subK_zero (a : K) : subK a zeroK = a := by
  show addK a (negK zeroK) = a
  rw [negK_zero, addK_zero]

theorem zero_subK (a : K) : subK zeroK a = negK a := by
  show addK zeroK (negK a) = negK a
  rw [zero_addK]

theorem neg_one_ne_zeroK {F : Type} [FieldK F] : negK (oneK : F) ≠ zeroK := by
  intro h
  have h1 : (oneK : F) = zeroK := by
    have := congrArg negK h
    rw [negK_neg, negK_zero] at this
    exact this
  exact FieldK.zero_ne_one h1.symm

theorem mul_ne_zeroK {F : Type} [FieldK F] {a b : F} (ha : a ≠ zeroK) (hb : b ≠ zeroK) :
    mulK a b ≠ zeroK := by
  intro h
  have h1 : mulK (mulK a b) (FieldK.inv b) = mulK zeroK (FieldK.inv b) :=
    congrArg (fun x => mulK x (FieldK.inv b)) h
  have hinv : mulK b (FieldK.inv b) = oneK := FieldK.mul_inv_cancel b hb
  rw [mulK_assoc, hinv, mulK_one, zero_mulK] at h1
  exact ha h1

end RingLemmas

/-! ### Finite Sums over `Fin n` -/

def finSum {K : Type} [CommRingK K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => zeroK
  | n + 1, f => addK (finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_ext {K : Type} [CommRingK K] {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_zero {K : Type} [CommRingK K] (n : Nat) :
    finSum n (fun _ => (zeroK : K)) = zeroK := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, zero_addK]

theorem finSum_eq_zero {K : Type} [CommRingK K] {n : Nat} {f : Fin n → K}
    (h : ∀ i, f i = zeroK) : finSum n f = zeroK := by
  rw [finSum_ext h, finSum_zero]

theorem finSum_single {K : Type} [CommRingK K] {n : Nat} (k : Fin n) (f : Fin n → K)
    (h : ∀ i : Fin n, i ≠ k → f i = zeroK) : finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.val = n
    · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk'
      have h0 : finSum n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = zeroK := by
        apply finSum_eq_zero
        intro i
        apply h
        intro heq
        have : i.val = n := congrArg Fin.val heq
        omega
      rw [h0, zero_addK]
    · have hklt : k.val < n := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = zeroK := by
        apply h
        intro heq
        exact hk (congrArg Fin.val heq).symm
      rw [hlast, addK_zero]
      exact ih ⟨k.val, hklt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (by
        intro i hi
        apply h
        intro heq
        apply hi
        have hval : i.val = k.val := congrArg Fin.val heq
        exact Fin.ext hval)

/-! ## Section 2: Evolution Algebras and Lower Powers -/

def vecZero {K : Type} [CommRingK K] (n : Nat) : Fin n → K := fun _ => zeroK

def vecAdd {K : Type} [CommRingK K] {n : Nat} (u v : Fin n → K) : Fin n → K :=
  fun i => addK (u i) (v i)

def vecSmul {K : Type} [CommRingK K] {n : Nat} (c : K) (u : Fin n → K) : Fin n → K :=
  fun i => mulK c (u i)

def stdBasis {K : Type} [CommRingK K] {n : Nat} (k : Fin n) : Fin n → K :=
  fun i => if i = k then oneK else zeroK

/-- Multiplication in the `n`-dimensional evolution algebra with structure matrix `ω`:
    `e_i * e_j = 0` for `i ≠ j` and `e_i^2 = ∑_j ω(i, j) e_j`. -/
def evoMul {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) (u v : Fin n → K) : Fin n → K :=
  fun j => finSum n (fun i => mulK (mulK (u i) (v i)) (ω i j))

theorem evoMul_comm {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) (u v : Fin n → K) :
    evoMul ω u v = evoMul ω v u := by
  funext j
  apply finSum_ext
  intro i
  rw [mulK_comm (u i) (v i)]

theorem evoMul_stdBasis_ne {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) {a b : Fin n} (hab : a ≠ b) :
    evoMul ω (stdBasis a) (stdBasis b) = vecZero n := by
  funext j
  unfold evoMul vecZero stdBasis
  apply finSum_eq_zero
  intro i
  by_cases hia : i = a
  · subst hia
    simp [hab, mulK_zero, zero_mulK]
  · simp [hia, zero_mulK]

theorem evoMul_stdBasis_self {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) (a : Fin n) :
    evoMul ω (stdBasis a) (stdBasis a) = fun j => ω a j := by
  funext j
  unfold evoMul stdBasis
  rw [finSum_single a]
  · simp [one_mulK]
  · intro i hia
    simp [hia, zero_mulK]

def IsStrictlyUpperTriangular {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → ω i j = zeroK

/-- The lower powers `A^m` of an evolution algebra (`A^1 = A`, `A^m = ∑_{i+j=m} A^i A^j`),
    defined inductively as the exact `K`-linear subspaces generated by products. -/
inductive InLowerPower {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) : Nat → (Fin n → K) → Prop where
  | base (v : Fin n → K) : InLowerPower ω 1 v
  | zero (m : Nat) : InLowerPower ω m (vecZero n)
  | add {m : Nat} {u v : Fin n → K} :
      InLowerPower ω m u → InLowerPower ω m v → InLowerPower ω m (vecAdd u v)
  | smul {m : Nat} (c : K) {u : Fin n → K} :
      InLowerPower ω m u → InLowerPower ω m (vecSmul c u)
  | mul {i j : Nat} {u v : Fin n → K} :
      1 ≤ i → 1 ≤ j →
      InLowerPower ω i u → InLowerPower ω j v →
      InLowerPower ω (i + j) (evoMul ω u v)

/-- Subspace induction principle for lower powers `A^m`. -/
theorem InLowerPower_ind {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) (P : Nat → (Fin n → K) → Prop)
    (hbase : ∀ v, P 1 v)
    (hzero : ∀ m, P m (vecZero n))
    (hadd : ∀ m u v, P m u → P m v → P m (vecAdd u v))
    (hsmul : ∀ m c u, P m u → P m (vecSmul c u))
    (hmul : ∀ i j u v, 1 ≤ i → 1 ≤ j → P i u → P j v → P (i + j) (evoMul ω u v))
    {m : Nat} {v : Fin n → K} (hv : InLowerPower ω m v) : P m v := by
  induction hv with
  | base v => exact hbase v
  | zero m => exact hzero m
  | add _ _ ihu ihv => exact hadd _ _ _ ihu ihv
  | smul c _ ihu => exact hsmul _ c _ ihu
  | mul hi hj _ _ ihu ihv => exact hmul _ _ _ _ hi hj ihu ihv

/-- Monotonicity of lower powers: if `1 ≤ k ≤ m` then `A^m ⊆ A^k`. -/
theorem InLowerPower_mono {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) {m k : Nat} {v : Fin n → K}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hv : InLowerPower ω m v) : InLowerPower ω k v := by
  have h : ∀ m v, InLowerPower ω m v → ∀ k, 1 ≤ k → k ≤ m → InLowerPower ω k v := by
    intro m v hv
    apply InLowerPower_ind ω (fun m v => ∀ k, 1 ≤ k → k ≤ m → InLowerPower ω k v)
    · intro u k hk1 hk2
      have : k = 1 := by omega
      subst this
      exact InLowerPower.base u
    · intro _ k _ _
      exact InLowerPower.zero k
    · intro _ u w ihu ihw k hk1 hkm
      exact InLowerPower.add (ihu k hk1 hkm) (ihw k hk1 hkm)
    · intro _ c u ihu k hk1 hkm
      exact InLowerPower.smul c (ihu k hk1 hkm)
    · intro i j u w hi hj ihu ihw k hk1 hkij
      by_cases hk1eq : k = 1
      · subst hk1eq
        exact InLowerPower.base _
      · have hk2 : 2 ≤ k := by omega
        by_cases hle : i ≤ k - 1
        · let j' := k - i
          have hj'1 : 1 ≤ j' := by omega
          have hj'j : j' ≤ j := by omega
          have hsum : i + j' = k := by omega
          rw [← hsum]
          exact InLowerPower.mul hi hj'1 (ihu i hi (Nat.le_refl i)) (ihw j' hj'1 hj'j)
        · have hi'1 : 1 ≤ k - 1 := by omega
          have hi'i : k - 1 ≤ i := by omega
          have hsum : (k - 1) + 1 = k := by omega
          rw [← hsum]
          exact InLowerPower.mul hi'1 (by omega) (ihu (k - 1) hi'1 hi'i) (ihw 1 (by omega) hj)
    · exact hv
  exact h m v hv k hk hkm

/-- An evolution algebra has nilpotency index `idx` (`idx ≥ 2`) if `A^{idx - 1} ≠ 0` and `A^{idx} = 0`. -/
def HasNilpotencyIndex {K : Type} [CommRingK K] {n : Nat}
    (ω : Fin n → Fin n → K) (idx : Nat) : Prop :=
  2 ≤ idx ∧
  (∃ v : Fin n → K, InLowerPower ω (idx - 1) v ∧ v ≠ vecZero n) ∧
  (∀ v : Fin n → K, InLowerPower ω idx v → v = vecZero n)

/-! ## Section 3: Binary Arithmetic and Conjecture 11 (`c:nilindex`) -/

/-- `floorLog2 k = ⌊log_2 k⌋` for `k ≥ 1` (and `0` for `k = 0`). -/
def floorLog2 (k : Nat) : Nat :=
  if h : k ≤ 1 then 0 else 1 + floorLog2 (k / 2)
termination_by k
decreasing_by omega

/-- `popcount k = s_2(k)`, the number of non-zero binary digits of `k`. -/
def popcount (k : Nat) : Nat :=
  if h : k = 0 then 0 else (k % 2) + popcount (k / 2)
termination_by k
decreasing_by omega

theorem floorLog2_spec : ∀ k : Nat, 1 ≤ k → 2 ^ floorLog2 k ≤ k ∧ k < 2 ^ (floorLog2 k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    unfold floorLog2
    split
    · next hle =>
      have hk1 : k = 1 := by omega
      subst hk1
      decide
    · next hgt =>
      have hhalf_ge : 1 ≤ k / 2 := by omega
      have hhalf_lt : k / 2 < k := by omega
      have hrec := ih (k / 2) hhalf_lt hhalf_ge
      constructor
      · have : 2 ^ (1 + floorLog2 (k / 2)) = 2 * 2 ^ floorLog2 (k / 2) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        omega
      · have : 2 ^ (1 + floorLog2 (k / 2) + 1) = 2 * 2 ^ (floorLog2 (k / 2) + 1) := by
          have heq : 1 + floorLog2 (k / 2) + 1 = (floorLog2 (k / 2) + 1) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        omega

theorem floorLog2_mul_two (k : Nat) (hk : 1 ≤ k) : floorLog2 (k * 2) = floorLog2 k + 1 := by
  conv => lhs; unfold floorLog2
  have hgt : ¬ (k * 2 ≤ 1) := by omega
  simp only [hgt, ↓reduceDIte]
  have hdiv : k * 2 / 2 = k := by omega
  rw [hdiv, Nat.add_comm]

theorem floorLog2_mul_pow2 (k d : Nat) (hk : 1 ≤ k) :
    floorLog2 (k * 2 ^ d) = floorLog2 k + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, floorLog2_mul_two (k * 2 ^ d) (by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      exact Nat.mul_pos hk this)]
    omega

theorem popcount_mul_two (k : Nat) : popcount (k * 2) = popcount k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · conv => lhs; unfold popcount
    have hne : k * 2 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    have hmod : k * 2 % 2 = 0 := by omega
    have hdiv : k * 2 / 2 = k := by omega
    rw [hmod, hdiv, Nat.zero_add]

theorem popcount_mul_pow2 (k d : Nat) : popcount (k * 2 ^ d) = popcount k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, popcount_mul_two, ih]

theorem popcount_0 : popcount 0 = 0 := by unfold popcount; simp
theorem popcount_1 : popcount 1 = 1 := by unfold popcount; simp [popcount_0]

theorem popcount_pow2 (a : Nat) : popcount (2 ^ a) = 1 := by
  have h : 2 ^ a = 1 * 2 ^ a := by omega
  rw [h, popcount_mul_pow2, popcount_1]

theorem floorLog2_step (k : Nat) (hk : 2 ≤ k) : floorLog2 k = 1 + floorLog2 (k / 2) := by
  conv => lhs; unfold floorLog2
  have h : ¬ (k ≤ 1) := by omega
  simp [h]

theorem popcount_step (k : Nat) (hk : k ≠ 0) : popcount k = k % 2 + popcount (k / 2) := by
  conv => lhs; unfold popcount
  simp [hk]

theorem floorLog2_1 : floorLog2 1 = 0 := by unfold floorLog2; simp

theorem floorLog2_63 : floorLog2 63 = 5 := by
  rw [floorLog2_step 63 (by omega), floorLog2_step 31 (by omega),
      floorLog2_step 15 (by omega), floorLog2_step 7 (by omega),
      floorLog2_step 3 (by omega), floorLog2_1]

theorem popcount_63 : popcount 63 = 6 := by
  rw [popcount_step 63 (by omega), popcount_step 31 (by omega),
      popcount_step 15 (by omega), popcount_step 7 (by omega),
      popcount_step 3 (by omega), popcount_1]

/-- The necessary-and-sufficient arithmetic condition of Conjecture 11 (`c:nilindex`)
    in `arXiv:2610.22248` for an `n`-dimensional nilpotent evolution algebra of
    nilpotency index `k + 1`. -/
def Conjecture11Condition (n k : Nat) : Prop :=
  (∃ a : Nat, a ≤ n - 1 ∧ k = 2 ^ a) ∨
  (2 ≤ popcount k ∧ floorLog2 k + popcount k ≤ n - 1)

theorem not_conjecture11_63_mul_pow2 (d : Nat) :
    ¬ Conjecture11Condition (11 + d) (63 * 2 ^ d) := by
  intro h
  rcases h with ⟨a, _, ha⟩ | ⟨_, hle⟩
  · have hp := congrArg popcount ha
    rw [popcount_mul_pow2, popcount_63, popcount_pow2] at hp
    omega
  · rw [floorLog2_mul_pow2 63 d (by omega), floorLog2_63,
        popcount_mul_pow2, popcount_63] at hle
    omega

/-! ## Section 4: The 11-Dimensional Counterexample `E_11(K)` -/

/-- Structure matrix `ω11` of the 11-dimensional evolution algebra `E_11(K)`:
    - `e_0^2 = e_1`
    - `e_1^2 = e_2 + e_3`
    - `e_2^2 = e_4 + e_5`
    - `e_3^2 = -e_5`
    - `e_4^2 = e_5 + e_6`
    - `e_5^2 = e_7 + e_8`
    - `e_6^2 = -e_7 - e_8`
    - `e_7^2 = e_8 + e_9`
    - `e_8^2 = e_10`
    - `e_9^2 = -e_10`
    - `e_10^2 = 0` -/
def ω11 {K : Type} [CommRingK K] (i j : Fin 11) : K :=
  match i.val, j.val with
  | 0, 1 => oneK
  | 1, 2 => oneK
  | 1, 3 => oneK
  | 2, 4 => oneK
  | 2, 5 => oneK
  | 3, 5 => negK oneK
  | 4, 5 => oneK
  | 4, 6 => oneK
  | 5, 7 => oneK
  | 5, 8 => oneK
  | 6, 7 => negK oneK
  | 6, 8 => negK oneK
  | 7, 8 => oneK
  | 7, 9 => oneK
  | 8, 10 => oneK
  | 9, 10 => negK oneK
  | _, _ => zeroK

theorem ω11_strictlyUpperTriangular {K : Type} [CommRingK K] :
    IsStrictlyUpperTriangular (ω11 (K := K)) := by
  intro i j hij
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  have h1 : iv < 11 := hiv
  have h2 : jv < 11 := hjv
  have h3 : jv ≤ iv := hij
  -- Exhaustive over the 11×11 cases where jv ≤ iv
  match iv, jv with
  | 0, 0 => rfl
  | 1, 0 | 1, 1 => rfl
  | 2, 0 | 2, 1 | 2, 2 => rfl
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => rfl
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 => rfl
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7 => rfl
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 => rfl
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 9 => rfl
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 10 => rfl

/-! ### Explicit coordinate formulas for `evoMul ω11 u v` -/

section E11Coords
set_option linter.unusedSimpArgs false
variable {K : Type} [CommRingK K]

private abbrev c0 : Fin 11 := ⟨0, by omega⟩
private abbrev c1 : Fin 11 := ⟨1, by omega⟩
private abbrev c2 : Fin 11 := ⟨2, by omega⟩
private abbrev c3 : Fin 11 := ⟨3, by omega⟩
private abbrev c4 : Fin 11 := ⟨4, by omega⟩
private abbrev c5 : Fin 11 := ⟨5, by omega⟩
private abbrev c6 : Fin 11 := ⟨6, by omega⟩
private abbrev c7 : Fin 11 := ⟨7, by omega⟩
private abbrev c8 : Fin 11 := ⟨8, by omega⟩
private abbrev c9 : Fin 11 := ⟨9, by omega⟩
private abbrev c10 : Fin 11 := ⟨10, by omega⟩

theorem evoMul_ω11_0 (u v : Fin 11 → K) :
    evoMul ω11 u v c0 = zeroK := by
  simp [evoMul, finSum, ω11, c0, mulK_zero, addK_zero, zero_addK]

theorem evoMul_ω11_1 (u v : Fin 11 → K) :
    evoMul ω11 u v c1 = mulK (u c0) (v c0) := by
  simp [evoMul, finSum, ω11, c0, c1, mulK_zero, mulK_one, addK_zero, zero_addK]

theorem evoMul_ω11_2 (u v : Fin 11 → K) :
    evoMul ω11 u v c2 = mulK (u c1) (v c1) := by
  simp [evoMul, finSum, ω11, c1, c2, mulK_zero, mulK_one, addK_zero, zero_addK]

theorem evoMul_ω11_3 (u v : Fin 11 → K) :
    evoMul ω11 u v c3 = mulK (u c1) (v c1) := by
  simp [evoMul, finSum, ω11, c1, c3, mulK_zero, mulK_one, addK_zero, zero_addK]

theorem evoMul_ω11_4 (u v : Fin 11 → K) :
    evoMul ω11 u v c4 = mulK (u c2) (v c2) := by
  simp [evoMul, finSum, ω11, c2, c4, mulK_zero, mulK_one, addK_zero, zero_addK]

theorem evoMul_ω11_5 (u v : Fin 11 → K) :
    evoMul ω11 u v c5 = addK (subK (mulK (u c2) (v c2)) (mulK (u c3) (v c3))) (mulK (u c4) (v c4)) := by
  simp [evoMul, finSum, ω11, c2, c3, c4, c5, subK, mulK_zero, mulK_one, mulK_neg,
        addK_zero, zero_addK]

theorem evoMul_ω11_6 (u v : Fin 11 → K) :
    evoMul ω11 u v c6 = mulK (u c4) (v c4) := by
  simp [evoMul, finSum, ω11, c4, c6, mulK_zero, mulK_one, addK_zero, zero_addK]

theorem evoMul_ω11_7 (u v : Fin 11 → K) :
    evoMul ω11 u v c7 = subK (mulK (u c5) (v c5)) (mulK (u c6) (v c6)) := by
  simp [evoMul, finSum, ω11, c5, c6, c7, subK, mulK_zero, mulK_one, mulK_neg,
        addK_zero, zero_addK]

theorem evoMul_ω11_8 (u v : Fin 11 → K) :
    evoMul ω11 u v c8 = addK (subK (mulK (u c5) (v c5)) (mulK (u c6) (v c6))) (mulK (u c7) (v c7)) := by
  simp [evoMul, finSum, ω11, c5, c6, c7, c8, subK, mulK_zero, mulK_one, mulK_neg,
        addK_zero, zero_addK]

theorem evoMul_ω11_9 (u v : Fin 11 → K) :
    evoMul ω11 u v c9 = mulK (u c7) (v c7) := by
  simp [evoMul, finSum, ω11, c7, c9, mulK_zero, mulK_one, addK_zero, zero_addK]

theorem evoMul_ω11_10 (u v : Fin 11 → K) :
    evoMul ω11 u v c10 = subK (mulK (u c8) (v c8)) (mulK (u c9) (v c9)) := by
  simp [evoMul, finSum, ω11, c8, c9, c10, subK, mulK_zero, mulK_one, mulK_neg,
        addK_zero, zero_addK]

/-! ### Upper bound: `A^64 = 0` via a 9-condition linear invariant -/

/-- Exact linear filtration invariant for `E_11(K)` proving `A^64 = 0` over any commutative ring. -/
def Inv11 (m : Nat) (v : Fin 11 → K) : Prop :=
  (2 ≤ m → v c0 = zeroK ∧ v c2 = v c3) ∧
  (3 ≤ m → v c1 = zeroK) ∧
  (5 ≤ m → v c2 = zeroK ∧ v c3 = zeroK) ∧
  (6 ≤ m → v c5 = v c6) ∧
  (9 ≤ m → v c4 = zeroK) ∧
  (17 ≤ m → v c5 = zeroK ∧ v c6 = zeroK) ∧
  (22 ≤ m → v c7 = zeroK ∧ v c8 = v c9) ∧
  (43 ≤ m → v c8 = zeroK ∧ v c9 = zeroK) ∧
  (64 ≤ m → v c10 = zeroK)

theorem Inv11_base (v : Fin 11 → K) : Inv11 1 v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega

theorem Inv11_zero (m : Nat) : Inv11 m (vecZero 11 (K := K)) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
          fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
          fun _ => rfl⟩

theorem Inv11_add (m : Nat) (u v : Fin 11 → K) (hu : Inv11 m u) (hv : Inv11 m v) :
    Inv11 m (vecAdd u v) := by
  rcases hu with ⟨hu2, hu3, hu5, hu6, hu9, hu17, hu22, hu43, hu64⟩
  rcases hv with ⟨hv2, hv3, hv5, hv6, hv9, hv17, hv22, hv43, hv64⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    refine ⟨?_, ?_⟩
    · dsimp only [vecAdd]; rw [(hu2 h).1, (hv2 h).1, zero_addK]
    · dsimp only [vecAdd]; rw [(hu2 h).2, (hv2 h).2]
  · intro h; dsimp only [vecAdd]; rw [hu3 h, hv3 h, zero_addK]
  · intro h; simp [vecAdd, (hu5 h).1, (hv5 h).1, (hu5 h).2, (hv5 h).2, zero_addK]
  · intro h; simp [vecAdd, hu6 h, hv6 h]
  · intro h; simp [vecAdd, hu9 h, hv9 h, zero_addK]
  · intro h; simp [vecAdd, (hu17 h).1, (hv17 h).1, (hu17 h).2, (hv17 h).2, zero_addK]
  · intro h; simp [vecAdd, (hu22 h).1, (hv22 h).1, (hu22 h).2, (hv22 h).2, zero_addK]
  · intro h; simp [vecAdd, (hu43 h).1, (hv43 h).1, (hu43 h).2, (hv43 h).2, zero_addK]
  · intro h; simp [vecAdd, hu64 h, hv64 h, zero_addK]

theorem Inv11_smul (m : Nat) (c : K) (u : Fin 11 → K) (hu : Inv11 m u) :
    Inv11 m (vecSmul c u) := by
  rcases hu with ⟨hu2, hu3, hu5, hu6, hu9, hu17, hu22, hu43, hu64⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    refine ⟨?_, ?_⟩
    · dsimp only [vecSmul]; rw [(hu2 h).1, mulK_zero]
    · dsimp only [vecSmul]; rw [(hu2 h).2]
  · intro h; dsimp only [vecSmul]; rw [hu3 h, mulK_zero]
  · intro h; simp [vecSmul, (hu5 h).1, (hu5 h).2, mulK_zero]
  · intro h; simp [vecSmul, hu6 h]
  · intro h; simp [vecSmul, hu9 h, mulK_zero]
  · intro h; simp [vecSmul, (hu17 h).1, (hu17 h).2, mulK_zero]
  · intro h; simp [vecSmul, (hu22 h).1, (hu22 h).2, mulK_zero]
  · intro h; simp [vecSmul, (hu43 h).1, (hu43 h).2, mulK_zero]
  · intro h; simp [vecSmul, hu64 h, mulK_zero]

theorem Inv11_mul (i j : Nat) (u v : Fin 11 → K)
    (_hi : 1 ≤ i) (_hj : 1 ≤ j) (hu : Inv11 i u) (hv : Inv11 j v) :
    Inv11 (i + j) (evoMul ω11 u v) := by
  rcases hu with ⟨hu2, hu3, hu5, hu6, hu9, hu17, hu22, hu43, _hu64⟩
  rcases hv with ⟨hv2, hv3, hv5, hv6, hv9, hv17, hv22, hv43, _hv64⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- m ≥ 2: w0 = 0 ∧ w2 = w3
    intro _
    exact ⟨evoMul_ω11_0 u v, by rw [evoMul_ω11_2, evoMul_ω11_3]⟩
  · -- m ≥ 3: w1 = 0
    intro hm
    rw [evoMul_ω11_1]
    by_cases hi2 : 2 ≤ i
    · rw [(hu2 hi2).1, zero_mulK]
    · have hj2 : 2 ≤ j := by omega
      rw [(hv2 hj2).1, mulK_zero]
  · -- m ≥ 5: w2 = 0 ∧ w3 = 0
    intro hm
    rw [evoMul_ω11_2, evoMul_ω11_3]
    by_cases hi3 : 3 ≤ i
    · rw [hu3 hi3, zero_mulK]; exact ⟨rfl, rfl⟩
    · have hj3 : 3 ≤ j := by omega
      rw [hv3 hj3, mulK_zero]; exact ⟨rfl, rfl⟩
  · -- m ≥ 6: w5 = w6
    intro hm
    rw [evoMul_ω11_5, evoMul_ω11_6]
    have hdiff : subK (mulK (u c2) (v c2)) (mulK (u c3) (v c3)) = zeroK := by
      by_cases hi5 : 5 ≤ i
      · rw [(hu5 hi5).1, (hu5 hi5).2, zero_mulK, zero_mulK, subK_self]
      · by_cases hj5 : 5 ≤ j
        · rw [(hv5 hj5).1, (hv5 hj5).2, mulK_zero, mulK_zero, subK_self]
        · have hi2 : 2 ≤ i := by omega
          have hj2 : 2 ≤ j := by omega
          rw [(hu2 hi2).2, (hv2 hj2).2, subK_self]
    rw [hdiff, zero_addK]
  · -- m ≥ 9: w4 = 0
    intro hm
    rw [evoMul_ω11_4]
    by_cases hi5 : 5 ≤ i
    · rw [(hu5 hi5).1, zero_mulK]
    · have hj5 : 5 ≤ j := by omega
      rw [(hv5 hj5).1, mulK_zero]
  · -- m ≥ 17: w5 = 0 ∧ w6 = 0
    intro hm
    rw [evoMul_ω11_5, evoMul_ω11_6]
    have h4 : mulK (u c4) (v c4) = zeroK := by
      by_cases hi9 : 9 ≤ i
      · rw [hu9 hi9, zero_mulK]
      · have hj9 : 9 ≤ j := by omega
        rw [hv9 hj9, mulK_zero]
    have h23 : subK (mulK (u c2) (v c2)) (mulK (u c3) (v c3)) = zeroK := by
      by_cases hi5 : 5 ≤ i
      · rw [(hu5 hi5).1, (hu5 hi5).2, zero_mulK, zero_mulK, subK_self]
      · have hj5 : 5 ≤ j := by omega
        rw [(hv5 hj5).1, (hv5 hj5).2, mulK_zero, mulK_zero, subK_self]
    rw [h23, h4, zero_addK]
    exact ⟨rfl, rfl⟩
  · -- m ≥ 22: w7 = 0 ∧ w8 = w9
    intro hm
    rw [evoMul_ω11_7, evoMul_ω11_8, evoMul_ω11_9]
    have h56 : subK (mulK (u c5) (v c5)) (mulK (u c6) (v c6)) = zeroK := by
      by_cases hi17 : 17 ≤ i
      · rw [(hu17 hi17).1, (hu17 hi17).2, zero_mulK, zero_mulK, subK_self]
      · by_cases hj17 : 17 ≤ j
        · rw [(hv17 hj17).1, (hv17 hj17).2, mulK_zero, mulK_zero, subK_self]
        · have hi6 : 6 ≤ i := by omega
          have hj6 : 6 ≤ j := by omega
          rw [hu6 hi6, hv6 hj6, subK_self]
    rw [h56, zero_addK]
    exact ⟨rfl, rfl⟩
  · -- m ≥ 43: w8 = 0 ∧ w9 = 0
    intro hm
    rw [evoMul_ω11_8, evoMul_ω11_9]
    have h7 : mulK (u c7) (v c7) = zeroK := by
      by_cases hi22 : 22 ≤ i
      · rw [(hu22 hi22).1, zero_mulK]
      · have hj22 : 22 ≤ j := by omega
        rw [(hv22 hj22).1, mulK_zero]
    have h56 : subK (mulK (u c5) (v c5)) (mulK (u c6) (v c6)) = zeroK := by
      by_cases hi17 : 17 ≤ i
      · rw [(hu17 hi17).1, (hu17 hi17).2, zero_mulK, zero_mulK, subK_self]
      · have hj17 : 17 ≤ j := by omega
        rw [(hv17 hj17).1, (hv17 hj17).2, mulK_zero, mulK_zero, subK_self]
    rw [h56, h7, zero_addK]
    exact ⟨rfl, rfl⟩
  · -- m ≥ 64: w10 = 0
    intro hm
    rw [evoMul_ω11_10]
    by_cases hi43 : 43 ≤ i
    · rw [(hu43 hi43).1, (hu43 hi43).2, zero_mulK, zero_mulK, subK_self]
    · by_cases hj43 : 43 ≤ j
      · rw [(hv43 hj43).1, (hv43 hj43).2, mulK_zero, mulK_zero, subK_self]
      · have hi22 : 22 ≤ i := by omega
        have hj22 : 22 ≤ j := by omega
        rw [(hu22 hi22).2, (hv22 hj22).2, subK_self]

theorem InLowerPower_ω11_inv {m : Nat} {v : Fin 11 → K}
    (hv : InLowerPower ω11 m v) : Inv11 m v :=
  InLowerPower_ind ω11 Inv11 Inv11_base Inv11_zero Inv11_add Inv11_smul Inv11_mul hv

theorem E11_pow64_eq_zero (v : Fin 11 → K) (hv : InLowerPower ω11 64 v) :
    v = vecZero 11 := by
  have h := InLowerPower_ω11_inv hv
  rcases h with ⟨h2, h3, h5, _, h9, h17, h22, h43, h64⟩
  funext i
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact (h2 (by omega)).1
  | 1 => exact h3 (by omega)
  | 2 => exact (h5 (by omega)).1
  | 3 => exact (h5 (by omega)).2
  | 4 => exact h9 (by omega)
  | 5 => exact (h17 (by omega)).1
  | 6 => exact (h17 (by omega)).2
  | 7 => exact (h22 (by omega)).1
  | 8 => exact (h43 (by omega)).1
  | 9 => exact (h43 (by omega)).2
  | 10 => exact h64 (by omega)

/-! ### Lower bound: `-e_10 ∈ A^63`, hence `A^63 ≠ 0` -/

private def w2 : Fin 11 → K := stdBasis c1
private def w4 : Fin 11 → K := vecAdd (stdBasis c2) (stdBasis c3)
private def w5 : Fin 11 → K := vecSmul (negK oneK) (stdBasis c5)
private def w8 : Fin 11 → K := stdBasis c4
private def w16 : Fin 11 → K := vecAdd (stdBasis c5) (stdBasis c6)
private def w21 : Fin 11 → K := vecSmul (negK oneK) (vecAdd (stdBasis c7) (stdBasis c8))
private def w42 : Fin 11 → K := vecAdd (vecAdd (stdBasis c8) (stdBasis c9)) (stdBasis c10)
private def w63 : Fin 11 → K := vecSmul (negK oneK) (stdBasis c10)

private theorem prod_step1 : evoMul ω11 (stdBasis c0) (stdBasis c0) = (w2 (K := K)) := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; rfl
  | 1 => rw [evoMul_ω11_1]; simp [stdBasis, w2, c0, c1, one_mulK]
  | 2 => rw [evoMul_ω11_2]; simp [stdBasis, w2, c0, c1, c2, mulK_zero]
  | 3 => rw [evoMul_ω11_3]; simp [stdBasis, w2, c0, c1, c3, mulK_zero]
  | 4 => rw [evoMul_ω11_4]; simp [stdBasis, w2, c0, c1, c2, c4, mulK_zero]
  | 5 => rw [evoMul_ω11_5]; simp [stdBasis, w2, c0, c1, c2, c3, c4, c5, mulK_zero, subK_self, zero_addK]
  | 6 => rw [evoMul_ω11_6]; simp [stdBasis, w2, c0, c1, c4, c6, mulK_zero]
  | 7 => rw [evoMul_ω11_7]; simp [stdBasis, w2, c0, c1, c5, c6, c7, mulK_zero, subK_self]
  | 8 => rw [evoMul_ω11_8]; simp [stdBasis, w2, c0, c1, c5, c6, c7, c8, mulK_zero, subK_self, zero_addK]
  | 9 => rw [evoMul_ω11_9]; simp [stdBasis, w2, c0, c1, c7, c9, mulK_zero]
  | 10 => rw [evoMul_ω11_10]; simp [stdBasis, w2, c0, c1, c8, c9, c10, mulK_zero, subK_self]

private theorem prod_step2 : evoMul ω11 (w2 (K := K)) w2 = w4 := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; simp [w4, vecAdd, stdBasis, c0, c2, c3, zero_addK]
  | 1 => rw [evoMul_ω11_1]; simp [w2, w4, vecAdd, stdBasis, c0, c1, c2, c3, mulK_zero, zero_addK]
  | 2 => rw [evoMul_ω11_2]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, one_mulK, addK_zero]
  | 3 => rw [evoMul_ω11_3]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, one_mulK, zero_addK]
  | 4 => rw [evoMul_ω11_4]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, c4, mulK_zero, zero_addK]
  | 5 => rw [evoMul_ω11_5]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, c4, c5, mulK_zero, subK_self, zero_addK]
  | 6 => rw [evoMul_ω11_6]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, c4, c6, mulK_zero, zero_addK]
  | 7 => rw [evoMul_ω11_7]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, c5, c6, c7, mulK_zero, subK_self, zero_addK]
  | 8 => rw [evoMul_ω11_8]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, c5, c6, c7, c8, mulK_zero, subK_self, zero_addK]
  | 9 => rw [evoMul_ω11_9]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, c7, c9, mulK_zero, zero_addK]
  | 10 => rw [evoMul_ω11_10]; simp [w2, w4, vecAdd, stdBasis, c1, c2, c3, c8, c9, c10, mulK_zero, subK_self, zero_addK]

private theorem prod_step3 : evoMul ω11 (stdBasis c3) (w4 (K := K)) = w5 := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; simp [w5, vecSmul, stdBasis, c0, c5, mulK_zero]
  | 1 => rw [evoMul_ω11_1]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c0, c1, c2, c3, c5, mulK_zero, zero_addK]
  | 2 => rw [evoMul_ω11_2]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c1, c2, c3, c5, mulK_zero, zero_addK]
  | 3 => rw [evoMul_ω11_3]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c1, c2, c3, c5, mulK_zero, zero_addK]
  | 4 => rw [evoMul_ω11_4]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c2, c3, c4, c5, mulK_zero, zero_mulK]
  | 5 =>
    rw [evoMul_ω11_5]
    simp [w4, w5, vecAdd, vecSmul, stdBasis, c2, c3, c4, c5, mulK_zero, zero_mulK,
          zero_addK, one_mulK, zero_subK, addK_zero, mulK_one]
  | 6 => rw [evoMul_ω11_6]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c2, c3, c4, c5, c6, mulK_zero, zero_addK]
  | 7 => rw [evoMul_ω11_7]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c2, c3, c5, c6, c7, mulK_zero, subK_self]
  | 8 => rw [evoMul_ω11_8]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c2, c3, c5, c6, c7, c8, mulK_zero, subK_self, zero_addK]
  | 9 => rw [evoMul_ω11_9]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c2, c3, c5, c7, c9, mulK_zero, zero_addK]
  | 10 => rw [evoMul_ω11_10]; simp [w4, w5, vecAdd, vecSmul, stdBasis, c2, c3, c5, c8, c9, c10, mulK_zero, subK_self]

private theorem prod_step4 : evoMul ω11 (w4 (K := K)) w4 = w8 := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; rfl
  | 1 => rw [evoMul_ω11_1]; simp [w4, w8, vecAdd, stdBasis, c0, c1, c2, c3, c4, mulK_zero, zero_addK]
  | 2 => rw [evoMul_ω11_2]; simp [w4, w8, vecAdd, stdBasis, c1, c2, c3, c4, mulK_zero, zero_addK]
  | 3 => rw [evoMul_ω11_3]; simp [w4, w8, vecAdd, stdBasis, c1, c2, c3, c4, mulK_zero, zero_addK]
  | 4 => rw [evoMul_ω11_4]; simp [w4, w8, vecAdd, stdBasis, c2, c3, c4, addK_zero, one_mulK]
  | 5 =>
    rw [evoMul_ω11_5]
    simp [w4, w8, vecAdd, stdBasis, c2, c3, c4, c5, addK_zero, zero_addK,
          one_mulK, mulK_zero, subK_self]
  | 6 => rw [evoMul_ω11_6]; simp [w4, w8, vecAdd, stdBasis, c2, c3, c4, c6, mulK_zero, zero_addK]
  | 7 => rw [evoMul_ω11_7]; simp [w4, w8, vecAdd, stdBasis, c2, c3, c4, c5, c6, c7, mulK_zero, subK_self, zero_addK]
  | 8 => rw [evoMul_ω11_8]; simp [w4, w8, vecAdd, stdBasis, c2, c3, c4, c5, c6, c7, c8, mulK_zero, subK_self, zero_addK]
  | 9 => rw [evoMul_ω11_9]; simp [w4, w8, vecAdd, stdBasis, c2, c3, c4, c7, c9, mulK_zero, zero_addK]
  | 10 => rw [evoMul_ω11_10]; simp [w4, w8, vecAdd, stdBasis, c2, c3, c4, c8, c9, c10, mulK_zero, subK_self, zero_addK]

private theorem prod_step5 : evoMul ω11 (w8 (K := K)) w8 = w16 := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; simp [w16, vecAdd, stdBasis, c0, c5, c6, zero_addK]
  | 1 => rw [evoMul_ω11_1]; simp [w8, w16, vecAdd, stdBasis, c0, c1, c4, c5, c6, mulK_zero, zero_addK]
  | 2 => rw [evoMul_ω11_2]; simp [w8, w16, vecAdd, stdBasis, c1, c2, c4, c5, c6, mulK_zero, zero_addK]
  | 3 => rw [evoMul_ω11_3]; simp [w8, w16, vecAdd, stdBasis, c1, c3, c4, c5, c6, mulK_zero, zero_addK]
  | 4 => rw [evoMul_ω11_4]; simp [w8, w16, vecAdd, stdBasis, c2, c4, c5, c6, mulK_zero, zero_addK]
  | 5 =>
    rw [evoMul_ω11_5]
    simp [w8, w16, vecAdd, stdBasis, c2, c3, c4, c5, c6, mulK_zero, subK_self,
          zero_addK, one_mulK, addK_zero]
  | 6 => rw [evoMul_ω11_6]; simp [w8, w16, vecAdd, stdBasis, c4, c5, c6, one_mulK, zero_addK]
  | 7 => rw [evoMul_ω11_7]; simp [w8, w16, vecAdd, stdBasis, c4, c5, c6, c7, mulK_zero, subK_self, zero_addK]
  | 8 => rw [evoMul_ω11_8]; simp [w8, w16, vecAdd, stdBasis, c4, c5, c6, c7, c8, mulK_zero, subK_self, zero_addK]
  | 9 => rw [evoMul_ω11_9]; simp [w8, w16, vecAdd, stdBasis, c4, c5, c6, c7, c9, mulK_zero, zero_addK]
  | 10 => rw [evoMul_ω11_10]; simp [w8, w16, vecAdd, stdBasis, c4, c5, c6, c8, c9, c10, mulK_zero, subK_self, zero_addK]

private theorem prod_step6 : evoMul ω11 (w5 (K := K)) w16 = w21 := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; simp [w21, vecAdd, vecSmul, stdBasis, c0, c7, c8, zero_addK, mulK_zero]
  | 1 => rw [evoMul_ω11_1]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c0, c1, c5, c6, c7, c8, mulK_zero, zero_addK]
  | 2 => rw [evoMul_ω11_2]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c1, c2, c5, c6, c7, c8, mulK_zero, zero_addK]
  | 3 => rw [evoMul_ω11_3]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c1, c3, c5, c6, c7, c8, mulK_zero, zero_addK]
  | 4 => rw [evoMul_ω11_4]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c2, c4, c5, c6, c7, c8, mulK_zero, zero_addK]
  | 5 => rw [evoMul_ω11_5]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c2, c3, c4, c5, c6, c7, c8, mulK_zero, subK_self, zero_addK]
  | 6 => rw [evoMul_ω11_6]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c4, c5, c6, c7, c8, mulK_zero, zero_addK]
  | 7 =>
    rw [evoMul_ω11_7]
    simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, mulK_zero, zero_mulK,
          addK_zero, zero_addK, mulK_one, subK_zero]
  | 8 =>
    rw [evoMul_ω11_8]
    simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, mulK_zero, zero_mulK,
          addK_zero, zero_addK, mulK_one, subK_zero]
  | 9 => rw [evoMul_ω11_9]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, c9, mulK_zero, zero_addK]
  | 10 => rw [evoMul_ω11_10]; simp [w5, w16, w21, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, c9, c10, mulK_zero, subK_self, zero_addK]

private theorem prod_step7 : evoMul ω11 (w21 (K := K)) w21 = w42 := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; simp [w42, vecAdd, stdBasis, c0, c8, c9, c10, zero_addK]
  | 1 => rw [evoMul_ω11_1]; simp [w21, w42, vecAdd, vecSmul, stdBasis, c0, c1, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 2 => rw [evoMul_ω11_2]; simp [w21, w42, vecAdd, vecSmul, stdBasis, c1, c2, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 3 => rw [evoMul_ω11_3]; simp [w21, w42, vecAdd, vecSmul, stdBasis, c1, c3, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 4 => rw [evoMul_ω11_4]; simp [w21, w42, vecAdd, vecSmul, stdBasis, c2, c4, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 5 => rw [evoMul_ω11_5]; simp [w21, w42, vecAdd, vecSmul, stdBasis, c2, c3, c4, c5, c7, c8, c9, c10, mulK_zero, subK_self, zero_addK]
  | 6 => rw [evoMul_ω11_6]; simp [w21, w42, vecAdd, vecSmul, stdBasis, c4, c6, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 7 => rw [evoMul_ω11_7]; simp [w21, w42, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, c9, c10, mulK_zero, subK_self, zero_addK]
  | 8 =>
    rw [evoMul_ω11_8]
    simp [w21, w42, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, c9, c10, mulK_zero, subK_self,
          zero_addK, addK_zero, mulK_one, negK_mul_neg, one_mulK]
  | 9 =>
    rw [evoMul_ω11_9]
    simp [w21, w42, vecAdd, vecSmul, stdBasis, c7, c8, c9, c10, zero_addK, addK_zero,
          mulK_one, negK_mul_neg, one_mulK]
  | 10 =>
    rw [evoMul_ω11_10]
    simp [w21, w42, vecAdd, vecSmul, stdBasis, c7, c8, c9, c10, zero_addK, addK_zero,
          mulK_zero, mulK_one, negK_mul_neg, one_mulK, subK_zero]

private theorem prod_step8 : evoMul ω11 (w21 (K := K)) w42 = w63 := by
  funext i; rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rw [evoMul_ω11_0]; simp [w63, vecSmul, stdBasis, c0, c10, mulK_zero]
  | 1 => rw [evoMul_ω11_1]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c0, c1, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 2 => rw [evoMul_ω11_2]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c1, c2, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 3 => rw [evoMul_ω11_3]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c1, c3, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 4 => rw [evoMul_ω11_4]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c2, c4, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 5 => rw [evoMul_ω11_5]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c2, c3, c4, c5, c7, c8, c9, c10, mulK_zero, subK_self, zero_addK]
  | 6 => rw [evoMul_ω11_6]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c4, c6, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 7 => rw [evoMul_ω11_7]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, c9, c10, mulK_zero, subK_self, zero_addK]
  | 8 => rw [evoMul_ω11_8]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c5, c6, c7, c8, c9, c10, mulK_zero, subK_self, zero_addK]
  | 9 => rw [evoMul_ω11_9]; simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c7, c8, c9, c10, mulK_zero, zero_addK]
  | 10 =>
    rw [evoMul_ω11_10]
    simp [w21, w42, w63, vecAdd, vecSmul, stdBasis, c7, c8, c9, c10,
          zero_addK, addK_zero, mulK_zero, zero_mulK, mulK_one, subK_zero]

theorem E11_neg_e10_in_pow63 :
    InLowerPower (ω11 (K := K)) 63 (vecSmul (negK oneK) (stdBasis c10)) := by
  have h1_0 : InLowerPower (ω11 (K := K)) 1 (stdBasis c0) := InLowerPower.base _
  have h1_3 : InLowerPower (ω11 (K := K)) 1 (stdBasis c3) := InLowerPower.base _
  have h2 : InLowerPower (ω11 (K := K)) 2 w2 := by
    rw [← prod_step1]; exact InLowerPower.mul (by omega) (by omega) h1_0 h1_0
  have h4 : InLowerPower (ω11 (K := K)) 4 w4 := by
    rw [← prod_step2]; exact InLowerPower.mul (by omega) (by omega) h2 h2
  have h5 : InLowerPower (ω11 (K := K)) 5 w5 := by
    rw [← prod_step3]; exact InLowerPower.mul (by omega) (by omega) h1_3 h4
  have h8 : InLowerPower (ω11 (K := K)) 8 w8 := by
    rw [← prod_step4]; exact InLowerPower.mul (by omega) (by omega) h4 h4
  have h16 : InLowerPower (ω11 (K := K)) 16 w16 := by
    rw [← prod_step5]; exact InLowerPower.mul (by omega) (by omega) h8 h8
  have h21 : InLowerPower (ω11 (K := K)) 21 w21 := by
    rw [← prod_step6]; exact InLowerPower.mul (by omega) (by omega) h5 h16
  have h42 : InLowerPower (ω11 (K := K)) 42 w42 := by
    rw [← prod_step7]; exact InLowerPower.mul (by omega) (by omega) h21 h21
  have h63 : InLowerPower (ω11 (K := K)) 63 w63 := by
    rw [← prod_step8]; exact InLowerPower.mul (by omega) (by omega) h21 h42
  exact h63

end E11Coords

theorem E11_hasNilpotencyIndex {K : Type} [FieldK K] :
    HasNilpotencyIndex (ω11 (K := K)) (63 + 1) := by
  refine ⟨by omega, ?_, E11_pow64_eq_zero⟩
  refine ⟨vecSmul (negK oneK) (stdBasis c10), E11_neg_e10_in_pow63, ?_⟩
  intro h
  have h10 := congrFun h c10
  simp [vecSmul, stdBasis, vecZero, mulK_one] at h10
  exact neg_one_ne_zeroK h10

/-- Main Theorem 1: Over EVERY field `K` (finite or infinite, arbitrary characteristic),
    the 11-dimensional strictly upper triangular evolution algebra `E_11(K)` has
    nilpotency index `64 = 63 + 1`, refuting Conjecture 11 (`c:nilindex`). -/
theorem conjecture11_false_dim11 (K : Type) [FieldK K] :
    ∃ (ω : Fin 11 → Fin 11 → K),
      IsStrictlyUpperTriangular ω ∧
      HasNilpotencyIndex ω (63 + 1) ∧
      ¬ Conjecture11Condition 11 63 := by
  refine ⟨ω11, ω11_strictlyUpperTriangular, E11_hasNilpotencyIndex, ?_⟩
  have h := not_conjecture11_63_mul_pow2 0
  simpa using h

/-! ## Section 5: General Doubling Lemma and Counterexamples in Every Dimension `n ≥ 11` -/

section Doubling
variable {K : Type} [CommRingK K]

/-- Given an `(n+1)`-dimensional structure matrix `ω` whose last basis vector squares to `0`,
    `doubleMatrix ω` extends `ω` to dimension `n + 2` by setting `e_n^2 = e_{n+1}` and `e_{n+1}^2 = 0`. -/
def doubleMatrix {n : Nat} (ω : Fin (n + 1) → Fin (n + 1) → K)
    (i j : Fin (n + 2)) : K :=
  if hi : i.val < n + 1 then
    if hj : j.val < n + 1 then
      ω ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else
      if i.val = n then oneK else zeroK
  else
    zeroK

def projVec {n : Nat} (v : Fin (n + 2) → K) : Fin (n + 1) → K :=
  fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def liftVec {n : Nat} (v : Fin (n + 1) → K) : Fin (n + 2) → K :=
  fun i => if hi : i.val < n + 1 then v ⟨i.val, hi⟩ else zeroK

theorem doubleMatrix_strictlyUpperTriangular {n : Nat}
    (ω : Fin (n + 1) → Fin (n + 1) → K) (hω : IsStrictlyUpperTriangular ω) :
    IsStrictlyUpperTriangular (doubleMatrix ω) := by
  intro i j hij
  unfold doubleMatrix
  split
  · next hi =>
    split
    · next hj => exact hω ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · next hj =>
      have : j.val = n + 1 := by omega
      have : i.val ≥ n + 1 := by omega
      omega
  · rfl

theorem doubleMatrix_last_row_zero {n : Nat}
    (ω : Fin (n + 1) → Fin (n + 1) → K) (j : Fin (n + 2)) :
    doubleMatrix ω ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ j = zeroK := by
  unfold doubleMatrix
  simp

theorem projVec_evoMul {n : Nat} (ω : Fin (n + 1) → Fin (n + 1) → K)
    (u v : Fin (n + 2) → K) :
    projVec (evoMul (doubleMatrix ω) u v) = evoMul ω (projVec u) (projVec v) := by
  funext j
  unfold projVec evoMul
  conv => lhs; unfold finSum
  dsimp only
  have hlast : mulK (mulK (u ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
      (v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
      (doubleMatrix ω ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = zeroK := by
    rw [doubleMatrix_last_row_zero, mulK_zero]
  rw [hlast, addK_zero]
  apply finSum_ext
  intro i
  unfold doubleMatrix
  simp [i.isLt, j.isLt]

theorem doubleMatrix_evoMul_last {n : Nat} (ω : Fin (n + 1) → Fin (n + 1) → K)
    (u v : Fin (n + 2) → K) :
    evoMul (doubleMatrix ω) u v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
      mulK (u ⟨n, by omega⟩) (v ⟨n, by omega⟩) := by
  unfold evoMul
  rw [finSum_single ⟨n, by omega⟩]
  · unfold doubleMatrix
    simp [mulK_one]
  · intro i hi
    unfold doubleMatrix
    split
    · next hi1 =>
      have hne : i.val ≠ n := by
        intro heq; apply hi; exact Fin.ext heq
      simp [hne, mulK_zero]
    · simp [mulK_zero]

/-- Invariant for `doubleMatrix ω`:
    - for `m ≤ k`: `projVec v ∈ A^m`;
    - for `k + 1 ≤ m`: `projVec v = 0`;
    - for `2k + 1 ≤ m`: `v = 0`. -/
def DoubleInv {n : Nat} (ω : Fin (n + 1) → Fin (n + 1) → K) (k m : Nat)
    (v : Fin (n + 2) → K) : Prop :=
  (m ≤ k → InLowerPower ω m (projVec v)) ∧
  (k + 1 ≤ m → projVec v = vecZero (n + 1)) ∧
  (2 * k + 1 ≤ m → v = vecZero (n + 2))

theorem doubleMatrix_pow_zero {n : Nat} (ω : Fin (n + 1) → Fin (n + 1) → K)
    (k : Nat) (hk : 1 ≤ k)
    (hzero : ∀ v, InLowerPower ω (k + 1) v → v = vecZero (n + 1)) :
    ∀ v : Fin (n + 2) → K, InLowerPower (doubleMatrix ω) (2 * k + 1) v → v = vecZero (n + 2) := by
  have hinv : ∀ m v, InLowerPower (doubleMatrix ω) m v → DoubleInv ω k m v := by
    intro m v hv
    apply InLowerPower_ind (doubleMatrix ω) (DoubleInv ω k)
    · -- base (m = 1)
      intro u
      refine ⟨fun _ => InLowerPower.base _, fun h => by omega, fun h => by omega⟩
    · -- zero
      intro m
      refine ⟨fun _ => by
                have : projVec (vecZero (n + 2)) = (vecZero (n + 1) (K := K)) := rfl
                rw [this]; exact InLowerPower.zero m,
              fun _ => rfl, fun _ => rfl⟩
    · -- add
      intro m u w ⟨hu1, hu2, hu3⟩ ⟨hw1, hw2, hw3⟩
      refine ⟨fun h => InLowerPower.add (hu1 h) (hw1 h),
              fun h => by
                funext i
                have h1 := congrFun (hu2 h) i
                have h2 := congrFun (hw2 h) i
                simp [projVec, vecAdd, vecZero] at h1 h2 ⊢
                rw [h1, h2, zero_addK],
              fun h => by
                funext i
                have h1 := congrFun (hu3 h) i
                have h2 := congrFun (hw3 h) i
                simp [vecAdd, vecZero] at h1 h2 ⊢
                rw [h1, h2, zero_addK]⟩
    · -- smul
      intro m c u ⟨hu1, hu2, hu3⟩
      refine ⟨fun h => InLowerPower.smul c (hu1 h),
              fun h => by
                funext i
                have h1 := congrFun (hu2 h) i
                simp [projVec, vecSmul, vecZero] at h1 ⊢
                rw [h1, mulK_zero],
              fun h => by
                funext i
                have h1 := congrFun (hu3 h) i
                simp [vecSmul, vecZero] at h1 ⊢
                rw [h1, mulK_zero]⟩
    · -- mul
      intro i j u w hi hj ⟨hu1, hu2, _⟩ ⟨hw1, hw2, _⟩
      have hproj_zero : k + 1 ≤ i + j → projVec (evoMul (doubleMatrix ω) u w) = vecZero (n + 1) := by
        intro hge
        rw [projVec_evoMul]
        by_cases hi1 : k + 1 ≤ i
        · rw [hu2 hi1]
          funext r; unfold evoMul vecZero; apply finSum_eq_zero; intro s; simp [zero_mulK]
        · by_cases hj1 : k + 1 ≤ j
          · rw [hw2 hj1]
            funext r; unfold evoMul vecZero; apply finSum_eq_zero; intro s; simp [mulK_zero, zero_mulK]
          · have hi' : i ≤ k := by omega
            have hj' : j ≤ k := by omega
            have hmem : InLowerPower ω (i + j) (evoMul ω (projVec u) (projVec w)) :=
              InLowerPower.mul hi hj (hu1 hi') (hw1 hj')
            exact hzero _ (InLowerPower_mono ω (by omega) hge hmem)
      refine ⟨?_, hproj_zero, ?_⟩
      · intro hle
        rw [projVec_evoMul]
        exact InLowerPower.mul hi hj (hu1 (by omega)) (hw1 (by omega))
      · intro hge
        have hpz := hproj_zero (by omega)
        have hlast : evoMul (doubleMatrix ω) u w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = zeroK := by
          rw [doubleMatrix_evoMul_last]
          by_cases hi1 : k + 1 ≤ i
          · have hu_n := congrFun (hu2 hi1) ⟨n, Nat.lt_succ_self n⟩
            simp [projVec, vecZero] at hu_n
            rw [hu_n, zero_mulK]
          · have hj1 : k + 1 ≤ j := by omega
            have hw_n := congrFun (hw2 hj1) ⟨n, Nat.lt_succ_self n⟩
            simp [projVec, vecZero] at hw_n
            rw [hw_n, mulK_zero]
        funext r
        by_cases hr : r.val < n + 1
        · have hr' := congrFun hpz ⟨r.val, hr⟩
          exact hr'
        · have hreq : r = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext (by have := r.isLt; change r.val = n + 1; omega)
          subst hreq
          exact hlast
    · exact hv
  intro v hv
  exact (hinv (2 * k + 1) v hv).2.2 (Nat.le_refl _)

/-- Lifting lower-power membership from `ω` into `doubleMatrix ω` modulo the last coordinate. -/
theorem doubleMatrix_lift_mod_last {n : Nat} (ω : Fin (n + 1) → Fin (n + 1) → K)
    {m : Nat} {v : Fin (n + 1) → K} (hv : InLowerPower ω m v) :
    ∃ v' : Fin (n + 2) → K, InLowerPower (doubleMatrix ω) m v' ∧ projVec v' = v := by
  induction hv with
  | base u =>
    exact ⟨liftVec u, InLowerPower.base _, by funext i; simp [projVec, liftVec, i.isLt]⟩
  | zero m =>
    exact ⟨vecZero (n + 2), InLowerPower.zero m, rfl⟩
  | add _ _ ihu ihw =>
    rcases ihu with ⟨u', hu', hpu⟩
    rcases ihw with ⟨w', hw', hpw⟩
    refine ⟨vecAdd u' w', InLowerPower.add hu' hw', ?_⟩
    funext i; simp [projVec, vecAdd, ← hpu, ← hpw]
  | smul c _ ihu =>
    rcases ihu with ⟨u', hu', hpu⟩
    refine ⟨vecSmul c u', InLowerPower.smul c hu', ?_⟩
    funext i; simp [projVec, vecSmul, ← hpu]
  | mul hi hj _ _ ihu ihw =>
    rcases ihu with ⟨u', hu', hpu⟩
    rcases ihw with ⟨w', hw', hpw⟩
    refine ⟨evoMul (doubleMatrix ω) u' w', InLowerPower.mul hi hj hu' hw', ?_⟩
    rw [projVec_evoMul, hpu, hpw]

/-- If `c • e_n ∈ A^k`, then `c^2 • e_{n+1} ∈ B^{2k}` in `doubleMatrix ω`
    (assuming `A^{2k} = 0`, which holds whenever `2k ≥ k + 1`, i.e., `k ≥ 1`). -/
theorem doubleMatrix_last_basis_in_pow2k {n : Nat}
    (ω : Fin (n + 1) → Fin (n + 1) → K)
    (k : Nat) (hk : 1 ≤ k)
    (hzero : ∀ v, InLowerPower ω (k + 1) v → v = vecZero (n + 1))
    (c : K) (hc : InLowerPower ω k (vecSmul c (stdBasis ⟨n, Nat.lt_succ_self n⟩))) :
    InLowerPower (doubleMatrix ω) (2 * k)
      (vecSmul (mulK c c) (stdBasis ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) := by
  rcases doubleMatrix_lift_mod_last ω hc with ⟨v', hv', hproj⟩
  have hsq : InLowerPower (doubleMatrix ω) (k + k) (evoMul (doubleMatrix ω) v' v') :=
    InLowerPower.mul hk hk hv' hv'
  have heq : evoMul (doubleMatrix ω) v' v' =
      vecSmul (mulK c c) (stdBasis ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := by
    have hpz : projVec (evoMul (doubleMatrix ω) v' v') = vecZero (n + 1) := by
      rw [projVec_evoMul, hproj]
      have hmem : InLowerPower ω (k + k)
          (evoMul ω (vecSmul c (stdBasis ⟨n, Nat.lt_succ_self n⟩))
                    (vecSmul c (stdBasis ⟨n, Nat.lt_succ_self n⟩))) :=
        InLowerPower.mul hk hk hc hc
      exact hzero _ (InLowerPower_mono ω (by omega) (by omega) hmem)
    have hvn : v' ⟨n, by omega⟩ = c := by
      have h1 := congrFun hproj ⟨n, Nat.lt_succ_self n⟩
      simp [projVec, vecSmul, stdBasis, mulK_one] at h1
      exact h1
    funext r
    by_cases hr : r.val < n + 1
    · have hr' := congrFun hpz ⟨r.val, hr⟩
      have hne : r ≠ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simp [vecSmul, stdBasis, hne, mulK_zero]
      exact hr'
    · have hreq : r = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext (by have := r.isLt; change r.val = n + 1; omega)
      subst hreq
      rw [doubleMatrix_evoMul_last, hvn]
      simp [vecSmul, stdBasis, mulK_one]
  rw [show 2 * k = k + k by omega, ← heq]
  exact hsq

end Doubling

/-- Iterative doubling of `ω11` to dimension `10 + d + 1 = 11 + d` with nilpotency index `63 * 2^d + 1`. -/
def ωFamily {K : Type} [CommRingK K] : (d : Nat) → Fin (10 + d + 1) → Fin (10 + d + 1) → K
  | 0 => ω11
  | d + 1 => doubleMatrix (ωFamily d)

theorem ωFamily_props {K : Type} [FieldK K] (d : Nat) :
    IsStrictlyUpperTriangular (ωFamily (K := K) d) ∧
    (∃ c : K, c ≠ zeroK ∧
      InLowerPower (ωFamily (K := K) d) (63 * 2 ^ d)
        (vecSmul c (stdBasis ⟨10 + d, Nat.lt_succ_self (10 + d)⟩))) ∧
    (∀ v : Fin (10 + d + 1) → K,
      InLowerPower (ωFamily (K := K) d) (63 * 2 ^ d + 1) v → v = vecZero (10 + d + 1)) := by
  induction d with
  | zero =>
    refine ⟨ω11_strictlyUpperTriangular, ?_, E11_pow64_eq_zero⟩
    exact ⟨negK oneK, neg_one_ne_zeroK, E11_neg_e10_in_pow63⟩
  | succ d ih =>
    rcases ih with ⟨hsut, ⟨c, hcne, hcmem⟩, hzero⟩
    have hkge : 1 ≤ 63 * 2 ^ d := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    have hpow : 63 * 2 ^ (d + 1) = 2 * (63 * 2 ^ d) := by
      rw [Nat.pow_succ]; omega
    refine ⟨doubleMatrix_strictlyUpperTriangular (ωFamily d) hsut, ?_, ?_⟩
    · refine ⟨mulK c c, mul_ne_zeroK hcne hcne, ?_⟩
      rw [hpow]
      exact doubleMatrix_last_basis_in_pow2k (ωFamily d) (63 * 2 ^ d) hkge hzero c hcmem
    · rw [hpow]
      exact doubleMatrix_pow_zero (ωFamily d) (63 * 2 ^ d) hkge hzero

theorem ωFamily_hasNilpotencyIndex {K : Type} [FieldK K] (d : Nat) :
    HasNilpotencyIndex (ωFamily (K := K) d) (63 * 2 ^ d + 1) := by
  rcases ωFamily_props (K := K) d with ⟨_, ⟨c, hcne, hcmem⟩, hzero⟩
  refine ⟨by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega,
    ?_, hzero⟩
  refine ⟨vecSmul c (stdBasis ⟨10 + d, Nat.lt_succ_self (10 + d)⟩), by simpa using hcmem, ?_⟩
  intro h
  have hlast := congrFun h ⟨10 + d, Nat.lt_succ_self (10 + d)⟩
  simp [vecSmul, stdBasis, vecZero, mulK_one] at hlast
  exact hcne hlast

/-- Main Theorem 2: Conjecture 11 (`c:nilindex`) fails in EVERY dimension `n ≥ 11`
    over EVERY field `K` (finite or infinite, arbitrary characteristic). -/
theorem conjecture11_false_all_dim_ge_11 (K : Type) [FieldK K] (n : Nat) (hn : 11 ≤ n) :
    ∃ (ω : Fin n → Fin n → K) (k : Nat),
      IsStrictlyUpperTriangular ω ∧
      HasNilpotencyIndex ω (k + 1) ∧
      ¬ Conjecture11Condition n k := by
  have ⟨d, hd⟩ : ∃ d : Nat, n = 10 + d + 1 := ⟨n - 11, by omega⟩
  subst hd
  refine ⟨ωFamily d, 63 * 2 ^ d,
          (ωFamily_props d).1,
          ωFamily_hasNilpotencyIndex d, ?_⟩
  have h := not_conjecture11_63_mul_pow2 d
  have heq : 11 + d = 10 + d + 1 := by omega
  rw [← heq]
  exact h

/-- Main Theorem 3: Direct refutation of the "only if" direction of Conjecture 11 (`c:nilindex`)
    over every field `K`. -/
theorem conjecture11_refuted (K : Type) [FieldK K] :
    ¬ (∀ (n k : Nat) (ω : Fin n → Fin n → K),
        IsStrictlyUpperTriangular ω →
        HasNilpotencyIndex ω (k + 1) →
        Conjecture11Condition n k) := by
  intro hall
  rcases conjecture11_false_dim11 K with ⟨ω, hsut, hidx, hnot⟩
  exact hnot (hall 11 63 ω hsut hidx)

end EvolutionNilpotencySpectrum

/-! ## Section 6: Axiom Verification -/
#print axioms EvolutionNilpotencySpectrum.conjecture11_false_dim11
#print axioms EvolutionNilpotencySpectrum.conjecture11_false_all_dim_ge_11
#print axioms EvolutionNilpotencySpectrum.conjecture11_refuted
