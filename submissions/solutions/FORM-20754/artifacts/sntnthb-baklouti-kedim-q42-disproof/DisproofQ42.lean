/-
  Disproof of Question 4.2 from:
    Ali Baklouti and Imed Kedim,
    "Open problems in deformation theory of discontinuous groups acting on homogeneous spaces",
    Int. J. Open Problems Comput. Math., Vol. 6, No. 1, March 2013, pp. 115-131.

  Question 4.2 asks whether, for an exponential Lie group G, a connected Lie subgroup H,
  and a discontinuous subgroup Γ for G/H, the parameter space R(Γ, G, H) possesses a locally
  rigid homomorphism if and only if G ≅ Aff(ℝ) and H is maximal and non-normal in G.

  We construct an explicit 4-dimensional completely solvable (hence exponential) counterexample:
    G = Aff₀(K) × Aff₀(K)  (for K = ℝ, or any ordered field containing φ = (1+√5)/2),
    H = { ((s, 0), (s, 0)) | s > 0 }  (1-dimensional, non-normal, non-maximal),
    L = SOL = { ((a₁, b₁), (a₂, b₂)) ∈ G | a₁ a₂ = 1 }  (acts freely and properly on G/H),
    Γ = ℤ ⋉_A ℤ²  with A = [[1, 1], [1, 2]] ∈ SL₂(ℤ), embedded via ι : Γ → L ⊂ G.

  We prove in pure Init-only Lean 4 (zero external imports, zero custom axioms):
    1. G is not isomorphic to Aff₀(K) (even as abstract groups).
    2. H is neither normal nor maximal among proper subgroups of G.
    3. Γ is non-abelian; ι : Γ → G is an injective group homomorphism into L with discrete image.
    4. L (hence ι(Γ)) acts freely and properly on G/H.
    5. Rigidity: every homomorphism ρ : Γ → G in an explicit open neighborhood U
       of ι in Hom(Γ, G) is conjugate to ι by an explicit element g ∈ G.
    6. Non-vacuity: we explicitly construct the ordered field ℚ(√5) with φ = (1+√5)/2
       satisfying all axioms of OrderedFieldWithPhi, and instantiate the full theorem on it.
-/

namespace Form20754

/-! ## Section 1: Ordered Field Containing the Golden Ratio φ -/

structure OrderedFieldWithPhi (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  phi : K
  phi_sq : mul phi phi = add phi one
  one_lt_phi : lt one phi

section FieldLemmas

variable {K : Type} (F : OrderedFieldWithPhi K)

def fsub (a b : K) : K := F.add a (F.neg b)
def fle (a b : K) : Prop := F.lt a b ∨ a = b

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : F.add b a = F.add c a) : b = c := by
  rw [F.add_comm b a, F.add_comm c a] at h
  exact add_left_cancel F h

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel F h

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : F.neg a = b := by
  have h1 : F.add a (F.neg a) = F.add a b := by rw [add_right_neg, h]
  exact add_left_cancel F h1

theorem neg_neg (a : K) : F.neg (F.neg a) = a :=
  neg_eq_of_add_eq_zero F (F.add_left_neg a)

theorem neg_zero : F.neg F.zero = F.zero :=
  neg_eq_of_add_eq_zero F (F.zero_add F.zero)

theorem neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply neg_eq_of_add_eq_zero F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a), add_right_neg, add_zero, add_right_neg]

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  symm; apply neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem mul_left_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul b a = F.mul c a) : b = c := by
  rw [F.mul_comm b a, F.mul_comm c a] at h
  exact mul_left_cancel F ha h

theorem inv_one : F.inv F.one = F.one := by
  apply mul_left_cancel F (fun h => F.zero_ne_one h.symm)
  rw [F.mul_inv_cancel _ (fun h => F.zero_ne_one h.symm), F.one_mul]

theorem mul_eq_zero {a b : K} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  cases F.lt_total a F.zero with
  | inl ha =>
    have hne : a ≠ F.zero := fun heq => F.lt_irrefl _ (heq ▸ ha)
    right; exact mul_left_cancel F hne (by rw [h, mul_zero])
  | inr h1 =>
    cases h1 with
    | inl heq => exact Or.inl heq
    | inr ha =>
      have hne : a ≠ F.zero := fun heq => F.lt_irrefl _ (heq ▸ ha)
      right; exact mul_left_cancel F hne (by rw [h, mul_zero])

theorem sub_self (a : K) : fsub F a a = F.zero := add_right_neg F a

theorem sub_eq_zero {a b : K} (h : fsub F a b = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  dsimp [fsub] at h1
  rw [F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at h1
  exact h1

theorem eq_sub_iff_add_eq {a b c : K} : a = fsub F b c ↔ F.add a c = b := by
  constructor
  · intro h; rw [h]; dsimp [fsub]; rw [F.add_assoc, F.add_left_neg, add_zero]
  · intro h; apply add_right_cancel F (a := c); rw [h]; dsimp [fsub]; rw [F.add_assoc, F.add_left_neg, add_zero]

theorem lt_asymm {a b : K} (h1 : F.lt a b) (h2 : F.lt b a) : False :=
  F.lt_irrefl a (F.lt_trans a b a h1 h2)

theorem ne_of_lt {a b : K} (h : F.lt a b) : a ≠ b :=
  fun heq => F.lt_irrefl a (heq ▸ h)

theorem ne_of_gt {a b : K} (h : F.lt b a) : a ≠ b :=
  fun heq => F.lt_irrefl b (heq ▸ h)

theorem add_lt_add_right {a b : K} (c : K) (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left a b c h

theorem neg_pos_of_neg {a : K} (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.add_lt_add_left a F.zero (F.neg a) h
  rw [F.add_left_neg, add_zero] at h1
  exact h1

theorem neg_neg_of_pos {a : K} (h : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have h1 := F.add_lt_add_left F.zero a (F.neg a) h
  rw [add_zero, F.add_left_neg] at h1
  exact h1

theorem neg_lt_neg {a b : K} (h : F.lt a b) : F.lt (F.neg b) (F.neg a) := by
  have h1 := F.add_lt_add_left a b (F.neg b) h
  rw [F.add_left_neg] at h1
  have h2 := add_lt_add_right F (F.neg a) h1
  rw [F.add_assoc, add_right_neg, add_zero, F.zero_add] at h2
  exact h2

theorem zero_lt_one : F.lt F.zero F.one := by
  cases F.lt_total F.zero F.one with
  | inl h => exact h
  | inr h =>
    cases h with
    | inl heq => exact False.elim (F.zero_ne_one heq)
    | inr hlt =>
      have hneg := neg_pos_of_neg F hlt
      have hsq := F.mul_pos (F.neg F.one) (F.neg F.one) hneg hneg
      rw [neg_mul_neg, F.one_mul] at hsq
      exact hsq

theorem inv_pos {a : K} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne : a ≠ F.zero := ne_of_gt F ha
  cases F.lt_total F.zero (F.inv a) with
  | inl h => exact h
  | inr h =>
    cases h with
    | inl heq =>
      have h1 := F.mul_inv_cancel a hne
      rw [← heq, mul_zero] at h1
      exact False.elim (F.zero_ne_one h1)
    | inr hlt =>
      have hnp := neg_pos_of_neg F hlt
      have hp := F.mul_pos a (F.neg (F.inv a)) ha hnp
      rw [mul_neg, F.mul_inv_cancel a hne] at hp
      have h1 := neg_neg_of_pos F (zero_lt_one F)
      exact False.elim (lt_asymm F hp h1)

theorem mul_lt_mul_of_pos_left {a b c : K} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  have hsub : F.lt F.zero (fsub F b a) := by
    have h1 := F.add_lt_add_left a b (F.neg a) h
    rw [F.add_left_neg, F.add_comm] at h1
    exact h1
  have hp := F.mul_pos c (fsub F b a) hc hsub
  dsimp [fsub] at hp
  rw [F.left_distrib, mul_neg] at hp
  have h2 := add_lt_add_right F (F.mul c a) hp
  rw [F.zero_add, F.add_assoc, F.add_left_neg, add_zero] at h2
  exact h2

theorem mul_lt_mul_of_pos_right {a b c : K} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left F h hc

theorem le_refl (a : K) : fle F a a := Or.inr rfl

theorem le_trans {a b c : K} (h1 : fle F a b) (h2 : fle F b c) : fle F a c := by
  cases h1 with
  | inl h1 =>
    cases h2 with
    | inl h2 => exact Or.inl (F.lt_trans a b c h1 h2)
    | inr h2 => rw [← h2]; exact Or.inl h1
  | inr h1 => rw [h1]; exact h2

theorem add_le_add {a b c d : K} (h1 : fle F a b) (h2 : fle F c d) :
    fle F (F.add a c) (F.add b d) := by
  cases h1 with
  | inl h1 =>
    cases h2 with
    | inl h2 =>
      exact Or.inl (F.lt_trans _ _ _ (add_lt_add_right F c h1) (F.add_lt_add_left c d b h2))
    | inr h2 => rw [h2]; exact Or.inl (add_lt_add_right F d h1)
  | inr h1 =>
    rw [h1]
    cases h2 with
    | inl h2 => exact Or.inl (F.add_lt_add_left c d b h2)
    | inr h2 => rw [h2]; exact Or.inr rfl

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : fle F a b) (hc : fle F F.zero c) :
    fle F (F.mul c a) (F.mul c b) := by
  cases hc with
  | inl hcp =>
    cases h with
    | inl hlt => exact Or.inl (mul_lt_mul_of_pos_left F hlt hcp)
    | inr heq => rw [heq]; exact Or.inr rfl
  | inr hc0 =>
    rw [← hc0, zero_mul, zero_mul]; exact Or.inr rfl

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : fle F a b) (hc : fle F F.zero c) :
    fle F (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left F h hc

theorem mul_le_mul_nonneg {a b c d : K} (ha : fle F F.zero a) (hc : fle F F.zero c)
    (hab : fle F a b) (hcd : fle F c d) : fle F (F.mul a c) (F.mul b d) := by
  have hb : fle F F.zero b := le_trans F ha hab
  exact le_trans F (mul_le_mul_of_nonneg_right F hab hc) (mul_le_mul_of_nonneg_left F hcd hb)

theorem inv_le_inv {a b : K} (ha : F.lt F.zero a) (hab : fle F a b) :
    fle F (F.inv b) (F.inv a) := by
  have hb : F.lt F.zero b := by
    cases hab with
    | inl h => exact F.lt_trans _ _ _ ha h
    | inr h => rw [← h]; exact ha
  cases hab with
  | inr heq => rw [heq]; exact Or.inr rfl
  | inl hlt =>
    left
    have h1 := mul_lt_mul_of_pos_left F hlt (inv_pos F ha)
    rw [inv_mul_cancel F (ne_of_gt F ha)] at h1
    have h2 := mul_lt_mul_of_pos_right F h1 (inv_pos F hb)
    rw [F.one_mul, F.mul_assoc, F.mul_inv_cancel b (ne_of_gt F hb), mul_one] at h2
    exact h2

theorem sq_eq_one_of_pos {a : K} (ha : F.lt F.zero a) (hsq : F.mul a a = F.one) : a = F.one := by
  cases F.lt_total a F.one with
  | inl hlt =>
    have h1 := mul_lt_mul_of_pos_left F hlt ha
    rw [mul_one] at h1
    have h2 := F.lt_trans _ _ _ h1 hlt
    rw [hsq] at h2
    exact False.elim (F.lt_irrefl _ h2)
  | inr h =>
    cases h with
    | inl heq => exact heq
    | inr hgt =>
      have h1 := mul_lt_mul_of_pos_left F hgt ha
      rw [mul_one] at h1
      have h2 := F.lt_trans _ _ _ hgt h1
      rw [hsq] at h2
      exact False.elim (F.lt_irrefl _ h2)

theorem sq_le_sq_imp_le {a b : K} (ha : F.lt F.zero a) (hb : F.lt F.zero b)
    (h : fle F (F.mul a a) (F.mul b b)) : fle F a b := by
  cases F.lt_total a b with
  | inl hlt => exact Or.inl hlt
  | inr h1 =>
    cases h1 with
    | inl heq => exact Or.inr heq
    | inr hgt =>
      have hba : F.lt (F.mul b b) (F.mul a a) :=
        F.lt_trans _ _ _ (mul_lt_mul_of_pos_left F hgt hb) (mul_lt_mul_of_pos_right F hgt ha)
      cases h with
      | inl hlt => exact False.elim (lt_asymm F hlt hba)
      | inr heq => exact False.elim (F.lt_irrefl _ (heq ▸ hba))

/-! Canonical map ℤ → K and golden-ratio powers -/

def ofNat : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

def ofInt : Int → K
  | Int.ofNat n => ofNat F n
  | Int.negSucc n => F.neg (ofNat F (n + 1))

theorem ofNat_add (m n : Nat) : ofNat F (m + n) = F.add (ofNat F m) (ofNat F n) := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, ofNat, ih, ofNat, F.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat F (m * n) = F.mul (ofNat F m) (ofNat F n) := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, F.left_distrib, mul_one]

theorem ofInt_zero : ofInt F 0 = F.zero := rfl
theorem ofInt_one : ofInt F 1 = F.one := by simp [ofInt, ofNat, F.zero_add]

theorem ofInt_neg (x : Int) : ofInt F (-x) = F.neg (ofInt F x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [ofInt, ofNat, neg_zero]
    | succ k => rfl
  | negSucc k =>
    change ofNat F (k + 1) = F.neg (F.neg (ofNat F (k + 1)))
    rw [neg_neg]

theorem ofInt_ofNat_sub (m n : Nat) :
    ofInt F ((m : Int) - (n : Int)) = fsub F (ofNat F m) (ofNat F n) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have h1 : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [h1]
    change ofNat F (m - n) = fsub F (ofNat F m) (ofNat F n)
    rw [eq_sub_iff_add_eq, ← ofNat_add, ← hm]
  · have hlt : m < n := Nat.lt_of_not_le h
    have hn : n = (n - m) + m := (Nat.sub_add_cancel (Nat.le_of_lt hlt)).symm
    have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
    have h1 : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [h1]
    change F.neg (ofNat F (n - m - 1 + 1)) = fsub F (ofNat F m) (ofNat F n)
    have hsub1 : n - m - 1 + 1 = n - m := Nat.sub_add_cancel hpos
    rw [hsub1, eq_sub_iff_add_eq]
    have h2 : ofNat F n = F.add (ofNat F (n - m)) (ofNat F m) := by rw [← ofNat_add, ← hn]
    rw [h2, ← F.add_assoc, F.add_left_neg, F.zero_add]

theorem ofInt_add (x y : Int) : ofInt F (x + y) = F.add (ofInt F x) (ofInt F y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change ofNat F (m + n) = F.add (ofNat F m) (ofNat F n)
      exact ofNat_add F m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h, ofInt_ofNat_sub]; rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h, ofInt_ofNat_sub, F.add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change F.neg (ofNat F (m + n + 1 + 1)) = F.add (F.neg (ofNat F (m + 1))) (F.neg (ofNat F (n + 1)))
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, ofNat_add, neg_add]

theorem ofInt_mul (x y : Int) : ofInt F (x * y) = F.mul (ofInt F x) (ofInt F y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change ofNat F (m * n) = F.mul (ofNat F m) (ofNat F n)
      exact ofNat_mul F m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h, ofInt_neg]
      change F.neg (ofNat F (m * (n + 1))) = F.mul (ofNat F m) (F.neg (ofNat F (n + 1)))
      rw [ofNat_mul, mul_neg]
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h, ofInt_neg]
      change F.neg (ofNat F ((m + 1) * n)) = F.mul (F.neg (ofNat F (m + 1))) (ofNat F n)
      rw [ofNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl
      rw [h]
      change ofNat F ((m + 1) * (n + 1)) = F.mul (F.neg (ofNat F (m + 1))) (F.neg (ofNat F (n + 1)))
      rw [ofNat_mul, neg_mul_neg]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : F.lt F.zero (ofNat F n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [ofNat, F.zero_add]; exact zero_lt_one F
    | succ j =>
      have hj := ih (Nat.succ_pos j)
      change F.lt F.zero (F.add (ofNat F (j + 1)) F.one)
      have h1 := F.add_lt_add_left F.zero F.one (ofNat F (j + 1)) (zero_lt_one F)
      rw [add_zero] at h1
      exact F.lt_trans _ _ _ hj h1

theorem ofInt_pos {x : Int} (hx : 0 < x) : F.lt F.zero (ofInt F x) := by
  cases x with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at hx
    exact ofNat_pos F (by omega)
  | negSucc _ => omega

theorem ofInt_injective {x y : Int} (h : ofInt F x = ofInt F y) : x = y := by
  have hsub : ofInt F (x - y) = F.zero := by
    have h1 : x - y = x + (-y) := by omega
    rw [h1, ofInt_add, ofInt_neg, h, add_right_neg]
  by_cases hlt : 0 < x - y
  · exact False.elim (F.lt_irrefl _ (hsub ▸ ofInt_pos F hlt))
  · by_cases hgt : 0 < y - x
    · have h2 : ofInt F (y - x) = F.zero := by
        have h3 : y - x = -(x - y) := by omega
        rw [h3, ofInt_neg, hsub, neg_zero]
      exact False.elim (F.lt_irrefl _ (h2 ▸ ofInt_pos F hgt))
    · omega

/-! Golden ratio conjugates and powers -/

def phiBar : K := fsub F F.one F.phi
def phi2 : K := F.add F.phi F.one
def phiBar2 : K := F.add (phiBar F) F.one

theorem phi2_eq_sq : phi2 F = F.mul F.phi F.phi := F.phi_sq.symm

theorem phiBar_sq : F.mul (phiBar F) (phiBar F) = phiBar2 F := by
  dsimp [phiBar, phiBar2, fsub]
  rw [F.left_distrib, right_distrib, right_distrib, F.one_mul, mul_one,
      mul_neg, neg_mul_neg, F.one_mul, F.phi_sq]
  rw [← F.add_assoc (F.neg F.phi) F.phi F.one, F.add_left_neg, F.zero_add]

theorem phi_mul_phiBar : F.mul F.phi (phiBar F) = F.neg F.one := by
  dsimp [phiBar, fsub]
  rw [F.left_distrib, mul_one, mul_neg, F.phi_sq, neg_add,
      ← F.add_assoc, add_right_neg, F.zero_add]

theorem phi2_mul_phiBar2 : F.mul (phi2 F) (phiBar2 F) = F.one := by
  rw [phi2_eq_sq, ← phiBar_sq]
  have hrearr : F.mul (F.mul F.phi F.phi) (F.mul (phiBar F) (phiBar F)) =
      F.mul (F.mul F.phi (phiBar F)) (F.mul F.phi (phiBar F)) := by
    rw [F.mul_assoc, ← F.mul_assoc F.phi (phiBar F), F.mul_comm F.phi (phiBar F),
        F.mul_assoc (phiBar F), ← F.mul_assoc]
    rw [F.mul_comm (phiBar F) F.phi]
  rw [hrearr, phi_mul_phiBar, neg_mul_neg, F.one_mul]

theorem zero_lt_phi : F.lt F.zero F.phi :=
  F.lt_trans _ _ _ (zero_lt_one F) F.one_lt_phi

theorem one_lt_phi2 : F.lt F.one (phi2 F) := by
  dsimp [phi2]
  have h := add_lt_add_right F F.one (zero_lt_phi F)
  rw [F.zero_add] at h
  exact h

theorem zero_lt_phi2 : F.lt F.zero (phi2 F) :=
  F.lt_trans _ _ _ (zero_lt_one F) (one_lt_phi2 F)

theorem zero_lt_phiBar2 : F.lt F.zero (phiBar2 F) := by
  have hne : phi2 F ≠ F.zero := ne_of_gt F (zero_lt_phi2 F)
  have hinv : phiBar2 F = F.inv (phi2 F) := by
    apply mul_left_cancel F hne
    rw [phi2_mul_phiBar2, F.mul_inv_cancel _ hne]
  rw [hinv]; exact inv_pos F (zero_lt_phi2 F)

theorem phiBar2_lt_one : F.lt (phiBar2 F) F.one := by
  have h := mul_lt_mul_of_pos_right F (one_lt_phi2 F) (zero_lt_phiBar2 F)
  rw [F.one_mul, phi2_mul_phiBar2] at h
  exact h

theorem quadratic_roots {a : K}
    (hq : F.add (F.mul a a) (F.add (F.neg (F.mul (ofNat F 3) a)) F.one) = F.zero) :
    a = phi2 F ∨ a = phiBar2 F := by
  have hsum : F.add (phi2 F) (phiBar2 F) = ofNat F 3 := by
    dsimp [phi2, phiBar2, phiBar, fsub]
    have h3 : ofNat F 3 = F.add (F.add F.one F.one) F.one := by simp [ofNat, F.zero_add]
    rw [h3]
    -- (phi + 1) + ((1 + -phi) + 1) = (1 + 1) + 1
    rw [F.add_comm F.phi F.one, F.add_assoc F.one F.phi,
        ← F.add_assoc F.phi (F.add F.one (F.neg F.phi)) F.one,
        F.add_comm F.one (F.neg F.phi), ← F.add_assoc F.phi (F.neg F.phi) F.one,
        add_right_neg, F.zero_add, F.add_assoc]
  have hprod : F.mul (fsub F a (phi2 F)) (fsub F a (phiBar2 F)) = F.zero := by
    dsimp [fsub]
    rw [F.left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul_neg,
        phi2_mul_phiBar2, F.mul_comm (phi2 F) a]
    -- (a*a + -(a*phi2)) + (-(a*phiBar2) + 1) = a*a + (-(3*a) + 1)
    rw [F.add_assoc (F.mul a a), ← F.add_assoc (F.neg (F.mul a (phi2 F))),
        ← neg_add, ← F.left_distrib, hsum, F.mul_comm a (ofNat F 3)]
    exact hq
  cases mul_eq_zero F hprod with
  | inl h1 => exact Or.inl (sub_eq_zero F h1)
  | inr h2 => exact Or.inr (sub_eq_zero F h2)

/-! Integer powers of positive elements in K -/

def powNat (a : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul (powNat a n) a

def powInt (a : K) : Int → K
  | Int.ofNat n => powNat F a n
  | Int.negSucc n => F.inv (powNat F a (n + 1))

theorem powNat_pos {a : K} (ha : F.lt F.zero a) (n : Nat) : F.lt F.zero (powNat F a n) := by
  induction n with
  | zero => exact zero_lt_one F
  | succ k ih => exact F.mul_pos _ _ ih ha

theorem powInt_pos {a : K} (ha : F.lt F.zero a) (k : Int) : F.lt F.zero (powInt F a k) := by
  cases k with
  | ofNat n => exact powNat_pos F ha n
  | negSucc n => exact inv_pos F (powNat_pos F ha (n + 1))

theorem powNat_add (a : K) (m n : Nat) :
    powNat F a (m + n) = F.mul (powNat F a m) (powNat F a n) := by
  induction n with
  | zero => simp [powNat, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, powNat, ih, powNat, F.mul_assoc]

theorem powNat_inv_mul {a : K} (ha : a ≠ F.zero) (m n : Nat) :
    powInt F a ((m : Int) - (n : Int)) = F.mul (powNat F a m) (F.inv (powNat F a n)) := by
  have hne : ∀ k, powNat F a k ≠ F.zero := by
    intro k; induction k with
    | zero => exact fun h => F.zero_ne_one h.symm
    | succ j ih =>
      intro h; cases mul_eq_zero F h with
      | inl h1 => exact ih h1
      | inr h2 => exact ha h2
  by_cases hle : n ≤ m
  · have h1 : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [h1]
    change powNat F a (m - n) = F.mul (powNat F a m) (F.inv (powNat F a n))
    apply mul_right_cancel F (hne n)
    rw [F.mul_assoc, inv_mul_cancel F (hne n), mul_one, ← powNat_add, Nat.sub_add_cancel hle]
  · have hlt : m < n := Nat.lt_of_not_le hle
    have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
    have h1 : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [h1]
    change F.inv (powNat F a (n - m - 1 + 1)) = F.mul (powNat F a m) (F.inv (powNat F a n))
    rw [Nat.sub_add_cancel hpos]
    apply mul_right_cancel F (hne n)
    rw [F.mul_assoc, inv_mul_cancel F (hne n), mul_one]
    have hpow_n : powNat F a n = F.mul (powNat F a (n - m)) (powNat F a m) := by
      rw [← powNat_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    rw [hpow_n, ← F.mul_assoc, inv_mul_cancel F (hne (n - m)), F.one_mul]

theorem powInt_add {a : K} (ha : a ≠ F.zero) (x y : Int) :
    powInt F a (x + y) = F.mul (powInt F a x) (powInt F a y) := by
  have hne : ∀ k, powNat F a k ≠ F.zero := by
    intro k; induction k with
    | zero => exact fun h => F.zero_ne_one h.symm
    | succ j ih =>
      intro h; cases mul_eq_zero F h with
      | inl h1 => exact ih h1
      | inr h2 => exact ha h2
  have hinv_mul : ∀ u v, u ≠ F.zero → v ≠ F.zero → F.inv (F.mul u v) = F.mul (F.inv u) (F.inv v) := by
    intro u v hu hv
    have huv : F.mul u v ≠ F.zero := fun h => by
      cases mul_eq_zero F h with
      | inl h1 => exact hu h1
      | inr h2 => exact hv h2
    apply mul_left_cancel F huv
    rw [F.mul_inv_cancel _ huv]
    rw [F.mul_assoc, ← F.mul_assoc v, F.mul_comm v (F.inv u), F.mul_assoc (F.inv u),
        F.mul_inv_cancel v hv, mul_one, F.mul_inv_cancel u hu]
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change powNat F a (m + n) = F.mul (powNat F a m) (powNat F a n)
      exact powNat_add F a m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h, powNat_inv_mul F ha]; rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h, powNat_inv_mul F ha, F.mul_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change F.inv (powNat F a (m + n + 1 + 1)) = F.mul (F.inv (powNat F a (m + 1))) (F.inv (powNat F a (n + 1)))
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, powNat_add, hinv_mul _ _ (hne (m + 1)) (hne (n + 1))]

theorem powInt_inv_base {a b : K} (hab : F.mul a b = F.one) (k : Int) :
    F.mul (powInt F a k) (powInt F b k) = F.one := by
  have hnat : ∀ n, F.mul (powNat F a n) (powNat F b n) = F.one := by
    intro n; induction n with
    | zero => exact F.one_mul F.one
    | succ j ih =>
      simp only [powNat]
      rw [F.mul_assoc, ← F.mul_assoc a, F.mul_comm a (powNat F b j), F.mul_assoc (powNat F b j),
          hab, mul_one, ih]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change F.mul (F.inv (powNat F a (n + 1))) (F.inv (powNat F b (n + 1))) = F.one
    have ha : powNat F a (n + 1) ≠ F.zero := fun h => by
      have := hnat (n + 1); rw [h, zero_mul] at this; exact F.zero_ne_one this
    have hb : powNat F b (n + 1) ≠ F.zero := fun h => by
      have := hnat (n + 1); rw [h, mul_zero] at this; exact F.zero_ne_one this
    apply mul_left_cancel F ha
    rw [← F.mul_assoc, F.mul_inv_cancel _ ha, F.one_mul, mul_one]
    apply mul_right_cancel F hb
    rw [inv_mul_cancel F hb, hnat (n + 1)]

/-! Irrationality of φ over ℤ (for injectivity & discreteness of Γ) -/

theorem int_sq_ne_five_mul_sq (a b : Int) (hb : b ≠ 0) : a * a ≠ 5 * (b * b) := by
  suffices ∀ n : Nat, ∀ x y : Int, y.natAbs = n → y ≠ 0 → x * x ≠ 5 * (y * y) by
    exact this b.natAbs a b rfl hb
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y hny hy hsq
    have hx5 : x % 5 = 0 := by
      have hmod : (x * x) % 5 = 0 := by rw [hsq]; omega
      have h1 : (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := Int.mul_emod x x 5
      rw [h1] at hmod
      have hlt : 0 ≤ x % 5 ∧ x % 5 < 5 := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
      have hcases : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h] at hmod <;> omega
    have hx_eq : x = 5 * (x / 5) := by omega
    let x' := x / 5
    have hsq2 : y * y = 5 * (x' * x') := by
      have h25 : 25 * (x' * x') = 5 * (y * y) := by
        calc 25 * (x' * x') = (5 * 5) * (x' * x') := rfl
          _ = 5 * (5 * (x' * x')) := Int.mul_assoc 5 5 (x' * x')
          _ = 5 * (x' * (5 * x')) := by rw [← Int.mul_assoc 5 x' x', Int.mul_comm 5 x', Int.mul_assoc x' 5 x', Int.mul_comm x' 5]
          _ = (5 * x') * (5 * x') := (Int.mul_assoc 5 x' (5 * x')).symm
          _ = x * x := by rw [← hx_eq]
          _ = 5 * (y * y) := hsq
      omega
    have hx'_ne : x' ≠ 0 := by
      intro h0
      have : y * y = 0 := by rw [h0] at hsq2; omega
      have : y = 0 := by
        cases Int.mul_eq_zero.mp this with
        | inl h => exact h
        | inr h => exact h
      exact hy this
    have hlt_abs : x'.natAbs < y.natAbs := by
      have h5 : 5 * (x'.natAbs * x'.natAbs) = y.natAbs * y.natAbs := by
        have hnat : Int.ofNat (y.natAbs * y.natAbs) = Int.ofNat (5 * (x'.natAbs * x'.natAbs)) := by
          have hy2 : y * y = Int.ofNat (y.natAbs * y.natAbs) := (Int.natAbs_mul_self).symm
          have hx2 : x' * x' = Int.ofNat (x'.natAbs * x'.natAbs) := (Int.natAbs_mul_self).symm
          rw [← hy2, hsq2, hx2]; rfl
        exact (Int.ofNat.inj hnat).symm
      have hpos : 0 < x'.natAbs := Int.natAbs_pos.mpr hx'_ne
      have hpos2 : 0 < x'.natAbs * x'.natAbs := Nat.mul_pos hpos hpos
      have hsq_lt : x'.natAbs * x'.natAbs < y.natAbs * y.natAbs := by omega
      by_cases hge : y.natAbs ≤ x'.natAbs
      · have := Nat.mul_le_mul hge hge; omega
      · omega
    exact ih x'.natAbs (hny ▸ hlt_abs) y x' rfl hx'_ne hsq2

theorem norm_int_phi_ne_zero (m n : Int) (hne : m ≠ 0 ∨ n ≠ 0) :
    m * m + m * n - n * n ≠ 0 := by
  intro h
  have h4 : (2 * m + n) * (2 * m + n) = 5 * (n * n) := by
    have h1 : (2 * m + n) * (2 * m + n) = 4 * (m * m) + 4 * (m * n) + n * n := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : 2 * m * (2 * m) = 4 * (m * m) := by
        rw [Int.mul_assoc, ← Int.mul_assoc m 2 m, Int.mul_comm m 2, Int.mul_assoc 2, ← Int.mul_assoc]; rfl
      have a2 : 2 * m * n = 2 * (m * n) := Int.mul_assoc 2 m n
      have a3 : n * (2 * m) = 2 * (m * n) := by
        rw [Int.mul_comm n (2 * m), Int.mul_assoc]
      rw [a1, a2, a3]; omega
    rw [h1]; omega
  by_cases hn : n = 0
  · rw [hn] at h
    have : m * m = 0 := by omega
    have hm : m = 0 := by
      cases Int.mul_eq_zero.mp this with
      | inl h1 => exact h1
      | inr h1 => exact h1
    cases hne with
    | inl h1 => exact h1 hm
    | inr h1 => exact h1 hn
  · exact int_sq_ne_five_mul_sq (2 * m + n) n hn h4

theorem norm_int_phi_eq (m n : Int) :
    F.mul (F.add (ofInt F m) (F.mul (ofInt F n) F.phi))
          (F.add (ofInt F m) (F.mul (ofInt F n) (phiBar F))) =
    ofInt F (m * m + m * n - n * n) := by
  have hsum : F.add F.phi (phiBar F) = F.one := by
    dsimp [phiBar, fsub]
    rw [F.add_comm F.one, ← F.add_assoc, add_right_neg, F.zero_add]
  rw [F.left_distrib, right_distrib, right_distrib]
  have t1 : F.mul (F.mul (ofInt F n) F.phi) (ofInt F m) = F.mul (F.mul (ofInt F m) (ofInt F n)) F.phi := by
    rw [F.mul_comm _ (ofInt F m), ← F.mul_assoc]
  have t2 : F.mul (ofInt F m) (F.mul (ofInt F n) (phiBar F)) = F.mul (F.mul (ofInt F m) (ofInt F n)) (phiBar F) := by
    rw [← F.mul_assoc]
  have t3 : F.mul (F.mul (ofInt F n) F.phi) (F.mul (ofInt F n) (phiBar F)) =
      F.neg (F.mul (ofInt F n) (ofInt F n)) := by
    rw [F.mul_assoc, ← F.mul_assoc F.phi, F.mul_comm F.phi (ofInt F n), F.mul_assoc (ofInt F n),
        phi_mul_phiBar, ← F.mul_assoc, mul_neg, mul_one]
  rw [t1, t2, t3]
  rw [F.add_assoc, ← F.add_assoc (F.mul (F.mul (ofInt F m) (ofInt F n)) F.phi),
      ← F.left_distrib, hsum, mul_one, ← F.add_assoc]
  have hsub : m * m + m * n - n * n = (m * m + m * n) + (-(n * n)) := by omega
  rw [hsub, ofInt_add, ofInt_add, ofInt_neg, ofInt_mul, ofInt_mul, ofInt_mul]

theorem int_phi_eq_zero (m n : Int)
    (h : F.add (ofInt F m) (F.mul (ofInt F n) F.phi) = F.zero) : m = 0 ∧ n = 0 := by
  by_cases hne : m ≠ 0 ∨ n ≠ 0
  · have hnorm := norm_int_phi_eq F m n
    rw [h, zero_mul] at hnorm
    have h0 : (0 : Int) = m * m + m * n - n * n := ofInt_injective F hnorm
    exact False.elim (norm_int_phi_ne_zero m n hne h0.symm)
  · constructor
    · by_cases hm : m = 0
      · exact hm
      · exact False.elim (hne (Or.inl hm))
    · by_cases hn : n = 0
      · exact hn
      · exact False.elim (hne (Or.inr hn))

end FieldLemmas

/-! ## Section 2: The Groups Aff₀(K), G = Aff₀(K) × Aff₀(K), H, and L = SOL -/

structure Aff0 {K : Type} (F : OrderedFieldWithPhi K) where
  a : K
  b : K
  a_pos : F.lt F.zero a

section GroupDefs

variable {K : Type} (F : OrderedFieldWithPhi K)

theorem Aff0.ext {x y : Aff0 F} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp at ha hb; subst ha; subst hb; rfl

def affOne : Aff0 F := ⟨F.one, F.zero, zero_lt_one F⟩

def affMul (x y : Aff0 F) : Aff0 F :=
  ⟨F.mul x.a y.a, F.add (F.mul x.a y.b) x.b, F.mul_pos x.a y.a x.a_pos y.a_pos⟩

def affInv (x : Aff0 F) : Aff0 F :=
  ⟨F.inv x.a, F.neg (F.mul (F.inv x.a) x.b), inv_pos F x.a_pos⟩

theorem affMul_assoc (x y z : Aff0 F) :
    affMul F (affMul F x y) z = affMul F x (affMul F y z) := by
  apply Aff0.ext
  · exact F.mul_assoc x.a y.a z.a
  · dsimp [affMul]; rw [F.left_distrib, F.mul_assoc, F.add_assoc]

theorem affOne_mul (x : Aff0 F) : affMul F (affOne F) x = x := by
  apply Aff0.ext
  · exact F.one_mul x.a
  · dsimp [affMul, affOne]; rw [F.one_mul, add_zero]

theorem affMul_one (x : Aff0 F) : affMul F x (affOne F) = x := by
  apply Aff0.ext
  · exact mul_one F x.a
  · dsimp [affMul, affOne]; rw [mul_zero, F.zero_add]

theorem affMul_left_inv (x : Aff0 F) : affMul F (affInv F x) x = affOne F := by
  apply Aff0.ext
  · exact inv_mul_cancel F (ne_of_gt F x.a_pos)
  · dsimp [affMul, affInv, affOne]; exact add_right_neg F _

theorem affMul_right_inv (x : Aff0 F) : affMul F x (affInv F x) = affOne F := by
  apply Aff0.ext
  · exact F.mul_inv_cancel x.a (ne_of_gt F x.a_pos)
  · dsimp [affMul, affInv, affOne]
    rw [mul_neg, ← F.mul_assoc, F.mul_inv_cancel x.a (ne_of_gt F x.a_pos), F.one_mul, F.add_left_neg]

theorem affInv_one : affInv F (affOne F) = affOne F := by
  apply Aff0.ext
  · dsimp [affInv, affOne]; exact inv_one F
  · dsimp [affInv, affOne]; rw [mul_zero, neg_zero]

def affConj (g x : Aff0 F) : Aff0 F := affMul F (affMul F g x) (affInv F g)

theorem affConj_formula (g x : Aff0 F) :
    (affConj F g x).a = x.a ∧
    (affConj F g x).b = F.add (F.mul g.a x.b) (F.mul (fsub F F.one x.a) g.b) := by
  have hgne : g.a ≠ F.zero := ne_of_gt F g.a_pos
  constructor
  · dsimp [affConj, affMul, affInv]
    rw [F.mul_comm g.a x.a, F.mul_assoc, F.mul_inv_cancel g.a hgne, mul_one]
  · dsimp [affConj, affMul, affInv, fsub]
    rw [mul_neg, ← F.mul_assoc (F.mul g.a x.a), F.mul_comm g.a x.a, F.mul_assoc x.a g.a,
        F.mul_inv_cancel g.a hgne, mul_one]
    rw [right_distrib, F.one_mul, neg_mul]
    rw [F.add_comm (F.neg (F.mul x.a g.b)), F.add_assoc, F.add_comm g.b (F.neg (F.mul x.a g.b))]

/-- The 4-dimensional completely solvable (exponential) group G = Aff₀(K) × Aff₀(K). -/
abbrev GGrp := Aff0 F × Aff0 F

def gOne : GGrp F := (affOne F, affOne F)
def gMul (x y : GGrp F) : GGrp F := (affMul F x.1 y.1, affMul F x.2 y.2)
def gInv (x : GGrp F) : GGrp F := (affInv F x.1, affInv F x.2)
def gConj (g x : GGrp F) : GGrp F := gMul F (gMul F g x) (gInv F g)

theorem gMul_assoc (x y z : GGrp F) : gMul F (gMul F x y) z = gMul F x (gMul F y z) :=
  Prod.ext (affMul_assoc F _ _ _) (affMul_assoc F _ _ _)

theorem gOne_mul (x : GGrp F) : gMul F (gOne F) x = x :=
  Prod.ext (affOne_mul F _) (affOne_mul F _)

theorem gMul_one (x : GGrp F) : gMul F x (gOne F) = x :=
  Prod.ext (affMul_one F _) (affMul_one F _)

theorem gMul_left_inv (x : GGrp F) : gMul F (gInv F x) x = gOne F :=
  Prod.ext (affMul_left_inv F _) (affMul_left_inv F _)

theorem gMul_right_inv (x : GGrp F) : gMul F x (gInv F x) = gOne F :=
  Prod.ext (affMul_right_inv F _) (affMul_right_inv F _)

theorem gConj_mul (g x y : GGrp F) :
    gConj F g (gMul F x y) = gMul F (gConj F g x) (gConj F g y) := by
  dsimp [gConj]
  calc gMul F (gMul F g (gMul F x y)) (gInv F g)
      = gMul F (gMul F (gMul F g x) y) (gInv F g) := by rw [← gMul_assoc]
    _ = gMul F (gMul F (gMul F (gMul F g x) (gOne F)) y) (gInv F g) := by rw [gMul_one]
    _ = gMul F (gMul F (gMul F (gMul F g x) (gMul F (gInv F g) g)) y) (gInv F g) := by rw [gMul_left_inv]
    _ = gMul F (gMul F (gMul F g x) (gInv F g)) (gMul F (gMul F g y) (gInv F g)) := by
          rw [← gMul_assoc F (gMul F g x) (gInv F g) g, gMul_assoc F (gMul F (gMul F g x) (gInv F g)) g y,
              gMul_assoc F (gMul F (gMul F g x) (gInv F g))]

theorem gConj_one (g : GGrp F) : gConj F g (gOne F) = gOne F := by
  dsimp [gConj]; rw [gMul_one, gMul_right_inv]

theorem gConj_inv (g x : GGrp F) : gConj F g (gInv F x) = gInv F (gConj F g x) := by
  have h := gConj_mul F g x (gInv F x)
  rw [gMul_right_inv, gConj_one] at h
  have h2 := congrArg (gMul F (gInv F (gConj F g x))) h
  rw [gMul_one, ← gMul_assoc, gMul_left_inv, gOne_mul] at h2
  exact h2.symm

/-! Non-isomorphism G ≇ Aff₀(K) via the centralizer of a non-trivial commutator -/

structure GroupIsoGAff where
  toFun : GGrp F → Aff0 F
  invFun : Aff0 F → GGrp F
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mul : ∀ x y, toFun (gMul F x y) = affMul F (toFun x) (toFun y)

theorem aff0_comm_a_eq_one (x y : Aff0 F) :
    (affMul F (affMul F x y) (affMul F (affInv F x) (affInv F y))).a = F.one := by
  dsimp [affMul, affInv]
  rw [F.mul_assoc, ← F.mul_assoc y.a (F.inv x.a), F.mul_comm y.a (F.inv x.a),
      F.mul_assoc (F.inv x.a), F.mul_inv_cancel y.a (ne_of_gt F y.a_pos), mul_one,
      F.mul_inv_cancel x.a (ne_of_gt F x.a_pos)]

theorem aff0_commutes_with_trans {c u : Aff0 F} (hca : c.a = F.one) (hcb : c.b ≠ F.zero)
    (hcomm : affMul F u c = affMul F c u) : u.a = F.one := by
  have hb := congrArg Aff0.b hcomm
  dsimp [affMul] at hb
  rw [hca, F.one_mul, F.add_comm u.b c.b] at hb
  have h1 : F.mul u.a c.b = F.mul F.one c.b := by
    rw [F.one_mul]; exact add_right_cancel F hb
  exact mul_right_cancel F hcb h1

theorem aff0_centralizer_of_comm_abelian (x y u v : Aff0 F)
    (hc : affMul F (affMul F x y) (affMul F (affInv F x) (affInv F y)) ≠ affOne F)
    (hu : affMul F u (affMul F (affMul F x y) (affMul F (affInv F x) (affInv F y))) =
          affMul F (affMul F (affMul F x y) (affMul F (affInv F x) (affInv F y))) u)
    (hv : affMul F v (affMul F (affMul F x y) (affMul F (affInv F x) (affInv F y))) =
          affMul F (affMul F (affMul F x y) (affMul F (affInv F x) (affInv F y))) v) :
    affMul F u v = affMul F v u := by
  let c := affMul F (affMul F x y) (affMul F (affInv F x) (affInv F y))
  have hca : c.a = F.one := aff0_comm_a_eq_one F x y
  have hcb : c.b ≠ F.zero := fun h0 => hc (Aff0.ext F hca h0)
  have hua : u.a = F.one := aff0_commutes_with_trans F hca hcb hu
  have hva : v.a = F.one := aff0_commutes_with_trans F hca hcb hv
  apply Aff0.ext
  · dsimp [affMul]; rw [hua, hva]
  · dsimp [affMul]; rw [hua, hva, F.one_mul, F.one_mul, F.add_comm]

theorem G_not_iso_Aff0 : ¬ Nonempty (GroupIsoGAff F) := by
  rintro ⟨e⟩
  have hmap_one : e.toFun (gOne F) = affOne F := by
    have h := e.map_mul (gOne F) (gOne F)
    rw [gOne_mul] at h
    have h2 := congrArg (affMul F (affInv F (e.toFun (gOne F)))) h
    rw [affMul_left_inv, ← affMul_assoc, affMul_left_inv, affOne_mul] at h2
    exact h2.symm
  have hmap_inv : ∀ x, e.toFun (gInv F x) = affInv F (e.toFun x) := by
    intro x
    have h := e.map_mul x (gInv F x)
    rw [gMul_right_inv, hmap_one] at h
    have h2 := congrArg (affMul F (affInv F (e.toFun x))) h
    rw [affMul_one, ← affMul_assoc, affMul_left_inv, affOne_mul] at h2
    exact h2.symm
  have two_pos : F.lt F.zero (F.add F.one F.one) := by
    have h := F.add_lt_add_left F.zero F.one F.one (zero_lt_one F)
    rw [add_zero] at h; exact F.lt_trans _ _ _ (zero_lt_one F) h
  let two : K := F.add F.one F.one
  let x : GGrp F := (⟨two, F.zero, two_pos⟩, affOne F)
  let y : GGrp F := (⟨F.one, F.one, zero_lt_one F⟩, affOne F)
  let c := gMul F (gMul F x y) (gMul F (gInv F x) (gInv F y))
  let u : GGrp F := (affOne F, ⟨two, F.zero, two_pos⟩)
  let v : GGrp F := (affOne F, ⟨F.one, F.one, zero_lt_one F⟩)
  have hc_val : c = (⟨F.one, F.one, zero_lt_one F⟩, affOne F) := by
    apply Prod.ext
    · apply Aff0.ext
      · dsimp [c, x, y, gMul, gInv, affMul, affInv]
        rw [mul_one, inv_one, mul_one, F.mul_inv_cancel two (ne_of_gt F two_pos)]
      · dsimp [c, x, y, gMul, gInv, affMul, affInv]
        rw [mul_one, add_zero, mul_zero, neg_zero, add_zero, inv_one, F.one_mul,
            mul_neg, mul_one, mul_neg, F.mul_inv_cancel two (ne_of_gt F two_pos)]
        dsimp [two]
        rw [← F.add_assoc, F.add_left_neg, F.zero_add]
    · dsimp [c, x, y, gMul, gInv]
      rw [affMul_one, affInv_one, affMul_one, affMul_one]
  have hc_ne : c ≠ gOne F := by
    intro h; rw [hc_val] at h
    have hb := congrArg (fun p => p.1.b) h
    exact F.zero_ne_one hb.symm
  have hu_comm : gMul F u c = gMul F c u := by
    rw [hc_val]; apply Prod.ext
    · dsimp [u, gMul]; rw [affOne_mul, affMul_one]
    · dsimp [u, gMul]; rw [affMul_one, affOne_mul]
  have hv_comm : gMul F v c = gMul F c v := by
    rw [hc_val]; apply Prod.ext
    · dsimp [v, gMul]; rw [affOne_mul, affMul_one]
    · dsimp [v, gMul]; rw [affMul_one, affOne_mul]
  have huv_ne : gMul F u v ≠ gMul F v u := by
    intro h
    have hb := congrArg (fun p => p.2.b) h
    dsimp [u, v, gMul, affMul, two] at hb
    rw [mul_one, add_zero, F.one_mul] at hb
    exact F.zero_ne_one (add_right_cancel F hb).symm
  have hec : e.toFun c = affMul F (affMul F (e.toFun x) (e.toFun y))
      (affMul F (affInv F (e.toFun x)) (affInv F (e.toFun y))) := by
    dsimp [c]; rw [e.map_mul, e.map_mul, e.map_mul, hmap_inv, hmap_inv]
  have hec_ne : e.toFun c ≠ affOne F := by
    intro h; rw [← hmap_one] at h
    have h2 := congrArg e.invFun h
    rw [e.left_inv, e.left_inv] at h2
    exact hc_ne h2
  have heu : affMul F (e.toFun u) (e.toFun c) = affMul F (e.toFun c) (e.toFun u) := by
    rw [← e.map_mul, ← e.map_mul, hu_comm]
  have hev : affMul F (e.toFun v) (e.toFun c) = affMul F (e.toFun c) (e.toFun v) := by
    rw [← e.map_mul, ← e.map_mul, hv_comm]
  rw [hec] at hec_ne heu hev
  have hcomm_aff := aff0_centralizer_of_comm_abelian F (e.toFun x) (e.toFun y)
      (e.toFun u) (e.toFun v) hec_ne heu hev
  rw [← e.map_mul, ← e.map_mul] at hcomm_aff
  have hcomm_g := congrArg e.invFun hcomm_aff
  rw [e.left_inv, e.left_inv] at hcomm_g
  exact huv_ne hcomm_g

/-! Subgroups H (diagonal dilations) and L = SOL in G -/

def inH (g : GGrp F) : Prop := g.1.b = F.zero ∧ g.2.b = F.zero ∧ g.1.a = g.2.a
def inK1 (g : GGrp F) : Prop := g.1.b = F.zero ∧ g.2.b = F.zero
def inL (g : GGrp F) : Prop := F.mul g.1.a g.2.a = F.one

theorem H_one : inH F (gOne F) := ⟨rfl, rfl, rfl⟩

theorem H_mul {x y : GGrp F} (hx : inH F x) (hy : inH F y) : inH F (gMul F x y) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [gMul, affMul]; rw [hy.1, mul_zero, hx.1, F.zero_add]
  · dsimp [gMul, affMul]; rw [hy.2.1, mul_zero, hx.2.1, F.zero_add]
  · dsimp [gMul, affMul]; rw [hx.2.2, hy.2.2]

theorem H_inv {x : GGrp F} (hx : inH F x) : inH F (gInv F x) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [gInv, affInv]; rw [hx.1, mul_zero, neg_zero]
  · dsimp [gInv, affInv]; rw [hx.2.1, mul_zero, neg_zero]
  · dsimp [gInv, affInv]; rw [hx.2.2]

theorem H_not_normal : ¬ (∀ g h, inH F h → inH F (gConj F g h)) := by
  intro hnorm
  have two_pos : F.lt F.zero (F.add F.one F.one) := by
    have h := F.add_lt_add_left F.zero F.one F.one (zero_lt_one F)
    rw [add_zero] at h; exact F.lt_trans _ _ _ (zero_lt_one F) h
  let two : K := F.add F.one F.one
  let h : GGrp F := (⟨two, F.zero, two_pos⟩, ⟨two, F.zero, two_pos⟩)
  let g : GGrp F := (⟨F.one, F.one, zero_lt_one F⟩, affOne F)
  have hh : inH F h := ⟨rfl, rfl, rfl⟩
  have hconj := hnorm g h hh
  have hb := hconj.1
  have hcf := (affConj_formula F g.1 h.1).2
  change (affConj F g.1 h.1).b = F.zero at hb
  rw [hcf] at hb
  dsimp [g, h, fsub, two] at hb
  rw [mul_zero, F.zero_add, mul_one, neg_add, ← F.add_assoc, add_right_neg, F.zero_add] at hb
  have h1 : F.one = F.zero := by
    have := congrArg F.neg hb; rw [neg_neg, neg_zero] at this; exact this
  exact F.zero_ne_one h1.symm

theorem H_not_maximal :
    (inK1 F (gOne F) ∧ (∀ x y, inK1 F x → inK1 F y → inK1 F (gMul F x y)) ∧
     (∀ x, inK1 F x → inK1 F (gInv F x))) ∧
    (∀ h, inH F h → inK1 F h) ∧
    (∃ k, inK1 F k ∧ ¬ inH F k) ∧
    (∃ g, ¬ inK1 F g) := by
  have two_pos : F.lt F.zero (F.add F.one F.one) := by
    have h := F.add_lt_add_left F.zero F.one F.one (zero_lt_one F)
    rw [add_zero] at h; exact F.lt_trans _ _ _ (zero_lt_one F) h
  refine ⟨⟨⟨rfl, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hx hy; constructor
    · dsimp [gMul, affMul]; rw [hy.1, mul_zero, hx.1, F.zero_add]
    · dsimp [gMul, affMul]; rw [hy.2, mul_zero, hx.2, F.zero_add]
  · intro x hx; constructor
    · dsimp [gInv, affInv]; rw [hx.1, mul_zero, neg_zero]
    · dsimp [gInv, affInv]; rw [hx.2, mul_zero, neg_zero]
  · intro h hh; exact ⟨hh.1, hh.2.1⟩
  · refine ⟨(⟨F.add F.one F.one, F.zero, two_pos⟩, affOne F), ⟨rfl, rfl⟩, ?_⟩
    intro hh
    have ha : F.add F.one F.one = F.one := hh.2.2
    have h1 : F.add F.one F.one = F.add F.zero F.one := by rw [F.zero_add]; exact ha
    exact F.zero_ne_one (add_right_cancel F h1).symm
  · refine ⟨(⟨F.one, F.one, zero_lt_one F⟩, affOne F), ?_⟩
    intro hk; exact F.zero_ne_one hk.1.symm

theorem L_one : inL F (gOne F) := F.one_mul F.one

theorem L_mul {x y : GGrp F} (hx : inL F x) (hy : inL F y) : inL F (gMul F x y) := by
  dsimp [inL, gMul, affMul] at *
  rw [F.mul_assoc, ← F.mul_assoc y.1.a x.2.a, F.mul_comm y.1.a x.2.a, F.mul_assoc x.2.a,
      hy, mul_one, hx]

theorem L_inv {x : GGrp F} (hx : inL F x) : inL F (gInv F x) := by
  dsimp [inL, gInv, affInv] at *
  have h1 : x.1.a ≠ F.zero := ne_of_gt F x.1.a_pos
  have h2 : x.2.a ≠ F.zero := ne_of_gt F x.2.a_pos
  apply mul_left_cancel F h1
  rw [← F.mul_assoc, F.mul_inv_cancel _ h1, F.one_mul, mul_one]
  apply mul_right_cancel F h2
  rw [inv_mul_cancel F h2, hx]

/-- Free action of L on G/H: for all g ∈ G and h ∈ H, g h g⁻¹ ∈ L implies h = 1. -/
theorem L_acts_freely_on_G_mod_H (g h : GGrp F) (hh : inH F h) (hl : inL F (gConj F g h)) :
    h = gOne F := by
  have ha1 : (gConj F g h).1.a = h.1.a := (affConj_formula F g.1 h.1).1
  have ha2 : (gConj F g h).2.a = h.2.a := (affConj_formula F g.2 h.2).1
  dsimp [inL] at hl
  rw [ha1, ha2, hh.2.2] at hl
  have hu : h.2.a = F.one := sq_eq_one_of_pos F h.2.a_pos hl
  have hu1 : h.1.a = F.one := by rw [hh.2.2, hu]
  exact Prod.ext (Aff0.ext F hu1 hh.1) (Aff0.ext F hu hh.2.1)

/-- Bounded box in G: m ≤ a_i ≤ M and -B ≤ b_i ≤ B for i = 1, 2. -/
def inBox (m M B : K) (g : GGrp F) : Prop :=
  fle F m g.1.a ∧ fle F g.1.a M ∧ fle F (F.neg B) g.1.b ∧ fle F g.1.b B ∧
  fle F m g.2.a ∧ fle F g.2.a M ∧ fle F (F.neg B) g.2.b ∧ fle F g.2.b B

/-- Proper action of L on G/H: for every bounded box S = inBox m M B,
    S · H · S⁻¹ ∩ L is contained in an explicit bounded box in G. -/
theorem L_acts_properly_on_G_mod_H (m M B : K)
    (hm : F.lt F.zero m) (hM : F.lt F.zero M) (hB : fle F F.zero B)
    (s₁ s₂ h : GGrp F)
    (hs₁ : inBox F m M B s₁) (hs₂ : inBox F m M B s₂) (hh : inH F h)
    (hl : inL F (gMul F (gMul F s₁ h) (gInv F s₂))) :
    let ratio := F.mul M (F.inv m)
    let r2 := F.mul ratio ratio
    let inv_r2 := F.mul (F.mul m (F.inv M)) (F.mul m (F.inv M))
    inBox F inv_r2 r2 (F.mul B (F.add r2 F.one)) (gMul F (gMul F s₁ h) (gInv F s₂)) := by
  intro ratio r2 inv_r2
  let l := gMul F (gMul F s₁ h) (gInv F s₂)
  have hinv_m_pos : F.lt F.zero (F.inv m) := inv_pos F hm
  have hinv_M_pos : F.lt F.zero (F.inv M) := inv_pos F hM
  have hratio_pos : F.lt F.zero ratio := F.mul_pos M (F.inv m) hM hinv_m_pos
  have hinv_ratio_pos : F.lt F.zero (F.mul m (F.inv M)) := F.mul_pos m (F.inv M) hm hinv_M_pos
  let u := h.2.a
  have hu_pos : F.lt F.zero u := h.2.a_pos
  have hl1a : l.1.a = F.mul (F.mul s₁.1.a u) (F.inv s₂.1.a) := by
    dsimp [l, gMul, gInv, affMul, affInv]; rw [hh.2.2]
  have hl2a : l.2.a = F.mul (F.mul s₁.2.a u) (F.inv s₂.2.a) := rfl
  have hu_sq : F.mul u u = F.mul (F.mul s₂.1.a (F.inv s₁.1.a)) (F.mul s₂.2.a (F.inv s₁.2.a)) := by
    dsimp [inL] at hl
    have hl' : F.mul l.1.a l.2.a = F.one := hl
    rw [hl1a, hl2a] at hl'
    have hs11 : s₁.1.a ≠ F.zero := ne_of_gt F s₁.1.a_pos
    have hs12 : s₁.2.a ≠ F.zero := ne_of_gt F s₁.2.a_pos
    have hs21 : s₂.1.a ≠ F.zero := ne_of_gt F s₂.1.a_pos
    have hs22 : s₂.2.a ≠ F.zero := ne_of_gt F s₂.2.a_pos
    have h1 : F.mul (F.mul (F.mul s₁.1.a u) (F.inv s₂.1.a)) (F.mul s₂.1.a (F.inv s₁.1.a)) = u := by
      rw [F.mul_assoc, ← F.mul_assoc (F.inv s₂.1.a), inv_mul_cancel F hs21, F.one_mul,
          F.mul_comm s₁.1.a u, F.mul_assoc, F.mul_inv_cancel _ hs11, mul_one]
    have h2 : F.mul (F.mul (F.mul s₁.2.a u) (F.inv s₂.2.a)) (F.mul s₂.2.a (F.inv s₁.2.a)) = u := by
      rw [F.mul_assoc, ← F.mul_assoc (F.inv s₂.2.a), inv_mul_cancel F hs22, F.one_mul,
          F.mul_comm s₁.2.a u, F.mul_assoc, F.mul_inv_cancel _ hs12, mul_one]
    have h3 := congrArg (fun z => F.mul z (F.mul (F.mul s₂.1.a (F.inv s₁.1.a)) (F.mul s₂.2.a (F.inv s₁.2.a)))) hl'
    rw [F.one_mul] at h3
    have hrearr : ∀ p q r t : K, F.mul (F.mul p q) (F.mul r t) = F.mul (F.mul p r) (F.mul q t) := by
      intro p q r t
      rw [F.mul_assoc, ← F.mul_assoc q r t, F.mul_comm q r, F.mul_assoc r q t, ← F.mul_assoc]
    rw [hrearr, h1, h2] at h3
    exact h3
  have hs11_inv_le : fle F (F.inv s₁.1.a) (F.inv m) := inv_le_inv F hm hs₁.1
  have hs11_inv_ge : fle F (F.inv M) (F.inv s₁.1.a) := inv_le_inv F s₁.1.a_pos hs₁.2.1
  have hs12_inv_le : fle F (F.inv s₁.2.a) (F.inv m) := inv_le_inv F hm hs₁.2.2.2.2.1
  have hs12_inv_ge : fle F (F.inv M) (F.inv s₁.2.a) := inv_le_inv F s₁.2.a_pos hs₁.2.2.2.2.2.1
  have hs21_inv_le : fle F (F.inv s₂.1.a) (F.inv m) := inv_le_inv F hm hs₂.1
  have hs21_inv_ge : fle F (F.inv M) (F.inv s₂.1.a) := inv_le_inv F s₂.1.a_pos hs₂.2.1
  have hs22_inv_le : fle F (F.inv s₂.2.a) (F.inv m) := inv_le_inv F hm hs₂.2.2.2.2.1
  have hs22_inv_ge : fle F (F.inv M) (F.inv s₂.2.a) := inv_le_inv F s₂.2.a_pos hs₂.2.2.2.2.2.1
  have hq1_le : fle F (F.mul s₂.1.a (F.inv s₁.1.a)) ratio :=
    mul_le_mul_nonneg F (Or.inl s₂.1.a_pos) (Or.inl (inv_pos F s₁.1.a_pos)) hs₂.2.1 hs11_inv_le
  have hq2_le : fle F (F.mul s₂.2.a (F.inv s₁.2.a)) ratio :=
    mul_le_mul_nonneg F (Or.inl s₂.2.a_pos) (Or.inl (inv_pos F s₁.2.a_pos)) hs₂.2.2.2.2.2.1 hs12_inv_le
  have hq1_ge : fle F (F.mul m (F.inv M)) (F.mul s₂.1.a (F.inv s₁.1.a)) :=
    mul_le_mul_nonneg F (Or.inl hm) (Or.inl hinv_M_pos) hs₂.1 hs11_inv_ge
  have hq2_ge : fle F (F.mul m (F.inv M)) (F.mul s₂.2.a (F.inv s₁.2.a)) :=
    mul_le_mul_nonneg F (Or.inl hm) (Or.inl hinv_M_pos) hs₂.2.2.2.2.1 hs12_inv_ge
  have hu_le : fle F u ratio := by
    apply sq_le_sq_imp_le F hu_pos hratio_pos
    rw [hu_sq]
    exact mul_le_mul_nonneg F (Or.inl (F.mul_pos _ _ s₂.1.a_pos (inv_pos F s₁.1.a_pos)))
      (Or.inl (F.mul_pos _ _ s₂.2.a_pos (inv_pos F s₁.2.a_pos))) hq1_le hq2_le
  have hu_ge : fle F (F.mul m (F.inv M)) u := by
    apply sq_le_sq_imp_le F hinv_ratio_pos hu_pos
    rw [hu_sq]
    exact mul_le_mul_nonneg F (Or.inl hinv_ratio_pos) (Or.inl hinv_ratio_pos) hq1_ge hq2_ge
  have hbound_a : ∀ (a₁ a₂ : K), F.lt F.zero a₁ → F.lt F.zero a₂ →
      fle F m a₁ → fle F a₁ M → fle F (F.inv M) (F.inv a₂) → fle F (F.inv a₂) (F.inv m) →
      fle F inv_r2 (F.mul (F.mul a₁ u) (F.inv a₂)) ∧ fle F (F.mul (F.mul a₁ u) (F.inv a₂)) r2 := by
    intro a₁ a₂ ha₁ ha₂ ha₁_ge ha₁_le ha₂_ge ha₂_le
    have hrew : F.mul (F.mul a₁ u) (F.inv a₂) = F.mul (F.mul a₁ (F.inv a₂)) u := by
      rw [F.mul_assoc, F.mul_comm u (F.inv a₂), ← F.mul_assoc]
    rw [hrew]
    constructor
    · exact mul_le_mul_nonneg F (Or.inl hinv_ratio_pos) (Or.inl hinv_ratio_pos)
        (mul_le_mul_nonneg F (Or.inl hm) (Or.inl hinv_M_pos) ha₁_ge ha₂_ge) hu_ge
    · exact mul_le_mul_nonneg F (Or.inl (F.mul_pos _ _ ha₁ (inv_pos F ha₂))) (Or.inl hu_pos)
        (mul_le_mul_nonneg F (Or.inl ha₁) (Or.inl (inv_pos F ha₂)) ha₁_le ha₂_le) hu_le
  have hl1a_b := hbound_a s₁.1.a s₂.1.a s₁.1.a_pos s₂.1.a_pos hs₁.1 hs₁.2.1 hs21_inv_ge hs21_inv_le
  have hl2a_b := hbound_a s₁.2.a s₂.2.a s₁.2.a_pos s₂.2.a_pos hs₁.2.2.2.2.1 hs₁.2.2.2.2.2.1 hs22_inv_ge hs22_inv_le
  have hbound_b : ∀ (a₁ b₁ a₂ b₂ : K),
      fle F F.zero (F.mul (F.mul a₁ u) (F.inv a₂)) →
      fle F (F.mul (F.mul a₁ u) (F.inv a₂)) r2 →
      fle F (F.neg B) b₁ → fle F b₁ B →
      fle F (F.neg B) b₂ → fle F b₂ B →
      let val := F.add (F.mul (F.mul a₁ u) (F.neg (F.mul (F.inv a₂) b₂))) b₁
      fle F (F.neg (F.mul B (F.add r2 F.one))) val ∧ fle F val (F.mul B (F.add r2 F.one)) := by
    intro a₁ b₁ a₂ b₂ hc_nn hc_le hb1_ge hb1_le hb2_ge hb2_le
    dsimp only
    let c := F.mul (F.mul a₁ u) (F.inv a₂)
    have hval : F.add (F.mul (F.mul a₁ u) (F.neg (F.mul (F.inv a₂) b₂))) b₁ =
        F.add (F.mul c (F.neg b₂)) b₁ := by
      dsimp [c]; rw [mul_neg, mul_neg, ← F.mul_assoc]
    rw [hval]
    have hnb2_le : fle F (F.neg b₂) B := by
      cases hb2_ge with
      | inl h => have h1 := neg_lt_neg F h; rw [neg_neg] at h1; exact Or.inl h1
      | inr h => rw [← h, neg_neg]; exact Or.inr rfl
    have hnb2_ge : fle F (F.neg B) (F.neg b₂) := by
      cases hb2_le with
      | inl h => exact Or.inl (neg_lt_neg F h)
      | inr h => rw [h]; exact Or.inr rfl
    have hcr2_b : fle F (F.mul c B) (F.mul r2 B) := mul_le_mul_of_nonneg_right F hc_le hB
    have hterm_le : fle F (F.mul c (F.neg b₂)) (F.mul B r2) := by
      rw [F.mul_comm B r2]
      exact le_trans F (mul_le_mul_of_nonneg_left F hnb2_le hc_nn) hcr2_b
    have hterm_ge : fle F (F.neg (F.mul B r2)) (F.mul c (F.neg b₂)) := by
      have h1 : fle F (F.mul c (F.neg B)) (F.mul c (F.neg b₂)) :=
        mul_le_mul_of_nonneg_left F hnb2_ge hc_nn
      have h2 : fle F (F.neg (F.mul r2 B)) (F.neg (F.mul c B)) := by
        cases hcr2_b with
        | inl h => exact Or.inl (neg_lt_neg F h)
        | inr h => rw [h]; exact Or.inr rfl
      rw [mul_neg] at h1
      rw [F.mul_comm B r2]
      exact le_trans F h2 h1
    rw [F.left_distrib, mul_one, neg_add]
    exact ⟨add_le_add F hterm_ge hb1_ge, add_le_add F hterm_le hb1_le⟩
  have hl1b_eq : l.1.b = F.add (F.mul (F.mul s₁.1.a u) (F.neg (F.mul (F.inv s₂.1.a) s₂.1.b))) s₁.1.b := by
    dsimp [l, gMul, gInv, affMul, affInv]; rw [hh.1, hh.2.2, mul_zero, F.zero_add]
  have hl2b_eq : l.2.b = F.add (F.mul (F.mul s₁.2.a u) (F.neg (F.mul (F.inv s₂.2.a) s₂.2.b))) s₁.2.b := by
    dsimp [l, gMul, gInv, affMul, affInv]; rw [hh.2.1, mul_zero, F.zero_add]
  have hl1b_b := hbound_b s₁.1.a s₁.1.b s₂.1.a s₂.1.b
      (Or.inl (F.mul_pos _ _ (F.mul_pos _ _ s₁.1.a_pos hu_pos) (inv_pos F s₂.1.a_pos)))
      hl1a_b.2 hs₁.2.2.1 hs₁.2.2.2.1 hs₂.2.2.1 hs₂.2.2.2.1
  have hl2b_b := hbound_b s₁.2.a s₁.2.b s₂.2.a s₂.2.b
      (Or.inl (F.mul_pos _ _ (F.mul_pos _ _ s₁.2.a_pos hu_pos) (inv_pos F s₂.2.a_pos)))
      hl2a_b.2 hs₁.2.2.2.2.2.2.1 hs₁.2.2.2.2.2.2.2 hs₂.2.2.2.2.2.2.1 hs₂.2.2.2.2.2.2.2
  change inBox F inv_r2 r2 (F.mul B (F.add r2 F.one)) l
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl1a]; exact hl1a_b.1
  · rw [hl1a]; exact hl1a_b.2
  · rw [hl1b_eq]; exact hl1b_b.1
  · rw [hl1b_eq]; exact hl1b_b.2
  · rw [hl2a]; exact hl2a_b.1
  · rw [hl2a]; exact hl2a_b.2
  · rw [hl2b_eq]; exact hl2b_b.1
  · rw [hl2b_eq]; exact hl2b_b.2

end GroupDefs

/-! ## Section 3: The Non-Abelian Discrete Group Γ = ℤ ⋉_A ℤ² -/

structure Mat2Int where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def matId : Mat2Int := ⟨1, 0, 0, 1⟩
def matA : Mat2Int := ⟨1, 1, 1, 2⟩
def matAInv : Mat2Int := ⟨2, -1, -1, 1⟩

def matMul (M N : Mat2Int) : Mat2Int :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def matVec (M : Mat2Int) (v : Int × Int) : Int × Int :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

theorem matMul_assoc (M N P : Mat2Int) : matMul (matMul M N) P = matMul M (matMul N P) := by
  cases M; cases N; cases P; simp only [matMul, Mat2Int.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

theorem matMul_id_left (M : Mat2Int) : matMul matId M = M := by
  cases M; simp [matMul, matId]

theorem matMul_id_right (M : Mat2Int) : matMul M matId = M := by
  cases M; simp [matMul, matId]

theorem matA_mul_inv : matMul matA matAInv = matId := by decide
theorem matAInv_mul_A : matMul matAInv matA = matId := by decide

theorem matVec_id (v : Int × Int) : matVec matId v = v := by
  cases v; simp [matVec, matId]

theorem matVec_add (M : Mat2Int) (u v : Int × Int) :
    matVec M (u.1 + v.1, u.2 + v.2) =
    ((matVec M u).1 + (matVec M v).1, (matVec M u).2 + (matVec M v).2) := by
  cases M; cases u; cases v; simp only [matVec, Prod.mk.injEq]
  constructor <;> simp only [Int.mul_add] <;> omega

theorem matVec_mul (M N : Mat2Int) (v : Int × Int) :
    matVec (matMul M N) v = matVec M (matVec N v) := by
  cases M; cases N; cases v; simp only [matMul, matVec, Prod.mk.injEq]
  constructor <;> simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

def powMatNat (M : Mat2Int) : Nat → Mat2Int
  | 0 => matId
  | n + 1 => matMul (powMatNat M n) M

def powA : Int → Mat2Int
  | Int.ofNat n => powMatNat matA n
  | Int.negSucc n => powMatNat matAInv (n + 1)

theorem powMatNat_add (M : Mat2Int) (m n : Nat) :
    powMatNat M (m + n) = matMul (powMatNat M m) (powMatNat M n) := by
  induction n with
  | zero => simp [powMatNat, matMul_id_right]
  | succ k ih => rw [Nat.add_succ, powMatNat, ih, powMatNat, matMul_assoc]

theorem powMatNat_comm_step (M : Mat2Int) (n : Nat) :
    matMul M (powMatNat M n) = matMul (powMatNat M n) M := by
  induction n with
  | zero => simp [powMatNat, matMul_id_left, matMul_id_right]
  | succ k ih => rw [powMatNat, ← matMul_assoc, ih, matMul_assoc]

theorem powA_cancel_nat (m n : Nat) :
    powA ((m : Int) - (n : Int)) = matMul (powMatNat matA m) (powMatNat matAInv n) := by
  induction n generalizing m with
  | zero =>
    have h : (m : Int) - ((0 : Nat) : Int) = (m : Int) := by omega
    rw [h, powMatNat, matMul_id_right]; rfl
  | succ k ih =>
    cases m with
    | zero =>
      have h : ((0 : Nat) : Int) - ((k + 1 : Nat) : Int) = Int.negSucc k := by omega
      rw [h, powMatNat, matMul_id_left]; rfl
    | succ j =>
      have h : ((j + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) = (j : Int) - (k : Int) := by omega
      rw [h, ih j]
      rw [powMatNat, powMatNat, ← powMatNat_comm_step matAInv k,
          matMul_assoc, ← matMul_assoc matA matAInv, matA_mul_inv, matMul_id_left]

theorem powA_add (x y : Int) : powA (x + y) = matMul (powA x) (powA y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change powMatNat matA (m + n) = matMul (powMatNat matA m) (powMatNat matA n)
      exact powMatNat_add matA m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h, powA_cancel_nat]; rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h, powA_cancel_nat]
      have hcomm : ∀ a b, matMul (powMatNat matA a) (powMatNat matAInv b) =
          matMul (powMatNat matAInv b) (powMatNat matA a) := by
        intro a b
        have hstep : ∀ k, matMul matA (powMatNat matAInv k) = matMul (powMatNat matAInv k) matA := by
          intro k; induction k with
          | zero => simp [powMatNat, matMul_id_left, matMul_id_right]
          | succ j ihj =>
            rw [powMatNat, ← matMul_assoc, ihj, matMul_assoc, matA_mul_inv,
                ← matAInv_mul_A, ← matMul_assoc]
        induction a with
        | zero => simp [powMatNat, matMul_id_left, matMul_id_right]
        | succ j ihj =>
          rw [powMatNat, matMul_assoc, hstep b, ← matMul_assoc, ihj, matMul_assoc]
      exact hcomm n (m + 1)
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change powMatNat matAInv (m + n + 1 + 1) = matMul (powMatNat matAInv (m + 1)) (powMatNat matAInv (n + 1))
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, powMatNat_add]

abbrev Gamma := Int × Int × Int

def gammaOne : Gamma := (0, 0, 0)
def gamma0 : Gamma := (1, 0, 0)
def gamma1 : Gamma := (0, 1, 0)
def gamma2 : Gamma := (0, 0, 1)

def gammaMul (x y : Gamma) : Gamma :=
  let v := matVec (powA x.1) (y.2.1, y.2.2)
  (x.1 + y.1, x.2.1 + v.1, x.2.2 + v.2)

def gammaInv (x : Gamma) : Gamma :=
  let v := matVec (powA (-x.1)) (-x.2.1, -x.2.2)
  (-x.1, v.1, v.2)

theorem gamma_rel_1 : gammaMul (gammaMul gamma0 gamma1) (gammaInv gamma0) = gammaMul gamma1 gamma2 := by
  decide

theorem gamma_rel_2 :
    gammaMul (gammaMul gamma0 gamma2) (gammaInv gamma0) = gammaMul gamma1 (gammaMul gamma2 gamma2) := by
  decide

theorem gamma_rel_comm : gammaMul gamma1 gamma2 = gammaMul gamma2 gamma1 := by decide

theorem gamma_non_abelian : gammaMul gamma0 gamma1 ≠ gammaMul gamma1 gamma0 := by decide

theorem gamma_decomp (k m n : Int) :
    (k, m, n) = gammaMul (gammaMul (0, m, 0) (0, 0, n)) (k, 0, 0) := by
  simp [gammaMul, powA, powMatNat, matVec, matId]

/-! ## Section 4: Embedding ι : Γ → L ⊂ G, Injectivity, and Discreteness -/

section Embedding

variable {K : Type} (F : OrderedFieldWithPhi K)

def iota (g : Gamma) : GGrp F :=
  (⟨powInt F (phi2 F) g.1, F.add (ofInt F g.2.1) (F.mul (ofInt F g.2.2) F.phi),
    powInt_pos F (zero_lt_phi2 F) g.1⟩,
   ⟨powInt F (phiBar2 F) g.1, F.add (ofInt F g.2.1) (F.mul (ofInt F g.2.2) (phiBar F)),
    powInt_pos F (zero_lt_phiBar2 F) g.1⟩)

theorem iota_in_L (g : Gamma) : inL F (iota F g) := by
  dsimp [inL, iota]
  exact powInt_inv_base F (phi2_mul_phiBar2 F) g.1

theorem powA_eigenvector_phi (r : K) (hr : F.mul r r = F.add r F.one) (k : Int) (m n : Int) :
    let v := matVec (powA k) (m, n)
    F.mul (powInt F (F.add r F.one) k) (F.add (ofInt F m) (F.mul (ofInt F n) r)) =
    F.add (ofInt F v.1) (F.mul (ofInt F v.2) r) := by
  let r2 := F.add r F.one
  have hr2_ne : r2 ≠ F.zero := by
    intro h0
    have hr_neg : r = F.neg F.one := by
      have := neg_eq_of_add_eq_zero F (by rw [F.add_comm]; exact h0); exact this.symm
    rw [hr_neg, neg_mul_neg, F.one_mul, F.add_left_neg] at hr
    exact F.zero_ne_one hr.symm
  have hstepA : ∀ (p q : Int),
      let v := matVec matA (p, q)
      F.mul r2 (F.add (ofInt F p) (F.mul (ofInt F q) r)) =
      F.add (ofInt F v.1) (F.mul (ofInt F v.2) r) := by
    intro p q
    dsimp [matVec, matA, r2]
    simp only [Int.one_mul]
    rw [ofInt_add, ofInt_add]
    have h2q : ofInt F (2 * q) = F.add (ofInt F q) (ofInt F q) := by
      have : (2 : Int) * q = q + q := by omega
      rw [this, ofInt_add]
    rw [h2q]
    rw [F.left_distrib, right_distrib, right_distrib, F.one_mul, F.mul_comm r (ofInt F p),
        ← F.mul_assoc r (ofInt F q) r, F.mul_comm r (ofInt F q), F.mul_assoc (ofInt F q), hr,
        F.left_distrib, mul_one]
    rw [right_distrib, right_distrib, F.add_assoc (ofInt F p) (ofInt F q)]
    rw [F.add_comm (F.mul (ofInt F p) r) (ofInt F p), F.add_assoc (ofInt F p)]
    congr 1
    rw [F.add_comm (F.mul (ofInt F q) r) (ofInt F q), F.add_assoc (ofInt F q),
        F.add_comm (F.mul (ofInt F p) r), F.add_assoc (ofInt F q)]
    congr 1
    rw [F.add_comm (F.mul (ofInt F p) r), F.one_mul]
  have hstepAInv : ∀ (p q : Int),
      let v := matVec matAInv (p, q)
      F.mul (F.inv r2) (F.add (ofInt F p) (F.mul (ofInt F q) r)) =
      F.add (ofInt F v.1) (F.mul (ofInt F v.2) r) := by
    intro p q
    apply mul_left_cancel F hr2_ne
    rw [← F.mul_assoc, F.mul_inv_cancel _ hr2_ne, F.one_mul, hstepA]
    rw [← matVec_mul, matA_mul_inv, matVec_id]
  have hnatA : ∀ (t : Nat) (p q : Int),
      let v := matVec (powMatNat matA t) (p, q)
      F.mul (powNat F r2 t) (F.add (ofInt F p) (F.mul (ofInt F q) r)) =
      F.add (ofInt F v.1) (F.mul (ofInt F v.2) r) := by
    intro t; induction t with
    | zero =>
      intro p q; simp [powMatNat, powNat, matVec_id, F.one_mul]
    | succ j ih =>
      intro p q
      dsimp only
      rw [powNat, F.mul_comm (powNat F r2 j) r2, F.mul_assoc, ih p q]
      have h1 := hstepA (matVec (powMatNat matA j) (p, q)).1 (matVec (powMatNat matA j) (p, q)).2
      rw [h1]
      have h2 : matVec (powMatNat matA (j + 1)) (p, q) =
          matVec matA (matVec (powMatNat matA j) (p, q)) := by
        rw [powMatNat, ← powMatNat_comm_step, matVec_mul]
      rw [h2]
  have hne_pow : ∀ k : Nat, powNat F r2 k ≠ F.zero := by
    intro k; induction k with
    | zero => exact fun h => F.zero_ne_one h.symm
    | succ u ihu =>
      intro h; cases mul_eq_zero F h with
      | inl h1 => exact ihu h1
      | inr h2 => exact hr2_ne h2
  have hnatInv : ∀ (t : Nat) (p q : Int),
      let v := matVec (powMatNat matAInv t) (p, q)
      F.mul (F.inv (powNat F r2 t)) (F.add (ofInt F p) (F.mul (ofInt F q) r)) =
      F.add (ofInt F v.1) (F.mul (ofInt F v.2) r) := by
    intro t; induction t with
    | zero =>
      intro p q
      simp [powMatNat, powNat, matVec_id, inv_one, F.one_mul]
    | succ j ih =>
      intro p q
      dsimp only
      have hne_j : powNat F r2 j ≠ F.zero := hne_pow j
      have hinv_split : F.inv (F.mul (powNat F r2 j) r2) = F.mul (F.inv r2) (F.inv (powNat F r2 j)) := by
        have hprod_ne : F.mul (powNat F r2 j) r2 ≠ F.zero := fun h => by
          cases mul_eq_zero F h with
          | inl h1 => exact hne_j h1
          | inr h2 => exact hr2_ne h2
        apply mul_left_cancel F hprod_ne
        rw [F.mul_inv_cancel _ hprod_ne, F.mul_assoc, ← F.mul_assoc r2,
            F.mul_inv_cancel _ hr2_ne, F.one_mul, F.mul_inv_cancel _ hne_j]
      rw [powNat, hinv_split, F.mul_assoc, ih p q]
      have h1 := hstepAInv (matVec (powMatNat matAInv j) (p, q)).1 (matVec (powMatNat matAInv j) (p, q)).2
      rw [h1]
      have h2 : matVec (powMatNat matAInv (j + 1)) (p, q) =
          matVec matAInv (matVec (powMatNat matAInv j) (p, q)) := by
        rw [powMatNat, ← powMatNat_comm_step, matVec_mul]
      rw [h2]
  cases k with
  | ofNat t => exact hnatA t m n
  | negSucc t => exact hnatInv (t + 1) m n

theorem iota_is_hom (x y : Gamma) : iota F (gammaMul x y) = gMul F (iota F x) (iota F y) := by
  have h4 : ∀ a b c d : K, F.add (F.add a b) (F.add c d) = F.add (F.add b d) (F.add a c) := by
    intro a b c d
    rw [F.add_comm (F.add b d), F.add_assoc a b, ← F.add_assoc b c d, F.add_comm b c,
        F.add_assoc c b d, ← F.add_assoc a c]
  apply Prod.ext
  · apply Aff0.ext
    · dsimp [iota, gammaMul, gMul, affMul]
      exact powInt_add F (ne_of_gt F (zero_lt_phi2 F)) x.1 y.1
    · dsimp [iota, gammaMul, gMul, affMul, phi2]
      have heig := powA_eigenvector_phi F F.phi F.phi_sq x.1 y.2.1 y.2.2
      dsimp only at heig
      rw [heig, ofInt_add, ofInt_add, right_distrib]
      exact h4 _ _ _ _
  · apply Aff0.ext
    · dsimp [iota, gammaMul, gMul, affMul]
      exact powInt_add F (ne_of_gt F (zero_lt_phiBar2 F)) x.1 y.1
    · dsimp [iota, gammaMul, gMul, affMul, phiBar2]
      have heig := powA_eigenvector_phi F (phiBar F) (phiBar_sq F) x.1 y.2.1 y.2.2
      dsimp only at heig
      rw [heig, ofInt_add, ofInt_add, right_distrib]
      exact h4 _ _ _ _

theorem powNat_gt_one {a : K} (ha : F.lt F.one a) {n : Nat} (hn : 0 < n) :
    F.lt F.one (powNat F a n) := by
  induction n with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp [powNat, F.one_mul]; exact ha
    | succ u =>
      have hu := ih (Nat.succ_pos u)
      have hmul := mul_lt_mul_of_pos_left F ha (F.lt_trans _ _ _ (zero_lt_one F) hu)
      rw [mul_one] at hmul
      exact F.lt_trans _ _ _ hu hmul

theorem powInt_strict_mono {a : K} (ha : F.lt F.one a) {k₁ k₂ : Int} (h : k₁ < k₂) :
    F.lt (powInt F a k₁) (powInt F a k₂) := by
  have ha0 : F.lt F.zero a := F.lt_trans _ _ _ (zero_lt_one F) ha
  have hpos : 0 < k₂ - k₁ := by omega
  have hd : k₂ = k₁ + (k₂ - k₁) := by omega
  rw [hd, powInt_add F (ne_of_gt F ha0)]
  have h1 : F.lt F.one (powInt F a (k₂ - k₁)) := by
    cases hk : k₂ - k₁ with
    | ofNat n =>
      rw [hk] at hpos; simp only [Int.ofNat_eq_natCast] at hpos
      exact powNat_gt_one F ha (by omega)
    | negSucc _ => rw [hk] at hpos; omega
  have hmul := mul_lt_mul_of_pos_left F h1 (powInt_pos F ha0 k₁)
  rw [mul_one] at hmul
  exact hmul

theorem iota_injective {x y : Gamma} (h : iota F x = iota F y) : x = y := by
  have ha := congrArg (fun p => p.1.a) h
  dsimp [iota] at ha
  have hk : x.1 = y.1 := by
    by_cases hlt : x.1 < y.1
    · exact False.elim (ne_of_lt F (powInt_strict_mono F (one_lt_phi2 F) hlt) ha)
    · by_cases hgt : y.1 < x.1
      · exact False.elim (ne_of_gt F (powInt_strict_mono F (one_lt_phi2 F) hgt) ha)
      · omega
  have hb := congrArg (fun p => p.1.b) h
  dsimp [iota] at hb
  have hdiff : F.add (ofInt F (x.2.1 - y.2.1)) (F.mul (ofInt F (x.2.2 - y.2.2)) F.phi) = F.zero := by
    have h1 : x.2.1 - y.2.1 = x.2.1 + (-y.2.1) := by omega
    have h2 : x.2.2 - y.2.2 = x.2.2 + (-y.2.2) := by omega
    rw [h1, h2, ofInt_add, ofInt_add, ofInt_neg, ofInt_neg, right_distrib, neg_mul]
    rw [F.add_assoc, ← F.add_assoc (F.neg (ofInt F y.2.1)), F.add_comm (F.neg (ofInt F y.2.1)),
        F.add_assoc, ← F.add_assoc (ofInt F x.2.1), hb, F.add_assoc,
        ← F.add_assoc (F.mul (ofInt F y.2.2) F.phi), F.add_comm (F.mul (ofInt F y.2.2) F.phi),
        F.add_assoc, add_right_neg, add_zero, add_right_neg]
  have ⟨hm, hn⟩ := int_phi_eq_zero F (x.2.1 - y.2.1) (x.2.2 - y.2.2) hdiff
  have hm' : x.2.1 = y.2.1 := by omega
  have hn' : x.2.2 = y.2.2 := by omega
  exact Prod.ext hk (Prod.ext hm' hn')

/-- Discreteness of ι(Γ) in G: every non-identity element of ι(Γ) lies outside the
    explicit open neighborhood { g ∈ G | φ⁻² < g.1.a < φ² ∧ -1 < g.1.b < 1 ∧ -1 < g.2.b < 1 }. -/
theorem iota_discrete (γ : Gamma) (hne : γ ≠ gammaOne) :
    ¬ (F.lt (phiBar2 F) (iota F γ).1.a ∧ F.lt (iota F γ).1.a (phi2 F) ∧
       F.lt (F.neg F.one) (iota F γ).1.b ∧ F.lt (iota F γ).1.b F.one ∧
       F.lt (F.neg F.one) (iota F γ).2.b ∧ F.lt (iota F γ).2.b F.one) := by
  rintro ⟨ha_lo, ha_hi, hb1_lo, hb1_hi, hb2_lo, hb2_hi⟩
  have hk0 : γ.1 = 0 := by
    by_cases hpos : 0 < γ.1
    · have hpow : fle F (phi2 F) (powInt F (phi2 F) γ.1) := by
        by_cases heq : γ.1 = 1
        · rw [heq]; change fle F (phi2 F) (F.mul F.one (phi2 F)); rw [F.one_mul]; exact Or.inr rfl
        · exact Or.inl (by
            have h1 := powInt_strict_mono F (one_lt_phi2 F) (show (1 : Int) < γ.1 by omega)
            change F.lt (F.mul F.one (phi2 F)) _ at h1; rw [F.one_mul] at h1; exact h1)
      dsimp [iota] at ha_hi
      cases hpow with
      | inl h => exact False.elim (lt_asymm F ha_hi h)
      | inr h => rw [← h] at ha_hi; exact False.elim (F.lt_irrefl _ ha_hi)
    · by_cases hneg : γ.1 < 0
      · have hpow_m1 : powInt F (phi2 F) (-1) = phiBar2 F := by
          change F.inv (F.mul F.one (phi2 F)) = phiBar2 F
          rw [F.one_mul]
          apply mul_left_cancel F (ne_of_gt F (zero_lt_phi2 F))
          rw [F.mul_inv_cancel _ (ne_of_gt F (zero_lt_phi2 F)), phi2_mul_phiBar2]
        have hpow : fle F (powInt F (phi2 F) γ.1) (phiBar2 F) := by
          by_cases heq : γ.1 = -1
          · rw [heq, hpow_m1]; exact Or.inr rfl
          · exact Or.inl (by
              have h1 := powInt_strict_mono F (one_lt_phi2 F) (show γ.1 < -1 by omega)
              rw [hpow_m1] at h1; exact h1)
        dsimp [iota] at ha_lo
        cases hpow with
        | inl h => exact False.elim (lt_asymm F ha_lo h)
        | inr h => rw [h] at ha_lo; exact False.elim (F.lt_irrefl _ ha_lo)
      · omega
  have hmn : γ.2.1 ≠ 0 ∨ γ.2.2 ≠ 0 := by
    by_cases h1 : γ.2.1 = 0
    · by_cases h2 : γ.2.2 = 0
      · cases γ with | mk g1 g2 =>
        cases g2 with | mk g21 g22 =>
        simp at hk0 h1 h2; subst hk0; subst h1; subst h2; exact False.elim (hne rfl)
      · exact Or.inr h2
    · exact Or.inl h1
  let b1 := (iota F γ).1.b
  let b2 := (iota F γ).2.b
  have hnorm : F.mul b1 b2 = ofInt F (γ.2.1 * γ.2.1 + γ.2.1 * γ.2.2 - γ.2.2 * γ.2.2) :=
    norm_int_phi_eq F γ.2.1 γ.2.2
  have hnorm_ne : γ.2.1 * γ.2.1 + γ.2.1 * γ.2.2 - γ.2.2 * γ.2.2 ≠ 0 :=
    norm_int_phi_ne_zero γ.2.1 γ.2.2 hmn
  have hprod_lt : F.lt (F.neg F.one) (F.mul b1 b2) ∧ F.lt (F.mul b1 b2) F.one := by
    have hlt1 : ∀ x y : K, F.lt (F.neg F.one) x → F.lt x F.one →
        F.lt (F.neg F.one) y → F.lt y F.one →
        F.lt (F.neg F.one) (F.mul x y) ∧ F.lt (F.mul x y) F.one := by
      intro x y hx1 hx2 hy1 hy2
      have hpos_case : ∀ u v : K, F.lt F.zero u → F.lt u F.one →
          F.lt F.zero v → F.lt v F.one → F.lt (F.mul u v) F.one := by
        intro u v hu0 hu1 hv0 hv1
        have h := mul_lt_mul_of_pos_left F hv1 hu0; rw [mul_one] at h
        exact F.lt_trans _ _ _ h hu1
      cases F.lt_total x F.zero with
      | inl hx_neg =>
        have hnx0 := neg_pos_of_neg F hx_neg
        have hnx1 : F.lt (F.neg x) F.one := by
          have := neg_lt_neg F hx1; rw [neg_neg] at this; exact this
        cases F.lt_total y F.zero with
        | inl hy_neg =>
          have hny0 := neg_pos_of_neg F hy_neg
          have hny1 : F.lt (F.neg y) F.one := by
            have := neg_lt_neg F hy1; rw [neg_neg] at this; exact this
          have hp := F.mul_pos (F.neg x) (F.neg y) hnx0 hny0; rw [neg_mul_neg] at hp
          have hlt := hpos_case (F.neg x) (F.neg y) hnx0 hnx1 hny0 hny1; rw [neg_mul_neg] at hlt
          exact ⟨F.lt_trans _ _ _ (neg_neg_of_pos F (zero_lt_one F)) hp, hlt⟩
        | inr hy_nn =>
          cases hy_nn with
          | inl hy0 =>
            rw [hy0, mul_zero]; exact ⟨neg_neg_of_pos F (zero_lt_one F), zero_lt_one F⟩
          | inr hy_pos =>
            have hlt := hpos_case (F.neg x) y hnx0 hnx1 hy_pos hy2
            rw [neg_mul] at hlt
            have hgt := neg_lt_neg F hlt; rw [neg_neg] at hgt
            have hp := F.mul_pos (F.neg x) y hnx0 hy_pos; rw [neg_mul] at hp
            have hneg := neg_neg_of_pos F hp; rw [neg_neg] at hneg
            exact ⟨hgt, F.lt_trans _ _ _ hneg (zero_lt_one F)⟩
      | inr hx_nn =>
        cases hx_nn with
        | inl hx0 =>
          rw [hx0, zero_mul]; exact ⟨neg_neg_of_pos F (zero_lt_one F), zero_lt_one F⟩
        | inr hx_pos =>
          cases F.lt_total y F.zero with
          | inl hy_neg =>
            have hny0 := neg_pos_of_neg F hy_neg
            have hny1 : F.lt (F.neg y) F.one := by
              have := neg_lt_neg F hy1; rw [neg_neg] at this; exact this
            have hlt := hpos_case x (F.neg y) hx_pos hx2 hny0 hny1
            rw [mul_neg] at hlt
            have hgt := neg_lt_neg F hlt; rw [neg_neg] at hgt
            have hp := F.mul_pos x (F.neg y) hx_pos hny0; rw [mul_neg] at hp
            have hneg := neg_neg_of_pos F hp; rw [neg_neg] at hneg
            exact ⟨hgt, F.lt_trans _ _ _ hneg (zero_lt_one F)⟩
          | inr hy_nn =>
            cases hy_nn with
            | inl hy0 =>
              rw [hy0, mul_zero]; exact ⟨neg_neg_of_pos F (zero_lt_one F), zero_lt_one F⟩
            | inr hy_pos =>
              have hp := F.mul_pos x y hx_pos hy_pos
              exact ⟨F.lt_trans _ _ _ (neg_neg_of_pos F (zero_lt_one F)) hp,
                     hpos_case x y hx_pos hx2 hy_pos hy2⟩
    exact hlt1 b1 b2 hb1_lo hb1_hi hb2_lo hb2_hi
  rw [hnorm] at hprod_lt
  let z := γ.2.1 * γ.2.1 + γ.2.1 * γ.2.2 - γ.2.2 * γ.2.2
  change F.lt (F.neg F.one) (ofInt F z) ∧ F.lt (ofInt F z) F.one at hprod_lt
  by_cases hz_pos : 0 < z
  · by_cases hz1 : z = 1
    · rw [hz1, ofInt_one] at hprod_lt; exact F.lt_irrefl _ hprod_lt.2
    · have hgt : 0 < z - 1 := by omega
      have h1 := ofInt_pos F hgt
      have h2 : z - 1 = z + (-1) := by omega
      rw [h2, ofInt_add, ofInt_neg, ofInt_one] at h1
      have h3 := add_lt_add_right F F.one h1
      rw [F.zero_add, F.add_assoc, F.add_left_neg, add_zero] at h3
      exact lt_asymm F hprod_lt.2 h3
  · have hz_neg : z < 0 := by omega
    by_cases hzm1 : z = -1
    · rw [hzm1, ofInt_neg, ofInt_one] at hprod_lt; exact F.lt_irrefl _ hprod_lt.1
    · have hgt : 0 < (-1) - z := by omega
      have h1 := ofInt_pos F hgt
      have h2 : (-1 : Int) - z = (-1) + (-z) := by omega
      rw [h2, ofInt_add, ofInt_neg, ofInt_neg, ofInt_one] at h1
      have h3 := add_lt_add_right F (ofInt F z) h1
      rw [F.zero_add, F.add_assoc, F.add_left_neg, add_zero] at h3
      exact lt_asymm F hprod_lt.1 h3

end Embedding

/-! ## Section 5: Main Rigidity Theorem (Disproof of Question 4.2) -/

section Rigidity

variable {K : Type} (F : OrderedFieldWithPhi K)

def IsGroupHomAff (ρ : Gamma → Aff0 F) : Prop :=
  ∀ x y, ρ (gammaMul x y) = affMul F (ρ x) (ρ y)

def IsGroupHomG (ρ : Gamma → GGrp F) : Prop :=
  ∀ x y, ρ (gammaMul x y) = gMul F (ρ x) (ρ y)

theorem hom_aff_one {ρ : Gamma → Aff0 F} (hρ : IsGroupHomAff F ρ) : ρ gammaOne = affOne F := by
  have h := hρ gammaOne gammaOne
  have h1 : gammaMul gammaOne gammaOne = gammaOne := by decide
  rw [h1] at h
  have h2 := congrArg (affMul F (affInv F (ρ gammaOne))) h
  rw [affMul_left_inv, ← affMul_assoc, affMul_left_inv, affOne_mul] at h2
  exact h2.symm

theorem hom_aff_inv {ρ : Gamma → Aff0 F} (hρ : IsGroupHomAff F ρ) (x : Gamma) :
    ρ (gammaInv x) = affInv F (ρ x) := by
  have h := hρ x (gammaInv x)
  have h1 : gammaMul x (gammaInv x) = gammaOne := by
    cases x with | mk k mn =>
    cases mn with | mk m n =>
    dsimp [gammaMul, gammaInv, gammaOne]
    have hk : k + -k = 0 := by omega
    rw [← matVec_mul, ← powA_add, hk]
    simp [powA, powMatNat, matVec, matId]
    omega
  rw [h1, hom_aff_one F hρ] at h
  have h2 := congrArg (affMul F (affInv F (ρ x))) h
  rw [affMul_one, ← affMul_assoc, affMul_left_inv, affOne_mul] at h2
  exact h2.symm

/-- Key classification lemma: for ANY homomorphism ρ : Γ → Aff₀(K),
    (ρ γ₁).a = 1, (ρ γ₂).a = 1, (ρ γ₂).b = ((ρ γ₀).a - 1) * (ρ γ₁).b,
    and if (ρ γ₁).b ≠ 0 then (ρ γ₀).a ∈ {φ², φ̄²}. -/
theorem hom_aff_relations {ρ : Gamma → Aff0 F} (hρ : IsGroupHomAff F ρ) :
    (ρ gamma1).a = F.one ∧
    (ρ gamma2).a = F.one ∧
    (ρ gamma2).b = F.mul (fsub F (ρ gamma0).a F.one) (ρ gamma1).b ∧
    ((ρ gamma1).b ≠ F.zero → (ρ gamma0).a = phi2 F ∨ (ρ gamma0).a = phiBar2 F) := by
  have hrel1 := congrArg ρ gamma_rel_1
  have hrel2 := congrArg ρ gamma_rel_2
  rw [hρ, hρ, hρ, hom_aff_inv F hρ] at hrel1
  rw [hρ, hρ, hρ, hρ, hom_aff_inv F hρ] at hrel2
  have ha1_eq := congrArg Aff0.a hrel1
  have ha2_eq := congrArg Aff0.a hrel2
  have ha_conj : ∀ x y : Aff0 F, (affMul F (affMul F x y) (affInv F x)).a = y.a :=
    fun x y => (affConj_formula F x y).1
  rw [ha_conj] at ha1_eq ha2_eq
  dsimp [affMul] at ha1_eq ha2_eq
  have ha2 : (ρ gamma2).a = F.one := by
    apply mul_left_cancel F (ne_of_gt F (ρ gamma1).a_pos)
    rw [mul_one, ← ha1_eq]
  have ha1 : (ρ gamma1).a = F.one := by
    rw [ha2, mul_one, mul_one] at ha2_eq
    exact ha2_eq.symm
  let a0 := (ρ gamma0).a
  let b1 := (ρ gamma1).b
  let b2 := (ρ gamma2).b
  have hb1_eq := congrArg Aff0.b hrel1
  have hb2_eq := congrArg Aff0.b hrel2
  have hconj_b1 := (affConj_formula F (ρ gamma0) (ρ gamma1)).2
  have hconj_b2 := (affConj_formula F (ρ gamma0) (ρ gamma2)).2
  change (affConj F (ρ gamma0) (ρ gamma1)).b = _ at hb1_eq
  change (affConj F (ρ gamma0) (ρ gamma2)).b = _ at hb2_eq
  rw [hconj_b1, ha1, sub_self, zero_mul, add_zero] at hb1_eq
  rw [hconj_b2, ha2, sub_self, zero_mul, add_zero] at hb2_eq
  dsimp [affMul] at hb1_eq hb2_eq
  rw [ha1, F.one_mul] at hb1_eq hb2_eq
  rw [ha2, F.one_mul] at hb2_eq
  have hb2_formula : b2 = F.mul (fsub F a0 F.one) b1 := by
    dsimp [fsub, a0, b1, b2]; rw [right_distrib, neg_mul, F.one_mul]
    exact (eq_sub_iff_add_eq F).mpr hb1_eq.symm
  refine ⟨ha1, ha2, hb2_formula, ?_⟩
  intro hb1_ne
  have hq_b1 : F.mul (F.add (F.mul a0 a0) (F.add (F.neg (F.mul (ofNat F 3) a0)) F.one)) b1 = F.zero := by
    change F.mul a0 b2 = F.add (F.add b2 b2) b1 at hb2_eq
    rw [hb2_formula] at hb2_eq
    have h3 : ofNat F 3 = F.add (F.add F.one F.one) F.one := by simp [ofNat, F.zero_add]
    have hlhs : F.mul a0 (F.mul (fsub F a0 F.one) b1) =
        F.mul (F.add (F.mul a0 a0) (F.neg a0)) b1 := by
      dsimp [fsub]; rw [← F.mul_assoc, F.left_distrib, mul_neg, mul_one]
    have hrhs : F.add (F.add (F.mul (fsub F a0 F.one) b1) (F.mul (fsub F a0 F.one) b1)) b1 =
        F.mul (F.add (F.add a0 a0) (F.neg F.one)) b1 := by
      dsimp [fsub]
      calc F.add (F.add (F.mul (F.add a0 (F.neg F.one)) b1) (F.mul (F.add a0 (F.neg F.one)) b1)) b1
          = F.add (F.mul (F.add (F.add a0 (F.neg F.one)) (F.add a0 (F.neg F.one))) b1) (F.mul F.one b1) := by
              rw [← right_distrib, F.one_mul]
        _ = F.mul (F.add (F.add (F.add a0 (F.neg F.one)) (F.add a0 (F.neg F.one))) F.one) b1 :=
              (right_distrib F _ _ _).symm
        _ = F.mul (F.add (F.add a0 a0) (F.neg F.one)) b1 := by
              congr 1
              rw [F.add_assoc (F.add a0 (F.neg F.one)), F.add_assoc a0 (F.neg F.one) F.one,
                  F.add_left_neg, add_zero, F.add_assoc, F.add_comm (F.neg F.one) a0, ← F.add_assoc]
    rw [hlhs, hrhs] at hb2_eq
    have hsub0 : fsub F (F.mul (F.add (F.mul a0 a0) (F.neg a0)) b1)
                        (F.mul (F.add (F.add a0 a0) (F.neg F.one)) b1) = F.zero := by
      rw [hb2_eq, sub_self]
    dsimp [fsub] at hsub0
    rw [← neg_mul, ← right_distrib] at hsub0
    have hcoeff : F.add (F.add (F.mul a0 a0) (F.neg a0))
                        (F.neg (F.add (F.add a0 a0) (F.neg F.one))) =
                  F.add (F.mul a0 a0) (F.add (F.neg (F.mul (ofNat F 3) a0)) F.one) := by
      rw [neg_add, neg_add, neg_neg, h3, right_distrib, right_distrib, F.one_mul, neg_add, neg_add]
      rw [F.add_assoc (F.mul a0 a0), ← F.add_assoc (F.neg a0),
          F.add_comm (F.neg a0) (F.add (F.neg a0) (F.neg a0))]
    rw [← hcoeff]; exact hsub0
  cases mul_eq_zero F hq_b1 with
  | inl hq => exact quadratic_roots F hq
  | inr h0 => exact False.elim (hb1_ne h0)

/-- Conjugating a component ρ : Γ → Aff₀(K) onto ι₁ (resp. ι₂) once a₀ and b₁ > 0 are fixed. -/
theorem hom_aff_conj_to_std {ρ : Gamma → Aff0 F} (hρ : IsGroupHomAff F ρ)
    (r : K) (hr_sq : F.mul r r = F.add r F.one)
    (ha0 : (ρ gamma0).a = F.add r F.one) (hb1_pos : F.lt F.zero (ρ gamma1).b) :
    let r2 := F.add r F.one
    ∃ g : Aff0 F,
      ρ gamma0 = affConj F g ⟨r2, F.zero, by dsimp [r2]; rw [← ha0]; exact (ρ gamma0).a_pos⟩ ∧
      ρ gamma1 = affConj F g ⟨F.one, F.one, zero_lt_one F⟩ ∧
      ρ gamma2 = affConj F g ⟨F.one, r, zero_lt_one F⟩ := by
  intro r2
  have ⟨ha1, ha2, hb2, _⟩ := hom_aff_relations F hρ
  have h1_sub_r2_ne : fsub F F.one r2 ≠ F.zero := by
    intro h0
    have hr2_eq := sub_eq_zero F h0
    have hr0 : r = F.zero := by
      apply add_right_cancel F (a := F.one)
      rw [F.zero_add]; exact hr2_eq.symm
    rw [hr0, mul_zero, F.zero_add] at hr_sq
    exact F.zero_ne_one hr_sq
  let g : Aff0 F := ⟨(ρ gamma1).b, F.mul (ρ gamma0).b (F.inv (fsub F F.one r2)), hb1_pos⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Aff0.ext
    · rw [(affConj_formula F g _).1]; exact ha0
    · rw [(affConj_formula F g _).2]
      dsimp [g]; rw [mul_zero, F.zero_add, F.mul_comm (fsub F F.one r2),
        F.mul_assoc, inv_mul_cancel F h1_sub_r2_ne, mul_one]
  · apply Aff0.ext
    · rw [(affConj_formula F g _).1]; exact ha1
    · rw [(affConj_formula F g _).2]
      dsimp [g]; rw [mul_one, sub_self, zero_mul, add_zero]
  · apply Aff0.ext
    · rw [(affConj_formula F g _).1]; exact ha2
    · rw [(affConj_formula F g _).2]
      dsimp [g]; rw [sub_self, zero_mul, add_zero, hb2, ha0]
      dsimp [r2, fsub]
      rw [F.add_assoc, add_right_neg, add_zero, F.mul_comm]

/-- Two homomorphisms Γ → G that agree on the generators γ₀, γ₁, γ₂ agree on all of Γ. -/
theorem hom_G_eq_of_eq_on_gens {ρ₁ ρ₂ : Gamma → GGrp F}
    (h1 : IsGroupHomG F ρ₁) (h2 : IsGroupHomG F ρ₂)
    (hg0 : ρ₁ gamma0 = ρ₂ gamma0) (hg1 : ρ₁ gamma1 = ρ₂ gamma1) (hg2 : ρ₁ gamma2 = ρ₂ gamma2) :
    ∀ γ, ρ₁ γ = ρ₂ γ := by
  have h1a : IsGroupHomAff F (fun γ => (ρ₁ γ).1) := fun x y => congrArg Prod.fst (h1 x y)
  have h1b : IsGroupHomAff F (fun γ => (ρ₁ γ).2) := fun x y => congrArg Prod.snd (h1 x y)
  have h2a : IsGroupHomAff F (fun γ => (ρ₂ γ).1) := fun x y => congrArg Prod.fst (h2 x y)
  have h2b : IsGroupHomAff F (fun γ => (ρ₂ γ).2) := fun x y => congrArg Prod.snd (h2 x y)
  have hone : ρ₁ gammaOne = ρ₂ gammaOne :=
    Prod.ext ((hom_aff_one F h1a).trans (hom_aff_one F h2a).symm)
             ((hom_aff_one F h1b).trans (hom_aff_one F h2b).symm)
  have hinv : ∀ x, ρ₁ x = ρ₂ x → ρ₁ (gammaInv x) = ρ₂ (gammaInv x) := by
    intro x hx
    exact Prod.ext (by rw [hom_aff_inv F h1a x, hom_aff_inv F h2a x, hx])
                   (by rw [hom_aff_inv F h1b x, hom_aff_inv F h2b x, hx])
  have hm_nat : ∀ n : Nat, ρ₁ (0, Int.ofNat n, 0) = ρ₂ (0, Int.ofNat n, 0) := by
    intro n; induction n with
    | zero => exact hone
    | succ k ih =>
      have hstep : (0, Int.ofNat (k + 1), 0) = gammaMul (0, Int.ofNat k, 0) gamma1 := by
        simp [gammaMul, gamma1, powA, powMatNat, matVec, matId]
      rw [hstep, h1, h2, ih, hg1]
  have hm_int : ∀ m : Int, ρ₁ (0, m, 0) = ρ₂ (0, m, 0) := by
    intro m; cases m with
    | ofNat n => exact hm_nat n
    | negSucc n =>
      have hneg : (0, Int.negSucc n, 0) = gammaInv (0, Int.ofNat (n + 1), 0) := by
        simp [gammaInv, powA, powMatNat, matVec, matId]; omega
      rw [hneg]; exact hinv _ (hm_nat (n + 1))
  have hn_nat : ∀ n : Nat, ρ₁ (0, 0, Int.ofNat n) = ρ₂ (0, 0, Int.ofNat n) := by
    intro n; induction n with
    | zero => exact hone
    | succ k ih =>
      have hstep : (0, 0, Int.ofNat (k + 1)) = gammaMul (0, 0, Int.ofNat k) gamma2 := by
        simp [gammaMul, gamma2, powA, powMatNat, matVec, matId]
      rw [hstep, h1, h2, ih, hg2]
  have hn_int : ∀ n : Int, ρ₁ (0, 0, n) = ρ₂ (0, 0, n) := by
    intro n; cases n with
    | ofNat t => exact hn_nat t
    | negSucc t =>
      have hneg : (0, 0, Int.negSucc t) = gammaInv (0, 0, Int.ofNat (t + 1)) := by
        simp [gammaInv, powA, powMatNat, matVec, matId]; omega
      rw [hneg]; exact hinv _ (hn_nat (t + 1))
  have hk_nat : ∀ n : Nat, ρ₁ (Int.ofNat n, 0, 0) = ρ₂ (Int.ofNat n, 0, 0) := by
    intro n; induction n with
    | zero => exact hone
    | succ k ih =>
      have hstep : (Int.ofNat (k + 1), 0, 0) = gammaMul (Int.ofNat k, 0, 0) gamma0 := by
        simp [gammaMul, gamma0, matVec]
      rw [hstep, h1, h2, ih, hg0]
  have hk_int : ∀ k : Int, ρ₁ (k, 0, 0) = ρ₂ (k, 0, 0) := by
    intro k; cases k with
    | ofNat t => exact hk_nat t
    | negSucc t =>
      have hneg : (Int.negSucc t, 0, 0) = gammaInv (Int.ofNat (t + 1), 0, 0) := by
        simp [gammaInv, matVec]; omega
      rw [hneg]; exact hinv _ (hk_nat (t + 1))
  intro ⟨k, m, n⟩
  rw [gamma_decomp k m n, h1, h1, h2, h2, hm_int m, hn_int n, hk_int k]

/-- Explicit open neighborhood of ι in Hom(Γ, G) in the pointwise convergence topology. -/
def InOpenNbhd (ρ : Gamma → GGrp F) : Prop :=
  F.lt F.zero (ρ gamma1).1.b ∧
  F.lt F.one (ρ gamma0).1.a ∧
  F.lt F.zero (ρ gamma1).2.b ∧
  F.lt (ρ gamma0).2.a F.one

theorem iota_in_open_nbhd : InOpenNbhd F (iota F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [iota, gamma1]; rw [ofInt_one, ofInt_zero, zero_mul, add_zero]; exact zero_lt_one F
  · dsimp [iota, gamma0]; change F.lt F.one (F.mul F.one (phi2 F)); rw [F.one_mul]; exact one_lt_phi2 F
  · dsimp [iota, gamma1]; rw [ofInt_one, ofInt_zero, zero_mul, add_zero]; exact zero_lt_one F
  · dsimp [iota, gamma0]; change F.lt (F.mul F.one (phiBar2 F)) F.one; rw [F.one_mul]; exact phiBar2_lt_one F

/-- MAIN RIGIDITY THEOREM: Every group homomorphism ρ : Γ → G in the explicit open
    neighborhood InOpenNbhd of ι is conjugate to ι by an explicit element g ∈ G. -/
theorem rigid_near_iota (ρ : Gamma → GGrp F) (hρ : IsGroupHomG F ρ)
    (hnb : InOpenNbhd F ρ) :
    ∃ g : GGrp F, ∀ γ : Gamma, ρ γ = gConj F g (iota F γ) := by
  have hρ1 : IsGroupHomAff F (fun γ => (ρ γ).1) := fun x y => congrArg Prod.fst (hρ x y)
  have hρ2 : IsGroupHomAff F (fun γ => (ρ γ).2) := fun x y => congrArg Prod.snd (hρ x y)
  have hrel1 := hom_aff_relations F hρ1
  have hrel2 := hom_aff_relations F hρ2
  have ha0_1 : (ρ gamma0).1.a = phi2 F := by
    cases hrel1.2.2.2 (ne_of_gt F hnb.1) with
    | inl h => exact h
    | inr h =>
      have hgt : F.lt F.one (phiBar2 F) := h ▸ hnb.2.1
      exact False.elim (lt_asymm F hgt (phiBar2_lt_one F))
  have ha0_2 : (ρ gamma0).2.a = phiBar2 F := by
    cases hrel2.2.2.2 (ne_of_gt F hnb.2.2.1) with
    | inl h =>
      have hlt : F.lt (phi2 F) F.one := h ▸ hnb.2.2.2
      exact False.elim (lt_asymm F (one_lt_phi2 F) hlt)
    | inr h => exact h
  obtain ⟨g1, hg1_0, hg1_1, hg1_2⟩ := hom_aff_conj_to_std F hρ1 F.phi F.phi_sq ha0_1 hnb.1
  obtain ⟨g2, hg2_0, hg2_1, hg2_2⟩ := hom_aff_conj_to_std F hρ2 (phiBar F) (phiBar_sq F) ha0_2 hnb.2.2.1
  refine ⟨(g1, g2), ?_⟩
  have hconj_hom : IsGroupHomG F (fun γ => gConj F (g1, g2) (iota F γ)) := by
    intro x y; dsimp only; rw [iota_is_hom, gConj_mul]
  apply hom_G_eq_of_eq_on_gens F hρ hconj_hom
  · apply Prod.ext
    · rw [hg1_0]; congr 1; apply Aff0.ext
      · dsimp [iota, gamma0]; change phi2 F = F.mul F.one (phi2 F); rw [F.one_mul]
      · dsimp [iota, gamma0]; rw [ofInt_zero, zero_mul, F.zero_add]
    · rw [hg2_0]; congr 1; apply Aff0.ext
      · dsimp [iota, gamma0]; change phiBar2 F = F.mul F.one (phiBar2 F); rw [F.one_mul]
      · dsimp [iota, gamma0]; rw [ofInt_zero, zero_mul, F.zero_add]
  · apply Prod.ext
    · rw [hg1_1]; congr 1; apply Aff0.ext
      · rfl
      · dsimp [iota, gamma1]; rw [ofInt_one, ofInt_zero, zero_mul, add_zero]
    · rw [hg2_1]; congr 1; apply Aff0.ext
      · rfl
      · dsimp [iota, gamma1]; rw [ofInt_one, ofInt_zero, zero_mul, add_zero]
  · apply Prod.ext
    · rw [hg1_2]; congr 1; apply Aff0.ext
      · rfl
      · dsimp [iota, gamma2]; rw [ofInt_zero, ofInt_one, F.one_mul, F.zero_add]
    · rw [hg2_2]; congr 1; apply Aff0.ext
      · rfl
      · dsimp [iota, gamma2]; rw [ofInt_zero, ofInt_one, F.one_mul, F.zero_add]

/-- COMPLETE DISPROOF OF QUESTION 4.2 (Baklouti-Kedim, IJOPCM 2013, p. 126). -/
theorem disproof_question_4_2 :
    (¬ Nonempty (GroupIsoGAff F)) ∧
    (¬ ∀ g h, inH F h → inH F (gConj F g h)) ∧
    (gammaMul gamma0 gamma1 ≠ gammaMul gamma1 gamma0) ∧
    (IsGroupHomG F (iota F)) ∧
    (∀ x y, iota F x = iota F y → x = y) ∧
    (∀ γ, inL F (iota F γ)) ∧
    (∀ g h, inH F h → inL F (gConj F g h) → h = gOne F) ∧
    (InOpenNbhd F (iota F)) ∧
    (∀ ρ, IsGroupHomG F ρ → InOpenNbhd F ρ → ∃ g, ∀ γ, ρ γ = gConj F g (iota F γ)) :=
  ⟨G_not_iso_Aff0 F,
   H_not_normal F,
   gamma_non_abelian,
   iota_is_hom F,
   fun _ _ h => iota_injective F h,
   iota_in_L F,
   L_acts_freely_on_G_mod_H F,
   iota_in_open_nbhd F,
   rigid_near_iota F⟩

end Rigidity

/-! ## Section 6: Concrete Non-Vacuity Witness — The Ordered Field ℚ(√5) -/

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEq (x y : QPair) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)

theorem qEq_refl (x : QPair) : qEq x x := rfl
theorem qEq_symm {x y : QPair} (h : qEq x y) : qEq y x := h.symm
theorem qEq_trans {x y z : QPair} (h1 : qEq x y) (h2 : qEq y z) : qEq x z := by
  dsimp [qEq] at *
  have hy : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  have h : x.num * (z.den : Int) * (y.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (z.den : Int), ← Int.mul_assoc]
      _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
      _ = (y.num * (z.den : Int)) * (x.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
      _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
      _ = z.num * (x.den : Int) * (y.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hy h

instance qSetoid : Setoid QPair where
  r := qEq
  iseqv := ⟨qEq_refl, qEq_symm, qEq_trans⟩

def RatQ := Quotient qSetoid

def mkQ (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk qSetoid ⟨n, d, hd⟩
def qZero : RatQ := mkQ 0 1 (by omega)
def qOne : RatQ := mkQ 1 1 (by omega)
def qFive : RatQ := mkQ 5 1 (by omega)
def qHalf : RatQ := mkQ 1 2 (by omega)

def qAddRaw (x y : QPair) : QPair :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qNegRaw (x : QPair) : QPair := ⟨-x.num, x.den, x.den_pos⟩

def qMulRaw (x y : QPair) : QPair :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def qInvRaw (x : QPair) : QPair :=
  if h : 0 < x.num then ⟨(x.den : Int), x.num.natAbs, by omega⟩
  else if h2 : x.num < 0 then ⟨-(x.den : Int), x.num.natAbs, by omega⟩
  else ⟨0, 1, by omega⟩

def qLtRaw (x y : QPair) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)

theorem nat_mul_coe (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := Int.natCast_mul a b

theorem qAdd_wd (x₁ x₂ y₁ y₂ : QPair) (hx : qEq x₁ x₂) (hy : qEq y₁ y₂) :
    qEq (qAddRaw x₁ y₁) (qAddRaw x₂ y₂) := by
  dsimp [qEq, qAddRaw] at *
  rw [Int.add_mul, Int.add_mul]
  have t1 : x₁.num * (y₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int)) =
      x₂.num * (y₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
    calc x₁.num * (y₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int))
        = (x₁.num * (x₂.den : Int)) * ((y₁.den : Int) * (y₂.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (y₁.den : Int), Int.mul_comm (y₁.den : Int) (x₂.den : Int),
                Int.mul_assoc (x₂.den : Int), ← Int.mul_assoc]
      _ = (x₂.num * (x₁.den : Int)) * ((y₁.den : Int) * (y₂.den : Int)) := by rw [hx]
      _ = x₂.num * (y₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
            rw [Int.mul_comm (y₁.den : Int) (y₂.den : Int), Int.mul_assoc,
                ← Int.mul_assoc (x₁.den : Int), Int.mul_comm (x₁.den : Int) (y₂.den : Int),
                Int.mul_assoc (y₂.den : Int), ← Int.mul_assoc]
  have t2 : y₁.num * (x₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int)) =
      y₂.num * (x₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
    calc y₁.num * (x₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int))
        = (y₁.num * (y₂.den : Int)) * ((x₁.den : Int) * (x₂.den : Int)) := by
            rw [Int.mul_comm (x₂.den : Int) (y₂.den : Int), Int.mul_assoc,
                ← Int.mul_assoc (x₁.den : Int), Int.mul_comm (x₁.den : Int) (y₂.den : Int),
                Int.mul_assoc (y₂.den : Int), ← Int.mul_assoc]
      _ = (y₂.num * (y₁.den : Int)) * ((x₁.den : Int) * (x₂.den : Int)) := by rw [hy]
      _ = y₂.num * (x₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
            rw [Int.mul_comm (x₁.den : Int) (x₂.den : Int), Int.mul_assoc,
                ← Int.mul_assoc (y₁.den : Int), Int.mul_comm (y₁.den : Int) (x₂.den : Int),
                Int.mul_assoc (x₂.den : Int), ← Int.mul_assoc,
                Int.mul_comm (y₁.den : Int) (x₁.den : Int)]
  rw [t1, t2]

theorem qNeg_wd (x₁ x₂ : QPair) (hx : qEq x₁ x₂) : qEq (qNegRaw x₁) (qNegRaw x₂) := by
  dsimp [qEq, qNegRaw] at *; rw [Int.neg_mul, Int.neg_mul, hx]

theorem qMul_wd (x₁ x₂ y₁ y₂ : QPair) (hx : qEq x₁ x₂) (hy : qEq y₁ y₂) :
    qEq (qMulRaw x₁ y₁) (qMulRaw x₂ y₂) := by
  dsimp [qEq, qMulRaw] at *
  calc x₁.num * y₁.num * ((x₂.den : Int) * (y₂.den : Int))
      = (x₁.num * (x₂.den : Int)) * (y₁.num * (y₂.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc y₁.num, Int.mul_comm y₁.num (x₂.den : Int),
              Int.mul_assoc (x₂.den : Int), ← Int.mul_assoc]
    _ = (x₂.num * (x₁.den : Int)) * (y₂.num * (y₁.den : Int)) := by rw [hx, hy]
    _ = x₂.num * y₂.num * ((x₁.den : Int) * (y₁.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (x₁.den : Int), Int.mul_comm (x₁.den : Int) y₂.num,
              Int.mul_assoc y₂.num, ← Int.mul_assoc]

theorem qInv_wd (x₁ x₂ : QPair) (hx : qEq x₁ x₂) : qEq (qInvRaw x₁) (qInvRaw x₂) := by
  dsimp [qEq, qInvRaw] at *
  have hd1 : (0 : Int) < (x₁.den : Int) := by have := x₁.den_pos; omega
  have hd2 : (0 : Int) < (x₂.den : Int) := by have := x₂.den_pos; omega
  by_cases h1 : 0 < x₁.num
  · have h2 : 0 < x₂.num := by
      have hp : 0 < x₁.num * (x₂.den : Int) := Int.mul_pos h1 hd2
      rw [hx] at hp
      by_cases hc : x₂.num ≤ 0
      · have hle : x₂.num * (x₁.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hc (by omega)
        omega
      · omega
    simp only [h1, h2, dite_true]
    have ha1 : (x₁.num.natAbs : Int) = x₁.num := by omega
    have ha2 : (x₂.num.natAbs : Int) = x₂.num := by omega
    rw [ha1, ha2, Int.mul_comm (x₁.den : Int), Int.mul_comm (x₂.den : Int), hx]
  · by_cases h1n : x₁.num < 0
    · have h2 : ¬ 0 < x₂.num := by
        intro hc
        have hp : 0 < x₂.num * (x₁.den : Int) := Int.mul_pos hc hd1
        rw [← hx] at hp
        have hn : x₁.num * (x₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        omega
      have h2n : x₂.num < 0 := by
        have hn : x₁.num * (x₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [hx] at hn
        by_cases hc : 0 ≤ x₂.num
        · have hge : 0 ≤ x₂.num * (x₁.den : Int) := Int.mul_nonneg hc (by omega)
          omega
        · omega
      simp only [h1, h2, h1n, h2n, dite_false, dite_true]
      have ha1 : (x₁.num.natAbs : Int) = -x₁.num := by omega
      have ha2 : (x₂.num.natAbs : Int) = -x₂.num := by omega
      rw [ha1, ha2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.mul_comm (x₁.den : Int), Int.mul_comm (x₂.den : Int), hx]
    · have hz1 : x₁.num = 0 := by omega
      rw [hz1, Int.zero_mul] at hx
      have hz2 : x₂.num = 0 := by
        cases Int.mul_eq_zero.mp hx.symm with
        | inl h => exact h
        | inr h => omega
      simp [hz1, hz2]

theorem qLt_wd (x₁ x₂ y₁ y₂ : QPair) (hx : qEq x₁ x₂) (hy : qEq y₁ y₂) :
    qLtRaw x₁ y₁ = qLtRaw x₂ y₂ := by
  apply propext
  dsimp [qLtRaw, qEq] at *
  have hd1 : (0 : Int) < (x₁.den : Int) := by have := x₁.den_pos; omega
  have hd2 : (0 : Int) < (x₂.den : Int) := by have := x₂.den_pos; omega
  have he1 : (0 : Int) < (y₁.den : Int) := by have := y₁.den_pos; omega
  have he2 : (0 : Int) < (y₂.den : Int) := by have := y₂.den_pos; omega
  have hp1 : (0 : Int) < (x₂.den : Int) * (y₂.den : Int) := Int.mul_pos hd2 he2
  have hp2 : (0 : Int) < (x₁.den : Int) * (y₁.den : Int) := Int.mul_pos hd1 he1
  have hiff : ∀ a b c : Int, 0 < c → (a < b ↔ a * c < b * c) := fun a b c hc =>
    ⟨fun h => Int.mul_lt_mul_of_pos_right h hc, fun h => Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hc)⟩
  rw [hiff _ _ _ hp1]
  conv => rhs; rw [hiff _ _ _ hp2]
  have hL : x₁.num * (y₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int)) =
      x₂.num * (y₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
    calc x₁.num * (y₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int))
        = (x₁.num * (x₂.den : Int)) * ((y₁.den : Int) * (y₂.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (y₁.den : Int), Int.mul_comm (y₁.den : Int) (x₂.den : Int),
                Int.mul_assoc (x₂.den : Int), ← Int.mul_assoc]
      _ = (x₂.num * (x₁.den : Int)) * ((y₁.den : Int) * (y₂.den : Int)) := by rw [hx]
      _ = x₂.num * (y₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
            rw [Int.mul_comm (y₁.den : Int) (y₂.den : Int), Int.mul_assoc,
                ← Int.mul_assoc (x₁.den : Int), Int.mul_comm (x₁.den : Int) (y₂.den : Int),
                Int.mul_assoc (y₂.den : Int), ← Int.mul_assoc]
  have hR : y₁.num * (x₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int)) =
      y₂.num * (x₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
    calc y₁.num * (x₁.den : Int) * ((x₂.den : Int) * (y₂.den : Int))
        = (y₁.num * (y₂.den : Int)) * ((x₁.den : Int) * (x₂.den : Int)) := by
            rw [Int.mul_comm (x₂.den : Int) (y₂.den : Int), Int.mul_assoc,
                ← Int.mul_assoc (x₁.den : Int), Int.mul_comm (x₁.den : Int) (y₂.den : Int),
                Int.mul_assoc (y₂.den : Int), ← Int.mul_assoc]
      _ = (y₂.num * (y₁.den : Int)) * ((x₁.den : Int) * (x₂.den : Int)) := by rw [hy]
      _ = y₂.num * (x₂.den : Int) * ((x₁.den : Int) * (y₁.den : Int)) := by
            rw [Int.mul_comm (x₁.den : Int) (x₂.den : Int), Int.mul_assoc,
                ← Int.mul_assoc (y₁.den : Int), Int.mul_comm (y₁.den : Int) (x₂.den : Int),
                Int.mul_assoc (x₂.den : Int), ← Int.mul_assoc,
                Int.mul_comm (y₁.den : Int) (x₁.den : Int)]
  rw [hL, hR]

def qAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => Quotient.mk qSetoid (qAddRaw x y))
    (fun _ _ _ _ hx hy => Quotient.sound (qAdd_wd _ _ _ _ hx hy))

def qNeg : RatQ → RatQ :=
  Quotient.lift (fun x => Quotient.mk qSetoid (qNegRaw x))
    (fun _ _ hx => Quotient.sound (qNeg_wd _ _ hx))

def qMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => Quotient.mk qSetoid (qMulRaw x y))
    (fun _ _ _ _ hx hy => Quotient.sound (qMul_wd _ _ _ _ hx hy))

def qInv : RatQ → RatQ :=
  Quotient.lift (fun x => Quotient.mk qSetoid (qInvRaw x))
    (fun _ _ hx => Quotient.sound (qInv_wd _ _ hx))

def qLt : RatQ → RatQ → Prop :=
  Quotient.lift₂ qLtRaw (fun a₁ b₁ a₂ b₂ ha hb => qLt_wd a₁ a₂ b₁ b₂ ha hb)

theorem qAdd_assoc (a b c : RatQ) : qAdd (qAdd a b) c = qAdd a (qAdd b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qAddRaw]
  have hden : (x.den : Int) * (y.den : Int) * (z.den : Int) =
      (x.den : Int) * ((y.den : Int) * (z.den : Int)) := Int.mul_assoc _ _ _
  have hnum : (x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) +
      z.num * ((x.den : Int) * (y.den : Int)) =
      x.num * ((y.den : Int) * (z.den : Int)) +
      (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc x.num, Int.add_assoc]
    congr 1
    rw [Int.mul_assoc y.num, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc y.num]
    congr 1
    rw [Int.mul_comm (x.den : Int) (y.den : Int), Int.mul_assoc z.num]
  rw [hnum, hden]

theorem qAdd_comm (a b : RatQ) : qAdd a b = qAdd b a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qAddRaw]; rw [Int.mul_comm (y.den : Int) (x.den : Int), Int.add_comm]

theorem qZero_add (a : RatQ) : qAdd qZero a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qAddRaw, qZero, mkQ]; simp

theorem qAdd_left_neg (a : RatQ) : qAdd (qNeg a) a = qZero := by
  refine Quotient.inductionOn a fun x => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qAddRaw, qNegRaw, qZero, mkQ]; rw [Int.neg_mul]; omega

theorem qMul_assoc (a b c : RatQ) : qMul (qMul a b) c = qMul a (qMul b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qMulRaw]
  rw [Int.mul_assoc (x.num * y.num), ← Int.mul_assoc (x.num * y.num), Int.mul_assoc x.num y.num z.num,
      Int.mul_assoc (x.den : Int)]

theorem qMul_comm (a b : RatQ) : qMul a b = qMul b a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qMulRaw]; rw [Int.mul_comm x.num y.num, Int.mul_comm (y.den : Int) (x.den : Int)]

theorem qOne_mul (a : RatQ) : qMul qOne a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qMulRaw, qOne, mkQ]; simp

theorem qLeft_distrib (a b c : RatQ) : qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qMulRaw, qAddRaw]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have t1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
      x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    calc x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = (x.num * y.num) * ((z.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num y.num, Int.mul_assoc]
      _ = (x.num * y.num) * (((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            congr 1
            rw [Int.mul_comm (z.den : Int), Int.mul_assoc ((x.den : Int) * (y.den : Int)),
                Int.mul_comm ((x.den : Int) * (y.den : Int)), Int.mul_assoc ((x.den : Int) * (z.den : Int)),
                Int.mul_comm (z.den : Int), Int.mul_assoc (x.den : Int), Int.mul_assoc (x.den : Int), ← Int.mul_assoc (x.den : Int) (z.den : Int)]
      _ = x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
  have t2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
      x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    calc x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = (x.num * z.num) * ((y.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num z.num, Int.mul_assoc]
      _ = (x.num * z.num) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            congr 1
            rw [← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) ((x.den : Int) * (y.den : Int)),
                Int.mul_assoc ((x.den : Int) * (y.den : Int)),
                ← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) (x.den : Int),
                Int.mul_assoc (x.den : Int), Int.mul_assoc (x.den : Int), ← Int.mul_assoc (x.den : Int) (y.den : Int)]
      _ = x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
  rw [t1, t2]

theorem qMul_inv_cancel (a : RatQ) (ha : a ≠ qZero) : qMul a (qInv a) = qOne := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound (show qEq _ _ from ?_)) ha
  have hne : x.num ≠ 0 := by
    intro h0; apply hx; apply Quotient.sound
    show qEq _ _; dsimp [qEq, qZero, mkQ]; rw [h0]; simp
  dsimp [qEq, qMulRaw, qInvRaw, qOne, mkQ]
  by_cases hpos : 0 < x.num
  · simp only [hpos, dite_true]
    have ha1 : (x.num.natAbs : Int) = x.num := by omega
    rw [ha1]; simp [Int.mul_comm]
  · have hneg : x.num < 0 := by omega
    simp only [hpos, hneg, dite_false, dite_true]
    have ha1 : (x.num.natAbs : Int) = -x.num := by omega
    rw [ha1, Int.mul_neg, Int.mul_neg]; simp [Int.mul_comm]

theorem qLt_irrefl (a : RatQ) : ¬ qLt a a :=
  Quotient.inductionOn a fun _ h => Int.lt_irrefl _ h

theorem qLt_trans (a b c : RatQ) : qLt a b → qLt b c → qLt a c := by
  refine Quotient.inductionOn₃ a b c fun x y z h1 h2 => ?_
  dsimp [qLt, qLtRaw] at *
  have hx : (0 : Int) < (x.den : Int) := by have := x.den_pos; omega
  have hy : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
  have hz : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
  have m1 := Int.mul_lt_mul_of_pos_right h1 hz
  have m2 := Int.mul_lt_mul_of_pos_right h2 hx
  have eq1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
  rw [eq1] at m1
  have m3 := Int.lt_trans m1 m2
  have eq2 : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  have eq3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  rw [eq2, eq3] at m3
  exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hy)

theorem qLt_total (a b : RatQ) : qLt a b ∨ a = b ∨ qLt b a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  dsimp [qLt, qLtRaw]
  by_cases h1 : x.num * (y.den : Int) < y.num * (x.den : Int)
  · exact Or.inl h1
  · by_cases h2 : y.num * (x.den : Int) < x.num * (y.den : Int)
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (Quotient.sound (show qEq x y from by dsimp [qEq]; omega)))

theorem qAdd_lt_add_left (a b c : RatQ) : qLt a b → qLt (qAdd c a) (qAdd c b) := by
  refine Quotient.inductionOn₃ a b c fun x y z h => ?_
  change qLtRaw x y at h
  change qLtRaw (qAddRaw z x) (qAddRaw z y)
  dsimp [qLtRaw, qAddRaw] at *
  have hz : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
  rw [Int.add_mul, Int.add_mul]
  have hc : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int)) =
      z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (x.den : Int), Int.mul_comm (x.den : Int) (z.den : Int),
        Int.mul_assoc (z.den : Int), Int.mul_comm (x.den : Int) (y.den : Int),
        ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (y.den : Int),
        Int.mul_assoc (y.den : Int), ← Int.mul_assoc]
  rw [hc]
  have hzz : (0 : Int) < (z.den : Int) * (z.den : Int) := Int.mul_pos hz hz
  have hm := Int.mul_lt_mul_of_pos_right h hzz
  have eqL : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int)) =
      x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by
    rw [Int.mul_comm (z.den : Int) (y.den : Int), Int.mul_assoc,
        ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (y.den : Int),
        Int.mul_assoc (y.den : Int), ← Int.mul_assoc]
  have eqR : y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int)) =
      y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by
    rw [Int.mul_comm (z.den : Int) (x.den : Int), Int.mul_assoc,
        ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (x.den : Int),
        Int.mul_assoc (x.den : Int), ← Int.mul_assoc]
  rw [eqL, eqR]; omega

theorem qMul_pos (a b : RatQ) : qLt qZero a → qLt qZero b → qLt qZero (qMul a b) := by
  refine Quotient.inductionOn₂ a b fun x y hx hy => ?_
  change qLtRaw ⟨0, 1, _⟩ x at hx
  change qLtRaw ⟨0, 1, _⟩ y at hy
  change qLtRaw ⟨0, 1, _⟩ (qMulRaw x y)
  dsimp [qLtRaw, qMulRaw] at *
  have hx1 : 0 < x.num := by omega
  have hy1 : 0 < y.num := by omega
  have hp := Int.mul_pos hx1 hy1; omega

/-! Rational helpers -/

theorem qAdd_zero (a : RatQ) : qAdd a qZero = a := by rw [qAdd_comm, qZero_add]
theorem qAdd_right_neg (a : RatQ) : qAdd a (qNeg a) = qZero := by rw [qAdd_comm, qAdd_left_neg]
theorem qMul_one (a : RatQ) : qMul a qOne = a := by rw [qMul_comm, qOne_mul]
theorem qRight_distrib (a b c : RatQ) : qMul (qAdd a b) c = qAdd (qMul a c) (qMul b c) := by
  rw [qMul_comm, qLeft_distrib, qMul_comm c a, qMul_comm c b]
theorem qZero_mul (a : RatQ) : qMul qZero a = qZero := by
  refine Quotient.inductionOn a fun x => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qMulRaw, qZero, mkQ]; simp
theorem qMul_zero (a : RatQ) : qMul a qZero = qZero := by rw [qMul_comm, qZero_mul]
theorem qNeg_mul (a b : RatQ) : qMul (qNeg a) b = qNeg (qMul a b) := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qMulRaw, qNegRaw]; rw [Int.neg_mul]
theorem qMul_neg (a b : RatQ) : qMul a (qNeg b) = qNeg (qMul a b) := by
  rw [qMul_comm, qNeg_mul, qMul_comm]
theorem qNeg_neg (a : RatQ) : qNeg (qNeg a) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qNegRaw]; rw [Int.neg_neg]
theorem qNeg_mul_neg (a b : RatQ) : qMul (qNeg a) (qNeg b) = qMul a b := by
  rw [qNeg_mul, qMul_neg, qNeg_neg]
theorem qNeg_add (a b : RatQ) : qNeg (qAdd a b) = qAdd (qNeg a) (qNeg b) := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound (show qEq _ _ from ?_)
  dsimp [qEq, qNegRaw, qAddRaw]; rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
theorem qNeg_zero : qNeg qZero = qZero :=
  Quotient.sound (show qEq _ _ from by dsimp [qEq, qNegRaw, qZero, mkQ])
theorem qZero_lt_one : qLt qZero qOne := by
  change qLtRaw ⟨0, 1, _⟩ ⟨1, 1, _⟩; dsimp [qLtRaw]; omega
theorem qZero_lt_five : qLt qZero qFive := by
  change qLtRaw ⟨0, 1, _⟩ ⟨5, 1, _⟩; dsimp [qLtRaw]; omega
theorem qLt_asymm {a b : RatQ} (h1 : qLt a b) (h2 : qLt b a) : False := qLt_irrefl a (qLt_trans a b a h1 h2)
theorem qNeg_pos_of_neg {a : RatQ} (h : qLt a qZero) : qLt qZero (qNeg a) := by
  have h1 := qAdd_lt_add_left a qZero (qNeg a) h; rw [qAdd_left_neg, qAdd_zero] at h1; exact h1
theorem qNeg_neg_of_pos {a : RatQ} (h : qLt qZero a) : qLt (qNeg a) qZero := by
  have h1 := qAdd_lt_add_left qZero a (qNeg a) h; rw [qAdd_zero, qAdd_left_neg] at h1; exact h1
theorem qAdd_lt_add {a b c d : RatQ} (h1 : qLt a b) (h2 : qLt c d) : qLt (qAdd a c) (qAdd b d) := by
  have t1 : qLt (qAdd a c) (qAdd b c) := by
    rw [qAdd_comm a c, qAdd_comm b c]; exact qAdd_lt_add_left a b c h1
  exact qLt_trans _ _ _ t1 (qAdd_lt_add_left c d b h2)
theorem qMul_lt_mul_of_pos_left {a b c : RatQ} (h : qLt a b) (hc : qLt qZero c) :
    qLt (qMul c a) (qMul c b) := by
  have h1 := qAdd_lt_add_left a b (qNeg a) h; rw [qAdd_left_neg] at h1
  have hp := qMul_pos c (qAdd (qNeg a) b) hc h1
  rw [qLeft_distrib, qMul_neg] at hp
  have h2 := qAdd_lt_add_left qZero (qAdd (qNeg (qMul c a)) (qMul c b)) (qMul c a) hp
  rw [qAdd_zero, ← qAdd_assoc, qAdd_right_neg, qZero_add] at h2
  exact h2
theorem qMul_lt_mul_of_pos_right {a b c : RatQ} (h : qLt a b) (hc : qLt qZero c) :
    qLt (qMul a c) (qMul b c) := by
  rw [qMul_comm a c, qMul_comm b c]; exact qMul_lt_mul_of_pos_left h hc
theorem qSq_lt_sq {a b : RatQ} (ha : qLt qZero a) (h : qLt a b) : qLt (qMul a a) (qMul b b) :=
  qLt_trans _ _ _ (qMul_lt_mul_of_pos_left h ha) (qMul_lt_mul_of_pos_right h (qLt_trans _ _ _ ha h))
theorem qAdd_nonneg_pos {a b : RatQ} (ha : qLt qZero a ∨ a = qZero) (hb : qLt qZero b) :
    qLt qZero (qAdd a b) := by
  cases ha with
  | inl h => have h1 := qAdd_lt_add h hb; rw [qZero_add] at h1; exact h1
  | inr h => rw [h, qZero_add]; exact hb
theorem qSub_pos_iff {a b : RatQ} : qLt qZero (qAdd a (qNeg b)) ↔ qLt b a := by
  constructor
  · intro h
    have h1 := qAdd_lt_add_left qZero (qAdd a (qNeg b)) b h
    rw [qAdd_zero, qAdd_comm a (qNeg b), ← qAdd_assoc, qAdd_right_neg, qZero_add] at h1
    exact h1
  · intro h
    have h1 := qAdd_lt_add_left b a (qNeg b) h
    rw [qAdd_left_neg, qAdd_comm (qNeg b) a] at h1; exact h1
theorem qSub_neg_iff {a b : RatQ} : qLt (qAdd a (qNeg b)) qZero ↔ qLt a b := by
  constructor
  · intro h
    have h1 := qAdd_lt_add_left (qAdd a (qNeg b)) qZero b h
    rw [qAdd_zero, qAdd_comm a (qNeg b), ← qAdd_assoc, qAdd_right_neg, qZero_add] at h1
    exact h1
  · intro h
    have h1 := qAdd_lt_add_left a b (qNeg b) h
    rw [qAdd_left_neg, qAdd_comm (qNeg b) a] at h1; exact h1

/-- The ordered quadratic field ℚ(√5) = { a + b√5 | a, b ∈ ℚ }. -/
structure QSqrt5 where
  a : RatQ
  b : RatQ

def sZero : QSqrt5 := ⟨qZero, qZero⟩
def sOne : QSqrt5 := ⟨qOne, qZero⟩
def sPhi : QSqrt5 := ⟨qHalf, qHalf⟩
def sAdd (x y : QSqrt5) : QSqrt5 := ⟨qAdd x.a y.a, qAdd x.b y.b⟩
def sNeg (x : QSqrt5) : QSqrt5 := ⟨qNeg x.a, qNeg x.b⟩
def sConj (x : QSqrt5) : QSqrt5 := ⟨x.a, qNeg x.b⟩
def sMul (x y : QSqrt5) : QSqrt5 :=
  ⟨qAdd (qMul x.a y.a) (qMul qFive (qMul x.b y.b)),
   qAdd (qMul x.a y.b) (qMul x.b y.a)⟩

def sNorm (x : QSqrt5) : RatQ := qAdd (qMul x.a x.a) (qNeg (qMul qFive (qMul x.b x.b)))

def sInv (x : QSqrt5) : QSqrt5 :=
  let d := qInv (sNorm x)
  ⟨qMul x.a d, qMul (qNeg x.b) d⟩

def sPos (x : QSqrt5) : Prop :=
  (qLt qZero x.a ∧ (qLt qZero x.b ∨ x.b = qZero)) ∨
  ((qLt qZero x.a ∨ x.a = qZero) ∧ qLt qZero x.b) ∨
  (qLt qZero x.a ∧ qLt x.b qZero ∧ qLt (qMul qFive (qMul x.b x.b)) (qMul x.a x.a)) ∨
  (qLt x.a qZero ∧ qLt qZero x.b ∧ qLt (qMul x.a x.a) (qMul qFive (qMul x.b x.b)))

def sLt (x y : QSqrt5) : Prop := sPos (sAdd y (sNeg x))

theorem sAdd_assoc (x y z : QSqrt5) : sAdd (sAdd x y) z = sAdd x (sAdd y z) := by
  dsimp [sAdd]; rw [qAdd_assoc, qAdd_assoc]

theorem sAdd_comm (x y : QSqrt5) : sAdd x y = sAdd y x := by
  dsimp [sAdd]; rw [qAdd_comm x.a, qAdd_comm x.b]

theorem sZero_add (x : QSqrt5) : sAdd sZero x = x := by
  cases x; dsimp [sAdd, sZero]; rw [qZero_add, qZero_add]

theorem sAdd_left_neg (x : QSqrt5) : sAdd (sNeg x) x = sZero := by
  dsimp [sAdd, sNeg, sZero]; rw [qAdd_left_neg, qAdd_left_neg]

theorem sMul_comm (x y : QSqrt5) : sMul x y = sMul y x := by
  dsimp [sMul]; congr 1
  · rw [qMul_comm x.a y.a, qMul_comm x.b y.b]
  · rw [qMul_comm x.a y.b, qMul_comm x.b y.a, qAdd_comm]

theorem sOne_mul (x : QSqrt5) : sMul sOne x = x := by
  cases x; dsimp [sMul, sOne]
  rw [qOne_mul, qZero_mul, qMul_zero, qAdd_zero, qOne_mul, qZero_mul, qAdd_zero]

theorem sLeft_distrib (x y z : QSqrt5) : sMul x (sAdd y z) = sAdd (sMul x y) (sMul x z) := by
  dsimp [sMul, sAdd]; congr 1
  · rw [qLeft_distrib, qLeft_distrib, qLeft_distrib]
    rw [qAdd_assoc, ← qAdd_assoc (qMul x.a z.a), qAdd_comm (qMul x.a z.a), qAdd_assoc, ← qAdd_assoc]
  · rw [qLeft_distrib, qLeft_distrib]
    rw [qAdd_assoc, ← qAdd_assoc (qMul x.a z.b), qAdd_comm (qMul x.a z.b), qAdd_assoc, ← qAdd_assoc]

theorem sMul_assoc (x y z : QSqrt5) : sMul (sMul x y) z = sMul x (sMul y z) := by
  have h4 : ∀ a b c d : RatQ, qAdd (qAdd a b) (qAdd c d) = qAdd (qAdd a c) (qAdd d b) := by
    intro a b c d
    rw [qAdd_assoc, ← qAdd_assoc b c d, qAdd_comm b c, qAdd_assoc c b d, qAdd_comm b d, ← qAdd_assoc]
  dsimp [sMul]; congr 1
  · rw [qRight_distrib, qRight_distrib, qLeft_distrib, qLeft_distrib, qLeft_distrib,
        qLeft_distrib, qMul_assoc x.a, qMul_assoc x.a,
        qMul_assoc qFive (qMul x.b y.b) z.a, qMul_assoc x.b y.b z.a,
        qMul_assoc x.b y.a z.b,
        qMul_comm x.a (qMul qFive (qMul y.b z.b)), qMul_assoc qFive (qMul y.b z.b) x.a,
        qMul_comm (qMul y.b z.b) x.a]
    exact h4 _ _ _ _
  · rw [qRight_distrib, qRight_distrib, qLeft_distrib, qLeft_distrib,
        qMul_assoc x.a, qMul_assoc x.a, qMul_assoc x.b,
        qMul_assoc qFive (qMul x.b y.b) z.b, qMul_assoc x.b y.b z.b,
        qMul_comm x.b (qMul qFive (qMul y.b z.b)), qMul_assoc qFive (qMul y.b z.b) x.b,
        qMul_comm (qMul y.b z.b) x.b]
    exact h4 _ _ _ _

theorem sConj_mul (x y : QSqrt5) : sConj (sMul x y) = sMul (sConj x) (sConj y) := by
  dsimp [sConj, sMul]; congr 1
  · rw [qNeg_mul_neg]
  · rw [qNeg_add, qMul_neg, qNeg_mul]

theorem sMul_conj (x : QSqrt5) : sMul x (sConj x) = ⟨sNorm x, qZero⟩ := by
  dsimp [sMul, sConj, sNorm]; congr 1
  · rw [qMul_neg, qMul_neg]
  · rw [qMul_neg, qMul_comm x.b x.a, qAdd_left_neg]

theorem sNorm_mul (x y : QSqrt5) : sNorm (sMul x y) = qMul (sNorm x) (sNorm y) := by
  have h1 : sMul (sMul x y) (sConj (sMul x y)) = ⟨sNorm (sMul x y), qZero⟩ := sMul_conj (sMul x y)
  have h2 : sMul (sMul x y) (sConj (sMul x y)) = sMul (sMul x (sConj x)) (sMul y (sConj y)) := by
    rw [sConj_mul, sMul_assoc, ← sMul_assoc y (sConj x), sMul_comm y (sConj x),
        sMul_assoc (sConj x), ← sMul_assoc]
  rw [h2, sMul_conj, sMul_conj] at h1
  have ha := congrArg QSqrt5.a h1
  dsimp [sMul] at ha
  rw [qZero_mul, qMul_zero, qAdd_zero] at ha
  exact ha.symm

theorem qNorm_ne_zero (x : QSqrt5) (hx : x ≠ sZero) : sNorm x ≠ qZero := by
  cases x with | mk xa xb =>
  refine Quotient.inductionOn₂ xa xb (fun p q hne h0 => ?_) hx
  have h0' : qEq _ _ := Quotient.exact h0
  dsimp [qEq, qAddRaw, qNegRaw, qMulRaw, qFive, qZero, mkQ] at h0'
  simp only [Int.mul_one, Int.one_mul, Int.zero_mul, Int.neg_mul] at h0'
  have hsq : (p.num * (q.den : Int)) * (p.num * (q.den : Int)) =
      5 * ((q.num * (p.den : Int)) * (q.num * (p.den : Int))) := by
    have hL : p.num * p.num * ((q.den : Int) * (q.den : Int)) =
        (p.num * (q.den : Int)) * (p.num * (q.den : Int)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc p.num (q.den : Int),
          Int.mul_comm p.num (q.den : Int), Int.mul_assoc (q.den : Int), ← Int.mul_assoc,
          Int.mul_comm (q.den : Int) p.num]
    have hR : 5 * (q.num * q.num) * ((p.den : Int) * (p.den : Int)) =
        5 * ((q.num * (p.den : Int)) * (q.num * (p.den : Int))) := by
      rw [Int.mul_assoc 5]
      congr 1
      rw [Int.mul_assoc, ← Int.mul_assoc q.num (p.den : Int),
          Int.mul_comm q.num (p.den : Int), Int.mul_assoc (p.den : Int), ← Int.mul_assoc,
          Int.mul_comm (p.den : Int) q.num]
    rw [← hL, ← hR]; omega
  by_cases hq : q.num * (p.den : Int) = 0
  · rw [hq] at hsq
    have hp0 : p.num * (q.den : Int) = 0 := by
      have : (p.num * (q.den : Int)) * (p.num * (q.den : Int)) = 0 := by omega
      cases Int.mul_eq_zero.mp this with | inl h => exact h | inr h => exact h
    have hp : p.num = 0 := by
      cases Int.mul_eq_zero.mp hp0 with | inl h => exact h | inr h => have := q.den_pos; omega
    have hqn : q.num = 0 := by
      cases Int.mul_eq_zero.mp hq with | inl h => exact h | inr h => have := p.den_pos; omega
    apply hne
    have e1 : Quotient.mk qSetoid p = qZero :=
      Quotient.sound (show qEq _ _ from by dsimp [qEq, qZero, mkQ]; rw [hp]; simp)
    have e2 : Quotient.mk qSetoid q = qZero :=
      Quotient.sound (show qEq _ _ from by dsimp [qEq, qZero, mkQ]; rw [hqn]; simp)
    rw [e1, e2]; rfl
  · exact int_sq_ne_five_mul_sq _ _ hq hsq

theorem sMul_inv_cancel (x : QSqrt5) (hx : x ≠ sZero) : sMul x (sInv x) = sOne := by
  have hn : sNorm x ≠ qZero := qNorm_ne_zero x hx
  have h1 : sInv x = sMul (sConj x) ⟨qInv (sNorm x), qZero⟩ := by
    dsimp [sInv, sConj, sMul]
    rw [qMul_zero, qMul_zero, qAdd_zero, qMul_zero, qZero_add]
  rw [h1, ← sMul_assoc, sMul_conj]
  dsimp [sMul, sOne]
  rw [qMul_inv_cancel (sNorm x) hn, qZero_mul, qMul_zero, qAdd_zero, qMul_zero, qZero_mul, qAdd_zero]

theorem sPos_trichotomy (x : QSqrt5) : sPos x ∨ x = sZero ∨ sPos (sNeg x) := by
  cases x with | mk a b =>
  have hfive_sq_ne : a ≠ qZero ∨ b ≠ qZero → qMul a a ≠ qMul qFive (qMul b b) := by
    intro hne heq
    have h0 : sNorm ⟨a, b⟩ = qZero := by dsimp [sNorm]; rw [heq, qAdd_right_neg]
    exact qNorm_ne_zero ⟨a, b⟩ (fun h => by
      cases hne with
      | inl h1 => exact h1 (congrArg QSqrt5.a h)
      | inr h1 => exact h1 (congrArg QSqrt5.b h)) h0
  cases qLt_total qZero a with
  | inl ha_pos =>
    cases qLt_total qZero b with
    | inl hb_pos => exact Or.inl (Or.inl ⟨ha_pos, Or.inl hb_pos⟩)
    | inr hb1 =>
      cases hb1 with
      | inl hb0 => exact Or.inl (Or.inl ⟨ha_pos, Or.inr hb0.symm⟩)
      | inr hb_neg =>
        cases qLt_total (qMul qFive (qMul b b)) (qMul a a) with
        | inl hlt => exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ha_pos, hb_neg, hlt⟩)))
        | inr h1 =>
          cases h1 with
          | inl heq => exact False.elim (hfive_sq_ne (Or.inl (fun h => qLt_irrefl _ (h ▸ ha_pos))) heq.symm)
          | inr hgt =>
            right; right
            refine Or.inr (Or.inr (Or.inr ⟨qNeg_neg_of_pos ha_pos, qNeg_pos_of_neg hb_neg, ?_⟩))
            dsimp [sNeg]; rw [qNeg_mul_neg, qNeg_mul_neg]; exact hgt
  | inr ha1 =>
    cases ha1 with
    | inl ha0 =>
      cases qLt_total qZero b with
      | inl hb_pos => exact Or.inl (Or.inr (Or.inl ⟨Or.inr ha0.symm, hb_pos⟩))
      | inr hb1 =>
        cases hb1 with
        | inl hb0 => right; left; rw [← ha0, ← hb0]; rfl
        | inr hb_neg =>
          right; right
          refine Or.inr (Or.inl ⟨Or.inr ?_, qNeg_pos_of_neg hb_neg⟩)
          dsimp [sNeg]; rw [← ha0, qNeg_zero]
    | inr ha_neg =>
      cases qLt_total qZero b with
      | inl hb_pos =>
        cases qLt_total (qMul a a) (qMul qFive (qMul b b)) with
        | inl hlt => exact Or.inl (Or.inr (Or.inr (Or.inr ⟨ha_neg, hb_pos, hlt⟩)))
        | inr h1 =>
          cases h1 with
          | inl heq => exact False.elim (hfive_sq_ne (Or.inr (fun h => qLt_irrefl _ (h ▸ hb_pos))) heq)
          | inr hgt =>
            right; right
            refine Or.inr (Or.inr (Or.inl ⟨qNeg_pos_of_neg ha_neg, qNeg_neg_of_pos hb_pos, ?_⟩))
            dsimp [sNeg]; rw [qNeg_mul_neg, qNeg_mul_neg]; exact hgt
      | inr hb1 =>
        cases hb1 with
        | inl hb0 =>
          right; right
          refine Or.inl ⟨qNeg_pos_of_neg ha_neg, Or.inr ?_⟩
          dsimp [sNeg]; rw [← hb0, qNeg_zero]
        | inr hb_neg =>
          right; right
          exact Or.inl ⟨qNeg_pos_of_neg ha_neg, Or.inl (qNeg_pos_of_neg hb_neg)⟩

theorem sPos_not_neg {x : QSqrt5} (h1 : sPos x) (h2 : sPos (sNeg x)) : False := by
  cases x with | mk a b =>
  have hsq : ∀ u, qMul (qNeg u) (qNeg u) = qMul u u := fun u => by rw [qNeg_mul, qMul_neg, qNeg_neg]
  have hneg_lt : ∀ {u : RatQ}, qLt qZero u → qLt qZero (qNeg u) → False := fun h1 h2 => by
    have := qNeg_neg_of_pos h2; rw [qNeg_neg] at this; exact qLt_asymm h1 this
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩ <;>
  rcases h2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb', hlt'⟩ | ⟨ha', hb', hlt'⟩ <;>
  dsimp [sNeg] at * <;> simp only [hsq] at *
  · exact hneg_lt ha ha'
  · cases ha' with
    | inl h => exact hneg_lt ha h
    | inr h => rw [← qNeg_neg a, h, qNeg_zero] at ha; exact qLt_irrefl _ ha
  · exact hneg_lt ha ha'
  · cases hb with
    | inl h => exact hneg_lt h hb'
    | inr h => rw [h, qNeg_zero] at hb'; exact qLt_irrefl _ hb'
  · cases hb' with
    | inl h => exact hneg_lt hb h
    | inr h => rw [← qNeg_neg b, h, qNeg_zero] at hb; exact qLt_irrefl _ hb
  · exact hneg_lt hb hb'
  · cases ha with
    | inl h => exact hneg_lt h ha'
    | inr h => rw [h, qNeg_zero] at ha'; exact qLt_irrefl _ ha'
  · exact hneg_lt hb hb'
  · exact hneg_lt ha ha'
  · cases ha' with
    | inl h => exact hneg_lt ha h
    | inr h => rw [← qNeg_neg a, h, qNeg_zero] at ha; exact qLt_irrefl _ ha
  · exact hneg_lt ha ha'
  · exact qLt_asymm hlt hlt'
  · cases hb' with
    | inl h => exact hneg_lt hb h
    | inr h => rw [← qNeg_neg b, h, qNeg_zero] at hb; exact qLt_irrefl _ hb
  · exact hneg_lt hb hb'
  · exact qLt_asymm hlt hlt'
  · exact hneg_lt hb hb'

theorem sPos_not_zero : ¬ sPos sZero := by
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact qLt_irrefl _ h

theorem sPos_add {x y : QSqrt5} (hx : sPos x) (hy : sPos y) : sPos (sAdd x y) := by
  have hcs : ∀ u v w z : RatQ,
      qLt qZero u → qLt qZero v → qLt qZero w → qLt qZero z →
      qLt (qMul qFive (qMul w w)) (qMul u u) → qLt (qMul qFive (qMul z z)) (qMul v v) →
      qLt (qMul qFive (qMul (qAdd w z) (qAdd w z))) (qMul (qAdd u v) (qAdd u v)) := by
    intro u v w z hu hv hw hz h1 h2
    have huv : qLt (qMul qFive (qMul w z)) (qMul u v) := by
      have hR_pos := qMul_pos u v hu hv
      cases qLt_total (qMul qFive (qMul w z)) (qMul u v) with
      | inl h => exact h
      | inr hge =>
        have hsq_ge : qLt (qMul (qMul u v) (qMul u v)) (qMul (qMul qFive (qMul w z)) (qMul qFive (qMul w z))) ∨
            qMul (qMul u v) (qMul u v) = qMul (qMul qFive (qMul w z)) (qMul qFive (qMul w z)) := by
          cases hge with
          | inl heq => exact Or.inr (by rw [heq])
          | inr hgt => exact Or.inl (qSq_lt_sq hR_pos hgt)
        have hsq_lt : qLt (qMul (qMul qFive (qMul w w)) (qMul qFive (qMul z z)))
            (qMul (qMul u u) (qMul v v)) := by
          have p2 := qMul_pos qFive (qMul z z) qZero_lt_five (qMul_pos z z hz hz)
          exact qLt_trans _ _ _ (qMul_lt_mul_of_pos_right h1 p2)
            (qMul_lt_mul_of_pos_left h2 (qMul_pos u u hu hu))
        have hrearr1 : qMul (qMul qFive (qMul w w)) (qMul qFive (qMul z z)) =
            qMul (qMul qFive (qMul w z)) (qMul qFive (qMul w z)) := by
          have r : ∀ a b c d : RatQ, qMul (qMul a b) (qMul c d) = qMul (qMul a c) (qMul b d) := by
            intro a b c d; rw [qMul_assoc, ← qMul_assoc b c d, qMul_comm b c, qMul_assoc c b d, ← qMul_assoc]
          rw [r qFive (qMul w w) qFive (qMul z z), r w w z z, ← r qFive (qMul w z) qFive (qMul w z)]
        have hrearr2 : qMul (qMul u u) (qMul v v) = qMul (qMul u v) (qMul u v) := by
          rw [qMul_assoc, ← qMul_assoc u v v, qMul_comm u v, qMul_assoc v u v, ← qMul_assoc, qMul_comm v u]
        rw [hrearr1, hrearr2] at hsq_lt
        cases hsq_ge with
        | inl h => exact False.elim (qLt_asymm hsq_lt h)
        | inr h => exact False.elim (qLt_irrefl _ (h ▸ hsq_lt))
    have htot := qAdd_lt_add (qAdd_lt_add h1 h2) (qAdd_lt_add huv huv)
    have hL : qAdd (qAdd (qMul qFive (qMul w w)) (qMul qFive (qMul z z)))
        (qAdd (qMul qFive (qMul w z)) (qMul qFive (qMul w z))) =
        qMul qFive (qMul (qAdd w z) (qAdd w z)) := by
      rw [qLeft_distrib, qRight_distrib, qRight_distrib, qLeft_distrib, qLeft_distrib, qLeft_distrib,
          qMul_comm z w]
      rw [qAdd_assoc, ← qAdd_assoc (qMul qFive (qMul z z)),
          qAdd_comm (qMul qFive (qMul z z)) (qMul qFive (qMul w z)),
          qAdd_assoc (qMul qFive (qMul w z)), qAdd_comm (qMul qFive (qMul z z)),
          ← qAdd_assoc]
    have hR : qAdd (qAdd (qMul u u) (qMul v v)) (qAdd (qMul u v) (qMul u v)) =
        qMul (qAdd u v) (qAdd u v) := by
      rw [qLeft_distrib, qRight_distrib, qRight_distrib, qMul_comm v u]
      rw [qAdd_assoc, ← qAdd_assoc (qMul v v), qAdd_comm (qMul v v) (qMul u v),
          qAdd_assoc (qMul u v), qAdd_comm (qMul v v), ← qAdd_assoc]
    rw [hL, hR] at htot; exact htot
  have hrev_cs : ∀ u v w z : RatQ,
      qLt qZero u → qLt qZero v → qLt qZero w → qLt qZero z →
      qLt (qMul w w) (qMul qFive (qMul u u)) → qLt (qMul z z) (qMul qFive (qMul v v)) →
      qLt (qMul (qAdd w z) (qAdd w z)) (qMul qFive (qMul (qAdd u v) (qAdd u v))) := by
    intro u v w z hu hv hw hz h1 h2
    have hwz : qLt (qMul w z) (qMul qFive (qMul u v)) := by
      have hR_pos := qMul_pos qFive (qMul u v) qZero_lt_five (qMul_pos u v hu hv)
      cases qLt_total (qMul w z) (qMul qFive (qMul u v)) with
      | inl h => exact h
      | inr hge =>
        have hsq_ge2 : qLt (qMul (qMul qFive (qMul u v)) (qMul qFive (qMul u v))) (qMul (qMul w z) (qMul w z)) ∨
            qMul (qMul qFive (qMul u v)) (qMul qFive (qMul u v)) = qMul (qMul w z) (qMul w z) := by
          cases hge with
          | inl heq => exact Or.inr (by rw [heq])
          | inr hgt => exact Or.inl (qSq_lt_sq hR_pos hgt)
        have hsq_lt : qLt (qMul (qMul w w) (qMul z z))
            (qMul (qMul qFive (qMul u u)) (qMul qFive (qMul v v))) := by
          exact qLt_trans _ _ _ (qMul_lt_mul_of_pos_right h1 (qMul_pos z z hz hz))
            (qMul_lt_mul_of_pos_left h2 (qMul_pos qFive (qMul u u) qZero_lt_five (qMul_pos u u hu hu)))
        have hrearr1 : qMul (qMul w w) (qMul z z) = qMul (qMul w z) (qMul w z) := by
          rw [qMul_assoc, ← qMul_assoc w z z, qMul_comm w z, qMul_assoc z w z, ← qMul_assoc, qMul_comm z w]
        have hrearr2 : qMul (qMul qFive (qMul u u)) (qMul qFive (qMul v v)) =
            qMul (qMul qFive (qMul u v)) (qMul qFive (qMul u v)) := by
          have r : ∀ a b c d : RatQ, qMul (qMul a b) (qMul c d) = qMul (qMul a c) (qMul b d) := by
            intro a b c d; rw [qMul_assoc, ← qMul_assoc b c d, qMul_comm b c, qMul_assoc c b d, ← qMul_assoc]
          rw [r qFive (qMul u u) qFive (qMul v v), r u u v v, ← r qFive (qMul u v) qFive (qMul u v)]
        rw [hrearr1, hrearr2] at hsq_lt
        cases hsq_ge2 with
        | inl h => exact False.elim (qLt_asymm hsq_lt h)
        | inr h => exact False.elim (qLt_irrefl _ (h ▸ hsq_lt))
    have htot := qAdd_lt_add (qAdd_lt_add h1 h2) (qAdd_lt_add hwz hwz)
    have hL : qAdd (qAdd (qMul w w) (qMul z z)) (qAdd (qMul w z) (qMul w z)) =
        qMul (qAdd w z) (qAdd w z) := by
      rw [qLeft_distrib, qRight_distrib, qRight_distrib, qMul_comm z w]
      rw [qAdd_assoc, ← qAdd_assoc (qMul z z), qAdd_comm (qMul z z) (qMul w z),
          qAdd_assoc (qMul w z), qAdd_comm (qMul z z), ← qAdd_assoc]
    have hR : qAdd (qAdd (qMul qFive (qMul u u)) (qMul qFive (qMul v v)))
        (qAdd (qMul qFive (qMul u v)) (qMul qFive (qMul u v))) =
        qMul qFive (qMul (qAdd u v) (qAdd u v)) := by
      rw [qLeft_distrib, qRight_distrib, qRight_distrib, qLeft_distrib, qLeft_distrib, qLeft_distrib,
          qMul_comm v u]
      rw [qAdd_assoc, ← qAdd_assoc (qMul qFive (qMul v v)),
          qAdd_comm (qMul qFive (qMul v v)) (qMul qFive (qMul u v)),
          qAdd_assoc (qMul qFive (qMul u v)), qAdd_comm (qMul qFive (qMul v v)),
          ← qAdd_assoc]
    rw [hL, hR] at htot; exact htot
  have hno3 : ∀ u v w : QSqrt5, sPos u → sPos v → sPos w →
      qAdd (qAdd u.a v.a) w.a = qZero → qAdd (qAdd u.b v.b) w.b = qZero → False := by
    have hb_neg_imp : ∀ u : QSqrt5, sPos u → qLt u.b qZero →
        qLt qZero u.a ∧ qLt (qMul qFive (qMul u.b u.b)) (qMul u.a u.a) := by
      intro u hu hbn
      rcases hu with ⟨ha, hb⟩ | ⟨_, hb⟩ | ⟨ha, _, hlt⟩ | ⟨_, hb, _⟩
      · cases hb with
        | inl h => exact False.elim (qLt_asymm h hbn)
        | inr h => rw [h] at hbn; exact False.elim (qLt_irrefl _ hbn)
      · exact False.elim (qLt_asymm hb hbn)
      · exact ⟨ha, hlt⟩
      · exact False.elim (qLt_asymm hb hbn)
    have ha_neg_imp : ∀ u : QSqrt5, sPos u → qLt u.a qZero →
        qLt qZero u.b ∧ qLt (qMul u.a u.a) (qMul qFive (qMul u.b u.b)) := by
      intro u hu han
      rcases hu with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨_, hb, hlt⟩
      · exact False.elim (qLt_asymm ha han)
      · cases ha with
        | inl h => exact False.elim (qLt_asymm h han)
        | inr h => rw [h] at han; exact False.elim (qLt_irrefl _ han)
      · exact False.elim (qLt_asymm ha han)
      · exact ⟨hb, hlt⟩
    have hcase1 : ∀ u v w : QSqrt5, sPos u → sPos v → sPos w →
        (qLt qZero u.b ∨ u.b = qZero) → (qLt qZero v.b ∨ v.b = qZero) → qLt w.b qZero →
        qAdd (qAdd u.a v.a) w.a = qZero → qAdd (qAdd u.b v.b) w.b = qZero → False := by
      intro u v w hu hv hw hub hvb hwb hsuma hsumb
      have ⟨hwa_pos, hw_sq⟩ := hb_neg_imp w hw hwb
      have hwb_eq : qNeg w.b = qAdd u.b v.b := by
        have h := congrArg (fun t => qAdd t (qNeg w.b)) hsumb
        rw [qAdd_assoc, qAdd_right_neg, qAdd_zero, qZero_add] at h; exact h.symm
      have hwa_eq : qNeg w.a = qAdd u.a v.a := by
        have h := congrArg (fun t => qAdd t (qNeg w.a)) hsuma
        rw [qAdd_assoc, qAdd_right_neg, qAdd_zero, qZero_add] at h; exact h.symm
      have hwa_neg : qLt (qAdd u.a v.a) qZero := by rw [← hwa_eq]; exact qNeg_neg_of_pos hwa_pos
      have hone_neg : ∀ p q : QSqrt5, sPos p → sPos q →
          (qLt qZero p.a ∨ p.a = qZero) → qLt q.a qZero →
          (qLt qZero p.b ∨ p.b = qZero) → (qLt qZero q.b ∨ q.b = qZero) →
          qNeg w.a = qAdd p.a q.a → qNeg w.b = qAdd p.b q.b → False := by
        intro p q _ hq hpa hqa hpb _ hae hbe
        have ⟨hqb_pos, hq_sq⟩ := ha_neg_imp q hq hqa
        have hwa_le : qLt w.a (qNeg q.a) ∨ w.a = qNeg q.a := by
          have h1 : w.a = qAdd (qNeg p.a) (qNeg q.a) := by
            rw [← qNeg_neg w.a, hae, qNeg_add]
          rw [h1]
          cases hpa with
          | inl h =>
            have h2 := qAdd_lt_add_left (qNeg p.a) qZero (qNeg q.a) (qNeg_neg_of_pos h)
            rw [qAdd_comm (qNeg q.a), qAdd_zero] at h2; exact Or.inl h2
          | inr h => rw [h, qNeg_zero, qZero_add]; exact Or.inr rfl
        have hwb_ge : qLt q.b (qNeg w.b) ∨ q.b = qNeg w.b := by
          rw [hbe]
          cases hpb with
          | inl h =>
            have h2 := qAdd_lt_add_left qZero p.b q.b h
            rw [qAdd_zero, qAdd_comm] at h2; exact Or.inl h2
          | inr h => rw [h, qZero_add]; exact Or.inr rfl
        have hsq1 : qLt (qMul w.a w.a) (qMul (qNeg q.a) (qNeg q.a)) ∨ qMul w.a w.a = qMul (qNeg q.a) (qNeg q.a) := by
          cases hwa_le with
          | inl h => exact Or.inl (qSq_lt_sq hwa_pos h)
          | inr h => rw [h]; exact Or.inr rfl
        rw [qNeg_mul, qMul_neg, qNeg_neg] at hsq1
        have hsq2 : qLt (qMul q.b q.b) (qMul (qNeg w.b) (qNeg w.b)) ∨ qMul q.b q.b = qMul (qNeg w.b) (qNeg w.b) := by
          cases hwb_ge with
          | inl h => exact Or.inl (qSq_lt_sq hqb_pos h)
          | inr h => rw [h]; exact Or.inr rfl
        rw [qNeg_mul, qMul_neg, qNeg_neg] at hsq2
        have h5sq2 : qLt (qMul qFive (qMul q.b q.b)) (qMul qFive (qMul w.b w.b)) ∨
            qMul qFive (qMul q.b q.b) = qMul qFive (qMul w.b w.b) := by
          cases hsq2 with
          | inl h => exact Or.inl (qMul_lt_mul_of_pos_left h qZero_lt_five)
          | inr h => rw [h]; exact Or.inr rfl
        have c1 : qLt (qMul w.a w.a) (qMul qFive (qMul q.b q.b)) := by
          cases hsq1 with
          | inl h => exact qLt_trans _ _ _ h hq_sq
          | inr h => rw [h]; exact hq_sq
        have c2 : qLt (qMul w.a w.a) (qMul qFive (qMul w.b w.b)) := by
          cases h5sq2 with
          | inl h => exact qLt_trans _ _ _ c1 h
          | inr h => rw [← h]; exact c1
        exact qLt_asymm c2 hw_sq
      cases qLt_total u.a qZero with
      | inl hua_neg =>
        cases qLt_total v.a qZero with
        | inl hva_neg =>
          have ⟨hub_pos, hu_sq⟩ := ha_neg_imp u hu hua_neg
          have ⟨hvb_pos, hv_sq⟩ := ha_neg_imp v hv hva_neg
          have h := hrev_cs u.b v.b (qNeg u.a) (qNeg v.a) hub_pos hvb_pos
            (qNeg_pos_of_neg hua_neg) (qNeg_pos_of_neg hva_neg)
            (by rw [qNeg_mul, qMul_neg, qNeg_neg]; exact hu_sq)
            (by rw [qNeg_mul, qMul_neg, qNeg_neg]; exact hv_sq)
          have hna : qAdd (qNeg u.a) (qNeg v.a) = w.a := by
            rw [← qNeg_add, ← hwa_eq, qNeg_neg]
          rw [hna, ← hwb_eq, qNeg_mul_neg] at h
          exact qLt_asymm h hw_sq
        | inr hva_nn =>
          have hva' : qLt qZero v.a ∨ v.a = qZero := by
            cases hva_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
          exact hone_neg v u hv hu hva' hua_neg hvb hub (by rw [qAdd_comm]; exact hwa_eq)
            (by rw [qAdd_comm]; exact hwb_eq)
      | inr hua_nn =>
        have hua' : qLt qZero u.a ∨ u.a = qZero := by
          cases hua_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
        cases qLt_total v.a qZero with
        | inl hva_neg =>
          exact hone_neg u v hu hv hua' hva_neg hub hvb hwa_eq hwb_eq
        | inr hva_nn =>
          have hnn : qLt qZero (qAdd u.a v.a) ∨ qAdd u.a v.a = qZero := by
            cases hua' with
            | inl h =>
              cases hva_nn with
              | inl h0 => rw [h0, qAdd_zero]; exact Or.inl h
              | inr hp => exact Or.inl (qAdd_nonneg_pos (Or.inl h) hp)
            | inr h0 =>
              rw [h0, qZero_add]
              cases hva_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
          cases hnn with
          | inl h => exact qLt_asymm h hwa_neg
          | inr h => rw [h] at hwa_neg; exact qLt_irrefl _ hwa_neg
    have hcase2 : ∀ u v w : QSqrt5, sPos u → sPos v → sPos w →
        qLt u.b qZero → qLt v.b qZero →
        qAdd (qAdd u.a v.a) w.a = qZero → qAdd (qAdd u.b v.b) w.b = qZero → False := by
      intro u v w hu hv hw hub hvb hsuma hsumb
      have ⟨hua_pos, hu_sq⟩ := hb_neg_imp u hu hub
      have ⟨hva_pos, hv_sq⟩ := hb_neg_imp v hv hvb
      have hwb_eq : w.b = qAdd (qNeg u.b) (qNeg v.b) := by
        have h := congrArg (fun t => qAdd (qNeg (qAdd u.b v.b)) t) hsumb
        rw [← qAdd_assoc, qAdd_left_neg, qZero_add, qAdd_zero, qNeg_add] at h; exact h
      have hwa_eq : qNeg w.a = qAdd u.a v.a := by
        have h := congrArg (fun t => qAdd t (qNeg w.a)) hsuma
        rw [qAdd_assoc, qAdd_right_neg, qAdd_zero, qZero_add] at h; exact h.symm
      have hwa_neg : qLt w.a qZero := by
        have hp := qAdd_nonneg_pos (Or.inl hua_pos) hva_pos
        rw [← hwa_eq] at hp
        have := qNeg_neg_of_pos hp; rw [qNeg_neg] at this; exact this
      have ⟨_, hw_sq⟩ := ha_neg_imp w hw hwa_neg
      have h := hcs u.a v.a (qNeg u.b) (qNeg v.b) hua_pos hva_pos
        (qNeg_pos_of_neg hub) (qNeg_pos_of_neg hvb)
        (by rw [qNeg_mul_neg]; exact hu_sq)
        (by rw [qNeg_mul_neg]; exact hv_sq)
      rw [← hwb_eq, ← hwa_eq, qNeg_mul_neg] at h
      exact qLt_asymm h hw_sq
    intro u v w hu hv hw hsuma hsumb
    cases qLt_total u.b qZero with
    | inl hub =>
      cases qLt_total v.b qZero with
      | inl hvb => exact hcase2 u v w hu hv hw hub hvb hsuma hsumb
      | inr hvb_nn =>
        have hvb' : qLt qZero v.b ∨ v.b = qZero := by
          cases hvb_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
        cases qLt_total w.b qZero with
        | inl hwb =>
          exact hcase2 u w v hu hw hv hub hwb
            (by rw [qAdd_assoc, qAdd_comm w.a v.a, ← qAdd_assoc]; exact hsuma)
            (by rw [qAdd_assoc, qAdd_comm w.b v.b, ← qAdd_assoc]; exact hsumb)
        | inr hwb_nn =>
          have hwb' : qLt qZero w.b ∨ w.b = qZero := by
            cases hwb_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
          exact hcase1 v w u hv hw hu hvb' hwb' hub
            (by rw [qAdd_comm (qAdd v.a w.a) u.a, ← qAdd_assoc]; exact hsuma)
            (by rw [qAdd_comm (qAdd v.b w.b) u.b, ← qAdd_assoc]; exact hsumb)
    | inr hub_nn =>
      have hub' : qLt qZero u.b ∨ u.b = qZero := by
        cases hub_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
      cases qLt_total v.b qZero with
      | inl hvb =>
        cases qLt_total w.b qZero with
        | inl hwb =>
          exact hcase2 v w u hv hw hu hvb hwb
            (by rw [qAdd_comm (qAdd v.a w.a) u.a, ← qAdd_assoc]; exact hsuma)
            (by rw [qAdd_comm (qAdd v.b w.b) u.b, ← qAdd_assoc]; exact hsumb)
        | inr hwb_nn =>
          have hwb' : qLt qZero w.b ∨ w.b = qZero := by
            cases hwb_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
          exact hcase1 u w v hu hw hv hub' hwb' hvb
            (by rw [qAdd_assoc, qAdd_comm w.a v.a, ← qAdd_assoc]; exact hsuma)
            (by rw [qAdd_assoc, qAdd_comm w.b v.b, ← qAdd_assoc]; exact hsumb)
      | inr hvb_nn =>
        have hvb' : qLt qZero v.b ∨ v.b = qZero := by
          cases hvb_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
        cases qLt_total w.b qZero with
        | inl hwb => exact hcase1 u v w hu hv hw hub' hvb' hwb hsuma hsumb
        | inr hwb_nn =>
          have hwb' : qLt qZero w.b ∨ w.b = qZero := by
            cases hwb_nn with | inl h => exact Or.inr h | inr h => exact Or.inl h
          have hb_all_zero : u.b = qZero ∧ v.b = qZero ∧ w.b = qZero := by
            have hno_pos : ∀ p q r : RatQ, qLt qZero p → (qLt qZero q ∨ q = qZero) →
                (qLt qZero r ∨ r = qZero) → qAdd (qAdd p q) r ≠ qZero := by
              intro p q r hp hq hr h0
              have h1 := qAdd_nonneg_pos hq hp; rw [qAdd_comm] at h1
              have h2 := qAdd_nonneg_pos hr h1; rw [qAdd_comm] at h2
              rw [h0] at h2; exact qLt_irrefl _ h2
            refine ⟨?_, ?_, ?_⟩
            · cases hub' with | inl h => exact False.elim (hno_pos u.b v.b w.b h hvb' hwb' hsumb) | inr h => exact h
            · cases hvb' with | inl h => exact False.elim (hno_pos v.b u.b w.b h hub' hwb' (by rw [qAdd_comm v.b u.b]; exact hsumb)) | inr h => exact h
            · cases hwb' with | inl h => exact False.elim (hno_pos w.b u.b v.b h hub' hvb' (by rw [qAdd_comm w.b u.b, qAdd_assoc, qAdd_comm w.b v.b, ← qAdd_assoc]; exact hsumb)) | inr h => exact h
          have ha_pos_of_b0 : ∀ t : QSqrt5, sPos t → t.b = qZero → qLt qZero t.a := by
            intro t ht hb0
            rcases ht with ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, _, _⟩ | ⟨_, hb, _⟩
            · exact ha
            · rw [hb0] at hb; exact False.elim (qLt_irrefl _ hb)
            · exact ha
            · rw [hb0] at hb; exact False.elim (qLt_irrefl _ hb)
          have h1 := qAdd_nonneg_pos (Or.inl (ha_pos_of_b0 u hu hb_all_zero.1)) (ha_pos_of_b0 v hv hb_all_zero.2.1)
          have h2 := qAdd_nonneg_pos (Or.inl h1) (ha_pos_of_b0 w hw hb_all_zero.2.2)
          rw [hsuma] at h2; exact qLt_irrefl _ h2
  cases sPos_trichotomy (sAdd x y) with
  | inl h => exact h
  | inr h =>
    cases h with
    | inl h0 =>
      have hyeq : y = sNeg x := by
        cases x with | mk xa xb =>
        cases y with | mk ya yb =>
        simp [sAdd, sZero, sNeg] at h0 ⊢
        constructor
        · have h1 := congrArg (fun t => qAdd (qNeg xa) t) h0.1
          rw [← qAdd_assoc, qAdd_left_neg, qZero_add, qAdd_zero] at h1; exact h1
        · have h1 := congrArg (fun t => qAdd (qNeg xb) t) h0.2
          rw [← qAdd_assoc, qAdd_left_neg, qZero_add, qAdd_zero] at h1; exact h1
      rw [hyeq] at hy; exact False.elim (sPos_not_neg hx hy)
    | inr hneg =>
      exact False.elim (hno3 x y (sNeg (sAdd x y)) hx hy hneg
        (by dsimp [sAdd, sNeg]; exact qAdd_right_neg _)
        (by dsimp [sAdd, sNeg]; exact qAdd_right_neg _))

theorem sPos_mul {x y : QSqrt5} (hx : sPos x) (hy : sPos y) : sPos (sMul x y) := by
  have hmul_pos_a : ∀ (q : RatQ) (z : QSqrt5), qLt qZero q → sPos z → sPos (sMul ⟨q, qZero⟩ z) := by
    intro q z hq hz
    have hsim : sMul ⟨q, qZero⟩ z = ⟨qMul q z.a, qMul q z.b⟩ := by
      dsimp [sMul]; rw [qZero_mul, qMul_zero, qAdd_zero, qZero_mul, qAdd_zero]
    rw [hsim]
    have hq2 := qMul_pos q q hq hq
    have hrearr1 : ∀ u : RatQ, qMul (qMul q u) (qMul q u) = qMul (qMul q q) (qMul u u) := by
      intro u; rw [qMul_assoc, ← qMul_assoc u q u, qMul_comm u q, qMul_assoc q u u, ← qMul_assoc]
    have hrearr2 : ∀ u : RatQ, qMul qFive (qMul (qMul q u) (qMul q u)) = qMul (qMul q q) (qMul qFive (qMul u u)) := by
      intro u; rw [hrearr1, ← qMul_assoc, qMul_comm qFive (qMul q q), qMul_assoc]
    rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩
    · left; refine ⟨qMul_pos q z.a hq ha, ?_⟩
      cases hb with
      | inl h => exact Or.inl (qMul_pos q z.b hq h)
      | inr h => rw [h, qMul_zero]; exact Or.inr rfl
    · right; left; refine ⟨?_, qMul_pos q z.b hq hb⟩
      cases ha with
      | inl h => exact Or.inl (qMul_pos q z.a hq h)
      | inr h => rw [h, qMul_zero]; exact Or.inr rfl
    · right; right; left
      refine ⟨qMul_pos q z.a hq ha, ?_, ?_⟩
      · have := qMul_pos q (qNeg z.b) hq (qNeg_pos_of_neg hb)
        rw [qMul_neg] at this; have := qNeg_neg_of_pos this; rw [qNeg_neg] at this; exact this
      · dsimp only; rw [hrearr2, hrearr1]; exact qMul_lt_mul_of_pos_left hlt hq2
    · right; right; right
      refine ⟨?_, qMul_pos q z.b hq hb, ?_⟩
      · have := qMul_pos q (qNeg z.a) hq (qNeg_pos_of_neg ha)
        rw [qMul_neg] at this; have := qNeg_neg_of_pos this; rw [qNeg_neg] at this; exact this
      · dsimp only; rw [hrearr2, hrearr1]; exact qMul_lt_mul_of_pos_left hlt hq2
  have hmul_pos_b : ∀ (q : RatQ) (z : QSqrt5), qLt qZero q → sPos z → sPos (sMul ⟨qZero, q⟩ z) := by
    intro q z hq hz
    have hsim : sMul ⟨qZero, q⟩ z = ⟨qMul qFive (qMul q z.b), qMul q z.a⟩ := by
      dsimp [sMul]; rw [qZero_mul, qZero_add, qZero_mul, qZero_add]
    rw [hsim]
    have h5q2 := qMul_pos qFive (qMul q q) qZero_lt_five (qMul_pos q q hq hq)
    have hrearrA : ∀ u : RatQ, qMul (qMul qFive (qMul q u)) (qMul qFive (qMul q u)) =
        qMul (qMul qFive (qMul q q)) (qMul qFive (qMul u u)) := by
      intro u
      have r : ∀ a b c d : RatQ, qMul (qMul a b) (qMul c d) = qMul (qMul a c) (qMul b d) := by
        intro a b c d; rw [qMul_assoc, ← qMul_assoc b c d, qMul_comm b c, qMul_assoc c b d, ← qMul_assoc]
      rw [r qFive (qMul q u) qFive (qMul q u), r q u q u, r qFive qFive (qMul q q) (qMul u u)]
    have hrearrB : ∀ u : RatQ, qMul qFive (qMul (qMul q u) (qMul q u)) =
        qMul (qMul qFive (qMul q q)) (qMul u u) := by
      intro u
      have r : ∀ a b c d : RatQ, qMul (qMul a b) (qMul c d) = qMul (qMul a c) (qMul b d) := by
        intro a b c d; rw [qMul_assoc, ← qMul_assoc b c d, qMul_comm b c, qMul_assoc c b d, ← qMul_assoc]
      rw [r q u q u, ← qMul_assoc]
    rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩
    · right; left; refine ⟨?_, qMul_pos q z.a hq ha⟩
      cases hb with
      | inl h => exact Or.inl (qMul_pos qFive _ qZero_lt_five (qMul_pos q z.b hq h))
      | inr h => rw [h, qMul_zero, qMul_zero]; exact Or.inr rfl
    · left; refine ⟨qMul_pos qFive _ qZero_lt_five (qMul_pos q z.b hq hb), ?_⟩
      cases ha with
      | inl h => exact Or.inl (qMul_pos q z.a hq h)
      | inr h => rw [h, qMul_zero]; exact Or.inr rfl
    · right; right; right
      refine ⟨?_, qMul_pos q z.a hq ha, ?_⟩
      · have := qMul_pos qFive (qMul q (qNeg z.b)) qZero_lt_five (qMul_pos q (qNeg z.b) hq (qNeg_pos_of_neg hb))
        rw [qMul_neg, qMul_neg] at this; have := qNeg_neg_of_pos this; rw [qNeg_neg] at this; exact this
      · rw [hrearrA, hrearrB]; exact qMul_lt_mul_of_pos_left hlt h5q2
    · right; right; left
      refine ⟨qMul_pos qFive _ qZero_lt_five (qMul_pos q z.b hq hb), ?_, ?_⟩
      · have := qMul_pos q (qNeg z.a) hq (qNeg_pos_of_neg ha)
        rw [qMul_neg] at this; have := qNeg_neg_of_pos this; rw [qNeg_neg] at this; exact this
      · rw [hrearrA, hrearrB]; exact qMul_lt_mul_of_pos_left hlt h5q2
  have hmul_split_left : ∀ (u v : QSqrt5), sMul u v = sAdd (sMul ⟨u.a, qZero⟩ v) (sMul ⟨qZero, u.b⟩ v) := by
    intro u v; dsimp [sMul, sAdd]
    rw [qZero_mul, qMul_zero, qAdd_zero, qZero_mul, qZero_add, qAdd_zero, qZero_add]
  have hcase_nn : ∀ (u v : QSqrt5), sPos u → sPos v →
      (qLt qZero u.a ∨ u.a = qZero) → (qLt qZero u.b ∨ u.b = qZero) → sPos (sMul u v) := by
    intro u v hu hv ha hb
    rw [hmul_split_left u v]
    cases ha with
    | inl ha_pos =>
      cases hb with
      | inl hb_pos => exact sPos_add (hmul_pos_a u.a v ha_pos hv) (hmul_pos_b u.b v hb_pos hv)
      | inr hb0 =>
        rw [hb0]; have hz : sMul ⟨qZero, qZero⟩ v = sZero := by
          dsimp [sMul, sZero]; rw [qZero_mul, qZero_mul, qMul_zero, qAdd_zero]
        rw [hz]; dsimp [sAdd, sZero]; rw [qAdd_zero, qAdd_zero]; exact hmul_pos_a u.a v ha_pos hv
    | inr ha0 =>
      cases hb with
      | inl hb_pos =>
        rw [ha0]; have hz : sMul ⟨qZero, qZero⟩ v = sZero := by
          dsimp [sMul, sZero]; rw [qZero_mul, qZero_mul, qMul_zero, qAdd_zero]
        rw [hz]; dsimp [sAdd, sZero]; rw [qZero_add, qZero_add]; exact hmul_pos_b u.b v hb_pos hv
      | inr hb0 =>
        have hu0 : u = sZero := by cases u; simp at ha0 hb0; rw [ha0, hb0]; rfl
        rw [hu0] at hu; exact False.elim (sPos_not_zero hu)
  have hneg_neg_pos : ∀ {p q : RatQ}, qLt p qZero → qLt q qZero → qLt qZero (qMul p q) := by
    intro p q hp hq
    have h := qMul_pos (qNeg p) (qNeg q) (qNeg_pos_of_neg hp) (qNeg_pos_of_neg hq)
    rw [qNeg_mul, qMul_neg, qNeg_neg] at h; exact h
  have hpos_neg_neg : ∀ {p q : RatQ}, qLt qZero p → qLt q qZero → qLt (qMul p q) qZero := by
    intro p q hp hq
    have h := qMul_pos p (qNeg q) hp (qNeg_pos_of_neg hq)
    rw [qMul_neg] at h; have := qNeg_neg_of_pos h; rw [qNeg_neg] at this; exact this
  have hneg_pos_neg : ∀ {p q : RatQ}, qLt p qZero → qLt qZero q → qLt (qMul p q) qZero := by
    intro p q hp hq; rw [qMul_comm]; exact hpos_neg_neg hq hp
  have hadd_neg : ∀ {p q : RatQ}, qLt p qZero → qLt q qZero → qLt (qAdd p q) qZero := by
    intro p q hp hq; have h := qAdd_lt_add hp hq; rw [qZero_add] at h; exact h
  have hcase_mixed : ∀ (u v : QSqrt5),
      qLt qZero u.a → qLt u.b qZero → qLt (qMul qFive (qMul u.b u.b)) (qMul u.a u.a) →
      qLt v.a qZero → qLt qZero v.b → qLt (qMul v.a v.a) (qMul qFive (qMul v.b v.b)) →
      sPos (sMul u v) := by
    intro u v hua hub hult hva hvb hvlt
    right; right; right
    refine ⟨?_, ?_, ?_⟩
    · dsimp [sMul]
      exact hadd_neg (hpos_neg_neg hua hva) (qMul_lt_mul_of_pos_left (hneg_pos_neg hub hvb) qZero_lt_five |> fun h => by rw [qMul_zero] at h; exact h)
    · dsimp [sMul]
      exact qAdd_nonneg_pos (Or.inl (qMul_pos u.a v.b hua hvb)) (hneg_neg_pos hub hva)
    · have hnu : qLt qZero (sNorm u) := qSub_pos_iff.mpr hult
      have hnv : qLt (sNorm v) qZero := qSub_neg_iff.mpr hvlt
      have hprod : qLt (sNorm (sMul u v)) qZero := by rw [sNorm_mul]; exact hpos_neg_neg hnu hnv
      exact qSub_neg_iff.mp hprod
  rcases hx with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩ | ⟨hxa, hxb, hxlt⟩ | ⟨hxa, hxb, hxlt⟩
  · exact hcase_nn x y (Or.inl ⟨hxa, hxb⟩) hy (Or.inl hxa) hxb
  · exact hcase_nn x y (Or.inr (Or.inl ⟨hxa, hxb⟩)) hy hxa (Or.inl hxb)
  · rcases hy with ⟨hya, hyb⟩ | ⟨hya, hyb⟩ | ⟨hya, hyb, hylt⟩ | ⟨hya, hyb, hylt⟩
    · rw [sMul_comm]; exact hcase_nn y x (Or.inl ⟨hya, hyb⟩) (Or.inr (Or.inr (Or.inl ⟨hxa, hxb, hxlt⟩))) (Or.inl hya) hyb
    · rw [sMul_comm]; exact hcase_nn y x (Or.inr (Or.inl ⟨hya, hyb⟩)) (Or.inr (Or.inr (Or.inl ⟨hxa, hxb, hxlt⟩))) hya (Or.inl hyb)
    · right; right; left
      refine ⟨?_, ?_, ?_⟩
      · dsimp [sMul]
        exact qAdd_nonneg_pos (Or.inl (qMul_pos x.a y.a hxa hya)) (qMul_pos qFive _ qZero_lt_five (hneg_neg_pos hxb hyb))
      · dsimp [sMul]
        exact hadd_neg (hpos_neg_neg hxa hyb) (hneg_pos_neg hxb hya)
      · have hnx : qLt qZero (sNorm x) := qSub_pos_iff.mpr hxlt
        have hny : qLt qZero (sNorm y) := qSub_pos_iff.mpr hylt
        have hprod : qLt qZero (sNorm (sMul x y)) := by rw [sNorm_mul]; exact qMul_pos _ _ hnx hny
        exact qSub_pos_iff.mp hprod
    · exact hcase_mixed x y hxa hxb hxlt hya hyb hylt
  · rcases hy with ⟨hya, hyb⟩ | ⟨hya, hyb⟩ | ⟨hya, hyb, hylt⟩ | ⟨hya, hyb, hylt⟩
    · rw [sMul_comm]; exact hcase_nn y x (Or.inl ⟨hya, hyb⟩) (Or.inr (Or.inr (Or.inr ⟨hxa, hxb, hxlt⟩))) (Or.inl hya) hyb
    · rw [sMul_comm]; exact hcase_nn y x (Or.inr (Or.inl ⟨hya, hyb⟩)) (Or.inr (Or.inr (Or.inr ⟨hxa, hxb, hxlt⟩))) hya (Or.inl hyb)
    · rw [sMul_comm]; exact hcase_mixed y x hya hyb hylt hxa hxb hxlt
    · right; right; left
      refine ⟨?_, ?_, ?_⟩
      · dsimp [sMul]
        exact qAdd_nonneg_pos (Or.inl (hneg_neg_pos hxa hya)) (qMul_pos qFive _ qZero_lt_five (qMul_pos x.b y.b hxb hyb))
      · dsimp [sMul]
        exact hadd_neg (hneg_pos_neg hxa hyb) (hpos_neg_neg hxb hya)
      · have hnx : qLt (sNorm x) qZero := qSub_neg_iff.mpr hxlt
        have hny : qLt (sNorm y) qZero := qSub_neg_iff.mpr hylt
        have hprod : qLt qZero (sNorm (sMul x y)) := by rw [sNorm_mul]; exact hneg_neg_pos hnx hny
        exact qSub_pos_iff.mp hprod

/-- Concrete inhabitant of OrderedFieldWithPhi: ℚ(√5) with φ = (1 + √5)/2. -/
def qSqrt5Field : OrderedFieldWithPhi QSqrt5 where
  zero := sZero
  one := sOne
  add := sAdd
  neg := sNeg
  mul := sMul
  inv := sInv
  lt := sLt
  add_assoc := sAdd_assoc
  add_comm := sAdd_comm
  zero_add := sZero_add
  add_left_neg := sAdd_left_neg
  mul_assoc := sMul_assoc
  mul_comm := sMul_comm
  one_mul := sOne_mul
  left_distrib := sLeft_distrib
  zero_ne_one := by
    intro h
    have ha := congrArg QSqrt5.a h
    have hq : qEq _ _ := Quotient.exact ha
    dsimp [qEq, qZero, qOne, mkQ] at hq; omega
  mul_inv_cancel := sMul_inv_cancel
  lt_irrefl := by
    intro a h
    dsimp [sLt] at h
    have h0 : sAdd a (sNeg a) = sZero := by rw [sAdd_comm, sAdd_left_neg]
    rw [h0] at h; exact sPos_not_zero h
  lt_trans := by
    intro a b c hab hbc
    dsimp [sLt] at *
    have hsum := sPos_add hab hbc
    have heq : sAdd (sAdd b (sNeg a)) (sAdd c (sNeg b)) = sAdd c (sNeg a) := by
      rw [sAdd_comm (sAdd b (sNeg a)), sAdd_assoc, ← sAdd_assoc (sNeg b) b,
          sAdd_left_neg, sZero_add]
    rw [heq] at hsum; exact hsum
  lt_total := by
    intro a b
    dsimp [sLt]
    cases sPos_trichotomy (sAdd b (sNeg a)) with
    | inl h => exact Or.inl h
    | inr h =>
      cases h with
      | inl h0 =>
        right; left
        have h1 := congrArg (fun t => sAdd t a) h0
        rw [sAdd_assoc, sAdd_left_neg, sAdd_comm b sZero, sZero_add, sZero_add] at h1
        exact h1.symm
      | inr hneg =>
        right; right
        have heq : sNeg (sAdd b (sNeg a)) = sAdd a (sNeg b) := by
          dsimp [sNeg, sAdd]; rw [qNeg_add, qNeg_add, qNeg_neg, qNeg_neg, qAdd_comm (qNeg b.a), qAdd_comm (qNeg b.b)]
        rw [heq] at hneg; exact hneg
  add_lt_add_left := by
    intro a b c h
    dsimp [sLt] at *
    have heq : sAdd (sAdd c b) (sNeg (sAdd c a)) = sAdd b (sNeg a) := by
      have hneg : sNeg (sAdd c a) = sAdd (sNeg c) (sNeg a) := by
        dsimp [sNeg, sAdd]; rw [qNeg_add, qNeg_add]
      rw [hneg, sAdd_comm c b, sAdd_assoc, ← sAdd_assoc c (sNeg c), sAdd_comm c (sNeg c),
          sAdd_left_neg, sZero_add]
    rw [heq]; exact h
  mul_pos := by
    intro a b ha hb
    dsimp [sLt] at *
    have hneg0 : sNeg sZero = sZero := by dsimp [sNeg, sZero]; rw [qNeg_zero]
    have hs : ∀ x, sAdd x (sNeg sZero) = x := fun x => by rw [hneg0, sAdd_comm, sZero_add]
    rw [hs] at ha hb ⊢
    exact sPos_mul ha hb
  phi := sPhi
  phi_sq := by
    dsimp [sMul, sAdd, sPhi, sOne]
    congr 1
    · apply Quotient.sound; show qEq _ _
      dsimp [qEq, qAddRaw, qMulRaw, qFive, qHalf, qOne, mkQ]
    · apply Quotient.sound; show qEq _ _
      dsimp [qEq, qAddRaw, qMulRaw, qHalf, qZero, mkQ]
  one_lt_phi := by
    dsimp [sLt, sAdd, sNeg, sPhi, sOne]
    right; right; right
    refine ⟨?_, ?_, ?_⟩
    · show qLtRaw _ _; dsimp [qLtRaw, qAddRaw, qNegRaw, qHalf, qOne, qZero, mkQ]; decide
    · show qLtRaw _ _; dsimp [qLtRaw, qAddRaw, qNegRaw, qHalf, qZero, mkQ]; decide
    · show qLtRaw _ _; dsimp [qLtRaw, qAddRaw, qNegRaw, qMulRaw, qFive, qHalf, qOne, qZero, mkQ]; decide

/-- Instantiation of the complete disproof of Question 4.2 on the concrete ordered field ℚ(√5). -/
theorem disproof_question_4_2_concrete :
    (¬ Nonempty (GroupIsoGAff qSqrt5Field)) ∧
    (¬ ∀ g h, inH qSqrt5Field h → inH qSqrt5Field (gConj qSqrt5Field g h)) ∧
    (gammaMul gamma0 gamma1 ≠ gammaMul gamma1 gamma0) ∧
    (IsGroupHomG qSqrt5Field (iota qSqrt5Field)) ∧
    (∀ x y, iota qSqrt5Field x = iota qSqrt5Field y → x = y) ∧
    (∀ γ, inL qSqrt5Field (iota qSqrt5Field γ)) ∧
    (∀ g h, inH qSqrt5Field h → inL qSqrt5Field (gConj qSqrt5Field g h) → h = gOne qSqrt5Field) ∧
    (InOpenNbhd qSqrt5Field (iota qSqrt5Field)) ∧
    (∀ ρ, IsGroupHomG qSqrt5Field ρ → InOpenNbhd qSqrt5Field ρ →
      ∃ g, ∀ γ, ρ γ = gConj qSqrt5Field g (iota qSqrt5Field γ)) :=
  disproof_question_4_2 qSqrt5Field

end Form20754

#print axioms Form20754.disproof_question_4_2
#print axioms Form20754.disproof_question_4_2_concrete
#print axioms Form20754.L_acts_properly_on_G_mod_H
#print axioms Form20754.iota_discrete
#print axioms Form20754.H_not_maximal
