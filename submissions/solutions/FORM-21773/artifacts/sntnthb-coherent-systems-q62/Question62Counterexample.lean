/-
  Disproof of Question 6.2 of P. E. Newstead,
  "Higher rank Brill-Noether theory and coherent systems open questions"
  (Proyecciones Journal of Mathematics 41(2), 2022, pp. 449-480),
  and Conjecture 3.7 of P. E. Newstead and M. Teixidor i Bigas,
  "Coherent systems on the projective line"
  (Quart. J. Math. 72(1-2), 2021, pp. 115-136).

  Counterexample: (n, a, t, d, k) = (15, 2, 10, 20, 22) on P^1_K over any field K.
    - d = a * n - t = 2 * 15 - 10 = 20, with a = 2 >= 2, 1 <= t = 10 <= 14 = n - 1, k = 22 >= 15 = n.
    - G(63/100; 15, 20, 22) is non-empty (explicit coherent system on O(2)^5 + O(1)^10).
    - G(alpha; 15, 20, 22) is empty for all alpha >= 10 (hence alpha_M <= 10 < infinity).

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace Question62

/-! ## Section 1: Fields and Finite Sums -/

class Field (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

instance [Field K] : Zero K := ⟨Field.zero⟩
instance [Field K] : One K := ⟨Field.one⟩
instance [Field K] : Add K := ⟨Field.add⟩
instance [Field K] : Neg K := ⟨Field.neg⟩
instance [Field K] : Sub K := ⟨fun a b => Field.add a (Field.neg b)⟩
instance [Field K] : Mul K := ⟨Field.mul⟩

section FieldLemmas
variable {K : Type} [Field K]

theorem f_add_assoc (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem f_add_comm (a b : K) : a + b = b + a := Field.add_comm a b
theorem f_zero_add (a : K) : (0 : K) + a = a := Field.zero_add a
theorem f_add_zero (a : K) : a + (0 : K) = a := by rw [f_add_comm, f_zero_add]
theorem f_add_left_neg (a : K) : (-a) + a = (0 : K) := Field.add_left_neg a
theorem f_add_right_neg (a : K) : a + (-a) = (0 : K) := by rw [f_add_comm, f_add_left_neg]
theorem f_sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl
theorem f_sub_self (a : K) : a - a = (0 : K) := f_add_right_neg a
theorem f_mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem f_mul_comm (a b : K) : a * b = b * a := Field.mul_comm a b
theorem f_one_mul (a : K) : (1 : K) * a = a := Field.one_mul a
theorem f_mul_one (a : K) : a * (1 : K) = a := by rw [f_mul_comm, f_one_mul]
theorem f_left_distrib (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem f_right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [f_mul_comm, f_left_distrib, f_mul_comm c a, f_mul_comm c b]

theorem f_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← f_add_assoc, ← f_add_assoc, f_add_left_neg, f_zero_add, f_zero_add] at h1
  exact h1

theorem f_add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [f_add_comm a c, f_add_comm b c] at h
  exact f_add_left_cancel h

theorem f_mul_zero (a : K) : a * (0 : K) = (0 : K) := by
  have h : a * (0 : K) + a * (0 : K) = a * (0 : K) + (0 : K) := by
    rw [← f_left_distrib, f_zero_add, f_add_zero]
  exact f_add_left_cancel h

theorem f_zero_mul (a : K) : (0 : K) * a = (0 : K) := by rw [f_mul_comm, f_mul_zero]

theorem f_neg_eq_of_add_eq_zero {a b : K} (h : a + b = (0 : K)) : -a = b := by
  have h1 : a + (-a) = a + b := by rw [f_add_right_neg, h]
  exact f_add_left_cancel h1

theorem f_neg_zero : -(0 : K) = (0 : K) := f_neg_eq_of_add_eq_zero (f_zero_add (0 : K))

theorem f_neg_neg (a : K) : -(-a) = a := f_neg_eq_of_add_eq_zero (f_add_left_neg a)

theorem f_neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply f_neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [f_add_assoc, ← f_add_assoc b (-a) (-b), f_add_comm b (-a), f_add_assoc (-a) b (-b), ← f_add_assoc]
    _ = (0 : K) + (0 : K) := by rw [f_add_right_neg, f_add_right_neg]
    _ = (0 : K) := f_zero_add (0 : K)

theorem f_mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply f_neg_eq_of_add_eq_zero
  rw [← f_left_distrib, f_add_right_neg, f_mul_zero]

theorem f_neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [f_mul_comm, f_mul_neg, f_mul_comm]

theorem f_left_distrib_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [f_sub_eq_add_neg, f_left_distrib, f_mul_neg, f_sub_eq_add_neg]

theorem f_right_distrib_sub (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [f_sub_eq_add_neg, f_right_distrib, f_neg_mul, f_sub_eq_add_neg]

theorem f_sub_eq_zero {a b : K} (h : a - b = (0 : K)) : a = b := by
  have h1 : a + (-b) + b = (0 : K) + b := congrArg (fun x => x + b) h
  rw [f_add_assoc, f_add_left_neg, f_add_zero, f_zero_add] at h1
  exact h1

theorem f_mul_inv_cancel (a : K) (ha : a ≠ (0 : K)) : a * Field.inv a = (1 : K) :=
  Field.mul_inv_cancel a ha

theorem f_inv_mul_cancel (a : K) (ha : a ≠ (0 : K)) : Field.inv a * a = (1 : K) := by
  rw [f_mul_comm]
  exact f_mul_inv_cancel a ha

theorem f_mul_eq_zero {a b : K} (h : a * b = (0 : K)) : a = (0 : K) ∨ b = (0 : K) := by
  by_cases ha : a = (0 : K)
  · exact Or.inl ha
  · right
    have h1 : Field.inv a * (a * b) = Field.inv a * (0 : K) := congrArg (fun x => Field.inv a * x) h
    rw [← f_mul_assoc, f_inv_mul_cancel a ha, f_one_mul, f_mul_zero] at h1
    exact h1

theorem f_one_ne_zero : (1 : K) ≠ (0 : K) := fun h => Field.zero_ne_one h.symm

theorem f_inv_ne_zero {a : K} (ha : a ≠ (0 : K)) : Field.inv a ≠ (0 : K) := by
  intro h
  have h1 : a * Field.inv a = (1 : K) := f_mul_inv_cancel a ha
  rw [h, f_mul_zero] at h1
  exact Field.zero_ne_one h1

/-! ### Finite sums over `Fin n` -/

def sumFin {n : Nat} (f : Fin n → K) : K :=
  match n with
  | 0 => 0
  | m + 1 => sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change sumFin (fun _ : Fin m => (0 : K)) + (0 : K) = 0
    rw [ih, f_zero_add]

theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero =>
    change (0 : K) = (0 : K) + (0 : K)
    rw [f_zero_add]
  | succ m ih =>
    change sumFin (fun i : Fin m => f i.castSucc + g i.castSucc) + (f ⟨m, _⟩ + g ⟨m, _⟩) =
      (sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, _⟩) +
      (sumFin (fun i : Fin m => g i.castSucc) + g ⟨m, _⟩)
    rw [ih]
    rw [f_add_assoc, ← f_add_assoc (sumFin (fun i : Fin m => g i.castSucc)),
        f_add_comm (sumFin (fun i : Fin m => g i.castSucc)) (f ⟨m, _⟩),
        f_add_assoc (f ⟨m, _⟩), ← f_add_assoc]

theorem sumFin_smul {n : Nat} (c : K) (f : Fin n → K) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero =>
    change (0 : K) = c * (0 : K)
    rw [f_mul_zero]
  | succ m ih =>
    change sumFin (fun i : Fin m => c * f i.castSucc) + c * f ⟨m, _⟩ =
      c * (sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, _⟩)
    rw [ih, f_left_distrib]

theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  have h : (fun i => f i * c) = (fun i => c * f i) := funext (fun i => f_mul_comm (f i) c)
  rw [h, sumFin_smul, f_mul_comm]

theorem sumFin_neg {n : Nat} (f : Fin n → K) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero =>
    change (0 : K) = -(0 : K)
    rw [f_neg_zero]
  | succ m ih =>
    change sumFin (fun i : Fin m => -f i.castSucc) + (-f ⟨m, _⟩) =
      -(sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, _⟩)
    rw [ih, f_neg_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  have h : (fun i => f i - g i) = (fun i => f i + (-g i)) := rfl
  rw [h, sumFin_add, sumFin_neg, f_sub_eq_add_neg]

theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem sumFin_eq_zero_of_all {n : Nat} {f : Fin n → K} (h : ∀ i, f i = 0) :
    sumFin f = 0 := by
  rw [sumFin_congr h, sumFin_zero]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → K) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : K) = sumFin (fun _ : Fin n => (0 : K))
    rw [sumFin_zero]
  | succ m ih =>
    change sumFin (fun i : Fin m => sumFin (fun j => f i.castSucc j)) + sumFin (fun j => f ⟨m, _⟩ j) =
      sumFin (fun j => sumFin (fun i : Fin m => f i.castSucc j) + f ⟨m, _⟩ j)
    rw [ih, sumFin_add]

theorem sumFin_single {n : Nat} (i0 : Fin n) (f : Fin n → K)
    (h : ∀ i : Fin n, i ≠ i0 → f i = 0) : sumFin f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    change sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ = f i0
    by_cases hi : i0.val = m
    · have heq : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
      subst heq
      have hz : ∀ i : Fin m, f i.castSucc = 0 := by
        intro i
        apply h i.castSucc
        intro hc
        have : i.val = m := congrArg Fin.val hc
        omega
      rw [sumFin_eq_zero_of_all hz, f_zero_add]
    · have hlt : i0.val < m := by omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        apply h ⟨m, Nat.lt_succ_self m⟩
        intro hc
        have : m = i0.val := congrArg Fin.val hc
        omega
      rw [hlast, f_add_zero]
      have ih_res := ih ⟨i0.val, hlt⟩ (fun i => f i.castSucc) (by
        intro i hne
        apply h i.castSucc
        intro hc
        apply hne
        exact Fin.ext (by
          have hv : i.castSucc.val = i0.val := congrArg Fin.val hc
          exact hv))
      exact ih_res

theorem sumFin_succ_head {n : Nat} (f : Fin (n + 1) → K) :
    sumFin f = f ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    change (0 : K) + f ⟨0, _⟩ = f ⟨0, _⟩ + (0 : K)
    rw [f_zero_add, f_add_zero]
  | succ m ih =>
    change sumFin (fun i : Fin (m + 1) => f i.castSucc) + f ⟨m + 1, _⟩ =
      f ⟨0, _⟩ + (sumFin (fun i : Fin m => f i.castSucc.succ) + f ⟨m + 1, _⟩)
    rw [ih (fun i : Fin (m + 1) => f i.castSucc), f_add_assoc]
    rfl

/-! ### Basic Matrix-Vector Operations and Gaussian Elimination -/

def matVec {m n : Nat} (A : Fin m → Fin n → K) (v : Fin n → K) : Fin m → K :=
  fun i => sumFin (fun j => A i j * v j)

theorem matVec_zero {m n : Nat} (A : Fin m → Fin n → K) :
    matVec A (fun _ => 0) = (fun _ => 0) := by
  funext i
  exact sumFin_eq_zero_of_all (fun j => f_mul_zero (A i j))

theorem matVec_add {m n : Nat} (A : Fin m → Fin n → K) (u v : Fin n → K) :
    matVec A (fun j => u j + v j) = fun i => matVec A u i + matVec A v i := by
  funext i
  unfold matVec
  rw [← sumFin_add]
  exact sumFin_congr (fun j => f_left_distrib (A i j) (u j) (v j))

theorem matVec_smul {m n : Nat} (A : Fin m → Fin n → K) (c : K) (v : Fin n → K) :
    matVec A (fun j => c * v j) = fun i => c * matVec A v i := by
  funext i
  unfold matVec
  rw [← sumFin_smul]
  exact sumFin_congr (fun j => by rw [← f_mul_assoc, f_mul_comm (A i j) c, f_mul_assoc])

def finSkip {n : Nat} (jp : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < jp.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem sumFin_skip {n : Nat} (jp : Fin (n + 1)) (g : Fin (n + 1) → K) :
    sumFin g = g jp + sumFin (fun j : Fin n => g (finSkip jp j)) := by
  induction n with
  | zero =>
    have hjp0 : jp = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hjp0]
    change (0 : K) + g ⟨0, _⟩ = g ⟨0, _⟩ + (0 : K)
    rw [f_zero_add, f_add_zero]
  | succ k ih =>
    change sumFin (fun j : Fin (k + 1) => g j.castSucc) + g ⟨k + 1, _⟩ =
      g jp + (sumFin (fun j : Fin k => g (finSkip jp j.castSucc)) + g (finSkip jp ⟨k, _⟩))
    by_cases hlast : jp.val = k + 1
    · have heq : jp = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hlast
      rw [heq]
      have hs : ∀ j : Fin (k + 1), finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j = j.castSucc := by
        intro j; apply Fin.ext; simp [finSkip]
      have h1 : (fun j : Fin k => g (finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j.castSucc)) =
          (fun j : Fin k => g j.castSucc.castSucc) := funext (fun j => by rw [hs])
      have h2 : g (finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ⟨k, Nat.lt_succ_self k⟩) =
          g ⟨k, by omega⟩ := by rw [hs]; rfl
      rw [h1, h2, f_add_comm]
      rfl
    · have hjp_lt : jp.val < k + 1 := by omega
      let jp' : Fin (k + 1) := ⟨jp.val, hjp_lt⟩
      rw [ih jp' (fun j => g j.castSucc)]
      have hlast_skip : finSkip jp ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        apply Fin.ext
        have hnot : ¬ (k < jp.val) := by omega
        simp [finSkip, hnot]
      have hjp_eq : jp'.castSucc = jp := Fin.ext rfl
      rw [hjp_eq, hlast_skip, f_add_assoc]
      congr 1
      congr 1
      apply sumFin_congr
      intro j
      congr 1
      apply Fin.ext
      by_cases hj : j.val < jp.val
      · simp [finSkip, jp', hj]
      · simp [finSkip, jp', hj]

/-- Fundamental lemma of linear algebra: any homogeneous linear system with fewer equations
    than unknowns has a nonzero solution. -/
theorem exists_nonzero_ker_of_lt {m n : Nat} (hmn : m < n) (A : Fin m → Fin n → K) :
    ∃ v : Fin n → K, (∃ j, v j ≠ 0) ∧ matVec A v = (fun _ => 0) := by
  induction m generalizing n with
  | zero =>
    refine ⟨fun _ => 1, ⟨⟨0, hmn⟩, f_one_ne_zero⟩, ?_⟩
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n' =>
      have hmn' : m < n' := Nat.lt_of_succ_lt_succ hmn
      let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      by_cases hrow : ∀ j : Fin (n' + 1), A i0 j = 0
      · let A' : Fin m → Fin n' → K := fun i j => A i.succ j.castSucc
        obtain ⟨v', ⟨j0, hj0⟩, hv'⟩ := ih hmn' A'
        let v : Fin (n' + 1) → K := fun j =>
          if h : j.val < n' then v' ⟨j.val, h⟩ else 0
        refine ⟨v, ⟨j0.castSucc, ?_⟩, ?_⟩
        · simp [v, j0.isLt, hj0]
        · funext i
          by_cases hi : i.val = 0
          · have hi0 : i = i0 := Fin.ext hi
            rw [hi0]
            unfold matVec
            exact sumFin_eq_zero_of_all (fun j => by rw [hrow j, f_zero_mul])
          · have hlt : i.val - 1 < m := by omega
            have hisucc : i = (⟨i.val - 1, hlt⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
            rw [hisucc]
            unfold matVec
            change sumFin (fun j : Fin n' => A _ j.castSucc * v j.castSucc) +
              A _ ⟨n', Nat.lt_succ_self n'⟩ * v ⟨n', Nat.lt_succ_self n'⟩ = 0
            have hlast : v ⟨n', Nat.lt_succ_self n'⟩ = 0 := by simp [v]
            rw [hlast, f_mul_zero, f_add_zero]
            have hcast : ∀ j : Fin n', A (⟨i.val - 1, hlt⟩ : Fin m).succ j.castSucc * v j.castSucc =
                A' ⟨i.val - 1, hlt⟩ j * v' j := by
              intro j; simp [v, A', j.isLt]
            rw [sumFin_congr hcast]
            exact congrFun hv' ⟨i.val - 1, hlt⟩
      · have hex : ∃ jp : Fin (n' + 1), A i0 jp ≠ 0 :=
          Classical.byContradiction (fun hn => hrow (fun j =>
            Classical.byContradiction (fun hj => hn ⟨j, hj⟩)))
        obtain ⟨jp, hjp⟩ := hex
        let invp : K := Field.inv (A i0 jp)
        let A' : Fin m → Fin n' → K := fun i j =>
          A i.succ (finSkip jp j) - A i.succ jp * invp * A i0 (finSkip jp j)
        obtain ⟨v', ⟨j0, hj0⟩, hv'⟩ := ih hmn' A'
        let vjp : K := -(invp * sumFin (fun j : Fin n' => A i0 (finSkip jp j) * v' j))
        let v : Fin (n' + 1) → K := fun k =>
          if hlt : k.val < jp.val then v' ⟨k.val, by omega⟩
          else if hgt : jp.val < k.val then v' ⟨k.val - 1, by omega⟩
          else vjp
        have hv_skip : ∀ j : Fin n', v (finSkip jp j) = v' j := by
          intro j
          by_cases h1 : j.val < jp.val
          · have hs : finSkip jp j = ⟨j.val, by omega⟩ := by simp [finSkip, h1]
            rw [hs]; simp [v, h1]
          · have hs : finSkip jp j = ⟨j.val + 1, by omega⟩ := by simp [finSkip, h1]
            rw [hs]
            have h2 : ¬ (j.val + 1 < jp.val) := by omega
            have h3 : jp.val < j.val + 1 := by omega
            simp [v, h2, h3]
        have hv_jp : v jp = vjp := by simp [v]
        refine ⟨v, ⟨finSkip jp j0, by rw [hv_skip]; exact hj0⟩, ?_⟩
        funext i
        by_cases hi : i.val = 0
        · have hi0 : i = i0 := Fin.ext hi
          rw [hi0]
          unfold matVec
          rw [sumFin_skip jp, hv_jp]
          have hskip_eq : (fun j : Fin n' => A i0 (finSkip jp j) * v (finSkip jp j)) =
              (fun j : Fin n' => A i0 (finSkip jp j) * v' j) :=
            funext (fun j => by rw [hv_skip])
          rw [hskip_eq]
          dsimp [vjp]
          have hinv : A i0 jp * invp = (1 : K) := f_mul_inv_cancel _ hjp
          rw [f_mul_neg, ← f_mul_assoc, hinv, f_one_mul, f_add_left_neg]
        · have hlt : i.val - 1 < m := by omega
          have hisucc : i = (⟨i.val - 1, hlt⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
          rw [hisucc]
          unfold matVec
          rw [sumFin_skip jp, hv_jp]
          have hskip_eq : (fun j : Fin n' => A (⟨i.val - 1, hlt⟩ : Fin m).succ (finSkip jp j) * v (finSkip jp j)) =
              (fun j : Fin n' => A (⟨i.val - 1, hlt⟩ : Fin m).succ (finSkip jp j) * v' j) :=
            funext (fun j => by rw [hv_skip])
          rw [hskip_eq]
          dsimp [vjp]
          rw [f_mul_neg, ← f_mul_assoc, ← sumFin_smul]
          rw [f_add_comm, ← f_sub_eq_add_neg, ← sumFin_sub]
          have hsub : ∀ j : Fin n',
              A (⟨i.val - 1, hlt⟩ : Fin m).succ (finSkip jp j) * v' j -
              A (⟨i.val - 1, hlt⟩ : Fin m).succ jp * invp * (A i0 (finSkip jp j) * v' j) =
              A' ⟨i.val - 1, hlt⟩ j * v' j := by
            intro j
            dsimp [A']
            rw [f_right_distrib_sub]
            congr 1
            rw [← f_mul_assoc]
          have hsum_eq : sumFin (fun j : Fin n' =>
              A (⟨i.val - 1, hlt⟩ : Fin m).succ (finSkip jp j) * v' j -
              A (⟨i.val - 1, hlt⟩ : Fin m).succ jp * invp * (A i0 (finSkip jp j) * v' j)) =
              sumFin (fun j : Fin n' => A' ⟨i.val - 1, hlt⟩ j * v' j) := sumFin_congr hsub
          exact hsum_eq.trans (congrFun hv' ⟨i.val - 1, hlt⟩)

end FieldLemmas

/-! ## Section 2: Linear Independence, Annihilators, and Kernel Splitting -/

section LinAlg
variable {K : Type} [Field K]

def linComb {k N : Nat} (b : Fin k → Fin N → K) (c : Fin k → K) : Fin N → K :=
  fun j => sumFin (fun i => c i * b i j)

def LinIndep {k N : Nat} (b : Fin k → Fin N → K) : Prop :=
  ∀ c : Fin k → K, linComb b c = (fun _ => 0) → ∀ i, c i = 0

def InSpan {k N : Nat} (b : Fin k → Fin N → K) (v : Fin N → K) : Prop :=
  ∃ c : Fin k → K, v = linComb b c

theorem linComb_zero {k N : Nat} (b : Fin k → Fin N → K) :
    linComb b (fun _ => 0) = (fun _ => 0) := by
  funext j
  exact sumFin_eq_zero_of_all (fun i => f_zero_mul (b i j))

theorem linComb_add {k N : Nat} (b : Fin k → Fin N → K) (c1 c2 : Fin k → K) :
    linComb b (fun i => c1 i + c2 i) = fun j => linComb b c1 j + linComb b c2 j := by
  funext j
  unfold linComb
  rw [← sumFin_add]
  exact sumFin_congr (fun i => f_right_distrib (c1 i) (c2 i) (b i j))

theorem linComb_smul {k N : Nat} (b : Fin k → Fin N → K) (a : K) (c : Fin k → K) :
    linComb b (fun i => a * c i) = fun j => a * linComb b c j := by
  funext j
  unfold linComb
  rw [← sumFin_smul]
  exact sumFin_congr (fun i => f_mul_assoc a (c i) (b i j))

theorem linIndep_le_dim {k N : Nat} {b : Fin k → Fin N → K} (hb : LinIndep b) : k ≤ N := by
  by_cases h : k ≤ N
  · exact h
  · have hlt : N < k := by omega
    let A : Fin N → Fin k → K := fun j i => b i j
    obtain ⟨c, ⟨i0, hi0⟩, hc⟩ := exists_nonzero_ker_of_lt hlt A
    have hlc : linComb b c = (fun _ => 0) := by
      funext j
      have hj := congrFun hc j
      unfold matVec at hj
      unfold linComb
      rw [← hj]
      exact sumFin_congr (fun i => f_mul_comm (c i) (b i j))
    exact absurd (hb c hlc i0) hi0

theorem matVec_linComb {m N k : Nat} (A : Fin m → Fin N → K) (b : Fin k → Fin N → K)
    (c : Fin k → K) :
    matVec A (linComb b c) = fun r => sumFin (fun i => c i * matVec A (b i) r) := by
  funext r
  unfold matVec linComb
  have h1 : sumFin (fun j : Fin N => A r j * sumFin (fun i : Fin k => c i * b i j)) =
      sumFin (fun j : Fin N => sumFin (fun i : Fin k => c i * (A r j * b i j))) := by
    apply sumFin_congr
    intro j
    rw [← sumFin_smul]
    exact sumFin_congr (fun i => by rw [← f_mul_assoc, f_mul_comm (A r j) (c i), f_mul_assoc])
  rw [h1, sumFin_comm]
  exact sumFin_congr (fun i => sumFin_smul (c i) (fun j => A r j * b i j))

/-- Every linearly independent k-tuple in K^N has an exact annihilator matrix of size (N - k) x N. -/
theorem exists_annihilator {k N : Nat} (b : Fin k → Fin N → K) (hb : LinIndep b) :
    ∃ Psi : Fin (N - k) → Fin N → K,
      ∀ v : Fin N → K, InSpan b v ↔ matVec Psi v = (fun _ => 0) := by
  induction k with
  | zero =>
    let I : Fin (N - 0) → Fin N → K := fun i j => if i.val = j.val then 1 else 0
    refine ⟨I, fun v => ⟨?_, ?_⟩⟩
    · rintro ⟨c, rfl⟩
      have hc0 : c = (fun _ => 0) := funext (fun i => Fin.elim0 i)
      rw [hc0, linComb_zero, matVec_zero]
    · intro hv
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      funext j
      have hj := congrFun hv ⟨j.val, by omega⟩
      unfold matVec at hj
      rw [sumFin_single j] at hj
      · simp [I, f_one_mul] at hj
        exact hj
      · intro j' hne
        have hne' : ¬ (j.val = j'.val) := fun h => hne (Fin.ext h.symm)
        simp [I, hne', f_zero_mul]
  | succ k ih =>
    have hkN : k + 1 ≤ N := linIndep_le_dim hb
    let b' : Fin k → Fin N → K := fun i => b i.castSucc
    have hb' : LinIndep b' := by
      intro c' hc' i
      let c : Fin (k + 1) → K := fun j => if h : j.val < k then c' ⟨j.val, h⟩ else 0
      have hc : linComb b c = (fun _ => 0) := by
        funext r
        change sumFin (fun j : Fin k => c j.castSucc * b j.castSucc r) +
          c ⟨k, Nat.lt_succ_self k⟩ * b ⟨k, Nat.lt_succ_self k⟩ r = 0
        have hlast : c ⟨k, Nat.lt_succ_self k⟩ = 0 := by simp [c]
        rw [hlast, f_zero_mul, f_add_zero]
        have hcast : ∀ j : Fin k, c j.castSucc * b j.castSucc r = c' j * b' j r := by
          intro j; simp [c, b', j.isLt]
        rw [sumFin_congr hcast]
        exact congrFun hc' r
      have hi0 := hb c hc i.castSucc
      simp [c, i.isLt] at hi0
      exact hi0
    obtain ⟨Psi', hPsi'⟩ := ih b' hb'
    let bk : Fin N → K := b ⟨k, Nat.lt_succ_self k⟩
    let u : Fin (N - k) → K := matVec Psi' bk
    have hu_nz : ∃ ip : Fin (N - k), u ip ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have hu0 : matVec Psi' bk = (fun _ => 0) := by
        funext r
        exact Classical.byContradiction (fun hr => hno ⟨r, hr⟩)
      obtain ⟨c', hc'⟩ := (hPsi' bk).mpr hu0
      let c : Fin (k + 1) → K := fun j => if h : j.val < k then c' ⟨j.val, h⟩ else -1
      have hlc : linComb b c = (fun _ => 0) := by
        funext r
        change sumFin (fun j : Fin k => c j.castSucc * b j.castSucc r) +
          c ⟨k, Nat.lt_succ_self k⟩ * bk r = 0
        have hlast : c ⟨k, Nat.lt_succ_self k⟩ = -1 := by simp [c]
        have hcast : ∀ j : Fin k, c j.castSucc * b j.castSucc r = c' j * b' j r := by
          intro j; simp [c, b', j.isLt]
        rw [sumFin_congr hcast, hlast, f_neg_mul, f_one_mul]
        have hr : bk r = sumFin (fun i => c' i * b' i r) := congrFun hc' r
        rw [← hr, f_add_right_neg]
      have hbad := hb c hlc ⟨k, Nat.lt_succ_self k⟩
      simp [c] at hbad
      have h1 : (1 : K) = 0 := by
        have h2 := congrArg Neg.neg hbad
        rw [f_neg_neg, f_neg_zero] at h2
        exact h2
      exact f_one_ne_zero h1
    obtain ⟨ip, hip⟩ := hu_nz
    have hNk : N - k = (N - (k + 1)) + 1 := by omega
    let ip' : Fin ((N - (k + 1)) + 1) := ⟨ip.val, by omega⟩
    let invu : K := Field.inv (u ip)
    let toNk : Fin ((N - (k + 1)) + 1) → Fin (N - k) := fun r => ⟨r.val, by omega⟩
    let Psi : Fin (N - (k + 1)) → Fin N → K := fun i j =>
      Psi' (toNk (finSkip ip' i)) j - u (toNk (finSkip ip' i)) * invu * Psi' ip j
    have hPsi_app : ∀ v : Fin N → K, ∀ i : Fin (N - (k + 1)),
        matVec Psi v i = matVec Psi' v (toNk (finSkip ip' i)) -
          u (toNk (finSkip ip' i)) * invu * matVec Psi' v ip := by
      intro v i
      unfold matVec
      dsimp [Psi]
      have hsub : ∀ j : Fin N,
          (Psi' (toNk (finSkip ip' i)) j - u (toNk (finSkip ip' i)) * invu * Psi' ip j) * v j =
          Psi' (toNk (finSkip ip' i)) j * v j -
          (u (toNk (finSkip ip' i)) * invu) * (Psi' ip j * v j) := by
        intro j
        rw [f_right_distrib_sub, f_mul_assoc]
      rw [sumFin_congr hsub, sumFin_sub, sumFin_smul]
    refine ⟨Psi, fun v => ⟨?_, ?_⟩⟩
    · rintro ⟨c, rfl⟩
      rw [matVec_linComb]
      funext i
      apply sumFin_eq_zero_of_all
      intro j
      by_cases hj : j.val < k
      · have hbj : b j = b' ⟨j.val, hj⟩ := rfl
        have hzero : matVec Psi' (b j) = (fun _ => 0) := by
          rw [← hPsi']
          refine ⟨fun r => if r.val = j.val then 1 else 0, ?_⟩
          funext s
          unfold linComb
          rw [sumFin_single ⟨j.val, hj⟩]
          · simp [b', f_one_mul]
          · intro r hr
            have hne : ¬ (r.val = j.val) := fun h => hr (Fin.ext h)
            simp [hne, f_zero_mul]
        rw [hPsi_app, congrFun hzero _, congrFun hzero _, f_mul_zero, f_sub_self, f_mul_zero]
      · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        rw [hjk, hPsi_app]
        change c ⟨k, _⟩ * (u (toNk (finSkip ip' i)) - u (toNk (finSkip ip' i)) * invu * u ip) = 0
        rw [f_mul_assoc (u (toNk (finSkip ip' i))), f_inv_mul_cancel (u ip) hip, f_mul_one,
            f_sub_self, f_mul_zero]
    · intro hv
      let t : K := invu * matVec Psi' v ip
      let v' : Fin N → K := fun j => v j - t * bk j
      have hv'0 : matVec Psi' v' = (fun _ => 0) := by
        funext r
        have hv'_eq : matVec Psi' v' r = matVec Psi' v r - t * u r := by
          unfold matVec
          dsimp [v', u]
          have h1 : ∀ j : Fin N, Psi' r j * (v j - t * bk j) =
              Psi' r j * v j - t * (Psi' r j * bk j) := by
            intro j
            rw [f_left_distrib_sub, ← f_mul_assoc, f_mul_comm (Psi' r j) t, f_mul_assoc]
          rw [sumFin_congr h1, sumFin_sub, sumFin_smul]
          rfl
        rw [hv'_eq]
        by_cases hr : r.val = ip.val
        · have hreq : r = ip := Fin.ext hr
          rw [hreq]
          dsimp [t]
          rw [f_mul_comm invu (matVec Psi' v ip), f_mul_assoc, f_inv_mul_cancel (u ip) hip,
              f_mul_one, f_sub_self]
        · -- r = toNk (finSkip ip' i) for some i
          have hidx : ∃ i : Fin (N - (k + 1)), toNk (finSkip ip' i) = r := by
            by_cases hlt : r.val < ip.val
            · refine ⟨⟨r.val, by omega⟩, Fin.ext ?_⟩
              simp [toNk, finSkip, ip', hlt]
            · refine ⟨⟨r.val - 1, by omega⟩, Fin.ext ?_⟩
              have hnot : ¬ (r.val - 1 < ip.val) := by omega
              simp [toNk, finSkip, ip', hnot]; omega
          obtain ⟨i, hi⟩ := hidx
          rw [← hi]
          have hvi := congrFun hv i
          rw [hPsi_app] at hvi
          rw [← hvi]
          congr 1
          dsimp [t]
          rw [f_mul_comm (invu * matVec Psi' v ip) (u (toNk (finSkip ip' i))),
              ← f_mul_assoc, f_mul_comm (u (toNk (finSkip ip' i))) invu,
              f_mul_comm invu (u (toNk (finSkip ip' i)))]
      obtain ⟨c', hc'⟩ := (hPsi' v').mpr hv'0
      let c : Fin (k + 1) → K := fun j => if h : j.val < k then c' ⟨j.val, h⟩ else t
      refine ⟨c, ?_⟩
      funext s
      change v s = sumFin (fun j : Fin k => c j.castSucc * b j.castSucc s) +
        c ⟨k, Nat.lt_succ_self k⟩ * bk s
      have hlast : c ⟨k, Nat.lt_succ_self k⟩ = t := by simp [c]
      have hcast : ∀ j : Fin k, c j.castSucc * b j.castSucc s = c' j * b' j s := by
        intro j; simp [c, b', j.isLt]
      rw [hlast, sumFin_congr hcast]
      have hs : v s - t * bk s = sumFin (fun i => c' i * b' i s) := congrFun hc' s
      rw [← hs, f_sub_eq_add_neg, f_add_assoc, f_add_left_neg, f_add_zero]

/-- Kernel splitting for a matrix C : K^n -> K^M:
    there exist m, s with m + s = n and an invertible change of basis P : K^m x K^s -> K^n
    such that C (P (x, 0)) = 0 and C (P (0, y)) = 0 -> y = 0. -/
theorem exists_ker_split {M n : Nat} (C : Fin M → Fin n → K) :
    ∃ (m s : Nat) (_ : m + s = n)
      (P1 : Fin m → Fin n → K) (P2 : Fin s → Fin n → K),
      (∀ i, matVec C (P1 i) = (fun _ => 0)) ∧
      (∀ y : Fin s → K, matVec C (linComb P2 y) = (fun _ => 0) → ∀ j, y j = 0) ∧
      (∀ x : Fin n → K, ∃ (a : Fin m → K) (b : Fin s → K),
        ∀ r, x r = linComb P1 a r + linComb P2 b r) := by
  induction n with
  | zero =>
    refine ⟨0, 0, rfl, fun i => Fin.elim0 i, fun j => Fin.elim0 j,
      fun i => Fin.elim0 i, fun _ _ j => Fin.elim0 j, fun x => ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun r => Fin.elim0 r⟩⟩
  | succ n ih =>
    by_cases hinj : ∀ x : Fin (n + 1) → K, matVec C x = (fun _ => 0) → ∀ r, x r = 0
    · -- C is injective: m = 0, s = n + 1, P2 = identity
      let I : Fin (n + 1) → Fin (n + 1) → K := fun j r => if j.val = r.val then 1 else 0
      have hI : ∀ y : Fin (n + 1) → K, linComb I y = y := by
        intro y; funext r; unfold linComb
        rw [sumFin_single r]
        · simp [I, f_mul_one]
        · intro j hj
          have hne : ¬ (j.val = r.val) := fun h => hj (Fin.ext h)
          simp [I, hne, f_mul_zero]
      refine ⟨0, n + 1, by omega, fun i => Fin.elim0 i, I, fun i => Fin.elim0 i, ?_, ?_⟩
      · intro y hy; rw [hI] at hy; exact hinj y hy
      · intro x
        refine ⟨fun i => Fin.elim0 i, x, fun r => ?_⟩
        change x r = (0 : K) + linComb I x r
        rw [hI, f_zero_add]
    · -- C has a nonzero kernel vector v0
      have hex : ∃ v0 : Fin (n + 1) → K, (∃ jp, v0 jp ≠ 0) ∧ matVec C v0 = (fun _ => 0) := by
        apply Classical.byContradiction
        intro hno
        apply hinj
        intro x hx r
        exact Classical.byContradiction (fun hr => hno ⟨x, ⟨r, hr⟩, hx⟩)
      obtain ⟨v0, ⟨jp, hjp⟩, hv0⟩ := hex
      -- Restrict C to coordinates skipping jp
      let C' : Fin M → Fin n → K := fun i j => C i (finSkip jp j)
      obtain ⟨m, s, hms, P1', P2', hP1', hP2', hdecomp'⟩ := ih C'
      let lift : (Fin n → K) → (Fin (n + 1) → K) := fun w r =>
        if hlt : r.val < jp.val then w ⟨r.val, by omega⟩
        else if hgt : jp.val < r.val then w ⟨r.val - 1, by omega⟩
        else 0
      have hlift_skip : ∀ w (j : Fin n), lift w (finSkip jp j) = w j := by
        intro w j
        by_cases h1 : j.val < jp.val
        · have hs : finSkip jp j = ⟨j.val, by omega⟩ := by simp [finSkip, h1]
          rw [hs]; simp [lift, h1]
        · have hs : finSkip jp j = ⟨j.val + 1, by omega⟩ := by simp [finSkip, h1]
          rw [hs]
          have h2 : ¬ (j.val + 1 < jp.val) := by omega
          have h3 : jp.val < j.val + 1 := by omega
          simp [lift, h2, h3]
      have hlift_jp : ∀ w, lift w jp = 0 := fun w => by simp [lift]
      have hClift : ∀ w, matVec C (lift w) = matVec C' w := by
        intro w; funext i; unfold matVec
        rw [sumFin_skip jp, hlift_jp, f_mul_zero, f_zero_add]
        exact sumFin_congr (fun j => by rw [hlift_skip])
      let P1 : Fin (m + 1) → Fin (n + 1) → K := fun i =>
        if h : i.val < m then lift (P1' ⟨i.val, h⟩) else v0
      let P2 : Fin s → Fin (n + 1) → K := fun j => lift (P2' j)
      have hP2_lc : ∀ y : Fin s → K, linComb P2 y = lift (linComb P2' y) := by
        intro y; funext r
        unfold linComb
        dsimp [P2, lift]
        split
        · rfl
        · split
          · rfl
          · exact sumFin_eq_zero_of_all (fun j => f_mul_zero (y j))
      refine ⟨m + 1, s, by omega, P1, P2, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i.val < m
        · simp [P1, hi, hClift, hP1']
        · simp [P1, hi, hv0]
      · intro y hy
        rw [hP2_lc, hClift] at hy
        exact hP2' y hy
      · intro x
        let t : K := x jp * Field.inv (v0 jp)
        let x' : Fin n → K := fun j => x (finSkip jp j) - t * v0 (finSkip jp j)
        obtain ⟨a', b, hx'⟩ := hdecomp' x'
        let a : Fin (m + 1) → K := fun i => if h : i.val < m then a' ⟨i.val, h⟩ else t
        refine ⟨a, b, fun r => ?_⟩
        change x r = (sumFin (fun i : Fin m => a i.castSucc * P1 i.castSucc r) +
          a ⟨m, Nat.lt_succ_self m⟩ * P1 ⟨m, Nat.lt_succ_self m⟩ r) + linComb P2 b r
        have ha_last : a ⟨m, Nat.lt_succ_self m⟩ = t := by simp [a]
        have hP1_last : P1 ⟨m, Nat.lt_succ_self m⟩ r = v0 r := by simp [P1]
        have ha_cast : ∀ i : Fin m, a i.castSucc * P1 i.castSucc r = a' i * lift (P1' i) r := by
          intro i; simp [a, P1, i.isLt]
        rw [ha_last, hP1_last, sumFin_congr ha_cast, hP2_lc]
        by_cases hr : r.val = jp.val
        · have hreq : r = jp := Fin.ext hr
          rw [hreq, hlift_jp, f_add_zero]
          have hz : sumFin (fun i : Fin m => a' i * lift (P1' i) jp) = 0 :=
            sumFin_eq_zero_of_all (fun i => by rw [hlift_jp, f_mul_zero])
          rw [hz, f_zero_add]
          dsimp [t]
          rw [f_mul_assoc, f_inv_mul_cancel (v0 jp) hjp, f_mul_one]
        · have hidx : ∃ j : Fin n, finSkip jp j = r := by
            by_cases hlt : r.val < jp.val
            · refine ⟨⟨r.val, by omega⟩, Fin.ext ?_⟩
              simp [finSkip, hlt]
            · refine ⟨⟨r.val - 1, by omega⟩, Fin.ext ?_⟩
              have hnot : ¬ (r.val - 1 < jp.val) := by omega
              simp [finSkip, hnot]; omega
          obtain ⟨j, hj⟩ := hidx
          rw [← hj, hlift_skip]
          have hskip1 : (fun i : Fin m => a' i * lift (P1' i) (finSkip jp j)) =
              (fun i : Fin m => a' i * P1' i j) := funext (fun i => by rw [hlift_skip])
          rw [hskip1]
          have hj_eq := hx' j
          dsimp [x'] at hj_eq
          calc x (finSkip jp j)
              = (x (finSkip jp j) - t * v0 (finSkip jp j)) + t * v0 (finSkip jp j) := by
                rw [f_sub_eq_add_neg, f_add_assoc, f_add_left_neg, f_add_zero]
            _ = (linComb P1' a' j + linComb P2' b j) + t * v0 (finSkip jp j) := by rw [hj_eq]
            _ = (linComb P1' a' j + t * v0 (finSkip jp j)) + linComb P2' b j := by
                rw [f_add_assoc, f_add_comm (linComb P2' b j), ← f_add_assoc]

end LinAlg

/-! ## Section 3: Homogeneous Polynomials, Bundles, and Coherent Systems on P^1_K -/

section PolyAndBundles
variable {K : Type} [Field K]

/-- Univariate polynomial multiplication (convolution) on `Nat → K`. -/
def polyMul (f g : Nat → K) : Nat → K :=
  fun k => sumFin (n := k + 1) (fun j => f j.val * g (k - j.val))

def polyZero : Nat → K := fun _ => 0
def polyOne : Nat → K := fun k => if k = 0 then 1 else 0
def polyAdd (f g : Nat → K) : Nat → K := fun k => f k + g k
def polyNeg (f : Nat → K) : Nat → K := fun k => -f k
def polySub (f g : Nat → K) : Nat → K := fun k => f k - g k
def polySmul (c : K) (f : Nat → K) : Nat → K := fun k => c * f k

def HasDegBound (f : Nat → K) (d : Nat) : Prop :=
  ∀ k, d < k → f k = 0

theorem polyMul_zero_right (f : Nat → K) : polyMul f polyZero = polyZero := by
  funext k; unfold polyMul polyZero
  exact sumFin_eq_zero_of_all (fun j => f_mul_zero (f j.val))

theorem polyMul_zero_left (f : Nat → K) : polyMul polyZero f = polyZero := by
  funext k; unfold polyMul polyZero
  exact sumFin_eq_zero_of_all (fun j => f_zero_mul (f (k - j.val)))

theorem polyMul_one_left (f : Nat → K) : polyMul polyOne f = f := by
  funext k; unfold polyMul polyOne
  rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩]
  · simp [f_one_mul]
  · intro j hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hne, f_zero_mul]

theorem polyMul_comm (f g : Nat → K) : polyMul f g = polyMul g f := by
  funext k; unfold polyMul
  -- Reverse index j -> k - j using induction on k? Simpler: prove sumFin_rev!
  have hrev : ∀ (m : Nat) (h : Fin m → K),
      sumFin h = sumFin (fun j : Fin m => h ⟨m - 1 - j.val, by omega⟩) := by
    intro m
    induction m with
    | zero => intro h; rfl
    | succ m ih =>
      intro h
      rw [sumFin_succ_head (fun j : Fin (m + 1) => h ⟨m + 1 - 1 - j.val, by omega⟩)]
      change sumFin (fun j : Fin m => h j.castSucc) + h ⟨m, Nat.lt_succ_self m⟩ =
        h ⟨m + 1 - 1 - 0, by omega⟩ + sumFin (fun j : Fin m => h ⟨m + 1 - 1 - (j.val + 1), by omega⟩)
      rw [f_add_comm]
      have h0 : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp)
      rw [h0]
      congr 1
      rw [ih (fun j : Fin m => h j.castSucc)]
      apply sumFin_congr
      intro j
      congr 1; apply Fin.ext; dsimp; omega
  rw [hrev (k + 1)]
  apply sumFin_congr
  intro j
  dsimp
  have h2 : k - (k - j.val) = j.val := by have := j.isLt; omega
  rw [h2, f_mul_comm]

theorem polyMul_one_right (f : Nat → K) : polyMul f polyOne = f := by
  rw [polyMul_comm, polyMul_one_left]

theorem polyMul_add_left (f g h : Nat → K) :
    polyMul f (polyAdd g h) = polyAdd (polyMul f g) (polyMul f h) := by
  funext k; unfold polyMul polyAdd
  rw [← sumFin_add]
  exact sumFin_congr (fun j => f_left_distrib (f j.val) (g (k - j.val)) (h (k - j.val)))

theorem polyMul_add_right (f g h : Nat → K) :
    polyMul (polyAdd f g) h = polyAdd (polyMul f h) (polyMul g h) := by
  rw [polyMul_comm, polyMul_add_left, polyMul_comm h f, polyMul_comm h g]

theorem polyMul_neg_left (f g : Nat → K) :
    polyMul (polyNeg f) g = polyNeg (polyMul f g) := by
  funext k; unfold polyMul polyNeg
  rw [← sumFin_neg]
  exact sumFin_congr (fun j => f_neg_mul (f j.val) (g (k - j.val)))

theorem polyMul_neg_right (f g : Nat → K) :
    polyMul f (polyNeg g) = polyNeg (polyMul f g) := by
  rw [polyMul_comm, polyMul_neg_left, polyMul_comm]

theorem polyMul_sub_left (f g h : Nat → K) :
    polyMul f (polySub g h) = polySub (polyMul f g) (polyMul f h) := by
  funext k; unfold polyMul polySub
  rw [← sumFin_sub]
  exact sumFin_congr (fun j => f_left_distrib_sub (f j.val) (g (k - j.val)) (h (k - j.val)))

theorem polyMul_sub_right (f g h : Nat → K) :
    polyMul (polySub f g) h = polySub (polyMul f h) (polyMul g h) := by
  rw [polyMul_comm, polyMul_sub_left, polyMul_comm h f, polyMul_comm h g]

theorem polyMul_smul_left (c : K) (f g : Nat → K) :
    polyMul (polySmul c f) g = polySmul c (polyMul f g) := by
  funext k; unfold polyMul polySmul
  rw [← sumFin_smul]
  exact sumFin_congr (fun j => f_mul_assoc c (f j.val) (g (k - j.val)))

theorem polyMul_smul_right (c : K) (f g : Nat → K) :
    polyMul f (polySmul c g) = polySmul c (polyMul f g) := by
  rw [polyMul_comm, polyMul_smul_left, polyMul_comm]

theorem polyMul_assoc (f g h : Nat → K) :
    polyMul (polyMul f g) h = polyMul f (polyMul g h) := by
  funext k
  unfold polyMul
  -- Rewrite both sides as double sum over (a, b) with a + b <= k of f(a)*g(b)*h(k-a-b)
  have hlhs : sumFin (n := k + 1) (fun j => sumFin (n := j.val + 1) (fun i => f i.val * g (j.val - i.val)) * h (k - j.val)) =
      sumFin (n := k + 1) (fun i => sumFin (n := k + 1) (fun j =>
        if i.val ≤ j.val then f i.val * (g (j.val - i.val) * h (k - j.val)) else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr
    intro j
    rw [← sumFin_mul_right]
    -- Extend sum from j.val + 1 to k + 1 by zero-padding
    have hpad : ∀ (m n : Nat) (hm : m ≤ n) (u : Fin n → K),
        (∀ x : Fin n, m ≤ x.val → u x = 0) →
        sumFin (fun x : Fin m => u ⟨x.val, by omega⟩) = sumFin u := by
      intro m n hm u hu
      induction n with
      | zero =>
        have : m = 0 := by omega
        subst this; rfl
      | succ n ih =>
        by_cases hmn : m = n + 1
        · subst hmn; rfl
        · have hm' : m ≤ n := by omega
          change sumFin (fun x : Fin m => u ⟨x.val, by omega⟩) =
            sumFin (fun x : Fin n => u x.castSucc) + u ⟨n, Nat.lt_succ_self n⟩
          rw [hu ⟨n, Nat.lt_succ_self n⟩ (by omega), f_add_zero]
          exact ih hm' (fun x => u x.castSucc) (fun x hx => hu x.castSucc hx)
    rw [← hpad (j.val + 1) (k + 1) (by omega)
      (fun i : Fin (k + 1) => if i.val ≤ j.val then f i.val * (g (j.val - i.val) * h (k - j.val)) else 0)
      (fun i hi => by
        have hnot : ¬ (i.val ≤ j.val) := by omega
        simp [hnot])]
    apply sumFin_congr
    intro i
    have hle : i.val ≤ j.val := by omega
    simp [hle, f_mul_assoc]
  have hrhs : sumFin (n := k + 1) (fun i => f i.val * sumFin (n := k - i.val + 1) (fun r => g r.val * h (k - i.val - r.val))) =
      sumFin (n := k + 1) (fun i => sumFin (n := k + 1) (fun j =>
        if i.val ≤ j.val then f i.val * (g (j.val - i.val) * h (k - j.val)) else 0)) := by
    apply sumFin_congr
    intro i
    rw [← sumFin_smul]
    -- Shift index j = i + r
    have hshift : ∀ (a b : Nat) (u : Fin (a + b) → K),
        (∀ x : Fin (a + b), x.val < a → u x = 0) →
        sumFin (fun r : Fin b => u ⟨a + r.val, by omega⟩) = sumFin u := by
      intro a b
      induction b with
      | zero =>
        intro u hu
        symm
        exact sumFin_eq_zero_of_all (fun x => hu x (by omega))
      | succ b ih =>
        intro u hu
        change sumFin (fun r : Fin b => u ⟨a + r.val, by omega⟩) + u ⟨a + b, by omega⟩ =
          sumFin (fun x : Fin (a + b) => u x.castSucc) + u ⟨a + b, by omega⟩
        congr 1
        exact ih (fun x => u x.castSucc) (fun x hx => hu x.castSucc hx)
    have hki : i.val + (k - i.val + 1) = k + 1 := by omega
    let u : Fin (i.val + (k - i.val + 1)) → K := fun j =>
      if i.val ≤ j.val then f i.val * (g (j.val - i.val) * h (k - j.val)) else 0
    have hs := hshift i.val (k - i.val + 1) u (fun x hx => by
      have hnot : ¬ (i.val ≤ x.val) := by omega
      simp [u, hnot])
    have hsum_cast : ∀ (n1 n2 : Nat) (heq : n1 = n2) (v1 : Fin n1 → K) (v2 : Fin n2 → K),
        (∀ (t : Nat) (h1 : t < n1) (h2 : t < n2), v1 ⟨t, h1⟩ = v2 ⟨t, h2⟩) →
        sumFin v1 = sumFin v2 := by
      intro n1 n2 heq; subst heq; intro v1 v2 hv
      exact sumFin_congr (fun x => hv x.val x.isLt x.isLt)
    have hleft : sumFin (fun r : Fin (k - i.val + 1) => f i.val * (g r.val * h (k - i.val - r.val))) =
        sumFin (fun r : Fin (k - i.val + 1) => u ⟨i.val + r.val, by omega⟩) := by
      apply sumFin_congr
      intro r
      have hle : i.val ≤ i.val + r.val := by omega
      have h1 : i.val + r.val - i.val = r.val := by omega
      have h2 : k - (i.val + r.val) = k - i.val - r.val := by omega
      simp [u, hle, h1, h2]
    rw [hleft, hs]
    exact hsum_cast _ _ hki _ _ (fun t _ _ => rfl)
  rw [hlhs, hrhs]

theorem hasDegBound_mul {f g : Nat → K} {df dg : Nat}
    (hf : HasDegBound f df) (hg : HasDegBound g dg) :
    HasDegBound (polyMul f g) (df + dg) := by
  intro k hk
  unfold polyMul
  apply sumFin_eq_zero_of_all
  intro j
  by_cases hj : df < j.val
  · rw [hf j.val hj, f_zero_mul]
  · have hk' : dg < k - j.val := by omega
    rw [hg (k - j.val) hk', f_mul_zero]

/-- If `f` has degree bound `d` and is nonzero, it has an exact degree `deg ≤ d`. -/
theorem exists_exact_deg {f : Nat → K} {d : Nat} (hf : HasDegBound f d)
    (hnz : ∃ k, f k ≠ 0) :
    ∃ m : Nat, m ≤ d ∧ f m ≠ 0 ∧ HasDegBound f m := by
  induction d with
  | zero =>
    obtain ⟨k, hk⟩ := hnz
    have hk0 : k = 0 := by
      by_cases h : 0 < k
      · exact absurd (hf k h) hk
      · omega
    subst hk0
    exact ⟨0, Nat.le_refl 0, hk, hf⟩
  | succ d ih =>
    by_cases htop : f (d + 1) = 0
    · have hf' : HasDegBound f d := by
        intro k hk
        by_cases heq : k = d + 1
        · rw [heq]; exact htop
        · exact hf k (by omega)
      obtain ⟨m, hm, hfm, hbm⟩ := ih hf'
      exact ⟨m, by omega, hfm, hbm⟩
    · exact ⟨d + 1, Nat.le_refl (d + 1), htop, hf⟩

/-- Exact degree of a product of two nonzero polynomials is the sum of their degrees. -/
theorem polyMul_lead {f g : Nat → K} {df dg : Nat}
    (hf : HasDegBound f df) (hg : HasDegBound g dg) :
    polyMul f g (df + dg) = f df * g dg := by
  unfold polyMul
  rw [sumFin_single ⟨df, by omega⟩]
  · have hsub : df + dg - df = dg := by omega
    rw [hsub]
  · intro j hj
    by_cases hgt : df < j.val
    · rw [hf j.val hgt, f_zero_mul]
    · have hlt : j.val < df := by
        have hne : j.val ≠ df := fun h => hj (Fin.ext h)
        omega
      have hgt2 : dg < df + dg - j.val := by omega
      rw [hg (df + dg - j.val) hgt2, f_mul_zero]

theorem polyMul_eq_zero_of_bound {f g : Nat → K} {df dg : Nat}
    (hf : HasDegBound f df) (hg : HasDegBound g dg)
    (h : polyMul f g = polyZero) :
    f = polyZero ∨ g = polyZero := by
  by_cases hfz : f = polyZero
  · exact Or.inl hfz
  · by_cases hgz : g = polyZero
    · exact Or.inr hgz
    · exfalso
      have hfnz : ∃ k, f k ≠ 0 := Classical.byContradiction (fun hn => hfz (funext (fun k =>
        Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
      have hgnz : ∃ k, g k ≠ 0 := Classical.byContradiction (fun hn => hgz (funext (fun k =>
        Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
      obtain ⟨mf, _, hfm, hbf⟩ := exists_exact_deg hf hfnz
      obtain ⟨mg, _, hgm, hbg⟩ := exists_exact_deg hg hgnz
      have hlead := polyMul_lead hbf hbg
      have hz := congrFun h (mf + mg)
      rw [hz] at hlead
      cases f_mul_eq_zero hlead.symm with
      | inl h1 => exact hfm h1
      | inr h2 => exact hgm h2

/-- Polynomial division with remainder in `K[t]`. -/
theorem poly_div_mod {f g : Nat → K} {df dg : Nat}
    (hf : HasDegBound f df) (hg : HasDegBound g dg) (hg_top : g dg ≠ 0) :
    ∃ q r : Nat → K,
      (∃ dq, HasDegBound q dq) ∧
      (r = polyZero ∨ ∃ dr, dr < dg ∧ HasDegBound r dr) ∧
      f = polyAdd (polyMul q g) r := by
  induction df generalizing f with
  | zero =>
    by_cases hdg0 : dg = 0
    · subst hdg0
      let c : K := f 0 * Field.inv (g 0)
      let q : Nat → K := fun k => if k = 0 then c else 0
      refine ⟨q, polyZero, ⟨0, fun k hk => by
        have hne : k ≠ 0 := by omega
        simp [q, hne]⟩,
        Or.inl rfl, ?_⟩
      funext k
      unfold polyAdd polyZero
      rw [f_add_zero]
      by_cases hk0 : k = 0
      · subst hk0
        unfold polyMul
        change f 0 = (0 : K) + q 0 * g 0
        rw [f_zero_add]
        simp [q, c, f_mul_assoc, f_inv_mul_cancel (g 0) hg_top, f_mul_one]
      · rw [hf k (by omega)]
        have hq0 : HasDegBound q 0 := fun j hj => by
          have hne : j ≠ 0 := by omega
          simp [q, hne]
        exact (hasDegBound_mul hq0 hg k (by omega)).symm
    · refine ⟨polyZero, f, ⟨0, fun _ _ => rfl⟩, Or.inr ⟨0, by omega, hf⟩, ?_⟩
      funext k; unfold polyAdd; rw [polyMul_zero_left]; exact (f_zero_add (f k)).symm
  | succ df ih =>
    by_cases hlt : df + 1 < dg
    · refine ⟨polyZero, f, ⟨0, fun _ _ => rfl⟩, Or.inr ⟨df + 1, hlt, hf⟩, ?_⟩
      funext k; unfold polyAdd; rw [polyMul_zero_left]; exact (f_zero_add (f k)).symm
    · have hge : dg ≤ df + 1 := by omega
      let shift : Nat := df + 1 - dg
      let c : K := f (df + 1) * Field.inv (g dg)
      let term : Nat → K := fun k => if k = shift then c else 0
      let f' : Nat → K := polySub f (polyMul term g)
      have hterm_b : HasDegBound term shift := fun k hk => by
        have hne : k ≠ shift := by omega
        simp [term, hne]
      have hf'_b : HasDegBound f' df := by
        intro k hk
        unfold f' polySub
        by_cases heq : k = df + 1
        · subst heq
          have hsh : shift + dg = df + 1 := by omega
          rw [← hsh, polyMul_lead hterm_b hg]
          have hts : term shift = c := by simp [term]
          rw [hts]
          dsimp [c]
          rw [hsh, f_mul_assoc, f_inv_mul_cancel (g dg) hg_top, f_mul_one, f_sub_self]
        · have hgt : df + 1 < k := by omega
          rw [hf k hgt, hasDegBound_mul hterm_b hg k (by omega), f_sub_self]
      obtain ⟨q', r, ⟨dq', hq'⟩, hr, heq⟩ := ih hf'_b
      let q : Nat → K := polyAdd term q'
      refine ⟨q, r, ⟨max shift dq', fun k hk => by
        unfold q polyAdd
        rw [hterm_b k (by omega), hq' k (by omega), f_zero_add]⟩, hr, ?_⟩
      funext k
      have hk1 := congrFun heq k
      dsimp [f', polySub, polyAdd] at hk1
      rw [polyMul_add_right]
      dsimp [polyAdd]
      rw [f_add_assoc, ← hk1, f_add_comm (polyMul term g k), f_sub_eq_add_neg, f_add_assoc,
          f_add_left_neg, f_add_zero]

/-- Bézout's identity for two univariate polynomials over `K`:
    if `f` and `g` have degree bounds and are not both zero, there exist
    `u, v, a, b, h` (all with degree bounds) such that
    `f = h * u`, `g = h * v`, and `a * u + b * v = 1`. -/
theorem poly_bezout (N : Nat) :
    ∀ (f g : Nat → K) (df dg : Nat),
      HasDegBound f df → HasDegBound g dg →
      (f ≠ polyZero ∨ g ≠ polyZero) →
      df + dg ≤ N →
      ∃ (h u v a b : Nat → K) (dh du dv da db : Nat),
        HasDegBound h dh ∧ HasDegBound u du ∧ HasDegBound v dv ∧
        HasDegBound a da ∧ HasDegBound b db ∧
        f = polyMul h u ∧ g = polyMul h v ∧
        polyAdd (polyMul a u) (polyMul b v) = polyOne := by
  induction N with
  | zero =>
    intro f g df dg hf hg hnz hsum
    have hdf0 : df = 0 := by omega
    have hdg0 : dg = 0 := by omega
    subst hdf0; subst hdg0
    cases hnz with
    | inl hfnz =>
      have hf0 : f 0 ≠ 0 := by
        intro hc; apply hfnz; funext k
        by_cases hk : k = 0
        · rw [hk]; exact hc
        · exact hf k (by omega)
      let invf : K := Field.inv (f 0)
      let v : Nat → K := fun k => if k = 0 then g 0 * invf else 0
      refine ⟨f, polyOne, v, polyOne, polyZero, 0, 0, 0, 0, 0,
        hf, fun k hk => by simp [polyOne, show k ≠ 0 by omega],
        fun k hk => by simp [v, show k ≠ 0 by omega],
        fun k hk => by simp [polyOne, show k ≠ 0 by omega],
        fun _ _ => rfl, ?_, ?_, ?_⟩
      · rw [polyMul_one_right]
      · funext k
        by_cases hk : k = 0
        · subst hk; unfold polyMul; change g 0 = (0 : K) + f 0 * v 0
          rw [f_zero_add]; simp [v, invf, f_mul_comm (g 0), ← f_mul_assoc,
            f_mul_inv_cancel (f 0) hf0, f_one_mul]
        · rw [hg k (by omega)]
          have hvb : HasDegBound v 0 := fun j hj => by simp [v, show j ≠ 0 by omega]
          exact (hasDegBound_mul hf hvb k (by omega)).symm
      · funext k; unfold polyAdd; rw [polyMul_one_left, polyMul_zero_left]; exact f_add_zero _
    | inr hgnz =>
      have hg0 : g 0 ≠ 0 := by
        intro hc; apply hgnz; funext k
        by_cases hk : k = 0
        · rw [hk]; exact hc
        · exact hg k (by omega)
      let invg : K := Field.inv (g 0)
      let u : Nat → K := fun k => if k = 0 then f 0 * invg else 0
      refine ⟨g, u, polyOne, polyZero, polyOne, 0, 0, 0, 0, 0,
        hg, fun k hk => by simp [u, show k ≠ 0 by omega],
        fun k hk => by simp [polyOne, show k ≠ 0 by omega],
        fun _ _ => rfl,
        fun k hk => by simp [polyOne, show k ≠ 0 by omega], ?_, ?_, ?_⟩
      · funext k
        by_cases hk : k = 0
        · subst hk; unfold polyMul; change f 0 = (0 : K) + g 0 * u 0
          rw [f_zero_add]; simp [u, invg, f_mul_comm (f 0), ← f_mul_assoc,
            f_mul_inv_cancel (g 0) hg0, f_one_mul]
        · rw [hf k (by omega)]
          have hub : HasDegBound u 0 := fun j hj => by simp [u, show j ≠ 0 by omega]
          exact (hasDegBound_mul hg hub k (by omega)).symm
      · rw [polyMul_one_right]
      · funext k; unfold polyAdd; rw [polyMul_zero_left, polyMul_one_left]; exact f_zero_add _
  | succ N ih =>
    intro f g df dg hf hg hnz hsum
    -- Helper: given f != 0, g != 0 with exact degrees mf, mg and mg <= mf, mf + mg <= N + 1
    have step : ∀ (f1 g1 : Nat → K) (m1 m2 : Nat),
        HasDegBound f1 m1 → HasDegBound g1 m2 →
        g1 ≠ polyZero → g1 m2 ≠ 0 → m2 ≤ m1 → m1 + m2 ≤ N + 1 →
        ∃ (h u v a b : Nat → K) (dh du dv da db : Nat),
          HasDegBound h dh ∧ HasDegBound u du ∧ HasDegBound v dv ∧
          HasDegBound a da ∧ HasDegBound b db ∧
          f1 = polyMul h u ∧ g1 = polyMul h v ∧
          polyAdd (polyMul a u) (polyMul b v) = polyOne := by
      intro f1 g1 m1 m2 hf1 hg1 hgnz1 hgtop1 hle1 hsum1
      obtain ⟨q, r, ⟨dq, hqb⟩, hr, hdiv⟩ := poly_div_mod hf1 hg1 hgtop1
      cases hr with
      | inl hr0 =>
        refine ⟨g1, q, polyOne, polyZero, polyOne, m2, dq, 0, 0, 0,
          hg1, hqb, fun k hk => by simp [polyOne, show k ≠ 0 by omega],
          fun _ _ => rfl, fun k hk => by simp [polyOne, show k ≠ 0 by omega], ?_, ?_, ?_⟩
        · rw [hdiv, hr0]; funext k; unfold polyAdd polyZero; rw [f_add_zero, polyMul_comm]
        · rw [polyMul_one_right]
        · funext k; unfold polyAdd; rw [polyMul_zero_left, polyMul_one_left]; exact f_zero_add _
      | inr hr_deg =>
        obtain ⟨dr, hdr_lt, hbr⟩ := hr_deg
        have hleN : m2 + dr ≤ N := by omega
        obtain ⟨h, u', v', a', b', dh, du', dv', da', db', hbh, hbu', hbv', hba', hbb', hgeq, hreq, hbez⟩ :=
          ih g1 r m2 dr hg1 hbr (Or.inl hgnz1) hleN
        let u : Nat → K := polyAdd (polyMul q u') v'
        let b : Nat → K := polySub a' (polyMul b' q)
        refine ⟨h, u, u', b', b, dh, max (dq + du') dv', du', db', max da' (db' + dq),
          hbh, fun k hk => by
            unfold u polyAdd
            rw [hasDegBound_mul hqb hbu' k (by omega), hbv' k (by omega), f_zero_add],
          hbu', hbb', fun k hk => by
            unfold b polySub
            rw [hba' k (by omega), hasDegBound_mul hbb' hqb k (by omega), f_sub_self], ?_, hgeq, ?_⟩
        · rw [hdiv, hgeq, hreq]
          unfold u
          rw [polyMul_add_left, polyMul_comm q (polyMul h u'), polyMul_assoc, polyMul_comm u' q]
        · funext k
          have h1 := congrFun hbez k
          rw [← h1]
          unfold u b
          rw [polyMul_add_left, polyMul_sub_right]
          dsimp [polyAdd, polySub]
          rw [polyMul_assoc, f_sub_eq_add_neg]
          let X := polyMul b' (polyMul q u') k
          let Y := polyMul b' v' k
          let Z := polyMul a' u' k
          change (X + Y) + (Z + (-X)) = Z + Y
          calc (X + Y) + (Z + (-X))
              = (X + (-X)) + (Z + Y) := by
                rw [f_add_assoc, ← f_add_assoc Y Z (-X), f_add_comm Y Z, f_add_assoc Z Y (-X),
                    f_add_comm Y (-X), ← f_add_assoc Z (-X) Y, f_add_comm Z (-X),
                    f_add_assoc (-X) Z Y, ← f_add_assoc]
            _ = (0 : K) + (Z + Y) := by rw [f_add_right_neg]
            _ = Z + Y := f_zero_add _
    by_cases hgz : g = polyZero
    · refine ⟨f, polyOne, polyZero, polyOne, polyZero, df, 0, 0, 0, 0,
        hf, fun k hk => by simp [polyOne, show k ≠ 0 by omega], fun _ _ => rfl,
        fun k hk => by simp [polyOne, show k ≠ 0 by omega], fun _ _ => rfl, ?_, ?_, ?_⟩
      · rw [polyMul_one_right]
      · rw [hgz, polyMul_zero_right]
      · funext k; unfold polyAdd; rw [polyMul_one_left, polyMul_zero_left]; exact f_add_zero _
    · by_cases hfz : f = polyZero
      · refine ⟨g, polyZero, polyOne, polyZero, polyOne, dg, 0, 0, 0, 0,
          hg, fun _ _ => rfl, fun k hk => by simp [polyOne, show k ≠ 0 by omega],
          fun _ _ => rfl, fun k hk => by simp [polyOne, show k ≠ 0 by omega], ?_, ?_, ?_⟩
        · rw [hfz, polyMul_zero_right]
        · rw [polyMul_one_right]
        · funext k; unfold polyAdd; rw [polyMul_zero_left, polyMul_one_left]; exact f_zero_add _
      · have hfnz : ∃ k, f k ≠ 0 := Classical.byContradiction (fun hn => hfz (funext (fun k =>
          Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
        have hgnz : ∃ k, g k ≠ 0 := Classical.byContradiction (fun hn => hgz (funext (fun k =>
          Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
        obtain ⟨mf, hmf_le, hfm, hbf⟩ := exists_exact_deg hf hfnz
        obtain ⟨mg, hmg_le, hgm, hbg⟩ := exists_exact_deg hg hgnz
        by_cases hcmp : mg ≤ mf
        · exact step f g mf mg hbf hbg hgz hgm hcmp (by omega)
        · obtain ⟨h, v, u, b, a, dh, dv, du, db, da, hbh, hbv, hbu, hbb, hba, hgeq, hfeq, hbez⟩ :=
            step g f mg mf hbg hbf hfz hfm (by omega) (by omega)
          refine ⟨h, u, v, a, b, dh, du, dv, da, db, hbh, hbu, hbv, hba, hbb, hfeq, hgeq, ?_⟩
          funext k; unfold polyAdd; rw [f_add_comm]; exact congrFun hbez k

/-- Homogeneous polynomials of degree `d : Int` in two variables over `K`,
    represented by coefficients of `x^{d - k} y^k` for `0 ≤ k ≤ d` (and `0` if `d < 0`). -/
structure HPoly (K : Type) [Field K] (d : Int) where
  coeff : Nat → K
  support : ∀ k : Nat, (d < 0 ∨ d.toNat < k) → coeff k = 0

theorem HPoly.ext {d : Int} {p q : HPoly K d} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  simp only [HPoly.mk.injEq]
  exact funext h

def HPoly.zero {d : Int} : HPoly K d :=
  ⟨polyZero, fun _ _ => rfl⟩

def HPoly.add {d : Int} (p q : HPoly K d) : HPoly K d :=
  ⟨polyAdd p.coeff q.coeff, fun k hk => by
    unfold polyAdd; rw [p.support k hk, q.support k hk, f_zero_add]⟩

def HPoly.smul {d : Int} (c : K) (p : HPoly K d) : HPoly K d :=
  ⟨polySmul c p.coeff, fun k hk => by
    unfold polySmul; rw [p.support k hk, f_mul_zero]⟩

def HPoly.sumFin {n : Nat} {d : Int} (f : Fin n → HPoly K d) : HPoly K d :=
  ⟨fun k => Question62.sumFin (fun i => (f i).coeff k), fun k hk =>
    sumFin_eq_zero_of_all (fun i => (f i).support k hk)⟩

theorem HPoly.hasDegBound {d : Int} (_hd : 0 ≤ d) (p : HPoly K d) :
    HasDegBound p.coeff d.toNat :=
  fun k hk => p.support k (Or.inr hk)

theorem HPoly.eq_zero_of_neg {d : Int} (hd : d < 0) (p : HPoly K d) : p = HPoly.zero :=
  HPoly.ext (fun k => p.support k (Or.inl hd))

/-- Split vector bundle `⊕_{i=1}^n O(a_i)` of rank `n` on `P^1_K`. -/
abbrev Bundle (n : Nat) := Fin n → Int

def sumFinInt {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumFinInt (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

def Bundle.deg {n : Nat} (E : Bundle n) : Int := sumFinInt E

/-- Space of global sections `H^0(E) = ⊕_i H^0(O(a_i))`. -/
abbrev H0 (K : Type) [Field K] {n : Nat} (E : Bundle n) := (i : Fin n) → HPoly K (E i)

def H0.zero {n : Nat} {E : Bundle n} : H0 K E := fun _ => HPoly.zero

def H0.linComb {n k : Nat} {E : Bundle n} (b : Fin k → H0 K E) (c : Fin k → K) : H0 K E :=
  fun i => HPoly.sumFin (fun j => HPoly.smul (c j) (b j i))

def H0LinIndep {n k : Nat} {E : Bundle n} (b : Fin k → H0 K E) : Prop :=
  ∀ c : Fin k → K, (∀ i, H0.linComb b c i = HPoly.zero) → ∀ j, c j = 0

def InH0Span {n k : Nat} {E : Bundle n} (b : Fin k → H0 K E) (s : H0 K E) : Prop :=
  ∃ c : Fin k → K, ∀ i, s i = H0.linComb b c i

/-- A sheaf morphism `phi : F → E` between split bundles on `P^1_K` is an `n × m` matrix
    of homogeneous polynomials `phi i j ∈ H^0(O(E i - F j))`. -/
abbrev Morphism (K : Type) [Field K] {m n : Nat} (F : Bundle m) (E : Bundle n) :=
  (i : Fin n) → (j : Fin m) → HPoly K (E i - F j)

/-- Induced map on twisted global sections `H^0(F(d)) → H^0(E(d))`. -/
def Morphism.applyShift {m n : Nat} {F : Bundle m} {E : Bundle n}
    (phi : Morphism K F E) (d : Int)
    (s : (j : Fin m) → HPoly K (F j + d)) : (i : Fin n) → HPoly K (E i + d) :=
  fun i =>
    ⟨fun k => sumFin (fun j : Fin m => polyMul (phi i j).coeff (s j).coeff k),
     fun k hk => by
       apply sumFin_eq_zero_of_all
       intro j
       by_cases h1 : E i - F j < 0
       · have hz : (phi i j).coeff = polyZero := funext (fun t => (phi i j).support t (Or.inl h1))
         rw [hz, polyMul_zero_left]; rfl
       · by_cases h2 : F j + d < 0
         · have hz : (s j).coeff = polyZero := funext (fun t => (s j).support t (Or.inl h2))
           rw [hz, polyMul_zero_right]; rfl
         · cases hk with
           | inl hneg => omega
           | inr hgt =>
             have hb1 : HasDegBound (phi i j).coeff (E i - F j).toNat :=
               (phi i j).hasDegBound (by omega)
             have hb2 : HasDegBound (s j).coeff (F j + d).toNat :=
               (s j).hasDegBound (by omega)
             have hsum : (E i - F j).toNat + (F j + d).toNat < k := by omega
             exact hasDegBound_mul hb1 hb2 k hsum⟩

/-- Induced map on global sections `H^0(F) → H^0(E)`. -/
def Morphism.apply {m n : Nat} {F : Bundle m} {E : Bundle n}
    (phi : Morphism K F E) (s : H0 K F) : H0 K E :=
  fun i =>
    ⟨fun k => sumFin (fun j : Fin m => polyMul (phi i j).coeff (s j).coeff k),
     fun k hk => by
       apply sumFin_eq_zero_of_all
       intro j
       by_cases h1 : E i - F j < 0
       · have hz : (phi i j).coeff = polyZero := funext (fun t => (phi i j).support t (Or.inl h1))
         rw [hz, polyMul_zero_left]; rfl
       · by_cases h2 : F j < 0
         · have hz : (s j).coeff = polyZero := funext (fun t => (s j).support t (Or.inl h2))
           rw [hz, polyMul_zero_right]; rfl
         · cases hk with
           | inl hneg => omega
           | inr hgt =>
             have hb1 : HasDegBound (phi i j).coeff (E i - F j).toNat :=
               (phi i j).hasDegBound (by omega)
             have hb2 : HasDegBound (s j).coeff (F j).toNat :=
               (s j).hasDegBound (by omega)
             have hsum : (E i - F j).toNat + (F j).toNat < k := by omega
             exact hasDegBound_mul hb1 hb2 k hsum⟩

/-- A morphism `phi : F → E` is an injective sheaf morphism iff it is injective on `H^0(F(d))`
    for every twist `d : Int`. -/
def IsInjectiveMorphism {m n : Nat} {F : Bundle m} {E : Bundle n}
    (phi : Morphism K F E) : Prop :=
  ∀ (d : Int) (s : (j : Fin m) → HPoly K (F j + d)),
    (∀ i, phi.applyShift d s i = HPoly.zero) → (∀ j, s j = HPoly.zero)

/-- A coherent system `(E, V)` of type `(n, d, k)` on `P^1_K`. -/
structure CoherentSystem (K : Type) [Field K] (n d k : Nat) where
  E : Bundle n
  hdeg : Bundle.deg E = (d : Int)
  V : Fin k → H0 K E
  hV : H0LinIndep V

/-- `α`-stability for rational `α = p / q` (`q > 0`):
    every proper nonzero subsystem `(F, V1)` of `(E, V)` satisfies `μ_α(F, V1) < μ_α(E, V)`. -/
def IsAlphaStable {n d k : Nat} (CS : CoherentSystem K n d k) (p : Int) (q : Nat) : Prop :=
  ∀ (r : Nat), 1 ≤ r → r ≤ n →
  ∀ (F : Bundle r) (phi : Morphism K F CS.E), IsInjectiveMorphism phi →
  ∀ (k1 : Nat) (V1 : Fin k1 → H0 K F), H0LinIndep V1 →
  (∀ j : Fin k1, InH0Span CS.V (phi.apply (V1 j))) →
  (r < n ∨ Bundle.deg F < (d : Int) ∨ k1 < k) →
  (Bundle.deg F * (q : Int) + p * (k1 : Int)) * (n : Int) <
    ((d : Int) * (q : Int) + p * (k : Int)) * (r : Int)

/-- Non-emptiness of the moduli space `G(p/q; n, d, k)` on `P^1_K`. -/
def ModuliNonEmpty (K : Type) [Field K] (n d k : Nat) (p : Int) (q : Nat) : Prop :=
  ∃ CS : CoherentSystem K n d k, IsAlphaStable CS p q

end PolyAndBundles

/-! ## Section 4: Half A — Emptiness of G(α; 15, 20, 22) for α ≥ 10 -/

section HalfA
variable {K : Type} [Field K]

def sumFinNat {n : Nat} (g : Fin n → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumFinNat (fun i : Fin m => g i.castSucc) + g ⟨m, Nat.lt_succ_self m⟩

theorem sumFinInt_skip {n : Nat} (jp : Fin (n + 1)) (g : Fin (n + 1) → Int) :
    sumFinInt g = g jp + sumFinInt (fun j : Fin n => g (finSkip jp j)) := by
  induction n with
  | zero =>
    have hjp0 : jp = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hjp0]
    change (0 : Int) + g ⟨0, _⟩ = g ⟨0, _⟩ + (0 : Int)
    omega
  | succ k ih =>
    change sumFinInt (fun j : Fin (k + 1) => g j.castSucc) + g ⟨k + 1, _⟩ =
      g jp + (sumFinInt (fun j : Fin k => g (finSkip jp j.castSucc)) + g (finSkip jp ⟨k, _⟩))
    by_cases hlast : jp.val = k + 1
    · have heq : jp = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hlast
      rw [heq]
      have hs : ∀ j : Fin (k + 1), finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j = j.castSucc := by
        intro j; apply Fin.ext; simp [finSkip]
      have h1 : (fun j : Fin k => g (finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j.castSucc)) =
          (fun j : Fin k => g j.castSucc.castSucc) := funext (fun j => by rw [hs])
      have h2 : g (finSkip ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ⟨k, Nat.lt_succ_self k⟩) =
          g ⟨k, by omega⟩ := by rw [hs]; rfl
      rw [h1, h2]
      change sumFinInt (fun j : Fin k => g j.castSucc.castSucc) + g ⟨k, by omega⟩ + g ⟨k + 1, _⟩ =
        g ⟨k + 1, _⟩ + (sumFinInt (fun j : Fin k => g j.castSucc.castSucc) + g ⟨k, by omega⟩)
      omega
    · have hjp_lt : jp.val < k + 1 := by omega
      let jp' : Fin (k + 1) := ⟨jp.val, hjp_lt⟩
      rw [ih jp' (fun j => g j.castSucc)]
      have hlast_skip : finSkip jp ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        apply Fin.ext
        have hnot : ¬ (k < jp.val) := by omega
        simp [finSkip, hnot]
      have hjp_eq : jp'.castSucc = jp := Fin.ext rfl
      have hcongr : (fun j : Fin k => g (finSkip jp' j).castSucc) =
          (fun j : Fin k => g (finSkip jp j.castSucc)) := by
        funext j; congr 1; apply Fin.ext
        by_cases hj : j.val < jp.val
        · simp [finSkip, jp', hj]
        · simp [finSkip, jp', hj]
      rw [hjp_eq, hlast_skip, hcongr]
      omega

theorem sumFinNat_of_int_pos {n : Nat} (E : Fin n → Int) (hpos : ∀ i, 1 ≤ E i) :
    (sumFinNat (fun i => (E i).toNat) : Int) = sumFinInt E := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change ((sumFinNat (fun i : Fin m => (E i.castSucc).toNat) + (E ⟨m, _⟩).toNat : Nat) : Int) =
      sumFinInt (fun i : Fin m => E i.castSucc) + E ⟨m, _⟩
    have ihm := ih (fun i => E i.castSucc) (fun i => hpos i.castSucc)
    have hlast := hpos ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFinNat_add_one {n : Nat} (g : Fin n → Nat) :
    sumFinNat (fun i => g i + 1) = sumFinNat g + n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change sumFinNat (fun i : Fin m => g i.castSucc + 1) + (g ⟨m, _⟩ + 1) =
      (sumFinNat (fun i : Fin m => g i.castSucc) + g ⟨m, _⟩) + (m + 1)
    rw [ih (fun i => g i.castSucc)]
    omega

/-- Bijection between `Σ i : Fin n, Fin (g i)` and `Fin (sumFinNat g)`. -/
def flatIdx {n : Nat} (g : Fin n → Nat) (i : Fin n) (m : Fin (g i)) : Fin (sumFinNat g) :=
  match n with
  | 0 => Fin.elim0 i
  | k + 1 =>
    if h : i.val < k then
      let sub := flatIdx (fun r : Fin k => g r.castSucc) ⟨i.val, h⟩ ⟨m.val, m.isLt⟩
      ⟨sub.val, by change sub.val < sumFinNat (fun r : Fin k => g r.castSucc) + g ⟨k, _⟩; omega⟩
    else
      ⟨sumFinNat (fun r : Fin k => g r.castSucc) + m.val, by
        have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        have hm : m.val < g ⟨k, Nat.lt_succ_self k⟩ := hi ▸ m.isLt
        change sumFinNat (fun r : Fin k => g r.castSucc) + m.val <
          sumFinNat (fun r : Fin k => g r.castSucc) + g ⟨k, _⟩
        omega⟩

def unflatIdx {n : Nat} (g : Fin n → Nat) (idx : Fin (sumFinNat g)) :
    (i : Fin n) × Fin (g i) :=
  match n with
  | 0 => False.elim (by exact Nat.not_lt_zero idx.val idx.isLt)
  | k + 1 =>
    let s := sumFinNat (fun r : Fin k => g r.castSucc)
    if h : idx.val < s then
      let ⟨i, m⟩ := unflatIdx (fun r : Fin k => g r.castSucc) ⟨idx.val, h⟩
      ⟨i.castSucc, m⟩
    else
      ⟨⟨k, Nat.lt_succ_self k⟩, ⟨idx.val - s, by
        have hlt : idx.val < s + g ⟨k, Nat.lt_succ_self k⟩ := idx.isLt
        omega⟩⟩

theorem unflat_flat {n : Nat} (g : Fin n → Nat) (i : Fin n) (m : Fin (g i)) :
    unflatIdx g (flatIdx g i m) = ⟨i, m⟩ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    by_cases h : i.val < k
    · have hsub := (flatIdx (fun r : Fin k => g r.castSucc) ⟨i.val, h⟩ ⟨m.val, m.isLt⟩).isLt
      have h1 : flatIdx g i m =
          ⟨(flatIdx (fun r : Fin k => g r.castSucc) ⟨i.val, h⟩ ⟨m.val, m.isLt⟩).val,
           by change _ < sumFinNat (fun r : Fin k => g r.castSucc) + g ⟨k, _⟩; omega⟩ := by
        simp [flatIdx, h]
      rw [h1]
      simp only [unflatIdx, hsub, ↓reduceDIte]
      rw [ih (fun r : Fin k => g r.castSucc) ⟨i.val, h⟩ ⟨m.val, m.isLt⟩]
      rfl
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      subst hi
      have hnotk : ¬ (k < k) := Nat.lt_irrefl k
      have h1 : flatIdx g ⟨k, Nat.lt_succ_self k⟩ m =
          ⟨sumFinNat (fun r : Fin k => g r.castSucc) + m.val, by
            change _ < sumFinNat (fun r : Fin k => g r.castSucc) + g ⟨k, _⟩
            have := m.isLt; omega⟩ := by
        simp [flatIdx, hnotk]
      rw [h1]
      have hnot : ¬ (sumFinNat (fun r : Fin k => g r.castSucc) + m.val <
          sumFinNat (fun r : Fin k => g r.castSucc)) := by omega
      simp only [unflatIdx, hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega

theorem flat_unflat {n : Nat} (g : Fin n → Nat) (idx : Fin (sumFinNat g)) :
    flatIdx g (unflatIdx g idx).1 (unflatIdx g idx).2 = idx := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero idx.val idx.isLt)
  | succ k ih =>
    by_cases h : idx.val < sumFinNat (fun r : Fin k => g r.castSucc)
    · have hu : unflatIdx g idx =
          let p := unflatIdx (fun r : Fin k => g r.castSucc) ⟨idx.val, h⟩
          ⟨p.1.castSucc, p.2⟩ := by simp [unflatIdx, h]
      rw [hu]
      dsimp only
      have hlt : (unflatIdx (fun r : Fin k => g r.castSucc) ⟨idx.val, h⟩).1.castSucc.val < k :=
        (unflatIdx (fun r : Fin k => g r.castSucc) ⟨idx.val, h⟩).1.isLt
      simp only [flatIdx, hlt, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      exact congrArg Fin.val (ih (fun r : Fin k => g r.castSucc) ⟨idx.val, h⟩)
    · have hu : unflatIdx g idx =
          ⟨⟨k, Nat.lt_succ_self k⟩, ⟨idx.val - sumFinNat (fun r : Fin k => g r.castSucc), by
            have hlt : idx.val < sumFinNat (fun r : Fin k => g r.castSucc) + g ⟨k, Nat.lt_succ_self k⟩ := idx.isLt
            omega⟩⟩ := by simp [unflatIdx, h]
      rw [hu]
      dsimp only
      have hnotk : ¬ (k < k) := Nat.lt_irrefl k
      simp only [flatIdx, hnotk, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

/-- Any nonzero morphism from a line bundle `O(b)` to `E` is an injective sheaf morphism. -/
theorem isInjectiveMorphism_rank1 {n : Nat} {E : Bundle n} {b : Int}
    (phi : Morphism K (fun _ : Fin 1 => b) E)
    (hnz : ∃ (i : Fin n) (k : Nat), (phi i ⟨0, Nat.zero_lt_succ 0⟩).coeff k ≠ 0) :
    IsInjectiveMorphism phi := by
  intro d s hs j
  have hj0 : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
  rw [hj0]
  obtain ⟨i0, k0, hk0⟩ := hnz
  have hi0 := hs i0
  have hmul0 : polyMul (phi i0 ⟨0, Nat.zero_lt_succ 0⟩).coeff (s ⟨0, Nat.zero_lt_succ 0⟩).coeff = polyZero := by
    funext k
    have hk := congrArg (fun p => p.coeff k) hi0
    dsimp [Morphism.applyShift, HPoly.zero, polyZero] at hk
    change (0 : K) + polyMul (phi i0 ⟨0, Nat.zero_lt_succ 0⟩).coeff (s ⟨0, Nat.zero_lt_succ 0⟩).coeff k = 0 at hk
    rw [f_zero_add] at hk
    exact hk
  by_cases hd : b + d < 0
  · exact (s ⟨0, Nat.zero_lt_succ 0⟩).eq_zero_of_neg hd
  · have hphi_nonneg : 0 ≤ E i0 - b := by
      by_cases hneg : E i0 - b < 0
      · exact absurd ((phi i0 ⟨0, Nat.zero_lt_succ 0⟩).support k0 (Or.inl hneg)) hk0
      · omega
    have hb1 : HasDegBound (phi i0 ⟨0, Nat.zero_lt_succ 0⟩).coeff (E i0 - b).toNat :=
      (phi i0 ⟨0, Nat.zero_lt_succ 0⟩).hasDegBound hphi_nonneg
    have hb2 : HasDegBound (s ⟨0, Nat.zero_lt_succ 0⟩).coeff (b + d).toNat :=
      (s ⟨0, Nat.zero_lt_succ 0⟩).hasDegBound (by dsimp; omega)
    cases polyMul_eq_zero_of_bound hb1 hb2 hmul0 with
    | inl hp0 => exact absurd (congrFun hp0 k0) hk0
    | inr hs0 => exact HPoly.ext (fun k => congrFun hs0 k)

/-- If two linearly independent sections `v1, v2 : H0 K E` satisfy a nontrivial polynomial relation
    `r1 * v1 + r2 * v2 = 0`, then there exists a line bundle `O(m)` (`m ≥ 1`), an injective morphism
    `g : O(m) → E`, and two linearly independent sections `u1, u2 ∈ H0(O(m))` mapping to `v1, v2`. -/
theorem exists_rank1_from_poly_rel {n : Nat} {E : Bundle n} (hpos : ∀ i, 0 ≤ E i)
    (v1 v2 : H0 K E)
    (hindep : ∀ c1 c2 : K, (∀ i k, c1 * (v1 i).coeff k + c2 * (v2 i).coeff k = 0) → c1 = 0 ∧ c2 = 0)
    (d : Nat) (r1 r2 : Nat → K) (hr1 : HasDegBound r1 d) (hr2 : HasDegBound r2 d)
    (hr_nz : r1 ≠ polyZero ∨ r2 ≠ polyZero)
    (hrel : ∀ i, polyAdd (polyMul r1 (v1 i).coeff) (polyMul r2 (v2 i).coeff) = polyZero) :
    ∃ (m : Int), 1 ≤ m ∧
      ∃ (g : Morphism K (fun _ : Fin 1 => m) E), IsInjectiveMorphism g ∧
        ∃ (u1 u2 : H0 K (fun _ : Fin 1 => m)),
          (∀ i, g.apply u1 i = v1 i) ∧ (∀ i, g.apply u2 i = v2 i) := by
  obtain ⟨h, u1', u2', a, b, dh, du1', du2', da, db, hbh, hbu1', hbu2', hba, hbb, hr1eq, hr2eq, hbez⟩ :=
    poly_bezout (d + d) r1 r2 d d hr1 hr2 hr_nz (Nat.le_refl _)
  -- Note h != 0 since r1 != 0 or r2 != 0
  have hhnz : h ≠ polyZero := by
    intro hh0
    rw [hh0, polyMul_zero_left] at hr1eq hr2eq
    cases hr_nz with
    | inl h1 => exact h1 hr1eq
    | inr h2 => exact h2 hr2eq
  -- Cancel h from h * (u1' * v1_i + u2' * v2_i) = 0
  have hrel' : ∀ i, polyAdd (polyMul u1' (v1 i).coeff) (polyMul u2' (v2 i).coeff) = polyZero := by
    intro i
    have hi := hrel i
    rw [hr1eq, hr2eq, polyMul_assoc, polyMul_assoc, ← polyMul_add_left] at hi
    have hbv1 : HasDegBound (v1 i).coeff (E i).toNat := (v1 i).hasDegBound (hpos i)
    have hbv2 : HasDegBound (v2 i).coeff (E i).toNat := (v2 i).hasDegBound (hpos i)
    have hsum_b : HasDegBound (polyAdd (polyMul u1' (v1 i).coeff) (polyMul u2' (v2 i).coeff))
        (max (du1' + (E i).toNat) (du2' + (E i).toNat)) := fun k hk => by
      unfold polyAdd
      rw [hasDegBound_mul hbu1' hbv1 k (by omega), hasDegBound_mul hbu2' hbv2 k (by omega), f_zero_add]
    cases polyMul_eq_zero_of_bound hbh hsum_b hi with
    | inl hh0 => exact absurd hh0 hhnz
    | inr hz => exact hz
  -- Exact degrees of u1' and u2' (at least one is nonzero since a*u1' + b*u2' = 1)
  have hu_nz : u1' ≠ polyZero ∨ u2' ≠ polyZero := by
    by_cases h1 : u1' = polyZero
    · by_cases h2 : u2' = polyZero
      · rw [h1, h2, polyMul_zero_right, polyMul_zero_right] at hbez
        have h01 := congrFun hbez 0
        unfold polyAdd polyZero polyOne at h01
        rw [f_zero_add] at h01
        simp only [↓reduceIte] at h01
        exact absurd h01 Field.zero_ne_one
      · exact Or.inr h2
    · exact Or.inl h1
  -- Find m = max exact deg of u1', u2'
  have hex_m : ∃ m : Nat, HasDegBound u1' m ∧ HasDegBound u2' m ∧ (u1' m ≠ 0 ∨ u2' m ≠ 0) := by
    by_cases h1 : u1' = polyZero
    · have h2 : u2' ≠ polyZero := by cases hu_nz with | inl hc => exact absurd h1 hc | inr h2 => exact h2
      have h2ex : ∃ k, u2' k ≠ 0 := Classical.byContradiction (fun hn => h2 (funext (fun k =>
        Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
      obtain ⟨m2, _, hm2nz, hbm2⟩ := exists_exact_deg hbu2' h2ex
      exact ⟨m2, fun k _ => by rw [h1]; rfl, hbm2, Or.inr hm2nz⟩
    · by_cases h2 : u2' = polyZero
      · have h1ex : ∃ k, u1' k ≠ 0 := Classical.byContradiction (fun hn => h1 (funext (fun k =>
          Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
        obtain ⟨m1, _, hm1nz, hbm1⟩ := exists_exact_deg hbu1' h1ex
        exact ⟨m1, hbm1, fun k _ => by rw [h2]; rfl, Or.inl hm1nz⟩
      · have h1ex : ∃ k, u1' k ≠ 0 := Classical.byContradiction (fun hn => h1 (funext (fun k =>
          Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
        have h2ex : ∃ k, u2' k ≠ 0 := Classical.byContradiction (fun hn => h2 (funext (fun k =>
          Classical.byContradiction (fun hk => hn ⟨k, hk⟩))))
        obtain ⟨m1, _, hm1nz, hbm1⟩ := exists_exact_deg hbu1' h1ex
        obtain ⟨m2, _, hm2nz, hbm2⟩ := exists_exact_deg hbu2' h2ex
        by_cases hcmp : m1 ≤ m2
        · exact ⟨m2, fun k hk => hbm1 k (by omega), hbm2, Or.inr hm2nz⟩
        · exact ⟨m1, hbm1, fun k hk => hbm2 k (by omega), Or.inl hm1nz⟩
  obtain ⟨m, hbm1, hbm2, hm_top⟩ := hex_m
  -- m >= 1 because if m = 0 then u1'(0)*v1 + u2'(0)*v2 = 0 contradicting hindep!
  have hm_pos : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0
      have hlin : ∀ i k, u1' 0 * (v1 i).coeff k + u2' 0 * (v2 i).coeff k = 0 := by
        intro i k
        have hi := congrFun (hrel' i) k
        unfold polyAdd polyMul at hi
        rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩] at hi
        · rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩] at hi
          · simp only [Nat.sub_zero] at hi; exact hi
          · intro j hj; rw [hbm2 j.val (by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega), f_zero_mul]
        · intro j hj; rw [hbm1 j.val (by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega), f_zero_mul]
      have ⟨hc1, hc2⟩ := hindep (u1' 0) (u2' 0) hlin
      cases hm_top with
      | inl h1 => exact absurd hc1 h1
      | inr h2 => exact absurd hc2 h2
    · omega
  -- Define g_i = b * v1_i - a * v2_i (so u2' * g_i = v1_i and (-u1') * g_i = v2_i!)
  let g_coeff : Fin n → Nat → K := fun i => polySub (polyMul b (v1 i).coeff) (polyMul a (v2 i).coeff)
  have hg_mul2 : ∀ i, polyMul (g_coeff i) u2' = (v1 i).coeff := by
    intro i
    dsimp [g_coeff]
    rw [polyMul_sub_right, polyMul_assoc, polyMul_assoc]
    -- u2' * v2_i = - (u1' * v1_i)
    have h2eq : polyMul (v2 i).coeff u2' = polyNeg (polyMul (v1 i).coeff u1') := by
      funext k
      have hk := congrFun (hrel' i) k
      unfold polyAdd polyZero at hk
      rw [polyMul_comm u1', polyMul_comm u2'] at hk
      exact (f_neg_eq_of_add_eq_zero hk).symm
    rw [h2eq, polyMul_neg_right]
    funext k
    unfold polySub polyNeg
    rw [f_sub_eq_add_neg, f_neg_neg, f_add_comm]
    have h1 : polyMul a (polyMul (v1 i).coeff u1') k + polyMul b (polyMul (v1 i).coeff u2') k =
        polyMul (polyAdd (polyMul a u1') (polyMul b u2')) (v1 i).coeff k := by
      rw [polyMul_add_right, polyMul_assoc, polyMul_assoc,
          polyMul_comm u1' (v1 i).coeff, polyMul_comm u2' (v1 i).coeff]
      rfl
    rw [h1, hbez, polyMul_one_left]
  have hg_mul1 : ∀ i, polyMul (g_coeff i) (polyNeg u1') = (v2 i).coeff := by
    intro i
    dsimp [g_coeff]
    rw [polyMul_sub_right, polyMul_assoc, polyMul_assoc, polyMul_neg_right, polyMul_neg_right]
    have h1eq : polyMul (v1 i).coeff u1' = polyNeg (polyMul (v2 i).coeff u2') := by
      funext k
      have hk := congrFun (hrel' i) k
      unfold polyAdd polyZero at hk
      rw [polyMul_comm u1', polyMul_comm u2'] at hk
      rw [f_add_comm] at hk
      exact (f_neg_eq_of_add_eq_zero hk).symm
    rw [h1eq, polyMul_neg_right, polyMul_neg_right, polyMul_neg_right]
    funext k
    unfold polySub polyNeg
    rw [f_sub_eq_add_neg, f_neg_neg, f_neg_neg]
    have h1 : polyMul b (polyMul (v2 i).coeff u2') k + polyMul a (polyMul (v2 i).coeff u1') k =
        polyMul (polyAdd (polyMul a u1') (polyMul b u2')) (v2 i).coeff k := by
      rw [f_add_comm, polyMul_add_right, polyMul_assoc, polyMul_assoc,
          polyMul_comm u1' (v2 i).coeff, polyMul_comm u2' (v2 i).coeff]
      rfl
    rw [h1, hbez, polyMul_one_left]
  -- Support of g_coeff i: lies in 0..(E i - m) (and 0 if E i < m)
  have hg_supp_clean : ∀ (i : Fin n) (k : Nat),
      (E i - (m : Int) < 0 ∨ (E i - (m : Int)).toNat < k) → g_coeff i k = 0 := by
    intro i k hk
    by_cases hgz : g_coeff i = polyZero
    · exact congrFun hgz k
    · have hgb : HasDegBound (g_coeff i) (max (db + (E i).toNat) (da + (E i).toNat)) := fun t ht => by
        dsimp [g_coeff]; unfold polySub
        rw [hasDegBound_mul hbb ((v1 i).hasDegBound (hpos i)) t (by omega),
            hasDegBound_mul hba ((v2 i).hasDegBound (hpos i)) t (by omega), f_sub_self]
      have hgnz : ∃ t, g_coeff i t ≠ 0 := Classical.byContradiction (fun hn => hgz (funext (fun t =>
        Classical.byContradiction (fun ht => hn ⟨t, ht⟩))))
      obtain ⟨mg, _, hgm, hbmg⟩ := exists_exact_deg hgb hgnz
      have hdeg_le : mg + m ≤ (E i).toNat := by
        cases hm_top with
        | inl hu1m =>
          have hnegb : HasDegBound (polyNeg u1') m := fun t ht => by
            unfold polyNeg; rw [hbm1 t ht, f_neg_zero]
          have hlead := polyMul_lead hbmg hnegb
          rw [hg_mul1 i] at hlead
          by_cases hle : mg + m ≤ (E i).toNat
          · exact hle
          · have hz := (v2 i).hasDegBound (hpos i) (mg + m) (by omega)
            rw [hz] at hlead
            cases f_mul_eq_zero hlead.symm with
            | inl hc => exact absurd hc hgm
            | inr hc =>
              have hneg0 : u1' m = 0 := by
                have h2 := congrArg Neg.neg hc
                dsimp [polyNeg] at h2
                rw [f_neg_neg, f_neg_zero] at h2
                exact h2
              exact absurd hneg0 hu1m
        | inr hu2m =>
          have hlead := polyMul_lead hbmg hbm2
          rw [hg_mul2 i] at hlead
          by_cases hle : mg + m ≤ (E i).toNat
          · exact hle
          · have hz := (v1 i).hasDegBound (hpos i) (mg + m) (by omega)
            rw [hz] at hlead
            cases f_mul_eq_zero hlead.symm with
            | inl hc => exact absurd hc hgm
            | inr hc => exact absurd hc hu2m
      cases hk with
      | inl hneg => exfalso; have := hpos i; omega
      | inr hgt => exact hbmg k (by have := hpos i; omega)
  let g : Morphism K (fun _ : Fin 1 => (m : Int)) E :=
    fun i _ => ⟨g_coeff i, hg_supp_clean i⟩
  have hg_nz : ∃ (i : Fin n) (k : Nat), (g i ⟨0, Nat.zero_lt_succ 0⟩).coeff k ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    have hv10 : ∀ i k, (1 : K) * (v1 i).coeff k + (0 : K) * (v2 i).coeff k = 0 := by
      intro i k
      rw [f_one_mul, f_zero_mul, f_add_zero, ← hg_mul2 i]
      have hgi0 : g_coeff i = polyZero := funext (fun t =>
        Classical.byContradiction (fun ht => hno ⟨i, t, ht⟩))
      rw [hgi0, polyMul_zero_left]; rfl
    have ⟨h10, _⟩ := hindep 1 0 hv10
    exact f_one_ne_zero h10
  let u1 : H0 K (fun _ : Fin 1 => (m : Int)) :=
    fun _ => ⟨u2', fun k hk => by
      dsimp at hk
      cases hk with
      | inl hneg => omega
      | inr hgt => exact hbm2 k (by omega)⟩
  let u2 : H0 K (fun _ : Fin 1 => (m : Int)) :=
    fun _ => ⟨polyNeg u1', fun k hk => by
      dsimp at hk
      cases hk with
      | inl hneg => omega
      | inr hgt => unfold polyNeg; rw [hbm1 k (by omega), f_neg_zero]⟩
  refine ⟨(m : Int), by omega, g, isInjectiveMorphism_rank1 g hg_nz, u1, u2, ?_, ?_⟩
  · intro i
    apply HPoly.ext; intro k
    change (0 : K) + polyMul (g_coeff i) u2' k = (v1 i).coeff k
    rw [f_zero_add, hg_mul2 i]
  · intro i
    apply HPoly.ext; intro k
    change (0 : K) + polyMul (g_coeff i) (polyNeg u1') k = (v2 i).coeff k
    rw [f_zero_add, hg_mul1 i]

/-- Polynomial `x` of degree 1 (`coeff 0 = 1`, else `0`). -/
def hpolyX : HPoly K 1 :=
  ⟨fun k => if k = 0 then 1 else 0, fun k hk => by
    cases hk with
    | inl h => omega
    | inr h =>
      have hne : k ≠ 0 := by omega
      simp [hne]⟩

/-- Polynomial `y` of degree 1 (`coeff 1 = 1`, else `0`). -/
def hpolyY : HPoly K 1 :=
  ⟨fun k => if k = 1 then 1 else 0, fun k hk => by
    cases hk with
    | inl h => omega
    | inr h =>
      have hne : k ≠ 1 := by omega
      simp [hne]⟩

/-- Polynomial `-y` of degree 1 (`coeff 1 = -1`, else `0`). -/
def hpolyNegY : HPoly K 1 :=
  ⟨fun k => if k = 1 then -1 else 0, fun k hk => by
    cases hk with
    | inl h => omega
    | inr h =>
      have hne : k ≠ 1 := by omega
      simp [hne]⟩

theorem polyMul_x (f : Nat → K) (k : Nat) :
    polyMul hpolyX.coeff f k = f k := by
  unfold polyMul hpolyX
  rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩]
  · simp [f_one_mul]
  · intro j hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hne, f_zero_mul]

theorem polyMul_y (f : Nat → K) (k : Nat) :
    polyMul hpolyY.coeff f k = if k = 0 then 0 else f (k - 1) := by
  unfold polyMul hpolyY
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    exact sumFin_eq_zero_of_all (fun j => by
      simp [f_zero_mul])
  · simp only [hk0, ↓reduceIte]
    rw [sumFin_single ⟨1, by omega⟩]
    · simp [f_one_mul]
    · intro j hj
      have hne : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp [hne, f_zero_mul]

/-- Half A: For all rational `α = p / q ≥ 10` (`q > 0`), there is NO `α`-stable coherent system
    of type `(15, 20, 22)` on `P^1_K`. -/
theorem moduli_empty_large_alpha (p : Int) (q : Nat) (hq : q > 0) (hp : p ≥ 10 * (q : Int)) :
    ¬ ModuliNonEmpty K 15 20 22 p q := by
  rintro ⟨CS, hstable⟩
  -- Case 0: some summand E i0 <= 0
  by_cases hneg_summand : ∃ i0 : Fin 15, CS.E i0 ≤ 0
  · obtain ⟨i0, hi0⟩ := hneg_summand
    let F : Bundle 14 := fun j => CS.E (finSkip i0 j)
    have hFdeg : Bundle.deg F ≥ 20 := by
      have hsplit := sumFinInt_skip i0 CS.E
      have hEdeg : sumFinInt CS.E = 20 := CS.hdeg
      change sumFinInt (fun j => CS.E (finSkip i0 j)) ≥ 20
      omega
    -- Coordinate inclusion phi : F -> CS.E
    let phi : Morphism K F CS.E := fun i j =>
      if h : i = finSkip i0 j then
        ⟨polyOne, fun k hk => by
          have heq : CS.E i - F j = 0 := by rw [h]; dsimp [F]; omega
          cases hk with
          | inl hlt => omega
          | inr hgt =>
            have hne : k ≠ 0 := by omega
            simp [polyOne, hne]⟩
      else HPoly.zero
    have hphi_inj : IsInjectiveMorphism phi := by
      intro d s hs j
      have h1 := hs (finSkip i0 j)
      apply HPoly.ext; intro k
      have hk := congrArg (fun p => p.coeff k) h1
      dsimp [Morphism.applyShift, HPoly.zero, polyZero] at hk
      rw [sumFin_single j] at hk
      · simp only [phi, ↓reduceDIte, polyMul_one_left] at hk
        exact hk
      · intro j' hj'
        have hne : finSkip i0 j ≠ finSkip i0 j' := by
          intro heq
          apply hj'
          apply Fin.ext
          have hv := congrArg Fin.val heq
          dsimp [finSkip] at hv
          by_cases h1 : j.val < i0.val <;> by_cases h2 : j'.val < i0.val <;> simp [h1, h2] at hv <;> omega
        simp [phi, hne, HPoly.zero, polyMul_zero_left, polyZero]
    -- Helper: any section s of CS.E with s i0 = 0 pulls back to H0 K F
    let pull : H0 K CS.E → H0 K F := fun s j => s (finSkip i0 j)
    have hphi_pull : ∀ s : H0 K CS.E, (s i0 = HPoly.zero) → ∀ i, phi.apply (pull s) i = s i := by
      intro s hs0 i
      by_cases hi : i = i0
      · rw [hi, hs0]
        apply HPoly.ext; intro k
        dsimp [Morphism.apply, HPoly.zero]
        apply sumFin_eq_zero_of_all
        intro j
        have hne : i0 ≠ finSkip i0 j := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [finSkip] at hv
          by_cases h1 : j.val < i0.val <;> simp [h1] at hv <;> omega
        simp [phi, hne, HPoly.zero, polyMul_zero_left, polyZero]
      · have hexj : ∃ j : Fin 14, finSkip i0 j = i := by
          by_cases hlt : i.val < i0.val
          · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
            simp [finSkip, hlt]
          · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
            have hnot : ¬ (i.val - 1 < i0.val) := by omega
            simp [finSkip, hnot]; omega
        obtain ⟨j, rfl⟩ := hexj
        apply HPoly.ext; intro k
        dsimp [Morphism.apply]
        rw [sumFin_single j]
        · simp only [phi, ↓reduceDIte, polyMul_one_left]; rfl
        · intro j' hj'
          have hne : finSkip i0 j ≠ finSkip i0 j' := by
            intro heq; apply hj'; apply Fin.ext
            have hv := congrArg Fin.val heq
            dsimp [finSkip] at hv
            by_cases h1 : j.val < i0.val <;> by_cases h2 : j'.val < i0.val <;> simp [h1, h2] at hv <;> omega
          simp [phi, hne, HPoly.zero, polyMul_zero_left, polyZero]
    -- Build 21 linearly independent sections in H0 K F mapping into CS.V
    have hex21 : ∃ V1 : Fin 21 → H0 K F, H0LinIndep V1 ∧ ∀ r : Fin 21, InH0Span CS.V (phi.apply (V1 r)) := by
      by_cases hall0 : ∀ j : Fin 22, (CS.V j i0).coeff 0 = 0
      · let V1 : Fin 21 → H0 K F := fun r => pull (CS.V r.castSucc)
        have hzero_i0 : ∀ j : Fin 22, CS.V j i0 = HPoly.zero := by
          intro j; apply HPoly.ext; intro k
          by_cases hk : k = 0
          · rw [hk]; exact hall0 j
          · exact (CS.V j i0).support k (by by_cases hlt : CS.E i0 < 0; exact Or.inl hlt; exact Or.inr (by omega))
        refine ⟨V1, ?_, ?_⟩
        · intro c hc r
          let c' : Fin 22 → K := fun j => if h : j.val < 21 then c ⟨j.val, h⟩ else 0
          have hc' : ∀ i, H0.linComb CS.V c' i = HPoly.zero := by
            intro i
            by_cases hi : i = i0
            · rw [hi]; apply HPoly.ext; intro k
              dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, HPoly.zero]
              exact sumFin_eq_zero_of_all (fun j => by rw [hzero_i0 j]; exact f_mul_zero _)
            · have hexj : ∃ j : Fin 14, finSkip i0 j = i := by
                by_cases hlt : i.val < i0.val
                · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩; simp [finSkip, hlt]
                · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
                  have hnot : ¬ (i.val - 1 < i0.val) := by omega
                  simp [finSkip, hnot]; omega
              obtain ⟨j, rfl⟩ := hexj
              apply HPoly.ext; intro k
              have hj := congrArg (fun p => p.coeff k) (hc j)
              dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, HPoly.zero, V1, pull] at hj ⊢
              change sumFin (fun t : Fin 21 => c' t.castSucc * (CS.V t.castSucc (finSkip i0 j)).coeff k) +
                c' ⟨21, Nat.lt_succ_self 21⟩ * (CS.V ⟨21, Nat.lt_succ_self 21⟩ (finSkip i0 j)).coeff k = 0
              have hlast : c' ⟨21, Nat.lt_succ_self 21⟩ = 0 := by
                dsimp [c']
                exact dite_eq_right (fun h => absurd h (Nat.lt_irrefl 21))
              rw [hlast, f_zero_mul, f_add_zero]
              have hcast : ∀ t : Fin 21, c' t.castSucc * (CS.V t.castSucc (finSkip i0 j)).coeff k =
                  c t * (CS.V t.castSucc (finSkip i0 j)).coeff k := by intro t; simp [c', t.isLt]
              rw [sumFin_congr hcast]; exact hj
          have h0 := CS.hV c' hc' r.castSucc
          simp [c', r.isLt] at h0; exact h0
        · intro r
          refine ⟨fun j => if j = r.castSucc then 1 else 0, fun i => ?_⟩
          rw [hphi_pull (CS.V r.castSucc) (hzero_i0 r.castSucc) i]
          apply HPoly.ext; intro k
          dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul]
          rw [sumFin_single r.castSucc]
          · simp [f_one_mul]
          · intro j hj; simp [hj, f_zero_mul]
      · -- Some j0 has (CS.V j0 i0).coeff 0 != 0
        have hexp : ∃ jp : Fin 22, (CS.V jp i0).coeff 0 ≠ 0 :=
          Classical.byContradiction (fun hn => hall0 (fun j =>
            Classical.byContradiction (fun hj => hn ⟨j, hj⟩)))
        obtain ⟨jp, hjp⟩ := hexp
        let invp : K := Field.inv ((CS.V jp i0).coeff 0)
        let coeffElim : Fin 21 → K := fun r => -((CS.V (finSkip jp r) i0).coeff 0 * invp)
        let secElim : Fin 21 → H0 K CS.E := fun r i =>
          HPoly.add (CS.V (finSkip jp r) i) (HPoly.smul (coeffElim r) (CS.V jp i))
        have hsec0 : ∀ r : Fin 21, secElim r i0 = HPoly.zero := by
          intro r; apply HPoly.ext; intro k
          by_cases hk : k = 0
          · rw [hk]
            dsimp [secElim, HPoly.add, HPoly.smul, polyAdd, polySmul, coeffElim, HPoly.zero, polyZero]
            rw [f_neg_mul, f_mul_assoc, f_inv_mul_cancel _ hjp, f_mul_one, f_add_right_neg]
          · dsimp [secElim, HPoly.add, HPoly.smul, polyAdd, polySmul, HPoly.zero, polyZero]
            have hsupp : CS.E i0 < 0 ∨ (CS.E i0).toNat < k := by
              by_cases hlt : CS.E i0 < 0; exact Or.inl hlt; exact Or.inr (by omega)
            rw [(CS.V (finSkip jp r) i0).support k hsupp, (CS.V jp i0).support k hsupp, f_mul_zero, f_zero_add]
        let V1 : Fin 21 → H0 K F := fun r => pull (secElim r)
        refine ⟨V1, ?_, ?_⟩
        · intro c hc r
          let c' : Fin 22 → K := fun j =>
            if hlt : j.val < jp.val then c ⟨j.val, by omega⟩
            else if hgt : jp.val < j.val then c ⟨j.val - 1, by omega⟩
            else sumFin (fun t : Fin 21 => c t * coeffElim t)
          have hc'_skip : ∀ t : Fin 21, c' (finSkip jp t) = c t := by
            intro t
            by_cases h1 : t.val < jp.val
            · have hs : finSkip jp t = ⟨t.val, by omega⟩ := by simp [finSkip, h1]
              rw [hs]; simp [c', h1]
            · have hs : finSkip jp t = ⟨t.val + 1, by omega⟩ := by simp [finSkip, h1]
              rw [hs]
              have h2 : ¬ (t.val + 1 < jp.val) := by omega
              have h3 : jp.val < t.val + 1 := by omega
              simp [c', h2, h3]
          have hc'_jp : c' jp = sumFin (fun t : Fin 21 => c t * coeffElim t) := by simp [c']
          have hc' : ∀ i, H0.linComb CS.V c' i = HPoly.zero := by
            intro i
            apply HPoly.ext; intro k
            dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, HPoly.zero, polyZero]
            rw [sumFin_skip jp, hc'_jp]
            have hsk : (fun t : Fin 21 => c' (finSkip jp t) * (CS.V (finSkip jp t) i).coeff k) =
                (fun t : Fin 21 => c t * (CS.V (finSkip jp t) i).coeff k) :=
              funext (fun t => by rw [hc'_skip])
            rw [hsk, ← sumFin_mul_right, f_add_comm, ← sumFin_add]
            have hcomb : ∀ t : Fin 21,
                c t * (CS.V (finSkip jp t) i).coeff k + c t * coeffElim t * (CS.V jp i).coeff k =
                c t * (secElim t i).coeff k := by
              intro t
              dsimp [secElim, HPoly.add, HPoly.smul, polyAdd, polySmul]
              rw [f_left_distrib, f_mul_assoc]
            rw [sumFin_congr hcomb]
            by_cases hi : i = i0
            · rw [hi]
              exact sumFin_eq_zero_of_all (fun t => by rw [hsec0 t]; exact f_mul_zero _)
            · have hexj : ∃ j : Fin 14, finSkip i0 j = i := by
                by_cases hlt : i.val < i0.val
                · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩; simp [finSkip, hlt]
                · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
                  have hnot : ¬ (i.val - 1 < i0.val) := by omega
                  simp [finSkip, hnot]; omega
              obtain ⟨j, rfl⟩ := hexj
              exact congrArg (fun p => p.coeff k) (hc j)
          have h0 := CS.hV c' hc' (finSkip jp r)
          rw [hc'_skip] at h0
          exact h0
        · intro r
          refine ⟨fun j => if j = finSkip jp r then 1 else if j = jp then coeffElim r else 0, fun i => ?_⟩
          rw [hphi_pull (secElim r) (hsec0 r) i]
          apply HPoly.ext; intro k
          dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, secElim, HPoly.add, polyAdd]
          rw [sumFin_skip jp]
          have hne_jp : jp ≠ finSkip jp r := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp [finSkip] at hv
            by_cases h1 : r.val < jp.val <;> simp [h1] at hv <;> omega
          simp only [hne_jp, ↓reduceIte]
          rw [sumFin_single r]
          · simp only [↓reduceIte, f_one_mul, f_add_comm]
          · intro t ht
            have hne1 : finSkip jp t ≠ finSkip jp r := by
              intro heq; apply ht; apply Fin.ext
              have hv := congrArg Fin.val heq
              dsimp [finSkip] at hv
              by_cases h1 : t.val < jp.val <;> by_cases h2 : r.val < jp.val <;> simp [h1, h2] at hv <;> omega
            have hne2 : finSkip jp t ≠ jp := fun heq => hne_jp (heq.symm.trans (by
              -- wait, just prove finSkip jp t != jp directly!
              exfalso
              have hv := congrArg Fin.val heq
              dsimp [finSkip] at hv
              by_cases h1 : t.val < jp.val <;> simp [h1] at hv <;> omega))
            simp [hne1, hne2, f_zero_mul]
    obtain ⟨V1, hV1_indep, hV1_span⟩ := hex21
    have hlt := hstable 14 (by omega) (by omega) F phi hphi_inj 21 V1 hV1_indep hV1_span (Or.inl (by omega))
    -- (F.deg * q + p * 21) * 15 < (20 * q + p * 22) * 14 contradicts F.deg >= 20, q > 0, p >= 10 * q!
    have hq_int : (q : Int) > 0 := by omega
    have hmul : (F.deg - 20) * (q : Int) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hmul
    omega
  -- Now every summand satisfies CS.E i >= 1!
  · have hpos : ∀ i : Fin 15, 1 ≤ CS.E i := fun i =>
      Classical.byContradiction (fun h => hneg_summand ⟨i, by omega⟩)
    let g_hom : Fin 15 → Nat := fun i => (CS.E i).toNat
    let g_sec : Fin 15 → Nat := fun i => (CS.E i).toNat + 1
    have hsum_hom : sumFinNat g_hom = 20 := by
      have h1 : (sumFinNat g_hom : Int) = sumFinInt CS.E := sumFinNat_of_int_pos CS.E hpos
      have h2 : sumFinInt CS.E = 20 := CS.hdeg
      omega
    have hsum_sec : sumFinNat g_sec = 35 := by
      have h1 : sumFinNat g_sec = sumFinNat g_hom + 15 := sumFinNat_add_one g_hom
      omega
    -- Bijection H0 K CS.E <-> Fin 35 -> K
    let encSec : H0 K CS.E → (Fin 35 → K) := fun s idx =>
      let p := unflatIdx g_sec ⟨idx.val, by omega⟩
      (s p.1).coeff p.2.val
    let idxSec (i : Fin 15) (m : Fin (g_sec i)) : Fin 35 :=
      ⟨(flatIdx g_sec i m).val, by have := (flatIdx g_sec i m).isLt; omega⟩
    have henc_at : ∀ (s : H0 K CS.E) (i : Fin 15) (m : Fin (g_sec i)),
        encSec s (idxSec i m) = (s i).coeff m.val := by
      intro s i m
      dsimp only [encSec, idxSec]
      have huf := unflat_flat g_sec i m
      have hcast : (⟨(flatIdx g_sec i m).val, by have := (flatIdx g_sec i m).isLt; omega⟩ : Fin (sumFinNat g_sec)) =
          flatIdx g_sec i m := Fin.ext rfl
      rw [hcast, huf]
    have henc_zero : ∀ s : H0 K CS.E, (encSec s = (fun _ => 0)) ↔ (∀ i, s i = HPoly.zero) := by
      intro s; constructor
      · intro h i; apply HPoly.ext; intro k
        by_cases hk : k < g_sec i
        · have h1 := congrFun h (idxSec i ⟨k, hk⟩)
          rw [henc_at] at h1; exact h1
        · exact (s i).support k (Or.inr (by dsimp [g_sec] at hk; omega))
      · intro h; funext idx; dsimp [encSec]; rw [h]; rfl
    have henc_linComb : ∀ (b : Fin 22 → H0 K CS.E) (c : Fin 22 → K),
        encSec (H0.linComb b c) = linComb (fun j => encSec (b j)) c := by
      intro b c; funext idx; rfl
    let V_vec : Fin 22 → Fin 35 → K := fun j => encSec (CS.V j)
    have hV_vec : LinIndep V_vec := by
      intro c hc j
      apply CS.hV c _ j
      rw [← henc_zero, henc_linComb]
      exact hc
    obtain ⟨Psi, hPsi⟩ := exists_annihilator V_vec hV_vec
    -- Psi : Fin 13 -> Fin 35 -> K, with InH0Span CS.V s <-> matVec Psi (encSec s) = 0
    have hPsi_span : ∀ s : H0 K CS.E, InH0Span CS.V s ↔ matVec Psi (encSec s) = (fun _ => 0) := by
      intro s
      rw [← hPsi (encSec s)]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [← henc_linComb]
        congr 1; funext i; exact hc i
      · rintro ⟨c, hc⟩
        refine ⟨c, fun i => ?_⟩
        rw [← henc_linComb] at hc
        apply HPoly.ext; intro k
        by_cases hk : k < g_sec i
        · have h1 := congrFun hc (idxSec i ⟨k, hk⟩)
          rw [henc_at, henc_at] at h1; exact h1
        · have hsupp : CS.E i < 0 ∨ (CS.E i).toNat < k := Or.inr (by dsimp [g_sec] at hk; omega)
          rw [(s i).support k hsupp, (H0.linComb CS.V c i).support k hsupp]
    -- Decode u : Fin 20 -> K to a morphism f : O(1) -> CS.E
    let decHom (u : Fin 20 → K) : Morphism K (fun _ : Fin 1 => (1 : Int)) CS.E :=
      fun i _ => ⟨fun k =>
        if hk : k < g_hom i then u ⟨(flatIdx g_hom i ⟨k, hk⟩).val, by have := (flatIdx g_hom i ⟨k, hk⟩).isLt; omega⟩
        else 0,
        fun k hk => by
          have hnot : ¬ (k < g_hom i) := by
            have := hpos i; dsimp [g_hom] at hk ⊢
            cases hk with
            | inl hlt => omega
            | inr hgt => omega
          simp [hnot]⟩
    -- Build T_tilde : Fin 26 -> Fin 20 -> K
    let idxX (j : Fin 20) : Fin 35 :=
      let p := unflatIdx g_hom ⟨j.val, by omega⟩
      idxSec p.1 ⟨p.2.val, by dsimp [g_sec, g_hom]; omega⟩
    let idxY (j : Fin 20) : Fin 35 :=
      let p := unflatIdx g_hom ⟨j.val, by omega⟩
      idxSec p.1 ⟨p.2.val + 1, by dsimp [g_sec, g_hom]; omega⟩
    let T_tilde : Fin 26 → Fin 20 → K := fun r j =>
      if h : r.val < 13 then Psi ⟨r.val, h⟩ (idxX j)
      else Psi ⟨r.val - 13, by omega⟩ (idxY j)
    -- Helper: injectivity of idxX and idxY
    have hflat_inj : ∀ {n : Nat} {g : Fin n → Nat} {i1 i2 : Fin n} {m1 : Fin (g i1)} {m2 : Fin (g i2)},
        (flatIdx g i1 m1).val = (flatIdx g i2 m2).val →
        i1 = i2 ∧ m1.val = m2.val := by
      intro n g i1 i2 m1 m2 hval
      have hfeq : flatIdx g i1 m1 = flatIdx g i2 m2 := Fin.ext hval
      have huf := congrArg (unflatIdx g) hfeq
      rw [unflat_flat, unflat_flat] at huf
      exact ⟨congrArg Sigma.fst huf, congrArg (fun x => x.2.val) huf⟩
    have hflat_hom_eq : ∀ (a1 a2 : Fin 15) (b1 : Fin (g_hom a1)) (b2 : Fin (g_hom a2)),
        a1 = a2 → b1.val = b2.val → (flatIdx g_hom a1 b1).val = (flatIdx g_hom a2 b2).val := by
      intro a1 a2 b1 b2 ha hb
      subst ha
      have hbeq : b1 = b2 := Fin.ext hb
      rw [hbeq]
    have hidxX_inj : ∀ j1 j2 : Fin 20, idxX j1 = idxX j2 → j1 = j2 := by
      intro j1 j2 heq
      have hval : (idxX j1).val = (idxX j2).val := congrArg Fin.val heq
      have ⟨h1, h2⟩ := hflat_inj hval
      have hflat_eq := hflat_hom_eq _ _ (unflatIdx g_hom ⟨j1.val, by omega⟩).2 (unflatIdx g_hom ⟨j2.val, by omega⟩).2 h1 h2
      rw [flat_unflat, flat_unflat] at hflat_eq
      exact Fin.ext hflat_eq
    have hidxY_inj : ∀ j1 j2 : Fin 20, idxY j1 = idxY j2 → j1 = j2 := by
      intro j1 j2 heq
      have hval : (idxY j1).val = (idxY j2).val := congrArg Fin.val heq
      have ⟨h1, h2⟩ := hflat_inj hval
      have h2' : (unflatIdx g_hom ⟨j1.val, by omega⟩).2.val = (unflatIdx g_hom ⟨j2.val, by omega⟩).2.val := by
        dsimp at h2; omega
      have hflat_eq := hflat_hom_eq _ _ (unflatIdx g_hom ⟨j1.val, by omega⟩).2 (unflatIdx g_hom ⟨j2.val, by omega⟩).2 h1 h2'
      rw [flat_unflat, flat_unflat] at hflat_eq
      exact Fin.ext hflat_eq
    have hflat_sec_eq : ∀ (a1 a2 : Fin 15) (b1 : Fin (g_sec a1)) (b2 : Fin (g_sec a2)),
        a1 = a2 → b1.val = b2.val → (flatIdx g_sec a1 b1).val = (flatIdx g_sec a2 b2).val := by
      intro a1 a2 b1 b2 ha hb
      subst ha
      have hbeq : b1 = b2 := Fin.ext hb
      rw [hbeq]
    -- Key identity: matVec T_tilde u computes Psi on f(x) (rows 0..12) and f(y) (rows 13..25)!
    have hT_x : ∀ (u : Fin 20 → K) (r : Fin 13),
        matVec T_tilde u ⟨r.val, by omega⟩ =
          matVec Psi (encSec ((decHom u).apply (fun _ => hpolyX))) r := by
      intro u r
      unfold matVec
      simp only [T_tilde, r.isLt, ↓reduceDIte]
      have hsec_x : ∀ (idx : Fin 35),
          encSec ((decHom u).apply (fun _ => hpolyX)) idx =
          let p := unflatIdx g_sec ⟨idx.val, by omega⟩
          if hm : p.2.val < g_hom p.1 then
            u ⟨(flatIdx g_hom p.1 ⟨p.2.val, hm⟩).val, by have := (flatIdx g_hom p.1 ⟨p.2.val, hm⟩).isLt; omega⟩
          else 0 := by
        intro idx
        dsimp only [encSec, Morphism.apply]
        change (0 : K) + polyMul (decHom u (unflatIdx g_sec ⟨idx.val, by omega⟩).1 ⟨0, Nat.zero_lt_succ 0⟩).coeff
          hpolyX.coeff (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val = _
        rw [f_zero_add, polyMul_comm, polyMul_x]
      have hrhs : ∀ idx : Fin 35,
          Psi r idx * encSec ((decHom u).apply (fun _ => hpolyX)) idx =
          sumFin (fun j : Fin 20 => if idx = idxX j then Psi r (idxX j) * u j else 0) := by
        intro idx
        rw [hsec_x idx]
        dsimp only
        by_cases hm : (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val < g_hom (unflatIdx g_sec ⟨idx.val, by omega⟩).1
        · simp only [hm, ↓reduceDIte]
          let p := unflatIdx g_sec ⟨idx.val, by omega⟩
          let j0 : Fin 20 := ⟨(flatIdx g_hom p.1 ⟨p.2.val, hm⟩).val,
            by have := (flatIdx g_hom p.1 ⟨p.2.val, hm⟩).isLt; omega⟩
          have hidx_eq : idx = idxX j0 := by
            have hj0_uf : unflatIdx g_hom ⟨j0.val, by omega⟩ = ⟨p.1, ⟨p.2.val, hm⟩⟩ := by
              have hcast : (⟨j0.val, by omega⟩ : Fin (sumFinNat g_hom)) = flatIdx g_hom p.1 ⟨p.2.val, hm⟩ := Fin.ext rfl
              rw [hcast, unflat_flat]
            apply Fin.ext
            dsimp only [idxX, idxSec]
            have h1 : (unflatIdx g_hom ⟨j0.val, by omega⟩).1 = p.1 := congrArg Sigma.fst hj0_uf
            have h2 : (unflatIdx g_hom ⟨j0.val, by omega⟩).2.val = p.2.val := congrArg (fun x => x.2.val) hj0_uf
            rw [hflat_sec_eq _ p.1 _ p.2 h1 h2]
            exact (congrArg Fin.val (flat_unflat g_sec ⟨idx.val, by omega⟩)).symm
          rw [sumFin_single j0]
          · simp only [hidx_eq, ↓reduceIte]; rfl
          · intro j hj
            have hne : idx ≠ idxX j := fun heq => hj (hidxX_inj j0 j (hidx_eq.symm.trans heq)).symm
            simp only [hne, ↓reduceIte]
        · simp only [hm, ↓reduceDIte, f_mul_zero]
          symm
          apply sumFin_eq_zero_of_all
          intro j
          have hne : idx ≠ idxX j := by
            intro heq
            have hv1 : idx.val = (idxX j).val := congrArg Fin.val heq
            have hv2 : (flatIdx g_sec (unflatIdx g_sec ⟨idx.val, by omega⟩).1
                (unflatIdx g_sec ⟨idx.val, by omega⟩).2).val = idx.val :=
              congrArg Fin.val (flat_unflat g_sec ⟨idx.val, by omega⟩)
            have hfv : (flatIdx g_sec (unflatIdx g_sec ⟨idx.val, by omega⟩).1
                (unflatIdx g_sec ⟨idx.val, by omega⟩).2).val =
                (flatIdx g_sec (unflatIdx g_hom ⟨j.val, by omega⟩).1
                  ⟨(unflatIdx g_hom ⟨j.val, by omega⟩).2.val, by dsimp [g_sec, g_hom]; omega⟩).val :=
              hv2.trans hv1
            have h12 := hflat_inj hfv
            have hlt : (unflatIdx g_hom ⟨j.val, by omega⟩).2.val < g_hom (unflatIdx g_hom ⟨j.val, by omega⟩).1 :=
              (unflatIdx g_hom ⟨j.val, by omega⟩).2.isLt
            have hlt' : (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val < g_hom (unflatIdx g_sec ⟨idx.val, by omega⟩).1 := by
              have h1 := congrArg g_hom h12.1
              have h2 := h12.2
              dsimp at h2
              omega
            exact hm hlt'
          simp only [hne, ↓reduceIte]
      rw [sumFin_congr hrhs, sumFin_comm]
      apply sumFin_congr
      intro j
      rw [sumFin_single (idxX j)]
      · simp
      · intro idx hne; simp [hne]
    have hT_y : ∀ (u : Fin 20 → K) (r : Fin 13),
        matVec T_tilde u ⟨r.val + 13, by omega⟩ =
          matVec Psi (encSec ((decHom u).apply (fun _ => hpolyY))) r := by
      intro u r
      unfold matVec
      have hnot : ¬ (r.val + 13 < 13) := by omega
      have hsub : r.val + 13 - 13 = r.val := by omega
      simp only [T_tilde, hnot, ↓reduceDIte]
      have hreq : (⟨r.val + 13 - 13, by omega⟩ : Fin 13) = r := Fin.ext hsub
      rw [hreq]
      have hsec_y : ∀ (idx : Fin 35),
          encSec ((decHom u).apply (fun _ => hpolyY)) idx =
          let p := unflatIdx g_sec ⟨idx.val, by omega⟩
          if hm : 0 < p.2.val then
            u ⟨(flatIdx g_hom p.1 ⟨p.2.val - 1, by have := p.2.isLt; dsimp [g_sec, g_hom] at *; omega⟩).val,
               by have := (flatIdx g_hom p.1 ⟨p.2.val - 1, by have := p.2.isLt; dsimp [g_sec, g_hom] at *; omega⟩).isLt; omega⟩
          else 0 := by
        intro idx
        dsimp only [encSec, Morphism.apply]
        change (0 : K) + polyMul (decHom u (unflatIdx g_sec ⟨idx.val, by omega⟩).1 ⟨0, Nat.zero_lt_succ 0⟩).coeff
          hpolyY.coeff (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val = _
        rw [f_zero_add, polyMul_comm, polyMul_y]
        by_cases h0 : (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val = 0
        · simp [h0]
        · have hpos0 : 0 < (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val := by omega
          have hlt0 : (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val - 1 < g_hom (unflatIdx g_sec ⟨idx.val, by omega⟩).1 := by
            have := (unflatIdx g_sec ⟨idx.val, by omega⟩).2.isLt; dsimp [g_sec, g_hom] at *; omega
          simp [h0, hpos0, decHom, hlt0]
      have hrhs : ∀ idx : Fin 35,
          Psi r idx * encSec ((decHom u).apply (fun _ => hpolyY)) idx =
          sumFin (fun j : Fin 20 => if idx = idxY j then Psi r (idxY j) * u j else 0) := by
        intro idx
        rw [hsec_y idx]
        dsimp only
        by_cases hm : 0 < (unflatIdx g_sec ⟨idx.val, by omega⟩).2.val
        · simp only [hm, ↓reduceDIte]
          let p := unflatIdx g_sec ⟨idx.val, by omega⟩
          have hpm_pos : 0 < p.2.val := hm
          have hpm : p.2.val - 1 < g_hom p.1 := by
            have hlt := p.2.isLt
            have hdef : g_sec p.1 = g_hom p.1 + 1 := rfl
            omega
          let j0 : Fin 20 := ⟨(flatIdx g_hom p.1 ⟨p.2.val - 1, hpm⟩).val,
            by have := (flatIdx g_hom p.1 ⟨p.2.val - 1, hpm⟩).isLt; omega⟩
          have hidx_eq : idx = idxY j0 := by
            have hj0_uf : unflatIdx g_hom ⟨j0.val, by omega⟩ = ⟨p.1, ⟨p.2.val - 1, hpm⟩⟩ := by
              have hcast : (⟨j0.val, by omega⟩ : Fin (sumFinNat g_hom)) = flatIdx g_hom p.1 ⟨p.2.val - 1, hpm⟩ := Fin.ext rfl
              rw [hcast, unflat_flat]
            apply Fin.ext
            dsimp only [idxY, idxSec]
            have h1 : (unflatIdx g_hom ⟨j0.val, by omega⟩).1 = p.1 := congrArg Sigma.fst hj0_uf
            have h2 : (unflatIdx g_hom ⟨j0.val, by omega⟩).2.val + 1 = p.2.val := by
              have h2' := congrArg (fun x => x.2.val) hj0_uf; dsimp at h2'; omega
            rw [hflat_sec_eq _ p.1 _ p.2 h1 h2]
            exact (congrArg Fin.val (flat_unflat g_sec ⟨idx.val, by omega⟩)).symm
          rw [sumFin_single j0]
          · simp only [hidx_eq, ↓reduceIte]; rfl
          · intro j hj
            have hne : idx ≠ idxY j := fun heq => hj (hidxY_inj j0 j (hidx_eq.symm.trans heq)).symm
            simp only [hne, ↓reduceIte]
        · simp only [hm, ↓reduceDIte, f_mul_zero]
          symm
          apply sumFin_eq_zero_of_all
          intro j
          have hne : idx ≠ idxY j := by
            intro heq
            have hv1 : idx.val = (idxY j).val := congrArg Fin.val heq
            have hv2 : (flatIdx g_sec (unflatIdx g_sec ⟨idx.val, by omega⟩).1
                (unflatIdx g_sec ⟨idx.val, by omega⟩).2).val = idx.val :=
              congrArg Fin.val (flat_unflat g_sec ⟨idx.val, by omega⟩)
            have hfv : (flatIdx g_sec (unflatIdx g_sec ⟨idx.val, by omega⟩).1
                (unflatIdx g_sec ⟨idx.val, by omega⟩).2).val =
                (flatIdx g_sec (unflatIdx g_hom ⟨j.val, by omega⟩).1
                  ⟨(unflatIdx g_hom ⟨j.val, by omega⟩).2.val + 1, by dsimp [g_sec, g_hom]; omega⟩).val :=
              hv2.trans hv1
            have h12 := hflat_inj hfv
            have h2 := h12.2
            dsimp at h2; omega
          simp only [hne, ↓reduceIte]
      rw [sumFin_congr hrhs, sumFin_comm]
      apply sumFin_congr
      intro j
      rw [sumFin_single (idxY j)]
      · simp
      · intro idx hne; simp [hne]
    -- Now split on ker(T_tilde):
    by_cases hker : ∃ u : Fin 20 → K, (∃ j, u j ≠ 0) ∧ matVec T_tilde u = (fun _ => 0)
    · -- Case 1: ker(T_tilde) != 0 -> rank-1 destabilizer O(1) with k1 = 2!
      obtain ⟨u, ⟨j0, hj0⟩, hu0⟩ := hker
      let f := decHom u
      have hf_nz : ∃ (i : Fin 15) (k : Nat), (f i ⟨0, Nat.zero_lt_succ 0⟩).coeff k ≠ 0 := by
        let p0 := unflatIdx g_hom ⟨j0.val, by omega⟩
        refine ⟨p0.1, p0.2.val, ?_⟩
        dsimp [f, decHom]
        simp only [p0.2.isLt, ↓reduceDIte]
        have hf_eq : (⟨(flatIdx g_hom p0.1 p0.2).val, by have := (flatIdx g_hom p0.1 p0.2).isLt; omega⟩ : Fin 20) = j0 := by
          apply Fin.ext; dsimp [p0]; exact congrArg Fin.val (flat_unflat g_hom ⟨j0.val, by omega⟩)
        rw [hf_eq]; exact hj0
      let V1 : Fin 2 → H0 K (fun _ : Fin 1 => (1 : Int)) := fun j _ =>
        if j.val = 0 then hpolyX else hpolyY
      have hV1_indep : H0LinIndep V1 := by
        intro c hc j
        have h0 := congrArg (fun p => p.coeff 0) (hc ⟨0, Nat.zero_lt_succ 0⟩)
        have h1 := congrArg (fun p => p.coeff 1) (hc ⟨0, Nat.zero_lt_succ 0⟩)
        dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, HPoly.zero, polyZero, V1, hpolyX, hpolyY] at h0 h1
        change ((0 : K) + c ⟨0, _⟩ * 1) + c ⟨1, _⟩ * 0 = 0 at h0
        change ((0 : K) + c ⟨0, _⟩ * 0) + c ⟨1, _⟩ * 1 = 0 at h1
        rw [f_zero_add, f_mul_one, f_mul_zero, f_add_zero] at h0
        rw [f_mul_zero, f_zero_add, f_zero_add, f_mul_one] at h1
        by_cases hj : j.val = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]; exact h0
        · rw [show j = ⟨1, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega)]; exact h1
      have hV1_span : ∀ j : Fin 2, InH0Span CS.V (f.apply (V1 j)) := by
        intro j
        rw [hPsi_span]
        funext r
        by_cases hj : j.val = 0
        · have hj0' : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [hj0']
          have h1 := hT_x u r
          change matVec Psi (encSec ((decHom u).apply (fun _ => hpolyX))) r = 0
          rw [← h1]
          exact congrFun hu0 ⟨r.val, by omega⟩
        · have hj1' : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
          rw [hj1']
          have h1 := hT_y u r
          change matVec Psi (encSec ((decHom u).apply (fun _ => hpolyY))) r = 0
          rw [← h1]
          exact congrFun hu0 ⟨r.val + 13, by omega⟩
      have hlt := hstable 1 (by omega) (by omega) (fun _ => 1) f
        (isInjectiveMorphism_rank1 f hf_nz) 2 V1 hV1_indep hV1_span (Or.inl (by omega))
      change ((0 + 1 : Int) * (q : Int) + p * 2) * 15 < (20 * (q : Int) + p * 22) * 1 at hlt
      omega
    · -- Case 2: T_tilde is injective!
      let T_cols : Fin 20 → Fin 26 → K := fun j r => T_tilde r j
      have hT_indep : LinIndep T_cols := by
        intro u hu j
        apply Classical.byContradiction
        intro hj
        apply hker
        refine ⟨u, ⟨j, hj⟩, ?_⟩
        funext r
        have hr := congrFun hu r
        unfold matVec
        unfold linComb at hr
        rw [← hr]
        exact sumFin_congr (fun i => f_mul_comm (T_tilde r i) (u i))
      obtain ⟨Ann, hAnn⟩ := exists_annihilator T_cols hT_indep
      -- Ann : Fin 6 -> Fin 26 -> K. Build W_mat : Fin 12 -> Fin 13 -> K
      let W_mat : Fin 12 → Fin 13 → K := fun a c =>
        if h : a.val < 6 then Ann ⟨a.val, h⟩ ⟨c.val, by omega⟩
        else Ann ⟨a.val - 6, by omega⟩ ⟨c.val + 13, by omega⟩
      obtain ⟨w, ⟨c0, hc0⟩, hw0⟩ := exists_nonzero_ker_of_lt (by omega : 12 < 13) W_mat
      -- Both (w, 0) and (0, w) lie in ker(Ann) = im(T_tilde)!
      let wL : Fin 26 → K := fun r => if h : r.val < 13 then w ⟨r.val, h⟩ else 0
      let wR : Fin 26 → K := fun r => if h : r.val < 13 then 0 else w ⟨r.val - 13, by omega⟩
      have hsplit26 : ∀ g : Fin 26 → K,
          sumFin g = sumFin (fun c : Fin 13 => g ⟨c.val, by omega⟩) +
            sumFin (fun c : Fin 13 => g ⟨c.val + 13, by omega⟩) := by
        intro g
        have hadd_sum : ∀ (a b : Nat) (f : Fin (a + b) → K),
            sumFin f = sumFin (fun i : Fin a => f ⟨i.val, by omega⟩) +
              sumFin (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
          intro a b
          induction b with
          | zero =>
            intro f; change sumFin f = sumFin f + (0 : K); rw [f_add_zero]
          | succ b ih =>
            intro f
            change sumFin (fun i : Fin (a + b) => f i.castSucc) + f ⟨a + b, _⟩ =
              sumFin (fun i : Fin a => f ⟨i.val, by omega⟩) +
              (sumFin (fun j : Fin b => f ⟨a + j.val, by omega⟩) + f ⟨a + b, _⟩)
            rw [ih (fun i : Fin (a + b) => f i.castSucc), f_add_assoc]
            rfl
        rw [hadd_sum 13 13 g]
        apply congrArg (fun x => sumFin (fun c : Fin 13 => g ⟨c.val, by omega⟩) + x)
        exact sumFin_congr (fun c => congrArg g (Fin.ext (by dsimp; omega)))
      have hwL_ann : matVec Ann wL = (fun _ => 0) := by
        funext a
        have ha := congrFun hw0 ⟨a.val, by omega⟩
        unfold matVec at ha ⊢
        rw [hsplit26]
        have hright : sumFin (fun c : Fin 13 => Ann a ⟨c.val + 13, by omega⟩ * wL ⟨c.val + 13, by omega⟩) = 0 :=
          sumFin_eq_zero_of_all (fun c => by
            have hnot : ¬ (c.val + 13 < 13) := by omega
            simp [wL, hnot, f_mul_zero])
        rw [hright, f_add_zero]
        have hleft : ∀ c : Fin 13, Ann a ⟨c.val, by omega⟩ * wL ⟨c.val, by omega⟩ =
            W_mat ⟨a.val, by omega⟩ c * w c := by
          intro c; simp [wL, W_mat, c.isLt, a.isLt]
        rw [sumFin_congr hleft]; exact ha
      have hwR_ann : matVec Ann wR = (fun _ => 0) := by
        funext a
        have ha := congrFun hw0 ⟨a.val + 6, by omega⟩
        unfold matVec at ha ⊢
        rw [hsplit26]
        have hleft : sumFin (fun c : Fin 13 => Ann a ⟨c.val, by omega⟩ * wR ⟨c.val, by omega⟩) = 0 :=
          sumFin_eq_zero_of_all (fun c => by simp [wR, c.isLt, f_mul_zero])
        rw [hleft, f_zero_add]
        have hright : ∀ c : Fin 13, Ann a ⟨c.val + 13, by omega⟩ * wR ⟨c.val + 13, by omega⟩ =
            W_mat ⟨a.val + 6, by omega⟩ c * w c := by
          intro c
          have hnot1 : ¬ (c.val + 13 < 13) := by omega
          have hnot2 : ¬ (a.val + 6 < 6) := by omega
          have hsub1 : c.val + 13 - 13 = c.val := by omega
          have hsub2 : a.val + 6 - 6 = a.val := by omega
          simp only [wR, W_mat, hnot1, hnot2, ↓reduceDIte]
          have haeq : (⟨a.val + 6 - 6, by omega⟩ : Fin 6) = a := Fin.ext hsub2
          have hceq : (⟨c.val + 13 - 13, by omega⟩ : Fin 13) = c := Fin.ext hsub1
          rw [haeq, hceq]
        rw [sumFin_congr hright]; exact ha
      obtain ⟨u1, hu1⟩ := (hAnn wL).mpr hwL_ann
      obtain ⟨u2, hu2⟩ := (hAnn wR).mpr hwR_ann
      have hTu1 : matVec T_tilde u1 = wL := by
        funext r
        have hr := congrFun hu1 r
        rw [hr]; unfold matVec linComb
        exact sumFin_congr (fun j => f_mul_comm (T_tilde r j) (u1 j))
      have hTu2 : matVec T_tilde u2 = wR := by
        funext r
        have hr := congrFun hu2 r
        rw [hr]; unfold matVec linComb
        exact sumFin_congr (fun j => f_mul_comm (T_tilde r j) (u2 j))
      -- Build Phi = (decHom u1, decHom u2) : O(1)^2 -> CS.E
      let f1 := decHom u1
      let f2 := decHom u2
      let Phi : Morphism K (fun _ : Fin 2 => (1 : Int)) CS.E := fun i j =>
        if j.val = 0 then f1 i ⟨0, Nat.zero_lt_succ 0⟩ else f2 i ⟨0, Nat.zero_lt_succ 0⟩
      -- Explicit 3 sections s1 = (y, 0), s2 = (0, x), s3 = (x, -y) in H0(O(1)^2)
      let V3 : Fin 3 → H0 K (fun _ : Fin 2 => (1 : Int)) := fun idx j =>
        if idx.val = 0 then (if j.val = 0 then hpolyY else HPoly.zero)
        else if idx.val = 1 then (if j.val = 0 then HPoly.zero else hpolyX)
        else (if j.val = 0 then hpolyX else hpolyNegY)
      have hV3_indep : H0LinIndep V3 := by
        intro c hc j
        have h00 := congrArg (fun p => p.coeff 0) (hc ⟨0, by omega⟩)
        have h01 := congrArg (fun p => p.coeff 1) (hc ⟨0, by omega⟩)
        have h10 := congrArg (fun p => p.coeff 0) (hc ⟨1, by omega⟩)
        dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, HPoly.zero, polyZero, V3, hpolyX, hpolyY, hpolyNegY] at h00 h01 h10
        change (((0 : K) + c ⟨0, _⟩ * 0) + c ⟨1, _⟩ * 0) + c ⟨2, _⟩ * 1 = 0 at h00
        change (((0 : K) + c ⟨0, _⟩ * 1) + c ⟨1, _⟩ * 0) + c ⟨2, _⟩ * 0 = 0 at h01
        change (((0 : K) + c ⟨0, _⟩ * 0) + c ⟨1, _⟩ * 1) + c ⟨2, _⟩ * 0 = 0 at h10
        rw [f_mul_zero, f_zero_add, f_mul_zero, f_zero_add, f_zero_add, f_mul_one] at h00
        rw [f_zero_add, f_mul_one, f_mul_zero, f_add_zero, f_mul_zero, f_add_zero] at h01
        rw [f_mul_zero, f_zero_add, f_zero_add, f_mul_one, f_mul_zero, f_add_zero] at h10
        by_cases hj0 : j.val = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact h01
        · by_cases hj1 : j.val = 1
          · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]; exact h10
          · rw [show j = ⟨2, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega)]; exact h00
      -- Verify Phi.apply (V3 idx) lies in CS.V for idx = 0, 1, 2!
      have hPhi_V3_0 : Phi.apply (V3 ⟨0, by omega⟩) = f1.apply (fun _ => hpolyY) := by
        funext i; apply HPoly.ext; intro k
        dsimp [Morphism.apply, Phi, V3, HPoly.zero]
        change ((0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyY.coeff k) +
          polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff polyZero k =
          (0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyY.coeff k
        rw [polyMul_zero_right]; dsimp [polyZero]; rw [f_add_zero]
      have hPhi_V3_1 : Phi.apply (V3 ⟨1, by omega⟩) = f2.apply (fun _ => hpolyX) := by
        funext i; apply HPoly.ext; intro k
        dsimp [Morphism.apply, Phi, V3, HPoly.zero]
        change ((0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff polyZero k) +
          polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyX.coeff k =
          (0 : K) + polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyX.coeff k
        rw [polyMul_zero_right]; dsimp [polyZero]; rw [f_zero_add, f_zero_add]
      have hPhi_V3_2 : ∀ i k, (Phi.apply (V3 ⟨2, by omega⟩) i).coeff k =
          (f1.apply (fun _ => hpolyX) i).coeff k - (f2.apply (fun _ => hpolyY) i).coeff k := by
        intro i k
        dsimp [Morphism.apply, Phi, V3]
        change ((0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyX.coeff k) +
          polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyNegY.coeff k =
          ((0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyX.coeff k) -
          ((0 : K) + polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyY.coeff k)
        rw [f_zero_add, f_zero_add]
        have hny : (hpolyNegY (K := K)).coeff = polyNeg (hpolyY (K := K)).coeff := by
          funext t; dsimp [hpolyNegY, hpolyY, polyNeg]
          by_cases ht : t = 1
          · simp [ht]
          · simp [ht, f_neg_zero]
        rw [hny, polyMul_neg_right]; rfl
      have hV3_span : ∀ idx : Fin 3, InH0Span CS.V (Phi.apply (V3 idx)) := by
        intro idx
        rw [hPsi_span]
        funext r
        by_cases h0 : idx.val = 0
        · rw [show idx = ⟨0, by omega⟩ from Fin.ext h0, hPhi_V3_0, ← hT_y u1 r, hTu1]
          have hnot : ¬ (r.val + 13 < 13) := by omega
          simp [wL, hnot]
        · by_cases h1 : idx.val = 1
          · rw [show idx = ⟨1, by omega⟩ from Fin.ext h1, hPhi_V3_1, ← hT_x u2 r, hTu2]
            simp [wR, r.isLt]
          · rw [show idx = ⟨2, by omega⟩ from Fin.ext (by dsimp; have := idx.isLt; omega)]
            have henc2 : encSec (Phi.apply (V3 ⟨2, by omega⟩)) =
                fun t => encSec (f1.apply (fun _ => hpolyX)) t - encSec (f2.apply (fun _ => hpolyY)) t := by
              funext t; exact hPhi_V3_2 _ _
            rw [henc2]
            unfold matVec
            have hsub : ∀ t : Fin 35,
                Psi r t * (encSec (f1.apply (fun _ => hpolyX)) t - encSec (f2.apply (fun _ => hpolyY)) t) =
                Psi r t * encSec (f1.apply (fun _ => hpolyX)) t -
                Psi r t * encSec (f2.apply (fun _ => hpolyY)) t :=
              fun t => f_left_distrib_sub _ _ _
            rw [sumFin_congr hsub, sumFin_sub]
            change matVec Psi (encSec (f1.apply (fun _ => hpolyX))) r -
              matVec Psi (encSec (f2.apply (fun _ => hpolyY))) r = 0
            rw [← hT_x u1 r, ← hT_y u2 r, hTu1, hTu2]
            have hnot : ¬ (r.val + 13 < 13) := by omega
            have hsubr : r.val + 13 - 13 = r.val := by omega
            simp only [wL, wR, r.isLt, hnot, ↓reduceDIte]
            have hreq : (⟨r.val + 13 - 13, by omega⟩ : Fin 13) = r := Fin.ext hsubr
            rw [hreq, f_sub_self]
      -- Subcase 2b vs 2a: Is Phi an injective sheaf morphism?
      by_cases hPhi_inj : IsInjectiveMorphism Phi
      · -- Subcase 2b: rank 2, deg 2, k1 = 3 -> destabilizes for p >= 10 * q!
        have hlt := hstable 2 (by omega) (by omega) (fun _ => 1) Phi hPhi_inj 3 V3 hV3_indep hV3_span (Or.inl (by omega))
        change (((0 + 1 : Int) + 1) * (q : Int) + p * 3) * 15 < (20 * (q : Int) + p * 22) * 2 at hlt
        omega
      · -- Subcase 2a: Phi is NOT injective!
        -- Extract d : Int and nonzero (p1, p2) in HPoly(1+d)^2 with p1 * f1 + p2 * f2 = 0.
        have hex_rel : ∃ (d : Int) (s : (j : Fin 2) → HPoly K ((fun _ : Fin 2 => (1 : Int)) j + d)),
            (∀ i, Phi.applyShift d s i = HPoly.zero) ∧ (∃ j, s j ≠ HPoly.zero) := by
          apply Classical.byContradiction
          intro hno
          apply hPhi_inj
          intro d s hs j
          exact Classical.byContradiction (fun hj => hno ⟨d, s, hs, ⟨j, hj⟩⟩)
        obtain ⟨d, s, hs0, ⟨j_nz, hj_nz⟩⟩ := hex_rel
        have hd_nonneg : 0 ≤ 1 + d := by
          by_cases hlt : 1 + d < 0
          · exact absurd ((s j_nz).eq_zero_of_neg hlt) hj_nz
          · omega
        let p1 : Nat → K := (s ⟨0, by omega⟩).coeff
        let p2 : Nat → K := (s ⟨1, by omega⟩).coeff
        have hp1_b : HasDegBound p1 (1 + d).toNat := (s ⟨0, by omega⟩).hasDegBound hd_nonneg
        have hp2_b : HasDegBound p2 (1 + d).toNat := (s ⟨1, by omega⟩).hasDegBound hd_nonneg
        have hp_rel : ∀ i : Fin 15,
            polyAdd (polyMul p1 (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff)
              (polyMul p2 (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) = polyZero := by
          intro i; funext k
          have hk := congrArg (fun p => p.coeff k) (hs0 i)
          dsimp [Morphism.applyShift, Phi, HPoly.zero, polyZero] at hk
          change ((0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff p1 k) +
            polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff p2 k = 0 at hk
          rw [f_zero_add, polyMul_comm (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff p1,
              polyMul_comm (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff p2] at hk
          exact hk
        -- Both f1 and f2 are nonzero (since T_tilde u1 = wL != 0 and T_tilde u2 = wR != 0)!
        have hf1_nz : ∃ i, (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff ≠ polyZero := by
          apply Classical.byContradiction
          intro hno
          have hf10 : ∀ i, f1 i ⟨0, Nat.zero_lt_succ 0⟩ = HPoly.zero := fun i =>
            HPoly.ext (fun k => congrFun (Classical.byContradiction (fun hi => hno ⟨i, hi⟩)) k)
          have hfx0 : f1.apply (fun _ => hpolyX) = H0.zero := by
            funext i; apply HPoly.ext; intro k
            dsimp [Morphism.apply, H0.zero, HPoly.zero]
            change (0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyX.coeff k = 0
            rw [hf10 i]; dsimp [HPoly.zero]; rw [polyMul_zero_left, f_zero_add]; rfl
          have hw0' := hT_x u1 c0
          rw [hTu1, hfx0] at hw0'
          have h0 : matVec Psi (encSec (H0.zero (E := CS.E))) c0 = 0 := by
            have : encSec (H0.zero (E := CS.E)) = (fun _ => 0) := rfl
            rw [this, matVec_zero]
          rw [h0] at hw0'
          simp [wL, c0.isLt] at hw0'
          exact hc0 hw0'
        have hf2_nz : ∃ i, (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff ≠ polyZero := by
          apply Classical.byContradiction
          intro hno
          have hf20 : ∀ i, f2 i ⟨0, Nat.zero_lt_succ 0⟩ = HPoly.zero := fun i =>
            HPoly.ext (fun k => congrFun (Classical.byContradiction (fun hi => hno ⟨i, hi⟩)) k)
          have hfy0 : f2.apply (fun _ => hpolyY) = H0.zero := by
            funext i; apply HPoly.ext; intro k
            dsimp [Morphism.apply, H0.zero, HPoly.zero]
            change (0 : K) + polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyY.coeff k = 0
            rw [hf20 i]; dsimp [HPoly.zero]; rw [polyMul_zero_left, f_zero_add]; rfl
          have hw0' := hT_y u2 c0
          rw [hTu2, hfy0] at hw0'
          have h0 : matVec Psi (encSec (H0.zero (E := CS.E))) c0 = 0 := by
            have : encSec (H0.zero (E := CS.E)) = (fun _ => 0) := rfl
            rw [this, matVec_zero]
          rw [h0] at hw0'
          have hnot : ¬ (c0.val + 13 < 13) := by omega
          simp only [wR, hnot, ↓reduceDIte] at hw0'
          have hceq : (⟨c0.val + 13 - 13, by omega⟩ : Fin 13) = c0 := Fin.ext (by dsimp; omega)
          rw [hceq] at hw0'
          exact hc0 hw0'
        -- Therefore BOTH p1 != 0 and p2 != 0!
        have hp1_nz : p1 ≠ polyZero := by
          intro hp10
          have hp2_nz : p2 ≠ polyZero := by
            intro hp20
            apply hj_nz
            by_cases hj : j_nz.val = 0
            · rw [show j_nz = ⟨0, by omega⟩ from Fin.ext hj]; exact HPoly.ext (fun k => congrFun hp10 k)
            · rw [show j_nz = ⟨1, by omega⟩ from Fin.ext (by dsimp; have := j_nz.isLt; omega)]
              exact HPoly.ext (fun k => congrFun hp20 k)
          obtain ⟨i2, hi2⟩ := hf2_nz
          have hi := hp_rel i2
          rw [hp10, polyMul_zero_left] at hi
          have hi' : polyMul p2 (f2 i2 ⟨0, Nat.zero_lt_succ 0⟩).coeff = polyZero := by
            funext k; have hk := congrFun hi k; unfold polyAdd polyZero at hk; rw [f_zero_add] at hk; exact hk
          cases polyMul_eq_zero_of_bound hp2_b ((f2 i2 ⟨0, Nat.zero_lt_succ 0⟩).hasDegBound (by dsimp; have := hpos i2; omega)) hi' with
          | inl h => exact hp2_nz h
          | inr h => exact hi2 h
        have hp2_nz : p2 ≠ polyZero := by
          intro hp20
          obtain ⟨i1, hi1⟩ := hf1_nz
          have hi := hp_rel i1
          rw [hp20, polyMul_zero_left] at hi
          have hi' : polyMul p1 (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff = polyZero := by
            funext k; have hk := congrFun hi k; unfold polyAdd polyZero at hk; rw [f_add_zero] at hk; exact hk
          cases polyMul_eq_zero_of_bound hp1_b ((f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).hasDegBound (by dsimp; have := hpos i1; omega)) hi' with
          | inl h => exact hp1_nz h
          | inr h => exact hi1 h
        -- Helper: given v1, v2 in CS.V that are linearly independent and satisfy r1*v1 + r2*v2 = 0, derive False!
        have finish_rank1 : ∀ (v1 v2 : H0 K CS.E),
            InH0Span CS.V v1 → InH0Span CS.V v2 →
            (∀ c1 c2 : K, (∀ i k, c1 * (v1 i).coeff k + c2 * (v2 i).coeff k = 0) → c1 = 0 ∧ c2 = 0) →
            ∀ (dr : Nat) (r1 r2 : Nat → K), HasDegBound r1 dr → HasDegBound r2 dr →
            (r1 ≠ polyZero ∨ r2 ≠ polyZero) →
            (∀ i, polyAdd (polyMul r1 (v1 i).coeff) (polyMul r2 (v2 i).coeff) = polyZero) → False := by
          intro v1 v2 hv1 hv2 hindep dr r1 r2 hr1 hr2 hr_nz hrel
          obtain ⟨m, hm1, g, hg_inj, gu1, gu2, hgu1, hgu2⟩ :=
            exists_rank1_from_poly_rel (fun i => by have := hpos i; omega) v1 v2 hindep dr r1 r2 hr1 hr2 hr_nz hrel
          let V2 : Fin 2 → H0 K (fun _ : Fin 1 => m) := fun j => if j.val = 0 then gu1 else gu2
          have hV2_indep : H0LinIndep V2 := by
            intro c hc j
            have hlin : ∀ i k, c ⟨0, by omega⟩ * (v1 i).coeff k + c ⟨1, by omega⟩ * (v2 i).coeff k = 0 := by
              intro i k
              rw [← hgu1 i, ← hgu2 i]
              dsimp [Morphism.apply]
              change c ⟨0, by omega⟩ * ((0 : K) + polyMul (g i ⟨0, Nat.zero_lt_succ 0⟩).coeff (gu1 ⟨0, Nat.zero_lt_succ 0⟩).coeff k) +
                c ⟨1, by omega⟩ * ((0 : K) + polyMul (g i ⟨0, Nat.zero_lt_succ 0⟩).coeff (gu2 ⟨0, Nat.zero_lt_succ 0⟩).coeff k) = 0
              rw [f_zero_add, f_zero_add]
              have hcomb : polyAdd (polySmul (c ⟨0, by omega⟩) (gu1 ⟨0, Nat.zero_lt_succ 0⟩).coeff)
                  (polySmul (c ⟨1, by omega⟩) (gu2 ⟨0, Nat.zero_lt_succ 0⟩).coeff) = polyZero := by
                funext t
                have ht := congrArg (fun p => p.coeff t) (hc ⟨0, Nat.zero_lt_succ 0⟩)
                dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, HPoly.zero, polyZero, V2] at ht
                change ((0 : K) + c ⟨0, by omega⟩ * (gu1 ⟨0, Nat.zero_lt_succ 0⟩).coeff t) +
                  c ⟨1, by omega⟩ * (gu2 ⟨0, Nat.zero_lt_succ 0⟩).coeff t = 0 at ht
                rw [f_zero_add] at ht; exact ht
              have hmul := congrFun (congrArg (polyMul (g i ⟨0, Nat.zero_lt_succ 0⟩).coeff) hcomb) k
              rw [polyMul_zero_right, polyMul_add_left, polyMul_smul_right, polyMul_smul_right] at hmul
              exact hmul
            have ⟨hc0', hc1'⟩ := hindep (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) hlin
            by_cases hj : j.val = 0
            · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]; exact hc0'
            · rw [show j = ⟨1, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega)]; exact hc1'
          have hV2_span : ∀ j : Fin 2, InH0Span CS.V (g.apply (V2 j)) := by
            intro j
            by_cases hj : j.val = 0
            · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
              have heq : g.apply (V2 ⟨0, by omega⟩) = v1 := funext hgu1
              rw [heq]; exact hv1
            · rw [show j = ⟨1, by omega⟩ from Fin.ext (by dsimp; have := j.isLt; omega)]
              have heq : g.apply (V2 ⟨1, by omega⟩) = v2 := funext hgu2
              rw [heq]; exact hv2
          have hlt := hstable 1 (by omega) (by omega) (fun _ => m) g hg_inj 2 V2 hV2_indep hV2_span (Or.inl (by omega))
          change ((0 + m) * (q : Int) + p * 2) * 15 < (20 * (q : Int) + p * 22) * 1 at hlt
          rw [Int.zero_add] at hlt
          have hm_mul : (m - 1) * (q : Int) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          rw [Int.sub_mul, Int.one_mul] at hm_mul
          omega
        -- Check whether Phi(V3 0) = y*f1 and Phi(V3 1) = x*f2 are linearly independent!
        let vA := Phi.apply (V3 ⟨0, by omega⟩)
        let vB := Phi.apply (V3 ⟨1, by omega⟩)
        let vC := Phi.apply (V3 ⟨2, by omega⟩)
        have hvA_coeff : ∀ i, (vA i).coeff = polyMul hpolyY.coeff (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff := by
          intro i; dsimp only [vA]; rw [hPhi_V3_0]; funext k
          dsimp [Morphism.apply]; change (0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyY.coeff k = _
          rw [f_zero_add, polyMul_comm]
        have hvB_coeff : ∀ i, (vB i).coeff = polyMul hpolyX.coeff (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff := by
          intro i; dsimp only [vB]; rw [hPhi_V3_1]; funext k
          dsimp [Morphism.apply]; change (0 : K) + polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyX.coeff k = _
          rw [f_zero_add, polyMul_comm]
        have hvC_coeff : ∀ i, (vC i).coeff =
            polySub (polyMul hpolyX.coeff (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff)
              (polyMul hpolyY.coeff (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) := by
          intro i; funext k; rw [hPhi_V3_2 i k]
          dsimp [Morphism.apply, polySub]
          change ((0 : K) + polyMul (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyX.coeff k) -
            ((0 : K) + polyMul (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff hpolyY.coeff k) = _
          rw [f_zero_add, f_zero_add, polyMul_comm (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff,
              polyMul_comm (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff]
        by_cases hAB : ∀ c1 c2 : K, (∀ i k, c1 * (vA i).coeff k + c2 * (vB i).coeff k = 0) → c1 = 0 ∧ c2 = 0
        · -- Use (vA, vB) with r1 = x * p1, r2 = y * p2!
          let r1 := polyMul hpolyX.coeff p1
          let r2 := polyMul hpolyY.coeff p2
          have hr1_b : HasDegBound r1 (1 + (1 + d).toNat) :=
            hasDegBound_mul (hpolyX.hasDegBound (by omega)) hp1_b
          have hr2_b : HasDegBound r2 (1 + (1 + d).toNat) :=
            hasDegBound_mul (hpolyY.hasDegBound (by omega)) hp2_b
          have hr1_nz : r1 ≠ polyZero := by
            intro h0
            cases polyMul_eq_zero_of_bound (hpolyX.hasDegBound (by omega)) hp1_b h0 with
            | inl hx0 => exact f_one_ne_zero (congrFun hx0 0)
            | inr hp0 => exact hp1_nz hp0
          apply finish_rank1 vA vB (hV3_span ⟨0, by omega⟩) (hV3_span ⟨1, by omega⟩) hAB
            (1 + (1 + d).toNat) r1 r2 hr1_b hr2_b (Or.inl hr1_nz)
          intro i
          rw [hvA_coeff i, hvB_coeff i]
          dsimp [r1, r2]
          -- (x * p1) * (y * f1) + (y * p2) * (x * f2) = (x * y) * (p1 * f1 + p2 * f2) = 0!
          have h1 : polyMul (polyMul hpolyX.coeff p1) (polyMul hpolyY.coeff (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) =
              polyMul (polyMul hpolyX.coeff hpolyY.coeff) (polyMul p1 (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) := by
            rw [polyMul_assoc, ← polyMul_assoc p1 hpolyY.coeff, polyMul_comm p1 hpolyY.coeff,
                polyMul_assoc hpolyY.coeff p1, ← polyMul_assoc]
          have h2 : polyMul (polyMul hpolyY.coeff p2) (polyMul hpolyX.coeff (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) =
              polyMul (polyMul hpolyX.coeff hpolyY.coeff) (polyMul p2 (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) := by
            rw [polyMul_assoc, ← polyMul_assoc p2 hpolyX.coeff, polyMul_comm p2 hpolyX.coeff,
                polyMul_assoc hpolyX.coeff p2, ← polyMul_assoc, polyMul_comm hpolyY.coeff hpolyX.coeff]
          rw [h1, h2, ← polyMul_add_left, hp_rel i, polyMul_zero_right]
        · -- (vA, vB) are linearly dependent -> prove (vA, vC) are linearly independent!
          have hex_dep : ∃ c1 c2 : K, (∀ i k, c1 * (vA i).coeff k + c2 * (vB i).coeff k = 0) ∧ (c1 ≠ 0 ∨ c2 ≠ 0) := by
            apply Classical.byContradiction
            intro hno; apply hAB; intro c1 c2 hlin
            exact ⟨Classical.byContradiction (fun h => hno ⟨c1, c2, hlin, Or.inl h⟩),
                   Classical.byContradiction (fun h => hno ⟨c1, c2, hlin, Or.inr h⟩)⟩
          obtain ⟨c1, c2, hc_rel, hc_nz⟩ := hex_dep
          have hc2_nz : c2 ≠ 0 := by
            intro hc20
            have hc1_nz : c1 ≠ 0 := by cases hc_nz with | inl h => exact h | inr h => exact absurd hc20 h
            obtain ⟨i1, hi1⟩ := hf1_nz
            have hyf1 : polyMul hpolyY.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff = polyZero := by
              funext k
              have hk := hc_rel i1 k
              rw [hc20, f_zero_mul, f_add_zero, hvA_coeff i1] at hk
              cases f_mul_eq_zero hk with
              | inl h => exact absurd h hc1_nz
              | inr h => exact h
            cases polyMul_eq_zero_of_bound (hpolyY.hasDegBound (by omega))
                ((f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).hasDegBound (by dsimp; have := hpos i1; omega)) hyf1 with
            | inl hy0 => exact f_one_ne_zero (congrFun hy0 1)
            | inr hf0 => exact hi1 hf0
          have hAC : ∀ d1 d2 : K, (∀ i k, d1 * (vA i).coeff k + d2 * (vC i).coeff k = 0) → d1 = 0 ∧ d2 = 0 := by
            intro d1 d2 hd_rel
            have hd2_0 : d2 = 0 := by
              apply Classical.byContradiction; intro hd2_nz
              -- From hc_rel: c2 * x * f2 = -c1 * y * f1
              -- From hd_rel: d2 * y * f2 = (d2 * x + d1 * y) * f1
              -- Multiply first by d2 * y, second by c2 * x:
              -- (c2 * d2 * x^2 + c2 * d1 * x * y + c1 * d2 * y^2) * f1 = 0!
              obtain ⟨i1, hi1⟩ := hf1_nz
              let qpoly : Nat → K := fun k =>
                if k = 0 then c2 * d2 else if k = 1 then c2 * d1 else if k = 2 then c1 * d2 else 0
              have hq_b : HasDegBound qpoly 2 := fun k hk => by
                have h0 : k ≠ 0 := by omega
                have h1 : k ≠ 1 := by omega
                have h2 : k ≠ 2 := by omega
                simp [qpoly, h0, h1, h2]
              have hqf1 : polyMul qpoly (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff = polyZero := by
                have hrel1 : polyAdd (polySmul c1 (polyMul hpolyY.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff))
                    (polySmul c2 (polyMul hpolyX.coeff (f2 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff)) = polyZero := by
                  funext k; have hk := hc_rel i1 k; rw [hvA_coeff i1, hvB_coeff i1] at hk; exact hk
                have hrel2 : polyAdd (polySmul d1 (polyMul hpolyY.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff))
                    (polySmul d2 (polySub (polyMul hpolyX.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff)
                      (polyMul hpolyY.coeff (f2 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff))) = polyZero := by
                  funext k; have hk := hd_rel i1 k; rw [hvA_coeff i1, hvC_coeff i1] at hk; exact hk
                -- Multiply hrel1 by d2 * y and hrel2 by c2 * x, then add!
                -- The f2 terms are c2*d2*x*y*f2 and -c2*d2*x*y*f2, which cancel!
                have hm1 := congrArg (polyMul (polySmul d2 hpolyY.coeff)) hrel1
                have hm2 := congrArg (polyMul (polySmul c2 hpolyX.coeff)) hrel2
                rw [polyMul_zero_right] at hm1 hm2
                funext k
                have hk1 := congrFun hm1 k
                have hk2 := congrFun hm2 k
                -- Add hk1 + hk2 = 0 and simplify to qpoly * f1 = 0
                have hsum0 : polyAdd (polyMul (polySmul d2 hpolyY.coeff)
                    (polyAdd (polySmul c1 (polyMul hpolyY.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff))
                      (polySmul c2 (polyMul hpolyX.coeff (f2 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff))))
                  (polyMul (polySmul c2 hpolyX.coeff)
                    (polyAdd (polySmul d1 (polyMul hpolyY.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff))
                      (polySmul d2 (polySub (polyMul hpolyX.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff)
                        (polyMul hpolyY.coeff (f2 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff))))) k = 0 := by
                  change polyMul (polySmul d2 hpolyY.coeff) _ k + polyMul (polySmul c2 hpolyX.coeff) _ k = 0
                  have hk1' : polyMul (polySmul d2 hpolyY.coeff) _ k = 0 := hk1
                  have hk2' : polyMul (polySmul c2 hpolyX.coeff) _ k = 0 := hk2
                  rw [hk1', hk2', f_zero_add]
                -- Simplify polynomial algebra!
                have hq_decomp : qpoly =
                    polyAdd (polySmul (c1 * d2) (polyMul hpolyY.coeff hpolyY.coeff))
                      (polyAdd (polySmul (c2 * d1) (polyMul hpolyX.coeff hpolyY.coeff))
                        (polySmul (c2 * d2) (polyMul hpolyX.coeff hpolyX.coeff))) := by
                  funext t
                  unfold polyAdd polySmul
                  rw [polyMul_y, polyMul_x, polyMul_x]
                  by_cases ht0 : t = 0
                  · subst ht0; simp [qpoly, hpolyX, hpolyY, f_mul_zero, f_mul_one, f_zero_add]
                  · by_cases ht1 : t = 1
                    · subst ht1; simp [qpoly, hpolyX, hpolyY, f_mul_zero, f_mul_one, f_zero_add, f_add_zero]
                    · by_cases ht2 : t = 2
                      · subst ht2; simp [qpoly, hpolyX, hpolyY, f_mul_zero, f_mul_one, f_add_zero]
                      · have h1 : t - 1 ≠ 1 := by omega
                        simp [qpoly, hpolyX, hpolyY, ht0, ht1, ht2, h1, f_mul_zero, f_zero_add]
                rw [hq_decomp, polyMul_add_right, polyMul_add_right,
                    polyMul_smul_left, polyMul_smul_left, polyMul_smul_left]
                change _ = (0 : K)
                rw [← hsum0]
                -- Expand hsum0
                rw [polyMul_add_left, polyMul_add_left, polyMul_smul_right, polyMul_smul_right,
                    polyMul_smul_right, polyMul_smul_right, polyMul_sub_left,
                    polyMul_smul_left, polyMul_smul_left, polyMul_smul_left, polyMul_smul_left,
                    polyMul_smul_left, ← polyMul_assoc, ← polyMul_assoc, ← polyMul_assoc,
                    ← polyMul_assoc, ← polyMul_assoc]
                have hxy : polyMul (hpolyY (K := K)).coeff (hpolyX (K := K)).coeff =
                    polyMul (hpolyX (K := K)).coeff (hpolyY (K := K)).coeff := polyMul_comm _ _
                rw [hxy]
                dsimp [polyAdd, polySub, polySmul]
                rw [← f_mul_assoc c1 d2, ← f_mul_assoc c2 d2,
                    ← f_mul_assoc d1 c2, f_mul_comm d1 c2,
                    f_left_distrib_sub, ← f_mul_assoc d2 c2, ← f_mul_assoc d2 c2,
                    f_mul_comm d2 c2]
                -- Cancel (c2*d2)*(x*y*f2) and -(c2*d2)*(x*y*f2)!
                let A := c1 * d2 * polyMul (polyMul hpolyY.coeff hpolyY.coeff) (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff k
                let B := c2 * d2 * polyMul (polyMul hpolyX.coeff hpolyY.coeff) (f2 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff k
                let C := c2 * d1 * polyMul (polyMul hpolyX.coeff hpolyY.coeff) (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff k
                let D := c2 * d2 * polyMul (polyMul hpolyX.coeff hpolyX.coeff) (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff k
                change A + (C + D) = (A + B) + (C + (D - B))
                rw [f_sub_eq_add_neg]
                calc A + (C + D)
                    = A + (C + D + (0 : K)) := by rw [f_add_zero]
                  _ = A + (C + D + (B + (-B))) := by rw [f_add_right_neg]
                  _ = (A + B) + (C + (D + (-B))) := by
                    rw [f_add_assoc C D, ← f_add_assoc D B (-B), f_add_comm D B, f_add_assoc B D (-B),
                        ← f_add_assoc C B, f_add_comm C B, f_add_assoc B C, ← f_add_assoc A B]
              cases polyMul_eq_zero_of_bound hq_b
                  ((f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).hasDegBound (by dsimp; have := hpos i1; omega)) hqf1 with
              | inl hq0 =>
                have h0 := congrFun hq0 0
                simp only [qpoly, ↓reduceIte] at h0
                cases f_mul_eq_zero h0 with
                | inl h => exact hc2_nz h
                | inr h => exact hd2_nz h
              | inr hf0 => exact hi1 hf0
            refine ⟨?_, hd2_0⟩
            apply Classical.byContradiction; intro hd1_nz
            obtain ⟨i1, hi1⟩ := hf1_nz
            have hyf1 : polyMul hpolyY.coeff (f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).coeff = polyZero := by
              funext k
              have hk := hd_rel i1 k
              rw [hd2_0, f_zero_mul, f_add_zero, hvA_coeff i1] at hk
              cases f_mul_eq_zero hk with
              | inl h => exact absurd h hd1_nz
              | inr h => exact h
            cases polyMul_eq_zero_of_bound (hpolyY.hasDegBound (by omega))
                ((f1 i1 ⟨0, Nat.zero_lt_succ 0⟩).hasDegBound (by dsimp; have := hpos i1; omega)) hyf1 with
            | inl hy0 => exact f_one_ne_zero (congrFun hy0 1)
            | inr hf0 => exact hi1 hf0
          -- Now apply finish_rank1 to (vA, vC) with r1 = x * p2 + y * p1, r2 = -(y * p2)!
          let r1 := polyAdd (polyMul hpolyX.coeff p2) (polyMul hpolyY.coeff p1)
          let r2 := polyNeg (polyMul hpolyY.coeff p2)
          have hr1_b : HasDegBound r1 (1 + (1 + d).toNat) := fun k hk => by
            unfold r1 polyAdd
            rw [hasDegBound_mul (hpolyX.hasDegBound (by omega)) hp2_b k hk,
                hasDegBound_mul (hpolyY.hasDegBound (by omega)) hp1_b k hk, f_zero_add]
          have hr2_b : HasDegBound r2 (1 + (1 + d).toNat) := fun k hk => by
            unfold r2 polyNeg
            rw [hasDegBound_mul (hpolyY.hasDegBound (by omega)) hp2_b k hk, f_neg_zero]
          have hr2_nz : r2 ≠ polyZero := by
            intro h0
            have h0' : polyMul hpolyY.coeff p2 = polyZero := by
              funext k; have hk := congrFun h0 k; unfold r2 polyNeg polyZero at hk
              have h2 := congrArg Neg.neg hk; rw [f_neg_neg, f_neg_zero] at h2; exact h2
            cases polyMul_eq_zero_of_bound (hpolyY.hasDegBound (by omega)) hp2_b h0' with
            | inl hy0 => exact f_one_ne_zero (congrFun hy0 1)
            | inr hp0 => exact hp2_nz hp0
          apply finish_rank1 vA vC (hV3_span ⟨0, by omega⟩) (hV3_span ⟨2, by omega⟩) hAC
            (1 + (1 + d).toNat) r1 r2 hr1_b hr2_b (Or.inr hr2_nz)
          intro i
          rw [hvA_coeff i, hvC_coeff i]
          dsimp [r1, r2]
          -- (x*p2 + y*p1)*(y*f1) + (-(y*p2))*(x*f1 - y*f2) = y^2*(p1*f1 + p2*f2) = 0!
          rw [polyMul_add_right, polyMul_neg_left, polyMul_sub_left]
          have h1 : polyMul (polyMul hpolyX.coeff p2) (polyMul hpolyY.coeff (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) =
              polyMul (polyMul hpolyY.coeff p2) (polyMul hpolyX.coeff (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) := by
            rw [polyMul_assoc, ← polyMul_assoc p2 hpolyY.coeff, polyMul_comm p2 hpolyY.coeff,
                polyMul_assoc hpolyY.coeff p2, ← polyMul_assoc, polyMul_comm hpolyX.coeff hpolyY.coeff,
                polyMul_assoc, ← polyMul_assoc hpolyX.coeff p2, polyMul_comm hpolyX.coeff p2,
                polyMul_assoc p2 hpolyX.coeff, ← polyMul_assoc]
          have h2 : polyMul (polyMul hpolyY.coeff p1) (polyMul hpolyY.coeff (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) =
              polyMul (polyMul hpolyY.coeff hpolyY.coeff) (polyMul p1 (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) := by
            rw [polyMul_assoc, ← polyMul_assoc p1 hpolyY.coeff, polyMul_comm p1 hpolyY.coeff,
                polyMul_assoc hpolyY.coeff p1, ← polyMul_assoc]
          have h3 : polyMul (polyMul hpolyY.coeff p2) (polyMul hpolyY.coeff (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) =
              polyMul (polyMul hpolyY.coeff hpolyY.coeff) (polyMul p2 (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) := by
            rw [polyMul_assoc, ← polyMul_assoc p2 hpolyY.coeff, polyMul_comm p2 hpolyY.coeff,
                polyMul_assoc hpolyY.coeff p2, ← polyMul_assoc]
          rw [h1, h2, h3]
          funext k
          have hrel_k : polyMul (polyMul hpolyY.coeff hpolyY.coeff)
              (polyAdd (polyMul p1 (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff)
                (polyMul p2 (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff)) k = 0 := by
            rw [hp_rel i, polyMul_zero_right]; rfl
          rw [polyMul_add_left] at hrel_k
          dsimp [polyAdd, polyNeg, polySub, polyZero] at hrel_k ⊢
          rw [f_sub_eq_add_neg, f_neg_add, f_neg_neg]
          let X := polyMul (polyMul hpolyY.coeff p2) (polyMul hpolyX.coeff (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) k
          let Y := polyMul (polyMul hpolyY.coeff hpolyY.coeff) (polyMul p1 (f1 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) k
          let Z := polyMul (polyMul hpolyY.coeff hpolyY.coeff) (polyMul p2 (f2 i ⟨0, Nat.zero_lt_succ 0⟩).coeff) k
          change (X + Y) + ((-X) + Z) = 0
          calc (X + Y) + ((-X) + Z)
              = (X + (-X)) + (Y + Z) := by
                rw [f_add_assoc, ← f_add_assoc Y (-X) Z, f_add_comm Y (-X),
                    f_add_assoc (-X) Y Z, ← f_add_assoc]
            _ = (0 : K) + (Y + Z) := by rw [f_add_right_neg]
            _ = Y + Z := f_zero_add _
            _ = 0 := hrel_k

end HalfA

/-! ## Section 5: Half B — Non-emptiness of G(63/100; 15, 20, 22) -/

section HalfB
variable {K : Type} [Field K]

/-- The explicit bundle `E0 = O(2)^5 ⊕ O(1)^10` of rank 15 and degree 20. -/
def E0 : Bundle 15 := fun i => if i.val < 5 then 2 else 1

theorem E0_deg : Bundle.deg E0 = 20 := by
  decide

/-- Boolean indicator for the nonzero entries of the 22 basis sections of `V0 ⊂ H^0(E0)`. -/
def V0_flag (idx : Fin 22) (i : Fin 15) (k : Nat) : Bool :=
  if idx.val = 0 then
    (i.val == 0 && k == 0) || (i.val == 1 && k == 1) || (i.val == 2 && k == 2)
  else if idx.val = 1 then
    (i.val == 2 && k == 0) || (i.val == 3 && k == 1) || (i.val == 4 && k == 2)
  else if (idx.val - 2) % 2 = 0 then
    let j := (idx.val - 2) / 2
    i.val == 5 + j && k == 0
  else
    let j := (idx.val - 2) / 2
    (i.val == 5 + j && k == 1) || (i.val == (j + 1) / 3 && k == (j + 1) % 3)

def V0_coeff (idx : Fin 22) (i : Fin 15) (k : Nat) : K :=
  if V0_flag idx i k then 1 else 0

theorem V0_flag_gt2 (idx : Fin 22) (i : Fin 15) (k : Nat) (hk : 2 < k) :
    V0_flag idx i k = false := by
  dsimp [V0_flag]
  have h0 : (k == 0) = false := by simp; omega
  have h1 : (k == 1) = false := by simp; omega
  have h2 : (k == 2) = false := by simp; omega
  have hm : (k == ((idx.val - 2) / 2 + 1) % 3) = false := by
    have : ((idx.val - 2) / 2 + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    simp; omega
  split
  · simp [h0, h1, h2]
  · split
    · simp [h0, h1, h2]
    · split
      · simp [h0]
      · simp [h1, hm]

theorem V0_flag_hi_eq2 : ∀ (idx : Fin 22) (i : Fin 15), 5 ≤ i.val → V0_flag idx i 2 = false := by
  decide

theorem V0_coeff_support (idx : Fin 22) (i : Fin 15) (k : Nat)
    (hk : E0 i < 0 ∨ (E0 i).toNat < k) : V0_coeff (K := K) idx i k = 0 := by
  have hE0_pos : ¬ (E0 i < 0) := by dsimp [E0]; split <;> omega
  have hgt : (E0 i).toNat < k := by cases hk with | inl h => exact absurd h hE0_pos | inr h => exact h
  have hf : V0_flag idx i k = false := by
    by_cases hk2 : 2 < k
    · exact V0_flag_gt2 idx i k hk2
    · have hi5 : 5 ≤ i.val := by
        dsimp [E0] at hgt
        by_cases h5 : i.val < 5
        · simp [h5] at hgt; omega
        · omega
      have hk_eq2 : k = 2 := by
        dsimp [E0] at hgt
        have hnot5 : ¬ (i.val < 5) := by omega
        simp [hnot5] at hgt; omega
      subst hk_eq2
      exact V0_flag_hi_eq2 idx i hi5
  simp [V0_coeff, hf]

/-- Basis sections `V0 : Fin 22 → H0 K E0`. -/
def V0 : Fin 22 → H0 K E0 := fun idx i =>
  ⟨V0_coeff idx i, V0_coeff_support idx i⟩

theorem V0_flag_low0 : ∀ (j : Fin 10) (idx : Fin 22),
    V0_flag idx ⟨5 + j.val, by omega⟩ 0 = (idx == ⟨2 + 2 * j.val, by omega⟩) := by decide

theorem V0_flag_low1 : ∀ (j : Fin 10) (idx : Fin 22),
    V0_flag idx ⟨5 + j.val, by omega⟩ 1 = (idx == ⟨2 + 2 * j.val + 1, by omega⟩) := by decide

theorem V0_flag_corner0 : ∀ (idx : Fin 22),
    V0_flag idx (0 : Fin 15) 0 = (idx == (0 : Fin 22)) := by decide

theorem V0_flag_corner1 : ∀ (idx : Fin 22),
    V0_flag idx (4 : Fin 15) 2 = (idx == (1 : Fin 22)) := by decide

theorem V0_flag_even_hi : ∀ (t : Fin 10) (i : Fin 5) (k : Fin 3),
    V0_flag ⟨2 + 2 * t.val, by omega⟩ ⟨i.val, by omega⟩ k.val = false := by decide

theorem V0_flag_phi : ∀ (j0 : Fin 10) (idx : Fin 22),
    idx.val ≥ 2 →
    V0_flag idx ⟨(j0.val + 1) / 3, by omega⟩ ((j0.val + 1) % 3) =
      (idx == ⟨2 + 2 * j0.val + 1, by omega⟩) := by decide

/-- Exact formula for the `O(1)^10` part of `H0.linComb V0 c`. -/
theorem V0_linComb_low (c : Fin 22 → K) (j : Fin 10) :
    (H0.linComb (V0 (K := K)) c ⟨5 + j.val, by omega⟩).coeff 0 = c ⟨2 + 2 * j.val, by omega⟩ ∧
    (H0.linComb (V0 (K := K)) c ⟨5 + j.val, by omega⟩).coeff 1 = c ⟨2 + 2 * j.val + 1, by omega⟩ := by
  constructor
  · dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, V0, V0_coeff]
    rw [sumFin_single ⟨2 + 2 * j.val, by omega⟩]
    · rw [V0_flag_low0 j]; simp [f_mul_one]
    · intro idx hne; rw [V0_flag_low0 j]; simp [hne, f_mul_zero]
  · dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, V0, V0_coeff]
    rw [sumFin_single ⟨2 + 2 * j.val + 1, by omega⟩]
    · rw [V0_flag_low1 j]; simp [f_mul_one]
    · intro idx hne; rw [V0_flag_low1 j]; simp [hne, f_mul_zero]

/-- Exact formula for `(0, 0)` and `(4, 2)` coordinates of `H0.linComb V0 c`. -/
theorem V0_linComb_corners (c : Fin 22 → K) :
    (H0.linComb (V0 (K := K)) c ⟨0, by omega⟩).coeff 0 = c ⟨0, by omega⟩ ∧
    (H0.linComb (V0 (K := K)) c ⟨4, by omega⟩).coeff 2 = c ⟨1, by omega⟩ := by
  constructor
  · dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, V0, V0_coeff]
    rw [sumFin_single (0 : Fin 22)]
    · rw [V0_flag_corner0]; simp [f_mul_one]
    · intro idx hne; rw [V0_flag_corner0]; simp [hne, f_mul_zero]
  · dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul, V0, V0_coeff]
    rw [sumFin_single (1 : Fin 22)]
    · rw [V0_flag_corner1]; simp [f_mul_one]
    · intro idx hne; rw [V0_flag_corner1]; simp [hne, f_mul_zero]

/-- When the `O(1)^10` part of `H0.linComb V0 c` vanishes, it equals `c 0 * s1 + c 1 * s2`. -/
theorem V0_linComb_in_W (c : Fin 22 → K)
    (hlow : ∀ j : Fin 10, c ⟨2 + 2 * j.val, by omega⟩ = 0 ∧ c ⟨2 + 2 * j.val + 1, by omega⟩ = 0)
    (i : Fin 5) (k : Nat) :
    (H0.linComb (V0 (K := K)) c ⟨i.val, by omega⟩).coeff k =
      c ⟨0, by omega⟩ * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff k +
      c ⟨1, by omega⟩ * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff k := by
  dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul]
  rw [sumFin_succ_head, sumFin_succ_head]
  have hrest : sumFin (fun t : Fin 20 => c t.succ.succ * (V0 (K := K) t.succ.succ ⟨i.val, by omega⟩).coeff k) = 0 := by
    apply sumFin_eq_zero_of_all
    intro t
    have hct : c t.succ.succ = 0 := by
      let j : Fin 10 := ⟨t.val / 2, by omega⟩
      have hj := hlow j
      by_cases he : t.val % 2 = 0
      · have heq : t.succ.succ = ⟨2 + 2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [heq]; exact hj.1
      · have heq : t.succ.succ = ⟨2 + 2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [heq]; exact hj.2
    rw [hct, f_zero_mul]
  rw [hrest, f_add_zero]
  rfl

theorem V0_linIndep : H0LinIndep (V0 (K := K)) := by
  intro c hc idx
  have hcor := V0_linComb_corners c
  have h0 : c ⟨0, by omega⟩ = 0 := by rw [← hcor.1, hc ⟨0, by omega⟩]; rfl
  have h1 : c ⟨1, by omega⟩ = 0 := by rw [← hcor.2, hc ⟨4, by omega⟩]; rfl
  by_cases hi0 : idx.val = 0
  · rw [show idx = ⟨0, by omega⟩ from Fin.ext hi0]; exact h0
  · by_cases hi1 : idx.val = 1
    · rw [show idx = ⟨1, by omega⟩ from Fin.ext hi1]; exact h1
    · let j : Fin 10 := ⟨(idx.val - 2) / 2, by omega⟩
      have hlow := V0_linComb_low c j
      by_cases he : (idx.val - 2) % 2 = 0
      · have heq : idx = ⟨2 + 2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [heq, ← hlow.1, hc ⟨5 + j.val, by omega⟩]; rfl
      · have heq : idx = ⟨2 + 2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [heq, ← hlow.2, hc ⟨5 + j.val, by omega⟩]; rfl

/-- The explicit coherent system `CS0` of type `(15, 20, 22)` on `P^1_K`. -/
def CS0 : CoherentSystem K 15 20 22 :=
  ⟨E0, E0_deg, V0, V0_linIndep⟩

theorem V0_flag_W : ∀ (idx : Fin 2) (i : Fin 5) (k : Fin 3),
    V0_flag ⟨idx.val, by omega⟩ ⟨i.val, by omega⟩ k.val =
      (if idx.val = 0 then i.val == k.val else i.val == k.val + 2) := by decide

theorem V0_flag_e : ∀ (j i : Fin 5),
    (j.val = 0 → V0_flag (0 : Fin 22) ⟨i.val, by omega⟩ 0 = (i == j)) ∧
    (j.val = 1 → V0_flag (0 : Fin 22) ⟨i.val, by omega⟩ 1 = (i == j)) ∧
    (j.val = 2 → V0_flag (0 : Fin 22) ⟨i.val, by omega⟩ 2 = (i == j)) ∧
    (j.val = 3 → V0_flag (1 : Fin 22) ⟨i.val, by omega⟩ 1 = (i == j)) ∧
    (j.val = 4 → V0_flag (1 : Fin 22) ⟨i.val, by omega⟩ 2 = (i == j)) := by decide

/-- Key property 1 of `W = span(s1, s2)`: for any `(α, β) ≠ (0, 0)`, the `5 × 3` coefficient
    matrix of `α * s1 + β * s2` has rank 3 (cannot lie in the column space of a `5 × n2`
    constant matrix with `n2 ≤ 2`). -/
theorem W_no_rank2_factor (α β : K) (hnz : α ≠ 0 ∨ β ≠ 0)
    (n2 : Nat) (hn2 : n2 ≤ 2) (A : Fin 5 → Fin n2 → K)
    (X0 X1 X2 : Fin n2 → K)
    (h0 : ∀ i : Fin 5, matVec A X0 i = α * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff 0 +
        β * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff 0)
    (h1 : ∀ i : Fin 5, matVec A X1 i = α * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff 1 +
        β * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff 1)
    (h2 : ∀ i : Fin 5, matVec A X2 i = α * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff 2 +
        β * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff 2) : False := by
  -- 3 vectors X0, X1, X2 in K^{n2} with n2 <= 2 < 3 must be linearly dependent!
  let M : Fin n2 → Fin 3 → K := fun r c =>
    if c.val = 0 then X0 r else if c.val = 1 then X1 r else X2 r
  obtain ⟨u, ⟨j0, hj0⟩, hu⟩ := exists_nonzero_ker_of_lt (by omega : n2 < 3) M
  let u0 := u ⟨0, by omega⟩
  let u1 := u ⟨1, by omega⟩
  let u2 := u ⟨2, by omega⟩
  -- For every i : Fin 5, u0 * (A X0 i) + u1 * (A X1 i) + u2 * (A X2 i) = 0!
  have hcomb : ∀ i : Fin 5,
      u0 * (α * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff 0 +
            β * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff 0) +
      u1 * (α * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff 1 +
            β * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff 1) +
      u2 * (α * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff 2 +
            β * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff 2) = 0 := by
    intro i
    rw [← h0 i, ← h1 i, ← h2 i]
    unfold matVec
    rw [← sumFin_smul, ← sumFin_smul, ← sumFin_smul, ← sumFin_add, ← sumFin_add]
    apply sumFin_eq_zero_of_all
    intro r
    have hr := congrFun hu r
    unfold matVec at hr
    change (((0 : K) + X0 r * u0) + X1 r * u1) + X2 r * u2 = 0 at hr
    rw [f_zero_add] at hr
    have hmul : A i r * (X0 r * u0 + X1 r * u1 + X2 r * u2) = 0 := by rw [hr, f_mul_zero]
    rw [← hmul, f_left_distrib, f_left_distrib]
    congr 1
    · congr 1
      · rw [← f_mul_assoc, f_mul_comm u0 (A i r), f_mul_assoc, f_mul_comm (X0 r) u0]
      · rw [← f_mul_assoc, f_mul_comm u1 (A i r), f_mul_assoc, f_mul_comm (X1 r) u1]
    · rw [← f_mul_assoc, f_mul_comm u2 (A i r), f_mul_assoc, f_mul_comm (X2 r) u2]
  have hvW : ∀ (idx : Fin 2) (i : Fin 5) (k : Fin 3),
      (V0 (K := K) ⟨idx.val, by omega⟩ ⟨i.val, by omega⟩).coeff k.val =
        if (if idx.val = 0 then i.val == k.val else i.val == k.val + 2) then 1 else 0 := by
    intro idx i k; dsimp [V0, V0_coeff]; rw [V0_flag_W idx i k]
  have e0 := hcomb ⟨0, by omega⟩
  have e1 := hcomb ⟨1, by omega⟩
  have e2 := hcomb ⟨2, by omega⟩
  have e3 := hcomb ⟨3, by omega⟩
  have e4 := hcomb ⟨4, by omega⟩
  rw [hvW ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩, hvW ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩, hvW ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩, hvW ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩] at e0
  rw [hvW ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩, hvW ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩, hvW ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩, hvW ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩] at e1
  rw [hvW ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩, hvW ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩, hvW ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩, hvW ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩] at e2
  rw [hvW ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩, hvW ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩, hvW ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩, hvW ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩] at e3
  rw [hvW ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩, hvW ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩, hvW ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩,
      hvW ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩, hvW ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩] at e4
  simp [f_mul_one, f_mul_zero, f_zero_add, f_add_zero] at e0 e1 e2 e3 e4
  -- e0: u0 * α = 0, e1: u1 * α = 0, e2: u0 * β + u2 * α = 0, e3: u1 * β = 0, e4: u2 * β = 0!
  have hu012 : u0 = 0 ∧ u1 = 0 ∧ u2 = 0 := by
    cases hnz with
    | inl hα =>
      have hu0 : u0 = 0 := by cases f_mul_eq_zero e0 with | inl h => exact h | inr h => exact absurd h hα
      have hu1 : u1 = 0 := by cases f_mul_eq_zero e1 with | inl h => exact h | inr h => exact absurd h hα
      rw [hu0, f_zero_mul, f_zero_add] at e2
      have hu2 : u2 = 0 := by cases f_mul_eq_zero e2 with | inl h => exact h | inr h => exact absurd h hα
      exact ⟨hu0, hu1, hu2⟩
    | inr hβ =>
      have hu1 : u1 = 0 := by cases f_mul_eq_zero e3 with | inl h => exact h | inr h => exact absurd h hβ
      have hu2 : u2 = 0 := by cases f_mul_eq_zero e4 with | inl h => exact h | inr h => exact absurd h hβ
      rw [hu2, f_zero_mul, f_add_zero] at e2
      have hu0 : u0 = 0 := by cases f_mul_eq_zero e2 with | inl h => exact h | inr h => exact absurd h hβ
      exact ⟨hu0, hu1, hu2⟩
  by_cases hj : j0.val = 0
  · exact hj0 (by rw [show j0 = ⟨0, by omega⟩ from Fin.ext hj]; exact hu012.1)
  · by_cases hj1 : j0.val = 1
    · exact hj0 (by rw [show j0 = ⟨1, by omega⟩ from Fin.ext hj1]; exact hu012.2.1)
    · exact hj0 (by rw [show j0 = ⟨2, by omega⟩ from Fin.ext (by dsimp; have := j0.isLt; omega)]; exact hu012.2.2)

/-- Key property 2 of `W = span(s1, s2)`: `W` cannot lie inside the column space of a `5 × n2`
    constant matrix with `n2 ≤ 4` (since `[M1 | M2]` has rank 5). -/
theorem W_no_rank4_contain (n2 : Nat) (hn2 : n2 ≤ 4) (A : Fin 5 → Fin n2 → K)
    (hspan : ∀ i : Fin 5, ∃ X : Fin n2 → K, ∀ r : Fin 5, matVec A X r = if r = i then 1 else 0) :
    False := by
  -- Columns of A^T: n2 < 5, so there exists nonzero v : Fin 5 -> K with v^T A = 0!
  let AT : Fin n2 → Fin 5 → K := fun j i => A i j
  obtain ⟨v, ⟨i0, hi0⟩, hv⟩ := exists_nonzero_ker_of_lt (by omega : n2 < 5) AT
  obtain ⟨X, hX⟩ := hspan i0
  -- v^T (A X) = (v^T A) X = 0, but v^T (e_{i0}) = v i0 != 0!
  have h1 : sumFin (fun r : Fin 5 => v r * matVec A X r) = v i0 := by
    rw [sumFin_single i0]
    · rw [hX i0]; simp [f_mul_one]
    · intro r hr; rw [hX r]; simp [hr, f_mul_zero]
  have h2 : sumFin (fun r : Fin 5 => v r * matVec A X r) = 0 := by
    unfold matVec
    have heq : sumFin (fun r : Fin 5 => v r * sumFin (fun j : Fin n2 => A r j * X j)) =
        sumFin (fun j : Fin n2 => X j * matVec AT v j) := by
      have h3 : ∀ r : Fin 5, v r * sumFin (fun j : Fin n2 => A r j * X j) =
          sumFin (fun j : Fin n2 => X j * (AT j r * v r)) := by
        intro r
        rw [← sumFin_smul]
        exact sumFin_congr (fun j => by
          dsimp [AT]
          rw [← f_mul_assoc, f_mul_comm (v r) (A r j), f_mul_assoc, f_mul_comm (v r) (X j),
              ← f_mul_assoc, f_mul_comm (A r j) (X j), f_mul_assoc])
      rw [sumFin_congr h3, sumFin_comm]
      exact sumFin_congr (fun j => sumFin_smul (X j) (fun r => AT j r * v r))
    rw [heq]
    exact sumFin_eq_zero_of_all (fun j => by rw [congrFun hv j, f_mul_zero])
  rw [h1] at h2
  exact hi0 h2

/-- Key property 3 of `W = span(s1, s2)`: `s1 = (x^2, xy, y^2, 0, 0)` cannot be written as `ℓ * u`
    for `u ∈ H^0(O(1))^5` and `ℓ ∈ H^0(O(1))` (since `s1` has rank 3 as a `5 × 3` matrix). -/
theorem s1_not_rank1_product (u : Fin 5 → HPoly K 1) (l : HPoly K 1)
    (h : ∀ (i : Fin 5) (k : Nat),
      polyMul (u i).coeff l.coeff k = (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff k) :
    False := by
  -- Columns 0, 1, 2 of s1 are (u_0*l_0), (u_0*l_1 + u_1*l_0), (u_1*l_1), all in span(u_0, u_1) (dim <= 2)!
  let A : Fin 5 → Fin 2 → K := fun i j => if j.val = 0 then (u i).coeff 0 else (u i).coeff 1
  let X0 : Fin 2 → K := fun j => if j.val = 0 then l.coeff 0 else 0
  let X1 : Fin 2 → K := fun j => if j.val = 0 then l.coeff 1 else l.coeff 0
  let X2 : Fin 2 → K := fun j => if j.val = 0 then 0 else l.coeff 1
  apply W_no_rank2_factor (1 : K) (0 : K) (Or.inl f_one_ne_zero) 2 (Nat.le_refl 2) A X0 X1 X2
  · intro i
    rw [f_one_mul, f_zero_mul, f_add_zero, ← h i 0]
    unfold matVec polyMul
    change ((0 : K) + (u i).coeff 0 * l.coeff 0) + (u i).coeff 1 * 0 = (0 : K) + (u i).coeff 0 * l.coeff 0
    rw [f_mul_zero, f_add_zero]
  · intro i
    rw [f_one_mul, f_zero_mul, f_add_zero, ← h i 1]
    unfold matVec polyMul
    change ((0 : K) + (u i).coeff 0 * l.coeff 1) + (u i).coeff 1 * l.coeff 0 =
      ((0 : K) + (u i).coeff 0 * l.coeff 1) + (u i).coeff 1 * l.coeff 0
    rfl
  · intro i
    rw [f_one_mul, f_zero_mul, f_add_zero, ← h i 2]
    unfold matVec polyMul
    change ((0 : K) + (u i).coeff 0 * 0) + (u i).coeff 1 * l.coeff 1 =
      (((0 : K) + (u i).coeff 0 * l.coeff 2) + (u i).coeff 1 * l.coeff 1) + (u i).coeff 2 * l.coeff 0
    have hl2 : l.coeff 2 = 0 := l.support 2 (Or.inr (by omega))
    have hu2 : (u i).coeff 2 = 0 := (u i).support 2 (Or.inr (by omega))
    rw [hl2, hu2, f_mul_zero, f_zero_mul, f_zero_add, f_add_zero, f_zero_add]

/-- Key property 4 (5-line proof): No `O(1) → E0` with nonzero `O(1)^10`-projection maps
    both `x` and `y` into `V0`! -/
theorem no_O1_in_V0 (u : Fin 5 → HPoly K 1) (c : Fin 10 → K) (hc_nz : ∃ j : Fin 10, c j ≠ 0)
    (hx : ∃ cx : Fin 22 → K,
      (∀ i : Fin 5, ∀ k, polyMul (u i).coeff hpolyX.coeff k = (H0.linComb (V0 (K := K)) cx ⟨i.val, by omega⟩).coeff k) ∧
      (∀ j : Fin 10, ∀ k, c j * hpolyX.coeff k = (H0.linComb (V0 (K := K)) cx ⟨5 + j.val, by omega⟩).coeff k))
    (hy : ∃ cy : Fin 22 → K,
      (∀ i : Fin 5, ∀ k, polyMul (u i).coeff hpolyY.coeff k = (H0.linComb (V0 (K := K)) cy ⟨i.val, by omega⟩).coeff k) ∧
      (∀ j : Fin 10, ∀ k, c j * hpolyY.coeff k = (H0.linComb (V0 (K := K)) cy ⟨5 + j.val, by omega⟩).coeff k)) :
    False := by
  obtain ⟨cx, hcx_hi, hcx_lo⟩ := hx
  obtain ⟨cy, hcy_hi, hcy_lo⟩ := hy
  -- Step 1: from hcx_lo, cx (2 + 2*j + 1) = 0 for all j!
  have hcx_odd : ∀ j : Fin 10, cx ⟨2 + 2 * j.val + 1, by omega⟩ = 0 := by
    intro j
    have h1 := hcx_lo j 1
    rw [(V0_linComb_low cx j).2] at h1
    simp [hpolyX, f_mul_zero] at h1
    exact h1.symm
  -- In O(2)^5, V0 (2 + 2*j) = 0, so H0.linComb V0 cx on O(2)^5 equals cx 0 * s1 + cx 1 * s2!
  have hcx_hi_W : ∀ (i : Fin 5) (k : Nat),
      (H0.linComb (V0 (K := K)) cx ⟨i.val, by omega⟩).coeff k =
        cx ⟨0, by omega⟩ * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff k +
        cx ⟨1, by omega⟩ * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff k := by
    intro i k
    dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul]
    rw [sumFin_succ_head, sumFin_succ_head]
    have hrest : sumFin (fun t : Fin 20 => cx t.succ.succ * (V0 (K := K) t.succ.succ ⟨i.val, by omega⟩).coeff k) = 0 := by
      apply sumFin_eq_zero_of_all
      intro t
      by_cases he : t.val % 2 = 0
      · have h0 : (V0 (K := K) t.succ.succ ⟨i.val, by omega⟩).coeff k = 0 := by
          by_cases hk2 : 2 < k
          · simp [V0, V0_coeff, V0_flag_gt2 _ _ _ hk2]
          · let j : Fin 10 := ⟨t.val / 2, by omega⟩
            have heq : t.succ.succ = ⟨2 + 2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [heq]
            have hf := V0_flag_even_hi j i ⟨k, by omega⟩
            simp [V0, V0_coeff, hf]
        rw [h0, f_mul_zero]
      · let j : Fin 10 := ⟨t.val / 2, by omega⟩
        have heq : t.succ.succ = ⟨2 + 2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [heq, hcx_odd j, f_zero_mul]
    rw [hrest, f_add_zero]
    rfl
  -- Compare y^2-coefficients (k = 2) at i = 2 and i = 4: u_i * x has coeff 2 = 0!
  have hcx0 : cx ⟨0, by omega⟩ = 0 := by
    have h := hcx_hi ⟨2, by omega⟩ 2
    rw [hcx_hi_W ⟨2, by omega⟩ 2, polyMul_comm, polyMul_x, (u ⟨2, by omega⟩).support 2 (Or.inr (by omega))] at h
    have hv0 : (V0 (K := K) ⟨0, by omega⟩ ⟨2, by omega⟩).coeff 2 = 1 := by
      dsimp [V0, V0_coeff]; rw [show V0_flag 0 2 2 = true by decide]; rfl
    have hv1 : (V0 (K := K) ⟨1, by omega⟩ ⟨2, by omega⟩).coeff 2 = 0 := by
      dsimp [V0, V0_coeff]; rw [show V0_flag 1 2 2 = false by decide]; rfl
    rw [hv0, hv1, f_mul_one, f_mul_zero, f_add_zero] at h
    exact h.symm
  have hcx1 : cx ⟨1, by omega⟩ = 0 := by
    have h := hcx_hi ⟨4, by omega⟩ 2
    rw [hcx_hi_W ⟨4, by omega⟩ 2, polyMul_comm, polyMul_x, (u ⟨4, by omega⟩).support 2 (Or.inr (by omega))] at h
    have hv0 : (V0 (K := K) ⟨0, by omega⟩ ⟨4, by omega⟩).coeff 2 = 0 := by
      dsimp [V0, V0_coeff]; rw [show V0_flag 0 4 2 = false by decide]; rfl
    have hv1 : (V0 (K := K) ⟨1, by omega⟩ ⟨4, by omega⟩).coeff 2 = 1 := by
      dsimp [V0, V0_coeff]; rw [show V0_flag 1 4 2 = true by decide]; rfl
    rw [hv0, hv1, f_mul_zero, f_mul_one, f_zero_add] at h
    exact h.symm
  -- Therefore u_i = 0 for all i : Fin 5!
  have hu0 : ∀ (i : Fin 5) (k : Nat), (u i).coeff k = 0 := by
    intro i k
    have h := hcx_hi i k
    rw [hcx_hi_W i k, hcx0, hcx1, f_zero_mul, f_zero_mul, f_zero_add, polyMul_comm, polyMul_x] at h
    exact h
  -- Step 2: from hcy_lo, cy (2 + 2*j + 1) = c j for all j!
  have hcy_odd : ∀ j : Fin 10, cy ⟨2 + 2 * j.val + 1, by omega⟩ = c j := by
    intro j
    have h1 := hcy_lo j 1
    rw [(V0_linComb_low cy j).2] at h1
    simp [hpolyY, f_mul_one] at h1
    exact h1.symm
  -- From hcy_hi (with u = 0), H0.linComb V0 cy vanishes on ALL of O(2)^5!
  have hcy_hi0 : ∀ (i : Fin 5) (k : Nat), (H0.linComb (V0 (K := K)) cy ⟨i.val, by omega⟩).coeff k = 0 := by
    intro i k
    have h := hcy_hi i k
    have huz : (u i).coeff = polyZero := funext (hu0 i)
    rw [huz, polyMul_zero_left] at h
    exact h.symm
  -- Corners (0, 0) and (4, 2) give cy 0 = 0 and cy 1 = 0!
  have hcy0 : cy ⟨0, by omega⟩ = 0 := by
    rw [← (V0_linComb_corners cy).1]; exact hcy_hi0 ⟨0, by omega⟩ 0
  have hcy1 : cy ⟨1, by omega⟩ = 0 := by
    rw [← (V0_linComb_corners cy).2]; exact hcy_hi0 ⟨4, by omega⟩ 2
  -- Now for j0 with c j0 != 0, evaluate H0.linComb V0 cy at comp (j0+1)/3, coeff (j0+1)%3!
  obtain ⟨j0, hj0⟩ := hc_nz
  have hcomp : (j0.val + 1) / 3 < 5 := by omega
  have heval := hcy_hi0 ⟨(j0.val + 1) / 3, hcomp⟩ ((j0.val + 1) % 3)
  dsimp [H0.linComb, HPoly.sumFin, HPoly.smul, polySmul] at heval
  rw [sumFin_single ⟨2 + 2 * j0.val + 1, by omega⟩] at heval
  · have hf := V0_flag_phi j0 ⟨2 + 2 * j0.val + 1, by omega⟩ (by dsimp; omega)
    dsimp [V0, V0_coeff] at heval
    rw [hf] at heval
    simp only [beq_self_eq_true, ↓reduceIte] at heval
    rw [f_mul_one, hcy_odd j0] at heval
    exact hj0 heval
  · intro idx hne
    by_cases c0 : idx.val = 0
    · rw [show idx = ⟨0, by omega⟩ from Fin.ext c0, hcy0, f_zero_mul]
    · by_cases c1 : idx.val = 1
      · rw [show idx = ⟨1, by omega⟩ from Fin.ext c1, hcy1, f_zero_mul]
      · have hf := V0_flag_phi j0 idx (by omega)
        dsimp [V0, V0_coeff]
        rw [hf]
        simp [hne, f_mul_zero]

/-- Partition `Fin r` into the summands of degree `2`, `1`, and `≤ 0`, with explicit
    embeddings, classifier, degree bound, and sum splitting. -/
theorem fin_partition_3 {r : Nat} (F : Bundle r) (hle2 : ∀ j : Fin r, F j ≤ 2) :
    ∃ (n2 n1 n0 : Nat)
      (e2 : Fin n2 → Fin r) (e1 : Fin n1 → Fin r) (e0 : Fin n0 → Fin r)
      (cls : Fin r → Sum (Fin n2) (Sum (Fin n1) (Fin n0))),
      n2 + n1 + n0 = r ∧
      Bundle.deg F ≤ 2 * (n2 : Int) + (n1 : Int) ∧
      (∀ a, F (e2 a) = 2) ∧ (∀ a, F (e1 a) = 1) ∧ (∀ a, F (e0 a) ≤ 0) ∧
      (∀ a, cls (e2 a) = Sum.inl a) ∧
      (∀ a, cls (e1 a) = Sum.inr (Sum.inl a)) ∧
      (∀ a, cls (e0 a) = Sum.inr (Sum.inr a)) ∧
      (∀ j, match cls j with
        | Sum.inl a => e2 a = j
        | Sum.inr (Sum.inl a) => e1 a = j
        | Sum.inr (Sum.inr a) => e0 a = j) ∧
      (∀ (g : Fin r → K),
        sumFin g = sumFin (fun a => g (e2 a)) + sumFin (fun a => g (e1 a)) + sumFin (fun a => g (e0 a))) := by
  induction r with
  | zero =>
    refine ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, rfl, Int.le_refl 0,
      fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun j => Fin.elim0 j, fun _ => ?_⟩
    change (0 : K) = ((0 : K) + 0) + 0
    rw [f_zero_add, f_zero_add]
  | succ k ih =>
    let F' : Bundle k := fun j => F j.castSucc
    obtain ⟨n2, n1, n0, e2, e1, e0, cls, hsum, hdeg, h2, h1, h0, hc2, hc1, hc0, hinv, hsplit⟩ :=
      ih F' (fun j => hle2 j.castSucc)
    have hlast_le := hle2 ⟨k, Nat.lt_succ_self k⟩
    by_cases hlast2 : F ⟨k, Nat.lt_succ_self k⟩ = 2
    · let e2' : Fin (n2 + 1) → Fin (k + 1) := fun a =>
        if h : a.val < n2 then (e2 ⟨a.val, h⟩).castSucc else ⟨k, Nat.lt_succ_self k⟩
      let e1' : Fin n1 → Fin (k + 1) := fun a => (e1 a).castSucc
      let e0' : Fin n0 → Fin (k + 1) := fun a => (e0 a).castSucc
      let cls' : Fin (k + 1) → Sum (Fin (n2 + 1)) (Sum (Fin n1) (Fin n0)) := fun j =>
        if h : j.val < k then
          match cls ⟨j.val, h⟩ with
          | Sum.inl a => Sum.inl a.castSucc
          | Sum.inr x => Sum.inr x
        else Sum.inl ⟨n2, Nat.lt_succ_self n2⟩
      refine ⟨n2 + 1, n1, n0, e2', e1', e0', cls', by omega, ?_, ?_, h1, h0, ?_, ?_, ?_, ?_, ?_⟩
      · change sumFinInt F' + F ⟨k, Nat.lt_succ_self k⟩ ≤ 2 * ((n2 + 1 : Nat) : Int) + (n1 : Int)
        have : Bundle.deg F' = sumFinInt F' := rfl
        omega
      · intro a
        by_cases ha : a.val < n2
        · simp [e2', ha]; exact h2 ⟨a.val, ha⟩
        · simp [e2', ha]; exact hlast2
      · intro a
        by_cases ha : a.val < n2
        · have hlt : (e2 ⟨a.val, ha⟩).castSucc.val < k := (e2 ⟨a.val, ha⟩).isLt
          simp only [e2', ha, ↓reduceDIte, cls', hlt]
          have hce : cls ⟨(e2 ⟨a.val, ha⟩).castSucc.val, hlt⟩ = Sum.inl ⟨a.val, ha⟩ := hc2 ⟨a.val, ha⟩
          rw [hce]; congr 1
        · have hae : a = ⟨n2, Nat.lt_succ_self n2⟩ := Fin.ext (by dsimp; have := a.isLt; omega)
          subst hae
          simp [e2', cls']
      · intro a
        have hlt : (e1 a).castSucc.val < k := (e1 a).isLt
        simp only [e1', cls', hlt, ↓reduceDIte]
        have hce : cls ⟨(e1 a).castSucc.val, hlt⟩ = Sum.inr (Sum.inl a) := hc1 a
        rw [hce]
      · intro a
        have hlt : (e0 a).castSucc.val < k := (e0 a).isLt
        simp only [e0', cls', hlt, ↓reduceDIte]
        have hce : cls ⟨(e0 a).castSucc.val, hlt⟩ = Sum.inr (Sum.inr a) := hc0 a
        rw [hce]
      · intro j
        by_cases hj : j.val < k
        · simp only [cls', hj, ↓reduceDIte]
          have hinvj := hinv ⟨j.val, hj⟩
          cases hcj : cls ⟨j.val, hj⟩ with
          | inl a =>
            rw [hcj] at hinvj; dsimp only at hinvj
            apply Fin.ext; simp [e2', a.isLt]; exact congrArg (fun x : Fin k => x.val) hinvj
          | inr x =>
            rw [hcj] at hinvj
            cases x with
            | inl a => dsimp only at hinvj; apply Fin.ext; exact congrArg (fun x : Fin k => x.val) hinvj
            | inr a => dsimp only at hinvj; apply Fin.ext; exact congrArg (fun x : Fin k => x.val) hinvj
        · simp only [cls', hj, ↓reduceDIte]
          have hje : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
          simp [e2', hje]
      · intro g
        change sumFin (fun j : Fin k => g j.castSucc) + g ⟨k, Nat.lt_succ_self k⟩ =
          (sumFin (fun a : Fin n2 => g (e2' a.castSucc)) + g (e2' ⟨n2, Nat.lt_succ_self n2⟩)) +
          sumFin (fun a => g (e1' a)) + sumFin (fun a => g (e0' a))
        rw [hsplit (fun j : Fin k => g j.castSucc)]
        have hc : ∀ a : Fin n2, g (e2' a.castSucc) = g (e2 a).castSucc := by
          intro a; simp [e2', a.isLt]
        have hlast : g (e2' ⟨n2, Nat.lt_succ_self n2⟩) = g ⟨k, Nat.lt_succ_self k⟩ := by simp [e2']
        rw [sumFin_congr hc, hlast]
        let A := sumFin (fun a => g (e2 a).castSucc)
        let B := sumFin (fun a => g (e1 a).castSucc)
        let C := sumFin (fun a => g (e0 a).castSucc)
        let D := g ⟨k, Nat.lt_succ_self k⟩
        change ((A + B) + C) + D = ((A + D) + B) + C
        rw [f_add_assoc (A + B) C D, f_add_comm C D, ← f_add_assoc (A + B) D C,
            f_add_assoc A B D, f_add_comm B D, ← f_add_assoc A D B]
    · by_cases hlast1 : F ⟨k, Nat.lt_succ_self k⟩ = 1
      · let e2' : Fin n2 → Fin (k + 1) := fun a => (e2 a).castSucc
        let e1' : Fin (n1 + 1) → Fin (k + 1) := fun a =>
          if h : a.val < n1 then (e1 ⟨a.val, h⟩).castSucc else ⟨k, Nat.lt_succ_self k⟩
        let e0' : Fin n0 → Fin (k + 1) := fun a => (e0 a).castSucc
        let cls' : Fin (k + 1) → Sum (Fin n2) (Sum (Fin (n1 + 1)) (Fin n0)) := fun j =>
          if h : j.val < k then
            match cls ⟨j.val, h⟩ with
            | Sum.inl a => Sum.inl a
            | Sum.inr (Sum.inl a) => Sum.inr (Sum.inl a.castSucc)
            | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
          else Sum.inr (Sum.inl ⟨n1, Nat.lt_succ_self n1⟩)
        refine ⟨n2, n1 + 1, n0, e2', e1', e0', cls', by omega, ?_, h2, ?_, h0, ?_, ?_, ?_, ?_, ?_⟩
        · change sumFinInt F' + F ⟨k, Nat.lt_succ_self k⟩ ≤ 2 * (n2 : Int) + ((n1 + 1 : Nat) : Int)
          have : Bundle.deg F' = sumFinInt F' := rfl
          omega
        · intro a
          by_cases ha : a.val < n1
          · simp [e1', ha]; exact h1 ⟨a.val, ha⟩
          · simp [e1', ha]; exact hlast1
        · intro a
          have hlt : (e2 a).castSucc.val < k := (e2 a).isLt
          simp only [e2', cls', hlt, ↓reduceDIte]
          have hce : cls ⟨(e2 a).castSucc.val, hlt⟩ = Sum.inl a := hc2 a
          rw [hce]
        · intro a
          by_cases ha : a.val < n1
          · have hlt : (e1 ⟨a.val, ha⟩).castSucc.val < k := (e1 ⟨a.val, ha⟩).isLt
            simp only [e1', ha, ↓reduceDIte, cls', hlt]
            have hce : cls ⟨(e1 ⟨a.val, ha⟩).castSucc.val, hlt⟩ = Sum.inr (Sum.inl ⟨a.val, ha⟩) := hc1 ⟨a.val, ha⟩
            rw [hce]; congr 2
          · have hae : a = ⟨n1, Nat.lt_succ_self n1⟩ := Fin.ext (by dsimp; have := a.isLt; omega)
            subst hae
            simp [e1', cls']
        · intro a
          have hlt : (e0 a).castSucc.val < k := (e0 a).isLt
          simp only [e0', cls', hlt, ↓reduceDIte]
          have hce : cls ⟨(e0 a).castSucc.val, hlt⟩ = Sum.inr (Sum.inr a) := hc0 a
          rw [hce]
        · intro j
          by_cases hj : j.val < k
          · simp only [cls', hj, ↓reduceDIte]
            have hinvj := hinv ⟨j.val, hj⟩
            cases hcj : cls ⟨j.val, hj⟩ with
            | inl a => rw [hcj] at hinvj; dsimp only at hinvj; apply Fin.ext; exact congrArg (fun x : Fin k => x.val) hinvj
            | inr x =>
              rw [hcj] at hinvj
              cases x with
              | inl a =>
                dsimp only at hinvj
                apply Fin.ext; simp [e1', a.isLt]; exact congrArg (fun x : Fin k => x.val) hinvj
              | inr a => dsimp only at hinvj; apply Fin.ext; exact congrArg (fun x : Fin k => x.val) hinvj
          · simp only [cls', hj, ↓reduceDIte]
            have hje : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
            simp [e1', hje]
        · intro g
          change sumFin (fun j : Fin k => g j.castSucc) + g ⟨k, Nat.lt_succ_self k⟩ =
            sumFin (fun a => g (e2' a)) +
            (sumFin (fun a : Fin n1 => g (e1' a.castSucc)) + g (e1' ⟨n1, Nat.lt_succ_self n1⟩)) +
            sumFin (fun a => g (e0' a))
          rw [hsplit (fun j : Fin k => g j.castSucc)]
          have hc : ∀ a : Fin n1, g (e1' a.castSucc) = g (e1 a).castSucc := by
            intro a; simp [e1', a.isLt]
          have hlast : g (e1' ⟨n1, Nat.lt_succ_self n1⟩) = g ⟨k, Nat.lt_succ_self k⟩ := by simp [e1']
          rw [sumFin_congr hc, hlast]
          let A := sumFin (fun a => g (e2 a).castSucc)
          let B := sumFin (fun a => g (e1 a).castSucc)
          let C := sumFin (fun a => g (e0 a).castSucc)
          let D := g ⟨k, Nat.lt_succ_self k⟩
          change ((A + B) + C) + D = (A + (B + D)) + C
          rw [f_add_assoc (A + B) C D, f_add_comm C D, ← f_add_assoc (A + B) D C, f_add_assoc A B D]
      · have hlast0 : F ⟨k, Nat.lt_succ_self k⟩ ≤ 0 := by omega
        let e2' : Fin n2 → Fin (k + 1) := fun a => (e2 a).castSucc
        let e1' : Fin n1 → Fin (k + 1) := fun a => (e1 a).castSucc
        let e0' : Fin (n0 + 1) → Fin (k + 1) := fun a =>
          if h : a.val < n0 then (e0 ⟨a.val, h⟩).castSucc else ⟨k, Nat.lt_succ_self k⟩
        let cls' : Fin (k + 1) → Sum (Fin n2) (Sum (Fin n1) (Fin (n0 + 1))) := fun j =>
          if h : j.val < k then
            match cls ⟨j.val, h⟩ with
            | Sum.inl a => Sum.inl a
            | Sum.inr (Sum.inl a) => Sum.inr (Sum.inl a)
            | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a.castSucc)
          else Sum.inr (Sum.inr ⟨n0, Nat.lt_succ_self n0⟩)
        refine ⟨n2, n1, n0 + 1, e2', e1', e0', cls', by omega, ?_, h2, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change sumFinInt F' + F ⟨k, Nat.lt_succ_self k⟩ ≤ 2 * (n2 : Int) + (n1 : Int)
          have : Bundle.deg F' = sumFinInt F' := rfl
          omega
        · intro a
          by_cases ha : a.val < n0
          · simp [e0', ha]; exact h0 ⟨a.val, ha⟩
          · simp [e0', ha]; exact hlast0
        · intro a
          have hlt : (e2 a).castSucc.val < k := (e2 a).isLt
          simp only [e2', cls', hlt, ↓reduceDIte]
          have hce : cls ⟨(e2 a).castSucc.val, hlt⟩ = Sum.inl a := hc2 a
          rw [hce]
        · intro a
          have hlt : (e1 a).castSucc.val < k := (e1 a).isLt
          simp only [e1', cls', hlt, ↓reduceDIte]
          have hce : cls ⟨(e1 a).castSucc.val, hlt⟩ = Sum.inr (Sum.inl a) := hc1 a
          rw [hce]
        · intro a
          by_cases ha : a.val < n0
          · have hlt : (e0 ⟨a.val, ha⟩).castSucc.val < k := (e0 ⟨a.val, ha⟩).isLt
            simp only [e0', ha, ↓reduceDIte, cls', hlt]
            have hce : cls ⟨(e0 ⟨a.val, ha⟩).castSucc.val, hlt⟩ = Sum.inr (Sum.inr ⟨a.val, ha⟩) := hc0 ⟨a.val, ha⟩
            rw [hce]; congr 2
          · have hae : a = ⟨n0, Nat.lt_succ_self n0⟩ := Fin.ext (by dsimp; have := a.isLt; omega)
            subst hae
            simp [e0', cls']
        · intro j
          by_cases hj : j.val < k
          · simp only [cls', hj, ↓reduceDIte]
            have hinvj := hinv ⟨j.val, hj⟩
            cases hcj : cls ⟨j.val, hj⟩ with
            | inl a => rw [hcj] at hinvj; dsimp only at hinvj; apply Fin.ext; exact congrArg (fun x : Fin k => x.val) hinvj
            | inr x =>
              rw [hcj] at hinvj
              cases x with
              | inl a => dsimp only at hinvj; apply Fin.ext; exact congrArg (fun x : Fin k => x.val) hinvj
              | inr a =>
                dsimp only at hinvj
                apply Fin.ext; simp [e0', a.isLt]; exact congrArg (fun x : Fin k => x.val) hinvj
          · simp only [cls', hj, ↓reduceDIte]
            have hje : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
            simp [e0', hje]
        · intro g
          change sumFin (fun j : Fin k => g j.castSucc) + g ⟨k, Nat.lt_succ_self k⟩ =
            sumFin (fun a => g (e2' a)) + sumFin (fun a => g (e1' a)) +
            (sumFin (fun a : Fin n0 => g (e0' a.castSucc)) + g (e0' ⟨n0, Nat.lt_succ_self n0⟩))
          rw [hsplit (fun j : Fin k => g j.castSucc)]
          have hc : ∀ a : Fin n0, g (e0' a.castSucc) = g (e0 a).castSucc := by
            intro a; simp [e0', a.isLt]
          have hlast : g (e0' ⟨n0, Nat.lt_succ_self n0⟩) = g ⟨k, Nat.lt_succ_self k⟩ := by simp [e0']
          rw [sumFin_congr hc, hlast, f_add_assoc]

/-- An `N × N` matrix with trivial kernel is surjective. -/
theorem matVec_surj_of_ker_trivial {N : Nat} (B : Fin N → Fin N → K)
    (hinj : ∀ x : Fin N → K, matVec B x = (fun _ => 0) → ∀ t, x t = 0)
    (w : Fin N → K) : ∃ c : Fin N → K, matVec B c = w := by
  let Bw : Fin N → Fin (N + 1) → K := fun r idx =>
    if h : idx.val < N then B r ⟨idx.val, h⟩ else -(w r)
  obtain ⟨u, ⟨idx0, hidx0⟩, hu⟩ := exists_nonzero_ker_of_lt (Nat.lt_succ_self N) Bw
  let lam : K := u ⟨N, Nat.lt_succ_self N⟩
  have hlam : lam ≠ 0 := by
    intro h0
    let u' : Fin N → K := fun t => u t.castSucc
    have hu' : matVec B u' = (fun _ => 0) := by
      funext r
      have hr := congrFun hu r
      unfold matVec at hr ⊢
      change sumFin (fun t : Fin N => Bw r t.castSucc * u t.castSucc) +
        Bw r ⟨N, Nat.lt_succ_self N⟩ * lam = 0 at hr
      rw [h0, f_mul_zero, f_add_zero] at hr
      have hc : ∀ t : Fin N, Bw r t.castSucc * u t.castSucc = B r t * u' t := by
        intro t; simp [Bw, u', t.isLt]
      rw [sumFin_congr hc] at hr
      exact hr
    have hall := hinj u' hu'
    by_cases hlt : idx0.val < N
    · exact hidx0 (hall ⟨idx0.val, hlt⟩)
    · have heq : idx0 = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by dsimp; have := idx0.isLt; omega)
      rw [heq] at hidx0
      exact hidx0 h0
  let invl := Field.inv lam
  refine ⟨fun t => invl * u t.castSucc, ?_⟩
  funext r
  have hr := congrFun hu r
  unfold matVec at hr ⊢
  change sumFin (fun t : Fin N => Bw r t.castSucc * u t.castSucc) +
    Bw r ⟨N, Nat.lt_succ_self N⟩ * lam = 0 at hr
  have hbwN : Bw r ⟨N, Nat.lt_succ_self N⟩ = -(w r) := by simp [Bw]
  rw [hbwN] at hr
  have hc : ∀ t : Fin N, B r t * (invl * u t.castSucc) = invl * (Bw r t.castSucc * u t.castSucc) := by
    intro t
    have hbw : Bw r t.castSucc = B r t := by simp [Bw, t.isLt]
    rw [hbw, ← f_mul_assoc, f_mul_comm (B r t) invl, f_mul_assoc]
  rw [sumFin_congr hc, sumFin_smul]
  have hsum : sumFin (fun t : Fin N => Bw r t.castSucc * u t.castSucc) = w r * lam := by
    rw [f_neg_mul] at hr
    have hadd := congrArg (fun z => z + w r * lam) hr
    rw [f_add_assoc, f_add_left_neg, f_add_zero, f_zero_add] at hadd
    exact hadd
  rw [hsum, f_mul_comm (w r) lam, ← f_mul_assoc, f_inv_mul_cancel lam hlam, f_one_mul]

/-- **Half B (Main Theorem)**: The moduli space `G(63/100; 15, 20, 22)` on `P^1_K`
    is non-empty over any field `K`, witnessed by `CS0 = (E0, V0)`. -/
theorem moduli_nonempty_small_alpha :
    ModuliNonEmpty K 15 20 22 63 100 := by
  refine ⟨CS0, ?_⟩
  intro r hr1 hr15 F phi hphi k1 V1 hV1 hV1_in hproper
  -- Helper: phi.apply is injective on H0 K F
  have hphi_inj : ∀ s : H0 K F, (∀ i, phi.apply s i = HPoly.zero) → (∀ j, s j = HPoly.zero) := by
    intro s hs j
    let s0 : (j : Fin r) → HPoly K (F j + 0) := fun j =>
      ⟨(s j).coeff, fun k hk => (s j).support k (by cases hk with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr (by omega))⟩
    have hs0 : ∀ i : Fin 15, phi.applyShift 0 s0 i = HPoly.zero := by
      intro i
      apply HPoly.ext; intro k
      exact congrArg (fun p => p.coeff k) (hs i)
    have hres := hphi 0 s0 hs0 j
    apply HPoly.ext; intro k
    exact congrArg (fun p => p.coeff k) hres
  -- Step 1: Every F j ≤ 2
  have hF_le2 : ∀ j : Fin r, F j ≤ 2 := by
    intro j0
    apply Classical.byContradiction
    intro hgt
    let d : Int := -(F j0)
    let s : (j : Fin r) → HPoly K (F j + d) := fun j =>
      if h : j = j0 then
        ⟨fun k => if k = 0 then 1 else 0, fun k hk => by
          have h0 : F j + d = 0 := by subst h; dsimp [d]; omega
          have hne : k ≠ 0 := by cases hk with | inl h1 => omega | inr h1 => omega
          simp [hne]⟩
      else HPoly.zero
    have hs0 : ∀ i : Fin 15, phi.applyShift d s i = HPoly.zero := by
      intro i
      apply HPoly.ext; intro k
      change sumFin (fun j : Fin r => polyMul (phi i j).coeff (s j).coeff k) = 0
      apply sumFin_eq_zero_of_all
      intro j
      by_cases hj : j = j0
      · subst hj
        have hE0_le2 : (CS0 (K := K)).E i ≤ 2 := by
          change E0 i ≤ 2; dsimp [E0]; by_cases h5 : i.val < 5 <;> simp [h5]
        have hphi0 : (phi i j).coeff = polyZero := funext (fun t => (phi i j).support t (Or.inl (by omega)))
        rw [hphi0, polyMul_zero_left]; rfl
      · have hsz : (s j).coeff = polyZero := by funext t; simp [s, hj, HPoly.zero]
        rw [hsz, polyMul_zero_right]; rfl
    have hbad := congrArg (fun p => p.coeff 0) (hphi d s hs0 j0)
    simp [s, HPoly.zero] at hbad
    exact f_one_ne_zero hbad
  -- Step 2: Partition Fin r into J2 (F = 2), J1 (F = 1), J0 (F ≤ 0)
  obtain ⟨n2, n1, n0, e2, e1, e0, cls, hsum, hdeg_le, he2, he1, he0, hce2, hce1, hce0, hcls_inv, hsplit⟩ :=
    fin_partition_3 (K := K) F hF_le2
  -- Step 3: n2 ≤ 5
  have hn2_le5 : n2 ≤ 5 := by
    apply Classical.byContradiction
    intro hgt5
    let A : Fin 5 → Fin n2 → K := fun i a => (phi ⟨i.val, by omega⟩ (e2 a)).coeff 0
    obtain ⟨x, ⟨a0, ha0⟩, hx⟩ := exists_nonzero_ker_of_lt (by omega : 5 < n2) A
    let s : (j : Fin r) → HPoly K (F j + (-2)) := fun j =>
      match hcj : cls j with
      | Sum.inl a =>
        ⟨fun k => if k = 0 then x a else 0, fun k hk => by
          have hFj : F j = 2 := by
            have hinv := hcls_inv j; rw [hcj] at hinv; rw [← hinv]; exact he2 a
          have hne : k ≠ 0 := by cases hk with | inl h1 => omega | inr h1 => omega
          simp [hne]⟩
      | Sum.inr _ => HPoly.zero
    have hs_e2 : ∀ (a : Fin n2) (k : Nat), (s (e2 a)).coeff k = if k = 0 then x a else 0 := by
      intro a k; dsimp [s]
      split
      · rename_i a' ha'; rw [hce2 a] at ha'; cases ha'; rfl
      · rename_i _ ha'; rw [hce2 a] at ha'; cases ha'
    have hs_e1 : ∀ (a : Fin n1) (k : Nat), (s (e1 a)).coeff k = 0 := by
      intro a k; dsimp [s]
      split
      · rename_i _ ha'; rw [hce1 a] at ha'; cases ha'
      · rfl
    have hs_e0 : ∀ (a : Fin n0) (k : Nat), (s (e0 a)).coeff k = 0 := by
      intro a k; dsimp [s]
      split
      · rename_i _ ha'; rw [hce0 a] at ha'; cases ha'
      · rfl
    have hs0 : ∀ i : Fin 15, phi.applyShift (-2) s i = HPoly.zero := by
      intro i
      apply HPoly.ext; intro k
      change sumFin (fun j : Fin r => polyMul (phi i j).coeff (s j).coeff k) = 0
      rw [hsplit]
      have hz1 : sumFin (fun a : Fin n1 => polyMul (phi i (e1 a)).coeff (s (e1 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => by
          have hz : (s (e1 a)).coeff = polyZero := funext (hs_e1 a)
          rw [hz, polyMul_zero_right]; rfl)
      have hz0 : sumFin (fun a : Fin n0 => polyMul (phi i (e0 a)).coeff (s (e0 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => by
          have hz : (s (e0 a)).coeff = polyZero := funext (hs_e0 a)
          rw [hz, polyMul_zero_right]; rfl)
      rw [hz1, hz0, f_add_zero, f_add_zero]
      by_cases hi5 : i.val < 5
      · by_cases hk0 : k = 0
        · subst hk0
          have hrow := congrFun hx ⟨i.val, hi5⟩
          unfold matVec at hrow
          have hterm : ∀ a : Fin n2, polyMul (phi i (e2 a)).coeff (s (e2 a)).coeff 0 = A ⟨i.val, hi5⟩ a * x a := by
            intro a
            unfold polyMul
            change (0 : K) + (phi i (e2 a)).coeff 0 * (s (e2 a)).coeff 0 = A ⟨i.val, hi5⟩ a * x a
            rw [f_zero_add, hs_e2 a 0]
            rfl
          rw [sumFin_congr hterm]
          exact hrow
        · apply sumFin_eq_zero_of_all
          intro a
          have hb1 : HasDegBound (phi i (e2 a)).coeff 0 := fun t ht => by
            apply (phi i (e2 a)).support t
            right
            have hE0i : (CS0 (K := K)).E i = 2 := by change E0 i = 2; dsimp [E0]; simp [hi5]
            rw [hE0i, he2 a]; omega
          have hb2 : HasDegBound (s (e2 a)).coeff 0 := fun t ht => by
            rw [hs_e2 a t]; simp [show t ≠ 0 by omega]
          exact hasDegBound_mul hb1 hb2 k (by omega)
      · apply sumFin_eq_zero_of_all
        intro a
        have hE0i : (CS0 (K := K)).E i = 1 := by change E0 i = 1; dsimp [E0]; simp [hi5]
        have hphi0 : (phi i (e2 a)).coeff = polyZero := funext (fun t =>
          (phi i (e2 a)).support t (Or.inl (by rw [hE0i, he2 a]; omega)))
        rw [hphi0, polyMul_zero_left]; rfl
    have hbad := congrArg (fun p => p.coeff 0) (hphi (-2) s hs0 (e2 a0))
    rw [hs_e2 a0 0] at hbad
    exact ha0 hbad
  -- Step 4: Extract matrix M : Fin k1 → Fin 22 → K with phi.apply (V1 t) = H0.linComb V0 (M t)
  have hM_ex : ∃ M : Fin k1 → Fin 22 → K, ∀ t : Fin k1, phi.apply (V1 t) = H0.linComb V0 (M t) := by
    refine ⟨fun t => Classical.choose (hV1_in t), fun t => funext (Classical.choose_spec (hV1_in t))⟩
  obtain ⟨M, hM⟩ := hM_ex
  have hphi_lc : ∀ (c : Fin k1 → K) (i : Fin 15) (k : Nat),
      (phi.apply (H0.linComb V1 c) i).coeff k =
      (H0.linComb (V0 (K := K)) (fun u => sumFin (fun t => c t * M t u)) i).coeff k := by
    intro c i k
    change sumFin (fun j : Fin r => polyMul (phi i j).coeff
      (H0.linComb V1 c j).coeff k) =
      sumFin (fun u : Fin 22 => (sumFin (fun t : Fin k1 => c t * M t u)) * (V0 (K := K) u i).coeff k)
    have hlhs : sumFin (fun j : Fin r => polyMul (phi i j).coeff (H0.linComb V1 c j).coeff k) =
        sumFin (fun t : Fin k1 => c t * (phi.apply (V1 t) i).coeff k) := by
      have hterm : ∀ j : Fin r,
          polyMul (phi i j).coeff (H0.linComb V1 c j).coeff k =
          sumFin (fun t : Fin k1 => c t * polyMul (phi i j).coeff (V1 t j).coeff k) := by
        intro j
        unfold polyMul
        have hstep : ∀ a : Fin (k + 1),
            (phi i j).coeff a.val * (H0.linComb V1 c j).coeff (k - a.val) =
            sumFin (fun t : Fin k1 => c t * ((phi i j).coeff a.val * (V1 t j).coeff (k - a.val))) := by
          intro a
          change (phi i j).coeff a.val * sumFin (fun t : Fin k1 => c t * (V1 t j).coeff (k - a.val)) = _
          rw [← sumFin_smul]
          exact sumFin_congr (fun t => by
            rw [← f_mul_assoc, f_mul_comm ((phi i j).coeff a.val) (c t), f_mul_assoc])
        rw [sumFin_congr hstep, sumFin_comm]
        exact sumFin_congr (fun t => sumFin_smul (c t) (fun a => (phi i j).coeff a.val * (V1 t j).coeff (k - a.val)))
      rw [sumFin_congr hterm, sumFin_comm]
      exact sumFin_congr (fun t => sumFin_smul (c t) (fun j => polyMul (phi i j).coeff (V1 t j).coeff k))
    rw [hlhs]
    have hsub : ∀ t : Fin k1, c t * (phi.apply (V1 t) i).coeff k =
        sumFin (fun u : Fin 22 => (c t * M t u) * (V0 (K := K) u i).coeff k) := by
      intro t
      rw [hM t]
      change c t * sumFin (fun u : Fin 22 => M t u * (V0 (K := K) u i).coeff k) = _
      rw [← sumFin_smul]
      exact sumFin_congr (fun u => (f_mul_assoc (c t) (M t u) _).symm)
    rw [sumFin_congr hsub, sumFin_comm]
    exact sumFin_congr (fun u => by
      rw [← sumFin_mul_right])
  -- Step 5: k1 ≤ 22
  have hk1_le22 : k1 ≤ 22 := by
    apply Classical.byContradiction
    intro hgt22
    let MT : Fin 22 → Fin k1 → K := fun u t => M t u
    obtain ⟨c, ⟨t0, ht0⟩, hc⟩ := exists_nonzero_ker_of_lt (by omega : 22 < k1) MT
    have hphiz : ∀ i : Fin 15, phi.apply (H0.linComb V1 c) i = HPoly.zero := by
      intro i; apply HPoly.ext; intro k
      rw [hphi_lc c i k]
      change sumFin (fun u : Fin 22 => (sumFin (fun t : Fin k1 => c t * M t u)) * (V0 (K := K) u i).coeff k) = 0
      apply sumFin_eq_zero_of_all; intro u
      have hu := congrFun hc u
      unfold matVec at hu
      have hcomm : sumFin (fun t : Fin k1 => c t * M t u) = sumFin (fun t : Fin k1 => MT u t * c t) :=
        sumFin_congr (fun t => f_mul_comm (c t) (M t u))
      rw [hcomm, hu, f_zero_mul]
    exact ht0 (hV1 c (hphi_inj _ hphiz) t0)
  -- Step 6: Case r = 15 closes immediately
  by_cases hr_eq15 : r = 15
  · subst hr_eq15
    have hdeg20 : Bundle.deg F ≤ 20 := by omega
    rcases hproper with hlt | hlt | hlt
    · omega
    · omega
    · omega
  -- Step 7: Now 1 ≤ r ≤ 14. Split ker of C : Fin 10 → Fin n1 → K
  have hr_le14 : r ≤ 14 := by omega
  let C : Fin 10 → Fin n1 → K := fun l b => (phi ⟨5 + l.val, by omega⟩ (e1 b)).coeff 0
  obtain ⟨m, s, hms, P1, P2, hP1, hP2, hdecomp⟩ := exists_ker_split C
  -- Decompose x-part and y-part of V1 t on J1 via P1, P2
  have hdec_x : ∃ (ax : Fin k1 → Fin m → K) (bx : Fin k1 → Fin s → K),
      ∀ (t : Fin k1) (j : Fin n1), (V1 t (e1 j)).coeff 0 = linComb P1 (ax t) j + linComb P2 (bx t) j := by
    refine ⟨fun t => Classical.choose (hdecomp (fun j => (V1 t (e1 j)).coeff 0)),
            fun t => Classical.choose (Classical.choose_spec (hdecomp (fun j => (V1 t (e1 j)).coeff 0))),
            fun t => Classical.choose_spec (Classical.choose_spec (hdecomp (fun j => (V1 t (e1 j)).coeff 0)))⟩
  have hdec_y : ∃ (ay : Fin k1 → Fin m → K) (by_ : Fin k1 → Fin s → K),
      ∀ (t : Fin k1) (j : Fin n1), (V1 t (e1 j)).coeff 1 = linComb P1 (ay t) j + linComb P2 (by_ t) j := by
    refine ⟨fun t => Classical.choose (hdecomp (fun j => (V1 t (e1 j)).coeff 1)),
            fun t => Classical.choose (Classical.choose_spec (hdecomp (fun j => (V1 t (e1 j)).coeff 1))),
            fun t => Classical.choose_spec (Classical.choose_spec (hdecomp (fun j => (V1 t (e1 j)).coeff 1)))⟩
  obtain ⟨ax, bx, haxbx⟩ := hdec_x
  obtain ⟨ay, by_, hayby⟩ := hdec_y
  -- Projection matrix Proj : Fin (n0 + s + s) → Fin k1 → K
  let Proj : Fin (n0 + s + s) → Fin k1 → K := fun row t =>
    if h1 : row.val < n0 then (V1 t (e0 ⟨row.val, h1⟩)).coeff 0
    else if h2 : row.val < n0 + s then bx t ⟨row.val - n0, by omega⟩
    else by_ t ⟨row.val - n0 - s, by omega⟩
  -- Key lemma: if matVec Proj c = 0, then v = H0.linComb V1 c vanishes on J0,
  -- its J1-part lies in ker C, and phi.apply v lies in W = span(s1, s2)!
  have ker_Proj_in_W : ∀ c : Fin k1 → K, matVec Proj c = (fun _ => 0) →
      let v := H0.linComb V1 c
      let coef : Fin 22 → K := fun u => sumFin (fun t => c t * M t u)
      (∀ a : Fin n0, v (e0 a) = HPoly.zero) ∧
      (∀ j : Fin n1,
        (v (e1 j)).coeff 0 = linComb P1 (fun a => sumFin (fun t => c t * ax t a)) j ∧
        (v (e1 j)).coeff 1 = linComb P1 (fun a => sumFin (fun t => c t * ay t a)) j) ∧
      (∀ l : Fin 10, coef ⟨2 + 2 * l.val, by omega⟩ = 0 ∧ coef ⟨2 + 2 * l.val + 1, by omega⟩ = 0) ∧
      (∀ (i : Fin 5) (k : Nat),
        (phi.apply v ⟨i.val, by omega⟩).coeff k =
          coef ⟨0, by omega⟩ * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff k +
          coef ⟨1, by omega⟩ * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff k) ∧
      (coef ⟨0, by omega⟩ = 0 → coef ⟨1, by omega⟩ = 0 → ∀ t, c t = 0) := by
    intro c hc
    dsimp only
    let v := H0.linComb V1 c
    let coef : Fin 22 → K := fun u => sumFin (fun t => c t * M t u)
    have hv_e0 : ∀ a : Fin n0, v (e0 a) = HPoly.zero := by
      intro a
      apply HPoly.ext; intro k
      by_cases hk0 : k = 0
      · subst hk0
        have hr := congrFun hc ⟨a.val, by omega⟩
        unfold matVec at hr
        have hterm : ∀ t : Fin k1, c t * (V1 t (e0 a)).coeff 0 = Proj ⟨a.val, by omega⟩ t * c t := by
          intro t; simp [Proj, a.isLt, f_mul_comm]
        change sumFin (fun t : Fin k1 => c t * (V1 t (e0 a)).coeff 0) = 0
        rw [sumFin_congr hterm]
        exact hr
      · exact (v (e0 a)).support k (by
          have hFa := he0 a
          by_cases hneg : F (e0 a) < 0
          · exact Or.inl hneg
          · exact Or.inr (by omega))
    have hv_e1 : ∀ j : Fin n1,
        (v (e1 j)).coeff 0 = linComb P1 (fun a => sumFin (fun t => c t * ax t a)) j ∧
        (v (e1 j)).coeff 1 = linComb P1 (fun a => sumFin (fun t => c t * ay t a)) j := by
      intro j
      constructor
      · change sumFin (fun t : Fin k1 => c t * (V1 t (e1 j)).coeff 0) = _
        have hterm : ∀ t : Fin k1, c t * (V1 t (e1 j)).coeff 0 =
            c t * linComb P1 (ax t) j + c t * linComb P2 (bx t) j := by
          intro t; rw [haxbx t j, f_left_distrib]
        rw [sumFin_congr hterm, sumFin_add]
        have hbx0 : sumFin (fun t : Fin k1 => c t * linComb P2 (bx t) j) = 0 := by
          have hswap : sumFin (fun t : Fin k1 => c t * linComb P2 (bx t) j) =
              sumFin (fun b : Fin s => (sumFin (fun t : Fin k1 => bx t b * c t)) * P2 b j) := by
            have h1 : ∀ t : Fin k1, c t * linComb P2 (bx t) j =
                sumFin (fun b : Fin s => (bx t b * c t) * P2 b j) := by
              intro t; unfold linComb; rw [← sumFin_smul]
              exact sumFin_congr (fun b => by
                rw [← f_mul_assoc, f_mul_comm (c t) (bx t b)])
            rw [sumFin_congr h1, sumFin_comm]
            exact sumFin_congr (fun b => sumFin_mul_right _ _)
          rw [hswap]
          apply sumFin_eq_zero_of_all; intro b
          have hr := congrFun hc ⟨n0 + b.val, by omega⟩
          unfold matVec at hr
          have hpr : ∀ t : Fin k1, Proj ⟨n0 + b.val, by omega⟩ t * c t = bx t b * c t := by
            intro t
            have h1 : ¬ (n0 + b.val < n0) := by omega
            have h2 : n0 + b.val < n0 + s := by omega
            simp only [Proj, h1, h2, ↓reduceDIte]
            congr 2; apply Fin.ext; dsimp; omega
          rw [sumFin_congr hpr] at hr
          rw [hr, f_zero_mul]
        rw [hbx0, f_add_zero]
        unfold linComb
        have h1 : ∀ t : Fin k1, c t * sumFin (fun a : Fin m => ax t a * P1 a j) =
            sumFin (fun a : Fin m => (c t * ax t a) * P1 a j) := by
          intro t; rw [← sumFin_smul]
          exact sumFin_congr (fun a => (f_mul_assoc (c t) (ax t a) _).symm)
        rw [sumFin_congr h1, sumFin_comm]
        exact sumFin_congr (fun a => sumFin_mul_right _ _)
      · change sumFin (fun t : Fin k1 => c t * (V1 t (e1 j)).coeff 1) = _
        have hterm : ∀ t : Fin k1, c t * (V1 t (e1 j)).coeff 1 =
            c t * linComb P1 (ay t) j + c t * linComb P2 (by_ t) j := by
          intro t; rw [hayby t j, f_left_distrib]
        rw [sumFin_congr hterm, sumFin_add]
        have hby0 : sumFin (fun t : Fin k1 => c t * linComb P2 (by_ t) j) = 0 := by
          have hswap : sumFin (fun t : Fin k1 => c t * linComb P2 (by_ t) j) =
              sumFin (fun b : Fin s => (sumFin (fun t : Fin k1 => by_ t b * c t)) * P2 b j) := by
            have h1 : ∀ t : Fin k1, c t * linComb P2 (by_ t) j =
                sumFin (fun b : Fin s => (by_ t b * c t) * P2 b j) := by
              intro t; unfold linComb; rw [← sumFin_smul]
              exact sumFin_congr (fun b => by
                rw [← f_mul_assoc, f_mul_comm (c t) (by_ t b)])
            rw [sumFin_congr h1, sumFin_comm]
            exact sumFin_congr (fun b => sumFin_mul_right _ _)
          rw [hswap]
          apply sumFin_eq_zero_of_all; intro b
          have hr := congrFun hc ⟨n0 + s + b.val, by omega⟩
          unfold matVec at hr
          have hpr : ∀ t : Fin k1, Proj ⟨n0 + s + b.val, by omega⟩ t * c t = by_ t b * c t := by
            intro t
            have h1 : ¬ (n0 + s + b.val < n0) := by omega
            have h2 : ¬ (n0 + s + b.val < n0 + s) := by omega
            simp only [Proj, h1, h2, ↓reduceDIte]
            congr 2; apply Fin.ext; dsimp; omega
          rw [sumFin_congr hpr] at hr
          rw [hr, f_zero_mul]
        rw [hby0, f_add_zero]
        unfold linComb
        have h1 : ∀ t : Fin k1, c t * sumFin (fun a : Fin m => ay t a * P1 a j) =
            sumFin (fun a : Fin m => (c t * ay t a) * P1 a j) := by
          intro t; rw [← sumFin_smul]
          exact sumFin_congr (fun a => (f_mul_assoc (c t) (ay t a) _).symm)
        rw [sumFin_congr h1, sumFin_comm]
        exact sumFin_congr (fun a => sumFin_mul_right _ _)
    have hphi_lo : ∀ (l : Fin 10) (k : Nat), (phi.apply v ⟨5 + l.val, by omega⟩).coeff k = 0 := by
      intro l k
      change sumFin (fun j : Fin r => polyMul (phi ⟨5 + l.val, by omega⟩ j).coeff (v j).coeff k) = 0
      rw [hsplit]
      have hz2 : sumFin (fun a : Fin n2 => polyMul (phi ⟨5 + l.val, by omega⟩ (e2 a)).coeff (v (e2 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => by
          have hE0l : (CS0 (K := K)).E ⟨5 + l.val, by omega⟩ = 1 := by change E0 _ = 1; dsimp [E0]; split <;> omega
          have hphi0 : (phi ⟨5 + l.val, by omega⟩ (e2 a)).coeff = polyZero := funext (fun t =>
            (phi ⟨5 + l.val, by omega⟩ (e2 a)).support t (Or.inl (by rw [hE0l, he2 a]; omega)))
          rw [hphi0, polyMul_zero_left]; rfl)
      have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨5 + l.val, by omega⟩ (e0 a)).coeff (v (e0 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => by
          rw [hv_e0 a]; change polyMul _ polyZero k = 0; rw [polyMul_zero_right]; rfl)
      rw [hz2, hz0, f_zero_add, f_add_zero]
      -- On J1, phi (5+l) (e1 j) is constant C l j!
      have hconst : ∀ j : Fin n1, polyMul (phi ⟨5 + l.val, by omega⟩ (e1 j)).coeff (v (e1 j)).coeff k =
          C l j * (v (e1 j)).coeff k := by
        intro j
        unfold polyMul
        rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩]
        · simp [C]
        · intro a ha
          have ha_pos : 0 < a.val := by
            have hne : a.val ≠ 0 := fun h => ha (Fin.ext h)
            omega
          have hE0l : (CS0 (K := K)).E ⟨5 + l.val, by omega⟩ = 1 := by change E0 _ = 1; dsimp [E0]; split <;> omega
          have h0 : (phi ⟨5 + l.val, by omega⟩ (e1 j)).coeff a.val = 0 :=
            (phi ⟨5 + l.val, by omega⟩ (e1 j)).support a.val (Or.inr (by rw [hE0l, he1 j]; omega))
          rw [h0, f_zero_mul]
      rw [sumFin_congr hconst]
      by_cases hk0 : k = 0
      · subst hk0
        have heq : sumFin (fun j : Fin n1 => C l j * (v (e1 j)).coeff 0) =
            matVec C (linComb P1 (fun a => sumFin (fun t => c t * ax t a))) l :=
          sumFin_congr (fun j => by rw [(hv_e1 j).1])
        rw [heq, matVec_linComb]
        exact sumFin_eq_zero_of_all (fun a => by rw [congrFun (hP1 a) l, f_mul_zero])
      · by_cases hk1 : k = 1
        · subst hk1
          have heq : sumFin (fun j : Fin n1 => C l j * (v (e1 j)).coeff 1) =
              matVec C (linComb P1 (fun a => sumFin (fun t => c t * ay t a))) l :=
            sumFin_congr (fun j => by rw [(hv_e1 j).2])
          rw [heq, matVec_linComb]
          exact sumFin_eq_zero_of_all (fun a => by rw [congrFun (hP1 a) l, f_mul_zero])
        · exact sumFin_eq_zero_of_all (fun j => by
            have h0 : (v (e1 j)).coeff k = 0 := (v (e1 j)).support k (Or.inr (by rw [he1 j]; omega))
            rw [h0, f_mul_zero])
    have hcoef_lo : ∀ l : Fin 10, coef ⟨2 + 2 * l.val, by omega⟩ = 0 ∧ coef ⟨2 + 2 * l.val + 1, by omega⟩ = 0 := by
      intro l
      have hlow := V0_linComb_low coef l
      constructor
      · rw [← hlow.1, ← hphi_lc c ⟨5 + l.val, by omega⟩ 0]; exact hphi_lo l 0
      · rw [← hlow.2, ← hphi_lc c ⟨5 + l.val, by omega⟩ 1]; exact hphi_lo l 1
    have hphi_W : ∀ (i : Fin 5) (k : Nat),
        (phi.apply v ⟨i.val, by omega⟩).coeff k =
          coef ⟨0, by omega⟩ * (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff k +
          coef ⟨1, by omega⟩ * (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff k := by
      intro i k
      rw [hphi_lc c ⟨i.val, by omega⟩ k]
      exact V0_linComb_in_W coef hcoef_lo i k
    refine ⟨hv_e0, hv_e1, hcoef_lo, hphi_W, ?_⟩
    intro hc0 hc1
    have hphiz : ∀ i : Fin 15, phi.apply v i = HPoly.zero := by
      intro i; apply HPoly.ext; intro k
      by_cases hi5 : i.val < 5
      · have h := hphi_W ⟨i.val, hi5⟩ k
        dsimp only [coef] at h
        rw [hc0, hc1, f_zero_mul, f_zero_mul, f_zero_add] at h
        exact h
      · have heq : i = ⟨5 + (i.val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hphi_lo ⟨i.val - 5, by omega⟩ k
    exact hV1 c (hphi_inj v hphiz)
  -- Step 8: k1 ≤ n0 + 2 * s + 2
  have hk1_le : k1 ≤ n0 + 2 * s + 2 := by
    apply Classical.byContradiction
    intro hgt
    let Proj2 : Fin (n0 + s + s + 2) → Fin k1 → K := fun row t =>
      if h : row.val < n0 + s + s then Proj ⟨row.val, h⟩ t
      else if row.val = n0 + s + s then M t ⟨0, by omega⟩
      else M t ⟨1, by omega⟩
    obtain ⟨c, ⟨t0, ht0⟩, hc⟩ := exists_nonzero_ker_of_lt (by omega : n0 + s + s + 2 < k1) Proj2
    have hProj0 : matVec Proj c = (fun _ => 0) := by
      funext row
      have hr := congrFun hc ⟨row.val, by omega⟩
      unfold matVec at hr ⊢
      have hterm : ∀ t : Fin k1, Proj2 ⟨row.val, by omega⟩ t * c t = Proj row t * c t := by
        intro t; simp [Proj2, row.isLt]
      rw [sumFin_congr hterm] at hr
      exact hr
    have hcoef0 : sumFin (fun t : Fin k1 => c t * M t ⟨0, by omega⟩) = 0 := by
      have hr := congrFun hc ⟨n0 + s + s, by omega⟩
      unfold matVec at hr
      have hterm : ∀ t : Fin k1, Proj2 ⟨n0 + s + s, by omega⟩ t * c t = c t * M t ⟨0, by omega⟩ := by
        intro t; simp [Proj2, f_mul_comm]
      rw [sumFin_congr hterm] at hr; exact hr
    have hcoef1 : sumFin (fun t : Fin k1 => c t * M t ⟨1, by omega⟩) = 0 := by
      have hr := congrFun hc ⟨n0 + s + s + 1, by omega⟩
      unfold matVec at hr
      have hterm : ∀ t : Fin k1, Proj2 ⟨n0 + s + s + 1, by omega⟩ t * c t = c t * M t ⟨1, by omega⟩ := by
        intro t
        have h1 : ¬ (n0 + s + s + 1 < n0 + s + s) := by omega
        simp [Proj2, h1, f_mul_comm]
      rw [sumFin_congr hterm] at hr; exact hr
    exact ht0 ((ker_Proj_in_W c hProj0).2.2.2.2 hcoef0 hcoef1 t0)
  -- Step 9: Check if 8 * deg F + 5 * k1 ≤ 18 * r - 1
  by_cases hD : 8 * Bundle.deg F + 5 * (k1 : Int) ≤ 18 * (r : Int) - 1
  · omega
  -- Otherwise 8 * deg F + 5 * k1 ≥ 18 * r, so 5 * k1 ≥ 2 * n2 + 10 * m + 10 * s + 18 * n0
  have hineq : 5 * (k1 : Int) ≥ 2 * (n2 : Int) + 10 * (m : Int) + 10 * (s : Int) + 18 * (n0 : Int) := by omega
  -- Helper: when n0 = 0 and m = 0, any c with matVec Proj c = 0 has v supported ONLY on J2
  -- Case A: k1 ≤ n0 + 2 * s → forces n0 = 0, m = 0, n2 = 0, k1 = 2 * s, s ≥ 1
  by_cases hcaseA : k1 ≤ n0 + 2 * s
  · have hn0_0 : n0 = 0 := by omega
    have hm_0 : m = 0 := by omega
    have hn2_0 : n2 = 0 := by omega
    have hs_pos : 0 < s := by omega
    have hk1_eq : k1 = 2 * s := by omega
    -- Form (2*s) × (2*s) matrix B from bx, by_
    let B : Fin (2 * s) → Fin (2 * s) → K := fun row t =>
      if h : row.val < s then bx ⟨t.val, by omega⟩ ⟨row.val, h⟩
      else by_ ⟨t.val, by omega⟩ ⟨row.val - s, by omega⟩
    have hB_inj : ∀ x : Fin (2 * s) → K, matVec B x = (fun _ => 0) → ∀ t, x t = 0 := by
      intro x hx
      let c : Fin k1 → K := fun t => x ⟨t.val, by omega⟩
      have hProj0 : matVec Proj c = (fun _ => 0) := by
        funext row
        have hr := congrFun hx ⟨row.val, by omega⟩
        unfold matVec at hr ⊢
        have hterm : ∀ t : Fin k1, Proj row t * c t = B ⟨row.val, by omega⟩ ⟨t.val, by omega⟩ * x ⟨t.val, by omega⟩ := by
          intro t
          have hnot0 : ¬ (row.val < n0) := by omega
          by_cases hls : row.val < s
          · have h2 : row.val < n0 + s := by omega
            simp only [Proj, hnot0, h2, ↓reduceDIte, B, hls]
            congr 2; apply Fin.ext; dsimp; omega
          · have h2 : ¬ (row.val < n0 + s) := by omega
            simp only [Proj, hnot0, h2, ↓reduceDIte, B, hls]
            congr 2; apply Fin.ext; dsimp; omega
        rw [sumFin_congr hterm]
        subst hk1_eq; exact hr
      have hv_e1 := (ker_Proj_in_W c hProj0).2.1
      have hv0 : ∀ j : Fin r, H0.linComb V1 c j = HPoly.zero := by
        intro j
        cases hcj : cls j with
        | inl a => exact absurd a.isLt (by omega)
        | inr y =>
          cases y with
          | inl a =>
            have hinv := hcls_inv j; rw [hcj] at hinv; rw [← hinv]
            apply HPoly.ext; intro k
            by_cases hk0 : k = 0
            · subst hk0; rw [(hv_e1 a).1]; unfold linComb
              exact sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
            · by_cases hk1 : k = 1
              · subst hk1; rw [(hv_e1 a).2]; unfold linComb
                exact sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
              · exact (H0.linComb V1 c (e1 a)).support k (Or.inr (by rw [he1 a]; omega))
          | inr a => exact absurd a.isLt (by omega)
      intro t
      exact hV1 c hv0 ⟨t.val, by omega⟩
    -- Surjectivity of B gives cx, cy hitting (e_0, 0) and (0, e_0)
    let wx : Fin (2 * s) → K := fun row => if row.val = 0 then 1 else 0
    let wy : Fin (2 * s) → K := fun row => if row.val = s then 1 else 0
    obtain ⟨cx0, hcx0⟩ := matVec_surj_of_ker_trivial B hB_inj wx
    obtain ⟨cy0, hcy0⟩ := matVec_surj_of_ker_trivial B hB_inj wy
    let cx : Fin k1 → K := fun t => cx0 ⟨t.val, by omega⟩
    let cy : Fin k1 → K := fun t => cy0 ⟨t.val, by omega⟩
    -- Vector p0 = P2 0 : Fin n1 → K has matVec C p0 ≠ 0
    let p0 : Fin n1 → K := P2 ⟨0, hs_pos⟩
    let c_col : Fin 10 → K := matVec C p0
    have hc_nz : ∃ l : Fin 10, c_col l ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have hc0 : matVec C p0 = (fun _ => 0) :=
        funext (fun l => Classical.byContradiction (fun hl => hno ⟨l, hl⟩))
      let e0s : Fin s → K := fun b => if b.val = 0 then 1 else 0
      have hlc : linComb P2 e0s = p0 := by
        funext j; unfold linComb
        rw [sumFin_single ⟨0, hs_pos⟩]
        · simp [e0s, p0, f_one_mul]
        · intro b hb
          have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
          simp [e0s, hne, f_zero_mul]
      rw [← hlc] at hc0
      have hbad := hP2 e0s hc0 ⟨0, hs_pos⟩
      simp [e0s] at hbad
      exact f_one_ne_zero hbad
    let u : Fin 5 → HPoly K 1 := fun i =>
      ⟨fun k => sumFin (fun j : Fin n1 => p0 j * (phi ⟨i.val, by omega⟩ (e1 j)).coeff k),
       fun k hk => sumFin_eq_zero_of_all (fun j => by
         have hE0i : (CS0 (K := K)).E ⟨i.val, by omega⟩ = 2 := by change E0 _ = 2; dsimp [E0]; simp [i.isLt]
         have h0 : (phi ⟨i.val, by omega⟩ (e1 j)).coeff k = 0 :=
           (phi ⟨i.val, by omega⟩ (e1 j)).support k (Or.inr (by rw [hE0i, he1 j]; cases hk with | inl h => omega | inr h => omega))
         rw [h0, f_mul_zero])⟩
    -- Check H0.linComb V1 cx on e1 j equals p0 j * hpolyX, and for cy equals p0 j * hpolyY
    have hlin_p0 : ∀ (cc : Fin (2 * s) → K) (w : Fin (2 * s) → K), matVec B cc = w →
        ∀ j : Fin n1,
          (H0.linComb V1 (fun t => cc ⟨t.val, by omega⟩) (e1 j)).coeff 0 =
            sumFin (fun b : Fin s => w ⟨b.val, by omega⟩ * P2 b j) ∧
          (H0.linComb V1 (fun t => cc ⟨t.val, by omega⟩) (e1 j)).coeff 1 =
            sumFin (fun b : Fin s => w ⟨s + b.val, by omega⟩ * P2 b j) := by
      intro cc w hw j
      constructor
      · change sumFin (fun t : Fin k1 => cc ⟨t.val, by omega⟩ * (V1 t (e1 j)).coeff 0) = _
        have hterm : ∀ t : Fin k1, cc ⟨t.val, by omega⟩ * (V1 t (e1 j)).coeff 0 =
            sumFin (fun b : Fin s => (bx t b * cc ⟨t.val, by omega⟩) * P2 b j) := by
          intro t
          rw [haxbx t j]
          have hm0 : linComb P1 (ax t) j = 0 :=
            sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
          rw [hm0, f_zero_add]
          unfold linComb; rw [← sumFin_smul]
          exact sumFin_congr (fun b => by rw [← f_mul_assoc, f_mul_comm (cc _) (bx t b)])
        rw [sumFin_congr hterm, sumFin_comm]
        apply sumFin_congr; intro b
        rw [sumFin_mul_right]
        congr 1
        have hwb := congrFun hw ⟨b.val, by omega⟩
        rw [← hwb]; unfold matVec
        subst hk1_eq
        exact sumFin_congr (fun t => by simp [B, b.isLt])
      · change sumFin (fun t : Fin k1 => cc ⟨t.val, by omega⟩ * (V1 t (e1 j)).coeff 1) = _
        have hterm : ∀ t : Fin k1, cc ⟨t.val, by omega⟩ * (V1 t (e1 j)).coeff 1 =
            sumFin (fun b : Fin s => (by_ t b * cc ⟨t.val, by omega⟩) * P2 b j) := by
          intro t
          rw [hayby t j]
          have hm0 : linComb P1 (ay t) j = 0 :=
            sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
          rw [hm0, f_zero_add]
          unfold linComb; rw [← sumFin_smul]
          exact sumFin_congr (fun b => by rw [← f_mul_assoc, f_mul_comm (cc _) (by_ t b)])
        rw [sumFin_congr hterm, sumFin_comm]
        apply sumFin_congr; intro b
        rw [sumFin_mul_right]
        congr 1
        have hwb := congrFun hw ⟨s + b.val, by omega⟩
        rw [← hwb]; unfold matVec
        subst hk1_eq
        exact sumFin_congr (fun t => by
          have hnot : ¬ (s + b.val < s) := by omega
          simp only [B, hnot, ↓reduceDIte]
          congr 2; apply Fin.ext; dsimp; omega)
    have hvx_e1 : ∀ (j : Fin n1) (k : Nat), (H0.linComb V1 cx (e1 j)).coeff k = p0 j * hpolyX.coeff k := by
      intro j k
      have h01 := hlin_p0 cx0 wx hcx0 j
      by_cases hk0 : k = 0
      · subst hk0; rw [h01.1]
        rw [sumFin_single ⟨0, hs_pos⟩]
        · simp [wx, p0, hpolyX, f_one_mul, f_mul_one]
        · intro b hb
          have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
          dsimp [wx]; split <;> first | omega | exact f_zero_mul _
      · by_cases hk1 : k = 1
        · subst hk1; rw [h01.2]
          simp [hpolyX, f_mul_zero]
          exact sumFin_eq_zero_of_all (fun b => by
            dsimp [wx]; split <;> first | omega | exact f_zero_mul _)
        · have h0 : (H0.linComb V1 cx (e1 j)).coeff k = 0 :=
            (H0.linComb V1 cx (e1 j)).support k (Or.inr (by rw [he1 j]; omega))
          rw [h0]; simp [hpolyX, hk0, f_mul_zero]
    have hvy_e1 : ∀ (j : Fin n1) (k : Nat), (H0.linComb V1 cy (e1 j)).coeff k = p0 j * hpolyY.coeff k := by
      intro j k
      have h01 := hlin_p0 cy0 wy hcy0 j
      by_cases hk0 : k = 0
      · subst hk0; rw [h01.1]
        simp [hpolyY, f_mul_zero]
        exact sumFin_eq_zero_of_all (fun b => by
          dsimp [wy]; split <;> first | omega | exact f_zero_mul _)
      · by_cases hk1 : k = 1
        · subst hk1; rw [h01.2]
          rw [sumFin_single ⟨0, hs_pos⟩]
          · simp [wy, p0, hpolyY, f_one_mul, f_mul_one]
          · intro b hb
            have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
            dsimp [wy]; split <;> first | omega | exact f_zero_mul _
        · have h0 : (H0.linComb V1 cy (e1 j)).coeff k = 0 :=
            (H0.linComb V1 cy (e1 j)).support k (Or.inr (by rw [he1 j]; omega))
          rw [h0]; simp [hpolyY, hk1, f_mul_zero]
    -- Apply no_O1_in_V0!
    exfalso
    apply no_O1_in_V0 u c_col hc_nz
    · refine ⟨fun idx => sumFin (fun t => cx t * M t idx), ?_, ?_⟩
      · intro i k
        rw [← hphi_lc cx ⟨i.val, by omega⟩ k]
        change polyMul (u i).coeff hpolyX.coeff k = sumFin (fun j : Fin r => polyMul (phi ⟨i.val, by omega⟩ j).coeff (H0.linComb V1 cx j).coeff k)
        rw [hsplit]
        have hz2 : sumFin (fun a : Fin n2 => polyMul (phi ⟨i.val, by omega⟩ (e2 a)).coeff (H0.linComb V1 cx (e2 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨i.val, by omega⟩ (e0 a)).coeff (H0.linComb V1 cx (e0 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        rw [hz2, hz0, f_zero_add, f_add_zero]
        rw [polyMul_comm, polyMul_x]
        dsimp [u]
        exact sumFin_congr (fun j => by
          have heq : (H0.linComb V1 cx (e1 j)).coeff = polySmul (p0 j) hpolyX.coeff := funext (hvx_e1 j)
          rw [heq, polyMul_smul_right]; dsimp [polySmul]; rw [polyMul_comm, polyMul_x])
      · intro l k
        rw [← hphi_lc cx ⟨5 + l.val, by omega⟩ k]
        change c_col l * hpolyX.coeff k = sumFin (fun j : Fin r => polyMul (phi ⟨5 + l.val, by omega⟩ j).coeff (H0.linComb V1 cx j).coeff k)
        rw [hsplit]
        have hz2 : sumFin (fun a : Fin n2 => polyMul (phi ⟨5 + l.val, by omega⟩ (e2 a)).coeff (H0.linComb V1 cx (e2 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨5 + l.val, by omega⟩ (e0 a)).coeff (H0.linComb V1 cx (e0 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        rw [hz2, hz0, f_zero_add, f_add_zero]
        dsimp [c_col]; unfold matVec
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro j
        have hconst : polyMul (phi ⟨5 + l.val, by omega⟩ (e1 j)).coeff (H0.linComb V1 cx (e1 j)).coeff k =
            C l j * (H0.linComb V1 cx (e1 j)).coeff k := by
          unfold polyMul
          rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩]
          · simp [C]
          · intro a ha
            have ha_pos : 0 < a.val := by have hne : a.val ≠ 0 := fun h => ha (Fin.ext h); omega
            have hE0l : (CS0 (K := K)).E ⟨5 + l.val, by omega⟩ = 1 := by change E0 _ = 1; dsimp [E0]; split <;> omega
            have h0 : (phi ⟨5 + l.val, by omega⟩ (e1 j)).coeff a.val = 0 :=
              (phi ⟨5 + l.val, by omega⟩ (e1 j)).support a.val (Or.inr (by rw [hE0l, he1 j]; omega))
            rw [h0, f_zero_mul]
        rw [hconst, hvx_e1 j k, f_mul_assoc]
    · refine ⟨fun idx => sumFin (fun t => cy t * M t idx), ?_, ?_⟩
      · intro i k
        rw [← hphi_lc cy ⟨i.val, by omega⟩ k]
        change polyMul (u i).coeff hpolyY.coeff k = sumFin (fun j : Fin r => polyMul (phi ⟨i.val, by omega⟩ j).coeff (H0.linComb V1 cy j).coeff k)
        rw [hsplit]
        have hz2 : sumFin (fun a : Fin n2 => polyMul (phi ⟨i.val, by omega⟩ (e2 a)).coeff (H0.linComb V1 cy (e2 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨i.val, by omega⟩ (e0 a)).coeff (H0.linComb V1 cy (e0 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        rw [hz2, hz0, f_zero_add, f_add_zero]
        rw [polyMul_comm, polyMul_y]
        cases k with
        | zero =>
          dsimp [u]
          exact (sumFin_eq_zero_of_all (fun j => by
            have heq : (H0.linComb V1 cy (e1 j)).coeff = polySmul (p0 j) hpolyY.coeff := funext (hvy_e1 j)
            rw [heq, polyMul_smul_right]; dsimp [polySmul]; rw [polyMul_comm, polyMul_y]; simp [f_mul_zero])).symm
        | succ k' =>
          dsimp [u]
          exact sumFin_congr (fun j => by
            have heq : (H0.linComb V1 cy (e1 j)).coeff = polySmul (p0 j) hpolyY.coeff := funext (hvy_e1 j)
            rw [heq, polyMul_smul_right]; dsimp [polySmul]; rw [polyMul_comm, polyMul_y]; rfl)
      · intro l k
        rw [← hphi_lc cy ⟨5 + l.val, by omega⟩ k]
        change c_col l * hpolyY.coeff k = sumFin (fun j : Fin r => polyMul (phi ⟨5 + l.val, by omega⟩ j).coeff (H0.linComb V1 cy j).coeff k)
        rw [hsplit]
        have hz2 : sumFin (fun a : Fin n2 => polyMul (phi ⟨5 + l.val, by omega⟩ (e2 a)).coeff (H0.linComb V1 cy (e2 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨5 + l.val, by omega⟩ (e0 a)).coeff (H0.linComb V1 cy (e0 a)).coeff k) = 0 :=
          sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
        rw [hz2, hz0, f_zero_add, f_add_zero]
        dsimp [c_col]; unfold matVec
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro j
        have hconst : polyMul (phi ⟨5 + l.val, by omega⟩ (e1 j)).coeff (H0.linComb V1 cy (e1 j)).coeff k =
            C l j * (H0.linComb V1 cy (e1 j)).coeff k := by
          unfold polyMul
          rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩]
          · simp [C]
          · intro a ha
            have ha_pos : 0 < a.val := by have hne : a.val ≠ 0 := fun h => ha (Fin.ext h); omega
            have hE0l : (CS0 (K := K)).E ⟨5 + l.val, by omega⟩ = 1 := by change E0 _ = 1; dsimp [E0]; split <;> omega
            have h0 : (phi ⟨5 + l.val, by omega⟩ (e1 j)).coeff a.val = 0 :=
              (phi ⟨5 + l.val, by omega⟩ (e1 j)).support a.val (Or.inr (by rw [hE0l, he1 j]; omega))
            rw [h0, f_zero_mul]
        rw [hconst, hvy_e1 j k, f_mul_assoc]
  -- Case B: k1 = n0 + 2 * s + 1 → forces n0 = 0, m = 0, n2 ≤ 2
  by_cases hcaseB : k1 = n0 + 2 * s + 1
  · have hn0_0 : n0 = 0 := by omega
    have hm_0 : m = 0 := by omega
    have hn2_le2 : n2 ≤ 2 := by omega
    obtain ⟨c, ⟨t0, ht0⟩, hc⟩ := exists_nonzero_ker_of_lt (by omega : n0 + s + s < k1) Proj
    have hK := ker_Proj_in_W c hc
    let v := H0.linComb V1 c
    let α : K := sumFin (fun t => c t * M t ⟨0, by omega⟩)
    let β : K := sumFin (fun t => c t * M t ⟨1, by omega⟩)
    have hnz : α ≠ 0 ∨ β ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have hα : α = 0 := Classical.byContradiction (fun h => hno (Or.inl h))
      have hβ : β = 0 := Classical.byContradiction (fun h => hno (Or.inr h))
      exact ht0 (hK.2.2.2.2 hα hβ t0)
    -- v vanishes on J1 and J0, so phi.apply v on O(2)^5 = A * X_k
    let A : Fin 5 → Fin n2 → K := fun i a => (phi ⟨i.val, by omega⟩ (e2 a)).coeff 0
    have hphi_J2 : ∀ (i : Fin 5) (k : Nat),
        (phi.apply v ⟨i.val, by omega⟩).coeff k = matVec A (fun a => (v (e2 a)).coeff k) i := by
      intro i k
      change sumFin (fun j : Fin r => polyMul (phi ⟨i.val, by omega⟩ j).coeff (v j).coeff k) = _
      rw [hsplit]
      have hz1 : sumFin (fun a : Fin n1 => polyMul (phi ⟨i.val, by omega⟩ (e1 a)).coeff (v (e1 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => by
          have hvz : (v (e1 a)).coeff = polyZero := by
            funext t
            by_cases ht0 : t = 0
            · subst ht0; rw [(hK.2.1 a).1]; unfold linComb
              exact sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
            · by_cases ht1 : t = 1
              · subst ht1; rw [(hK.2.1 a).2]; unfold linComb
                exact sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
              · exact (v (e1 a)).support t (Or.inr (by rw [he1 a]; omega))
          rw [hvz, polyMul_zero_right]; rfl)
      have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨i.val, by omega⟩ (e0 a)).coeff (v (e0 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
      rw [hz1, hz0, f_add_zero, f_add_zero]
      unfold matVec
      apply sumFin_congr; intro a
      unfold polyMul
      rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩]
      · simp [A]
      · intro t ht
        have ht_pos : 0 < t.val := by have hne : t.val ≠ 0 := fun h => ht (Fin.ext h); omega
        have hE0i : (CS0 (K := K)).E ⟨i.val, by omega⟩ = 2 := by change E0 _ = 2; dsimp [E0]; simp [i.isLt]
        have h0 : (phi ⟨i.val, by omega⟩ (e2 a)).coeff t.val = 0 :=
          (phi ⟨i.val, by omega⟩ (e2 a)).support t.val (Or.inr (by rw [hE0i, he2 a]; omega))
        rw [h0, f_zero_mul]
    exfalso
    exact W_no_rank2_factor α β hnz n2 hn2_le2 A
      (fun a => (v (e2 a)).coeff 0) (fun a => (v (e2 a)).coeff 1) (fun a => (v (e2 a)).coeff 2)
      (fun i => by rw [← hphi_J2 i 0]; exact hK.2.2.2.1 i 0)
      (fun i => by rw [← hphi_J2 i 1]; exact hK.2.2.2.1 i 1)
      (fun i => by rw [← hphi_J2 i 2]; exact hK.2.2.2.1 i 2)
  -- Case C: k1 = n0 + 2 * s + 2 → forces n0 = 0, and either (m = 1, n2 = 0) or (m = 0, n2 ≤ 4) or (m = 0, n2 = 5)
  have hk1_C : k1 = n0 + 2 * s + 2 := by omega
  have hn0_0 : n0 = 0 := by omega
  -- Helper: given u_kill ∈ {0, 1}, find c with matVec Proj c = 0, coef u_kill = 0, coef (1 - u_kill) = 1
  have hit_W_basis : ∀ (u_keep u_kill : Fin 22),
      ((u_keep = ⟨0, by omega⟩ ∧ u_kill = ⟨1, by omega⟩) ∨ (u_keep = ⟨1, by omega⟩ ∧ u_kill = ⟨0, by omega⟩)) →
      ∃ c : Fin k1 → K, matVec Proj c = (fun _ => 0) ∧
        sumFin (fun t => c t * M t u_keep) = 1 ∧
        sumFin (fun t => c t * M t u_kill) = 0 := by
    intro u_keep u_kill hu
    let Proj1 : Fin (n0 + s + s + 1) → Fin k1 → K := fun row t =>
      if h : row.val < n0 + s + s then Proj ⟨row.val, h⟩ t else M t u_kill
    obtain ⟨c0, ⟨t0, ht0⟩, hc0⟩ := exists_nonzero_ker_of_lt (by omega : n0 + s + s + 1 < k1) Proj1
    have hProj0 : matVec Proj c0 = (fun _ => 0) := by
      funext row
      have hr := congrFun hc0 ⟨row.val, by omega⟩
      unfold matVec at hr ⊢
      have hterm : ∀ t : Fin k1, Proj1 ⟨row.val, by omega⟩ t * c0 t = Proj row t * c0 t := by
        intro t; simp [Proj1, row.isLt]
      rw [sumFin_congr hterm] at hr; exact hr
    have hkill0 : sumFin (fun t : Fin k1 => c0 t * M t u_kill) = 0 := by
      have hr := congrFun hc0 ⟨n0 + s + s, by omega⟩
      unfold matVec at hr
      have hterm : ∀ t : Fin k1, Proj1 ⟨n0 + s + s, by omega⟩ t * c0 t = c0 t * M t u_kill := by
        intro t; simp [Proj1, f_mul_comm]
      rw [sumFin_congr hterm] at hr; exact hr
    let val := sumFin (fun t : Fin k1 => c0 t * M t u_keep)
    have hval_nz : val ≠ 0 := by
      intro hz
      dsimp only [val] at hz
      have hK := (ker_Proj_in_W c0 hProj0).2.2.2.2
      cases hu with
      | inl h => rw [h.1] at hz; rw [h.2] at hkill0; exact ht0 (hK hz hkill0 t0)
      | inr h => rw [h.1] at hz; rw [h.2] at hkill0; exact ht0 (hK hkill0 hz t0)
    let invv := Field.inv val
    refine ⟨fun t => invv * c0 t, ?_, ?_, ?_⟩
    · funext row
      unfold matVec
      have hterm : ∀ t : Fin k1, Proj row t * (invv * c0 t) = invv * (Proj row t * c0 t) := by
        intro t; rw [← f_mul_assoc, f_mul_comm (Proj row t) invv, f_mul_assoc]
      rw [sumFin_congr hterm, sumFin_smul]
      change invv * matVec Proj c0 row = 0
      rw [congrFun hProj0 row, f_mul_zero]
    · have hterm : ∀ t : Fin k1, (invv * c0 t) * M t u_keep = invv * (c0 t * M t u_keep) := by
        intro t; rw [f_mul_assoc]
      rw [sumFin_congr hterm, sumFin_smul]
      exact f_inv_mul_cancel val hval_nz
    · have hterm : ∀ t : Fin k1, (invv * c0 t) * M t u_kill = invv * (c0 t * M t u_kill) := by
        intro t; rw [f_mul_assoc]
      rw [sumFin_congr hterm, sumFin_smul, hkill0, f_mul_zero]
  -- Subcase C1: m = 1, n2 = 0 → s1 = u * l, contradicting s1_not_rank1_product!
  by_cases hm_eq1 : m = 1
  · have hn2_0 : n2 = 0 := by omega
    obtain ⟨c, hProj0, hc0, hc1⟩ := hit_W_basis ⟨0, by omega⟩ ⟨1, by omega⟩ (Or.inl ⟨rfl, rfl⟩)
    have hK := ker_Proj_in_W c hProj0
    let v := H0.linComb V1 c
    let u : Fin 5 → HPoly K 1 := fun i =>
      ⟨fun k => sumFin (fun j : Fin n1 => P1 ⟨0, by omega⟩ j * (phi ⟨i.val, by omega⟩ (e1 j)).coeff k),
       fun k hk => sumFin_eq_zero_of_all (fun j => by
         have hE0i : (CS0 (K := K)).E ⟨i.val, by omega⟩ = 2 := by change E0 _ = 2; dsimp [E0]; simp [i.isLt]
         have h0 : (phi ⟨i.val, by omega⟩ (e1 j)).coeff k = 0 :=
           (phi ⟨i.val, by omega⟩ (e1 j)).support k (Or.inr (by rw [hE0i, he1 j]; cases hk with | inl h => omega | inr h => omega))
         rw [h0, f_mul_zero])⟩
    let lx : K := sumFin (fun t : Fin k1 => c t * ax t ⟨0, by omega⟩)
    let ly : K := sumFin (fun t : Fin k1 => c t * ay t ⟨0, by omega⟩)
    let l : HPoly K 1 :=
      ⟨fun k => if k = 0 then lx else if k = 1 then ly else 0,
       fun k hk => by
         have h0 : k ≠ 0 := by cases hk with | inl h => omega | inr h => omega
         have h1 : k ≠ 1 := by cases hk with | inl h => omega | inr h => omega
         simp [h0, h1]⟩
    have hv_e1 : ∀ (j : Fin n1) (k : Nat), (v (e1 j)).coeff k = P1 ⟨0, by omega⟩ j * l.coeff k := by
      intro j k
      by_cases hk0 : k = 0
      · subst hk0; rw [(hK.2.1 j).1]; unfold linComb
        rw [sumFin_single ⟨0, by omega⟩]
        · simp [l, lx, f_mul_comm]
        · intro a ha; exact False.elim (ha (Fin.ext (by dsimp; have := a.isLt; omega)))
      · by_cases hk1 : k = 1
        · subst hk1; rw [(hK.2.1 j).2]; unfold linComb
          rw [sumFin_single ⟨0, by omega⟩]
          · simp [l, ly, f_mul_comm]
          · intro a ha; exact False.elim (ha (Fin.ext (by dsimp; have := a.isLt; omega)))
        · have h0 : (v (e1 j)).coeff k = 0 := (v (e1 j)).support k (Or.inr (by rw [he1 j]; omega))
          rw [h0]; simp [l, hk0, hk1, f_mul_zero]
    exfalso
    apply s1_not_rank1_product u l
    intro i k
    have hW := hK.2.2.2.1 i k
    dsimp only at hW
    rw [hc0, hc1, f_one_mul, f_zero_mul, f_add_zero] at hW
    rw [← hW]
    change polyMul (u i).coeff l.coeff k =
      sumFin (fun j : Fin r => polyMul (phi ⟨i.val, by omega⟩ j).coeff (v j).coeff k)
    rw [hsplit]
    have hz2 : sumFin (fun a : Fin n2 => polyMul (phi ⟨i.val, by omega⟩ (e2 a)).coeff (v (e2 a)).coeff k) = 0 :=
      sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
    have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨i.val, by omega⟩ (e0 a)).coeff (v (e0 a)).coeff k) = 0 :=
      sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
    rw [hz2, hz0, f_zero_add, f_add_zero]
    unfold polyMul
    have hstep : ∀ a : Fin (k + 1),
        (u i).coeff a.val * l.coeff (k - a.val) =
        sumFin (fun j : Fin n1 => (phi ⟨i.val, by omega⟩ (e1 j)).coeff a.val * (v (e1 j)).coeff (k - a.val)) := by
      intro a
      dsimp [u]
      rw [← sumFin_mul_right]
      exact sumFin_congr (fun j => by
        rw [hv_e1 j (k - a.val), f_mul_assoc, f_mul_comm (P1 ⟨0, by omega⟩ j) _, ← f_mul_assoc,
            f_mul_comm ((phi ⟨i.val, by omega⟩ (e1 j)).coeff a.val) _, f_mul_assoc, f_mul_comm])
    rw [sumFin_congr hstep, sumFin_comm]
  -- Now m = 0
  have hm_0 : m = 0 := by omega
  -- Subcase C2: n2 ≤ 4 → hit both s1 and s2 via J2, contradicting W_no_rank4_contain!
  by_cases hn2_le4 : n2 ≤ 4
  · obtain ⟨c1, hP1_0, hc1_0, hc1_1⟩ := hit_W_basis ⟨0, by omega⟩ ⟨1, by omega⟩ (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨c2, hP2_0, hc2_1, hc2_0⟩ := hit_W_basis ⟨1, by omega⟩ ⟨0, by omega⟩ (Or.inr ⟨rfl, rfl⟩)
    have hK1 := ker_Proj_in_W c1 hP1_0
    have hK2 := ker_Proj_in_W c2 hP2_0
    let A : Fin 5 → Fin n2 → K := fun i a => (phi ⟨i.val, by omega⟩ (e2 a)).coeff 0
    have hphi_J2 : ∀ (c : Fin k1 → K), matVec Proj c = (fun _ => 0) →
        ∀ (i : Fin 5) (k : Nat),
          (phi.apply (H0.linComb V1 c) ⟨i.val, by omega⟩).coeff k =
          matVec A (fun a => (H0.linComb V1 c (e2 a)).coeff k) i := by
      intro c hP i k
      have hKc := ker_Proj_in_W c hP
      change sumFin (fun j : Fin r => polyMul (phi ⟨i.val, by omega⟩ j).coeff (H0.linComb V1 c j).coeff k) = _
      rw [hsplit]
      have hz1 : sumFin (fun a : Fin n1 => polyMul (phi ⟨i.val, by omega⟩ (e1 a)).coeff (H0.linComb V1 c (e1 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => by
          have hvz : (H0.linComb V1 c (e1 a)).coeff = polyZero := by
            funext t
            by_cases ht0 : t = 0
            · subst ht0; rw [(hKc.2.1 a).1]; unfold linComb
              exact sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
            · by_cases ht1 : t = 1
              · subst ht1; rw [(hKc.2.1 a).2]; unfold linComb
                exact sumFin_eq_zero_of_all (fun q => absurd q.isLt (by omega))
              · exact (H0.linComb V1 c (e1 a)).support t (Or.inr (by rw [he1 a]; omega))
          rw [hvz, polyMul_zero_right]; rfl)
      have hz0 : sumFin (fun a : Fin n0 => polyMul (phi ⟨i.val, by omega⟩ (e0 a)).coeff (H0.linComb V1 c (e0 a)).coeff k) = 0 :=
        sumFin_eq_zero_of_all (fun a => absurd a.isLt (by omega))
      rw [hz1, hz0, f_add_zero, f_add_zero]
      unfold matVec
      apply sumFin_congr; intro a
      unfold polyMul
      rw [sumFin_single ⟨0, Nat.zero_lt_succ k⟩]
      · simp [A]
      · intro t ht
        have ht_pos : 0 < t.val := by have hne : t.val ≠ 0 := fun h => ht (Fin.ext h); omega
        have hE0i : (CS0 (K := K)).E ⟨i.val, by omega⟩ = 2 := by change E0 _ = 2; dsimp [E0]; simp [i.isLt]
        have h0 : (phi ⟨i.val, by omega⟩ (e2 a)).coeff t.val = 0 :=
          (phi ⟨i.val, by omega⟩ (e2 a)).support t.val (Or.inr (by rw [hE0i, he2 a]; omega))
        rw [h0, f_zero_mul]
    exfalso
    apply W_no_rank4_contain n2 hn2_le4 A
    intro idx
    have hs1 : ∀ (i : Fin 5) (k : Nat),
        matVec A (fun a => (H0.linComb V1 c1 (e2 a)).coeff k) i =
        (V0 (K := K) ⟨0, by omega⟩ ⟨i.val, by omega⟩).coeff k := by
      intro i k
      have hW := hK1.2.2.2.1 i k; dsimp only at hW
      rw [← hphi_J2 c1 hP1_0 i k, hW, hc1_0, hc1_1, f_one_mul, f_zero_mul, f_add_zero]
    have hs2 : ∀ (i : Fin 5) (k : Nat),
        matVec A (fun a => (H0.linComb V1 c2 (e2 a)).coeff k) i =
        (V0 (K := K) ⟨1, by omega⟩ ⟨i.val, by omega⟩).coeff k := by
      intro i k
      have hW := hK2.2.2.2.1 i k; dsimp only at hW
      rw [← hphi_J2 c2 hP2_0 i k, hW, hc2_0, hc2_1, f_zero_mul, f_one_mul, f_zero_add]
    by_cases h0 : idx.val = 0
    · refine ⟨fun a => (H0.linComb V1 c1 (e2 a)).coeff 0, fun i => ?_⟩
      rw [hs1 i 0]; dsimp [V0, V0_coeff]; rw [(V0_flag_e idx i).1 h0]; simp
    · by_cases h1 : idx.val = 1
      · refine ⟨fun a => (H0.linComb V1 c1 (e2 a)).coeff 1, fun i => ?_⟩
        rw [hs1 i 1]; dsimp [V0, V0_coeff]; rw [(V0_flag_e idx i).2.1 h1]; simp
      · by_cases h2 : idx.val = 2
        · refine ⟨fun a => (H0.linComb V1 c1 (e2 a)).coeff 2, fun i => ?_⟩
          rw [hs1 i 2]; dsimp [V0, V0_coeff]; rw [(V0_flag_e idx i).2.2.1 h2]; simp
        · by_cases h3 : idx.val = 3
          · refine ⟨fun a => (H0.linComb V1 c2 (e2 a)).coeff 1, fun i => ?_⟩
            rw [hs2 i 1]; dsimp [V0, V0_coeff]; rw [(V0_flag_e idx i).2.2.2.1 h3]; simp
          · have h4 : idx.val = 4 := by have := idx.isLt; omega
            refine ⟨fun a => (H0.linComb V1 c2 (e2 a)).coeff 2, fun i => ?_⟩
            rw [hs2 i 2]; dsimp [V0, V0_coeff]; rw [(V0_flag_e idx i).2.2.2.2 h4]; simp
  -- Subcase C3: n2 = 5, m = 0, n0 = 0, r = 5 + s ≤ 14 (s ≤ 9), deg F ≤ 10 + s, k1 = 2 * s + 2
  omega

end HalfB

/-! ## Section 6: Complete Disproof of Question 6.2 (Newstead 2022) / Conjecture 3.7 (Newstead–Teixidor i Bigas 2021) -/

/-- **Main Theorem (Disproof of Question 6.2 of Newstead 2022 / Conjecture 3.7 of Newstead–Teixidor i Bigas 2021)**:
    Over ANY field `K`, the numerical tuple `(n, a, t, d, k) = (15, 2, 10, 20, 22)` satisfies
    all hypotheses of Question 6.2 (`d = a * n - t`, `a ≥ 2`, `1 ≤ t ≤ n - 1`, `k ≥ n`),
    the moduli space `G(α; 15, 20, 22)` on `P^1_K` is **non-empty** at `α = 63 / 100 > 0`,
    and **empty** for every rational `α = p / q ≥ 10` (so `α_M ≤ 10 < ∞`). -/
theorem disproof_question_6_2 (K : Type) [Field K] :
    ∃ (n a t d k : Nat),
      d = a * n - t ∧
      a ≥ 2 ∧
      1 ≤ t ∧ t ≤ n - 1 ∧
      k ≥ n ∧
      (∃ (p : Int) (q : Nat), q > 0 ∧ p > 0 ∧ ModuliNonEmpty K n d k p q) ∧
      (∃ (M : Int), M > 0 ∧ ∀ (p : Int) (q : Nat), q > 0 → p ≥ M * (q : Int) → ¬ ModuliNonEmpty K n d k p q) := by
  refine ⟨15, 2, 10, 20, 22, rfl, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · exact ⟨63, 100, by omega, by omega, moduli_nonempty_small_alpha⟩
  · exact ⟨10, by omega, fun p q hq hp => moduli_empty_large_alpha p q hq hp⟩

end Question62

#print axioms Question62.disproof_question_6_2


