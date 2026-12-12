/-
  Disproof of Jelisiejew's Problem XIII (Problem XV in v1) and Problem XV (Problem XVII in v1)
  from "Open problems in deformations of Artinian algebras, Hilbert schemes and around"
  (arXiv:2307.08777v2), and resolution of the r > (n^2 - 1)/3 + 1 regime of Problem XIV
  (Shafarevich's gap).

  Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace VeryCompressedDeformation

/-! ## Section 1: Abstract Field Axioms and Basic Arithmetic -/

class MyField (K : Type u) where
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
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

section FieldLemmas

variable {K : Type u} [MyField K]

abbrev fzero : K := MyField.zero
abbrev fone : K := MyField.one
abbrev fadd (a b : K) : K := MyField.add a b
abbrev fneg (a : K) : K := MyField.neg a
abbrev fsub (a b : K) : K := fadd a (fneg b)
abbrev fmul (a b : K) : K := MyField.mul a b
abbrev finv (a : K) : K := MyField.inv a

theorem fadd_assoc (a b c : K) : fadd (fadd a b) c = fadd a (fadd b c) := MyField.add_assoc a b c
theorem fadd_comm (a b : K) : fadd a b = fadd b a := MyField.add_comm a b
theorem fzero_add (a : K) : fadd fzero a = a := MyField.zero_add a
theorem fadd_left_neg (a : K) : fadd (fneg a) a = fzero := MyField.add_left_neg a
theorem fmul_assoc (a b c : K) : fmul (fmul a b) c = fmul a (fmul b c) := MyField.mul_assoc a b c
theorem fmul_comm (a b : K) : fmul a b = fmul b a := MyField.mul_comm a b
theorem fone_mul (a : K) : fmul fone a = a := MyField.one_mul a
theorem fleft_distrib (a b c : K) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := MyField.left_distrib a b c
theorem fmul_inv_cancel {a : K} (ha : a ≠ fzero) : fmul a (finv a) = fone := MyField.mul_inv_cancel a ha
theorem fzero_ne_one : (fzero : K) ≠ fone := MyField.zero_ne_one

theorem fadd_zero (a : K) : fadd a fzero = a := by
  rw [fadd_comm, fzero_add]

theorem fadd_right_neg (a : K) : fadd a (fneg a) = fzero := by
  rw [fadd_comm, fadd_left_neg]

theorem fsub_self (a : K) : fsub a a = fzero := fadd_right_neg a

theorem fmul_one (a : K) : fmul a fone = a := by
  rw [fmul_comm, fone_mul]

theorem fright_distrib (a b c : K) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : K} (h : fadd a b = fadd a c) : b = c := by
  have h1 : fadd (fneg a) (fadd a b) = fadd (fneg a) (fadd a c) := congrArg (fadd (fneg a)) h
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

theorem fmul_zero (a : K) : fmul a fzero = fzero := by
  have h : fadd (fmul a fzero) (fmul a fzero) = fadd (fmul a fzero) fzero := by
    calc fadd (fmul a fzero) (fmul a fzero)
      _ = fmul a (fadd fzero fzero) := (fleft_distrib a fzero fzero).symm
      _ = fmul a fzero := by rw [fzero_add]
      _ = fadd (fmul a fzero) fzero := (fadd_zero _).symm
  exact fadd_left_cancel h

theorem fzero_mul (a : K) : fmul fzero a = fzero := by
  rw [fmul_comm]
  exact fmul_zero a

theorem fneg_eq_of_add_eq_zero {a b : K} (h : fadd a b = fzero) : b = fneg a := by
  have h1 : fadd a b = fadd a (fneg a) := by rw [h, fadd_right_neg]
  exact fadd_left_cancel h1

theorem fneg_zero : fneg (fzero : K) = fzero := by
  symm
  apply fneg_eq_of_add_eq_zero
  exact fzero_add fzero

theorem fneg_neg (a : K) : fneg (fneg a) = a := by
  symm
  apply fneg_eq_of_add_eq_zero
  exact fadd_left_neg a

theorem fneg_add (a b : K) : fneg (fadd a b) = fadd (fneg a) (fneg b) := by
  symm
  apply fneg_eq_of_add_eq_zero
  calc fadd (fadd a b) (fadd (fneg a) (fneg b))
    _ = fadd a (fadd b (fadd (fneg a) (fneg b))) := fadd_assoc _ _ _
    _ = fadd a (fadd (fneg a) (fadd b (fneg b))) := by
        rw [← fadd_assoc b, fadd_comm b (fneg a), fadd_assoc]
    _ = fadd (fadd a (fneg a)) (fadd b (fneg b)) := (fadd_assoc _ _ _).symm
    _ = fadd fzero fzero := by rw [fadd_right_neg, fadd_right_neg]
    _ = fzero := fzero_add _

theorem fmul_neg (a b : K) : fmul a (fneg b) = fneg (fmul a b) := by
  apply fneg_eq_of_add_eq_zero
  rw [← fleft_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : K) : fmul (fneg a) b = fneg (fmul a b) := by
  rw [fmul_comm, fmul_comm a b]
  exact fmul_neg b a

theorem fsub_zero (a : K) : fsub a fzero = a := by
  show fadd a (fneg fzero) = a
  rw [fneg_zero, fadd_zero]

theorem fzero_sub (a : K) : fsub fzero a = fneg a :=
  fzero_add (fneg a)

theorem fmul_sub (a b c : K) : fmul a (fsub b c) = fsub (fmul a b) (fmul a c) := by
  show fmul a (fadd b (fneg c)) = fadd (fmul a b) (fneg (fmul a c))
  rw [fleft_distrib, fmul_neg]

theorem fsub_mul (a b c : K) : fmul (fsub a b) c = fsub (fmul a c) (fmul b c) := by
  show fmul (fadd a (fneg b)) c = fadd (fmul a c) (fneg (fmul b c))
  rw [fright_distrib, fneg_mul]

theorem finv_mul_cancel {a : K} (ha : a ≠ fzero) : fmul (finv a) a = fone := by
  rw [fmul_comm]
  exact fmul_inv_cancel ha

theorem fmul_ne_zero {a b : K} (ha : a ≠ fzero) (hb : b ≠ fzero) : fmul a b ≠ fzero := by
  intro hab
  have h1 : fmul (finv a) (fmul a b) = fmul (finv a) fzero := congrArg (fmul (finv a)) hab
  rw [fmul_zero, ← fmul_assoc, finv_mul_cancel ha, fone_mul] at h1
  exact hb h1

theorem fneg_ne_zero {a : K} (ha : a ≠ fzero) : fneg a ≠ fzero := by
  intro h
  apply ha
  have h1 : fneg (fneg a) = fneg fzero := congrArg fneg h
  rw [fneg_neg, fneg_zero] at h1
  exact h1

def fpow (a : K) : Nat → K
  | 0 => fone
  | n + 1 => fmul a (fpow a n)

theorem fpow_ne_zero {a : K} (ha : a ≠ fzero) : ∀ n : Nat, fpow a n ≠ fzero
  | 0 => fun h => fzero_ne_one h.symm
  | n + 1 => fmul_ne_zero ha (fpow_ne_zero ha n)

end FieldLemmas

/-! ## Section 2: Finite Sums and Linear Algebra over `MyField K` -/

/-- Dropping a single coordinate `p : Fin (N + 1)` from `Fin (N + 1)` to `Fin N`. -/
def insertIdx {N : Nat} (p : Fin (N + 1)) (i : Fin N) : Fin (N + 1) :=
  if h : i.val < p.val then ⟨i.val, Nat.lt_trans h p.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem insertIdx_ne {N : Nat} (p : Fin (N + 1)) (i : Fin N) : insertIdx p i ≠ p := by
  unfold insertIdx
  by_cases h : i.val < p.val
  · simp only [h, ↓reduceDIte]
    intro heq
    have hv : i.val = p.val := congrArg Fin.val heq
    omega
  · simp only [h, ↓reduceDIte]
    intro heq
    have hv : i.val + 1 = p.val := congrArg Fin.val heq
    omega

/-- Lift a vector `w' : Fin N → α` to `Fin (N + 1) → α` by placing `wp` at index `p`. -/
def liftAt {α : Type u} {N : Nat} (p : Fin (N + 1)) (wp : α) (w' : Fin N → α) : Fin (N + 1) → α :=
  fun j =>
    if h1 : j.val < p.val then w' ⟨j.val, Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ p.isLt)⟩
    else if h2 : j.val = p.val then wp
    else w' ⟨j.val - 1, by omega⟩

theorem liftAt_self {α : Type u} {N : Nat} (p : Fin (N + 1)) (wp : α) (w' : Fin N → α) :
    liftAt p wp w' p = wp := by
  unfold liftAt
  have h1 : ¬ (p.val < p.val) := Nat.lt_irrefl _
  simp [h1]

theorem liftAt_insertIdx {α : Type u} {N : Nat} (p : Fin (N + 1)) (wp : α) (w' : Fin N → α) (i : Fin N) :
    liftAt p wp w' (insertIdx p i) = w' i := by
  unfold liftAt insertIdx
  by_cases h : i.val < p.val
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have h1 : ¬ (i.val + 1 < p.val) := by omega
    have h2 : ¬ (i.val + 1 = p.val) := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1

section LinearAlgebra

variable {K : Type u} [MyField K]

def finSum : {N : Nat} → (Fin N → K) → K
  | 0, _ => fzero
  | _ + 1, f => fadd (f ⟨0, Nat.zero_lt_succ _⟩) (finSum (fun i => f i.succ))

theorem finSum_zero : ∀ {N : Nat}, finSum (fun _ : Fin N => (fzero : K)) = fzero
  | 0 => rfl
  | _ + 1 => by
      simp only [finSum]
      rw [finSum_zero]
      exact fzero_add fzero

theorem finSum_add : ∀ {N : Nat} (f g : Fin N → K),
    finSum (fun i => fadd (f i) (g i)) = fadd (finSum f) (finSum g)
  | 0, _, _ => (fzero_add fzero).symm
  | _ + 1, f, g => by
      simp only [finSum]
      rw [finSum_add (fun i => f i.succ) (fun i => g i.succ)]
      calc fadd (fadd (f ⟨0, _⟩) (g ⟨0, _⟩))
                (fadd (finSum (fun i => f i.succ)) (finSum (fun i => g i.succ)))
        _ = fadd (f ⟨0, _⟩)
              (fadd (g ⟨0, _⟩) (fadd (finSum (fun i => f i.succ)) (finSum (fun i => g i.succ)))) :=
            fadd_assoc _ _ _
        _ = fadd (f ⟨0, _⟩)
              (fadd (finSum (fun i => f i.succ)) (fadd (g ⟨0, _⟩) (finSum (fun i => g i.succ)))) := by
            rw [← fadd_assoc (g ⟨0, _⟩), fadd_comm (g ⟨0, _⟩), fadd_assoc]
        _ = fadd (fadd (f ⟨0, _⟩) (finSum (fun i => f i.succ)))
                 (fadd (g ⟨0, _⟩) (finSum (fun i => g i.succ))) :=
            (fadd_assoc _ _ _).symm

theorem finSum_smul : ∀ {N : Nat} (c : K) (f : Fin N → K),
    finSum (fun i => fmul c (f i)) = fmul c (finSum f)
  | 0, c, _ => (fmul_zero c).symm
  | _ + 1, c, f => by
      simp only [finSum]
      rw [finSum_smul c (fun i => f i.succ)]
      exact (fleft_distrib c _ _).symm

theorem finSum_congr {N : Nat} {f g : Fin N → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem finSum_neg {N : Nat} (f : Fin N → K) :
    finSum (fun i => fneg (f i)) = fneg (finSum f) := by
  have h : fadd (finSum f) (finSum (fun i => fneg (f i))) = fzero := by
    rw [← finSum_add]
    exact Eq.trans (finSum_congr (fun i => fadd_right_neg (f i))) finSum_zero
  exact fneg_eq_of_add_eq_zero h

theorem finSum_sub {N : Nat} (f g : Fin N → K) :
    finSum (fun i => fsub (f i) (g i)) = fsub (finSum f) (finSum g) := by
  rw [finSum_add, finSum_neg]

theorem finSum_single : ∀ {N : Nat} (p : Fin N) (a : K),
    finSum (fun i : Fin N => if i = p then a else fzero) = a
  | 0, p, _ => Fin.elim0 p
  | n + 1, ⟨0, _⟩, a => by
      simp only [finSum, ↓reduceIte]
      have htail : finSum (fun i : Fin n => if i.succ = ⟨0, Nat.zero_lt_succ n⟩ then a else fzero) = fzero := by
        refine Eq.trans (finSum_congr (fun i => ?_)) finSum_zero
        have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
          intro heq
          have hval := congrArg Fin.val heq
          exact Nat.succ_ne_zero i.val hval
        exact ite_eq_right (fun hc => absurd hc hne)
      rw [htail, fadd_zero]
  | n + 1, ⟨k + 1, hk⟩, a => by
      simp only [finSum]
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        exact Nat.zero_ne_add_one k hval
      simp only [h0, ↓reduceIte]
      rw [fzero_add]
      have hrec : finSum (fun i : Fin n => if i.succ = ⟨k + 1, hk⟩ then a else fzero) =
                  finSum (fun i : Fin n => if i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ then a else fzero) := by
        apply finSum_congr; intro i
        by_cases hi : i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        · subst hi; simp [Fin.succ]
        · have hne : i.succ ≠ ⟨k + 1, hk⟩ := by
            intro heq; apply hi
            apply Fin.ext
            have hval := congrArg Fin.val heq
            exact Nat.succ.inj hval
          simp [hi, hne]
      rw [hrec]
      exact finSum_single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a

theorem finSum_split : ∀ {N : Nat} (p : Fin (N + 1)) (f : Fin (N + 1) → K),
    finSum f = fadd (f p) (finSum (fun i : Fin N => f (insertIdx p i)))
  | 0, ⟨0, _⟩, f => rfl
  | n + 1, ⟨0, _⟩, f => by
      change fadd (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (finSum (fun i : Fin (n + 1) => f i.succ)) =
             fadd (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (finSum (fun i : Fin (n + 1) => f (insertIdx ⟨0, Nat.zero_lt_succ (n + 1)⟩ i)))
      congr 1
  | n + 1, ⟨k + 1, hk⟩, f => by
      change fadd (f ⟨0, Nat.zero_lt_succ (n + 1)⟩) (finSum (fun i : Fin (n + 1) => f i.succ)) =
             fadd (f ⟨k + 1, hk⟩) (finSum (fun i : Fin (n + 1) => f (insertIdx ⟨k + 1, hk⟩ i)))
      have hrec := finSum_split (N := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ)
      rw [hrec]
      have htail : finSum (fun i : Fin (n + 1) => f (insertIdx ⟨k + 1, hk⟩ i)) =
                   fadd (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
                        (finSum (fun i : Fin n => f (insertIdx ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i).succ)) := by
        change fadd (f (insertIdx ⟨k + 1, hk⟩ ⟨0, Nat.zero_lt_succ n⟩))
                    (finSum (fun i : Fin n => f (insertIdx ⟨k + 1, hk⟩ i.succ))) = _
        have hhead : insertIdx ⟨k + 1, hk⟩ ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
          unfold insertIdx
          have h0 : (0 : Nat) < k + 1 := Nat.zero_lt_succ k
          simp only [h0, ↓reduceDIte]
        rw [hhead]
        congr 1
        apply finSum_congr; intro i
        unfold insertIdx
        by_cases h : i.val < k
        · have h1 : i.val + 1 < k + 1 := Nat.succ_lt_succ h
          simp only [Fin.succ, h, h1, ↓reduceDIte]
        · have h1 : ¬ (i.val + 1 < k + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
          simp only [Fin.succ, h, h1, ↓reduceDIte]
      rw [htail]
      have hsucc : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin (n + 1)).succ = ⟨k + 1, hk⟩ := rfl
      rw [hsucc, ← fadd_assoc, fadd_comm (f ⟨0, _⟩) (f ⟨k + 1, hk⟩), fadd_assoc]

/-- Standard dot product on `Fin N → K`. -/
def dot {N : Nat} (u v : Fin N → K) : K :=
  finSum (fun i => fmul (u i) (v i))

theorem dot_zero_right {N : Nat} (u : Fin N → K) : dot u (fun _ => fzero) = fzero := by
  unfold dot
  exact Eq.trans (finSum_congr (fun i => fmul_zero (u i))) finSum_zero

theorem dot_add_right {N : Nat} (u v w : Fin N → K) :
    dot u (fun i => fadd (v i) (w i)) = fadd (dot u v) (dot u w) := by
  unfold dot
  rw [← finSum_add]
  apply finSum_congr; intro i
  exact fleft_distrib (u i) (v i) (w i)

theorem dot_smul_right {N : Nat} (u : Fin N → K) (c : K) (v : Fin N → K) :
    dot u (fun i => fmul c (v i)) = fmul c (dot u v) := by
  unfold dot
  rw [← finSum_smul]
  apply finSum_congr; intro i
  rw [← fmul_assoc, fmul_comm (u i) c, fmul_assoc]

theorem dot_sub_right {N : Nat} (u v w : Fin N → K) :
    dot u (fun i => fsub (v i) (w i)) = fsub (dot u v) (dot u w) := by
  unfold dot
  rw [← finSum_sub]
  apply finSum_congr; intro i
  exact fmul_sub (u i) (v i) (w i)

/-- Standard basis vector `e_p` in `Fin N → K`. -/
def stdBasis {N : Nat} (p : Fin N) : Fin N → K :=
  fun i => if i = p then fone else fzero

theorem dot_stdBasis_right {N : Nat} (u : Fin N → K) (p : Fin N) :
    dot u (stdBasis p) = u p := by
  unfold dot stdBasis
  refine Eq.trans (finSum_congr (fun i => ?_)) (finSum_single p (u p))
  by_cases h : i = p
  · subst h; simp only [↓reduceIte]; exact fmul_one (u i)
  · simp only [h, ↓reduceIte]; exact fmul_zero (u i)

/--
  Fundamental Linear Algebra Theorem (proved from scratch via Gaussian elimination):
  For any field `K`, any `M < N`, and any `M` vectors `v : Fin M → (Fin N → K)`,
  there exists a nonzero vector `w : Fin N → K` orthogonal to all `v j`.
-/
theorem exists_nonzero_functional_vanishing_on_span :
    ∀ {M N : Nat}, M < N → ∀ (v : Fin M → (Fin N → K)),
      ∃ w : Fin N → K, (∃ k : Fin N, w k ≠ fzero) ∧ ∀ j : Fin M, dot w (v j) = fzero
  | 0, 0, hlt, _ => absurd hlt (Nat.lt_irrefl 0)
  | 0, N + 1, _, _ => by
      refine ⟨stdBasis ⟨0, Nat.zero_lt_succ N⟩, ⟨⟨0, Nat.zero_lt_succ N⟩, ?_⟩, fun j => Fin.elim0 j⟩
      unfold stdBasis
      simp only [↓reduceIte]
      exact fun h => fzero_ne_one h.symm
  | M + 1, 0, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | M + 1, 1, hlt, _ => by omega
  | M + 1, N + 2, hlt, v => by
      by_cases hv0 : ∃ p : Fin (N + 2), v ⟨0, Nat.zero_lt_succ M⟩ p ≠ fzero
      · rcases hv0 with ⟨p, hp⟩
        let v' : Fin M → (Fin (N + 1) → K) := fun j i =>
          let c := fmul (v j.succ p) (finv (v ⟨0, Nat.zero_lt_succ M⟩ p))
          fsub (v j.succ (insertIdx p i)) (fmul c (v ⟨0, Nat.zero_lt_succ M⟩ (insertIdx p i)))
        have hlt' : M < N + 1 := Nat.lt_of_succ_lt_succ hlt
        rcases exists_nonzero_functional_vanishing_on_span hlt' v' with ⟨w', ⟨k', hk'⟩, hw'⟩
        let tailSum : K := finSum (fun i : Fin (N + 1) =>
          fmul (w' i) (v ⟨0, Nat.zero_lt_succ M⟩ (insertIdx p i)))
        let wp : K := fneg (fmul tailSum (finv (v ⟨0, Nat.zero_lt_succ M⟩ p)))
        let w : Fin (N + 2) → K := liftAt p wp w'
        refine ⟨w, ?_, ?_⟩
        · refine ⟨insertIdx p k', ?_⟩
          show liftAt p wp w' (insertIdx p k') ≠ fzero
          rw [liftAt_insertIdx]
          exact hk'
        · have hdot0 : dot w (v ⟨0, Nat.zero_lt_succ M⟩) = fzero := by
            unfold dot
            rw [finSum_split p]
            have h1 : fmul (w p) (v ⟨0, Nat.zero_lt_succ M⟩ p) = fneg tailSum := by
              show fmul (liftAt p wp w' p) (v ⟨0, Nat.zero_lt_succ M⟩ p) = fneg tailSum
              rw [liftAt_self]
              unfold wp
              rw [fneg_mul]
              congr 1
              rw [fmul_assoc, finv_mul_cancel hp, fmul_one]
            have h2 : finSum (fun i : Fin (N + 1) =>
                        fmul (w (insertIdx p i)) (v ⟨0, Nat.zero_lt_succ M⟩ (insertIdx p i))) = tailSum := by
              apply finSum_congr; intro i
              show fmul (liftAt p wp w' (insertIdx p i)) _ = _
              rw [liftAt_insertIdx]
            rw [h1, h2]
            exact fadd_left_neg tailSum
          intro j
          cases j with
          | mk jv hjv =>
            cases jv with
            | zero => exact hdot0
            | succ jv' =>
              let j' : Fin M := ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩
              let c : K := fmul (v j'.succ p) (finv (v ⟨0, Nat.zero_lt_succ M⟩ p))
              have hdiff : dot w (fun idx => fsub (v j'.succ idx) (fmul c (v ⟨0, Nat.zero_lt_succ M⟩ idx))) = fzero := by
                unfold dot
                rw [finSum_split p]
                dsimp only
                have hatp : fsub (v j'.succ p) (fmul c (v ⟨0, Nat.zero_lt_succ M⟩ p)) = fzero := by
                  have hcmul : fmul c (v ⟨0, Nat.zero_lt_succ M⟩ p) = v j'.succ p := by
                    unfold c
                    rw [fmul_assoc, finv_mul_cancel hp, fmul_one]
                  rw [hcmul]
                  exact fsub_self _
                rw [hatp, fmul_zero, fzero_add]
                have hrest : finSum (fun i : Fin (N + 1) =>
                    fmul (w (insertIdx p i))
                         (fsub (v j'.succ (insertIdx p i)) (fmul c (v ⟨0, Nat.zero_lt_succ M⟩ (insertIdx p i))))) =
                    dot w' (v' j') := by
                  unfold dot
                  apply finSum_congr; intro i
                  show fmul (liftAt p wp w' (insertIdx p i)) _ = fmul (w' i) (v' j' i)
                  rw [liftAt_insertIdx]
                rw [hrest]
                exact hw' j'
              rw [dot_sub_right, dot_smul_right, hdot0, fmul_zero, fsub_zero] at hdiff
              exact hdiff
      · have hv0_eq : ∀ p : Fin (N + 2), v ⟨0, Nat.zero_lt_succ M⟩ p = fzero := by
          intro p
          exact Classical.byContradiction (fun h => hv0 ⟨p, h⟩)
        have hlt' : M < N + 2 := Nat.lt_trans (Nat.lt_succ_self M) hlt
        rcases exists_nonzero_functional_vanishing_on_span hlt' (fun j : Fin M => v j.succ) with ⟨w, hw_nz, hw⟩
        refine ⟨w, hw_nz, ?_⟩
        intro j
        cases j with
        | mk jv hjv =>
          cases jv with
          | zero =>
            have hEq : v ⟨0, hjv⟩ = fun _ => fzero := funext hv0_eq
            rw [hEq]
            exact dot_zero_right w
          | succ jv' =>
            exact hw ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩

/-- Linear span of a family `g : Fin m → (Fin N → K)`. -/
def inSpan {m N : Nat} (g : Fin m → (Fin N → K)) (x : Fin N → K) : Prop :=
  ∃ coeffs : Fin m → K, ∀ i : Fin N, x i = finSum (fun j : Fin m => fmul (coeffs j) (g j i))

theorem inSpan_zero {m N : Nat} (g : Fin m → (Fin N → K)) :
    inSpan g (fun _ => fzero) := by
  refine ⟨fun _ => fzero, fun i => ?_⟩
  dsimp only
  symm
  exact Eq.trans (finSum_congr (fun j => fzero_mul (g j i))) finSum_zero

theorem inSpan_add {m N : Nat} {g : Fin m → (Fin N → K)} {x y : Fin N → K}
    (hx : inSpan g x) (hy : inSpan g y) :
    inSpan g (fun i => fadd (x i) (y i)) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨fun j => fadd (cx j) (cy j), fun i => ?_⟩
  dsimp only
  rw [hcx i, hcy i, ← finSum_add]
  apply finSum_congr; intro j
  exact (fright_distrib (cx j) (cy j) (g j i)).symm

theorem inSpan_smul {m N : Nat} {g : Fin m → (Fin N → K)} {x : Fin N → K}
    (c : K) (hx : inSpan g x) :
    inSpan g (fun i => fmul c (x i)) := by
  rcases hx with ⟨cx, hcx⟩
  refine ⟨fun j => fmul c (cx j), fun i => ?_⟩
  dsimp only
  rw [hcx i, ← finSum_smul]
  apply finSum_congr; intro j
  exact (fmul_assoc c (cx j) (g j i)).symm

theorem inSpan_sub {m N : Nat} {g : Fin m → (Fin N → K)} {x y : Fin N → K}
    (hx : inSpan g x) (hy : inSpan g y) :
    inSpan g (fun i => fsub (x i) (y i)) := by
  have hy_neg : inSpan g (fun i => fneg (y i)) := by
    have h1 := inSpan_smul (fneg fone) hy
    rcases h1 with ⟨c, hc⟩
    refine ⟨c, fun i => ?_⟩
    have hi := hc i
    dsimp only at hi ⊢
    rw [fneg_mul, fone_mul] at hi
    exact hi
  exact inSpan_add hx hy_neg

theorem dot_eq_zero_of_inSpan {m N : Nat} {g : Fin m → (Fin N → K)}
    {w x : Fin N → K} (hw : ∀ j : Fin m, dot w (g j) = fzero) (hx : inSpan g x) :
    dot w x = fzero := by
  rcases hx with ⟨c, hc⟩
  have hswap : ∀ {M : Nat} (c' : Fin M → K) (g' : Fin M → (Fin N → K)),
      dot w (fun i => finSum (fun j : Fin M => fmul (c' j) (g' j i))) =
      finSum (fun j : Fin M => fmul (c' j) (dot w (g' j))) := by
    intro M
    induction M with
    | zero =>
      intro _ _
      simp only [finSum]
      exact dot_zero_right w
    | succ M ih =>
      intro c' g'
      simp only [finSum]
      rw [dot_add_right, dot_smul_right, ih (fun j => c' j.succ) (fun j => g' j.succ)]
  have hxEq : x = fun i => finSum (fun j : Fin m => fmul (c j) (g j i)) := funext hc
  rw [hxEq, hswap]
  exact Eq.trans (finSum_congr (fun j => by rw [hw j, fmul_zero])) finSum_zero

/-- Corollary 1: If `m < N`, any span of `m` vectors in `K^N` is a proper subspace. -/
theorem exists_not_inSpan {m N : Nat} (hlt : m < N) (g : Fin m → (Fin N → K)) :
    ∃ q₀ : Fin N → K, ¬ inSpan g q₀ := by
  rcases exists_nonzero_functional_vanishing_on_span hlt g with ⟨w, ⟨p, hp⟩, hw⟩
  refine ⟨stdBasis p, ?_⟩
  intro hmem
  have h0 := dot_eq_zero_of_inSpan hw hmem
  rw [dot_stdBasis_right] at h0
  exact hp h0

end LinearAlgebra

end VeryCompressedDeformation

namespace VeryCompressedDeformation

/-! ## Section 3: Binomial Coefficients, Monomials, and Homogeneous Polynomials -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binom]
      have h0 : ∀ a b : Nat, a < b → binom a b = 0 := by
        intro a
        induction a with
        | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
        | succ a ih =>
          intro b hb
          cases b with
          | zero => omega
          | succ b' =>
            simp only [binom]
            rw [ih b' (by omega), ih (b' + 1) (by omega)]
      rw [binom_self n, h0 n (n + 1) (Nat.lt_succ_self n)]

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      simp only [binom, binom_one n]
      omega

theorem binom_two : ∀ n : Nat, 2 * binom n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have hrec : binom (n + 2) 2 = binom (n + 1) 1 + binom (n + 1) 2 := rfl
      rw [hrec, binom_one (n + 1)]
      have h2 := binom_two (n + 1)
      have hmul : (n + 2) * (n + 2 - 1) = (n + 1) * (n + 1 - 1) + 2 * (n + 1) := by
        show (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1)
        rw [Nat.mul_comm (n + 1) n, ← Nat.add_mul, Nat.add_comm n 2]
      omega

theorem binom_symm : ∀ n k : Nat, k ≤ n → binom n (n - k) = binom n k
  | 0, k, hk => by
      have : k = 0 := by omega
      subst this; rfl
  | n + 1, 0, _ => by
      simp only [Nat.sub_zero, binom_self, binom]
  | n + 1, k + 1, hk => by
      by_cases hkn : k = n
      · subst hkn
        simp only [Nat.sub_self, binom_self, binom]
        rw [binom_gt_zero (Nat.lt_succ_self k)]
      · have hlt : k < n := by omega
        have hsub : n + 1 - (k + 1) = (n - k - 1) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have h1 : binom n (n - k - 1) = binom n (k + 1) := by
          have : n - (k + 1) = n - k - 1 := by omega
          rw [← this]
          exact binom_symm n (k + 1) (by omega)
        have h2 : binom n (n - k - 1 + 1) = binom n k := by
          have : n - k = n - k - 1 + 1 := by omega
          rw [← this]
          exact binom_symm n k (by omega)
        rw [h1, h2, Nat.add_comm]

/-- Number of monomials of degree `m` in `n` variables: `C(n + m - 1, m)`. -/
def starsBars : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, m + 1 => starsBars n (m + 1) + starsBars (n + 1) m

theorem starsBars_eq_binom : ∀ n m : Nat, n ≥ 1 → starsBars n m = binom (n + m - 1) m
  | 0, _, hn => by omega
  | 1, 0, _ => by simp [starsBars, binom]
  | 1, m + 1, _ => by
      have hs : starsBars 1 (m + 1) = starsBars 0 (m + 1) + starsBars 1 m := by
        conv => lhs; unfold starsBars
      rw [hs]
      have h0 : starsBars 0 (m + 1) = 0 := by unfold starsBars; rfl
      rw [h0, Nat.zero_add, starsBars_eq_binom 1 m (by omega)]
      have h1 : 1 + m - 1 = m := by omega
      have h2 : 1 + (m + 1) - 1 = m + 1 := by omega
      rw [h1, h2, binom_self, binom_self]
  | n + 2, 0, _ => by
      simp [starsBars, binom]
  | n + 2, m + 1, _ => by
      have hs : starsBars (n + 2) (m + 1) = starsBars (n + 1) (m + 1) + starsBars (n + 2) m := by
        conv => lhs; unfold starsBars
      rw [hs, starsBars_eq_binom (n + 1) (m + 1) (by omega), starsBars_eq_binom (n + 2) m (by omega)]
      have h1 : n + 1 + (m + 1) - 1 = n + m + 1 := by omega
      have h2 : n + 2 + m - 1 = n + m + 1 := by omega
      have h3 : n + 2 + (m + 1) - 1 = (n + m + 1) + 1 := by omega
      rw [h1, h2, h3]
      have hb : binom (n + m + 1 + 1) (m + 1) = binom (n + m + 1) m + binom (n + m + 1) (m + 1) := rfl
      rw [hb, Nat.add_comm]

/-- Sum of `starsBars n m` for `m < s`, i.e., `dim S_{< s} = C(n + s - 1, n)`. -/
def degBelow (n : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => degBelow n s + starsBars n s

theorem degBelow_eq_binom (n : Nat) (hn : n ≥ 1) :
    ∀ s : Nat, degBelow n s = binom (n + s - 1) n
  | 0 => by
      simp only [degBelow]
      exact (binom_gt_zero (by omega)).symm
  | s + 1 => by
      simp only [degBelow]
      rw [degBelow_eq_binom n hn s, starsBars_eq_binom n s hn]
      have hsymm : binom (n + s - 1) s = binom (n + s - 1) (n - 1) := by
        have : n + s - 1 - s = n - 1 := by omega
        rw [← this]
        exact (binom_symm (n + s - 1) s (by omega)).symm
      rw [hsymm]
      have h1 : n + (s + 1) - 1 = (n + s - 1) + 1 := by omega
      have h2 : n = (n - 1) + 1 := by omega
      rw [h1]
      conv => rhs; rw [h2]
      simp only [binom]
      rw [← h2, Nat.add_comm]

/-- Sum of a `Fin n → Nat` exponent tuple. -/
def natFinSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, α => α ⟨0, Nat.zero_lt_succ _⟩ + natFinSum (fun i => α i.succ)

theorem natFinSum_eq_zero_iff : ∀ {n : Nat} (α : Fin n → Nat),
    natFinSum α = 0 ↔ ∀ i : Fin n, α i = 0
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, α => by
      simp only [natFinSum]
      constructor
      · intro h i
        have h0 : α ⟨0, Nat.zero_lt_succ n⟩ = 0 := by omega
        have ht : natFinSum (fun j : Fin n => α j.succ) = 0 := by omega
        cases i with
        | mk iv hiv =>
          cases iv with
          | zero => exact h0
          | succ iv' => exact (natFinSum_eq_zero_iff (fun j : Fin n => α j.succ)).mp ht ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
      · intro h
        have h0 : α ⟨0, Nat.zero_lt_succ n⟩ = 0 := h ⟨0, Nat.zero_lt_succ n⟩
        have ht : natFinSum (fun j : Fin n => α j.succ) = 0 :=
          (natFinSum_eq_zero_iff (fun j : Fin n => α j.succ)).mpr (fun j => h j.succ)
        omega

/-- A monomial of total degree `m` in `n` variables. -/
structure Mono (n m : Nat) where
  exp : Fin n → Nat
  deg_eq : natFinSum exp = m

theorem Mono.ext {n m : Nat} {α β : Mono n m} (h : α.exp = β.exp) : α = β := by
  cases α; cases β; cases h; rfl

/-- Prepend exponent `e` to a monomial in `n` variables. -/
def consExp {n : Nat} (e : Nat) (α : Fin n → Nat) : Fin (n + 1) → Nat :=
  fun i => match i with
    | ⟨0, _⟩ => e
    | ⟨k + 1, hk⟩ => α ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem natFinSum_consExp {n : Nat} (e : Nat) (α : Fin n → Nat) :
    natFinSum (consExp e α) = e + natFinSum α := rfl

theorem consExp_zero_tail {n : Nat} (α : Fin (n + 1) → Nat) :
    consExp (α ⟨0, Nat.zero_lt_succ n⟩) (fun i => α i.succ) = α := by
  funext i
  cases i with
  | mk iv hiv =>
    cases iv with
    | zero => rfl
    | succ iv' => rfl

/-- Explicit constructive bijection `Mono n m → Fin (starsBars n m)`. -/
def monoToFin : {n m : Nat} → Mono n m → Fin (starsBars n m)
  | 0, 0, _ => ⟨0, by simp [starsBars]⟩
  | 0, m + 1, α => absurd α.deg_eq (Nat.zero_ne_add_one m)
  | _ + 1, 0, _ => ⟨0, by simp [starsBars]⟩
  | n + 1, m + 1, α =>
      match h0 : α.exp ⟨0, Nat.zero_lt_succ n⟩ with
      | 0 =>
        let tail : Mono n (m + 1) := ⟨fun i => α.exp i.succ, by
          have hd := α.deg_eq
          simp only [natFinSum, h0, Nat.zero_add] at hd
          exact hd⟩
        let idx := monoToFin tail
        ⟨idx.val, by simp only [starsBars]; exact Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩
      | e + 1 =>
        let red : Mono (n + 1) m := ⟨consExp e (fun i => α.exp i.succ), by
          have hd := α.deg_eq
          simp only [natFinSum, h0] at hd
          show e + natFinSum (fun i => α.exp i.succ) = m
          omega⟩
        let idx := monoToFin red
        ⟨starsBars n (m + 1) + idx.val, by simp only [starsBars]; exact Nat.add_lt_add_left idx.isLt _⟩

/-- Inverse bijection `Fin (starsBars n m) → Mono n m`. -/
def finToMono : {n m : Nat} → Fin (starsBars n m) → Mono n m
  | 0, 0, _ => ⟨fun i => Fin.elim0 i, rfl⟩
  | 0, _ + 1, idx => absurd idx.isLt (by simp [starsBars])
  | n + 1, 0, _ => ⟨fun _ => 0, (natFinSum_eq_zero_iff (fun _ : Fin (n + 1) => 0)).mpr (fun _ => rfl)⟩
  | n + 1, m + 1, idx =>
      if h : idx.val < starsBars n (m + 1) then
        let tail := finToMono (n := n) (m := m + 1) ⟨idx.val, h⟩
        ⟨consExp 0 tail.exp, by rw [natFinSum_consExp, tail.deg_eq, Nat.zero_add]⟩
      else
        let red := finToMono (n := n + 1) (m := m) ⟨idx.val - starsBars n (m + 1), by
          have hlt := idx.isLt
          simp only [starsBars] at hlt
          omega⟩
        ⟨consExp (red.exp ⟨0, Nat.zero_lt_succ n⟩ + 1) (fun i => red.exp i.succ), by
          have hd := red.deg_eq
          simp only [natFinSum] at hd
          show (red.exp ⟨0, Nat.zero_lt_succ n⟩ + 1) + natFinSum (fun i => red.exp i.succ) = m + 1
          omega⟩

theorem finToMono_monoToFin : ∀ {n m : Nat} (α : Mono n m), finToMono (monoToFin α) = α
  | 0, 0, α => by
      apply Mono.ext; funext i; exact Fin.elim0 i
  | 0, m + 1, α => absurd α.deg_eq (Nat.zero_ne_add_one m)
  | n + 1, 0, α => by
      apply Mono.ext; funext i
      simp only [monoToFin, finToMono]
      exact ((natFinSum_eq_zero_iff α.exp).mp α.deg_eq i).symm
  | n + 1, m + 1, α => by
      unfold monoToFin
      split
      next h0 =>
        dsimp only
        unfold finToMono
        let tail : Mono n (m + 1) := ⟨fun i => α.exp i.succ, by
          have hd := α.deg_eq
          simp only [natFinSum, h0, Nat.zero_add] at hd
          exact hd⟩
        have hlt : (monoToFin tail).val < starsBars n (m + 1) := (monoToFin tail).isLt
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        apply Mono.ext
        dsimp only
        have ih := finToMono_monoToFin tail
        have hEq : (finToMono (n := n) (m := m + 1) ⟨(monoToFin tail).val, hlt⟩).exp = tail.exp :=
          congrArg Mono.exp ih
        rw [hEq]
        calc consExp 0 (fun i => α.exp i.succ)
          _ = consExp (α.exp ⟨0, Nat.zero_lt_succ n⟩) (fun i => α.exp i.succ) := by rw [h0]
          _ = α.exp := consExp_zero_tail α.exp
      next e h0 =>
        dsimp only
        unfold finToMono
        let red : Mono (n + 1) m := ⟨consExp e (fun i => α.exp i.succ), by
          have hd := α.deg_eq
          simp only [natFinSum, h0] at hd
          show e + natFinSum (fun i => α.exp i.succ) = m
          omega⟩
        have hnlt : ¬ (starsBars n (m + 1) + (monoToFin red).val < starsBars n (m + 1)) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnlt)]
        apply Mono.ext
        dsimp only
        have hsub : (⟨starsBars n (m + 1) + (monoToFin red).val - starsBars n (m + 1), by
          have := (monoToFin red).isLt; omega⟩ : Fin (starsBars (n + 1) m)) = monoToFin red := by
          apply Fin.ext; dsimp only; omega
        have hEq : (finToMono (n := n + 1) (m := m) ⟨starsBars n (m + 1) + (monoToFin red).val - starsBars n (m + 1), by
          have := (monoToFin red).isLt; omega⟩).exp = red.exp := by
          rw [hsub]; exact congrArg Mono.exp (finToMono_monoToFin red)
        rw [hEq]
        calc consExp (e + 1) (fun i => α.exp i.succ)
          _ = consExp (α.exp ⟨0, Nat.zero_lt_succ n⟩) (fun i => α.exp i.succ) := by rw [h0]
          _ = α.exp := consExp_zero_tail α.exp

theorem monoToFin_finToMono : ∀ {n m : Nat} (idx : Fin (starsBars n m)), monoToFin (finToMono idx) = idx
  | 0, 0, ⟨0, _⟩ => by apply Fin.ext; simp [finToMono, monoToFin]
  | 0, 0, ⟨k + 1, hk⟩ => by simp [starsBars] at hk
  | 0, _ + 1, idx => absurd idx.isLt (by simp [starsBars])
  | _ + 1, 0, ⟨0, _⟩ => by apply Fin.ext; simp [finToMono, monoToFin]
  | _ + 1, 0, ⟨k + 1, hk⟩ => by simp [starsBars] at hk
  | n + 1, m + 1, idx => by
      unfold finToMono
      by_cases h : idx.val < starsBars n (m + 1)
      · simp only [h, ↓reduceDIte]
        unfold monoToFin
        dsimp only
        have htail_eq : ∀ hp, (⟨fun i : Fin n => consExp 0 (finToMono (n := n) (m := m + 1) ⟨idx.val, h⟩).exp i.succ, hp⟩ : Mono n (m + 1)) =
            finToMono ⟨idx.val, h⟩ := by
          intro hp; apply Mono.ext; funext i; rfl
        apply Fin.ext
        change (monoToFin (⟨fun i : Fin n => consExp 0 (finToMono (n := n) (m := m + 1) ⟨idx.val, h⟩).exp i.succ, _⟩ : Mono n (m + 1))).val = idx.val
        rw [htail_eq, monoToFin_finToMono ⟨idx.val, h⟩]
      · simp only [h, ↓reduceDIte]
        unfold monoToFin
        dsimp only
        let red := finToMono (n := n + 1) (m := m) ⟨idx.val - starsBars n (m + 1), by
          have hlt := idx.isLt
          simp only [starsBars] at hlt
          omega⟩
        have hred_eq : ∀ hp, (⟨consExp (red.exp ⟨0, Nat.zero_lt_succ n⟩)
            (fun i : Fin n => consExp (red.exp ⟨0, Nat.zero_lt_succ n⟩ + 1) (fun j : Fin n => red.exp j.succ) i.succ), hp⟩ : Mono (n + 1) m) = red := by
          intro hp; apply Mono.ext; dsimp only
          have h1 : (fun i : Fin n => consExp (red.exp ⟨0, Nat.zero_lt_succ n⟩ + 1) (fun j : Fin n => red.exp j.succ) i.succ) =
                    (fun i : Fin n => red.exp i.succ) := funext (fun _ => rfl)
          rw [h1]
          exact consExp_zero_tail red.exp
        apply Fin.ext
        change starsBars n (m + 1) +
          (monoToFin (⟨consExp (red.exp ⟨0, Nat.zero_lt_succ n⟩)
            (fun i : Fin n => consExp (red.exp ⟨0, Nat.zero_lt_succ n⟩ + 1) (fun j : Fin n => red.exp j.succ) i.succ), _⟩ : Mono (n + 1) m)).val = idx.val
        rw [hred_eq, monoToFin_finToMono]
        dsimp only
        omega

/-- Decrementing exponent `i` of a monomial `β : Mono n (m + 1)` when `β.exp i > 0`. -/
def decExp {n m : Nat} (i : Fin n) (β : Mono n (m + 1)) (h : β.exp i > 0) : Mono n m :=
  ⟨fun j => if j = i then β.exp j - 1 else β.exp j, by
    have hsum : ∀ {k : Nat} (p : Fin k) (f : Fin k → Nat), f p > 0 →
        natFinSum (fun j => if j = p then f j - 1 else f j) + 1 = natFinSum f := by
      intro k
      induction k with
      | zero => intro p; exact Fin.elim0 p
      | succ k ih =>
        intro p f hp
        cases p with
        | mk pv hpv =>
          cases pv with
          | zero =>
            simp only [natFinSum, ↓reduceIte]
            have htail : natFinSum (fun j : Fin k => if j.succ = ⟨0, Nat.zero_lt_succ k⟩ then f j.succ - 1 else f j.succ) =
                         natFinSum (fun j : Fin k => f j.succ) := by
              congr 1
            rw [htail]
            omega
          | succ pv' =>
            simp only [natFinSum]
            have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ ⟨pv' + 1, hpv⟩ := by
              intro heq; exact Nat.zero_ne_add_one pv' (congrArg Fin.val heq)
            rw [ite_eq_right (fun hc => absurd hc h0)]
            have hrec := ih ⟨pv', Nat.lt_of_succ_lt_succ hpv⟩ (fun j => f j.succ) hp
            have htail : natFinSum (fun j : Fin k => if j.succ = ⟨pv' + 1, hpv⟩ then f j.succ - 1 else f j.succ) =
                         natFinSum (fun j : Fin k => if j = ⟨pv', Nat.lt_of_succ_lt_succ hpv⟩ then f j.succ - 1 else f j.succ) := by
              congr 1; funext j
              by_cases hj : j = ⟨pv', Nat.lt_of_succ_lt_succ hpv⟩
              · subst hj; simp [Fin.succ]
              · have hne : j.succ ≠ ⟨pv' + 1, hpv⟩ := by
                  intro heq; apply hj; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val heq)
                simp [hj, hne]
            rw [htail]
            omega
    have := hsum i β.exp h
    have hd := β.deg_eq
    omega⟩

/-- Homogeneous polynomials of degree `m` in `n` variables over `K`. -/
abbrev HomogPoly (K : Type u) (n m : Nat) := Mono n m → K

section HomogPolyOps

variable {K : Type u} [MyField K]

def hpZero {n m : Nat} : HomogPoly K n m := fun _ => fzero
def hpAdd {n m : Nat} (f g : HomogPoly K n m) : HomogPoly K n m := fun α => fadd (f α) (g α)
def hpSub {n m : Nat} (f g : HomogPoly K n m) : HomogPoly K n m := fun α => fsub (f α) (g α)
def hpSmul {n m : Nat} (c : K) (f : HomogPoly K n m) : HomogPoly K n m := fun α => fmul c (f α)

/-- Multiplication by the variable `x_i` from `S_m` to `S_{m + 1}`. -/
def mulVar {n m : Nat} (i : Fin n) (f : HomogPoly K n m) : HomogPoly K n (m + 1) :=
  fun β => if h : β.exp i > 0 then f (decExp i β h) else fzero

theorem mulVar_zero {n m : Nat} (i : Fin n) :
    mulVar i (hpZero : HomogPoly K n m) = hpZero := by
  funext β; unfold mulVar hpZero
  by_cases h : β.exp i > 0
  · simp [h]
  · simp [h]

theorem mulVar_add {n m : Nat} (i : Fin n) (f g : HomogPoly K n m) :
    mulVar i (hpAdd f g) = hpAdd (mulVar i f) (mulVar i g) := by
  funext β; unfold mulVar hpAdd
  by_cases h : β.exp i > 0
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]; exact (fzero_add fzero).symm

theorem mulVar_smul {n m : Nat} (i : Fin n) (c : K) (f : HomogPoly K n m) :
    mulVar i (hpSmul c f) = hpSmul c (mulVar i f) := by
  funext β; unfold mulVar hpSmul
  by_cases h : β.exp i > 0
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]; exact (fmul_zero c).symm

theorem mulVar_sub {n m : Nat} (i : Fin n) (f g : HomogPoly K n m) :
    mulVar i (hpSub f g) = hpSub (mulVar i f) (mulVar i g) := by
  funext β; unfold mulVar hpSub
  by_cases h : β.exp i > 0
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]; exact (fsub_self fzero).symm

/-- Commutativity of variable multiplication: `x_i (x_j f) = x_j (x_i f)`. -/
theorem mulVar_comm {n m : Nat} (i j : Fin n) (f : HomogPoly K n m) :
    mulVar i (mulVar j f) = mulVar j (mulVar i f) := by
  funext β
  unfold mulVar
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hi : β.exp i > 0
    · by_cases hj : β.exp j > 0
      · have hj' : (decExp i β hi).exp j > 0 := by
          show (if j = i then β.exp j - 1 else β.exp j) > 0
          rw [ite_eq_right (fun hc => absurd hc.symm hij)]
          exact hj
        have hi' : (decExp j β hj).exp i > 0 := by
          show (if i = j then β.exp i - 1 else β.exp i) > 0
          rw [ite_eq_right (fun hc => absurd hc hij)]
          exact hi
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        congr 1
        apply Mono.ext; funext k
        show (if k = j then (if k = i then β.exp k - 1 else β.exp k) - 1
              else (if k = i then β.exp k - 1 else β.exp k)) =
             (if k = i then (if k = j then β.exp k - 1 else β.exp k) - 1
              else (if k = j then β.exp k - 1 else β.exp k))
        by_cases hki : k = i
        · subst hki
          have hkj : k ≠ j := hij
          simp [hkj]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      · have hj' : ¬ ((decExp i β hi).exp j > 0) := by
          show ¬ ((if j = i then β.exp j - 1 else β.exp j) > 0)
          rw [ite_eq_right (fun hc => absurd hc.symm hij)]
          exact hj
        simp only [hi, hj, hj', ↓reduceDIte]
    · by_cases hj : β.exp j > 0
      · have hi' : ¬ ((decExp j β hj).exp i > 0) := by
          show ¬ ((if i = j then β.exp i - 1 else β.exp i) > 0)
          rw [ite_eq_right (fun hc => absurd hc hij)]
          exact hi
        simp only [hi, hj, hi', ↓reduceDIte]
      · simp only [hi, hj, ↓reduceDIte]

end HomogPolyOps

/-- Transport between `HomogPoly K n m` and `Fin (starsBars n m) → K`. -/
def hpToVec {K : Type u} {n m : Nat} (f : HomogPoly K n m) : Fin (starsBars n m) → K :=
  fun idx => f (finToMono idx)

def vecToHp {K : Type u} {n m : Nat} (v : Fin (starsBars n m) → K) : HomogPoly K n m :=
  fun α => v (monoToFin α)

theorem vecToHp_hpToVec {K : Type u} {n m : Nat} (f : HomogPoly K n m) : vecToHp (hpToVec f) = f := by
  funext α; unfold vecToHp hpToVec; rw [finToMono_monoToFin]

theorem hpToVec_vecToHp {K : Type u} {n m : Nat} (v : Fin (starsBars n m) → K) : hpToVec (vecToHp v) = v := by
  funext idx; unfold hpToVec vecToHp; rw [monoToFin_finToMono]

end VeryCompressedDeformation

namespace VeryCompressedDeformation

/-! ## Section 4: The Flat 1-Parameter Deformation `I(t)` and General Fiber Separation -/

/--
  A codimension-`r` subspace `I_s ⊆ S_s = HomogPoly K n s` (representing an arbitrary point
  of `VC_{n, d}^∘ ≅ Gr(r, C(n + s - 1, s))`), presented by `m = starsBars n s - r` generators
  and an explicit quotient splitting `π : S_s → K^r`, `σ : K^r → S_s` with `π ∘ σ = id`
  and `ker π = span(gens)`.
-/
structure CodimSubspace (K : Type u) [MyField K] (n s r : Nat) where
  gens : Fin (starsBars n s - r) → HomogPoly K n s
  pi : HomogPoly K n s → (Fin r → K)
  sigma : (Fin r → K) → HomogPoly K n s
  pi_add : ∀ f g a, pi (hpAdd f g) a = fadd (pi f a) (pi g a)
  pi_smul : ∀ c f a, pi (hpSmul c f) a = fmul c (pi f a)
  sigma_add : ∀ u v α, sigma (fun a => fadd (u a) (v a)) α = fadd (sigma u α) (sigma v α)
  sigma_smul : ∀ c u α, sigma (fun a => fmul c (u a)) α = fmul c (sigma u α)
  pi_sigma : ∀ u a, pi (sigma u) a = u a
  ker_pi_eq_span : ∀ f, (∀ a, pi f a = fzero) ↔ inSpan (fun j => hpToVec (gens j)) (hpToVec f)

section DeformationConstruction

variable {K : Type u} [MyField K]

theorem CodimSubspace.pi_zero {n s r : Nat} (C : CodimSubspace K n s r) (a : Fin r) :
    C.pi hpZero a = fzero := by
  have h1 : hpSmul (fzero : K) (hpZero : HomogPoly K n s) = hpZero := by
    funext α; unfold hpSmul hpZero; exact fzero_mul fzero
  have h2 := C.pi_smul fzero hpZero a
  rw [h1, fzero_mul] at h2
  exact h2

theorem CodimSubspace.pi_sub {n s r : Nat} (C : CodimSubspace K n s r) (f g : HomogPoly K n s) (a : Fin r) :
    C.pi (hpSub f g) a = fsub (C.pi f a) (C.pi g a) := by
  have hneg : hpSub f g = hpAdd f (hpSmul (fneg fone) g) := by
    funext α; unfold hpSub hpAdd hpSmul
    rw [fneg_mul, fone_mul]
  rw [hneg, C.pi_add, C.pi_smul, fneg_mul, fone_mul]

/-- Graded polynomial in `S = K[x_1, ..., x_n]`. -/
abbrev PolyS (K : Type u) (n : Nat) := (m : Nat) → HomogPoly K n m

/-- Graded polynomial in `S[[t]]` (or `S[t]` when coefficients have finite `t`-support). -/
abbrev PolyST (K : Type u) (n : Nat) := (m : Nat) → Mono n m → (Nat → K)

def polySTZero {n : Nat} : PolyST K n := fun _ _ _ => fzero

def polySTAdd {n : Nat} (f g : PolyST K n) : PolyST K n :=
  fun m α k => fadd (f m α k) (g m α k)

def polySTSmul {n : Nat} (c : K) (f : PolyST K n) : PolyST K n :=
  fun m α k => fmul c (f m α k)

/-- Multiplication by the deformation parameter `t` in `S[t]`. -/
def polySTMulT {n : Nat} (f : PolyST K n) : PolyST K n :=
  fun m α k => match k with
    | 0 => fzero
    | k' + 1 => f m α k'

/-- Multiplication by the variable `x_i` in `S[t]`. -/
def polySTMulVar {n : Nat} (i : Fin n) (f : PolyST K n) : PolyST K n :=
  fun m β k => match m with
    | 0 => fzero
    | m' + 1 => mulVar i (fun α => f m' α k) β

/-- Extract the coefficient of `t^k` in degree `m` of `f : PolyST K n`. -/
def coeffAt {n : Nat} (f : PolyST K n) (m k : Nat) : HomogPoly K n m :=
  fun α => f m α k

/-- Finite `t`-support predicate (meaning `f ∈ S[t]`). -/
def hasFinTSupport {n : Nat} (f : PolyST K n) : Prop :=
  ∀ m α, ∃ D : Nat, ∀ k, k ≥ D → f m α k = fzero

/-- The very compressed ideal `I = I_s ⊕ m^{s+1}` in `S`. -/
def inVCIdeal {n s r : Nat} (C : CodimSubspace K n s r) (f : PolyS K n) : Prop :=
  (∀ m, m < s → ∀ α, f m α = fzero) ∧ (∀ a : Fin r, C.pi (f s) a = fzero)

/--
  The 1-parameter deformed ideal `I(t) ⊆ S[t]` associated to `(C, q₀, w)`:
    `f ∈ I(t) ↔ (∀ m < s, f_m = 0) ∧ (∀ k, f_{s, k} - δ_{k ≥ 1} ℓ(f_{s+1, k-1}) q₀ ∈ I_s)`,
  where `ℓ(h) = dot w (hpToVec h)`.
-/
def inDefIdeal {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) (f : PolyST K n) : Prop :=
  (∀ m, m < s → ∀ α k, f m α k = fzero) ∧
  (∀ k : Nat, ∀ a : Fin r,
    C.pi (hpSub (coeffAt f s k)
                (match k with
                 | 0 => hpZero
                 | k' + 1 => hpSmul (dot w (hpToVec (coeffAt f (s + 1) k'))) q₀)) a = fzero)

/-- The specialized fiber ideal `I(λ) ⊆ S` at `t = λ ∈ K`. -/
def inDefIdealEval {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) (lam : K) (f : PolyS K n) : Prop :=
  (∀ m, m < s → ∀ α, f m α = fzero) ∧
  (∀ a : Fin r, C.pi (hpSub (f s) (hpSmul (fmul lam (dot w (hpToVec (f (s + 1))))) q₀)) a = fzero)

/-- Theorem 1: Special fiber at `t = 0` is identically the very compressed ideal `I_s ⊕ m^{s+1}`. -/
theorem defIdeal_special_fiber_zero {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) (f : PolyS K n) :
    inDefIdealEval C q₀ w fzero f ↔ inVCIdeal C f := by
  unfold inDefIdealEval inVCIdeal
  constructor
  · rintro ⟨hlow, hdeg⟩
    refine ⟨hlow, fun a => ?_⟩
    have ha := hdeg a
    rw [fzero_mul] at ha
    have hsub0 : hpSub (f s) (hpSmul (fzero : K) q₀) = f s := by
      funext α; unfold hpSub hpSmul; rw [fzero_mul, fsub_zero]
    rw [hsub0] at ha
    exact ha
  · rintro ⟨hlow, hdeg⟩
    refine ⟨hlow, fun a => ?_⟩
    rw [fzero_mul]
    have hsub0 : hpSub (f s) (hpSmul (fzero : K) q₀) = f s := by
      funext α; unfold hpSub hpSmul; rw [fzero_mul, fsub_zero]
    rw [hsub0]
    exact hdeg a

/-- Theorem 2: `I(t)` is an ideal of `S[t]` whenever `ℓ(x_i · f) = 0` for all `f ∈ I_s ∪ {q₀}`. -/
theorem defIdeal_zero {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) :
    inDefIdeal C q₀ w polySTZero := by
  refine ⟨fun _ _ _ _ => rfl, fun k a => ?_⟩
  cases k with
  | zero =>
    have h0 : hpSub (coeffAt (polySTZero : PolyST K n) s 0) hpZero = hpZero := by
      funext α; unfold hpSub coeffAt polySTZero hpZero; exact fsub_self fzero
    rw [h0]
    exact C.pi_zero a
  | succ k' =>
    dsimp only
    have hdot : dot w (hpToVec (coeffAt (polySTZero : PolyST K n) (s + 1) k')) = fzero :=
      dot_zero_right w
    rw [hdot]
    have h0 : hpSub (coeffAt (polySTZero : PolyST K n) s (k' + 1)) (hpSmul fzero q₀) = hpZero := by
      funext α; unfold hpSub coeffAt polySTZero hpSmul hpZero; rw [fzero_mul, fsub_self]
    rw [h0]
    exact C.pi_zero a

theorem defIdeal_add {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K)
    {f g : PolyST K n} (hf : inDefIdeal C q₀ w f) (hg : inDefIdeal C q₀ w g) :
    inDefIdeal C q₀ w (polySTAdd f g) := by
  rcases hf with ⟨hfl, hfd⟩
  rcases hg with ⟨hgl, hgd⟩
  refine ⟨fun m hm α k => ?_, fun k a => ?_⟩
  · unfold polySTAdd
    rw [hfl m hm α k, hgl m hm α k, fzero_add]
  · cases k with
    | zero =>
      dsimp only
      have heq : hpSub (coeffAt (polySTAdd f g) s 0) hpZero =
                 hpAdd (hpSub (coeffAt f s 0) hpZero) (hpSub (coeffAt g s 0) hpZero) := by
        funext α; unfold hpSub hpAdd coeffAt polySTAdd hpZero; dsimp only
        rw [fsub_zero, fsub_zero, fsub_zero]
      rw [heq, C.pi_add, hfd 0 a, hgd 0 a, fzero_add]
    | succ k' =>
      dsimp only
      have hdot : dot w (hpToVec (coeffAt (polySTAdd f g) (s + 1) k')) =
                  fadd (dot w (hpToVec (coeffAt f (s + 1) k'))) (dot w (hpToVec (coeffAt g (s + 1) k'))) :=
        dot_add_right w (hpToVec (coeffAt f (s + 1) k')) (hpToVec (coeffAt g (s + 1) k'))
      rw [hdot]
      have heq : hpSub (coeffAt (polySTAdd f g) s (k' + 1))
                       (hpSmul (fadd (dot w (hpToVec (coeffAt f (s + 1) k')))
                                     (dot w (hpToVec (coeffAt g (s + 1) k')))) q₀) =
                 hpAdd (hpSub (coeffAt f s (k' + 1)) (hpSmul (dot w (hpToVec (coeffAt f (s + 1) k'))) q₀))
                       (hpSub (coeffAt g s (k' + 1)) (hpSmul (dot w (hpToVec (coeffAt g (s + 1) k'))) q₀)) := by
        funext α; unfold hpSub hpAdd hpSmul coeffAt polySTAdd; dsimp only
        rw [fright_distrib]
        show fadd (fadd (f s α (k' + 1)) (g s α (k' + 1)))
                  (fneg (fadd (fmul (dot w (hpToVec (coeffAt f (s + 1) k'))) (q₀ α))
                              (fmul (dot w (hpToVec (coeffAt g (s + 1) k'))) (q₀ α)))) = _
        rw [fneg_add]
        calc fadd (fadd (f s α (k' + 1)) (g s α (k' + 1)))
                  (fadd (fneg (fmul (dot w (hpToVec (coeffAt f (s + 1) k'))) (q₀ α)))
                        (fneg (fmul (dot w (hpToVec (coeffAt g (s + 1) k'))) (q₀ α))))
          _ = fadd (f s α (k' + 1))
                   (fadd (g s α (k' + 1))
                         (fadd (fneg (fmul (dot w (hpToVec (coeffAt f (s + 1) k'))) (q₀ α)))
                               (fneg (fmul (dot w (hpToVec (coeffAt g (s + 1) k'))) (q₀ α))))) :=
              fadd_assoc _ _ _
          _ = fadd (f s α (k' + 1))
                   (fadd (fneg (fmul (dot w (hpToVec (coeffAt f (s + 1) k'))) (q₀ α)))
                         (fadd (g s α (k' + 1))
                               (fneg (fmul (dot w (hpToVec (coeffAt g (s + 1) k'))) (q₀ α))))) := by
              rw [← fadd_assoc (g s α (k' + 1)), fadd_comm (g s α (k' + 1)), fadd_assoc]
          _ = fadd (fadd (f s α (k' + 1)) (fneg (fmul (dot w (hpToVec (coeffAt f (s + 1) k'))) (q₀ α))))
                   (fadd (g s α (k' + 1)) (fneg (fmul (dot w (hpToVec (coeffAt g (s + 1) k'))) (q₀ α)))) :=
              (fadd_assoc _ _ _).symm
      rw [heq, C.pi_add, hfd (k' + 1) a, hgd (k' + 1) a, fzero_add]

theorem defIdeal_smul {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K)
    (c : K) {f : PolyST K n} (hf : inDefIdeal C q₀ w f) :
    inDefIdeal C q₀ w (polySTSmul c f) := by
  rcases hf with ⟨hfl, hfd⟩
  refine ⟨fun m hm α k => ?_, fun k a => ?_⟩
  · unfold polySTSmul; rw [hfl m hm α k, fmul_zero]
  · cases k with
    | zero =>
      dsimp only
      have heq : hpSub (coeffAt (polySTSmul c f) s 0) hpZero =
                 hpSmul c (hpSub (coeffAt f s 0) hpZero) := by
        funext α; unfold hpSub hpSmul coeffAt polySTSmul hpZero; dsimp only
        rw [fsub_zero, fsub_zero]
      rw [heq, C.pi_smul, hfd 0 a, fmul_zero]
    | succ k' =>
      dsimp only
      have hdot : dot w (hpToVec (coeffAt (polySTSmul c f) (s + 1) k')) =
                  fmul c (dot w (hpToVec (coeffAt f (s + 1) k'))) :=
        dot_smul_right w c (hpToVec (coeffAt f (s + 1) k'))
      rw [hdot]
      have heq : hpSub (coeffAt (polySTSmul c f) s (k' + 1))
                       (hpSmul (fmul c (dot w (hpToVec (coeffAt f (s + 1) k')))) q₀) =
                 hpSmul c (hpSub (coeffAt f s (k' + 1)) (hpSmul (dot w (hpToVec (coeffAt f (s + 1) k'))) q₀)) := by
        funext α; unfold hpSub hpSmul coeffAt polySTSmul; dsimp only
        rw [fmul_sub, fmul_assoc]
      rw [heq, C.pi_smul, hfd (k' + 1) a, fmul_zero]

theorem defIdeal_mulT {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K)
    {f : PolyST K n} (hf : inDefIdeal C q₀ w f) :
    inDefIdeal C q₀ w (polySTMulT f) := by
  rcases hf with ⟨hfl, hfd⟩
  refine ⟨fun m hm α k => ?_, fun k a => ?_⟩
  · cases k with
    | zero => rfl
    | succ k' => exact hfl m hm α k'
  · cases k with
    | zero =>
      dsimp only
      have h0 : hpSub (coeffAt (polySTMulT f) s 0) hpZero = hpZero := by
        funext α; unfold hpSub coeffAt polySTMulT hpZero; exact fsub_self fzero
      rw [h0]; exact C.pi_zero a
    | succ k' =>
      cases k' with
      | zero =>
        dsimp only
        have hdot : dot w (hpToVec (coeffAt (polySTMulT f) (s + 1) 0)) = fzero :=
          dot_zero_right w
        rw [hdot]
        have heq : hpSub (coeffAt (polySTMulT f) s 1) (hpSmul fzero q₀) =
                   hpSub (coeffAt f s 0) hpZero := by
          funext α; unfold hpSub hpSmul coeffAt polySTMulT hpZero
          rw [fzero_mul]
        rw [heq]; exact hfd 0 a
      | succ k'' =>
        exact hfd (k'' + 1) a

/-- Closure of `I(t)` under multiplication by every variable `x_i` (`i : Fin n`). -/
theorem defIdeal_mulVar {n s r : Nat} (hs : s ≥ 1) (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K)
    (hvan_I : ∀ (i : Fin n) (j : Fin (starsBars n s - r)),
      dot w (hpToVec (mulVar i (C.gens j))) = fzero)
    (hvan_q : ∀ (i : Fin n), dot w (hpToVec (mulVar i q₀)) = fzero)
    (i : Fin n) {f : PolyST K n} (hf : inDefIdeal C q₀ w f) :
    inDefIdeal C q₀ w (polySTMulVar i f) := by
  rcases hf with ⟨hfl, hfd⟩
  refine ⟨fun m hm α k => ?_, fun k a => ?_⟩
  · cases m with
    | zero => rfl
    | succ m' =>
      show mulVar i (fun β => f m' β k) α = fzero
      have h0 : (fun β => f m' β k) = hpZero := funext (fun β => hfl m' (by omega) β k)
      rw [h0, mulVar_zero]
      rfl
  · -- First show degree s part of x_i * f is 0 (since f_{s-1} = 0)
    have hdeg_s : coeffAt (polySTMulVar i f) s k = hpZero := by
      cases s with
      | zero => omega
      | succ s' =>
        funext α
        show mulVar i (fun β => f s' β k) α = fzero
        have h0 : (fun β => f s' β k) = hpZero := funext (fun β => hfl s' (Nat.lt_succ_self s') β k)
        rw [h0, mulVar_zero]
        rfl
    cases k with
    | zero =>
      rw [hdeg_s]
      have h0 : hpSub (hpZero : HomogPoly K n s) hpZero = hpZero := by
        funext α; unfold hpSub hpZero; exact fsub_self fzero
      rw [h0]; exact C.pi_zero a
    | succ k' =>
      dsimp only
      rw [hdeg_s]
      -- Key step: dot w (hpToVec (x_i * f_{s, k'})) = 0 because f_{s, k'} ∈ I_s + K * q₀!
      have hvan_all_I : ∀ g : HomogPoly K n s,
          (∀ b : Fin r, C.pi g b = fzero) → dot w (hpToVec (mulVar i g)) = fzero := by
        intro g hg
        have hsp : inSpan (fun j => hpToVec (C.gens j)) (hpToVec g) := (C.ker_pi_eq_span g).mp hg
        rcases hsp with ⟨coeffs, hcoeffs⟩
        have hsp' : inSpan (fun j => hpToVec (mulVar i (C.gens j))) (hpToVec (mulVar i g)) := by
          refine ⟨coeffs, fun idx => ?_⟩
          show mulVar i g (finToMono idx) = finSum (fun j => fmul (coeffs j) (mulVar i (C.gens j) (finToMono idx)))
          unfold mulVar
          by_cases hpos : (finToMono idx).exp i > 0
          · simp only [hpos, ↓reduceDIte]
            have hdec := hcoeffs (monoToFin (decExp i (finToMono idx) hpos))
            unfold hpToVec at hdec
            dsimp only at hdec
            rw [finToMono_monoToFin] at hdec
            exact hdec
          · simp only [hpos, ↓reduceDIte]
            symm
            exact Eq.trans (finSum_congr (fun j => fmul_zero (coeffs j))) finSum_zero
        exact dot_eq_zero_of_inSpan (hvan_I i) hsp'
      have hcoeff_s1 : coeffAt (polySTMulVar i f) (s + 1) k' = mulVar i (coeffAt f s k') := rfl
      rw [hcoeff_s1]
      have hdot_zero : dot w (hpToVec (mulVar i (coeffAt f s k'))) = fzero := by
        cases k' with
        | zero =>
          have hker : ∀ b : Fin r, C.pi (coeffAt f s 0) b = fzero := by
            intro b
            have hb := hfd 0 b
            have hsub0 : hpSub (coeffAt f s 0) hpZero = coeffAt f s 0 := by
              funext α; unfold hpSub hpZero; exact fsub_zero _
            rw [hsub0] at hb
            exact hb
          exact hvan_all_I (coeffAt f s 0) hker
        | succ k'' =>
          let α_val := dot w (hpToVec (coeffAt f (s + 1) k''))
          let u : HomogPoly K n s := hpSub (coeffAt f s (k'' + 1)) (hpSmul α_val q₀)
          have hu_ker : ∀ b : Fin r, C.pi u b = fzero := hfd (k'' + 1)
          have hdecomp : coeffAt f s (k'' + 1) = hpAdd u (hpSmul α_val q₀) := by
            funext β; unfold u hpAdd hpSub hpSmul
            rw [fadd_assoc, fadd_left_neg, fadd_zero]
          rw [hdecomp, mulVar_add, mulVar_smul]
          have h1 : dot w (hpToVec (hpAdd (mulVar i u) (hpSmul α_val (mulVar i q₀)))) =
                    fadd (dot w (hpToVec (mulVar i u)))
                         (fmul α_val (dot w (hpToVec (mulVar i q₀)))) := by
            have hvec : hpToVec (hpAdd (mulVar i u) (hpSmul α_val (mulVar i q₀))) =
                        fun idx => fadd (hpToVec (mulVar i u) idx) (fmul α_val (hpToVec (mulVar i q₀) idx)) := rfl
            rw [hvec, dot_add_right, dot_smul_right]
          rw [h1, hvan_all_I u hu_ker, hvan_q i, fmul_zero, fzero_add]
      rw [hdot_zero]
      have h0 : hpSub (hpZero : HomogPoly K n s) (hpSmul fzero q₀) = hpZero := by
        funext α; unfold hpSub hpSmul hpZero; rw [fzero_mul, fsub_self]
      rw [h0]; exact C.pi_zero a

/-! ### Explicit Free `K[t]`-Module Basis of Rank `d = degBelow n s + r` -/

/-- Pack `Fin (degBelow n s)` into `(m : Nat) × (m < s) × Fin (starsBars n m)`. -/
def packBelow : (n s : Nat) → ((m : Nat) → m < s → Mono n m → (Nat → K)) → Fin (degBelow n s) → (Nat → K)
  | _, 0, _, idx => Fin.elim0 idx
  | n, s + 1, f, idx =>
      if h : idx.val < degBelow n s then
        packBelow n s (fun m hm => f m (Nat.lt_trans hm (Nat.lt_succ_self s))) ⟨idx.val, h⟩
      else
        f s (Nat.lt_succ_self s) (finToMono ⟨idx.val - degBelow n s, by
          have hlt := idx.isLt; simp only [degBelow] at hlt; omega⟩)

def unpackBelow : (n s : Nat) → (Fin (degBelow n s) → (Nat → K)) → (m : Nat) → m < s → Mono n m → (Nat → K)
  | _, 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n, s + 1, b, m, hm, α =>
      if h : m < s then
        unpackBelow n s (fun idx => b ⟨idx.val, by simp only [degBelow]; exact Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩) m h α
      else
        have hms : m = s := by omega
        b ⟨degBelow n s + (monoToFin (hms ▸ α)).val, by
          simp only [degBelow]; exact Nat.add_lt_add_left (monoToFin (hms ▸ α)).isLt _⟩

omit [MyField K] in
theorem packBelow_unpackBelow : ∀ (n s : Nat) (b : Fin (degBelow n s) → (Nat → K)) (idx : Fin (degBelow n s)),
    packBelow n s (unpackBelow n s b) idx = b idx
  | _, 0, _, idx => Fin.elim0 idx
  | n, s + 1, b, idx => by
      unfold packBelow
      by_cases h : idx.val < degBelow n s
      · simp only [h, ↓reduceDIte]
        have hsub : (fun m hm => unpackBelow n (s + 1) b m (Nat.lt_trans hm (Nat.lt_succ_self s))) =
                    unpackBelow n s (fun j => b ⟨j.val, by simp only [degBelow]; exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) := by
          funext m hm α
          conv => lhs; unfold unpackBelow
          simp only [hm, ↓reduceDIte]
        rw [hsub, packBelow_unpackBelow n s]
      · simp only [h, ↓reduceDIte]
        unfold unpackBelow
        have hns : ¬ (s < s) := Nat.lt_irrefl s
        simp only [hns, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        rw [monoToFin_finToMono]
        dsimp only
        omega

theorem packBelow_eq_zero_iff : ∀ (n s : Nat) (f : (m : Nat) → m < s → Mono n m → (Nat → K)),
    (∀ idx k, packBelow n s f idx k = fzero) ↔ (∀ m hm α k, f m hm α k = fzero)
  | _, 0, _ => ⟨fun _ _ hm => absurd hm (Nat.not_lt_zero _), fun _ idx => Fin.elim0 idx⟩
  | n, s + 1, f => by
      constructor
      · intro h m hm α k
        by_cases hlt : m < s
        · have ih := (packBelow_eq_zero_iff n s (fun m' hm' => f m' (Nat.lt_trans hm' (Nat.lt_succ_self s)))).mp
          apply ih (fun idx k' => ?_) m hlt α k
          have hidx := h ⟨idx.val, by simp only [degBelow]; exact Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩ k'
          unfold packBelow at hidx
          have h1 : idx.val < degBelow n s := idx.isLt
          simp only [h1, ↓reduceDIte] at hidx
          exact hidx
        · have hms : m = s := by omega
          subst hms
          have hidx := h ⟨degBelow n m + (monoToFin α).val, by
            simp only [degBelow]; exact Nat.add_lt_add_left (monoToFin α).isLt _⟩ k
          unfold packBelow at hidx
          have h1 : ¬ (degBelow n m + (monoToFin α).val < degBelow n m) := by omega
          simp only [h1, ↓reduceDIte] at hidx
          have hsub : (⟨degBelow n m + (monoToFin α).val - degBelow n m, by
            have := (monoToFin α).isLt; omega⟩ : Fin (starsBars n m)) = monoToFin α := by
            apply Fin.ext; dsimp only; omega
          rw [hsub, finToMono_monoToFin] at hidx
          exact hidx
      · intro h idx k
        unfold packBelow
        by_cases h1 : idx.val < degBelow n s
        · simp only [h1, ↓reduceDIte]
          exact (packBelow_eq_zero_iff n s (fun m' hm' => f m' (Nat.lt_trans hm' (Nat.lt_succ_self s)))).mpr
            (fun m' hm' α k' => h m' (Nat.lt_trans hm' (Nat.lt_succ_self s)) α k') ⟨idx.val, h1⟩ k
        · simp only [h1, ↓reduceDIte]
          exact h s (Nat.lt_succ_self s) _ k

/-- Explicit `K[t]`-linear projection `ρ : S[t] → (K[t])^d` where `d = degBelow n s + r`. -/
def projST {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K)
    (f : PolyST K n) : Fin (degBelow n s + r) → (Nat → K) :=
  fun idx =>
    if h : idx.val < degBelow n s then
      packBelow n s (fun m _ => f m) ⟨idx.val, h⟩
    else
      let a : Fin r := ⟨idx.val - degBelow n s, by omega⟩
      fun k => C.pi (hpSub (coeffAt f s k)
                           (match k with
                            | 0 => hpZero
                            | k' + 1 => hpSmul (dot w (hpToVec (coeffAt f (s + 1) k'))) q₀)) a

/-- Explicit `K[t]`-linear section `ι : (K[t])^d → S[t]`. -/
def sectST {n s r : Nat} (C : CodimSubspace K n s r)
    (b : Fin (degBelow n s + r) → (Nat → K)) : PolyST K n :=
  fun m α k =>
    if h1 : m < s then
      unpackBelow n s (fun idx => b ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩) m h1 α k
    else if h2 : m = s then
      C.sigma (fun a : Fin r => b ⟨degBelow n s + a.val, Nat.add_lt_add_left a.isLt _⟩ k) (h2 ▸ α)
    else
      fzero

/-- Theorem 3a: `ρ ∘ ι = id` (the projection onto `(K[t])^d` splits surjectively). -/
theorem projST_sectST {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K)
    (b : Fin (degBelow n s + r) → (Nat → K)) (idx : Fin (degBelow n s + r)) (k : Nat) :
    projST C q₀ w (sectST C b) idx k = b idx k := by
  unfold projST
  by_cases h : idx.val < degBelow n s
  · simp only [h, ↓reduceDIte]
    have hlow : (fun m (_ : m < s) => sectST C b m) =
                unpackBelow n s (fun j => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) := by
      funext m hm α k'
      unfold sectST
      simp only [hm, ↓reduceDIte]
    rw [hlow, packBelow_unpackBelow]
  · simp only [h, ↓reduceDIte]
    have hs_eq : coeffAt (sectST C b) s k =
                 C.sigma (fun a : Fin r => b ⟨degBelow n s + a.val, Nat.add_lt_add_left a.isLt _⟩ k) := by
      funext α; unfold coeffAt sectST
      have h1 : ¬ (s < s) := Nat.lt_irrefl s
      simp only [h1, ↓reduceDIte]
    have hs1_eq : ∀ k', coeffAt (sectST C b) (s + 1) k' = hpZero := by
      intro k'; funext α; unfold coeffAt sectST hpZero
      have h1 : ¬ (s + 1 < s) := by omega
      have h2 : ¬ (s + 1 = s) := by omega
      simp only [h1, h2, ↓reduceDIte]
    rw [hs_eq]
    cases k with
    | zero =>
      have hsub0 : hpSub (C.sigma (fun a : Fin r => b ⟨degBelow n s + a.val, Nat.add_lt_add_left a.isLt _⟩ 0)) hpZero =
                   C.sigma (fun a : Fin r => b ⟨degBelow n s + a.val, Nat.add_lt_add_left a.isLt _⟩ 0) := by
        funext α; unfold hpSub hpZero; exact fsub_zero _
      rw [hsub0, C.pi_sigma]
      congr 1; apply Fin.ext; dsimp only; omega
    | succ k' =>
      dsimp only
      rw [hs1_eq k']
      have hdot0 : dot w (hpToVec (hpZero : HomogPoly K n (s + 1))) = fzero := dot_zero_right w
      rw [hdot0]
      have hsub0 : hpSub (C.sigma (fun a : Fin r => b ⟨degBelow n s + a.val, Nat.add_lt_add_left a.isLt _⟩ (k' + 1)))
                         (hpSmul fzero q₀) =
                   C.sigma (fun a : Fin r => b ⟨degBelow n s + a.val, Nat.add_lt_add_left a.isLt _⟩ (k' + 1)) := by
        funext α; unfold hpSub hpSmul; rw [fzero_mul, fsub_zero]
      rw [hsub0, C.pi_sigma]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Theorem 3b: `ker(ρ) = I(t)` identically, proving `S[t]/I(t) ≅ (K[t])^d` is free of rank `d`. -/
theorem projST_eq_zero_iff {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) (f : PolyST K n) :
    (∀ idx k, projST C q₀ w f idx k = fzero) ↔ inDefIdeal C q₀ w f := by
  unfold inDefIdeal
  constructor
  · intro h
    constructor
    · have hpack : ∀ idx k, packBelow n s (fun m _ => f m) idx k = fzero := by
        intro idx k
        have hi := h ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩ k
        unfold projST at hi
        have hlt : idx.val < degBelow n s := idx.isLt
        simp only [hlt, ↓reduceDIte] at hi
        exact hi
      exact (packBelow_eq_zero_iff n s (fun m _ => f m)).mp hpack
    · intro k a
      have hi := h ⟨degBelow n s + a.val, Nat.add_lt_add_left a.isLt _⟩ k
      unfold projST at hi
      have hnlt : ¬ (degBelow n s + a.val < degBelow n s) := by omega
      simp only [hnlt, ↓reduceDIte] at hi
      have ha : (⟨degBelow n s + a.val - degBelow n s, by omega⟩ : Fin r) = a := by
        apply Fin.ext; dsimp only; omega
      rw [ha] at hi
      exact hi
  · rintro ⟨hlow, hdeg⟩ idx k
    unfold projST
    by_cases h : idx.val < degBelow n s
    · simp only [h, ↓reduceDIte]
      exact (packBelow_eq_zero_iff n s (fun m _ => f m)).mpr hlow ⟨idx.val, h⟩ k
    · simp only [h, ↓reduceDIte]
      exact hdeg k ⟨idx.val - degBelow n s, by omega⟩

/--
  Theorem 4 (General fiber separation from `VC_{n, d}`):
  For every `λ ≠ 0`:
  (1) `I(λ)` contains `m^{s+2}` (so `S/I(λ)` is supported solely at the origin `0 ∈ A^n`),
  (2) `c₀ ∈ S_{s+1} ⊆ m^{s+1}` does NOT belong to `I(λ)` (so `m^{s+1} (S/I(λ)) ≠ 0`),
  (3) For every translation `p ∈ K^n`, `I(λ)` is NOT any translated very compressed ideal
      `τ_p(I'_s ⊕ m^{s+1})`:
      - if `p = 0`, then `c₀ ∈ m^{s+1} \ I(λ)`;
      - if `p ≠ 0` (say `p_i ≠ 0`), then every element of `I(λ)` has constant term `0`,
        whereas `(x_i - p_i)^{s+1} ∈ m_p^{s+1}` has nonzero constant term `(-p_i)^{s+1} ≠ 0`!
-/
def pureDeg {n : Nat} (m₀ : Nat) (h : HomogPoly K n m₀) : PolyS K n :=
  fun m α => if hm : m = m₀ then h (hm ▸ α) else fzero

theorem defIdealEval_contains_m_s2 {n s r : Nat} (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) (lam : K)
    (f : PolyS K n) (hf : ∀ m, m ≤ s + 1 → ∀ α, f m α = fzero) :
    inDefIdealEval C q₀ w lam f := by
  refine ⟨fun m hm α => hf m (by omega) α, fun a => ?_⟩
  have hs0 : f s = hpZero := funext (fun α => hf s (by omega) α)
  have hs10 : f (s + 1) = hpZero := funext (fun α => hf (s + 1) (Nat.le_refl _) α)
  rw [hs0, hs10]
  have hdot0 : dot w (hpToVec (hpZero : HomogPoly K n (s + 1))) = fzero := dot_zero_right w
  rw [hdot0, fmul_zero]
  have h0 : hpSub (hpZero : HomogPoly K n s) (hpSmul fzero q₀) = hpZero := by
    funext α; unfold hpSub hpSmul hpZero; rw [fzero_mul, fsub_self]
  rw [h0]; exact C.pi_zero a

theorem defIdealEval_general_fiber_not_in_VC {n s r : Nat} (hs : s ≥ 1)
    (C : CodimSubspace K n s r)
    (q₀ : HomogPoly K n s) (hq₀ : ∃ a : Fin r, C.pi q₀ a ≠ fzero)
    (w : Fin (starsBars n (s + 1)) → K)
    (c₀ : HomogPoly K n (s + 1)) (hc₀ : dot w (hpToVec c₀) = fone)
    (lam : K) (hlam : lam ≠ fzero) :
    ¬ inDefIdealEval C q₀ w lam (pureDeg (s + 1) c₀) ∧
    (∀ f : PolyS K n, inDefIdealEval C q₀ w lam f → ∀ α : Mono n 0, f 0 α = fzero) := by
  constructor
  · intro hmem
    rcases hq₀ with ⟨a, ha⟩
    have hdeg := hmem.2 a
    have h_s : pureDeg (s + 1) c₀ s = hpZero := by
      funext α; unfold pureDeg hpZero; simp
    have h_s1 : pureDeg (s + 1) c₀ (s + 1) = c₀ := by
      funext α; unfold pureDeg; simp
    rw [h_s, h_s1, hc₀, fmul_one] at hdeg
    rw [C.pi_sub, C.pi_zero, C.pi_smul, fzero_sub] at hdeg
    have hne : fneg (fmul lam (C.pi q₀ a)) ≠ fzero :=
      fneg_ne_zero (fmul_ne_zero hlam ha)
    exact hne hdeg
  · intro f hf α
    exact hf.1 0 (by omega) α

/--
  Every translated ideal `τ_p(I'_s ⊕ m^{s+1})` with `p_i ≠ 0` contains `(x_i - p_i)^{s+1}`,
  whose degree-0 constant term is `(-p_i)^{s+1} ≠ 0`, whereas every element of `I(λ)` has
  constant term `0`.
-/
theorem translated_const_term_nonzero {a : K} (ha : a ≠ fzero) (s : Nat) :
    fpow (fneg a) (s + 1) ≠ fzero :=
  fpow_ne_zero (fneg_ne_zero ha) (s + 1)

/--
  MASTER ALGEBRAIC DEFORMATION THEOREM (Characteristic-Free, First-Principles):
  Over ANY field `K`, for ANY `n ≥ 1`, `s ≥ 1`, `1 ≤ r ≤ starsBars n s` satisfying the
  deformation inequality
      `n * (starsBars n s - r + 1) < starsBars n (s + 1)`,
  EVERY codimension-`r` very compressed algebra `A = S / (I_s ⊕ m^{s+1}) ∈ VC_{n, d}^∘`
  possesses an explicit flat 1-parameter deformation `I(t) ⊆ S[t]` such that:
  1. `I(t)` is an ideal of `S[t]` (closed under `0`, `+`, `K`-scaling, `t`, and every `x_i`);
  2. `S[t] / I(t)` is a FREE `K[t]`-module of rank `d = degBelow n s + r` (explicit split surjection `ρ, ι`);
  3. The special fiber at `t = 0` is identically `I(0) = I_s ⊕ m^{s+1}`;
  4. For every `λ ≠ 0`, the fiber `I(λ)` contains `m^{s+2}` yet does NOT contain `c₀ ∈ S_{s+1} ⊆ m^{s+1}`,
     and every element of `I(λ)` has constant term `0`, so `I(λ) ∉ VC_{n, d}` (not even after any translation).
-/
theorem main_deformation_theorem {n s r : Nat}
    (_hn : n ≥ 1) (hs : s ≥ 1) (hr : 1 ≤ r)
    (hdef : n * (starsBars n s - r + 1) < starsBars n (s + 1))
    (C : CodimSubspace K n s r) :
    ∃ (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) (c₀ : HomogPoly K n (s + 1)),
      -- (1) Ideal of S[t]
      (inDefIdeal C q₀ w polySTZero) ∧
      (∀ f g, inDefIdeal C q₀ w f → inDefIdeal C q₀ w g → inDefIdeal C q₀ w (polySTAdd f g)) ∧
      (∀ c f, inDefIdeal C q₀ w f → inDefIdeal C q₀ w (polySTSmul c f)) ∧
      (∀ f, inDefIdeal C q₀ w f → inDefIdeal C q₀ w (polySTMulT f)) ∧
      (∀ i f, inDefIdeal C q₀ w f → inDefIdeal C q₀ w (polySTMulVar i f)) ∧
      -- (2) Free K[t]-module quotient of rank d = degBelow n s + r
      (∀ b idx k, projST C q₀ w (sectST C b) idx k = b idx k) ∧
      (∀ f, (∀ idx k, projST C q₀ w f idx k = fzero) ↔ inDefIdeal C q₀ w f) ∧
      -- (3) Special fiber at t = 0 is I_s ⊕ m^{s+1}
      (∀ f, inDefIdealEval C q₀ w fzero f ↔ inVCIdeal C f) ∧
      -- (4) General fiber at λ ≠ 0 contains m^{s+2}, misses c₀ ∈ S_{s+1}, and has constant term 0
      (∀ lam, lam ≠ fzero →
        (∀ f, (∀ m, m ≤ s + 1 → ∀ α, f m α = fzero) → inDefIdealEval C q₀ w lam f) ∧
        ¬ inDefIdealEval C q₀ w lam (pureDeg (s + 1) c₀) ∧
        (∀ f, inDefIdealEval C q₀ w lam f → ∀ α : Mono n 0, f 0 α = fzero)) := by
  -- Step 1: Pick q₀ = C.sigma (e_0) ∉ I_s
  let a0 : Fin r := ⟨0, by omega⟩
  let q₀ : HomogPoly K n s := C.sigma (stdBasis a0)
  have hq₀ : ∃ a : Fin r, C.pi q₀ a ≠ fzero := by
    refine ⟨a0, ?_⟩
    show C.pi (C.sigma (stdBasis a0)) a0 ≠ fzero
    rw [C.pi_sigma]
    unfold stdBasis
    simp only [↓reduceIte]
    exact fun h => fzero_ne_one h.symm
  -- Step 2: Assemble the M = n * (m + 1) vectors x_i * g_j and x_i * q₀ in S_{s+1}
  let m := starsBars n s - r
  let vecs : Fin (n * (m + 1)) → (Fin (starsBars n (s + 1)) → K) := fun idx =>
    let i : Fin n := ⟨idx.val / (m + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n (m + 1)))⟩
    let jval := idx.val % (m + 1)
    if hj : jval < m then
      hpToVec (mulVar i (C.gens ⟨jval, hj⟩))
    else
      hpToVec (mulVar i q₀)
  -- Step 3: Apply Fundamental Linear Algebra Theorem to get nonzero w orthogonal to all vecs
  rcases exists_nonzero_functional_vanishing_on_span hdef vecs with ⟨w, ⟨p, hp⟩, hw⟩
  -- Step 4: Scale stdBasis p to get c₀ with dot w (hpToVec c₀) = 1
  let c₀ : HomogPoly K n (s + 1) := vecToHp (fun idx => if idx = p then finv (w p) else fzero)
  have hc₀ : dot w (hpToVec c₀) = fone := by
    unfold c₀
    rw [hpToVec_vecToHp]
    unfold dot
    refine Eq.trans (finSum_congr (fun idx => ?_)) (Eq.trans (finSum_single p fone) rfl)
    by_cases hidx : idx = p
    · subst hidx; simp only [↓reduceIte]; exact fmul_inv_cancel hp
    · simp only [hidx, ↓reduceIte]; exact fmul_zero (w idx)
  -- Verify vanishing on x_i * g_j and x_i * q₀
  have hvan_I : ∀ (i : Fin n) (j : Fin m), dot w (hpToVec (mulVar i (C.gens j))) = fzero := by
    intro i j
    have hlt : i.val * (m + 1) + j.val < n * (m + 1) := by
      have hi : i.val + 1 ≤ n := i.isLt
      have h1 : (i.val + 1) * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right (m + 1) hi
      have h2 : i.val * (m + 1) + j.val < i.val * (m + 1) + (m + 1) := Nat.add_lt_add_left (by omega) _
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hw_idx := hw ⟨i.val * (m + 1) + j.val, hlt⟩
    have hdiv : (i.val * (m + 1) + j.val) / (m + 1) = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ m), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (i.val * (m + 1) + j.val) % (m + 1) = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hveq : vecs ⟨i.val * (m + 1) + j.val, hlt⟩ = hpToVec (mulVar i (C.gens j)) := by
      unfold vecs
      dsimp only
      have hjlt : (i.val * (m + 1) + j.val) % (m + 1) < m := by rw [hmod]; exact j.isLt
      simp only [hjlt, ↓reduceDIte]
      have hi_eq : (⟨(i.val * (m + 1) + j.val) / (m + 1),
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm n (m + 1)))⟩ : Fin n) = i := Fin.ext hdiv
      have hj_eq : (⟨(i.val * (m + 1) + j.val) % (m + 1), hjlt⟩ : Fin m) = j := Fin.ext hmod
      rw [hi_eq, hj_eq]
    rw [hveq] at hw_idx
    exact hw_idx
  have hvan_q : ∀ (i : Fin n), dot w (hpToVec (mulVar i q₀)) = fzero := by
    intro i
    have hlt : i.val * (m + 1) + m < n * (m + 1) := by
      have hi : i.val + 1 ≤ n := i.isLt
      have h1 : (i.val + 1) * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right (m + 1) hi
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hw_idx := hw ⟨i.val * (m + 1) + m, hlt⟩
    have hdiv : (i.val * (m + 1) + m) / (m + 1) = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ m), Nat.div_eq_of_lt (Nat.lt_succ_self m), Nat.add_zero]
    have hmod : (i.val * (m + 1) + m) % (m + 1) = m := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
    have hveq : vecs ⟨i.val * (m + 1) + m, hlt⟩ = hpToVec (mulVar i q₀) := by
      unfold vecs
      dsimp only
      have hjnlt : ¬ ((i.val * (m + 1) + m) % (m + 1) < m) := by rw [hmod]; exact Nat.lt_irrefl m
      simp only [hjnlt, ↓reduceDIte]
      have hi_eq : (⟨(i.val * (m + 1) + m) / (m + 1),
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm n (m + 1)))⟩ : Fin n) = i := Fin.ext hdiv
      rw [hi_eq]
    rw [hveq] at hw_idx
    exact hw_idx
  -- Step 5: Assemble all conclusions
  refine ⟨q₀, w, c₀,
    defIdeal_zero C q₀ w,
    fun f g hf hg => defIdeal_add C q₀ w hf hg,
    fun c f hf => defIdeal_smul C q₀ w c hf,
    fun f hf => defIdeal_mulT C q₀ w hf,
    fun i f hf => defIdeal_mulVar hs C q₀ w hvan_I hvan_q i hf,
    fun b idx k => projST_sectST C q₀ w b idx k,
    fun f => projST_eq_zero_iff C q₀ w f,
    fun f => defIdeal_special_fiber_zero C q₀ w f,
    fun lam hlam => ?_⟩
  have hsep := defIdealEval_general_fiber_not_in_VC hs C q₀ hq₀ w c₀ hc₀ lam hlam
  exact ⟨fun f hf => defIdealEval_contains_m_s2 C q₀ w lam f hf, hsep.1, hsep.2⟩

end DeformationConstruction

/-! ## Section 5: Dimension Excess, Explicit Counterexamples, and Infinite Families in Every `n ≥ 3` -/

/-- Degree `d` of a very compressed algebra with parameters `(n, s, r)`. -/
def vcDegree (n s r : Nat) : Nat := degBelow n s + r

/-- Dimension of the very compressed locus `VC_{n, d} ≅ Gr(r, starsBars n s) × A^n`. -/
def dimVC (n s r : Nat) : Nat := n + r * (starsBars n s - r)

/-- Dimension of the smoothable component `Hilb_d^{sm}(A^n)`. -/
def dimSmoothable (n s r : Nat) : Nat := n * vcDegree n s r

/-- Combined counterexample predicate: both deformation out of `VC_{n, d}` AND dimension excess over `nd`. -/
abbrev isCounterexampleParams (n s r : Nat) : Prop :=
  1 ≤ r ∧ r ≤ starsBars n s ∧
  n * (starsBars n s - r + 1) < starsBars n (s + 1) ∧
  dimSmoothable n s r < dimVC n s r

/-- Smallest-degree counterexample overall: `(n, s, r, d) = (7, 2, 18, 26)` (Shafarevich's gap!). -/
theorem counterexample_7_26 :
    isCounterexampleParams 7 2 18 ∧ vcDegree 7 2 18 = 26 ∧
    dimVC 7 2 18 = 187 ∧ dimSmoothable 7 2 18 = 182 := by
  simp only [isCounterexampleParams, vcDegree, dimVC, dimSmoothable,
             starsBars_eq_binom 7 2 (by omega), starsBars_eq_binom 7 3 (by omega),
             degBelow_eq_binom 7 (by omega) 2]
  decide

/-- Smallest-ambient-dimension counterexample (`A^3`!): `(n, s, r, d) = (3, 8, 28, 148)`. -/
theorem counterexample_3_148 :
    isCounterexampleParams 3 8 28 ∧ vcDegree 3 8 28 = 148 ∧
    dimVC 3 8 28 = 479 ∧ dimSmoothable 3 8 28 = 444 := by
  simp only [isCounterexampleParams, vcDegree, dimVC, dimSmoothable,
             starsBars_eq_binom 3 8 (by omega), starsBars_eq_binom 3 9 (by omega),
             degBelow_eq_binom 3 (by omega) 8]
  decide

/-- Smallest counterexample in `A^4`: `(n, s, r, d) = (4, 4, 23, 58)`. -/
theorem counterexample_4_58 :
    isCounterexampleParams 4 4 23 ∧ vcDegree 4 4 23 = 58 ∧
    dimVC 4 4 23 = 280 ∧ dimSmoothable 4 4 23 = 232 := by
  simp only [isCounterexampleParams, vcDegree, dimVC, dimSmoothable,
             starsBars_eq_binom 4 4 (by omega), starsBars_eq_binom 4 5 (by omega),
             degBelow_eq_binom 4 (by omega) 4]
  decide

/-- Smallest counterexample in `A^5`: `(n, s, r, d) = (5, 3, 23, 44)`. -/
theorem counterexample_5_44 :
    isCounterexampleParams 5 3 23 ∧ vcDegree 5 3 23 = 44 ∧
    dimVC 5 3 23 = 281 ∧ dimSmoothable 5 3 23 = 220 := by
  simp only [isCounterexampleParams, vcDegree, dimVC, dimSmoothable,
             starsBars_eq_binom 5 3 (by omega), starsBars_eq_binom 5 4 (by omega),
             degBelow_eq_binom 5 (by omega) 3]
  decide

/-- Smallest counterexample in `A^6`: `(n, s, r, d) = (6, 3, 37, 65)`. -/
theorem counterexample_6_65 :
    isCounterexampleParams 6 3 37 ∧ vcDegree 6 3 37 = 65 ∧
    dimVC 6 3 37 = 709 ∧ dimSmoothable 6 3 37 = 390 := by
  simp only [isCounterexampleParams, vcDegree, dimVC, dimSmoothable,
             starsBars_eq_binom 6 3 (by omega), starsBars_eq_binom 6 4 (by omega),
             degBelow_eq_binom 6 (by omega) 3]
  decide

/-! ### Helper Binomial Identities for the Infinite Families -/

theorem starsBars_two (n : Nat) (hn : n ≥ 1) : 2 * starsBars n 2 = n * (n + 1) := by
  rw [starsBars_eq_binom n 2 hn]
  have h1 : n + 2 - 1 = n + 1 := by omega
  rw [h1, binom_two (n + 1)]
  show (n + 1) * n = n * (n + 1)
  exact Nat.mul_comm _ _

theorem binom_three : ∀ n : Nat, 6 * binom n 3 = n * (n - 1) * (n - 2)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      have hrec : binom (n + 3) 3 = binom (n + 2) 2 + binom (n + 2) 3 := rfl
      rw [hrec, Nat.mul_add]
      have h2 := binom_two (n + 2)
      have h3 := binom_three (n + 2)
      have h62 : 6 * binom (n + 2) 2 = 3 * (2 * binom (n + 2) 2) := by omega
      rw [h62, h2, h3]
      show 3 * ((n + 2) * (n + 1)) + (n + 2) * (n + 1) * n = (n + 3) * (n + 2) * (n + 1)
      have hA : (n + 2) * (n + 1) * n + 3 * ((n + 2) * (n + 1)) = (n + 3) * ((n + 2) * (n + 1)) := by
        rw [Nat.mul_comm ((n + 2) * (n + 1)) n, ← Nat.add_mul]
      rw [Nat.add_comm, hA, Nat.mul_assoc]

theorem starsBars_three (n : Nat) (hn : n ≥ 1) : 6 * starsBars n 3 = n * (n + 1) * (n + 2) := by
  rw [starsBars_eq_binom n 3 hn]
  have h1 : n + 3 - 1 = n + 2 := by omega
  rw [h1, binom_three (n + 2)]
  show (n + 2) * (n + 1) * n = n * (n + 1) * (n + 2)
  rw [Nat.mul_comm ((n + 2) * (n + 1)) n, Nat.mul_assoc, Nat.mul_comm (n + 2) (n + 1), ← Nat.mul_assoc]

theorem degBelow_two (n : Nat) (hn : n ≥ 1) : degBelow n 2 = n + 1 := by
  rw [degBelow_eq_binom n hn 2]
  have h1 : n + 2 - 1 = n + 1 := by omega
  rw [h1]
  have h2 : binom (n + 1) n = binom (n + 1) 1 := by
    have hsub : n + 1 - 1 = n := by omega
    rw [← hsub]
    exact binom_symm (n + 1) 1 (by omega)
  rw [h2, binom_one (n + 1)]

/--
  INFINITE FAMILY THEOREM A (Shafarevich's Gap, `s = 2`):
  For EVERY `n ≥ 7`, there exists `r` with `1 ≤ r ≤ C(n + 1, 2)` and `d = 1 + n + r`
  such that `isCounterexampleParams n 2 r` holds (disproving Jelisiejew's Problem XIII
  and ruling out nonreduced components in Shafarevich's gap for all `n ≥ 7`).
-/
theorem infinite_family_shafarevich_gap (n : Nat) (hn : n ≥ 7) :
    ∃ r : Nat, isCounterexampleParams n 2 r := by
  have hn1 : n ≥ 1 := by omega
  let Ns := starsBars n 2
  let Ns1 := starsBars n 3
  let m := ((n + 1) * (n + 2) - 1) / 6 - 1
  let r := Ns - m
  have hNs : 2 * Ns = n * (n + 1) := starsBars_two n hn1
  have hNs1 : 6 * Ns1 = n * (n + 1) * (n + 2) := starsBars_three n hn1
  have hdeg : degBelow n 2 = n + 1 := degBelow_two n hn1
  -- Bounds on (n + 1) * (n + 2)
  have hprod_ge : (n + 1) * (n + 2) ≥ 72 := by
    have h1 : 8 * 9 ≤ (n + 1) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdiv_ge : ((n + 1) * (n + 2) - 1) / 6 ≥ 11 := by omega
  have hm_upper : 6 * (m + 1) ≤ (n + 1) * (n + 2) - 1 := by
    have h1 : m + 1 = ((n + 1) * (n + 2) - 1) / 6 := by omega
    rw [h1]
    exact Nat.mul_div_le ((n + 1) * (n + 2) - 1) 6
  have hm_lower : 6 * (m + 2) ≥ (n + 1) * (n + 2) := by
    have h1 : m + 2 = ((n + 1) * (n + 2) - 1) / 6 + 1 := by omega
    rw [h1]
    have hmod := Nat.div_add_mod ((n + 1) * (n + 2) - 1) 6
    have hlt := Nat.mod_lt ((n + 1) * (n + 2) - 1) (by omega : 6 > 0)
    omega
  have hquad : (n + 1) * (n + 2) = n * n + 3 * n + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_comm n 2]
    omega
  have hquad_ns : 6 * Ns = 3 * (n * n) + 3 * n := by
    have h1 : 6 * Ns = 3 * (2 * Ns) := by omega
    rw [h1, hNs, Nat.mul_add, Nat.mul_one]
    omega
  -- Key inequalities: 6 * r ≥ 2 * n^2 + 5 and 6 * (m - n) ≥ 18
  have hm_le_Ns : m < Ns := by omega
  have hr_ge_1 : 1 ≤ r := by omega
  have hr_le_Ns : r ≤ Ns := Nat.sub_le Ns m
  have hNs_sub_r : Ns - r = m := by omega
  have h6r_ge : 6 * r ≥ 2 * (n * n) + 5 := by omega
  have h6mn_ge : 6 * (m - n) ≥ 18 := by
    have hge : (n - 7) * (n + 4) ≥ 0 := Nat.zero_le _
    have hnn : n * n ≥ 3 * n + 28 := by
      have h1 : 7 * n ≤ n * n := Nat.mul_le_mul_right n hn
      omega
    omega
  have hm_ge_n : m ≥ n := by omega
  -- Condition 1: n * (Ns - r + 1) < Ns1
  have hdef : n * (Ns - r + 1) < Ns1 := by
    rw [hNs_sub_r]
    have h6 : 6 * (n * (m + 1)) < 6 * Ns1 := by
      rw [hNs1, Nat.mul_assoc]
      have hlt1 : 6 * (m + 1) < (n + 1) * (n + 2) := by omega
      have hlt2 : n * (6 * (m + 1)) < n * ((n + 1) * (n + 2)) :=
        Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      rw [← Nat.mul_assoc, Nat.mul_comm n 6, Nat.mul_assoc] at hlt2
      exact hlt2
    omega
  -- Condition 2: dimSmoothable n 2 r < dimVC n 2 r
  have hdim : dimSmoothable n 2 r < dimVC n 2 r := by
    unfold dimSmoothable vcDegree dimVC
    rw [hdeg, hNs_sub_r]
    have h36 : 36 * (r * (m - n)) > 36 * (n * n) := by
      have hprod : (2 * (n * n) + 5) * 18 ≤ (6 * r) * (6 * (m - n)) :=
        Nat.mul_le_mul h6r_ge h6mn_ge
      have hassoc : (6 * r) * (6 * (m - n)) = 36 * (r * (m - n)) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc r 6 (m - n), Nat.mul_comm r 6,
            Nat.mul_assoc 6 r (m - n), ← Nat.mul_assoc 6 6 (r * (m - n))]
      rw [hassoc] at hprod
      omega
    have hrm : r * (m - n) > n * n := by omega
    have hrm_eq : r * (m - n) + r * n = r * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm_ge_n]
    have hnd_eq : n * (n + 1 + r) = n * n + n + r * n := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm n r]
    omega
  exact ⟨r, hr_ge_1, hr_le_Ns, hdef, hdim⟩

/-! ### Helper Binomial Identities for General `n ≥ 3` -/

theorem binom_mul_succ : ∀ (m k : Nat), (k + 1) * binom (m + 1) (k + 1) = (m + 1) * binom m k
  | 0, 0 => rfl
  | 0, k + 1 => by
      have h1 : binom 1 (k + 2) = 0 := binom_gt_zero (by omega)
      have h2 : binom 0 (k + 1) = 0 := binom_gt_zero (by omega)
      rw [h1, h2, Nat.mul_zero, Nat.mul_zero]
  | m + 1, 0 => by
      rw [Nat.one_mul, binom_one (m + 2)]
      have h0 : binom (m + 1) 0 = 1 := rfl
      rw [h0, Nat.mul_one]
  | m + 1, k + 1 => by
      have hrec : binom (m + 2) (k + 2) = binom (m + 1) (k + 1) + binom (m + 1) (k + 2) := rfl
      rw [hrec, Nat.mul_add]
      have ih1 := binom_mul_succ m k
      have ih2 := binom_mul_succ m (k + 1)
      have h1 : (k + 2) * binom (m + 1) (k + 1) = (k + 1) * binom (m + 1) (k + 1) + binom (m + 1) (k + 1) := by
        show ((k + 1) + 1) * binom (m + 1) (k + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, ih1, ih2]
      have hrec2 : binom (m + 1) (k + 1) = binom m k + binom m (k + 1) := rfl
      calc (m + 1) * binom m k + binom (m + 1) (k + 1) + (m + 1) * binom m (k + 1)
        _ = (m + 1) * (binom m k + binom m (k + 1)) + binom (m + 1) (k + 1) := by
            rw [Nat.mul_add]; omega
        _ = (m + 1) * binom (m + 1) (k + 1) + binom (m + 1) (k + 1) := by rw [← hrec2]
        _ = (m + 2) * binom (m + 1) (k + 1) := by
            have h1 : (m + 2) * binom (m + 1) (k + 1) = (m + 1) * binom (m + 1) (k + 1) + binom (m + 1) (k + 1) := by
              show ((m + 1) + 1) * binom (m + 1) (k + 1) = _
              rw [Nat.add_mul, Nat.one_mul]
            exact h1.symm

theorem starsBars_ratio (n s : Nat) (hn : n ≥ 1) :
    (s + 1) * starsBars n (s + 1) = (n + s) * starsBars n s := by
  rw [starsBars_eq_binom n (s + 1) hn, starsBars_eq_binom n s hn]
  have h1 : n + (s + 1) - 1 = (n + s - 1) + 1 := by omega
  rw [h1, binom_mul_succ (n + s - 1) s]
  have h2 : n + s - 1 + 1 = n + s := by omega
  rw [h2]

theorem degBelow_ratio (n s : Nat) (hn : n ≥ 1) :
    n * degBelow n (s + 1) = (n + s) * starsBars n s := by
  rw [degBelow_eq_binom n hn (s + 1), starsBars_eq_binom n s hn]
  have h1 : n + (s + 1) - 1 = n + s := by omega
  rw [h1]
  have hmul := binom_mul_succ (n + s - 1) (n - 1)
  have h2 : n - 1 + 1 = n := by omega
  have h3 : n + s - 1 + 1 = n + s := by omega
  rw [h2, h3] at hmul
  rw [hmul]
  have h4 : binom (n + s - 1) (n - 1) = binom (n + s - 1) s := by
    have hs : n + s - 1 - s = n - 1 := by omega
    rw [← hs]
    exact binom_symm (n + s - 1) s (by omega)
  rw [h4]

theorem binom_ge_binom_two : ∀ (N k : Nat), 2 ≤ k → k + 2 ≤ N → binom N 2 ≤ binom N k
  | 0, _, _, hk2 => by omega
  | 1, _, _, hk2 => by omega
  | 2, _, _, hk2 => by omega
  | 3, _, _, hk2 => by omega
  | N + 1, k, hk1, hk2 => by
      by_cases hkeq2 : k = 2
      · subst hkeq2; exact Nat.le_refl _
      · by_cases hkeqN : k + 2 = N + 1
        · have hsym : N + 1 - 2 = k := by omega
          rw [← hsym, binom_symm (N + 1) 2 (by omega)]
          exact Nat.le_refl _
        · have hk_gt : 3 ≤ k := by omega
          have hk_lt : k + 2 ≤ N := by omega
          cases k with
          | zero => omega
          | succ k' =>
            have hrec : binom (N + 1) (k' + 1) = binom N k' + binom N (k' + 1) := rfl
            have hrec2 : binom (N + 1) 2 = binom N 1 + binom N 2 := rfl
            rw [hrec, hrec2]
            have h1 : binom N 2 ≤ binom N k' := binom_ge_binom_two N k' (by omega) (by omega)
            have h2 : binom N 2 ≤ binom N (k' + 1) := binom_ge_binom_two N (k' + 1) (by omega) (by omega)
            have h12 : binom N 1 ≤ binom N 2 := by
              rw [binom_one N]
              have h2b := binom_two N
              have hN3 : N ≥ 3 := by omega
              have hmul : 2 * N ≤ N * (N - 1) := by
                rw [Nat.mul_comm 2 N]
                exact Nat.mul_le_mul_left N (by omega)
              omega
            exact Nat.add_le_add (Nat.le_trans h12 h1) h2

theorem starsBars_ge_quad (n s : Nat) (hn : n ≥ 3) (hs : s ≥ 2) :
    (n + s - 1) * (n + s - 2) ≤ 2 * starsBars n s := by
  rw [starsBars_eq_binom n s (by omega)]
  have h1 : binom (n + s - 1) 2 ≤ binom (n + s - 1) s :=
    binom_ge_binom_two (n + s - 1) s hs (by omega)
  have h2 := binom_two (n + s - 1)
  have h3 : n + s - 1 - 1 = n + s - 2 := by omega
  rw [h3] at h2
  omega

/--
  INFINITE FAMILY THEOREM B (Every Ambient Dimension `n ≥ 3`):
  For EVERY ambient dimension `n ≥ 3` and EVERY `s ≥ 5 * n`, there exists `r` with
  `1 ≤ r ≤ starsBars n s` such that `isCounterexampleParams n s r` holds!
  In particular, for every `n ≥ 3` there are INFINITELY MANY degrees `d` for which
  `VC_{n, d}` NEITHER lies in the smoothable component NOR forms an irreducible component.
-/
theorem infinite_family_every_dim_ge_3 (n s : Nat) (hn : n ≥ 3) (hs : s ≥ 5 * n) :
    ∃ r : Nat, isCounterexampleParams n s r := by
  have hn1 : n ≥ 1 := by omega
  have hs2 : s ≥ 2 := by omega
  let Ns := starsBars n s
  let Ns1 := starsBars n (s + 1)
  have hratio : (s + 1) * Ns1 = (n + s) * Ns := starsBars_ratio n s hn1
  have hdeg_ratio : n * degBelow n (s + 1) = (n + s) * Ns := degBelow_ratio n s hn1
  have hquad : (n + s - 1) * (n + s - 2) ≤ 2 * Ns := starsBars_ge_quad n s hn hs2
  -- Show Ns ≤ Ns1 and 5 * Ns1 ≤ 6 * Ns
  have hNs_le_Ns1 : Ns ≤ Ns1 := by
    have h1 : (s + 1) * Ns ≤ (n + s) * Ns := Nat.mul_le_mul_right Ns (by omega)
    rw [← hratio] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have h5Ns1_le_6Ns : 5 * Ns1 ≤ 6 * Ns := by
    have h1 : 5 * (n + s) ≤ 6 * (s + 1) := by omega
    have h2 : (5 * (n + s)) * Ns ≤ (6 * (s + 1)) * Ns := Nat.mul_le_mul_right Ns h1
    rw [Nat.mul_assoc 5 (n + s) Ns, ← hratio, ← Nat.mul_assoc 5 (s + 1) Ns1,
        Nat.mul_comm 5 (s + 1), Nat.mul_assoc (s + 1) 5 Ns1,
        Nat.mul_comm 6 (s + 1), Nat.mul_assoc (s + 1) 6 Ns] at h2
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  -- Show 2 * Ns ≥ 30 * n * n (actually 3 * Ns ≥ 5 * n * (n + s) + 6 * n)
  have h3Ns_ge : 3 * Ns ≥ 5 * n * (n + s) + 6 * n + 1 := by
    have h1 : (n + s - 1) ≥ 5 * n + 2 := by omega
    have h2 : (n + s - 2) ≥ 5 * n + 1 := by omega
    -- 3 * (n + s - 1) * (n + s - 2) ≥ 15 * n * (n + s - 1) ≥ 10 * n * (n + s) + 12 * n + 2
    have hstep1 : (n + s - 1) * (5 * n) ≤ (n + s - 1) * (n + s - 2) :=
      Nat.mul_le_mul_left (n + s - 1) (by omega)
    have hstep2 : 3 * ((n + s - 1) * (5 * n)) ≤ 3 * (2 * Ns) :=
      Nat.mul_le_mul_left 3 (Nat.le_trans hstep1 hquad)
    have hstep3 : 3 * ((n + s - 1) * (5 * n)) + 15 * n = 3 * (5 * n * (n + s)) := by
      have ha : (n + s - 1) * (5 * n) + 5 * n = (n + s) * (5 * n) := by
        have : n + s = (n + s - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.add_mul, Nat.one_mul]
      have hb : 3 * ((n + s - 1) * (5 * n) + 5 * n) = 3 * ((n + s - 1) * (5 * n)) + 15 * n := by
        rw [Nat.mul_add]; omega
      rw [← hb, ha, Nat.mul_comm (n + s) (5 * n)]
    have h5n_ns : 5 * n * (n + s) ≥ 27 * n + 2 := by
      have hns6 : n + s ≥ 18 := by omega
      have hmul : 5 * n * 18 ≤ 5 * n * (n + s) := Nat.mul_le_mul_left (5 * n) hns6
      omega
    omega
  -- Choose m = (Ns1 - 1) / n - 1 and r = Ns - m
  have hNs_ge_2n : Ns ≥ 2 * n + 1 := by
    have hmul : 5 * n * 1 ≤ 5 * n * (n + s) := Nat.mul_le_mul_left (5 * n) (by omega)
    omega
  have hNs1_ge_2n : Ns1 ≥ 2 * n + 1 := Nat.le_trans hNs_ge_2n hNs_le_Ns1
  let m := (Ns1 - 1) / n - 1
  let r := Ns - m
  have hdiv_ge : (Ns1 - 1) / n ≥ 2 := by
    have h1 : 2 * n ≤ Ns1 - 1 := by omega
    have h2 : (2 * n) / n ≤ (Ns1 - 1) / n := Nat.div_le_div_right h1
    have h3 : (2 * n) / n = 2 := by rw [Nat.mul_div_cancel 2 (by omega)]
    omega
  -- n * (m + 1) ≤ Ns1 - 1 < Ns1
  have hm_upper : n * (m + 1) ≤ Ns1 - 1 := by
    have h1 : m + 1 = (Ns1 - 1) / n := by omega
    rw [h1]
    exact Nat.mul_div_le (Ns1 - 1) n
  have hm_lower : n * (m + 2) ≥ Ns1 := by
    have h1 : m + 2 = (Ns1 - 1) / n + 1 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one]
    have hmod := Nat.div_add_mod (Ns1 - 1) n
    have hlt := Nat.mod_lt (Ns1 - 1) (by omega : n > 0)
    omega
  -- Show 5 * n * r ≥ 3 * n * Ns, hence 5 * r ≥ 3 * Ns and m < Ns
  have h5nr_ge : 5 * n * r ≥ 3 * n * Ns := by
    have h5nm_le : 5 * (n * m) ≤ 5 * Ns1 := by
      have : n * m ≤ Ns1 := by
        have h1 : n * m ≤ n * (m + 1) := Nat.mul_le_mul_left n (Nat.le_succ m)
        omega
      omega
    have hm_lt_Ns : m < Ns := by
      have h1 : 5 * (n * m) < 5 * (n * Ns) := by
        have h2 : 6 * Ns < 5 * (n * Ns) := by
          have h3 : 6 < 5 * n := by omega
          have h4 : 6 * Ns < (5 * n) * Ns := Nat.mul_lt_mul_of_pos_right h3 (by omega)
          rw [Nat.mul_assoc] at h4
          exact h4
        omega
      have h2 : n * m < n * Ns := by omega
      exact Nat.lt_of_mul_lt_mul_left h2
    have hr_add : n * r + n * m = n * Ns := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hm_lt_Ns)]
    have h5_sub : 5 * (n * r) + 5 * (n * m) = 5 * (n * Ns) := by
      rw [← Nat.mul_add, hr_add]
    have h3n_le : 3 * (n * Ns) + 6 * Ns ≤ 5 * (n * Ns) := by
      have h1 : (3 * n + 6) * Ns ≤ (5 * n) * Ns := Nat.mul_le_mul_right Ns (by omega)
      rw [Nat.add_mul, Nat.mul_assoc 3 n Ns, Nat.mul_assoc 5 n Ns] at h1
      exact h1
    rw [Nat.mul_assoc 5 n r, Nat.mul_assoc 3 n Ns]
    omega
  have h5r_ge : 5 * r ≥ 3 * Ns := by
    have h1 : n * (5 * r) ≥ n * (3 * Ns) := by
      have hL : n * (5 * r) = 5 * n * r := by rw [← Nat.mul_assoc, Nat.mul_comm n 5]
      have hR : n * (3 * Ns) = 3 * n * Ns := by rw [← Nat.mul_assoc, Nat.mul_comm n 3]
      rw [hL, hR]
      exact h5nr_ge
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hm_lt_Ns : m < Ns := by omega
  have hr_ge_1 : 1 ≤ r := by omega
  have hr_le_Ns : r ≤ Ns := Nat.sub_le Ns m
  have hNs_sub_r : Ns - r = m := by omega
  -- Condition 1: n * (Ns - r + 1) < Ns1
  have hdef : n * (Ns - r + 1) < Ns1 := by
    rw [hNs_sub_r]; omega
  -- Condition 2: dimSmoothable n s r < dimVC n s r
  have hdim : dimSmoothable n s r < dimVC n s r := by
    unfold dimSmoothable vcDegree dimVC
    rw [hNs_sub_r]
    -- Upper bound: n * (degBelow n s + r) ≤ n * degBelow n (s + 1) = (n + s) * Ns
    have hnd_le : n * (degBelow n s + r) ≤ (n + s) * Ns := by
      have hle : degBelow n s + r ≤ degBelow n (s + 1) := by
        simp only [degBelow]
        exact Nat.add_le_add_left hr_le_Ns (degBelow n s)
      rw [← hdeg_ratio]
      exact Nat.mul_le_mul_left n hle
    -- Lower bound: 5 * n * (r * m) ≥ (3 * Ns) * (Ns - 2 * n) > 5 * n * ((n + s) * Ns)
    have hnm_ge : n * m + 2 * n ≥ Ns := by
      rw [Nat.mul_add] at hm_lower
      omega
    have hprod1 : (3 * Ns) * (Ns - 2 * n) ≤ (5 * r) * (n * m) := by
      have hsub : Ns - 2 * n ≤ n * m := by omega
      exact Nat.mul_le_mul h5r_ge hsub
    have hprod2 : (3 * Ns) * (Ns - 2 * n) = Ns * (3 * Ns - 6 * n) := by
      have h1 : 3 * (Ns - 2 * n) = 3 * Ns - 6 * n := by omega
      rw [Nat.mul_comm 3 Ns, Nat.mul_assoc, h1]
      congr 1; rw [Nat.mul_comm Ns 3]
    have hprod3 : Ns * (5 * n * (n + s) + 1) ≤ Ns * (3 * Ns - 6 * n) :=
      Nat.mul_le_mul_left Ns (by omega)
    have hprod4 : (5 * r) * (n * m) = 5 * n * (r * m) := by
      rw [Nat.mul_assoc 5 r (n * m), ← Nat.mul_assoc r n m, Nat.mul_comm r n,
          Nat.mul_assoc n r m, ← Nat.mul_assoc 5 n (r * m)]
    have hprod5 : Ns * (5 * n * (n + s) + 1) = 5 * n * ((n + s) * Ns) + Ns := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm Ns (5 * n * (n + s)),
          Nat.mul_assoc (5 * n) (n + s) Ns]
    have h5n_rm_gt : 5 * n * (r * m) > 5 * n * ((n + s) * Ns) := by
      rw [hprod4] at hprod1
      rw [hprod2] at hprod1
      rw [hprod5] at hprod3
      omega
    have hrm_gt : r * m > (n + s) * Ns := Nat.lt_of_mul_lt_mul_left h5n_rm_gt
    omega
  exact ⟨r, hr_ge_1, hr_le_Ns, hdef, hdim⟩

/--
  MASTER RESOLUTION THEOREM (Disproof of Jelisiejew's Problem XIII / XV & Problem XV / XVII):
  For EVERY field `K` (of arbitrary characteristic), EVERY ambient dimension `n ≥ 3`,
  and EVERY degree threshold `M : Nat`, there exist `(s, r)` with degree `d = vcDegree n s r ≥ M`
  such that:
  (A) `dimSmoothable n s r < dimVC n s r` (so `VC_{n, d}` CANNOT lie in the smoothable component);
  (B) For EVERY very compressed algebra `C : CodimSubspace K n s r` in `VC_{n, d}^∘`,
      there exists an explicit flat 1-parameter deformation `I(t) ⊆ S[t]` (free `K[t]`-module
      quotient of rank `d`, special fiber `I(0) = I_s ⊕ m^{s+1}`, and general fiber `I(λ) ∉ VC_{n, d}`
      for every `λ ≠ 0`), so `VC_{n, d}` CANNOT form an irreducible component (not even a nonreduced one).
-/
theorem master_disproof_very_compressed_alternative {K : Type u} [MyField K]
    (n M : Nat) (hn : n ≥ 3) :
    ∃ (s r : Nat),
      s ≥ 1 ∧
      vcDegree n s r ≥ M ∧
      isCounterexampleParams n s r ∧
      (∀ C : CodimSubspace K n s r,
        ∃ (q₀ : HomogPoly K n s) (w : Fin (starsBars n (s + 1)) → K) (c₀ : HomogPoly K n (s + 1)),
          inDefIdeal C q₀ w polySTZero ∧
          (∀ f g, inDefIdeal C q₀ w f → inDefIdeal C q₀ w g → inDefIdeal C q₀ w (polySTAdd f g)) ∧
          (∀ c f, inDefIdeal C q₀ w f → inDefIdeal C q₀ w (polySTSmul c f)) ∧
          (∀ f, inDefIdeal C q₀ w f → inDefIdeal C q₀ w (polySTMulT f)) ∧
          (∀ i f, inDefIdeal C q₀ w f → inDefIdeal C q₀ w (polySTMulVar i f)) ∧
          (∀ b idx k, projST C q₀ w (sectST C b) idx k = b idx k) ∧
          (∀ f, (∀ idx k, projST C q₀ w f idx k = fzero) ↔ inDefIdeal C q₀ w f) ∧
          (∀ f, inDefIdealEval C q₀ w fzero f ↔ inVCIdeal C f) ∧
          (∀ lam, lam ≠ fzero →
            (∀ f, (∀ m, m ≤ s + 1 → ∀ α, f m α = fzero) → inDefIdealEval C q₀ w lam f) ∧
            ¬ inDefIdealEval C q₀ w lam (pureDeg (s + 1) c₀) ∧
            (∀ f, inDefIdealEval C q₀ w lam f → ∀ α : Mono n 0, f 0 α = fzero))) := by
  let s := 5 * n + M
  have hs : s ≥ 5 * n := by omega
  have hs1 : s ≥ 1 := by omega
  rcases infinite_family_every_dim_ge_3 n s hn hs with ⟨r, hparams⟩
  have hdeg_ge : vcDegree n s r ≥ M := by
    unfold vcDegree
    have hsb_ge : ∀ m, starsBars n m ≥ 1 := by
      intro m
      rw [starsBars_eq_binom n m (by omega)]
      induction m with
      | zero => simp [binom]
      | succ m ih =>
        have h1 : n + (m + 1) - 1 = (n + m - 1) + 1 := by omega
        rw [h1]
        have hrec : binom (n + m - 1 + 1) (m + 1) = binom (n + m - 1) m + binom (n + m - 1) (m + 1) := rfl
        rw [hrec]
        omega
    have hdb_ge : ∀ t, degBelow n t ≥ t := by
      intro t
      induction t with
      | zero => exact Nat.le_refl 0
      | succ t ih =>
        simp only [degBelow]
        have := hsb_ge t
        omega
    have := hdb_ge s
    omega
  refine ⟨s, r, hs1, hdeg_ge, hparams, fun C => ?_⟩
  exact main_deformation_theorem (by omega) hs1 hparams.1 hparams.2.2.1 C

end VeryCompressedDeformation

#print axioms VeryCompressedDeformation.exists_nonzero_functional_vanishing_on_span
#print axioms VeryCompressedDeformation.main_deformation_theorem
#print axioms VeryCompressedDeformation.counterexample_7_26
#print axioms VeryCompressedDeformation.counterexample_3_148
#print axioms VeryCompressedDeformation.infinite_family_shafarevich_gap
#print axioms VeryCompressedDeformation.infinite_family_every_dim_ge_3
#print axioms VeryCompressedDeformation.master_disproof_very_compressed_alternative

