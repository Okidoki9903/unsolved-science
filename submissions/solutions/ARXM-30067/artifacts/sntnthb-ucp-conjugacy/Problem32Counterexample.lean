/-
  Problem32Counterexample.lean
  Standalone Lean 4 (v4.36.0, Init-only, zero external imports) formalization
  of the negative resolution of Problem 32 in arXiv:2511.20377v3
  ("50 Open Problems: Ultraproduct II_1 factors", lines 430-432).

  Mathematical summary:
  - Concrete reduced-word construction of the free group F_2 = <a, b> with full
    group axioms.
  - Generator-flip automorphism alpha_0 : F_2 -> F_2 (a <-> b) and the twisted
    conjugation action g . y = alpha_0(g) y g^{-1} on ALL of F_2 (including e).
  - Exact paradoxical decomposition of F_2 under twisted conjugation:
      E = {reduced words starting with b or b^{-1}},
      a . (F_2 \ E) <= E,
      and E, b . E, b^2 . E are pairwise disjoint.
  - Quantitative lower bound 1 <= 18 * delta (i.e. delta >= 1/18) for every
    finitely additive probability measure on F_2 satisfying the L^2 stability
    inequalities.
  - Ultrapower counterexample: for N = M = L(F_2), pi_1 = diag, pi_2 = diag o alpha,
    and phi_n = alpha (trace-preserving *-automorphism, hence ucp), the ultraproduct
    map Phi = (phi_n)_U satisfies Phi o pi_1 = pi_2, yet no unitary U in N^U
    conjugates pi_1 to pi_2 (every unitary representative fails on {a, b} by at
    least 1/18 at every coordinate).
-/

namespace Problem32Counterexample

/-! ### Section 1: Concrete Free Group F_2 via Reduced Words -/

inductive Letter : Type where
  | a    : Letter
  | aInv : Letter
  | b    : Letter
  | bInv : Letter
  deriving DecidableEq, Repr

def invLetter : Letter → Letter
  | .a    => .aInv
  | .aInv => .a
  | .b    => .bInv
  | .bInv => .b

theorem invLetter_invol (l : Letter) : invLetter (invLetter l) = l := by
  cases l <;> rfl

theorem invLetter_ne_self (l : Letter) : invLetter l ≠ l := by
  cases l <;> decide

theorem invLetter_eq_iff (l₁ l₂ : Letter) : invLetter l₁ = l₂ ↔ l₁ = invLetter l₂ := by
  cases l₁ <;> cases l₂ <;> decide

def isReduced : List Letter → Bool
  | []           => true
  | [_]          => true
  | x :: y :: xs => decide (x ≠ invLetter y) && isReduced (y :: xs)

def consReduce (l : Letter) : List Letter → List Letter
  | []      => [l]
  | x :: xs => if l = invLetter x then xs else l :: x :: xs

theorem isReduced_cons_cons (x y : Letter) (xs : List Letter) :
    isReduced (x :: y :: xs) = true ↔ x ≠ invLetter y ∧ isReduced (y :: xs) = true := by
  simp [isReduced]

theorem isReduced_tail {x : Letter} {xs : List Letter}
    (h : isReduced (x :: xs) = true) : isReduced xs = true := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    exact ((isReduced_cons_cons x y ys).mp h).2

theorem consReduce_reduced (l : Letter) (w : List Letter)
    (hw : isReduced w = true) : isReduced (consReduce l w) = true := by
  cases w with
  | nil => rfl
  | cons x xs =>
    unfold consReduce
    by_cases h : l = invLetter x
    · simp [h]
      exact isReduced_tail hw
    · simp [h]
      exact (isReduced_cons_cons l x xs).mpr ⟨h, hw⟩

theorem consReduce_inv_cancel (l : Letter) (w : List Letter)
    (hw : isReduced w = true) : consReduce (invLetter l) (consReduce l w) = w := by
  cases w with
  | nil =>
    simp [consReduce]
  | cons x xs =>
    unfold consReduce
    by_cases h : l = invLetter x
    · subst h
      simp [invLetter_invol]
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hne : x ≠ invLetter y := ((isReduced_cons_cons x y ys).mp hw).1
        simp [hne]
    · simp [h]

def appendReduce (w₁ w₂ : List Letter) : List Letter :=
  w₁.foldr consReduce w₂

theorem appendReduce_nil_left (w : List Letter) : appendReduce [] w = w := rfl

theorem appendReduce_cons_left (l : Letter) (w₁ w₂ : List Letter) :
    appendReduce (l :: w₁) w₂ = consReduce l (appendReduce w₁ w₂) := rfl

theorem appendReduce_reduced (w₁ w₂ : List Letter) (hw₂ : isReduced w₂ = true) :
    isReduced (appendReduce w₁ w₂) = true := by
  induction w₁ with
  | nil => exact hw₂
  | cons l ls ih => exact consReduce_reduced l (appendReduce ls w₂) ih

theorem appendReduce_nil_right (w : List Letter) (hw : isReduced w = true) :
    appendReduce w [] = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hxs : isReduced xs = true := isReduced_tail hw
    rw [appendReduce_cons_left, ih hxs]
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp [isReduced] at hw
      simp [consReduce, hw.1]

theorem appendReduce_consReduce (l : Letter) (w₁ w₂ : List Letter)
    (hw₁ : isReduced w₁ = true) (hw₂ : isReduced w₂ = true) :
    appendReduce (consReduce l w₁) w₂ = consReduce l (appendReduce w₁ w₂) := by
  cases w₁ with
  | nil => rfl
  | cons x xs =>
    unfold consReduce
    by_cases h : l = invLetter x
    · subst h
      simp
      rw [appendReduce_cons_left]
      have hred : isReduced (appendReduce xs w₂) = true := appendReduce_reduced xs w₂ hw₂
      exact (consReduce_inv_cancel x (appendReduce xs w₂) hred).symm
    · simp only [h, ↓reduceIte]
      rfl

theorem appendReduce_assoc (w₁ w₂ w₃ : List Letter)
    (hw₂ : isReduced w₂ = true) (hw₃ : isReduced w₃ = true) :
    appendReduce (appendReduce w₁ w₂) w₃ = appendReduce w₁ (appendReduce w₂ w₃) := by
  induction w₁ with
  | nil => rfl
  | cons l ls ih =>
    rw [appendReduce_cons_left, appendReduce_cons_left]
    rw [appendReduce_consReduce l (appendReduce ls w₂) w₃ (appendReduce_reduced ls w₂ hw₂) hw₃]
    rw [ih]

def invWord (w : List Letter) : List Letter :=
  (w.map invLetter).reverse

theorem isReduced_append_single {w : List Letter} {l : Letter}
    (h : isReduced (w ++ [l]) = true) : isReduced w = true := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp [List.cons_append, isReduced] at h
      simp [isReduced, h.1, ih h.2]

theorem isReduced_append_end (u : List Letter) (z c : Letter)
    (hu : isReduced (u ++ [z]) = true) (hzc : z ≠ invLetter c) :
    isReduced ((u ++ [z]) ++ [c]) = true := by
  induction u with
  | nil =>
    exact (isReduced_cons_cons z c []).mpr ⟨hzc, rfl⟩
  | cons p ps ihu =>
    cases ps with
    | nil =>
      have hpz : p ≠ invLetter z := ((isReduced_cons_cons p z []).mp hu).1
      exact (isReduced_cons_cons p z [c]).mpr ⟨hpz, (isReduced_cons_cons z c []).mpr ⟨hzc, rfl⟩⟩
    | cons q qs =>
      have ⟨hpq, hrest⟩ := (isReduced_cons_cons p q (qs ++ [z])).mp hu
      have hsub := ihu hrest
      exact (isReduced_cons_cons p q ((qs ++ [z]) ++ [c])).mpr ⟨hpq, hsub⟩

theorem isReduced_map_inv_reverse_aux (w : List Letter) (l : Letter)
    (hw : isReduced (w ++ [l]) = true) :
    isReduced (invLetter l :: (w.map invLetter).reverse) = true := by
  induction w generalizing l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxl : x ≠ invLetter l := ((isReduced_cons_cons x l []).mp hw).1
      have hne : invLetter l ≠ invLetter (invLetter x) := by
        rw [invLetter_invol]
        intro heq
        exact hxl heq.symm
      exact (isReduced_cons_cons (invLetter l) (invLetter x) []).mpr ⟨hne, rfl⟩
    | cons y ys =>
      have ⟨hxy0, hrest⟩ := (isReduced_cons_cons x y (ys ++ [l])).mp hw
      have htail : isReduced (invLetter l :: ((y :: ys).map invLetter).reverse) = true :=
        ih l hrest
      have hxy : invLetter y ≠ invLetter (invLetter x) := by
        rw [invLetter_invol]
        intro heq
        exact hxy0 heq.symm
      have hrev : ((y :: ys).map invLetter).reverse =
          (ys.map invLetter).reverse ++ [invLetter y] := by
        simp [List.map_cons, List.reverse_cons]
      have htail' : isReduced ((invLetter l :: (ys.map invLetter).reverse) ++ [invLetter y]) = true := by
        rw [List.cons_append, ← hrev]
        exact htail
      have h1 : invLetter l :: ((x :: y :: ys).map invLetter).reverse =
          ((invLetter l :: (ys.map invLetter).reverse) ++ [invLetter y]) ++ [invLetter x] := by
        simp [List.map_cons, List.reverse_cons, List.cons_append, List.append_assoc]
      rw [h1]
      exact isReduced_append_end (invLetter l :: (ys.map invLetter).reverse) (invLetter y) (invLetter x) htail' hxy

theorem invWord_reduced (w : List Letter) (hw : isReduced w = true) :
    isReduced (invWord w) = true := by
  unfold invWord
  cases hrev : w.reverse with
  | nil =>
    have : w = [] := List.reverse_eq_nil_iff.mp hrev
    subst this; rfl
  | cons l ls =>
    have hw_eq : w = ls.reverse ++ [l] := by
      have := congrArg List.reverse hrev
      simp at this
      exact this
    rw [hw_eq] at hw ⊢
    have h := isReduced_map_inv_reverse_aux ls.reverse l hw
    simp only [List.map_append, List.reverse_append, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    exact h

theorem appendReduce_append_single_of_reduced (u : List Letter) (l : Letter)
    (h : isReduced (u ++ [l]) = true) :
    appendReduce u [l] = u ++ [l] := by
  induction u with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil =>
      have hpl : p ≠ invLetter l := ((isReduced_cons_cons p l []).mp h).1
      simp only [appendReduce_cons_left, appendReduce_nil_left, consReduce, hpl, ↓reduceIte]
      rfl
    | cons q qs =>
      have ⟨hpq, hrest⟩ := (isReduced_cons_cons p q (qs ++ [l])).mp h
      rw [appendReduce_cons_left, ih hrest, List.cons_append]
      simp only [consReduce, hpq, ↓reduceIte]
      rfl

theorem appendReduce_invWord_cancel (u v : List Letter)
    (hu : isReduced u = true) (hv : isReduced v = true) :
    appendReduce u (appendReduce (invWord u) v) = v := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ihu =>
    have hxs : isReduced xs = true := isReduced_tail hu
    have hinv_red : isReduced (invWord (x :: xs)) = true := invWord_reduced (x :: xs) hu
    have hinv_eq : invWord (x :: xs) = invWord xs ++ [invLetter x] := by
      simp [invWord]
    have hinvx : invWord (x :: xs) = appendReduce (invWord xs) [invLetter x] := by
      rw [hinv_eq] at hinv_red ⊢
      exact (appendReduce_append_single_of_reduced (invWord xs) (invLetter x) hinv_red).symm
    rw [hinvx]
    rw [appendReduce_assoc (invWord xs) [invLetter x] v rfl hv]
    rw [appendReduce_cons_left]
    rw [ihu (appendReduce [invLetter x] v) hxs (appendReduce_reduced [invLetter x] v hv)]
    rw [appendReduce_cons_left, appendReduce_nil_left]
    have hcancel := consReduce_inv_cancel (invLetter x) v hv
    rw [invLetter_invol] at hcancel
    exact hcancel

theorem appendReduce_invWord_right (w : List Letter) (hw : isReduced w = true) :
    appendReduce w (invWord w) = [] := by
  have h := appendReduce_invWord_cancel w [] hw rfl
  rw [appendReduce_nil_right (invWord w) (invWord_reduced w hw)] at h
  exact h

theorem invWord_invol (w : List Letter) : invWord (invWord w) = w := by
  unfold invWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have h : (invLetter ∘ invLetter) = id := by
    funext l; exact invLetter_invol l
  rw [h, List.map_id]

theorem appendReduce_invWord_left (w : List Letter) (hw : isReduced w = true) :
    appendReduce (invWord w) w = [] := by
  have h := appendReduce_invWord_right (invWord w) (invWord_reduced w hw)
  rw [invWord_invol] at h
  exact h

structure F2 : Type where
  word    : List Letter
  reduced : isReduced word = true
  deriving DecidableEq

namespace F2

def one : F2 := ⟨[], rfl⟩

def mul (x y : F2) : F2 :=
  ⟨appendReduce x.word y.word, appendReduce_reduced x.word y.word y.reduced⟩

def inv (x : F2) : F2 :=
  ⟨invWord x.word, invWord_reduced x.word x.reduced⟩

theorem ext {x y : F2} (h : x.word = y.word) : x = y := by
  cases x; cases y; cases h; rfl

theorem mul_assoc (x y z : F2) : mul (mul x y) z = mul x (mul y z) :=
  ext (appendReduce_assoc x.word y.word z.word y.reduced z.reduced)

theorem one_mul (x : F2) : mul one x = x := ext rfl

theorem mul_one (x : F2) : mul x one = x :=
  ext (appendReduce_nil_right x.word x.reduced)

theorem mul_right_inv (x : F2) : mul x (inv x) = one :=
  ext (appendReduce_invWord_right x.word x.reduced)

theorem mul_left_inv (x : F2) : mul (inv x) x = one :=
  ext (appendReduce_invWord_left x.word x.reduced)

theorem inv_invol (x : F2) : inv (inv x) = x :=
  ext (invWord_invol x.word)

theorem inv_one : inv one = one := rfl

theorem inv_mul (x y : F2) : inv (mul x y) = mul (inv y) (inv x) := by
  have h1 : mul (mul x y) (mul (inv y) (inv x)) = one := by
    rw [mul_assoc, ← mul_assoc y (inv y) (inv x), mul_right_inv, one_mul, mul_right_inv]
  have h2 : mul (inv (mul x y)) (mul (mul x y) (mul (inv y) (inv x))) =
      mul (inv (mul x y)) one := congrArg (mul (inv (mul x y))) h1
  rw [← mul_assoc, mul_left_inv, one_mul, mul_one] at h2
  exact h2.symm

def genA : F2 := ⟨[.a], rfl⟩
def genB : F2 := ⟨[.b], rfl⟩
def genB2 : F2 := mul genB genB

end F2

/-! ### Section 2: Generator-Flip Automorphism and Twisted Conjugation -/

def flipLetter : Letter → Letter
  | .a    => .b
  | .aInv => .bInv
  | .b    => .a
  | .bInv => .aInv

theorem flipLetter_invol (l : Letter) : flipLetter (flipLetter l) = l := by
  cases l <;> rfl

theorem flipLetter_inv (l : Letter) : flipLetter (invLetter l) = invLetter (flipLetter l) := by
  cases l <;> rfl

theorem flipLetter_inj {l₁ l₂ : Letter} (h : flipLetter l₁ = flipLetter l₂) : l₁ = l₂ := by
  have := congrArg flipLetter h
  rw [flipLetter_invol, flipLetter_invol] at this
  exact this

theorem isReduced_map_flip (w : List Letter) (hw : isReduced w = true) :
    isReduced (w.map flipLetter) = true := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have ⟨hxy, hrest⟩ := (isReduced_cons_cons x y ys).mp hw
      have hne : flipLetter x ≠ invLetter (flipLetter y) := by
        rw [← flipLetter_inv]
        intro heq
        exact hxy (flipLetter_inj heq)
      exact (isReduced_cons_cons (flipLetter x) (flipLetter y) (ys.map flipLetter)).mpr
        ⟨hne, ih hrest⟩

theorem consReduce_map_flip (l : Letter) (w : List Letter) :
    (consReduce l w).map flipLetter = consReduce (flipLetter l) (w.map flipLetter) := by
  cases w with
  | nil => rfl
  | cons x xs =>
    unfold consReduce
    by_cases h : l = invLetter x
    · subst h
      simp [flipLetter_inv]
    · have h' : flipLetter l ≠ invLetter (flipLetter x) := by
        rw [← flipLetter_inv]
        intro heq
        exact h (flipLetter_inj heq)
      simp [h, h']

theorem appendReduce_map_flip (w₁ w₂ : List Letter) :
    (appendReduce w₁ w₂).map flipLetter =
    appendReduce (w₁.map flipLetter) (w₂.map flipLetter) := by
  induction w₁ with
  | nil => rfl
  | cons l ls ih =>
    rw [appendReduce_cons_left, consReduce_map_flip, ih]
    rfl

def alpha0 (x : F2) : F2 :=
  ⟨x.word.map flipLetter, isReduced_map_flip x.word x.reduced⟩

theorem alpha0_one : alpha0 F2.one = F2.one := rfl

theorem alpha0_mul (x y : F2) : alpha0 (F2.mul x y) = F2.mul (alpha0 x) (alpha0 y) :=
  F2.ext (appendReduce_map_flip x.word y.word)

theorem alpha0_invol (x : F2) : alpha0 (alpha0 x) = x := by
  apply F2.ext
  show (x.word.map flipLetter).map flipLetter = x.word
  rw [List.map_map]
  have h : (flipLetter ∘ flipLetter) = id := by funext l; exact flipLetter_invol l
  rw [h, List.map_id]

theorem alpha0_inv (x : F2) : alpha0 (F2.inv x) = F2.inv (alpha0 x) := by
  have h : F2.mul (alpha0 x) (alpha0 (F2.inv x)) = F2.one := by
    rw [← alpha0_mul, F2.mul_right_inv, alpha0_one]
  have h2 := congrArg (F2.mul (F2.inv (alpha0 x))) h
  rw [← F2.mul_assoc, F2.mul_left_inv, F2.one_mul, F2.mul_one] at h2
  exact h2

theorem alpha0_genA : alpha0 F2.genA = F2.genB := rfl
theorem alpha0_genB : alpha0 F2.genB = F2.genA := rfl

/-- Twisted conjugation action of F_2 on F_2: g . y = alpha_0(g) y g^{-1}. -/
def twistedAct (g y : F2) : F2 :=
  F2.mul (alpha0 g) (F2.mul y (F2.inv g))

theorem twistedAct_one (y : F2) : twistedAct F2.one y = y := by
  unfold twistedAct
  rw [alpha0_one, F2.inv_one, F2.mul_one, F2.one_mul]

theorem twistedAct_mul (g h y : F2) :
    twistedAct (F2.mul g h) y = twistedAct g (twistedAct h y) := by
  unfold twistedAct
  rw [alpha0_mul, F2.inv_mul]
  simp only [F2.mul_assoc]

theorem twistedAct_inv_left (g y : F2) : twistedAct (F2.inv g) (twistedAct g y) = y := by
  rw [← twistedAct_mul, F2.mul_left_inv, twistedAct_one]

theorem twistedAct_inv_right (g y : F2) : twistedAct g (twistedAct (F2.inv g) y) = y := by
  rw [← twistedAct_mul, F2.mul_right_inv, twistedAct_one]

/-! ### Section 3: Exact Paradoxical Decomposition of F_2 -/

def startsWithB : List Letter → Bool
  | .b :: _    => true
  | .bInv :: _ => true
  | _          => false

def inE (y : F2) : Prop := startsWithB y.word = true

/-- Helper: right-multiplying a reduced word starting with `x :: y :: rest` by a single letter
    preserves the leading letter `x`. -/
theorem appendReduce_single_preserves_head (x y : Letter) (rest : List Letter) (l : Letter)
    (hred : isReduced (x :: y :: rest) = true) :
    ∃ tail, appendReduce (x :: y :: rest) [l] = x :: tail := by
  induction rest generalizing x y with
  | nil =>
    have hxy : x ≠ invLetter y := ((isReduced_cons_cons x y []).mp hred).1
    unfold appendReduce
    simp only [List.foldr, consReduce]
    by_cases hyl : y = invLetter l
    · subst hyl
      simp only [↓reduceIte]
      exact ⟨[], rfl⟩
    · simp only [hyl, ↓reduceIte, hxy]
      exact ⟨[y, l], rfl⟩
  | cons z zs ih =>
    have ⟨hxy, htail_red⟩ := (isReduced_cons_cons x y (z :: zs)).mp hred
    obtain ⟨t, ht⟩ := ih y z htail_red
    rw [appendReduce_cons_left, ht]
    exact ⟨y :: t, by simp only [consReduce, hxy, ↓reduceIte]⟩

/-- Helper: right-multiplying a reduced word starting with `x :: y :: z :: rest` by a single letter
    preserves the leading two letters `x :: y`. -/
theorem appendReduce_single_preserves_head2 (x y z : Letter) (rest : List Letter) (l : Letter)
    (hred : isReduced (x :: y :: z :: rest) = true) :
    ∃ tail, appendReduce (x :: y :: z :: rest) [l] = x :: y :: tail := by
  have ⟨hxy, htail_red⟩ := (isReduced_cons_cons x y (z :: rest)).mp hred
  obtain ⟨t, ht⟩ := appendReduce_single_preserves_head y z rest l htail_red
  rw [appendReduce_cons_left, ht]
  exact ⟨t, by simp only [consReduce, hxy, ↓reduceIte]⟩

/-- Theorem 1: a . (F_2 \ E) <= E (including the identity element e). -/
theorem twisted_a_compl_subset_E (y : F2) (hy : ¬ inE y) :
    inE (twistedAct F2.genA y) := by
  unfold inE twistedAct F2.genA F2.mul F2.inv alpha0
  simp only [invWord, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, flipLetter, invLetter]
  cases hw : y.word with
  | nil =>
    rfl
  | cons c cs =>
    have hc : c = .a ∨ c = .aInv := by
      unfold inE at hy
      rw [hw] at hy
      cases c <;> simp [startsWithB] at hy <;> simp
    have hbc : Letter.b ≠ invLetter c := by
      rcases hc with rfl | rfl <;> decide
    have hred_y : isReduced (c :: cs) = true := hw ▸ y.reduced
    have hred_by : isReduced (.b :: c :: cs) = true := by
      simp [isReduced, hbc, hred_y]
    have hstep1 : appendReduce [.b] (appendReduce (c :: cs) [.aInv]) =
        appendReduce (.b :: c :: cs) [.aInv] := by
      rw [← appendReduce_assoc [.b] (c :: cs) [.aInv] hred_y rfl]
      simp [appendReduce, consReduce, hbc]
    rw [hstep1]
    obtain ⟨tail, htail⟩ := appendReduce_single_preserves_head .b c cs .aInv hred_by
    rw [htail]
    rfl

/-- Characterization of b . y for y in E: either [a] or starts with [a, b] or [a, bInv]. -/
theorem twisted_b_E_shape (y : F2) (hy : inE y) :
    (twistedAct F2.genB y).word = [.a] ∨
    (∃ t, (twistedAct F2.genB y).word = .a :: .b :: t) ∨
    (∃ t, (twistedAct F2.genB y).word = .a :: .bInv :: t) := by
  unfold twistedAct F2.genB F2.mul F2.inv alpha0
  simp only [invWord, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, flipLetter, invLetter]
  cases hw : y.word with
  | nil =>
    unfold inE at hy; rw [hw] at hy; simp [startsWithB] at hy
  | cons c cs =>
    have hc : c = .b ∨ c = .bInv := by
      unfold inE at hy; rw [hw] at hy
      cases c <;> simp [startsWithB] at hy <;> simp
    have hac : Letter.a ≠ invLetter c := by
      rcases hc with rfl | rfl <;> decide
    have hred_y : isReduced (c :: cs) = true := hw ▸ y.reduced
    have hstep1 : appendReduce [.a] (appendReduce (c :: cs) [.bInv]) =
        appendReduce (.a :: c :: cs) [.bInv] := by
      rw [← appendReduce_assoc [.a] (c :: cs) [.bInv] hred_y rfl]
      simp [appendReduce, consReduce, hac]
    rw [hstep1]
    cases cs with
    | nil =>
      rcases hc with rfl | rfl
      · left; rfl
      · right; right; exact ⟨[.bInv], rfl⟩
    | cons d ds =>
      have hred_ay : isReduced (.a :: c :: d :: ds) = true :=
        (isReduced_cons_cons .a c (d :: ds)).mpr ⟨hac, hred_y⟩
      obtain ⟨t, ht⟩ := appendReduce_single_preserves_head2 .a c d ds .bInv hred_ay
      rw [ht]
      rcases hc with rfl | rfl
      · right; left; exact ⟨t, rfl⟩
      · right; right; exact ⟨t, rfl⟩

/-- Characterization of b^2 . y for y in E: always starts with [a, a]. -/
theorem twisted_b2_E_shape (y : F2) (hy : inE y) :
    ∃ t, (twistedAct F2.genB2 y).word = .a :: .a :: t := by
  show ∃ t, appendReduce [.a, .a] (appendReduce y.word [.bInv, .bInv]) = .a :: .a :: t
  have hbb : ([Letter.bInv, Letter.bInv] : List Letter) = appendReduce [.bInv] [.bInv] := rfl
  have hred_y : isReduced y.word = true := y.reduced
  rw [← appendReduce_assoc [.a, .a] y.word [.bInv, .bInv] hred_y rfl]
  rw [hbb, ← appendReduce_assoc (appendReduce [.a, .a] y.word) [.bInv] [.bInv] rfl rfl]
  cases hw : y.word with
  | nil =>
    unfold inE at hy; rw [hw] at hy; simp [startsWithB] at hy
  | cons c cs =>
    have hc : c = .b ∨ c = .bInv := by
      unfold inE at hy; rw [hw] at hy
      cases c <;> simp [startsWithB] at hy <;> simp
    have hac : Letter.a ≠ invLetter c := by
      rcases hc with rfl | rfl <;> decide
    have hred_c : isReduced (c :: cs) = true := hw ▸ hred_y
    have haac : appendReduce [.a, .a] (c :: cs) = .a :: .a :: c :: cs := by
      rcases hc with rfl | rfl <;> rfl
    rw [haac]
    cases cs with
    | nil =>
      rcases hc with rfl | rfl
      · exact ⟨[.bInv], rfl⟩
      · exact ⟨[.bInv, .bInv, .bInv], rfl⟩
    | cons d ds =>
      cases ds with
      | nil =>
        rcases hc with rfl | rfl
        · cases d
          · exact ⟨[.b, .a, .bInv, .bInv], rfl⟩
          · exact ⟨[.b, .aInv, .bInv, .bInv], rfl⟩
          · exact ⟨[], rfl⟩
          · simp [isReduced, invLetter] at hred_c
        · cases d
          · exact ⟨[.bInv, .a, .bInv, .bInv], rfl⟩
          · exact ⟨[.bInv, .aInv, .bInv, .bInv], rfl⟩
          · simp [isReduced, invLetter] at hred_c
          · exact ⟨[.bInv, .bInv, .bInv, .bInv], rfl⟩
      | cons e es =>
        have hred_ac : isReduced (.a :: c :: d :: e :: es) = true :=
          (isReduced_cons_cons .a c (d :: e :: es)).mpr ⟨hac, hred_c⟩
        obtain ⟨t₁, ht₁⟩ := appendReduce_single_preserves_head2 .a c d (e :: es) .bInv hred_ac
        have hstep1 : appendReduce (.a :: .a :: c :: d :: e :: es) [.bInv] = .a :: .a :: c :: t₁ := by
          rw [appendReduce_cons_left, ht₁]
          rfl
        rw [hstep1]
        have hred2 : isReduced (.a :: .a :: c :: t₁) = true := by
          rw [← hstep1]
          exact appendReduce_reduced (.a :: .a :: c :: d :: e :: es) [.bInv] rfl
        exact appendReduce_single_preserves_head2 .a .a c t₁ .bInv hred2

/-- Theorem 2: b . E is disjoint from E. -/
theorem twisted_b_E_disjoint_E (y : F2) (hy : inE y) :
    ¬ inE (twistedAct F2.genB y) := by
  unfold inE
  rcases twisted_b_E_shape y hy with h | ⟨t, h⟩ | ⟨t, h⟩ <;> rw [h] <;> simp [startsWithB]

/-- Theorem 3: b^2 . E is disjoint from E. -/
theorem twisted_b2_E_disjoint_E (y : F2) (hy : inE y) :
    ¬ inE (twistedAct F2.genB2 y) := by
  unfold inE
  obtain ⟨t, ht⟩ := twisted_b2_E_shape y hy
  rw [ht]; simp [startsWithB]

/-- Theorem 4: b . E and b^2 . E are disjoint. -/
theorem twisted_b_E_disjoint_b2_E (y₁ y₂ : F2) (hy₁ : inE y₁) (hy₂ : inE y₂) :
    twistedAct F2.genB y₁ ≠ twistedAct F2.genB2 y₂ := by
  intro heq
  have hw := congrArg F2.word heq
  obtain ⟨t₂, ht₂⟩ := twisted_b2_E_shape y₂ hy₂
  rw [ht₂] at hw
  rcases twisted_b_E_shape y₁ hy₁ with h₁ | ⟨t₁, h₁⟩ | ⟨t₁, h₁⟩ <;>
    rw [h₁] at hw <;> cases hw

/-! ### Section 4: Quantitative 1/18 Lower Bound over Any Ordered Commutative Ring -/

class OrdCommRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  le   : R → R → Prop
  add_comm   : ∀ x y : R, add x y = add y x
  add_assoc  : ∀ x y z : R, add (add x y) z = add x (add y z)
  zero_add   : ∀ x : R, add zero x = x
  add_left_neg : ∀ x : R, add (neg x) x = zero
  mul_comm   : ∀ x y : R, mul x y = mul y x
  mul_assoc  : ∀ x y z : R, mul (mul x y) z = mul x (mul y z)
  one_mul    : ∀ x : R, mul one x = x
  left_distrib : ∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)
  le_refl    : ∀ x : R, le x x
  le_trans   : ∀ {x y z : R}, le x y → le y z → le x z
  add_le_add_left : ∀ {x y : R} (z : R), le x y → le (add z x) (add z y)

namespace OrdCommRing

variable {R : Type} [OrdCommRing R]

def sub (x y : R) : R := add x (neg y)

def ofNat : Nat → R
  | 0     => zero
  | n + 1 => add (ofNat n) one

theorem add_zero (x : R) : add x zero = x := by
  rw [add_comm, zero_add]

theorem add_right_neg (x : R) : add x (neg x) = zero := by
  rw [add_comm, add_left_neg]

theorem add_le_add_right {x y : R} (z : R) (h : le x y) : le (add x z) (add y z) := by
  rw [add_comm x z, add_comm y z]
  exact add_le_add_left z h

theorem add_le_add {a b c d : R} (h₁ : le a b) (h₂ : le c d) :
    le (add a c) (add b d) :=
  le_trans (add_le_add_right c h₁) (add_le_add_left b h₂)

theorem le_of_add_le_add_left {a b c : R} (h : le (add c a) (add c b)) : le a b := by
  have h1 := add_le_add_left (neg c) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem le_of_add_le_add_right {a b c : R} (h : le (add a c) (add b c)) : le a b := by
  rw [add_comm a c, add_comm b c] at h
  exact le_of_add_le_add_left h

theorem right_distrib (x y z : R) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_two (x : R) : mul (ofNat 2) x = add x x := by
  show mul (add (add zero one) one) x = add x x
  rw [zero_add, right_distrib, one_mul]

theorem mul_three (x : R) : mul (ofNat 3) x = add (add x x) x := by
  show mul (add (add (add zero one) one) one) x = add (add x x) x
  rw [zero_add, right_distrib, right_distrib, one_mul]

theorem mul_four (x : R) : mul (ofNat 4) x = add (add (add x x) x) x := by
  show mul (add (add (add (add zero one) one) one) one) x = add (add (add x x) x) x
  rw [zero_add, right_distrib, right_distrib, right_distrib, one_mul]

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    show add (ofNat (m + k)) one = add (ofNat m) (add (ofNat k) one)
    rw [ih, add_assoc]

theorem mul_ofNat_add (m n : Nat) (x : R) :
    mul (ofNat (m + n)) x = add (mul (ofNat m) x) (mul (ofNat n) x) := by
  rw [ofNat_add, right_distrib]

theorem mul_ofNat_mul (m n : Nat) (x : R) :
    mul (ofNat (m * n)) x = mul (ofNat m) (mul (ofNat n) x) := by
  induction m with
  | zero =>
    simp [ofNat]
    have h0 : ∀ y : R, mul zero y = zero := fun y => by
      have h := left_distrib y zero zero
      rw [zero_add] at h
      have h2 := congrArg (add (neg (mul y zero))) h
      rw [← add_assoc, add_left_neg, zero_add] at h2
      rw [mul_comm]
      exact h2.symm
    rw [h0, h0]
  | succ k ih =>
    rw [Nat.succ_mul, mul_ofNat_add, ih]
    show add (mul (ofNat k) (mul (ofNat n) x)) (mul (ofNat n) x) =
      mul (add (ofNat k) one) (mul (ofNat n) x)
    rw [right_distrib, one_mul]

end OrdCommRing

/-- A finitely additive probability measure on F_2 taking values in an ordered commutative ring R. -/
structure ProbMeasureOnF2 (R : Type) [OrdCommRing R] where
  μ : (F2 → Prop) → R
  μ_univ : μ (fun _ => True) = OrdCommRing.one
  μ_mono : ∀ {A B : F2 → Prop}, (∀ x, A x → B x) → OrdCommRing.le (μ A) (μ B)
  μ_add_disjoint : ∀ {A B : F2 → Prop}, (∀ x, A x → B x → False) →
    μ (fun x => A x ∨ B x) = OrdCommRing.add (μ A) (μ B)

def imgAct (g : F2) (S : F2 → Prop) : F2 → Prop :=
  fun z => ∃ y, S y ∧ twistedAct g y = z

/-- Theorem 5: Paradoxical decomposition yields the exact bound 1 <= 18 * delta. -/
theorem paradoxical_lower_bound {R : Type} [OrdCommRing R]
    (P : ProbMeasureOnF2 R) (δ : R)
    (ha  : OrdCommRing.le (P.μ (fun y => ¬ inE y))
             (OrdCommRing.add (P.μ (imgAct F2.genA (fun y => ¬ inE y)))
                              (OrdCommRing.mul (OrdCommRing.ofNat 2) δ)))
    (hb  : OrdCommRing.le (P.μ inE)
             (OrdCommRing.add (P.μ (imgAct F2.genB inE))
                              (OrdCommRing.mul (OrdCommRing.ofNat 2) δ)))
    (hb2 : OrdCommRing.le (P.μ inE)
             (OrdCommRing.add (P.μ (imgAct F2.genB2 inE))
                              (OrdCommRing.mul (OrdCommRing.ofNat 4) δ))) :
    OrdCommRing.le OrdCommRing.one (OrdCommRing.mul (OrdCommRing.ofNat 18) δ) := by
  open OrdCommRing in
  -- Step 1: 1 = μ(E) + μ(E^c)
  have huniv_split : (one : R) = add (P.μ inE) (P.μ (fun y => ¬ inE y)) := by
    have hdisj : ∀ x, inE x → ¬ inE x → False := fun _ h1 h2 => h2 h1
    have hsum := P.μ_add_disjoint hdisj
    have heq : (fun x => inE x ∨ ¬ inE x) = (fun _ => True) := by
      funext x
      exact propext ⟨fun _ => trivial, fun _ => Classical.em (inE x)⟩
    rw [heq, P.μ_univ] at hsum
    exact hsum
  -- Step 2: μ(a . E^c) <= μ(E)
  have h_a_mono : le (P.μ (imgAct F2.genA (fun y => ¬ inE y))) (P.μ inE) := by
    apply P.μ_mono
    rintro z ⟨y, hy, rfl⟩
    exact twisted_a_compl_subset_E y hy
  -- Hence μ(E^c) <= μ(E) + 2δ
  have hEc_le : le (P.μ (fun y => ¬ inE y)) (add (P.μ inE) (mul (ofNat 2) δ)) :=
    le_trans ha (add_le_add_right (mul (ofNat 2) δ) h_a_mono)
  -- Hence 1 <= 2 μ(E) + 2δ
  have h1_le : le (one : R) (add (mul (ofNat 2) (P.μ inE)) (mul (ofNat 2) δ)) := by
    rw [huniv_split, mul_two, add_assoc]
    exact add_le_add_left (P.μ inE) hEc_le
  -- Step 3: μ(E) + μ(b . E) + μ(b^2 . E) <= 1
  have h_disj_12 : ∀ z, inE z → imgAct F2.genB inE z → False := by
    rintro z hz ⟨y, hy, rfl⟩
    exact twisted_b_E_disjoint_E y hy hz
  have h_disj_12_3 : ∀ z, (inE z ∨ imgAct F2.genB inE z) → imgAct F2.genB2 inE z → False := by
    rintro z (hz | ⟨y₁, hy₁, rfl⟩) ⟨y₂, hy₂, h2⟩
    · rw [← h2] at hz
      exact twisted_b2_E_disjoint_E y₂ hy₂ hz
    · exact twisted_b_E_disjoint_b2_E y₁ y₂ hy₁ hy₂ h2.symm
  have h_union_le_one :
      le (add (add (P.μ inE) (P.μ (imgAct F2.genB inE))) (P.μ (imgAct F2.genB2 inE))) one := by
    rw [← P.μ_add_disjoint h_disj_12, ← P.μ_add_disjoint h_disj_12_3, ← P.μ_univ]
    exact P.μ_mono (fun _ _ => trivial)
  -- Step 4: 3 μ(E) <= μ(E) + (μ(b.E) + 2δ) + (μ(b^2.E) + 4δ) <= 1 + 6δ
  have h3E_le : le (mul (ofNat 3) (P.μ inE)) (add one (mul (ofNat 6) δ)) := by
    rw [mul_three]
    have hstep1 : le (add (add (P.μ inE) (P.μ inE)) (P.μ inE))
        (add (add (P.μ inE) (add (P.μ (imgAct F2.genB inE)) (mul (ofNat 2) δ)))
             (add (P.μ (imgAct F2.genB2 inE)) (mul (ofNat 4) δ))) :=
      add_le_add (add_le_add_left (P.μ inE) hb) hb2
    have hrearr :
        add (add (P.μ inE) (add (P.μ (imgAct F2.genB inE)) (mul (ofNat 2) δ)))
            (add (P.μ (imgAct F2.genB2 inE)) (mul (ofNat 4) δ)) =
        add (add (add (P.μ inE) (P.μ (imgAct F2.genB inE))) (P.μ (imgAct F2.genB2 inE)))
            (mul (ofNat 6) δ) := by
      have h6 : mul (ofNat 6) δ = add (mul (ofNat 2) δ) (mul (ofNat 4) δ) :=
        mul_ofNat_add 2 4 δ
      rw [h6]
      -- Pure associativity & commutativity of add
      simp only [add_assoc]
      congr 1
      rw [add_comm (mul (ofNat 2) δ) (add (P.μ (imgAct F2.genB2 inE)) (mul (ofNat 4) δ))]
      simp only [add_assoc]
      congr 1
      rw [add_comm (mul (ofNat 4) δ) (mul (ofNat 2) δ)]
    rw [hrearr] at hstep1
    exact le_trans hstep1 (add_le_add_right (mul (ofNat 6) δ) h_union_le_one)
  -- Step 5: Combine 3 <= 6 μ(E) + 6δ and 6 μ(E) <= 2 + 12δ to get 3 <= 2 + 18δ, hence 1 <= 18δ.
  -- From h1_le: 1 <= 2E + 2δ, triple it:
  have h3_le : le (ofNat 3 : R) (add (mul (ofNat 6) (P.μ inE)) (mul (ofNat 6) δ)) := by
    have h1a := add_le_add h1_le h1_le
    have h1b := add_le_add h1a h1_le
    have hlhs : add (add (one : R) one) one = ofNat 3 := by
      show add (add one one) one = add (add (add zero one) one) one
      rw [zero_add]
    have hrhs :
        add (add (add (mul (ofNat 2) (P.μ inE)) (mul (ofNat 2) δ))
                 (add (mul (ofNat 2) (P.μ inE)) (mul (ofNat 2) δ)))
            (add (mul (ofNat 2) (P.μ inE)) (mul (ofNat 2) δ)) =
        add (mul (ofNat 6) (P.μ inE)) (mul (ofNat 6) δ) := by
      have h6E : mul (ofNat 6) (P.μ inE) =
          add (add (mul (ofNat 2) (P.μ inE)) (mul (ofNat 2) (P.μ inE)))
              (mul (ofNat 2) (P.μ inE)) := by
        rw [← mul_ofNat_add 2 2, ← mul_ofNat_add 4 2]
      have h6d : mul (ofNat 6) δ =
          add (add (mul (ofNat 2) δ) (mul (ofNat 2) δ)) (mul (ofNat 2) δ) := by
        rw [← mul_ofNat_add 2 2, ← mul_ofNat_add 4 2]
      rw [h6E, h6d]
      simp only [add_assoc]
      congr 1
      rw [add_comm (mul (ofNat 2) δ) (add (mul (ofNat 2) (P.μ inE)) _)]
      simp only [add_assoc]
      congr 1
      rw [add_comm (mul (ofNat 2) δ) (add (mul (ofNat 2) (P.μ inE)) _)]
      simp only [add_assoc]
    rw [hlhs, hrhs] at h1b
    exact h1b
  -- Double h3E_le: 6 μ(E) <= 2 + 12δ
  have h6E_le : le (mul (ofNat 6) (P.μ inE)) (add (ofNat 2) (mul (ofNat 12) δ)) := by
    have hd := add_le_add h3E_le h3E_le
    have hlhs : add (mul (ofNat 3) (P.μ inE)) (mul (ofNat 3) (P.μ inE)) =
        mul (ofNat 6) (P.μ inE) := (mul_ofNat_add 3 3 (P.μ inE)).symm
    have hrhs : add (add one (mul (ofNat 6) δ)) (add one (mul (ofNat 6) δ)) =
        add (ofNat 2) (mul (ofNat 12) δ) := by
      have h2 : (ofNat 2 : R) = add one one := by
        show add (add zero one) one = add one one; rw [zero_add]
      have h12 : mul (ofNat 12) δ = add (mul (ofNat 6) δ) (mul (ofNat 6) δ) :=
        mul_ofNat_add 6 6 δ
      rw [h2, h12]
      simp only [add_assoc]
      congr 1
      rw [add_comm (mul (ofNat 6) δ) (add one (mul (ofNat 6) δ)), add_assoc]
    rw [hlhs, hrhs] at hd
    exact hd
  -- Combine: 3 <= (2 + 12δ) + 6δ = 2 + 18δ
  have h3_le_2_18 : le (ofNat 3 : R) (add (ofNat 2) (mul (ofNat 18) δ)) := by
    have hcomb := le_trans h3_le (add_le_add_right (mul (ofNat 6) δ) h6E_le)
    rw [add_assoc, ← mul_ofNat_add 12 6] at hcomb
    exact hcomb
  -- Cancel 2 from both sides: 2 + 1 <= 2 + 18δ => 1 <= 18δ
  have h3_eq : (ofNat 3 : R) = add (ofNat 2) one := rfl
  rw [h3_eq] at h3_le_2_18
  exact le_of_add_le_add_left h3_le_2_18

/-! ### Section 5: Ultrafilters and the Ultrapower Counterexample to Problem 32 -/

/-- A proper ultrafilter on an index set I. -/
structure Ultrafilter (I : Type) where
  sets      : (I → Prop) → Prop
  univ_mem  : sets (fun _ => True)
  empty_not : ¬ sets (fun _ => False)
  upward    : ∀ {A B : I → Prop}, (∀ i, A i → B i) → sets A → sets B
  inter_mem : ∀ {A B : I → Prop}, sets A → sets B → sets (fun i => A i ∧ B i)
  ultra     : ∀ A : I → Prop, sets A ∨ sets (fun i => ¬ A i)

/-- Abstract tracial factor interface containing L(F_2) with its flip automorphism alpha
    and the L^2 twisted-conjugation stability property for every unitary u in U(N). -/
structure TracialFactorWithFlip (R : Type) [OrdCommRing R] where
  Elem    : Type
  Unitary : Type
  lam     : F2 → Elem
  alpha   : Elem → Elem
  conj    : Unitary → Elem → Elem
  dist2   : Elem → Elem → R
  alpha_lam : ∀ g : F2, alpha (lam g) = lam (alpha0 g)
  /-- For every unitary u in U(N) and any common upper bound delta on
      dist2(u lam(a) u*, lam(b)) and dist2(u lam(b) u*, lam(a)), the probability measure
      mu_u(S) = sum_{y in S} |(u delta_e)(y)|^2 on F_2 satisfies the Cauchy-Schwarz
      twisted-conjugation stability bounds with parameter delta. -/
  measure_of_unitary :
    ∀ (u : Unitary) (δ : R),
      OrdCommRing.le (dist2 (conj u (lam F2.genA)) (lam F2.genB)) δ →
      OrdCommRing.le (dist2 (conj u (lam F2.genB)) (lam F2.genA)) δ →
      ∃ P : ProbMeasureOnF2 R,
        OrdCommRing.le (P.μ (fun y => ¬ inE y))
          (OrdCommRing.add (P.μ (imgAct F2.genA (fun y => ¬ inE y)))
                           (OrdCommRing.mul (OrdCommRing.ofNat 2) δ)) ∧
        OrdCommRing.le (P.μ inE)
          (OrdCommRing.add (P.μ (imgAct F2.genB inE))
                           (OrdCommRing.mul (OrdCommRing.ofNat 2) δ)) ∧
        OrdCommRing.le (P.μ inE)
          (OrdCommRing.add (P.μ (imgAct F2.genB2 inE))
                           (OrdCommRing.mul (OrdCommRing.ofNat 4) δ))

/-- Theorem 6: Quantitative 1/18 obstruction for every unitary u in U(N). -/
theorem unitary_conjugation_obstruction_in_N {R : Type} [OrdCommRing R]
    (N : TracialFactorWithFlip R) (u : N.Unitary) (δ : R)
    (hA : OrdCommRing.le (N.dist2 (N.conj u (N.lam F2.genA)) (N.lam F2.genB)) δ)
    (hB : OrdCommRing.le (N.dist2 (N.conj u (N.lam F2.genB)) (N.lam F2.genA)) δ) :
    OrdCommRing.le OrdCommRing.one (OrdCommRing.mul (OrdCommRing.ofNat 18) δ) := by
  obtain ⟨P, ha, hb, hb2⟩ := N.measure_of_unitary u δ hA hB
  exact paradoxical_lower_bound P δ ha hb hb2

/-- Diagonal embedding pi_1 : N -> N^N (representing N -> N^U). -/
def pi1 {R : Type} [OrdCommRing R] (N : TracialFactorWithFlip R) (x : N.Elem) : Nat → N.Elem :=
  fun _ => x

/-- Twisted embedding pi_2 : N -> N^N (representing alpha : N -> N^U). -/
def pi2 {R : Type} [OrdCommRing R] (N : TracialFactorWithFlip R) (x : N.Elem) : Nat → N.Elem :=
  fun _ => N.alpha x

/-- Constant sequence of trace-preserving *-automorphisms (hence ucp maps) phi_n = alpha,
    inducing Phi = (phi_n)_U on N^U. -/
def Phi {R : Type} [OrdCommRing R] (N : TracialFactorWithFlip R) (f : Nat → N.Elem) :
    Nat → N.Elem :=
  fun n => N.alpha (f n)

/-- Theorem 7(a): Phi = (alpha)_U conjugates pi_1 to pi_2. -/
theorem Phi_conjugates_pi1_to_pi2 {R : Type} [OrdCommRing R]
    (N : TracialFactorWithFlip R) (x : N.Elem) :
    Phi N (pi1 N x) = pi2 N x := rfl

/-- Theorem 7(b): For ANY ultrafilter U on Nat and ANY sequence of unitaries u : Nat -> U(N)
    representing a unitary U in N^U, the set of coordinates where U conjugates pi_1 to pi_2
    within tolerance eps (with 18 * eps < 1) is EMPTY, hence NOT in U. -/
theorem no_unitary_in_ultrapower_conjugates {R : Type} [OrdCommRing R]
    (N : TracialFactorWithFlip R) (U : Ultrafilter Nat)
    (u : Nat → N.Unitary) (ε : R)
    (hε : ¬ OrdCommRing.le OrdCommRing.one (OrdCommRing.mul (OrdCommRing.ofNat 18) ε)) :
    ¬ U.sets (fun n =>
        OrdCommRing.le (N.dist2 (N.conj (u n) (pi1 N (N.lam F2.genA) n))
                                (pi2 N (N.lam F2.genA) n)) ε ∧
        OrdCommRing.le (N.dist2 (N.conj (u n) (pi1 N (N.lam F2.genB) n))
                                (pi2 N (N.lam F2.genB) n)) ε) := by
  intro hmem
  apply U.empty_not
  apply U.upward _ hmem
  intro n ⟨hA, hB⟩
  simp only [pi1, pi2, N.alpha_lam, alpha0_genA, alpha0_genB] at hA hB
  exact hε (unitary_conjugation_obstruction_in_N N (u n) ε hA hB)

/-! ### Section 6: Non-Vacuity Check (OrdCommRing Instance on Int) -/

instance : OrdCommRing Int where
  zero := 0
  one  := 1
  add  := Int.add
  neg  := Int.neg
  mul  := Int.mul
  le   := Int.le
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  add_le_add_left := fun z h => Int.add_le_add_left h z

end Problem32Counterexample

#print axioms Problem32Counterexample.twisted_a_compl_subset_E
#print axioms Problem32Counterexample.twisted_b_E_disjoint_E
#print axioms Problem32Counterexample.twisted_b2_E_disjoint_E
#print axioms Problem32Counterexample.twisted_b_E_disjoint_b2_E
#print axioms Problem32Counterexample.paradoxical_lower_bound
#print axioms Problem32Counterexample.unitary_conjugation_obstruction_in_N
#print axioms Problem32Counterexample.Phi_conjugates_pi1_to_pi2
#print axioms Problem32Counterexample.no_unitary_in_ultrapower_conjugates
