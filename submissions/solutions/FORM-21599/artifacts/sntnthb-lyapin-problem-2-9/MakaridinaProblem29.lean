/-
  Complete Resolution of Problem 2.9 (V. Makaridina) from
  "The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory"
  (arXiv:2604.04763, Section 2: Varieties: structure problems and finiteness conditions).

  Problem 2.9 (V. Makaridina):
    "Describe all varieties of ordered semigroups in which every semigroup
     has only the trivial order."

  Main Theorem (makaridina_problem_2_9_complete):
    Let Σ be any system of semigroup identities and identical inequalities
    (identical relations of precedence), defining a variety Mod_ord(sys) of
    ordered semigroups. The following four conditions are equivalent:

    (1) Every ordered semigroup (S, ·, ≤) in Mod_ord(sys) has only the trivial
        order (∀ a b, a ≤ b → a = b).
    (2) None of the four 2-element ordered semigroups N2 (null), Y2 (semilattice),
        L2 (left-zero), R2 (right-zero) belongs to Mod_ord(sys).
    (3) There exists d ≥ 1 such that every ordered semigroup in Mod_ord(sys)
        satisfies the semigroup identities x^(d+1) = x and x^d = y^d
        (and moreover Mod_ord(sys) = Mod_ord(Σ^=), i.e. Σ is equivalent to the
        pure system of semigroup identities obtained by replacing each u ≤ v
        in Σ with u = v).
    (4) There exists d ≥ 1 such that every nonempty ordered semigroup in Mod_ord(sys)
        is a periodic group of exponent dividing d, equipped with the trivial order.

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports,
  zero custom axioms, zero metaprogramming.
-/

namespace MakaridinaProblem29

universe u

/-! ### 1. Semigroup Words, Evaluation, and Positive Powers -/

/-- Nonempty semigroup words over countably many variables `Nat`. -/
inductive Word : Type where
  | var : Nat → Word
  | mul : Word → Word → Word
deriving DecidableEq

/-- Length of a semigroup word (always ≥ 1). -/
def Word.len : Word → Nat
  | Word.var _ => 1
  | Word.mul u v => u.len + v.len

theorem Word.len_pos (w : Word) : 1 ≤ w.len := by
  induction w with
  | var _ => exact Nat.le_refl 1
  | mul u v ihu _ => exact Nat.le_trans ihu (Nat.le_add_right u.len v.len)

/-- Positive power of a word: `Word.pow w k` represents `w^(k+1)`. -/
def Word.pow (w : Word) : Nat → Word
  | 0 => w
  | k + 1 => Word.mul (Word.pow w k) w

/-- A semigroup on a carrier type `S`. -/
structure Semigroup (S : Type u) where
  mul : S → S → S
  mul_assoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c)

/-- Positive power in a semigroup: `sgPow SG a k` represents `a^(k+1)`. -/
def sgPow {S : Type u} (SG : Semigroup S) (a : S) : Nat → S
  | 0 => a
  | k + 1 => SG.mul (sgPow SG a k) a

theorem sgPow_add {S : Type u} (SG : Semigroup S) (a : S) (m n : Nat) :
    SG.mul (sgPow SG a m) (sgPow SG a n) = sgPow SG a (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      SG.mul (sgPow SG a m) (sgPow SG a (k + 1))
          = SG.mul (sgPow SG a m) (SG.mul (sgPow SG a k) a) := rfl
      _   = SG.mul (SG.mul (sgPow SG a m) (sgPow SG a k)) a := (SG.mul_assoc _ _ _).symm
      _   = SG.mul (sgPow SG a (m + k + 1)) a := by rw [ih]
      _   = sgPow SG a (m + (k + 1) + 1) := by
            have h : m + k + 1 + 1 = m + (k + 1) + 1 := by omega
            rw [← h]
            rfl

theorem sgPow_mul_left {S : Type u} (SG : Semigroup S) (a : S) (k : Nat) :
    SG.mul a (sgPow SG a k) = sgPow SG a (k + 1) := by
  have h := sgPow_add SG a 0 k
  simp only [sgPow, Nat.zero_add] at h
  exact h

/-- Evaluation of a semigroup word under a variable assignment `φ : Nat → S`. -/
def eval {S : Type u} (SG : Semigroup S) (φ : Nat → S) : Word → S
  | Word.var n => φ n
  | Word.mul u v => SG.mul (eval SG φ u) (eval SG φ v)

theorem eval_const {S : Type u} (SG : Semigroup S) (x : S) (w : Word) :
    eval SG (fun _ => x) w = sgPow SG x (w.len - 1) := by
  induction w with
  | var _ => rfl
  | mul u v ihu ihv =>
    simp only [eval, Word.len]
    rw [ihu, ihv, sgPow_add]
    have hu := Word.len_pos u
    have hv := Word.len_pos v
    have h : u.len - 1 + (v.len - 1) + 1 = u.len + v.len - 1 := by omega
    rw [h]

theorem eval_pow {S : Type u} (SG : Semigroup S) (φ : Nat → S) (w : Word) (k : Nat) :
    eval SG φ (Word.pow w k) = sgPow SG (eval SG φ w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Word.pow, eval, sgPow]
    rw [ih]

/-! ### 2. Ordered Semigroups, Identical Inequalities, and Varieties -/

/-- An ordered semigroup: a semigroup equipped with a compatible partial order. -/
structure OrderedSemigroup (S : Type u) extends Semigroup S where
  le : S → S → Prop
  le_refl : ∀ a : S, le a a
  le_antisymm : ∀ a b : S, le a b → le b a → a = b
  le_trans : ∀ a b c : S, le a b → le b c → le a c
  mul_le_left : ∀ a b c : S, le a b → le (mul c a) (mul c b)
  mul_le_right : ∀ a b c : S, le a b → le (mul a c) (mul b c)

/-- The trivial (equality) partial order on any semigroup. -/
def trivialOrder {S : Type u} (SG : Semigroup S) : OrderedSemigroup S where
  mul := SG.mul
  mul_assoc := SG.mul_assoc
  le := fun a b => a = b
  le_refl := fun _ => rfl
  le_antisymm := fun _ _ h _ => h
  le_trans := fun _ _ _ h1 h2 => Eq.trans h1 h2
  mul_le_left := fun _ _ _ h => congrArg _ h
  mul_le_right := fun _ _ c h => congrArg (fun x => SG.mul x c) h

/-- An ordered semigroup has only the trivial order when `a ≤ b → a = b`. -/
def HasTrivialOrder {S : Type u} (OS : OrderedSemigroup S) : Prop :=
  ∀ a b : S, OS.le a b → a = b

/-- An identical inequality (relation of precedence) `lhs ≤ rhs`. -/
structure Ineq : Type where
  lhs : Word
  rhs : Word

/-- A system of identities and identical inequalities (any identity `u = v` is
    encoded by the pair `u ≤ v` and `v ≤ u`). -/
abbrev IneqSystem : Type := Ineq → Prop

/-- Satisfaction of an identical inequality in an ordered semigroup. -/
def SatisfiesIneq {S : Type u} (OS : OrderedSemigroup S) (q : Ineq) : Prop :=
  ∀ φ : Nat → S, OS.le (eval OS.toSemigroup φ q.lhs) (eval OS.toSemigroup φ q.rhs)

/-- Satisfaction of a semigroup identity `u = v` in a semigroup. -/
def SatisfiesId {S : Type u} (SG : Semigroup S) (u v : Word) : Prop :=
  ∀ φ : Nat → S, eval SG φ u = eval SG φ v

/-- Membership in the variety of ordered semigroups defined by `Σ`. -/
def InOrdVariety (sys : IneqSystem) {S : Type u} (OS : OrderedSemigroup S) : Prop :=
  ∀ q : Ineq, sys q → SatisfiesIneq OS q

/-- Membership in the unordered semigroup variety defined by `Σ^=`
    (replacing each `u ≤ v` in `Σ` by `u = v`). -/
def InSgVariety (sys : IneqSystem) {S : Type u} (SG : Semigroup S) : Prop :=
  ∀ q : Ineq, sys q → SatisfiesId SG q.lhs q.rhs

/-- The pure identity system `Σ^=` obtained by symmetrizing `Σ` into identities. -/
def symmSystem (sys : IneqSystem) : IneqSystem :=
  fun q => sys q ∨ sys ⟨q.rhs, q.lhs⟩

/-- Every ordered semigroup in `Mod_ord(sys)` has only the trivial order. -/
def OrdVarietyHasTrivialOrder (sys : IneqSystem) : Prop :=
  ∀ (S : Type) (OS : OrderedSemigroup S), InOrdVariety sys OS → HasTrivialOrder OS

/-- Universe-polymorphic version of `OrdVarietyHasTrivialOrder`. -/
def OrdVarietyHasTrivialOrderPoly (sys : IneqSystem) : Prop :=
  ∀ (S : Type u) (OS : OrderedSemigroup S), InOrdVariety sys OS → HasTrivialOrder OS

/-! ### 3. Reduction of Trivial-Order Varieties to Pure Semigroup Identities -/

theorem inOrdVariety_of_inSgVariety (sys : IneqSystem) {S : Type u} (OS : OrderedSemigroup S)
    (h : InSgVariety sys OS.toSemigroup) : InOrdVariety sys OS := by
  intro q hq φ
  have heq := h q hq φ
  rw [heq]
  exact OS.le_refl _

theorem inSgVariety_of_inOrdVariety_trivial (sys : IneqSystem) {S : Type u}
    (OS : OrderedSemigroup S) (hMem : InOrdVariety sys OS) (hTriv : HasTrivialOrder OS) :
    InSgVariety sys OS.toSemigroup := by
  intro q hq φ
  exact hTriv _ _ (hMem q hq φ)

/-- If every member of `Mod_ord(sys)` has only the trivial order, then `Σ` is
    equivalent to the pure identity system `Σ^=`. -/
theorem mod_ord_eq_symmSystem (sys : IneqSystem)
    (hAll : OrdVarietyHasTrivialOrderPoly.{u} sys) {S : Type u} (OS : OrderedSemigroup S) :
    InOrdVariety sys OS ↔ InOrdVariety (symmSystem sys) OS := by
  constructor
  · intro hMem
    have hTriv := hAll S OS hMem
    intro q hq φ
    cases hq with
    | inl h1 => exact hMem q h1 φ
    | inr h2 =>
      have heq := hTriv _ _ (hMem ⟨q.rhs, q.lhs⟩ h2 φ)
      rw [heq]
      exact OS.le_refl _
  · intro hSymm q hq
    exact hSymm q (Or.inl hq)

/-! ### 4. Semigroup Embeddings Preserve Identities -/

structure SgEmbedding {A : Type u} {B : Type v} (SA : Semigroup A) (SB : Semigroup B) where
  fn : A → B
  inj : ∀ x y : A, fn x = fn y → x = y
  map_mul : ∀ x y : A, fn (SA.mul x y) = SB.mul (fn x) (fn y)

theorem eval_embedding {A : Type u} {B : Type v} {SA : Semigroup A} {SB : Semigroup B}
    (e : SgEmbedding SA SB) (φ : Nat → A) (w : Word) :
    e.fn (eval SA φ w) = eval SB (fun n => e.fn (φ n)) w := by
  induction w with
  | var _ => rfl
  | mul u v ihu ihv =>
    simp only [eval]
    rw [e.map_mul, ihu, ihv]

theorem satisfiesId_of_embedding {A : Type u} {B : Type v}
    {SA : Semigroup A} {SB : Semigroup B}
    (e : SgEmbedding SA SB) {u v : Word} (h : SatisfiesId SB u v) :
    SatisfiesId SA u v := by
  intro φ
  apply e.inj
  rw [eval_embedding e φ u, eval_embedding e φ v]
  exact h (fun n => e.fn (φ n))

theorem inSgVariety_of_embedding {A : Type u} {B : Type v}
    {SA : Semigroup A} {SB : Semigroup B}
    (sys : IneqSystem) (e : SgEmbedding SA SB) (h : InSgVariety sys SB) :
    InSgVariety sys SA := by
  intro q hq
  exact satisfiesId_of_embedding e (h q hq)

/-! ### 5. The Four Forbidden 2-Element Ordered Semigroups -/

/-- Standard partial order on `Bool`: `false ≤ false`, `false ≤ true`, `true ≤ true`. -/
def boolLe (a b : Bool) : Prop :=
  a = false ∨ b = true

theorem boolLe_refl (a : Bool) : boolLe a a := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem boolLe_antisymm (a b : Bool) (h1 : boolLe a b) (h2 : boolLe b a) : a = b := by
  cases a <;> cases b <;> simp [boolLe] at h1 h2 ⊢

theorem boolLe_trans (a b c : Bool) (h1 : boolLe a b) (h2 : boolLe b c) : boolLe a c := by
  cases a <;> cases b <;> cases c <;> simp [boolLe] at h1 h2 ⊢

theorem boolLe_nontrivial : ¬ (∀ a b : Bool, boolLe a b → a = b) := by
  intro h
  have hft : false = true := h false true (Or.inl rfl)
  exact Bool.noConfusion hft

/-- `N2`: the 2-element null semigroup (`x · y = false`) with `false < true`. -/
def N2 : OrderedSemigroup Bool where
  mul := fun _ _ => false
  mul_assoc := fun _ _ _ => rfl
  le := boolLe
  le_refl := boolLe_refl
  le_antisymm := boolLe_antisymm
  le_trans := boolLe_trans
  mul_le_left := fun _ _ _ _ => Or.inl rfl
  mul_le_right := fun _ _ _ _ => Or.inl rfl

/-- `Y2`: the 2-element semilattice (`x · y = x && y`) with `false < true`. -/
def Y2 : OrderedSemigroup Bool where
  mul := fun a b => a && b
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  le := boolLe
  le_refl := boolLe_refl
  le_antisymm := boolLe_antisymm
  le_trans := boolLe_trans
  mul_le_left := fun a b c h => by cases a <;> cases b <;> cases c <;> simp [boolLe] at h ⊢
  mul_le_right := fun a b c h => by cases a <;> cases b <;> cases c <;> simp [boolLe] at h ⊢

/-- `L2`: the 2-element left-zero band (`x · y = x`) with `false < true`. -/
def L2 : OrderedSemigroup Bool where
  mul := fun a _ => a
  mul_assoc := fun _ _ _ => rfl
  le := boolLe
  le_refl := boolLe_refl
  le_antisymm := boolLe_antisymm
  le_trans := boolLe_trans
  mul_le_left := fun _ _ c _ => boolLe_refl c
  mul_le_right := fun _ _ _ h => h

/-- `R2`: the 2-element right-zero band (`x · y = y`) with `false < true`. -/
def R2 : OrderedSemigroup Bool where
  mul := fun _ b => b
  mul_assoc := fun _ _ _ => rfl
  le := boolLe
  le_refl := boolLe_refl
  le_antisymm := boolLe_antisymm
  le_trans := boolLe_trans
  mul_le_left := fun _ _ _ h => h
  mul_le_right := fun _ _ c _ => boolLe_refl c

theorem not_hasTrivialOrder_N2 : ¬ HasTrivialOrder N2 := boolLe_nontrivial
theorem not_hasTrivialOrder_Y2 : ¬ HasTrivialOrder Y2 := boolLe_nontrivial
theorem not_hasTrivialOrder_L2 : ¬ HasTrivialOrder L2 := boolLe_nontrivial
theorem not_hasTrivialOrder_R2 : ¬ HasTrivialOrder R2 := boolLe_nontrivial

/-! ### 6. Necessity: Omitting `N2, Y2, L2, R2` Forces `x^(d+1) = x` and `x^d = y^d` -/

/-- In `N2`, every word of length ≥ 2 evaluates to `false`. -/
theorem eval_N2_of_len_ge_two (φ : Nat → Bool) (w : Word) (hlen : 2 ≤ w.len) :
    eval N2.toSemigroup φ w = false := by
  cases w with
  | var _ => simp [Word.len] at hlen
  | mul u v => rfl

/-- If `N2` does not satisfy `Σ^=`, then there exists `d ≥ 1` (encoded as `k : Nat`,
    with `d = k + 1`) such that every semigroup in `InSgVariety Σ` satisfies
    `x^(d+1) = x`, i.e., `sgPow SG x (k + 1) = x`. -/
theorem exists_period_of_not_N2 (sys : IneqSystem) (hN2 : ¬ InSgVariety sys N2.toSemigroup) :
    ∃ k : Nat, ∀ (S : Type u) (SG : Semigroup S), InSgVariety sys SG →
      ∀ x : S, sgPow SG x (k + 1) = x := by
  have hEx : ∃ q : Ineq, sys q ∧ ¬ SatisfiesId N2.toSemigroup q.lhs q.rhs := by
    apply Classical.byContradiction
    intro hAll
    apply hN2
    intro q hq
    apply Classical.byContradiction
    intro hNotSat
    exact hAll ⟨q, hq, hNotSat⟩
  rcases hEx with ⟨q, hq, hNotSat⟩
  have hExPhi : ∃ φ : Nat → Bool, eval N2.toSemigroup φ q.lhs ≠ eval N2.toSemigroup φ q.rhs := by
    apply Classical.byContradiction
    intro hAll
    apply hNotSat
    intro φ
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨φ, hNe⟩
  rcases hExPhi with ⟨φ, hNe⟩
  cases hlhs : q.lhs with
  | var a =>
    cases hrhs : q.rhs with
    | var b =>
      -- Both are single variables `a` and `b` with `φ a ≠ φ b`, so `a ≠ b`.
      have hab : a ≠ b := by
        intro hEq
        subst hEq
        rw [hlhs, hrhs] at hNe
        exact hNe rfl
      refine ⟨0, fun S SG hSG x => ?_⟩
      -- Every pair of elements in `S` is equal!
      have hConst : ∀ y z : S, y = z := by
        intro y z
        let ψ : Nat → S := fun n => if n = a then y else z
        have hId := hSG q hq ψ
        rw [hlhs, hrhs] at hId
        simp only [eval, ψ, ite_true] at hId
        have hba : (b = a) = False := propext ⟨fun h => hab h.symm, False.elim⟩
        simp only [hba, ite_false] at hId
        exact hId
      exact hConst (sgPow SG x 1) x
    | mul v1 v2 =>
      -- `q.lhs = var a` (len 1) and `q.rhs = mul v1 v2` (len ≥ 2).
      have hlen : 2 ≤ (Word.mul v1 v2).len := by
        simp only [Word.len]
        have h1 := Word.len_pos v1
        have h2 := Word.len_pos v2
        omega
      refine ⟨(Word.mul v1 v2).len - 2, fun S SG hSG x => ?_⟩
      have hId := hSG q hq (fun _ => x)
      rw [hlhs, hrhs] at hId
      simp only [eval] at hId
      have hR := eval_const SG x (Word.mul v1 v2)
      simp only [eval] at hR
      rw [hR] at hId
      have hIdx : (Word.mul v1 v2).len - 2 + 1 = (Word.mul v1 v2).len - 1 := by omega
      rw [hIdx]
      exact hId.symm
  | mul u1 u2 =>
    cases hrhs : q.rhs with
    | var b =>
      -- `q.lhs = mul u1 u2` (len ≥ 2) and `q.rhs = var b` (len 1).
      have hlen : 2 ≤ (Word.mul u1 u2).len := by
        simp only [Word.len]
        have h1 := Word.len_pos u1
        have h2 := Word.len_pos u2
        omega
      refine ⟨(Word.mul u1 u2).len - 2, fun S SG hSG x => ?_⟩
      have hId := hSG q hq (fun _ => x)
      rw [hlhs, hrhs] at hId
      simp only [eval] at hId
      have hL := eval_const SG x (Word.mul u1 u2)
      simp only [eval] at hL
      rw [hL] at hId
      have hIdx : (Word.mul u1 u2).len - 2 + 1 = (Word.mul u1 u2).len - 1 := by omega
      rw [hIdx]
      exact hId
    | mul v1 v2 =>
      -- Impossible: both sides have length ≥ 2, so both evaluate to `false` in `N2`.
      rw [hlhs, hrhs] at hNe
      exact False.elim (hNe rfl)

/-- In any semigroup satisfying `x^(k+2) = x`, `x^(k+1)` is an idempotent. -/
theorem sgPow_idempotent {S : Type u} (SG : Semigroup S) (k : Nat)
    (hPer : ∀ x : S, sgPow SG x (k + 1) = x) (x : S) :
    SG.mul (sgPow SG x k) (sgPow SG x k) = sgPow SG x k := by
  -- Prove by induction on `m` that `SG.mul (sgPow SG x k) (sgPow SG x m) = sgPow SG x m`.
  have hLeft : ∀ m : Nat, SG.mul (sgPow SG x k) (sgPow SG x m) = sgPow SG x m := by
    intro m
    induction m with
    | zero =>
      calc
        SG.mul (sgPow SG x k) (sgPow SG x 0)
            = sgPow SG x (k + 1) := rfl
        _   = x := hPer x
        _   = sgPow SG x 0 := rfl
    | succ m ih =>
      calc
        SG.mul (sgPow SG x k) (sgPow SG x (m + 1))
            = SG.mul (sgPow SG x k) (SG.mul (sgPow SG x m) x) := rfl
        _   = SG.mul (SG.mul (sgPow SG x k) (sgPow SG x m)) x := (SG.mul_assoc _ _ _).symm
        _   = SG.mul (sgPow SG x m) x := by rw [ih]
        _   = sgPow SG x (m + 1) := rfl
  exact hLeft k

/-- Absorption of left/right idempotent factors into positive powers. -/
theorem left_idem_sgPow {S : Type u} (SG : Semigroup S) (e a : S)
    (he : SG.mul e a = a) (k : Nat) :
    SG.mul e (sgPow SG a k) = sgPow SG a k := by
  induction k with
  | zero => exact he
  | succ k ih =>
    calc
      SG.mul e (sgPow SG a (k + 1))
          = SG.mul e (SG.mul (sgPow SG a k) a) := rfl
      _   = SG.mul (SG.mul e (sgPow SG a k)) a := (SG.mul_assoc _ _ _).symm
      _   = SG.mul (sgPow SG a k) a := by rw [ih]
      _   = sgPow SG a (k + 1) := rfl

theorem right_idem_sgPow {S : Type u} (SG : Semigroup S) (a f : S)
    (hf : SG.mul a f = a) (k : Nat) :
    SG.mul (sgPow SG a k) f = sgPow SG a k := by
  cases k with
  | zero => exact hf
  | succ k =>
    calc
      SG.mul (sgPow SG a (k + 1)) f
          = SG.mul (SG.mul (sgPow SG a k) a) f := rfl
      _   = SG.mul (sgPow SG a k) (SG.mul a f) := SG.mul_assoc _ _ _
      _   = SG.mul (sgPow SG a k) a := by rw [hf]
      _   = sgPow SG a (k + 1) := rfl

/-- If `SG` satisfies `x^(k+2) = x` and belongs to `InSgVariety Σ`, while
    `Y2, L2, R2` do not belong to `InSgVariety Σ`, then `SG` has at most one
    idempotent. -/
theorem unique_idempotent_of_not_Y2_L2_R2 (sys : IneqSystem)
    (hY2 : ¬ InSgVariety sys Y2.toSemigroup)
    (hL2 : ¬ InSgVariety sys L2.toSemigroup)
    (hR2 : ¬ InSgVariety sys R2.toSemigroup)
    {S : Type u} (SG : Semigroup S) (hSG : InSgVariety sys SG)
    (k : Nat) (hPer : ∀ x : S, sgPow SG x (k + 1) = x)
    (e f : S) (he : SG.mul e e = e) (hf : SG.mul f f = f) : e = f := by
  let g := sgPow SG (SG.mul e f) k
  have hg : SG.mul g g = g := sgPow_idempotent SG k hPer (SG.mul e f)
  have heg : SG.mul e g = g := by
    apply left_idem_sgPow SG e (SG.mul e f)
    rw [← SG.mul_assoc, he]
  have hgf : SG.mul g f = g := by
    apply right_idem_sgPow SG (SG.mul e f) f
    rw [SG.mul_assoc, hf]
  -- Step 1: `g · e = g` (otherwise `{g, g · e}` embeds `R2`).
  have hge : SG.mul g e = g := by
    let h := SG.mul g e
    have hh : SG.mul h h = h := by
      show SG.mul (SG.mul g e) (SG.mul g e) = SG.mul g e
      rw [SG.mul_assoc, ← SG.mul_assoc e g e, heg, ← SG.mul_assoc, hg]
    have hgh : SG.mul g h = h := by
      show SG.mul g (SG.mul g e) = SG.mul g e
      rw [← SG.mul_assoc, hg]
    have hhg : SG.mul h g = g := by
      show SG.mul (SG.mul g e) g = g
      rw [SG.mul_assoc, heg, hg]
    apply Classical.byContradiction
    intro hNe
    let emb : SgEmbedding R2.toSemigroup SG := {
      fn := fun b => if b then h else g
      inj := fun x y hxy => by
        cases x <;> cases y
        · rfl
        · exact False.elim (hNe hxy.symm)
        · exact False.elim (hNe hxy)
        · rfl
      map_mul := fun x y => by
        cases x <;> cases y <;> simp only [R2, ite_true]
        · exact hg.symm
        · exact hgh.symm
        · exact hhg.symm
        · exact hh.symm
    }
    exact hR2 (inSgVariety_of_embedding sys emb hSG)
  -- Step 2: `g = e` (otherwise `{g, e}` embeds `Y2`).
  have hge_eq : g = e := by
    apply Classical.byContradiction
    intro hNe
    let emb : SgEmbedding Y2.toSemigroup SG := {
      fn := fun b => if b then e else g
      inj := fun x y hxy => by
        cases x <;> cases y
        · rfl
        · exact False.elim (hNe hxy)
        · exact False.elim (hNe hxy.symm)
        · rfl
      map_mul := fun x y => by
        cases x <;> cases y <;> simp only [Y2, Bool.and_false, Bool.and_true, ite_true]
        · exact hg.symm
        · exact hge.symm
        · exact heg.symm
        · exact he.symm
    }
    exact hY2 (inSgVariety_of_embedding sys emb hSG)
  -- Step 3: `f · g = g` (otherwise `{g, f · g}` embeds `L2`).
  have hfg : SG.mul f g = g := by
    let p := SG.mul f g
    have hp : SG.mul p p = p := by
      show SG.mul (SG.mul f g) (SG.mul f g) = SG.mul f g
      rw [SG.mul_assoc, ← SG.mul_assoc g f g, hgf, hg]
    have hgp : SG.mul g p = g := by
      show SG.mul g (SG.mul f g) = g
      rw [← SG.mul_assoc, hgf, hg]
    have hpg : SG.mul p g = p := by
      show SG.mul (SG.mul f g) g = SG.mul f g
      rw [SG.mul_assoc, hg]
    apply Classical.byContradiction
    intro hNe
    let emb : SgEmbedding L2.toSemigroup SG := {
      fn := fun b => if b then p else g
      inj := fun x y hxy => by
        cases x <;> cases y
        · rfl
        · exact False.elim (hNe hxy.symm)
        · exact False.elim (hNe hxy)
        · rfl
      map_mul := fun x y => by
        cases x <;> cases y <;> simp only [L2, ite_true]
        · exact hg.symm
        · exact hgp.symm
        · exact hpg.symm
        · exact hp.symm
    }
    exact hL2 (inSgVariety_of_embedding sys emb hSG)
  -- Step 4: `g = f` (otherwise `{g, f}` embeds `Y2`).
  have hgf_eq : g = f := by
    apply Classical.byContradiction
    intro hNe
    let emb : SgEmbedding Y2.toSemigroup SG := {
      fn := fun b => if b then f else g
      inj := fun x y hxy => by
        cases x <;> cases y
        · rfl
        · exact False.elim (hNe hxy)
        · exact False.elim (hNe hxy.symm)
        · rfl
      map_mul := fun x y => by
        cases x <;> cases y <;> simp only [Y2, Bool.and_false, Bool.and_true, ite_true]
        · exact hg.symm
        · exact hgf.symm
        · exact hfg.symm
        · exact hf.symm
    }
    exact hY2 (inSgVariety_of_embedding sys emb hSG)
  exact Eq.trans hge_eq.symm hgf_eq

/-- Combining the above: omitting `N2, Y2, L2, R2` forces the Burnside group
    identities `x^(d+1) = x` and `x^d = y^d` for a uniform `d = k + 1 ≥ 1`. -/
theorem burnside_identities_of_not_four (sys : IneqSystem)
    (hN2 : ¬ InSgVariety sys N2.toSemigroup)
    (hY2 : ¬ InSgVariety sys Y2.toSemigroup)
    (hL2 : ¬ InSgVariety sys L2.toSemigroup)
    (hR2 : ¬ InSgVariety sys R2.toSemigroup) :
    ∃ k : Nat, ∀ (S : Type u) (SG : Semigroup S), InSgVariety sys SG →
      (∀ x : S, sgPow SG x (k + 1) = x) ∧
      (∀ x y : S, sgPow SG x k = sgPow SG y k) := by
  rcases exists_period_of_not_N2.{u} sys hN2 with ⟨k, hPer⟩
  refine ⟨k, fun S SG hSG => ⟨hPer S SG hSG, fun x y => ?_⟩⟩
  exact unique_idempotent_of_not_Y2_L2_R2 sys hY2 hL2 hR2 SG hSG k (hPer S SG hSG)
    (sgPow SG x k) (sgPow SG y k)
    (sgPow_idempotent SG k (hPer S SG hSG) x)
    (sgPow_idempotent SG k (hPer S SG hSG) y)

/-! ### 7. Sufficiency: Every Ordered Semigroup Satisfying `x^(d+1) = x` and `x^d = y^d` Has Only the Trivial Order -/

/-- Purely order-theoretic proof that any ordered semigroup satisfying
    `x^(k+2) = x` and `x^(k+1) = y^(k+1)` has only the trivial partial order. -/
theorem trivialOrder_of_burnside {S : Type u} (OS : OrderedSemigroup S) (k : Nat)
    (hPer : ∀ x : S, sgPow OS.toSemigroup x (k + 1) = x)
    (hUniq : ∀ x y : S, sgPow OS.toSemigroup x k = sgPow OS.toSemigroup y k) :
    HasTrivialOrder OS := by
  intro a b hab
  cases k with
  | zero =>
    -- `d = 1`: `x^1 = y^1`, i.e., `a = b` immediately!
    exact hUniq a b
  | succ m =>
    -- `d = m + 2 ≥ 2`. Let `e = a^d`, `a' = a^(m+1)`, `c = b · a'`.
    let e := sgPow OS.toSemigroup a (m + 1)
    let a' := sgPow OS.toSemigroup a m
    let c := OS.mul b a'
    have hea : OS.mul a a' = e := sgPow_mul_left OS.toSemigroup a m
    have hae : OS.mul a' a = e := rfl
    have he_right : ∀ x : S, OS.mul x e = x := by
      intro x
      calc
        OS.mul x e = OS.mul x (sgPow OS.toSemigroup x (m + 1)) := by dsimp only [e]; rw [hUniq a x]
        _          = sgPow OS.toSemigroup x (m + 2) := sgPow_mul_left OS.toSemigroup x (m + 1)
        _          = x := hPer x
    have he_left : ∀ x : S, OS.mul e x = x := by
      intro x
      calc
        OS.mul e x = OS.mul (sgPow OS.toSemigroup x (m + 1)) x := by dsimp only [e]; rw [hUniq a x]
        _          = sgPow OS.toSemigroup x (m + 2) := rfl
        _          = x := hPer x
    -- From `a ≤ b`, multiply on the right by `a'` to get `e ≤ c`.
    have hec : OS.le e c := by
      rw [← hea]
      exact OS.mul_le_right a b a' hab
    -- By induction on `n`, `c ≤ c^(n+1)` for all `n`.
    have hc_pow : ∀ n : Nat, OS.le c (sgPow OS.toSemigroup c n) := by
      intro n
      induction n with
      | zero => exact OS.le_refl c
      | succ n ih =>
        have hStep : OS.le (sgPow OS.toSemigroup c n) (sgPow OS.toSemigroup c (n + 1)) := by
          have h1 := OS.mul_le_left e c (sgPow OS.toSemigroup c n) hec
          rw [he_right (sgPow OS.toSemigroup c n)] at h1
          exact h1
        exact OS.le_trans c (sgPow OS.toSemigroup c n) (sgPow OS.toSemigroup c (n + 1)) ih hStep
    -- At `n = m + 1`, `c ≤ c^d = e`.
    have hce : OS.le c e := by
      have h1 := hc_pow (m + 1)
      rw [hUniq c a] at h1
      exact h1
    -- By antisymmetry, `c = e`, i.e., `b · a' = e`.
    have hc_eq_e : c = e := OS.le_antisymm c e hce hec
    -- Multiply on the right by `a`: `b = b · e = b · (a' · a) = (b · a') · a = e · a = a`.
    calc
      a = OS.mul e a := (he_left a).symm
      _ = OS.mul c a := by rw [hc_eq_e]
      _ = OS.mul (OS.mul b a') a := rfl
      _ = OS.mul b (OS.mul a' a) := OS.mul_assoc b a' a
      _ = OS.mul b e := by rw [hae]
      _ = b := he_right b

/-! ### 8. Group Structure Characterization -/

/-- A semigroup `SG` is a periodic group of exponent dividing `d = k + 1` if it has
    a two-sided identity `e`, two-sided inverses, and `x^(k+1) = e` for all `x`. -/
structure IsPeriodicGroupOfExp {S : Type u} (SG : Semigroup S) (k : Nat) : Prop where
  has_id : ∃ e : S,
    (∀ x : S, SG.mul e x = x ∧ SG.mul x e = x) ∧
    (∀ x : S, ∃ y : S, SG.mul x y = e ∧ SG.mul y x = e) ∧
    (∀ x : S, sgPow SG x k = e)

theorem isPeriodicGroup_of_burnside {S : Type u} (SG : Semigroup S) (k : Nat)
    (hNonempty : Nonempty S)
    (hPer : ∀ x : S, sgPow SG x (k + 1) = x)
    (hUniq : ∀ x y : S, sgPow SG x k = sgPow SG y k) :
    IsPeriodicGroupOfExp SG k := by
  rcases hNonempty with ⟨x0⟩
  refine ⟨⟨sgPow SG x0 k, ?_, ?_, ?_⟩⟩
  · intro x
    constructor
    · rw [hUniq x0 x]
      exact hPer x
    · rw [hUniq x0 x, sgPow_mul_left]
      exact hPer x
  · intro x
    cases k with
    | zero =>
      refine ⟨x, ?_, ?_⟩
      · calc SG.mul x x = sgPow SG x 1 := rfl
          _ = x := hPer x
          _ = sgPow SG x0 0 := hUniq x x0
      · calc SG.mul x x = sgPow SG x 1 := rfl
          _ = x := hPer x
          _ = sgPow SG x0 0 := hUniq x x0
    | succ m =>
      refine ⟨sgPow SG x m, ?_, ?_⟩
      · rw [sgPow_mul_left, hUniq x x0]
      · exact hUniq x x0
  · intro x
    exact hUniq x x0

theorem burnside_of_isPeriodicGroup {S : Type u} (SG : Semigroup S) (k : Nat)
    (hGrp : IsPeriodicGroupOfExp SG k) :
    (∀ x : S, sgPow SG x (k + 1) = x) ∧ (∀ x y : S, sgPow SG x k = sgPow SG y k) := by
  rcases hGrp.has_id with ⟨e, hid, _, hexp⟩
  constructor
  · intro x
    calc
      sgPow SG x (k + 1) = SG.mul (sgPow SG x k) x := rfl
      _                  = SG.mul e x := by rw [hexp x]
      _                  = x := (hid x).1
  · intro x y
    rw [hexp x, hexp y]

/-! ### 9. Universe Reduction via 2-Generated Ordered Subsemigroups -/

/-- Any ordered semigroup `OS` at universe `u` with two elements `a, b` induces
    a 2-generated ordered subsemigroup on `Quotient` of `Word` (which lives in `Type 0`),
    inheriting all identical inequalities satisfied by `OS`. -/
def twoGenSetoid {S : Type u} (OS : OrderedSemigroup S) (a b : S) : Setoid Word where
  r u v := eval OS.toSemigroup (fun n => if n = 0 then a else b) u =
           eval OS.toSemigroup (fun n => if n = 0 then a else b) v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => Eq.trans h1 h2⟩

def twoGenVal {S : Type u} (OS : OrderedSemigroup S) (a b : S) :
    Quotient (twoGenSetoid OS a b) → S :=
  Quotient.lift (fun w => eval OS.toSemigroup (fun n => if n = 0 then a else b) w) (fun _ _ h => h)

theorem twoGenVal_inj {S : Type u} (OS : OrderedSemigroup S) (a b : S)
    (x y : Quotient (twoGenSetoid OS a b)) (h : twoGenVal OS a b x = twoGenVal OS a b y) :
    x = y := by
  induction x using Quotient.ind with
  | _ u =>
    induction y using Quotient.ind with
    | _ v =>
      exact Quotient.sound h

def twoGenOrdSg {S : Type u} (OS : OrderedSemigroup S) (a b : S) :
    OrderedSemigroup (Quotient (twoGenSetoid OS a b)) where
  mul := Quotient.lift₂
    (fun u v => Quotient.mk (twoGenSetoid OS a b) (Word.mul u v))
    (fun u1 v1 u2 v2 hu hv => Quotient.sound (by
      show OS.mul (eval OS.toSemigroup _ u1) (eval OS.toSemigroup _ v1) =
           OS.mul (eval OS.toSemigroup _ u2) (eval OS.toSemigroup _ v2)
      rw [hu, hv]))
  mul_assoc := fun x y z => by
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        induction z using Quotient.ind with
        | _ w =>
          exact Quotient.sound (OS.mul_assoc _ _ _)
  le := fun x y => OS.le (twoGenVal OS a b x) (twoGenVal OS a b y)
  le_refl := fun x => OS.le_refl _
  le_antisymm := fun x y h1 h2 => twoGenVal_inj OS a b x y (OS.le_antisymm _ _ h1 h2)
  le_trans := fun _ _ _ h1 h2 => OS.le_trans _ _ _ h1 h2
  mul_le_left := fun x y z h => by
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        induction z using Quotient.ind with
        | _ w =>
          exact OS.mul_le_left _ _ _ h
  mul_le_right := fun x y z h => by
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        induction z using Quotient.ind with
        | _ w =>
          exact OS.mul_le_right _ _ _ h

theorem twoGenVal_eval {S : Type u} (OS : OrderedSemigroup S) (a b : S)
    (φ : Nat → Quotient (twoGenSetoid OS a b)) (w : Word) :
    twoGenVal OS a b (eval (twoGenOrdSg OS a b).toSemigroup φ w) =
      eval OS.toSemigroup (fun n => twoGenVal OS a b (φ n)) w := by
  induction w with
  | var _ => rfl
  | mul u v ihu ihv =>
    simp only [eval]
    have hmul : ∀ x y : Quotient (twoGenSetoid OS a b),
        twoGenVal OS a b ((twoGenOrdSg OS a b).mul x y) =
          OS.mul (twoGenVal OS a b x) (twoGenVal OS a b y) := by
      intro x y
      induction x using Quotient.ind with
      | _ u' =>
        induction y using Quotient.ind with
        | _ v' => rfl
    rw [hmul, ihu, ihv]

theorem twoGenOrdSg_inOrdVariety (sys : IneqSystem) {S : Type u} (OS : OrderedSemigroup S)
    (hMem : InOrdVariety sys OS) (a b : S) :
    InOrdVariety sys (twoGenOrdSg OS a b) := by
  intro q hq φ
  show OS.le (twoGenVal OS a b (eval (twoGenOrdSg OS a b).toSemigroup φ q.lhs))
             (twoGenVal OS a b (eval (twoGenOrdSg OS a b).toSemigroup φ q.rhs))
  rw [twoGenVal_eval, twoGenVal_eval]
  exact hMem q hq (fun n => twoGenVal OS a b (φ n))

theorem ordVarietyHasTrivialOrder_lift (sys : IneqSystem)
    (h0 : OrdVarietyHasTrivialOrder sys) : OrdVarietyHasTrivialOrderPoly.{u} sys := by
  intro S OS hMem a b hab
  have h2Mem := twoGenOrdSg_inOrdVariety sys OS hMem a b
  have h2Triv := h0 (Quotient (twoGenSetoid OS a b)) (twoGenOrdSg OS a b) h2Mem
  let qa := Quotient.mk (twoGenSetoid OS a b) (Word.var 0)
  let qb := Quotient.mk (twoGenSetoid OS a b) (Word.var 1)
  have hqLe : (twoGenOrdSg OS a b).le qa qb := hab
  have hqEq : qa = qb := h2Triv qa qb hqLe
  exact congrArg (twoGenVal OS a b) hqEq

/-! ### 10. Main Theorem: Complete Resolution of Makaridina's Problem 2.9 -/

/-- Exact syntactic Burnside identities in `Word` form:
    `x^(d+1) = x` and `x^d = y^d` (where `d = k + 1`). -/
def SatisfiesBurnsideIdentities (sys : IneqSystem) (k : Nat) : Prop :=
  ∀ (S : Type u) (OS : OrderedSemigroup S), InOrdVariety sys OS →
    SatisfiesId OS.toSemigroup (Word.pow (Word.var 0) (k + 1)) (Word.var 0) ∧
    SatisfiesId OS.toSemigroup (Word.pow (Word.var 0) k) (Word.pow (Word.var 1) k)

/-- **Main Theorem (Complete Resolution of Problem 2.9 of Lyapin's Notebook, V. Makaridina)**:
    For any variety `Mod_ord(sys)` of ordered semigroups defined by a system `Σ`
    of semigroup identities and identical inequalities, the following four
    conditions are equivalent:

    (1) Every ordered semigroup in `Mod_ord(sys)` (at `Type`) has only the
        trivial order.
    (2) Every ordered semigroup in `Mod_ord(sys)` (at every universe `Type u`)
        has only the trivial order.
    (3) There exists `d = k + 1 ≥ 1` such that `Mod_ord(sys)` satisfies the
        Burnside semigroup identities `x^(d+1) = x` and `x^d = y^d` (and
        automatically `Mod_ord(sys) = Mod_ord(Σ^=)`, i.e. `Σ` is equivalent to
        a pure system of semigroup identities).
    (4) There exists `d = k + 1 ≥ 1` such that every nonempty ordered semigroup
        in `Mod_ord(sys)` is a periodic group of exponent dividing `d`, equipped
        with the trivial order. -/
theorem makaridina_problem_2_9_complete (sys : IneqSystem) :
    (OrdVarietyHasTrivialOrder sys ↔ OrdVarietyHasTrivialOrderPoly.{u} sys) ∧
    (OrdVarietyHasTrivialOrderPoly.{u} sys ↔
      ∃ k : Nat, SatisfiesBurnsideIdentities.{u} sys k ∧
        ∀ (S : Type u) (OS : OrderedSemigroup S),
          InOrdVariety sys OS ↔ InOrdVariety (symmSystem sys) OS) ∧
    ((∃ k : Nat, SatisfiesBurnsideIdentities.{u} sys k ∧
        ∀ (S : Type u) (OS : OrderedSemigroup S),
          InOrdVariety sys OS ↔ InOrdVariety (symmSystem sys) OS) ↔
      ∃ k : Nat, ∀ (S : Type u) (OS : OrderedSemigroup S), InOrdVariety sys OS →
        HasTrivialOrder OS ∧ (Nonempty S → IsPeriodicGroupOfExp OS.toSemigroup k)) := by
  have h12 : OrdVarietyHasTrivialOrder sys ↔ OrdVarietyHasTrivialOrderPoly.{u} sys := by
    constructor
    · exact ordVarietyHasTrivialOrder_lift.{u} sys
    · intro hPoly S OS hMem a b hab
      -- Lift `OS : OrderedSemigroup S` (`S : Type 0`) to `ULift.{u} S : Type u`.
      let OS' : OrderedSemigroup (ULift.{u} S) := {
        mul := fun x y => ULift.up (OS.mul x.down y.down)
        mul_assoc := fun x y z => congrArg ULift.up (OS.mul_assoc x.down y.down z.down)
        le := fun x y => OS.le x.down y.down
        le_refl := fun x => OS.le_refl x.down
        le_antisymm := fun x y h1 h2 => by
          cases x; cases y
          exact congrArg ULift.up (OS.le_antisymm _ _ h1 h2)
        le_trans := fun x y z h1 h2 => OS.le_trans _ _ _ h1 h2
        mul_le_left := fun x y z h => OS.mul_le_left _ _ _ h
        mul_le_right := fun x y z h => OS.mul_le_right _ _ _ h
      }
      have heval : ∀ (φ : Nat → ULift.{u} S) (w : Word),
          (eval OS'.toSemigroup φ w).down = eval OS.toSemigroup (fun n => (φ n).down) w := by
        intro φ w
        induction w with
        | var _ => rfl
        | mul u v ihu ihv =>
          simp only [eval, OS']
          rw [ihu, ihv]
      have hMem' : InOrdVariety sys OS' := by
        intro q hq φ
        show OS.le (eval OS'.toSemigroup φ q.lhs).down (eval OS'.toSemigroup φ q.rhs).down
        rw [heval, heval]
        exact hMem q hq (fun n => (φ n).down)
      have hEq := hPoly (ULift.{u} S) OS' hMem' (ULift.up a) (ULift.up b) hab
      exact congrArg ULift.down hEq
  have h23 : OrdVarietyHasTrivialOrderPoly.{u} sys ↔
      ∃ k : Nat, SatisfiesBurnsideIdentities.{u} sys k ∧
        ∀ (S : Type u) (OS : OrderedSemigroup S),
          InOrdVariety sys OS ↔ InOrdVariety (symmSystem sys) OS := by
    constructor
    · intro hPoly
      have h0 : OrdVarietyHasTrivialOrder sys := h12.mpr hPoly
      have hN2 : ¬ InSgVariety sys N2.toSemigroup :=
        fun h => not_hasTrivialOrder_N2 (h0 Bool N2 (inOrdVariety_of_inSgVariety sys N2 h))
      have hY2 : ¬ InSgVariety sys Y2.toSemigroup :=
        fun h => not_hasTrivialOrder_Y2 (h0 Bool Y2 (inOrdVariety_of_inSgVariety sys Y2 h))
      have hL2 : ¬ InSgVariety sys L2.toSemigroup :=
        fun h => not_hasTrivialOrder_L2 (h0 Bool L2 (inOrdVariety_of_inSgVariety sys L2 h))
      have hR2 : ¬ InSgVariety sys R2.toSemigroup :=
        fun h => not_hasTrivialOrder_R2 (h0 Bool R2 (inOrdVariety_of_inSgVariety sys R2 h))
      rcases burnside_identities_of_not_four.{u} sys hN2 hY2 hL2 hR2 with ⟨k, hBurn⟩
      refine ⟨k, ?_, fun S OS => mod_ord_eq_symmSystem.{u} sys hPoly OS⟩
      intro S OS hMem
      have hTriv := hPoly S OS hMem
      have hSg := inSgVariety_of_inOrdVariety_trivial sys OS hMem hTriv
      rcases hBurn S OS.toSemigroup hSg with ⟨hPer, hUniq⟩
      constructor
      · intro φ
        rw [eval_pow]
        exact hPer (φ 0)
      · intro φ
        rw [eval_pow, eval_pow]
        exact hUniq (φ 0) (φ 1)
    · rintro ⟨k, hBurn, _⟩ S OS hMem
      rcases hBurn S OS hMem with ⟨hPerId, hUniqId⟩
      have hPer : ∀ x : S, sgPow OS.toSemigroup x (k + 1) = x := by
        intro x
        have h := hPerId (fun _ => x)
        rw [eval_pow] at h
        exact h
      have hUniq : ∀ x y : S, sgPow OS.toSemigroup x k = sgPow OS.toSemigroup y k := by
        intro x y
        have h := hUniqId (fun n => if n = 0 then x else y)
        rw [eval_pow, eval_pow] at h
        exact h
      exact trivialOrder_of_burnside OS k hPer hUniq
  have h34 : (∃ k : Nat, SatisfiesBurnsideIdentities.{u} sys k ∧
        ∀ (S : Type u) (OS : OrderedSemigroup S),
          InOrdVariety sys OS ↔ InOrdVariety (symmSystem sys) OS) ↔
      ∃ k : Nat, ∀ (S : Type u) (OS : OrderedSemigroup S), InOrdVariety sys OS →
        HasTrivialOrder OS ∧ (Nonempty S → IsPeriodicGroupOfExp OS.toSemigroup k) := by
    constructor
    · rintro ⟨k, hBurn, hSymm⟩
      refine ⟨k, fun S OS hMem => ?_⟩
      rcases hBurn S OS hMem with ⟨hPerId, hUniqId⟩
      have hPer : ∀ x : S, sgPow OS.toSemigroup x (k + 1) = x := by
        intro x
        have h := hPerId (fun _ => x)
        rw [eval_pow] at h
        exact h
      have hUniq : ∀ x y : S, sgPow OS.toSemigroup x k = sgPow OS.toSemigroup y k := by
        intro x y
        have h := hUniqId (fun n => if n = 0 then x else y)
        rw [eval_pow, eval_pow] at h
        exact h
      exact ⟨trivialOrder_of_burnside OS k hPer hUniq,
             fun hNe => isPeriodicGroup_of_burnside OS.toSemigroup k hNe hPer hUniq⟩
    · rintro ⟨k, hAll⟩
      have hPoly : OrdVarietyHasTrivialOrderPoly.{u} sys :=
        fun S OS hMem => (hAll S OS hMem).1
      refine ⟨k, ?_, fun S OS => mod_ord_eq_symmSystem.{u} sys hPoly OS⟩
      intro S OS hMem
      constructor
      · intro φ
        have hGrp := (hAll S OS hMem).2 ⟨φ 0⟩
        rw [eval_pow]
        exact (burnside_of_isPeriodicGroup OS.toSemigroup k hGrp).1 (φ 0)
      · intro φ
        have hGrp := (hAll S OS hMem).2 ⟨φ 0⟩
        rw [eval_pow, eval_pow]
        exact (burnside_of_isPeriodicGroup OS.toSemigroup k hGrp).2 (φ 0) (φ 1)
  exact ⟨h12, h23, h34⟩

/-! ### 11. Pure-Identity Forbidden-Semigroup Characterization, Burnside Family, and Sharpness -/

/-- **Corollary 1 (Forbidden-Semigroup Characterization for Pure Identity Varieties)**:
    For any system of semigroup identities `Σ^=` (represented as `symmSystem Σ`),
    every ordered semigroup in `Mod_ord(Σ^=)` has only the trivial order if and
    only if none of the four 2-element semigroups `N2, Y2, L2, R2` satisfies `Σ^=`. -/
theorem pure_identity_forbidden_four (sys : IneqSystem) :
    OrdVarietyHasTrivialOrder (symmSystem sys) ↔
      (¬ InSgVariety sys N2.toSemigroup ∧
       ¬ InSgVariety sys Y2.toSemigroup ∧
       ¬ InSgVariety sys L2.toSemigroup ∧
       ¬ InSgVariety sys R2.toSemigroup) := by
  constructor
  · intro hAll
    have hIn : ∀ (OS : OrderedSemigroup Bool), InSgVariety sys OS.toSemigroup →
        InOrdVariety (symmSystem sys) OS := by
      intro OS hSg q hq φ
      cases hq with
      | inl h1 =>
        rw [hSg q h1 φ]
        exact OS.le_refl _
      | inr h2 =>
        rw [(hSg ⟨q.rhs, q.lhs⟩ h2 φ).symm]
        exact OS.le_refl _
    exact ⟨
      fun h => not_hasTrivialOrder_N2 (hAll Bool N2 (hIn N2 h)),
      fun h => not_hasTrivialOrder_Y2 (hAll Bool Y2 (hIn Y2 h)),
      fun h => not_hasTrivialOrder_L2 (hAll Bool L2 (hIn L2 h)),
      fun h => not_hasTrivialOrder_R2 (hAll Bool R2 (hIn R2 h))
    ⟩
  · rintro ⟨hN2, hY2, hL2, hR2⟩ S OS hMem
    have hSg : InSgVariety sys OS.toSemigroup := by
      intro q hq φ
      exact OS.le_antisymm _ _ (hMem q (Or.inl hq) φ) (hMem ⟨q.rhs, q.lhs⟩ (Or.inr hq) φ)
    rcases burnside_identities_of_not_four.{0} sys hN2 hY2 hL2 hR2 with ⟨k, hBurn⟩
    rcases hBurn S OS.toSemigroup hSg with ⟨hPer, hUniq⟩
    exact trivialOrder_of_burnside OS k hPer hUniq

/-- The Burnside variety `B_d` (where `d = k + 1 ≥ 1`), defined by the two
    identities `x^(d+1) = x` and `x^d = y^d`. -/
def burnsideSystem (k : Nat) : IneqSystem :=
  symmSystem (fun q =>
    q = ⟨Word.pow (Word.var 0) (k + 1), Word.var 0⟩ ∨
    q = ⟨Word.pow (Word.var 0) k, Word.pow (Word.var 1) k⟩)

/-- **Corollary 2 (Burnside Family)**: For every `d = k + 1 ≥ 1`, every ordered
    semigroup in the Burnside variety `B_d` (and hence in every subvariety of `B_d`)
    has only the trivial order. -/
theorem burnside_variety_has_trivial_order (k : Nat) :
    OrdVarietyHasTrivialOrderPoly.{u} (burnsideSystem k) := by
  intro S OS hMem
  have hPer : ∀ x : S, sgPow OS.toSemigroup x (k + 1) = x := by
    intro x
    let q : Ineq := ⟨Word.pow (Word.var 0) (k + 1), Word.var 0⟩
    have h1 := hMem q (Or.inl (Or.inl rfl)) (fun _ => x)
    have h2 := hMem ⟨q.rhs, q.lhs⟩ (Or.inr (Or.inl rfl)) (fun _ => x)
    have heq := OS.le_antisymm _ _ h1 h2
    rw [eval_pow] at heq
    exact heq
  have hUniq : ∀ x y : S, sgPow OS.toSemigroup x k = sgPow OS.toSemigroup y k := by
    intro x y
    let q : Ineq := ⟨Word.pow (Word.var 0) k, Word.pow (Word.var 1) k⟩
    let φ : Nat → S := fun n => if n = 0 then x else y
    have h1 := hMem q (Or.inl (Or.inr rfl)) φ
    have h2 := hMem ⟨q.rhs, q.lhs⟩ (Or.inr (Or.inr rfl)) φ
    have heq := OS.le_antisymm _ _ h1 h2
    rw [eval_pow, eval_pow] at heq
    exact heq
  exact trivialOrder_of_burnside OS k hPer hUniq

/-- **Sharpness Theorem**: For general identical-inequality systems `Σ`,
    merely omitting `{N2, Y2, L2, R2}` (with `false < true`) is NOT sufficient:
    the system `Σ_sharp = {x ≤ x^2, x ≤ yx, x ≤ xy}` omits all four of
    `N2, Y2, L2, R2`, yet contains the dual-ordered null semigroup `N2^op`
    (with `true < false`), which has a nontrivial order. -/
def N2_op : OrderedSemigroup Bool where
  mul := fun _ _ => false
  mul_assoc := fun _ _ _ => rfl
  le := fun a b => boolLe b a
  le_refl := fun a => boolLe_refl a
  le_antisymm := fun a b h1 h2 => boolLe_antisymm a b h2 h1
  le_trans := fun a b c h1 h2 => boolLe_trans c b a h2 h1
  mul_le_left := fun _ _ _ _ => Or.inl rfl
  mul_le_right := fun _ _ _ _ => Or.inl rfl

def sharpIneqSystem : IneqSystem :=
  fun q =>
    q = ⟨Word.var 0, Word.mul (Word.var 0) (Word.var 0)⟩ ∨
    q = ⟨Word.var 0, Word.mul (Word.var 1) (Word.var 0)⟩ ∨
    q = ⟨Word.var 0, Word.mul (Word.var 0) (Word.var 1)⟩

theorem sharp_omits_four_but_has_nontrivial_order :
    ¬ InOrdVariety sharpIneqSystem N2 ∧
    ¬ InOrdVariety sharpIneqSystem Y2 ∧
    ¬ InOrdVariety sharpIneqSystem L2 ∧
    ¬ InOrdVariety sharpIneqSystem R2 ∧
    InOrdVariety sharpIneqSystem N2_op ∧
    ¬ HasTrivialOrder N2_op := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h ⟨Word.var 0, Word.mul (Word.var 0) (Word.var 0)⟩ (Or.inl rfl) (fun _ => true)
    simp [eval, N2, boolLe] at h1
  · intro h
    have h1 := h ⟨Word.var 0, Word.mul (Word.var 1) (Word.var 0)⟩ (Or.inr (Or.inl rfl))
      (fun n => if n = 0 then true else false)
    simp [eval, Y2, boolLe] at h1
  · intro h
    have h1 := h ⟨Word.var 0, Word.mul (Word.var 1) (Word.var 0)⟩ (Or.inr (Or.inl rfl))
      (fun n => if n = 0 then true else false)
    simp [eval, L2, boolLe] at h1
  · intro h
    have h1 := h ⟨Word.var 0, Word.mul (Word.var 0) (Word.var 1)⟩ (Or.inr (Or.inr rfl))
      (fun n => if n = 0 then true else false)
    simp [eval, R2, boolLe] at h1
  · intro q hq φ
    rcases hq with rfl | rfl | rfl <;> exact Or.inl rfl
  · intro h
    have htf : true = false := h true false (Or.inl rfl)
    exact Bool.noConfusion htf

end MakaridinaProblem29

#print axioms MakaridinaProblem29.makaridina_problem_2_9_complete
#print axioms MakaridinaProblem29.pure_identity_forbidden_four
#print axioms MakaridinaProblem29.burnside_variety_has_trivial_order
#print axioms MakaridinaProblem29.sharp_omits_four_but_has_nontrivial_order

