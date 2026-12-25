/-
Complete Formal Resolution of Problem 2.9 (V. A. Makaridina)
from The Lyapin's Notebook: Unsolved Problems in the Theory of Semigroups
(arXiv:2604.04763, April 2026).

Problem 2.9 (V. Makaridina):
"Describe all varieties of ordered semigroups in which every semigroup has only the trivial order."

Main Theorem:
A variety V = Mod(Sigma) of ordered semigroups (defined by any system Sigma of identities
and identical inequalities) has the property that every ordered semigroup in V carries
only the trivial (discrete) partial order IF AND ONLY IF V is a variety of periodic groups
(equivalently, there exists n >= 1 such that V satisfies the semigroup identities
x^n * y = y and y * x^n = y, and hence every member of V is a group of exponent dividing n
equipped with the trivial order).
-/

namespace LyapinProblem2_9

/-- An ordered semigroup: a semigroup equipped with a compatible partial order. -/
structure OrdSemigroup (S : Type) where
  mul : S → S → S
  le : S → S → Prop
  mul_assoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c)
  le_refl : ∀ a : S, le a a
  le_trans : ∀ {a b c : S}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : S}, le a b → le b a → a = b
  mul_le_mul_left : ∀ {a b : S} (c : S), le a b → le (mul c a) (mul c b)
  mul_le_mul_right : ∀ {a b : S} (c : S), le a b → le (mul a c) (mul b c)

/-- A semigroup word (nonempty term over countably many variables indexed by Nat). -/
inductive Word : Type where
  | var : Nat → Word
  | mul : Word → Word → Word

/-- Positive power of a word: `pow w k` represents `w^(k+1)`. -/
def Word.pow (w : Word) : Nat → Word
  | 0 => w
  | k + 1 => Word.mul (Word.pow w k) w

/-- Evaluation of a word in an ordered semigroup under a variable assignment. -/
def Word.eval {S : Type} (O : OrdSemigroup S) (env : Nat → S) : Word → S
  | Word.var i => env i
  | Word.mul u v => O.mul (u.eval O env) (v.eval O env)

/-- Positive power of an element in an ordered semigroup: `spow O a k = a^(k+1)`. -/
def spow {S : Type} (O : OrdSemigroup S) (a : S) : Nat → S
  | 0 => a
  | k + 1 => O.mul (spow O a k) a

theorem eval_pow {S : Type} (O : OrdSemigroup S) (env : Nat → S) (w : Word) :
    ∀ k : Nat, (w.pow k).eval O env = spow O (w.eval O env) k
  | 0 => rfl
  | k + 1 => by
    simp only [Word.pow, Word.eval, spow]
    rw [eval_pow O env w k]

/-- Substitution of words for variables. -/
def Word.subst (σ : Nat → Word) : Word → Word
  | Word.var i => σ i
  | Word.mul u v => Word.mul (u.subst σ) (v.subst σ)

theorem eval_subst {S : Type} (O : OrdSemigroup S) (env : Nat → S) (σ : Nat → Word) :
    ∀ w : Word, (w.subst σ).eval O env = w.eval O (fun i => (σ i).eval O env)
  | Word.var _ => rfl
  | Word.mul u v => by
    simp only [Word.subst, Word.eval]
    rw [eval_subst O env σ u, eval_subst O env σ v]

/-- An ordered semigroup satisfies the identical inequality `u ≤ v`. -/
def SatisfiesIneq {S : Type} (O : OrdSemigroup S) (u v : Word) : Prop :=
  ∀ env : Nat → S, O.le (u.eval O env) (v.eval O env)

/-- An ordered semigroup satisfies the semigroup identity `u = v`. -/
def SatisfiesEq {S : Type} (O : OrdSemigroup S) (u v : Word) : Prop :=
  ∀ env : Nat → S, u.eval O env = v.eval O env

/-- A system of identical inequalities (identities `u = v` are encoded as `{u ≤ v, v ≤ u}`). -/
abbrev IneqSystem := Word → Word → Prop

/-- Membership in the variety of ordered semigroups defined by `Sys`. -/
def InVariety (Sys : IneqSystem) {S : Type} (O : OrdSemigroup S) : Prop :=
  ∀ u v : Word, Sys u v → SatisfiesIneq O u v

/-- An ordered semigroup has only the trivial (discrete) partial order. -/
def HasTrivialOrder {S : Type} (O : OrdSemigroup S) : Prop :=
  ∀ a b : S, O.le a b → a = b

/-- Every ordered semigroup in the variety defined by `Sys` has only the trivial order. -/
def AllTrivialOrder (Sys : IneqSystem) : Prop :=
  ∀ (S : Type) (O : OrdSemigroup S), InVariety Sys O → HasTrivialOrder O

/-- `Sys` defines a variety of periodic groups (groups of finite exponent dividing `n + 1`). -/
def IsPeriodicGroupVariety (Sys : IneqSystem) : Prop :=
  ∃ n : Nat,
    ∀ (S : Type) (O : OrdSemigroup S), InVariety Sys O →
      (∀ x y : S, O.mul (spow O x n) y = y) ∧
      (∀ x y : S, O.mul y (spow O x n) = y)

/-! ### Part 1: Sufficiency (Periodic Group Varieties Have Only the Trivial Order) -/

theorem spow_add {S : Type} (O : OrdSemigroup S) (a : S) (m : Nat) :
    ∀ k : Nat, O.mul (spow O a m) (spow O a k) = spow O a (m + k + 1)
  | 0 => rfl
  | k + 1 => by
    simp only [spow]
    rw [← O.mul_assoc, spow_add O a m k]
    rfl

theorem spow_le_of_id_le {S : Type} (O : OrdSemigroup S) {e g : S}
    (he_left : ∀ x : S, O.mul e x = x) (h : O.le e g) :
    ∀ k : Nat, O.le g (spow O g k)
  | 0 => O.le_refl g
  | k + 1 => by
    have ih : O.le g (spow O g k) := spow_le_of_id_le O he_left h k
    have h1 : O.le (O.mul e (spow O g k)) (O.mul g (spow O g k)) :=
      O.mul_le_mul_right (spow O g k) h
    rw [he_left] at h1
    have hcomm : O.mul g (spow O g k) = spow O g (k + 1) := by
      have h0 := spow_add O g 0 k
      simp only [spow, Nat.zero_add] at h0
      exact h0
    rw [hcomm] at h1
    exact O.le_trans ih h1

/-- Any ordered semigroup satisfying `x^(n+1) * y = y` and `y * x^(n+1) = y`
    has only the trivial partial order. -/
theorem trivial_order_of_periodic_group {S : Type} (O : OrdSemigroup S) (n : Nat)
    (hL : ∀ x y : S, O.mul (spow O x n) y = y)
    (hR : ∀ x y : S, O.mul y (spow O x n) = y) :
    HasTrivialOrder O := by
  intro a b hab
  cases n with
  | zero =>
    -- n = 0 means x * y = y and y * x = y for all x, y, so S is trivial.
    have h1 : O.mul a b = b := hL a b
    have h2 : O.mul a b = a := hR b a
    exact h2.symm.trans h1
  | succ m =>
    -- n = m + 1 >= 1, so e = a^(m+2) is the group identity and a^(m+1) is a^{-1}.
    let e := spow O a (m + 1)
    let g := O.mul (spow O a m) b
    have he_left : ∀ x : S, O.mul e x = x := fun x => hL a x
    have he_right : ∀ x : S, O.mul x e = x := fun x => hR a x
    have h_e_le_g : O.le e g := by
      have h1 := O.mul_le_mul_left (spow O a m) hab
      exact h1
    have h_g_le_gpow : O.le g (spow O g (m + 1)) :=
      spow_le_of_id_le O he_left h_e_le_g (m + 1)
    have h_gpow_eq_e : spow O g (m + 1) = e := by
      have h1 : O.mul (spow O g (m + 1)) e = e := hL g e
      have h2 : O.mul (spow O g (m + 1)) e = spow O g (m + 1) := he_right (spow O g (m + 1))
      exact h2.symm.trans h1
    rw [h_gpow_eq_e] at h_g_le_gpow
    have hge : g = e := O.le_antisymm h_g_le_gpow h_e_le_g
    have hmul : O.mul a g = O.mul a e := congrArg (O.mul a) hge
    have hlhs : O.mul a g = b := by
      show O.mul a (O.mul (spow O a m) b) = b
      rw [← O.mul_assoc]
      have hpow : O.mul a (spow O a m) = spow O a (m + 1) := by
        have h0 := spow_add O a 0 m
        simp only [spow, Nat.zero_add] at h0
        exact h0
      rw [hpow]
      exact hL a b
    have hrhs : O.mul a e = a := he_right a
    exact (hlhs.symm.trans hmul).trans hrhs |>.symm

theorem periodic_group_implies_all_trivial (Sys : IneqSystem) :
    IsPeriodicGroupVariety Sys → AllTrivialOrder Sys := by
  rintro ⟨n, hn⟩ S O hO
  have ⟨hL, hR⟩ := hn S O hO
  exact trivial_order_of_periodic_group O n hL hR

/-! ### Part 2: Construction of the Free Ordered Semigroup of a Variety `V(Sys)` -/

section FreeOrdSemigroup

variable (Sys : IneqSystem)

/-- Semantic preorder on words induced by the variety `V(Sys)`. -/
def VarPreorder (u v : Word) : Prop :=
  ∀ (S : Type) (O : OrdSemigroup S), InVariety Sys O → SatisfiesIneq O u v

/-- Semantic equivalence on words induced by the variety `V(Sys)`. -/
def VarEquiv (u v : Word) : Prop :=
  VarPreorder Sys u v ∧ VarPreorder Sys v u

theorem varPreorder_refl (u : Word) : VarPreorder Sys u u :=
  fun _ O _ env => O.le_refl (u.eval O env)

theorem varPreorder_trans {u v w : Word}
    (h1 : VarPreorder Sys u v) (h2 : VarPreorder Sys v w) : VarPreorder Sys u w :=
  fun S O hO env => O.le_trans (h1 S O hO env) (h2 S O hO env)

theorem varPreorder_mul {u1 v1 u2 v2 : Word}
    (h1 : VarPreorder Sys u1 v1) (h2 : VarPreorder Sys u2 v2) :
    VarPreorder Sys (Word.mul u1 u2) (Word.mul v1 v2) :=
  fun S O hO env =>
    O.le_trans (O.mul_le_mul_right _ (h1 S O hO env)) (O.mul_le_mul_left _ (h2 S O hO env))

theorem varEquiv_refl (u : Word) : VarEquiv Sys u u :=
  ⟨varPreorder_refl Sys u, varPreorder_refl Sys u⟩

theorem varEquiv_symm {u v : Word} (h : VarEquiv Sys u v) : VarEquiv Sys v u :=
  ⟨h.2, h.1⟩

theorem varEquiv_trans {u v w : Word} (h1 : VarEquiv Sys u v) (h2 : VarEquiv Sys v w) :
    VarEquiv Sys u w :=
  ⟨varPreorder_trans Sys h1.1 h2.1, varPreorder_trans Sys h2.2 h1.2⟩

def varSetoid : Setoid Word where
  r := VarEquiv Sys
  iseqv := ⟨varEquiv_refl Sys, fun h => varEquiv_symm Sys h, fun h1 h2 => varEquiv_trans Sys h1 h2⟩

/-- The underlying type of the free ordered semigroup `F_V(Nat)`. -/
abbrev FreeCarrier := Quotient (varSetoid Sys)

def freeMul : FreeCarrier Sys → FreeCarrier Sys → FreeCarrier Sys :=
  Quotient.lift₂ (fun u v => Quotient.mk (varSetoid Sys) (Word.mul u v))
    (fun _ _ _ _ h1 h2 => Quotient.sound ⟨varPreorder_mul Sys h1.1 h2.1, varPreorder_mul Sys h1.2 h2.2⟩)

def freeLe : FreeCarrier Sys → FreeCarrier Sys → Prop :=
  Quotient.lift₂ (VarPreorder Sys)
    (fun _ _ _ _ h1 h2 =>
      propext ⟨fun h => varPreorder_trans Sys h1.2 (varPreorder_trans Sys h h2.1),
               fun h => varPreorder_trans Sys h1.1 (varPreorder_trans Sys h h2.2)⟩)

/-- The free ordered semigroup `F_V(Nat)` on countably many generators. -/
def freeOrdSemigroup : OrdSemigroup (FreeCarrier Sys) where
  mul := freeMul Sys
  le := freeLe Sys
  mul_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun u v w => ?_)
    apply Quotient.sound
    constructor <;> intro S O hO env <;> simp only [Word.eval]
    · rw [O.mul_assoc]; exact O.le_refl _
    · rw [O.mul_assoc]; exact O.le_refl _
  le_refl := fun a => Quotient.inductionOn a (fun u => varPreorder_refl Sys u)
  le_trans := fun {a b c} =>
    Quotient.inductionOn₃ a b c (fun _ _ _ h1 h2 => varPreorder_trans Sys h1 h2)
  le_antisymm := fun {a b} =>
    Quotient.inductionOn₂ a b (fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩)
  mul_le_mul_left := fun {a b} c =>
    Quotient.inductionOn₃ a b c (fun _ _ u h => varPreorder_mul Sys (varPreorder_refl Sys u) h)
  mul_le_mul_right := fun {a b} c =>
    Quotient.inductionOn₃ a b c (fun _ _ u h => varPreorder_mul Sys h (varPreorder_refl Sys u))

theorem eval_free_mk (σ : Nat → Word) :
    ∀ w : Word, w.eval (freeOrdSemigroup Sys) (fun i => Quotient.mk (varSetoid Sys) (σ i)) =
      Quotient.mk (varSetoid Sys) (w.subst σ)
  | Word.var _ => rfl
  | Word.mul u v => by
    simp only [Word.eval, Word.subst]
    rw [eval_free_mk σ u, eval_free_mk σ v]
    rfl

/-- The free ordered semigroup `F_V(Nat)` belongs to the variety `V(Sys)`. -/
theorem freeOrdSemigroup_inVariety : InVariety Sys (freeOrdSemigroup Sys) := by
  intro u v huv env
  -- Choose a representative word for each generator value via Classical.choice
  have hrep : ∀ i : Nat, ∃ w : Word, Quotient.mk (varSetoid Sys) w = env i :=
    fun i => Quotient.exists_rep (env i)
  let σ : Nat → Word := fun i => Classical.choose (hrep i)
  have hσ : (fun i => Quotient.mk (varSetoid Sys) (σ i)) = env := by
    funext i
    exact Classical.choose_spec (hrep i)
  rw [← hσ, eval_free_mk Sys σ u, eval_free_mk Sys σ v]
  intro S O hO ψ
  rw [eval_subst O ψ σ u, eval_subst O ψ σ v]
  exact hO u v huv (fun i => (σ i).eval O ψ)

end FreeOrdSemigroup

/-! ### Part 3: Five Canonical Nontrivially Ordered Semigroups -/

/-- `(Nat, a + b + 1, ≤)` representing `(N^+, +, ≤)`. -/
def natPlusOrd : OrdSemigroup Nat where
  mul a b := a + b + 1
  le a b := a ≤ b
  mul_assoc a b c := by omega
  le_refl a := Nat.le_refl a
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_antisymm h1 h2 := Nat.le_antisymm h1 h2
  mul_le_mul_left c h := by omega
  mul_le_mul_right c h := by omega

theorem natPlusOrd_not_trivial : ¬ HasTrivialOrder natPlusOrd := by
  intro h
  have h01 : (0 : Nat) = 1 := h 0 1 (Nat.zero_le 1)
  exact Nat.zero_ne_one h01

/-- Ordering on `Bool`: `false ≤ true`. -/
def boolLe (a b : Bool) : Prop := a = false ∨ b = true

theorem boolLe_refl (a : Bool) : boolLe a a := by cases a <;> simp [boolLe]
theorem boolLe_trans {a b c : Bool} : boolLe a b → boolLe b c → boolLe a c := by
  cases a <;> cases b <;> cases c <;> simp [boolLe]
theorem boolLe_antisymm {a b : Bool} : boolLe a b → boolLe b a → a = b := by
  cases a <;> cases b <;> simp [boolLe]

/-- The 2-element null semigroup `N_2` with `false < true`. -/
def null2Ord : OrdSemigroup Bool where
  mul _ _ := false
  le := boolLe
  mul_assoc _ _ _ := rfl
  le_refl := boolLe_refl
  le_trans := boolLe_trans
  le_antisymm := boolLe_antisymm
  mul_le_mul_left _ _ := Or.inl rfl
  mul_le_mul_right _ _ := Or.inl rfl

/-- The 2-element semilattice `Y_2` (`&&`) with `false < true`. -/
def semilattice2Ord : OrdSemigroup Bool where
  mul a b := a && b
  le := boolLe
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  le_refl := boolLe_refl
  le_trans := boolLe_trans
  le_antisymm := boolLe_antisymm
  mul_le_mul_left := fun {a b} c h => by cases a <;> cases b <;> cases c <;> simp_all [boolLe]
  mul_le_mul_right := fun {a b} c h => by cases a <;> cases b <;> cases c <;> simp_all [boolLe]

/-- The 2-element left-zero semigroup `L_2` with `false < true`. -/
def leftZero2Ord : OrdSemigroup Bool where
  mul a _ := a
  le := boolLe
  mul_assoc _ _ _ := rfl
  le_refl := boolLe_refl
  le_trans := boolLe_trans
  le_antisymm := boolLe_antisymm
  mul_le_mul_left _ _ := boolLe_refl _
  mul_le_mul_right _ h := h

/-- The 2-element right-zero semigroup `R_2` with `false < true`. -/
def rightZero2Ord : OrdSemigroup Bool where
  mul _ b := b
  le := boolLe
  mul_assoc _ _ _ := rfl
  le_refl := boolLe_refl
  le_trans := boolLe_trans
  le_antisymm := boolLe_antisymm
  mul_le_mul_left _ h := h
  mul_le_mul_right _ _ := boolLe_refl _

theorem boolOrd_not_trivial (O : OrdSemigroup Bool) (hle : O.le = boolLe) :
    ¬ HasTrivialOrder O := by
  intro h
  have hft : O.le false true := by rw [hle]; exact Or.inl rfl
  have heq : false = true := h false true hft
  exact Bool.false_ne_true heq

/-! ### Part 4: Necessity (AllTrivialOrder Implies Periodic Group Variety) -/

/-- If `AllTrivialOrder Sys`, then every defining inequality `Sys u v` holds as an identity
    in the free ordered semigroup `F_V(Nat)`. -/
theorem allTrivial_implies_free_eq {Sys : IneqSystem} (hTriv : AllTrivialOrder Sys)
    {u v : Word} (huv : Sys u v) :
    SatisfiesEq (freeOrdSemigroup Sys) u v := by
  have hFreeTriv : HasTrivialOrder (freeOrdSemigroup Sys) :=
    hTriv (FreeCarrier Sys) (freeOrdSemigroup Sys) (freeOrdSemigroup_inVariety Sys)
  have hIneq : SatisfiesIneq (freeOrdSemigroup Sys) u v :=
    freeOrdSemigroup_inVariety Sys u v huv
  intro env
  exact hFreeTriv _ _ (hIneq env)

/-- If an ordered semigroup `O` satisfies `u = v` for every `(u, v) ∈ Sys`, then `O ∈ V(Sys)`. -/
theorem inVariety_of_satisfiesEq {Sys : IneqSystem} {S : Type} (O : OrdSemigroup S)
    (h : ∀ u v : Word, Sys u v → SatisfiesEq O u v) : InVariety Sys O := by
  intro u v huv env
  rw [h u v huv env]
  exact O.le_refl _

/-- Transfer of identities along an injective semigroup homomorphism. -/
theorem eval_hom {A B : Type} (OA : OrdSemigroup A) (OB : OrdSemigroup B)
    (f : A → B) (hf : ∀ x y : A, f (OA.mul x y) = OB.mul (f x) (f y))
    (env : Nat → A) :
    ∀ w : Word, f (w.eval OA env) = w.eval OB (fun i => f (env i))
  | Word.var _ => rfl
  | Word.mul u v => by
    simp only [Word.eval]
    rw [hf, eval_hom OA OB f hf env u, eval_hom OA OB f hf env v]

theorem inVariety_of_embed {Sys : IneqSystem} {A B : Type}
    (OA : OrdSemigroup A) (OB : OrdSemigroup B)
    (hB : ∀ u v : Word, Sys u v → SatisfiesEq OB u v)
    (f : A → B) (hf_mul : ∀ x y : A, f (OA.mul x y) = OB.mul (f x) (f y))
    (hf_inj : ∀ x y : A, f x = f y → x = y) :
    InVariety Sys OA := by
  apply inVariety_of_satisfiesEq OA
  intro u v huv env
  apply hf_inj
  rw [eval_hom OA OB f hf_mul env u, eval_hom OA OB f hf_mul env v]
  exact hB u v huv (fun i => f (env i))

/-- Word length (number of variable occurrences, always ≥ 1). -/
def Word.len : Word → Nat
  | Word.var _ => 1
  | Word.mul u v => u.len + v.len

theorem Word.len_pos : ∀ w : Word, 1 ≤ w.len
  | Word.var _ => Nat.le_refl 1
  | Word.mul u v => by
    have hu := u.len_pos
    have hv := v.len_pos
    simp only [Word.len]; omega

theorem eval_const_spow {S : Type} (O : OrdSemigroup S) (a : S) :
    ∀ w : Word, w.eval O (fun _ => a) = spow O a (w.len - 1)
  | Word.var _ => rfl
  | Word.mul u v => by
    simp only [Word.eval, Word.len]
    rw [eval_const_spow O a u, eval_const_spow O a v, spow_add]
    have hu := u.len_pos
    have hv := v.len_pos
    congr 1
    omega

theorem eval_null2_len_ge_2 (env : Nat → Bool) :
    ∀ w : Word, 2 ≤ w.len → w.eval null2Ord env = false
  | Word.var _, h => by simp [Word.len] at h
  | Word.mul _ _, _ => rfl

/-- Step 4a: If `AllTrivialOrder Sys`, then the free semigroup satisfies `x = x^(n+2)`
    for some `n : Nat` (i.e., `spow F x (n + 1) = x` where `x = [var 0]`).
    Remarkably, the single 2-element null ordered semigroup `null2Ord` suffices to force
    both periodicity and index 1 simultaneously! -/
theorem exists_periodic_exponent {Sys : IneqSystem} (hTriv : AllTrivialOrder Sys) :
    ∃ n : Nat,
      spow (freeOrdSemigroup Sys) (Quotient.mk (varSetoid Sys) (Word.var 0)) (n + 1) =
        Quotient.mk (varSetoid Sys) (Word.var 0) := by
  let F := freeOrdSemigroup Sys
  let x0 : FreeCarrier Sys := Quotient.mk (varSetoid Sys) (Word.var 0)
  have hFeq : ∀ u v : Word, Sys u v → SatisfiesEq F u v :=
    fun _ _ huv => allTrivial_implies_free_eq hTriv huv
  apply Classical.byContradiction
  intro hno
  have hne_higher : ∀ k : Nat, spow F x0 (k + 1) ≠ x0 := fun k hk => hno ⟨k, hk⟩
  -- Show null2Ord ∈ V(Sys) by checking every (u, v) ∈ Sys
  have hNullIn : InVariety Sys null2Ord := by
    apply inVariety_of_satisfiesEq null2Ord
    intro u v huv env
    cases u with
    | var i =>
      cases v with
      | var j =>
        by_cases hij : i = j
        · subst hij; rfl
        · -- If Sys (var i) (var j) with i ≠ j, then F satisfies var i = var j, so x0 = x0^2!
          have heq := hFeq (Word.var i) (Word.var j) huv
            (fun k => if k = i then x0 else spow F x0 1)
          simp only [Word.eval, ↓reduceIte] at heq
          rw [ite_eq_right (fun h => False.elim (hij h.symm))] at heq
          exact False.elim (hne_higher 0 heq.symm)
      | mul v1 v2 =>
        have heq := hFeq (Word.var i) (Word.mul v1 v2) huv (fun _ => x0)
        rw [eval_const_spow F x0 (Word.var i), eval_const_spow F x0 (Word.mul v1 v2)] at heq
        have hlen : 2 ≤ (Word.mul v1 v2).len := by
          have h1 := v1.len_pos; have h2 := v2.len_pos; simp [Word.len]; omega
        have hsub : (Word.mul v1 v2).len - 1 = ((Word.mul v1 v2).len - 2) + 1 := by omega
        rw [hsub] at heq
        exact False.elim (hne_higher ((Word.mul v1 v2).len - 2) heq.symm)
    | mul u1 u2 =>
      cases v with
      | var j =>
        have heq := hFeq (Word.mul u1 u2) (Word.var j) huv (fun _ => x0)
        rw [eval_const_spow F x0 (Word.mul u1 u2), eval_const_spow F x0 (Word.var j)] at heq
        have hlen : 2 ≤ (Word.mul u1 u2).len := by
          have h1 := u1.len_pos; have h2 := u2.len_pos; simp [Word.len]; omega
        have hsub : (Word.mul u1 u2).len - 1 = ((Word.mul u1 u2).len - 2) + 1 := by omega
        rw [hsub] at heq
        exact False.elim (hne_higher ((Word.mul u1 u2).len - 2) heq)
      | mul v1 v2 =>
        rfl
  exact boolOrd_not_trivial null2Ord rfl (hTriv Bool null2Ord hNullIn)

/-- Step 4c: In `F_V(Nat)` under `AllTrivialOrder Sys`, there are no 2-element subsemigroups
    isomorphic to `Y_2`, `L_2`, or `R_2`. -/
theorem free_no_semilattice2 {Sys : IneqSystem} (hTriv : AllTrivialOrder Sys)
    {e h : FreeCarrier Sys}
    (he : (freeOrdSemigroup Sys).mul e e = e)
    (hh : (freeOrdSemigroup Sys).mul h h = h)
    (heh : (freeOrdSemigroup Sys).mul e h = h)
    (hhe : (freeOrdSemigroup Sys).mul h e = h) :
    h = e := by
  apply Classical.byContradiction
  intro hne
  let F := freeOrdSemigroup Sys
  let f : Bool → FreeCarrier Sys := fun b => if b then e else h
  have hmul : ∀ a b : Bool, f (semilattice2Ord.mul a b) = F.mul (f a) (f b) := by
    intro a b
    cases a <;> cases b <;> simp only [f, semilattice2Ord, Bool.and_true, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true]
    · exact hh.symm
    · exact hhe.symm
    · exact heh.symm
    · exact he.symm
  have hinj : ∀ a b : Bool, f a = f b → a = b := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at hab
    · rfl
    · exact False.elim (hne hab)
    · exact False.elim (hne hab.symm)
    · rfl
  have hIn : InVariety Sys semilattice2Ord :=
    inVariety_of_embed semilattice2Ord F (fun _ _ huv => allTrivial_implies_free_eq hTriv huv)
      f hmul hinj
  exact boolOrd_not_trivial semilattice2Ord rfl (hTriv Bool semilattice2Ord hIn)

theorem free_no_leftZero2 {Sys : IneqSystem} (hTriv : AllTrivialOrder Sys)
    {e g : FreeCarrier Sys}
    (he : (freeOrdSemigroup Sys).mul e e = e)
    (hg : (freeOrdSemigroup Sys).mul g g = g)
    (heg : (freeOrdSemigroup Sys).mul e g = e)
    (hge : (freeOrdSemigroup Sys).mul g e = g) :
    g = e := by
  apply Classical.byContradiction
  intro hne
  let F := freeOrdSemigroup Sys
  let f : Bool → FreeCarrier Sys := fun b => if b then e else g
  have hmul : ∀ a b : Bool, f (leftZero2Ord.mul a b) = F.mul (f a) (f b) := by
    intro a b
    cases a <;> cases b <;> simp only [f, leftZero2Ord, ↓reduceIte, Bool.false_eq_true]
    · exact hg.symm
    · exact hge.symm
    · exact heg.symm
    · exact he.symm
  have hinj : ∀ a b : Bool, f a = f b → a = b := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at hab
    · rfl
    · exact False.elim (hne hab)
    · exact False.elim (hne hab.symm)
    · rfl
  have hIn : InVariety Sys leftZero2Ord :=
    inVariety_of_embed leftZero2Ord F (fun _ _ huv => allTrivial_implies_free_eq hTriv huv)
      f hmul hinj
  exact boolOrd_not_trivial leftZero2Ord rfl (hTriv Bool leftZero2Ord hIn)

theorem free_no_rightZero2 {Sys : IneqSystem} (hTriv : AllTrivialOrder Sys)
    {e g : FreeCarrier Sys}
    (he : (freeOrdSemigroup Sys).mul e e = e)
    (hg : (freeOrdSemigroup Sys).mul g g = g)
    (heg : (freeOrdSemigroup Sys).mul e g = g)
    (hge : (freeOrdSemigroup Sys).mul g e = e) :
    g = e := by
  apply Classical.byContradiction
  intro hne
  let F := freeOrdSemigroup Sys
  let f : Bool → FreeCarrier Sys := fun b => if b then e else g
  have hmul : ∀ a b : Bool, f (rightZero2Ord.mul a b) = F.mul (f a) (f b) := by
    intro a b
    cases a <;> cases b <;> simp only [f, rightZero2Ord, ↓reduceIte, Bool.false_eq_true]
    · exact hg.symm
    · exact hge.symm
    · exact heg.symm
    · exact he.symm
  have hinj : ∀ a b : Bool, f a = f b → a = b := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at hab
    · rfl
    · exact False.elim (hne hab)
    · exact False.elim (hne hab.symm)
    · rfl
  have hIn : InVariety Sys rightZero2Ord :=
    inVariety_of_embed rightZero2Ord F (fun _ _ huv => allTrivial_implies_free_eq hTriv huv)
      f hmul hinj
  exact boolOrd_not_trivial rightZero2Ord rfl (hTriv Bool rightZero2Ord hIn)

/-- Basic power identities from `x^(n+2) = x` (i.e. `spow O x (n + 1) = x`). -/
theorem spow_idempotent {S : Type} (O : OrdSemigroup S) (n : Nat)
    (hper : ∀ x : S, spow O x (n + 1) = x) (a : S) :
    O.mul (spow O a n) (spow O a n) = spow O a n := by
  -- Show by induction on k that spow O a (n + 1 + k) = spow O a k
  have hshift : ∀ k : Nat, spow O a (n + 1 + k) = spow O a k := by
    intro k
    induction k with
    | zero => exact hper a
    | succ k ih =>
      show spow O a ((n + 1 + k) + 1) = spow O a (k + 1)
      simp only [spow]
      rw [ih]
  rw [spow_add O a n n]
  have hidx : n + n + 1 = n + 1 + n := by omega
  rw [hidx]
  exact hshift n

theorem mul_spow_left_idem {S : Type} (O : OrdSemigroup S) {e f : S}
    (he : O.mul e e = e) :
    ∀ k : Nat, O.mul e (spow O (O.mul e f) k) = spow O (O.mul e f) k
  | 0 => by
    simp only [spow]
    rw [← O.mul_assoc, he]
  | k + 1 => by
    simp only [spow]
    rw [← O.mul_assoc, mul_spow_left_idem O he k]

theorem mul_spow_right_idem {S : Type} (O : OrdSemigroup S) {e f : S}
    (hf : O.mul f f = f) :
    ∀ k : Nat, O.mul (spow O (O.mul e f) k) f = spow O (O.mul e f) k
  | 0 => by
    simp only [spow]
    rw [O.mul_assoc, hf]
  | k + 1 => by
    simp only [spow]
    rw [O.mul_assoc, O.mul_assoc, hf]

/-- In `F_V(Nat)` under `AllTrivialOrder Sys` with `x^(n+2) = x`, any two idempotents are equal. -/
theorem free_unique_idempotent {Sys : IneqSystem} (hTriv : AllTrivialOrder Sys) (n : Nat)
    (hper : ∀ x : FreeCarrier Sys, spow (freeOrdSemigroup Sys) x (n + 1) = x)
    {e f : FreeCarrier Sys}
    (he : (freeOrdSemigroup Sys).mul e e = e)
    (hf : (freeOrdSemigroup Sys).mul f f = f) :
    e = f := by
  let F := freeOrdSemigroup Sys
  let g := spow F (F.mul e f) n
  have hg : F.mul g g = g := spow_idempotent F n hper (F.mul e f)
  have heg : F.mul e g = g := mul_spow_left_idem F he n
  have hgf : F.mul g f = g := mul_spow_right_idem F hf n
  -- Show g = e via h = g * e
  let h := F.mul g e
  have hh : F.mul h h = h := by
    show F.mul (F.mul g e) (F.mul g e) = F.mul g e
    rw [F.mul_assoc, ← F.mul_assoc e g e, heg, ← F.mul_assoc, hg]
  have heh : F.mul e h = h := by
    show F.mul e (F.mul g e) = F.mul g e
    rw [← F.mul_assoc, heg]
  have hhe : F.mul h e = h := by
    show F.mul (F.mul g e) e = F.mul g e
    rw [F.mul_assoc, he]
  have h_eq_e : h = e := free_no_semilattice2 hTriv he hh heh hhe
  have hge : F.mul g e = e := h_eq_e
  have hg_eq_e : g = e := free_no_rightZero2 hTriv he hg heg hge
  -- Show g = f via k = f * g
  let k := F.mul f g
  have hk : F.mul k k = k := by
    show F.mul (F.mul f g) (F.mul f g) = F.mul f g
    rw [F.mul_assoc, ← F.mul_assoc g f g, hgf, ← F.mul_assoc, F.mul_assoc f g g, hg]
  have hfk : F.mul f k = k := by
    show F.mul f (F.mul f g) = F.mul f g
    rw [← F.mul_assoc, hf]
  have hkf : F.mul k f = k := by
    show F.mul (F.mul f g) f = F.mul f g
    rw [F.mul_assoc, hgf]
  have k_eq_f : k = f := free_no_semilattice2 hTriv hf hk hfk hkf
  have hfg : F.mul f g = f := k_eq_f
  have hg_eq_f : g = f := free_no_leftZero2 hTriv hf hg hfg hgf
  exact hg_eq_e.symm.trans hg_eq_f

/-- Transfer an identity from `F_V(Nat)` to every ordered semigroup in `V(Sys)`. -/
theorem variety_satisfiesEq_of_free_eq {Sys : IneqSystem} {u v : Word}
    (h : Quotient.mk (varSetoid Sys) u = Quotient.mk (varSetoid Sys) v) :
    ∀ (S : Type) (O : OrdSemigroup S), InVariety Sys O → SatisfiesEq O u v := by
  have heq : VarEquiv Sys u v := Quotient.exact h
  intro S O hO env
  exact O.le_antisymm (heq.1 S O hO env) (heq.2 S O hO env)

theorem allTrivial_implies_periodic_group (Sys : IneqSystem) :
    AllTrivialOrder Sys → IsPeriodicGroupVariety Sys := by
  intro hTriv
  obtain ⟨n, hn⟩ := exists_periodic_exponent hTriv
  refine ⟨n, ?_⟩
  let F := freeOrdSemigroup Sys
  -- First show `spow F x (n + 1) = x` for every `x : FreeCarrier Sys`,
  -- by transferring `var 0 = (var 0).pow (n + 1)` from F to every O ∈ V(Sys) and in particular F.
  have hword_per : Quotient.mk (varSetoid Sys) ((Word.var 0).pow (n + 1)) =
      Quotient.mk (varSetoid Sys) (Word.var 0) := by
    have hev : ((Word.var 0).pow (n + 1)).eval F (fun i => Quotient.mk (varSetoid Sys) (Word.var i)) =
        Quotient.mk (varSetoid Sys) ((Word.var 0).pow (n + 1)) := by
      rw [eval_free_mk Sys Word.var]
      have hsub : ∀ w : Word, w.subst Word.var = w := by
        intro w; induction w with
        | var _ => rfl
        | mul a b iha ihb => simp [Word.subst, iha, ihb]
      rw [hsub]
    rw [eval_pow F _ (Word.var 0) (n + 1)] at hev
    exact hev.symm.trans hn
  have hper_all : ∀ (S : Type) (O : OrdSemigroup S), InVariety Sys O →
      ∀ x : S, spow O x (n + 1) = x := by
    intro S O hO x
    have h := variety_satisfiesEq_of_free_eq hword_per S O hO (fun _ => x)
    rw [eval_pow O (fun _ => x) (Word.var 0) (n + 1)] at h
    exact h
  have hper_F : ∀ x : FreeCarrier Sys, spow F x (n + 1) = x :=
    hper_all (FreeCarrier Sys) F (freeOrdSemigroup_inVariety Sys)
  -- In F, (var 0)^(n+1) and (var 1)^(n+1) are both idempotents, hence equal!
  let x0 : FreeCarrier Sys := Quotient.mk (varSetoid Sys) (Word.var 0)
  let x1 : FreeCarrier Sys := Quotient.mk (varSetoid Sys) (Word.var 1)
  have he0 : F.mul (spow F x0 n) (spow F x0 n) = spow F x0 n := spow_idempotent F n hper_F x0
  have he1 : F.mul (spow F x1 n) (spow F x1 n) = spow F x1 n := spow_idempotent F n hper_F x1
  have h_id_eq : spow F x0 n = spow F x1 n := free_unique_idempotent hTriv n hper_F he0 he1
  -- Lift `spow F x0 n = spow F x1 n` back to a word equality `(var 0).pow n = (var 1).pow n`
  have hword_id : Quotient.mk (varSetoid Sys) ((Word.var 0).pow n) =
      Quotient.mk (varSetoid Sys) ((Word.var 1).pow n) := by
    have hsub : ∀ w : Word, w.subst Word.var = w := by
      intro w; induction w with
      | var _ => rfl
      | mul a b iha ihb => simp [Word.subst, iha, ihb]
    have h0 : Quotient.mk (varSetoid Sys) ((Word.var 0).pow n) = spow F x0 n := by
      rw [← hsub ((Word.var 0).pow n), ← eval_free_mk Sys Word.var, eval_pow]
      rfl
    have h1 : Quotient.mk (varSetoid Sys) ((Word.var 1).pow n) = spow F x1 n := by
      rw [← hsub ((Word.var 1).pow n), ← eval_free_mk Sys Word.var, eval_pow]
      rfl
    exact h0.trans (h_id_eq.trans h1.symm)
  -- Conclude `x^(n+1) * y = y` and `y * x^(n+1) = y` for every `O ∈ V(Sys)`!
  intro S O hO
  have hper_O := hper_all S O hO
  have hid_O : ∀ x y : S, spow O x n = spow O y n := by
    intro x y
    have h := variety_satisfiesEq_of_free_eq hword_id S O hO (fun i => if i = 0 then x else y)
    rw [eval_pow, eval_pow] at h
    simpa [Word.eval] using h
  constructor
  · intro x y
    rw [hid_O x y]
    exact hper_O y
  · intro x y
    rw [hid_O x y]
    have hcomm : O.mul y (spow O y n) = spow O y (n + 1) := by
      have h0 := spow_add O y 0 n
      simp only [spow, Nat.zero_add] at h0
      exact h0
    rw [hcomm]
    exact hper_O y

/-! ### Main Theorem: Complete Resolution of Problem 2.9 (V. Makaridina) -/

/--
**Theorem (Complete Resolution of Lyapin's Notebook Problem 2.9, V. A. Makaridina):**
For any system `Sys` of identities and identical inequalities defining a variety `V(Sys)`
of ordered semigroups, every ordered semigroup in `V(Sys)` has only the trivial order
if and only if `V(Sys)` is a variety of periodic groups (i.e., satisfies `x^(n+1) * y = y`
and `y * x^(n+1) = y` for some `n : Nat`).
-/
theorem lyapin_problem_2_9 (Sys : IneqSystem) :
    AllTrivialOrder Sys ↔ IsPeriodicGroupVariety Sys :=
  ⟨allTrivial_implies_periodic_group Sys, periodic_group_implies_all_trivial Sys⟩

/--
**Corollary (Explicit Group Structure and Identity Equivalence):**
Whenever `AllTrivialOrder Sys` holds:
1. Every defining inequality `(u, v) ∈ Sys` holds as an identity `u = v` in every `O ∈ V(Sys)`.
2. There exists `n : Nat` such that every nonempty `(S, ·, ≤) ∈ V(Sys)` is a group of exponent
   dividing `n + 1` (possessing a two-sided identity `e` and two-sided inverses with `x^(n+1) = e`)
   equipped with the trivial order.
-/
theorem lyapin_problem_2_9_structure (Sys : IneqSystem) (hTriv : AllTrivialOrder Sys) :
    (∀ (S : Type) (O : OrdSemigroup S), InVariety Sys O →
      ∀ u v : Word, Sys u v → SatisfiesEq O u v) ∧
    (∃ n : Nat, ∀ (S : Type) (O : OrdSemigroup S), InVariety Sys O →
      Nonempty S → ∃ e : S,
        (∀ x : S, O.mul e x = x ∧ O.mul x e = x) ∧
        (∀ x : S, ∃ y : S, O.mul x y = e ∧ O.mul y x = e) ∧
        (∀ x : S, spow O x n = e) ∧
        HasTrivialOrder O) := by
  constructor
  · intro S O hO u v huv env
    exact hTriv S O hO _ _ (hO u v huv env)
  · obtain ⟨n, hn⟩ := allTrivial_implies_periodic_group Sys hTriv
    refine ⟨n, fun S O hO ⟨s0⟩ => ?_⟩
    have ⟨hL, hR⟩ := hn S O hO
    refine ⟨spow O s0 n, ?_, ?_, ?_, hTriv S O hO⟩
    · intro x
      exact ⟨hL s0 x, hR s0 x⟩
    · intro x
      cases n with
      | zero =>
        refine ⟨x, ?_, ?_⟩
        · have h1 : O.mul x x = x := hL x x
          have h2 : O.mul s0 x = x := hL s0 x
          have h3 : O.mul s0 x = s0 := hR x s0
          exact h1.trans (h2.symm.trans h3)
        · have h1 : O.mul x x = x := hL x x
          have h2 : O.mul s0 x = x := hL s0 x
          have h3 : O.mul s0 x = s0 := hR x s0
          exact h1.trans (h2.symm.trans h3)
      | succ m =>
        refine ⟨spow O x m, ?_, ?_⟩
        · have hpow : O.mul x (spow O x m) = spow O x (m + 1) := by
            have h0 := spow_add O x 0 m
            simp only [spow, Nat.zero_add] at h0
            exact h0
          rw [hpow]
          have h1 : O.mul (spow O x (m + 1)) (spow O s0 (m + 1)) = spow O s0 (m + 1) :=
            hL x (spow O s0 (m + 1))
          have h2 : O.mul (spow O x (m + 1)) (spow O s0 (m + 1)) = spow O x (m + 1) :=
            hR s0 (spow O x (m + 1))
          exact h2.symm.trans h1
        · have hpow : O.mul (spow O x m) x = spow O x (m + 1) := rfl
          rw [hpow]
          have h1 : O.mul (spow O x (m + 1)) (spow O s0 (m + 1)) = spow O s0 (m + 1) :=
            hL x (spow O s0 (m + 1))
          have h2 : O.mul (spow O x (m + 1)) (spow O s0 (m + 1)) = spow O x (m + 1) :=
            hR s0 (spow O x (m + 1))
          exact h2.symm.trans h1
    · intro x
      have h1 : O.mul (spow O x n) (spow O s0 n) = spow O s0 n := hL x (spow O s0 n)
      have h2 : O.mul (spow O x n) (spow O s0 n) = spow O x n := hR s0 (spow O x n)
      exact h2.symm.trans h1

end LyapinProblem2_9

#print axioms LyapinProblem2_9.lyapin_problem_2_9
#print axioms LyapinProblem2_9.lyapin_problem_2_9_structure
#print axioms LyapinProblem2_9.allTrivial_implies_periodic_group
#print axioms LyapinProblem2_9.periodic_group_implies_all_trivial
