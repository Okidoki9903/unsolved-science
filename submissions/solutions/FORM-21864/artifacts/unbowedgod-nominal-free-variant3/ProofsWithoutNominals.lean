import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.Group

/-!
# Proofs without nominals: variant 3′ under the combination, and separating models for variant 3

Two questions left open in C. Benzmüller, *Proofs Without Nominals* (arXiv:2609.36279v5), Section 8.8:

1. whether `GEx` follows hybrid-free in variant 3′ under the combination `Ax1GenBoxTwo`
   (Section 6.4.4): **yes**, `LModel.variant3plain_boxTwo`;
2. whether a separating model exists for variant 3: **yes**, `variant3_separating_model`, through
   the choice principle of the host logic; and worlds or nominals are never the reason:
   `LModel.variant3_two_valued`, `LModel.variant3_everyWorldInAtom`, `LModel.variant3_oneWorld`.

Everything is stated over the paper's `L`-general models (Definition 2), with `L` deeply embedded.
-/

namespace PWN

/-! ## The object language `L` -/

/-- Types of `L`: individuals `e`, propositions `s` (= σ), function types. -/
inductive Ty : Type
  | e : Ty
  | s : Ty
  | arr : Ty → Ty → Ty

infixr:25 " ⇒ " => Ty.arr
open Ty

/-- Typed de Bruijn variables. -/
inductive Var : List Ty → Ty → Type
  | z {Γ a} : Var (a :: Γ) a
  | s {Γ a b} : Var Γ a → Var (b :: Γ) a

/-- Terms of `L`: simply typed λ-terms over the lifted connectives, `□`, the possibilist quantifier
at every type, the actualist quantifier, primitive equality at every type, and the constant `P`. -/
inductive Tm : List Ty → Ty → Type
  | var {Γ a} : Var Γ a → Tm Γ a
  | app {Γ a b} : Tm Γ (a ⇒ b) → Tm Γ a → Tm Γ b
  | lam {Γ a b} : Tm (a :: Γ) b → Tm Γ (a ⇒ b)
  | neg {Γ} : Tm Γ (s ⇒ s)
  | con {Γ} : Tm Γ (s ⇒ s ⇒ s)
  | bx {Γ} : Tm Γ (s ⇒ s)
  | all {Γ} (a : Ty) : Tm Γ ((a ⇒ s) ⇒ s)
  | allE {Γ} : Tm Γ ((e ⇒ s) ⇒ s)
  | eq {Γ} (a : Ty) : Tm Γ (a ⇒ a ⇒ s)
  | pos {Γ} : Tm Γ ((e ⇒ s) ⇒ s)

/-- Sentences of `L`. -/
abbrev Sen := Tm [] s

namespace Tm
variable {Γ : List Ty} {a b : Ty}
abbrev v0 : Tm (a :: Γ) a := var .z
abbrev v1 {c} : Tm (c :: a :: Γ) a := var (.s .z)
abbrev v2 {c d} : Tm (d :: c :: a :: Γ) a := var (.s (.s .z))
abbrev v3 {c d f} : Tm (f :: d :: c :: a :: Γ) a := var (.s (.s (.s .z)))
abbrev v4 {c d f g} : Tm (g :: f :: d :: c :: a :: Γ) a := var (.s (.s (.s (.s .z))))
protected def Not (p : Tm Γ s) : Tm Γ s := app neg p
protected def And (p q : Tm Γ s) : Tm Γ s := app (app con p) q
def Imp (p q : Tm Γ s) : Tm Γ s := Tm.Not (Tm.And p (Tm.Not q))
protected def Or (p q : Tm Γ s) : Tm Γ s := Tm.Not (Tm.And (Tm.Not p) (Tm.Not q))
protected def Iff (p q : Tm Γ s) : Tm Γ s := Tm.And (Imp p q) (Imp q p)
def Box (p : Tm Γ s) : Tm Γ s := app bx p
def Dia (p : Tm Γ s) : Tm Γ s := Tm.Not (Box (Tm.Not p))
def All (p : Tm (a :: Γ) s) : Tm Γ s := app (all a) (lam p)
def Ex (p : Tm (a :: Γ) s) : Tm Γ s := Tm.Not (All (Tm.Not p))
def AllE (p : Tm (e :: Γ) s) : Tm Γ s := app allE (lam p)
def ExE (p : Tm (e :: Γ) s) : Tm Γ s := Tm.Not (AllE (Tm.Not p))
protected def Eq (x y : Tm Γ a) : Tm Γ s := app (app (eq a) x) y
def Pos (φ : Tm Γ (e ⇒ s)) : Tm Γ s := app pos φ
/-- `⊤` and `⊥` as propositions. -/
def Bot : Tm Γ s := Tm.Not (Tm.Eq (neg (Γ := Γ)) neg)
def Top : Tm Γ s := Tm.Eq (neg (Γ := Γ)) neg
/-- the complement `∼φ` -/
def cmp : Tm Γ ((e ⇒ s) ⇒ e ⇒ s) := lam (lam (Tm.Not (app v1 v0)))
/-- the empty property `λx.⊥` -/
def botP : Tm Γ (e ⇒ s) := lam Bot
/-- plain necessary inclusion -/
def inclP : Tm Γ ((e ⇒ s) ⇒ (e ⇒ s) ⇒ s) :=
  lam (lam (Box (AllE (Imp (app v2 v0) (app v1 v0)))))
/-- necessary inclusion of variant 3, with the non-emptiness clause under the box -/
def inclN : Tm Γ ((e ⇒ s) ⇒ (e ⇒ s) ⇒ s) :=
  lam (lam (Box (Tm.And (Tm.Not (Tm.Eq v1 botP)) (AllE (Imp (app v2 v0) (app v1 v0))))))
/-- being God-like -/
def G : Tm Γ (e ⇒ s) := lam (All (a := e ⇒ s) (Imp (Pos v0) (app v0 v1)))
/-- Gödel's essence, with the inclusion of variant 3 -/
def Ess : Tm Γ ((e ⇒ s) ⇒ e ⇒ s) :=
  lam (lam (All (a := e ⇒ s) (Imp (app v0 v1) (app (app inclN v2) v0))))
/-- necessary existence -/
def NE : Tm Γ (e ⇒ s) :=
  lam (All (a := e ⇒ s) (Imp (app (app Ess v0) v1) (Box (ExE (app v1 v0)))))
/-- `PosProps Φ` -/
def PosProps : Tm Γ (((e ⇒ s) ⇒ s) ⇒ s) :=
  lam (All (a := e ⇒ s) (Imp (app v1 v0) (Pos v0)))
/-- `ConjOfPropsFrom φ Φ` -/
def ConjOf : Tm Γ ((e ⇒ s) ⇒ ((e ⇒ s) ⇒ s) ⇒ s) :=
  lam (lam (Box (AllE (Tm.Iff (app v2 v0) (All (a := e ⇒ s) (Imp (app v2 v0) (app v0 v1)))))))
/-- `Φ` has two different members -/
def TwoMembers : Tm Γ (((e ⇒ s) ⇒ s) ⇒ s) :=
  lam (Ex (a := e ⇒ s) (Ex (a := e ⇒ s)
    (Tm.And (app v2 v1) (Tm.And (app v2 v0) (Tm.Not (Tm.Eq v1 v0))))))
end Tm
open Tm

/-! ### The axioms, as sentences of `L` -/

def Ax1 : Sen := All (a := e ⇒ s) (All (a := e ⇒ s)
  (Imp (Tm.And (Pos v1) (Pos v0)) (Pos (lam (Tm.And (app v2 v0) (app v1 v0))))))
def Ax2a : Sen := All (a := e ⇒ s)
  (Tm.And (Tm.Or (Pos v0) (Pos (app cmp v0))) (Tm.Not (Tm.And (Pos v0) (Pos (app cmp v0)))))
def Ax2b : Sen := All (a := e ⇒ s) (Imp (Pos v0) (Box (Pos v0)))
def Ax3 : Sen := Pos NE
/-- `Ax4` of variant 3 (inclusion with the non-emptiness clause). -/
def Ax4 : Sen := All (a := e ⇒ s) (All (a := e ⇒ s)
  (Imp (Tm.And (Pos v1) (app (app inclN v1) v0)) (Pos v0)))
/-- `Ax4` of variant 3′ (plain inclusion). -/
def Ax4' : Sen := All (a := e ⇒ s) (All (a := e ⇒ s)
  (Imp (Tm.And (Pos v1) (app (app inclP v1) v0)) (Pos v0)))
/-- The generalised conjunction axiom of the Notes. -/
def Ax1Gen : Sen := All (a := (e ⇒ s) ⇒ s) (All (a := e ⇒ s)
  (Imp (Tm.And (app PosProps v1) (app (app ConjOf v0) v1)) (Pos v0)))
/-- Two different conjuncts. -/
def Ax1GenTwo : Sen := All (a := (e ⇒ s) ⇒ s) (All (a := e ⇒ s)
  (Imp (Tm.And (app TwoMembers v1) (Tm.And (app PosProps v1) (app (app ConjOf v0) v1))) (Pos v0)))
/-- The combination `Ax1GenBoxTwo`: two different conjuncts, positive at every successor as well. -/
def Ax1GenBoxTwo : Sen := All (a := (e ⇒ s) ⇒ s) (All (a := e ⇒ s)
  (Imp (Tm.And (app TwoMembers v1) (Tm.And (app PosProps v1) (Tm.And (Box (app PosProps v1))
    (app (app ConjOf v0) v1)))) (Pos v0)))
/-- `⌊∃ᴱx. G x⌋` -/
def GEx : Sen := ExE (app G v0)
/-- `⌊◇∃ᴱx. G x⌋` -/
def Th4 : Sen := Dia (ExE (app G v0))
/-- `⌊◇∃ᴱx. G x ⊃ □∃ᴱx. G x⌋` -/
def Th3 : Sen := Imp (Dia (ExE (app G v0))) (Box (ExE (app G v0)))
/-- `⌊□∃ᴱx. G x⌋` -/
def Th5 : Sen := Box (ExE (app G v0))
/-- modal collapse, `⌊∀φ. φ ⊃ □φ⌋` -/
def MC : Sen := All (a := s) (Imp v0 (Box v0))
/-- every entity is actual, `⌊∀y. existsAt y⌋`, `existsAt y` being `∃ᴱz. z = y` -/
def AllExist : Sen := All (a := e) (ExE (Tm.Eq v0 v1))
/-- `Dp := ∃q. ¬q ∧ (q ∧ p) ≠ ⊥` (the difference modality) -/
def Diff {Γ} : Tm Γ (s ⇒ s) :=
  lam (Ex (a := s) (Tm.And (Tm.Not v0) (Tm.Not (Tm.Eq (Tm.And v0 v1) Bot))))
/-- `Atom p := (p ≠ ⊥) ∧ ¬((p ∧ Dp) ≠ ⊥)` -/
def Atom {Γ} : Tm Γ (s ⇒ s) :=
  lam (Tm.And (Tm.Not (Tm.Eq v0 Bot)) (Tm.Not (Tm.Not (Tm.Eq (Tm.And v0 (app Diff v0)) Bot))))
/-- The separating sentence of Example 21: `A ∃p. Atom p ∧ p`, "every world lies in an atom". -/
def EveryWorldInAtom : Sen := Tm.Eq (Ex (a := s) (Tm.And (app Atom v0) v0)) Top
/-- A choice sentence, quantifying only over types that end in `σ`:
`∃R : (e→σ)→e→σ. ∀X. (∃x. X x) ⊃ ∃x. X x ∧ R X x ∧ ∀y. R X y ⊃ y = x`. -/
def Choice : Sen := Ex (a := (e ⇒ s) ⇒ e ⇒ s) (All (a := e ⇒ s)
  (Imp (Ex (a := e) (app v1 v0))
    (Ex (a := e) (Tm.And (app v1 v0) (Tm.And (app (app v2 v1) v0)
      (All (a := e) (Imp (app (app v3 v2) v0) (Tm.Eq v0 v1))))))))

/-! ## `L`-general models (Definition 2 of the paper) -/

/-- Environments. -/
def Env (dom : Ty → Type) (Γ : List Ty) : Type := ∀ a, Var Γ a → dom a

def Env.nil {dom : Ty → Type} : Env dom [] := fun _ v => nomatch v
def Env.cons {dom : Ty → Type} {Γ a} (x : dom a) (ρ : Env dom Γ) : Env dom (a :: Γ)
  | _, .z => x
  | _, .s v => ρ _ v

@[simp] lemma Env.cons_z {dom : Ty → Type} {Γ a} (x : dom a) (ρ : Env dom Γ) :
    Env.cons x ρ _ .z = x := rfl
@[simp] lemma Env.cons_s {dom : Ty → Type} {Γ a b} (x : dom a) (ρ : Env dom Γ) (v : Var Γ b) :
    Env.cons x ρ _ (.s v) = ρ _ v := rfl

/-- An `L`-general model: a Kripke model with a domain for each type of `L`, propositions being sets
of worlds and the elements of `a ⇒ b` functions, closed under `L`: every term of `L` with
parameters from the domains denotes. -/
structure LModel where
  W : Type
  r : W → W → Prop
  dom : Ty → Type
  ex : dom e → W → Prop
  hold : dom s → W → Prop
  ap : ∀ {a b}, dom (a ⇒ b) → dom a → dom b
  hold_ext : ∀ p q, (∀ w, hold p w ↔ hold q w) → p = q
  ap_ext : ∀ {a b} (f g : dom (a ⇒ b)), (∀ x, ap f x = ap g x) → f = g
  neW : Nonempty W
  neD : Nonempty (dom e)
  posI : dom ((e ⇒ s) ⇒ s)
  den : ∀ {Γ a}, Tm Γ a → Env dom Γ → dom a
  den_var : ∀ {Γ a} (v : Var Γ a) ρ, den (.var v) ρ = ρ _ v
  den_app : ∀ {Γ a b} (t : Tm Γ (a ⇒ b)) u ρ, den (.app t u) ρ = ap (den t ρ) (den u ρ)
  den_lam : ∀ {Γ a b} (t : Tm (a :: Γ) b) (ρ : Env dom Γ) x,
    ap (den (.lam t) ρ) x = den t (Env.cons x ρ)
  den_neg : ∀ {Γ} (ρ : Env dom Γ) p w, hold (ap (den .neg ρ) p) w ↔ ¬ hold p w
  den_con : ∀ {Γ} (ρ : Env dom Γ) p q w,
    hold (ap (ap (den .con ρ) p) q) w ↔ (hold p w ∧ hold q w)
  den_bx : ∀ {Γ} (ρ : Env dom Γ) p w, hold (ap (den .bx ρ) p) w ↔ ∀ v, r w v → hold p v
  den_all : ∀ {Γ} (ρ : Env dom Γ) a φ w, hold (ap (den (.all a) ρ) φ) w ↔ ∀ x, hold (ap φ x) w
  den_allE : ∀ {Γ} (ρ : Env dom Γ) φ w,
    hold (ap (den .allE ρ) φ) w ↔ ∀ x, ex x w → hold (ap φ x) w
  den_eq : ∀ {Γ} (ρ : Env dom Γ) a x y w, hold (ap (ap (den (.eq a) ρ) x) y) w ↔ x = y
  den_pos : ∀ {Γ} (ρ : Env dom Γ), den .pos ρ = posI

attribute [simp] LModel.den_var LModel.den_app LModel.den_lam LModel.den_neg LModel.den_con
  LModel.den_bx LModel.den_all LModel.den_allE LModel.den_eq LModel.den_pos

namespace LModel
variable (M : LModel)

/-- `M ⊨ φ`: the sentence holds at every world. -/
def Models (φ : Sen) : Prop := ∀ w, M.hold (M.den φ Env.nil) w

/-- `φ x` at `w`. -/
abbrev att (φ : M.dom (e ⇒ s)) (x : M.dom e) (w : M.W) : Prop := M.hold (M.ap φ x) w
/-- `P φ` at `w`. -/
abbrev Po (φ : M.dom (e ⇒ s)) (w : M.W) : Prop := M.hold (M.ap M.posI φ) w
/-- value of a closed term -/
abbrev val {a} (t : Tm [] a) : M.dom a := M.den t Env.nil

def God (x : M.dom e) (w : M.W) : Prop := ∀ φ, M.Po φ w → M.att φ x w
def EssS (φ : M.dom (e ⇒ s)) (x : M.dom e) (w : M.W) : Prop :=
  ∀ ψ, M.att ψ x w → ∀ v, M.r w v →
    (∃ y u, M.att φ y u) ∧ ∀ y, M.ex y v → M.att φ y v → M.att ψ y v
def NEx (x : M.dom e) (w : M.W) : Prop :=
  ∀ φ, M.EssS φ x w → ∀ v, M.r w v → ∃ y, M.ex y v ∧ M.att φ y v
/-- an actual God-like being exists at `w` -/
def A (w : M.W) : Prop := ∃ x, M.ex x w ∧ M.God x w

section sem
variable {Γ : List Ty} (ρ : Env M.dom Γ) (w : M.W)

@[simp] lemma hold_Not (p : Tm Γ s) : M.hold (M.den p.Not ρ) w ↔ ¬ M.hold (M.den p ρ) w := by
  simp [Tm.Not]
@[simp] lemma hold_And (p q : Tm Γ s) :
    M.hold (M.den (p.And q) ρ) w ↔ (M.hold (M.den p ρ) w ∧ M.hold (M.den q ρ) w) := by
  simp [Tm.And]
@[simp] lemma hold_Imp (p q : Tm Γ s) :
    M.hold (M.den (p.Imp q) ρ) w ↔ (M.hold (M.den p ρ) w → M.hold (M.den q ρ) w) := by
  simp [Tm.Imp]
@[simp] lemma hold_Or (p q : Tm Γ s) :
    M.hold (M.den (p.Or q) ρ) w ↔ (M.hold (M.den p ρ) w ∨ M.hold (M.den q ρ) w) := by
  simp only [Tm.Or, hold_Not, hold_And]; tauto
@[simp] lemma hold_Iff (p q : Tm Γ s) :
    M.hold (M.den (p.Iff q) ρ) w ↔ (M.hold (M.den p ρ) w ↔ M.hold (M.den q ρ) w) := by
  simp only [Tm.Iff, hold_Imp, hold_And]; tauto
@[simp] lemma hold_Box (p : Tm Γ s) :
    M.hold (M.den p.Box ρ) w ↔ ∀ v, M.r w v → M.hold (M.den p ρ) v := by
  simp [Tm.Box]
@[simp] lemma hold_Dia (p : Tm Γ s) :
    M.hold (M.den p.Dia ρ) w ↔ ∃ v, M.r w v ∧ M.hold (M.den p ρ) v := by
  simp [Tm.Dia]
@[simp] lemma hold_All {a} (p : Tm (a :: Γ) s) :
    M.hold (M.den (Tm.All p) ρ) w ↔ ∀ x, M.hold (M.den p (Env.cons x ρ)) w := by
  simp [Tm.All]
@[simp] lemma hold_Ex {a} (p : Tm (a :: Γ) s) :
    M.hold (M.den (Tm.Ex p) ρ) w ↔ ∃ x, M.hold (M.den p (Env.cons x ρ)) w := by
  simp [Tm.Ex]
@[simp] lemma hold_AllE (p : Tm (e :: Γ) s) :
    M.hold (M.den (Tm.AllE p) ρ) w ↔ ∀ x, M.ex x w → M.hold (M.den p (Env.cons x ρ)) w := by
  simp [Tm.AllE]
@[simp] lemma hold_ExE (p : Tm (e :: Γ) s) :
    M.hold (M.den (Tm.ExE p) ρ) w ↔ ∃ x, M.ex x w ∧ M.hold (M.den p (Env.cons x ρ)) w := by
  simp [Tm.ExE]
@[simp] lemma hold_Eq {a} (x y : Tm Γ a) :
    M.hold (M.den (x.Eq y) ρ) w ↔ M.den x ρ = M.den y ρ := by
  simp [Tm.Eq]
@[simp] lemma hold_Pos (φ : Tm Γ (e ⇒ s)) :
    M.hold (M.den φ.Pos ρ) w ↔ M.Po (M.den φ ρ) w := by
  simp [Tm.Pos, Po]
@[simp] lemma hold_Bot : ¬ M.hold (M.den (Bot (Γ := Γ)) ρ) w := by simp [Tm.Bot]
@[simp] lemma hold_Top : M.hold (M.den (Top (Γ := Γ)) ρ) w := by simp [Tm.Top]

lemma eq_Bot (p : M.dom s) : p = M.den (Bot (Γ := Γ)) ρ ↔ ∀ u, ¬ M.hold p u := by
  constructor
  · rintro rfl u; exact M.hold_Bot ρ u
  · intro h; exact M.hold_ext _ _ fun u => ⟨fun k => absurd k (h u), fun k => absurd k (M.hold_Bot ρ u)⟩

lemma eq_Top (p : M.dom s) : p = M.den (Top (Γ := Γ)) ρ ↔ ∀ u, M.hold p u := by
  constructor
  · rintro rfl u; exact M.hold_Top ρ u
  · intro h; exact M.hold_ext _ _ fun u => ⟨fun _ => M.hold_Top ρ u, fun _ => h u⟩

lemma eq_botP (φ : M.dom (e ⇒ s)) :
    φ = M.den (botP (Γ := Γ)) ρ ↔ ∀ y u, ¬ M.att φ y u := by
  constructor
  · rintro rfl y u; rw [att, botP, den_lam]; exact M.hold_Bot _ _
  · intro h
    refine M.ap_ext _ _ fun y => M.hold_ext _ _ fun u => ⟨fun k => absurd k (h y u), fun k => ?_⟩
    rw [botP, den_lam] at k; exact absurd k (M.hold_Bot _ _)

@[simp] lemma att_G (x) :
    M.hold (M.ap (M.den (G (Γ := Γ)) ρ) x) w ↔ M.God x w := by
  simp [Tm.G, God, att]

@[simp] lemma att_cmp (φ x) :
    M.hold (M.ap (M.ap (M.den (cmp (Γ := Γ)) ρ) φ) x) w ↔ ¬ M.att φ x w := by
  simp [Tm.cmp, att]

lemma cmp_eq (φ) : M.ap (M.den (cmp (Γ := Γ)) ρ) φ = M.ap (M.val cmp) φ := by
  refine M.ap_ext _ _ fun x => M.hold_ext _ _ fun u => ?_
  rw [att_cmp, val, att_cmp]

@[simp] lemma hold_inclN (φ ψ) :
    M.hold (M.ap (M.ap (M.den (inclN (Γ := Γ)) ρ) φ) ψ) w ↔
      ∀ v, M.r w v → (∃ y u, M.att φ y u) ∧ ∀ y, M.ex y v → M.att φ y v → M.att ψ y v := by
  simp [Tm.inclN, eq_botP, att]

@[simp] lemma hold_inclP (φ ψ) :
    M.hold (M.ap (M.ap (M.den (inclP (Γ := Γ)) ρ) φ) ψ) w ↔
      ∀ v, M.r w v → ∀ y, M.ex y v → M.att φ y v → M.att ψ y v := by
  simp [Tm.inclP, att]

@[simp] lemma hold_Ess (φ x) :
    M.hold (M.ap (M.ap (M.den (Ess (Γ := Γ)) ρ) φ) x) w ↔ M.EssS φ x w := by
  simp [Tm.Ess, EssS, att]

@[simp] lemma hold_NE (x) :
    M.hold (M.ap (M.den (NE (Γ := Γ)) ρ) x) w ↔ M.NEx x w := by
  simp [Tm.NE, NEx, att]

lemma att_cmp_val (M : LModel) (φ x) (w : M.W) :
    M.att (M.ap (M.val cmp) φ) x w ↔ ¬ M.att φ x w := M.att_cmp _ _ _ _

lemma att_NE_val (M : LModel) (x) (w : M.W) : M.att (M.val NE) x w ↔ M.NEx x w :=
  M.hold_NE _ _ _

lemma hold_GEx :
    M.hold (M.den (Tm.ExE (app (G (Γ := e :: Γ)) v0)) ρ) w ↔ M.A w := by
  simp [A]

@[simp] lemma hold_PosProps (Φ) :
    M.hold (M.ap (M.den (PosProps (Γ := Γ)) ρ) Φ) w ↔
      ∀ ψ, M.hold (M.ap Φ ψ) w → M.Po ψ w := by
  simp [Tm.PosProps]

@[simp] lemma hold_ConjOf (φ Φ) :
    M.hold (M.ap (M.ap (M.den (ConjOf (Γ := Γ)) ρ) φ) Φ) w ↔
      ∀ v, M.r w v → ∀ z, M.ex z v → (M.att φ z v ↔ ∀ ψ, M.hold (M.ap Φ ψ) v → M.att ψ z v) := by
  simp [Tm.ConjOf, att]

@[simp] lemma hold_TwoMembers (Φ) :
    M.hold (M.ap (M.den (TwoMembers (Γ := Γ)) ρ) Φ) w ↔
      ∃ ψ₁ ψ₂, M.hold (M.ap Φ ψ₁) w ∧ M.hold (M.ap Φ ψ₂) w ∧ ψ₁ ≠ ψ₂ := by
  simp [Tm.TwoMembers]
end sem

/-! ### Comprehension: the few `L`-terms the proofs substitute -/

/-- `λx. ⊤` -/
lemma ex_top : ∃ t : M.dom (e ⇒ s), ∀ x w, M.att t x w :=
  ⟨M.val (lam Top), fun x w => by simp [att]⟩

/-- `λx. ⊥` -/
lemma ex_bot : ∃ t : M.dom (e ⇒ s), ∀ x w, ¬ M.att t x w :=
  ⟨M.val (lam Bot), fun x w => by simp [att]⟩

/-- `λx. q` -/
lemma ex_const (q : M.dom s) : ∃ t : M.dom (e ⇒ s), ∀ x w, M.att t x w ↔ M.hold q w :=
  ⟨M.den (lam v1) (Env.cons q Env.nil), fun x w => by simp [att]⟩

/-- `λx. ¬∃ᴱy. G y` -/
lemma ex_notA : ∃ t : M.dom (e ⇒ s), ∀ x w, M.att t x w ↔ ¬ M.A w :=
  ⟨M.val (lam (Tm.Not (ExE (app G v0)))), fun x w => by
    rw [att, val, den_lam, hold_Not, hold_GEx]⟩

/-- `λx. ∃z. z = x ∧ ¬existsAt z`, that is `λx. ¬existsAt x` restricted to `y` -/
lemma ex_notEx (y : M.dom e) : ∃ t : M.dom (e ⇒ s), ∀ x w, M.att t x w ↔ (x = y ∧ ¬ M.ex x w) :=
  ⟨M.den (lam (Tm.And (Tm.Eq v0 v1) (Tm.Not (ExE (Tm.Eq v0 v1))))) (Env.cons y Env.nil), fun x w => by
    simp [att]⟩

/-! ### The sentences, read semantically -/

variable {M}

lemma models_1 : M.Models Ax1 ↔ ∀ w φ ψ, M.Po φ w → M.Po ψ w →
    M.Po (M.den (lam (Tm.And (app v2 v0) (app v1 v0))) (Env.cons ψ (Env.cons φ Env.nil))) w := by
  simp [Models, Ax1]

lemma models_2a : M.Models Ax2a ↔ ∀ w φ, M.Po φ w ↔ ¬ M.Po (M.ap (M.val cmp) φ) w := by
  simp only [Models, Ax2a, hold_All, hold_And, hold_Or, hold_Pos, hold_Not, den_app, den_var,
    Env.cons_z, cmp_eq]
  refine forall_congr' fun w => forall_congr' fun φ => ?_
  tauto

lemma models_2b : M.Models Ax2b ↔ ∀ w φ, M.Po φ w → ∀ v, M.r w v → M.Po φ v := by
  simp [Models, Ax2b]

lemma models_3 : M.Models Ax3 ↔ ∀ w, M.Po (M.val NE) w := by
  simp [Models, Ax3]

lemma models_4 : M.Models Ax4 ↔ ∀ w φ ψ, M.Po φ w →
    (∀ v, M.r w v → (∃ y u, M.att φ y u) ∧ ∀ y, M.ex y v → M.att φ y v → M.att ψ y v) →
    M.Po ψ w := by
  simp only [Models, Ax4, hold_All, hold_Imp, hold_And, hold_Pos, den_app, den_var, Env.cons_z,
    Env.cons_s, hold_inclN, and_imp]

lemma models_4' : M.Models Ax4' ↔ ∀ w φ ψ, M.Po φ w →
    (∀ v, M.r w v → ∀ y, M.ex y v → M.att φ y v → M.att ψ y v) → M.Po ψ w := by
  simp only [Models, Ax4', hold_All, hold_Imp, hold_And, hold_Pos, den_app, den_var, Env.cons_z,
    Env.cons_s, hold_inclP, and_imp]

/-- `Φ` as a set of properties at a world -/
abbrev mem (M : LModel) (Φ : M.dom ((e ⇒ s) ⇒ s)) (ψ : M.dom (e ⇒ s)) (w : M.W) : Prop :=
  M.hold (M.ap Φ ψ) w

lemma models_gen : M.Models Ax1Gen ↔ ∀ w Φ φ, (∀ ψ, M.mem Φ ψ w → M.Po ψ w) →
    (∀ v, M.r w v → ∀ z, M.ex z v → (M.att φ z v ↔ ∀ ψ, M.mem Φ ψ v → M.att ψ z v)) →
    M.Po φ w := by
  simp only [Models, Ax1Gen, hold_All, hold_Imp, hold_And, hold_Pos, den_app, den_var, Env.cons_z,
    Env.cons_s, hold_PosProps, hold_ConjOf, and_imp, mem]

lemma models_boxtwo : M.Models Ax1GenBoxTwo ↔ ∀ w Φ φ,
    (∃ ψ₁ ψ₂, M.mem Φ ψ₁ w ∧ M.mem Φ ψ₂ w ∧ ψ₁ ≠ ψ₂) → (∀ ψ, M.mem Φ ψ w → M.Po ψ w) →
    (∀ v, M.r w v → ∀ ψ, M.mem Φ ψ v → M.Po ψ v) →
    (∀ v, M.r w v → ∀ z, M.ex z v → (M.att φ z v ↔ ∀ ψ, M.mem Φ ψ v → M.att ψ z v)) →
    M.Po φ w := by
  simp only [Models, Ax1GenBoxTwo, hold_All, hold_Imp, hold_And, hold_Pos, den_app, den_var,
    Env.cons_z, Env.cons_s, hold_PosProps, hold_ConjOf, hold_TwoMembers, hold_Box, mem]
  exact forall_congr' fun w => forall_congr' fun Φ => forall_congr' fun φ =>
    ⟨fun h a b c d => h ⟨a, b, c, d⟩, fun h k => h k.1 k.2.1 k.2.2.1 k.2.2.2⟩

lemma models_GEx : M.Models GEx ↔ ∀ w, M.A w := by
  simp only [Models, GEx, hold_GEx]

lemma models_Th4 : M.Models Th4 ↔ ∀ w, ∃ v, M.r w v ∧ M.A v := by
  simp only [Models, Th4, hold_Dia, hold_GEx]

lemma models_Th3 : M.Models Th3 ↔ ∀ w, (∃ v, M.r w v ∧ M.A v) → ∀ v, M.r w v → M.A v := by
  simp only [Models, Th3, hold_Imp, hold_Dia, hold_Box, hold_GEx]

lemma models_Th5 : M.Models Th5 ↔ ∀ w v, M.r w v → M.A v := by
  simp only [Models, Th5, hold_Box, hold_GEx]

lemma models_MC : M.Models MC ↔ ∀ w q, M.hold q w → ∀ v, M.r w v → M.hold q v := by
  simp [Models, MC]

lemma models_AllExist : M.Models AllExist ↔ ∀ w y, M.ex y w := by
  simp [Models, AllExist]

/-! ### The core argument, with the single witness `λx. ¬∃ᴱy. G y` -/

/-- `Th1`: a God-like being has the essence `G`. -/
lemma ess_G (h2a : M.Models Ax2a) (h2b : M.Models Ax2b) {x : M.dom e} {w : M.W} (hx : M.God x w) :
    M.EssS (M.val G) x w := by
  intro ψ hψ v hr
  refine ⟨⟨x, w, (att_G M _ _ _).2 hx⟩, fun y _ hy => ?_⟩
  have hp : M.Po ψ w := by
    by_contra hn
    have hc : M.Po (M.ap (M.val cmp) ψ) w := by
      by_contra h; exact hn ((models_2a.1 h2a w ψ).2 h)
    exact (att_cmp M _ _ _ _).1 (hx _ hc) hψ
  exact (att_G M _ _ _).1 hy ψ (models_2b.1 h2b w ψ hp v hr)

lemma ne_of_god (h3 : M.Models Ax3) {x : M.dom e} {w : M.W} (hx : M.God x w) : M.NEx x w :=
  (hold_NE M _ _ _).1 (hx _ (models_3.1 h3 w))

/-- **Core.**  With Gödel's essence (inclusion carrying the non-emptiness clause), `Ax2a`, `Ax2b`,
`Ax3` and seriality: if an actual God-like being exists at one world, one exists at every world.
No conjunction axiom, no nominal; the witness is the constant property `λx. ¬∃ᴱy. G y`. -/
theorem core (h2a : M.Models Ax2a) (h2b : M.Models Ax2b) (h3 : M.Models Ax3)
    (ser : ∀ w, ∃ v, M.r w v) (hA : ∃ v, M.A v) : ∀ w, M.A w := by
  obtain ⟨v, x, hxe, hx⟩ := hA
  by_contra hcon
  obtain ⟨w, hw⟩ := not_forall.1 hcon
  have hbox : ∀ u, M.r v u → M.A u := by
    intro u hu
    obtain ⟨y, hy, hG⟩ := ne_of_god h3 hx _ (ess_G h2a h2b hx) u hu
    exact ⟨y, hy, (att_G M _ _ _).1 hG⟩
  obtain ⟨t, ht⟩ := M.ex_notA
  have hess : M.EssS t x v := by
    intro ψ _ u hu
    exact ⟨⟨x, w, (ht x w).2 hw⟩, fun y _ hy => absurd (hbox u hu) ((ht y u).1 hy)⟩
  obtain ⟨u, hu⟩ := ser v
  obtain ⟨y, _, hy⟩ := ne_of_god h3 hx t hess u hu
  exact (ht y u).1 hy (hbox u hu)

/-- Seriality (Lemma 9) from `Ax2a`, `Ax3` and either form of `Ax4`. -/
lemma serial_of (h2a : M.Models Ax2a) (h3 : M.Models Ax3)
    (h4 : ∀ w φ ψ, M.Po φ w → (∀ v, ¬ M.r w v) → M.Po ψ w) : ∀ w, ∃ v, M.r w v := by
  intro w
  by_contra hcon
  have hcon' : ∀ v, ¬ M.r w v := fun v hv => hcon ⟨v, hv⟩
  have p := fun ψ => h4 w _ ψ (models_3.1 h3 w) hcon'
  exact (models_2a.1 h2a w (M.val NE)).1 (p _) (p _)

lemma serial (h2a : M.Models Ax2a) (h3 : M.Models Ax3) (h4 : M.Models Ax4) :
    ∀ w, ∃ v, M.r w v :=
  serial_of h2a h3 fun w φ ψ hp hd =>
    models_4.1 h4 w φ ψ hp fun v hv => absurd hv (hd v)

lemma serial' (h2a : M.Models Ax2a) (h3 : M.Models Ax3) (h4 : M.Models Ax4') :
    ∀ w, ∃ v, M.r w v :=
  serial_of h2a h3 fun w φ ψ hp hd =>
    models_4'.1 h4 w φ ψ hp fun v hv => absurd hv (hd v)

/-! ### Consequences of an actual God-like being at every world -/

section consequences
variable (h2a : M.Models Ax2a) (h2b : M.Models Ax2b) (h3 : M.Models Ax3)
  (ser : ∀ w, ∃ v, M.r w v) (hA : ∀ w, M.A w)

include h2a h2b hA in
/-- Modal collapse. -/
lemma collapse (q : M.dom s) {w v : M.W} (hr : M.r w v) (hq : M.hold q w) : M.hold q v := by
  obtain ⟨x, _, hx⟩ := hA w
  obtain ⟨t, ht⟩ := M.ex_const q
  obtain ⟨y, hy, hGy⟩ := hA v
  exact (ht y v).1 ((ess_G h2a h2b hx t ((ht x w).2 hq) v hr).2 y hy ((att_G M _ _ _).2 hGy))

include h2a h2b h3 ser hA in
/-- Every proposition of the model holds at every world or at none. -/
theorem const (q : M.dom s) (w v : M.W) (hq : M.hold q v) : M.hold q w := by
  by_contra hw
  obtain ⟨x, _, hx⟩ := hA w
  obtain ⟨t, ht⟩ := M.ex_const q
  have hnot : ∀ u, M.r w u → ¬ M.hold q u := by
    intro u hu hqu
    have := collapse h2a h2b hA (M.den (Tm.Not v0) (Env.cons q Env.nil)) (w := w) (v := u) hu
      (by simpa using hw)
    simp only [hold_Not, den_var, Env.cons_z] at this
    exact this hqu
  have hess : M.EssS t x w := fun ψ _ u hu =>
    ⟨⟨x, v, (ht x v).2 hq⟩, fun y _ hy => absurd ((ht y u).1 hy) (hnot u hu)⟩
  obtain ⟨u, hu⟩ := ser w
  obtain ⟨y, _, hy⟩ := ne_of_god h3 hx t hess u hu
  exact hnot u hu ((ht y u).1 hy)

include h3 ser hA in
/-- Every entity is actual at every world. -/
theorem allExist (y : M.dom e) (w : M.W) : M.ex y w := by
  by_contra hy
  obtain ⟨x, _, hx⟩ := hA w
  obtain ⟨t, ht⟩ := M.ex_notEx y
  have hess : M.EssS t x w := fun ψ _ u _ =>
    ⟨⟨y, w, (ht y w).2 ⟨rfl, hy⟩⟩, fun z hz hzt => absurd hz ((ht z u).1 hzt).2⟩
  obtain ⟨u, hu⟩ := ser w
  obtain ⟨z, hz, hzt⟩ := ne_of_god h3 hx t hess u hu
  exact ((ht z u).1 hzt).2 hz

end consequences

/-! ## Question 1 settled here: variant 3′ under the combination `Ax1GenBoxTwo` -/

/-- `L` and `Th4` in variant 3′ under the combination (Theorem 18(a) of the paper, recalled). -/
theorem th4_boxTwo (h2a : M.Models Ax2a) (h3 : M.Models Ax3) (h4 : M.Models Ax4')
    (hBT : M.Models Ax1GenBoxTwo) : M.Models Th4 := by
  rw [models_Th4]
  intro w
  obtain ⟨top, htop⟩ := M.ex_top
  obtain ⟨bot, hbot⟩ := M.ex_bot
  have ptop : ∀ u, M.Po top u := fun u =>
    models_4'.1 h4 u _ top (models_3.1 h3 u) fun v _ y _ _ => htop y v
  have pG : M.Po (M.val G) w := by
    by_cases hall : ∀ ψ, M.Po ψ w → ψ = top
    · -- the universal property is the only positive one: everything is God-like at `w`
      have hG : ∀ x, M.God x w := fun x φ hφ => by rw [hall φ hφ]; exact htop x w
      rw [models_2a.1 h2a w (M.val G)]
      intro hc
      have e := hall _ hc
      obtain ⟨x⟩ := M.neD
      have h1 : M.att (M.ap (M.val cmp) (M.val G)) x w := by rw [e]; exact htop x w
      exact ((att_cmp M _ _ _ _).1 h1) ((att_G M _ _ _).2 (hG x))
    · have hex : ∃ ψ, M.Po ψ w ∧ ψ ≠ top := by
        by_contra hcon
        exact hall fun ψ hψ => by
          by_contra hne
          exact hcon ⟨ψ, hψ, hne⟩
      obtain ⟨ψ, hψ, hne⟩ := hex
      refine models_boxtwo.1 hBT w M.posI (M.val G) ⟨ψ, top, hψ, ptop w, hne⟩ (fun _ h => h)
        (fun _ _ _ h => h) fun v _ z _ => ?_
      rw [att, val, att_G]; rfl
  by_contra hcon
  have pbot : M.Po bot w := by
    refine models_4'.1 h4 w _ bot pG fun v hv y hy hG => ?_
    exact absurd ⟨v, hv, y, hy, (att_G M _ _ _).1 hG⟩ hcon
  have hc : M.ap (M.val cmp) bot = top := by
    refine M.ap_ext _ _ fun x => M.hold_ext _ _ fun u => ?_
    rw [val, att_cmp]
    exact ⟨fun _ => htop x u, fun _ => hbot x u⟩
  exact (models_2a.1 h2a w bot).1 pbot (by rw [hc]; exact ptop w)

/-- **Variant 3′ under the combination.**  In every `L`-general model of `Ax2a`, `Ax2b`, `Ax3`,
`Ax4` (plain inclusion) and `Ax1GenBoxTwo`, an actual God-like being exists at every world; with it
`Th3`, `Th4`, `Th5`, the modal collapse and `AllExist`.  No frame condition, no nominal. -/
theorem variant3plain_boxTwo (h2a : M.Models Ax2a) (h2b : M.Models Ax2b) (h3 : M.Models Ax3)
    (h4 : M.Models Ax4') (hBT : M.Models Ax1GenBoxTwo) :
    M.Models GEx ∧ M.Models Th3 ∧ M.Models Th4 ∧ M.Models Th5 ∧ M.Models MC ∧
      M.Models AllExist := by
  have ser := serial' h2a h3 h4
  have t4 := th4_boxTwo h2a h3 h4 hBT
  obtain ⟨w₀⟩ := M.neW
  obtain ⟨v₀, _, hv₀⟩ := models_Th4.1 t4 w₀
  have hA := core h2a h2b h3 ser ⟨v₀, hv₀⟩
  exact ⟨models_GEx.2 hA, models_Th3.2 fun _ _ v _ => hA v, t4, models_Th5.2 fun _ v _ => hA v,
    models_MC.2 fun w q hq v hr => collapse h2a h2b hA q hr hq,
    models_AllExist.2 fun w y => allExist h3 ser hA y w⟩

/-! ## Two by-products for variant 3 as the Notes state it -/

/-- `Th3` in variant 3 from `Ax2a`, `Ax2b`, `Ax3`, `Ax4` alone: no conjunction axiom, no frame
condition, no nominal (Theorem 8(a) of the paper reaches this with a nominal and reflexivity). -/
theorem variant3_Th3 (h2a : M.Models Ax2a) (h2b : M.Models Ax2b) (h3 : M.Models Ax3)
    (h4 : M.Models Ax4) : M.Models Th3 := by
  refine models_Th3.2 fun w hw v _ => ?_
  obtain ⟨u, _, hu⟩ := hw
  exact core h2a h2b h3 (serial h2a h3 h4) ⟨u, hu⟩ v

/-- With `Th4` postulated, `GEx` follows in variant 3 without the side condition (†) and without any
conjunction axiom.  (That (†) can be dropped is due to Lindheim, Zenodo 23795772, claim K8; the
argument here is independent and uses no conjunction axiom.) -/
theorem variant3_Th4_GEx (h2a : M.Models Ax2a) (h2b : M.Models Ax2b) (h3 : M.Models Ax3)
    (h4 : M.Models Ax4) (t4 : M.Models Th4) : M.Models GEx := by
  obtain ⟨w₀⟩ := M.neW
  obtain ⟨v, _, hv⟩ := models_Th4.1 t4 w₀
  exact models_GEx.2 (core h2a h2b h3 (serial h2a h3 h4) ⟨v, hv⟩)

/-! ## Question 2 settled here: separating models for variant 3 -/

/-- The axioms of variant 3 as the Notes state it. -/
structure Variant3 (M : LModel) : Prop where
  ax1 : M.Models Ax1
  ax2a : M.Models Ax2a
  ax2b : M.Models Ax2b
  ax3 : M.Models Ax3
  ax4 : M.Models Ax4
  ax1gen : M.Models Ax1Gen

/-- In variant 3 an actual God-like being exists at every world, in every `L`-general model. -/
theorem variant3_A (h : Variant3 M) : ∀ w, M.A w := by
  refine core h.ax2a h.ax2b h.ax3 (serial h.ax2a h.ax3 h.ax4) ?_
  by_contra hcon
  obtain ⟨w⟩ := M.neW
  obtain ⟨top, htop⟩ := M.ex_top
  obtain ⟨bot, hbot⟩ := M.ex_bot
  -- empty conjunction
  have ptop : M.Po top w := by
    refine models_gen.1 h.ax1gen w (M.val (lam Bot)) top ?_ ?_
    · intro ψ hψ
      rw [mem, val, den_lam] at hψ
      exact absurd hψ (M.hold_Bot _ _)
    · intro v _ z _
      refine ⟨fun _ ψ hψ => ?_, fun _ => htop z v⟩
      rw [mem, val, den_lam] at hψ
      exact absurd hψ (M.hold_Bot _ _)
  have pG : M.Po (M.val G) w := by
    refine models_gen.1 h.ax1gen w M.posI (M.val G) (fun _ h => h) fun v _ z _ => ?_
    rw [att, val, att_G]; rfl
  -- singleton conjunction
  have hm : ∀ ψ u, M.mem (M.den (lam (Tm.Eq v0 v1)) (Env.cons (M.val G) Env.nil)) ψ u ↔
      ψ = M.val G := by
    intro ψ u; simp [mem]
  have pbot : M.Po bot w := by
    refine models_gen.1 h.ax1gen w (M.den (lam (Tm.Eq v0 v1)) (Env.cons (M.val G) Env.nil)) bot ?_ ?_
    · intro ψ hψ; rw [(hm ψ w).1 hψ]; exact pG
    · intro v _ z hz
      refine ⟨fun k => absurd k (hbot z v), fun k => ?_⟩
      have := k (M.val G) ((hm _ _).2 rfl)
      exact absurd ⟨v, z, hz, (att_G M _ _ _).1 this⟩ hcon
  have hc : M.ap (M.val cmp) bot = top := by
    refine M.ap_ext _ _ fun x => M.hold_ext _ _ fun u => ?_
    rw [val, att_cmp]
    exact ⟨fun _ => htop x u, fun _ => hbot x u⟩
  exact (models_2a.1 h.ax2a w bot).1 pbot (by rw [hc]; exact ptop)

/-- **Every `L`-general model of variant 3 is two-valued**: each admissible proposition holds at
every world or at none. -/
theorem variant3_two_valued (h : Variant3 M) (q : M.dom s) (w v : M.W) :
    M.hold q v → M.hold q w :=
  const h.ax2a h.ax2b h.ax3 (serial h.ax2a h.ax3 h.ax4) (variant3_A h) q w v

/-- **The separating sentence of Example 21 cannot separate in variant 3**: "every world lies in an
atom" holds in every `L`-general model of variant 3. -/
theorem variant3_everyWorldInAtom (h : Variant3 M) : M.Models EveryWorldInAtom := by
  have hv := variant3_two_valued h
  intro w
  rw [EveryWorldInAtom, hold_Eq, eq_Top]
  intro u
  rw [hold_Ex]
  refine ⟨M.val Top, ?_⟩
  simp only [hold_And, den_app, den_var, Env.cons_z, Atom, den_lam, hold_Not, hold_Eq, Diff,
    eq_Bot, not_not]
  refine ⟨⟨fun k => k u (M.hold_Top _ _), fun u' k => ?_⟩, M.hold_Top _ _⟩
  rw [hold_Ex] at k
  obtain ⟨q, hq⟩ := k.2
  rw [hold_And, hold_Not, hold_Not, hold_Eq, eq_Bot] at hq
  refine hq.2 fun z hz => ?_
  rw [hold_And] at hz
  have hz1 : M.hold q z := by simpa using hz.1
  exact hq.1 (by simpa using hv q _ z hz1)

/-- The one-world collapse of a two-valued model: same domains, same denotations, one world. -/
noncomputable def oneWorld (M : LModel) (h : Variant3 M) : LModel where
  W := Unit
  r := fun _ _ => True
  dom := M.dom
  ex := fun _ _ => True
  hold := fun p _ => ∀ w, M.hold p w
  ap := M.ap
  hold_ext := by
    intro p q hpq
    refine M.hold_ext p q fun w => ⟨fun k => ?_, fun k => ?_⟩
    · exact (hpq ()).1 (fun u => variant3_two_valued h p u w k) w
    · exact (hpq ()).2 (fun u => variant3_two_valued h q u w k) w
  ap_ext := M.ap_ext
  neW := ⟨()⟩
  neD := M.neD
  posI := M.posI
  den := M.den
  den_var := M.den_var
  den_app := M.den_app
  den_lam := M.den_lam
  den_neg := by
    intro Γ ρ p _
    obtain ⟨w₀⟩ := M.neW
    constructor
    · intro k k'; exact (M.den_neg ρ p w₀).1 (k w₀) (k' w₀)
    · intro k w
      rw [M.den_neg]
      exact fun k' => k fun u => variant3_two_valued h p u w k'
  den_con := by
    intro Γ ρ p q _
    constructor
    · intro k; exact ⟨fun w => ((M.den_con ρ p q w).1 (k w)).1,
        fun w => ((M.den_con ρ p q w).1 (k w)).2⟩
    · rintro ⟨k1, k2⟩ w; exact (M.den_con ρ p q w).2 ⟨k1 w, k2 w⟩
  den_bx := by
    intro Γ ρ p _
    constructor
    · intro k _ _ w
      obtain ⟨v, hv⟩ := serial h.ax2a h.ax3 h.ax4 w
      exact variant3_two_valued h p w v ((M.den_bx ρ p w).1 (k w) v hv)
    · intro k w; exact (M.den_bx ρ p w).2 fun v _ => k () trivial v
  den_all := by
    intro Γ ρ a φ _
    constructor
    · intro k x w; exact (M.den_all ρ a φ w).1 (k w) x
    · intro k w; exact (M.den_all ρ a φ w).2 fun x => k x w
  den_allE := by
    intro Γ ρ φ _
    constructor
    · intro k x _ w
      exact (M.den_allE ρ φ w).1 (k w) x
        (allExist h.ax3 (serial h.ax2a h.ax3 h.ax4) (variant3_A h) x w)
    · intro k w; exact (M.den_allE ρ φ w).2 fun x _ => k x trivial w
  den_eq := by
    intro Γ ρ a x y _
    obtain ⟨w₀⟩ := M.neW
    constructor
    · intro k; exact (M.den_eq ρ a x y w₀).1 (k w₀)
    · intro k w; exact (M.den_eq ρ a x y w).2 k
  den_pos := M.den_pos

/-- **No separation by worlds.**  Every `L`-general model of variant 3 satisfies exactly the same
sentences of `L` as a one-world `L`-general model with the same carriers and denotations. -/
theorem variant3_oneWorld (h : Variant3 M) :
    Nonempty (Unique (oneWorld M h).W) ∧ ∀ φ : Sen, M.Models φ ↔ (oneWorld M h).Models φ :=
  ⟨⟨(inferInstance : Unique Unit)⟩, fun _ => ⟨fun k _ w => k w, fun k w => k () w⟩⟩

end LModel

/-! ## Standard models: the embedding proves the choice sentence -/

/-- Full (standard) domains over worlds `W` and individuals `D`. -/
def SDom (W D : Type) : Ty → Type
  | .e => D
  | .s => W → Prop
  | .arr a b => SDom W D a → SDom W D b

/-- The denotation in the full model: this is the shallow embedding. -/
def sden {W D : Type} (r : W → W → Prop) (ex : D → W → Prop) (P : (D → W → Prop) → W → Prop) :
    ∀ {Γ a}, Tm Γ a → Env (SDom W D) Γ → SDom W D a
  | _, _, .var v, ρ => ρ _ v
  | _, _, .app t u, ρ => (sden r ex P t ρ : SDom W D _ → SDom W D _) (sden r ex P u ρ)
  | _, _, .lam t, ρ => fun x => sden r ex P t (Env.cons x ρ)
  | _, _, .neg, _ => fun (p : W → Prop) w => ¬ p w
  | _, _, .con, _ => fun (p q : W → Prop) w => p w ∧ q w
  | _, _, .bx, _ => fun (p : W → Prop) w => ∀ v, r w v → p v
  | _, _, .all _, _ => fun φ w => ∀ x, (φ x : W → Prop) w
  | _, _, .allE, _ => fun (φ : D → W → Prop) w => ∀ x, ex x w → φ x w
  | _, _, .eq _, _ => fun x y _ => x = y
  | _, _, .pos, _ => P

/-- The standard model on `(W, r, D, ex, P)`. -/
def standard (W D : Type) [hW : Nonempty W] [hD : Nonempty D] (r : W → W → Prop)
    (ex : D → W → Prop) (P : (D → W → Prop) → W → Prop) : LModel where
  W := W
  r := r
  dom := SDom W D
  ex := ex
  hold := fun p w => p w
  ap := fun f x => f x
  hold_ext := fun _ _ h => funext fun w => propext (h w)
  ap_ext := fun _ _ h => funext h
  neW := hW
  neD := hD
  posI := P
  den := sden r ex P
  den_var := fun _ _ => rfl
  den_app := fun _ _ _ => rfl
  den_lam := fun _ _ _ => rfl
  den_neg := fun _ _ _ => Iff.rfl
  den_con := fun _ _ _ _ => Iff.rfl
  den_bx := fun _ _ _ => Iff.rfl
  den_all := fun _ _ _ _ => Iff.rfl
  den_allE := fun _ _ _ => Iff.rfl
  den_eq := fun _ _ _ _ _ => Iff.rfl
  den_pos := fun _ => rfl

open LModel in
lemma models_choice (M : LModel) : M.Models Choice ↔ ∀ w, ∃ R : M.dom ((e ⇒ s) ⇒ e ⇒ s),
    ∀ X : M.dom (e ⇒ s), (∃ x, M.att X x w) →
      ∃ x, M.att X x w ∧ M.hold (M.ap (M.ap R X) x) w ∧
        ∀ y, M.hold (M.ap (M.ap R X) y) w → y = x := by
  simp only [Models, Choice, hold_Ex, hold_All, hold_Imp, hold_And, hold_Eq, den_app, den_var,
    Env.cons_z, Env.cons_s, att]

/-- **The embedding proves the choice sentence** (with the choice principle of the host logic, and
from no axiom of the argument): it holds at every world of every standard model. -/
theorem standard_choice (W D : Type) [Nonempty W] [Nonempty D] (r : W → W → Prop)
    (ex : D → W → Prop) (P : (D → W → Prop) → W → Prop) :
    (standard W D r ex P).Models Choice := by
  classical
  rw [models_choice]
  intro w
  -- the witness is a choice term and no nominal: `λX x u. x = ε y. X y u`
  refine ⟨fun (X : D → W → Prop) (x : D) (u : W) => ∃ h : ∃ y, X y u, x = h.choose, ?_⟩
  intro X hX
  have hX' : ∃ y : D, (X : D → W → Prop) y w := hX
  exact ⟨hX'.choose, hX'.choose_spec, ⟨hX', rfl⟩, fun y hy => by
    obtain ⟨_, h⟩ := hy; exact h⟩

/-! ## A Fraenkel–Mostowski model of variant 3 refuting the choice sentence -/

abbrev Pm := Equiv.Perm ℕ

/-- `g` fixes every element of the finite set `S`. -/
def Fixes (S : Finset ℕ) (g : Pm) : Prop := ∀ n ∈ S, g n = n

lemma Fixes.inv {S g} (h : Fixes S g) : Fixes S g⁻¹ := fun n hn => by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (h n hn).symm

/-- A nominal set: a `Perm ℕ`-set all of whose elements are finitely supported. -/
structure Nom where
  X : Type
  act : Pm → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  fs : ∀ x, ∃ S : Finset ℕ, ∀ g, Fixes S g → act g x = x

namespace Nom

lemma act_inv (A : Nom) (g : Pm) (x : A.X) : A.act g (A.act g⁻¹ x) = x := by
  rw [← A.act_mul, mul_inv_cancel, A.act_one]
lemma inv_act (A : Nom) (g : Pm) (x : A.X) : A.act g⁻¹ (A.act g x) = x := by
  rw [← A.act_mul, inv_mul_cancel, A.act_one]

/-- individuals -/
def ind : Nom where
  X := ℕ
  act g n := g n
  act_one _ := rfl
  act_mul _ _ _ := rfl
  fs n := ⟨{n}, fun _ h => h n (Finset.mem_singleton_self n)⟩

/-- truth values -/
def prop : Nom where
  X := Prop
  act _ p := p
  act_one _ := rfl
  act_mul _ _ _ := rfl
  fs _ := ⟨∅, fun _ _ => rfl⟩

/-- conjugation action on functions -/
def conj (A B : Nom) (g : Pm) (f : A.X → B.X) : A.X → B.X := fun x => B.act g (f (A.act g⁻¹ x))

/-- finitely supported functions -/
def arr (A B : Nom) : Nom where
  X := {f : A.X → B.X // ∃ S : Finset ℕ, ∀ g, Fixes S g → conj A B g f = f}
  act g f := ⟨conj A B g f.1, by
    obtain ⟨S, hS⟩ := f.2
    refine ⟨S.image g, fun h hh => ?_⟩
    have hfix : Fixes S (g⁻¹ * h * g) := by
      intro n hn
      have := hh (g n) (Finset.mem_image_of_mem g hn)
      simp [Equiv.Perm.mul_apply, this]
    have key := hS _ hfix
    funext x
    have e := congrFun key (A.act g⁻¹ x)
    simp only [conj] at e ⊢
    have e2 : A.act (g⁻¹ * h * g)⁻¹ (A.act g⁻¹ x) = A.act g⁻¹ (A.act h⁻¹ x) := by
      rw [← A.act_mul, ← A.act_mul]; congr 1; group
    rw [e2] at e
    rw [← e, ← B.act_mul, ← B.act_mul]
    congr 1; group⟩
  act_one f := Subtype.ext (funext fun x => by simp [conj, A.act_one, B.act_one])
  act_mul g h f := Subtype.ext (funext fun x => by
    simp [conj, A.act_mul, B.act_mul])
  fs f := by
    obtain ⟨S, hS⟩ := f.2
    exact ⟨S, fun g hg => Subtype.ext (hS g hg)⟩

end Nom

/-- The hereditarily finitely supported type hierarchy. -/
def NT : Ty → Nom
  | .e => .ind
  | .s => .prop
  | .arr a b => .arr (NT a) (NT b)

/-- domains of the Fraenkel–Mostowski model -/
abbrev FD (a : Ty) : Type := (NT a).X

/-- action on environments -/
def eact {Γ} (g : Pm) (ρ : Env FD Γ) : Env FD Γ := fun a v => (NT a).act g (ρ a v)

lemma eact_cons {Γ a} (g : Pm) (x : FD a) (ρ : Env FD Γ) :
    eact g (Env.cons x ρ) = Env.cons ((NT a).act g x) (eact g ρ) := by
  funext b v; cases v <;> rfl

lemma env_fs : ∀ {Γ} (ρ : Env FD Γ), ∃ S : Finset ℕ, ∀ g, Fixes S g → eact g ρ = ρ
  | [], ρ => ⟨∅, fun g _ => by funext a v; cases v⟩
  | c :: Γ, ρ => by
    obtain ⟨S, hS⟩ := env_fs (Γ := Γ) (fun a v => ρ a (.s v))
    obtain ⟨T, hT⟩ := (NT c).fs (ρ c .z)
    refine ⟨S ∪ T, fun g hg => ?_⟩
    funext a v
    cases v with
    | z => exact hT g fun n hn => hg n (Finset.mem_union_right _ hn)
    | s v =>
      exact congrFun (congrFun (hS g fun n hn => hg n (Finset.mem_union_left _ hn)) a) v

/-- application -/
def fap {a b} (f : FD (a ⇒ b)) (x : FD a) : FD b := f.1 x

lemma fap_act {a b} (g : Pm) (f : FD (a ⇒ b)) (x : FD a) :
    fap ((NT (a ⇒ b)).act g f) ((NT a).act g x) = (NT b).act g (fap f x) := by
  show (NT b).act g (f.1 ((NT a).act g⁻¹ ((NT a).act g x))) = _
  rw [Nom.inv_act]; rfl

/-- A function that commutes with all permutations fixing `S` is finitely supported. -/
def mk {a b} (f : FD a → FD b) (S : Finset ℕ)
    (h : ∀ g, Fixes S g → ∀ x, f ((NT a).act g x) = (NT b).act g (f x)) : FD (a ⇒ b) :=
  ⟨f, S, fun g hg => funext fun x => by
    show (NT b).act g (f ((NT a).act g⁻¹ x)) = f x
    rw [← h g hg, Nom.act_inv]⟩

@[simp] lemma fap_mk {a b} (f : FD a → FD b) (S) (h) (x) : fap (mk f S h) x = f x := rfl

lemma fext {a b} {f g : FD (a ⇒ b)} (h : ∀ x, fap f x = fap g x) : f = g :=
  Subtype.ext (funext h)

/-- An element of a function type fixed by `g`, from equivariance of its application. -/
lemma act_eq {a b} {g : Pm} {f : FD (a ⇒ b)}
    (h : ∀ x, fap f ((NT a).act g x) = (NT b).act g (fap f x)) : (NT (a ⇒ b)).act g f = f := by
  refine fext fun x => ?_
  have := fap_act g f ((NT a).act g⁻¹ x)
  rw [Nom.act_inv] at this
  rw [this, ← h, Nom.act_inv]

/-- Equivariance of `fap` read at `σ`. -/
lemma fap_prop_act {a} (g : Pm) (φ : FD (a ⇒ s)) (x : FD a) :
    fap ((NT (a ⇒ s)).act g φ) x = fap φ ((NT a).act g⁻¹ x) := rfl

/-- propositions as truth values -/
def tv (p : FD s) : Prop := p
/-- a truth value as a proposition -/
def pr (p : Prop) : FD s := p

lemma tv_pr (p : Prop) : tv (pr p) ↔ p := Iff.rfl
lemma tv_ext {p q : FD s} (h : tv p ↔ tv q) : p = q := propext h
lemma act_s (g : Pm) (p : FD s) : (NT s).act g p = p := rfl

/-- A predicate invariant under the permutations fixing `S`. -/
def mkP {a} (f : FD a → Prop) (S : Finset ℕ)
    (h : ∀ g, Fixes S g → ∀ x, f ((NT a).act g x) ↔ f x) : FD (a ⇒ s) :=
  mk (fun x => pr (f x)) S fun g hg x => tv_ext (h g hg x)

@[simp] lemma tv_mkP {a} (f : FD a → Prop) (S) (h) (x) : tv (fap (mkP f S h) x) ↔ f x := Iff.rfl

lemma act_eqP {a} {g : Pm} {f : FD (a ⇒ s)}
    (h : ∀ x, tv (fap f ((NT a).act g x)) ↔ tv (fap f x)) : (NT (a ⇒ s)).act g f = f :=
  act_eq fun x => tv_ext (h x)

def Neg : FD (s ⇒ s) := mkP (a := s) (fun p => ¬ tv p) ∅ fun _ _ _ => Iff.rfl
def Bx : FD (s ⇒ s) := mkP (a := s) (fun p => tv p) ∅ fun _ _ _ => Iff.rfl

def ConR (p : FD s) : FD (s ⇒ s) := mkP (a := s) (fun q => tv p ∧ tv q) ∅ fun _ _ _ => Iff.rfl

lemma ConR_act (g : Pm) (p : FD s) : (NT (s ⇒ s)).act g (ConR p) = ConR p :=
  act_eqP fun _ => Iff.rfl

def Con : FD (s ⇒ s ⇒ s) := mk (a := s) (b := s ⇒ s) ConR ∅ fun g _ p => (ConR_act g p).symm

lemma all_act {a} (g : Pm) (φ : FD (a ⇒ s)) :
    (∀ x, tv (fap ((NT (a ⇒ s)).act g φ) x)) ↔ ∀ x, tv (fap φ x) := by
  constructor
  · intro h x
    have := h ((NT a).act g x)
    rw [fap_prop_act, Nom.inv_act] at this
    exact this
  · intro h x; rw [fap_prop_act]; exact h _

def AllI (a : Ty) : FD ((a ⇒ s) ⇒ s) :=
  mkP (a := a ⇒ s) (fun φ => ∀ x, tv (fap φ x)) ∅ fun g _ φ => all_act g φ

lemma eq_act {a} (g : Pm) (x y : FD a) : (NT a).act g x = (NT a).act g y ↔ x = y := by
  constructor
  · intro h
    have := congrArg ((NT a).act g⁻¹) h
    rwa [Nom.inv_act, Nom.inv_act] at this
  · rintro rfl; rfl

noncomputable def EqR {a} (x : FD a) : FD (a ⇒ s) :=
  mkP (a := a) (fun y => x = y) ((NT a).fs x).choose fun g hg y => by
    have hx := ((NT a).fs x).choose_spec g hg
    conv_lhs => rw [← hx]
    exact eq_act g x y

lemma tv_EqR {a} (x y : FD a) : tv (fap (EqR x) y) ↔ x = y := Iff.rfl

lemma EqR_act {a} (g : Pm) (x : FD a) :
    (NT (a ⇒ s)).act g (EqR x) = EqR ((NT a).act g x) := by
  refine fext fun y => tv_ext ?_
  rw [fap_prop_act, tv_EqR, tv_EqR, ← eq_act g x, Nom.act_inv]

noncomputable def EqI (a : Ty) : FD (a ⇒ a ⇒ s) :=
  mk (a := a) (b := a ⇒ s) EqR ∅ fun g _ x => (EqR_act g x).symm

/-- the individual `0` -/
def z0 : FD e := (0 : ℕ)

lemma Con_act (g : Pm) : (NT (s ⇒ s ⇒ s)).act g Con = Con :=
  act_eq (a := s) (b := s ⇒ s) (f := Con) fun p => (ConR_act g p).symm

lemma AllI_act (g : Pm) (a : Ty) : (NT ((a ⇒ s) ⇒ s)).act g (AllI a) = AllI a :=
  act_eqP (f := AllI a) fun φ => all_act g φ

lemma EqI_act (g : Pm) (a : Ty) : (NT (a ⇒ a ⇒ s)).act g (EqI a) = EqI a :=
  act_eq (a := a) (b := a ⇒ s) (f := EqI a) fun x => (EqR_act g x).symm

lemma Neg_act (g : Pm) : (NT (s ⇒ s)).act g Neg = Neg := act_eqP (f := Neg) fun _ => Iff.rfl
lemma Bx_act (g : Pm) : (NT (s ⇒ s)).act g Bx = Bx := act_eqP (f := Bx) fun _ => Iff.rfl

lemma z0_act {g : Pm} (h : g 0 = 0) : (NT e).act g z0 = z0 := h

lemma inv_zero {g : Pm} (h : g 0 = 0) : g⁻¹ 0 = 0 := by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact h.symm

lemma pos_act {g : Pm} (h : g 0 = 0) (ψ : FD (e ⇒ s)) :
    tv (fap ((NT (e ⇒ s)).act g ψ) z0) ↔ tv (fap ψ z0) := by
  rw [fap_prop_act, z0_act (inv_zero h)]

/-- positivity: "had by the individual `0`" -/
def PosI : FD ((e ⇒ s) ⇒ s) :=
  mkP (a := e ⇒ s) (fun ψ => tv (fap ψ z0)) {0} fun _ hg ψ =>
    pos_act (hg 0 (Finset.mem_singleton_self 0)) ψ

lemma PosI_act {g : Pm} (h : g 0 = 0) : (NT ((e ⇒ s) ⇒ s)).act g PosI = PosI :=
  act_eqP (f := PosI) fun ψ => pos_act h ψ

/-- The value of an abstraction. -/
noncomputable def lamV {Γ a b} (f : Env FD (a :: Γ) → FD b)
    (hf : ∀ g : Pm, g 0 = 0 → ∀ ρ, f (eact g ρ) = (NT b).act g (f ρ)) (ρ : Env FD Γ) :
    FD (a ⇒ b) :=
  mk (fun x => f (Env.cons x ρ)) (insert 0 (env_fs ρ).choose) fun g hg x => by
    have h0 : g 0 = 0 := hg 0 (Finset.mem_insert_self _ _)
    have hρ := (env_fs ρ).choose_spec g fun n hn => hg n (Finset.mem_insert_of_mem hn)
    rw [← hf g h0, eact_cons, hρ]

lemma fap_lamV {Γ a b} (f : Env FD (a :: Γ) → FD b) (hf) (ρ : Env FD Γ) (x : FD a) :
    fap (lamV f hf ρ) x = f (Env.cons x ρ) := rfl

lemma lamV_act {Γ a b} (f : Env FD (a :: Γ) → FD b) (hf) (ρ : Env FD Γ) {g : Pm} (hg : g 0 = 0) :
    lamV f hf (eact g ρ) = (NT (a ⇒ b)).act g (lamV f hf ρ) := by
  refine fext fun x => ?_
  have h := fap_act g (lamV f hf ρ) ((NT a).act g⁻¹ x)
  rw [Nom.act_inv] at h
  rw [h, fap_lamV, fap_lamV, ← hf g hg, eact_cons, Nom.act_inv]

/-- The denotation in the Fraenkel–Mostowski model, with its equivariance under the permutations
fixing `0`. -/
noncomputable def fden : ∀ {Γ a}, Tm Γ a →
    {f : Env FD Γ → FD a // ∀ g : Pm, g 0 = 0 → ∀ ρ, f (eact g ρ) = (NT a).act g (f ρ)}
  | _, _, .var v => ⟨fun ρ => ρ _ v, fun _ _ _ => rfl⟩
  | _, _, .app t u => ⟨fun ρ => fap ((fden t).1 ρ) ((fden u).1 ρ), fun g hg ρ => by
      beta_reduce
      rw [(fden t).2 g hg, (fden u).2 g hg, fap_act]⟩
  | _, _, .lam t => ⟨fun ρ => lamV (fden t).1 (fden t).2 ρ, fun _ hg ρ => lamV_act _ _ ρ hg⟩
  | _, _, .neg => ⟨fun _ => Neg, fun g _ _ => (Neg_act g).symm⟩
  | _, _, .con => ⟨fun _ => Con, fun g _ _ => (Con_act g).symm⟩
  | _, _, .bx => ⟨fun _ => Bx, fun g _ _ => (Bx_act g).symm⟩
  | _, _, .all a => ⟨fun _ => AllI a, fun g _ _ => (AllI_act g a).symm⟩
  | _, _, .allE => ⟨fun _ => AllI e, fun g _ _ => (AllI_act g e).symm⟩
  | _, _, .eq a => ⟨fun _ => EqI a, fun g _ _ => (EqI_act g a).symm⟩
  | _, _, .pos => ⟨fun _ => PosI, fun _ hg _ => (PosI_act hg).symm⟩

/-- **The Fraenkel–Mostowski model**: one world, the individuals `ℕ`, hereditarily finitely supported
objects at every type, positive = had by `0`. -/
noncomputable def FM : LModel where
  W := Unit
  r := fun _ _ => True
  dom := FD
  ex := fun _ _ => True
  hold := fun p _ => tv p
  ap := fap
  hold_ext := fun _ _ h => tv_ext (h ())
  ap_ext := fun _ _ h => fext h
  neW := ⟨()⟩
  neD := ⟨z0⟩
  posI := PosI
  den := fun t ρ => (fden t).1 ρ
  den_var := fun v ρ => by rw [fden]
  den_app := fun t u ρ => by rw [fden]
  den_lam := fun t ρ x => by rw [fden]; rfl
  den_neg := fun ρ p w => by rw [fden]; exact Iff.rfl
  den_con := fun ρ p q w => by rw [fden]; exact Iff.rfl
  den_bx := fun ρ p w => by rw [fden]; exact ⟨fun h _ _ => h, fun h => h () trivial⟩
  den_all := fun ρ a φ w => by rw [fden]; exact Iff.rfl
  den_allE := fun ρ φ w => by rw [fden]; exact ⟨fun h x _ => h x, fun h x => h x trivial⟩
  den_eq := fun ρ a x y w => by rw [fden]; exact Iff.rfl
  den_pos := fun ρ => by rw [fden]

open LModel

/-- the God-like individual of `FM` -/
noncomputable def zF : FM.dom e := z0

lemma FM_Po (φ : FM.dom (e ⇒ s)) (w : FM.W) : FM.Po φ w ↔ FM.att φ zF w := Iff.rfl

/-- `{0}` is finitely supported. -/
lemma FM_sing : ∃ t : FM.dom (e ⇒ s), ∀ (x : FM.dom e) w, FM.att t x w ↔ x = zF :=
  ⟨FM.den (lam (Tm.Eq v0 v1)) (Env.cons zF Env.nil), fun x w => by simp [att]⟩

lemma FM_God (x : FM.dom e) (w : FM.W) : FM.God x w ↔ x = zF := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := FM_sing
    exact (ht x w).1 (h t ((FM_Po t w).2 ((ht zF w).2 rfl)))
  · rintro rfl φ hφ
    exact (FM_Po φ w).1 hφ

/-- The Fraenkel–Mostowski model is a model of all axioms of variant 3. -/
theorem FM_variant3 : Variant3 FM where
  ax1 := models_1.2 fun w φ ψ h1 h2 => by
    rw [FM_Po] at *
    simpa [att] using ⟨h1, h2⟩
  ax2a := models_2a.2 fun w φ => by
    rw [FM_Po, FM_Po, att_cmp_val, not_not]
  ax2b := models_2b.2 fun w φ h v _ => h
  ax3 := models_3.2 fun w => by
    rw [FM_Po, att_NE_val]
    intro φ hφ v hv
    obtain ⟨top, htop⟩ := FM.ex_top
    obtain ⟨⟨y, u, hy⟩, _⟩ := hφ top (htop _ _) v hv
    exact ⟨y, trivial, hy⟩
  ax4 := models_4.2 fun w φ ψ h1 h2 => by
    rw [FM_Po] at *
    exact (h2 w trivial).2 zF trivial h1
  ax1gen := models_gen.2 fun w Φ φ h1 h2 => by
    rw [FM_Po]
    exact (h2 w trivial zF trivial).2 fun ψ hψ => (FM_Po ψ w).1 (h1 ψ hψ)

/-- The axioms of variant 3′ with the combination are satisfiable, so `variant3plain_boxTwo` is not
vacuous (`FM` is a model). -/
theorem FM_variant3plain_boxTwo : FM.Models Ax2a ∧ FM.Models Ax2b ∧ FM.Models Ax3 ∧
    FM.Models Ax4' ∧ FM.Models Ax1GenBoxTwo :=
  ⟨FM_variant3.ax2a, FM_variant3.ax2b, FM_variant3.ax3,
    models_4'.2 fun w φ ψ h1 h2 => by
      rw [FM_Po] at *
      exact h2 w trivial zF trivial h1,
    models_boxtwo.2 fun w Φ φ _ h1 _ h2 => models_gen.1 FM_variant3.ax1gen w Φ φ h1 h2⟩

/-- The choice sentence fails in the Fraenkel–Mostowski model. -/
theorem FM_not_choice (w : FM.W) : ¬ FM.hold (FM.den Choice Env.nil) w := by
  intro h
  have h' : FM.Models Choice := fun w' => by cases w; cases w'; exact h
  obtain ⟨R, hR⟩ := (models_choice FM).1 h' w
  obtain ⟨S, hS⟩ := R.2
  -- two fresh individuals
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a S)
  have hab : a ≠ b := fun h => hb (h ▸ Finset.mem_insert_self _ _)
  have hbS : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
  set g : Pm := Equiv.swap a b with hg
  have hgS : Fixes S g := fun n hn =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hn)) (fun h => hbS (h ▸ hn))
  have hRg : (NT ((e ⇒ s) ⇒ e ⇒ s)).act g R = R := Subtype.ext (hS g hgS)
  -- the pair `{a, b}`
  let X : FD (e ⇒ s) := mkP (a := e) (fun x : FD e => x = (a : ℕ) ∨ x = (b : ℕ)) {a, b}
    fun k hk x => by
      have ka : k a = a := hk a (by simp)
      have kb : k b = b := hk b (by simp)
      show (k x = a ∨ k x = b) ↔ (x = a ∨ x = b)
      constructor
      · rintro (h | h)
        · exact Or.inl (k.injective (h.trans ka.symm))
        · exact Or.inr (k.injective (h.trans kb.symm))
      · rintro (h | h)
        · left; rw [h]; exact ka
        · right; rw [h]; exact kb
  have hXg : (NT (e ⇒ s)).act g X = X := by
    refine act_eqP fun x => ?_
    show (g x = a ∨ g x = b) ↔ (x = a ∨ x = b)
    have ga : g a = b := Equiv.swap_apply_left a b
    have gb : g b = a := Equiv.swap_apply_right a b
    constructor
    · rintro (h | h)
      · exact Or.inr (g.injective (h.trans gb.symm))
      · exact Or.inl (g.injective (h.trans ga.symm))
    · rintro (h | h)
      · right; rw [h]; exact ga
      · left; rw [h]; exact gb
  obtain ⟨x, hx, hRx, huniq⟩ := hR X ⟨(a : ℕ), Or.inl rfl⟩
  have e1 : fap (fap R X) ((NT e).act g x) = (NT s).act g (fap (fap R X) x) := by
    have h1 := fap_act g (fap R X) x
    have h2 := fap_act g R X
    rw [hRg, hXg] at h2
    rw [← h2] at h1
    exact h1
  have hgx : (NT e).act g x = x := huniq _ (by
    show tv (fap (fap R X) ((NT e).act g x))
    rw [e1]; exact hRx)
  have hx' : x = (a : ℕ) ∨ x = (b : ℕ) := hx
  have hgx' : g x = x := hgx
  rcases hx' with h | h
  · rw [h] at hgx'
    exact hab ((hgx'.symm.trans (Equiv.swap_apply_left a b)))
  · rw [h] at hgx'
    exact hab ((hgx'.symm.trans (Equiv.swap_apply_right a b)).symm)

/-- **A separating model for variant 3 exists.**  `FM` is an `L`-general model of all axioms of
variant 3, and the sentence `Choice` of `L`, which holds in every standard model (the embedding
proves it, with the choice principle of its host logic), fails in it at every world. -/
theorem variant3_separating_model :
    ∃ M : LModel, Variant3 M ∧ (∀ w, ¬ M.hold (M.den Choice Env.nil) w) ∧
      ∀ (W D : Type) [Nonempty W] [Nonempty D] (r : W → W → Prop) (ex : D → W → Prop)
        (P : (D → W → Prop) → W → Prop), (standard W D r ex P).Models Choice :=
  ⟨FM, FM_variant3, FM_not_choice, fun W D _ _ r ex P => standard_choice W D r ex P⟩

end PWN
