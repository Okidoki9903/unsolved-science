/-
  RTA Open Problem #49 (Miki Hermann, December 1991):
  "Can completion always be made terminating when limiting the depth of
   occurrences of critical pairs?"

  Complete formal resolution in standalone pure Lean 4 (v4.36.0, Init-only):
  1. Body of Problem #49 (NEGATIVE):
     The 2-equation monadic system E₁ = { a(b(x)) = b(a(x)), c(a(x)) = d(x) }
     with reduction ordering ord₁ diverges under unbounded Dershowitz-Jouannaud
     completion (generating c(b^k(a(x))) -> d(b^k(x)) for all k : Nat), yet
     for EVERY finite overlap-depth bound n : Nat, depth-n-bounded completion
     terminates at an interreduced terminal state whose only remaining critical
     pair lies at overlap depth n + 1 > n.
  2. Abstract of Problem #49 (NEGATIVE):
     The 1-equation monadic system E₂ = { a(b(a(x))) = b(a(x)) } with reduction
     ordering ord₂ diverges under unbounded completion AND remains divergent
     under depth-n-bounded completion for EVERY n >= 2, since every new rule
     a(b^(k+1)(a(x))) -> b^(k+1)(a(x)) is produced by an overlap at fixed depth 2.
-/

namespace RTA49

/-! ### Section 1: General First-Order Terms, Positions, Depth, Substitutions -/

inductive Term (F : Type) : Type where
  | var : Nat → Term F
  | app : F → List (Term F) → Term F

abbrev Pos := List Nat

def Pos.depth (p : Pos) : Nat := p.length

def isNonVar {F : Type} : Term F → Prop
  | .var _ => False
  | .app _ _ => True

def applySubst {F : Type} (σ : Nat → Term F) : Term F → Term F
  | .var v => σ v
  | .app f args => .app f (applySubstList σ args)
where
  applySubstList (σ : Nat → Term F) : List (Term F) → List (Term F)
    | [] => []
    | t :: ts => applySubst σ t :: applySubstList σ ts

@[simp] theorem applySubst_var {F : Type} (σ : Nat → Term F) (v : Nat) :
    applySubst σ (.var v) = σ v := rfl

@[simp] theorem applySubst_app {F : Type} (σ : Nat → Term F) (f : F) (args : List (Term F)) :
    applySubst σ (.app f args) = .app f (args.map (applySubst σ)) := by
  simp only [applySubst]
  congr 1
  induction args with
  | nil => rfl
  | cons t ts ih => simp [applySubst.applySubstList, ih]

theorem applySubst_app1 {F : Type} (σ : Nat → Term F) (f : F) (t : Term F) :
    applySubst σ (.app f [t]) = .app f [applySubst σ t] := by
  simp [applySubst_app]

def renameTerm {F : Type} (shift : Nat) (t : Term F) : Term F :=
  applySubst (fun v => .var (v + shift)) t

def subtermAt {F : Type} : Term F → Pos → Option (Term F)
  | t, [] => some t
  | .var _, _ :: _ => none
  | .app _ args, i :: p => subtermAtList args i p
where
  subtermAtList : List (Term F) → Nat → Pos → Option (Term F)
    | [], _, _ => none
    | t :: _, 0, p => subtermAt t p
    | _ :: ts, i + 1, p => subtermAtList ts i p

def replaceAt {F : Type} : Term F → Pos → Term F → Option (Term F)
  | _, [], rep => some rep
  | .var _, _ :: _, _ => none
  | .app f args, i :: p, rep =>
      match replaceAtList args i p rep with
      | some args' => some (.app f args')
      | none => none
where
  replaceAtList : List (Term F) → Nat → Pos → Term F → Option (List (Term F))
    | [], _, _, _ => none
    | t :: ts, 0, p, rep =>
        match replaceAt t p rep with
        | some t' => some (t' :: ts)
        | none => none
    | t :: ts, i + 1, p, rep =>
        match replaceAtList ts i p rep with
        | some ts' => some (t :: ts')
        | none => none

/-! ### Section 2: Rewrite Rules, Rewriting, Interreducedness, Reduction Orderings -/

structure Rule (F : Type) where
  lhs : Term F
  rhs : Term F

def RewriteStep {F : Type} (R : List (Rule F)) (s t : Term F) : Prop :=
  ∃ ρ ∈ R, ∃ p : Pos, ∃ σ : Nat → Term F,
    subtermAt s p = some (applySubst σ ρ.lhs) ∧
    replaceAt s p (applySubst σ ρ.rhs) = some t

def IsNormalForm {F : Type} (R : List (Rule F)) (t : Term F) : Prop :=
  ∀ t', ¬ RewriteStep R t t'

def IsInterreduced {F : Type} (R : List (Rule F)) : Prop :=
  (∀ ρ ∈ R, IsNormalForm R ρ.rhs) ∧
  (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ' ≠ ρ → ∀ p σ, subtermAt ρ.lhs p ≠ some (applySubst σ ρ'.lhs))

structure ReductionOrdering (F : Type) where
  gt : Term F → Term F → Prop
  wf : WellFounded (fun a b => gt b a)
  trans : ∀ a b c, gt a b → gt b c → gt a c
  subst_closed : ∀ σ s t, gt s t → gt (applySubst σ s) (applySubst σ t)
  ctx_closed : ∀ s t p u v, gt u v → subtermAt s p = some u → replaceAt s p v = some t → gt s t

/-! ### Section 3: Unification, MGU, Overlaps, Critical Pairs, Depth Bound -/

def IsUnifier {F : Type} (σ : Nat → Term F) (s t : Term F) : Prop :=
  applySubst σ s = applySubst σ t

def IsMGU {F : Type} (σ : Nat → Term F) (s t : Term F) : Prop :=
  IsUnifier σ s t ∧
  ∀ τ : Nat → Term F, IsUnifier τ s t → ∃ ρ : Nat → Term F, ∀ v, applySubst ρ (σ v) = τ v

def maxVar {F : Type} : Term F → Nat
  | .var v => v + 1
  | .app _ args => maxVarList args
where
  maxVarList : List (Term F) → Nat
    | [] => 0
    | t :: ts => Nat.max (maxVar t) (maxVarList ts)

def IsOverlap {F : Type} (ρ₁ ρ₂ : Rule F) (p : Pos) (σ : Nat → Term F) (shift : Nat) : Prop :=
  shift ≥ maxVar ρ₁.lhs ∧
  ¬ (p = [] ∧ ρ₁ = ρ₂) ∧
  ∃ u : Term F,
    subtermAt ρ₁.lhs p = some u ∧
    isNonVar u ∧
    IsMGU σ u (renameTerm shift ρ₂.lhs)

def IsCriticalPairAt {F : Type} (ρ₁ ρ₂ : Rule F) (p : Pos) (cp₁ cp₂ : Term F) : Prop :=
  ∃ σ shift l',
    IsOverlap ρ₁ ρ₂ p σ shift ∧
    replaceAt ρ₁.lhs p (renameTerm shift ρ₂.rhs) = some l' ∧
    cp₁ = applySubst σ l' ∧
    cp₂ = applySubst σ ρ₁.rhs

def DepthAllowed (bound : Option Nat) (p : Pos) : Prop :=
  match bound with
  | none => True
  | some n => p.depth ≤ n

/-! ### Section 4: Standard Dershowitz-Jouannaud (1990) Completion System -/

structure KBState (F : Type) where
  E : List (Term F × Term F)
  R : List (Rule F)

inductive KBStep {F : Type} (ord : ReductionOrdering F) (bound : Option Nat) :
    KBState F → KBState F → Prop where
  | deduce {E R ρ₁ ρ₂ p cp₁ cp₂} :
      ρ₁ ∈ R → ρ₂ ∈ R →
      DepthAllowed bound p →
      IsCriticalPairAt ρ₁ ρ₂ p cp₁ cp₂ →
      KBStep ord bound ⟨E, R⟩ ⟨(cp₁, cp₂) :: E, R⟩
  | orient_lr {s t E R} :
      ord.gt s t →
      KBStep ord bound ⟨(s, t) :: E, R⟩ ⟨E, ⟨s, t⟩ :: R⟩
  | orient_rl {s t E R} :
      ord.gt t s →
      KBStep ord bound ⟨(s, t) :: E, R⟩ ⟨E, ⟨t, s⟩ :: R⟩
  | delete {s E R} :
      KBStep ord bound ⟨(s, s) :: E, R⟩ ⟨E, R⟩
  | simplify_l {s s' t E R} :
      RewriteStep R s s' →
      KBStep ord bound ⟨(s, t) :: E, R⟩ ⟨(s', t) :: E, R⟩
  | simplify_r {s t t' E R} :
      RewriteStep R t t' →
      KBStep ord bound ⟨(s, t) :: E, R⟩ ⟨(s, t') :: E, R⟩
  | compose {l r r' E R₁ R₂} :
      RewriteStep (R₁ ++ ⟨l, r⟩ :: R₂) r r' →
      KBStep ord bound ⟨E, R₁ ++ ⟨l, r⟩ :: R₂⟩ ⟨E, R₁ ++ ⟨l, r'⟩ :: R₂⟩
  | collapse {l l' r E R₁ R₂} :
      RewriteStep (R₁ ++ R₂) l l' →
      KBStep ord bound ⟨E, R₁ ++ ⟨l, r⟩ :: R₂⟩ ⟨(l', r) :: E, R₁ ++ R₂⟩

inductive KBStar {F : Type} (ord : ReductionOrdering F) (bound : Option Nat) :
    KBState F → KBState F → Prop where
  | refl (st : KBState F) : KBStar ord bound st st
  | tail {st₁ st₂ st₃} : KBStar ord bound st₁ st₂ → KBStep ord bound st₂ st₃ → KBStar ord bound st₁ st₃

def JoinableIn1 {F : Type} (R : List (Rule F)) (s t : Term F) : Prop :=
  s = t ∨ RewriteStep R s t ∨ RewriteStep R t s

/-- A completion state is depth-bounded terminal when:
    (1) no equations remain (so Orient/Delete/Simplify cannot fire),
    (2) R is interreduced (so Compose/Collapse cannot fire), and
    (3) every critical pair of R at depth allowed by `bound` is already joinable in R. -/
def IsTerminalState {F : Type} (bound : Option Nat) (st : KBState F) : Prop :=
  st.E = [] ∧
  IsInterreduced st.R ∧
  ∀ ρ₁ ∈ st.R, ∀ ρ₂ ∈ st.R, ∀ p cp₁ cp₂,
    DepthAllowed bound p →
    IsCriticalPairAt ρ₁ ρ₂ p cp₁ cp₂ →
    JoinableIn1 st.R cp₁ cp₂

/-! ### Section 5: Counterexample 1 (Negative Resolution of the Body of RTA #49) -/

inductive Sym1 where
  | a | b | c | d
  deriving DecidableEq, Repr

def u1 (f : Sym1) (t : Term Sym1) : Term Sym1 := .app f [t]

def bPow1 : Nat → Term Sym1 → Term Sym1
  | 0, t => t
  | k + 1, t => u1 .b (bPow1 k t)

def x0_1 : Term Sym1 := .var 0

def ruleB : Rule Sym1 := ⟨u1 .a (u1 .b x0_1), u1 .b (u1 .a x0_1)⟩
def ruleR (k : Nat) : Rule Sym1 := ⟨u1 .c (bPow1 k (u1 .a x0_1)), u1 .d (bPow1 k x0_1)⟩

def E1_init : List (Term Sym1 × Term Sym1) :=
  [(ruleB.lhs, ruleB.rhs), ((ruleR 0).lhs, (ruleR 0).rhs)]

def R1_list : Nat → List (Rule Sym1)
  | 0 => [ruleR 0, ruleB]
  | k + 1 => ruleR (k + 1) :: R1_list k

theorem mem_R1_list (m : Nat) (ρ : Rule Sym1) :
    ρ ∈ R1_list m ↔ ρ = ruleB ∨ ∃ k ≤ m, ρ = ruleR k := by
  induction m with
  | zero =>
      simp only [R1_list, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        cases h with
        | inl h => exact Or.inr ⟨0, Nat.le_refl 0, h⟩
        | inr h => exact Or.inl h
      · intro h
        cases h with
        | inl h => exact Or.inr h
        | inr h =>
            rcases h with ⟨k, hk, rfl⟩
            have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
            subst hk0
            exact Or.inl rfl
  | succ m ih =>
      simp only [R1_list, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h => exact Or.inr ⟨m + 1, Nat.le_refl _, h⟩
        | inr h =>
            cases h with
            | inl h => exact Or.inl h
            | inr h =>
                rcases h with ⟨k, hk, rfl⟩
                exact Or.inr ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · intro h
        cases h with
        | inl h => exact Or.inr (Or.inl h)
        | inr h =>
            rcases h with ⟨k, hk, rfl⟩
            cases Nat.eq_or_lt_of_le hk with
            | inl heq => exact Or.inl (by rw [heq])
            | inr hlt => exact Or.inr (Or.inr ⟨k, Nat.le_of_lt_succ hlt, rfl⟩)

theorem length_R1_list (m : Nat) : (R1_list m).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [R1_list, ih]

/-! #### Polynomial reduction ordering `ord₁` on `Term Sym1` -/

def evalTerm1 : Term Sym1 → (Nat → Nat) → Nat
  | .var v, ρ => ρ v
  | .app .a [t], ρ => 2 * evalTerm1 t ρ + 1
  | .app .b [t], ρ => evalTerm1 t ρ + 1
  | .app .c [t], ρ => 2 * evalTerm1 t ρ + 1
  | .app .d [t], ρ => evalTerm1 t ρ
  | .app _ args, ρ => evalList1 ρ args + 1
where
  evalList1 (ρ : Nat → Nat) : List (Term Sym1) → Nat
    | [] => 0
    | t :: ts => evalTerm1 t ρ + evalList1 ρ ts

theorem evalTerm1_subst (σ : Nat → Term Sym1) (t : Term Sym1) (ρ : Nat → Nat) :
    evalTerm1 (applySubst σ t) ρ = evalTerm1 t (fun v => evalTerm1 (σ v) ρ) := by
  match t with
  | .var v => rfl
  | .app .a [u] =>
      simp only [applySubst_app1, evalTerm1]
      rw [evalTerm1_subst σ u ρ]
  | .app .b [u] =>
      simp only [applySubst_app1, evalTerm1]
      rw [evalTerm1_subst σ u ρ]
  | .app .c [u] =>
      simp only [applySubst_app1, evalTerm1]
      rw [evalTerm1_subst σ u ρ]
  | .app .d [u] =>
      simp only [applySubst_app1, evalTerm1]
      rw [evalTerm1_subst σ u ρ]
  | .app f [] =>
      cases f <;> simp [applySubst_app, evalTerm1, evalTerm1.evalList1]
  | .app f (u₁ :: u₂ :: us) =>
      cases f <;>
      · simp only [applySubst_app, List.map_cons, evalTerm1, evalTerm1.evalList1]
        have h1 := evalTerm1_subst σ u₁ ρ
        have h2 := evalTerm1_subst σ u₂ ρ
        have h3 := evalList1_subst σ us ρ
        omega
where
  evalList1_subst (σ : Nat → Term Sym1) (ts : List (Term Sym1)) (ρ : Nat → Nat) :
      evalTerm1.evalList1 ρ (ts.map (applySubst σ)) =
      evalTerm1.evalList1 (fun v => evalTerm1 (σ v) ρ) ts := by
    match ts with
    | [] => rfl
    | w :: ws =>
        simp only [List.map_cons, evalTerm1.evalList1]
        rw [evalTerm1_subst σ w ρ, evalList1_subst σ ws ρ]

theorem replaceAtList_length {F : Type} (args args' : List (Term F)) (i : Nat) (p : Pos) (v : Term F)
    (h : replaceAt.replaceAtList args i p v = some args') : args'.length = args.length := by
  induction args generalizing args' i with
  | nil => simp [replaceAt.replaceAtList] at h
  | cons a as ih =>
      cases i with
      | zero =>
          simp only [replaceAt.replaceAtList] at h
          cases hr : replaceAt a p v with
          | none => rw [hr] at h; cases h
          | some a' =>
              rw [hr] at h
              simp only [Option.some.injEq] at h
              subst h; rfl
      | succ j =>
          simp only [replaceAt.replaceAtList] at h
          cases hr : replaceAt.replaceAtList as j p v with
          | none => rw [hr] at h; cases h
          | some as' =>
              rw [hr] at h
              simp only [Option.some.injEq] at h
              subst h
              simp [ih as' j hr]

theorem evalTerm1_ctx (s t : Term Sym1) (p : Pos) (u v : Term Sym1) (ρ : Nat → Nat)
    (hgt : evalTerm1 u ρ > evalTerm1 v ρ)
    (hsub : subtermAt s p = some u)
    (hrep : replaceAt s p v = some t) :
    evalTerm1 s ρ > evalTerm1 t ρ := by
  match s, p with
  | s, [] =>
      simp only [subtermAt, Option.some.injEq] at hsub
      simp only [replaceAt, Option.some.injEq] at hrep
      subst hsub; subst hrep; exact hgt
  | .var _, _ :: _ =>
      simp [subtermAt] at hsub
  | .app f args, i :: p' =>
      simp only [subtermAt] at hsub
      simp only [replaceAt] at hrep
      cases hrl : replaceAt.replaceAtList args i p' v with
      | none => rw [hrl] at hrep; cases hrep
      | some args' =>
          rw [hrl] at hrep
          simp only [Option.some.injEq] at hrep
          subst hrep
          have hlen := replaceAtList_length args args' i p' v hrl
          have hlist : evalTerm1.evalList1 ρ args > evalTerm1.evalList1 ρ args' :=
            evalList1_ctx args args' i p' u v ρ hgt hsub hrl
          match args, args' with
          | [], _ => simp [subtermAt.subtermAtList] at hsub
          | [a], [a'] =>
              have ha : evalTerm1 a ρ > evalTerm1 a' ρ := by
                simp only [evalTerm1.evalList1] at hlist; omega
              cases f <;> simp only [evalTerm1] <;> omega
          | a :: b :: bs, a' :: b' :: bs' =>
              cases f <;> simp only [evalTerm1] <;> omega
          | [_], [] => simp at hlen
          | [_], _ :: _ :: _ => simp at hlen
          | _ :: _ :: _, [] => simp at hlen
          | _ :: _ :: _, [_] => simp at hlen
where
  evalList1_ctx (args args' : List (Term Sym1)) (i : Nat) (p' : Pos) (u v : Term Sym1) (ρ : Nat → Nat)
      (hgt : evalTerm1 u ρ > evalTerm1 v ρ)
      (hsub : subtermAt.subtermAtList args i p' = some u)
      (hrl : replaceAt.replaceAtList args i p' v = some args') :
      evalTerm1.evalList1 ρ args > evalTerm1.evalList1 ρ args' := by
    match args, i with
    | [], _ => simp [subtermAt.subtermAtList] at hsub
    | a :: as, 0 =>
        simp only [subtermAt.subtermAtList] at hsub
        simp only [replaceAt.replaceAtList] at hrl
        cases hr : replaceAt a p' v with
        | none => rw [hr] at hrl; cases hrl
        | some a' =>
            rw [hr] at hrl
            simp only [Option.some.injEq] at hrl
            subst hrl
            have ha := evalTerm1_ctx a a' p' u v ρ hgt hsub hr
            simp only [evalTerm1.evalList1]; omega
    | a :: as, i' + 1 =>
        simp only [subtermAt.subtermAtList] at hsub
        simp only [replaceAt.replaceAtList] at hrl
        cases hr : replaceAt.replaceAtList as i' p' v with
        | none => rw [hr] at hrl; cases hrl
        | some as' =>
            rw [hr] at hrl
            simp only [Option.some.injEq] at hrl
            subst hrl
            have has := evalList1_ctx as as' i' p' u v ρ hgt hsub hr
            simp only [evalTerm1.evalList1]; omega

def gt1 (s t : Term Sym1) : Prop :=
  ∀ ρ : Nat → Nat, evalTerm1 s ρ > evalTerm1 t ρ

def ord1 : ReductionOrdering Sym1 where
  gt := gt1
  wf := Subrelation.wf (fun h => h (fun _ => 0))
          (InvImage.wf (fun t => evalTerm1 t (fun _ => 0)) Nat.lt_wfRel.wf)
  trans := fun _ _ _ h1 h2 ρ => Nat.lt_trans (h2 ρ) (h1 ρ)
  subst_closed := fun σ s t h ρ => by
    rw [evalTerm1_subst, evalTerm1_subst]
    exact h (fun v => evalTerm1 (σ v) ρ)
  ctx_closed := fun s t p u v h hsub hrep ρ =>
    evalTerm1_ctx s t p u v ρ (h ρ) hsub hrep

theorem evalTerm1_bPow1 (k : Nat) (t : Term Sym1) (ρ : Nat → Nat) :
    evalTerm1 (bPow1 k t) ρ = evalTerm1 t ρ + k := by
  induction k with
  | zero => simp [bPow1]
  | succ k ih =>
      simp only [bPow1, u1, evalTerm1, ih]
      omega

theorem gt1_ruleB : ord1.gt ruleB.lhs ruleB.rhs := by
  intro ρ
  simp only [ruleB, u1, x0_1, evalTerm1]
  omega

theorem gt1_ruleR (k : Nat) : ord1.gt (ruleR k).lhs (ruleR k).rhs := by
  intro ρ
  simp only [ruleR, u1, x0_1, evalTerm1, evalTerm1_bPow1]
  omega

/-! #### Exact structural lemmas on `bPow1`, `subtermAt`, `replaceAt`, `applySubst` -/

theorem applySubst_bPow1 (σ : Nat → Term Sym1) (k : Nat) (t : Term Sym1) :
    applySubst σ (bPow1 k t) = bPow1 k (applySubst σ t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bPow1, u1, ih]

theorem bPow1_succ_right (k : Nat) (t : Term Sym1) :
    bPow1 k (.app .b [t]) = bPow1 (k + 1) t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bPow1, u1, ih]

@[simp] theorem subtermAt_u1_zero {F : Type} (f : F) (t : Term F) (p : Pos) :
    subtermAt (.app f [t]) (0 :: p) = subtermAt t p := rfl

@[simp] theorem subtermAt_u1_succ {F : Type} (f : F) (t : Term F) (i : Nat) (p : Pos) :
    subtermAt (.app f [t]) ((i + 1) :: p) = none := rfl

@[simp] theorem replaceAt_u1_zero {F : Type} (f : F) (t rep : Term F) (p : Pos) :
    replaceAt (.app f [t]) (0 :: p) rep =
      match replaceAt t p rep with
      | some t' => some (.app f [t'])
      | none => none := by
  simp only [replaceAt, replaceAt.replaceAtList]
  cases replaceAt t p rep <;> rfl

theorem subtermAt_bPow1_rep (k : Nat) (t : Term Sym1) :
    subtermAt (bPow1 k t) (List.replicate k 0) = some t := by
  induction k with
  | zero => simp [bPow1, subtermAt]
  | succ k ih =>
      simp only [List.replicate_succ, bPow1, u1, subtermAt_u1_zero, ih]

theorem replaceAt_bPow1_rep (k : Nat) (t rep : Term Sym1) :
    replaceAt (bPow1 k t) (List.replicate k 0) rep = some (bPow1 k rep) := by
  induction k with
  | zero => simp [bPow1, replaceAt]
  | succ k ih =>
      simp only [List.replicate_succ, bPow1, u1, replaceAt_u1_zero, ih]

theorem subtermAt_bPow1_cases (k : Nat) (t u : Term Sym1) (p : Pos)
    (h : subtermAt (bPow1 k t) p = some u) :
    (∃ j < k, p = List.replicate j 0 ∧ u = bPow1 (k - j) t) ∨
    (∃ q : Pos, p = List.replicate k 0 ++ q ∧ subtermAt t q = some u) := by
  induction k generalizing p with
  | zero =>
      exact Or.inr ⟨p, by simp, h⟩
  | succ k ih =>
      cases p with
      | nil =>
          simp only [subtermAt, Option.some.injEq] at h
          subst h
          exact Or.inl ⟨0, Nat.zero_lt_succ k, rfl, by simp⟩
      | cons i p' =>
          cases i with
          | zero =>
              simp only [bPow1, u1, subtermAt_u1_zero] at h
              cases ih p' h with
              | inl h1 =>
                  rcases h1 with ⟨j, hj, rfl, rfl⟩
                  refine Or.inl ⟨j + 1, Nat.succ_lt_succ hj, by simp [List.replicate_succ], ?_⟩
                  simp [Nat.succ_sub_succ]
              | inr h2 =>
                  rcases h2 with ⟨q, rfl, hq⟩
                  exact Or.inr ⟨q, by simp [List.replicate_succ], hq⟩
          | succ i' =>
              simp [bPow1, u1] at h

theorem subtermAt_bPow1_x0_head (k : Nat) (p : Pos) (f : Sym1) (args : List (Term Sym1))
    (h : subtermAt (bPow1 k x0_1) p = some (.app f args)) : f = .b := by
  cases subtermAt_bPow1_cases k x0_1 (.app f args) p h with
  | inl h1 =>
      rcases h1 with ⟨j, hj, _, heq⟩
      cases hsub : k - j with
      | zero => omega
      | succ d =>
          rw [hsub] at heq
          simp only [bPow1, u1, Term.app.injEq] at heq
          exact heq.1
  | inr h2 =>
      rcases h2 with ⟨q, _, hq⟩
      cases q <;> simp [x0_1, subtermAt] at hq

/-! #### Interreducedness of `R1_list m` -/

theorem no_c_in_bPow1_a (k : Nat) (p : Pos) (args : List (Term Sym1)) :
    subtermAt (bPow1 k (u1 .a x0_1)) p ≠ some (.app .c args) := by
  intro h
  cases subtermAt_bPow1_cases k (u1 .a x0_1) (.app .c args) p h with
  | inl h1 =>
      rcases h1 with ⟨j, hj, _, heq⟩
      cases hsub : k - j with
      | zero => omega
      | succ d =>
          rw [hsub] at heq
          simp [bPow1, u1] at heq
  | inr h2 =>
      rcases h2 with ⟨q, _, hq⟩
      cases q with
      | nil => simp [u1, subtermAt] at hq
      | cons i q' =>
          cases i with
          | zero =>
              simp only [u1, subtermAt_u1_zero] at hq
              cases q' <;> simp [x0_1, subtermAt] at hq
          | succ _ =>
              simp [u1] at hq

theorem no_ab_in_bPow1_a (k : Nat) (p : Pos) (σ : Nat → Term Sym1) :
    subtermAt (bPow1 k (u1 .a x0_1)) p ≠ some (applySubst σ ruleB.lhs) := by
  intro h
  simp only [ruleB, u1, x0_1, applySubst_app1, applySubst_var] at h
  cases subtermAt_bPow1_cases k (u1 .a x0_1) (.app .a [.app .b [σ 0]]) p h with
  | inl h1 =>
      rcases h1 with ⟨j, hj, _, heq⟩
      cases hsub : k - j with
      | zero => omega
      | succ d =>
          rw [hsub] at heq
          simp [bPow1, u1] at heq
  | inr h2 =>
      rcases h2 with ⟨q, _, hq⟩
      cases q with
      | nil =>
          simp [u1, x0_1, subtermAt] at hq
      | cons i q' =>
          cases i with
          | zero =>
              simp only [u1, subtermAt_u1_zero] at hq
              cases q' <;> simp [x0_1, subtermAt] at hq
          | succ _ =>
              simp [u1] at hq

theorem bPow1_a_unify_eq {j k : Nat} {t₁ t₂ : Term Sym1}
    (h : bPow1 j (u1 .a t₁) = bPow1 k (u1 .a t₂)) : j = k := by
  induction j generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k' => simp [bPow1, u1] at h
  | succ j' ih =>
      cases k with
      | zero => simp [bPow1, u1] at h
      | succ k' =>
          simp only [bPow1, u1, Term.app.injEq, List.cons.injEq, and_true, true_and] at h
          exact congrArg Nat.succ (ih h)

theorem e1_interreduced (m : Nat) : IsInterreduced (R1_list m) := by
  constructor
  · intro ρ hρ t' ⟨ρ', hρ', p, σ, hsub, _⟩
    rw [mem_R1_list] at hρ hρ'
    cases hρ with
    | inl hB =>
        subst hB
        cases hρ' with
        | inl hB' =>
            subst hB'
            exact no_ab_in_bPow1_a 1 p σ hsub
        | inr hRk' =>
            rcases hRk' with ⟨k, _, rfl⟩
            simp only [ruleR, u1, applySubst_app1] at hsub
            exact no_c_in_bPow1_a 1 p _ hsub
    | inr hRk =>
        rcases hRk with ⟨k, _, rfl⟩
        cases p with
        | nil =>
            simp only [ruleR, u1, subtermAt, Option.some.injEq] at hsub
            cases hρ' with
            | inl hB' => subst hB'; simp [ruleB, u1] at hsub
            | inr hRj' => rcases hRj' with ⟨j, _, rfl⟩; simp [ruleR, u1] at hsub
        | cons i p' =>
            cases i with
            | zero =>
                simp only [ruleR, u1, subtermAt_u1_zero] at hsub
                cases hρ' with
                | inl hB' =>
                    subst hB'
                    simp only [ruleB, u1, applySubst_app1] at hsub
                    have hf := subtermAt_bPow1_x0_head k p' .a _ hsub
                    cases hf
                | inr hRj' =>
                    rcases hRj' with ⟨j, _, rfl⟩
                    simp only [ruleR, u1, applySubst_app1] at hsub
                    have hf := subtermAt_bPow1_x0_head k p' .c _ hsub
                    cases hf
            | succ _ => simp [ruleR, u1, subtermAt_u1_succ] at hsub
  · intro ρ hρ ρ' hρ' hne p σ hsub
    rw [mem_R1_list] at hρ hρ'
    cases hρ with
    | inl hB =>
        subst hB
        cases hρ' with
        | inl hB' => exact hne hB'
        | inr hRj' =>
            rcases hRj' with ⟨j, _, rfl⟩
            simp only [ruleB, ruleR, u1, applySubst_app1] at hsub
            cases p with
            | nil => simp [subtermAt] at hsub
            | cons i p' =>
                cases i with
                | zero =>
                    simp only [subtermAt_u1_zero] at hsub
                    have hf := subtermAt_bPow1_x0_head 1 p' .c _ hsub
                    cases hf
                | succ _ => simp [subtermAt_u1_succ] at hsub
    | inr hRk =>
        rcases hRk with ⟨k, _, rfl⟩
        cases hρ' with
        | inl hB' =>
            subst hB'
            cases p with
            | nil =>
                simp [ruleR, ruleB, u1, subtermAt] at hsub
            | cons i p' =>
                cases i with
                | zero =>
                    simp only [ruleR, u1, subtermAt_u1_zero] at hsub
                    exact no_ab_in_bPow1_a k p' σ hsub
                | succ _ => simp [ruleR, u1, subtermAt_u1_succ] at hsub
        | inr hRj' =>
            rcases hRj' with ⟨j, _, rfl⟩
            cases p with
            | nil =>
                simp only [ruleR, u1, x0_1, applySubst_app1, applySubst_bPow1, applySubst_var,
                           subtermAt, Option.some.injEq,
                           Term.app.injEq, List.cons.injEq, and_true, true_and] at hsub
                have hkj := bPow1_a_unify_eq hsub
                subst hkj
                exact hne rfl
            | cons i p' =>
                cases i with
                | zero =>
                    simp only [ruleR, u1, applySubst_app1, subtermAt_u1_zero] at hsub
                    exact no_c_in_bPow1_a k p' _ hsub
                | succ _ => simp [ruleR, u1, subtermAt_u1_succ] at hsub

/-! #### Exact Classification of ALL Overlaps & Critical Pairs of `R1_list m` -/

theorem maxVar_bPow1_a (k : Nat) : maxVar (bPow1 k (u1 .a x0_1)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [bPow1, u1, maxVar, maxVar.maxVarList]
      change Nat.max (maxVar (bPow1 k (u1 .a x0_1))) 0 = 1
      rw [ih]; rfl

theorem maxVar_ruleR (k : Nat) : maxVar (ruleR k).lhs = 1 := by
  simp only [ruleR, u1, maxVar, maxVar.maxVarList]
  change Nat.max (maxVar (bPow1 k (u1 .a x0_1))) 0 = 1
  rw [maxVar_bPow1_a]; rfl

/-- Concrete overlap of `ruleR k` with `ruleB` at position `0^(k+1)` (depth `k + 1`). -/
theorem e1_cp_exists (k : Nat) :
    IsCriticalPairAt (ruleR k) ruleB (List.replicate (k + 1) 0)
      (ruleR (k + 1)).lhs (ruleR (k + 1)).rhs := by
  let σ : Nat → Term Sym1 := fun v =>
    match v with
    | 0 => u1 .b x0_1
    | 1 => x0_1
    | n + 2 => .var (n + 2)
  refine ⟨σ, 1, u1 .c (bPow1 k (u1 .b (u1 .a (.var 1)))), ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [maxVar_ruleR]; exact Nat.le_refl 1, ?_, u1 .a x0_1, ?_, ?_, ?_⟩
    · intro h; cases h.1
    · simp only [ruleR, List.replicate_succ, u1, subtermAt_u1_zero, subtermAt_bPow1_rep]
    · trivial
    · constructor
      · simp [IsUnifier, σ, renameTerm, ruleB, u1, x0_1, applySubst_var]
      · intro τ hτ
        simp only [IsUnifier, renameTerm, ruleB, u1, x0_1, applySubst_app1, applySubst_var,
                   Term.app.injEq, List.cons.injEq, and_true, true_and] at hτ
        refine ⟨fun v => match v with | 0 => τ 1 | n + 1 => τ (n + 1), ?_⟩
        intro v
        match v with
        | 0 =>
            simp only [σ, u1, x0_1, applySubst_app1, applySubst_var]
            exact hτ.symm
        | 1 => rfl
        | n + 2 => rfl
  · simp only [ruleR, ruleB, List.replicate_succ, u1, x0_1, renameTerm, applySubst_app1,
               applySubst_var, replaceAt_u1_zero, replaceAt_bPow1_rep]
  · simp [ruleR, u1, x0_1, applySubst_bPow1, σ, bPow1_succ_right]
  · simp [ruleR, u1, x0_1, applySubst_bPow1, σ, bPow1_succ_right]

/-- Complete classification: EVERY critical pair of `R1_list m` comes from overlapping
    `ruleR k` (for some `k ≤ m`) with `ruleB` at EXACT position `0^(k+1)` (depth `k + 1`),
    and its critical pair is an instance of `ruleR (k + 1)`. -/
theorem e1_cp_classify (m : Nat) {ρ₁ ρ₂ : Rule Sym1}
    (hρ₁ : ρ₁ ∈ R1_list m) (hρ₂ : ρ₂ ∈ R1_list m)
    {p : Pos} {cp₁ cp₂ : Term Sym1}
    (hcp : IsCriticalPairAt ρ₁ ρ₂ p cp₁ cp₂) :
    ∃ k ≤ m, p = List.replicate (k + 1) 0 ∧
      ∃ t : Term Sym1,
        cp₁ = u1 .c (bPow1 (k + 1) (u1 .a t)) ∧
        cp₂ = u1 .d (bPow1 (k + 1) t) := by
  rcases hcp with ⟨σ, shift, l', ⟨hshift, hnotself, u, hsub, hnonvar, hmgu_u, _⟩, hrep, rfl, rfl⟩
  rw [mem_R1_list] at hρ₁ hρ₂
  cases hρ₁ with
  | inl hB1 =>
      subst hB1
      cases p with
      | nil =>
          simp only [ruleB, u1, subtermAt, Option.some.injEq] at hsub
          subst hsub
          cases hρ₂ with
          | inl hB2 => exact False.elim (hnotself ⟨rfl, hB2.symm⟩)
          | inr hRk2 =>
              rcases hRk2 with ⟨k, _, rfl⟩
              simp [IsUnifier, ruleR, renameTerm, u1] at hmgu_u
      | cons i p' =>
          cases i with
          | zero =>
              simp only [ruleB, u1, subtermAt_u1_zero] at hsub
              cases p' with
              | nil =>
                  simp only [subtermAt, Option.some.injEq] at hsub
                  subst hsub
                  cases hρ₂ with
                  | inl hB2 =>
                      subst hB2
                      simp [IsUnifier, ruleB, renameTerm, u1] at hmgu_u
                  | inr hRk2 =>
                      rcases hRk2 with ⟨k, _, rfl⟩
                      simp [IsUnifier, ruleR, renameTerm, u1] at hmgu_u
              | cons j p'' =>
                  cases j with
                  | zero =>
                      simp only [subtermAt_u1_zero] at hsub
                      cases p'' with
                      | nil =>
                          simp only [x0_1, subtermAt, Option.some.injEq] at hsub
                          subst hsub; exact False.elim hnonvar
                      | cons _ _ => simp [x0_1, subtermAt] at hsub
                  | succ _ => simp [subtermAt_u1_succ] at hsub
          | succ _ => simp [ruleB, u1, subtermAt_u1_succ] at hsub
  | inr hRk1 =>
      rcases hRk1 with ⟨k, hk, rfl⟩
      cases p with
      | nil =>
          simp only [ruleR, u1, subtermAt, Option.some.injEq] at hsub
          subst hsub
          cases hρ₂ with
          | inl hB2 =>
              subst hB2
              simp [IsUnifier, ruleB, renameTerm, u1] at hmgu_u
          | inr hRj2 =>
              rcases hRj2 with ⟨j, _, rfl⟩
              simp only [IsUnifier, ruleR, renameTerm, u1, x0_1, applySubst_app1,
                         applySubst_bPow1, applySubst_var, Term.app.injEq, List.cons.injEq,
                         and_true, true_and] at hmgu_u
              have hkj := bPow1_a_unify_eq hmgu_u
              subst hkj
              exact False.elim (hnotself ⟨rfl, rfl⟩)
      | cons i p' =>
          cases i with
          | zero =>
              simp only [ruleR, u1, subtermAt_u1_zero] at hsub
              cases subtermAt_bPow1_cases k (u1 .a x0_1) u p' hsub with
              | inl h1 =>
                  rcases h1 with ⟨j, hj, _, rfl⟩
                  cases hdiff : k - j with
                  | zero => omega
                  | succ d =>
                      rw [hdiff] at hmgu_u
                      cases hρ₂ with
                      | inl hB2 =>
                          subst hB2
                          simp [IsUnifier, bPow1, ruleB, renameTerm, u1] at hmgu_u
                      | inr hRj2 =>
                          rcases hRj2 with ⟨j2, _, rfl⟩
                          simp [IsUnifier, bPow1, ruleR, renameTerm, u1] at hmgu_u
              | inr h2 =>
                  rcases h2 with ⟨q, rfl, hq⟩
                  cases q with
                  | nil =>
                      simp only [u1, subtermAt, Option.some.injEq] at hq
                      subst hq
                      cases hρ₂ with
                      | inr hRj2 =>
                          rcases hRj2 with ⟨j2, _, rfl⟩
                          simp [IsUnifier, ruleR, renameTerm, u1] at hmgu_u
                      | inl hB2 =>
                          subst hB2
                          simp only [IsUnifier, ruleB, renameTerm, u1, x0_1, applySubst_app1,
                                     applySubst_var, Term.app.injEq, List.cons.injEq, and_true, true_and] at hmgu_u
                          simp only [ruleR, ruleB, List.append_nil, u1, x0_1, renameTerm,
                                     applySubst_app1, applySubst_var, replaceAt_u1_zero,
                                     replaceAt_bPow1_rep, Option.some.injEq] at hrep
                          subst hrep
                          refine ⟨k, hk, by simp [List.replicate_succ], σ (0 + shift), ?_, ?_⟩
                          · simp only [u1, applySubst_app1, applySubst_bPow1, applySubst_var, bPow1_succ_right]
                          · simp only [ruleR, u1, x0_1, applySubst_app1, applySubst_bPow1, applySubst_var,
                                       hmgu_u, bPow1_succ_right]
                  | cons i2 q' =>
                      cases i2 with
                      | zero =>
                          simp only [u1, subtermAt_u1_zero] at hq
                          cases q' with
                          | nil =>
                              simp only [x0_1, subtermAt, Option.some.injEq] at hq
                              subst hq; exact False.elim hnonvar
                          | cons _ _ => simp [x0_1, subtermAt] at hq
                      | succ _ => simp [u1, subtermAt_u1_succ] at hq
          | succ _ => simp [ruleR, u1, subtermAt_u1_succ] at hsub

/-! #### Exact Reachability and Termination / Divergence for `E₁` -/

theorem e1_reach_R1 (bound : Option Nat) (m : Nat)
    (hbound : ∀ k < m, DepthAllowed bound (List.replicate (k + 1) 0)) :
    KBStar ord1 bound ⟨E1_init, []⟩ ⟨[], R1_list m⟩ := by
  induction m with
  | zero =>
      have s1 : KBStep ord1 bound ⟨E1_init, []⟩ ⟨[((ruleR 0).lhs, (ruleR 0).rhs)], [ruleB]⟩ :=
        KBStep.orient_lr gt1_ruleB
      have s2 : KBStep ord1 bound ⟨[((ruleR 0).lhs, (ruleR 0).rhs)], [ruleB]⟩ ⟨[], R1_list 0⟩ :=
        KBStep.orient_lr (gt1_ruleR 0)
      exact KBStar.tail (KBStar.tail (KBStar.refl _) s1) s2
  | succ m ih =>
      have hprev : KBStar ord1 bound ⟨E1_init, []⟩ ⟨[], R1_list m⟩ :=
        ih (fun k hk => hbound k (Nat.lt_succ_of_lt hk))
      have hmemR : ruleR m ∈ R1_list m := (mem_R1_list m (ruleR m)).2 (Or.inr ⟨m, Nat.le_refl m, rfl⟩)
      have hmemB : ruleB ∈ R1_list m := (mem_R1_list m ruleB).2 (Or.inl rfl)
      have hd : DepthAllowed bound (List.replicate (m + 1) 0) := hbound m (Nat.lt_succ_self m)
      have s1 : KBStep ord1 bound ⟨[], R1_list m⟩
                  ⟨[((ruleR (m + 1)).lhs, (ruleR (m + 1)).rhs)], R1_list m⟩ :=
        KBStep.deduce hmemR hmemB hd (e1_cp_exists m)
      have s2 : KBStep ord1 bound ⟨[((ruleR (m + 1)).lhs, (ruleR (m + 1)).rhs)], R1_list m⟩
                  ⟨[], R1_list (m + 1)⟩ :=
        KBStep.orient_lr (gt1_ruleR (m + 1))
      exact KBStar.tail (KBStar.tail hprev s1) s2

theorem e1_unbounded_diverges :
    (∀ m : Nat, KBStar ord1 none ⟨E1_init, []⟩ ⟨[], R1_list m⟩) ∧
    (∀ m : Nat, ¬ IsTerminalState none ⟨[], R1_list m⟩) := by
  constructor
  · intro m
    exact e1_reach_R1 none m (fun _ _ => trivial)
  · intro m ⟨_, _, hjoin⟩
    have hmemR : ruleR m ∈ R1_list m := (mem_R1_list m (ruleR m)).2 (Or.inr ⟨m, Nat.le_refl m, rfl⟩)
    have hmemB : ruleB ∈ R1_list m := (mem_R1_list m ruleB).2 (Or.inl rfl)
    have hj := hjoin (ruleR m) hmemR ruleB hmemB (List.replicate (m + 1) 0)
                 (ruleR (m + 1)).lhs (ruleR (m + 1)).rhs trivial (e1_cp_exists m)
    cases hj with
    | inl heq =>
        simp [ruleR, u1] at heq
    | inr hlr =>
        cases hlr with
        | inl hstep =>
            rcases hstep with ⟨ρ, hρ, p, σ, hsub, _⟩
            have hinter := (e1_interreduced (m + 1)).2
              (ruleR (m + 1)) ((mem_R1_list (m + 1) _).2 (Or.inr ⟨m + 1, Nat.le_refl _, rfl⟩))
              ρ (by rw [mem_R1_list] at hρ ⊢; cases hρ with
                    | inl h => exact Or.inl h
                    | inr h => rcases h with ⟨k, hk, rfl⟩; exact Or.inr ⟨k, Nat.le_succ_of_le hk, rfl⟩)
              (by intro heq
                  rw [heq, mem_R1_list] at hρ
                  cases hρ with
                  | inl h => simp [ruleR, ruleB, u1] at h
                  | inr h =>
                      rcases h with ⟨k, hk, hEq⟩
                      simp only [ruleR, Rule.mk.injEq, u1, Term.app.injEq, List.cons.injEq,
                                 and_true, true_and] at hEq
                      have := bPow1_a_unify_eq hEq.1
                      omega)
              p σ
            exact hinter hsub
        | inr hstep =>
            rcases hstep with ⟨ρ, hρ, p, σ, hsub, hrep⟩
            have hnf := (e1_interreduced (m + 1)).1
              (ruleR (m + 1)) ((mem_R1_list (m + 1) _).2 (Or.inr ⟨m + 1, Nat.le_refl _, rfl⟩))
              (ruleR (m + 1)).lhs
            apply hnf
            refine ⟨ρ, ?_, p, σ, hsub, hrep⟩
            rw [mem_R1_list] at hρ ⊢
            cases hρ with
            | inl h => exact Or.inl h
            | inr h => rcases h with ⟨k, hk, rfl⟩; exact Or.inr ⟨k, Nat.le_succ_of_le hk, rfl⟩

theorem e1_depth_bounded_terminates (n : Nat) :
    KBStar ord1 (some n) ⟨E1_init, []⟩ ⟨[], R1_list n⟩ ∧
    IsTerminalState (some n) ⟨[], R1_list n⟩ := by
  constructor
  · refine e1_reach_R1 (some n) n ?_
    intro k hk
    simp only [DepthAllowed, Pos.depth, List.length_replicate]
    exact hk
  · refine ⟨rfl, e1_interreduced n, ?_⟩
    intro ρ₁ hρ₁ ρ₂ hρ₂ p cp₁ cp₂ hd hcp
    rcases e1_cp_classify n hρ₁ hρ₂ hcp with ⟨k, _, rfl, t, rfl, rfl⟩
    simp only [DepthAllowed, Pos.depth, List.length_replicate] at hd
    refine Or.inr (Or.inl ?_)
    refine ⟨ruleR (k + 1), (mem_R1_list n (ruleR (k + 1))).2 (Or.inr ⟨k + 1, hd, rfl⟩),
            [], (fun _ => t), ?_, ?_⟩
    · simp [ruleR, u1, x0_1, applySubst_bPow1, applySubst_var, subtermAt]
    · simp [ruleR, u1, x0_1, applySubst_bPow1, applySubst_var, replaceAt]

/-! ### Section 6: Counterexample 2 (Negative Resolution of the Abstract of RTA #49) -/

inductive Sym2 where
  | a | b
  deriving DecidableEq, Repr

def u2 (f : Sym2) (t : Term Sym2) : Term Sym2 := .app f [t]

def bPow2 : Nat → Term Sym2 → Term Sym2
  | 0, t => t
  | k + 1, t => u2 .b (bPow2 k t)

def x0_2 : Term Sym2 := .var 0

def ruleA (k : Nat) : Rule Sym2 :=
  ⟨u2 .a (bPow2 (k + 1) (u2 .a x0_2)), bPow2 (k + 1) (u2 .a x0_2)⟩

def E2_init : List (Term Sym2 × Term Sym2) :=
  [((ruleA 0).lhs, (ruleA 0).rhs)]

def R2_list : Nat → List (Rule Sym2)
  | 0 => [ruleA 0]
  | k + 1 => ruleA (k + 1) :: R2_list k

theorem mem_R2_list (m : Nat) (ρ : Rule Sym2) :
    ρ ∈ R2_list m ↔ ∃ k ≤ m, ρ = ruleA k := by
  induction m with
  | zero =>
      simp only [R2_list, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h; exact ⟨0, Nat.le_refl 0, h⟩
      · rintro ⟨k, hk, rfl⟩
        have := Nat.eq_zero_of_le_zero hk
        subst this; rfl
  | succ m ih =>
      simp only [R2_list, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h => exact ⟨m + 1, Nat.le_refl _, h⟩
        | inr h => rcases h with ⟨k, hk, rfl⟩; exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        cases Nat.eq_or_lt_of_le hk with
        | inl heq => exact Or.inl (by rw [heq])
        | inr hlt => exact Or.inr ⟨k, Nat.le_of_lt_succ hlt, rfl⟩

theorem length_R2_list (m : Nat) : (R2_list m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [R2_list, ih]

/-! #### Reduction ordering `ord₂` on `Term Sym2` (count of `a`'s) -/

def evalTerm2 : Term Sym2 → (Nat → Nat) → Nat
  | .var v, ρ => ρ v
  | .app .a [t], ρ => evalTerm2 t ρ + 1
  | .app .b [t], ρ => evalTerm2 t ρ
  | .app _ args, ρ => evalList2 ρ args + 1
where
  evalList2 (ρ : Nat → Nat) : List (Term Sym2) → Nat
    | [] => 0
    | t :: ts => evalTerm2 t ρ + evalList2 ρ ts

theorem evalTerm2_subst (σ : Nat → Term Sym2) (t : Term Sym2) (ρ : Nat → Nat) :
    evalTerm2 (applySubst σ t) ρ = evalTerm2 t (fun v => evalTerm2 (σ v) ρ) := by
  match t with
  | .var v => rfl
  | .app .a [u] =>
      simp only [applySubst_app1, evalTerm2]
      rw [evalTerm2_subst σ u ρ]
  | .app .b [u] =>
      simp only [applySubst_app1, evalTerm2]
      rw [evalTerm2_subst σ u ρ]
  | .app f [] =>
      cases f <;> simp [applySubst_app, evalTerm2, evalTerm2.evalList2]
  | .app f (u₁ :: u₂ :: us) =>
      cases f <;>
      · simp only [applySubst_app, List.map_cons, evalTerm2, evalTerm2.evalList2]
        have h1 := evalTerm2_subst σ u₁ ρ
        have h2 := evalTerm2_subst σ u₂ ρ
        have h3 := evalList2_subst σ us ρ
        omega
where
  evalList2_subst (σ : Nat → Term Sym2) (ts : List (Term Sym2)) (ρ : Nat → Nat) :
      evalTerm2.evalList2 ρ (ts.map (applySubst σ)) =
      evalTerm2.evalList2 (fun v => evalTerm2 (σ v) ρ) ts := by
    match ts with
    | [] => rfl
    | w :: ws =>
        simp only [List.map_cons, evalTerm2.evalList2]
        rw [evalTerm2_subst σ w ρ, evalList2_subst σ ws ρ]

theorem evalTerm2_ctx (s t : Term Sym2) (p : Pos) (u v : Term Sym2) (ρ : Nat → Nat)
    (hgt : evalTerm2 u ρ > evalTerm2 v ρ)
    (hsub : subtermAt s p = some u)
    (hrep : replaceAt s p v = some t) :
    evalTerm2 s ρ > evalTerm2 t ρ := by
  match s, p with
  | s, [] =>
      simp only [subtermAt, Option.some.injEq] at hsub
      simp only [replaceAt, Option.some.injEq] at hrep
      subst hsub; subst hrep; exact hgt
  | .var _, _ :: _ =>
      simp [subtermAt] at hsub
  | .app f args, i :: p' =>
      simp only [subtermAt] at hsub
      simp only [replaceAt] at hrep
      cases hrl : replaceAt.replaceAtList args i p' v with
      | none => rw [hrl] at hrep; cases hrep
      | some args' =>
          rw [hrl] at hrep
          simp only [Option.some.injEq] at hrep
          subst hrep
          have hlen := replaceAtList_length args args' i p' v hrl
          have hlist : evalTerm2.evalList2 ρ args > evalTerm2.evalList2 ρ args' :=
            evalList2_ctx args args' i p' u v ρ hgt hsub hrl
          match args, args' with
          | [], _ => simp [subtermAt.subtermAtList] at hsub
          | [a], [a'] =>
              have ha : evalTerm2 a ρ > evalTerm2 a' ρ := by
                simp only [evalTerm2.evalList2] at hlist; omega
              cases f <;> simp only [evalTerm2] <;> omega
          | a :: b :: bs, a' :: b' :: bs' =>
              cases f <;> simp only [evalTerm2] <;> omega
          | [_], [] => simp at hlen
          | [_], _ :: _ :: _ => simp at hlen
          | _ :: _ :: _, [] => simp at hlen
          | _ :: _ :: _, [_] => simp at hlen
where
  evalList2_ctx (args args' : List (Term Sym2)) (i : Nat) (p' : Pos) (u v : Term Sym2) (ρ : Nat → Nat)
      (hgt : evalTerm2 u ρ > evalTerm2 v ρ)
      (hsub : subtermAt.subtermAtList args i p' = some u)
      (hrl : replaceAt.replaceAtList args i p' v = some args') :
      evalTerm2.evalList2 ρ args > evalTerm2.evalList2 ρ args' := by
    match args, i with
    | [], _ => simp [subtermAt.subtermAtList] at hsub
    | a :: as, 0 =>
        simp only [subtermAt.subtermAtList] at hsub
        simp only [replaceAt.replaceAtList] at hrl
        cases hr : replaceAt a p' v with
        | none => rw [hr] at hrl; cases hrl
        | some a' =>
            rw [hr] at hrl
            simp only [Option.some.injEq] at hrl
            subst hrl
            have ha := evalTerm2_ctx a a' p' u v ρ hgt hsub hr
            simp only [evalTerm2.evalList2]; omega
    | a :: as, i' + 1 =>
        simp only [subtermAt.subtermAtList] at hsub
        simp only [replaceAt.replaceAtList] at hrl
        cases hr : replaceAt.replaceAtList as i' p' v with
        | none => rw [hr] at hrl; cases hrl
        | some as' =>
            rw [hr] at hrl
            simp only [Option.some.injEq] at hrl
            subst hrl
            have has := evalList2_ctx as as' i' p' u v ρ hgt hsub hr
            simp only [evalTerm2.evalList2]; omega

def gt2 (s t : Term Sym2) : Prop :=
  ∀ ρ : Nat → Nat, evalTerm2 s ρ > evalTerm2 t ρ

def ord2 : ReductionOrdering Sym2 where
  gt := gt2
  wf := Subrelation.wf (fun h => h (fun _ => 0))
          (InvImage.wf (fun t => evalTerm2 t (fun _ => 0)) Nat.lt_wfRel.wf)
  trans := fun _ _ _ h1 h2 ρ => Nat.lt_trans (h2 ρ) (h1 ρ)
  subst_closed := fun σ s t h ρ => by
    rw [evalTerm2_subst, evalTerm2_subst]
    exact h (fun v => evalTerm2 (σ v) ρ)
  ctx_closed := fun s t p u v h hsub hrep ρ =>
    evalTerm2_ctx s t p u v ρ (h ρ) hsub hrep

theorem evalTerm2_bPow2 (k : Nat) (t : Term Sym2) (ρ : Nat → Nat) :
    evalTerm2 (bPow2 k t) ρ = evalTerm2 t ρ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bPow2, u2, evalTerm2, ih]

theorem gt2_ruleA (k : Nat) : ord2.gt (ruleA k).lhs (ruleA k).rhs := by
  intro ρ
  simp only [ruleA, u2, x0_2, evalTerm2, evalTerm2_bPow2]
  omega

theorem applySubst_bPow2 (σ : Nat → Term Sym2) (k : Nat) (t : Term Sym2) :
    applySubst σ (bPow2 k t) = bPow2 k (applySubst σ t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bPow2, u2, ih]

/-- Overlapping `ruleA 0` (`a(b(a(x))) -> b(a(x))`) with `ruleA k` at FIXED DEPTH 2 (`p = [0, 0]`)
    yields critical pair `(a(b^(k+2)(a(x))), b(a(b^(k+1)(a(x)))))`. -/
theorem e2_cp_depth2 (k : Nat) :
    IsCriticalPairAt (ruleA 0) (ruleA k) [0, 0]
      (ruleA (k + 1)).lhs (u2 .b (ruleA k).lhs) := by
  let σ : Nat → Term Sym2 := fun v =>
    match v with
    | 0 => bPow2 (k + 1) (u2 .a x0_2)
    | 1 => x0_2
    | n + 2 => .var (n + 2)
  refine ⟨σ, 1, u2 .a (u2 .b (bPow2 (k + 1) (u2 .a (.var 1)))), ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, u2 .a x0_2, rfl, trivial, ?_⟩
    · intro h; cases h.1
    · constructor
      · simp [IsUnifier, σ, ruleA, renameTerm, u2, x0_2, bPow2, applySubst_bPow2, applySubst_var]
      · intro τ hτ
        simp only [IsUnifier, ruleA, renameTerm, u2, x0_2, applySubst_app1, applySubst_bPow2,
                   applySubst_var, Term.app.injEq, List.cons.injEq, and_true, true_and] at hτ
        refine ⟨fun v => match v with | 0 => τ 1 | n + 1 => τ (n + 1), ?_⟩
        intro v
        match v with
        | 0 =>
            simp only [σ, applySubst_bPow2, u2, x0_2, applySubst_app1, applySubst_var]
            exact hτ.symm
        | 1 => rfl
        | n + 2 => rfl
  · simp [ruleA, bPow2, u2, x0_2, renameTerm, applySubst_bPow2, applySubst_var,
          replaceAt, replaceAt.replaceAtList]
  · simp [ruleA, bPow2, u2, x0_2, σ, applySubst_bPow2, applySubst_var]
  · simp [ruleA, bPow2, u2, x0_2, σ, applySubst_var]

theorem e2_depth_ge2_reach (bound : Option Nat)
    (h2 : DepthAllowed bound [0, 0]) (m : Nat) :
    KBStar ord2 bound ⟨E2_init, []⟩ ⟨[], R2_list m⟩ := by
  induction m with
  | zero =>
      exact KBStar.tail (KBStar.refl _) (KBStep.orient_lr (gt2_ruleA 0))
  | succ m ih =>
      have h0 : ruleA 0 ∈ R2_list m := (mem_R2_list m (ruleA 0)).2 ⟨0, Nat.zero_le m, rfl⟩
      have hm : ruleA m ∈ R2_list m := (mem_R2_list m (ruleA m)).2 ⟨m, Nat.le_refl m, rfl⟩
      have s1 : KBStep ord2 bound ⟨[], R2_list m⟩
                  ⟨[((ruleA (m + 1)).lhs, u2 .b (ruleA m).lhs)], R2_list m⟩ :=
        KBStep.deduce h0 hm h2 (e2_cp_depth2 m)
      have hsimp : RewriteStep (R2_list m) (u2 .b (ruleA m).lhs) (ruleA (m + 1)).rhs := by
        refine ⟨ruleA m, hm, [0], (fun v => .var v), ?_, ?_⟩
        · simp [ruleA, u2, x0_2, applySubst_bPow2, applySubst_var, subtermAt]
        · simp [ruleA, bPow2, u2, x0_2, applySubst_bPow2, applySubst_var, replaceAt]
      have s2 : KBStep ord2 bound
                  ⟨[((ruleA (m + 1)).lhs, u2 .b (ruleA m).lhs)], R2_list m⟩
                  ⟨[((ruleA (m + 1)).lhs, (ruleA (m + 1)).rhs)], R2_list m⟩ :=
        KBStep.simplify_r hsimp
      have s3 : KBStep ord2 bound
                  ⟨[((ruleA (m + 1)).lhs, (ruleA (m + 1)).rhs)], R2_list m⟩
                  ⟨[], R2_list (m + 1)⟩ :=
        KBStep.orient_lr (gt2_ruleA (m + 1))
      exact KBStar.tail (KBStar.tail (KBStar.tail ih s1) s2) s3

theorem e2_not_terminal (bound : Option Nat) (h2 : DepthAllowed bound [0, 0]) (m : Nat) :
    ¬ IsTerminalState bound ⟨[], R2_list m⟩ := by
  intro ⟨_, _, hjoin⟩
  have h0 : ruleA 0 ∈ R2_list m := (mem_R2_list m (ruleA 0)).2 ⟨0, Nat.zero_le m, rfl⟩
  have hm : ruleA m ∈ R2_list m := (mem_R2_list m (ruleA m)).2 ⟨m, Nat.le_refl m, rfl⟩
  have hj := hjoin (ruleA 0) h0 (ruleA m) hm [0, 0]
               (ruleA (m + 1)).lhs (u2 .b (ruleA m).lhs) h2 (e2_cp_depth2 m)
  cases hj with
  | inl heq =>
      simp [ruleA, u2] at heq
  | inr hlr =>
      cases hlr with
      | inl hstep =>
          rcases hstep with ⟨ρ, hρ, p, σ, hsub, hrep⟩
          rw [mem_R2_list] at hρ
          rcases hρ with ⟨k, _, rfl⟩
          have hgt := ord2.ctx_closed _ _ p _ _ (ord2.subst_closed σ _ _ (gt2_ruleA k)) hsub hrep (fun _ => 0)
          simp [ruleA, u2, x0_2, evalTerm2, evalTerm2_bPow2] at hgt
      | inr hstep =>
          rcases hstep with ⟨ρ, hρ, p, σ, hsub, hrep⟩
          rw [mem_R2_list] at hρ
          rcases hρ with ⟨k, _, rfl⟩
          have hgt := ord2.ctx_closed _ _ p _ _ (ord2.subst_closed σ _ _ (gt2_ruleA k)) hsub hrep (fun _ => 0)
          simp [ruleA, u2, x0_2, evalTerm2, evalTerm2_bPow2] at hgt

theorem e2_depth_ge2_diverges :
    (∀ m : Nat, KBStar ord2 none ⟨E2_init, []⟩ ⟨[], R2_list m⟩ ∧ ¬ IsTerminalState none ⟨[], R2_list m⟩) ∧
    (∀ n : Nat, n ≥ 2 → ∀ m : Nat,
      KBStar ord2 (some n) ⟨E2_init, []⟩ ⟨[], R2_list m⟩ ∧
      ¬ IsTerminalState (some n) ⟨[], R2_list m⟩) := by
  constructor
  · intro m
    exact ⟨e2_depth_ge2_reach none trivial m, e2_not_terminal none trivial m⟩
  · intro n hn m
    have h2 : DepthAllowed (some n) [0, 0] := hn
    exact ⟨e2_depth_ge2_reach (some n) h2 m, e2_not_terminal (some n) h2 m⟩

/-! ### Section 7: Master Resolution Theorem for RTA Open Problem #49 -/

theorem rta_open_problem_49_resolved :
    -- (1) Negative resolution of the Body of RTA #49:
    --     There exists (E₁, ord₁) where unbounded completion diverges (generates infinitely many
    --     rules and never terminates), yet for EVERY finite depth bound n : Nat, depth-n-bounded
    --     completion terminates at a finite interreduced terminal state.
    ((∀ m : Nat, KBStar ord1 none ⟨E1_init, []⟩ ⟨[], R1_list m⟩ ∧
                 (R1_list m).length = m + 2 ∧
                 ¬ IsTerminalState none ⟨[], R1_list m⟩) ∧
     (∀ n : Nat, KBStar ord1 (some n) ⟨E1_init, []⟩ ⟨[], R1_list n⟩ ∧
                 IsTerminalState (some n) ⟨[], R1_list n⟩)) ∧
    -- (2) Negative resolution of the Abstract of RTA #49:
    --     There exists (E₂, ord₂) where unbounded completion diverges AND depth-n-bounded
    --     completion remains divergent for EVERY n ≥ 2 (using only overlaps at fixed depth 2).
    ((∀ m : Nat, KBStar ord2 none ⟨E2_init, []⟩ ⟨[], R2_list m⟩ ∧
                 (R2_list m).length = m + 1 ∧
                 ¬ IsTerminalState none ⟨[], R2_list m⟩) ∧
     (∀ n : Nat, n ≥ 2 → ∀ m : Nat,
                 KBStar ord2 (some n) ⟨E2_init, []⟩ ⟨[], R2_list m⟩ ∧
                 (R2_list m).length = m + 1 ∧
                 ¬ IsTerminalState (some n) ⟨[], R2_list m⟩)) := by
  refine ⟨⟨?_, e1_depth_bounded_terminates⟩, ⟨?_, ?_⟩⟩
  · intro m
    exact ⟨e1_unbounded_diverges.1 m, length_R1_list m, e1_unbounded_diverges.2 m⟩
  · intro m
    exact ⟨(e2_depth_ge2_diverges.1 m).1, length_R2_list m, (e2_depth_ge2_diverges.1 m).2⟩
  · intro n hn m
    exact ⟨(e2_depth_ge2_diverges.2 n hn m).1, length_R2_list m, (e2_depth_ge2_diverges.2 n hn m).2⟩

#print axioms rta_open_problem_49_resolved

end RTA49
