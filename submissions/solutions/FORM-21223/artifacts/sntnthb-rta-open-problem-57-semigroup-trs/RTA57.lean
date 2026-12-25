/-
  RTA Open Problem #57 (Franz Baader, 1993)
  =========================================
  "Does there exist a semigroup theory (without constants in the equations) for
   which there is a reduced canonical term-rewriting system (with the right-hand
   side and subterms of the left in normal form) that is not length decreasing?"

  Answer: NO.

  This file provides a completely self-contained, zero-import Lean 4 proof
  resolving RTA Open Problem #57 under BOTH standard formulations of semigroup
  term rewriting (without constants):

  1. Theorem A (`assoc_trs_strictly_length_decreasing`):
     In associative (modulo-A) word rewriting over non-empty words of variables
     X⁺ (finite or infinite, without constants), EVERY terminating system is
     strictly length-decreasing: |l| > |r| for every rule l → r.

  2. Theorem B (`rta57_plain_trs_reduced`):
     In plain term rewriting over the semigroup signature {·} (finite or
     infinite, without constants), for EVERY reduced canonical TRS R whose
     equational theory satisfies associativity (x·y)·z ↔* x·(y·z):
       (a) Every rule (l → r) ∈ R satisfies |l| ≥ |r| (length-non-increasing)
           and size(l) ≥ size(r).
       (b) Every rule (l → r) ∈ R other than an associativity rule
           (x·y)·z → x·(y·z) or x·(y·z) → (x·y)·z satisfies |l| > |r|
           (strictly length-decreasing) and size(l) > size(r).
       (c) R falls into one of exactly four structural regimes:
           projection (|l|=2, |r|=1), bounded-length collapse (|l|>|r|, |r|≤2),
           right-associated (with (x·y)·z → x·(y·z)), or left-associated
           (with x·(y·z) → (x·y)·z).

  3. Theorem C (`rta57_plain_trs_right_reduced`):
     Even if left-reducedness is dropped and only right-reducedness (every RHS
     is in R-normal form) is assumed together with canonicity and associativity,
     every rule (l → r) ∈ R still satisfies |l| ≥ |r|.
-/

namespace RTA57

/-! ### Generic Well-Foundedness Helper -/

/-- A well-founded relation cannot have an infinite descending chain. -/
theorem wf_no_infinite_chain {α : Type} {step : α → α → Prop}
    (hwf : WellFounded (fun b a => step a b)) :
    ¬ ∃ f : Nat → α, ∀ n, step (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have hacc : ∀ n, Acc (fun b a => step a b) (f n) := fun n => hwf.apply (f n)
  have hfalse : ∀ x, Acc (fun b a => step a b) x → ∀ n, f n = x → False := by
    intro x h
    induction h with
    | intro x _ ih =>
      intro n hfn
      subst hfn
      exact ih (f (n + 1)) (hf n) (n + 1) rfl
  exact hfalse (f 0) (hacc 0) 0 rfl

/-! ==========================================================================
    PART 1: Associative (Modulo-A) Word Rewriting Systems over X⁺ (Theorem A)
    ========================================================================== -/

/-- Substitution of variables (Nat) by words (List Nat). -/
def substWord (σ : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => σ x ++ substWord σ xs

theorem substWord_const_zero (w : List Nat) :
    substWord (fun _ => [0]) w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp [substWord, ih, List.replicate_succ]

/-- One-step associative (modulo-A) rewriting over non-empty variable words. -/
def StepA (R : List Nat → List Nat → Prop) (u v : List Nat) : Prop :=
  ∃ (l r : List Nat) (σ : Nat → List Nat) (p q : List Nat),
    R l r ∧ (∀ x, 1 ≤ (σ x).length) ∧
    u = p ++ substWord σ l ++ q ∧
    v = p ++ substWord σ r ++ q

/-- Termination of an associative (modulo-A) TRS. -/
def TerminatingA (R : List Nat → List Nat → Prop) : Prop :=
  WellFounded (fun v u => StepA R u v)

/-- **Theorem A:** Every terminating associative (modulo-A) TRS over X⁺
    (without constants, finite or infinite) is strictly length-decreasing. -/
theorem assoc_trs_strictly_length_decreasing
    {R : List Nat → List Nat → Prop}
    (hterm : TerminatingA R)
    {l r : List Nat} (hr : R l r) :
    l.length > r.length := by
  apply Classical.byContradiction
  intro hle
  have hle' : l.length ≤ r.length := Nat.le_of_not_lt hle
  let d : Nat := r.length - l.length
  have hd : l.length + d = r.length := Nat.add_sub_of_le hle'
  apply wf_no_infinite_chain hterm
  refine ⟨fun n => List.replicate (l.length + n * d) 0, fun n => ?_⟩
  refine ⟨l, r, fun _ => [0], [], List.replicate (n * d) 0, hr, fun _ => Nat.le_refl 1, ?_, ?_⟩
  · simp [substWord_const_zero, List.replicate_append_replicate]
  · simp [substWord_const_zero, List.replicate_append_replicate]
    have hmul : (n + 1) * d = d + n * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-! ==========================================================================
    PART 2: Plain Term Rewriting Systems over {·} (Theorems B & C)
    ========================================================================== -/

/-- Terms over the pure semigroup signature {·} (no constants). -/
inductive Term : Type where
  | var : Nat → Term
  | mul : Term → Term → Term
  deriving DecidableEq, Repr

/-- Length of a term = number of variable occurrences (leaves). -/
def Term.len : Term → Nat
  | .var _ => 1
  | .mul t₁ t₂ => t₁.len + t₂.len

/-- Size of a term = total number of symbols (variables + binary ops). -/
def Term.size : Term → Nat
  | .var _ => 1
  | .mul t₁ t₂ => 1 + t₁.size + t₂.size

theorem Term.len_pos (t : Term) : 1 ≤ t.len := by
  induction t with
  | var _ => exact Nat.le_refl 1
  | mul _ _ ih₁ ih₂ => simp [Term.len]; omega

theorem Term.size_eq_two_len_sub_one (t : Term) : t.size + 1 = 2 * t.len := by
  induction t with
  | var _ => rfl
  | mul t₁ t₂ ih₁ ih₂ => simp [Term.size, Term.len]; omega

/-- Substitution on terms. -/
def subst (σ : Nat → Term) : Term → Term
  | .var x => σ x
  | .mul t₁ t₂ => .mul (subst σ t₁) (subst σ t₂)

theorem subst_id (t : Term) : subst Term.var t = t := by
  induction t with
  | var _ => rfl
  | mul _ _ ih₁ ih₂ => simp [subst, ih₁, ih₂]

theorem subst_comp (σ τ : Nat → Term) (t : Term) :
    subst σ (subst τ t) = subst (fun x => subst σ (τ x)) t := by
  induction t with
  | var _ => rfl
  | mul _ _ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Leftmost variable of a term. -/
def Term.firstVar : Term → Nat
  | .var x => x
  | .mul t₁ _ => t₁.firstVar

theorem subst_const_firstVar (y : Nat) (t : Term) :
    (subst (fun _ => .var y) t).firstVar = y := by
  induction t with
  | var _ => rfl
  | mul _ _ ih₁ _ => exact ih₁

/-- One-step rewriting under a TRS R. -/
inductive Step (R : Term → Term → Prop) : Term → Term → Prop where
  | root {l r : Term} (σ : Nat → Term) : R l r → Step R (subst σ l) (subst σ r)
  | mulL {s s' t : Term} : Step R s s' → Step R (.mul s t) (.mul s' t)
  | mulR {s t t' : Term} : Step R t t' → Step R (.mul s t) (.mul s t')

/-- Reflexive-transitive closure of Step. -/
inductive Steps (R : Term → Term → Prop) : Term → Term → Prop where
  | refl (t : Term) : Steps R t t
  | tail {s t u : Term} : Steps R s t → Step R t u → Steps R s u

/-- Transitive (non-empty) closure of Step. -/
inductive StepsPlus (R : Term → Term → Prop) : Term → Term → Prop where
  | single {s t : Term} : Step R s t → StepsPlus R s t
  | tail {s t u : Term} : StepsPlus R s t → Step R t u → StepsPlus R s u

theorem Steps.single {R : Term → Term → Prop} {s t : Term} (h : Step R s t) : Steps R s t :=
  Steps.tail (Steps.refl s) h

theorem Steps.trans {R : Term → Term → Prop} {s t u : Term}
    (h₁ : Steps R s t) (h₂ : Steps R t u) : Steps R s u := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem Steps.head {R : Term → Term → Prop} {s t u : Term}
    (h₁ : Step R s t) (h₂ : Steps R t u) : Steps R s u :=
  Steps.trans (Steps.single h₁) h₂

theorem Steps.mulL {R : Term → Term → Prop} {s s' t : Term}
    (h : Steps R s s') : Steps R (.mul s t) (.mul s' t) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hstep ih => exact Steps.tail ih (Step.mulL hstep)

theorem Steps.mulR {R : Term → Term → Prop} {s t t' : Term}
    (h : Steps R t t') : Steps R (.mul s t) (.mul s t') := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hstep ih => exact Steps.tail ih (Step.mulR hstep)

theorem StepsPlus.trans {R : Term → Term → Prop} {s t u : Term}
    (h₁ : StepsPlus R s t) (h₂ : StepsPlus R t u) : StepsPlus R s u := by
  induction h₂ with
  | single h => exact StepsPlus.tail h₁ h
  | tail _ hstep ih => exact StepsPlus.tail ih hstep

theorem Steps.to_stepsPlus_of_ne {R : Term → Term → Prop} {s t : Term}
    (h : Steps R s t) (hne : s ≠ t) : StepsPlus R s t := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | tail hst hstep ih =>
    rename_i u v
    by_cases hsu : s = u
    · subst hsu; exact StepsPlus.single hstep
    · exact StepsPlus.tail (ih hsu) hstep

theorem Step.subst_closed {R : Term → Term → Prop} {s t : Term} (σ : Nat → Term)
    (h : Step R s t) : Step R (subst σ s) (subst σ t) := by
  induction h with
  | root τ hrule =>
    rw [subst_comp, subst_comp]
    exact Step.root _ hrule
  | mulL _ ih => exact Step.mulL ih
  | mulR _ ih => exact Step.mulR ih

theorem Steps.subst_closed {R : Term → Term → Prop} {s t : Term} (σ : Nat → Term)
    (h : Steps R s t) : Steps R (subst σ s) (subst σ t) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hstep ih => exact Steps.tail ih (Step.subst_closed σ hstep)

theorem Step.mono {R₁ R₂ : Term → Term → Prop} (hsub : ∀ l r, R₁ l r → R₂ l r)
    {s t : Term} (h : Step R₁ s t) : Step R₂ s t := by
  induction h with
  | root σ hr => exact Step.root σ (hsub _ _ hr)
  | mulL _ ih => exact Step.mulL ih
  | mulR _ ih => exact Step.mulR ih

/-- Equational conversion (reflexive-symmetric-transitive closure of Step). -/
inductive Conv (R : Term → Term → Prop) : Term → Term → Prop where
  | refl (t : Term) : Conv R t t
  | step {s t : Term} : Step R s t → Conv R s t
  | symm {s t : Term} : Conv R s t → Conv R t s
  | trans {s t u : Term} : Conv R s t → Conv R t u → Conv R s u

theorem Conv.subst_closed {R : Term → Term → Prop} {s t : Term} (σ : Nat → Term)
    (h : Conv R s t) : Conv R (subst σ s) (subst σ t) := by
  induction h with
  | refl => exact Conv.refl _
  | step hst => exact Conv.step (Step.subst_closed σ hst)
  | symm _ ih => exact Conv.symm ih
  | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂

/-- Normal form (irreducibility). -/
def NormalForm (R : Term → Term → Prop) (t : Term) : Prop :=
  ∀ t', ¬ Step R t t'

/-- Termination (strong normalization). -/
def Terminating (R : Term → Term → Prop) : Prop :=
  WellFounded (fun t' t => Step R t t')

/-- Confluence (Church-Rosser). -/
def Confluent (R : Term → Term → Prop) : Prop :=
  ∀ t t₁ t₂, Steps R t t₁ → Steps R t t₂ → ∃ u, Steps R t₁ u ∧ Steps R t₂ u

/-- Canonical = terminating and confluent. -/
def Canonical (R : Term → Term → Prop) : Prop :=
  Terminating R ∧ Confluent R

/-- Right-reduced: every right-hand side is in R-normal form. -/
def RightReduced (R : Term → Term → Prop) : Prop :=
  ∀ l r, R l r → NormalForm R r

/-- Reduced (interreduced): every RHS is in R-normal form, and every LHS is
    irreducible by all other rules. -/
def Reduced (R : Term → Term → Prop) : Prop :=
  RightReduced R ∧
  ∀ l r, R l r → NormalForm (fun l' r' => R l' r' ∧ ¬ (l' = l ∧ r' = r)) l

/-- A TRS presents a semigroup theory if associativity holds in its equational theory. -/
def IsSemigroupTheory (R : Term → Term → Prop) : Prop :=
  Conv R (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))

/-! ### Basic Properties of Confluence, Normal Forms, and Subterm Loops -/

theorem normalForm_steps_eq {R : Term → Term → Prop} {s t : Term}
    (hnf : NormalForm R s) (h : Steps R s t) : s = t := by
  induction h with
  | refl => rfl
  | tail hst hstep ih =>
    subst ih
    exact False.elim (hnf _ hstep)

theorem church_rosser_of_confluent {R : Term → Term → Prop}
    (hconf : Confluent R) {s t : Term} (h : Conv R s t) :
    ∃ u, Steps R s u ∧ Steps R t u := by
  induction h with
  | refl t => exact ⟨t, Steps.refl t, Steps.refl t⟩
  | step hst => exact ⟨_, Steps.single hst, Steps.refl _⟩
  | symm _ ih =>
    rcases ih with ⟨u, hsu, htu⟩
    exact ⟨u, htu, hsu⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨u₁, hsu₁, htu₁⟩
    rcases ih₂ with ⟨u₂, htu₂, huu₂⟩
    rcases hconf _ _ _ htu₁ htu₂ with ⟨v, hv₁, hv₂⟩
    exact ⟨v, Steps.trans hsu₁ hv₁, Steps.trans huu₂ hv₂⟩

theorem unf_of_confluent {R : Term → Term → Prop}
    (hconf : Confluent R) {s t : Term} (hconv : Conv R s t)
    (hnfs : NormalForm R s) (hnft : NormalForm R t) : s = t := by
  rcases church_rosser_of_confluent hconf hconv with ⟨u, hsu, htu⟩
  have h1 := normalForm_steps_eq hnfs hsu
  have h2 := normalForm_steps_eq hnft htu
  exact h1.trans h2.symm

/-- Contexts (terms with a single hole) for subterm-loop arguments. -/
inductive Ctx : Type where
  | hole : Ctx
  | mulL : Ctx → Term → Ctx
  | mulR : Term → Ctx → Ctx

def Ctx.fill : Ctx → Term → Term
  | .hole, s => s
  | .mulL c t, s => .mul (c.fill s) t
  | .mulR t c, s => .mul t (c.fill s)

theorem Ctx.step {R : Term → Term → Prop} (c : Ctx) {s t : Term}
    (h : Step R s t) : Step R (c.fill s) (c.fill t) := by
  induction c with
  | hole => exact h
  | mulL _ _ ih => exact Step.mulL ih
  | mulR _ _ ih => exact Step.mulR ih

theorem Ctx.stepsPlus {R : Term → Term → Prop} (c : Ctx) {s t : Term}
    (h : StepsPlus R s t) : StepsPlus R (c.fill s) (c.fill t) := by
  induction h with
  | single hs => exact StepsPlus.single (c.step hs)
  | tail _ hstep ih => exact StepsPlus.tail ih (c.step hstep)

def Ctx.iter (c : Ctx) : Nat → Term → Term
  | 0, s => s
  | n + 1, s => c.fill (c.iter n s)

/-- Well-foundedness of Step implies well-foundedness of StepsPlus. -/
theorem wf_stepsPlus_of_wf {R : Term → Term → Prop} (hterm : Terminating R) :
    WellFounded (fun t' t => StepsPlus R t t') := by
  refine ⟨fun x => ?_⟩
  have hacc := hterm.apply x
  induction hacc with
  | intro x _ ih =>
    refine Acc.intro x (fun y hy => ?_)
    have hfirst : ∀ a b, StepsPlus R a b → ∃ z, Step R a z ∧ (z = b ∨ StepsPlus R z b) := by
      intro a b hab
      induction hab with
      | single h => exact ⟨_, h, Or.inl rfl⟩
      | tail _ hstep ihp =>
        rcases ihp with ⟨z, haz, hzb | hzb⟩
        · subst hzb; exact ⟨z, haz, Or.inr (StepsPlus.single hstep)⟩
        · exact ⟨z, haz, Or.inr (StepsPlus.tail hzb hstep)⟩
    rcases hfirst x y hy with ⟨z, hxz, rfl | hzy⟩
    · exact ih z hxz
    · exact (ih z hxz).inv hzy

/-- If s rewrites in one or more steps to c[s], then R is not terminating. -/
theorem not_terminating_of_subterm_stepsPlus {R : Term → Term → Prop} {s : Term} {c : Ctx}
    (h : StepsPlus R s (c.fill s)) : ¬ Terminating R := by
  intro hterm
  apply wf_no_infinite_chain (wf_stepsPlus_of_wf hterm)
  refine ⟨fun n => c.iter n s, fun n => ?_⟩
  induction n with
  | zero => exact h
  | succ k ih => exact c.stepsPlus ih

/-- If s rewrites to c[s] in one step, then R is not terminating. -/
theorem not_terminating_of_subterm_step {R : Term → Term → Prop} {s : Term} {c : Ctx}
    (h : Step R s (c.fill s)) : ¬ Terminating R :=
  not_terminating_of_subterm_stepsPlus (StepsPlus.single h)

/-- Every term contains its leftmost variable as a subterm (via a context). -/
theorem exists_ctx_firstVar (t : Term) :
    ∃ c : Ctx, c.fill (.var t.firstVar) = t := by
  induction t with
  | var x => exact ⟨.hole, rfl⟩
  | mul t₁ t₂ ih₁ _ =>
    rcases ih₁ with ⟨c, hc⟩
    exact ⟨.mulL c t₂, by simp [Ctx.fill, Term.firstVar, hc]⟩

/-- In a terminating TRS over {·}, no rule can have a variable as its LHS. -/
theorem no_var_lhs {R : Term → Term → Prop} (hterm : Terminating R)
    (x : Nat) (r : Term) : ¬ R (.var x) r := by
  intro hr
  let y := r.firstVar
  let σ : Nat → Term := fun _ => .var y
  have hstep : Step R (.var y) (subst σ r) := Step.root σ hr
  have hfv : (subst σ r).firstVar = y := subst_const_firstVar y r
  rcases exists_ctx_firstVar (subst σ r) with ⟨c, hc⟩
  rw [hfv] at hc
  rw [← hc] at hstep
  exact not_terminating_of_subterm_step hstep hterm

theorem var_normalForm {R : Term → Term → Prop} (hterm : Terminating R) (x : Nat) :
    NormalForm R (.var x) := by
  intro t hstep
  have hgen : ∀ s, Step R s t → s = .var x → False := by
    intro s hs heq
    cases hs with
    | root σ hr =>
      rename_i l r
      cases l with
      | var v => exact no_var_lhs hterm v r hr
      | mul _ _ => simp [subst] at heq
    | mulL _ => cases heq
    | mulR _ => cases heq
  exact hgen (.var x) hstep rfl

/-! ### Right-Associated and Left-Associated Terms -/

/-- A term is right-associated iff it has no subterm of the form (a · b) · c. -/
def IsRightAssoc : Term → Prop
  | .var _ => True
  | .mul (.var _) t₂ => IsRightAssoc t₂
  | .mul (.mul _ _) _ => False

/-- A term is left-associated iff it has no subterm of the form a · (b · c). -/
def IsLeftAssoc : Term → Prop
  | .var _ => True
  | .mul t₁ (.var _) => IsLeftAssoc t₁
  | .mul _ (.mul _ _) => False

/-- Right-associated chain of `n` copies of `var 0` (for `n ≥ 1`). -/
def rightChain : Nat → Term
  | 0 => .var 0
  | 1 => .var 0
  | n + 2 => .mul (.var 0) (rightChain (n + 1))

/-- Left-associated chain of `n` copies of `var 0` (for `n ≥ 1`). -/
def leftChain : Nat → Term
  | 0 => .var 0
  | 1 => .var 0
  | n + 2 => .mul (leftChain (n + 1)) (.var 0)

theorem rightChain_len {n : Nat} (hn : 1 ≤ n) : (rightChain n).len = n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp [rightChain, Term.len]
      have h := ih (by omega)
      omega

theorem leftChain_len {n : Nat} (hn : 1 ≤ n) : (leftChain n).len = n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp [leftChain, Term.len]
      have h := ih (by omega)
      omega

theorem subst_const_rightAssoc (t : Term) (hra : IsRightAssoc t) :
    subst (fun _ => .var 0) t = rightChain t.len := by
  induction t with
  | var _ => rfl
  | mul t₁ t₂ _ ih₂ =>
    cases t₁ with
    | mul _ _ => exact False.elim hra
    | var _ =>
      have hpos := t₂.len_pos
      have h2 := ih₂ hra
      simp only [subst, Term.len]
      cases hlen : t₂.len with
      | zero => omega
      | succ k =>
        rw [hlen] at h2
        rw [h2]
        have hadd : 1 + (k + 1) = k + 2 := by omega
        rw [hadd]
        rfl

theorem subst_const_leftAssoc (t : Term) (hla : IsLeftAssoc t) :
    subst (fun _ => .var 0) t = leftChain t.len := by
  induction t with
  | var _ => rfl
  | mul t₁ t₂ ih₁ _ =>
    cases t₂ with
    | mul _ _ => exact False.elim hla
    | var _ =>
      have hpos := t₁.len_pos
      have h1 := ih₁ hla
      simp only [subst, Term.len]
      cases hlen : t₁.len with
      | zero => omega
      | succ k =>
        rw [hlen] at h1
        rw [h1]
        rfl

theorem rightChain_ctx {m n : Nat} (hm : 1 ≤ m) (hle : m ≤ n) :
    ∃ c : Ctx, c.fill (rightChain m) = rightChain n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact ⟨.hole, rfl⟩
    · have hle' : m ≤ k := by omega
      rcases ih hle' with ⟨c, hc⟩
      cases k with
      | zero => omega
      | succ j =>
        exact ⟨.mulR (.var 0) c, by simp [Ctx.fill, hc, rightChain]⟩

theorem leftChain_ctx {m n : Nat} (hm : 1 ≤ m) (hle : m ≤ n) :
    ∃ c : Ctx, c.fill (leftChain m) = leftChain n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact ⟨.hole, rfl⟩
    · have hle' : m ≤ k := by omega
      rcases ih hle' with ⟨c, hc⟩
      cases k with
      | zero => omega
      | succ j =>
        exact ⟨.mulL c (.var 0), by simp [Ctx.fill, hc, leftChain]⟩

/-- Core unary-projection lemma: any rule between two right-associated terms
    in a terminating TRS must be strictly length-decreasing. -/
theorem rightAssoc_rule_len_gt {R : Term → Term → Prop} (hterm : Terminating R)
    {l r : Term} (hr : R l r) (hl : IsRightAssoc l) (hrr : IsRightAssoc r) :
    l.len > r.len := by
  apply Classical.byContradiction
  intro hle
  have hle' : l.len ≤ r.len := Nat.le_of_not_lt hle
  have hstep : Step R (rightChain l.len) (rightChain r.len) := by
    rw [← subst_const_rightAssoc l hl, ← subst_const_rightAssoc r hrr]
    exact Step.root (fun _ => .var 0) hr
  rcases rightChain_ctx l.len_pos hle' with ⟨c, hc⟩
  rw [← hc] at hstep
  exact not_terminating_of_subterm_step hstep hterm

/-- Symmetric unary-projection lemma for left-associated terms. -/
theorem leftAssoc_rule_len_gt {R : Term → Term → Prop} (hterm : Terminating R)
    {l r : Term} (hr : R l r) (hl : IsLeftAssoc l) (hrr : IsLeftAssoc r) :
    l.len > r.len := by
  apply Classical.byContradiction
  intro hle
  have hle' : l.len ≤ r.len := Nat.le_of_not_lt hle
  have hstep : Step R (leftChain l.len) (leftChain r.len) := by
    rw [← subst_const_leftAssoc l hl, ← subst_const_leftAssoc r hrr]
    exact Step.root (fun _ => .var 0) hr
  rcases leftChain_ctx l.len_pos hle' with ⟨c, hc⟩
  rw [← hc] at hstep
  exact not_terminating_of_subterm_step hstep hterm

/-! ### Characterization of Associativity Rules and Normal Forms -/

def IsLeftToRightAssoc (l r : Term) : Prop :=
  ∃ x y z : Nat, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    l = .mul (.mul (.var x) (.var y)) (.var z) ∧
    r = .mul (.var x) (.mul (.var y) (.var z))

def IsRightToLeftAssoc (l r : Term) : Prop :=
  ∃ x y z : Nat, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    l = .mul (.var x) (.mul (.var y) (.var z)) ∧
    r = .mul (.mul (.var x) (.var y)) (.var z)

def IsAssocRule (l r : Term) : Prop :=
  IsLeftToRightAssoc l r ∨ IsRightToLeftAssoc l r

def subst3 (x y z : Nat) (a b c : Term) : Nat → Term :=
  fun v => if v = x then a else if v = y then b else if v = z then c else .var v

theorem subst3_x {x y z : Nat} (a b c : Term) : subst3 x y z a b c x = a := by
  simp [subst3]

theorem subst3_y {x y z : Nat} (hxy : x ≠ y) (a b c : Term) : subst3 x y z a b c y = b := by
  simp [subst3, Ne.symm hxy]

theorem subst3_z {x y z : Nat} (hxz : x ≠ z) (hyz : y ≠ z) (a b c : Term) :
    subst3 x y z a b c z = c := by
  simp [subst3, Ne.symm hxz, Ne.symm hyz]

theorem normalForm_isRightAssoc_of_leftAssoc_rule {R : Term → Term → Prop}
    {x y z : Nat} {r : Term} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hrule : R (.mul (.mul (.var x) (.var y)) (.var z)) r)
    {t : Term} (hnf : NormalForm R t) : IsRightAssoc t := by
  induction t with
  | var _ => trivial
  | mul t₁ t₂ _ ih₂ =>
    cases t₁ with
    | var _ =>
      exact ih₂ (fun u hu => hnf _ (Step.mulR hu))
    | mul a b =>
      exfalso
      let σ := subst3 x y z a b t₂
      have heq : subst σ (.mul (.mul (.var x) (.var y)) (.var z)) = .mul (.mul a b) t₂ := by
        simp [subst, σ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
      have hstep : Step R (.mul (.mul a b) t₂) (subst σ r) := by
        rw [← heq]
        exact Step.root σ hrule
      exact hnf _ hstep

theorem normalForm_isLeftAssoc_of_rightAssoc_rule {R : Term → Term → Prop}
    {x y z : Nat} {r : Term} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hrule : R (.mul (.var x) (.mul (.var y) (.var z))) r)
    {t : Term} (hnf : NormalForm R t) : IsLeftAssoc t := by
  induction t with
  | var _ => trivial
  | mul t₁ t₂ ih₁ _ =>
    cases t₂ with
    | var _ =>
      exact ih₁ (fun u hu => hnf _ (Step.mulL hu))
    | mul a b =>
      exfalso
      let σ := subst3 x y z t₁ a b
      have heq : subst σ (.mul (.var x) (.mul (.var y) (.var z))) = .mul t₁ (.mul a b) := by
        simp [subst, σ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
      have hstep : Step R (.mul t₁ (.mul a b)) (subst σ r) := by
        rw [← heq]
        exact Step.root σ hrule
      exact hnf _ hstep

theorem len_le_two_of_right_and_left_assoc {t : Term}
    (hra : IsRightAssoc t) (hla : IsLeftAssoc t) : t.len ≤ 2 := by
  cases t with
  | var _ => simp [Term.len]
  | mul t₁ t₂ =>
    cases t₁ with
    | mul _ _ => exact False.elim hra
    | var _ =>
      cases t₂ with
      | mul _ _ => exact False.elim hla
      | var _ => simp [Term.len]

/-! ### Matching Analysis -/

theorem mul_var_eq_subst {l : Term} {σ : Nat → Term} {a b : Nat}
    (hab : a ≠ b) (hnotvar : ∀ v, l ≠ .var v)
    (heq : subst σ l = .mul (.var a) (.var b)) :
    ∃ x y, x ≠ y ∧ l = .mul (.var x) (.var y) := by
  cases l with
  | var v => exact False.elim (hnotvar v rfl)
  | mul l₁ l₂ =>
    simp [subst] at heq
    rcases heq with ⟨h₁, h₂⟩
    cases l₁ with
    | mul _ _ => simp [subst] at h₁
    | var x =>
      cases l₂ with
      | mul _ _ => simp [subst] at h₂
      | var y =>
        refine ⟨x, y, ?_, rfl⟩
        intro hxy
        subst hxy
        simp [subst] at h₁ h₂
        have heqv : Term.var a = Term.var b := h₁.symm.trans h₂
        cases heqv
        exact hab rfl

theorem left_assoc_match {R : Term → Term → Prop} (hterm : Terminating R)
    (hnf01 : NormalForm R (.mul (.var 0) (.var 1)))
    {l r : Term} (hr : R l r) {σ : Nat → Term}
    (heq : subst σ l = .mul (.mul (.var 0) (.var 1)) (.var 2)) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ l = .mul (.mul (.var x) (.var y)) (.var z) := by
  cases l with
  | var v => exact False.elim (no_var_lhs hterm v r hr)
  | mul l₁ l₂ =>
    simp [subst] at heq
    rcases heq with ⟨h₁, h₂⟩
    cases l₂ with
    | mul _ _ => simp [subst] at h₂
    | var z =>
      cases l₁ with
      | var x =>
        simp [subst] at h₁ h₂
        by_cases hxz : x = z
        · subst hxz
          rw [h₁] at h₂
          cases h₂
        · exfalso
          let τ : Nat → Term := fun v => if v = x then .var 0 else .var 1
          have hstep : Step R (.mul (.var 0) (.var 1)) (subst τ r) := by
            have hsub : subst τ (.mul (.var x) (.var z)) = .mul (.var 0) (.var 1) := by
              simp [subst, τ, Ne.symm hxz]
            rw [← hsub]
            exact Step.root τ hr
          exact hnf01 _ hstep
      | mul l₁₁ l₁₂ =>
        simp [subst] at h₁
        rcases h₁ with ⟨h₁₁, h₁₂⟩
        cases l₁₁ with
        | mul _ _ => simp [subst] at h₁₁
        | var x =>
          cases l₁₂ with
          | mul _ _ => simp [subst] at h₁₂
          | var y =>
            simp [subst] at h₁₁ h₁₂ h₂
            refine ⟨x, y, z, ?_, ?_, ?_, rfl⟩
            · intro h; subst h; rw [h₁₁] at h₁₂; cases h₁₂
            · intro h; subst h; rw [h₁₁] at h₂; cases h₂
            · intro h; subst h; rw [h₁₂] at h₂; cases h₂

theorem right_assoc_match {R : Term → Term → Prop} (hterm : Terminating R)
    (hnf01 : NormalForm R (.mul (.var 0) (.var 1)))
    {l r : Term} (hr : R l r) {σ : Nat → Term}
    (heq : subst σ l = .mul (.var 0) (.mul (.var 1) (.var 2))) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ l = .mul (.var x) (.mul (.var y) (.var z)) := by
  cases l with
  | var v => exact False.elim (no_var_lhs hterm v r hr)
  | mul l₁ l₂ =>
    simp [subst] at heq
    rcases heq with ⟨h₁, h₂⟩
    cases l₁ with
    | mul _ _ => simp [subst] at h₁
    | var x =>
      cases l₂ with
      | var z =>
        simp [subst] at h₁ h₂
        by_cases hxz : x = z
        · subst hxz
          rw [h₁] at h₂
          cases h₂
        · exfalso
          let τ : Nat → Term := fun v => if v = x then .var 0 else .var 1
          have hstep : Step R (.mul (.var 0) (.var 1)) (subst τ r) := by
            have hsub : subst τ (.mul (.var x) (.var z)) = .mul (.var 0) (.var 1) := by
              simp [subst, τ, Ne.symm hxz]
            rw [← hsub]
            exact Step.root τ hr
          exact hnf01 _ hstep
      | mul l₂₁ l₂₂ =>
        simp [subst] at h₂
        rcases h₂ with ⟨h₂₁, h₂₂⟩
        cases l₂₁ with
        | mul _ _ => simp [subst] at h₂₁
        | var y =>
          cases l₂₂ with
          | mul _ _ => simp [subst] at h₂₂
          | var z =>
            simp [subst] at h₁ h₂₁ h₂₂
            refine ⟨x, y, z, ?_, ?_, ?_, rfl⟩
            · intro h; subst h; rw [h₁] at h₂₁; cases h₂₁
            · intro h; subst h; rw [h₁] at h₂₂; cases h₂₂
            · intro h; subst h; rw [h₂₁] at h₂₂; cases h₂₂

theorem nf_12_of_nf_01 {R : Term → Term → Prop}
    (hnf01 : NormalForm R (.mul (.var 0) (.var 1))) :
    NormalForm R (.mul (.var 1) (.var 2)) := by
  intro t hstep
  let σ : Nat → Term := fun v => if v = 1 then .var 0 else if v = 2 then .var 1 else .var v
  have hsub := Step.subst_closed σ hstep
  simp [subst, σ] at hsub
  exact hnf01 _ hsub

/-- Extracting a root rule from a step on `(var 0 · var 1)`. -/
theorem step_01_gives_rule {R : Term → Term → Prop} (hterm : Terminating R)
    {t : Term} (hstep : Step R (.mul (.var 0) (.var 1)) t) :
    ∃ x y r, x ≠ y ∧ R (.mul (.var x) (.var y)) r := by
  have hgen : ∀ s, Step R s t → s = .mul (.var 0) (.var 1) →
      ∃ x y r, x ≠ y ∧ R (.mul (.var x) (.var y)) r := by
    intro s hs heq
    cases hs with
    | root σ hr =>
      rename_i l r
      have hnv : ∀ v, l ≠ .var v := fun v hlv => by subst hlv; exact no_var_lhs hterm v r hr
      rcases mul_var_eq_subst (by decide : (0 : Nat) ≠ 1) hnv heq with ⟨x, y, hxy, rfl⟩
      exact ⟨x, y, r, hxy, hr⟩
    | mulL hs' =>
      cases heq
      exact False.elim (var_normalForm hterm 0 _ hs')
    | mulR hs' =>
      cases heq
      exact False.elim (var_normalForm hterm 1 _ hs')
  exact hgen _ hstep rfl

/-- Extracting a root rule from a step on `(var 0 · var 1) · var 2`. -/
theorem step_left_assoc_gives_rule {R : Term → Term → Prop} (hterm : Terminating R)
    (hnf01 : NormalForm R (.mul (.var 0) (.var 1)))
    {t : Term} (hstep : Step R (.mul (.mul (.var 0) (.var 1)) (.var 2)) t) :
    ∃ x y z r, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R (.mul (.mul (.var x) (.var y)) (.var z)) r := by
  have hgen : ∀ s, Step R s t → s = .mul (.mul (.var 0) (.var 1)) (.var 2) →
      ∃ x y z r, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R (.mul (.mul (.var x) (.var y)) (.var z)) r := by
    intro s hs heq
    cases hs with
    | root σ hr =>
      rename_i l r
      rcases left_assoc_match hterm hnf01 hr heq with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      exact ⟨x, y, z, r, hxy, hxz, hyz, hr⟩
    | mulL hs' =>
      cases heq
      exact False.elim (hnf01 _ hs')
    | mulR hs' =>
      cases heq
      exact False.elim (var_normalForm hterm 2 _ hs')
  exact hgen _ hstep rfl

/-- Extracting a root rule from a step on `var 0 · (var 1 · var 2)`. -/
theorem step_right_assoc_gives_rule {R : Term → Term → Prop} (hterm : Terminating R)
    (hnf01 : NormalForm R (.mul (.var 0) (.var 1)))
    {t : Term} (hstep : Step R (.mul (.var 0) (.mul (.var 1) (.var 2))) t) :
    ∃ x y z r, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R (.mul (.var x) (.mul (.var y) (.var z))) r := by
  have hgen : ∀ s, Step R s t → s = .mul (.var 0) (.mul (.var 1) (.var 2)) →
      ∃ x y z r, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R (.mul (.var x) (.mul (.var y) (.var z))) r := by
    intro s hs heq
    cases hs with
    | root σ hr =>
      rename_i l r
      rcases right_assoc_match hterm hnf01 hr heq with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      exact ⟨x, y, z, r, hxy, hxz, hyz, hr⟩
    | mulL hs' =>
      cases heq
      exact False.elim (var_normalForm hterm 0 _ hs')
    | mulR hs' =>
      cases heq
      exact False.elim (nf_12_of_nf_01 hnf01 _ hs')
  exact hgen _ hstep rfl

/-! ### Right- and Left-Association Normalization (for Theorem C) -/

/-- Left-nesting weight: strictly decreases under `(a · b) · c ↦ a · (b · c)`. -/
def Term.leftWeight : Term → Nat
  | .var _ => 0
  | .mul a b => a.len + a.leftWeight + b.leftWeight

/-- Right-nesting weight: strictly decreases under `a · (b · c) ↦ (a · b) · c`. -/
def Term.rightWeight : Term → Nat
  | .var _ => 0
  | .mul a b => b.len + a.rightWeight + b.rightWeight

/-- Right-associate any term while preserving length. -/
def toRightAssoc : Term → Term
  | .var x => .var x
  | .mul (.var x) t₂ => .mul (.var x) (toRightAssoc t₂)
  | .mul (.mul a b) c => toRightAssoc (.mul a (.mul b c))
termination_by t => t.leftWeight
decreasing_by
  · simp [Term.leftWeight, Term.len]
  · simp [Term.leftWeight, Term.len]; have := a.len_pos; omega

/-- Left-associate any term while preserving length. -/
def toLeftAssoc : Term → Term
  | .var x => .var x
  | .mul t₁ (.var x) => .mul (toLeftAssoc t₁) (.var x)
  | .mul a (.mul b c) => toLeftAssoc (.mul (.mul a b) c)
termination_by t => t.rightWeight
decreasing_by
  · simp [Term.rightWeight, Term.len]
  · simp [Term.rightWeight, Term.len]; have := c.len_pos; omega

theorem toRightAssoc_isRightAssoc (t : Term) : IsRightAssoc (toRightAssoc t) := by
  induction h : t.leftWeight using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | var x => simp [toRightAssoc, IsRightAssoc]
    | mul t₁ t₂ =>
      cases t₁ with
      | var x =>
        simp only [toRightAssoc, IsRightAssoc]
        exact ih t₂.leftWeight (by rw [← h]; simp [Term.leftWeight, Term.len]) t₂ rfl
      | mul a b =>
        simp only [toRightAssoc]
        exact ih (Term.mul a (Term.mul b t₂)).leftWeight
          (by rw [← h]; simp [Term.leftWeight, Term.len]; have := a.len_pos; omega)
          (Term.mul a (Term.mul b t₂)) rfl

theorem toRightAssoc_len (t : Term) : (toRightAssoc t).len = t.len := by
  induction h : t.leftWeight using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | var x => simp [toRightAssoc]
    | mul t₁ t₂ =>
      cases t₁ with
      | var x =>
        simp only [toRightAssoc, Term.len]
        rw [ih t₂.leftWeight (by rw [← h]; simp [Term.leftWeight, Term.len]) t₂ rfl]
      | mul a b =>
        simp only [toRightAssoc]
        rw [ih (Term.mul a (Term.mul b t₂)).leftWeight
          (by rw [← h]; simp [Term.leftWeight, Term.len]; have := a.len_pos; omega)
          (Term.mul a (Term.mul b t₂)) rfl]
        simp [Term.len]; omega

theorem toRightAssoc_steps {R : Term → Term → Prop}
    {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hrule : R (.mul (.mul (.var x) (.var y)) (.var z)) (.mul (.var x) (.mul (.var y) (.var z))))
    (t : Term) : Steps R t (toRightAssoc t) := by
  induction h : t.leftWeight using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | var v => simp only [toRightAssoc]; exact Steps.refl _
    | mul t₁ t₂ =>
      cases t₁ with
      | var v =>
        simp only [toRightAssoc]
        exact Steps.mulR (ih t₂.leftWeight (by rw [← h]; simp [Term.leftWeight, Term.len]) t₂ rfl)
      | mul a b =>
        simp only [toRightAssoc]
        let σ := subst3 x y z a b t₂
        have hstep : Step R (.mul (.mul a b) t₂) (.mul a (.mul b t₂)) := by
          have hl : subst σ (.mul (.mul (.var x) (.var y)) (.var z)) = .mul (.mul a b) t₂ := by
            simp [subst, σ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          have hr : subst σ (.mul (.var x) (.mul (.var y) (.var z))) = .mul a (.mul b t₂) := by
            simp [subst, σ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          rw [← hl, ← hr]
          exact Step.root σ hrule
        exact Steps.head hstep (ih (Term.mul a (Term.mul b t₂)).leftWeight
          (by rw [← h]; simp [Term.leftWeight, Term.len]; have := a.len_pos; omega)
          (Term.mul a (Term.mul b t₂)) rfl)

theorem toLeftAssoc_isLeftAssoc (t : Term) : IsLeftAssoc (toLeftAssoc t) := by
  induction h : t.rightWeight using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | var x => simp [toLeftAssoc, IsLeftAssoc]
    | mul t₁ t₂ =>
      cases t₂ with
      | var x =>
        simp only [toLeftAssoc, IsLeftAssoc]
        exact ih t₁.rightWeight (by rw [← h]; simp [Term.rightWeight, Term.len]) t₁ rfl
      | mul b c =>
        simp only [toLeftAssoc]
        exact ih (Term.mul (Term.mul t₁ b) c).rightWeight
          (by rw [← h]; simp [Term.rightWeight, Term.len]; have := c.len_pos; omega)
          (Term.mul (Term.mul t₁ b) c) rfl

theorem toLeftAssoc_len (t : Term) : (toLeftAssoc t).len = t.len := by
  induction h : t.rightWeight using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | var x => simp [toLeftAssoc]
    | mul t₁ t₂ =>
      cases t₂ with
      | var x =>
        simp only [toLeftAssoc, Term.len]
        rw [ih t₁.rightWeight (by rw [← h]; simp [Term.rightWeight, Term.len]) t₁ rfl]
      | mul b c =>
        simp only [toLeftAssoc]
        rw [ih (Term.mul (Term.mul t₁ b) c).rightWeight
          (by rw [← h]; simp [Term.rightWeight, Term.len]; have := c.len_pos; omega)
          (Term.mul (Term.mul t₁ b) c) rfl]
        simp [Term.len]; omega

theorem toLeftAssoc_steps {R : Term → Term → Prop}
    {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hrule : R (.mul (.var x) (.mul (.var y) (.var z))) (.mul (.mul (.var x) (.var y)) (.var z)))
    (t : Term) : Steps R t (toLeftAssoc t) := by
  induction h : t.rightWeight using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | var v => simp only [toLeftAssoc]; exact Steps.refl _
    | mul t₁ t₂ =>
      cases t₂ with
      | var v =>
        simp only [toLeftAssoc]
        exact Steps.mulL (ih t₁.rightWeight (by rw [← h]; simp [Term.rightWeight, Term.len]) t₁ rfl)
      | mul b c =>
        simp only [toLeftAssoc]
        let σ := subst3 x y z t₁ b c
        have hstep : Step R (.mul t₁ (.mul b c)) (.mul (.mul t₁ b) c) := by
          have hl : subst σ (.mul (.var x) (.mul (.var y) (.var z))) = .mul t₁ (.mul b c) := by
            simp [subst, σ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          have hr : subst σ (.mul (.mul (.var x) (.var y)) (.var z)) = .mul (.mul t₁ b) c := by
            simp [subst, σ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          rw [← hl, ← hr]
          exact Step.root σ hrule
        exact Steps.head hstep (ih (Term.mul (Term.mul t₁ b) c).rightWeight
          (by rw [← h]; simp [Term.rightWeight, Term.len]; have := c.len_pos; omega)
          (Term.mul (Term.mul t₁ b) c) rfl)

/-! ### Main Structural Classification and Resolution of RTA Problem #57 -/

/-- Helper: in Case 2b (both `(0·1)·2` and `0·(1·2)` reducible), every rule has
    `l.len > r.len` and `r.len ≤ 2` (using only `RightReduced` + `Terminating`). -/
theorem case2b_len_gt {R : Term → Term → Prop}
    (hterm : Terminating R) (hrr : RightReduced R)
    (_hnf01 : NormalForm R (.mul (.var 0) (.var 1)))
    {x₁ y₁ z₁ : Nat} {r₁ : Term} (hxy₁ : x₁ ≠ y₁) (hxz₁ : x₁ ≠ z₁) (hyz₁ : y₁ ≠ z₁)
    (hrule₁ : R (.mul (.mul (.var x₁) (.var y₁)) (.var z₁)) r₁)
    {x₂ y₂ z₂ : Nat} {r₂ : Term} (hxy₂ : x₂ ≠ y₂) (hxz₂ : x₂ ≠ z₂) (hyz₂ : y₂ ≠ z₂)
    (hrule₂ : R (.mul (.var x₂) (.mul (.var y₂) (.var z₂))) r₂)
    {l r : Term} (hr : R l r) : l.len > r.len ∧ r.len ≤ 2 := by
  have hnfr : NormalForm R r := hrr l r hr
  have hrar : IsRightAssoc r := normalForm_isRightAssoc_of_leftAssoc_rule hxy₁ hxz₁ hyz₁ hrule₁ hnfr
  have hlar : IsLeftAssoc r := normalForm_isLeftAssoc_of_rightAssoc_rule hxy₂ hxz₂ hyz₂ hrule₂ hnfr
  have hrle2 : r.len ≤ 2 := len_le_two_of_right_and_left_assoc hrar hlar
  refine ⟨?_, hrle2⟩
  by_cases hl3 : 3 ≤ l.len
  · omega
  · have hlpos := l.len_pos
    cases l with
    | var v => exact False.elim (no_var_lhs hterm v r hr)
    | mul l₁ l₂ =>
      cases l₁ with
      | mul a₁ a₂ =>
        simp [Term.len] at hl3
        have := a₁.len_pos; have := a₂.len_pos; have := l₂.len_pos; omega
      | var a =>
        cases l₂ with
        | mul b₁ b₂ =>
          simp [Term.len] at hl3
          have := b₁.len_pos; have := b₂.len_pos; omega
        | var b =>
          -- l = var a · var b (len 2)
          have hll : (Term.mul (.var a) (.var b)).len = 2 := rfl
          by_cases hr2 : r.len = 2
          · exfalso
            -- r also has len 2, so r = var c · var d; substituting all vars by var 0 loops!
            cases r with
            | var _ => simp [Term.len] at hr2
            | mul r₁' r₂' =>
              cases r₁' with
              | mul _ _ => exact False.elim hrar
              | var c =>
                cases r₂' with
                | mul _ _ => exact False.elim hlar
                | var d =>
                  have hloop : Step R (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)) := by
                    have h := Step.root (fun _ => .var 0) hr
                    simpa [subst] using h
                  exact not_terminating_of_subterm_step (c := .hole) hloop hterm
          · have hrpos := r.len_pos
            omega

/-- **Theorem B (Complete Structural Resolution of RTA Problem #57 for Plain TRSs):**
    For any reduced canonical plain TRS R over {·} (finite or infinite, without constants)
    presenting a semigroup theory, R falls into one of exactly four structural regimes,
    every rule satisfies `l.len ≥ r.len`, and every non-associativity rule satisfies `l.len > r.len`. -/
theorem rta57_plain_trs_structural
    {R : Term → Term → Prop}
    (hcan : Canonical R)
    (hred : Reduced R)
    (hsemi : IsSemigroupTheory R) :
    (∀ l r, R l r → l.len = 2 ∧ r.len = 1) ∨
    (∀ l r, R l r → l.len > r.len ∧ r.len ≤ 2) ∨
    ((∃ l r, R l r ∧ IsLeftToRightAssoc l r) ∧
      ∀ l r, R l r → ¬ IsLeftToRightAssoc l r → IsRightAssoc l ∧ IsRightAssoc r ∧ l.len > r.len) ∨
    ((∃ l r, R l r ∧ IsRightToLeftAssoc l r) ∧
      ∀ l r, R l r → ¬ IsRightToLeftAssoc l r → IsLeftAssoc l ∧ IsLeftAssoc r ∧ l.len > r.len) := by
  rcases hcan with ⟨hterm, hconf⟩
  rcases hred with ⟨hrr, hlr⟩
  by_cases hnf01 : NormalForm R (.mul (.var 0) (.var 1))
  · -- Case 2: var 0 · var 1 is irreducible
    by_cases hnfL : NormalForm R (.mul (.mul (.var 0) (.var 1)) (.var 2))
    · by_cases hnfR : NormalForm R (.mul (.var 0) (.mul (.var 1) (.var 2)))
      · -- Impossible: both (0·1)·2 and 0·(1·2) are normal forms
        exfalso
        have heq := unf_of_confluent hconf hsemi hnfL hnfR
        cases heq
      · -- Subcase 2a-R: (0·1)·2 is NF, 0·(1·2) is reducible
        right; right; right
        have hstepR : ∃ t, Step R (.mul (.var 0) (.mul (.var 1) (.var 2))) t := by
          apply Classical.byContradiction
          intro hno
          exact hnfR (fun t ht => hno ⟨t, ht⟩)
        rcases hstepR with ⟨t, ht⟩
        rcases step_right_assoc_gives_rule hterm hnf01 ht with ⟨x, y, z, r₀, hxy, hxz, hyz, hrule₀⟩
        -- Show r₀ = (var x · var y) · var z
        let σ012 := subst3 0 1 2 (.var x) (.var y) (.var z)
        have hconvxyz : Conv R (.mul (.mul (.var x) (.var y)) (.var z))
                               (.mul (.var x) (.mul (.var y) (.var z))) := by
          have h := Conv.subst_closed σ012 hsemi
          simpa [subst, σ012, subst3] using h
        have hnfLxyz : NormalForm R (.mul (.mul (.var x) (.var y)) (.var z)) := by
          intro u hu
          let τ := subst3 x y z (.var 0) (.var 1) (.var 2)
          have hsub := Step.subst_closed τ hu
          have heq : subst τ (.mul (.mul (.var x) (.var y)) (.var z)) =
                     .mul (.mul (.var 0) (.var 1)) (.var 2) := by
            simp [subst, τ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          rw [heq] at hsub
          exact hnfL _ hsub
        have hr₀_eq : r₀ = .mul (.mul (.var x) (.var y)) (.var z) := by
          have hconv_r₀ : Conv R r₀ (.mul (.mul (.var x) (.var y)) (.var z)) :=
            Conv.trans (Conv.symm (Conv.step (by simpa [subst_id] using Step.root Term.var hrule₀)))
                       (Conv.symm hconvxyz)
          exact unf_of_confluent hconf hconv_r₀ (hrr _ _ hrule₀) hnfLxyz
        subst hr₀_eq
        refine ⟨⟨_, _, hrule₀, ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩⟩, ?_⟩
        intro l r hr hnotassoc
        have hne : ¬ (l = .mul (.var x) (.mul (.var y) (.var z)) ∧
                      r = .mul (.mul (.var x) (.var y)) (.var z)) := by
          rintro ⟨rfl, rfl⟩
          exact hnotassoc ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩
        have hrule_other : (fun l' r' => R l' r' ∧ ¬ (l' = l ∧ r' = r))
            (.mul (.var x) (.mul (.var y) (.var z))) (.mul (.mul (.var x) (.var y)) (.var z)) :=
          ⟨hrule₀, fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩⟩
        have hl_la : IsLeftAssoc l :=
          normalForm_isLeftAssoc_of_rightAssoc_rule hxy hxz hyz hrule_other (hlr l r hr)
        have hr_la : IsLeftAssoc r :=
          normalForm_isLeftAssoc_of_rightAssoc_rule hxy hxz hyz hrule₀ (hrr l r hr)
        exact ⟨hl_la, hr_la, leftAssoc_rule_len_gt hterm hr hl_la hr_la⟩
    · by_cases hnfR : NormalForm R (.mul (.var 0) (.mul (.var 1) (.var 2)))
      · -- Subcase 2a-L: (0·1)·2 is reducible, 0·(1·2) is NF
        right; right; left
        have hstepL : ∃ t, Step R (.mul (.mul (.var 0) (.var 1)) (.var 2)) t := by
          apply Classical.byContradiction
          intro hno
          exact hnfL (fun t ht => hno ⟨t, ht⟩)
        rcases hstepL with ⟨t, ht⟩
        rcases step_left_assoc_gives_rule hterm hnf01 ht with ⟨x, y, z, r₀, hxy, hxz, hyz, hrule₀⟩
        let σ012 := subst3 0 1 2 (.var x) (.var y) (.var z)
        have hconvxyz : Conv R (.mul (.mul (.var x) (.var y)) (.var z))
                               (.mul (.var x) (.mul (.var y) (.var z))) := by
          have h := Conv.subst_closed σ012 hsemi
          simpa [subst, σ012, subst3] using h
        have hnfRxyz : NormalForm R (.mul (.var x) (.mul (.var y) (.var z))) := by
          intro u hu
          let τ := subst3 x y z (.var 0) (.var 1) (.var 2)
          have hsub := Step.subst_closed τ hu
          have heq : subst τ (.mul (.var x) (.mul (.var y) (.var z))) =
                     .mul (.var 0) (.mul (.var 1) (.var 2)) := by
            simp [subst, τ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          rw [heq] at hsub
          exact hnfR _ hsub
        have hr₀_eq : r₀ = .mul (.var x) (.mul (.var y) (.var z)) := by
          have hconv_r₀ : Conv R r₀ (.mul (.var x) (.mul (.var y) (.var z))) :=
            Conv.trans (Conv.symm (Conv.step (by simpa [subst_id] using Step.root Term.var hrule₀)))
                       hconvxyz
          exact unf_of_confluent hconf hconv_r₀ (hrr _ _ hrule₀) hnfRxyz
        subst hr₀_eq
        refine ⟨⟨_, _, hrule₀, ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩⟩, ?_⟩
        intro l r hr hnotassoc
        have hne : ¬ (l = .mul (.mul (.var x) (.var y)) (.var z) ∧
                      r = .mul (.var x) (.mul (.var y) (.var z))) := by
          rintro ⟨rfl, rfl⟩
          exact hnotassoc ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩
        have hrule_other : (fun l' r' => R l' r' ∧ ¬ (l' = l ∧ r' = r))
            (.mul (.mul (.var x) (.var y)) (.var z)) (.mul (.var x) (.mul (.var y) (.var z))) :=
          ⟨hrule₀, fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩⟩
        have hl_ra : IsRightAssoc l :=
          normalForm_isRightAssoc_of_leftAssoc_rule hxy hxz hyz hrule_other (hlr l r hr)
        have hr_ra : IsRightAssoc r :=
          normalForm_isRightAssoc_of_leftAssoc_rule hxy hxz hyz hrule₀ (hrr l r hr)
        exact ⟨hl_ra, hr_ra, rightAssoc_rule_len_gt hterm hr hl_ra hr_ra⟩
      · -- Subcase 2b: both (0·1)·2 and 0·(1·2) are reducible
        right; left
        have hstepL : ∃ t, Step R (.mul (.mul (.var 0) (.var 1)) (.var 2)) t := by
          apply Classical.byContradiction; intro h; exact hnfL (fun t ht => h ⟨t, ht⟩)
        have hstepR : ∃ t, Step R (.mul (.var 0) (.mul (.var 1) (.var 2))) t := by
          apply Classical.byContradiction; intro h; exact hnfR (fun t ht => h ⟨t, ht⟩)
        rcases hstepL with ⟨t₁, ht₁⟩
        rcases hstepR with ⟨t₂, ht₂⟩
        rcases step_left_assoc_gives_rule hterm hnf01 ht₁ with ⟨x₁, y₁, z₁, r₁, hxy₁, hxz₁, hyz₁, hrule₁⟩
        rcases step_right_assoc_gives_rule hterm hnf01 ht₂ with ⟨x₂, y₂, z₂, r₂, hxy₂, hxz₂, hyz₂, hrule₂⟩
        intro l r hr
        exact case2b_len_gt hterm hrr hnf01 hxy₁ hxz₁ hyz₁ hrule₁ hxy₂ hxz₂ hyz₂ hrule₂ hr
  · -- Case 1: var 0 · var 1 is reducible
    left
    have hstep01 : ∃ t, Step R (.mul (.var 0) (.var 1)) t := by
      apply Classical.byContradiction; intro h; exact hnf01 (fun t ht => h ⟨t, ht⟩)
    rcases hstep01 with ⟨t, ht⟩
    rcases step_01_gives_rule hterm ht with ⟨x, y, r₀, hxy, hrule₀⟩
    have hr₀_len : r₀.len = 1 := by
      have hnfr₀ := hrr _ _ hrule₀
      cases r₀ with
      | var _ => rfl
      | mul a b =>
        exfalso
        let σ : Nat → Term := fun v => if v = x then a else b
        have heq : subst σ (.mul (.var x) (.var y)) = .mul a b := by
          simp [subst, σ, Ne.symm hxy]
        have hstep : Step R (.mul a b) (subst σ (.mul a b)) :=
          Eq.subst (motive := fun u => Step R u (subst σ (.mul a b))) heq (Step.root σ hrule₀)
        exact hnfr₀ _ hstep
    intro l r hr
    by_cases heq : l = .mul (.var x) (.var y) ∧ r = r₀
    · rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, hr₀_len⟩
    · exfalso
      have hrule_other : (fun l' r' => R l' r' ∧ ¬ (l' = l ∧ r' = r)) (.mul (.var x) (.var y)) r₀ :=
        ⟨hrule₀, fun ⟨h1, h2⟩ => heq ⟨h1.symm, h2.symm⟩⟩
      have hlr_l := hlr l r hr
      cases l with
      | var v => exact no_var_lhs hterm v r hr
      | mul a b =>
        let σ : Nat → Term := fun v => if v = x then a else b
        have hsub : subst σ (.mul (.var x) (.var y)) = .mul a b := by
          simp [subst, σ, Ne.symm hxy]
        have hstep : Step (fun l' r' => R l' r' ∧ ¬ (l' = .mul a b ∧ r' = r)) (.mul a b) (subst σ r₀) :=
          Eq.subst (motive := fun u => Step (fun l' r' => R l' r' ∧ ¬ (l' = .mul a b ∧ r' = r)) u (subst σ r₀))
            hsub (Step.root σ hrule_other)
        exact hlr_l _ hstep

/-- **Theorem B (Main Resolution of RTA Open Problem #57):**
    In any reduced canonical plain TRS R over {·} (finite or infinite, without constants)
    presenting a semigroup theory:
    1. Every rule (l → r) ∈ R is length-non-increasing (`l.len ≥ r.len`, `l.size ≥ r.size`).
    2. Every rule (l → r) ∈ R other than associativity is strictly length-decreasing
       (`l.len > r.len`, `l.size > r.size`). -/
theorem rta57_plain_trs_reduced
    {R : Term → Term → Prop}
    (hcan : Canonical R)
    (hred : Reduced R)
    (hsemi : IsSemigroupTheory R) :
    (∀ l r, R l r → l.len ≥ r.len ∧ l.size ≥ r.size) ∧
    (∀ l r, R l r → ¬ IsAssocRule l r → l.len > r.len ∧ l.size > r.size) := by
  have hstruct := rta57_plain_trs_structural hcan hred hsemi
  have hlen_to_size_ge : ∀ l r : Term, l.len ≥ r.len → l.size ≥ r.size := by
    intro l r h; have h1 := l.size_eq_two_len_sub_one; have h2 := r.size_eq_two_len_sub_one; omega
  have hlen_to_size_gt : ∀ l r : Term, l.len > r.len → l.size > r.size := by
    intro l r h; have h1 := l.size_eq_two_len_sub_one; have h2 := r.size_eq_two_len_sub_one; omega
  rcases hstruct with h1 | h2 | ⟨_, h3⟩ | ⟨_, h4⟩
  · constructor
    · intro l r hr; rcases h1 l r hr with ⟨hl, hrr⟩; exact ⟨by omega, hlen_to_size_ge l r (by omega)⟩
    · intro l r hr _; rcases h1 l r hr with ⟨hl, hrr⟩; exact ⟨by omega, hlen_to_size_gt l r (by omega)⟩
  · constructor
    · intro l r hr; rcases h2 l r hr with ⟨hgt, _⟩; exact ⟨by omega, hlen_to_size_ge l r (by omega)⟩
    · intro l r hr _; rcases h2 l r hr with ⟨hgt, _⟩; exact ⟨hgt, hlen_to_size_gt l r hgt⟩
  · constructor
    · intro l r hr
      by_cases ha : IsLeftToRightAssoc l r
      · rcases ha with ⟨x, y, z, _, _, _, rfl, rfl⟩
        exact ⟨by simp [Term.len], by simp [Term.size]⟩
      · rcases h3 l r hr ha with ⟨_, _, hgt⟩
        exact ⟨by omega, hlen_to_size_ge l r (by omega)⟩
    · intro l r hr hna
      have hna' : ¬ IsLeftToRightAssoc l r := fun h => hna (Or.inl h)
      rcases h3 l r hr hna' with ⟨_, _, hgt⟩
      exact ⟨hgt, hlen_to_size_gt l r hgt⟩
  · constructor
    · intro l r hr
      by_cases ha : IsRightToLeftAssoc l r
      · rcases ha with ⟨x, y, z, _, _, _, rfl, rfl⟩
        exact ⟨by simp [Term.len], by simp [Term.size]⟩
      · rcases h4 l r hr ha with ⟨_, _, hgt⟩
        exact ⟨by omega, hlen_to_size_ge l r (by omega)⟩
    · intro l r hr hna
      have hna' : ¬ IsRightToLeftAssoc l r := fun h => hna (Or.inr h)
      rcases h4 l r hr hna' with ⟨_, _, hgt⟩
      exact ⟨hgt, hlen_to_size_gt l r hgt⟩

/-- **Theorem C (Right-Reducedness Alone Suffices for Length-Non-Increasing):**
    Even without left-reducedness, every canonical right-reduced plain TRS over {·}
    for a semigroup theory satisfies `l.len ≥ r.len` for every rule `l → r`. -/
theorem rta57_plain_trs_right_reduced
    {R : Term → Term → Prop}
    (hcan : Canonical R)
    (hrr : RightReduced R)
    (hsemi : IsSemigroupTheory R) :
    ∀ l r, R l r → l.len ≥ r.len := by
  rcases hcan with ⟨hterm, hconf⟩
  by_cases hnf01 : NormalForm R (.mul (.var 0) (.var 1))
  · by_cases hnfL : NormalForm R (.mul (.mul (.var 0) (.var 1)) (.var 2))
    · by_cases hnfR : NormalForm R (.mul (.var 0) (.mul (.var 1) (.var 2)))
      · exfalso; have heq := unf_of_confluent hconf hsemi hnfL hnfR; cases heq
      · -- 0·(1·2) → (0·1)·2 is in R
        have hstepR : ∃ t, Step R (.mul (.var 0) (.mul (.var 1) (.var 2))) t := by
          apply Classical.byContradiction; intro h; exact hnfR (fun t ht => h ⟨t, ht⟩)
        rcases hstepR with ⟨t, ht⟩
        rcases step_right_assoc_gives_rule hterm hnf01 ht with ⟨x, y, z, r₀, hxy, hxz, hyz, hrule₀⟩
        let σ012 := subst3 0 1 2 (.var x) (.var y) (.var z)
        have hconvxyz : Conv R (.mul (.mul (.var x) (.var y)) (.var z))
                               (.mul (.var x) (.mul (.var y) (.var z))) := by
          have h := Conv.subst_closed σ012 hsemi; simpa [subst, σ012, subst3] using h
        have hnfLxyz : NormalForm R (.mul (.mul (.var x) (.var y)) (.var z)) := by
          intro u hu
          let τ := subst3 x y z (.var 0) (.var 1) (.var 2)
          have hsub := Step.subst_closed τ hu
          have heq : subst τ (.mul (.mul (.var x) (.var y)) (.var z)) =
                     .mul (.mul (.var 0) (.var 1)) (.var 2) := by
            simp [subst, τ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          rw [heq] at hsub; exact hnfL _ hsub
        have hr₀_eq : r₀ = .mul (.mul (.var x) (.var y)) (.var z) := by
          have hconv_r₀ : Conv R r₀ (.mul (.mul (.var x) (.var y)) (.var z)) :=
            Conv.trans (Conv.symm (Conv.step (by simpa [subst_id] using Step.root Term.var hrule₀)))
                       (Conv.symm hconvxyz)
          exact unf_of_confluent hconf hconv_r₀ (hrr _ _ hrule₀) hnfLxyz
        subst hr₀_eq
        intro l r hr
        apply Classical.byContradiction
        intro hlt
        have hlt' : l.len < r.len := Nat.lt_of_not_ge hlt
        have hsteps_la : Steps R l (toLeftAssoc l) := toLeftAssoc_steps hxy hxz hyz hrule₀ l
        have hstep_lr : Steps R l r := Steps.single (by simpa [subst_id] using Step.root Term.var hr)
        rcases hconf l (toLeftAssoc l) r hsteps_la hstep_lr with ⟨u, hu1, hu2⟩
        have hru : r = u := normalForm_steps_eq (hrr l r hr) hu2
        subst hru
        have hsub_steps : Steps R (subst (fun _ => .var 0) (toLeftAssoc l))
                                  (subst (fun _ => .var 0) r) :=
          Steps.subst_closed (fun _ => .var 0) hu1
        have hr_la : IsLeftAssoc r :=
          normalForm_isLeftAssoc_of_rightAssoc_rule hxy hxz hyz hrule₀ (hrr l r hr)
        rw [subst_const_leftAssoc _ (toLeftAssoc_isLeftAssoc l), toLeftAssoc_len l,
            subst_const_leftAssoc r hr_la] at hsub_steps
        have hne : leftChain l.len ≠ leftChain r.len := by
          intro heq
          have h1 := congrArg Term.len heq
          rw [leftChain_len l.len_pos, leftChain_len r.len_pos] at h1
          omega
        have hplus : StepsPlus R (leftChain l.len) (leftChain r.len) :=
          Steps.to_stepsPlus_of_ne hsub_steps hne
        rcases leftChain_ctx l.len_pos (Nat.le_of_lt hlt') with ⟨c, hc⟩
        rw [← hc] at hplus
        exact not_terminating_of_subterm_stepsPlus hplus hterm
    · by_cases hnfR : NormalForm R (.mul (.var 0) (.mul (.var 1) (.var 2)))
      · -- (0·1)·2 → 0·(1·2) is in R
        have hstepL : ∃ t, Step R (.mul (.mul (.var 0) (.var 1)) (.var 2)) t := by
          apply Classical.byContradiction; intro h; exact hnfL (fun t ht => h ⟨t, ht⟩)
        rcases hstepL with ⟨t, ht⟩
        rcases step_left_assoc_gives_rule hterm hnf01 ht with ⟨x, y, z, r₀, hxy, hxz, hyz, hrule₀⟩
        let σ012 := subst3 0 1 2 (.var x) (.var y) (.var z)
        have hconvxyz : Conv R (.mul (.mul (.var x) (.var y)) (.var z))
                               (.mul (.var x) (.mul (.var y) (.var z))) := by
          have h := Conv.subst_closed σ012 hsemi; simpa [subst, σ012, subst3] using h
        have hnfRxyz : NormalForm R (.mul (.var x) (.mul (.var y) (.var z))) := by
          intro u hu
          let τ := subst3 x y z (.var 0) (.var 1) (.var 2)
          have hsub := Step.subst_closed τ hu
          have heq : subst τ (.mul (.var x) (.mul (.var y) (.var z))) =
                     .mul (.var 0) (.mul (.var 1) (.var 2)) := by
            simp [subst, τ, subst3_x, subst3_y hxy, subst3_z hxz hyz]
          rw [heq] at hsub; exact hnfR _ hsub
        have hr₀_eq : r₀ = .mul (.var x) (.mul (.var y) (.var z)) := by
          have hconv_r₀ : Conv R r₀ (.mul (.var x) (.mul (.var y) (.var z))) :=
            Conv.trans (Conv.symm (Conv.step (by simpa [subst_id] using Step.root Term.var hrule₀)))
                       hconvxyz
          exact unf_of_confluent hconf hconv_r₀ (hrr _ _ hrule₀) hnfRxyz
        subst hr₀_eq
        intro l r hr
        apply Classical.byContradiction
        intro hlt
        have hlt' : l.len < r.len := Nat.lt_of_not_ge hlt
        have hsteps_ra : Steps R l (toRightAssoc l) := toRightAssoc_steps hxy hxz hyz hrule₀ l
        have hstep_lr : Steps R l r := Steps.single (by simpa [subst_id] using Step.root Term.var hr)
        rcases hconf l (toRightAssoc l) r hsteps_ra hstep_lr with ⟨u, hu1, hu2⟩
        have hru : r = u := normalForm_steps_eq (hrr l r hr) hu2
        subst hru
        have hsub_steps : Steps R (subst (fun _ => .var 0) (toRightAssoc l))
                                  (subst (fun _ => .var 0) r) :=
          Steps.subst_closed (fun _ => .var 0) hu1
        have hr_ra : IsRightAssoc r :=
          normalForm_isRightAssoc_of_leftAssoc_rule hxy hxz hyz hrule₀ (hrr l r hr)
        rw [subst_const_rightAssoc _ (toRightAssoc_isRightAssoc l), toRightAssoc_len l,
            subst_const_rightAssoc r hr_ra] at hsub_steps
        have hne : rightChain l.len ≠ rightChain r.len := by
          intro heq
          have h1 := congrArg Term.len heq
          rw [rightChain_len l.len_pos, rightChain_len r.len_pos] at h1
          omega
        have hplus : StepsPlus R (rightChain l.len) (rightChain r.len) :=
          Steps.to_stepsPlus_of_ne hsub_steps hne
        rcases rightChain_ctx l.len_pos (Nat.le_of_lt hlt') with ⟨c, hc⟩
        rw [← hc] at hplus
        exact not_terminating_of_subterm_stepsPlus hplus hterm
      · -- Both reducible
        have hstepL : ∃ t, Step R (.mul (.mul (.var 0) (.var 1)) (.var 2)) t := by
          apply Classical.byContradiction; intro h; exact hnfL (fun t ht => h ⟨t, ht⟩)
        have hstepR : ∃ t, Step R (.mul (.var 0) (.mul (.var 1) (.var 2))) t := by
          apply Classical.byContradiction; intro h; exact hnfR (fun t ht => h ⟨t, ht⟩)
        rcases hstepL with ⟨t₁, ht₁⟩
        rcases hstepR with ⟨t₂, ht₂⟩
        rcases step_left_assoc_gives_rule hterm hnf01 ht₁ with ⟨x₁, y₁, z₁, r₁, hxy₁, hxz₁, hyz₁, hrule₁⟩
        rcases step_right_assoc_gives_rule hterm hnf01 ht₂ with ⟨x₂, y₂, z₂, r₂, hxy₂, hxz₂, hyz₂, hrule₂⟩
        intro l r hr
        have h := (case2b_len_gt hterm hrr hnf01 hxy₁ hxz₁ hyz₁ hrule₁ hxy₂ hxz₂ hyz₂ hrule₂ hr).1
        omega
  · -- Case 1: var 0 · var 1 is reducible
    have hstep01 : ∃ t, Step R (.mul (.var 0) (.var 1)) t := by
      apply Classical.byContradiction; intro h; exact hnf01 (fun t ht => h ⟨t, ht⟩)
    rcases hstep01 with ⟨t, ht⟩
    rcases step_01_gives_rule hterm ht with ⟨x, y, r₀, hxy, hrule₀⟩
    intro l r hr
    have hr_len : r.len = 1 := by
      have hnfr := hrr l r hr
      cases r with
      | var _ => rfl
      | mul a b =>
        exfalso
        let σ : Nat → Term := fun v => if v = x then a else b
        have heq : subst σ (.mul (.var x) (.var y)) = .mul a b := by
          simp [subst, σ, Ne.symm hxy]
        have hstep : Step R (.mul a b) (subst σ r₀) := by
          rw [← heq]
          exact Step.root σ hrule₀
        exact hnfr _ hstep
    cases l with
    | var v => exact False.elim (no_var_lhs hterm v r hr)
    | mul a b =>
      have ha := a.len_pos; have hb := b.len_pos
      simp [Term.len]; omega

/-! ==========================================================================
    PART 3: Tightness Witnesses — Necessity of Both Hypotheses (Theorem D)
    ========================================================================== -/

/-! ### Witness 1: Dropping "without constants" (Semigroup Presentation `ba → abb`) -/

/-- One-step string rewriting (ground associative rewriting with constants `0 = a, 1 = b`). -/
def StepSRS (R : List Nat → List Nat → Prop) (u v : List Nat) : Prop :=
  ∃ (l r p q : List Nat), R l r ∧ u = p ++ l ++ q ∧ v = p ++ r ++ q

/-- The single-rule string rewriting system `ba → abb` (`[1, 0] → [0, 1, 1]`). -/
def R_const (l r : List Nat) : Prop :=
  l = [1, 0] ∧ r = [0, 1, 1]

/-- Strictly monotone left-to-right interpretation proving termination of `ba → abb`. -/
def baStep (c x : Nat) : Nat :=
  if c = 0 then 3 * x else if c = 1 then x + 1 else x

def baEval : List Nat → Nat → Nat
  | [], x => x
  | c :: cs, x => baEval cs (baStep c x)

theorem baEval_append (u v : List Nat) (x : Nat) :
    baEval (u ++ v) x = baEval v (baEval u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (baStep c x)

theorem baStep_strictMono (c : Nat) {x y : Nat} (h : x < y) : baStep c x < baStep c y := by
  unfold baStep
  split
  · omega
  · split
    · omega
    · exact h

theorem baEval_strictMono (u : List Nat) {x y : Nat} (h : x < y) : baEval u x < baEval u y := by
  induction u generalizing x y with
  | nil => exact h
  | cons c cs ih => exact ih (baStep_strictMono c h)

theorem R_const_step_decreases {u v : List Nat} (h : StepSRS R_const u v) :
    baEval v 0 < baEval u 0 := by
  rcases h with ⟨l, r, p, q, ⟨rfl, rfl⟩, rfl, rfl⟩
  rw [baEval_append, baEval_append, baEval_append, baEval_append]
  apply baEval_strictMono q
  simp [baEval, baStep]
  omega

/-- **Theorem D1:** With constants (`a = 0, b = 1`), `ba → abb` is a terminating,
    length-increasing (`2 < 3`) associative (string) rewriting system. -/
theorem with_constants_length_increasing_witness :
    WellFounded (fun v u => StepSRS R_const u v) ∧
    (∃ l r, R_const l r ∧ l.length < r.length) ∧
    (∀ l r, R_const l r → ∀ v, ¬ StepSRS R_const r v) := by
  refine ⟨?_, ⟨[1, 0], [0, 1, 1], ⟨rfl, rfl⟩, by decide⟩, ?_⟩
  · exact Subrelation.wf (fun h => R_const_step_decreases h)
      (InvImage.wf (fun w => baEval w 0) Nat.lt_wfRel.wf)
  · rintro l r ⟨rfl, rfl⟩ v ⟨l', r', p, q, ⟨rfl, rfl⟩, heq, _⟩
    cases p with
    | nil => cases heq
    | cons a p₁ =>
      cases p₁ with
      | nil => cases heq
      | cons b p₂ =>
        cases p₂ with
        | nil => cases heq
        | cons c p₃ =>
          have hlen := congrArg List.length heq
          simp at hlen

/-! ### Witness 2: Dropping Associativity (Non-Semigroup TRS `(x·x)·x → x·(x·(x·x))`) -/

/-- The single-rule non-semigroup TRS over {·} without constants: `(x·x)·x → x·(x·(x·x))`. -/
def R_nonassoc (l r : Term) : Prop :=
  l = .mul (.mul (.var 0) (.var 0)) (.var 0) ∧
  r = .mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0)))

/-- Polynomial interpretation `Φ(var _) = 1`, `Φ(a · b) = 3 * Φ(a) + Φ(b)`. -/
def Term.phi : Term → Nat
  | .var _ => 1
  | .mul a b => 3 * a.phi + b.phi

theorem Term.phi_pos (t : Term) : 1 ≤ t.phi := by
  induction t with
  | var _ => exact Nat.le_refl 1
  | mul a b ih₁ ih₂ => simp [Term.phi]; omega

theorem R_nonassoc_step_decreases {s t : Term} (h : Step R_nonassoc s t) : t.phi < s.phi := by
  induction h with
  | root σ hr =>
    rcases hr with ⟨rfl, rfl⟩
    simp [subst, Term.phi]
    have := (σ 0).phi_pos
    omega
  | mulL _ ih => simp [Term.phi]; omega
  | mulR _ ih => simp [Term.phi]; omega

theorem R_nonassoc_terminating : Terminating R_nonassoc :=
  Subrelation.wf (fun h => R_nonassoc_step_decreases h) (InvImage.wf Term.phi Nat.lt_wfRel.wf)

/-- Newman's Lemma: a terminating locally confluent TRS is confluent. -/
def LocallyConfluent (R : Term → Term → Prop) : Prop :=
  ∀ t t₁ t₂, Step R t t₁ → Step R t t₂ → ∃ u, Steps R t₁ u ∧ Steps R t₂ u

theorem newman_lemma {R : Term → Term → Prop}
    (hterm : Terminating R) (hlc : LocallyConfluent R) : Confluent R := by
  intro t
  have hacc := hterm.apply t
  induction hacc with
  | intro t _ ih =>
    intro t₁ t₂ h₁ h₂
    have hfirst : ∀ a b, Steps R a b → a = b ∨ ∃ c, Step R a c ∧ Steps R c b := by
      intro a b hab
      induction hab with
      | refl => exact Or.inl rfl
      | tail _ hstep ihs =>
        rcases ihs with rfl | ⟨c, hac, hcb⟩
        · exact Or.inr ⟨_, hstep, Steps.refl _⟩
        · exact Or.inr ⟨c, hac, Steps.tail hcb hstep⟩
    rcases hfirst t t₁ h₁ with rfl | ⟨a, hta, ha₁⟩
    · exact ⟨t₂, h₂, Steps.refl t₂⟩
    · rcases hfirst t t₂ h₂ with rfl | ⟨b, htb, hb₂⟩
      · exact ⟨t₁, Steps.refl t₁, h₁⟩
      · rcases hlc t a b hta htb with ⟨c, hac, hbc⟩
        rcases ih a hta t₁ c ha₁ hac with ⟨d, h₁d, hcd⟩
        rcases ih b htb d t₂ (Steps.trans hbc hcd) hb₂ with ⟨e, hde, h₂e⟩
        exact ⟨e, Steps.trans h₁d hde, h₂e⟩

theorem R_nonassoc_locally_confluent : LocallyConfluent R_nonassoc := by
  intro t t₁ t₂ h₁ h₂
  induction h₁ generalizing t₂ with
  | root σ hr₁ =>
    rcases hr₁ with ⟨rfl, rfl⟩
    simp only [subst] at h₂ ⊢
    -- Helper: any step from (a·a)·a either is the root step or reduces one copy of a
    have hcase : ∀ s, Step R_nonassoc s t₂ →
        s = .mul (.mul (σ 0) (σ 0)) (σ 0) →
        ∃ u, Steps R_nonassoc (.mul (σ 0) (.mul (σ 0) (.mul (σ 0) (σ 0)))) u ∧ Steps R_nonassoc t₂ u := by
      intro s hs heq
      cases hs with
      | root τ hr₂ =>
        rcases hr₂ with ⟨rfl, rfl⟩
        simp only [subst] at heq ⊢
        injection heq with _ h0
        rw [h0]
        exact ⟨_, Steps.refl _, Steps.refl _⟩
      | mulL hs' =>
        cases heq
        rename_i s''
        have hcaseL : ∀ s', Step R_nonassoc s' s'' → s' = .mul (σ 0) (σ 0) →
            ∃ a', Step R_nonassoc (σ 0) a' ∧
              (s'' = .mul a' (σ 0) ∨ s'' = .mul (σ 0) a') := by
          intro s' hs'' heq'
          cases hs'' with
          | root τ hr₂ =>
            rcases hr₂ with ⟨rfl, rfl⟩
            simp only [subst] at heq'
            injection heq' with h1 h2
            rw [← h2] at h1
            have hlen := congrArg Term.len h1
            simp [Term.len] at hlen
            have := (τ 0).len_pos
            omega
          | mulL ha => cases heq'; exact ⟨_, ha, Or.inl rfl⟩
          | mulR ha => cases heq'; exact ⟨_, ha, Or.inr rfl⟩
        rcases hcaseL _ hs' rfl with ⟨a', ha', rfl | rfl⟩
        · refine ⟨.mul a' (.mul a' (.mul a' a')), ?_, ?_⟩
          · exact Steps.trans (Steps.mulL (Steps.single ha'))
              (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha'))
                (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha')) (Steps.mulR (Steps.single ha'))))))
          · have h1 : Steps R_nonassoc (.mul (.mul a' (σ 0)) (σ 0)) (.mul (.mul a' a') a') :=
              Steps.trans (Steps.mulL (Steps.mulR (Steps.single ha'))) (Steps.mulR (Steps.single ha'))
            have h2 : Step R_nonassoc (.mul (.mul a' a') a') (.mul a' (.mul a' (.mul a' a'))) := by
              have h := Step.root (fun _ => a') (show R_nonassoc _ _ from ⟨rfl, rfl⟩)
              simpa [subst] using h
            exact Steps.tail h1 h2
        · refine ⟨.mul a' (.mul a' (.mul a' a')), ?_, ?_⟩
          · exact Steps.trans (Steps.mulL (Steps.single ha'))
              (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha'))
                (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha')) (Steps.mulR (Steps.single ha'))))))
          · have h1 : Steps R_nonassoc (.mul (.mul (σ 0) a') (σ 0)) (.mul (.mul a' a') a') :=
              Steps.trans (Steps.mulL (Steps.mulL (Steps.single ha'))) (Steps.mulR (Steps.single ha'))
            have h2 : Step R_nonassoc (.mul (.mul a' a') a') (.mul a' (.mul a' (.mul a' a'))) := by
              have h := Step.root (fun _ => a') (show R_nonassoc _ _ from ⟨rfl, rfl⟩)
              simpa [subst] using h
            exact Steps.tail h1 h2
      | mulR ha =>
        cases heq
        rename_i a'
        refine ⟨.mul a' (.mul a' (.mul a' a')), ?_, ?_⟩
        · exact Steps.trans (Steps.mulL (Steps.single ha))
            (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha))
              (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha)) (Steps.mulR (Steps.single ha))))))
        · have h1 : Steps R_nonassoc (.mul (.mul (σ 0) (σ 0)) a') (.mul (.mul a' a') a') :=
            Steps.trans (Steps.mulL (Steps.mulL (Steps.single ha))) (Steps.mulL (Steps.mulR (Steps.single ha)))
          have h2 : Step R_nonassoc (.mul (.mul a' a') a') (.mul a' (.mul a' (.mul a' a'))) := by
            have h := Step.root (fun _ => a') (show R_nonassoc _ _ from ⟨rfl, rfl⟩)
            simpa [subst] using h
          exact Steps.tail h1 h2
    exact hcase _ h₂ rfl
  | mulL hs₁ ih =>
    rename_i s s' t'
    have hcase : ∀ u, Step R_nonassoc u t₂ → u = .mul s t' →
        ∃ w, Steps R_nonassoc (.mul s' t') w ∧ Steps R_nonassoc t₂ w := by
      intro u hu heq
      cases hu with
      | root τ hr₂ =>
        rcases hr₂ with ⟨rfl, rfl⟩
        simp only [subst] at heq ⊢
        cases heq
        have hcaseL : ∀ s₀, Step R_nonassoc s₀ s' → s₀ = .mul (τ 0) (τ 0) →
            ∃ a', Step R_nonassoc (τ 0) a' ∧
              (s' = .mul a' (τ 0) ∨ s' = .mul (τ 0) a') := by
          intro s₀ hs'' heq'
          cases hs'' with
          | root ρ hr₃ =>
            rcases hr₃ with ⟨rfl, rfl⟩
            simp only [subst] at heq'
            injection heq' with h1 h2
            rw [← h2] at h1
            have hlen := congrArg Term.len h1
            simp [Term.len] at hlen
            have := (ρ 0).len_pos
            omega
          | mulL ha => cases heq'; exact ⟨_, ha, Or.inl rfl⟩
          | mulR ha => cases heq'; exact ⟨_, ha, Or.inr rfl⟩
        rcases hcaseL _ hs₁ rfl with ⟨a', ha', rfl | rfl⟩
        · refine ⟨.mul a' (.mul a' (.mul a' a')), ?_, ?_⟩
          · have h1 : Steps R_nonassoc (.mul (.mul a' (τ 0)) (τ 0)) (.mul (.mul a' a') a') :=
              Steps.trans (Steps.mulL (Steps.mulR (Steps.single ha'))) (Steps.mulR (Steps.single ha'))
            have h2 : Step R_nonassoc (.mul (.mul a' a') a') (.mul a' (.mul a' (.mul a' a'))) := by
              have h := Step.root (fun _ => a') (show R_nonassoc _ _ from ⟨rfl, rfl⟩)
              simpa [subst] using h
            exact Steps.tail h1 h2
          · exact Steps.trans (Steps.mulL (Steps.single ha'))
              (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha'))
                (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha')) (Steps.mulR (Steps.single ha'))))))
        · refine ⟨.mul a' (.mul a' (.mul a' a')), ?_, ?_⟩
          · have h1 : Steps R_nonassoc (.mul (.mul (τ 0) a') (τ 0)) (.mul (.mul a' a') a') :=
              Steps.trans (Steps.mulL (Steps.mulL (Steps.single ha'))) (Steps.mulR (Steps.single ha'))
            have h2 : Step R_nonassoc (.mul (.mul a' a') a') (.mul a' (.mul a' (.mul a' a'))) := by
              have h := Step.root (fun _ => a') (show R_nonassoc _ _ from ⟨rfl, rfl⟩)
              simpa [subst] using h
            exact Steps.tail h1 h2
          · exact Steps.trans (Steps.mulL (Steps.single ha'))
              (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha'))
                (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ha')) (Steps.mulR (Steps.single ha'))))))
      | mulL hs₂ =>
        cases heq
        rcases ih _ hs₂ with ⟨w, hw₁, hw₂⟩
        exact ⟨.mul w t', Steps.mulL hw₁, Steps.mulL hw₂⟩
      | mulR ht₂ =>
        cases heq
        rename_i t''
        exact ⟨.mul s' t'', Steps.mulR (Steps.single ht₂), Steps.mulL (Steps.single hs₁)⟩
    exact hcase _ h₂ rfl
  | mulR ht₁ ih =>
    rename_i s t' t''
    have hcase : ∀ u, Step R_nonassoc u t₂ → u = .mul s t' →
        ∃ w, Steps R_nonassoc (.mul s t'') w ∧ Steps R_nonassoc t₂ w := by
      intro u hu heq
      cases hu with
      | root τ hr₂ =>
        rcases hr₂ with ⟨rfl, rfl⟩
        simp only [subst] at heq ⊢
        cases heq
        refine ⟨.mul t'' (.mul t'' (.mul t'' t'')), ?_, ?_⟩
        · have h1 : Steps R_nonassoc (.mul (.mul (τ 0) (τ 0)) t'') (.mul (.mul t'' t'') t'') :=
            Steps.trans (Steps.mulL (Steps.mulL (Steps.single ht₁))) (Steps.mulL (Steps.mulR (Steps.single ht₁)))
          have h2 : Step R_nonassoc (.mul (.mul t'' t'') t'') (.mul t'' (.mul t'' (.mul t'' t''))) := by
            have h := Step.root (fun _ => t'') (show R_nonassoc _ _ from ⟨rfl, rfl⟩)
            simpa [subst] using h
          exact Steps.tail h1 h2
        · exact Steps.trans (Steps.mulL (Steps.single ht₁))
            (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ht₁))
              (Steps.mulR (Steps.trans (Steps.mulL (Steps.single ht₁)) (Steps.mulR (Steps.single ht₁))))))
      | mulL hs₂ =>
        cases heq
        rename_i s'
        exact ⟨.mul s' t'', Steps.mulL (Steps.single hs₂), Steps.mulR (Steps.single ht₁)⟩
      | mulR ht₂ =>
        cases heq
        rcases ih _ ht₂ with ⟨w, hw₁, hw₂⟩
        exact ⟨.mul s w, Steps.mulR hw₁, Steps.mulR hw₂⟩
    exact hcase _ h₂ rfl

theorem R_nonassoc_reduced : Reduced R_nonassoc := by
  constructor
  · rintro l r ⟨rfl, rfl⟩ u hu
    have hno : ∀ t, IsRightAssoc t → ∀ v, ¬ Step R_nonassoc t v := by
      intro t hrat v hv
      induction hv with
      | root σ hr =>
        rcases hr with ⟨rfl, rfl⟩
        simp [subst, IsRightAssoc] at hrat
      | mulL h1 ih =>
        rename_i a a' b
        cases a with
        | mul _ _ => exact False.elim hrat
        | var x => exact var_normalForm R_nonassoc_terminating x _ h1
      | mulR h2 ih =>
        rename_i a b b'
        cases a with
        | mul _ _ => exact False.elim hrat
        | var _ => exact ih hrat
    exact hno _ (by simp [IsRightAssoc]) u hu
  · rintro l r ⟨rfl, rfl⟩ u hu
    let l0 := Term.mul (.mul (.var 0) (.var 0)) (.var 0)
    let r0 := Term.mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0)))
    have hgen : ∀ s v, Step (fun l' r' => R_nonassoc l' r' ∧ ¬ (l' = l0 ∧ r' = r0)) s v → False := by
      intro s v hv
      induction hv with
      | root σ hr => exact hr.2 ⟨hr.1.1, hr.1.2⟩
      | mulL _ ih => exact ih
      | mulR _ ih => exact ih
    exact hgen l0 u hu

/-- **Theorem D2:** Without associativity, `R_nonassoc = {(x·x)·x → x·(x·(x·x))}`
    is a reduced canonical plain TRS over {·} (without constants) that is
    strictly length-increasing (`|l| = 3 < 4 = |r|`). -/
theorem non_assoc_length_increasing_witness :
    Canonical R_nonassoc ∧ Reduced R_nonassoc ∧
    (∃ l r, R_nonassoc l r ∧ l.len < r.len) :=
  ⟨⟨R_nonassoc_terminating, newman_lemma R_nonassoc_terminating R_nonassoc_locally_confluent⟩,
   R_nonassoc_reduced,
   ⟨.mul (.mul (.var 0) (.var 0)) (.var 0),
    .mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 0))),
    ⟨rfl, rfl⟩, by decide⟩⟩

end RTA57

#print axioms RTA57.assoc_trs_strictly_length_decreasing
#print axioms RTA57.rta57_plain_trs_structural
#print axioms RTA57.rta57_plain_trs_reduced
#print axioms RTA57.rta57_plain_trs_right_reduced
#print axioms RTA57.with_constants_length_increasing_witness
#print axioms RTA57.non_assoc_length_increasing_witness
