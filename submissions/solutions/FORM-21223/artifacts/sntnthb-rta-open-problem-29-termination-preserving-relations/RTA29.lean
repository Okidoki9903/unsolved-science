/-
  Complete Formal Resolution of RTA Open Problem #29
  (Jean-Pierre Jouannaud, April 1991)

  Summary of RTA Open Problem #29:
    "Which is the coarsest relation such that its union with any rewrite
    relation preserves termination?"
    1. Fully invariant case: Which is the coarsest (maximal) fully invariant
       relation whose union with any terminating rewrite relation is terminating?
    2. Without full invariance: Is encompassment ("containment", the combination
       of subterm and subsumption) the coarsest relation which preserves
       termination (without full invariance)?

  Main Results Formalized Here (standalone Lean 4, zero external imports):
  - Part I (Fully invariant case, P_fi):
      For every signature Sigma with at least one ground term, the ground-subterm
      relation `GroundSubterm s t := ∀ σ, GroundSubst σ → StrictSubterm (subst σ s) (subst σ t)`
      is the UNIQUE coarsest (greatest) fully invariant relation whose union with
      every terminating rewrite relation is terminating.
      Exact dichotomy:
      * If Sigma has at least two distinct constants, `GroundSubterm = StrictSubterm`
        (so the strict subterm relation itself IS the unique coarsest relation,
        refuting the parenthetical claim in Problem #29).
      * If Sigma has a unique constant and at least one symbol of arity ≥ 1,
        `StrictSubterm` is strictly finer than `GroundSubterm`.
      * Even over signatures without constants, the variable-separation variants
        of strict subterm (both directions of the Remark) do NOT preserve
        termination when closed under instantiation.
  - Part II (Without full invariance, P):
      * `StrictEncompasses` preserves termination with every terminating rewrite relation.
      * `StrictEncompasses` is NOT maximal in P (for any signature,
        `StrictEncompasses ∪ {(var 1, var 0)}` is strictly coarser and still in P).
      * P has NO coarsest (greatest) element at all.
      * Even among renaming-invariant relations, over any signature with two distinct
        unary symbols `a, b`, P has NO coarsest (greatest) element:
        the renaming-closure R₀ of `(b(a(a(b(x)))), a(b(a(x))))` is in P,
        is not contained in `StrictEncompasses`, and `StrictEncompasses ∪ R₀`
        fails to preserve termination (witnessed by the terminating 1-rule TRS
        `a(b(a(x))) → b(a(a(b(b(x)))))`).
-/

namespace RTA29

/-! ### Section 1: Signatures, First-Order Terms, and Substitutions -/

structure Sig where
  Sym : Type
  arity : Sym → Nat

inductive Term (F : Sig) : Type where
  | var : Nat → Term F
  | app : (f : F.Sym) → (Fin (F.arity f) → Term F) → Term F

abbrev Subst (F : Sig) := Nat → Term F

def subst {F : Sig} (σ : Subst F) : Term F → Term F
  | .var x => σ x
  | .app f args => .app f (fun i => subst σ (args i))

def compSubst {F : Sig} (τ σ : Subst F) : Subst F :=
  fun x => subst τ (σ x)

theorem subst_id {F : Sig} : ∀ t : Term F, subst Term.var t = t
  | .var _ => rfl
  | .app f args => by
    simp only [subst]
    congr
    funext i
    exact subst_id (args i)

theorem subst_comp {F : Sig} (τ σ : Subst F) :
    ∀ t : Term F, subst τ (subst σ t) = subst (compSubst τ σ) t
  | .var _ => rfl
  | .app f args => by
    simp only [subst]
    congr
    funext i
    exact subst_comp τ σ (args i)

/-! ### Section 2: Term Size and Groundness -/

def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

theorem sumFin_le_of_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ _⟩) (ih (fun i => h i.succ))

theorem le_sumFin {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [sumFin]
      exact Nat.le_add_right _ _
    | succ j =>
      simp only [sumFin]
      exact Nat.le_trans (ih (fun m => f m.succ) j) (Nat.le_add_left _ _)

theorem sumFin_lt_of_le_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (i₀ : Fin n) (hlt : f i₀ < g i₀) :
    sumFin f < sumFin g := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    cases i₀ using Fin.cases with
    | zero =>
      simp only [sumFin]
      exact Nat.add_lt_add_of_lt_of_le hlt (sumFin_le_of_le (fun j => hle j.succ))
    | succ j =>
      simp only [sumFin]
      exact Nat.add_lt_add_of_le_of_lt (hle ⟨0, Nat.zero_lt_succ _⟩)
        (ih (fun m => hle m.succ) j hlt)

theorem sumFin_const {n : Nat} (c : Nat) : sumFin (n := n) (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [Nat.succ_mul, Nat.add_comm]

def size {F : Sig} : Term F → Nat
  | .var _ => 1
  | .app _ args => 1 + sumFin (fun i => size (args i))

theorem size_pos {F : Sig} : ∀ t : Term F, 1 ≤ size t
  | .var _ => Nat.le_refl 1
  | .app _ _ => Nat.le_add_right 1 _

theorem size_le_subst {F : Sig} (σ : Subst F) : ∀ t : Term F, size t ≤ size (subst σ t)
  | .var x => size_pos (σ x)
  | .app _ args => by
    simp only [size, subst]
    exact Nat.add_le_add_left (sumFin_le_of_le (fun i => size_le_subst σ (args i))) 1

inductive IsGround {F : Sig} : Term F → Prop where
  | app (f : F.Sym) (args : Fin (F.arity f) → Term F) :
      (∀ i, IsGround (args i)) → IsGround (.app f args)

def GroundSubst {F : Sig} (σ : Subst F) : Prop :=
  ∀ x, IsGround (σ x)

theorem subst_ground {F : Sig} (σ : Subst F) {t : Term F} (hg : IsGround t) :
    subst σ t = t := by
  induction hg with
  | app f args _ ih =>
    simp only [subst]
    congr
    funext i
    exact ih i

theorem isGround_subst_of_groundSubst {F : Sig} {σ : Subst F} (hσ : GroundSubst σ) :
    ∀ t : Term F, IsGround (subst σ t)
  | .var x => hσ x
  | .app f args => .app f (fun i => subst σ (args i)) (fun i => isGround_subst_of_groundSubst hσ (args i))

theorem groundSubst_comp {F : Sig} {τ σ : Subst F} (hτ : GroundSubst τ) :
    GroundSubst (compSubst τ σ) :=
  fun x => isGround_subst_of_groundSubst hτ (σ x)

/-! ### Section 3: Subterm, Rewrite Relations, and Termination -/

inductive SubtermEq {F : Sig} : Term F → Term F → Prop where
  | refl (t : Term F) : SubtermEq t t
  | step (f : F.Sym) (args : Fin (F.arity f) → Term F) (i : Fin (F.arity f)) (t : Term F) :
      SubtermEq (args i) t → SubtermEq (.app f args) t

def StrictSubterm {F : Sig} (s t : Term F) : Prop :=
  ∃ f args i, s = .app f args ∧ SubtermEq (args i) t

theorem subtermEq_trans {F : Sig} {s t u : Term F}
    (h1 : SubtermEq s t) (h2 : SubtermEq t u) : SubtermEq s u := by
  induction h1 with
  | refl _ => exact h2
  | step f args i _ _ ih => exact .step f args i u (ih h2)

theorem strictSubterm_to_subtermEq {F : Sig} {s t : Term F} (h : StrictSubterm s t) :
    SubtermEq s t := by
  rcases h with ⟨f, args, i, rfl, hsub⟩
  exact .step f args i t hsub

theorem subtermEq_size_le {F : Sig} {s t : Term F} (h : SubtermEq s t) : size t ≤ size s := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step f args i _ _ ih =>
    simp only [size]
    have hle : size (args i) ≤ sumFin (fun j => size (args j)) := le_sumFin (fun j => size (args j)) i
    omega

theorem strictSubterm_size_lt {F : Sig} {s t : Term F} (h : StrictSubterm s t) : size t < size s := by
  rcases h with ⟨f, args, i, rfl, hsub⟩
  have h1 := subtermEq_size_le hsub
  have h2 : size (args i) ≤ sumFin (fun j => size (args j)) := le_sumFin (fun j => size (args j)) i
  simp only [size]
  omega

theorem subtermEq_subst {F : Sig} (σ : Subst F) {s t : Term F} (h : SubtermEq s t) :
    SubtermEq (subst σ s) (subst σ t) := by
  induction h with
  | refl _ => exact .refl _
  | step f args i _ _ ih =>
    simp only [subst]
    exact .step f (fun j => subst σ (args j)) i (subst σ _) ih

theorem strictSubterm_subst {F : Sig} (σ : Subst F) {s t : Term F} (h : StrictSubterm s t) :
    StrictSubterm (subst σ s) (subst σ t) := by
  rcases h with ⟨f, args, i, rfl, hsub⟩
  exact ⟨f, fun j => subst σ (args j), i, rfl, subtermEq_subst σ hsub⟩

theorem subtermEq_isGround {F : Sig} {s t : Term F} (hg : IsGround s) (h : SubtermEq s t) :
    IsGround t := by
  induction h with
  | refl _ => exact hg
  | step f args i _ _ ih =>
    cases hg with
    | app _ _ hargs => exact ih (hargs i)

def ClosedUnderSubst {F : Sig} (R : Term F → Term F → Prop) : Prop :=
  ∀ s t σ, R s t → R (subst σ s) (subst σ t)

def ClosedUnderContext {F : Sig} (R : Term F → Term F → Prop) : Prop :=
  ∀ (f : F.Sym) (i : Fin (F.arity f)) (args₁ args₂ : Fin (F.arity f) → Term F),
    (∀ j, j ≠ i → args₁ j = args₂ j) → R (args₁ i) (args₂ i) →
    R (.app f args₁) (.app f args₂)

def IsRewriteRel {F : Sig} (R : Term F → Term F → Prop) : Prop :=
  ClosedUnderContext R ∧ ClosedUnderSubst R

def Terminating {F : Sig} (R : Term F → Term F → Prop) : Prop :=
  ∀ f : Nat → Term F, ¬ (∀ n, R (f n) (f (n + 1)))

def PreservesTerm {F : Sig} (R : Term F → Term F → Prop) : Prop :=
  ∀ S, IsRewriteRel S → Terminating S → Terminating (fun s t => R s t ∨ S s t)

/-! ### Section 4: General Termination-Preservation Criterion -/

theorem terminating_of_nat_measure {F : Sig} {R : Term F → Term F → Prop}
    (μ : Term F → Nat) (hdec : ∀ s t, R s t → μ t < μ s) : Terminating R := by
  intro f hstep
  have hge : ∀ k n, μ (f (n + k)) + k ≤ μ (f n) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have h1 := ih n
      have h2 := hdec (f (n + k)) (f (n + k + 1)) (hstep (n + k))
      have h3 : n + (k + 1) = n + k + 1 := by omega
      rw [h3]
      omega
  have h0 := hge (μ (f 0) + 1) 0
  omega

theorem not_terminating_of_cycle {F : Sig} {R : Term F → Term F → Prop}
    (t : Term F) (h : R t t) : ¬ Terminating R := by
  intro hterm
  exact hterm (fun _ => t) (fun _ => h)

theorem not_terminating_of_cycle2 {F : Sig} {R : Term F → Term F → Prop}
    (s t : Term F) (h1 : R s t) (h2 : R t s) : ¬ Terminating R := by
  intro hterm
  let f : Nat → Term F := fun n => if n % 2 = 0 then s else t
  apply hterm f
  intro n
  by_cases he : n % 2 = 0
  · have he1 : (n + 1) % 2 ≠ 0 := by omega
    simp [f, he, he1, h1]
  · have he1 : (n + 1) % 2 = 0 := by omega
    simp [f, he, he1, h2]

/-- General lifting lemma: if Q is a reflexive, transitive relation containing R,
    R is terminating, and Q semi-commutes with S (Q ∘ S ⊆ S ∘ Q),
    then R ∪ S is terminating whenever S is terminating. -/
theorem preservesTerm_of_semi_commute {F : Sig}
    {R Q S : Term F → Term F → Prop}
    (hQrefl : ∀ t, Q t t)
    (hQtrans : ∀ a b c, Q a b → Q b c → Q a c)
    (hRQ : ∀ a b, R a b → Q a b)
    (hRterm : Terminating R)
    (hcomm : ∀ a b c, Q a b → S b c → ∃ d, S a d ∧ Q d c)
    (hSterm : Terminating S) :
    Terminating (fun s t => R s t ∨ S s t) := by
  intro f hstep
  -- From any index n, there exists m ≥ n with Q (f n) (f m) and S (f m) (f (m + 1)).
  have nextS : ∀ n, ∃ m, Q (f n) (f m) ∧ S (f m) (f (m + 1)) := by
    intro n
    apply Classical.byContradiction
    intro hno
    -- If no such m exists, then from n onwards every step must be an R-step.
    have hallR : ∀ k, R (f (n + k)) (f (n + k + 1)) ∧ Q (f n) (f (n + k)) := by
      intro k
      induction k with
      | zero =>
        have hq : Q (f n) (f n) := hQrefl (f n)
        cases hstep n with
        | inl hr => exact ⟨hr, hq⟩
        | inr hs => exact False.elim (hno ⟨n, hq, hs⟩)
      | succ k ih =>
        have hq : Q (f n) (f (n + k + 1)) := hQtrans _ _ _ ih.2 (hRQ _ _ ih.1)
        cases hstep (n + k + 1) with
        | inl hr => exact ⟨hr, hq⟩
        | inr hs => exact False.elim (hno ⟨n + k + 1, hq, hs⟩)
    exact hRterm (fun k => f (n + k)) (fun k => (hallR k).1)
  -- Construct an infinite S-sequence together with indices into f.
  have stepChoice : ∀ p : Term F × Nat, Q p.1 (f p.2) →
      ∃ p' : Term F × Nat, S p.1 p'.1 ∧ Q p'.1 (f p'.2) := by
    intro ⟨t, n⟩ hq
    rcases nextS n with ⟨m, hqnm, hsm⟩
    have hqm : Q t (f m) := hQtrans t (f n) (f m) hq hqnm
    rcases hcomm t (f m) (f (m + 1)) hqm hsm with ⟨w, hstw, hqw⟩
    exact ⟨(w, m + 1), hstw, hqw⟩
  let nextPair : (p : { p : Term F × Nat // Q p.1 (f p.2) }) →
      { p' : { p : Term F × Nat // Q p.1 (f p.2) } // S p.1.1 p'.1.1 } :=
    fun p =>
      let h := stepChoice p.1 p.2
      ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩
  let seq : Nat → { p : Term F × Nat // Q p.1 (f p.2) } :=
    Nat.rec ⟨(f 0, 0), hQrefl (f 0)⟩ (fun _ prev => (nextPair prev).1)
  apply hSterm (fun k => (seq k).1.1)
  intro k
  exact (nextPair (seq k)).2

theorem subtermEq_semi_commute {F : Sig} {S : Term F → Term F → Prop}
    (hctx : ClosedUnderContext S) {a b c : Term F}
    (hsub : SubtermEq a b) (hS : S b c) : ∃ d, S a d ∧ SubtermEq d c := by
  induction hsub with
  | refl _ => exact ⟨c, hS, .refl c⟩
  | step f args i _ _ ih =>
    rcases ih hS with ⟨d, hSd, hsubd⟩
    let args' : Fin (F.arity f) → Term F :=
      fun j => if h : j = i then d else args j
    have hneq : ∀ j, j ≠ i → args j = args' j := by
      intro j hji
      simp [args', hji]
    have heqi : args' i = d := by simp [args']
    have hSapp : S (.app f args) (.app f args') := by
      apply hctx f i args args' hneq
      rw [heqi]
      exact hSd
    exact ⟨.app f args', hSapp, .step f args' i c (by rw [heqi]; exact hsubd)⟩

theorem strictSubterm_preservesTerm {F : Sig} :
    PreservesTerm (StrictSubterm (F := F)) := by
  intro S ⟨hctx, _⟩ hSterm
  exact preservesTerm_of_semi_commute
    SubtermEq.refl
    (fun _ _ _ => subtermEq_trans)
    (fun _ _ => strictSubterm_to_subtermEq)
    (terminating_of_nat_measure size (fun _ _ => strictSubterm_size_lt))
    (fun _ _ _ => subtermEq_semi_commute hctx)
    hSterm

/-! ### Section 5: Ground-Subterm Relation and Exact Resolution of Question 1 -/

def GroundSubterm {F : Sig} (s t : Term F) : Prop :=
  ∀ σ : Subst F, GroundSubst σ → StrictSubterm (subst σ s) (subst σ t)

theorem groundSubterm_closedUnderSubst {F : Sig} :
    ClosedUnderSubst (GroundSubterm (F := F)) := by
  intro s t θ hst σ hσ
  rw [subst_comp, subst_comp]
  exact hst (compSubst σ θ) (groundSubst_comp hσ)

theorem strictSubterm_subset_groundSubterm {F : Sig} {s t : Term F}
    (h : StrictSubterm s t) : GroundSubterm s t :=
  fun σ _ => strictSubterm_subst σ h

theorem groundSubterm_preservesTerm {F : Sig} (hg : ∃ g : Term F, IsGround g) :
    PreservesTerm (GroundSubterm (F := F)) := by
  rcases hg with ⟨g, hgg⟩
  let σ₀ : Subst F := fun _ => g
  have hσ₀ : GroundSubst σ₀ := fun _ => hgg
  intro S hS hSterm f hstep
  apply strictSubterm_preservesTerm S hS hSterm (fun n => subst σ₀ (f n))
  intro n
  cases hstep n with
  | inl hgrd => exact Or.inl (hgrd σ₀ hσ₀)
  | inr hSn => exact Or.inr (hS.2 _ _ σ₀ hSn)

/-- Single-rule ground rewrite relation generated by `u → v`. -/
inductive GroundRuleStep {F : Sig} (u v : Term F) : Term F → Term F → Prop where
  | root : GroundRuleStep u v u v
  | ctx (f : F.Sym) (i : Fin (F.arity f)) (args₁ args₂ : Fin (F.arity f) → Term F) :
      (∀ j, j ≠ i → args₁ j = args₂ j) →
      GroundRuleStep u v (args₁ i) (args₂ i) →
      GroundRuleStep u v (.app f args₁) (.app f args₂)

theorem groundRuleStep_isRewriteRel {F : Sig} {u v : Term F}
    (hu : IsGround u) (hv : IsGround v) :
    IsRewriteRel (GroundRuleStep u v) := by
  refine ⟨?_, ?_⟩
  · intro f i args₁ args₂ hneq hstep
    exact .ctx f i args₁ args₂ hneq hstep
  · intro s t σ hstep
    induction hstep with
    | root =>
      rw [subst_ground σ hu, subst_ground σ hv]
      exact .root
    | ctx f i args₁ args₂ hneq _ ih =>
      simp only [subst]
      apply GroundRuleStep.ctx f i (fun j => subst σ (args₁ j)) (fun j => subst σ (args₂ j))
      · intro j hji
        rw [hneq j hji]
      · exact ih

/-- Number of occurrences of a term `u` in `w` (using classical decidable equality). -/
noncomputable def countOcc {F : Sig} (u : Term F) : Term F → Nat
  | .var x => @ite _ (.var x = u) (Classical.propDecidable _) 1 0
  | .app f args =>
      @ite _ (.app f args = u) (Classical.propDecidable _) 1 0 +
      sumFin (fun i => countOcc u (args i))

theorem countOcc_eq_zero_of_not_subtermEq {F : Sig} {u : Term F} :
    ∀ {w : Term F}, ¬ SubtermEq w u → countOcc u w = 0
  | .var x, hnot => by
    have hne : Term.var x ≠ u := fun h => hnot (h ▸ SubtermEq.refl _)
    simp [countOcc, hne]
  | .app f args, hnot => by
    have hne : Term.app f args ≠ u := fun h => hnot (h ▸ SubtermEq.refl _)
    have hchild : ∀ i, countOcc u (args i) = 0 := by
      intro i
      apply countOcc_eq_zero_of_not_subtermEq
      intro hsub
      exact hnot (.step f args i u hsub)
    simp only [countOcc, hne, ↓reduceIte, Nat.zero_add]
    have hsum : sumFin (fun i => countOcc u (args i)) = sumFin (n := F.arity f) (fun _ => 0) := by
      congr
      funext i
      exact hchild i
    rw [hsum, sumFin_const, Nat.mul_zero]

theorem groundRuleStep_size_lt_of_size_lt {F : Sig} {u v : Term F}
    (hlt : size v < size u) {s t : Term F} (h : GroundRuleStep u v s t) :
    size t < size s := by
  induction h with
  | root => exact hlt
  | ctx f i args₁ args₂ hneq _ ih =>
    simp only [size]
    apply Nat.add_lt_add_left
    apply sumFin_lt_of_le_lt _ i ih
    intro j
    by_cases hji : j = i
    · subst hji; exact Nat.le_of_lt ih
    · rw [hneq j hji]; exact Nat.le_refl _

theorem groundRuleStep_subterm_v {F : Sig} {u v : Term F}
    {s t : Term F} (h : GroundRuleStep u v s t) : SubtermEq t v := by
  induction h with
  | root => exact .refl v
  | ctx f i args₁ args₂ _ _ ih => exact .step f args₂ i v ih

theorem groundRuleStep_countOcc_lt {F : Sig} {u v : Term F}
    (hnotuv : ¬ SubtermEq v u) (hnotvu : ¬ SubtermEq u v)
    {s t : Term F} (h : GroundRuleStep u v s t) :
    countOcc u t < countOcc u s := by
  induction h with
  | root =>
    have hcv : countOcc u v = 0 := countOcc_eq_zero_of_not_subtermEq hnotuv
    rw [hcv]
    cases u with
    | var x => simp [countOcc]
    | app f args => simp only [countOcc, ↓reduceIte]; omega
  | ctx f i args₁ args₂ hneq hsub ih =>
    have hne : Term.app f args₂ ≠ u := by
      intro heq
      have hsubv : SubtermEq (.app f args₂) v := .step f args₂ i v (groundRuleStep_subterm_v hsub)
      rw [heq] at hsubv
      exact hnotvu hsubv
    have hsum_lt : sumFin (fun j => countOcc u (args₂ j)) <
        sumFin (fun j => countOcc u (args₁ j)) := by
      apply sumFin_lt_of_le_lt _ i ih
      intro j
      by_cases hji : j = i
      · subst hji; exact Nat.le_of_lt ih
      · rw [hneq j hji]; exact Nat.le_refl _
    simp only [countOcc, hne, ↓reduceIte, Nat.zero_add]
    omega

theorem ground_rule_terminating {F : Sig} {u v : Term F}
    (hnot : ¬ SubtermEq v u) : Terminating (GroundRuleStep u v) := by
  by_cases hvu : SubtermEq u v
  · -- Then v is a proper subterm of u (since u ≠ v as ¬ SubtermEq v u), so size v < size u.
    have hlt : size v < size u := by
      cases hvu with
      | refl => exact False.elim (hnot (.refl u))
      | step f args i _ hsub =>
        exact strictSubterm_size_lt ⟨f, args, i, rfl, hsub⟩
    exact terminating_of_nat_measure size (fun _ _ => groundRuleStep_size_lt_of_size_lt hlt)
  · exact terminating_of_nat_measure (countOcc u)
      (fun _ _ => groundRuleStep_countOcc_lt hnot hvu)

theorem subtermEq_iff_eq_or_strict {F : Sig} {s t : Term F} :
    SubtermEq s t ↔ s = t ∨ StrictSubterm s t := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step f args i _ hsub => exact Or.inr ⟨f, args, i, rfl, hsub⟩
  · intro h
    cases h with
    | inl heq => rw [heq]; exact .refl t
    | inr hst => exact strictSubterm_to_subtermEq hst

/-- Main Theorem 1 (Coarsest Fully Invariant Relation):
    Every fully invariant relation R that preserves termination is contained in GroundSubterm. -/
theorem coarsest_fully_invariant {F : Sig} {R : Term F → Term F → Prop}
    (hfi : ClosedUnderSubst R) (hpres : PreservesTerm R) :
    ∀ s t, R s t → GroundSubterm s t := by
  intro s t hst σ hσ
  have hRinst : R (subst σ s) (subst σ t) := hfi s t σ hst
  -- First, subst σ t must be a subterm (not necessarily strict) of subst σ s.
  have hsub : SubtermEq (subst σ s) (subst σ t) := by
    apply Classical.byContradiction
    intro hnot
    have hterm := ground_rule_terminating (u := subst σ t) (v := subst σ s) hnot
    have hrew := groundRuleStep_isRewriteRel
      (isGround_subst_of_groundSubst hσ t) (isGround_subst_of_groundSubst hσ s)
    have hcomb := hpres (GroundRuleStep (subst σ t) (subst σ s)) hrew hterm
    exact not_terminating_of_cycle2 (subst σ s) (subst σ t)
      (Or.inl hRinst) (Or.inr GroundRuleStep.root) hcomb
  -- Second, subst σ s ≠ subst σ t (else R has a 1-step cycle).
  cases (subtermEq_iff_eq_or_strict.mp hsub) with
  | inl heq =>
    rw [heq] at hRinst
    have hbot_rew : IsRewriteRel (fun (_ _ : Term F) => False) :=
      ⟨fun _ _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
    have hbot_term : Terminating (fun (_ _ : Term F) => False) :=
      fun _ hf => hf 0
    have hcomb := hpres _ hbot_rew hbot_term
    exact False.elim (not_terminating_of_cycle (subst σ t) (Or.inl hRinst) hcomb)
  | inr hstrict =>
    exact hstrict

/-! ### Section 6: Exact Dichotomy Comparing GroundSubterm and StrictSubterm -/

def constTerm {F : Sig} (c : F.Sym) (hc : F.arity c = 0) : Term F :=
  .app c (fun i => Fin.elim0 (hc ▸ i))

theorem isGround_constTerm {F : Sig} (c : F.Sym) (hc : F.arity c = 0) :
    IsGround (constTerm c hc) :=
  .app c _ (fun i => Fin.elim0 (hc ▸ i))

theorem sumFin_zero {n : Nat} (hn : n = 0) (f : Fin n → Nat) : sumFin f = 0 := by
  subst hn
  rfl

theorem size_constTerm {F : Sig} (c : F.Sym) (hc : F.arity c = 0) :
    size (constTerm c hc) = 1 := by
  simp only [constTerm, size]
  rw [sumFin_zero hc]

theorem term_app_inj_sym {F : Sig} {f₁ f₂ : F.Sym}
    {a₁ : Fin (F.arity f₁) → Term F} {a₂ : Fin (F.arity f₂) → Term F}
    (h : Term.app f₁ a₁ = Term.app f₂ a₂) : f₁ = f₂ := by
  injection h

theorem term_app_inj_args {F : Sig} {f : F.Sym}
    {a₁ a₂ : Fin (F.arity f) → Term F}
    (h : Term.app f a₁ = Term.app f a₂) : a₁ = a₂ := by
  injection h

theorem constTerm_eq_iff {F : Sig} {c₁ c₂ : F.Sym}
    (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) :
    constTerm c₁ hc₁ = constTerm c₂ hc₂ ↔ c₁ = c₂ := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    rfl

theorem subtermEq_constTerm_iff {F : Sig} {c : F.Sym} (hc : F.arity c = 0) {t : Term F} :
    SubtermEq (constTerm c hc) t ↔ t = constTerm c hc := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | step _ _ i _ _ => exact Fin.elim0 (hc ▸ i)
  · intro h
    rw [h]
    exact .refl _

/-- Every ground term contains some constant as a subterm. -/
theorem ground_has_const {F : Sig} {t : Term F} (hg : IsGround t) :
    ∃ (c : F.Sym) (hc : F.arity c = 0), SubtermEq t (constTerm c hc) := by
  induction hg with
  | app f args _ ih =>
    cases h : F.arity f with
    | zero =>
      refine ⟨f, h, ?_⟩
      have heq : Term.app f args = constTerm f h := by
        simp only [constTerm]
        congr
        funext i
        exact Fin.elim0 (h ▸ i)
      rw [heq]
      exact .refl _
    | succ k =>
      let i0 : Fin (F.arity f) := ⟨0, by omega⟩
      rcases ih i0 with ⟨c, hc, hsub⟩
      exact ⟨c, hc, .step f args i0 _ hsub⟩

/-- Does symbol `d` occur in term `t`? -/
inductive HasSym {F : Sig} (d : F.Sym) : Term F → Prop where
  | root (args : Fin (F.arity d) → Term F) : HasSym d (.app d args)
  | child (f : F.Sym) (args : Fin (F.arity f) → Term F) (i : Fin (F.arity f)) :
      HasSym d (args i) → HasSym d (.app f args)

theorem hasSym_of_subtermEq {F : Sig} {d : F.Sym} {s t : Term F}
    (hsub : SubtermEq s t) (hd : HasSym d t) : HasSym d s := by
  induction hsub with
  | refl _ => exact hd
  | step f args i _ _ ih => exact .child f args i (ih hd)

theorem hasSym_constTerm {F : Sig} {c d : F.Sym} (hc : F.arity c = 0) :
    HasSym d (constTerm c hc) → d = c := by
  intro h
  cases h with
  | root => rfl
  | child _ _ i _ => exact Fin.elim0 (hc ▸ i)

/-- Build a ground term using only symbol `f` (of arity ≥ 1) and constant `c` of depth `n`. -/
def buildTree {F : Sig} (f : F.Sym) (c : F.Sym) (hc : F.arity c = 0) : Nat → Term F
  | 0 => constTerm c hc
  | n + 1 => .app f (fun _ => buildTree f c hc n)

theorem isGround_buildTree {F : Sig} (f c : F.Sym) (hc : F.arity c = 0) :
    ∀ n, IsGround (buildTree f c hc n)
  | 0 => isGround_constTerm c hc
  | n + 1 => .app f _ (fun _ => isGround_buildTree f c hc n)

theorem size_buildTree_ge {F : Sig} (f : F.Sym) (hf : 0 < F.arity f)
    (c : F.Sym) (hc : F.arity c = 0) :
    ∀ n, n + 1 ≤ size (buildTree f c hc n)
  | 0 => by rw [buildTree, size_constTerm]; exact Nat.le_refl 1
  | n + 1 => by
    simp only [buildTree, size]
    have h1 := size_buildTree_ge f hf c hc n
    have h2 : size (buildTree f c hc n) ≤ sumFin (fun _ : Fin (F.arity f) => size (buildTree f c hc n)) :=
      le_sumFin (fun _ => size (buildTree f c hc n)) ⟨0, hf⟩
    omega

theorem hasSym_buildTree {F : Sig} {f c d : F.Sym} (hc : F.arity c = 0)
    (hdc : d ≠ c) (hdf : d ≠ f) : ∀ n, ¬ HasSym d (buildTree f c hc n)
  | 0, h => hdc (hasSym_constTerm hc h)
  | n + 1, h => by
    cases h with
    | root => exact hdf rfl
    | child _ _ _ h' => exact hasSym_buildTree hc hdc hdf n h'

/-- Any symbol of arity 0 cannot equal a symbol of arity > 0. -/
theorem sym_ne_of_arity_ne {F : Sig} {a b : F.Sym} (h : F.arity a ≠ F.arity b) : a ≠ b :=
  fun heq => h (congrArg F.arity heq)

/-- If `u` is a ground term with `size t < size u` and `¬ SubtermEq u t`,
    then for the constant substitution `σ _ = u`, `SubtermEq (subst σ s) t` implies `SubtermEq s t`. -/
theorem subtermEq_of_const_subst_ground {F : Sig} {u t : Term F}
    (hsize : size t < size u) (hnot : ¬ SubtermEq u t) :
    ∀ s : Term F, SubtermEq (subst (fun _ => u) s) t → SubtermEq s t
  | .var _, hsub => False.elim (hnot hsub)
  | .app f args, hsub => by
    cases (subtermEq_iff_eq_or_strict.mp hsub) with
    | inl heq_st =>
      have hground_eq : ∀ w : Term F, size (subst (fun _ => u) w) < size u →
          subst (fun _ => u) w = w := by
        intro w
        induction w with
        | var x =>
          simp only [subst]
          intro hlt
          omega
        | app g gargs ih =>
          simp only [subst, size]
          intro hlt
          congr
          funext j
          apply ih j
          have hj : size (subst (fun _ => u) (gargs j)) ≤
              sumFin (fun i => size (subst (fun _ => u) (gargs i))) :=
            le_sumFin (fun i => size (subst (fun _ => u) (gargs i))) j
          omega
      have heq : subst (fun _ => u) (.app f args) = .app f args :=
        hground_eq (.app f args) (heq_st ▸ hsize)
      rw [heq] at heq_st
      rw [heq_st]
      exact .refl _
    | inr hstrict =>
      rcases hstrict with ⟨f', args', i, heq, hsub'⟩
      simp only [subst] at heq
      have hff' : f = f' := term_app_inj_sym heq
      subst hff'
      have hargs : (fun j => subst (fun _ => u) (args j)) = args' := term_app_inj_args heq
      rw [← hargs] at hsub'
      exact .step f args i t (subtermEq_of_const_subst_ground hsize hnot (args i) hsub')

theorem strictSubterm_of_const_subst_ground {F : Sig} {u t : Term F}
    (hsize : size t < size u) (hnot : ¬ SubtermEq u t) :
    ∀ s : Term F, StrictSubterm (subst (fun _ => u) s) t → StrictSubterm s t
  | .var _, hstrict => False.elim (hnot (strictSubterm_to_subtermEq hstrict))
  | .app f args, hstrict => by
    rcases hstrict with ⟨f', args', i, heq, hsub⟩
    simp only [subst] at heq
    have hff' : f = f' := term_app_inj_sym heq
    subst hff'
    have hargs : (fun j => subst (fun _ => u) (args j)) = args' := term_app_inj_args heq
    rw [← hargs] at hsub
    exact ⟨f, args, i, rfl, subtermEq_of_const_subst_ground hsize hnot (args i) hsub⟩

/-- Ground target case: when `Σ` has two distinct constants `c₁ ≠ c₂` and a symbol `f₀` of arity ≥ 1,
    `GroundSubterm s t` implies `StrictSubterm s t` whenever `t` is ground. -/
theorem strictSubterm_of_groundSubterm_ground_target {F : Sig}
    {c₁ c₂ f₀ : F.Sym} (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) (hne : c₁ ≠ c₂)
    (hf₀ : 0 < F.arity f₀) {s t : Term F} (hgt : IsGround t)
    (hgrd : GroundSubterm s t) : StrictSubterm s t := by
  rcases ground_has_const hgt with ⟨d₀, hd₀, hsub_d₀⟩
  have hhas_d₀ : HasSym d₀ t := hasSym_of_subtermEq hsub_d₀ (.root _)
  have hd₀_ne_f₀ : d₀ ≠ f₀ := sym_ne_of_arity_ne (by omega)
  by_cases h1 : d₀ = c₁
  · have hdc₂ : d₀ ≠ c₂ := h1 ▸ hne
    have hgu : IsGround (buildTree f₀ c₂ hc₂ (size t)) := isGround_buildTree f₀ c₂ hc₂ (size t)
    have hsize : size t < size (buildTree f₀ c₂ hc₂ (size t)) := by
      have := size_buildTree_ge f₀ hf₀ c₂ hc₂ (size t)
      omega
    have hnot : ¬ SubtermEq (buildTree f₀ c₂ hc₂ (size t)) t := fun hsub =>
      hasSym_buildTree hc₂ hdc₂ hd₀_ne_f₀ (size t) (hasSym_of_subtermEq hsub hhas_d₀)
    have hst := hgrd (fun _ => buildTree f₀ c₂ hc₂ (size t)) (fun _ => hgu)
    rw [subst_ground _ hgt] at hst
    exact strictSubterm_of_const_subst_ground hsize hnot s hst
  · have hgu : IsGround (buildTree f₀ c₁ hc₁ (size t)) := isGround_buildTree f₀ c₁ hc₁ (size t)
    have hsize : size t < size (buildTree f₀ c₁ hc₁ (size t)) := by
      have := size_buildTree_ge f₀ hf₀ c₁ hc₁ (size t)
      omega
    have hnot : ¬ SubtermEq (buildTree f₀ c₁ hc₁ (size t)) t := fun hsub =>
      hasSym_buildTree hc₁ h1 hd₀_ne_f₀ (size t) (hasSym_of_subtermEq hsub hhas_d₀)
    have hst := hgrd (fun _ => buildTree f₀ c₁ hc₁ (size t)) (fun _ => hgu)
    rw [subst_ground _ hgt] at hst
    exact strictSubterm_of_const_subst_ground hsize hnot s hst

/-- Every non-ground term contains some variable as a subterm. -/
theorem not_isGround_has_var {F : Sig} :
    ∀ t : Term F, ¬ IsGround t → ∃ x, SubtermEq t (.var x)
  | .var x, _ => ⟨x, .refl _⟩
  | .app f args, hng => by
    have hex : ∃ i, ¬ IsGround (args i) := by
      apply Classical.byContradiction
      intro hall
      apply hng
      refine .app f args (fun i => ?_)
      apply Classical.byContradiction
      intro hni
      exact hall ⟨i, hni⟩
    rcases hex with ⟨i, hni⟩
    rcases not_isGround_has_var (args i) hni with ⟨x, hsub⟩
    exact ⟨x, .step f args i (.var x) hsub⟩

/-- Maximum variable index occurring in a term (0 if ground). -/
def maxFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f ⟨0, Nat.zero_lt_succ _⟩) (maxFin (fun i => f i.succ))

theorem le_maxFin {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ maxFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [maxFin]
      exact Nat.le_max_left _ _
    | succ j =>
      simp only [maxFin]
      exact Nat.le_trans (ih (fun m => f m.succ) j) (Nat.le_max_right _ _)

def maxVar {F : Sig} : Term F → Nat
  | .var x => x
  | .app _ args => maxFin (fun i => maxVar (args i))

theorem maxVar_le_of_subtermEq {F : Sig} {s t : Term F}
    (h : SubtermEq s t) : maxVar t ≤ maxVar s := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step f args i _ _ ih =>
    simp only [maxVar]
    exact Nat.le_trans ih (le_maxFin (fun j => maxVar (args j)) i)

theorem var_le_maxVar_of_subtermEq {F : Sig} {s : Term F} {x : Nat}
    (h : SubtermEq s (.var x)) : x ≤ maxVar s :=
  maxVar_le_of_subtermEq h

/-- Left-comb of `m` applications of `g` (arity ≥ 2) encoding variable index `k` via `c₁ ≠ c₂`. -/
def comb {F : Sig} (g : F.Sym) (hg : 2 ≤ F.arity g)
    (c₁ c₂ : F.Sym) (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0)
    (k : Nat) : Nat → Term F
  | 0 => constTerm c₁ hc₁
  | m + 1 =>
    .app g (fun i =>
      if i.val = 0 then comb g hg c₁ c₂ hc₁ hc₂ k m
      else if i.val = 1 ∧ m = k then constTerm c₂ hc₂
      else constTerm c₁ hc₁)

theorem isGround_comb {F : Sig} (g : F.Sym) (hg : 2 ≤ F.arity g)
    (c₁ c₂ : F.Sym) (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) (k : Nat) :
    ∀ m, IsGround (comb g hg c₁ c₂ hc₁ hc₂ k m)
  | 0 => isGround_constTerm c₁ hc₁
  | m + 1 => by
    refine .app g _ (fun i => ?_)
    split
    · exact isGround_comb g hg c₁ c₂ hc₁ hc₂ k m
    · split
      · exact isGround_constTerm c₂ hc₂
      · exact isGround_constTerm c₁ hc₁

theorem size_comb {F : Sig} (g : F.Sym) (hg : 2 ≤ F.arity g)
    (c₁ c₂ : F.Sym) (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) (k : Nat) :
    ∀ m, size (comb g hg c₁ c₂ hc₁ hc₂ k m) = 1 + m * F.arity g
  | 0 => by simp [comb, size_constTerm]
  | m + 1 => by
    simp only [comb, size]
    have ih := size_comb g hg c₁ c₂ hc₁ hc₂ k m
    -- Evaluate sumFin by splitting off index 0
    cases ha : F.arity g with
    | zero => omega
    | succ r =>
      have hsum : sumFin (fun i : Fin (r + 1) =>
          size (if i.val = 0 then comb g hg c₁ c₂ hc₁ hc₂ k m
                else if i.val = 1 ∧ m = k then constTerm c₂ hc₂
                else constTerm c₁ hc₁)) = (1 + m * (r + 1)) + r := by
        simp only [sumFin, ↓reduceIte, ih, ha]
        have htail : sumFin (fun j : Fin r =>
            size (if j.succ.val = 0 then comb g hg c₁ c₂ hc₁ hc₂ k m
                  else if j.succ.val = 1 ∧ m = k then constTerm c₂ hc₂
                  else constTerm c₁ hc₁)) = sumFin (n := r) (fun _ => 1) := by
          congr
          funext j
          have hne0 : j.succ.val ≠ 0 := by simp
          simp only [hne0, ↓reduceIte]
          split
          · exact size_constTerm c₂ hc₂
          · exact size_constTerm c₁ hc₁
        rw [htail, sumFin_const, Nat.mul_one]
      rw [hsum, Nat.succ_mul]
      omega

theorem comb_inj {F : Sig} (g : F.Sym) (hg : 2 ≤ F.arity g)
    (c₁ c₂ : F.Sym) (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) (hne : c₁ ≠ c₂) :
    ∀ m k₁ k₂, k₁ < m → k₂ < m →
      comb g hg c₁ c₂ hc₁ hc₂ k₁ m = comb g hg c₁ c₂ hc₁ hc₂ k₂ m → k₁ = k₂
  | 0, _, _, hk₁, _, _ => by omega
  | m + 1, k₁, k₂, hk₁, hk₂, heq => by
    simp only [comb] at heq
    have hargs_eq := term_app_inj_args heq
    have hargs : ∀ i : Fin (F.arity g),
        (if i.val = 0 then comb g hg c₁ c₂ hc₁ hc₂ k₁ m
         else if i.val = 1 ∧ m = k₁ then constTerm c₂ hc₂
         else constTerm c₁ hc₁) =
        (if i.val = 0 then comb g hg c₁ c₂ hc₁ hc₂ k₂ m
         else if i.val = 1 ∧ m = k₂ then constTerm c₂ hc₂
         else constTerm c₁ hc₁) :=
      fun i => congrFun hargs_eq i
    by_cases h1 : k₁ = m
    · by_cases h2 : k₂ = m
      · omega
      · have hi1 := hargs ⟨1, by omega⟩
        simp only [Nat.one_ne_zero, ↓reduceIte] at hi1
        split at hi1
        · split at hi1
          · next _ h => exact False.elim (h2 h.2.symm)
          · exact False.elim (hne ((constTerm_eq_iff hc₂ hc₁).mp hi1).symm)
        · next h => exact False.elim (h ⟨trivial, h1.symm⟩)
    · by_cases h2 : k₂ = m
      · have hi1 := hargs ⟨1, by omega⟩
        simp only [Nat.one_ne_zero, ↓reduceIte] at hi1
        split at hi1
        · next h => exact False.elim (h1 h.2.symm)
        · split at hi1
          · exact False.elim (hne ((constTerm_eq_iff hc₁ hc₂).mp hi1))
          · next _ h => exact False.elim (h ⟨trivial, h2.symm⟩)
      · have hi0 := hargs ⟨0, by omega⟩
        simp only [↓reduceIte] at hi0
        exact comb_inj g hg c₁ c₂ hc₁ hc₂ hne m k₁ k₂ (by omega) (by omega) hi0

/-- Size lower bound when substituting uniform-size terms into a non-ground term. -/
theorem size_subst_ge_of_not_isGround {F : Sig} {σ : Subst F} {N : Nat}
    (hN : ∀ x, size (σ x) = N) {t : Term F} (hng : ¬ IsGround t) :
    N ≤ size (subst σ t) := by
  rcases not_isGround_has_var t hng with ⟨x, hsub⟩
  have h1 := subtermEq_size_le (subtermEq_subst σ hsub)
  simp only [subst, hN x] at h1
  exact h1

/-- Injectivity of uniform-size injective substitution on small terms. -/
theorem subst_inj_of_uniform_size {F : Sig} {σ : Subst F} {N M : Nat}
    (hsize : ∀ x, size (σ x) = N)
    (hinj : ∀ x y, x < M → y < M → σ x = σ y → x = y) :
    ∀ u v : Term F, size u < N → size v < N → maxVar u < M → maxVar v < M →
      subst σ u = subst σ v → u = v
  | .var x, .var y, _, _, hmx, hmy, heq => by
    simp only [subst] at heq
    exact congrArg Term.var (hinj x y hmx hmy heq)
  | .var x, .app f args, _, hsv, _, _, heq => by
    -- size (subst σ (.var x)) = N, while size (subst σ (.app f args)) either < N (if ground) or ≥ N + 1 (if non-ground).
    have hsz : size (subst σ (.app f args)) = N := by rw [← heq]; exact hsize x
    by_cases hg : IsGround (.app f args)
    · rw [subst_ground σ hg] at hsz; omega
    · rcases not_isGround_has_var (.app f args) hg with ⟨y, hsub⟩
      cases hsub with
      | step _ _ i _ hsub' =>
        have h1 := subtermEq_size_le (subtermEq_subst σ hsub')
        simp only [subst, hsize y] at h1
        have h2 : size (subst σ (args i)) ≤ sumFin (fun j => size (subst σ (args j))) :=
          le_sumFin (fun j => size (subst σ (args j))) i
        simp only [subst, size] at hsz
        omega
  | .app f args, .var y, hsu, _, _, _, heq => by
    have hsz : size (subst σ (.app f args)) = N := by rw [heq]; exact hsize y
    by_cases hg : IsGround (.app f args)
    · rw [subst_ground σ hg] at hsz; omega
    · rcases not_isGround_has_var (.app f args) hg with ⟨x, hsub⟩
      cases hsub with
      | step _ _ i _ hsub' =>
        have h1 := subtermEq_size_le (subtermEq_subst σ hsub')
        simp only [subst, hsize x] at h1
        have h2 : size (subst σ (args i)) ≤ sumFin (fun j => size (subst σ (args j))) :=
          le_sumFin (fun j => size (subst σ (args j))) i
        simp only [subst, size] at hsz
        omega
  | .app f args₁, .app f' args₂, hsu, hsv, hmu, hmv, heq => by
    simp only [subst] at heq
    have hff' : f = f' := term_app_inj_sym heq
    subst hff'
    have hargs_eq := term_app_inj_args heq
    congr
    funext i
    have hi1 : size (args₁ i) < N := by
      have hle := le_sumFin (fun j => size (args₁ j)) i
      simp only [size] at hsu
      omega
    have hi2 : size (args₂ i) < N := by
      have hle := le_sumFin (fun j => size (args₂ j)) i
      simp only [size] at hsv
      omega
    have hm1 : maxVar (args₁ i) < M := by
      have hle := le_maxFin (fun j => maxVar (args₁ j)) i
      simp only [maxVar] at hmu
      omega
    have hm2 : maxVar (args₂ i) < M := by
      have hle := le_maxFin (fun j => maxVar (args₂ j)) i
      simp only [maxVar] at hmv
      omega
    exact subst_inj_of_uniform_size hsize hinj (args₁ i) (args₂ i) hi1 hi2 hm1 hm2 (congrFun hargs_eq i)

/-- Pull back SubtermEq through a uniform-size injective substitution for non-ground target `t`. -/
theorem subtermEq_of_uniform_subst {F : Sig} {σ : Subst F} {N M : Nat}
    (hsize : ∀ x, size (σ x) = N)
    (hinj : ∀ x y, x < M → y < M → σ x = σ y → x = y)
    {t : Term F} (hng : ¬ IsGround t) (hst : size t < N) (hmt : maxVar t < M) :
    ∀ s : Term F, size s < N → maxVar s < M → SubtermEq (subst σ s) (subst σ t) → SubtermEq s t
  | .var x, hss, hms, hsub => by
    have hge : N ≤ size (subst σ t) := size_subst_ge_of_not_isGround hsize hng
    cases (subtermEq_iff_eq_or_strict.mp hsub) with
    | inl heq =>
      have hxt : Term.var x = t :=
        subst_inj_of_uniform_size hsize hinj (.var x) t hss hst hms hmt heq
      rw [hxt]
      exact .refl t
    | inr hstrict =>
      have hlt := strictSubterm_size_lt hstrict
      simp only [subst, hsize x] at hlt
      omega
  | .app f args, hss, hms, hsub => by
    cases (subtermEq_iff_eq_or_strict.mp hsub) with
    | inl heq =>
      have heq' : Term.app f args = t :=
        subst_inj_of_uniform_size hsize hinj (.app f args) t hss hst hms hmt heq
      rw [heq']
      exact .refl t
    | inr hstrict =>
      rcases hstrict with ⟨f', args', i, heq, hsub'⟩
      simp only [subst] at heq
      cases heq
      have hsi : size (args i) < N := by
        have hle := le_sumFin (fun j => size (args j)) i
        simp only [size] at hss
        omega
      have hmi : maxVar (args i) < M := by
        have hle := le_maxFin (fun j => maxVar (args j)) i
        simp only [maxVar] at hms
        omega
      exact .step f args i t (subtermEq_of_uniform_subst hsize hinj hng hst hmt (args i) hsi hmi hsub')

/-- Pull back StrictSubterm in the arity ≥ 2 case for non-ground target `t`. -/
theorem strictSubterm_of_groundSubterm_arity2 {F : Sig}
    {g c₁ c₂ : F.Sym} (hg : 2 ≤ F.arity g)
    (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) (hne : c₁ ≠ c₂)
    {s t : Term F} (hng : ¬ IsGround t) (hgrd : GroundSubterm s t) :
    StrictSubterm s t := by
  let M := size s + size t + maxVar s + maxVar t + 2
  let N := 1 + M * F.arity g
  let σ : Subst F := fun k => comb g hg c₁ c₂ hc₁ hc₂ k M
  have hσ_grd : GroundSubst σ := fun k => isGround_comb g hg c₁ c₂ hc₁ hc₂ k M
  have hσ_sz : ∀ k, size (σ k) = N := fun k => size_comb g hg c₁ c₂ hc₁ hc₂ k M
  have hσ_inj : ∀ x y, x < M → y < M → σ x = σ y → x = y :=
    fun x y hx hy heq => comb_inj g hg c₁ c₂ hc₁ hc₂ hne M x y hx hy heq
  have hN_ge : M < N := by
    have : M * 2 ≤ M * F.arity g := Nat.mul_le_mul_left M hg
    omega
  have hss : size s < N := by omega
  have hst : size t < N := by omega
  have hms : maxVar s < M := by omega
  have hmt : maxVar t < M := by omega
  have hstrict := hgrd σ hσ_grd
  cases s with
  | var x =>
    have hge : N ≤ size (subst σ t) := size_subst_ge_of_not_isGround hσ_sz hng
    have hlt := strictSubterm_size_lt hstrict
    simp only [subst, hσ_sz x] at hlt
    omega
  | app f args =>
    rcases hstrict with ⟨f', args', i, heq, hsub'⟩
    simp only [subst] at heq
    cases heq
    have hsi : size (args i) < N := by
      have hle := le_sumFin (fun j => size (args j)) i
      simp only [size] at hss
      omega
    have hmi : maxVar (args i) < M := by
      have hle := le_maxFin (fun j => maxVar (args j)) i
      simp only [maxVar] at hms
      omega
    exact ⟨f, args, i, rfl,
      subtermEq_of_uniform_subst hσ_sz hσ_inj hng hst hmt (args i) hsi hmi hsub'⟩

/-- Unary-or-constant signature helper: when every symbol has arity ≤ 1,
    substituting a constant `c` into a non-ground term `t` yields a term whose unique leaf is `c`,
    and if `s` and `t` share the same variable, `SubtermEq (subst σ s) (subst σ t)` implies `SubtermEq s t`. -/
theorem unary_subtermEq_of_subst_const {F : Sig}
    (hunary : ∀ f : F.Sym, F.arity f ≤ 1)
    {c₁ c₂ : F.Sym} (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) (hne : c₁ ≠ c₂)
    {t : Term F} (hng : ¬ IsGround t) :
    ∀ s : Term F,
      (∀ σ : Subst F, GroundSubst σ → SubtermEq (subst σ s) (subst σ t)) →
      SubtermEq s t
  | .var x, hall => by
    rcases not_isGround_has_var t hng with ⟨y, hsuby⟩
    cases hsuby with
    | refl =>
      by_cases hxy : x = y
      · rw [hxy]; exact .refl _
      · let σ : Subst F := fun z => if z = x then constTerm c₁ hc₁ else constTerm c₂ hc₂
        have hσ : GroundSubst σ := by
          intro z; dsimp [σ]; split
          · exact isGround_constTerm c₁ hc₁
          · exact isGround_constTerm c₂ hc₂
        have hsub := hall σ hσ
        simp only [subst, σ, ↓reduceIte, Ne.symm hxy] at hsub
        have heq := (subtermEq_constTerm_iff hc₁).mp hsub
        exact False.elim (hne ((constTerm_eq_iff hc₂ hc₁).mp heq).symm)
    | step f args i _ hsub' =>
      let σ : Subst F := fun _ => constTerm c₁ hc₁
      have hσ : GroundSubst σ := fun _ => isGround_constTerm c₁ hc₁
      have hsub := hall σ hσ
      have hsz := subtermEq_size_le hsub
      have h1 : 1 ≤ size (subst σ (args i)) := size_pos _
      have h2 : size (subst σ (args i)) ≤ sumFin (fun j => size (subst σ (args j))) :=
        le_sumFin (fun j => size (subst σ (args j))) i
      have hs1 : size (subst σ (.var x)) = 1 := size_constTerm c₁ hc₁
      have hs2 : size (subst σ (.app f args)) = 1 + sumFin (fun j => size (subst σ (args j))) := rfl
      rw [hs1, hs2] at hsz
      omega
  | .app f args, hall => by
    cases ha : F.arity f with
    | zero =>
      -- s is a constant, so subst σ s = s (size 1), while t is non-ground.
      -- If t is a variable y, set σ y = constTerm c₁ or c₂ ≠ f.
      -- If t is an app with arity 1, size (subst σ t) ≥ 2 > 1.
      rcases not_isGround_has_var t hng with ⟨y, hsuby⟩
      cases hsuby with
      | refl =>
        have hf_const : Term.app f args = constTerm f ha := by
          simp only [constTerm]; congr; funext i; exact Fin.elim0 (ha ▸ i)
        by_cases hf1 : f = c₁
        · let σ : Subst F := fun _ => constTerm c₂ hc₂
          have hsub := hall σ (fun _ => isGround_constTerm c₂ hc₂)
          rw [hf_const, subst_ground σ (isGround_constTerm f ha)] at hsub
          simp only [subst, σ] at hsub
          have heq := (subtermEq_constTerm_iff ha).mp hsub
          have hfc : c₂ = f := (constTerm_eq_iff hc₂ ha).mp heq
          exact False.elim (hne (hf1.symm.trans hfc.symm))
        · let σ : Subst F := fun _ => constTerm c₁ hc₁
          have hsub := hall σ (fun _ => isGround_constTerm c₁ hc₁)
          rw [hf_const, subst_ground σ (isGround_constTerm f ha)] at hsub
          simp only [subst, σ] at hsub
          have heq := (subtermEq_constTerm_iff ha).mp hsub
          have hfc : c₁ = f := (constTerm_eq_iff hc₁ ha).mp heq
          exact False.elim (hf1 hfc.symm)
      | step g gargs i _ _ =>
        let σ : Subst F := fun _ => constTerm c₁ hc₁
        have hsub := hall σ (fun _ => isGround_constTerm c₁ hc₁)
        have hsz := subtermEq_size_le hsub
        have hf_const : Term.app f args = constTerm f ha := by
          simp only [constTerm]; congr; funext j; exact Fin.elim0 (ha ▸ j)
        rw [hf_const, subst_ground σ (isGround_constTerm f ha), size_constTerm] at hsz
        have h1 : 1 ≤ size (subst σ (gargs i)) := size_pos _
        have h2 : size (subst σ (gargs i)) ≤ sumFin (fun j => size (subst σ (gargs j))) :=
          le_sumFin (fun j => size (subst σ (gargs j))) i
        simp only [subst, size] at hsz
        omega
    | succ k =>
      have hk : k = 0 := by have := hunary f; omega
      subst hk
      let i0 : Fin (F.arity f) := ⟨0, by omega⟩
      by_cases hchild : ∀ σ : Subst F, GroundSubst σ → SubtermEq (subst σ (args i0)) (subst σ t)
      · exact .step f args i0 t (unary_subtermEq_of_subst_const hunary hc₁ hc₂ hne hng (args i0) hchild)
      · -- There is some ground σ₀ where subst σ₀ (args i0) does NOT contain subst σ₀ t.
        -- Thus subst σ₀ (.app f args) = subst σ₀ t, which means t = .app f targs!
        have hex : ∃ σ₀, GroundSubst σ₀ ∧ ¬ SubtermEq (subst σ₀ (args i0)) (subst σ₀ t) := by
          apply Classical.byContradiction
          intro hno
          apply hchild
          intro σ hσ
          apply Classical.byContradiction
          intro hnot
          exact hno ⟨σ, hσ, hnot⟩
        rcases hex with ⟨σ₀, hσ₀, hnot₀⟩
        have hsub₀ := hall σ₀ hσ₀
        have heq₀ : subst σ₀ (.app f args) = subst σ₀ t := by
          cases (subtermEq_iff_eq_or_strict.mp hsub₀) with
          | inl heq => exact heq
          | inr hstrict =>
            rcases hstrict with ⟨f', args', j, heq, hsub'⟩
            simp only [subst] at heq
            have hff' : f = f' := term_app_inj_sym heq
            subst hff'
            have hargs_eq := term_app_inj_args heq
            rw [← hargs_eq] at hsub'
            have hj : j = i0 := by apply Fin.ext; have := j.isLt; omega
            rw [hj] at hsub'
            exact False.elim (hnot₀ hsub')
        cases t with
        | var y =>
          let σ_big : Subst F := fun z =>
            if z = y then buildTree f c₁ hc₁ (size (.app f args)) else constTerm c₁ hc₁
          have hσ_big : GroundSubst σ_big := by
            intro z; dsimp [σ_big]; split
            · exact isGround_buildTree f c₁ hc₁ _
            · exact isGround_constTerm c₁ hc₁
          have hy_not_in : ¬ SubtermEq (args i0) (.var y) := fun hsub =>
            hnot₀ (subtermEq_subst σ₀ hsub)
          have hsz_eq : ∀ w : Term F, ¬ SubtermEq w (.var y) →
              size (subst σ_big w) = size w := by
            intro w
            induction w with
            | var z =>
              intro hnotz
              have hzy : z ≠ y := fun h => hnotz (h ▸ SubtermEq.refl _)
              simp [subst, σ_big, hzy, size, size_constTerm]
            | app g gargs ih =>
              intro hnotg
              simp only [subst, size]
              congr 1
              congr 1
              funext j
              exact ih j (fun h => hnotg (.step g gargs j (.var y) h))
          have hsub_big := hall σ_big hσ_big
          have hsz_le := subtermEq_size_le hsub_big
          have hsz_s : size (subst σ_big (.app f args)) = size (.app f args) := by
            apply hsz_eq
            intro hsub
            cases hsub with
            | step _ _ j _ hsub' =>
              have hj : j = i0 := by apply Fin.ext; have := j.isLt; omega
              rw [hj] at hsub'
              exact hy_not_in hsub'
          rw [hsz_s] at hsz_le
          simp only [subst, σ_big, ↓reduceIte] at hsz_le
          have hbig_sz := size_buildTree_ge f (by omega) c₁ hc₁ (size (.app f args))
          omega
        | app g targs =>
          simp only [subst] at heq₀
          have hfg : f = g := term_app_inj_sym heq₀
          subst hfg
          have hargs_eq0 := term_app_inj_args heq₀
          have hng_t0 : ¬ IsGround (targs i0) := by
            intro hg0
            apply hng
            refine .app f targs (fun j => ?_)
            have hj : j = i0 := by apply Fin.ext; have := j.isLt; omega
            rw [hj]; exact hg0
          have hall0 : ∀ σ : Subst F, GroundSubst σ →
              SubtermEq (subst σ (args i0)) (subst σ (targs i0)) := by
            intro σ hσ
            have hsub := hall σ hσ
            cases (subtermEq_iff_eq_or_strict.mp hsub) with
            | inl heq =>
              simp only [subst] at heq
              have harg_eq := term_app_inj_args heq
              rw [congrFun harg_eq i0]
              exact .refl _
            | inr hstrict =>
              rcases hstrict with ⟨f', args', j, heq, hsub'⟩
              simp only [subst] at heq
              have hff' : f = f' := term_app_inj_sym heq
              subst hff'
              have harg_eq := term_app_inj_args heq
              rw [← harg_eq] at hsub'
              have hj : j = i0 := by apply Fin.ext; have := j.isLt; omega
              rw [hj] at hsub'
              exact subtermEq_trans hsub' (.step f (fun m => subst σ (targs m)) i0 _ (.refl _))
          have hsub_0 := unary_subtermEq_of_subst_const hunary hc₁ hc₂ hne hng_t0 (args i0) hall0
          cases (subtermEq_iff_eq_or_strict.mp hsub_0) with
          | inl heq_arg =>
            have hfun : args = targs := by
              funext j
              have hj : j = i0 := by apply Fin.ext; have := j.isLt; omega
              rw [hj]; exact heq_arg
            rw [hfun]
            exact .refl _
          | inr hstrict_arg =>
            have hsub_eq0 : subst σ₀ (args i0) = subst σ₀ (targs i0) := congrFun hargs_eq0 i0
            have hlt := strictSubterm_size_lt (strictSubterm_subst σ₀ hstrict_arg)
            rw [hsub_eq0] at hlt
            omega

/-- Main Theorem 2a (Dichotomy, ≥ 2 constants):
    Over ANY signature with at least two distinct constants, GroundSubterm = StrictSubterm.
    Hence StrictSubterm itself is the UNIQUE coarsest fully invariant termination-preserving relation. -/
theorem groundSubterm_eq_strictSubterm_of_two_consts {F : Sig}
    {c₁ c₂ : F.Sym} (hc₁ : F.arity c₁ = 0) (hc₂ : F.arity c₂ = 0) (hne : c₁ ≠ c₂) :
    ∀ s t : Term F, GroundSubterm s t ↔ StrictSubterm s t := by
  intro s t
  constructor
  · intro hgrd
    by_cases hgt : IsGround t
    · -- Ground target t
      by_cases hex : ∃ f₀ : F.Sym, 0 < F.arity f₀
      · rcases hex with ⟨f₀, hf₀⟩
        exact strictSubterm_of_groundSubterm_ground_target hc₁ hc₂ hne hf₀ hgt hgrd
      · -- All symbols have arity 0, so no ground term has a strict subterm
        have hst := hgrd (fun _ => constTerm c₁ hc₁) (fun _ => isGround_constTerm c₁ hc₁)
        rcases hst with ⟨f, args, i, _, _⟩
        exact False.elim (hex ⟨f, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩)
    · -- Non-ground target t
      by_cases hex2 : ∃ g : F.Sym, 2 ≤ F.arity g
      · rcases hex2 with ⟨g, hg⟩
        exact strictSubterm_of_groundSubterm_arity2 hg hc₁ hc₂ hne hgt hgrd
      · have hunary : ∀ f : F.Sym, F.arity f ≤ 1 := by
          intro f
          apply Classical.byContradiction
          intro hgt1
          exact hex2 ⟨f, by omega⟩
        cases s with
        | var x =>
          have hst := hgrd (fun _ => constTerm c₁ hc₁) (fun _ => isGround_constTerm c₁ hc₁)
          simp only [subst] at hst
          rcases hst with ⟨f, args, i, heq, _⟩
          have h0 : F.arity f = 0 := by cases heq; exact hc₁
          exact Fin.elim0 (h0 ▸ i)
        | app f args =>
          cases ha : F.arity f with
          | zero =>
            have hst := hgrd (fun _ => constTerm c₁ hc₁) (fun _ => isGround_constTerm c₁ hc₁)
            rcases hst with ⟨f', args', i, heq, _⟩
            simp only [subst] at heq
            cases heq
            exact Fin.elim0 (ha ▸ i)
          | succ k =>
            have hk : k = 0 := by have := hunary f; omega
            subst hk
            let i0 : Fin (F.arity f) := ⟨0, by omega⟩
            refine ⟨f, args, i0, rfl, ?_⟩
            apply unary_subtermEq_of_subst_const hunary hc₁ hc₂ hne hgt (args i0)
            intro σ hσ
            rcases hgrd σ hσ with ⟨f', args', j, heq, hsub'⟩
            simp only [subst] at heq
            cases heq
            have hj : j = i0 := by apply Fin.ext; have := j.isLt; omega
            rw [hj] at hsub'
            exact hsub'
  · exact strictSubterm_subset_groundSubterm

/-- Main Theorem 2b (Dichotomy, unique constant + symbol of arity ≥ 1):
    Over any signature with a unique constant `a` and at least one symbol `f` of arity ≥ 1,
    StrictSubterm is STRICTLY FINER than GroundSubterm. -/
theorem strictSubterm_strictly_finer_of_one_const {F : Sig}
    (a : F.Sym) (ha : F.arity a = 0) (huniq : ∀ c : F.Sym, F.arity c = 0 → c = a)
    (f : F.Sym) (hf : 0 < F.arity f) :
    ∃ s t : Term F, GroundSubterm s t ∧ ¬ StrictSubterm s t := by
  let s : Term F := .app f (fun _ => .var 0)
  let t : Term F := constTerm a ha
  refine ⟨s, t, ?_, ?_⟩
  · intro σ hσ
    rcases ground_has_const (hσ 0) with ⟨c, hc, hsub⟩
    have hca : c = a := huniq c hc
    subst hca
    rw [subst_ground σ (isGround_constTerm c ha)]
    exact ⟨f, fun _ => σ 0, ⟨0, hf⟩, rfl, hsub⟩
  · intro hstrict
    rcases hstrict with ⟨f', args', i, heq, hsub⟩
    dsimp only [s, t] at heq hsub
    have hff' : f = f' := term_app_inj_sym heq
    subst hff'
    have hargs_eq := term_app_inj_args heq
    rw [← hargs_eq] at hsub
    cases hsub

/-! ### Section 7: Refutation of Jouannaud's Remark (Even Without Constants) -/

/-- Projection rewrite relation: `f(x₁, ..., xₙ) → xᵢ` for all symbols `f` and indices `i`. -/
inductive ProjStep {F : Sig} : Term F → Term F → Prop where
  | root (f : F.Sym) (args : Fin (F.arity f) → Term F) (i : Fin (F.arity f)) :
      ProjStep (.app f args) (args i)
  | ctx (f : F.Sym) (i : Fin (F.arity f)) (args₁ args₂ : Fin (F.arity f) → Term F) :
      (∀ j, j ≠ i → args₁ j = args₂ j) →
      ProjStep (args₁ i) (args₂ i) →
      ProjStep (.app f args₁) (.app f args₂)

theorem projStep_isRewriteRel {F : Sig} : IsRewriteRel (ProjStep (F := F)) := by
  refine ⟨fun f i a1 a2 hneq h => .ctx f i a1 a2 hneq h, ?_⟩
  intro s t σ h
  induction h with
  | root f args i => exact .root f (fun j => subst σ (args j)) i
  | ctx f i a1 a2 hneq _ ih =>
    apply ProjStep.ctx f i (fun j => subst σ (a1 j)) (fun j => subst σ (a2 j))
    · intro j hji; rw [hneq j hji]
    · exact ih

theorem projStep_size_lt {F : Sig} {s t : Term F} (h : ProjStep s t) : size t < size s := by
  induction h with
  | root f args i =>
    exact strictSubterm_size_lt ⟨f, args, i, rfl, .refl _⟩
  | ctx f i a1 a2 hneq _ ih =>
    simp only [size]
    apply Nat.add_lt_add_left
    apply sumFin_lt_of_le_lt _ i ih
    intro j
    by_cases hji : j = i
    · subst hji; exact Nat.le_of_lt ih
    · rw [hneq j hji]; exact Nat.le_refl _

theorem projStep_terminating {F : Sig} : Terminating (ProjStep (F := F)) :=
  terminating_of_nat_measure size (fun _ _ => projStep_size_lt)

/-- No fully invariant termination-preserving relation can introduce a fresh variable on the RHS
    (refuting the variable-splitting direction `g(f(x, x)) R f(x, y)` of Jouannaud's Remark,
    over ANY signature, even with zero constants). -/
theorem fully_invariant_no_extra_var {F : Sig} {R : Term F → Term F → Prop}
    (hfi : ClosedUnderSubst R) (hpres : PreservesTerm R)
    {s t : Term F} (hst : R s t) {y : Nat} (hy_t : SubtermEq t (.var y)) :
    SubtermEq s (.var y) := by
  apply Classical.byContradiction
  intro hy_not_s
  let σ : Subst F := fun z => if z = y then s else .var z
  have hs_fix : ∀ w : Term F, ¬ SubtermEq w (.var y) → subst σ w = w := by
    intro w
    induction w with
    | var z =>
      intro hnot
      have hzy : z ≠ y := fun h => hnot (h ▸ SubtermEq.refl _)
      simp [subst, σ, hzy]
    | app f args ih =>
      intro hnot
      simp only [subst]
      congr
      funext i
      exact ih i (fun h => hnot (.step f args i (.var y) h))
  have hRs : R s (subst σ t) := by
    have := hfi s t σ hst
    rw [hs_fix s hy_not_s] at this
    exact this
  have hsub : SubtermEq (subst σ t) s := by
    have h1 := subtermEq_subst σ hy_t
    simp only [subst, σ, ↓reduceIte] at h1
    exact h1
  -- ProjStep can reduce any term to any of its strict subterms in ≥ 1 steps;
  -- hence R ∪ ProjStep has a cycle from s to subst σ t and back to s!
  have hproj_star : ∀ a b : Term F, SubtermEq a b →
      ∀ f_seq : Nat → Term F, True := fun _ _ _ _ => trivial
  -- Build a direct cycle in R ∪ ProjStep by showing (R ∪ ProjStep)⁺ s s
  have hreach : ∀ a b : Term F, SubtermEq a b → a = b ∨ ∃ c, ProjStep a c ∧ SubtermEq c b := by
    intro a b h
    cases h with
    | refl => exact Or.inl rfl
    | step f args i _ h' => exact Or.inr ⟨args i, .root f args i, h'⟩
  have hcomb := hpres ProjStep projStep_isRewriteRel projStep_terminating
  -- Construct an infinite sequence in R ∪ ProjStep starting at s:
  -- Whenever at a term w with SubtermEq w s:
  -- if w = s, take R-step to subst σ t (which satisfies SubtermEq (subst σ t) s);
  -- if w ≠ s, take a ProjStep to a strict subterm c with SubtermEq c s.
  have hstep_all : ∀ w : Term F, SubtermEq w s →
      ∃ w', (R w w' ∨ ProjStep w w') ∧ SubtermEq w' s := by
    intro w hw
    cases hreach w s hw with
    | inl heq =>
      rw [heq]
      exact ⟨subst σ t, Or.inl hRs, hsub⟩
    | inr hstep =>
      rcases hstep with ⟨c, hpc, hcs⟩
      exact ⟨c, Or.inr hpc, hcs⟩
  let nextW : (p : { w : Term F // SubtermEq w s }) →
      { p' : { w : Term F // SubtermEq w s } // R p.1 p'.1 ∨ ProjStep p.1 p'.1 } :=
    fun p =>
      let h := hstep_all p.1 p.2
      ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩
  let seq : Nat → { w : Term F // SubtermEq w s } :=
    Nat.rec ⟨s, .refl s⟩ (fun _ prev => (nextW prev).1)
  exact hcomb (fun k => (seq k).1) (fun k => (nextW (seq k)).2)

/-! ### Section 8: Strict Encompassment Preserves Termination -/

def Encompasses {F : Sig} (s t : Term F) : Prop :=
  ∃ σ : Subst F, SubtermEq s (subst σ t)

def StrictEncompasses {F : Sig} (s t : Term F) : Prop :=
  Encompasses s t ∧ ¬ Encompasses t s

theorem encompasses_refl {F : Sig} (t : Term F) : Encompasses t t :=
  ⟨Term.var, by rw [subst_id]; exact .refl t⟩

theorem encompasses_trans {F : Sig} {a b c : Term F}
    (h1 : Encompasses a b) (h2 : Encompasses b c) : Encompasses a c := by
  rcases h1 with ⟨σ₁, hsub₁⟩
  rcases h2 with ⟨σ₂, hsub₂⟩
  refine ⟨compSubst σ₁ σ₂, ?_⟩
  rw [← subst_comp]
  exact subtermEq_trans hsub₁ (subtermEq_subst σ₁ hsub₂)

theorem encompasses_semi_commute {F : Sig} {S : Term F → Term F → Prop}
    (hS : IsRewriteRel S) {a b c : Term F}
    (henc : Encompasses a b) (hSbc : S b c) : ∃ d, S a d ∧ Encompasses d c := by
  rcases henc with ⟨σ, hsub⟩
  have hSinst : S (subst σ b) (subst σ c) := hS.2 b c σ hSbc
  rcases subtermEq_semi_commute hS.1 hsub hSinst with ⟨d, hSad, hsubd⟩
  exact ⟨d, hSad, ⟨σ, hsubd⟩⟩

/-- Lexicographic termination criterion on `Nat × Nat`. -/
theorem terminating_of_lex_measure {F : Sig} {R : Term F → Term F → Prop}
    (μ₁ μ₂ : Term F → Nat)
    (hdec : ∀ s t, R s t → μ₁ t < μ₁ s ∨ (μ₁ t = μ₁ s ∧ μ₂ t < μ₂ s)) :
    Terminating R := by
  -- Prove by strong induction on (μ₁ t, μ₂ t) that no infinite R-sequence starts at t.
  have hno : ∀ m₁ m₂ (f : Nat → Term F), μ₁ (f 0) = m₁ → μ₂ (f 0) = m₂ →
      ¬ (∀ n, R (f n) (f (n + 1))) := by
    intro m₁
    induction m₁ using Nat.strongRecOn with
    | ind m₁ ih₁ =>
      intro m₂
      induction m₂ using Nat.strongRecOn with
      | ind m₂ ih₂ =>
        intro f hm₁ hm₂ hstep
        have h0 := hdec (f 0) (f 1) (hstep 0)
        let f' : Nat → Term F := fun n => f (n + 1)
        have hstep' : ∀ n, R (f' n) (f' (n + 1)) := fun n => hstep (n + 1)
        cases h0 with
        | inl hlt1 =>
          rw [hm₁] at hlt1
          exact ih₁ (μ₁ (f 1)) hlt1 (μ₂ (f 1)) f' rfl rfl hstep'
        | inr h2 =>
          rcases h2 with ⟨heq1, hlt2⟩
          rw [hm₁] at heq1
          rw [hm₂] at hlt2
          exact ih₂ (μ₂ (f 1)) hlt2 f' heq1 rfl hstep'
  intro f hstep
  exact hno (μ₁ (f 0)) (μ₂ (f 0)) f rfl rfl hstep

/-- List of variable indices occurring in a term. -/
def concatFin : {n : Nat} → (Fin n → List Nat) → List Nat
  | 0, _ => []
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ ++ concatFin (fun i => f i.succ)

theorem mem_concatFin {n : Nat} {f : Fin n → List Nat} {x : Nat} :
    x ∈ concatFin f ↔ ∃ i : Fin n, x ∈ f i := by
  induction n with
  | zero =>
    simp only [concatFin, List.not_mem_nil, false_iff]
    intro ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    simp only [concatFin, List.mem_append, ih]
    constructor
    · intro h
      cases h with
      | inl h0 => exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
      | inr hj => rcases hj with ⟨j, hj⟩; exact ⟨j.succ, hj⟩
    · intro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr ⟨j, hi⟩

theorem length_concatFin {n : Nat} (f : Fin n → List Nat) :
    (concatFin f).length = sumFin (fun i => (f i).length) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [concatFin, List.length_append, sumFin, ih]

def vars {F : Sig} : Term F → List Nat
  | .var x => [x]
  | .app _ args => concatFin (fun i => vars (args i))

theorem mem_vars_iff {F : Sig} {x : Nat} :
    ∀ {t : Term F}, x ∈ vars t ↔ SubtermEq t (.var x)
  | .var y => by
    simp only [vars, List.mem_singleton]
    constructor
    · intro h; rw [h]; exact .refl _
    · intro h; cases h; rfl
  | .app f args => by
    simp only [vars, mem_concatFin]
    constructor
    · intro ⟨i, hi⟩
      exact .step f args i (.var x) (mem_vars_iff.mp hi)
    · intro h
      cases h with
      | step _ _ i _ hsub => exact ⟨i, mem_vars_iff.mpr hsub⟩

theorem length_vars_le_size {F : Sig} : ∀ t : Term F, (vars t).length ≤ size t
  | .var _ => Nat.le_refl 1
  | .app _ args => by
    simp only [vars, size, length_concatFin]
    have hle := sumFin_le_of_le (fun i => length_vars_le_size (args i))
    omega

/-- Deduplication of a `List Nat`. -/
def nodup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then nodup xs else x :: nodup xs

theorem mem_nodup {x : Nat} : ∀ {l : List Nat}, x ∈ nodup l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: ys => by
    simp only [nodup]
    split
    · next hy =>
      rw [mem_nodup]
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        cases List.mem_cons.mp hx with
        | inl hxy => rw [hxy]; exact hy
        | inr hxs => exact hxs
    · simp only [List.mem_cons, mem_nodup]

theorem nodup_length_le : ∀ l : List Nat, (nodup l).length ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: xs => by
    simp only [nodup, List.length_cons]
    split
    · exact Nat.le_trans (nodup_length_le xs) (Nat.le_succ _)
    · exact Nat.succ_le_succ (nodup_length_le xs)

/-- If every element of `l₁` is in `l₂`, then `(nodup l₁).length ≤ (nodup l₂).length`;
    and if additionally some `z ∈ l₂` is not in `l₁`, the inequality is strict. -/
def removeAll (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then removeAll a xs else x :: removeAll a xs

theorem mem_removeAll {a x : Nat} : ∀ {l : List Nat}, x ∈ removeAll a l ↔ x ∈ l ∧ x ≠ a
  | [] => by simp [removeAll]
  | y :: ys => by
    simp only [removeAll]
    split
    · next hya =>
      rw [mem_removeAll]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem y h1, h2⟩
      · intro ⟨h1, h2⟩
        cases List.mem_cons.mp h1 with
        | inl hxy => exact False.elim (h2 (hxy.trans hya))
        | inr hxs => exact ⟨hxs, h2⟩
    · next hya =>
      simp only [List.mem_cons, mem_removeAll]
      constructor
      · intro h
        cases h with
        | inl hxy => exact ⟨Or.inl hxy, hxy ▸ hya⟩
        | inr h12 => exact ⟨Or.inr h12.1, h12.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hxy => exact Or.inl hxy
        | inr hxs => exact Or.inr ⟨hxs, h2⟩

theorem nodup_removeAll_length {a : Nat} :
    ∀ l : List Nat, (nodup (removeAll a l)).length + (if a ∈ l then 1 else 0) = (nodup l).length
  | [] => by simp [removeAll, nodup]
  | y :: ys => by
    have ih := nodup_removeAll_length (a := a) ys
    by_cases hya : y = a
    · subst hya
      have hmem : y ∈ y :: ys := List.mem_cons_self
      simp only [removeAll, ↓reduceIte, hmem, nodup]
      by_cases hyys : y ∈ ys
      · simp only [hyys, ↓reduceIte] at ih ⊢; exact ih
      · simp only [hyys, ↓reduceIte, List.length_cons] at ih ⊢; omega
    · simp only [removeAll, hya, ↓reduceIte, nodup]
      have hmem_iff : a ∈ y :: ys ↔ a ∈ ys := by
        simp [List.mem_cons, Ne.symm hya]
      have hy_rem_iff : y ∈ removeAll a ys ↔ y ∈ ys := by
        simp [mem_removeAll, hya]
      by_cases hyys : y ∈ ys
      · have hyrem : y ∈ removeAll a ys := hy_rem_iff.mpr hyys
        simp only [hyys, hyrem, ↓reduceIte, hmem_iff]
        exact ih
      · have hyrem : y ∉ removeAll a ys := fun h => hyys (hy_rem_iff.mp h)
        simp only [hyys, hyrem, ↓reduceIte, hmem_iff, List.length_cons]
        omega

theorem nodup_length_le_of_subset :
    ∀ l₁ l₂ : List Nat, (∀ x, x ∈ l₁ → x ∈ l₂) → (nodup l₁).length ≤ (nodup l₂).length
  | [], _, _ => Nat.zero_le _
  | x :: xs, l₂, hsub => by
    simp only [nodup]
    split
    · exact nodup_length_le_of_subset xs l₂ (fun y hy => hsub y (List.mem_cons_of_mem x hy))
    · next hxnot =>
      have hx2 : x ∈ l₂ := hsub x List.mem_cons_self
      have hsub' : ∀ y, y ∈ xs → y ∈ removeAll x l₂ := by
        intro y hy
        refine mem_removeAll.mpr ⟨hsub y (List.mem_cons_of_mem x hy), ?_⟩
        intro hyx
        rw [hyx] at hy
        exact hxnot hy
      have hle := nodup_length_le_of_subset xs (removeAll x l₂) hsub'
      have hrem := nodup_removeAll_length (a := x) l₂
      simp only [hx2, ↓reduceIte] at hrem
      simp only [List.length_cons]
      omega

theorem nodup_length_lt_of_ssubset {l₁ l₂ : List Nat} {z : Nat}
    (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) (hz2 : z ∈ l₂) (hz1 : z ∉ l₁) :
    (nodup l₁).length < (nodup l₂).length := by
  have hsub' : ∀ x, x ∈ l₁ → x ∈ removeAll z l₂ := by
    intro x hx
    exact mem_removeAll.mpr ⟨hsub x hx, fun hxz => hz1 (hxz ▸ hx)⟩
  have hle := nodup_length_le_of_subset l₁ (removeAll z l₂) hsub'
  have hrem := nodup_removeAll_length (a := z) l₂
  simp only [hz2, ↓reduceIte] at hrem
  omega

/-- Image of a list under a map `φ : Nat → Nat` never increases `nodup` length;
    and strictly decreases it if `φ` is not injective on the list. -/
theorem nodup_map_length_le (φ : Nat → Nat) :
    ∀ l : List Nat, (nodup (l.map φ)).length ≤ (nodup l).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := nodup_map_length_le φ xs
    simp only [List.map_cons, nodup]
    by_cases hx : x ∈ xs
    · have hfx : φ x ∈ xs.map φ := List.mem_map.mpr ⟨x, hx, rfl⟩
      simp only [hx, hfx, ↓reduceIte]
      exact ih
    · simp only [hx, ↓reduceIte, List.length_cons]
      split
      · omega
      · simp only [List.length_cons]; omega

theorem nodup_map_length_lt_of_not_inj (φ : Nat → Nat) :
    ∀ l : List Nat, (∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y ∧ φ x = φ y) →
      (nodup (l.map φ)).length < (nodup l).length
  | [], ⟨_, _, hx, _, _, _⟩ => False.elim (List.not_mem_nil hx)
  | a :: xs, ⟨x, y, hx, hy, hne, hfeq⟩ => by
    by_cases ha : a ∈ xs
    · have hfa : φ a ∈ xs.map φ := List.mem_map.mpr ⟨a, ha, rfl⟩
      simp only [List.map_cons, nodup, ha, hfa, ↓reduceIte]
      have hx' : x ∈ xs := by
        cases List.mem_cons.mp hx with
        | inl h => rw [h]; exact ha
        | inr h => exact h
      have hy' : y ∈ xs := by
        cases List.mem_cons.mp hy with
        | inl h => rw [h]; exact ha
        | inr h => exact h
      exact nodup_map_length_lt_of_not_inj φ xs ⟨x, y, hx', hy', hne, hfeq⟩
    · simp only [List.map_cons, nodup, ha, ↓reduceIte, List.length_cons]
      cases List.mem_cons.mp hx with
      | inl hxa =>
        subst hxa
        cases List.mem_cons.mp hy with
        | inl hyx => exact False.elim (hne hyx.symm)
        | inr hyxs =>
          have hfx : φ x ∈ xs.map φ := List.mem_map.mpr ⟨y, hyxs, hfeq.symm⟩
          simp only [hfx, ↓reduceIte]
          have hle := nodup_map_length_le φ xs
          omega
      | inr hxxs =>
        cases List.mem_cons.mp hy with
        | inl hya =>
          subst hya
          have hfy : φ y ∈ xs.map φ := List.mem_map.mpr ⟨x, hxxs, hfeq⟩
          simp only [hfy, ↓reduceIte]
          have hle := nodup_map_length_le φ xs
          omega
        | inr hyxs =>
          have hlt := nodup_map_length_lt_of_not_inj φ xs ⟨x, y, hxxs, hyxs, hne, hfeq⟩
          split
          · omega
          · simp only [List.length_cons]; omega

/-- If `size (subst σ t) = size t`, then every variable `x ∈ vars t` satisfies `size (σ x) = 1`. -/
theorem size_subst_eq_imp_var_size_one {F : Sig} {σ : Subst F} :
    ∀ {t : Term F}, size (subst σ t) = size t → ∀ x, x ∈ vars t → size (σ x) = 1
  | .var y, heq, x, hx => by
    simp only [vars, List.mem_singleton] at hx
    rw [hx]
    simp only [subst, size] at heq
    exact heq
  | .app f args, heq, x, hx => by
    simp only [vars, mem_concatFin] at hx
    rcases hx with ⟨i, hi⟩
    simp only [subst, size] at heq
    have hle : ∀ j, size (args j) ≤ size (subst σ (args j)) := fun j => size_le_subst σ (args j)
    have hEQi : size (subst σ (args i)) = size (args i) := by
      apply Classical.byContradiction
      intro hne
      have hlt : size (args i) < size (subst σ (args i)) :=
        Nat.lt_of_le_of_ne (hle i) (Ne.symm hne)
      have hsum_lt := sumFin_lt_of_le_lt hle i hlt
      omega
    exact size_subst_eq_imp_var_size_one hEQi x hi

/-- A term of size 1 is either a variable or a constant (arity 0). -/
theorem size_one_cases {F : Sig} {t : Term F} (h : size t = 1) :
    (∃ y, t = .var y) ∨ IsGround t := by
  cases t with
  | var y => exact Or.inl ⟨y, rfl⟩
  | app f args =>
    right
    refine .app f args (fun i => ?_)
    have h1 : 1 ≤ size (args i) := size_pos _
    have h2 : size (args i) ≤ sumFin (fun j => size (args j)) :=
      le_sumFin (fun j => size (args j)) i
    simp only [size] at h
    omega

/-- When every variable in `t` is mapped to a term of size 1, define `φ` mapping variables
    to their target variable index (or 0 for constants). Then `vars (subst σ t) ⊆ (vars t).map φ`. -/
theorem vars_subst_subset_of_size_one {F : Sig} {σ : Subst F} (φ : Nat → Nat)
    (hφ : ∀ x, (∃ y, σ x = .var y ∧ φ x = y) ∨ IsGround (σ x)) :
    ∀ t : Term F, ∀ z, z ∈ vars (subst σ t) → ∃ x, x ∈ vars t ∧ σ x = .var z ∧ φ x = z
  | .var x, z, hz => by
    cases hφ x with
    | inl h =>
      rcases h with ⟨y, heq, hφx⟩
      simp only [subst, heq, vars, List.mem_singleton] at hz
      rw [← hz] at heq hφx
      exact ⟨x, List.mem_cons_self, heq, hφx⟩
    | inr hgrd =>
      have hsub := mem_vars_iff.mp hz
      simp only [subst] at hsub
      have hgz := subtermEq_isGround hgrd hsub
      cases hgz
  | .app f args, z, hz => by
    simp only [subst, vars, mem_concatFin] at hz
    rcases hz with ⟨i, hi⟩
    rcases vars_subst_subset_of_size_one φ hφ (args i) z hi with ⟨x, hx, heq, hφx⟩
    exact ⟨x, by simp only [vars, mem_concatFin]; exact ⟨i, hx⟩, heq, hφx⟩

/-- If `σ` maps every variable of `t` injectively to variables, then `t` encompasses `subst σ t`. -/
theorem encompasses_of_var_inj {F : Sig} {σ : Subst F} {t : Term F} (φ : Nat → Nat)
    (hvar : ∀ x, x ∈ vars t → σ x = .var (φ x))
    (hinj : ∀ x y, x ∈ vars t → y ∈ vars t → φ x = φ y → x = y) :
    Encompasses t (subst σ t) := by
  have hpre : ∀ z, ∃ x, (∃ x', x' ∈ vars t ∧ φ x' = z) → x ∈ vars t ∧ φ x = z := by
    intro z
    by_cases h : ∃ x', x' ∈ vars t ∧ φ x' = z
    · rcases h with ⟨x', hx', hφ'⟩; exact ⟨x', fun _ => ⟨hx', hφ'⟩⟩
    · exact ⟨0, fun h' => False.elim (h h')⟩
  let τ : Subst F := fun z => .var (Classical.choose (hpre z))
  have hτ : ∀ x, x ∈ vars t → τ (φ x) = .var x := by
    intro x hx
    have hspec := Classical.choose_spec (hpre (φ x)) ⟨x, hx, rfl⟩
    exact congrArg Term.var (hinj _ x hspec.1 hx hspec.2)
  have hinv : ∀ u : Term F, (∀ x, x ∈ vars u → x ∈ vars t) → subst τ (subst σ u) = u := by
    intro u
    induction u with
    | var x =>
      intro hsub
      have hx : x ∈ vars t := hsub x List.mem_cons_self
      simp only [subst, hvar x hx]
      exact hτ x hx
    | app f args ih =>
      intro hsub
      simp only [subst]
      congr
      funext i
      exact ih i (fun x hx => hsub x (by simp only [vars, mem_concatFin]; exact ⟨i, hx⟩))
  refine ⟨τ, ?_⟩
  rw [hinv t (fun _ h => h)]
  exact .refl t

/-- Lexicographic decrease for StrictEncompasses. -/
theorem strictEncompasses_lex_lt {F : Sig} {s t : Term F} (h : StrictEncompasses s t) :
    size t < size s ∨
    (size t = size s ∧ size t - (nodup (vars t)).length < size s - (nodup (vars s)).length) := by
  rcases h with ⟨⟨σ, hsub⟩, hnot⟩
  have hsz1 : size t ≤ size (subst σ t) := size_le_subst σ t
  have hsz2 : size (subst σ t) ≤ size s := subtermEq_size_le hsub
  by_cases hlt : size t < size s
  · exact Or.inl hlt
  · right
    have heq_sz : size t = size s := by omega
    have heq_sub : size (subst σ t) = size s := by omega
    have hs_eq : s = subst σ t := by
      cases (subtermEq_iff_eq_or_strict.mp hsub) with
      | inl heq => exact heq
      | inr hstrict =>
        have := strictSubterm_size_lt hstrict
        omega
    subst hs_eq
    have hvar1 : ∀ x, x ∈ vars t → size (σ x) = 1 :=
      size_subst_eq_imp_var_size_one (heq_sub.trans heq_sz.symm)
    -- Define φ(x) = y if σ x = .var y, else 0.
    let φ : Nat → Nat := fun x =>
      match σ x with
      | .var y => y
      | .app _ _ => 0
    have hφ_prop : ∀ x, x ∈ vars t → (∃ y, σ x = .var y ∧ φ x = y) ∨ IsGround (σ x) := by
      intro x hx
      cases size_one_cases (hvar1 x hx) with
      | inl h => rcases h with ⟨y, heq⟩; exact Or.inl ⟨y, heq, by simp [φ, heq]⟩
      | inr hgrd => exact Or.inr hgrd
    -- Show (nodup (vars (subst σ t))).length < (nodup (vars t)).length
    have hlt_nd : (nodup (vars (subst σ t))).length < (nodup (vars t)).length := by
      -- First check if some x ∈ vars t is mapped to a ground term
      by_cases hgrd_ex : ∃ x, x ∈ vars t ∧ IsGround (σ x)
      · rcases hgrd_ex with ⟨x₀, hx₀, hgx₀⟩
        -- Every z ∈ vars (subst σ t) is φ x for some x ∈ removeAll x₀ (vars t)
        have hsub_map : ∀ z, z ∈ vars (subst σ t) → z ∈ (removeAll x₀ (vars t)).map φ := by
          intro z hz
          -- Find x ∈ vars t with σ x = .var z
          have hmem : ∀ u : Term F, (∀ x, x ∈ vars u → x ∈ vars t) →
              z ∈ vars (subst σ u) → ∃ x, x ∈ vars u ∧ σ x = .var z ∧ φ x = z := by
            intro u
            induction u with
            | var x =>
              intro hsu hz'
              cases hφ_prop x (hsu x List.mem_cons_self) with
              | inl h =>
                rcases h with ⟨y, heq, hφx⟩
                simp only [subst, heq, vars, List.mem_singleton] at hz'
                rw [← hz'] at heq hφx
                exact ⟨x, List.mem_cons_self, heq, hφx⟩
              | inr hgx =>
                have hsubz := mem_vars_iff.mp hz'
                simp only [subst] at hsubz
                cases subtermEq_isGround hgx hsubz
            | app f args ih =>
              intro hsu hz'
              simp only [subst, vars, mem_concatFin] at hz'
              rcases hz' with ⟨i, hi⟩
              rcases ih i (fun x hx => hsu x (by simp only [vars, mem_concatFin]; exact ⟨i, hx⟩)) hi with
                ⟨x, hx, heq, hφx⟩
              exact ⟨x, by simp only [vars, mem_concatFin]; exact ⟨i, hx⟩, heq, hφx⟩
          rcases hmem t (fun _ h => h) hz with ⟨x, hx, hσx, hφx⟩
          have hne : x ≠ x₀ := by
            intro heq
            rw [← heq, hσx] at hgx₀
            cases hgx₀
          exact List.mem_map.mpr ⟨x, mem_removeAll.mpr ⟨hx, hne⟩, hφx⟩
        have h1 := nodup_length_le_of_subset _ _ hsub_map
        have h2 := nodup_map_length_le φ (removeAll x₀ (vars t))
        have h3 := nodup_removeAll_length (a := x₀) (vars t)
        simp only [hx₀, ↓reduceIte] at h3
        omega
      · -- Every x ∈ vars t is mapped to a variable .var (φ x)
        have hall_var : ∀ x, x ∈ vars t → σ x = .var (φ x) := by
          intro x hx
          cases hφ_prop x hx with
          | inl h => rcases h with ⟨y, heq, hφx⟩; rw [hφx]; exact heq
          | inr hgx => exact False.elim (hgrd_ex ⟨x, hx, hgx⟩)
        -- If φ were injective on vars t, then Encompasses t (subst σ t), contradicting hnot!
        have hnot_inj : ∃ x y, x ∈ vars t ∧ y ∈ vars t ∧ x ≠ y ∧ φ x = φ y := by
          apply Classical.byContradiction
          intro hinj
          apply hnot
          refine encompasses_of_var_inj φ hall_var (fun x y hx hy hfeq => ?_)
          apply Classical.byContradiction
          intro hne
          exact hinj ⟨x, y, hx, hy, hne, hfeq⟩
        have hsub_map : ∀ z, z ∈ vars (subst σ t) → z ∈ (vars t).map φ := by
          intro z hz
          have hmem : ∀ u : Term F, (∀ x, x ∈ vars u → x ∈ vars t) →
              z ∈ vars (subst σ u) → ∃ x, x ∈ vars u ∧ φ x = z := by
            intro u
            induction u with
            | var x =>
              intro hsu hz'
              have hx := hsu x List.mem_cons_self
              simp only [subst, hall_var x hx, vars, List.mem_singleton] at hz'
              exact ⟨x, List.mem_cons_self, hz'.symm⟩
            | app f args ih =>
              intro hsu hz'
              simp only [subst, vars, mem_concatFin] at hz'
              rcases hz' with ⟨i, hi⟩
              rcases ih i (fun x hx => hsu x (by simp only [vars, mem_concatFin]; exact ⟨i, hx⟩)) hi with
                ⟨x, hx, hφx⟩
              exact ⟨x, by simp only [vars, mem_concatFin]; exact ⟨i, hx⟩, hφx⟩
          rcases hmem t (fun _ h => h) hz with ⟨x, hx, hφx⟩
          exact List.mem_map.mpr ⟨x, hx, hφx⟩
        have h1 := nodup_length_le_of_subset _ _ hsub_map
        have h2 := nodup_map_length_lt_of_not_inj φ (vars t) hnot_inj
        omega
    have hnd_le : (nodup (vars t)).length ≤ size t :=
      Nat.le_trans (nodup_length_le (vars t)) (length_vars_le_size t)
    refine ⟨heq_sz, ?_⟩
    omega

theorem strictEncompasses_terminating {F : Sig} :
    Terminating (StrictEncompasses (F := F)) :=
  terminating_of_lex_measure size (fun t => size t - (nodup (vars t)).length)
    (fun _ _ => strictEncompasses_lex_lt)

/-- Strict encompassment preserves termination with every terminating rewrite relation. -/
theorem strictEncompasses_preservesTerm {F : Sig} :
    PreservesTerm (StrictEncompasses (F := F)) := by
  intro S hS hSterm
  exact preservesTerm_of_semi_commute
    encompasses_refl
    (fun _ _ _ => encompasses_trans)
    (fun _ _ h => h.1)
    strictEncompasses_terminating
    (fun _ _ _ => encompasses_semi_commute hS)
    hSterm

/-! ### Section 9: Encompassment is NOT Maximal in P, and P Has No Coarsest Element -/

/-- No terminating rewrite relation can rewrite a variable. -/
theorem terminating_rewrite_no_var_lhs {F : Sig} {S : Term F → Term F → Prop}
    (hS : IsRewriteRel S) (hSterm : Terminating S) (x : Nat) (t : Term F) :
    ¬ S (.var x) t := by
  intro hxt
  let σ : Subst F := fun _ => t
  let seq : Nat → Term F := Nat.rec (.var x) (fun _ prev => subst σ prev)
  apply hSterm seq
  intro n
  induction n with
  | zero => exact hxt
  | succ k ih => exact hS.2 (seq k) (seq (k + 1)) σ ih

/-- No term is strictly encompassed by a variable. -/
theorem not_strictEncompasses_var {F : Sig} (x : Nat) (t : Term F) :
    ¬ StrictEncompasses (.var x) t := by
  intro ⟨⟨σ, hsub⟩, hnot⟩
  cases (subtermEq_iff_eq_or_strict.mp hsub) with
  | inl heq =>
    cases t with
    | var y =>
      apply hnot
      refine ⟨fun _ => .var y, ?_⟩
      simp only [subst]
      exact .refl _
    | app _ _ => simp [subst] at heq
  | inr hst =>
    rcases hst with ⟨_, _, _, heq, _⟩
    cases heq

/-- Main Theorem 3a: StrictEncompasses is NOT maximal in P (for ANY signature F). -/
theorem strictEncompasses_not_maximal {F : Sig} :
    ∃ R : Term F → Term F → Prop,
      PreservesTerm R ∧
      (∀ s t, StrictEncompasses s t → R s t) ∧
      (∃ s t, R s t ∧ ¬ StrictEncompasses s t) := by
  let R : Term F → Term F → Prop := fun s t =>
    StrictEncompasses s t ∨ (s = .var 1 ∧ t = .var 0)
  refine ⟨R, ?_, fun _ _ h => Or.inl h, ⟨.var 1, .var 0, Or.inr ⟨rfl, rfl⟩, not_strictEncompasses_var 1 (.var 0)⟩⟩
  intro S hS hSterm f hstep
  -- Notice that from .var 0, NO step in R ∪ S is possible!
  have hno_from_0 : ∀ u, ¬ (R (.var 0) u ∨ S (.var 0) u) := by
    intro u hu
    cases hu with
    | inl hr =>
      cases hr with
      | inl henc => exact not_strictEncompasses_var 0 u henc
      | inr h10 => cases h10.1
    | inr hs => exact terminating_rewrite_no_var_lhs hS hSterm 0 u hs
  -- Therefore the step (var 1, var 0) can NEVER be taken in f (else f (n + 1) = var 0 gets stuck)!
  apply strictEncompasses_preservesTerm S hS hSterm f
  intro n
  cases hstep n with
  | inl hr =>
    cases hr with
    | inl henc => exact Or.inl henc
    | inr h10 =>
      have hf1 : f (n + 1) = .var 0 := h10.2
      have hnext := hstep (n + 1)
      rw [hf1] at hnext
      exact False.elim (hno_from_0 (f (n + 2)) hnext)
  | inr hs => exact Or.inr hs

/-- Main Theorem 3b: P has NO coarsest (greatest) element (for ANY signature F). -/
theorem no_coarsest_in_P {F : Sig} :
    ¬ ∃ R : Term F → Term F → Prop,
      PreservesTerm R ∧ ∀ R', PreservesTerm R' → ∀ s t, R' s t → R s t := by
  intro ⟨R, hRpres, hRmax⟩
  let R₁ : Term F → Term F → Prop := fun s t => s = .var 0 ∧ t = .var 1
  let R₂ : Term F → Term F → Prop := fun s t => s = .var 1 ∧ t = .var 0
  have h1 : PreservesTerm R₁ := by
    intro S hS hSterm f hstep
    apply hSterm f
    intro n
    cases hstep n with
    | inl hr =>
      have hf1 : f (n + 1) = .var 1 := hr.2
      have hnext := hstep (n + 1)
      rw [hf1] at hnext
      cases hnext with
      | inl hr2 => cases hr2.1
      | inr hs2 => exact False.elim (terminating_rewrite_no_var_lhs hS hSterm 1 _ hs2)
    | inr hs => exact hs
  have h2 : PreservesTerm R₂ := by
    intro S hS hSterm f hstep
    apply hSterm f
    intro n
    cases hstep n with
    | inl hr =>
      have hf1 : f (n + 1) = .var 0 := hr.2
      have hnext := hstep (n + 1)
      rw [hf1] at hnext
      cases hnext with
      | inl hr2 => cases hr2.1
      | inr hs2 => exact False.elim (terminating_rewrite_no_var_lhs hS hSterm 0 _ hs2)
    | inr hs => exact hs
  have h01 : R (.var 0) (.var 1) := hRmax R₁ h1 (.var 0) (.var 1) ⟨rfl, rfl⟩
  have h10 : R (.var 1) (.var 0) := hRmax R₂ h2 (.var 1) (.var 0) ⟨rfl, rfl⟩
  have hbot_rew : IsRewriteRel (fun (_ _ : Term F) => False) :=
    ⟨fun _ _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
  have hbot_term : Terminating (fun (_ _ : Term F) => False) := fun _ hf => hf 0
  exact not_terminating_of_cycle2 (.var 0) (.var 1) (Or.inl h01) (Or.inl h10)
    (hRpres _ hbot_rew hbot_term)

/-! ### Section 10: Even Modulo Variable Renaming, P Has No Coarsest Element -/

/-- Transitive closure of a binary relation. -/
inductive TransClos {α : Type} (R : α → α → Prop) : α → α → Prop where
  | single {a b : α} : R a b → TransClos R a b
  | tail {a b c : α} : TransClos R a b → R b c → TransClos R a c

theorem transClos_trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : TransClos R a b) (h2 : TransClos R b c) : TransClos R a c := by
  induction h2 with
  | single h => exact .tail h1 h
  | tail _ h ih => exact .tail ih h

theorem transClos_isRewriteRel {F : Sig} {S : Term F → Term F → Prop}
    (hS : IsRewriteRel S) : IsRewriteRel (TransClos S) := by
  refine ⟨?_, ?_⟩
  · intro f i a1 a2 hneq hstep
    -- Generalize a1 i and a2 i using an update function
    have hgen : ∀ u v : Term F, TransClos S u v →
        TransClos S (.app f (fun j => if j = i then u else a1 j))
                    (.app f (fun j => if j = i then v else a1 j)) := by
      intro u v huv
      induction huv with
      | single h =>
        apply TransClos.single
        apply hS.1 f i
        · intro j hji; simp [hji]
        · simp [h]
      | tail _ h ih =>
        apply TransClos.tail ih
        apply hS.1 f i
        · intro j hji; simp [hji]
        · simp [h]
    have ha1 : (fun j => if j = i then a1 i else a1 j) = a1 := by
      funext j
      split
      · next h => rw [h]
      · rfl
    have ha2 : (fun j => if j = i then a2 i else a1 j) = a2 := by
      funext j
      split
      · next h => rw [h]
      · next h => exact hneq j h
    have hres := hgen (a1 i) (a2 i) hstep
    rw [ha1, ha2] at hres
    exact hres
  · intro s t σ hstep
    induction hstep with
    | single h => exact .single (hS.2 _ _ σ h)
    | tail _ h ih => exact .tail ih (hS.2 _ _ σ h)

theorem transClos_terminating {F : Sig} {S : Term F → Term F → Prop}
    (hSterm : Terminating S) : Terminating (TransClos S) := by
  -- Prove by accessibility: every term is Acc (fun y x => S x y)
  have hacc : ∀ t : Term F, Acc (fun y x => S x y) t := by
    intro t
    apply Classical.byContradiction
    intro hnot
    have hstep : ∀ u : Term F, ¬ Acc (fun y x => S x y) u →
        ∃ v, S u v ∧ ¬ Acc (fun y x => S x y) v := by
      intro u hnu
      apply Classical.byContradiction
      intro hno
      apply hnu
      refine Acc.intro u (fun v hsv => ?_)
      apply Classical.byContradiction
      intro hnv
      exact hno ⟨v, hsv, hnv⟩
    let nextU : (p : { u : Term F // ¬ Acc (fun y x => S x y) u }) →
        { p' : { u : Term F // ¬ Acc (fun y x => S x y) u } // S p.1 p'.1 } :=
      fun p =>
        let h := hstep p.1 p.2
        ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩
    let seq : Nat → { u : Term F // ¬ Acc (fun y x => S x y) u } :=
      Nat.rec ⟨t, hnot⟩ (fun _ prev => (nextU prev).1)
    exact hSterm (fun k => (seq k).1) (fun k => (nextU (seq k)).2)
  have hacc_tc : ∀ t : Term F, Acc (fun y x => TransClos S x y) t := by
    intro t
    induction (hacc t) with
    | intro x _ ih =>
      refine Acc.intro x (fun y hxy => ?_)
      -- Peel off the first S-step of TransClos S x y
      have hfirst : ∀ a b : Term F, TransClos S a b → ∃ c, S a c ∧ (c = b ∨ TransClos S c b) := by
        intro a b hab
        induction hab with
        | single h => exact ⟨_, h, Or.inl rfl⟩
        | tail _ h ih2 =>
          rcases ih2 with ⟨c, hac, hcb⟩
          cases hcb with
          | inl heq => rw [heq] at hac; exact ⟨_, hac, Or.inr (.single h)⟩
          | inr htc => exact ⟨c, hac, Or.inr (.tail htc h)⟩
      rcases hfirst x y hxy with ⟨c, hxc, hcy⟩
      have hac : Acc (fun y x => TransClos S x y) c := ih c hxc
      cases hcy with
      | inl heq => rw [← heq]; exact hac
      | inr htc => exact Acc.inv hac htc
  intro f hstep
  have hno : ∀ t : Term F, Acc (fun y x => TransClos S x y) t →
      ∀ g : Nat → Term F, g 0 = t → ¬ (∀ n, TransClos S (g n) (g (n + 1))) := by
    intro t hact
    induction hact with
    | intro x _ ih =>
      intro g hg0 hg
      have h0 : TransClos S x (g 1) := hg0 ▸ hg 0
      exact ih (g 1) h0 (fun n => g (n + 1)) rfl (fun n => hg (n + 1))
  exact hno (f 0) (hacc_tc (f 0)) f rfl hstep

/-- Unary application helper for a symbol of arity 1. -/
def uapp {F : Sig} (f : F.Sym) (t : Term F) : Term F :=
  .app f (fun _ => t)

theorem uapp_ctx {F : Sig} {S : Term F → Term F → Prop} (hctx : ClosedUnderContext S)
    {f : F.Sym} (hf : F.arity f = 1) {u v : Term F} (h : S u v) :
    S (uapp f u) (uapp f v) := by
  let i0 : Fin (F.arity f) := ⟨0, by omega⟩
  apply hctx f i0 (fun _ => u) (fun _ => v)
  · intro j hji
    have hj : j = i0 := by apply Fin.ext; have := j.isLt; omega
    exact False.elim (hji hj)
  · exact h

theorem subst_uapp {F : Sig} (σ : Subst F) (f : F.Sym) (t : Term F) :
    subst σ (uapp f t) = uapp f (subst σ t) := rfl

/-- The renaming-invariant non-encompassment relation R_loop for two distinct unary symbols `a, b`. -/
def RLoop {F : Sig} (a b : F.Sym) (s t : Term F) : Prop :=
  ∃ y z : Nat,
    s = uapp b (uapp a (uapp a (uapp b (.var y)))) ∧
    t = uapp a (uapp b (uapp a (.var z)))

theorem RLoop_preservesTerm {F : Sig} {a b : F.Sym}
    (ha : F.arity a = 1) (hb : F.arity b = 1) (hne : a ≠ b) :
    PreservesTerm (RLoop a b) := by
  intro S hS hSterm f hstep
  have hTC_rew := transClos_isRewriteRel hS
  have hTC_term := transClos_terminating hSterm
  -- Since S is terminating, RLoop must fire at least twice in f, with an S⁺-segment between them.
  have exists_R_after : ∀ n, ∃ m, n ≤ m ∧ RLoop a b (f m) (f (m + 1)) := by
    intro n
    apply Classical.byContradiction
    intro hno
    apply hSterm (fun k => f (n + k))
    intro k
    cases hstep (n + k) with
    | inl hr => exact False.elim (hno ⟨n + k, Nat.le_add_right n k, hr⟩)
    | inr hs => exact hs
  rcases exists_R_after 0 with ⟨m₁, _, hr₁⟩
  -- Find the FIRST m₂ ≥ m₁ + 1 where RLoop fires (by well-ordering on Nat).
  have hfirst_R : ∀ d, (∃ k, k ≤ d ∧ RLoop a b (f (m₁ + 1 + k)) (f (m₁ + 1 + k + 1))) →
      ∃ k, RLoop a b (f (m₁ + 1 + k)) (f (m₁ + 1 + k + 1)) ∧
           ∀ j, j < k → S (f (m₁ + 1 + j)) (f (m₁ + 1 + j + 1)) := by
    intro d
    induction d with
    | zero =>
      intro ⟨k, hk, hrk⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨0, hrk, fun j hj => by omega⟩
    | succ d ih =>
      intro ⟨k, hk, hrk⟩
      by_cases hex : ∃ k', k' ≤ d ∧ RLoop a b (f (m₁ + 1 + k')) (f (m₁ + 1 + k' + 1))
      · exact ih hex
      · have hkd : k = d + 1 := by
          apply Classical.byContradiction
          intro hne'
          exact hex ⟨k, by omega, hrk⟩
        subst hkd
        refine ⟨d + 1, hrk, fun j hj => ?_⟩
        cases hstep (m₁ + 1 + j) with
        | inl hrj => exact False.elim (hex ⟨j, by omega, hrj⟩)
        | inr hsj => exact hsj
  rcases exists_R_after (m₁ + 1) with ⟨m₂_raw, hm₂_ge, hr₂_raw⟩
  have hex_k : ∃ k, k ≤ (m₂_raw - (m₁ + 1)) ∧
      RLoop a b (f (m₁ + 1 + k)) (f (m₁ + 1 + k + 1)) := by
    refine ⟨m₂_raw - (m₁ + 1), Nat.le_refl _, ?_⟩
    have heq : m₁ + 1 + (m₂_raw - (m₁ + 1)) = m₂_raw := by omega
    rw [heq]
    exact hr₂_raw
  rcases hfirst_R (m₂_raw - (m₁ + 1)) hex_k with ⟨k, hr₂, hallS⟩
  rcases hr₁ with ⟨_, z, _, hf1⟩
  rcases hr₂ with ⟨y, _, hf2, _⟩
  -- k cannot be 0 because f (m₁ + 1) has root a while f (m₁ + 1 + k) has root b ≠ a!
  have hk_pos : 0 < k := by
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hf2
      rw [hf1] at hf2
      exact False.elim (hne (term_app_inj_sym hf2))
    | succ _ => exact Nat.zero_lt_succ _
  -- Build TransClos S (f (m₁ + 1)) (f (m₁ + 1 + k))
  have htc : ∀ j, j < k → TransClos S (f (m₁ + 1)) (f (m₁ + 1 + (j + 1))) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact .single (hallS 0 hk_pos)
    | succ j ih =>
      intro hlt
      exact .tail (ih (by omega)) (hallS (j + 1) hlt)
  have htc_full : TransClos S (uapp a (uapp b (uapp a (.var z))))
      (uapp b (uapp a (uapp a (uapp b (.var y))))) := by
    have h := htc (k - 1) (by omega)
    have heq : m₁ + 1 + (k - 1 + 1) = m₁ + 1 + k := by omega
    rw [heq, hf1, hf2] at h
    exact h
  -- Now derive a contradiction with hTC_term in both cases y = z and y ≠ z!
  by_cases hyz : y = z
  · subst hyz
    -- Step 1: substitute y ↦ ua (.var 0)
    have h1 := hTC_rew.2 _ _ (fun _ => uapp a (.var 0)) htc_full
    simp only [subst_uapp, subst] at h1
    -- Step 2: apply context ub (ua □) to htc_full instantiated with y ↦ .var 0
    have h2_base := hTC_rew.2 _ _ (fun _ => .var 0) htc_full
    simp only [subst_uapp, subst] at h2_base
    have h2 : TransClos S (uapp b (uapp a (uapp a (uapp b (uapp a (.var 0))))))
        (uapp b (uapp a (uapp b (uapp a (uapp a (uapp b (.var 0))))))) :=
      uapp_ctx hTC_rew.1 hb (uapp_ctx hTC_rew.1 ha h2_base)
    have hloop : TransClos S (uapp a (uapp b (uapp a (uapp a (.var 0)))))
        (uapp b (uapp a (uapp b (uapp a (uapp a (uapp b (.var 0))))))) :=
      transClos_trans h1 h2
    -- Note that RHS = ub (subst (fun _ => ub (.var 0)) LHS)!
    let u0 := uapp a (uapp b (uapp a (uapp a (.var 0))))
    let σb : Subst F := fun _ => uapp b (.var 0)
    have hloop' : TransClos S u0 (uapp b (subst σb u0)) := hloop
    let seq : Nat → Term F := Nat.rec u0 (fun _ prev => uapp b (subst σb prev))
    apply hTC_term seq
    intro n
    induction n with
    | zero => exact hloop'
    | succ m ih => exact uapp_ctx hTC_rew.1 hb (hTC_rew.2 _ _ σb ih)
  · -- Case y ≠ z: substitute y ↦ uapp a (uapp b (uapp a (.var z))), others ↦ var
    let u0 := uapp a (uapp b (uapp a (.var z)))
    let σy : Subst F := fun w => if w = y then u0 else .var w
    have hloop := hTC_rew.2 _ _ σy htc_full
    simp only [subst_uapp, subst, σy, ↓reduceIte, Ne.symm hyz] at hloop
    -- hloop : TransClos S u0 (ub (ua (ua (ub u0))))
    let wrap : Term F → Term F := fun t => uapp b (uapp a (uapp a (uapp b t)))
    let seq : Nat → Term F := Nat.rec u0 (fun _ prev => wrap prev)
    apply hTC_term seq
    intro n
    induction n with
    | zero => exact hloop
    | succ m ih =>
      exact uapp_ctx hTC_rew.1 hb (uapp_ctx hTC_rew.1 ha (uapp_ctx hTC_rew.1 ha (uapp_ctx hTC_rew.1 hb ih)))

/-- `ub (ua (ua (ub (var 0))))` does NOT encompass `ua (ub (ua (var 0)))`. -/
theorem not_encompasses_loop {F : Sig} {a b : F.Sym}
    (ha : F.arity a = 1) (hb : F.arity b = 1) (hne : a ≠ b) :
    ¬ Encompasses (uapp b (uapp a (uapp a (uapp b (.var 0)))))
                  (uapp a (uapp b (uapp a (.var 0)))) := by
  intro ⟨σ, hsub⟩
  simp only [subst_uapp, subst] at hsub
  have peel : ∀ (f : F.Sym) (u v : Term F), SubtermEq (uapp f u) v → uapp f u = v ∨ SubtermEq u v := by
    intro f u v h
    cases (subtermEq_iff_eq_or_strict.mp h) with
    | inl heq => exact Or.inl heq
    | inr hst =>
      rcases hst with ⟨f', args', i, heq, hsub'⟩
      have hff' : f = f' := term_app_inj_sym heq
      subst hff'
      have hargs := term_app_inj_args heq
      rw [← hargs] at hsub'
      exact Or.inr hsub'
  cases peel b _ _ hsub with
  | inl heq => exact hne (term_app_inj_sym heq).symm
  | inr h1 =>
    cases peel a _ _ h1 with
    | inl heq =>
      have h0 := congrFun (term_app_inj_args heq) ⟨0, by omega⟩
      exact hne (term_app_inj_sym h0)
    | inr h2 =>
      cases peel a _ _ h2 with
      | inl heq =>
        have h0 := congrFun (term_app_inj_args heq) ⟨0, by omega⟩
        have h00 := congrFun (term_app_inj_args h0) ⟨0, by omega⟩
        cases h00
      | inr h3 =>
        cases peel b _ _ h3 with
        | inl heq => exact hne (term_app_inj_sym heq).symm
        | inr h4 =>
          cases (subtermEq_iff_eq_or_strict.mp h4) with
          | inl heq => cases heq
          | inr hst => rcases hst with ⟨_, _, _, heq, _⟩; cases heq

/-- The 1-rule TRS `a(b(a(x))) → b(a(a(b(b(x)))))`. -/
inductive StepAB {F : Sig} (a b : F.Sym) : Term F → Term F → Prop where
  | root (t : Term F) :
      StepAB a b (uapp a (uapp b (uapp a t)))
                 (uapp b (uapp a (uapp a (uapp b (uapp b t)))))
  | ctx (f : F.Sym) (i : Fin (F.arity f)) (args₁ args₂ : Fin (F.arity f) → Term F) :
      (∀ j, j ≠ i → args₁ j = args₂ j) →
      StepAB a b (args₁ i) (args₂ i) →
      StepAB a b (.app f args₁) (.app f args₂)

theorem stepAB_isRewriteRel {F : Sig} (a b : F.Sym) : IsRewriteRel (StepAB a b) := by
  refine ⟨fun f i a1 a2 hneq h => .ctx f i a1 a2 hneq h, ?_⟩
  intro s t σ h
  induction h with
  | root u =>
    simp only [subst_uapp]
    exact .root (subst σ u)
  | ctx f i a1 a2 hneq _ ih =>
    simp only [subst]
    apply StepAB.ctx f i (fun j => subst σ (a1 j)) (fun j => subst σ (a2 j))
    · intro j hji; rw [hneq j hji]
    · exact ih

/-- Exact integer potential function proving termination of `a(b(a(x))) → b(a(a(b(b(x)))))`
    over ANY signature containing distinct unary symbols `a, b`. -/
noncomputable def phiAcc {F : Sig} (a b : F.Sym) (ha : F.arity a = 1) (hb : F.arity b = 1)
    (aCount bRun : Nat) : Term F → Nat
  | .var _ => 0
  | .app f args =>
    @dite _ (f = a) (Classical.propDecidable _)
      (fun hfa =>
        let bonus := if aCount > 0 ∧ bRun = 1 then aCount else 0
        bonus + phiAcc a b ha hb (aCount + 1) 0 (args ⟨0, by rw [hfa, ha]; exact Nat.zero_lt_one⟩))
      (fun _ =>
        @dite _ (f = b) (Classical.propDecidable _)
          (fun hfb =>
            phiAcc a b ha hb aCount (bRun + 1) (args ⟨0, by rw [hfb, hb]; exact Nat.zero_lt_one⟩))
          (fun _ =>
            sumFin (fun i => phiAcc a b ha hb 0 0 (args i))))

theorem phiAcc_uapp_a {F : Sig} {a b : F.Sym} (ha : F.arity a = 1) (hb : F.arity b = 1)
    (k r : Nat) (t : Term F) :
    phiAcc a b ha hb k r (uapp a t) =
      (if k > 0 ∧ r = 1 then k else 0) + phiAcc a b ha hb (k + 1) 0 t := by
  simp [phiAcc, uapp]

theorem phiAcc_uapp_b {F : Sig} {a b : F.Sym} (ha : F.arity a = 1) (hb : F.arity b = 1)
    (hne : a ≠ b) (k r : Nat) (t : Term F) :
    phiAcc a b ha hb k r (uapp b t) = phiAcc a b ha hb k (r + 1) t := by
  simp [phiAcc, uapp, Ne.symm hne]

theorem phiAcc_ge2_le {F : Sig} {a b : F.Sym} (ha : F.arity a = 1) (hb : F.arity b = 1) :
    ∀ (t : Term F) (k r₁ r₂ : Nat), 2 ≤ r₁ →
      phiAcc a b ha hb k r₁ t ≤ phiAcc a b ha hb k r₂ t
  | .var _, _, _, _, _ => Nat.le_refl 0
  | .app f args, k, r₁, r₂, hr₁ => by
    simp only [phiAcc]
    split
    · have hne1 : ¬ (k > 0 ∧ r₁ = 1) := by omega
      simp only [hne1, ↓reduceIte, Nat.zero_add]
      exact Nat.le_add_left _ _
    · split
      · exact phiAcc_ge2_le ha hb (args _) k (r₁ + 1) (r₂ + 1) (by omega)
      · exact Nat.le_refl _

theorem stepAB_phiAcc_lt {F : Sig} {a b : F.Sym}
    (ha : F.arity a = 1) (hb : F.arity b = 1) (hne : a ≠ b)
    {s t : Term F} (h : StepAB a b s t) :
    ∀ k r, phiAcc a b ha hb k r t < phiAcc a b ha hb k r s := by
  induction h with
  | root u =>
    intro k r
    rw [phiAcc_uapp_a ha hb, phiAcc_uapp_b ha hb hne, phiAcc_uapp_a ha hb]
    rw [phiAcc_uapp_b ha hb hne, phiAcc_uapp_a ha hb, phiAcc_uapp_a ha hb,
        phiAcc_uapp_b ha hb hne, phiAcc_uapp_b ha hb hne]
    have hle : phiAcc a b ha hb (k + 1 + 1) (0 + 1 + 1) u ≤ phiAcc a b ha hb (k + 1 + 1) 0 u :=
      phiAcc_ge2_le ha hb u (k + 1 + 1) 2 0 (Nat.le_refl 2)
    have hpos : (if k + 1 > 0 ∧ (0 + 1 : Nat) = 1 then k + 1 else 0) = k + 1 := by
      have h1 : k + 1 > 0 ∧ (0 + 1 : Nat) = 1 := ⟨Nat.zero_lt_succ k, rfl⟩
      simp [h1]
    have hzero : (if k + 1 > 0 ∧ (0 : Nat) = 1 then k + 1 else 0) = 0 := by
      simp
    rw [hpos, hzero]
    have hbound : (if k > 0 ∧ r + 1 = 1 then k else 0) ≤ k := by split <;> omega
    omega
  | ctx f i args₁ args₂ hneq _ ih =>
    intro k r
    simp only [phiAcc]
    split
    · next hfa =>
      have hlen : F.arity f = 1 := hfa ▸ ha
      have hi : (⟨0, by rw [hfa, ha]; exact Nat.zero_lt_one⟩ : Fin (F.arity f)) = i := by
        apply Fin.ext; have := i.isLt; omega
      rw [hi]
      exact Nat.add_lt_add_left (ih (k + 1) 0) _
    · split
      · next hfb =>
        have hlen : F.arity f = 1 := hfb ▸ hb
        have hi : (⟨0, by rw [hfb, hb]; exact Nat.zero_lt_one⟩ : Fin (F.arity f)) = i := by
          apply Fin.ext; have := i.isLt; omega
        rw [hi]
        exact ih k (r + 1)
      · apply sumFin_lt_of_le_lt _ i (ih 0 0)
        intro j
        by_cases hji : j = i
        · subst hji; exact Nat.le_of_lt (ih 0 0)
        · rw [hneq j hji]; exact Nat.le_refl _

theorem stepAB_terminating {F : Sig} {a b : F.Sym}
    (ha : F.arity a = 1) (hb : F.arity b = 1) (hne : a ≠ b) :
    Terminating (StepAB a b) :=
  terminating_of_nat_measure (phiAcc a b ha hb 0 0) (fun _ _ h => stepAB_phiAcc_lt ha hb hne h 0 0)

/-- Main Theorem 4a: `StrictEncompasses ∪ RLoop` does NOT preserve termination! -/
theorem strictEncompasses_union_RLoop_not_preservesTerm {F : Sig} {a b : F.Sym}
    (ha : F.arity a = 1) (hb : F.arity b = 1) (hne : a ≠ b) :
    ¬ PreservesTerm (fun s t => StrictEncompasses s t ∨ RLoop a b s t) := by
  intro hpres
  have hcomb := hpres (StepAB a b) (stepAB_isRewriteRel a b) (stepAB_terminating ha hb hne)
  let t0 := uapp b (uapp a (uapp a (uapp b (.var 0))))
  let t1 := uapp a (uapp b (uapp a (.var 0)))
  let t2 := uapp b (uapp a (uapp a (uapp b (uapp b (.var 0)))))
  have h01 : (StrictEncompasses t0 t1 ∨ RLoop a b t0 t1) ∨ StepAB a b t0 t1 :=
    Or.inl (Or.inr ⟨0, 0, rfl, rfl⟩)
  have h12 : (StrictEncompasses t1 t2 ∨ RLoop a b t1 t2) ∨ StepAB a b t1 t2 :=
    Or.inr (StepAB.root (.var 0))
  have h20_enc : StrictEncompasses t2 t0 := by
    refine ⟨⟨fun _ => uapp b (.var 0), ?_⟩, ?_⟩
    · simp only [t0, t2, subst_uapp, subst]
      exact .refl _
    · intro ⟨σ, hsub⟩
      have hsz1 := size_le_subst σ t2
      have hsz2 := subtermEq_size_le hsub
      have hsz_uapp : ∀ (f : F.Sym), F.arity f = 1 → ∀ u : Term F, size (uapp f u) = 1 + size u := by
        intro f hf u
        simp only [uapp, size]
        cases ha' : F.arity f with
        | zero => omega
        | succ k =>
          have hk : k = 0 := by omega
          subst hk
          simp [sumFin]
      have hs0 : size t0 = 5 := by
        simp only [t0, hsz_uapp b hb, hsz_uapp a ha, size]
      have hs2 : size t2 = 6 := by
        simp only [t2, hsz_uapp b hb, hsz_uapp a ha, size]
      omega
  have h20 : (StrictEncompasses t2 t0 ∨ RLoop a b t2 t0) ∨ StepAB a b t2 t0 :=
    Or.inl (Or.inl h20_enc)
  -- 3-step cycle t0 → t1 → t2 → t0
  let seq : Nat → Term F := fun n =>
    if n % 3 = 0 then t0 else if n % 3 = 1 then t1 else t2
  apply hcomb seq
  intro n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hnext : (n + 1) % 3 = 1 := by omega
    simp [seq, h0, hnext, h01]
  · have hnext : (n + 1) % 3 = 2 := by omega
    simp [seq, h1, hnext, h12]
  · have hnext : (n + 1) % 3 = 0 := by omega
    simp [seq, h2, hnext, h20]

/-- Main Theorem 4b: Over any signature with two distinct unary symbols `a, b`,
    NO relation in P can contain both `StrictEncompasses` and the renaming-invariant
    termination-preserving relation `RLoop a b`. In particular, neither `StrictEncompasses`
    nor any other relation is the coarsest (greatest) element of P (even among
    renaming-invariant relations). -/
theorem no_coarsest_even_renaming_invariant {F : Sig} {a b : F.Sym}
    (ha : F.arity a = 1) (hb : F.arity b = 1) (hne : a ≠ b) :
    ¬ ∃ R : Term F → Term F → Prop,
      PreservesTerm R ∧
      (∀ s t, StrictEncompasses s t → R s t) ∧
      (∀ s t, RLoop a b s t → R s t) := by
  intro ⟨R, hRpres, hRenc, hRloop⟩
  apply strictEncompasses_union_RLoop_not_preservesTerm ha hb hne
  intro S hS hSterm f hstep
  apply hRpres S hS hSterm f
  intro n
  cases hstep n with
  | inl h =>
    cases h with
    | inl henc => exact Or.inl (hRenc _ _ henc)
    | inr hrl => exact Or.inl (hRloop _ _ hrl)
  | inr hs => exact Or.inr hs

/-! ### Section 11: Master Resolution Theorems for RTA Open Problem #29 -/

/-- Complete resolution of Question 1 of RTA Open Problem #29 (fully invariant case):
    For every signature `F` with at least one ground term, `GroundSubterm` is the UNIQUE
    coarsest (greatest) fully invariant relation whose union with any terminating rewrite
    relation is terminating. -/
theorem rta29_question1_resolution {F : Sig} (hg : ∃ g : Term F, IsGround g) :
    ClosedUnderSubst (GroundSubterm (F := F)) ∧
    PreservesTerm (GroundSubterm (F := F)) ∧
    (∀ R : Term F → Term F → Prop,
      ClosedUnderSubst R → PreservesTerm R → ∀ s t, R s t → GroundSubterm s t) :=
  ⟨groundSubterm_closedUnderSubst, groundSubterm_preservesTerm hg,
   fun _ hfi hpres => coarsest_fully_invariant hfi hpres⟩

/-- Complete resolution of Question 2 of RTA Open Problem #29 (without full invariance):
    Strict encompassment preserves termination, is NOT maximal in P, P has NO coarsest
    element at all, and over any signature with two distinct unary symbols `a, b`, P has
    NO coarsest element even among renaming-invariant relations (no termination-preserving
    relation can contain both `StrictEncompasses` and `RLoop a b`). -/
theorem rta29_question2_resolution {F : Sig} {a b : F.Sym}
    (ha : F.arity a = 1) (hb : F.arity b = 1) (hne : a ≠ b) :
    PreservesTerm (StrictEncompasses (F := F)) ∧
    (∃ R : Term F → Term F → Prop,
      PreservesTerm R ∧
      (∀ s t, StrictEncompasses s t → R s t) ∧
      (∃ s t, R s t ∧ ¬ StrictEncompasses s t)) ∧
    (¬ ∃ R : Term F → Term F → Prop,
      PreservesTerm R ∧ ∀ R', PreservesTerm R' → ∀ s t, R' s t → R s t) ∧
    (PreservesTerm (RLoop a b) ∧
      ¬ Encompasses (uapp b (uapp a (uapp a (uapp b (.var 0)))))
                    (uapp a (uapp b (uapp a (.var 0)))) ∧
      ¬ ∃ R : Term F → Term F → Prop,
        PreservesTerm R ∧
        (∀ s t, StrictEncompasses s t → R s t) ∧
        (∀ s t, RLoop a b s t → R s t)) :=
  ⟨strictEncompasses_preservesTerm,
   strictEncompasses_not_maximal,
   no_coarsest_in_P,
   ⟨RLoop_preservesTerm ha hb hne,
    not_encompasses_loop ha hb hne,
    no_coarsest_even_renaming_invariant ha hb hne⟩⟩

end RTA29
