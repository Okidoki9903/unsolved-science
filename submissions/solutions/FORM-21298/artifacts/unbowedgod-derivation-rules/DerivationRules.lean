import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fintype.Basic

namespace NambiarRules

/-! ## Open Problem 1 : the three derivation rules -/

universe u

/-- The data of an axiomatic theory that the paper's rules talk about: formulas with falsity and
implication, the set `Ax` of sentences the theory proves, the formula `D φ` ("`φ` can be derived")
and the formula `C` (consistency). -/
structure Theory where
  Form : Type u
  bot : Form
  imp : Form → Form → Form
  Ax : Set Form
  D : Form → Form
  C : Form

namespace Theory
variable (T : Theory.{u})

/-- Negation. -/
def neg (φ : T.Form) : T.Form := T.imp φ T.bot

/-- The calculus obtained from the theory by adding the paper's rules. `Der V Γ φ` means that `φ`
can be derived from the assumptions `Γ`; the parameter `V` says whether the Validity rule is
available. There is no implication introduction, so the only place where an assumption is
discharged is the Contradiction rule. -/
inductive Der (V : Prop) : Set T.Form → T.Form → Prop
  | ax {Γ φ} : φ ∈ T.Ax → Der V Γ φ
  | hyp {Γ φ} : φ ∈ Γ → Der V Γ φ
  | mp {Γ φ ψ} : Der V Γ (T.imp φ ψ) → Der V Γ φ → Der V Γ ψ
  /-- Rule 1 (Validity): from `D(u)` infer `F(u)`. -/
  | validity {Γ φ} : V → Der V Γ (T.D φ) → Der V Γ φ
  /-- Rule 2 (Introspection): from `F(u)` infer `D(u)`. -/
  | introspection {Γ φ} : Der V Γ φ → Der V Γ (T.D φ)
  /-- Rule 3 (Contradiction): if the starting assumption `F(u)` leads to `¬C`, infer `C → ¬D(u)`. -/
  | contradiction {Γ φ} : Der V {φ} (T.neg T.C) → Der V Γ (T.imp T.C (T.neg (T.D φ)))

/-- What is used about a significant theory (one that contains Zermelo-Fraenkel set theory):
propositional logic, the diagonal lemma for the formula `C → ¬D(x)`, and the formalized fact that
an inconsistent theory derives everything. All are theorems of ZF for the usual proof predicate. -/
structure Significant : Prop where
  k : ∀ φ ψ, T.imp φ (T.imp ψ φ) ∈ T.Ax
  s : ∀ φ ψ χ, T.imp (T.imp φ (T.imp ψ χ)) (T.imp (T.imp φ ψ) (T.imp φ χ)) ∈ T.Ax
  efq : ∀ φ, T.imp T.bot φ ∈ T.Ax
  diagonal : ∃ L, T.imp L (T.imp T.C (T.neg (T.D L))) ∈ T.Ax ∧
    T.imp (T.imp T.C (T.neg (T.D L))) L ∈ T.Ax
  explosion : ∀ φ, T.imp (T.neg T.C) (T.D φ) ∈ T.Ax

variable {T}

theorem Der.swap (h : T.Significant) {V : Prop} {Γ : Set T.Form} {φ ψ χ : T.Form}
    (h1 : Der T V Γ (T.imp φ (T.imp ψ χ))) (h2 : Der T V Γ ψ) : Der T V Γ (T.imp φ χ) :=
  .mp (.mp (.ax (h.s φ ψ χ)) h1) (.mp (.ax (h.k ψ φ)) h2)

/-- With Introspection and the Contradiction rule alone (no Validity rule, `V` arbitrary), a
significant theory derives its own inconsistency `¬C`, from no assumptions. -/
theorem derives_neg_C (h : T.Significant) (V : Prop) : Der T V ∅ (T.neg T.C) := by
  obtain ⟨L, h1, h2⟩ := h.diagonal
  have key : ∀ Γ : Set T.Form, Der T V Γ L → Der T V Γ (T.neg T.C) := fun Γ hL =>
    Der.swap h (.mp (.ax h1) hL) (.introspection hL)
  have hL : Der T V ∅ L := .mp (.ax h2) (.contradiction (key {L} (.hyp rfl)))
  exact key ∅ hL

/-- **Open Problem 1.** With all three rules, a significant theory derives every formula. -/
theorem derives_everything (h : T.Significant) (Γ : Set T.Form) (φ : T.Form) :
    Der T True Γ φ := by
  have mono : ∀ {V : Prop} {Γ Δ : Set T.Form} {ψ : T.Form}, Der T V Γ ψ → Γ ⊆ Δ → Der T V Δ ψ := by
    intro V Γ Δ ψ hd
    induction hd generalizing Δ with
    | ax h => exact fun _ => .ax h
    | hyp h => exact fun hs => .hyp (hs h)
    | mp _ _ ih1 ih2 => exact fun hs => .mp (ih1 hs) (ih2 hs)
    | validity hv _ ih => exact fun hs => .validity hv (ih hs)
    | introspection _ ih => exact fun hs => .introspection (ih hs)
    | contradiction hd _ => exact fun _ => .contradiction hd
  have h1 : Der T True Γ (T.neg T.C) := mono (derives_neg_C h True) (Set.empty_subset Γ)
  exact .validity trivial (.mp (.ax (h.explosion φ)) h1)

/-- The rules introduce contradictions: both `⊥` and `¬⊥` are derivable, whatever the theory. -/
theorem contradiction_derivable (h : T.Significant) :
    Der T True ∅ T.bot ∧ Der T True ∅ (T.neg T.bot) :=
  ⟨derives_everything h _ _, derives_everything h _ _⟩

/-- The paper's classification of formulas, with derivations taken in the extended calculus. -/
def Introversion (V : Prop) (φ : T.Form) : Prop :=
  Der T V {φ} (T.neg φ) ∧ Der T V {T.neg φ} φ

/-- "`F` is a profundity, if a derivation exists for neither `F` nor `¬F`, and it is not an
introversion." -/
def Profundity (V : Prop) (φ : T.Form) : Prop :=
  ¬ Der T V ∅ φ ∧ ¬ Der T V ∅ (T.neg φ) ∧ ¬ Introversion V φ

/-- **Conjecture, with derivations that use the rules.** No significant theory is profound. -/
theorem no_profundity (h : T.Significant) : ¬ ∃ φ : T.Form, Profundity True φ :=
  fun ⟨φ, hφ, _⟩ => hφ (derives_everything h _ φ)

end Theory

/-! ### Non-vacuity: a consistent significant theory

Formulas are sets of worlds of the two-world frame in which world `true` sees world `false`, the
theory proves exactly the sets true at both worlds, and `D φ` is the modal box. -/

/-- `D φ` holds at `w` when `φ` holds at all worlds seen from `w`. -/
def box (φ : Bool → Prop) : Bool → Prop := fun w => w = true → φ false

/-- The two-world model as a `Theory`. `C` is literally `∀ φ, ¬(D φ ∧ D ¬φ)`. -/
def model : Theory.{0} where
  Form := Bool → Prop
  bot := fun _ => False
  imp φ ψ := fun w => φ w → ψ w
  Ax := {φ | ∀ w, φ w}
  D := box
  C := fun w => ∀ φ : Bool → Prop, ¬ (box φ w ∧ box (fun v => ¬ φ v) w)

theorem model_C_false : ¬ model.C false := fun h =>
  h (fun _ => True) ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem model_C_true : model.C true := fun _ h => h.2 rfl (h.1 rfl)

theorem model_significant : model.Significant where
  k _ _ := fun _ a _ => a
  s _ _ _ := fun _ f g a => f a (g a)
  efq _ := fun _ h => False.elim h
  diagonal := by
    refine ⟨fun w => w = false, ?_, ?_⟩
    · rintro w rfl hC
      exact absurd hC model_C_false
    · intro w hw
      by_contra hne
      have hw' : w = true := by simpa using hne
      subst hw'
      exact hw model_C_true (fun _ => rfl)
  explosion φ := by
    intro w hw hw'
    subst hw'
    exact absurd model_C_true hw

/-- The base theory of the model is consistent, and its consistency statement is undecided by it. -/
theorem model_consistent : model.bot ∉ model.Ax ∧ model.C ∉ model.Ax ∧
    model.neg model.C ∉ model.Ax :=
  ⟨fun h => h true, fun h => model_C_false (h false), fun h => h true model_C_true⟩

/-- In the model, adding the rules does introduce a contradiction. -/
example : Theory.Der model True ∅ model.bot :=
  Theory.derives_everything model_significant _ _

/-! ## Open Problem 2 : the cardinal equation -/

open Cardinal

/-- The paper's `binom(κ, κ)`: the number of subsets of a set of size `κ` that have size `κ`. -/
noncomputable def fullSubsets (κ : Cardinal.{u}) : Cardinal.{u} :=
  #{s : Set κ.out // #s = κ}

/-- For infinite `κ`, a set of size `κ` has exactly `2 ^ κ` subsets of size `κ`. -/
theorem fullSubsets_eq {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : fullSubsets κ = 2 ^ κ := by
  refine le_antisymm ?_ ?_
  · have h := mk_subtype_le (fun s : Set κ.out => #s = κ)
    rwa [mk_set, mk_out] at h
  · have h1 : #(κ.out ⊕ κ.out) = #κ.out := by
      have h0 : #(κ.out ⊕ κ.out) = #κ.out + #κ.out := by simp
      rw [h0, mk_out, add_eq_self hκ]
    obtain ⟨e⟩ := Cardinal.eq.1 h1
    have hcard : ∀ s : Set κ.out,
        #(e '' (Set.range Sum.inl ∪ Sum.inr '' s) : Set κ.out) = κ := by
      intro s
      refine le_antisymm ((mk_set_le _).trans_eq (mk_out κ)) ?_
      rw [mk_image_eq e.injective]
      calc κ = #(Set.range (Sum.inl : κ.out → κ.out ⊕ κ.out)) := by
            rw [mk_range_eq _ Sum.inl_injective, mk_out]
        _ ≤ _ := mk_le_mk_of_subset Set.subset_union_left
    have h2 : #(Set κ.out) ≤ fullSubsets κ := by
      refine mk_le_of_injective (f := fun s : Set κ.out =>
        (⟨e '' (Set.range Sum.inl ∪ Sum.inr '' s), hcard s⟩ : {s : Set κ.out // #s = κ})) ?_
      intro s t hst
      have h3 := e.injective.image_injective (congrArg Subtype.val hst)
      ext x
      have h4 : ∀ s : Set κ.out,
          (Sum.inr x ∈ (Set.range Sum.inl ∪ Sum.inr '' s : Set (κ.out ⊕ κ.out))) ↔ x ∈ s := by
        intro s; simp
      rw [← h4 s, ← h4 t, h3]
    rwa [mk_set, mk_out] at h2

/-- **Open Problem 2.** The equation `ℵ_{α+1} = binom(ℵ_α, ℵ_α)` for all `α` is equivalent to the
generalized continuum hypothesis. -/
theorem equation_iff_gch :
    (∀ o : Ordinal.{u}, ℵ_ (Order.succ o) = fullSubsets (ℵ_ o)) ↔
      ∀ o : Ordinal.{u}, (2 : Cardinal.{u}) ^ ℵ_ o = ℵ_ (Order.succ o) := by
  refine forall_congr' fun o => ?_
  rw [fullSubsets_eq (aleph0_le_aleph o)]
  exact eq_comm

end NambiarRules

#print axioms NambiarRules.Theory.derives_everything
#print axioms NambiarRules.Theory.no_profundity
#print axioms NambiarRules.model_significant
#print axioms NambiarRules.equation_iff_gch
