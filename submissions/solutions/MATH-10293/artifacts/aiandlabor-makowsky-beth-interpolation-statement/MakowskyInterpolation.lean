import Mathlib

/-!
# Makowsky's question on Beth definability and interpolation (MATH-10293)

Makowsky asked whether there is a compact logic that has the Beth definability property and
Δ-interpolation (Souslin–Kleene interpolation), but fails to have Craig interpolation.

We work with regular abstract logics over many-sorted first-order vocabularies, allowing
projective classes to introduce additional sorts, as in Makowsky and Shelah. Craig interpolation
is expressed in its equivalent separation form: any two disjoint projective classes can be
separated by an elementary class of the base vocabulary.

* **Sources:**
  - J. A. Makowsky, Compactness, Embeddings and Definability, in Model-Theoretic Logics (1985):
    <https://doi.org/10.1017/9781316717158.026>
  - J. A. Makowsky and S. Shelah, The Theorems of Beth and Craig in Abstract Model Theory I
    (1979): <https://shelah.logic.at/files/95345/62.pdf>
  - J. Väänänen, Interpolation in model theory (2025): <https://arxiv.org/abs/2507.19097>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines the statement and proves elementary properties.
  It does not settle the problem.
-/

universe u

namespace MakowskyInterpolation

/-- Tuples of elements whose sorts are listed in order. -/
def Tup {S : Type u} (D : S → Type u) : List S → Type u
  | [] => PUnit.{u + 1}
  | s :: ss => D s × Tup D ss

/-- Apply a family of maps to a tuple. -/
def mapTup {S T : Type u} {D : S → Type u} {E : T → Type u}
    (s : S → T) (g : ∀ a, D a → E (s a)) :
    (l : List S) → Tup D l → Tup E (l.map s)
  | [], _ => PUnit.unit
  | _ :: l, x => (g _ x.1, mapTup s g l x.2)

/-- A many-sorted vocabulary with relation and function symbols indexed by their sorts. -/
structure Sig where
  S : Type u
  R : List S → Type u
  F : List S → S → Type u

/-- A many-sorted structure with nonempty sorts. -/
structure Model (σ : Sig.{u}) where
  D : σ.S → Type u
  nonempty : ∀ s, Nonempty (D s)
  rel : {l : List σ.S} → σ.R l → Tup D l → Prop
  fn : {l : List σ.S} → {o : σ.S} → σ.F l o → Tup D l → D o

/-- A translation between vocabularies preserving the sorts of all symbols. -/
structure Emb (σ τ : Sig.{u}) where
  s : σ.S → τ.S
  r : {l : List σ.S} → σ.R l → τ.R (l.map s)
  f : {l : List σ.S} → {o : σ.S} → σ.F l o → τ.F (l.map s) (s o)

/-- All relation symbols of a vocabulary. -/
abbrev AllR (σ : Sig.{u}) := Σ l : List σ.S, σ.R l

/-- All function symbols of a vocabulary. -/
abbrev AllF (σ : Sig.{u}) := Σ l : List σ.S, Σ o : σ.S, σ.F l o

def Emb.allR {σ τ : Sig.{u}} (e : Emb σ τ) : AllR σ → AllR τ :=
  fun x => ⟨x.1.map e.s, e.r x.2⟩

def Emb.allF {σ τ : Sig.{u}} (e : Emb σ τ) : AllF σ → AllF τ :=
  fun x => ⟨x.1.map e.s, e.s x.2.1, e.f x.2.2⟩

/-- The translation is an inclusion of vocabularies. -/
def Emb.Injective {σ τ : Sig.{u}} (e : Emb σ τ) : Prop :=
  Function.Injective e.s ∧ Function.Injective e.allR ∧ Function.Injective e.allF

/-- The translation is a renaming of vocabularies. -/
def Emb.Bijective {σ τ : Sig.{u}} (e : Emb σ τ) : Prop :=
  Function.Bijective e.s ∧ Function.Bijective e.allR ∧ Function.Bijective e.allF

/-- N expands M along e, up to sortwise bijections of the underlying domains. -/
def Expands {σ τ : Sig.{u}} (e : Emb σ τ) (N : Model τ) (M : Model σ) : Prop :=
  ∃ g : ∀ s, M.D s ≃ N.D (e.s s),
    (∀ (l : List σ.S) (r : σ.R l) (xs : Tup M.D l),
      N.rel (e.r r) (mapTup e.s (fun s => g s) l xs) ↔ M.rel r xs) ∧
    (∀ (l : List σ.S) (o : σ.S) (f : σ.F l o) (xs : Tup M.D l),
      N.fn (e.f f) (mapTup e.s (fun s => g s) l xs) = g o (M.fn f xs))

/-- The identity translation of a vocabulary. -/
def Emb.id (σ : Sig.{u}) : Emb σ σ where
  s := fun s => s
  r := fun {l} r => cast (congrArg σ.R (List.map_id l).symm) r
  f := fun {l o} f => cast (congrArg (fun k => σ.F k o) (List.map_id l).symm) f

/-- A vocabulary is finite if it has finitely many sorts and symbols. -/
def Sig.IsFinite (σ : Sig.{u}) : Prop :=
  Finite σ.S ∧ Finite (AllR σ) ∧ Finite (AllF σ)

/-- A proposition lifted into the universe of vocabularies. -/
inductive EqW : Prop → Type u where
  | intro {p : Prop} : p → EqW p

theorem EqW.down {p : Prop} : EqW.{u} p → p
  | .intro h => h

/-- Add a fresh relation symbol of the specified sorts. -/
def Sig.withRel (σ : Sig.{u}) (k : List σ.S) : Sig.{u} where
  S := σ.S
  R := fun l => σ.R l ⊕ EqW.{u} (l = k)
  F := σ.F

/-- Positions in a list of sorts. -/
inductive Pos {S : Type u} : List S → S → Type u where
  | here {s : S} {l : List S} : Pos (s :: l) s
  | there {s t : S} {l : List S} : Pos l t → Pos (s :: l) t

/-- Add a fresh constant for each position of a list of sorts. -/
def Sig.withConsts (σ : Sig.{u}) (k : List σ.S) : Sig.{u} where
  S := σ.S
  R := σ.R
  F := fun l o => σ.F l o ⊕ (EqW.{u} (l = []) × Pos k o)

/-- Read the element at a given position of a tuple. -/
def Tup.at {S : Type u} {D : S → Type u} :
    {l : List S} → {s : S} → Tup D l → Pos l s → D s
  | _, _, x, .here => x.1
  | _, _, x, .there p => Tup.at x.2 p

/-- Expand a structure by a given interpretation of a fresh relation. -/
def addRel {σ : Sig.{u}} {k : List σ.S} (M : Model σ) (P : Tup M.D k → Prop) :
    Model (σ.withRel k) where
  D := M.D
  nonempty := M.nonempty
  rel := fun r xs =>
    match r with
    | Sum.inl r => M.rel r xs
    | Sum.inr h => P (cast (congrArg (Tup M.D) h.down) xs)
  fn := M.fn

/-- Expand a structure by constants naming the elements of a tuple. -/
def addConsts {σ : Sig.{u}} {k : List σ.S} (M : Model σ) (a : Tup M.D k) :
    Model (σ.withConsts k) where
  D := M.D
  nonempty := M.nonempty
  rel := M.rel
  fn := fun r xs =>
    match r with
    | Sum.inl f => M.fn f xs
    | Sum.inr c => Tup.at a c.2

/-- Add a fresh unary relation for each sort, used to select a substructure. -/
def Unary {S : Type u} : List S → Type u
  | [_] => PUnit.{u + 1}
  | _ => PEmpty.{u + 1}

def Sig.withUnary (σ : Sig.{u}) : Sig.{u} where
  S := σ.S
  R := fun l => σ.R l ⊕ Unary l
  F := σ.F

/-- Expand a structure by unary predicates selecting subsets of its sorts. -/
def addUnary {σ : Sig.{u}} (M : Model σ) (U : ∀ s, M.D s → Prop) :
    Model σ.withUnary where
  D := M.D
  nonempty := M.nonempty
  rel := fun {l} r xs =>
    match l, r, xs with
    | _, Sum.inl r, xs => M.rel r xs
    | [_], Sum.inr _, xs => U _ xs.1
    | [], Sum.inr h, _ => PEmpty.elim h
    | _ :: _ :: _, Sum.inr h, _ => PEmpty.elim h
  fn := M.fn

/-- Apply a sort-preserving family of maps to a tuple. -/
def sameTup {S : Type u} {D E : S → Type u} (g : ∀ s, D s → E s) :
    (l : List S) → Tup D l → Tup E l
  | [], _ => PUnit.unit
  | _ :: l, x => (g _ x.1, sameTup g l x.2)

/-- N is the substructure of M induced by the selected subsets. -/
def Induced {σ : Sig.{u}} (M N : Model σ) (U : ∀ s, M.D s → Prop) : Prop :=
  ∃ g : ∀ s, N.D s → M.D s,
    (∀ s, Function.Injective (g s)) ∧
    (∀ s x, (∃ y, g s y = x) ↔ U s x) ∧
    (∀ (l : List σ.S) (r : σ.R l) (xs : Tup N.D l),
      N.rel r xs ↔ M.rel r (sameTup g l xs)) ∧
    (∀ (l : List σ.S) (o : σ.S) (f : σ.F l o) (xs : Tup N.D l),
      g o (N.fn f xs) = M.fn f (sameTup g l xs))

/-- An abstract logic assigns sentences and a satisfaction relation to every vocabulary. -/
structure Logic where
  Sent : Sig.{u} → Type (u + 1)
  sat : (σ : Sig.{u}) → Model σ → Sent σ → Prop

/-- Constants of a given sort. -/
abbrev Const (σ : Sig.{u}) (s : σ.S) := σ.F [] s

/-- Evaluate a tuple of constants. -/
def evalConsts {σ : Sig.{u}} (M : Model σ) :
    (l : List σ.S) → Tup (Const σ) l → Tup M.D l
  | [], _ => PUnit.unit
  | _ :: l, c => (M.fn c.1 PUnit.unit, evalConsts M l c.2)

/-- Standard closure and invariance properties of regular abstract logics. -/
structure Regular (L : Logic.{u}) : Prop where
  /-- Sentences remain meaningful in larger vocabularies. -/
  expansion : ∀ (σ τ : Sig.{u}) (e : Emb σ τ), e.Injective →
    ∀ φ : L.Sent σ, ∃ ψ : L.Sent τ,
      ∀ (N : Model τ) (M : Model σ), Expands e N M → (L.sat τ N ψ ↔ L.sat σ M φ)
  /-- Each sentence depends on only finitely many sorts and symbols. -/
  finite_occurrence : ∀ (σ : Sig.{u}) (φ : L.Sent σ),
    ∃ (τ : Sig.{u}) (e : Emb τ σ), e.Injective ∧ τ.IsFinite ∧
      ∃ ψ : L.Sent τ,
        ∀ (N : Model σ) (M : Model τ), Expands e N M → (L.sat σ N φ ↔ L.sat τ M ψ)
  /-- Satisfaction is invariant under isomorphism. -/
  isomorphism : ∀ (σ : Sig.{u}) (φ : L.Sent σ) (M N : Model σ),
    Expands (Emb.id σ) N M → (L.sat σ N φ ↔ L.sat σ M φ)
  /-- The logic is closed under renaming vocabularies. -/
  rename_symbols : ∀ (σ τ : Sig.{u}) (e : Emb σ τ), e.Bijective →
    ∀ φ : L.Sent σ, ∃ ψ : L.Sent τ,
      ∀ (N : Model τ) (M : Model σ), Expands e N M → (L.sat τ N ψ ↔ L.sat σ M φ)
  /-- Every vocabulary has a true sentence. -/
  truth : ∀ σ : Sig.{u}, ∃ φ : L.Sent σ, ∀ M : Model σ, L.sat σ M φ
  negation : ∀ (σ : Sig.{u}) (φ : L.Sent σ),
    ∃ ψ : L.Sent σ, ∀ M, L.sat σ M ψ ↔ ¬ L.sat σ M φ
  conjunction : ∀ (σ : Sig.{u}) (φ ψ : L.Sent σ),
    ∃ θ : L.Sent σ, ∀ M, L.sat σ M θ ↔ L.sat σ M φ ∧ L.sat σ M ψ
  /-- Atomic equality between constants. -/
  equality : ∀ (σ : Sig.{u}) (s : σ.S) (c d : Const σ s),
    ∃ φ : L.Sent σ, ∀ M, L.sat σ M φ ↔ M.fn c PUnit.unit = M.fn d PUnit.unit
  /-- Atomic relations between constants. -/
  relation : ∀ (σ : Sig.{u}) (l : List σ.S) (r : σ.R l) (c : Tup (Const σ) l),
    ∃ φ : L.Sent σ, ∀ M, L.sat σ M φ ↔ M.rel r (evalConsts M l c)
  /-- Atomic equations involving functions applied to constants. -/
  function : ∀ (σ : Sig.{u}) (l : List σ.S) (o : σ.S) (f : σ.F l o)
      (c : Tup (Const σ) l) (d : Const σ o),
    ∃ φ : L.Sent σ, ∀ M, L.sat σ M φ ↔ M.fn f (evalConsts M l c) = M.fn d PUnit.unit
  /-- Existential quantification over a tuple of fresh constants. -/
  existential : ∀ (σ : Sig.{u}) (k : List σ.S) (φ : L.Sent (σ.withConsts k)),
    ∃ ψ : L.Sent σ, ∀ M : Model σ,
      L.sat σ M ψ ↔ ∃ a : Tup M.D k, L.sat (σ.withConsts k) (addConsts M a) φ
  /-- Relativization to nonempty subsets selected by unary predicates. -/
  relativization : ∀ (σ : Sig.{u}) (φ : L.Sent σ),
    ∃ ψ : L.Sent σ.withUnary,
      ∀ (M N : Model σ) (U : ∀ s, M.D s → Prop), Induced M N U →
        (L.sat σ.withUnary (addUnary M U) ψ ↔ L.sat σ N φ)

/-- A class of structures defined by a single sentence. -/
def Elementary (L : Logic.{u}) {σ : Sig.{u}} (K : Model σ → Prop) : Prop :=
  ∃ φ : L.Sent σ, ∀ M, K M ↔ L.sat σ M φ

/-- A projective class: reducts of models of a sentence in a larger vocabulary.
The larger vocabulary may contain additional sorts. -/
def Projective (L : Logic.{u}) {σ : Sig.{u}} (K : Model σ → Prop) : Prop :=
  ∃ (τ : Sig.{u}) (e : Emb σ τ), e.Injective ∧
    ∃ φ : L.Sent τ, ∀ M : Model σ,
      K M ↔ ∃ N : Model τ, Expands e N M ∧ L.sat τ N φ

/-- Full compactness: every finitely satisfiable set of sentences is satisfiable. -/
def Compact (L : Logic.{u}) : Prop :=
  ∀ (σ : Sig.{u}) (T : Set (L.Sent σ)),
    (∀ F : Finset (L.Sent σ), (∀ φ ∈ F, φ ∈ T) →
      ∃ M : Model σ, ∀ φ ∈ F, L.sat σ M φ) →
    ∃ M : Model σ, ∀ φ ∈ T, L.sat σ M φ

/-- Craig interpolation in separation form: disjoint projective classes over the same
vocabulary are separated by an elementary class. -/
def Craig (L : Logic.{u}) : Prop :=
  ∀ (σ : Sig.{u}) (K₁ K₂ : Model σ → Prop),
    Projective L K₁ → Projective L K₂ →
    (∀ M, ¬ (K₁ M ∧ K₂ M)) →
    ∃ θ : L.Sent σ, ∀ M,
      (K₁ M → L.sat σ M θ) ∧ (L.sat σ M θ → ¬ K₂ M)

/-- Δ-interpolation: a projective class whose complement is also projective is elementary. -/
def DeltaInterpolation (L : Logic.{u}) : Prop :=
  ∀ (σ : Sig.{u}) (K : Model σ → Prop),
    Projective L K → Projective L (fun M => ¬ K M) → Elementary L K

/-- Beth's definability property: if a sentence determines a relation on each base structure
in at most one way, then the relation has an explicit definition that does not use it. -/
def Beth (L : Logic.{u}) : Prop :=
  ∀ (σ : Sig.{u}) (k : List σ.S) (φ : L.Sent (σ.withRel k)),
    (∀ (M : Model σ) (P Q : Tup M.D k → Prop),
      L.sat _ (addRel M P) φ → L.sat _ (addRel M Q) φ → ∀ a, P a ↔ Q a) →
    ∃ θ : L.Sent (σ.withConsts k),
      ∀ (M : Model σ) (P : Tup M.D k → Prop),
        L.sat _ (addRel M P) φ →
        ∀ a : Tup M.D k, P a ↔ L.sat _ (addConsts M a) θ

/-- Is there a regular compact abstract logic with the Beth property and Δ-interpolation
that does not have Craig interpolation? -/
def MakowskyInterpolationProblem : Prop :=
  ∃ L : Logic.{u}, Regular L ∧ Compact L ∧ Beth L ∧ DeltaInterpolation L ∧ ¬ Craig L

/-! ### Sanity checks -/

/-- Craig interpolation implies Δ-interpolation. -/
theorem craig_implies_delta (L : Logic.{u}) (h : Craig L) : DeltaInterpolation L := by
  intro σ K hK hKc
  obtain ⟨θ, hθ⟩ := h σ K (fun M => ¬ K M) hK hKc (fun M hM => hM.2 hM.1)
  refine ⟨θ, fun M => ⟨(hθ M).1, ?_⟩⟩
  intro hm
  by_contra hn
  exact (hθ M).2 hm hn

/-- Transporting a relation and a tuple along the same equality preserves evaluation. -/
theorem cast_rel {S : Type u} {D : S → Type u} {R : List S → Type u}
    (rel : {l : List S} → R l → Tup D l → Prop)
    {l l' : List S} (h : l = l') (r : R l) (x : Tup D l) :
    rel (cast (congrArg R h) r) (cast (congrArg (Tup D) h) x) ↔ rel r x := by
  subst h
  rfl

theorem cast_fn {S : Type u} {D : S → Type u} {F : List S → S → Type u}
    (fn : {l : List S} → {o : S} → F l o → Tup D l → D o)
    {l l' : List S} {o : S} (h : l = l') (f : F l o) (x : Tup D l) :
    fn (cast (congrArg (fun k => F k o) h) f) (cast (congrArg (Tup D) h) x) = fn f x := by
  subst h
  rfl

theorem mapTup_id {S : Type u} {D : S → Type u} :
    ∀ (l : List S) (x : Tup D l),
      mapTup (fun s => s) (fun _ y => y) l x =
        cast (congrArg (Tup D) (List.map_id l).symm) x
  | [], _ => rfl
  | s :: l, x => by
      have aux : ∀ (l₁ l₂ : List S) (h : l₁ = l₂) (a : D s) (y : Tup D l₁),
          ((a, cast (congrArg (Tup D) h) y) : Tup D (s :: l₂)) =
            cast (congrArg (Tup D) (congrArg (List.cons s) h)) (a, y) := by
        intro l₁ l₂ h a y
        subst h
        rfl
      simp only [mapTup]
      rw [mapTup_id l x.2]
      exact aux l (List.map id l) (List.map_id l).symm x.1 x.2

/-- Every structure expands itself along the identity translation. -/
theorem expands_self {σ : Sig.{u}} (M : Model σ) : Expands (Emb.id σ) M M := by
  refine ⟨fun s => Equiv.refl _, ?_, ?_⟩
  · intro l r xs
    change M.rel (cast _ r) (mapTup (fun s => s) (fun _ y => y) l xs) ↔ M.rel r xs
    rw [mapTup_id]
    exact cast_rel M.rel (List.map_id l).symm r xs
  · intro l o f xs
    change M.fn (cast _ f) (mapTup (fun s => s) (fun _ y => y) l xs) = M.fn f xs
    rw [mapTup_id]
    exact cast_fn M.fn (List.map_id l).symm f xs

/-- The identity translation does not identify distinct sorts or symbols. -/
theorem id_injective (σ : Sig.{u}) : (Emb.id σ).Injective := by
  have hr : ∀ (l l' : List σ.S) (h : l = l') (r : σ.R l),
      (⟨l', cast (congrArg σ.R h) r⟩ : AllR σ) = ⟨l, r⟩ := by
    intro l l' h r
    subst h
    rfl
  have hf : ∀ (l l' : List σ.S) (o : σ.S) (h : l = l') (f : σ.F l o),
      (⟨l', o, cast (congrArg (fun k => σ.F k o) h) f⟩ : AllF σ) = ⟨l, o, f⟩ := by
    intro l l' o h f
    subst h
    rfl
  refine ⟨fun _ _ h => h, ?_, ?_⟩
  · intro x y hxy
    have hx := hr x.1 _ (List.map_id x.1).symm x.2
    have hy := hr y.1 _ (List.map_id y.1).symm y.2
    exact hx.symm.trans (hxy.trans hy)
  · intro x y hxy
    have hx := hf x.1 _ x.2.1 (List.map_id x.1).symm x.2.2
    have hy := hf y.1 _ y.2.1 (List.map_id y.1).symm y.2.2
    exact hx.symm.trans (hxy.trans hy)

/-- In a regular logic, every elementary class is projective, by taking an expansion with no new symbols. -/
theorem elementary_implies_projective (L : Logic.{u}) (hL : Regular L) {σ : Sig.{u}}
    (K : Model σ → Prop) (hK : Elementary L K) : Projective L K := by
  obtain ⟨φ, hφ⟩ := hK
  refine ⟨σ, Emb.id σ, id_injective σ, φ, ?_⟩
  intro M
  constructor
  · intro hM
    exact ⟨M, expands_self M, (hφ M).mp hM⟩
  · rintro ⟨N, hN, hsat⟩
    exact (hφ M).mpr ((hL.isomorphism σ φ M N hN).mp hsat)

/-- Every finite set of sentences satisfies the compactness conclusion. -/
theorem compact_finite (L : Logic.{u}) (σ : Sig.{u}) (T : Set (L.Sent σ))
    (hT : T.Finite)
    (h : ∀ F : Finset (L.Sent σ), (∀ φ ∈ F, φ ∈ T) →
      ∃ M : Model σ, ∀ φ ∈ F, L.sat σ M φ) :
    ∃ M : Model σ, ∀ φ ∈ T, L.sat σ M φ := by
  classical
  obtain ⟨M, hM⟩ := h hT.toFinset (fun φ hφ => hT.mem_toFinset.mp hφ)
  exact ⟨M, fun φ hφ => hM φ (hT.mem_toFinset.mpr hφ)⟩

end MakowskyInterpolation
