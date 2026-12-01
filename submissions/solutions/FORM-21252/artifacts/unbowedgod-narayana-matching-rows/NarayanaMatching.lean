import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Narayana rows as matching numbers

L. Shapiro, "Some Open Questions about Random Walks, Involutions, Limiting Distributions, and
Generating Functions", Adv. Appl. Math. 27 (2001), question Q3.2, second part: is there a family of
graphs so that the coefficients of the `k`th row of the Narayana matrix come from the matching
polynomial of the `k`th member of the family?

Main results, for finite simple graphs:
* `narayana_row_iff`: row `n ≥ 1` is the sequence of matching numbers of some graph iff `n ≤ 4`.
* `shapiro_Q3_2_second_part`: no family of graphs works; every row `k ≥ 5` fails.
* `matchingPoly_ne`: the same statement about the coefficients of the matching polynomial.

Idea: the last entry 1 says the maximum matching `P` is unique. The map sending an edge of `P` to
`P` minus that edge, and an edge `e` outside `P` to `P` with the two edges met by `e` replaced by
`e`, is injective from the edges to the matchings with `|P| - 1` edges. Entries `2` and `n - 1` of
the row are equal, so this map is onto. Hence two edges outside `P` meeting a common edge of `P`
share an endpoint, the graph is a complete graph with a pendant edge at each vertex (or, for
`n = 5`, three triangles and a pendant edge at one vertex), and the number of 2-matchings is wrong.
-/

open Finset

namespace NarayanaMatching

variable {V : Type*}

/-- Two edges meet when they have a common endpoint. -/
def Meet (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

/-- A matching: a finite set of edges, no two of which meet. -/
def IsMatching (s : Finset (Sym2 V)) : Prop := ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ Meet e f

/-- `m_k(G)`: the number of `k`-edge matchings of the graph `G`. -/
noncomputable def matchingCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {s : Finset (Sym2 V) | (∀ e ∈ s, e ∈ G.edgeSet) ∧ IsMatching s ∧ s.card = k}.ncard

/-- The Narayana number `(1/n) C(n,k) C(n,k-1)`. -/
def narayana (n k : ℕ) : ℚ := (n.choose k * n.choose (k - 1) : ℚ) / n

/-- The matching numbers `m_0, m_1, ...` of `G` are the entries of row `n` of the Narayana matrix. -/
def HasNarayanaRow (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ k, (matchingCount G k : ℚ) = narayana n (k + 1)

theorem Meet.symm {e f : Sym2 V} (h : Meet e f) : Meet f e := by
  obtain ⟨v, a, b⟩ := h; exact ⟨v, b, a⟩

/-- The members of `P` met by `e`. -/
noncomputable def touch (P : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) := by
  classical exact P.filter (Meet e)

theorem mem_touch {P : Finset (Sym2 V)} {e f : Sym2 V} : f ∈ touch P e ↔ f ∈ P ∧ Meet e f := by
  classical
  unfold touch; rw [mem_filter]

/-- `E` is the edge set of a graph in which `P` is the only matching of maximum size. -/
structure Setup (E P : Finset (Sym2 V)) : Prop where
  sub : P ⊆ E
  diag : ∀ e ∈ E, ¬ e.IsDiag
  mat : IsMatching P
  max : ∀ s ⊆ E, IsMatching s → s.card ≤ P.card
  uniq : ∀ s ⊆ E, IsMatching s → s.card = P.card → s = P

section core

/-- Exchange: replace the edges of `P` met by `t` by the matching `t`. -/
theorem exchange [DecidableEq (Sym2 V)] {P t T : Finset (Sym2 V)} (hP : IsMatching P)
    (ht : IsMatching t) (hT : ∀ e ∈ t, touch P e ⊆ T) : IsMatching ((P \ T) ∪ t) := by
  intro e he f hf hne hm
  rw [mem_union, mem_sdiff] at he hf
  rcases he with ⟨heP, heT⟩ | he <;> rcases hf with ⟨hfP, hfT⟩ | hf
  · exact hP e heP f hfP hne hm
  · exact heT (hT f hf (mem_touch.2 ⟨heP, hm.symm⟩))
  · exact hfT (hT e he (mem_touch.2 ⟨hfP, hm⟩))
  · exact ht e he f hf hne hm

theorem isMatching_singleton (e : Sym2 V) : IsMatching ({e} : Finset (Sym2 V)) := by
  intro a ha b hb hne
  rw [mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hne

theorem through_card {P : Finset (Sym2 V)} (hP : IsMatching P) [DecidableEq V] (a : V) :
    (P.filter (fun f => a ∈ f)).card ≤ 1 := by
  rw [card_le_one]
  intro f hf g hg
  rw [mem_filter] at hf hg
  by_contra hne
  exact hP f hf.1 g hg.1 hne ⟨a, hf.2, hg.2⟩

variable {E P : Finset (Sym2 V)}

theorem touch_le (h : Setup E P) (e : Sym2 V) : (touch P e).card ≤ 2 := by
  classical
  induction e with
  | _ a b =>
    have hs : touch P s(a, b) ⊆ P.filter (fun f => a ∈ f) ∪ P.filter (fun f => b ∈ f) := by
      intro f hf
      obtain ⟨hfP, v, hv, hvf⟩ := mem_touch.1 hf
      rw [Sym2.mem_iff] at hv
      rw [mem_union, mem_filter, mem_filter]
      rcases hv with rfl | rfl
      · exact Or.inl ⟨hfP, hvf⟩
      · exact Or.inr ⟨hfP, hvf⟩
    have h1 := card_le_card hs
    have h2 := card_union_le (P.filter (fun f => a ∈ f)) (P.filter (fun f => b ∈ f))
    have h3 := through_card h.mat a
    have h4 := through_card h.mat b
    omega

theorem touch_card (h : Setup E P) {e : Sym2 V} (he : e ∈ E) (heP : e ∉ P) :
    (touch P e).card = 2 := by
  classical
  have hle := touch_le h e
  have hsub : touch P e ⊆ P := fun f hf => (mem_touch.1 hf).1
  have hm : IsMatching ((P \ touch P e) ∪ {e}) :=
    exchange h.mat (isMatching_singleton e) (by intro f hf; rw [mem_singleton] at hf; rw [hf])
  have hE : (P \ touch P e) ∪ {e} ⊆ E := by
    intro f hf
    rw [mem_union, mem_sdiff, mem_singleton] at hf
    rcases hf with hf | rfl
    · exact h.sub hf.1
    · exact he
  have hc : ((P \ touch P e) ∪ {e}).card = P.card - (touch P e).card + 1 := by
    rw [card_union_of_disjoint, card_sdiff_of_subset hsub, card_singleton]
    rw [disjoint_singleton_right, mem_sdiff]; tauto
  have hc2 := card_le_card hsub
  have hmax := h.max _ hE hm
  by_contra hne
  have h1 : (touch P e).card = 1 := by omega
  have := h.uniq _ hE hm (by omega)
  exact heP (this ▸ mem_union_right _ (mem_singleton_self e))

/-- Every endpoint of an edge outside `P` is covered by `P`. -/
theorem cover (h : Setup E P) {e : Sym2 V} (he : e ∈ E) (heP : e ∉ P) {a : V} (ha : a ∈ e) :
    ∃ f ∈ P, a ∈ f := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨b, rfl⟩ := ha
  have hs : touch P s(a, b) ⊆ P.filter (fun f => b ∈ f) := by
    intro f hf
    obtain ⟨hfP, v, hv, hvf⟩ := mem_touch.1 hf
    rw [Sym2.mem_iff] at hv
    rw [mem_filter]
    rcases hv with rfl | rfl
    · exact absurd hvf (hcon f hfP)
    · exact ⟨hfP, hvf⟩
  have h1 := card_le_card hs
  have h3 := through_card h.mat b
  have := touch_card h he heP
  omega

/-- All matchings with `k` edges inside `E`. -/
noncomputable def mats (E : Finset (Sym2 V)) (k : ℕ) : Finset (Finset (Sym2 V)) := by
  classical exact (E.powersetCard k).filter IsMatching

theorem mem_mats {k : ℕ} {s : Finset (Sym2 V)} :
    s ∈ mats E k ↔ s ⊆ E ∧ s.card = k ∧ IsMatching s := by
  classical
  unfold mats; rw [mem_filter, mem_powersetCard, and_assoc]

/-- If there are at most `|E|` matchings with `|P| - 1` edges, each of them has at most one edge
outside `P`. -/
theorem at_most_one (h : Setup E P)
    (hcnt : (mats E (P.card - 1)).card ≤ E.card) {s : Finset (Sym2 V)} (hs : s ⊆ E)
    (hm : IsMatching s) (hsc : s.card = P.card - 1) : ∀ e ∈ s, ∀ f ∈ s, e ∉ P → f ∉ P → e = f := by
  classical
  let φ : Sym2 V → Finset (Sym2 V) :=
    fun e => if e ∈ P then P.erase e else (P \ touch P e) ∪ {e}
  have hφP : ∀ e, e ∈ P → φ e = P.erase e := fun e he => ite_eq_left he
  have hφQ : ∀ e, e ∉ P → φ e = (P \ touch P e) ∪ {e} := fun e he => ite_eq_right he
  have hout : ∀ e f, f ∈ φ e → f ∉ P → f = e := by
    intro e f hf hfP
    by_cases he : e ∈ P
    · rw [hφP e he, mem_erase] at hf; exact absurd hf.2 hfP
    · rw [hφQ e he, mem_union, mem_sdiff, mem_singleton] at hf; tauto
  have hmem : ∀ e, e ∉ P → e ∈ φ e := by
    intro e he; rw [hφQ e he]; exact mem_union_right _ (mem_singleton_self e)
  have hinj : Set.InjOn φ (E : Set (Sym2 V)) := by
    intro e _ f _ hef
    by_cases he : e ∈ P
    · by_cases hf : f ∈ P
      · by_contra hne
        have h1 : e ∈ φ f := by rw [hφP f hf, mem_erase]; exact ⟨hne, he⟩
        rw [← hef, hφP e he] at h1
        exact (mem_erase.1 h1).1 rfl
      · have h1 := hmem f hf
        rw [← hef, hφP e he] at h1
        exact absurd (mem_erase.1 h1).2 hf
    · have h1 := hmem e he
      rw [hef] at h1
      exact hout f e h1 he
  have himg : E.image φ ⊆ mats E (P.card - 1) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.1 ht
    rw [mem_mats]
    by_cases heP : e ∈ P
    · rw [hφP e heP]
      refine ⟨(erase_subset _ _).trans h.sub, card_erase_of_mem heP, ?_⟩
      intro a ha b hb
      exact h.mat a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    · rw [hφQ e heP]
      have hsub : touch P e ⊆ P := fun f hf => (mem_touch.1 hf).1
      refine ⟨?_, ?_, ?_⟩
      · intro f hf
        rw [mem_union, mem_sdiff, mem_singleton] at hf
        rcases hf with hf | rfl
        · exact h.sub hf.1
        · exact he
      · rw [card_union_of_disjoint, card_sdiff_of_subset hsub, card_singleton, touch_card h he heP]
        · have := card_le_card hsub
          rw [touch_card h he heP] at this; omega
        · rw [disjoint_singleton_right, mem_sdiff]; tauto
      · exact exchange h.mat (isMatching_singleton e)
          (by intro f hf; rw [mem_singleton] at hf; rw [hf])
  have heq : E.image φ = mats E (P.card - 1) :=
    eq_of_subset_of_card_le himg (by rw [card_image_of_injOn hinj]; exact hcnt)
  have hsm : s ∈ E.image φ := by rw [heq, mem_mats]; exact ⟨hs, hsc, hm⟩
  obtain ⟨x, _, rfl⟩ := mem_image.1 hsm
  intro e he f hf heP hfP
  rw [hout x e he heP, hout x f hf hfP]

/-- Two edges outside `P` which touch a common edge of `P` share an endpoint. -/
def Star (E P : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, e ∉ P → e' ∉ P → ∀ g, g ∈ touch P e → g ∈ touch P e' → Meet e e'

theorem star (h : Setup E P) (hcnt : (mats E (P.card - 1)).card ≤ E.card) :
    Star E P := by
  classical
  intro e he e' he' heP he'P g hg hg'
  by_contra hmeet
  have hne : e ≠ e' := by
    rintro rfl
    obtain ⟨-, v, hv, -⟩ := mem_touch.1 hg
    exact hmeet ⟨v, hv, hv⟩
  set T := touch P e ∪ touch P e' with hT
  have hTP : T ⊆ P := union_subset (fun f hf => (mem_touch.1 hf).1) (fun f hf => (mem_touch.1 hf).1)
  have hTc : T.card ≤ 3 := by
    have h1 : T.card + _ = _ := card_union_add_card_inter (touch P e) (touch P e')
    have h2 : 1 ≤ (touch P e ∩ touch P e').card := card_pos.2 ⟨g, mem_inter.2 ⟨hg, hg'⟩⟩
    rw [touch_card h he heP, touch_card h he' he'P] at h1
    omega
  have hpair : IsMatching ({e, e'} : Finset (Sym2 V)) := by
    intro a ha b hb hab hm
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hmeet hm
    · exact hmeet hm.symm
    · exact hab rfl
  set s := (P \ T) ∪ {e, e'} with hsdef
  have hm : IsMatching s := by
    refine exchange h.mat hpair ?_
    intro a ha
    rw [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have hsE : s ⊆ E := by
    intro f hf
    rw [hsdef, mem_union, mem_sdiff, mem_insert, mem_singleton] at hf
    rcases hf with hf | rfl | rfl
    · exact h.sub hf.1
    · exact he
    · exact he'
  have hdis : Disjoint (P \ T) {e, e'} := by
    rw [disjoint_left]
    intro a ha hb
    rw [mem_insert, mem_singleton] at hb
    rw [mem_sdiff] at ha
    rcases hb with rfl | rfl
    · exact heP ha.1
    · exact he'P ha.1
  have hsc : s.card = P.card - T.card + 2 := by
    rw [hsdef, card_union_of_disjoint hdis, card_sdiff_of_subset hTP, card_pair hne]
  have hTP' := card_le_card hTP
  have hmax := h.max s hsE hm
  have hes : e ∈ s := mem_union_right _ (by simp)
  have hes' : e' ∈ s := mem_union_right _ (by simp)
  rcases Nat.lt_or_ge s.card P.card with hlt | hge
  · exact hne (at_most_one h hcnt hsE hm (by omega) e hes e' hes' heP he'P)
  · have := h.uniq s hsE hm (by omega)
    exact heP (this ▸ hes)

/-- Both endpoints of `g` lie on edges outside `P`. -/
def Split (E P : Finset (Sym2 V)) (g : Sym2 V) : Prop := ∀ v ∈ g, ∃ e ∈ E, e ∉ P ∧ v ∈ e

theorem eq_of_two {e f : Sym2 V} {x y : V} (hne : x ≠ y) (h1 : x ∈ e) (h2 : y ∈ e) (h3 : x ∈ f)
    (h4 : y ∈ f) : e = f :=
  ((Sym2.mem_and_mem_iff hne).1 ⟨h1, h2⟩).trans ((Sym2.mem_and_mem_iff hne).1 ⟨h3, h4⟩).symm

theorem split_spec (h : Setup E P) (hs : Star E P) {g : Sym2 V} (hgP : g ∈ P)
    (hsp : Split E P g) : ∃ e₁ e₂ f, f ∈ P ∧ ¬ Split E P f ∧ f ∈ touch P e₁ ∧ f ∈ touch P e₂ ∧
      ∀ e ∈ E, e ∉ P → g ∈ touch P e → e = e₁ ∨ e = e₂ := by
  have hgd := h.diag g (h.sub hgP)
  induction g with
  | _ p q =>
  have hpq : p ≠ q := by simpa [Sym2.mk_isDiag_iff] using hgd
  have hpg : p ∈ s(p, q) := Sym2.mem_mk_left p q
  have hqg : q ∈ s(p, q) := Sym2.mem_mk_right p q
  obtain ⟨e₁, he₁, he₁P, hp⟩ := hsp p hpg
  obtain ⟨e₂, he₂, he₂P, hq⟩ := hsp q hqg
  have ht₁ : s(p, q) ∈ touch P e₁ := mem_touch.2 ⟨hgP, p, hp, hpg⟩
  have ht₂ : s(p, q) ∈ touch P e₂ := mem_touch.2 ⟨hgP, q, hq, hqg⟩
  have both : ∀ e, e ∉ P → p ∈ e → q ∈ e → False := fun e heP h1 h2 =>
    heP ((eq_of_two hpq h1 h2 hpg hqg) ▸ hgP)
  obtain ⟨u, hu₁, hu₂⟩ := hs e₁ he₁ e₂ he₂ he₁P he₂P _ ht₁ ht₂
  have hup : u ≠ p := by rintro rfl; exact both e₂ he₂P hu₂ hq
  have huq : u ≠ q := by rintro rfl; exact both e₁ he₁P hp hu₁
  have only₁ : ∀ w ∈ e₁, w = p ∨ w = u := by
    intro w hw
    rw [(Sym2.mem_and_mem_iff hup.symm).1 ⟨hp, hu₁⟩] at hw
    exact Sym2.mem_iff.1 hw
  have only₂ : ∀ w ∈ e₂, w = q ∨ w = u := by
    intro w hw
    rw [(Sym2.mem_and_mem_iff huq.symm).1 ⟨hq, hu₂⟩] at hw
    exact Sym2.mem_iff.1 hw
  obtain ⟨f, hfP, huf⟩ := cover h he₁ he₁P hu₁
  refine ⟨e₁, e₂, f, hfP, ?_, mem_touch.2 ⟨hfP, u, hu₁, huf⟩, mem_touch.2 ⟨hfP, u, hu₂, huf⟩, ?_⟩
  · intro hspf
    obtain ⟨v, rfl⟩ := huf
    have huv : u ≠ v := by
      have := h.diag _ (h.sub hfP)
      simpa [Sym2.mk_isDiag_iff] using this
    obtain ⟨e, he, heP, hve⟩ := hspf v (Sym2.mem_mk_right u v)
    have hte : s(u, v) ∈ touch P e := mem_touch.2 ⟨hfP, v, hve, Sym2.mem_mk_right u v⟩
    have hnu : u ∉ e := fun hue => heP
      ((eq_of_two huv hue hve (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v)) ▸ hfP)
    obtain ⟨w, hw, hw₁⟩ := hs e he e₁ he₁ heP he₁P _ hte
      (mem_touch.2 ⟨hfP, u, hu₁, Sym2.mem_mk_left u v⟩)
    obtain ⟨x, hx, hx₂⟩ := hs e he e₂ he₂ heP he₂P _ hte
      (mem_touch.2 ⟨hfP, u, hu₂, Sym2.mem_mk_left u v⟩)
    rcases only₁ w hw₁ with rfl | rfl
    · rcases only₂ x hx₂ with rfl | rfl
      · exact both e heP hw hx
      · exact hnu hx
    · exact hnu hw
  · intro e he heP hte
    obtain ⟨-, v, hve, hvg⟩ := mem_touch.1 hte
    rcases Sym2.mem_iff.1 hvg with rfl | rfl
    · left
      obtain ⟨w, hw, hw₂⟩ := hs e he e₂ he₂ heP he₂P _ hte ht₂
      rcases only₂ w hw₂ with rfl | rfl
      · exact (both e heP hve hw).elim
      · exact eq_of_two hup hw hve hu₁ hp
    · right
      obtain ⟨w, hw, hw₁⟩ := hs e he e₁ he₁ heP he₁P _ hte ht₁
      rcases only₁ w hw₁ with rfl | rfl
      · exact (both e heP hw hve).elim
      · exact eq_of_two huq hw hve hu₂ hq

/-- Two different edges outside `P` touching the same two edges of `P` produce a split edge. -/
theorem exists_split (h : Setup E P) (hs : Star E P) {e e' : Sym2 V} (he : e ∈ E) (he' : e' ∈ E)
    (heP : e ∉ P) (he'P : e' ∉ P) (hne : e ≠ e') (ht : touch P e = touch P e') :
    ∃ g ∈ touch P e, Split E P g := by
  classical
  have hc := touch_card h he heP
  obtain ⟨g₀, hg₀⟩ := card_pos.1 (by omega : 0 < (touch P e).card)
  obtain ⟨u, hu, hu'⟩ := hs e he e' he' heP he'P g₀ hg₀ (ht ▸ hg₀)
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hu'
  have hpq : p ≠ q := by rintro rfl; exact hne rfl
  have hup : u ≠ p := by have := h.diag _ he; simpa [Sym2.mk_isDiag_iff] using this
  have huq : u ≠ q := by have := h.diag _ he'; simpa [Sym2.mk_isDiag_iff] using this
  have mu := Sym2.mem_mk_left u p
  have mp := Sym2.mem_mk_right u p
  have mu' := Sym2.mem_mk_left u q
  have mq := Sym2.mem_mk_right u q
  obtain ⟨f, hfP, huf⟩ := cover h he heP mu
  obtain ⟨g, hgP, hpg⟩ := cover h he heP mp
  obtain ⟨g', hg'P, hqg'⟩ := cover h he' he'P mq
  have hf : f ∈ touch P s(u, p) := mem_touch.2 ⟨hfP, u, mu, huf⟩
  have hg : g ∈ touch P s(u, p) := mem_touch.2 ⟨hgP, p, mp, hpg⟩
  have hg' : g' ∈ touch P s(u, p) := ht ▸ mem_touch.2 ⟨hg'P, q, mq, hqg'⟩
  have hfg : f ≠ g := by rintro rfl; exact heP ((eq_of_two hup huf hpg mu mp) ▸ hfP)
  have hfg' : f ≠ g' := by rintro rfl; exact he'P ((eq_of_two huq huf hqg' mu' mq) ▸ hfP)
  have hgg : g = g' := by
    by_contra hgg
    have hsub : ({f, g, g'} : Finset (Sym2 V)) ⊆ touch P s(u, p) := by
      intro x hx
      rw [mem_insert, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 := card_le_card hsub
    rw [card_eq_three.2 ⟨f, g, g', hfg, hfg', hgg, rfl⟩] at h3
    omega
  subst hgg
  refine ⟨g, hg, ?_⟩
  intro v hv
  rw [(Sym2.mem_and_mem_iff hpq).1 ⟨hpg, hqg'⟩, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact ⟨_, he, heP, mp⟩
  · exact ⟨_, he', he'P, mq⟩

theorem not_meet_iff (h : Setup E P) (hs : Star E P) {e e' : Sym2 V} (he : e ∈ E) (he' : e' ∈ E)
    (heP : e ∉ P) (he'P : e' ∉ P) : ¬ Meet e e' ↔ Disjoint (touch P e) (touch P e') := by
  rw [disjoint_left]
  constructor
  · intro hm g hg hg'
    exact hm (hs e he e' he' heP he'P g hg hg')
  · rintro hd ⟨v, hv, hv'⟩
    obtain ⟨f, hfP, hvf⟩ := cover h he heP hv
    exact hd (mem_touch.2 ⟨hfP, v, hv, hvf⟩) (mem_touch.2 ⟨hfP, v, hv', hvf⟩)

open Classical in
/-- Edge bound: with `b` split edges, there are at most `C(|P|-b,2) + 2b` edges outside `P`. -/
theorem edge_bound (h : Setup E P) (hs : Star E P) :
    (E \ P).card ≤ (P.card - (P.filter (Split E P)).card).choose 2
      + 2 * (P.filter (Split E P)).card := by
  set B := P.filter (Split E P) with hB
  set A := (E \ P).filter (fun e => Disjoint (touch P e) B) with hA
  have hsub : E \ P ⊆ A ∪ B.biUnion (fun g => (E \ P).filter (fun e => g ∈ touch P e)) := by
    intro e he
    rw [mem_union, hA, mem_filter, mem_biUnion]
    by_cases hd : Disjoint (touch P e) B
    · exact Or.inl ⟨he, hd⟩
    · rw [not_disjoint_iff] at hd
      obtain ⟨g, hg, hgB⟩ := hd
      exact Or.inr ⟨g, hgB, mem_filter.2 ⟨he, hg⟩⟩
  have hAc : A.card ≤ ((P \ B).powersetCard 2).card := by
    refine card_le_card_of_injOn (touch P) ?_ ?_
    · intro e he
      rw [hA, mem_coe, mem_filter, mem_sdiff] at he
      rw [mem_coe, mem_powersetCard]
      refine ⟨?_, touch_card h he.1.1 he.1.2⟩
      intro f hf
      exact mem_sdiff.2 ⟨(mem_touch.1 hf).1, disjoint_left.1 he.2 hf⟩
    · intro e he e' he' heq
      rw [hA, mem_coe, mem_filter, mem_sdiff] at he he'
      by_contra hne
      obtain ⟨g, hg, hsp⟩ := exists_split h hs he.1.1 he'.1.1 he.1.2 he'.1.2 hne heq
      exact disjoint_left.1 he.2 hg (mem_filter.2 ⟨(mem_touch.1 hg).1, hsp⟩)
  have hBc : (B.biUnion (fun g => (E \ P).filter (fun e => g ∈ touch P e))).card ≤ B.card * 2 := by
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro g hg
    rw [hB, mem_filter] at hg
    obtain ⟨e₁, e₂, f, -, -, -, -, hall⟩ := split_spec h hs hg.1 hg.2
    refine (card_le_card (?_ : _ ⊆ ({e₁, e₂} : Finset (Sym2 V)))).trans card_le_two
    intro e he
    rw [mem_filter, mem_sdiff] at he
    rw [mem_insert, mem_singleton]
    exact hall e he.1.1 he.1.2 he.2
  have hBP : B ⊆ P := filter_subset _ _
  rw [card_powersetCard, card_sdiff_of_subset hBP] at hAc
  have h1 := card_le_card hsub
  have h2 := card_union_le A (B.biUnion (fun g => (E \ P).filter (fun e => g ∈ touch P e)))
  omega

/-- If some edge is split, the edge it hangs from is not. -/
theorem split_lt (h : Setup E P) (hs : Star E P) [DecidablePred (Split E P)] (hpos : P.Nonempty) :
    (P.filter (Split E P)).card < P.card := by
  refine card_lt_card (filter_ssubset.2 ?_)
  obtain ⟨g, hg⟩ := hpos
  by_cases hsp : Split E P g
  · obtain ⟨_, _, f, hf, hnf, -⟩ := split_spec h hs hg hsp
    exact ⟨f, hf, hnf⟩
  · exact ⟨g, hg, hsp⟩

open Classical in
/-- Twice the number of 2-matchings is the number of ordered non-meeting pairs. -/
theorem two_mats (E : Finset (Sym2 V)) :
    2 * (mats E 2).card = ∑ e ∈ E, (E.filter (fun f => ¬ Meet e f)).card := by
  have key : ∀ e ∈ E, ((mats E 2).filter (fun s => e ∈ s)).card
      = (E.filter (fun f => ¬ Meet e f)).card := by
    intro e he
    symm
    have hself : ∀ f, ¬ Meet e f → e ≠ f := by
      rintro f hm rfl
      induction e with
      | _ a b => exact hm ⟨a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩
    refine card_bij (fun f _ => ({e, f} : Finset (Sym2 V))) ?_ ?_ ?_
    · intro f hf
      rw [mem_filter] at hf
      rw [mem_filter, mem_mats]
      refine ⟨⟨?_, card_pair (hself f hf.2), ?_⟩, by simp⟩
      · intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact he
        · exact hf.1
      · intro a ha b hb hab hm
        rw [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hf.2 hm
        · exact hf.2 hm.symm
        · exact hab rfl
    · intro f hf f' hf' heq
      rw [mem_filter] at hf hf'
      have : f ∈ ({e, f'} : Finset (Sym2 V)) := heq ▸ (by simp)
      rw [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd rfl (hself _ hf.2)
      · rfl
    · intro s hs
      rw [mem_filter, mem_mats] at hs
      obtain ⟨⟨hsE, hsc, hsm⟩, hes⟩ := hs
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hsc
      rw [mem_insert, mem_singleton] at hes
      rcases hes with rfl | rfl
      · exact ⟨y, mem_filter.2 ⟨hsE (by simp), hsm _ (by simp) _ (by simp) hxy⟩, rfl⟩
      · exact ⟨x, mem_filter.2 ⟨hsE (by simp), hsm _ (by simp) _ (by simp) hxy.symm⟩, pair_comm _ _⟩
  rw [← sum_congr rfl key]
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := E) (t := mats E 2) (fun e s => e ∈ s)
  have hb : ∀ s ∈ mats E 2, (bipartiteBelow (fun (e : Sym2 V) s => e ∈ s) E s).card = 2 := by
    intro s hs
    rw [mem_mats] at hs
    have : bipartiteBelow (fun (e : Sym2 V) s => e ∈ s) E s = s := by
      ext x
      rw [mem_bipartiteBelow]
      exact ⟨fun hx => hx.2, fun hx => ⟨hs.1 hx, hx⟩⟩
    rw [this, hs.2.1]
  rw [sum_const_nat hb] at hdc
  unfold bipartiteAbove at hdc
  rw [hdc, mul_comm]

open Classical in
/-- Counting the non-meeting pairs by type. -/
theorem two_mats_split (h : Setup E P) :
    2 * (mats E 2).card = P.card * (P.card - 1) + 2 * ((E \ P).card * (P.card - 2))
      + ∑ e ∈ E \ P, ((E \ P).filter (fun f => ¬ Meet e f)).card := by
  have hdis : Disjoint P (E \ P) := disjoint_sdiff
  have hEPQ : P ∪ (E \ P) = E := union_sdiff_of_subset h.sub
  have split : ∀ e, (E.filter (fun f => ¬ Meet e f)).card
      = (P.filter (fun f => ¬ Meet e f)).card + ((E \ P).filter (fun f => ¬ Meet e f)).card := by
    intro e
    rw [← card_union_of_disjoint (disjoint_filter_filter hdis), ← filter_union, hEPQ]
  have hPP : ∀ e ∈ P, (P.filter (fun f => ¬ Meet e f)).card = P.card - 1 := by
    intro e he
    have : P.filter (fun f => ¬ Meet e f) = P.erase e := by
      ext f
      rw [mem_filter, mem_erase]
      constructor
      · rintro ⟨hf, hm⟩
        refine ⟨?_, hf⟩
        rintro rfl
        induction f with
        | _ a b => exact hm ⟨a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩
      · rintro ⟨hne, hf⟩
        exact ⟨hf, h.mat e he f hf hne.symm⟩
    rw [this, card_erase_of_mem he]
  have hQP : ∀ e ∈ E \ P, (P.filter (fun f => ¬ Meet e f)).card = P.card - 2 := by
    intro e he
    rw [mem_sdiff] at he
    have hsub : touch P e ⊆ P := fun f hf => (mem_touch.1 hf).1
    have : P.filter (fun f => ¬ Meet e f) = P \ touch P e := by
      ext f
      rw [mem_filter, mem_sdiff, mem_touch]
      tauto
    rw [this, card_sdiff_of_subset hsub, touch_card h he.1 he.2]
  have hPQ : ∑ e ∈ P, ((E \ P).filter (fun f => ¬ Meet e f)).card
      = ∑ f ∈ E \ P, (P.filter (fun e => ¬ Meet f e)).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := E \ P) (fun e f => ¬ Meet e f)
    unfold bipartiteAbove bipartiteBelow at this
    rw [this]
    refine sum_congr rfl fun f _ => ?_
    congr 1
    ext e
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, fun c => b c.symm⟩
    · rintro ⟨a, b⟩; exact ⟨a, fun c => b c.symm⟩
  rw [two_mats, sum_congr rfl (fun e _ => split e), sum_add_distrib]
  have e1 : ∑ e ∈ E, (P.filter (fun f => ¬ Meet e f)).card
      = P.card * (P.card - 1) + (E \ P).card * (P.card - 2) := by
    rw [← sum_sdiff h.sub, sum_const_nat hPP, sum_const_nat hQP]; ring
  have e2 : ∑ e ∈ E, ((E \ P).filter (fun f => ¬ Meet e f)).card
      = (E \ P).card * (P.card - 2)
        + ∑ e ∈ E \ P, ((E \ P).filter (fun f => ¬ Meet e f)).card := by
    rw [← sum_sdiff h.sub, hPQ, sum_const_nat hQP]; ring
  rw [e1, e2]; ring

theorem choose_two_mul (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  have : (n + 1) * n = (n + 1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq n 1
  omega

/-- The numerical core: no graph has the matching numbers of Narayana row `|P| + 1` when
`|P| ≥ 4`. -/
theorem core_false (h : Setup E P) (hM : 4 ≤ P.card) (hE : 2 * E.card = P.card * (P.card + 1))
    (hcnt : (mats E (P.card - 1)).card ≤ E.card)
    (h2 : 12 * (mats E 2).card = (P.card + 1) * P.card ^ 2 * (P.card - 1)) : False := by
  classical
  have hs := star h hcnt
  have hq : 2 * (E \ P).card = P.card * (P.card - 1) := by
    rw [card_sdiff_of_subset h.sub, Nat.mul_sub, hE]
    obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 := ⟨P.card - 1, by omega⟩
    rw [hm]
    have : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [this]; simp
  have hT := two_mats_split h
  have hb := edge_bound h hs
  have hlt := split_lt h hs (card_pos.1 (by omega))
  rcases Nat.eq_zero_or_pos (P.filter (Split E P)).card with h0 | hbpos
  · -- no split edge: `touch` is a bijection onto the pairs of `P`
    have hnone : ∀ g ∈ P, ¬ Split E P g := by
      intro g hg hsp
      have := card_pos.2 ⟨g, mem_filter.2 ⟨hg, hsp⟩⟩
      omega
    have hinj : Set.InjOn (touch P) ((E \ P : Finset (Sym2 V)) : Set (Sym2 V)) := by
      intro e he e' he' heq
      rw [mem_coe, mem_sdiff] at he he'
      by_contra hne
      obtain ⟨g, hg, hsp⟩ := exists_split h hs he.1 he'.1 he.2 he'.2 hne heq
      exact hnone g (mem_touch.1 hg).1 hsp
    have himg : (E \ P).image (touch P) = P.powersetCard 2 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        obtain ⟨e, he, rfl⟩ := mem_image.1 ht
        rw [mem_sdiff] at he
        exact mem_powersetCard.2 ⟨fun f hf => (mem_touch.1 hf).1, touch_card h he.1 he.2⟩
      · rw [card_image_of_injOn hinj, card_powersetCard]
        obtain ⟨m, hm⟩ : ∃ m, P.card = m + 1 := ⟨P.card - 1, by omega⟩
        have := choose_two_mul m
        rw [hm] at hq ⊢
        simp only [Nat.add_sub_cancel] at hq
        omega
    have ht : ∀ e ∈ E \ P, ((E \ P).filter (fun f => ¬ Meet e f)).card
        = (P.card - 2).choose 2 := by
      intro e he
      have he' := mem_sdiff.1 he
      have hsub : touch P e ⊆ P := fun f hf => (mem_touch.1 hf).1
      rw [show P.card - 2 = (P \ touch P e).card by
        rw [card_sdiff_of_subset hsub, touch_card h he'.1 he'.2]]
      rw [show (P \ touch P e).card.choose 2 = ((P \ touch P e).powersetCard 2).card from
        (card_powersetCard _ _).symm, ← card_image_of_injOn (hinj.mono (filter_subset _ _))]
      · congr 1
        ext t
        rw [mem_image, mem_powersetCard]
        constructor
        · rintro ⟨f, hf, rfl⟩
          rw [mem_filter, mem_sdiff] at hf
          refine ⟨?_, touch_card h hf.1.1 hf.1.2⟩
          have hd := (not_meet_iff h hs he'.1 hf.1.1 he'.2 hf.1.2).1 hf.2
          intro x hx
          exact mem_sdiff.2 ⟨(mem_touch.1 hx).1, fun hx' => disjoint_left.1 hd hx' hx⟩
        · rintro ⟨hts, htc⟩
          have : t ∈ (E \ P).image (touch P) := by
            rw [himg]; exact mem_powersetCard.2 ⟨hts.trans sdiff_subset, htc⟩
          obtain ⟨f, hf, rfl⟩ := mem_image.1 this
          have hf' := mem_sdiff.1 hf
          refine ⟨f, mem_filter.2 ⟨hf, ?_⟩, rfl⟩
          rw [not_meet_iff h hs he'.1 hf'.1 he'.2 hf'.2, disjoint_left]
          intro x hx hx'
          exact (mem_sdiff.1 (hts hx')).2 hx
    rw [sum_const_nat ht] at hT
    obtain ⟨m, hm⟩ : ∃ m, P.card = m + 4 := ⟨P.card - 4, by omega⟩
    have hc := choose_two_mul (m + 1)
    rw [hm] at hT hq h2
    rw [show m + 4 - 1 = m + 3 by omega] at hT hq h2
    rw [show m + 4 - 2 = m + 1 + 1 by omega] at hT
    generalize (mats E 2).card = x at *
    generalize (E \ P).card = q at *
    generalize (m + 1 + 1).choose 2 = c at *
    have hqc : 4 * (q * c) = (m + 4) * (m + 3) * ((m + 1 + 1) * (m + 1)) := by
      rw [← hq, ← hc]; ring
    have hx : 24 * x = 12 * ((m + 4) * (m + 3)) + 12 * ((m + 4) * (m + 3) * (m + 1 + 1))
        + 3 * ((m + 4) * (m + 3) * ((m + 1 + 1) * (m + 1))) := by
      rw [← hqc, show 24 * x = 12 * (2 * x) by ring, hT, ← hq]; ring
    have hy : 24 * x = 2 * ((m + 4 + 1) * (m + 4) ^ 2 * (m + 3)) := by rw [← h2]; ring
    rw [hy] at hx
    have : 0 < (m + 4) * (m + 3) * ((m + 2) * (m + 1)) := by positivity
    nlinarith
  · -- some split edge: then `|P| = 4`, three of its edges are split
    set b := (P.filter (Split E P)).card with hbdef
    obtain ⟨a, ha⟩ : ∃ a, P.card = (a + 1) + b := ⟨P.card - b - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel] at hb
    have hc := choose_two_mul a
    have hq' := hq
    rw [ha, show a + 1 + b - 1 = a + b by omega] at hq'
    have hle : b * (2 * a + b + 1) ≤ b * 4 := by nlinarith
    have hle' := Nat.le_of_mul_le_mul_left hle hbpos
    have ha0 : a = 0 := by omega
    have hb3 : b = 3 := by omega
    have hP4 : P.card = 4 := by omega
    have hone : (P \ P.filter (Split E P)).card = 1 := by
      rw [card_sdiff_of_subset (filter_subset _ _)]; omega
    obtain ⟨f₀, hf₀⟩ := card_eq_one.1 hone
    have hall : ∀ e ∈ E \ P, f₀ ∈ touch P e := by
      intro e he
      have he' := mem_sdiff.1 he
      have uniq₀ : ∀ f ∈ P, ¬ Split E P f → f = f₀ := by
        intro f hf hnf
        have : f ∈ P \ P.filter (Split E P) := by rw [mem_sdiff, mem_filter]; tauto
        rw [hf₀, mem_singleton] at this
        exact this
      by_cases hex : ∃ g ∈ touch P e, Split E P g
      · obtain ⟨g, hg, hsp⟩ := hex
        obtain ⟨e₁, e₂, f, hf, hnf, h1, h2', hall⟩ := split_spec h hs (mem_touch.1 hg).1 hsp
        rw [← uniq₀ f hf hnf]
        rcases hall e he'.1 he'.2 hg with rfl | rfl
        · exact h1
        · exact h2'
      · push Not at hex
        obtain ⟨g, hg⟩ := card_pos.1 (by rw [touch_card h he'.1 he'.2]; omega)
        rw [← uniq₀ g (mem_touch.1 hg).1 (hex g hg)]
        exact hg
    have ht : ∀ e ∈ E \ P, ((E \ P).filter (fun f => ¬ Meet e f)).card = 0 := by
      intro e he
      rw [card_eq_zero, filter_eq_empty_iff]
      intro f hf
      rw [not_not]
      have he' := mem_sdiff.1 he
      have hf' := mem_sdiff.1 hf
      exact hs e he'.1 f hf'.1 he'.2 hf'.2 f₀ (hall e he) (hall f hf)
    rw [sum_const_nat ht] at hT
    rw [hP4] at hT hq h2
    norm_num at hT hq h2
    omega

end core

/-! ## From graphs to the core -/

section graphs

theorem matchingCount_eq [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) (k : ℕ) : matchingCount G k = (mats E k).card := by
  rw [matchingCount, ← Set.ncard_coe_finset]
  congr 1
  ext s
  rw [Set.mem_ofPred_eq, mem_coe, mem_mats]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨fun e he => (hE e).2 (a e he), c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨fun e he => (hE e).1 (a he), c, b⟩

theorem mats_one (E : Finset (Sym2 V)) : (mats E 1).card = E.card := by
  classical
  have : mats E 1 = E.powersetCard 1 := by
    ext s
    rw [mem_mats, mem_powersetCard]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    obtain ⟨e, rfl⟩ := card_eq_one.1 h.2
    exact isMatching_singleton e
  rw [this, card_powersetCard, Nat.choose_one_right]

/-- The entries of row `n = k + 5` used in the proof. -/
theorem narayana_values (k : ℕ) :
    2 * narayana (k + 5) 2 = ((k + 4) * (k + 5) : ℕ) ∧ narayana (k + 5) (k + 5) = 1 ∧
    2 * narayana (k + 5) (k + 4) = ((k + 4) * (k + 5) : ℕ) ∧ narayana (k + 5) (k + 5 + 1) = 0 ∧
    12 * narayana (k + 5) 3 = ((k + 5) * (k + 4) ^ 2 * (k + 3) : ℕ) := by
  have h5 : ((k : ℚ) + 5) ≠ 0 := by positivity
  have c1 : (k + 5).choose (k + 4) = k + 5 := Nat.choose_succ_self_right (k + 4)
  have c2 : (k + 5).choose (k + 3) = (k + 5).choose 2 :=
    Nat.choose_symm_of_eq_add (by omega)
  have c3 : (((k + 5).choose 2 : ℕ) : ℚ) = (k + 5) * (k + 4) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have c4 : (((k + 5).choose 3 : ℕ) : ℚ) = (k + 5) * (k + 4) * (k + 3) / 6 := by
    have := Nat.add_one_mul_choose_eq (k + 4) 2
    have h' : ((k + 4 + 1 : ℕ) : ℚ) * (((k + 4).choose 2 : ℕ) : ℚ)
        = (((k + 5).choose 3 : ℕ) : ℚ) * ((2 + 1 : ℕ) : ℚ) := by exact_mod_cast this
    rw [Nat.cast_choose_two] at h'
    push_cast at h'
    linarith
  unfold narayana
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.choose_one_right, c3]; push_cast; field_simp
  · rw [show k + 5 - 1 = k + 4 by omega, c1, Nat.choose_self]; push_cast; field_simp
  · rw [show k + 4 - 1 = k + 3 by omega, c1, c2, c3]; push_cast; field_simp
  · rw [Nat.choose_succ_self]; simp
  · rw [show (3 - 1 : ℕ) = 2 from rfl, c3, c4]; push_cast; field_simp; norm_num

/-- The five entries which are used, for a graph on any finite vertex set. -/
theorem no_graph_of_entries [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (h1 : (matchingCount G 1 : ℚ) = narayana (k + 5) 2)
    (h2 : (matchingCount G 2 : ℚ) = narayana (k + 5) 3)
    (h3 : (matchingCount G (k + 3) : ℚ) = narayana (k + 5) (k + 4))
    (h4 : (matchingCount G (k + 4) : ℚ) = narayana (k + 5) (k + 5))
    (h5 : (matchingCount G (k + 5) : ℚ) = narayana (k + 5) (k + 5 + 1)) : False := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Finset (Sym2 V), ∀ e, e ∈ E ↔ e ∈ G.edgeSet :=
    ⟨(Set.toFinite G.edgeSet).toFinset, fun e => Set.Finite.mem_toFinset _⟩
  simp only [matchingCount_eq G E hE] at h1 h2 h3 h4 h5
  obtain ⟨v1, v4, v3, v5, v2⟩ := narayana_values k
  rw [mats_one] at h1
  have n1 : 2 * E.card = (k + 4) * (k + 5) := by
    have : (2 * E.card : ℚ) = ((k + 4) * (k + 5) : ℕ) := by rw [h1, v1]
    exact_mod_cast this
  have n3 : 2 * (mats E (k + 3)).card = (k + 4) * (k + 5) := by
    have : (2 * (mats E (k + 3)).card : ℚ) = ((k + 4) * (k + 5) : ℕ) := by rw [h3, v3]
    exact_mod_cast this
  have n4 : (mats E (k + 4)).card = 1 := by
    have : ((mats E (k + 4)).card : ℚ) = 1 := by rw [h4, v4]
    exact_mod_cast this
  have n5 : (mats E (k + 5)).card = 0 := by
    have : ((mats E (k + 5)).card : ℚ) = 0 := by rw [h5, v5]
    exact_mod_cast this
  have n2 : 12 * (mats E 2).card = (k + 5) * (k + 4) ^ 2 * (k + 3) := by
    have : (12 * (mats E 2).card : ℚ) = ((k + 5) * (k + 4) ^ 2 * (k + 3) : ℕ) := by rw [h2, v2]
    exact_mod_cast this
  obtain ⟨P, hP⟩ := card_eq_one.1 n4
  have hPm : P ∈ mats E (k + 4) := by rw [hP]; exact mem_singleton_self P
  rw [mem_mats] at hPm
  obtain ⟨hPE, hPc, hPmat⟩ := hPm
  have hset : Setup E P := by
    refine ⟨hPE, ?_, hPmat, ?_, ?_⟩
    · intro e he
      exact G.not_isDiag_of_mem_edgeSet ((hE e).1 he)
    · intro s hs hm
      by_contra hlt
      obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (show k + 5 ≤ s.card by omega)
      have : t ∈ mats E (k + 5) := by
        rw [mem_mats]
        exact ⟨hts.trans hs, htc, fun a ha b hb => hm a (hts ha) b (hts hb)⟩
      rw [card_eq_zero] at n5
      rw [n5] at this
      exact absurd this (notMem_empty _)
    · intro s hs hm hsc
      have : s ∈ mats E (k + 4) := by rw [mem_mats]; exact ⟨hs, hsc.trans hPc, hm⟩
      rw [hP, mem_singleton] at this
      exact this
  refine core_false hset (by omega) ?_ ?_ ?_
  · rw [hPc, n1]
  · rw [hPc, show k + 4 - 1 = k + 3 by omega]; omega
  · rw [hPc, n2, show k + 4 - 1 = k + 3 by omega]

/-- **No finite simple graph has row `n` of the Narayana matrix as its matching numbers, for any
`n ≥ 5`.** -/
theorem no_graph_has_row [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 5 ≤ n) :
    ¬ HasNarayanaRow G n := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  exact no_graph_of_entries G k (h 1) (h 2) (h (k + 3)) (h (k + 4)) (h (k + 5))

/-! ## Rows 1 to 4 -/

instance [Fintype V] [DecidableEq V] (e f : Sym2 V) : Decidable (Meet e f) :=
  inferInstanceAs (Decidable (∃ v, v ∈ e ∧ v ∈ f))

instance [Fintype V] [DecidableEq V] (s : Finset (Sym2 V)) : Decidable (IsMatching s) :=
  inferInstanceAs (Decidable (∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ Meet e f))

theorem hasRow_of_edges [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (n : ℕ)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (hn : n ≤ F.card + 1)
    (hk : ∀ k ≤ F.card, (((F.powersetCard k).filter IsMatching).card : ℚ) = narayana n (k + 1)) :
    HasNarayanaRow (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) n := by
  intro k
  have hE : ∀ e, e ∈ F ↔ e ∈ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet := by
    intro e
    rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    exact ⟨fun h => ⟨h, hF e h⟩, fun h => h.1⟩
  rw [matchingCount_eq _ F hE]
  have hm : mats F k = (F.powersetCard k).filter IsMatching := by
    ext s; rw [mem_mats, mem_filter, mem_powersetCard, and_assoc]
  rw [hm]
  rcases Nat.lt_or_ge F.card k with hlt | hle
  · rw [powersetCard_eq_empty.2 hlt, narayana, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
  · exact hk k hle

/-- The corona of `K_{n-1}`: a complete graph with a pendant edge at each vertex, for `n ≤ 4`. -/
def smallEdges : ℕ → Finset (Sym2 (Fin 6))
  | 2 => {s(0, 3)}
  | 3 => {s(0, 3), s(1, 4), s(0, 1)}
  | 4 => {s(0, 3), s(1, 4), s(2, 5), s(0, 1), s(0, 2), s(1, 2)}
  | _ => ∅

theorem small_rows {n : ℕ} (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    HasNarayanaRow (SimpleGraph.fromEdgeSet (smallEdges n : Set (Sym2 (Fin 6)))) n := by
  interval_cases n
  · refine hasRow_of_edges _ _ (by decide) (by decide) ?_
    have hc : (smallEdges 1).card = 0 := by decide
    rw [hc]
    intro k hk
    interval_cases k
    rw [show (((smallEdges 1).powersetCard 0).filter IsMatching).card = 1 by decide +kernel]
    norm_num [narayana]
  · refine hasRow_of_edges _ _ (by decide) (by decide) ?_
    have hc : (smallEdges 2).card = 1 := by decide
    rw [hc]
    intro k hk
    interval_cases k
    · rw [show (((smallEdges 2).powersetCard 0).filter IsMatching).card = 1 by decide +kernel]
      norm_num [narayana]
    · rw [show (((smallEdges 2).powersetCard 1).filter IsMatching).card = 1 by decide +kernel]
      norm_num [narayana]
  · refine hasRow_of_edges _ _ (by decide) (by decide) ?_
    have hc : (smallEdges 3).card = 3 := by decide
    rw [hc]
    intro k hk
    interval_cases k
    · rw [show (((smallEdges 3).powersetCard 0).filter IsMatching).card = 1 by decide +kernel]
      norm_num [narayana]
    · rw [show (((smallEdges 3).powersetCard 1).filter IsMatching).card = 3 by decide +kernel]
      norm_num [narayana, Nat.choose]
    · rw [show (((smallEdges 3).powersetCard 2).filter IsMatching).card = 1 by decide +kernel]
      norm_num [narayana, Nat.choose]
    · rw [show (((smallEdges 3).powersetCard 3).filter IsMatching).card = 0 by decide +kernel]
      norm_num [narayana, Nat.choose]
  · refine hasRow_of_edges _ _ (by decide) (by decide) ?_
    have hc : (smallEdges 4).card = 6 := by decide
    rw [hc]
    intro k hk
    interval_cases k
    · rw [show (((smallEdges 4).powersetCard 0).filter IsMatching).card = 1 by decide +kernel]
      norm_num [narayana]
    · rw [show (((smallEdges 4).powersetCard 1).filter IsMatching).card = 6 by decide +kernel]
      norm_num [narayana, Nat.choose]
    · rw [show (((smallEdges 4).powersetCard 2).filter IsMatching).card = 6 by decide +kernel]
      norm_num [narayana, Nat.choose]
    · rw [show (((smallEdges 4).powersetCard 3).filter IsMatching).card = 1 by decide +kernel]
      norm_num [narayana, Nat.choose]
    · rw [show (((smallEdges 4).powersetCard 4).filter IsMatching).card = 0 by decide +kernel]
      norm_num [narayana, Nat.choose]
    · rw [show (((smallEdges 4).powersetCard 5).filter IsMatching).card = 0 by decide +kernel]
      norm_num [narayana, Nat.choose]
    · rw [show (((smallEdges 4).powersetCard 6).filter IsMatching).card = 0 by decide +kernel]
      norm_num [narayana, Nat.choose]

/-- **Classification.** Row `n ≥ 1` of the Narayana matrix is the sequence of matching numbers of
some finite simple graph exactly when `n ≤ 4`. -/
theorem narayana_row_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ (m : ℕ) (G : SimpleGraph (Fin m)), HasNarayanaRow G n) ↔ n ≤ 4 := by
  constructor
  · rintro ⟨m, G, hG⟩
    by_contra h
    exact no_graph_has_row G (by omega) hG
  · intro h
    exact ⟨6, _, small_rows hn h⟩

/-- **The second part of Shapiro's Q3.2 has the answer no**: there is no family of graphs whose
`k`-th member has row `k` of the Narayana matrix as its matching numbers; every `k ≥ 5` fails. -/
theorem shapiro_Q3_2_second_part (m : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (m k))) :
    ∀ k, 5 ≤ k → ¬ HasNarayanaRow (G k) k :=
  fun _ hk => no_graph_has_row _ hk

/-- Rows are palindromic, so reading a row backwards changes nothing. -/
theorem narayana_symm {n k : ℕ} (hk : k < n) : narayana n (k + 1) = narayana n (n - k) := by
  unfold narayana
  rw [Nat.choose_symm_of_eq_add (by omega : n = (k + 1) + (n - k - 1)),
    Nat.choose_symm_of_eq_add (by omega : n = (n - k) + k), Nat.add_sub_cancel, mul_comm]

/-! ## The statement for the matching polynomial itself -/

/-- A matching with `k` edges covers `2k` vertices. -/
theorem matching_card_le [Fintype V] (G : SimpleGraph V) {s : Finset (Sym2 V)}
    (hs : ∀ e ∈ s, e ∈ G.edgeSet) (hm : IsMatching s) : 2 * s.card ≤ Fintype.card V := by
  classical
  have h2 : ∀ e ∈ s, (e.toFinset).card = 2 := fun e he =>
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hs e he))
  have hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint e.toFinset f.toFinset := by
    intro e he f hf hne
    rw [disjoint_left]
    intro v hv hv'
    exact hm e he f hf hne ⟨v, Sym2.mem_toFinset.1 hv, Sym2.mem_toFinset.1 hv'⟩
  have := card_biUnion hd
  rw [sum_const_nat h2] at this
  rw [mul_comm, ← this]
  exact card_le_univ _

theorem matchingCount_eq_zero [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < 2 * k) : matchingCount G k = 0 := by
  rw [matchingCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rintro s ⟨hs, hm, rfl⟩
  have := matching_card_le G hs hm
  omega

/-- The matching polynomial `μ(G, x) = ∑ (-1)^k m_k(G) x^{N - 2k}`, `N` the number of vertices. -/
noncomputable def matchingPoly [Fintype V] (G : SimpleGraph V) : Polynomial ℚ :=
  ∑ k ∈ range (Fintype.card V / 2 + 1),
    Polynomial.monomial (Fintype.card V - 2 * k) ((-1) ^ k * (matchingCount G k : ℚ))

theorem coeff_matchingPoly [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card V) :
    (matchingPoly G).coeff (Fintype.card V - 2 * k) = (-1) ^ k * (matchingCount G k : ℚ) := by
  unfold matchingPoly
  rw [Polynomial.finsetSum_coeff, sum_eq_single k]
  · exact Polynomial.coeff_monomial_same _ _
  · intro j hj hne
    rw [mem_range] at hj
    exact Polynomial.coeff_monomial_of_ne _ (by omega)
  · intro hj
    rw [mem_range] at hj
    omega

/-- Polynomial form: for `n ≥ 5` no matching polynomial is, up to the alternating sign, made of
the entries of row `n` of the Narayana matrix. -/
theorem matchingPoly_ne [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 5 ≤ n)
    (hV : 2 * (n - 1) ≤ Fintype.card V) :
    ¬ ∀ k, 2 * k ≤ Fintype.card V →
      |(matchingPoly G).coeff (Fintype.card V - 2 * k)| = narayana n (k + 1) := by
  intro h
  refine no_graph_has_row G hn fun k => ?_
  rcases Nat.lt_or_ge (Fintype.card V) (2 * k) with hlt | hle
  · rw [matchingCount_eq_zero G hlt, narayana, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
  · rw [← h k hle, coeff_matchingPoly G hle, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]

end graphs

end NarayanaMatching
