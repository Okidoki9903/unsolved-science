import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Delta-chromatic sequences: the Frick-Henning conditions are not sufficient

Source: A.P. Burger, P.J.P. Grobler, I. Nieuwoudt, J.H. van Vuuren, *On an open problem in defective
graph colourings*, Utilitas Mathematica 76 (2008) 65-77, Section 5, Question 1.

* `question1_negative`: the answer to Question 1 is "no".
* `basic_not_deltaChromatic`: for every `n ≥ 4` and all large `r`, the `(n,r)`-basic sequence
  satisfies the conditions of Theorem 1 but no finite graph realizes it.
* `basic_four_not_sequence`: explicit version, `n = 4` and `r ≥ 276`.
* `conditions_necessary`: the paper's Theorem 1 (known), proved here as a check on the definitions.
-/

open Finset

namespace DefectiveSequences

universe u

/-! ## The paper's definitions -/

section Definitions

open Classical in
/-- A `Δ(d,x)`-colouring of `G`: an assignment of `x` colours such that the subgraph induced by
each colour class has maximum degree at most `d`. -/
def IsDeltaColouring {V : Type u} [Fintype V] (G : SimpleGraph V) (d x : ℕ) (c : V → Fin x) :
    Prop :=
  ∀ i : Fin x, (G.induce {v | c v = i}).maxDegree ≤ d

/-- The `Δ(d)`-chromatic number: the least positive `x` for which a `Δ(d,x)`-colouring exists. -/
noncomputable def deltaChromatic {V : Type u} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ ∃ c : V → Fin x, IsDeltaColouring G d x c}

/-- `x` is the `Δ`-chromatic sequence of the graph `G`. -/
def IsSequenceOf {V : Type u} [Fintype V] (G : SimpleGraph V) (x : ℕ → ℕ) : Prop :=
  ∀ d, deltaChromatic G d = x d

/-- `x` is `Δ`-chromatic: it is the `Δ`-chromatic sequence of some finite simple graph. -/
def IsDeltaChromatic (x : ℕ → ℕ) : Prop :=
  ∃ (m : ℕ) (G : SimpleGraph (Fin m)), IsSequenceOf G x

/-- Conditions (a) and (b) of Theorem 1 (Frick and Henning). -/
def Conditions (x : ℕ → ℕ) : Prop :=
  (∃ l, 0 < l ∧ x l = 1) ∧
    ∀ i j, i < j → x j ≤ x i ∧ x i ≤ x j * ⌈((j + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)⌉₊

/-- Definition 1(b): the `(n,r)`-basic sequence, `x_i = ⌈n / ⌈(i+1)/r⌉⌉`. -/
noncomputable def basic (n r : ℕ) (i : ℕ) : ℕ :=
  ⌈(n : ℚ) / ((⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ : ℕ) : ℚ)⌉₊

end Definitions

/-! ## A counting lemma -/

section Counting

variable {V : Type u} [Fintype V] [DecidableEq V] {ι : Type*} {q : ℕ} [NeZero q]

/-- Assignments `f` supported on `X` avoiding every bad event whose vertex set lies inside `X`. -/
noncomputable def good (A : Finset ι) (S : ι → Finset V) (Z : ι → Finset (Fin q)) (X : Finset V) :
    Finset (V → Fin q) :=
  haveI := Classical.propDecidable
  univ.filter fun f => (∀ v, v ∉ X → f v = 0) ∧ ∀ i ∈ A, S i ⊆ X → ∃ v ∈ S i, f v ∉ Z i

omit [DecidableEq V] in
theorem mem_good {A : Finset ι} {S : ι → Finset V} {Z : ι → Finset (Fin q)} {X : Finset V}
    {f : V → Fin q} : f ∈ good A S Z X ↔
      (∀ v, v ∉ X → f v = 0) ∧ ∀ i ∈ A, S i ⊆ X → ∃ v ∈ S i, f v ∉ Z i := by
  classical
  simp [good]

theorem bad_card (A : Finset ι) (S : ι → Finset V) (Z : ι → Finset (Fin q))
    (X : Finset V) (v : V) (hv : v ∉ X) (i : ι) (hvi : v ∈ S i) (B : Finset (V → Fin q))
    (hB : ∀ g ∈ B, (∀ u ∈ S i, g u ∈ Z i) ∧ ∃ f ∈ good A S Z X, ∃ a, g = Function.update f v a) :
    B.card ≤ (Z i).card ^ (S i).card * (good A S Z (X \ S i)).card := by
  classical
  let P : Finset (V → Fin q) := Fintype.piFinset fun u => if u ∈ S i then Z i else {0}
  have hP : P.card = (Z i).card ^ (S i).card := by
    rw [Fintype.card_piFinset]
    have : ∀ u, (if u ∈ S i then Z i else ({0} : Finset (Fin q))).card
        = if u ∈ S i then (Z i).card else 1 := by
      intro u; split_ifs <;> simp
    simp only [this]
    rw [prod_ite]; simp
  rw [← hP, ← card_product]
  refine card_le_card_of_injOn
    (fun g => (fun u => if u ∈ S i then g u else 0, fun u => if u ∈ S i then 0 else g u)) ?_ ?_
  · intro g hg
    obtain ⟨h1, f, hf, a, rfl⟩ := hB g hg
    rw [mem_good] at hf
    simp only [coe_product, Set.mem_prod, mem_coe, P, Fintype.mem_piFinset, mem_good]
    refine ⟨?_, ?_, ?_⟩
    · intro u
      by_cases hu : u ∈ S i
      · simpa [hu] using h1 u hu
      · simp [hu]
    · intro u hu
      by_cases hus : u ∈ S i
      · simp [hus]
      · have huv : u ≠ v := fun h => hus (h ▸ hvi)
        have huX : u ∉ X := fun h => hu (mem_sdiff.2 ⟨h, hus⟩)
        simp [hus, huv, hf.1 u huX]
    · intro k hk hkX
      obtain ⟨u, hu, huZ⟩ := hf.2 k hk (hkX.trans sdiff_subset)
      have hu' := mem_sdiff.1 (hkX hu)
      have huv : u ≠ v := fun h => hv (h ▸ hu'.1)
      exact ⟨u, hu, by simpa [hu'.2, huv] using huZ⟩
  · intro g _ g' _ h
    simp only [Prod.mk.injEq] at h
    funext u
    by_cases hu : u ∈ S i
    · simpa [hu] using congrFun h.1 u
    · simpa [hu] using congrFun h.2 u

theorem good_step (A : Finset ι) (S : ι → Finset V) (Z : ι → Finset (Fin q)) (β : ℝ) (hβ : 0 < β)
    (d : ℕ) (hS : ∀ i ∈ A, (S i).card = d + 1)
    (h : ∀ v, ∑ i ∈ A with v ∈ S i, ((Z i).card : ℝ) ^ (d + 1) ≤ (q - β) * β ^ d) :
    ∀ n : ℕ, ∀ X : Finset V, X.card = n → ∀ v, v ∉ X →
      β * (good A S Z X).card ≤ ((good A S Z (insert v X)).card : ℝ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX v hv
  -- shrinking by a subset of `X`
  have shrink : ∀ T : Finset V, T ⊆ X →
      ((good A S Z (X \ T)).card : ℝ) * β ^ T.card ≤ (good A S Z X).card := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert t T ht IH =>
      intro hT
      have htX : t ∈ X := hT (mem_insert_self t T)
      have hTX : T ⊆ X := (subset_insert t T).trans hT
      have hlt : (X \ insert t T).card < n := by
        rw [← hX]
        apply card_lt_card
        refine ⟨sdiff_subset, fun hh => ?_⟩
        have := hh htX
        simp at this
      have hst := ih _ hlt (X \ insert t T) rfl t (by simp)
      have heq : insert t (X \ insert t T) = X \ T := by
        ext u
        simp only [mem_insert, mem_sdiff]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨htX, ht⟩
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          by_cases hut : u = t
          · exact Or.inl hut
          · exact Or.inr ⟨h1, fun h => h.elim hut h2⟩
      rw [heq] at hst
      rw [card_insert_of_notMem ht, pow_succ]
      calc ((good A S Z (X \ insert t T)).card : ℝ) * (β ^ T.card * β)
          = (β * (good A S Z (X \ insert t T)).card) * β ^ T.card := by ring
        _ ≤ (good A S Z (X \ T)).card * β ^ T.card := by gcongr
        _ ≤ _ := IH hTX
  set N : ℝ := ((good A S Z X).card : ℝ) with hN
  -- all one-vertex extensions
  let Ext : Finset (V → Fin q) :=
    (good A S Z X ×ˢ (univ : Finset (Fin q))).image fun p => Function.update p.1 v p.2
  have hExt : Ext.card = (good A S Z X).card * q := by
    rw [card_image_of_injOn, card_product, card_univ, Fintype.card_fin]
    rintro ⟨f, a⟩ hf ⟨f', a'⟩ hf' hh
    simp only [coe_product, Set.mem_prod, mem_coe, mem_good] at hf hf'
    have hh' : Function.update f v a = Function.update f' v a' := hh
    have ha : a = a' := by simpa using congrFun hh' v
    have : f = f' := by
      funext u
      by_cases hu : u = v
      · subst hu; rw [hf.1.1 _ hv, hf'.1.1 _ hv]
      · simpa [hu] using congrFun hh' u
    rw [this, ha]
  let I : Finset ι := A.filter fun i => v ∈ S i ∧ S i ⊆ insert v X
  let Bad : ι → Finset (V → Fin q) := fun i => Ext.filter fun g => ∀ u ∈ S i, g u ∈ Z i
  have hcover : Ext ⊆ good A S Z (insert v X) ∪ I.biUnion Bad := by
    intro g hg
    rw [mem_union]
    by_cases hb : g ∈ I.biUnion Bad
    · exact Or.inr hb
    · left
      have hg' := hg
      simp only [Ext, mem_image, mem_product, mem_univ, and_true, Prod.exists] at hg'
      obtain ⟨f, a, hf, rfl⟩ := hg'
      rw [mem_good] at hf ⊢
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [mem_insert, not_or] at hu
        simp [hu.1, hf.1 u hu.2]
      · intro i hi hiX
        by_cases hvi : v ∈ S i
        · by_contra hcon
          push Not at hcon
          refine hb (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hvi, hiX⟩, mem_filter.2 ⟨hg, hcon⟩⟩)
        · have : S i ⊆ X := fun u hu => (mem_insert.1 (hiX hu)).resolve_left
            (fun h => hvi (h ▸ hu))
          obtain ⟨u, hu, huZ⟩ := hf.2 i hi this
          have huv : u ≠ v := fun h => hvi (h ▸ hu)
          exact ⟨u, hu, by simpa [huv] using huZ⟩
  have hBad : ∀ i ∈ I, ((Bad i).card : ℝ) * β ^ d ≤ ((Z i).card : ℝ) ^ (d + 1) * N := by
    intro i hi
    obtain ⟨hiA, hvi, hiX⟩ := mem_filter.1 hi
    have h1 := bad_card A S Z X v hv i hvi (Bad i) (by
      intro g hg
      obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
      refine ⟨hg2, ?_⟩
      simp only [Ext, mem_image, mem_product, mem_univ, and_true, Prod.exists] at hg1
      obtain ⟨f, a, hf, rfl⟩ := hg1
      exact ⟨f, hf, a, rfl⟩)
    rw [hS i hiA] at h1
    have hTX : (S i).erase v ⊆ X := fun u hu =>
      (mem_insert.1 (hiX (mem_of_mem_erase hu))).resolve_left (ne_of_mem_erase hu)
    have h2 := shrink _ hTX
    have heq : X \ (S i).erase v = X \ S i := by
      ext u
      simp only [mem_sdiff, mem_erase, not_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (fun h => hv (h ▸ h1))⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
    rw [heq, card_erase_of_mem hvi, hS i hiA, Nat.add_sub_cancel] at h2
    have h1' : ((Bad i).card : ℝ) ≤ ((Z i).card : ℝ) ^ (d + 1) * (good A S Z (X \ S i)).card := by
      exact_mod_cast h1
    calc ((Bad i).card : ℝ) * β ^ d
        ≤ (((Z i).card : ℝ) ^ (d + 1) * (good A S Z (X \ S i)).card) * β ^ d := by gcongr
      _ = ((Z i).card : ℝ) ^ (d + 1) * ((good A S Z (X \ S i)).card * β ^ d) := by ring
      _ ≤ _ := by gcongr
  have hsum : ((I.biUnion Bad).card : ℝ) * β ^ d ≤ ((q - β) * N) * β ^ d := by
    calc ((I.biUnion Bad).card : ℝ) * β ^ d
        ≤ (∑ i ∈ I, ((Bad i).card : ℝ)) * β ^ d := by
          gcongr
          exact_mod_cast card_biUnion_le
      _ = ∑ i ∈ I, ((Bad i).card : ℝ) * β ^ d := by rw [sum_mul]
      _ ≤ ∑ i ∈ I, ((Z i).card : ℝ) ^ (d + 1) * N := sum_le_sum hBad
      _ = (∑ i ∈ I, ((Z i).card : ℝ) ^ (d + 1)) * N := by rw [sum_mul]
      _ ≤ (∑ i ∈ A with v ∈ S i, ((Z i).card : ℝ) ^ (d + 1)) * N := by
          gcongr
          intro i hi
          obtain ⟨h1, h2, _⟩ := mem_filter.1 hi
          exact mem_filter.2 ⟨h1, h2⟩
      _ ≤ ((q - β) * β ^ d) * N := by gcongr; exact h v
      _ = _ := by ring
  have hbad' : ((I.biUnion Bad).card : ℝ) ≤ (q - β) * N :=
    le_of_mul_le_mul_right hsum (pow_pos hβ d)
  have hle : (Ext.card : ℝ) ≤ (good A S Z (insert v X)).card + (I.biUnion Bad).card := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  have hE' : (Ext.card : ℝ) = N * q := by rw [hExt, hN]; push_cast; ring
  nlinarith

/-- **Counting lemma** (Rosenfeld-style). If every vertex lies in few bad events, some assignment
avoids all of them. -/
theorem exists_avoiding (A : Finset ι) (S : ι → Finset V) (Z : ι → Finset (Fin q))
    (β : ℝ) (hβ : 0 < β) (d : ℕ) (hS : ∀ i ∈ A, (S i).card = d + 1)
    (h : ∀ v, ∑ i ∈ A with v ∈ S i, ((Z i).card : ℝ) ^ (d + 1) ≤ (q - β) * β ^ d) :
    ∃ f : V → Fin q, ∀ i ∈ A, ∃ v ∈ S i, f v ∉ Z i := by
  classical
  have key : ∀ X : Finset V, 0 < (good A S Z X).card := by
    intro X
    induction X using Finset.induction_on with
    | empty =>
      apply card_pos.2
      refine ⟨fun _ => 0, mem_good.2 ⟨fun _ _ => rfl, fun i hi hiX => ?_⟩⟩
      have := hS i hi
      rw [subset_empty.1 hiX] at this
      simp at this
    | insert v X hv IH =>
      have h1 := good_step A S Z β hβ d hS h X.card X rfl v hv
      have h2 : (0 : ℝ) < β * (good A S Z X).card := mul_pos hβ (by exact_mod_cast IH)
      exact_mod_cast h2.trans_le h1
  obtain ⟨f, hf⟩ := card_pos.1 (key univ)
  exact ⟨f, fun i hi => (mem_good.1 hf).2 i hi (subset_univ _)⟩

end Counting

/-! ## Elementary facts -/

theorem ceil_le {a b k : ℕ} (hb : 0 < b) : ⌈(a : ℚ) / (b : ℚ)⌉₊ ≤ k ↔ a ≤ k * b := by
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

theorem le_ceil_mul {a b : ℕ} (hb : 0 < b) : a ≤ ⌈(a : ℚ) / (b : ℚ)⌉₊ * b :=
  (ceil_le hb).1 le_rfl

section Own

variable {V : Type u} [Fintype V]

open Classical in
/-- Neighbours of `v` having the colour of `v`. -/
noncomputable def own {α : Type*} (G : SimpleGraph V) (c : V → α) (v : V) : Finset V :=
  univ.filter fun w => G.Adj v w ∧ c w = c v

theorem mem_own {α : Type*} {G : SimpleGraph V} {c : V → α} {v w : V} :
    w ∈ own G c v ↔ G.Adj v w ∧ c w = c v := by
  classical
  simp [own]

theorem isDeltaColouring_iff (G : SimpleGraph V) (d x : ℕ) (c : V → Fin x) :
    IsDeltaColouring G d x c ↔ ∀ v, (own G c v).card ≤ d := by
  classical
  have key : ∀ (i : Fin x) (v : {v | c v = i}),
      (G.induce {v | c v = i}).degree v = (own G c v.1).card := by
    intro i v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    have hv : c v.1 = i := v.2
    simp only [mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, mem_own,
      Function.Embedding.subtype_apply, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
      exists_eq_right, hv]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  constructor
  · intro h v
    have := (SimpleGraph.degree_le_maxDegree (G.induce {w | c w = c v}) ⟨v, rfl⟩).trans (h (c v))
    rwa [key] at this
  · intro h i
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ d fun v => ?_
    rw [key]
    exact h v.1

theorem deltaChromatic_le {G : SimpleGraph V} {d x : ℕ} (hx : 0 < x) (c : V → Fin x)
    (hc : ∀ v, (own G c v).card ≤ d) : deltaChromatic G d ≤ x :=
  Nat.sInf_le ⟨hx, c, (isDeltaColouring_iff G d x c).2 hc⟩

theorem deltaChromatic_spec (G : SimpleGraph V) (d : ℕ) :
    0 < deltaChromatic G d ∧
      ∃ c : V → Fin (deltaChromatic G d), ∀ v, (own G c v).card ≤ d := by
  classical
  have hne : {x : ℕ | 0 < x ∧ ∃ c : V → Fin x, IsDeltaColouring G d x c}.Nonempty := by
    let e := Fintype.equivFin V
    refine ⟨Fintype.card V + 1, Nat.succ_pos _, fun v => (e v).castSucc, ?_⟩
    rw [isDeltaColouring_iff]
    intro v
    have : own G (fun v => (e v).castSucc) v = ∅ := by
      ext w
      simp only [mem_own, notMem_empty, iff_false, not_and]
      intro hvw h
      have : w = v := e.injective (Fin.castSucc_injective _ h)
      exact G.loopless.irrefl v (this ▸ hvw)
    simp [this]
  obtain ⟨h1, c, hc⟩ := Nat.sInf_mem hne
  exact ⟨h1, c, (isDeltaColouring_iff G d _ c).1 hc⟩

theorem exists_colouring_of_le {G : SimpleGraph V} {d x : ℕ} (h : deltaChromatic G d ≤ x) :
    ∃ c : V → Fin x, ∀ v, (own G c v).card ≤ d := by
  classical
  obtain ⟨_, c, hc⟩ := deltaChromatic_spec G d
  refine ⟨fun v => Fin.castLE h (c v), fun v => le_trans (card_le_card ?_) (hc v)⟩
  intro w hw
  rw [mem_own] at hw ⊢
  exact ⟨hw.1, Fin.castLE_injective h hw.2⟩

end Own

/-! ## Necessity: the paper's Theorem 1 (Frick and Henning, via Lovász) -/

section Necessity

variable {V : Type u} [Fintype V]

open Classical in
/-- Lovász's partition argument for a symmetric irreflexive relation. -/
theorem lovasz_split (R : V → V → Prop) (hsymm : ∀ v w, R v w → R w v) (hirr : ∀ v, ¬ R v v)
    (i j m : ℕ) (hj : ∀ v, (univ.filter fun w => R v w).card ≤ j) (hm : j + 1 ≤ m * (i + 1)) :
    ∃ g : V → Fin m, ∀ v, (univ.filter fun w => R v w ∧ g w = g v).card ≤ i := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let F : (V → Fin m) → V → V → ℕ := fun g u w => if R u w ∧ g w = g u then 1 else 0
  have hF : ∀ g u, (univ.filter fun w => R u w ∧ g w = g u).card = ∑ w, F g u w := by
    intro g u; rw [card_filter]
  have hFsymm : ∀ g u w, F g u w = F g w u := by
    intro g u w
    have : (R u w ∧ g w = g u) ↔ (R w u ∧ g u = g w) :=
      ⟨fun h => ⟨hsymm _ _ h.1, h.2.symm⟩, fun h => ⟨hsymm _ _ h.1, h.2.symm⟩⟩
    simp only [F, this]
  have hF0 : ∀ g u, F g u u = 0 := fun g u => by simp [F, hirr u]
  obtain ⟨g, hg⟩ := Finite.exists_min fun g : V → Fin m => ∑ u, ∑ w, F g u w
  refine ⟨g, fun v => ?_⟩
  by_contra hcon
  -- a colour used by at most `i` neighbours of `v`
  obtain ⟨a, ha⟩ : ∃ a : Fin m, (univ.filter fun w => R v w ∧ g w = a).card ≤ i := by
    by_contra hall
    push Not at hall
    have h1 : (univ.filter fun w => R v w).card
        = ∑ a : Fin m, (univ.filter fun w => R v w ∧ g w = a).card := by
      rw [card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
      refine sum_congr rfl fun a _ => ?_
      rw [filter_filter]
    have h2 : m * (i + 1) ≤ ∑ a : Fin m, (univ.filter fun w => R v w ∧ g w = a).card := by
      calc m * (i + 1) = ∑ _a : Fin m, (i + 1) := by simp
        _ ≤ _ := sum_le_sum fun a _ => hall a
    have := hj v
    omega
  let g' : V → Fin m := Function.update g v a
  have hsplit : ∀ h : V → Fin m, ∑ u, ∑ w, F h u w
      = 2 * (∑ w, F h v w) + ∑ u ∈ univ.erase v, ∑ w ∈ univ.erase v, F h u w := by
    intro h
    rw [← add_sum_erase univ (fun u => ∑ w, F h u w) (mem_univ v)]
    have h1 : ∀ u, ∑ w, F h u w = F h u v + ∑ w ∈ univ.erase v, F h u w := fun u =>
      (add_sum_erase univ (fun w => F h u w) (mem_univ v)).symm
    have h2 : ∑ u ∈ univ.erase v, ∑ w, F h u w
        = ∑ u ∈ univ.erase v, F h v u + ∑ u ∈ univ.erase v, ∑ w ∈ univ.erase v, F h u w := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [h1 u, hFsymm h u v]
    have h3 := h1 v
    rw [hF0, zero_add] at h3
    rw [h2, ← h3]
    ring
  have hrest : ∑ u ∈ univ.erase v, ∑ w ∈ univ.erase v, F g' u w
      = ∑ u ∈ univ.erase v, ∑ w ∈ univ.erase v, F g u w := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun w hw => ?_
    simp only [F, g', Function.update_of_ne (ne_of_mem_erase hu),
      Function.update_of_ne (ne_of_mem_erase hw)]
  have hv' : ∑ w, F g' v w ≤ i := by
    rw [← hF]
    refine le_trans (card_le_card fun w hw => ?_) ha
    simp only [mem_filter, mem_univ, true_and, g', Function.update_self] at hw ⊢
    have hwv : w ≠ v := fun h => hirr v (by simpa [h] using hw.1)
    rw [Function.update_of_ne hwv] at hw
    exact hw
  have hv : i < ∑ w, F g v w := by rw [← hF]; omega
  have := hg g'
  simp only [hsplit] at this
  rw [hrest] at this
  omega

/-- **Theorem 1** (Frick and Henning): the `Δ`-chromatic sequence of a finite graph satisfies the
conditions. (Known; included to show that the definitions carry the intended meaning.) -/
theorem conditions_necessary (G : SimpleGraph V) : Conditions (deltaChromatic G) := by
  classical
  refine ⟨⟨Fintype.card V + 1, Nat.succ_pos _, ?_⟩, fun i j hij => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · refine deltaChromatic_le one_pos (fun _ => 0) fun v => ?_
      exact (card_le_univ _).trans (Nat.le_succ _)
    · exact (deltaChromatic_spec G _).1
  · obtain ⟨h0, c, hc⟩ := deltaChromatic_spec G i
    exact deltaChromatic_le h0 c fun v => (hc v).trans hij.le
  · obtain ⟨h0, c, hc⟩ := deltaChromatic_spec G j
    set m := ⌈((j + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)⌉₊ with hm
    have hm1 : j + 1 ≤ m * (i + 1) := le_ceil_mul (Nat.succ_pos i)
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hm1; omega
      · exact h
    obtain ⟨g, hg⟩ := lovasz_split (fun v w => G.Adj v w ∧ c w = c v)
      (fun v w h => ⟨h.1.symm, h.2.symm⟩) (fun v h => G.loopless.irrefl v h.1) i j m
      (fun v => by
        refine le_trans (card_le_card fun w hw => ?_) (hc v)
        simpa [mem_own] using hw) hm1
    refine deltaChromatic_le (Nat.mul_pos h0 hm0) (fun v => finProdFinEquiv (c v, g v)) fun v => ?_
    refine le_trans (card_le_card fun w hw => ?_) (hg v)
    rw [mem_own] at hw
    have := finProdFinEquiv.injective hw.2
    simp only [Prod.mk.injEq] at this
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨⟨hw.1, this.1⟩, this.2⟩

end Necessity

/-! ## The colour-saving step -/

section Improve

variable {V : Type u} [Fintype V]

open Classical in
/-- If `G` has maximum degree at most `t*d` and is `(d,k)`-colourable, and `d` is large compared
with `t`, then `G` is `(d-1,k+1)`-colourable. -/
theorem improve (G : SimpleGraph V) (k t d : ℕ) (hd : 0 < d) (c : V → Fin k)
    (hc : ∀ v, (own G c v).card ≤ d) (hΔ : ∀ v, G.degree v ≤ t * d)
    (hnum : ((d : ℝ) + 1) * (2 ^ (t + 1) - 1) ^ (d + 1) + ((t * d : ℕ) + 1) * 2 ^ (t * d)
      ≤ 1 / 2 * (2 ^ (t + 1) - 1 / 2) ^ d) :
    ∃ c' : V → Fin (k + 1), ∀ v, (own G c' v).card ≤ d - 1 := by
  classical
  set q : ℕ := 2 ^ (t + 1) with hq
  have : NeZero q := ⟨by positivity⟩
  have hq2 : 2 ≤ q := by
    rw [hq, pow_succ]; have : 0 < 2 ^ t := by positivity
    omega
  let A₁ : Finset V := univ.filter fun u => (own G c u).card = d
  let A₂ : Finset (V × Finset V) :=
    univ.filter fun p => p.2 ⊆ G.neighborFinset p.1 ∧ p.2.card = d
  let A : Finset (V ⊕ (V × Finset V)) := A₁.disjSum A₂
  let S : V ⊕ (V × Finset V) → Finset V :=
    Sum.elim (fun u => insert u (own G c u)) (fun p => insert p.1 p.2)
  let Z : V ⊕ (V × Finset V) → Finset (Fin q) := Sum.elim (fun _ => {0}ᶜ) (fun _ => {0})
  have hself : ∀ u, u ∉ own G c u := fun u hu => G.loopless.irrefl u (mem_own.1 hu).1
  have hS : ∀ i ∈ A, (S i).card = d + 1 := by
    rintro (u | ⟨u, T⟩) hi
    · have hu : (own G c u).card = d := by simpa [A, A₁] using hi
      simp only [S, Sum.elim_inl]
      rw [card_insert_of_notMem (hself u), hu]
    · have hu : T ⊆ G.neighborFinset u ∧ T.card = d := by simpa [A, A₂] using hi
      simp only [S, Sum.elim_inr]
      rw [card_insert_of_notMem, hu.2]
      intro h
      have := hu.1 h
      rw [SimpleGraph.mem_neighborFinset] at this
      exact G.loopless.irrefl u this
  have hcount₁ : ∀ v, (A₁.filter fun u => v ∈ S (Sum.inl u)).card ≤ d + 1 := by
    intro v
    calc (A₁.filter fun u => v ∈ S (Sum.inl u)).card
        ≤ (insert v (own G c v)).card := by
          refine card_le_card fun u hu => ?_
          rcases mem_insert.1 (mem_filter.1 hu).2 with h | h
          · exact mem_insert.2 (Or.inl h.symm)
          · rw [mem_own] at h
            exact mem_insert.2 (Or.inr (mem_own.2 ⟨h.1.symm, h.2.symm⟩))
      _ ≤ (own G c v).card + 1 := card_insert_le _ _
      _ ≤ d + 1 := Nat.succ_le_succ (hc v)
  have hcount₂ : ∀ v, (A₂.filter fun p => v ∈ S (Sum.inr p)).card
      ≤ (t * d + 1) * 2 ^ (t * d) := by
    intro v
    calc (A₂.filter fun p => v ∈ S (Sum.inr p)).card
        ≤ ((insert v (G.neighborFinset v)).biUnion fun u =>
            (G.neighborFinset u).powerset.image fun T => (u, T)).card := by
          refine card_le_card ?_
          rintro ⟨u, T⟩ hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          have hT : T ⊆ G.neighborFinset u := (mem_filter.1 hp1).2.1
          rw [mem_biUnion]
          refine ⟨u, ?_, mem_image.2 ⟨T, mem_powerset.2 hT, rfl⟩⟩
          rcases mem_insert.1 hp2 with h | h
          · exact mem_insert.2 (Or.inl h.symm)
          · have := hT h
            rw [SimpleGraph.mem_neighborFinset] at this
            exact mem_insert.2 (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).2 this.symm))
      _ ≤ (insert v (G.neighborFinset v)).card * 2 ^ (t * d) := by
          refine card_biUnion_le_card_mul _ _ _ fun u _ => ?_
          refine card_image_le.trans ?_
          rw [card_powerset, SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.pow_le_pow_right (by norm_num) (hΔ u)
      _ ≤ (t * d + 1) * 2 ^ (t * d) := by
          refine Nat.mul_le_mul_right _ ((card_insert_le _ _).trans ?_)
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.succ_le_succ (hΔ v)
  have hqr : (q : ℝ) = 2 ^ (t + 1) := by rw [hq]; push_cast; ring
  have hZ : ((({0} : Finset (Fin q))ᶜ).card : ℝ) = 2 ^ (t + 1) - 1 := by
    rw [card_compl, Fintype.card_fin, card_singleton, Nat.cast_sub (by omega), hqr]
    norm_num
  have hβ : (0 : ℝ) < 2 ^ (t + 1) - 1 / 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    rw [hqr] at this
    linarith
  obtain ⟨f, hf⟩ := exists_avoiding A S Z (2 ^ (t + 1) - 1 / 2) hβ d hS (by
    intro v
    rw [sum_filter, sum_disjSum, ← sum_filter, ← sum_filter]
    have e3 : (0 : ℝ) ≤ (2 ^ (t + 1) - 1) ^ (d + 1) := by
      apply pow_nonneg; linarith
    have s1 : ∑ u ∈ A₁ with v ∈ S (Sum.inl u), ((Z (Sum.inl u)).card : ℝ) ^ (d + 1)
        ≤ ((d : ℝ) + 1) * (2 ^ (t + 1) - 1) ^ (d + 1) := by
      rw [sum_congr rfl fun u _ => by rw [show Z (Sum.inl u) = {0}ᶜ from rfl, hZ], sum_const,
        nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ e3
      exact_mod_cast hcount₁ v
    have s2 : ∑ p ∈ A₂ with v ∈ S (Sum.inr p), ((Z (Sum.inr p)).card : ℝ) ^ (d + 1)
        ≤ ((t * d : ℕ) + 1) * 2 ^ (t * d) := by
      rw [sum_congr rfl fun p _ => by rw [show Z (Sum.inr p) = {0} from rfl, card_singleton,
        Nat.cast_one, one_pow], sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcount₂ v
    calc _ ≤ ((d : ℝ) + 1) * (2 ^ (t + 1) - 1) ^ (d + 1)
          + ((t * d : ℕ) + 1) * 2 ^ (t * d) := add_le_add s1 s2
      _ ≤ 1 / 2 * (2 ^ (t + 1) - 1 / 2) ^ d := hnum
      _ = _ := by rw [hqr]; ring)
  refine ⟨fun v => if f v = 0 then Fin.last k else (c v).castSucc, fun v => ?_⟩
  by_contra hcon
  have hbig : d ≤ (own G (fun v => if f v = 0 then Fin.last k else (c v).castSucc) v).card := by
    omega
  by_cases hfv : f v = 0
  · -- `v` is in the new class
    have hsub : own G (fun v => if f v = 0 then Fin.last k else (c v).castSucc) v
        ⊆ (G.neighborFinset v).filter fun w => f w = 0 := by
      intro w hw
      rw [mem_own] at hw
      refine mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hw.1, ?_⟩
      by_contra hw0
      have := hw.2
      simp only [hw0, hfv, ite_false, ite_true] at this
      exact absurd this (Fin.castSucc_lt_last _).ne
    obtain ⟨T, hT, hTd⟩ := exists_subset_card_eq (hbig.trans (card_le_card hsub))
    have hiA : (Sum.inr (v, T) : V ⊕ (V × Finset V)) ∈ A := by
      simp only [A, inr_mem_disjSum, A₂, mem_filter, mem_univ, true_and]
      exact ⟨fun w hw => (mem_filter.1 (hT hw)).1, hTd⟩
    obtain ⟨w, hw, hwZ⟩ := hf _ hiA
    simp only [S, Z, Sum.elim_inr, mem_singleton] at hw hwZ
    rcases mem_insert.1 hw with rfl | hw
    · exact hwZ hfv
    · exact hwZ (mem_filter.1 (hT hw)).2
  · -- `v` keeps its old colour
    have hsub : own G (fun v => if f v = 0 then Fin.last k else (c v).castSucc) v
        ⊆ (own G c v).filter fun w => f w ≠ 0 := by
      intro w hw
      rw [mem_own] at hw
      have hw2 := hw.2
      simp only [hfv, ite_false] at hw2
      by_cases hw0 : f w = 0
      · simp only [hw0, ite_true] at hw2
        exact absurd hw2.symm (Fin.castSucc_lt_last _).ne
      · simp only [hw0, ite_false] at hw2
        exact mem_filter.2 ⟨mem_own.2 ⟨hw.1, Fin.castSucc_injective _ hw2⟩, hw0⟩
    have h1 := hbig.trans (card_le_card hsub)
    have h2 : ((own G c v).filter fun w => f w ≠ 0).card ≤ (own G c v).card :=
      card_le_card (filter_subset _ _)
    have hcard : (own G c v).card = d := le_antisymm (hc v) (h1.trans h2)
    have heq : ((own G c v).filter fun w => f w ≠ 0) = own G c v :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcard]; exact h1)
    have hiA : (Sum.inl v : V ⊕ (V × Finset V)) ∈ A := by
      simp only [A, inl_mem_disjSum, A₁, mem_filter, mem_univ, true_and]
      exact hcard
    obtain ⟨w, hw, hwZ⟩ := hf _ hiA
    simp only [S, Z, Sum.elim_inl, mem_compl, mem_singleton, not_not] at hw hwZ
    rcases mem_insert.1 hw with rfl | hw
    · exact hfv hwZ
    · rw [← heq] at hw
      exact (mem_filter.1 hw).2 hwZ

end Improve

/-! ## Basic sequences -/

theorem basic_le_iff {n r i k : ℕ} (hr : 0 < r) :
    basic n r i ≤ k ↔ n ≤ k * ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ := by
  unfold basic
  refine ceil_le ?_
  rw [Nat.ceil_pos]
  positivity

theorem inner_eq {r i a : ℕ} (hr : 0 < r) (h1 : a * r ≤ i) (h2 : i < (a + 1) * r) :
    ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ = a + 1 := by
  apply le_antisymm
  · rw [ceil_le hr]; omega
  · by_contra hcon
    have : ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ ≤ a := by omega
    rw [ceil_le hr] at this
    omega

/-- Every `(n,r)`-basic sequence consists of positive integers and satisfies the conditions of
Theorem 1 (the easy half of the paper's Theorem 3). -/
theorem basic_pos {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (i : ℕ) : 0 < basic n r i := by
  by_contra h
  have : basic n r i ≤ 0 := by omega
  rw [basic_le_iff hr] at this
  omega

theorem basic_conditions {n r : ℕ} (hn : 0 < n) (hr : 0 < r) : Conditions (basic n r) := by
  refine ⟨⟨n * r, Nat.mul_pos hn hr, ?_⟩, fun i j hij => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · rw [basic_le_iff hr, inner_eq hr le_rfl (by nlinarith)]
      omega
    · exact basic_pos hn hr _
  · rw [basic_le_iff hr]
    refine ((basic_le_iff hr).1 le_rfl).trans (Nat.mul_le_mul_left _ ?_)
    apply Nat.ceil_le_ceil
    gcongr
  · rw [basic_le_iff hr]
    set m := ⌈((j + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)⌉₊ with hm
    set a := ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ with ha
    have h1 : j + 1 ≤ m * (i + 1) := le_ceil_mul (Nat.succ_pos i)
    have h2 : i + 1 ≤ a * r := le_ceil_mul hr
    have h3 : ⌈((j + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ ≤ m * a := by
      rw [ceil_le hr]
      calc j + 1 ≤ m * (i + 1) := h1
        _ ≤ m * (a * r) := Nat.mul_le_mul_left _ h2
        _ = m * a * r := by ring
    calc n ≤ basic n r j * ⌈((j + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ := (basic_le_iff hr).1 le_rfl
      _ ≤ basic n r j * (m * a) := Nat.mul_le_mul_left _ h3
      _ = basic n r j * m * a := by ring

/-- The numerical condition under which the `(n,r)`-basic sequence is refuted (`t = n-1`). -/
def Large (t d : ℕ) : Prop :=
  ((d : ℝ) + 1) * (2 ^ (t + 1) - 1) ^ (d + 1) + ((t * d : ℕ) + 1) * 2 ^ (t * d)
    ≤ 1 / 2 * (2 ^ (t + 1) - 1 / 2) ^ d

theorem basic_not_sequence {V : Type u} [Fintype V] (G : SimpleGraph V) {t r : ℕ} (ht : 3 ≤ t)
    (hr : 0 < r) (hL : Large t r) : ¬ IsSequenceOf G (basic (t + 1) r) := by
  classical
  intro hG
  -- maximum degree at most `t * r`
  have hΔ : ∀ v, G.degree v ≤ t * r := by
    obtain ⟨c, hc⟩ := exists_colouring_of_le (G := G) (d := t * r) (x := 1) (by
      rw [hG, basic_le_iff hr, inner_eq hr le_rfl (by nlinarith)]; omega)
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (card_le_card fun w hw => ?_).trans (hc v)
    exact mem_own.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 hw, Subsingleton.elim _ _⟩
  -- a `(r, ⌈(t+1)/2⌉)`-colouring
  obtain ⟨c, hc⟩ := exists_colouring_of_le (G := G) (d := r) (x := t - 1) (by
    rw [hG, basic_le_iff hr, inner_eq (a := 1) hr (by omega) (by omega)]; omega)
  obtain ⟨c', hc'⟩ := improve G (t - 1) t r hr c hc hΔ hL
  have h1 : deltaChromatic G (r - 1) ≤ t - 1 + 1 := deltaChromatic_le (Nat.succ_pos _) c' hc'
  rw [hG, basic_le_iff hr, inner_eq (a := 0) hr (by omega) (by omega)] at h1
  omega

/-! ### The numerical condition holds for large `d` -/

set_option exponentiation.threshold 400 in
theorem large_three {d : ℕ} (hd : 276 ≤ d) : Large 3 d := by
  have key : 2 * (d + 1) * 15 * 30 ^ d + 2 * (3 * d + 1) * 16 ^ d ≤ 31 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      have e1 : 2 * (d + 1 + 1) * 15 * 30 ≤ 31 * (2 * (d + 1) * 15) := by clear ih; linarith
      have e2 : 2 * (3 * (d + 1) + 1) * 16 ≤ 31 * (2 * (3 * d + 1)) := by clear ih; linarith
      calc 2 * (d + 1 + 1) * 15 * 30 ^ (d + 1) + 2 * (3 * (d + 1) + 1) * 16 ^ (d + 1)
          = (2 * (d + 1 + 1) * 15 * 30) * 30 ^ d + (2 * (3 * (d + 1) + 1) * 16) * 16 ^ d := by ring
        _ ≤ (31 * (2 * (d + 1) * 15)) * 30 ^ d + (31 * (2 * (3 * d + 1))) * 16 ^ d := by gcongr
        _ = 31 * (2 * (d + 1) * 15 * 30 ^ d + 2 * (3 * d + 1) * 16 ^ d) := by ring
        _ ≤ 31 * 31 ^ d := by gcongr
        _ = 31 ^ (d + 1) := by ring
  have key' : 2 * ((d : ℝ) + 1) * 15 * 30 ^ d + 2 * (3 * d + 1) * 16 ^ d ≤ 31 ^ d := by
    exact_mod_cast key
  unfold Large
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  have e30 : (30 : ℝ) ^ d = 2 ^ d * 15 ^ d := by rw [← mul_pow]; norm_num
  have e16 : (16 : ℝ) ^ d = 2 ^ d * 2 ^ (3 * d) := by rw [pow_mul, ← mul_pow]; norm_num
  have e31 : (31 : ℝ) ^ d = 2 ^ d * (31 / 2) ^ d := by rw [← mul_pow]; norm_num
  rw [e30, e16, e31] at key'
  have : 2 * ((d : ℝ) + 1) * 15 * 15 ^ d + 2 * (3 * d + 1) * 2 ^ (3 * d) ≤ (31 / 2) ^ d := by
    refine le_of_mul_le_mul_left ?_ h2
    calc _ = 2 * ((d : ℝ) + 1) * 15 * (2 ^ d * 15 ^ d)
          + 2 * (3 * d + 1) * (2 ^ d * 2 ^ (3 * d)) := by ring
      _ ≤ _ := key'
  norm_num [pow_succ] at this ⊢
  linarith

theorem large_eventually (t : ℕ) : ∃ d₀, ∀ d ≥ d₀, Large t d := by
  set q : ℝ := 2 ^ (t + 1) with hq
  have hq2 : 2 ≤ q := by
    rw [hq, pow_succ]
    have : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    linarith
  set β : ℝ := q - 1 / 2 with hβ
  have hβ0 : 0 < β := by linarith
  have r1 : (q - 1) / β < 1 := by rw [div_lt_one hβ0]; linarith
  have r2 : (2 : ℝ) ^ t / β < 1 := by
    rw [div_lt_one hβ0]
    have : q = 2 * 2 ^ t := by rw [hq, pow_succ]; ring
    have h1 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    linarith
  have r1' : 0 ≤ (q - 1) / β := div_nonneg (by linarith) hβ0.le
  have r2' : 0 ≤ (2 : ℝ) ^ t / β := by positivity
  have T1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 r1' r1
  have T2 := tendsto_pow_atTop_nhds_zero_of_lt_one r1' r1
  have T3 := tendsto_pow_const_mul_const_pow_of_lt_one 1 r2' r2
  have T4 := tendsto_pow_atTop_nhds_zero_of_lt_one r2' r2
  have T := ((T1.const_mul (q - 1)).add (T2.const_mul (q - 1))).add
    ((T3.const_mul (t : ℝ)).add T4)
  simp only [mul_zero, add_zero] at T
  have := T.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.1 this
  refine ⟨d₀, fun d hd => ?_⟩
  have h := (hd₀ d hd).le
  have hp : 0 < β ^ d := pow_pos hβ0 d
  unfold Large
  rw [← hq, ← hβ]
  have h' := mul_le_mul_of_nonneg_right h hp.le
  rw [div_pow, div_pow] at h'
  have expand : ((q - 1) * ((d : ℝ) ^ 1 * ((q - 1) ^ d / β ^ d)) + (q - 1) * ((q - 1) ^ d / β ^ d)
      + (t * ((d : ℝ) ^ 1 * ((2 ^ t) ^ d / β ^ d)) + (2 ^ t) ^ d / β ^ d)) * β ^ d
      = ((d : ℝ) + 1) * (q - 1) ^ (d + 1) + ((t * d : ℕ) + 1) * 2 ^ (t * d) := by
    rw [pow_mul]
    push_cast
    field_simp
    ring
  rw [expand] at h'
  exact h'

/-! ## Main results -/

/-- The terms of the `(4,r)`-basic sequence: `4` (`r` times), `2` (`2r` times), then `1` forever. -/
theorem basic_four_values {r : ℕ} (hr : 0 < r) (i : ℕ) :
    basic 4 r i = if i < r then 4 else if i < 3 * r then 2 else 1 := by
  have hge : ∀ k b, ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ = b → k * b < 4 → k < basic 4 r i := by
    intro k b hb hk
    by_contra h
    rw [not_lt, basic_le_iff hr, hb] at h
    omega
  have hle : ∀ k b, ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ = b → 4 ≤ k * b → basic 4 r i ≤ k := by
    intro k b hb hk
    rw [basic_le_iff hr, hb]
    exact hk
  split_ifs with h1 h2
  · have e := inner_eq (a := 0) hr (by omega) (by omega : i < (0 + 1) * r)
    have := hge 3 _ e (by norm_num)
    have := hle 4 _ e (by norm_num)
    omega
  · by_cases h3 : i < 2 * r
    · have e := inner_eq (a := 1) hr (by omega) (by omega : i < (1 + 1) * r)
      have := hge 1 _ e (by norm_num)
      have := hle 2 _ e (by norm_num)
      omega
    · have e := inner_eq (a := 2) hr (by omega) (by omega : i < (2 + 1) * r)
      have := hge 1 _ e (by norm_num)
      have := hle 2 _ e (by norm_num)
      omega
  · have h4 : 4 ≤ ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ := by
      by_contra h
      have : ⌈((i + 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ ≤ 3 := by omega
      rw [ceil_le hr] at this
      omega
    have := hle 1 _ rfl (by omega)
    have := basic_pos (n := 4) (by norm_num) hr i
    omega

/-- For every `n ≥ 4` and all large `r`, the `(n,r)`-basic sequence satisfies the conditions of
Theorem 1 but is not the `Δ`-chromatic sequence of any finite graph. -/
theorem basic_not_deltaChromatic (n : ℕ) (hn : 4 ≤ n) :
    ∃ r₀, 0 < r₀ ∧ ∀ r ≥ r₀, Conditions (basic n r) ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), ¬ IsSequenceOf G (basic n r) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d₀, hd₀⟩ := large_eventually t
  refine ⟨d₀ + 1, Nat.succ_pos _, fun r hr => ⟨basic_conditions (by omega) (by omega), ?_⟩⟩
  intro V _ G
  exact basic_not_sequence G (by omega) (by omega) (hd₀ r (by omega))

/-- Explicit version for `n = 4`: the sequence `4^r 2^(2r) 1 1 1 …` is not `Δ`-chromatic for
`r ≥ 276`. -/
theorem basic_four_not_sequence {r : ℕ} (hr : 276 ≤ r) (V : Type u) [Fintype V]
    (G : SimpleGraph V) : ¬ IsSequenceOf G (basic 4 r) :=
  basic_not_sequence G le_rfl (by omega) (large_three hr)

/-- Every `Δ`-chromatic sequence consists of positive integers satisfying the conditions. -/
theorem IsDeltaChromatic.conditions {x : ℕ → ℕ} (hx : IsDeltaChromatic x) :
    (∀ i, 0 < x i) ∧ Conditions x := by
  obtain ⟨m, G, hG⟩ := hx
  have : x = deltaChromatic G := funext fun d => (hG d).symm
  subst this
  exact ⟨fun i => (deltaChromatic_spec G i).1, conditions_necessary G⟩

/-- **Question 1 of the paper, answered negatively**: the conditions in Theorem 1 are not sufficient
for a sequence of positive integers to be the `Δ`-chromatic sequence of some graph. -/
theorem question1_negative :
    ¬ ∀ x : ℕ → ℕ, (∀ i, 0 < x i) → Conditions x → IsDeltaChromatic x := by
  intro h
  obtain ⟨m, G, hG⟩ := h (basic 4 276) (basic_pos (by norm_num) (by norm_num))
    (basic_conditions (by norm_num) (by norm_num))
  exact basic_four_not_sequence le_rfl (Fin m) G hG

end DefectiveSequences
