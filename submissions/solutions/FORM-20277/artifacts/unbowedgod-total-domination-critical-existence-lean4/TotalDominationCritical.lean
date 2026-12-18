import Mathlib

/-!
# The existence problem for total domination vertex critical graphs of order `Δ + γₜ`

A graph without isolated vertices is `k`-`γₜ`-critical if its total domination number is `k` and
deleting any vertex that is not adjacent to a leaf lowers it (Goddard, Haynes, Henning, van der
Merwe, Discrete Math. 286 (2004) 255-261). Such a graph has order at least `Δ + k`. Problem 5 of
that paper asks for the graphs of order exactly `Δ + k`; for which `(k, Δ)` they exist (with minimum
degree at least two) was studied by Mojdeh and Jafari Rad (Expo. Math. 25 (2007) 175-179), Chen and
Sohn (2008), Sohn, Kim, Kwon and Lee (DAM 159 (2011) 46-52, arXiv:1001.0797), who left `Δ = 5, 7, 9`
for `k = 5` and `Δ = 7, 9, 11` for `k = 7`, and Wang and Wang (Graphs Combin. 32 (2016) 377-402),
whose abstract covers `Δ = 5, 7` for `k = 5` and `Δ = 7, 9` for `k = 7`.

Main results.

* `TDC.existence_problem` : the complete answer, for every `k` and `Δ`.
* `TDC.last_open_cases` : `(5, 9)` and `(7, 11)` are realizable.
* `TDC.five`, `TDC.seven` : the complete answers for `k = 5` and `k = 7`.
* `TDC.corona_critical` : the hypothesis `δ ≥ 2` cannot be dropped.

Non-existence is proved from the structure of such graphs (`TDC.Ext.dichotomy`,
`TDC.Ext.unique_nbr`) and, for the finitely many sporadic pairs, decision trees that the Lean kernel
checks with the verified checker `TDC.Tree.check`. No compiled code is trusted.
-/

namespace TDC

open Finset

variable {V : Type*}

/-- `S` is a total dominating set of `G`: every vertex has a neighbour in `S`. -/
def IsTDS (G : SimpleGraph V) (S : Finset V) : Prop := ∀ v, ∃ u ∈ S, G.Adj v u

/-- The total domination number, as an extended natural number (`⊤` if there is no total
dominating set). -/
noncomputable def gammaT (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Finset V) (_ : IsTDS G S), (S.card : ℕ∞)

/-- The vertex-deleted subgraph `G - v`. -/
def del (G : SimpleGraph V) (v : V) : SimpleGraph {w // w ≠ v} := G.comap Subtype.val

/-- `G` is total domination vertex critical (`γₜ`-critical) in the sense of Goddard, Haynes,
Henning and van der Merwe: no isolated vertex, and deleting any vertex that is not adjacent to a
vertex of degree one lowers the total domination number. -/
def IsCritical (G : SimpleGraph V) : Prop :=
  (∀ v, ∃ u, G.Adj v u) ∧
  ∀ v, (¬ ∃ l, G.Adj v l ∧ ∀ w, G.Adj l w → w = v) → gammaT (del G v) < gammaT G

open Classical in
/-- There is a `k`-`γₜ`-critical graph `G` of order `Δ(G) + k` with `Δ(G) = Δ` and `δ(G) ≥ 2`. -/
def Realizable (k Δ : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin (Δ + k)),
    IsCritical G ∧ gammaT G = k ∧ G.maxDegree = Δ ∧ 2 ≤ G.minDegree

/-! ### Combinatorial form -/

/-- Combinatorial form of "`k`-`γₜ`-critical with minimum degree at least two". -/
structure Crit (G : SimpleGraph V) (k : ℕ) : Prop where
  mind : ∀ x, ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b
  lower : ∀ S : Finset V, IsTDS G S → k ≤ S.card
  crit : ∀ x, ∃ D : Finset V, x ∉ D ∧ D.card + 1 ≤ k ∧ ∀ y, y ≠ x → ∃ u ∈ D, G.Adj y u

lemma gammaT_le {G : SimpleGraph V} {S : Finset V} (h : IsTDS G S) : gammaT G ≤ S.card :=
  iInf₂_le S h

lemma exists_of_gammaT_lt {G : SimpleGraph V} {n : ℕ∞} (h : gammaT G < n) :
    ∃ S, IsTDS G S ∧ (S.card : ℕ∞) < n := by
  unfold gammaT at h
  simp only [iInf_lt_iff] at h
  obtain ⟨S, hS, hlt⟩ := h
  exact ⟨S, hS, hlt⟩

lemma le_gammaT {G : SimpleGraph V} {n : ℕ∞} (h : ∀ S, IsTDS G S → n ≤ (S.card : ℕ∞)) :
    n ≤ gammaT G := le_iInf₂ h

lemma Crit.of_critical {G : SimpleGraph V} {k : ℕ} (hc : IsCritical G) (hk : gammaT G = k)
    (hd : ∀ x, ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) : Crit G k := by
  classical
  refine ⟨hd, fun S hS => ?_, fun x => ?_⟩
  · have := gammaT_le hS
    rw [hk] at this
    exact_mod_cast this
  · have hx : ¬ ∃ l, G.Adj x l ∧ ∀ w, G.Adj l w → w = x := by
      rintro ⟨l, -, hl⟩
      obtain ⟨a, b, hab, ha, hb⟩ := hd l
      exact hab ((hl a ha).trans (hl b hb).symm)
    have hlt := hc.2 x hx
    rw [hk] at hlt
    obtain ⟨S, hS, hlt⟩ := exists_of_gammaT_lt hlt
    refine ⟨S.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
    · simp
    · rw [card_map]
      have : S.card < k := by exact_mod_cast hlt
      omega
    · intro y hy
      obtain ⟨u, hu, hadj⟩ := hS ⟨y, hy⟩
      exact ⟨u.1, by simpa using ⟨u.2, hu⟩, hadj⟩

lemma Crit.to_critical {G : SimpleGraph V} {k : ℕ} (h : Crit G k) [Nonempty V] :
    IsCritical G ∧ gammaT G = k := by
  classical
  have hk : gammaT G = k := by
    apply le_antisymm
    · obtain ⟨x⟩ := ‹Nonempty V›
      obtain ⟨D, -, hD, hdom⟩ := h.crit x
      obtain ⟨a, -, -, ha, -⟩ := h.mind x
      have hT : IsTDS G (insert a D) := by
        intro y
        by_cases hy : y = x
        · subst hy; exact ⟨a, by simp, ha⟩
        · obtain ⟨u, hu, hu'⟩ := hdom y hy
          exact ⟨u, by simp [hu], hu'⟩
      refine (gammaT_le hT).trans ?_
      have := card_insert_le a D
      exact_mod_cast this.trans hD
    · exact le_gammaT fun S hS => by exact_mod_cast h.lower S hS
  refine ⟨⟨fun v => ?_, fun v _ => ?_⟩, hk⟩
  · obtain ⟨a, -, -, ha, -⟩ := h.mind v
    exact ⟨a, ha⟩
  · obtain ⟨D, hv, hD, hdom⟩ := h.crit v
    rw [hk]
    have hT : IsTDS (del G v) (D.subtype (fun w => w ≠ v)) := by
      intro y
      obtain ⟨u, hu, hadj⟩ := hdom y.1 y.2
      have huv : u ≠ v := fun e => hv (e ▸ hu)
      exact ⟨⟨u, huv⟩, by simpa using hu, hadj⟩
    have h1 := gammaT_le hT
    have h2 : (D.subtype (fun w => w ≠ v)).card ≤ D.card := by
      rw [card_subtype]; exact card_filter_le _ _
    refine lt_of_le_of_lt h1 ?_
    have : (D.subtype (fun w => w ≠ v)).card < k := by omega
    exact_mod_cast this

/-- Transport along a bijection. -/
lemma Crit.comap {W : Type*} {G : SimpleGraph V} {k : ℕ} (h : Crit G k) (e : W ≃ V) :
    Crit (G.comap e) k := by
  classical
  refine ⟨fun x => ?_, fun S hS => ?_, fun x => ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := h.mind (e x)
    exact ⟨e.symm a, e.symm b, by simpa using hab, by simpa using ha, by simpa using hb⟩
  · have := h.lower (S.map e.toEmbedding) (fun v => by
      obtain ⟨u, hu, hadj⟩ := hS (e.symm v)
      exact ⟨e u, by simpa using hu, by simpa using hadj⟩)
    simpa using this
  · obtain ⟨D, hx, hD, hdom⟩ := h.crit (e x)
    refine ⟨D.map e.symm.toEmbedding, ?_, by simpa using hD, fun y hy => ?_⟩
    · intro hmem
      rw [mem_map] at hmem
      obtain ⟨z, hz, hze⟩ := hmem
      apply hx
      have : e x = z := by rw [← hze]; simp
      rw [this]; exact hz
    · obtain ⟨u, hu, hadj⟩ := hdom (e y) (by simpa using hy)
      exact ⟨e.symm u, by simpa using hu, by simpa using hadj⟩

/-- In a `k`-critical graph the neighbourhood of any vertex has at most `n - k` elements. -/
lemma Crit.card_nbr_le [Fintype V] {G : SimpleGraph V} {k : ℕ} (h : Crit G k) (x : V)
    (N : Finset V) (hN : ∀ y, y ∈ N ↔ G.Adj x y) : N.card + k ≤ Fintype.card V := by
  classical
  obtain ⟨D, hx, hD, hdom⟩ := h.crit x
  obtain ⟨a, -, -, ha, -⟩ := h.mind x
  have key : ∀ u, G.Adj x u → IsTDS G (insert u D) := by
    intro u hu y
    by_cases hy : y = x
    · subst hy; exact ⟨u, by simp, hu⟩
    · obtain ⟨w, hw, hw'⟩ := hdom y hy
      exact ⟨w, by simp [hw], hw'⟩
  have hno : ∀ u ∈ D, u ∉ N := by
    intro u hu huN
    have := h.lower _ (key u ((hN u).1 huN))
    rw [insert_eq_of_mem hu] at this
    omega
  have hcard : k ≤ D.card + 1 := (h.lower _ (key a ha)).trans (card_insert_le _ _)
  have hdisj : Disjoint (insert x D) N := by
    rw [disjoint_left]
    intro u hu huN
    rw [mem_insert] at hu
    rcases hu with rfl | hu
    · exact G.loopless.irrefl _ ((hN _).1 huN)
    · exact hno u hu huN
  have := card_le_univ (insert x D ∪ N)
  rw [card_union_of_disjoint hdisj, card_insert_of_notMem hx] at this
  omega

/-! ### Structure of `k`-critical graphs of order `Δ + k` -/

/-- The situation around a vertex `v` of maximum degree: `N` is its neighbourhood and `S` the set
of the remaining vertices other than `v`. -/
structure Ext [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V) (N S : Finset V) : Prop where
  memN : ∀ y, y ∈ N ↔ G.Adj v y
  memS : ∀ y, y ∈ S ↔ y ≠ v ∧ ¬ G.Adj v y
  cardS : S.card + 1 = k
  dom : ∀ y, y ≠ v → ∃ u ∈ S, G.Adj y u
  min : ∀ T : Finset V, (∀ y, y ≠ v → ∃ u ∈ T, G.Adj y u) → k ≤ T.card + 1
  mind : ∀ x, ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b
  lower : ∀ S : Finset V, IsTDS G S → k ≤ S.card

lemma Crit.ext [Fintype V] {G : SimpleGraph V} {k : ℕ} (h : Crit G k) (v : V)
    (N : Finset V) (hN : ∀ y, y ∈ N ↔ G.Adj v y) (hc : Fintype.card V = N.card + k) :
    ∃ S, Ext G k v N S := by
  classical
  have hv : v ∉ N := fun hv => G.loopless.irrefl _ ((hN _).1 hv)
  set S : Finset V := univ \ insert v N with hSdef
  have hSm : ∀ y, y ∈ S ↔ y ≠ v ∧ ¬ G.Adj v y := by
    intro y
    simp [hSdef, hN, not_or]
  have hScard : S.card + 1 = k := by
    have := card_sdiff_add_card_eq_card (subset_univ (insert v N))
    rw [card_insert_of_notMem hv, card_univ] at this
    rw [hSdef]
    omega
  obtain ⟨D, hx, hD, hdom⟩ := h.crit v
  obtain ⟨a, -, -, ha, -⟩ := h.mind v
  have key : ∀ (T : Finset V), (∀ y, y ≠ v → ∃ u ∈ T, G.Adj y u) → ∀ u, G.Adj v u →
      IsTDS G (insert u T) := by
    intro T hT u hu y
    by_cases hy : y = v
    · subst hy; exact ⟨u, by simp, hu⟩
    · obtain ⟨w, hw, hw'⟩ := hT y hy
      exact ⟨w, by simp [hw], hw'⟩
  have hmin : ∀ T : Finset V, (∀ y, y ≠ v → ∃ u ∈ T, G.Adj y u) → k ≤ T.card + 1 :=
    fun T hT => (h.lower _ (key T hT a ha)).trans (card_insert_le _ _)
  have hDS : D ⊆ S := by
    intro u hu
    rw [hSm]
    refine ⟨fun e => hx (e ▸ hu), fun hadj => ?_⟩
    have := h.lower _ (key D hdom u hadj)
    rw [insert_eq_of_mem hu] at this
    omega
  have hDeq : D = S := eq_of_subset_of_card_le hDS (by have := hmin D hdom; omega)
  exact ⟨S, hN, hSm, hScard, hDeq ▸ hdom, hmin, h.mind, h.lower⟩

namespace Ext

variable [Fintype V] {G : SimpleGraph V} {k : ℕ} {v : V} {N S : Finset V}

lemma ne_v (h : Ext G k v N S) {s : V} (hs : s ∈ S) : s ≠ v := ((h.memS s).1 hs).1

lemma cases_mem (h : Ext G k v N S) (y : V) : y = v ∨ y ∈ N ∨ y ∈ S := by
  by_cases h1 : y = v
  · exact Or.inl h1
  by_cases h2 : G.Adj v y
  · exact Or.inr (Or.inl ((h.memN y).2 h2))
  · exact Or.inr (Or.inr ((h.memS y).2 ⟨h1, h2⟩))

lemma swap (h : Ext G k v N S) (X T : Finset V) (hX : X ⊆ N) (hne : X.Nonempty) (hT : T ⊆ S)
    (hdom : ∀ q ∈ S, (∃ u ∈ S, u ∉ T ∧ G.Adj q u) ∨ ∃ x ∈ X, G.Adj q x) :
    T.card ≤ X.card := by
  classical
  have hTDS : IsTDS G (insert v (X ∪ (S \ T))) := by
    intro y
    rcases h.cases_mem y with rfl | hy | hy
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, by simp [hx], (h.memN x).1 (hX hx)⟩
    · exact ⟨v, by simp, ((h.memN y).1 hy).symm⟩
    · rcases hdom y hy with ⟨u, hu, huT, hadj⟩ | ⟨x, hx, hadj⟩
      · exact ⟨u, by simp [hu, huT], hadj⟩
      · exact ⟨x, by simp [hx], hadj⟩
  have h1 := h.lower _ hTDS
  have h2 := card_insert_le v (X ∪ (S \ T))
  have h3 := card_union_le X (S \ T)
  have h4 := card_sdiff_add_card_eq_card hT
  have h5 := h.cardS
  omega

lemma N_nonempty (h : Ext G k v N S) : ∃ x, x ∈ N := by
  obtain ⟨a, -, -, ha, -⟩ := h.mind v
  exact ⟨a, (h.memN a).2 ha⟩

lemma star (h : Ext G k v N S) {s t x : V} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (hx : x ∈ N) :
    ∃ q ∈ S, ¬ G.Adj q x ∧ ∀ u ∈ S, G.Adj q u → u = s ∨ u = t := by
  classical
  by_contra hcon
  push Not at hcon
  have := h.swap {x} {s, t} (by simpa using hx) (by simp)
    (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by
      intro q hq
      by_cases hqx : G.Adj q x
      · exact Or.inr ⟨x, by simp, hqx⟩
      · obtain ⟨u, hu, hadj, hus, hut⟩ := hcon q hq hqx
        exact Or.inl ⟨u, hu, by simp [hus, hut], hadj⟩)
  rw [card_pair hst, card_singleton] at this
  omega

/-- The vertices outside the closed neighbourhood of `v` induce either a path with three vertices
or a perfect matching. -/
theorem dichotomy (h : Ext G k v N S) :
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ s, s ∈ S ↔ s = a ∨ s = b ∨ s = c) ∧ G.Adj a c ∧
      G.Adj b c ∧ ¬ G.Adj a b ∧ ∀ x ∈ N, ¬ G.Adj c x) ∨
    (∀ s ∈ S, ∃ t ∈ S, G.Adj s t ∧ ∀ u ∈ S, G.Adj s u → u = t) := by
  classical
  -- `Supp s`: some vertex of `S` has `s` as its only neighbour in `S`
  let Supp : V → Prop := fun s => ∃ q ∈ S, G.Adj q s ∧ ∀ u ∈ S, G.Adj q u → u = s
  have hSdom : ∀ s ∈ S, ∃ u ∈ S, G.Adj s u := fun s hs => h.dom s (h.ne_v hs)
  obtain ⟨x₀, hx₀⟩ := h.N_nonempty
  by_cases hall : ∀ s ∈ S, Supp s
  · right
    choose! l hl using hall
    have hinj : Set.InjOn l S := by
      intro s hs t ht hst
      have h1 := (hl s hs).2.1
      rw [hst] at h1
      exact (hl t ht).2.2 s hs h1
    have hmaps : Set.MapsTo l S S := fun s hs => (hl s hs).1
    have hsurj := surjOn_of_injOn_of_card_le l hmaps hinj le_rfl
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hsurj hs
    exact ⟨t, ht, (hl t ht).2.1, (hl t ht).2.2⟩
  push Not at hall
  obtain ⟨a, haS, ha⟩ := hall
  -- a pair of non-support vertices
  have pair : ∀ a ∈ S, ¬ Supp a → ∀ b ∈ S, ¬ Supp b → a ≠ b → ∀ x ∈ N,
      ∃ q ∈ S, ¬ G.Adj q x ∧ G.Adj q a ∧ G.Adj q b ∧ ∀ u ∈ S, G.Adj q u → u = a ∨ u = b := by
    intro a haS ha b hbS hb hab x hx
    obtain ⟨q, hq, hqx, hqu⟩ := h.star haS hbS hab hx
    refine ⟨q, hq, hqx, ?_, ?_, hqu⟩
    · by_contra hna
      apply hb
      obtain ⟨u, hu, hadj⟩ := hSdom q hq
      have : ∀ u ∈ S, G.Adj q u → u = b := fun u hu hadj => by
        rcases hqu u hu hadj with rfl | rfl
        · exact absurd hadj hna
        · rfl
      exact ⟨q, hq, by rw [← this u hu hadj]; exact hadj, this⟩
    · by_contra hna
      apply ha
      obtain ⟨u, hu, hadj⟩ := hSdom q hq
      have : ∀ u ∈ S, G.Adj q u → u = a := fun u hu hadj => by
        rcases hqu u hu hadj with rfl | rfl
        · rfl
        · exact absurd hadj hna
      exact ⟨q, hq, by rw [← this u hu hadj]; exact hadj, this⟩
  by_cases hb : ∃ b ∈ S, b ≠ a ∧ ¬ Supp b
  swap
  · -- exactly one non-support vertex: impossible
    exfalso
    push Not at hb
    have hb' : ∀ s ∈ S.erase a, Supp s := fun s hs => hb s (mem_of_mem_erase hs) (ne_of_mem_erase hs)
    choose! l hl using hb'
    have hinj : Set.InjOn l (S.erase a) := by
      intro s hs t ht hst
      have h1 := (hl s hs).2.1
      rw [hst] at h1
      exact (hl t ht).2.2 s (mem_of_mem_erase hs) h1
    have hcard : ((S.erase a).image l).card = S.card - 1 := by
      rw [card_image_of_injOn hinj, card_erase_of_mem haS]
    have hsub : (S.erase a).image l ⊆ S := by
      intro z hz
      rw [mem_image] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      exact (hl s hs).1
    obtain ⟨t, htS, hta⟩ := hSdom a haS
    have hleaf : ∀ z ∈ (S.erase a).image l, ¬ G.Adj z a := by
      intro z hz
      rw [mem_image] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      intro hadj
      exact ne_of_mem_erase hs ((hl s hs).2.2 a haS hadj).symm
    have htn : t ∉ (S.erase a).image l := fun hz => hleaf t hz hta.symm
    have himg : (S.erase a).image l = S.erase t := by
      apply eq_of_subset_of_card_le
      · intro z hz
        exact mem_erase.2 ⟨fun e => htn (e ▸ hz), hsub hz⟩
      · rw [hcard, card_erase_of_mem htS]
    have hat : a ≠ t := hta.ne
    have ha1 : a ∈ (S.erase a).image l := by rw [himg]; exact mem_erase.2 ⟨hat, haS⟩
    rw [mem_image] at ha1
    obtain ⟨s, hs, hsa⟩ := ha1
    have hst : t = s := (hl s hs).2.2 t htS (hsa ▸ hta)
    subst hst
    -- `t` is not a leaf
    have : ∃ t' ∈ S, G.Adj t t' ∧ t' ≠ a := by
      by_contra hcon
      push Not at hcon
      exact ha ⟨t, htS, hta.symm, hcon⟩
    obtain ⟨t', ht'S, htt', ht'a⟩ := this
    have ht'im : t' ∈ (S.erase a).image l := by
      rw [himg]; exact mem_erase.2 ⟨htt'.ne', ht'S⟩
    rw [mem_image] at ht'im
    obtain ⟨s', hs', hs't⟩ := ht'im
    have : t = s' := (hl s' hs').2.2 t htS (hs't ▸ htt'.symm)
    subst this
    exact ht'a (hs't.symm.trans hsa)
  obtain ⟨b, hbS, hba, hb⟩ := hb
  have hab : a ≠ b := hba.symm
  by_cases hc : ∃ c ∈ S, c ≠ a ∧ c ≠ b ∧ ¬ Supp c
  · -- three non-support vertices: a triangle component, impossible
    exfalso
    obtain ⟨c, hcS, hca, hcb, hc⟩ := hc
    obtain ⟨p, hpS, -, hpa, hpb, hpu⟩ := pair a haS ha b hbS hb hab x₀ hx₀
    obtain ⟨r, hrS, -, hra, hrc, hru⟩ := pair a haS ha c hcS hc hca.symm x₀ hx₀
    obtain ⟨s, hsS, -, hsb, hsc, hsu⟩ := pair b hbS hb c hcS hc hcb.symm x₀ hx₀
    have hpr : p ≠ r := by
      rintro rfl
      rcases hru b hbS hpb with e | e
      · exact hba e
      · exact hcb e.symm
    have hps : p ≠ s := by
      rintro rfl
      rcases hsu a haS hpa with e | e
      · exact hab e
      · exact hca e.symm
    have hp : ¬ Supp p := by
      rintro ⟨q, hqS, hqp, hqu⟩
      rcases hpu q hqS hqp.symm with rfl | rfl
      · exact hpr (hqu r hrS hra.symm).symm
      · exact hps (hqu s hsS hsb.symm).symm
    -- neighbours of `b`
    obtain ⟨q, hqS, -, hqp, hqa, hqu⟩ := pair p hpS hp a haS ha hpa.ne x₀ hx₀
    have hqb : q = b := by
      rcases hpu q hqS hqp.symm with rfl | rfl
      · exact absurd hqa (G.loopless.irrefl _)
      · rfl
    subst hqb
    obtain ⟨q', hq'S, -, hq'p, hq'b, hq'u⟩ := pair p hpS hp q hbS hb hpb.ne x₀ hx₀
    have hq'a : q' = a := by
      rcases hpu q' hq'S hq'p.symm with rfl | rfl
      · rfl
      · exact absurd hq'b (G.loopless.irrefl _)
    subst hq'a
    -- N(q) = {p, a}, N(a) = {p, b}
    have hrq : r = q := by
      rcases hq'u r hrS hra.symm with e | e
      · exact absurd e.symm hpr
      · exact e
    subst hrq
    have hpc : c = p := by
      rcases hqu c hcS hrc with e | e
      · exact e
      · exact absurd e hca
    subst hpc
    -- every neighbour of `c = p` in `S` is `a` or `b`; none of the three sees `N`
    have hax : ∀ x ∈ N, ¬ G.Adj q' x := by
      intro x hx
      obtain ⟨z, hzS, hzx, hz1, hz2, -⟩ := pair c hcS hc r hrS hb hcb x hx
      have : z = q' := by
        rcases hpu z hzS hz1.symm with e | e
        · exact e
        · rw [e] at hz2; exact absurd hz2 (G.loopless.irrefl _)
      rwa [this] at hzx
    have := h.min (S.erase q') (by
      intro y hy
      obtain ⟨u, hu, hadj⟩ := h.dom y hy
      by_cases hua : u = q'
      · subst hua
        rcases h.cases_mem y with e | e | e
        · exact absurd e hy
        · exact absurd hadj.symm (hax y e)
        · rcases hq'u y e hadj.symm with e' | e'
          · subst e'; exact ⟨r, mem_erase.2 ⟨hba, hrS⟩, hpb⟩
          · subst e'; exact ⟨c, mem_erase.2 ⟨hca, hcS⟩, hpb.symm⟩
      · exact ⟨u, mem_erase.2 ⟨hua, hu⟩, hadj⟩)
    rw [card_erase_of_mem haS] at this
    have h1 := h.cardS
    have h2 : 0 < S.card := card_pos.2 ⟨_, haS⟩
    omega
  · -- exactly two non-support vertices: a path on three vertices
    left
    push Not at hc
    obtain ⟨q, hqS, -, hqa, hqb, hqu⟩ := pair a haS ha b hbS hb hab x₀ hx₀
    have hqA : q ≠ a := hqa.ne
    have hqB : q ≠ b := hqb.ne
    -- general statement, symmetric in the two
    have main : ∀ a b : V, a ∈ S → b ∈ S → a ≠ b → ¬ Supp a → ¬ Supp b → G.Adj q a → G.Adj q b →
        (∀ u ∈ S, G.Adj q u → u = a ∨ u = b) → (∀ c ∈ S, c ≠ a → c ≠ b → Supp c) →
        (∀ u ∈ S, G.Adj a u → u = q) →
        (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ s, s ∈ S ↔ s = a ∨ s = b ∨ s = c) ∧ G.Adj a c ∧
          G.Adj b c ∧ ¬ G.Adj a b ∧ ∀ x ∈ N, ¬ G.Adj c x) := by
      intro a b haS hbS hab ha hb hqa hqb hqu hc hau
      have hqx : ∀ x ∈ N, ¬ G.Adj q x := by
        intro x hx
        obtain ⟨z, hzS, hzx, hz1, -, -⟩ := pair a haS ha b hbS hb hab x hx
        have : z = q := hau z hzS hz1.symm
        rwa [this] at hzx
      refine ⟨a, b, q, hab, hqa.ne', hqb.ne', fun s => ⟨fun hs => ?_, ?_⟩, hqa.symm, hqb.symm,
        fun hadj => ?_, hqx⟩
      · by_contra hcon
        push Not at hcon
        obtain ⟨hsa, hsb, hsq⟩ := hcon
        obtain ⟨l, hlS, hls, hlu⟩ := hc s hs hsa hsb
        have hla : l ≠ a := by rintro rfl; exact hsq (hau s hs hls)
        have hlb : l ≠ b := by
          rintro rfl
          exact hsq (hlu q hqS hqb.symm).symm
        obtain ⟨l', hl'S, hl'l, hl'u⟩ := hc l hlS hla hlb
        have : l' = s := hlu l' hl'S hl'l.symm
        subst this
        -- now l' – l is a component of G[S]; l' has a neighbour x in N
        obtain ⟨p₁, p₂, hp, hp1, hp2⟩ := h.mind l'
        have hx : ∃ x ∈ N, G.Adj l' x := by
          have key : ∀ p, G.Adj l' p → p ≠ l → p ∈ N := by
            intro p hadj hpl
            rcases h.cases_mem p with e | e | e
            · subst e; exact absurd hadj.symm ((h.memS _).1 hl'S).2
            · exact e
            · exact absurd (hl'u p e hadj) hpl
          by_cases e : p₁ = l
          · exact ⟨p₂, key p₂ hp2 (fun e' => hp (e.trans e'.symm)), hp2⟩
          · exact ⟨p₁, key p₁ hp1 e, hp1⟩
        obtain ⟨x, hxN, hlx⟩ := hx
        obtain ⟨z, hzS, hzx, hzu⟩ := h.star hbS hlS (Ne.symm hlb) hxN
        have hzl : ¬ G.Adj z l := by
          intro hadj
          have : z = l' := hlu z hzS hadj.symm
          exact hzx (this ▸ hlx)
        obtain ⟨w, hwS, hzw⟩ := hSdom z hzS
        have hzb : ∀ u ∈ S, G.Adj z u → u = b := by
          intro u hu hadj
          rcases hzu u hu hadj with e | e
          · exact e
          · exact absurd (e ▸ hadj) hzl
        exact hb ⟨z, hzS, hzb w hwS hzw ▸ hzw, hzb⟩
      · rintro (rfl | rfl | rfl) <;> assumption
      · exact hqb.ne (hau b hbS hadj).symm
    -- `q` is a support vertex
    obtain ⟨l, hlS, hlq, hlu⟩ := hc q hqS hqA hqB
    rcases hqu l hlS hlq.symm with rfl | rfl
    · exact main l b hlS hbS hab ha hb hqa hqb hqu hc hlu
    · exact main l a hlS haS hba hb ha hqb hqa (fun u hu hadj => (hqu u hu hadj).symm)
        (fun c hc' h1 h2 => hc c hc' h2 h1) hlu

/-- In the matching case each vertex of `N` has exactly one neighbour in `S`. -/
lemma unique_nbr (h : Ext G k v N S)
    (hm : ∀ s ∈ S, ∃ t ∈ S, G.Adj s t ∧ ∀ u ∈ S, G.Adj s u → u = t)
    {x s t : V} (hx : x ∈ N) (hs : s ∈ S) (ht : t ∈ S) (hxs : G.Adj x s) (hxt : G.Adj x t) :
    s = t := by
  classical
  by_contra hst
  obtain ⟨s', hs'S, hss', hsu⟩ := hm s hs
  obtain ⟨t', ht'S, htt', htu⟩ := hm t ht
  have hs's : ∀ u ∈ S, G.Adj s' u → u = s := by
    obtain ⟨w, hw, hw1, hw2⟩ := hm s' hs'S
    intro u hu hadj
    rw [hw2 u hu hadj, ← hw2 s hs hss'.symm]
  have ht't : ∀ u ∈ S, G.Adj t' u → u = t := by
    obtain ⟨w, hw, hw1, hw2⟩ := hm t' ht'S
    intro u hu hadj
    rw [hw2 u hu hadj, ← hw2 t ht htt'.symm]
  have hN : ∀ z ∈ S, ∀ z' ∈ S, (∀ u ∈ S, G.Adj z u → u = z') → ∃ y ∈ N, G.Adj z y := by
    intro z hz z' hz' hzu
    obtain ⟨p₁, p₂, hp, hp1, hp2⟩ := h.mind z
    have key : ∀ p, G.Adj z p → p ≠ z' → p ∈ N := by
      intro p hadj hpl
      rcases h.cases_mem p with e | e | e
      · subst e; exact absurd hadj.symm ((h.memS _).1 hz).2
      · exact e
      · exact absurd (hzu p e hadj) hpl
    by_cases e : p₁ = z'
    · exact ⟨p₂, key p₂ hp2 (fun e' => hp (e.trans e'.symm)), hp2⟩
    · exact ⟨p₁, key p₁ hp1 e, hp1⟩
  by_cases hts : t = s'
  · subst hts
    have := h.swap {x} {s, t} (by simpa using hx) (by simp)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by
        intro q hq
        by_cases h1 : q = s
        · subst h1; exact Or.inr ⟨x, by simp, hxs.symm⟩
        by_cases h2 : q = t
        · subst h2; exact Or.inr ⟨x, by simp, hxt.symm⟩
        obtain ⟨w, hw, hqw, -⟩ := hm q hq
        refine Or.inl ⟨w, hw, ?_, hqw⟩
        simp only [mem_insert, mem_singleton, not_or]
        constructor
        · rintro rfl; exact h2 (hsu q hq hqw.symm)
        · rintro rfl; exact h1 (hs's q hq hqw.symm))
    rw [card_pair hst, card_singleton] at this
    omega
  · have hst' : s ≠ t' := by
      rintro rfl
      exact hts (hsu t ht htt'.symm)
    have hs't' : s' ≠ t' := by
      rintro rfl
      exact hst (ht't s hs hss'.symm)
    obtain ⟨ys, hys, hsy⟩ := hN s' hs'S s hs hs's
    obtain ⟨yt, hyt, hty⟩ := hN t' ht'S t ht ht't
    have := h.swap {x, ys, yt} {s, s', t, t'}
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption) (by simp)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption) (by
        intro q hq
        by_cases h1 : q = s
        · subst h1; exact Or.inr ⟨x, by simp, hxs.symm⟩
        by_cases h2 : q = t
        · subst h2; exact Or.inr ⟨x, by simp, hxt.symm⟩
        by_cases h3 : q = s'
        · subst h3; exact Or.inr ⟨ys, by simp, hsy⟩
        by_cases h4 : q = t'
        · subst h4; exact Or.inr ⟨yt, by simp, hty⟩
        obtain ⟨w, hw, hqw, -⟩ := hm q hq
        refine Or.inl ⟨w, hw, ?_, hqw⟩
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl; exact h3 (hsu q hq hqw.symm)
        · rintro rfl; exact h1 (hs's q hq hqw.symm)
        · rintro rfl; exact h4 (htu q hq hqw.symm)
        · rintro rfl; exact h2 (ht't q hq hqw.symm))
    have hc4 : ({s, s', t, t'} : Finset V).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using htt'.ne
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hts, hs't'⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hss'.ne, hst, hst'⟩
    have hc3 : ({x, ys, yt} : Finset V).card ≤ 3 := card_le_three
    omega

end Ext

/-! ### A verified search, evaluated by the Lean kernel -/

/-- Bit `i` of `m`, written with operations that the kernel evaluates natively. -/
def bitB (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

lemma bitB_eq (m i : ℕ) : bitB m i = m.testBit i := by
  have h : Nat.land (Nat.shiftRight m i) 1 = (m >>> i) &&& 1 := rfl
  unfold bitB
  rw [h, Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with e | e <;> rw [e] <;> rfl

/-- `allB m f n`: `f i` holds for all `i < n` that are bits of `m`. -/
def allB (m : ℕ) (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i r => Bool.rec r (Bool.rec false r (f i)) (bitB m i)) n

lemma allB_sound {m : ℕ} {f : ℕ → Bool} {n : ℕ} (h : allB m f n = true) :
    ∀ i < n, m.testBit i = true → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have e : allB m f (n + 1) =
      Bool.rec (allB m f n) (Bool.rec false (allB m f n) (f n)) (bitB m n) := rfl
    rw [e, bitB_eq] at h
    intro i hi hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · refine ih ?_ i h' hb
      cases hm : m.testBit n <;> rw [hm] at h
      · exact h
      · cases hf : f n <;> rw [hf] at h
        · exact absurd (h : false = true) Bool.false_ne_true
        · exact h
    · rw [hb] at h
      cases hf : f i
      · rw [hf] at h
        exact absurd (h : false = true) Bool.false_ne_true
      · rfl

/-- `noHit n ms d M = true` certifies that no set containing at most `d` elements outside `M`
meets every bit mask in `ms`. -/
def noHit (n : ℕ) (ms : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun m _ ih d M => Bool.rec (ih d M)
      (Nat.rec true (fun d' _ => allB m (fun i => ih d' (Nat.lor M (Nat.shiftLeft 1 i))) n) d)
      (Nat.beq (Nat.land m M) 0)) ms

lemma noHit_sound (n : ℕ) (ms : List ℕ) : ∀ (d M : ℕ), noHit n ms d M = true →
    ∀ D : Finset ℕ, (∀ i ∈ D, i < n) → (D.filter (fun i => M.testBit i = false)).card ≤ d →
    ¬ ∀ m ∈ ms, ∃ i ∈ D, m.testBit i = true := by
  induction ms with
  | nil => intro d M h; exact absurd h (by simp [noHit])
  | cons m ms ih =>
    intro d M h D hDn hD hall
    have e : noHit n (m :: ms) d M = Bool.rec (noHit n ms d M)
      (Nat.rec true (fun d' _ => allB m (fun i => noHit n ms d' (Nat.lor M (Nat.shiftLeft 1 i))) n)
        d) (Nat.beq (Nat.land m M) 0) := rfl
    rw [e] at h
    cases hM : Nat.beq (Nat.land m M) 0 <;> rw [hM] at h
    · exact ih d M h D hDn hD (fun m' hm' => hall m' (List.mem_cons_of_mem _ hm'))
    · have hz : m &&& M = 0 := Nat.eq_of_beq_eq_true hM
      obtain ⟨i, hi, him⟩ := hall m List.mem_cons_self
      have hiM : M.testBit i = false := by
        have : (m &&& M).testBit i = false := by rw [hz]; simp
        rw [Nat.testBit_land, him] at this
        simpa using this
      cases d with
      | zero =>
        have hmem : i ∈ D.filter (fun i => M.testBit i = false) := mem_filter.2 ⟨hi, hiM⟩
        have := card_pos.2 ⟨i, hmem⟩
        omega
      | succ d =>
        have h' : noHit n ms d (M ||| 1 <<< i) = true := allB_sound h i (hDn i hi) him
        refine ih d _ h' D hDn ?_ (fun m' hm' => hall m' (List.mem_cons_of_mem _ hm'))
        have hsub : D.filter (fun j => (M ||| 1 <<< i).testBit j = false) ⊆
            (D.filter (fun j => M.testBit j = false)).erase i := by
          intro j hj
          rw [mem_filter] at hj
          obtain ⟨hjD, hj⟩ := hj
          rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hj
          refine mem_erase.2 ⟨?_, mem_filter.2 ⟨hjD, hj.1⟩⟩
          rintro rfl
          have := hj.2
          simp [Nat.testBit_shiftLeft] at this
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.2 ⟨hi, hiM⟩)] at h1
        omega

/-- Row `i` of an `n × n` bit matrix stored in a natural number. -/
def row (n A i : ℕ) : ℕ := (A >>> (i * n)) % 2 ^ n

lemma testBit_row {n A i j : ℕ} (hj : j < n) : (row n A i).testBit j = A.testBit (i * n + j) := by
  unfold row
  rw [Nat.testBit_mod_two_pow]
  simp [hj, Nat.testBit_shiftRight]

/-- Decision trees over the undetermined edges: split on an edge, exhibit a total dominating set
that is too small, or exhibit a vertex whose deletion cannot lower the total domination number. -/
inductive Tree
  | S (i j : ℕ) (yes no : Tree)
  | L (D : List ℕ)
  | C (x : ℕ)

/-- Add the symmetric entry `{i, j}` to a bit matrix. -/
def addE (n A i j : ℕ) : ℕ :=
  Nat.lor (Nat.lor A (Nat.shiftLeft 1 (Nat.add (Nat.mul i n) j)))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul j n) i))

/-- The masks of possible neighbours used at a leaf `C x`. -/
def masks (n N x : ℕ) (o : List ℕ) : List ℕ :=
  List.rec [] (fun y _ r => Bool.rec
    (Nat.xor (Nat.sub (Nat.pow 2 n) 1) (Nat.lor (Nat.lor (Nat.mod (Nat.shiftRight N (Nat.mul y n))
      (Nat.pow 2 n)) (Nat.shiftLeft 1 x)) (Nat.shiftLeft 1 y)) :: r) r (Nat.beq y x)) o

/-- Every vertex `i < s` has a neighbour in `D`. -/
def domB (n Y : ℕ) (D : List ℕ) (s : ℕ) : Bool :=
  Nat.rec true (fun i r => Bool.rec false r
    (List.rec false (fun d _ q => Bool.rec q true (bitB Y (Nat.add (Nat.mul i n) d))) D)) s

/-- Checks that a tree refutes every `k`-critical graph on `Fin n` compatible with the known
adjacencies `Y` and the known non-adjacencies `N`; `o` is the order in which vertices are used. -/
noncomputable def Tree.check (n k : ℕ) (o : List ℕ) (t : Tree) : ℕ → ℕ → Bool :=
  Tree.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun i j _ _ y z Y N => Bool.rec false
      (Bool.rec false (z Y (addE n N i j)) (y (addE n Y i j) N))
      (and (Nat.ble (i + 1) n) (Nat.ble (j + 1) n)))
    (fun D Y _ => Bool.rec false (domB n Y D n)
      (and (D.all fun d => Nat.ble (d + 1) n) (Nat.ble (D.length + 1) k)))
    (fun x _ N => Bool.rec false (noHit n (masks n N x o) (k - 1) 0) (Nat.ble (x + 1) n)) t

lemma mem_masks {n N x : ℕ} {o : List ℕ} {m : ℕ} (h : m ∈ masks n N x o) :
    ∃ y ∈ o, y ≠ x ∧ m = (2 ^ n - 1) ^^^ (row n N y ||| 1 <<< x ||| 1 <<< y) := by
  induction o with
  | nil => simp [masks] at h
  | cons y o ih =>
    have e : masks n N x (y :: o) = Bool.rec
      (((2 ^ n - 1) ^^^ (row n N y ||| 1 <<< x ||| 1 <<< y)) :: masks n N x o) (masks n N x o)
      (Nat.beq y x) := rfl
    rw [e] at h
    cases hb : Nat.beq y x <;> rw [hb] at h
    · rcases List.mem_cons.1 h with h | h
      · refine ⟨y, List.mem_cons_self, ?_, h⟩
        rintro rfl
        rw [Nat.beq_refl] at hb
        exact absurd hb (by decide)
      · obtain ⟨z, hz, h'⟩ := ih h
        exact ⟨z, List.mem_cons_of_mem _ hz, h'⟩
    · obtain ⟨z, hz, h'⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, h'⟩

lemma domB_sound {n Y : ℕ} {D : List ℕ} {s : ℕ} (h : domB n Y D s = true) :
    ∀ i < s, ∃ d ∈ D, Y.testBit (i * n + d) = true := by
  induction s with
  | zero => intro i hi; omega
  | succ s ih =>
    have e : domB n Y D (s + 1) = Bool.rec false (domB n Y D s)
      (List.rec false (fun d _ q => Bool.rec q true (bitB Y (s * n + d))) D) := rfl
    rw [e] at h
    have key : ∀ D : List ℕ, (List.rec false
        (fun d _ q => Bool.rec q true (bitB Y (s * n + d))) D : Bool) = true →
        ∃ d ∈ D, Y.testBit (s * n + d) = true := by
      intro D
      induction D with
      | nil => intro h; exact absurd (h : false = true) Bool.false_ne_true
      | cons d D ihD =>
        intro h
        have e : (List.rec false (fun d _ q => Bool.rec q true (bitB Y (s * n + d))) (d :: D) : Bool)
          = Bool.rec (List.rec false (fun d _ q => Bool.rec q true (bitB Y (s * n + d))) D) true
            (bitB Y (s * n + d)) := rfl
        rw [e] at h
        cases hb : bitB Y (s * n + d) <;> rw [hb] at h
        · obtain ⟨d', hd', h'⟩ := ihD h
          exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩
        · exact ⟨d, List.mem_cons_self, by rw [← bitB_eq]; exact hb⟩
    cases hb : (List.rec false (fun d _ q => Bool.rec q true (bitB Y (s * n + d))) D : Bool) <;>
      rw [hb] at h
    · exact absurd (h : false = true) Bool.false_ne_true
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact ih h i h'
      · exact key D hb

/-- `H` is compatible with the known adjacencies and non-adjacencies. -/
def Cons {n : ℕ} (H : SimpleGraph (Fin n)) (Y N : ℕ) : Prop :=
  ∀ i j : Fin n, (Y.testBit (i * n + j) = true → H.Adj i j) ∧
    (N.testBit (i * n + j) = true → ¬ H.Adj i j)

lemma entry_inj {n i j p q : ℕ} (hj : j < n) (hq : q < n) (h : i * n + j = p * n + q) :
    i = p ∧ j = q := by
  have hn : 0 < n := by omega
  have h1 : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  have h2 : (p * n + q) / n = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hq, zero_add]
  have h3 : i = p := by rw [← h1, h, h2]
  subst h3
  exact ⟨rfl, by omega⟩

lemma testBit_addE {n A i j p q : ℕ} (hi : i < n) (hj : j < n) (hq : q < n) :
    (addE n A i j).testBit (p * n + q) = true →
      A.testBit (p * n + q) = true ∨ (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by
  intro h
  have e : addE n A i j = A ||| (1 <<< (i * n + j)) ||| (1 <<< (j * n + i)) := rfl
  rw [e] at h
  rw [Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    have := entry_inj hj hq (of_decide_eq_true h)
    exact Or.inr (Or.inl ⟨this.1.symm, this.2.symm⟩)
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    have := entry_inj hi hq (of_decide_eq_true h)
    exact Or.inr (Or.inr ⟨this.1.symm, this.2.symm⟩)

theorem Tree.check_sound {n k : ℕ} {o : List ℕ} (ho : ∀ y ∈ o, y < n)
    {H : SimpleGraph (Fin n)} (hH : Crit H k) :
    ∀ (t : Tree) (Y N : ℕ), t.check n k o Y N = true → Cons H Y N → False := by
  intro t
  induction t with
  | S i j y z ihy ihz =>
    intro Y N h hc
    have e : (Tree.S i j y z).check n k o Y N = Bool.rec false
      (Bool.rec false (z.check n k o Y (addE n N i j)) (y.check n k o (addE n Y i j) N))
      (and (Nat.ble (i + 1) n) (Nat.ble (j + 1) n)) := rfl
    rw [e] at h
    cases hij : and (Nat.ble (i + 1) n) (Nat.ble (j + 1) n) <;> rw [hij] at h
    · exact absurd (h : false = true) Bool.false_ne_true
    rw [Bool.and_eq_true] at hij
    have hi : i < n := Nat.le_of_ble_eq_true hij.1
    have hj : j < n := Nat.le_of_ble_eq_true hij.2
    cases hy : y.check n k o (addE n Y i j) N <;> rw [hy] at h
    · exact absurd (h : false = true) Bool.false_ne_true
    have hz : z.check n k o Y (addE n N i j) = true := h
    by_cases hadj : H.Adj ⟨i, hi⟩ ⟨j, hj⟩
    · refine ihy _ _ hy fun p q => ⟨fun hb => ?_, (hc p q).2⟩
      rcases testBit_addE hi hj q.2 hb with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hc p q).1 h
      · have e1 : p = ⟨i, hi⟩ := Fin.ext h1
        have e2 : q = ⟨j, hj⟩ := Fin.ext h2
        rw [e1, e2]; exact hadj
      · have e1 : p = ⟨j, hj⟩ := Fin.ext h1
        have e2 : q = ⟨i, hi⟩ := Fin.ext h2
        rw [e1, e2]; exact hadj.symm
    · refine ihz _ _ hz fun p q => ⟨(hc p q).1, fun hb => ?_⟩
      rcases testBit_addE hi hj q.2 hb with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hc p q).2 h
      · have e1 : p = ⟨i, hi⟩ := Fin.ext h1
        have e2 : q = ⟨j, hj⟩ := Fin.ext h2
        rw [e1, e2]; exact hadj
      · have e1 : p = ⟨j, hj⟩ := Fin.ext h1
        have e2 : q = ⟨i, hi⟩ := Fin.ext h2
        rw [e1, e2]; exact fun h => hadj h.symm
  | L D =>
    intro Y N h hc
    have e : (Tree.L D).check n k o Y N = Bool.rec false (domB n Y D n)
      (and (D.all fun d => Nat.ble (d + 1) n) (Nat.ble (D.length + 1) k)) := rfl
    rw [e] at h
    cases hD : and (D.all fun d => Nat.ble (d + 1) n) (Nat.ble (D.length + 1) k) <;> rw [hD] at h
    · exact absurd (h : false = true) Bool.false_ne_true
    rw [Bool.and_eq_true, List.all_eq_true] at hD
    have hDn : ∀ d ∈ D, d < n := fun d hd => Nat.le_of_ble_eq_true (hD.1 d hd)
    have hDk : D.length < k := Nat.le_of_ble_eq_true hD.2
    have hdom := domB_sound (h : domB n Y D n = true)
    have hT : IsTDS H (univ.filter fun i : Fin n => (i : ℕ) ∈ D) := by
      intro v
      obtain ⟨d, hd, hb⟩ := hdom v v.2
      exact ⟨⟨d, hDn d hd⟩, by simp [hd], (hc v ⟨d, hDn d hd⟩).1 hb⟩
    have h1 := hH.lower _ hT
    have h2 : (univ.filter fun i : Fin n => (i : ℕ) ∈ D).card ≤ D.toFinset.card := by
      apply card_le_card_of_injOn (fun i : Fin n => (i : ℕ))
      · intro i hi; simpa using hi
      · intro i _ j _ h; exact Fin.ext h
    have h3 := List.toFinset_card_le D
    omega
  | C x =>
    intro Y N h hc
    have e : (Tree.C x).check n k o Y N = Bool.rec false (noHit n (masks n N x o) (k - 1) 0)
      (Nat.ble (x + 1) n) := rfl
    rw [e] at h
    cases hxb : Nat.ble (x + 1) n <;> rw [hxb] at h
    · exact absurd (h : false = true) Bool.false_ne_true
    have hx : x < n := Nat.le_of_ble_eq_true hxb
    have hno : noHit n (masks n N x o) (k - 1) 0 = true := h
    obtain ⟨D, hxD, hDk, hdom⟩ := hH.crit ⟨x, hx⟩
    refine noHit_sound n _ _ _ hno (D.map Fin.valEmbedding) ?_ ?_ ?_
    · intro i hi
      rw [mem_map] at hi
      obtain ⟨j, -, rfl⟩ := hi
      exact j.2
    · refine (card_filter_le _ _).trans ?_
      rw [card_map]; omega
    · intro m hm
      obtain ⟨y, hy, hyx', rfl⟩ := mem_masks hm
      have hyn := ho y hy
      have hyx : (⟨y, hyn⟩ : Fin n) ≠ ⟨x, hx⟩ := fun e => hyx' (congrArg Fin.val e)
      obtain ⟨u, hu, hadj⟩ := hdom _ hyx
      refine ⟨u, mem_map.2 ⟨u, hu, rfl⟩, ?_⟩
      rw [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_lor, testBit_row u.2,
        Nat.testBit_two_pow_sub_one, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.one_shiftLeft,
        Nat.testBit_two_pow]
      have h1 : N.testBit (y * n + u) = false := by
        by_contra hcon
        rw [Bool.not_eq_false] at hcon
        exact (hc ⟨y, hyn⟩ u).2 hcon hadj
      have h2 : x ≠ (u : ℕ) := by
        intro e
        apply hxD
        have : (⟨x, hx⟩ : Fin n) = u := Fin.ext e
        rw [this]; exact hu
      have h3 : y ≠ (u : ℕ) := by
        intro e
        have : (⟨y, hyn⟩ : Fin n) = u := Fin.ext e
        rw [this] at hadj
        exact H.loopless.irrefl _ hadj
      simp [h1, h2, h3, u.2]

/-! ### Labelling a critical graph of order `Δ + k` -/

/-- Codes for vertices: `none` is the vertex `v` of maximum degree, `some (false, i)` the `i`-th
vertex outside its closed neighbourhood and `some (true, i)` a neighbour of `v` adjacent to that
vertex. -/
abbrev Code (m : ℕ) := Option (Bool × Fin m)

/-- The adjacencies determined by the codes. -/
def known {m : ℕ} (r : Fin m → Fin m → Bool) : Code m → Code m → Option Bool
  | none, none => some false
  | none, some (b, _) => some b
  | some (b, _), none => some b
  | some (false, i), some (false, j) => some (r i j)
  | some (false, i), some (true, j) => some (i == j)
  | some (true, i), some (false, j) => some (i == j)
  | some (true, _), some (true, _) => none

lemma exists_equiv_of_fibers {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ] (f : α → γ)
    (g : β → γ) (h : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c}) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  let E : ∀ c, {a // f a = c} ≃ {b // g b = c} := fun c => Fintype.equivOfCardEq (h c)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g)), fun a => ?_⟩
  exact (E (f a) ⟨a, rfl⟩).2

theorem Ext.label [Fintype V] {G : SimpleGraph V} {k : ℕ} {v : V} {N S : Finset V}
    (h : Ext G k v N S) {m n : ℕ} (P : Fin m → V) (hP : Function.Injective P)
    (hS : ∀ s, s ∈ S ↔ ∃ i, P i = s) (r : Fin m → Fin m → Bool)
    (hr : ∀ i j, G.Adj (P i) (P j) ↔ r i j = true) (β : V → Fin m)
    (hβ : ∀ x ∈ N, ∀ i, G.Adj x (P i) ↔ i = β x) (κ : Fin n → Code m)
    (hnone : (univ.filter fun a => κ a = none).card = 1)
    (hfalse : ∀ i, (univ.filter fun a => κ a = some (false, i)).card = 1)
    (htrue : ∀ i, (univ.filter fun a => κ a = some (true, i)).card
      = (N.filter fun x => β x = i).card) :
    ∃ e : Fin n ≃ V, ∀ p q b, known r (κ p) (κ q) = some b → (G.Adj (e p) (e q) ↔ b = true) := by
  classical
  let c : V → Code m := fun y =>
    if y = v then none else if hy : ∃ i, P i = y then some (false, hy.choose) else some (true, β y)
  have hvS : ∀ i, P i ≠ v := fun i => h.ne_v ((hS _).2 ⟨i, rfl⟩)
  have hNS : ∀ x ∈ N, ¬ ∃ i, P i = x := by
    rintro x hx hex
    exact ((h.memS x).1 ((hS x).2 hex)).2 ((h.memN x).1 hx)
  have hNv : ∀ x ∈ N, x ≠ v := by
    rintro x hx rfl
    exact G.loopless.irrefl _ ((h.memN _).1 hx)
  have c1 : c v = none := by simp [c]
  have c2 : ∀ i, c (P i) = some (false, i) := by
    intro i
    have hy : ∃ j, P j = P i := ⟨i, rfl⟩
    have : c (P i) = some (false, hy.choose) := by simp only [c, hvS i, ite_false, hy, dite_true]
    rw [this, hP hy.choose_spec]
  have c3 : ∀ x ∈ N, c x = some (true, β x) := by
    intro x hx
    simp only [c, hNv x hx, ite_false, hNS x hx, dite_false]
  have hcases : ∀ y, y = v ∨ (∃ i, P i = y) ∨ y ∈ N := by
    intro y
    rcases h.cases_mem y with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl ((hS y).1 e))
  obtain ⟨e, he⟩ := exists_equiv_of_fibers κ c (by
    intro z
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases z with _ | ⟨_ | _, i⟩
    · rw [hnone]
      symm
      rw [card_eq_one]
      refine ⟨v, ext fun y => ?_⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hy
        rcases hcases y with e | ⟨i, rfl⟩ | e
        · exact e
        · rw [c2] at hy; simp at hy
        · rw [c3 y e] at hy; simp at hy
      · rintro rfl; exact c1
    · rw [hfalse]
      symm
      rw [card_eq_one]
      refine ⟨P i, ext fun y => ?_⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hy
        rcases hcases y with e | ⟨j, rfl⟩ | e
        · rw [e, c1] at hy; simp at hy
        · rw [c2] at hy; simp at hy; rw [hy]
        · rw [c3 y e] at hy; simp at hy
      · rintro rfl; exact c2 i
    · rw [htrue]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hy, rfl⟩; exact c3 y hy
      · intro hy
        rcases hcases y with e | ⟨j, rfl⟩ | e
        · rw [e, c1] at hy; simp at hy
        · rw [c2] at hy; simp at hy
        · rw [c3 y e] at hy; simp at hy; exact ⟨e, hy⟩)
  refine ⟨e, fun p q b hb => ?_⟩
  rw [← he p, ← he q] at hb
  generalize e p = y at hb
  generalize e q = z at hb
  have hAv : ∀ i, ¬ G.Adj v (P i) := fun i => ((h.memS _).1 ((hS _).2 ⟨i, rfl⟩)).2
  rcases hcases y with rfl | ⟨i, rfl⟩ | hy
  · rw [c1] at hb
    rcases hcases z with rfl | ⟨j, rfl⟩ | hz
    · rw [c1] at hb; simp [known] at hb; subst hb; simp
    · rw [c2] at hb; simp [known] at hb; subst hb; simp [hAv]
    · rw [c3 z hz] at hb; simp [known] at hb; subst hb; simpa using (h.memN z).1 hz
  · rw [c2] at hb
    rcases hcases z with rfl | ⟨j, rfl⟩ | hz
    · rw [c1] at hb; simp [known] at hb
      have := hAv i
      rw [G.adj_comm] at this
      subst hb; simp [this]
    · rw [c2] at hb; simp [known] at hb; rw [hr, hb]
    · rw [c3 z hz] at hb
      have hb' : (i == β z) = b := Option.some.inj hb
      rw [G.adj_comm, hβ z hz, ← hb', beq_iff_eq]
  · rw [c3 y hy] at hb
    rcases hcases z with rfl | ⟨j, rfl⟩ | hz
    · rw [c1] at hb; simp [known] at hb
      subst hb; simpa using ((h.memN y).1 hy).symm
    · rw [c2] at hb
      have hb' : (β y == j) = b := Option.some.inj hb
      rw [hβ y hy, ← hb', beq_iff_eq, eq_comm]
    · rw [c3 z hz] at hb; simp [known] at hb

theorem refute [Fintype V] {G : SimpleGraph V} {n m k : ℕ} (hG : Crit G k)
    (r : Fin m → Fin m → Bool) (κ : Fin n → Code m) (e : Fin n ≃ V)
    (he : ∀ p q b, known r (κ p) (κ q) = some b → (G.Adj (e p) (e q) ↔ b = true))
    (Y N : ℕ) (o : List ℕ) (t : Tree)
    (hY : ∀ p q : Fin n, Y.testBit (p * n + q) = true → known r (κ p) (κ q) = some true)
    (hN : ∀ p q : Fin n, N.testBit (p * n + q) = true → known r (κ p) (κ q) = some false)
    (ho : ∀ y ∈ o, y < n) (ht : t.check n k o Y N = true) : False := by
  refine Tree.check_sound ho (hG.comap e) t Y N ht fun p q => ⟨fun h => ?_, fun h => ?_⟩
  · exact (he p q true (hY p q h)).2 rfl
  · have := (he p q false (hN p q h))
    simpa using this

/-- The matching on the poles: `2i` and `2i+1` are partners. -/
def rM (m : ℕ) (i j : Fin m) : Bool := i.val / 2 == j.val / 2 && i.val != j.val

/-- The path on the three poles `0 - 2 - 1`. -/
def rP (i j : Fin 3) : Bool := (i == 2 && j != 2) || (i != 2 && j == 2)

section matching

variable [Fintype V] {G : SimpleGraph V} {k : ℕ} {v : V} {N S : Finset V}

lemma Ext.exists_beta (h : Ext G k v N S)
    (hm : ∀ s ∈ S, ∃ t ∈ S, G.Adj s t ∧ ∀ u ∈ S, G.Adj s u → u = t)
    {m : ℕ} (P : Fin m → V) (hP : Function.Injective P) (hS : ∀ s, s ∈ S ↔ ∃ i, P i = s) :
    ∃ β : V → Fin m, ∀ x ∈ N, ∀ i, G.Adj x (P i) ↔ i = β x := by
  classical
  have key : ∀ x ∈ N, ∃ j, ∀ i, G.Adj x (P i) ↔ i = j := by
    intro x hx
    have hxv : x ≠ v := by
      rintro rfl
      exact G.loopless.irrefl _ ((h.memN _).1 hx)
    obtain ⟨u, hu, hadj⟩ := h.dom x hxv
    obtain ⟨j, rfl⟩ := (hS u).1 hu
    refine ⟨j, fun i => ⟨fun hi => ?_, ?_⟩⟩
    · exact hP (h.unique_nbr hm hx ((hS _).2 ⟨i, rfl⟩) hu hi hadj)
    · rintro rfl; exact hadj
  obtain ⟨x₀, hx₀⟩ := h.N_nonempty
  have : Nonempty (Fin m) := ⟨(key x₀ hx₀).choose⟩
  choose! β hβ using key
  exact ⟨β, hβ⟩

lemma Ext.exists_nbr_N (h : Ext G k v N S) {s t : V} (hs : s ∈ S)
    (hu : ∀ u ∈ S, G.Adj s u → u = t) : ∃ x ∈ N, G.Adj x s := by
  obtain ⟨p₁, p₂, hp, hp1, hp2⟩ := h.mind s
  have key : ∀ p, G.Adj s p → p ≠ t → p ∈ N := by
    intro p hadj hpl
    rcases h.cases_mem p with e | e | e
    · subst e; exact absurd hadj.symm ((h.memS _).1 hs).2
    · exact e
    · exact absurd (hu p e hadj) hpl
  by_cases e : p₁ = t
  · exact ⟨p₂, key p₂ hp2 (fun e' => hp (e.trans e'.symm)), hp2.symm⟩
  · exact ⟨p₁, key p₁ hp1 e, hp1.symm⟩

open Classical in
/-- Number of neighbours of `s` in `N`. -/
noncomputable def dN (G : SimpleGraph V) (N : Finset V) (s : V) : ℕ :=
  (N.filter fun x => G.Adj x s).card

lemma Ext.dN_pos (h : Ext G k v N S) {s t : V} (hs : s ∈ S)
    (hu : ∀ u ∈ S, G.Adj s u → u = t) : 1 ≤ dN G N s := by
  classical
  obtain ⟨x, hx, hadj⟩ := h.exists_nbr_N hs hu
  exact card_pos.2 ⟨x, mem_filter.2 ⟨hx, hadj⟩⟩

lemma Ext.sum_dN (h : Ext G k v N S)
    (hm : ∀ s ∈ S, ∃ t ∈ S, G.Adj s t ∧ ∀ u ∈ S, G.Adj s u → u = t) :
    ∑ s ∈ S, dN G N s = N.card := by
  classical
  unfold dN
  rw [← card_biUnion]
  · congr 1
    ext x
    simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨s, -, hx, -⟩; exact hx
    · intro hx
      have hxv : x ≠ v := by
        rintro rfl
        exact G.loopless.irrefl _ ((h.memN _).1 hx)
      obtain ⟨u, hu, hadj⟩ := h.dom x hxv
      exact ⟨u, hu, hx, hadj⟩
  · intro s hs t ht hst
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    rw [mem_filter] at hx hx'
    exact hst (h.unique_nbr hm hx.1 hs ht hx.2 hx'.2)

/-- Refutation in the matching case, given the poles and the block sizes. -/
lemma Ext.refute_matching (h : Ext G k v N S) (hG : Crit G k)
    (hm : ∀ s ∈ S, ∃ t ∈ S, G.Adj s t ∧ ∀ u ∈ S, G.Adj s u → u = t)
    {m n : ℕ} (P : Fin m → V) (hP : Function.Injective P) (hPS : ∀ i, P i ∈ S)
    (hmk : m + 1 = k) (π : Fin m → Fin m) (hπ : ∀ i, G.Adj (P i) (P (π i)))
    (hrπ : ∀ i j, rM m i j = true ↔ j = π i)
    (κ : Fin n → Code m)
    (hnone : (univ.filter fun a => κ a = none).card = 1)
    (hfalse : ∀ i, (univ.filter fun a => κ a = some (false, i)).card = 1)
    (htrue : ∀ i, (univ.filter fun a => κ a = some (true, i)).card = dN G N (P i))
    (Y N' : ℕ) (o : List ℕ) (t : Tree)
    (hY : ∀ p q : Fin n, Y.testBit (p * n + q) = true → known (rM m) (κ p) (κ q) = some true)
    (hN : ∀ p q : Fin n, N'.testBit (p * n + q) = true → known (rM m) (κ p) (κ q) = some false)
    (ho : ∀ y ∈ o, y < n) (ht : t.check n k o Y N' = true) : False := by
  classical
  have hS : ∀ s, s ∈ S ↔ ∃ i, P i = s := by
    have : univ.image P = S := by
      apply eq_of_subset_of_card_le
      · intro s hs
        rw [mem_image] at hs
        obtain ⟨i, -, rfl⟩ := hs
        exact hPS i
      · rw [card_image_of_injective _ hP, card_univ, Fintype.card_fin]
        have := h.cardS
        omega
    intro s
    rw [← this]; simp
  obtain ⟨β, hβ⟩ := h.exists_beta hm P hP hS
  obtain ⟨e, he⟩ := h.label P hP hS (rM m) (fun i j => by
    rw [hrπ]
    obtain ⟨w, hw, hw1, hw2⟩ := hm (P i) (hPS i)
    constructor
    · intro hadj
      apply hP
      rw [hw2 _ (hPS j) hadj, hw2 _ (hPS (π i)) (hπ i)]
    · rintro rfl; exact hπ i) β hβ κ hnone hfalse (fun i => by
    rw [htrue i, dN]
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hadj⟩; exact ⟨hx, ((hβ x hx i).1 hadj).symm⟩
    · rintro ⟨hx, rfl⟩; exact ⟨hx, (hβ x hx _).2 rfl⟩)
  exact refute hG (rM m) κ e he Y N' o t hY hN ho ht

end matching

/-! ### Certificates for the sporadic non-existence cases -/

section certificates

set_option maxRecDepth 100000

def T3M12 : Tree := (.S 3 4 (.L [2,4]) (.C 5))

def KT3M12 : Fin 6 → Code 2 := ![none, some (false, 0), some (false, 1), some (true, 0), some
  (true, 1), some (true, 1)]

def YT3M12 : ℕ := 5453587256

def NT3M12 : ℕ := 2182143175

def OT3M12 : List ℕ := [1, 2, 0, 3, 4, 5]

lemma T3M12_ok : T3M12.check 6 3 OT3M12 YT3M12 NT3M12 = true := by decide +kernel

lemma T3M12_Y : ∀ p q : Fin 6, YT3M12.testBit (p * 6 + q) = true →
    known (rM 2) (KT3M12 p) (KT3M12 q) = some true := by decide +kernel

lemma T3M12_N : ∀ p q : Fin 6, NT3M12.testBit (p * 6 + q) = true →
    known (rM 2) (KT3M12 p) (KT3M12 q) = some false := by decide +kernel

def T3M14 : Tree := (.S 3 4 (.L [2,4]) (.S 3 5 (.L [2,5]) (.S 3 6 (.L [2,6]) (.C 7))))

def KT3M14 : Fin 8 → Code 2 := ![none, some (false, 0), some (false, 1), some (true, 0), some
  (true, 1), some (true, 1), some (true, 1), some (true, 1)]

def YT3M14 : ℕ := 361700864172363000

def NT3M14 : ℕ := 144680345710490375

def OT3M14 : List ℕ := [1, 2, 0, 3, 4, 5, 6, 7]

lemma T3M14_ok : T3M14.check 8 3 OT3M14 YT3M14 NT3M14 = true := by decide +kernel

lemma T3M14_Y : ∀ p q : Fin 8, YT3M14.testBit (p * 8 + q) = true →
    known (rM 2) (KT3M14 p) (KT3M14 q) = some true := by decide +kernel

lemma T3M14_N : ∀ p q : Fin 8, NT3M14.testBit (p * 8 + q) = true →
    known (rM 2) (KT3M14 p) (KT3M14 q) = some false := by decide +kernel

def T3M23 : Tree := (.S 3 5 (.S 4 5 (.L [2,5]) (.S 3 6 (.S 3 7 (.L [1,3]) (.S 4 6 (.L [2,6]) (.S 3
  4 (.S 5 7 (.L [3,5]) (.C 6)) (.C 6)))) (.S 3 4 (.S 5 6 (.S 3 7 (.L [3,5]) (.S 5 7 (.L [3,5]) (.C
  6))) (.C 7)) (.C 7)))) (.S 4 6 (.S 3 6 (.L [2,6]) (.S 3 7 (.S 4 7 (.L [2,7]) (.S 3 4 (.S 5 7 (.S
  6 7 (.L [3,7]) (.C 5)) (.C 6)) (.C 6))) (.C 4))) (.S 3 4 (.S 5 6 (.S 3 7 (.S 4 7 (.L [2,7]) (.S
  3 6 (.L [3,6]) (.S 4 5 (.S 5 7 (.L [4,5]) (.C 6)) (.C 7)))) (.S 3 6 (.S 6 7 (.L [3,6]) (.C 5))
  (.C 4))) (.C 7)) (.C 7))))

def KT3M23 : Fin 8 → Code 2 := ![none, some (false, 0), some (false, 1), some (true, 0), some
  (true, 0), some (true, 1), some (true, 1), some (true, 1)]

def YT3M23 : ℕ := 361700855581383928

def NT3M23 : ℕ := 144680354301469447

def OT3M23 : List ℕ := [1, 2, 0, 3, 4, 5, 6, 7]

lemma T3M23_ok : T3M23.check 8 3 OT3M23 YT3M23 NT3M23 = true := by decide +kernel

lemma T3M23_Y : ∀ p q : Fin 8, YT3M23.testBit (p * 8 + q) = true →
    known (rM 2) (KT3M23 p) (KT3M23 q) = some true := by decide +kernel

lemma T3M23_N : ∀ p q : Fin 8, NT3M23.testBit (p * 8 + q) = true →
    known (rM 2) (KT3M23 p) (KT3M23 q) = some false := by decide +kernel

def T3M16 : Tree := (.S 3 4 (.L [2,4]) (.S 3 5 (.L [2,5]) (.S 3 6 (.L [2,6]) (.S 3 7 (.L [2,7])
  (.S 3 8 (.L [2,8]) (.C 9))))))

def KT3M16 : Fin 10 → Code 2 := ![none, some (false, 0), some (false, 1), some (true, 0), some
  (true, 1), some (true, 1), some (true, 1), some (true, 1), some (true, 1), some (true, 1)]

def YT3M16 : ℕ := 6195750734253320631832556536

def NT3M16 : ℕ := 2478300293701328255330536455

def OT3M16 : List ℕ := [1, 2, 0, 3, 4, 5, 6, 7, 8, 9]

lemma T3M16_ok : T3M16.check 10 3 OT3M16 YT3M16 NT3M16 = true := by decide +kernel

lemma T3M16_Y : ∀ p q : Fin 10, YT3M16.testBit (p * 10 + q) = true →
    known (rM 2) (KT3M16 p) (KT3M16 q) = some true := by decide +kernel

lemma T3M16_N : ∀ p q : Fin 10, NT3M16.testBit (p * 10 + q) = true →
    known (rM 2) (KT3M16 p) (KT3M16 q) = some false := by decide +kernel

def T3M25_1 : Tree := (.S 3 7 (.S 4 7 (.L [2,7]) (.S 3 8 (.S 3 9 (.L [1,3]) (.S 4 8 (.L [2,8]) (.S
  3 4 (.S 5 9 (.L [3,5]) (.S 6 9 (.L [3,6]) (.S 7 9 (.L [3,7]) (.C 8)))) (.C 8)))) (.S 3 4 (.S 3 9
  (.S 4 9 (.L [2,9]) (.S 5 8 (.L [3,5]) (.S 6 8 (.L [3,6]) (.S 7 8 (.L [3,7]) (.C 9))))) (.S 5 8
  (.S 5 9 (.L [3,5]) (.S 6 8 (.S 6 9 (.L [3,6]) (.S 4 8 (.S 7 8 (.S 7 9 (.L [3,7]) (.C 8)) (.C 6))
  (.C 7))) (.C 7))) (.S 6 9 (.S 6 8 (.L [3,6]) (.S 4 9 (.S 5 9 (.S 7 8 (.S 7 9 (.L [3,7]) (.C 6))
  (.C 9)) (.C 7)) (.C 7))) (.C 7)))) (.C 9)))) (.S 3 4 (.S 3 8 (.S 4 8 (.L [2,8]) (.S 3 9 (.S 4 9
  (.L [2,9]) (.S 5 7 (.L [3,5]) (.S 6 7 (.L [3,6]) (.S 7 8 (.L [3,8]) (.C 9))))) (.S 5 7 (.S 5 9
  (.L [3,5]) (.S 6 7 (.S 6 9 (.L [3,6]) (.S 4 7 (.S 7 8 (.S 8 9 (.L [3,8]) (.C 7)) (.C 6)) (.C
  8))) (.C 8))) (.S 6 9 (.S 6 7 (.L [3,6]) (.S 4 9 (.S 5 9 (.S 7 8 (.S 8 9 (.L [3,8]) (.C 6)) (.C
  9)) (.C 8)) (.C 8))) (.C 8))))) (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 7 (.S 5 8 (.L [3,5]) (.S 6 7
  (.S 6 8 (.L [3,6]) (.S 4 7 (.S 7 9 (.S 8 9 (.L [3,9]) (.C 7)) (.C 6)) (.C 9))) (.C 9))) (.S 6 8
  (.S 6 7 (.L [3,6]) (.S 4 8 (.S 5 8 (.S 7 9 (.S 8 9 (.L [3,9]) (.C 6)) (.C 8)) (.C 9)) (.C 9)))
  (.C 9)))) (.S 5 7 (.S 5 8 (.S 5 9 (.L [3,5]) (.S 6 7 (.S 6 8 (.S 6 9 (.L [3,6]) (.S 4 7 (.S 4 8
  (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.C 7)) (.C 8))) (.C 7)) (.C 8))) (.S 6 7 (.S 6 9
  (.S 6 8 (.L [3,6]) (.S 4 7 (.S 4 9 (.S 4 8 (.L [4,7]) (.S 7 8 (.L [4,7]) (.C 9))) (.C 7)) (.C
  9))) (.C 7)) (.C 9))) (.S 6 8 (.S 6 9 (.S 6 7 (.L [3,6]) (.S 4 8 (.S 4 9 (.S 5 8 (.S 4 7 (.L
  [4,8]) (.S 7 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9))) (.C 8)) (.C 9))))) (.S 3 8 (.S 4 8
  (.L [2,8]) (.C 9)) (.C 9))))

def T3M25_0 : Tree := (.S 4 6 (.L [2,6]) T3M25_1)

def T3M25_2 : Tree := (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 7 (.S 5 8 (.S 5 9 (.S 4 5 (.L [4,5]) (.S 6
  9 (.S 3 7 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 5 6 (.S 6 7 (.S 6 8 (.L [4,6]) (.C 7)) (.C
  9)) (.C 7)))) (.S 6 8 (.S 3 8 (.S 7 8 (.L [3,8]) (.S 7 9 (.L [3,9]) (.C 6))) (.S 5 6 (.S 6 7 (.L
  [4,6]) (.C 9)) (.C 9))) (.C 9))) (.S 3 7 (.S 3 8 (.S 6 7 (.L [3,7]) (.C 8)) (.C 7)) (.C 8))))
  (.S 6 7 (.S 6 8 (.S 3 7 (.S 3 8 (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 6))) (.S 3 8 (.S 7 8 (.L
  [3,8]) (.C 6)) (.C 6))) (.C 7)) (.C 8))) (.S 6 7 (.S 6 9 (.S 3 7 (.S 3 8 (.L [3,7]) (.S 7 8 (.L
  [3,7]) (.S 5 9 (.S 8 9 (.L [3,9]) (.C 6)) (.C 6)))) (.S 5 9 (.S 6 8 (.S 4 5 (.L [4,6]) (.S 5 6
  (.L [4,6]) (.C 9))) (.C 9)) (.C 6))) (.C 7)) (.C 9))) (.S 6 8 (.S 6 9 (.S 6 7 (.S 4 5 (.L [4,6])
  (.S 5 6 (.L [4,6]) (.S 3 8 (.S 5 8 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.C 9))) (.C 9)) (.C
  9)))) (.S 3 8 (.S 5 8 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.C 9))) (.C 9)) (.C 9))) (.C 8))
  (.C 9)))) (.S 5 7 (.S 5 8 (.S 4 5 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.S 6 7 (.S 6 8 (.S 6 9
  (.L [4,6]) (.S 3 7 (.S 3 8 (.S 7 9 (.L [3,7]) (.C 8)) (.C 7)) (.C 8))) (.C 7)) (.C 8)))) (.S 6 7
  (.S 6 8 (.S 5 6 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.S 3 7 (.S 3 8 (.S 7 9 (.L [3,7]) (.C 8))
  (.C 7)) (.C 8)))) (.S 7 9 (.S 8 9 (.S 3 7 (.S 3 8 (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 9))) (.S 3 8
  (.S 7 8 (.L [3,8]) (.C 9)) (.C 9))) (.C 7)) (.C 8))) (.S 3 7 (.S 4 9 (.S 5 9 (.S 7 9 (.S 8 9 (.L
  [4,9]) (.C 7)) (.C 5)) (.C 7)) (.C 7)) (.C 9))) (.S 3 8 (.S 4 9 (.S 5 9 (.S 6 8 (.S 7 9 (.S 8 9
  (.L [4,9]) (.C 5)) (.C 8)) (.C 9)) (.C 8)) (.C 8)) (.C 9)))) (.S 6 7 (.S 7 9 (.S 3 7 (.S 3 8 (.L
  [3,7]) (.S 7 8 (.L [3,7]) (.S 4 9 (.S 6 8 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 9))) (.C 9))
  (.C 6)))) (.S 3 8 (.S 4 9 (.S 6 8 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 9))) (.C 9)) (.C 6))
  (.C 4))) (.C 6)) (.C 9))) (.S 6 8 (.S 8 9 (.S 3 8 (.S 5 8 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8])
  (.S 4 9 (.S 6 7 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 9))) (.C 9)) (.C 6)))) (.S 4 9 (.S 6 7
  (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 9))) (.C 9)) (.C 6))) (.S 3 7 (.S 4 9 (.S 6 7 (.S 4 5
  (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 9))) (.C 9)) (.C 6)) (.C 4))) (.C 6)) (.C 9))))

def T3M25_3 : Tree := (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 6 (.S 6 8 (.S 3 6 (.L [3,6]) (.S 5 7 (.S 7
  8 (.S 6 7 (.L [3,7]) (.S 5 9 (.S 8 9 (.S 6 9 (.L [3,9]) (.S 4 5 (.S 4 8 (.L [4,5]) (.C 5)) (.C
  8))) (.C 5)) (.C 8))) (.S 4 5 (.S 5 9 (.S 4 8 (.L [4,5]) (.S 5 8 (.L [4,5]) (.C 9))) (.C 6)) (.C
  9))) (.S 4 8 (.S 5 9 (.S 6 9 (.S 8 9 (.L [3,9]) (.C 6)) (.C 8)) (.C 8)) (.C 9)))) (.S 5 7 (.S 5
  9 (.S 4 5 (.S 4 8 (.L [4,5]) (.S 5 8 (.L [4,5]) (.S 7 8 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7])
  (.C 9))) (.C 9)))) (.S 4 8 (.S 7 8 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.C 9))) (.C 9)) (.C
  3))) (.C 7)) (.C 9))) (.S 7 8 (.S 8 9 (.S 5 7 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.S 4 8 (.S
  5 9 (.S 6 9 (.L [3,9]) (.C 8)) (.C 8)) (.C 9)))) (.S 4 8 (.S 5 9 (.S 3 6 (.L [3,9]) (.S 6 9 (.L
  [3,9]) (.C 8))) (.C 8)) (.C 9))) (.C 7)) (.C 9)))) (.S 5 6 (.S 5 7 (.S 6 8 (.S 6 9 (.S 3 6 (.L
  [3,6]) (.S 7 8 (.S 7 9 (.S 6 7 (.L [3,7]) (.S 4 5 (.S 4 8 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5])
  (.C 8))) (.S 4 9 (.S 5 8 (.L [4,5]) (.C 9)) (.C 5))) (.S 4 8 (.S 4 9 (.S 5 8 (.L [4,8]) (.C 9))
  (.C 8)) (.C 9)))) (.S 4 5 (.S 4 8 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.C 8))) (.C 5)) (.C
  8))) (.S 4 5 (.S 4 9 (.S 4 8 (.L [4,5]) (.S 5 8 (.L [4,5]) (.C 9))) (.C 5)) (.C 9)))) (.S 7 8
  (.S 7 9 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.S 4 5 (.S 4 8 (.S 4 9 (.L [4,5]) (.S 5 9 (.L
  [4,5]) (.C 8))) (.C 5)) (.C 8)))) (.S 4 5 (.S 4 8 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.C 8)))
  (.C 5)) (.C 8))) (.C 5))) (.S 7 9 (.S 7 8 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.S 4 5 (.S 4 9
  (.S 4 8 (.L [4,5]) (.S 5 8 (.L [4,5]) (.C 9))) (.C 5)) (.C 9)))) (.S 4 5 (.S 4 9 (.S 4 8 (.L
  [4,5]) (.S 5 8 (.L [4,5]) (.C 9))) (.C 5)) (.C 9))) (.C 5))) (.S 6 8 (.S 6 9 (.S 3 6 (.L [3,6])
  (.S 4 8 (.S 4 9 (.S 7 8 (.S 4 5 (.L [4,8]) (.S 5 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)))
  (.C 8)) (.C 9))) (.S 7 8 (.S 7 9 (.S 5 7 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.S 4 8 (.S 4 9
  (.S 6 8 (.S 4 5 (.L [4,8]) (.S 5 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)))) (.S 4 8 (.S 4 9
  (.S 6 8 (.S 4 5 (.L [4,8]) (.S 5 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9))) (.C 8)) (.C
  9))))

def T3M25_5 : Tree := (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 6 (.S 5 9 (.S 4 5 (.S 4 7 (.L [4,5]) (.S 5
  7 (.L [4,5]) (.S 6 8 (.S 8 9 (.S 7 8 (.L [4,8]) (.S 3 6 (.S 6 7 (.L [3,6]) (.C 9)) (.C 9))) (.C
  6)) (.C 9)))) (.S 8 9 (.S 7 9 (.S 3 6 (.L [3,9]) (.S 6 9 (.L [3,9]) (.S 4 7 (.S 5 7 (.S 6 7 (.L
  [4,7]) (.C 8)) (.C 8)) (.C 8)))) (.S 3 6 (.S 5 8 (.S 6 7 (.S 6 8 (.L [3,6]) (.C 5)) (.C 8)) (.C
  6)) (.C 8))) (.S 3 6 (.S 4 7 (.S 5 7 (.S 6 7 (.S 6 8 (.L [3,6]) (.C 7)) (.C 5)) (.C 6)) (.C 6))
  (.C 7)))) (.S 6 7 (.S 6 8 (.S 3 6 (.L [3,6]) (.S 4 7 (.S 7 9 (.S 4 5 (.L [4,7]) (.S 5 7 (.L
  [4,7]) (.C 8))) (.C 8)) (.C 8))) (.C 7)) (.C 8))) (.S 7 9 (.S 8 9 (.S 5 9 (.S 3 6 (.L [3,9]) (.S
  6 9 (.L [3,9]) (.S 4 7 (.S 6 7 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 8))) (.C 8)) (.C 8))))
  (.S 4 7 (.S 6 7 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 8))) (.C 8)) (.C 8))) (.C 7)) (.C
  8)))) (.S 3 6 (.S 5 6 (.S 6 7 (.S 6 8 (.S 6 9 (.L [3,6]) (.S 4 5 (.S 4 7 (.S 4 9 (.L [4,5]) (.S
  5 9 (.L [4,5]) (.S 7 9 (.L [4,7]) (.C 8)))) (.S 5 7 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.C
  8))) (.C 8))) (.S 4 7 (.S 5 7 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.C 8)) (.C 8))))
  (.S 4 5 (.S 4 7 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.C 7))) (.S 4 9 (.S 5 7 (.L [4,5]) (.C
  9)) (.C 5))) (.S 4 7 (.S 4 9 (.S 5 7 (.L [4,7]) (.C 9)) (.C 7)) (.C 9)))) (.S 4 5 (.S 4 9 (.S 4
  7 (.L [4,5]) (.S 5 7 (.L [4,5]) (.S 6 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C 9)))) (.S 5 9 (.S 4 7 (.L
  [4,5]) (.S 5 7 (.L [4,5]) (.C 8))) (.C 8))) (.S 4 9 (.S 5 8 (.S 5 9 (.S 6 8 (.S 4 7 (.L [4,8])
  (.S 7 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)) (.C 8)))) (.S 4 7 (.S 4 9 (.S 6 7 (.S 4 5
  (.L [4,7]) (.S 5 7 (.L [4,7]) (.S 5 8 (.S 6 8 (.L [4,8]) (.C 9)) (.C 9)))) (.S 6 8 (.S 4 5 (.L
  [4,8]) (.S 5 8 (.L [4,8]) (.C 9))) (.C 9))) (.S 6 7 (.S 6 8 (.S 7 9 (.S 4 5 (.L [4,7]) (.S 5 7
  (.L [4,7]) (.C 8))) (.C 8)) (.C 7)) (.C 8))) (.S 4 9 (.S 6 8 (.S 6 9 (.S 7 8 (.S 4 5 (.L [4,8])
  (.S 5 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)) (.C 8)))) (.C 4)))

def T3M25_4 : Tree := (.S 3 8 (.L [2,8]) T3M25_5)

def T3M25_6 : Tree := (.S 5 6 (.S 5 8 (.S 6 7 (.S 6 9 (.S 3 6 (.S 3 8 (.L [3,6]) (.S 6 8 (.L
  [3,6]) (.S 4 5 (.S 4 7 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.C 7))) (.S 4 9 (.S 5 7 (.L [4,5])
  (.C 9)) (.C 5))) (.S 4 7 (.S 4 9 (.S 5 7 (.S 7 8 (.L [4,7]) (.C 9)) (.C 9)) (.C 7)) (.C 9)))))
  (.S 3 8 (.S 7 8 (.S 8 9 (.S 6 8 (.L [3,8]) (.S 4 5 (.S 4 7 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5])
  (.C 7))) (.S 4 9 (.S 5 7 (.L [4,5]) (.C 9)) (.C 5))) (.S 4 7 (.S 4 9 (.S 5 7 (.L [4,7]) (.C 9))
  (.C 7)) (.C 9)))) (.S 4 5 (.S 4 7 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.C 7))) (.C 5)) (.C
  7))) (.S 4 5 (.S 4 9 (.S 4 7 (.L [4,5]) (.S 5 7 (.L [4,5]) (.C 9))) (.C 5)) (.C 9))) (.C 4)))
  (.S 7 8 (.S 4 5 (.S 4 7 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.S 7 9 (.L [4,7]) (.C 8)))) (.S 3
  8 (.S 5 7 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.C 8))) (.C 8)) (.C 5))) (.S 3 8 (.S 4 7 (.S 5
  7 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.C 8)) (.C 8)) (.C 7))) (.C 5))) (.S 8 9 (.S 4
  5 (.S 4 9 (.S 4 7 (.L [4,5]) (.S 5 7 (.L [4,5]) (.S 3 8 (.S 6 9 (.S 7 9 (.L [4,9]) (.C 8)) (.C
  8)) (.C 9)))) (.S 3 8 (.S 5 9 (.S 4 7 (.L [4,5]) (.S 5 7 (.L [4,5]) (.C 8))) (.C 8)) (.C 5)))
  (.S 3 8 (.S 4 9 (.S 5 9 (.S 6 9 (.S 4 7 (.L [4,9]) (.S 7 9 (.L [4,9]) (.C 8))) (.C 8)) (.C 8))
  (.C 8)) (.C 9))) (.C 5))) (.S 6 7 (.S 6 9 (.S 3 6 (.S 3 8 (.L [3,6]) (.S 6 8 (.L [3,6]) (.S 4 7
  (.S 4 9 (.S 7 8 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 9))) (.C 9)) (.C 7)) (.C 9)))) (.S 3 8
  (.S 4 7 (.S 4 9 (.S 7 8 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 9))) (.C 9)) (.C 7)) (.C 9))
  (.C 4))) (.C 7)) (.C 9))) (.S 7 8 (.S 8 9 (.S 3 8 (.S 5 8 (.S 3 6 (.L [3,8]) (.S 6 8 (.L [3,8])
  (.S 4 7 (.S 4 9 (.S 6 7 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 9))) (.C 9)) (.C 7)) (.C 9))))
  (.S 4 7 (.S 4 9 (.S 6 7 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 9))) (.C 9)) (.C 7)) (.C 9)))
  (.S 3 6 (.S 4 7 (.S 4 9 (.S 6 7 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 9))) (.C 9)) (.C 7))
  (.C 9)) (.C 4))) (.C 7)) (.C 9)))

def T3M25 : Tree := (.S 3 5 (.S 4 5 (.L [2,5]) (.S 3 6 T3M25_0 (.S 3 7 (.S 4 7 (.L [2,7]) (.S 3 4
  (.S 3 8 (.S 4 8 (.L [2,8]) (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 6 (.L [3,5]) (.S 6 7 (.L [3,7]) (.S
  6 8 (.L [3,8]) (.C 9))))) (.S 5 6 (.S 5 9 (.L [3,5]) (.S 6 7 (.S 7 9 (.L [3,7]) (.S 4 6 (.S 6 8
  (.S 8 9 (.L [3,8]) (.C 6)) (.C 7)) (.C 8))) (.C 8))) (.S 7 9 (.S 6 7 (.L [3,7]) (.S 4 9 (.S 5 9
  (.S 6 8 (.S 8 9 (.L [3,8]) (.C 7)) (.C 9)) (.C 8)) (.C 8))) (.C 8))))) (.S 3 9 (.S 4 9 (.L
  [2,9]) (.S 5 6 (.S 5 8 (.L [3,5]) (.S 6 7 (.S 7 8 (.L [3,7]) (.S 4 6 (.S 6 9 (.S 8 9 (.L [3,9])
  (.C 6)) (.C 7)) (.C 9))) (.C 9))) (.S 7 8 (.S 6 7 (.L [3,7]) (.S 4 8 (.S 5 8 (.S 6 9 (.S 8 9 (.L
  [3,9]) (.C 7)) (.C 8)) (.C 9)) (.C 9))) (.C 9)))) (.S 5 6 (.S 5 8 (.S 5 9 (.L [3,5]) (.S 6 7 (.S
  7 8 (.S 7 9 (.L [3,7]) (.S 4 6 (.S 4 8 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 8))) (.C 6))
  (.C 8))) (.C 6)) (.C 8))) (.S 6 7 (.S 7 9 (.S 7 8 (.L [3,7]) (.S 4 6 (.S 4 9 (.S 4 8 (.L [4,6])
  (.S 6 8 (.L [4,6]) (.C 9))) (.C 6)) (.C 9))) (.C 6)) (.C 9))) (.S 7 8 (.S 7 9 (.S 6 7 (.L [3,7])
  (.S 4 8 (.S 4 9 (.S 5 8 (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)))
  (.C 8)) (.C 9))))) (.S 3 8 (.S 4 8 (.L [2,8]) (.C 9)) (.C 9)))) (.S 3 4 (.S 4 8 (.S 3 8 (.L
  [2,8]) (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 6 (.S 5 7 (.S 5 8 (.L [3,5]) (.S 6 9 (.S 7 9 (.S 8 9 (.L
  [3,9]) (.S 4 6 (.S 4 7 (.L [4,6]) (.C 6)) (.C 7))) (.C 6)) (.C 7))) (.S 6 9 (.S 8 9 (.S 7 9 (.L
  [3,9]) (.S 4 6 (.S 4 7 (.L [4,6]) (.S 6 7 (.L [4,6]) (.C 8))) (.C 8))) (.C 6)) (.C 8))) (.S 7 9
  (.S 8 9 (.S 6 9 (.L [3,9]) (.S 4 7 (.S 5 7 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.C 8))) (.C
  8)) (.C 8))) (.C 7)) (.C 8)))) (.S 5 6 (.S 5 7 (.S 5 8 (.S 5 9 (.L [3,5]) (.S 4 6 (.S 4 7 (.S 4
  9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.S 7 9 (.L [4,7]) (.C 8)))) (.S 6 7 (.S 4 9 (.L [4,6]) (.S 6 9
  (.L [4,6]) (.C 8))) (.C 8))) (.S 4 7 (.S 6 7 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.C
  8)) (.C 8)))) (.S 4 6 (.S 4 7 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.S 4 9 (.S 6 7 (.L
  [4,6]) (.C 9)) (.C 6))) (.S 4 7 (.S 4 9 (.S 6 7 (.L [4,7]) (.C 9)) (.C 7)) (.C 9)))) (.S 4 6 (.S
  4 9 (.S 4 7 (.L [4,6]) (.S 6 7 (.L [4,6]) (.S 5 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C 9)))) (.S 5 8
  (.S 6 9 (.S 4 7 (.L [4,6]) (.S 6 7 (.L [4,6]) (.C 8))) (.C 8)) (.C 6))) (.S 4 9 (.S 5 8 (.S 5 9
  (.S 6 8 (.S 4 7 (.L [4,8]) (.S 7 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)) (.C 8)))) (.S 4 7
  (.S 4 9 (.S 5 7 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.S 5 8 (.S 6 8 (.L [4,8]) (.C 9)) (.C
  9)))) (.S 5 8 (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.C 9))) (.C 9))) (.S 5 7 (.S 5 8 (.S 7 9
  (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.C 8))) (.C 8)) (.C 7)) (.C 8))) (.S 4 9 (.S 5 8 (.S 5 9
  (.S 7 8 (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)) (.C 8)))))) (.S 3
  9 (.S 4 9 (.L [2,9]) (.S 5 6 (.S 5 7 (.S 3 8 (.L [3,5]) (.S 5 8 (.L [3,5]) (.S 6 9 (.S 7 9 (.S 8
  9 (.L [3,9]) (.S 4 6 (.S 4 7 (.S 6 8 (.L [4,6]) (.C 7)) (.C 6)) (.C 7))) (.C 6)) (.C 7)))) (.S 6
  8 (.S 6 9 (.S 4 6 (.S 4 7 (.L [4,6]) (.S 6 7 (.L [4,6]) (.S 3 8 (.S 7 8 (.L [3,8]) (.C 9)) (.C
  9)))) (.S 3 8 (.S 7 8 (.L [3,8]) (.C 9)) (.C 9))) (.C 8)) (.C 9))) (.S 7 8 (.S 7 9 (.S 3 8 (.S 6
  8 (.L [3,8]) (.S 6 9 (.L [3,9]) (.C 7))) (.S 4 7 (.S 5 7 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7])
  (.C 9))) (.C 9)) (.C 9))) (.C 8)) (.C 9)))) (.S 5 6 (.S 5 7 (.S 5 9 (.S 3 8 (.L [3,5]) (.S 5 8
  (.L [3,5]) (.S 4 6 (.S 4 7 (.S 4 9 (.S 6 8 (.L [4,6]) (.S 7 8 (.L [4,7]) (.C 9))) (.S 6 8 (.S 6
  9 (.L [4,6]) (.C 7)) (.C 7))) (.S 4 9 (.S 6 7 (.S 6 8 (.L [4,6]) (.C 9)) (.C 9)) (.C 6))) (.S 4
  7 (.S 4 9 (.S 6 7 (.S 7 8 (.L [4,7]) (.C 9)) (.C 9)) (.C 7)) (.C 9))))) (.S 6 8 (.S 7 8 (.S 3 8
  (.S 8 9 (.L [3,8]) (.S 4 6 (.S 4 7 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.C 6)) (.C
  7))) (.S 4 6 (.S 4 7 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.C 6)) (.C 7))) (.C 6)) (.C
  7))) (.S 6 8 (.S 8 9 (.S 3 8 (.S 7 8 (.L [3,8]) (.S 4 6 (.S 4 9 (.S 4 7 (.L [4,6]) (.S 6 7 (.L
  [4,6]) (.C 9))) (.C 6)) (.C 9))) (.S 4 6 (.S 4 9 (.S 4 7 (.L [4,6]) (.S 6 7 (.L [4,6]) (.C 9)))
  (.C 6)) (.C 9))) (.C 6)) (.C 9))) (.S 7 8 (.S 8 9 (.S 3 8 (.S 6 8 (.L [3,8]) (.S 4 7 (.S 4 9 (.S
  5 7 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.C 9))) (.C 9)) (.C 7)) (.C 9))) (.S 4 7 (.S 4 9 (.S
  5 7 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.C 9))) (.C 9)) (.C 7)) (.C 9))) (.C 7)) (.C 9)))))
  (.S 3 8 (.S 4 8 (.L [2,8]) (.C 9)) (.C 9)))))) (.S 4 6 (.S 3 6 (.L [2,6]) (.S 4 7 (.S 3 7 (.L
  [2,7]) (.S 4 8 (.S 3 8 (.L [2,8]) (.S 3 9 (.S 4 9 (.L [2,9]) (.S 3 4 (.S 4 5 (.S 5 9 (.L [4,5])
  (.S 6 9 (.L [4,6]) (.S 7 9 (.L [4,7]) (.C 8)))) (.S 6 9 (.S 5 6 (.L [4,6]) (.S 7 9 (.S 5 7 (.L
  [4,7]) (.S 5 8 (.S 8 9 (.L [4,8]) (.C 7)) (.C 9))) (.C 8))) (.S 5 7 (.S 7 9 (.L [4,7]) (.C 8))
  (.C 8)))) (.C 8))) (.C 4))) (.S 3 4 (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 8 (.S 5 9 (.S 4 5 (.L
  [4,5]) (.S 6 9 (.S 7 9 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 5 6 (.S 6 8 (.L [4,6]) (.C 7))
  (.C 7)))) (.S 3 8 (.S 5 6 (.S 6 8 (.L [4,6]) (.C 5)) (.C 8)) (.C 6))) (.S 3 8 (.S 5 7 (.S 6 8
  (.S 7 8 (.L [3,8]) (.C 5)) (.C 7)) (.C 8)) (.C 7)))) (.S 6 8 (.S 7 8 (.S 3 8 (.L [3,8]) (.S 6 9
  (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 7))) (.C 7))) (.C 6)) (.C 7))) (.S 6 9 (.S 7 9 (.S 5 9
  (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 6 8 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 7))) (.C
  7)))) (.S 6 8 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 7))) (.C 7))) (.C 6)) (.C 7)))) (.S 3 8
  (.S 5 8 (.S 4 5 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.S 6 8 (.S 6 9 (.L [4,6]) (.S 7 8 (.S 7 9
  (.L [4,7]) (.C 8)) (.C 6))) (.C 7)))) (.S 6 8 (.S 7 8 (.S 8 9 (.L [3,8]) (.S 5 6 (.S 4 9 (.L
  [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.C 7))) (.S 4 9 (.S 5 6 (.L [4,6]) (.C 9)) (.C 6))) (.S 4 9
  (.S 5 7 (.S 7 8 (.L [4,7]) (.C 9)) (.C 9)) (.C 7)))) (.S 4 9 (.S 6 8 (.S 4 5 (.L [4,6]) (.S 5 6
  (.L [4,6]) (.S 5 7 (.S 7 8 (.L [4,7]) (.C 9)) (.C 9)))) (.S 7 8 (.S 4 5 (.L [4,7]) (.S 5 7 (.L
  [4,7]) (.C 9))) (.C 9))) (.S 6 8 (.S 6 9 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 7))) (.C 7))
  (.C 7)))) (.C 4))) (.C 9)))) (.S 3 4 (.S 4 8 (.S 3 8 (.L [2,8]) (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5
  7 (.S 5 9 (.S 4 5 (.L [4,5]) (.S 6 9 (.S 8 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.S 5 6 (.S 6
  7 (.L [4,6]) (.C 8)) (.C 8)))) (.S 3 7 (.S 5 6 (.S 6 7 (.L [4,6]) (.C 5)) (.C 7)) (.C 6))) (.S 3
  7 (.S 5 8 (.S 6 7 (.S 7 8 (.L [3,7]) (.C 5)) (.C 8)) (.C 7)) (.C 8)))) (.S 6 7 (.S 7 8 (.S 3 7
  (.L [3,7]) (.S 6 9 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 8))) (.C 8))) (.C 6)) (.C 8))) (.S
  6 9 (.S 8 9 (.S 5 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.S 6 7 (.S 4 5 (.L [4,6]) (.S 5 6 (.L
  [4,6]) (.C 8))) (.C 8)))) (.S 6 7 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.C 8))) (.C 8))) (.C
  6)) (.C 8)))) (.S 3 7 (.S 5 7 (.S 4 5 (.S 4 9 (.L [4,5]) (.S 5 9 (.L [4,5]) (.S 6 7 (.S 6 9 (.L
  [4,6]) (.S 7 8 (.S 7 9 (.L [3,7]) (.C 8)) (.C 6))) (.C 8)))) (.S 6 7 (.S 7 8 (.S 7 9 (.L [3,7])
  (.S 5 6 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 8))) (.C 8))) (.S 4 9 (.S 5 6 (.L [4,6]) (.C
  9)) (.C 6))) (.S 4 9 (.S 5 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C 9)) (.C 8)))) (.S 4 9 (.S 6 7 (.S 4
  5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.S 5 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C 9)))) (.S 7 8 (.S 4 5 (.L
  [4,8]) (.S 5 8 (.L [4,8]) (.C 9))) (.C 9))) (.S 6 7 (.S 6 9 (.S 4 5 (.L [4,6]) (.S 5 6 (.L
  [4,6]) (.C 8))) (.C 8)) (.C 8)))) (.C 4)))) T3M25_2) (.S 3 8 (.S 4 8 (.L [2,8]) (.C 9)) (.C
  9))))) (.S 3 7 (.S 4 7 (.L [2,7]) (.S 3 4 (.S 3 8 (.S 4 8 (.L [2,8]) (.S 4 9 (.S 3 9 (.L [2,9])
  (.S 5 6 (.S 6 9 (.S 3 6 (.L [3,6]) (.S 7 9 (.S 8 9 (.S 4 5 (.L [4,9]) (.S 5 9 (.L [4,9]) (.S 5 7
  (.S 6 7 (.L [3,7]) (.C 8)) (.C 8)))) (.S 4 5 (.S 5 7 (.S 5 8 (.L [4,5]) (.C 7)) (.C 6)) (.C 7)))
  (.S 4 5 (.S 5 7 (.S 5 8 (.L [4,5]) (.C 6)) (.C 8)) (.C 8)))) (.S 5 7 (.S 5 8 (.S 4 5 (.L [4,5])
  (.S 7 9 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.C 8))) (.C 8))) (.C 7)) (.C 8))) (.S 7 9 (.S 8 9
  (.S 6 9 (.S 4 5 (.L [4,9]) (.S 5 9 (.L [4,9]) (.S 5 7 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.C
  8))) (.C 8)))) (.S 5 7 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.C 8))) (.C 8))) (.C 7)) (.C 8))))
  (.S 4 5 (.S 5 6 (.S 3 6 (.S 3 9 (.L [3,6]) (.S 6 9 (.L [3,6]) (.S 5 7 (.S 7 9 (.L [3,7]) (.S 5 8
  (.S 5 9 (.L [4,5]) (.C 8)) (.C 7))) (.C 8)))) (.S 5 7 (.S 5 8 (.S 5 9 (.L [4,5]) (.S 6 7 (.S 3 9
  (.L [3,7]) (.S 7 9 (.L [3,7]) (.C 8))) (.C 8))) (.S 3 9 (.S 6 7 (.L [3,7]) (.C 9)) (.C 7))) (.S
  3 9 (.S 5 8 (.S 6 8 (.L [3,8]) (.C 9)) (.C 9)) (.C 8)))) (.S 3 9 (.S 5 7 (.S 3 6 (.L [3,7]) (.S
  6 7 (.L [3,7]) (.S 5 8 (.S 6 8 (.L [3,8]) (.C 9)) (.C 9)))) (.S 5 8 (.S 3 6 (.L [3,8]) (.S 6 8
  (.L [3,8]) (.C 9))) (.C 9))) (.S 5 7 (.S 5 8 (.S 7 9 (.S 3 6 (.L [3,7]) (.S 6 7 (.L [3,7]) (.C
  8))) (.C 8)) (.C 7)) (.C 8)))) (.C 3)))) T3M25_3) (.S 3 8 (.S 4 8 (.L [2,8]) (.C 9)) (.C 9))))
  (.S 3 4 (.S 4 8 T3M25_4 (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 6 (.S 5 8 (.S 5 9 (.S 4 5 (.S 4 7 (.L
  [4,5]) (.S 5 7 (.L [4,5]) (.S 3 6 (.S 3 8 (.S 6 7 (.L [3,6]) (.S 7 8 (.L [3,8]) (.C 9))) (.S 6 7
  (.S 6 8 (.L [3,6]) (.C 9)) (.C 9))) (.S 3 8 (.S 6 8 (.S 7 8 (.L [3,8]) (.C 9)) (.C 9)) (.C
  9))))) (.S 4 7 (.S 7 9 (.S 3 6 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 5 7 (.S 6 7 (.S 6 8 (.L
  [3,6]) (.C 7)) (.C 9)) (.C 6)))) (.S 7 8 (.S 3 8 (.S 6 8 (.L [3,8]) (.S 6 9 (.L [3,9]) (.C 7)))
  (.S 5 7 (.S 6 7 (.L [4,7]) (.C 9)) (.C 9))) (.C 9))) (.S 3 6 (.S 3 8 (.S 6 7 (.L [3,6]) (.C 8))
  (.C 6)) (.C 8))) (.C 3))) (.S 6 7 (.S 7 8 (.S 3 6 (.S 3 8 (.L [3,6]) (.S 6 8 (.L [3,6]) (.C 7)))
  (.S 3 8 (.S 6 8 (.L [3,8]) (.C 7)) (.C 7))) (.C 6)) (.C 8))) (.S 6 7 (.S 7 9 (.S 3 6 (.S 3 8 (.L
  [3,6]) (.S 6 8 (.L [3,6]) (.S 4 7 (.S 5 9 (.S 8 9 (.L [3,9]) (.C 7)) (.C 7)) (.C 9)))) (.S 4 7
  (.S 5 9 (.S 6 9 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.C 7))) (.C 7)) (.C 7)) (.C 9))) (.C 6))
  (.C 9))) (.S 7 8 (.S 7 9 (.S 4 7 (.S 6 7 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.S 3 8 (.S 5 8
  (.S 3 6 (.L [3,8]) (.S 6 8 (.L [3,8]) (.C 9))) (.C 9)) (.C 9)))) (.S 3 8 (.S 5 8 (.S 3 6 (.L
  [3,8]) (.S 6 8 (.L [3,8]) (.C 9))) (.C 9)) (.C 9))) (.S 3 8 (.S 4 5 (.S 5 8 (.S 3 6 (.L [3,8])
  (.S 6 8 (.L [3,8]) (.C 9))) (.C 9)) (.C 3)) (.C 9))) (.C 8)) (.C 9)))) T3M25_6)) (.S 3 8 (.S 4 8
  (.L [2,8]) (.C 9)) (.C 9))))))

def KT3M25 : Fin 10 → Code 2 := ![none, some (false, 0), some (false, 1), some (true, 0), some
  (true, 0), some (true, 1), some (true, 1), some (true, 1), some (true, 1), some (true, 1)]

def YT3M25 : ℕ := 6195750734253318432792540152

def NT3M25 : ℕ := 2478300293701330454370552839

def OT3M25 : List ℕ := [1, 2, 0, 3, 4, 5, 6, 7, 8, 9]

lemma T3M25_ok : T3M25.check 10 3 OT3M25 YT3M25 NT3M25 = true := by decide +kernel

lemma T3M25_Y : ∀ p q : Fin 10, YT3M25.testBit (p * 10 + q) = true →
    known (rM 2) (KT3M25 p) (KT3M25 q) = some true := by decide +kernel

lemma T3M25_N : ∀ p q : Fin 10, NT3M25.testBit (p * 10 + q) = true →
    known (rM 2) (KT3M25 p) (KT3M25 q) = some false := by decide +kernel

def T3M34_1 : Tree := (.S 4 7 (.S 5 7 (.L [2,7]) (.S 3 5 (.S 6 9 (.L [3,6]) (.S 7 9 (.L [3,7]) (.S
  4 9 (.S 4 8 (.L [1,4]) (.S 4 5 (.S 6 8 (.L [4,6]) (.S 7 8 (.L [4,7]) (.S 3 4 (.S 8 9 (.L [3,8])
  (.C 7)) (.C 7)))) (.S 3 4 (.S 8 9 (.L [3,8]) (.C 7)) (.C 7)))) (.C 8)))) (.S 5 8 (.S 4 8 (.L
  [2,8]) (.S 8 9 (.S 3 4 (.L [3,8]) (.S 4 5 (.S 6 8 (.S 7 8 (.L [5,8]) (.C 6)) (.C 7)) (.C 7)))
  (.S 4 5 (.S 6 8 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.S 5 9 (.S 7 8 (.L [5,8]) (.C 6)) (.C
  7)))) (.C 7)) (.C 7)))) (.C 4)))) (.S 4 8 (.S 5 8 (.L [2,8]) (.S 3 5 (.S 6 9 (.L [3,6]) (.S 8 9
  (.L [3,8]) (.S 4 9 (.S 4 5 (.S 6 7 (.L [4,6]) (.S 7 8 (.L [4,8]) (.S 3 4 (.S 7 9 (.L [3,7]) (.C
  8)) (.C 8)))) (.S 3 4 (.S 7 9 (.L [3,7]) (.C 8)) (.C 8))) (.C 7)))) (.S 5 7 (.S 7 9 (.S 3 4 (.L
  [3,7]) (.S 4 5 (.S 6 7 (.S 7 8 (.L [5,7]) (.C 6)) (.C 8)) (.C 8))) (.S 4 5 (.S 6 7 (.S 4 9 (.L
  [4,6]) (.S 6 9 (.L [4,6]) (.S 5 9 (.S 7 8 (.L [5,7]) (.C 6)) (.C 8)))) (.C 8)) (.C 8))) (.C
  4)))) (.S 4 5 (.S 6 9 (.S 3 5 (.L [3,6]) (.S 6 7 (.S 6 8 (.L [4,6]) (.S 3 4 (.S 8 9 (.S 5 8 (.L
  [3,8]) (.S 4 9 (.S 7 9 (.L [4,9]) (.S 5 7 (.S 5 9 (.S 7 8 (.L [5,7]) (.C 6)) (.C 6)) (.C 6)))
  (.C 7))) (.C 7)) (.C 7))) (.S 3 4 (.S 7 9 (.S 5 7 (.L [3,7]) (.S 4 9 (.S 8 9 (.L [4,9]) (.S 5 8
  (.S 5 9 (.S 6 8 (.S 7 8 (.L [5,8]) (.C 6)) (.C 7)) (.C 6)) (.C 6))) (.C 8))) (.C 8)) (.C 8))))
  (.S 3 4 (.S 7 9 (.S 5 7 (.L [3,7]) (.S 3 5 (.L [3,7]) (.S 4 9 (.S 8 9 (.L [4,9]) (.S 5 8 (.S 5 9
  (.S 6 8 (.S 7 8 (.L [5,8]) (.C 6)) (.C 7)) (.C 6)) (.C 6))) (.C 8)))) (.S 6 7 (.S 8 9 (.S 5 8
  (.L [3,8]) (.S 3 5 (.L [3,8]) (.S 4 9 (.S 6 8 (.L [4,6]) (.S 5 7 (.S 5 9 (.S 7 8 (.L [5,7]) (.C
  6)) (.C 6)) (.C 6))) (.C 7)))) (.S 5 9 (.S 6 8 (.S 4 9 (.L [4,6]) (.S 5 7 (.S 5 8 (.L [5,7]) (.C
  7)) (.C 8))) (.C 7)) (.C 6))) (.C 8))) (.S 6 7 (.S 6 8 (.S 4 9 (.L [4,6]) (.S 5 7 (.S 5 8 (.S 5
  9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 8))) (.C 7)) (.C 8))) (.C 7)) (.C 8)))) (.S 4 9 (.S 5 9 (.S
  6 9 (.S 3 5 (.L [3,6]) (.S 3 4 (.S 7 9 (.S 8 9 (.L [4,9]) (.C 7)) (.C 8)) (.C 8))) (.S 3 4 (.S 7
  9 (.S 8 9 (.L [4,9]) (.C 7)) (.C 8)) (.C 8))) (.C 3)) (.C 3)))))

def T3M34_0 : Tree := (.S 3 9 (.L [1,3]) T3M34_1)

def T3M34_3 : Tree := (.S 6 8 (.S 6 9 (.L [3,6]) (.S 3 4 (.S 7 9 (.S 7 8 (.L [3,7]) (.S 5 7 (.S 4
  9 (.S 4 5 (.S 6 7 (.L [4,6]) (.S 4 8 (.L [4,9]) (.S 8 9 (.L [4,9]) (.S 5 8 (.S 5 9 (.L [5,8])
  (.C 3)) (.C 6))))) (.S 5 9 (.S 4 8 (.L [4,9]) (.S 8 9 (.L [4,9]) (.C 7))) (.S 4 8 (.S 5 8 (.S 8
  9 (.L [5,8]) (.C 6)) (.C 6)) (.C 7)))) (.S 5 8 (.S 4 5 (.S 6 7 (.L [5,7]) (.S 5 9 (.L [5,8]) (.S
  8 9 (.L [5,8]) (.C 7)))) (.S 4 8 (.S 5 9 (.L [5,8]) (.S 8 9 (.L [5,8]) (.C 7))) (.C 7))) (.C
  3))) (.C 4))) (.S 4 5 (.S 6 7 (.S 4 9 (.L [4,6]) (.S 5 7 (.S 5 9 (.S 5 8 (.L [5,7]) (.S 7 8 (.L
  [5,7]) (.C 3))) (.C 8)) (.C 8))) (.C 8)) (.C 8))) (.S 4 5 (.S 6 7 (.S 4 9 (.L [4,6]) (.S 5 7 (.S
  5 8 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 8))) (.C 7)) (.C 8))) (.C 8)) (.C 8)))) (.S 3 4
  (.S 7 8 (.S 7 9 (.L [3,7]) (.S 5 7 (.S 6 9 (.S 4 8 (.S 4 5 (.S 6 7 (.L [4,6]) (.S 4 9 (.L [4,8])
  (.S 8 9 (.L [4,8]) (.S 5 8 (.S 5 9 (.L [5,9]) (.C 6)) (.C 3))))) (.S 5 8 (.S 4 9 (.L [4,8]) (.S
  8 9 (.L [4,8]) (.C 7))) (.S 4 9 (.S 5 9 (.S 8 9 (.L [5,9]) (.C 6)) (.C 6)) (.C 7)))) (.S 5 9 (.S
  4 5 (.S 6 7 (.L [5,7]) (.S 5 8 (.L [5,9]) (.S 8 9 (.L [5,9]) (.C 7)))) (.S 4 9 (.S 5 8 (.L
  [5,9]) (.S 8 9 (.L [5,9]) (.C 7))) (.C 7))) (.C 3))) (.S 4 5 (.S 6 7 (.S 5 9 (.L [5,7]) (.S 4 8
  (.S 4 9 (.L [4,6]) (.C 8)) (.C 3))) (.C 8)) (.C 8))) (.C 4))) (.S 4 5 (.S 6 7 (.S 4 8 (.S 4 9
  (.L [4,6]) (.S 6 9 (.L [4,6]) (.S 5 7 (.S 5 8 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 8))) (.C
  3)) (.C 4)))) (.S 5 7 (.S 5 8 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 3))) (.C 9)) (.C 9)))
  (.C 9)) (.C 9))) (.S 4 5 (.S 6 7 (.S 4 8 (.S 6 9 (.L [4,6]) (.S 4 9 (.L [4,6]) (.C 7))) (.S 5 7
  (.S 5 9 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.C 9))) (.C 7)) (.C 9))) (.C 9)) (.C 9))))

def T3M34_2 : Tree := (.S 3 5 T3M34_3 (.S 5 7 (.S 6 7 (.S 4 5 (.S 7 8 (.S 7 9 (.L [5,7]) (.S 5 9
  (.L [5,7]) (.S 3 4 (.S 4 8 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 8))) (.C 6)) (.C 6)))) (.S
  5 8 (.S 7 9 (.L [5,7]) (.S 5 9 (.L [5,7]) (.C 6))) (.S 3 4 (.S 4 9 (.S 4 8 (.L [4,6]) (.S 6 8
  (.L [4,6]) (.C 9))) (.C 6)) (.C 6)))) (.S 3 4 (.S 7 8 (.S 7 9 (.L [3,7]) (.C 8)) (.C 9)) (.C
  9))) (.S 3 4 (.S 7 8 (.S 7 9 (.L [3,7]) (.C 8)) (.C 9)) (.C 9))) (.C 4)))

def T3M34_5 : Tree := (.S 3 4 (.S 6 7 (.S 6 8 (.S 6 9 (.L [3,6]) (.S 3 9 (.L [3,6]) (.S 5 7 (.S 5
  8 (.S 8 9 (.L [5,8]) (.S 5 9 (.L [5,8]) (.C 7))) (.S 4 5 (.S 7 8 (.S 8 9 (.L [4,8]) (.C 7)) (.C
  4)) (.C 7))) (.S 4 5 (.S 4 7 (.S 7 9 (.L [4,7]) (.C 8)) (.C 8)) (.C 8))))) (.S 6 9 (.S 4 5 (.L
  [4,6]) (.S 8 9 (.S 5 8 (.S 4 7 (.L [4,8]) (.S 7 8 (.L [4,8]) (.C 9))) (.S 3 9 (.S 7 9 (.L [3,9])
  (.S 4 7 (.S 5 7 (.S 5 9 (.S 7 8 (.L [5,7]) (.C 6)) (.C 6)) (.C 6)) (.C 9))) (.C 7))) (.C 7)))
  (.S 8 9 (.S 3 9 (.S 7 9 (.L [3,9]) (.S 5 9 (.S 4 7 (.S 5 8 (.L [4,8]) (.S 4 5 (.L [4,8]) (.S 5 7
  (.S 7 8 (.L [5,7]) (.C 6)) (.C 6)))) (.S 7 8 (.S 4 5 (.L [4,8]) (.S 5 8 (.L [4,8]) (.C 9))) (.S
  4 5 (.S 5 7 (.S 5 8 (.L [5,7]) (.C 3)) (.C 6)) (.C 9)))) (.C 4))) (.S 5 7 (.S 5 8 (.S 4 7 (.L
  [4,8]) (.S 7 8 (.L [4,8]) (.S 4 5 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 8))) (.C 9)))) (.S 4
  5 (.S 7 8 (.L [4,8]) (.C 4)) (.C 7))) (.C 4))) (.C 7)))) (.S 7 9 (.S 8 9 (.S 3 9 (.L [3,9]) (.S
  4 7 (.S 4 5 (.L [4,7]) (.S 5 7 (.L [4,7]) (.C 8))) (.S 4 5 (.S 7 8 (.L [4,8]) (.S 5 7 (.S 5 8
  (.S 6 8 (.L [5,8]) (.C 9)) (.C 9)) (.C 9))) (.C 8)))) (.S 5 9 (.S 4 7 (.S 4 5 (.L [4,7]) (.S 5 7
  (.L [4,7]) (.S 3 9 (.S 5 8 (.S 6 8 (.S 7 8 (.L [5,8]) (.C 6)) (.C 7)) (.C 6)) (.C 8)))) (.S 5 8
  (.S 6 8 (.S 5 7 (.L [5,8]) (.S 7 8 (.L [5,8]) (.C 9))) (.S 4 5 (.S 6 9 (.L [5,9]) (.C 7)) (.C
  7))) (.C 3))) (.C 4))) (.S 4 5 (.S 6 9 (.S 4 7 (.L [4,6]) (.S 5 7 (.S 5 9 (.S 5 8 (.L [5,9]) (.S
  8 9 (.L [5,9]) (.C 3))) (.C 8)) (.C 8))) (.C 8)) (.C 8)))) (.S 6 9 (.S 4 5 (.S 6 7 (.L [4,6])
  (.S 4 7 (.L [4,6]) (.S 5 8 (.S 5 9 (.S 5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.C 8))) (.C 8)) (.C
  9)))) (.S 6 7 (.S 6 8 (.L [3,6]) (.C 7)) (.C 8))) (.S 6 7 (.S 6 8 (.S 3 9 (.L [3,6]) (.S 5 7 (.S
  5 8 (.S 5 9 (.L [5,8]) (.S 8 9 (.L [5,8]) (.C 7))) (.C 7)) (.C 8))) (.C 7)) (.C 8))))

def T3M34_4 : Tree := (.S 3 5 T3M34_5 (.S 3 9 (.S 5 9 (.S 6 9 (.S 4 5 (.S 4 7 (.L [4,6]) (.S 6 7
  (.L [4,6]) (.S 3 4 (.S 7 8 (.S 8 9 (.L [4,8]) (.S 5 8 (.S 5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.C
  8))) (.C 6))) (.C 9)) (.C 9)))) (.S 3 4 (.S 7 9 (.S 8 9 (.L [3,9]) (.C 7)) (.C 8)) (.C 8))) (.S
  3 4 (.S 7 9 (.S 8 9 (.L [3,9]) (.C 7)) (.C 8)) (.C 8))) (.C 4)) (.C 4)))

def T3M34_8 : Tree := (.S 6 7 (.S 6 8 (.S 6 9 (.L [4,6]) (.S 3 5 (.L [3,6]) (.S 7 9 (.S 5 9 (.S 3
  8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.C 7))) (.S 3 8 (.S 4 7 (.S 7 8 (.L [4,7]) (.S 5 7 (.S 5 8 (.S
  8 9 (.L [5,8]) (.C 6)) (.C 6)) (.C 6))) (.C 8)) (.C 7))) (.C 8)))) (.S 3 5 (.S 3 8 (.L [3,6])
  (.S 8 9 (.S 7 9 (.L [3,9]) (.S 5 7 (.S 5 9 (.S 6 9 (.L [5,9]) (.S 5 8 (.L [5,7]) (.S 7 8 (.L
  [5,7]) (.C 9)))) (.C 4)) (.C 3))) (.S 5 8 (.S 5 9 (.S 5 7 (.L [5,7]) (.S 4 7 (.S 6 9 (.S 7 9 (.L
  [5,9]) (.C 3)) (.C 7)) (.C 9))) (.C 7)) (.C 7)))) (.S 7 8 (.S 3 8 (.S 5 8 (.L [3,8]) (.S 4 7 (.S
  7 9 (.L [4,7]) (.S 5 7 (.S 5 9 (.S 6 9 (.S 8 9 (.L [5,9]) (.C 6)) (.C 8)) (.C 6)) (.C 6))) (.C
  9))) (.S 4 7 (.S 7 9 (.L [4,7]) (.S 5 7 (.S 5 9 (.S 6 9 (.S 5 8 (.L [5,9]) (.S 8 9 (.L [5,9])
  (.C 7))) (.C 8)) (.C 7)) (.C 6))) (.C 9))) (.C 9)))) (.S 6 8 (.S 6 9 (.S 4 7 (.L [4,6]) (.S 5 8
  (.S 5 9 (.S 7 9 (.L [5,9]) (.S 5 7 (.L [5,9]) (.C 8))) (.S 3 5 (.S 7 9 (.S 8 9 (.L [3,9]) (.C
  3)) (.C 8)) (.C 8))) (.S 3 5 (.S 3 8 (.S 7 8 (.L [3,8]) (.C 9)) (.C 9)) (.C 9)))) (.S 7 9 (.S 4
  7 (.S 7 8 (.L [4,7]) (.S 5 7 (.S 3 8 (.S 5 9 (.L [3,9]) (.S 3 5 (.L [3,9]) (.S 5 8 (.S 8 9 (.L
  [5,8]) (.C 6)) (.C 6)))) (.S 8 9 (.S 3 5 (.L [3,9]) (.S 5 9 (.L [3,9]) (.C 7))) (.S 3 5 (.S 5 8
  (.S 5 9 (.L [5,8]) (.C 4)) (.C 6)) (.C 7)))) (.C 3))) (.S 5 8 (.S 5 9 (.S 3 8 (.L [3,9]) (.S 8 9
  (.L [3,9]) (.S 3 5 (.S 5 7 (.L [5,8]) (.S 7 8 (.L [5,8]) (.C 9))) (.C 9)))) (.S 3 5 (.S 8 9 (.L
  [3,9]) (.C 3)) (.C 8))) (.C 3))) (.C 8))) (.S 7 8 (.S 4 7 (.S 7 9 (.L [4,7]) (.S 5 7 (.S 6 9 (.S
  3 8 (.S 5 8 (.L [3,8]) (.S 3 5 (.L [3,8]) (.S 5 9 (.S 8 9 (.L [5,9]) (.C 6)) (.C 6)))) (.S 5 9
  (.S 5 8 (.L [5,9]) (.S 8 9 (.L [5,9]) (.C 7))) (.C 4))) (.C 8)) (.C 3))) (.S 3 8 (.S 5 8 (.L
  [3,8]) (.S 3 5 (.L [3,8]) (.C 9))) (.C 9))) (.C 9))))

def T3M34_7 : Tree := (.S 3 4 T3M34_8 (.S 6 7 (.S 3 5 (.S 6 8 (.L [3,6]) (.S 3 8 (.L [3,6]) (.S 5
  7 (.S 5 9 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.C 9))) (.C 7)) (.C 9)))) (.S 6 8 (.S 6 9 (.L
  [4,6]) (.C 8)) (.C 9))) (.S 6 8 (.S 6 9 (.S 4 7 (.L [4,6]) (.S 5 8 (.S 5 9 (.S 5 7 (.L [5,9])
  (.S 7 9 (.L [5,9]) (.C 8))) (.C 8)) (.C 9))) (.C 8)) (.C 9))))

def T3M34_6 : Tree := (.S 4 5 T3M34_7 (.S 4 7 (.S 5 7 (.S 6 7 (.S 3 5 (.S 3 8 (.L [3,6]) (.S 6 8
  (.L [3,6]) (.S 3 4 (.S 8 9 (.S 7 9 (.L [3,9]) (.S 5 9 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.C
  9))) (.C 6))) (.C 7)) (.C 7)))) (.S 3 4 (.S 7 8 (.S 7 9 (.L [4,7]) (.C 8)) (.C 9)) (.C 9))) (.S
  3 4 (.S 7 8 (.S 7 9 (.L [4,7]) (.C 8)) (.C 9)) (.C 9))) (.C 3)) (.C 3)))

def T3M34_9 : Tree := (.S 6 7 (.S 6 9 (.S 6 8 (.L [3,6]) (.S 3 8 (.L [3,6]) (.S 5 7 (.S 5 9 (.S 5
  8 (.S 4 7 (.L [5,7]) (.S 4 5 (.L [5,7]) (.C 9))) (.S 7 8 (.S 4 7 (.L [5,7]) (.S 4 5 (.L [5,7])
  (.C 9))) (.C 9))) (.S 4 5 (.S 4 9 (.S 7 9 (.S 8 9 (.L [4,9]) (.C 7)) (.C 4)) (.C 7)) (.C 7)))
  (.S 4 5 (.S 4 7 (.S 5 9 (.S 7 8 (.S 7 9 (.L [4,7]) (.C 4)) (.C 9)) (.C 4)) (.C 9)) (.C 9)))))
  (.S 8 9 (.S 7 8 (.S 3 8 (.L [3,8]) (.S 4 9 (.S 4 5 (.S 6 8 (.L [4,6]) (.S 4 7 (.L [4,7]) (.S 7 9
  (.L [4,9]) (.S 5 7 (.S 5 9 (.L [5,7]) (.C 4)) (.C 9))))) (.S 5 9 (.S 4 7 (.L [4,9]) (.S 7 9 (.L
  [4,9]) (.C 8))) (.C 7))) (.S 4 5 (.S 5 8 (.S 6 8 (.L [5,8]) (.C 7)) (.C 7)) (.C 7)))) (.S 5 8
  (.S 5 7 (.S 4 5 (.S 6 8 (.L [5,8]) (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.S 3 8 (.S 4 7 (.S 4 9
  (.L [4,9]) (.C 8)) (.C 3)) (.C 4))))) (.S 4 7 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 6))) (.S
  4 9 (.S 5 9 (.S 7 9 (.L [4,9]) (.C 8)) (.C 8)) (.C 8)))) (.S 3 8 (.S 4 9 (.S 4 5 (.S 6 8 (.L
  [4,6]) (.S 4 7 (.L [4,9]) (.S 7 9 (.L [4,9]) (.C 6)))) (.S 5 9 (.S 4 7 (.L [4,9]) (.S 7 9 (.L
  [4,9]) (.C 8))) (.C 6))) (.C 3)) (.C 4))) (.C 4))) (.S 4 5 (.S 6 8 (.S 4 9 (.L [4,6]) (.S 5 8
  (.S 5 9 (.S 5 7 (.L [5,7]) (.S 7 8 (.L [5,8]) (.C 3))) (.C 7)) (.C 7))) (.C 7)) (.C 7)))) (.S 7
  8 (.S 8 9 (.S 3 8 (.L [3,8]) (.S 4 7 (.S 4 5 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.S 6 9 (.S 6
  8 (.L [4,6]) (.S 5 7 (.S 5 9 (.L [5,9]) (.C 7)) (.C 4))) (.C 8)))) (.S 5 7 (.S 4 9 (.L [4,7])
  (.S 7 9 (.L [4,7]) (.C 8))) (.C 9))) (.S 4 5 (.S 5 8 (.S 6 8 (.L [5,8]) (.C 9)) (.C 9)) (.C
  9)))) (.S 5 8 (.S 5 9 (.S 6 8 (.S 4 5 (.L [5,8]) (.S 6 9 (.S 4 9 (.S 5 7 (.L [5,9]) (.S 7 9 (.L
  [5,9]) (.C 6))) (.S 4 7 (.S 5 7 (.S 7 9 (.L [4,7]) (.C 8)) (.C 8)) (.C 8))) (.C 7))) (.S 6 9 (.S
  4 9 (.S 5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.S 3 8 (.S 4 5 (.S 4 7 (.L [4,7]) (.C 8)) (.C 6)) (.C
  4)))) (.S 4 5 (.S 7 9 (.L [5,9]) (.S 5 7 (.L [5,9]) (.C 3))) (.S 3 8 (.S 4 7 (.S 5 7 (.S 7 9 (.L
  [4,7]) (.C 8)) (.C 8)) (.C 8)) (.C 7)))) (.C 7))) (.S 3 8 (.S 4 7 (.S 4 5 (.S 4 9 (.L [4,7]) (.S
  7 9 (.L [4,7]) (.C 6))) (.S 5 7 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.C 6))) (.C 3))
  (.C 4))) (.C 4))) (.S 4 5 (.S 6 8 (.S 4 7 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.S 5 7 (.S 5 8
  (.S 5 9 (.L [5,8]) (.S 8 9 (.L [5,8]) (.C 7))) (.C 4)) (.C 3)))) (.S 5 7 (.S 5 8 (.S 5 9 (.L
  [5,8]) (.S 8 9 (.L [5,8]) (.C 3))) (.C 9)) (.C 9))) (.C 9)) (.C 9))))

def T3M34_11 : Tree := (.S 5 7 (.S 4 7 (.L [2,7]) (.S 3 4 (.S 7 9 (.L [3,7]) (.S 6 9 (.S 5 6 (.L
  [3,6]) (.S 3 5 (.L [3,6]) (.S 4 5 (.S 5 9 (.S 6 7 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.C 6)))
  (.C 8)) (.C 8)) (.C 8)))) (.S 5 9 (.S 5 6 (.S 5 8 (.L [1,5]) (.S 4 5 (.S 6 8 (.L [5,6]) (.S 7 8
  (.L [5,7]) (.S 3 5 (.S 8 9 (.L [3,8]) (.C 7)) (.C 7)))) (.S 3 5 (.S 8 9 (.L [3,8]) (.C 7)) (.C
  7)))) (.S 4 5 (.S 6 7 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.S 3 5 (.S 8 9 (.L [3,8]) (.C 6))
  (.C 6)))) (.C 8)) (.C 8))) (.C 8)))) (.S 4 8 (.S 5 8 (.L [2,8]) (.S 8 9 (.S 3 5 (.L [3,8]) (.S 4
  5 (.S 6 8 (.S 7 8 (.L [4,8]) (.C 6)) (.C 7)) (.C 7))) (.S 4 5 (.S 6 8 (.S 7 8 (.S 4 9 (.L [4,8])
  (.S 5 6 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 7))) (.C 7))) (.C 6)) (.C 7)) (.C 7)))) (.C
  5)))) (.S 4 8 (.S 5 8 (.L [2,8]) (.S 3 5 (.S 8 9 (.L [3,8]) (.S 3 4 (.S 6 9 (.L [3,6]) (.S 7 9
  (.L [3,7]) (.S 4 5 (.S 4 9 (.S 5 6 (.S 6 7 (.S 4 7 (.L [4,7]) (.S 5 9 (.S 6 8 (.L [5,6]) (.C 7))
  (.C 8))) (.C 8)) (.C 4)) (.C 6)) (.C 8)))) (.S 4 5 (.S 6 8 (.S 4 9 (.S 4 7 (.L [4,8]) (.S 7 8
  (.L [4,8]) (.C 6))) (.S 4 7 (.S 7 9 (.L [3,7]) (.C 6)) (.C 6))) (.C 7)) (.C 7)))) (.S 5 6 (.S 6
  9 (.S 3 4 (.L [3,6]) (.S 4 5 (.S 6 7 (.S 6 8 (.L [5,6]) (.C 7)) (.C 8)) (.C 8))) (.S 4 5 (.S 6 7
  (.S 6 8 (.S 5 9 (.L [5,6]) (.S 4 7 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.C 8))) (.C
  7)) (.C 8)) (.C 8))) (.C 4)))) (.S 4 5 (.S 3 4 (.S 3 5 (.S 6 9 (.L [3,6]) (.S 7 9 (.L [3,7]) (.S
  8 9 (.L [3,8]) (.S 4 7 (.S 5 9 (.S 6 7 (.S 7 8 (.S 4 9 (.L [4,7]) (.S 5 6 (.S 5 8 (.L [5,6]) (.C
  6)) (.C 8))) (.C 6)) (.C 8)) (.C 7)) (.C 5))))) (.S 5 6 (.S 6 9 (.L [3,6]) (.S 6 7 (.S 5 9 (.S 5
  8 (.L [5,6]) (.S 6 8 (.L [5,6]) (.C 7))) (.S 4 7 (.S 5 8 (.S 8 9 (.L [3,8]) (.C 7)) (.C 7)) (.C
  8))) (.C 8))) (.S 5 8 (.S 8 9 (.L [3,8]) (.S 5 9 (.S 6 8 (.S 7 8 (.L [5,8]) (.C 6)) (.C 7)) (.C
  7))) (.C 4)))) (.S 4 7 (.S 7 9 (.S 3 5 (.L [3,7]) (.S 6 7 (.S 7 8 (.L [4,7]) (.C 6)) (.C 8)))
  (.S 6 7 (.S 7 8 (.S 4 9 (.L [4,7]) (.S 5 6 (.S 5 8 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C
  8))) (.C 6)) (.C 8))) (.C 6)) (.C 8))) (.C 5))) (.S 4 9 (.S 5 9 (.S 3 4 (.S 3 5 (.S 7 9 (.L
  [3,7]) (.S 6 9 (.L [3,6]) (.C 8))) (.S 6 9 (.S 5 6 (.L [3,6]) (.S 5 8 (.S 8 9 (.L [3,8]) (.C 7))
  (.C 4))) (.C 8))) (.S 3 5 (.S 4 7 (.S 7 9 (.L [3,7]) (.C 8)) (.C 5)) (.C 8))) (.C 3)) (.C 3)))))

def T3M34_10 : Tree := (.S 3 9 (.L [1,3]) T3M34_11)

def T3M34_13 : Tree := (.S 3 5 (.S 6 8 (.S 6 9 (.L [3,6]) (.S 7 9 (.S 7 8 (.L [3,7]) (.S 4 7 (.S 5
  6 (.S 4 8 (.S 4 5 (.S 6 7 (.L [4,7]) (.S 4 9 (.L [4,8]) (.S 8 9 (.L [4,8]) (.S 5 8 (.S 5 9 (.L
  [5,9]) (.C 7)) (.C 3))))) (.S 5 8 (.S 4 9 (.L [4,8]) (.S 8 9 (.L [4,8]) (.C 6))) (.S 4 9 (.S 5 9
  (.S 8 9 (.L [5,9]) (.C 7)) (.C 7)) (.C 7)))) (.S 5 9 (.S 4 5 (.S 6 7 (.L [5,6]) (.S 5 8 (.L
  [5,9]) (.S 8 9 (.L [5,9]) (.C 6)))) (.S 4 9 (.S 5 8 (.L [5,9]) (.S 8 9 (.L [5,9]) (.C 7))) (.C
  6))) (.C 3))) (.C 4)) (.C 5))) (.S 4 5 (.S 6 7 (.S 5 6 (.S 5 9 (.L [5,6]) (.S 4 7 (.S 4 9 (.S 4
  8 (.L [4,7]) (.S 7 8 (.L [4,7]) (.C 3))) (.C 8)) (.C 8))) (.S 4 7 (.S 4 9 (.S 7 8 (.L [4,7]) (.C
  4)) (.C 8)) (.C 8))) (.C 8)) (.C 8)))) (.S 7 8 (.S 7 9 (.L [3,7]) (.S 4 7 (.S 5 6 (.S 6 9 (.S 4
  9 (.S 4 5 (.S 6 7 (.L [4,7]) (.S 4 8 (.L [4,9]) (.S 8 9 (.L [4,9]) (.S 5 8 (.S 5 9 (.L [5,8])
  (.C 3)) (.C 7))))) (.S 5 9 (.S 4 8 (.L [4,9]) (.S 8 9 (.L [4,9]) (.C 6))) (.S 4 8 (.S 5 8 (.S 8
  9 (.L [5,8]) (.C 7)) (.C 7)) (.C 7)))) (.S 5 8 (.S 4 5 (.S 6 7 (.L [5,6]) (.S 5 9 (.L [5,8]) (.S
  8 9 (.L [5,8]) (.C 6)))) (.S 4 8 (.S 5 9 (.L [5,8]) (.S 8 9 (.L [5,8]) (.C 7))) (.C 6))) (.C
  3))) (.S 4 5 (.S 6 7 (.S 4 9 (.L [4,7]) (.S 5 8 (.S 5 9 (.L [5,6]) (.C 8)) (.C 3))) (.C 8)) (.C
  8))) (.C 4)) (.C 5))) (.S 4 5 (.S 6 7 (.S 4 7 (.S 4 8 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.S
  5 6 (.S 5 8 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 8))) (.C 3)) (.C 4)))) (.S 5 6 (.S 5 8 (.S
  5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 3))) (.C 9)) (.C 9))) (.S 4 9 (.S 5 6 (.S 5 8 (.S 6 9 (.L
  [5,6]) (.C 5)) (.C 9)) (.C 9)) (.C 5))) (.C 9)) (.C 9)))) (.S 5 6 (.S 6 8 (.S 6 9 (.L [3,6]) (.S
  4 5 (.S 6 7 (.S 5 9 (.L [5,6]) (.S 4 7 (.S 4 8 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 8)))
  (.C 7)) (.C 8))) (.C 8)) (.C 8))) (.S 4 5 (.S 6 7 (.S 5 8 (.S 6 9 (.L [5,6]) (.S 5 9 (.L [5,6])
  (.C 7))) (.S 4 7 (.S 4 9 (.S 4 8 (.L [4,7]) (.S 7 8 (.L [4,7]) (.C 9))) (.C 7)) (.C 9))) (.C 9))
  (.C 9))) (.C 4)))

def T3M34_12 : Tree := (.S 3 4 T3M34_13 (.S 4 7 (.S 3 5 (.S 7 8 (.S 7 9 (.L [3,7]) (.S 4 5 (.S 6 7
  (.S 4 9 (.L [4,7]) (.S 5 6 (.S 5 8 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 8))) (.C 6)) (.C
  8))) (.C 8)) (.C 8))) (.S 4 5 (.S 6 7 (.S 4 8 (.S 7 9 (.L [4,7]) (.S 4 9 (.L [4,7]) (.C 6))) (.S
  5 6 (.S 5 9 (.S 5 8 (.L [5,6]) (.S 6 8 (.L [5,6]) (.C 9))) (.C 6)) (.C 9))) (.C 9)) (.C 9))) (.S
  4 5 (.S 5 6 (.S 6 7 (.S 4 8 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.C 6))) (.S 7 8 (.S 7 9 (.L
  [4,7]) (.S 4 9 (.L [4,7]) (.C 6))) (.C 6))) (.C 9)) (.C 7)) (.C 9))) (.C 5)))

def T3M34_14 : Tree := (.S 4 9 (.S 3 9 (.L [2,9]) (.S 5 6 (.S 5 7 (.L [1,5]) (.S 6 7 (.S 4 5 (.L
  [5,6]) (.S 6 8 (.S 6 9 (.L [3,6]) (.S 3 5 (.S 7 9 (.L [5,9]) (.C 8)) (.C 8))) (.S 3 5 (.S 7 9
  (.L [5,9]) (.S 4 7 (.S 4 8 (.S 6 9 (.L [4,9]) (.C 8)) (.C 9)) (.C 5))) (.C 9)))) (.S 3 5 (.S 7 9
  (.L [5,9]) (.S 4 7 (.S 6 9 (.S 4 8 (.L [4,9]) (.S 8 9 (.L [4,9]) (.C 5))) (.C 8)) (.C 8))) (.S 4
  8 (.S 6 8 (.S 4 7 (.L [4,8]) (.S 7 8 (.L [4,8]) (.C 9))) (.C 9)) (.C 9))))) (.S 3 5 (.S 6 9 (.S
  5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.S 6 8 (.S 6 7 (.L [3,6]) (.S 4 7 (.S 4 8 (.L [4,8]) (.S 8 9
  (.L [4,9]) (.C 5))) (.C 8))) (.C 4)))) (.S 6 7 (.S 6 8 (.S 4 8 (.S 4 7 (.L [4,8]) (.S 5 7 (.L
  [5,8]) (.C 8))) (.S 4 5 (.S 7 8 (.L [5,8]) (.C 5)) (.C 7))) (.C 7)) (.C 8))) (.C 4)))) (.S 5 6
  (.S 5 7 (.L [1,5]) (.S 6 7 (.S 4 5 (.L [5,6]) (.S 4 8 (.S 6 8 (.S 3 9 (.L [3,6]) (.S 6 9 (.L
  [3,6]) (.C 8))) (.S 3 5 (.S 7 8 (.L [5,8]) (.C 9)) (.C 9))) (.C 3))) (.S 7 9 (.S 8 9 (.S 3 9 (.L
  [3,9]) (.S 3 5 (.S 4 5 (.L [5,9]) (.C 8)) (.C 8))) (.C 5)) (.C 8)))) (.S 6 7 (.S 6 8 (.S 3 5 (.S
  3 9 (.L [3,6]) (.S 6 9 (.L [3,6]) (.S 5 7 (.S 4 7 (.L [5,7]) (.S 4 5 (.L [5,7]) (.C 8))) (.S 4 5
  (.S 7 8 (.L [5,8]) (.C 4)) (.C 8))))) (.S 3 9 (.S 7 9 (.S 8 9 (.L [3,9]) (.S 4 5 (.S 6 9 (.L
  [5,9]) (.C 7)) (.C 7))) (.S 4 5 (.S 5 7 (.S 6 9 (.L [5,9]) (.C 8)) (.C 8)) (.C 8))) (.C 4))) (.S
  7 9 (.S 3 9 (.S 8 9 (.L [3,9]) (.S 4 5 (.S 6 9 (.L [5,9]) (.C 7)) (.C 7))) (.S 3 5 (.S 4 5 (.S 6
  9 (.L [5,9]) (.C 7)) (.C 7)) (.C 7))) (.C 5))) (.S 6 8 (.S 8 9 (.S 4 8 (.S 4 7 (.L [4,8]) (.S 7
  8 (.L [4,8]) (.S 3 5 (.S 5 7 (.L [5,8]) (.C 9)) (.C 9)))) (.S 3 5 (.S 3 9 (.S 7 9 (.L [3,9]) (.C
  5)) (.C 5)) (.C 9))) (.C 5)) (.C 9)))))

def T3M34_16 : Tree := (.S 6 7 (.S 6 8 (.S 6 9 (.L [3,6]) (.S 3 9 (.L [3,6]) (.S 4 7 (.S 4 8 (.S 8
  9 (.L [4,8]) (.S 4 9 (.L [4,8]) (.C 7))) (.S 4 5 (.S 7 8 (.S 8 9 (.L [5,8]) (.C 7)) (.C 5)) (.C
  7))) (.S 4 5 (.S 4 8 (.S 5 7 (.S 7 9 (.L [5,7]) (.C 8)) (.C 8)) (.C 5)) (.C 8))))) (.S 8 9 (.S 7
  9 (.S 3 9 (.L [3,9]) (.S 4 5 (.S 5 7 (.L [5,7]) (.S 5 6 (.S 6 9 (.L [5,6]) (.S 7 8 (.L [5,8])
  (.S 4 7 (.S 4 8 (.L [4,7]) (.C 5)) (.C 8)))) (.C 4))) (.S 4 8 (.S 5 6 (.S 5 7 (.L [5,8]) (.S 7 8
  (.L [5,8]) (.C 9))) (.C 7)) (.C 7)))) (.S 4 9 (.S 5 6 (.S 4 5 (.S 6 9 (.L [5,6]) (.S 5 7 (.L
  [5,8]) (.S 7 8 (.L [5,8]) (.S 4 7 (.S 4 8 (.L [4,7]) (.C 3)) (.C 6))))) (.S 4 8 (.S 5 7 (.L
  [5,8]) (.S 7 8 (.L [5,8]) (.C 9))) (.S 3 9 (.S 4 7 (.S 5 7 (.S 7 8 (.L [4,7]) (.C 6)) (.C 9))
  (.C 6)) (.C 7)))) (.C 4)) (.C 5))) (.S 4 5 (.S 6 9 (.S 5 6 (.L [5,6]) (.S 4 8 (.S 4 9 (.S 7 9
  (.L [4,9]) (.C 4)) (.C 7)) (.C 7))) (.C 7)) (.C 7)))) (.S 5 6 (.S 7 9 (.S 8 9 (.S 3 9 (.L [3,9])
  (.S 5 7 (.S 4 5 (.L [5,7]) (.S 4 7 (.L [5,7]) (.C 8))) (.S 4 5 (.S 7 8 (.L [5,8]) (.S 4 7 (.S 4
  8 (.S 6 8 (.L [4,8]) (.C 9)) (.C 9)) (.C 9))) (.C 8)))) (.S 4 9 (.S 5 7 (.S 4 5 (.L [5,7]) (.S 4
  7 (.L [5,7]) (.S 3 9 (.S 4 8 (.S 6 8 (.S 7 8 (.L [4,8]) (.C 6)) (.C 7)) (.C 6)) (.C 8)))) (.S 4
  8 (.S 6 8 (.S 4 7 (.L [4,8]) (.S 7 8 (.L [4,8]) (.C 9))) (.S 4 5 (.S 6 9 (.L [4,9]) (.C 7)) (.C
  7))) (.C 3))) (.C 5))) (.S 4 5 (.S 6 9 (.S 5 7 (.L [5,6]) (.S 4 7 (.S 4 9 (.S 4 8 (.L [4,9]) (.S
  8 9 (.L [4,9]) (.C 3))) (.C 8)) (.C 8))) (.C 8)) (.C 8))) (.S 6 8 (.S 8 9 (.S 4 5 (.S 5 7 (.L
  [5,8]) (.S 7 8 (.L [5,8]) (.S 3 9 (.S 7 9 (.L [3,9]) (.C 4)) (.C 4)))) (.S 3 9 (.S 7 9 (.L
  [3,9]) (.C 8)) (.C 8))) (.C 4)) (.C 9))))

def T3M34_15 : Tree := (.S 3 5 T3M34_16 (.S 5 6 (.S 6 9 (.S 4 5 (.S 6 7 (.L [5,6]) (.S 5 7 (.L
  [5,6]) (.S 4 8 (.S 4 9 (.S 4 7 (.L [4,9]) (.S 7 9 (.L [4,9]) (.C 8))) (.C 8)) (.C 9)))) (.S 6 7
  (.S 6 8 (.L [3,6]) (.C 7)) (.C 8))) (.S 6 7 (.S 6 8 (.S 3 9 (.L [3,6]) (.S 4 7 (.S 4 8 (.S 4 9
  (.L [4,8]) (.S 8 9 (.L [4,8]) (.C 7))) (.C 7)) (.C 8))) (.C 7)) (.C 8))) (.C 4)))

def T3M34_17 : Tree := (.S 3 4 (.S 4 5 (.S 6 7 (.S 6 8 (.S 3 5 (.L [3,6]) (.S 5 6 (.L [3,6]) (.S 5
  9 (.S 7 9 (.S 8 9 (.L [3,9]) (.S 3 8 (.L [3,9]) (.C 7))) (.S 5 7 (.S 6 9 (.S 8 9 (.L [5,9]) (.C
  6)) (.C 8)) (.C 8))) (.C 4)))) (.S 3 8 (.S 3 5 (.L [3,6]) (.S 5 6 (.L [3,6]) (.S 4 7 (.S 5 9 (.S
  7 9 (.L [3,9]) (.S 5 7 (.S 6 9 (.S 8 9 (.L [5,9]) (.C 6)) (.C 8)) (.C 8))) (.C 4)) (.C 9)))) (.S
  7 9 (.S 8 9 (.S 5 9 (.L [3,9]) (.S 3 5 (.L [3,9]) (.C 7))) (.C 7)) (.C 5)))) (.S 5 7 (.S 6 8 (.S
  5 6 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.S 3 5 (.S 7 9 (.S 7 8 (.L [5,7]) (.S 8 9 (.L [3,9])
  (.S 3 8 (.L [3,9]) (.C 5)))) (.C 8)) (.C 8)))) (.S 4 8 (.S 8 9 (.S 7 8 (.L [4,8]) (.S 4 7 (.L
  [4,8]) (.C 9))) (.S 3 8 (.S 4 7 (.S 7 9 (.S 3 5 (.L [3,9]) (.S 5 9 (.L [3,9]) (.C 8))) (.S 3 5
  (.S 7 8 (.L [3,8]) (.C 6)) (.C 6))) (.C 3)) (.C 5))) (.S 3 5 (.S 3 8 (.S 7 8 (.L [3,8]) (.C 9))
  (.C 9)) (.C 9)))) (.S 3 5 (.S 7 8 (.S 3 8 (.L [3,8]) (.S 5 6 (.S 7 9 (.L [5,7]) (.C 5)) (.C 9)))
  (.C 9)) (.C 9))) (.S 7 9 (.S 8 9 (.S 5 9 (.L [3,9]) (.S 3 5 (.L [3,9]) (.C 8))) (.C 3)) (.C
  8)))) (.S 4 7 (.S 5 7 (.S 7 8 (.S 3 5 (.S 3 8 (.L [3,8]) (.S 6 7 (.S 7 9 (.L [4,7]) (.S 5 9 (.L
  [5,7]) (.C 6))) (.S 5 6 (.S 7 9 (.L [5,7]) (.S 5 9 (.L [5,7]) (.C 8))) (.C 9)))) (.S 6 7 (.S 7 9
  (.L [4,7]) (.C 6)) (.C 9))) (.S 6 7 (.S 7 9 (.S 4 8 (.L [4,7]) (.S 3 8 (.S 5 6 (.L [3,6]) (.S 3
  5 (.L [3,6]) (.C 9))) (.S 6 8 (.S 5 6 (.L [3,6]) (.S 3 5 (.L [3,6]) (.C 9))) (.C 9)))) (.C 6))
  (.C 9))) (.C 3)) (.C 3))) (.S 3 8 (.S 4 8 (.S 7 8 (.S 3 5 (.L [3,8]) (.S 4 5 (.S 6 8 (.S 8 9 (.L
  [4,8]) (.C 6)) (.C 9)) (.C 9))) (.S 4 5 (.S 6 8 (.S 8 9 (.S 4 7 (.L [4,8]) (.S 5 6 (.S 5 9 (.S 5
  7 (.L [5,6]) (.S 6 7 (.L [5,6]) (.C 9))) (.C 6)) (.C 9))) (.C 6)) (.C 9)) (.C 9))) (.C 5)) (.C
  5)))

def T3M34_18 : Tree := (.S 3 8 (.S 5 8 (.L [2,8]) (.S 3 5 (.S 3 4 (.S 7 9 (.S 4 6 (.L [4,7]) (.S 6
  7 (.L [4,7]) (.S 5 6 (.S 7 8 (.L [5,7]) (.S 4 5 (.S 6 8 (.S 8 9 (.L [4,8]) (.S 6 9 (.L [5,6])
  (.S 5 9 (.L [5,6]) (.C 4)))) (.C 9)) (.C 9))) (.S 6 8 (.S 6 9 (.S 3 9 (.L [3,9]) (.S 4 5 (.S 8 9
  (.L [4,8]) (.C 7)) (.C 8))) (.C 8)) (.C 9))))) (.S 5 9 (.S 7 8 (.S 5 6 (.L [5,7]) (.S 6 7 (.L
  [5,7]) (.S 4 5 (.S 6 9 (.S 8 9 (.L [5,9]) (.S 4 6 (.L [4,6]) (.S 3 9 (.S 6 8 (.L [3,8]) (.C 9))
  (.C 7)))) (.C 8)) (.C 8)))) (.S 4 5 (.S 8 9 (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.S 5 6 (.L
  [5,9]) (.S 6 9 (.L [5,9]) (.C 7))))) (.C 6)) (.C 6))) (.S 6 8 (.S 6 9 (.S 4 5 (.S 5 6 (.L [5,6])
  (.S 4 6 (.L [4,6]) (.C 8))) (.S 4 6 (.S 5 6 (.L [4,6]) (.C 8)) (.C 8))) (.C 8)) (.C 4)))) (.S 8
  9 (.S 4 5 (.S 6 8 (.L [4,8]) (.S 4 6 (.L [4,8]) (.S 5 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9])
  (.C 7))) (.C 7)))) (.S 6 8 (.S 7 8 (.L [3,8]) (.C 6)) (.C 7))) (.S 6 8 (.S 7 8 (.S 3 9 (.L
  [3,8]) (.S 5 6 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 6))) (.C 7))) (.C 6)) (.C 7)))) (.S 3 9
  (.S 5 9 (.S 8 9 (.S 4 5 (.S 6 9 (.L [5,9]) (.S 5 6 (.L [5,9]) (.S 4 6 (.L [4,8]) (.S 6 8 (.L
  [4,8]) (.C 7))))) (.S 3 4 (.S 6 9 (.S 7 9 (.L [3,9]) (.C 6)) (.C 7)) (.C 7))) (.S 3 4 (.S 6 9
  (.S 7 9 (.L [3,9]) (.C 6)) (.C 7)) (.C 7))) (.C 4)) (.C 4)))) (.S 3 4 (.S 7 9 (.S 4 6 (.L [4,7])
  (.S 6 7 (.L [4,7]) (.S 8 9 (.S 6 8 (.S 5 8 (.L [4,8]) (.S 4 5 (.L [4,8]) (.S 3 5 (.S 3 9 (.S 6 9
  (.L [3,9]) (.C 7)) (.C 7)) (.C 9)))) (.S 3 9 (.S 5 6 (.S 6 9 (.S 3 5 (.L [3,9]) (.S 5 9 (.L
  [3,9]) (.C 8))) (.C 5)) (.C 9)) (.C 5))) (.C 5)))) (.S 5 9 (.S 4 6 (.S 6 9 (.S 5 6 (.L [4,6])
  (.S 4 5 (.L [4,6]) (.S 3 5 (.S 6 7 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.C 6))) (.C 8)) (.C
  8)))) (.S 8 9 (.S 5 8 (.L [4,8]) (.S 4 5 (.L [4,8]) (.S 3 5 (.S 5 6 (.S 6 8 (.L [5,6]) (.C 7))
  (.C 7)) (.C 7)))) (.C 5))) (.S 6 8 (.S 8 9 (.S 5 8 (.L [4,8]) (.S 4 5 (.L [4,8]) (.S 3 5 (.S 3 9
  (.S 6 9 (.S 7 8 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.C 9))) (.C 6)) (.C 7)) (.C 7)) (.C 6))))
  (.C 5)) (.C 5))) (.S 3 5 (.S 6 9 (.S 8 9 (.S 4 6 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6]) (.C 8)))
  (.S 4 5 (.S 6 8 (.L [4,8]) (.C 5)) (.C 8))) (.C 6)) (.C 8)) (.C 4)))) (.C 5)))

def T3M34_19 : Tree := (.S 4 9 (.S 3 9 (.L [2,9]) (.S 5 8 (.S 5 6 (.L [1,5]) (.S 3 5 (.S 6 7 (.L
  [5,7]) (.S 6 9 (.L [5,9]) (.S 4 6 (.S 7 8 (.L [4,7]) (.S 8 9 (.L [4,9]) (.S 4 5 (.S 6 8 (.L
  [4,6]) (.C 9)) (.C 9)))) (.C 8)))) (.S 3 8 (.S 7 8 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.S 6 8
  (.S 8 9 (.L [3,8]) (.C 5)) (.C 9)))) (.S 4 5 (.S 6 8 (.L [5,8]) (.C 9)) (.C 9))) (.C 4)))) (.S 3
  5 (.S 7 8 (.S 4 6 (.L [4,7]) (.S 5 6 (.L [5,7]) (.S 6 7 (.L [4,7]) (.S 3 8 (.S 6 8 (.S 8 9 (.L
  [3,8]) (.C 7)) (.C 9)) (.C 9))))) (.S 6 8 (.S 8 9 (.S 4 6 (.L [4,9]) (.S 5 6 (.L [5,9]) (.C 9)))
  (.C 6)) (.C 9))) (.C 4)))) (.S 5 6 (.S 5 8 (.L [1,5]) (.S 7 8 (.S 3 5 (.L [5,7]) (.S 3 9 (.S 7 9
  (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.C 9))) (.S 4 5 (.S 8 9 (.L [5,9]) (.C 6)) (.C 6))) (.C
  4))) (.S 6 8 (.S 6 9 (.S 4 6 (.L [4,6]) (.S 3 5 (.S 4 5 (.L [5,6]) (.C 9)) (.C 9))) (.C 5)) (.C
  9)))) (.S 6 8 (.S 6 9 (.S 4 5 (.S 4 6 (.L [4,6]) (.S 5 8 (.S 3 8 (.L [5,8]) (.S 3 5 (.L [5,8])
  (.S 3 9 (.L [5,9]) (.C 7)))) (.S 7 8 (.S 6 7 (.S 3 5 (.L [5,7]) (.S 7 9 (.L [4,7]) (.S 3 8 (.S 3
  9 (.S 8 9 (.L [5,9]) (.C 6)) (.C 8)) (.C 5)))) (.S 3 5 (.S 8 9 (.L [5,9]) (.S 3 8 (.S 3 9 (.L
  [3,8]) (.C 7)) (.C 9))) (.C 9))) (.C 9)))) (.S 7 8 (.S 7 9 (.S 6 7 (.L [4,7]) (.S 4 6 (.L [4,7])
  (.S 3 8 (.S 3 9 (.L [3,9]) (.C 8)) (.C 9)))) (.S 3 5 (.S 6 7 (.L [5,7]) (.C 8)) (.C 8))) (.S 3 5
  (.S 5 8 (.S 6 7 (.L [5,7]) (.C 9)) (.C 9)) (.C 9)))) (.S 7 8 (.S 7 9 (.S 6 7 (.L [4,7]) (.S 4 6
  (.L [4,7]) (.C 8))) (.S 3 5 (.S 6 7 (.L [5,7]) (.C 8)) (.C 8))) (.C 5))) (.S 6 9 (.S 7 9 (.S 7 8
  (.S 6 7 (.L [4,7]) (.S 4 6 (.L [4,7]) (.C 9))) (.S 3 5 (.S 3 9 (.S 3 8 (.L [3,9]) (.S 8 9 (.L
  [3,9]) (.C 5))) (.C 5)) (.C 9))) (.C 5)) (.C 7)))))

def T3M34_20 : Tree := (.S 3 5 (.S 6 8 (.S 6 9 (.S 4 5 (.S 4 6 (.L [4,6]) (.S 5 6 (.L [5,6]) (.S 8
  9 (.S 4 9 (.L [4,9]) (.S 5 8 (.L [5,8]) (.S 7 8 (.S 3 8 (.L [3,8]) (.S 3 9 (.S 7 9 (.L [3,9])
  (.C 8)) (.C 7))) (.C 9)))) (.S 3 8 (.S 3 9 (.S 7 8 (.L [3,8]) (.S 7 9 (.L [3,9]) (.C 6))) (.C
  7)) (.C 7))))) (.S 4 6 (.S 5 6 (.L [4,6]) (.S 7 8 (.S 7 9 (.L [4,7]) (.S 4 9 (.L [4,7]) (.C 8)))
  (.S 5 8 (.S 6 7 (.S 7 9 (.L [5,7]) (.C 6)) (.C 9)) (.C 9)))) (.S 7 9 (.S 3 9 (.S 3 8 (.L [3,9])
  (.S 8 9 (.L [3,9]) (.C 7))) (.S 3 8 (.S 8 9 (.S 7 8 (.L [3,8]) (.S 4 9 (.S 5 8 (.S 5 6 (.L
  [5,7]) (.S 6 7 (.L [5,7]) (.C 9))) (.C 9)) (.C 5))) (.C 7)) (.C 7))) (.S 4 9 (.S 6 7 (.S 7 8 (.L
  [4,7]) (.C 6)) (.C 8)) (.C 8))))) (.S 4 9 (.S 7 8 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.S 5 6
  (.S 7 9 (.L [5,7]) (.C 8)) (.C 8)))) (.S 5 8 (.S 7 9 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.S 4
  5 (.S 4 6 (.L [4,6]) (.C 8)) (.C 9)))) (.S 4 5 (.S 8 9 (.L [5,8]) (.C 6)) (.C 6))) (.C 4))) (.S
  7 8 (.S 7 9 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [4,7]) (.S 4 6 (.L [4,7]) (.C 8)))) (.C 8)) (.C 5))))
  (.S 5 8 (.S 7 9 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.S 4 6 (.S 7 8 (.L [4,7]) (.C 9)) (.C
  9)))) (.S 4 9 (.S 7 8 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.S 4 5 (.S 5 6 (.S 6 9 (.L [5,6])
  (.C 8)) (.C 9)) (.C 8)))) (.S 4 5 (.S 8 9 (.S 5 6 (.L [5,8]) (.S 4 6 (.L [4,9]) (.S 6 9 (.L
  [4,9]) (.C 7)))) (.C 6)) (.C 6))) (.C 5))) (.S 7 8 (.S 7 9 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7])
  (.S 5 6 (.L [5,7]) (.C 9)))) (.C 4)) (.C 9)))) (.S 3 8 (.S 5 8 (.S 8 9 (.S 4 5 (.S 6 8 (.L
  [5,8]) (.S 5 6 (.L [5,8]) (.S 4 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 7))) (.C 7)))) (.S 6
  8 (.S 7 8 (.L [3,8]) (.C 6)) (.C 7))) (.S 6 8 (.S 7 8 (.S 3 9 (.L [3,8]) (.S 4 6 (.S 4 9 (.L
  [4,7]) (.S 7 9 (.L [4,7]) (.C 6))) (.C 7))) (.C 6)) (.C 7))) (.C 4)) (.C 4)))

def T3M34_22 : Tree := (.S 6 7 (.S 7 9 (.S 4 5 (.L [4,7]) (.S 7 8 (.S 3 7 (.L [3,7]) (.S 5 8 (.S 5
  6 (.S 8 9 (.L [5,8]) (.S 5 9 (.L [5,8]) (.C 6))) (.S 3 9 (.S 6 9 (.S 8 9 (.L [3,9]) (.S 5 9 (.S
  6 8 (.L [5,8]) (.C 7)) (.C 7))) (.C 8)) (.C 8))) (.S 3 9 (.S 4 6 (.S 5 6 (.S 6 9 (.L [4,6]) (.S
  5 9 (.S 6 8 (.L [5,6]) (.C 7)) (.C 8))) (.C 3)) (.C 9)) (.C 6)))) (.S 8 9 (.S 5 8 (.S 4 6 (.L
  [4,8]) (.S 6 8 (.L [4,8]) (.C 9))) (.S 3 9 (.S 6 9 (.L [3,9]) (.S 4 6 (.S 5 6 (.S 5 9 (.S 6 8
  (.L [5,6]) (.C 7)) (.C 7)) (.C 7)) (.C 9))) (.C 6))) (.C 6)))) (.S 7 8 (.S 3 7 (.S 3 9 (.L
  [3,7]) (.S 5 6 (.S 5 8 (.S 8 9 (.L [5,8]) (.S 5 9 (.L [5,8]) (.C 6))) (.S 4 5 (.S 6 8 (.S 8 9
  (.L [4,8]) (.C 6)) (.C 4)) (.C 6))) (.S 4 5 (.S 4 6 (.S 6 9 (.L [4,6]) (.C 8)) (.C 8)) (.C 8))))
  (.S 4 6 (.S 6 9 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6]) (.C 8))) (.S 5 6 (.S 5 9 (.S 5 8 (.L
  [5,6]) (.S 6 8 (.L [5,6]) (.S 3 9 (.S 4 5 (.S 8 9 (.L [4,8]) (.C 7)) (.C 7)) (.C 4)))) (.C 8))
  (.C 8))) (.S 4 5 (.S 5 6 (.S 6 8 (.S 8 9 (.L [4,8]) (.C 5)) (.C 5)) (.C 8)) (.C 8)))) (.S 8 9
  (.S 4 6 (.S 5 8 (.L [4,8]) (.S 4 5 (.L [4,8]) (.S 3 7 (.S 3 9 (.S 6 9 (.L [3,9]) (.S 5 6 (.S 5 9
  (.S 6 8 (.L [5,6]) (.C 7)) (.C 7)) (.C 7))) (.C 6)) (.C 6)))) (.S 6 8 (.S 4 5 (.L [4,8]) (.S 5 8
  (.L [4,8]) (.C 9))) (.S 3 7 (.S 4 5 (.S 5 8 (.S 5 6 (.S 6 9 (.L [5,6]) (.S 5 9 (.L [5,6]) (.C
  4))) (.S 3 9 (.S 6 9 (.L [3,9]) (.C 7)) (.C 8))) (.C 3)) (.C 9)) (.C 5)))) (.C 6)))) (.S 6 9 (.S
  4 6 (.S 4 5 (.L [4,6]) (.S 5 6 (.L [4,6]) (.S 3 9 (.S 5 8 (.S 8 9 (.L [4,8]) (.S 5 9 (.S 6 8 (.S
  7 8 (.L [5,8]) (.C 6)) (.C 7)) (.C 7))) (.C 3)) (.C 8)))) (.S 8 9 (.S 3 9 (.S 7 9 (.L [3,9]) (.S
  3 7 (.L [3,9]) (.C 8))) (.S 4 5 (.S 6 8 (.L [4,8]) (.S 3 7 (.S 5 6 (.S 5 8 (.S 7 8 (.L [5,8])
  (.C 9)) (.C 9)) (.C 9)) (.C 5))) (.C 8))) (.S 3 7 (.S 5 8 (.S 5 9 (.S 7 8 (.S 5 6 (.L [5,8]) (.S
  6 8 (.L [5,8]) (.C 9))) (.S 4 5 (.S 7 9 (.L [5,9]) (.C 6)) (.C 6))) (.C 4)) (.C 3)) (.C 5))))
  (.S 4 5 (.S 7 9 (.S 4 6 (.L [4,7]) (.S 5 6 (.S 5 9 (.S 5 8 (.L [5,9]) (.S 8 9 (.L [5,9]) (.C
  3))) (.C 8)) (.C 8))) (.C 8)) (.C 8))))

def T3M34_21 : Tree := (.S 3 4 T3M34_22 (.S 3 7 (.S 7 9 (.S 4 5 (.S 6 7 (.L [4,7]) (.S 4 6 (.L
  [4,7]) (.S 5 8 (.S 5 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 8))) (.C 8)) (.C 9)))) (.S 6 7
  (.S 7 8 (.L [3,7]) (.C 6)) (.C 8))) (.S 6 7 (.S 7 8 (.S 3 9 (.L [3,7]) (.S 5 6 (.S 5 8 (.S 5 9
  (.L [5,8]) (.S 8 9 (.L [5,8]) (.C 6))) (.C 6)) (.C 8))) (.C 6)) (.C 8))) (.C 5)))

def T3M34_24 : Tree := (.S 6 7 (.S 7 8 (.S 7 9 (.L [4,7]) (.S 3 7 (.S 3 5 (.L [3,7]) (.S 6 9 (.S 5
  9 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.C 6))) (.S 3 8 (.S 4 6 (.S 6 8 (.L [4,6]) (.S 5 6 (.S
  5 8 (.S 8 9 (.L [5,8]) (.C 7)) (.C 7)) (.C 7))) (.C 8)) (.C 6))) (.C 8))) (.S 6 8 (.S 3 8 (.S 5
  8 (.L [3,8]) (.S 3 5 (.L [3,8]) (.C 6))) (.S 3 5 (.S 4 6 (.S 6 9 (.L [4,6]) (.C 5)) (.C 5)) (.C
  6))) (.C 5)))) (.S 3 7 (.S 3 5 (.S 3 8 (.L [3,7]) (.S 8 9 (.S 6 9 (.L [3,9]) (.S 5 6 (.S 5 9 (.S
  7 9 (.L [5,9]) (.S 5 8 (.L [5,6]) (.S 6 8 (.L [5,6]) (.C 9)))) (.C 4)) (.C 3))) (.S 5 8 (.S 5 9
  (.S 5 6 (.L [5,6]) (.S 4 6 (.S 6 8 (.S 6 9 (.L [4,6]) (.C 3)) (.C 9)) (.C 9))) (.C 6)) (.C 6))))
  (.S 6 8 (.S 3 8 (.S 5 8 (.L [3,8]) (.S 4 6 (.S 6 9 (.L [4,6]) (.S 5 6 (.S 5 9 (.S 7 9 (.S 8 9
  (.L [5,9]) (.C 7)) (.C 8)) (.C 7)) (.C 7))) (.C 9))) (.S 4 6 (.S 6 9 (.L [4,6]) (.S 5 6 (.S 5 9
  (.S 7 9 (.S 5 8 (.L [5,9]) (.S 8 9 (.L [5,9]) (.C 7))) (.C 8)) (.C 7)) (.C 7))) (.C 9))) (.C
  9))) (.S 6 9 (.S 7 9 (.S 3 5 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 4 6 (.S 6 8 (.L [4,6])
  (.C 5)) (.C 5)))) (.S 4 6 (.S 6 8 (.L [4,6]) (.C 9)) (.C 9))) (.C 6)) (.C 5)))) (.S 6 8 (.S 6 9
  (.S 4 6 (.L [4,6]) (.S 5 8 (.S 7 8 (.S 3 8 (.L [3,8]) (.S 3 5 (.S 5 9 (.L [5,8]) (.S 8 9 (.L
  [5,8]) (.C 4))) (.C 9))) (.S 3 7 (.S 3 8 (.L [3,8]) (.C 9)) (.C 9))) (.S 3 5 (.S 3 8 (.S 7 9 (.L
  [3,9]) (.C 3)) (.C 9)) (.C 9)))) (.S 7 9 (.S 7 8 (.S 4 6 (.L [4,7]) (.S 5 6 (.S 5 9 (.S 5 8 (.L
  [5,9]) (.S 8 9 (.L [5,9]) (.C 3))) (.C 8)) (.C 8))) (.S 3 7 (.S 5 6 (.S 3 8 (.S 5 8 (.L [3,8])
  (.S 3 5 (.L [3,8]) (.S 4 6 (.S 5 9 (.S 8 9 (.L [5,9]) (.C 7)) (.C 7)) (.C 9)))) (.S 4 6 (.S 5 9
  (.S 5 8 (.L [5,9]) (.S 8 9 (.L [5,9]) (.C 6))) (.C 4)) (.C 9))) (.C 3)) (.C 5))) (.C 8))) (.S 7
  8 (.S 7 9 (.S 4 6 (.L [4,7]) (.S 5 6 (.S 5 8 (.S 5 9 (.L [5,9]) (.S 3 5 (.S 8 9 (.L [5,8]) (.C
  3)) (.C 8))) (.C 9)) (.C 9))) (.S 3 7 (.S 5 6 (.S 6 9 (.S 3 8 (.S 5 9 (.L [3,9]) (.S 3 5 (.L
  [3,9]) (.S 4 6 (.S 5 8 (.S 8 9 (.L [5,8]) (.C 7)) (.C 7)) (.C 8)))) (.S 8 9 (.S 3 5 (.L [3,9])
  (.S 5 9 (.L [3,9]) (.C 7))) (.S 3 5 (.S 5 8 (.S 5 9 (.L [5,8]) (.C 4)) (.C 7)) (.C 6)))) (.C 8))
  (.C 3)) (.C 5))) (.C 9))))

def T3M34_23 : Tree := (.S 3 4 T3M34_24 (.S 3 7 (.S 6 7 (.S 3 5 (.S 7 8 (.L [3,7]) (.S 3 8 (.L
  [3,7]) (.S 5 6 (.S 5 9 (.S 5 8 (.L [5,6]) (.S 6 8 (.L [5,6]) (.C 9))) (.C 6)) (.C 9)))) (.S 7 8
  (.S 7 9 (.L [4,7]) (.C 8)) (.C 9))) (.S 7 8 (.S 7 9 (.S 4 6 (.L [4,7]) (.S 5 8 (.S 5 9 (.S 5 6
  (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 8))) (.C 8)) (.C 9))) (.C 8)) (.C 9))) (.C 5)))

def T3M34_25 : Tree := (.S 6 8 (.S 7 8 (.S 7 9 (.S 4 5 (.L [4,7]) (.S 3 7 (.L [3,7]) (.S 3 8 (.S 8
  9 (.L [3,8]) (.S 4 9 (.S 5 8 (.S 5 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 7))) (.C 6)) (.C
  6)) (.C 6))) (.S 4 6 (.S 4 9 (.S 5 6 (.L [4,6]) (.C 9)) (.C 6)) (.C 9))))) (.S 8 9 (.S 3 8 (.L
  [3,8]) (.S 4 5 (.S 4 9 (.L [4,7]) (.S 5 8 (.L [5,8]) (.C 6))) (.S 4 9 (.S 5 9 (.S 4 6 (.L [4,9])
  (.S 6 9 (.L [4,9]) (.C 8))) (.C 6)) (.C 6)))) (.S 4 5 (.S 4 9 (.L [4,7]) (.S 5 8 (.S 5 9 (.L
  [5,8]) (.C 6)) (.C 6))) (.C 6)))) (.S 7 9 (.S 3 7 (.S 3 8 (.L [3,7]) (.S 5 9 (.S 5 6 (.S 4 6 (.L
  [5,6]) (.S 4 5 (.L [5,6]) (.C 9))) (.S 4 5 (.S 4 6 (.S 6 9 (.L [4,6]) (.C 4)) (.C 9)) (.C 9)))
  (.S 4 5 (.S 4 9 (.S 4 6 (.L [4,6]) (.S 5 6 (.S 6 9 (.L [5,6]) (.C 4)) (.C 9))) (.C 6)) (.C 6))))
  (.S 4 6 (.S 4 9 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6]) (.C 9))) (.S 4 5 (.S 6 9 (.L [4,6]) (.C
  5)) (.C 6))) (.S 4 5 (.S 4 9 (.S 5 6 (.S 6 9 (.L [5,6]) (.C 5)) (.C 9)) (.C 5)) (.C 9)))) (.S 8
  9 (.S 3 8 (.S 3 7 (.L [3,8]) (.S 4 9 (.S 4 6 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6]) (.C 9))) (.S
  4 5 (.S 6 9 (.L [4,9]) (.C 5)) (.C 9))) (.C 6))) (.S 4 9 (.S 5 6 (.S 4 6 (.L [4,6]) (.S 4 5 (.S
  6 9 (.L [4,9]) (.S 5 9 (.L [5,6]) (.C 4))) (.C 9))) (.C 4)) (.C 6))) (.C 6)))) (.S 5 8 (.S 5 6
  (.S 4 5 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.S 8 9 (.S 7 8 (.L [5,8]) (.S 3 8 (.S 4 6 (.S 4 9
  (.L [4,9]) (.S 3 7 (.S 7 9 (.L [3,7]) (.C 8)) (.C 6))) (.C 3)) (.C 4))) (.C 7)))) (.S 4 6 (.S 5
  9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 7))) (.S 3 7 (.S 4 9 (.S 5 9 (.S 7 9 (.L [5,9]) (.S 6 9 (.S
  8 9 (.L [4,9]) (.C 6)) (.C 8))) (.C 7)) (.C 3)) (.C 9)))) (.S 4 9 (.S 4 5 (.S 7 8 (.L [4,7]) (.S
  3 7 (.S 3 8 (.S 7 9 (.L [3,7]) (.S 8 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 7))) (.C 6)))
  (.C 9)) (.C 9))) (.S 3 7 (.S 5 9 (.S 7 9 (.S 6 9 (.L [5,9]) (.S 3 8 (.L [3,7]) (.S 7 8 (.L
  [3,7]) (.C 9)))) (.S 3 8 (.S 8 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 8))) (.C 6)) (.C 4)))
  (.C 7)) (.C 9))) (.S 4 5 (.S 5 9 (.S 6 9 (.S 7 9 (.L [5,9]) (.C 3)) (.C 7)) (.C 7)) (.C 7))))
  (.S 7 9 (.S 8 9 (.S 3 7 (.S 7 8 (.L [3,7]) (.S 3 8 (.L [3,7]) (.C 9))) (.S 4 5 (.S 7 8 (.L
  [4,7]) (.C 9)) (.C 9))) (.C 7)) (.C 4))))

def T3M34_26 : Tree := (.S 3 9 (.S 4 9 (.L [2,9]) (.S 5 6 (.S 5 7 (.L [1,5]) (.S 4 5 (.S 7 8 (.L
  [5,8]) (.S 7 9 (.L [5,9]) (.S 3 7 (.S 6 8 (.L [3,8]) (.S 6 9 (.L [3,9]) (.S 3 5 (.S 6 7 (.L
  [3,7]) (.C 9)) (.C 9)))) (.C 6)))) (.S 4 6 (.S 6 8 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.S 6 7
  (.S 6 9 (.L [4,6]) (.C 5)) (.C 9)))) (.S 3 5 (.S 6 7 (.L [5,6]) (.C 9)) (.C 9))) (.C 3)))) (.S 4
  5 (.S 6 8 (.S 3 7 (.L [3,8]) (.S 5 7 (.L [5,8]) (.S 7 8 (.L [3,8]) (.S 4 6 (.S 6 7 (.S 6 9 (.L
  [4,6]) (.C 8)) (.C 9)) (.C 9))))) (.S 6 7 (.S 6 9 (.S 3 7 (.L [3,9]) (.S 5 7 (.L [5,9]) (.C 9)))
  (.C 7)) (.C 9))) (.C 3)))) (.S 5 6 (.S 5 7 (.L [1,5]) (.S 6 7 (.S 3 5 (.S 4 6 (.L [5,6]) (.S 4 5
  (.L [5,6]) (.S 4 9 (.S 7 9 (.L [5,9]) (.C 8)) (.C 3)))) (.S 7 8 (.S 4 5 (.L [5,8]) (.S 6 8 (.S 8
  9 (.L [3,8]) (.C 6)) (.C 9))) (.S 6 8 (.S 8 9 (.S 3 7 (.L [3,8]) (.S 4 6 (.S 4 9 (.L [4,6]) (.C
  6)) (.C 9))) (.C 6)) (.C 9)))) (.S 7 9 (.S 8 9 (.S 4 9 (.S 3 5 (.L [5,9]) (.S 4 6 (.L [4,9]) (.S
  6 9 (.L [4,9]) (.C 8)))) (.S 3 5 (.S 4 5 (.L [5,9]) (.C 8)) (.C 8))) (.C 5)) (.C 8)))) (.S 6 7
  (.S 6 8 (.S 4 5 (.S 5 7 (.L [5,8]) (.S 7 8 (.L [5,8]) (.S 4 6 (.S 4 9 (.L [4,6]) (.S 6 9 (.L
  [4,6]) (.C 3))) (.S 3 7 (.S 8 9 (.L [3,8]) (.S 3 5 (.S 7 9 (.L [3,7]) (.C 8)) (.C 6))) (.C
  9))))) (.S 4 9 (.S 8 9 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.C 9))) (.S 3 5 (.S 6 9 (.S 7 9
  (.L [5,9]) (.S 5 7 (.L [5,9]) (.C 8))) (.C 7)) (.C 7))) (.C 3))) (.S 7 9 (.S 3 7 (.S 5 7 (.L
  [3,7]) (.S 3 5 (.L [3,7]) (.C 9))) (.S 3 5 (.S 4 5 (.S 5 7 (.L [5,7]) (.C 9)) (.C 9)) (.C 9)))
  (.C 5))) (.S 6 8 (.S 8 9 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.S 4 5 (.S 5 7 (.L [5,8]) (.C
  9)) (.C 9)))) (.C 5)) (.C 9)))))

def T3M34_27 : Tree := (.S 4 5 (.S 6 7 (.S 6 8 (.S 8 9 (.S 3 7 (.L [3,8]) (.S 5 7 (.L [5,8]) (.S 7
  8 (.L [3,8]) (.S 7 9 (.S 4 6 (.S 6 9 (.L [4,6]) (.S 4 9 (.L [4,6]) (.C 8))) (.S 3 5 (.S 5 6 (.S
  6 9 (.L [5,6]) (.C 8)) (.C 9)) (.C 9))) (.C 6))))) (.S 3 9 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8])
  (.S 3 5 (.S 7 9 (.S 6 9 (.L [3,9]) (.S 5 7 (.L [5,7]) (.S 4 6 (.S 4 9 (.L [4,6]) (.C 8)) (.C
  8)))) (.C 6)) (.C 6)))) (.S 7 9 (.S 4 6 (.S 6 9 (.L [4,6]) (.S 4 9 (.L [4,6]) (.C 7))) (.S 3 5
  (.S 3 7 (.L [3,7]) (.C 5)) (.C 7))) (.C 6)))) (.S 8 9 (.S 5 6 (.S 5 7 (.L [5,8]) (.S 7 8 (.L
  [5,8]) (.S 3 5 (.S 6 9 (.L [5,6]) (.S 4 6 (.S 3 7 (.S 7 9 (.L [3,7]) (.S 3 9 (.L [3,7]) (.C 5)))
  (.S 4 9 (.S 7 9 (.L [4,9]) (.C 6)) (.C 8))) (.C 3))) (.C 9)))) (.S 7 9 (.S 4 9 (.S 6 9 (.L
  [4,9]) (.S 4 6 (.L [4,9]) (.C 7))) (.S 3 5 (.S 5 7 (.L [5,7]) (.C 3)) (.C 7))) (.C 3))) (.S 3 5
  (.S 6 9 (.S 5 6 (.L [5,6]) (.S 3 9 (.S 7 9 (.L [3,9]) (.C 3)) (.C 7))) (.C 7)) (.C 7)))) (.S 5 6
  (.S 8 9 (.S 5 7 (.L [5,8]) (.S 7 8 (.L [5,8]) (.S 3 7 (.S 6 8 (.L [3,8]) (.C 9)) (.C 9)))) (.S 3
  9 (.S 6 8 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.S 3 5 (.S 5 7 (.S 7 9 (.L [5,7]) (.C 6)) (.C
  9)) (.C 6)))) (.S 3 5 (.S 6 9 (.S 5 7 (.L [5,6]) (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.C 8))))
  (.C 7)) (.C 7))) (.C 5))) (.S 6 8 (.S 8 9 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.S 5 7 (.L
  [5,8]) (.C 9)))) (.C 3)) (.C 9)))) (.S 4 6 (.S 5 6 (.S 6 9 (.S 3 5 (.S 6 7 (.L [5,6]) (.S 5 7
  (.L [5,6]) (.S 3 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.C 8))) (.C 8)))) (.S 6 7 (.S 6 8 (.L
  [4,6]) (.C 7)) (.C 8))) (.S 6 7 (.S 6 8 (.S 4 9 (.L [4,6]) (.S 3 7 (.S 3 9 (.L [3,8]) (.S 8 9
  (.L [3,8]) (.C 7))) (.C 8))) (.C 7)) (.C 8))) (.C 3)) (.C 3)))

def T3M34_28 : Tree := (.S 4 9 (.S 3 9 (.L [2,9]) (.S 5 7 (.S 5 6 (.L [1,5]) (.S 3 5 (.S 6 9 (.L
  [5,9]) (.S 6 7 (.S 4 5 (.L [5,7]) (.S 7 9 (.S 4 8 (.S 4 6 (.L [4,9]) (.S 6 8 (.L [5,8]) (.C 7)))
  (.S 3 7 (.S 7 8 (.L [3,7]) (.C 9)) (.C 9))) (.C 8))) (.S 4 6 (.S 7 9 (.S 4 8 (.L [4,9]) (.S 8 9
  (.L [4,9]) (.C 5))) (.C 8)) (.C 8)))) (.S 3 7 (.S 6 7 (.S 4 5 (.L [5,7]) (.S 7 8 (.S 7 9 (.L
  [3,7]) (.C 8)) (.C 9))) (.S 4 8 (.S 7 8 (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.C 9))) (.C 9))
  (.C 9))) (.C 4)))) (.S 3 5 (.S 7 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9]) (.S 7 8 (.S 4 6 (.S 4 8
  (.L [4,8]) (.S 8 9 (.L [4,9]) (.S 4 5 (.S 6 8 (.L [5,8]) (.C 7)) (.C 7)))) (.S 3 7 (.S 6 7 (.L
  [3,7]) (.C 8)) (.C 8))) (.C 4)))) (.S 6 7 (.S 7 8 (.S 4 8 (.S 4 6 (.L [4,8]) (.S 5 6 (.L [5,8])
  (.C 8))) (.S 4 5 (.S 6 8 (.L [5,8]) (.C 5)) (.C 6))) (.C 6)) (.C 8))) (.C 4)))) (.S 5 6 (.S 5 7
  (.L [1,5]) (.S 6 7 (.S 3 5 (.S 4 6 (.L [5,6]) (.S 4 5 (.L [5,6]) (.S 4 8 (.S 7 8 (.L [5,8]) (.C
  9)) (.C 3)))) (.S 3 9 (.S 7 9 (.S 4 5 (.L [5,9]) (.S 6 9 (.S 8 9 (.L [3,9]) (.C 6)) (.C 8))) (.S
  6 9 (.S 8 9 (.S 3 7 (.L [3,9]) (.S 4 6 (.S 4 8 (.L [4,6]) (.C 6)) (.C 8))) (.C 6)) (.C 8))) (.C
  4))) (.S 7 8 (.S 8 9 (.S 4 8 (.S 3 5 (.L [5,8]) (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.C 9))))
  (.S 3 5 (.S 4 5 (.L [5,8]) (.C 9)) (.C 9))) (.C 5)) (.C 9)))) (.S 6 7 (.S 6 9 (.S 4 5 (.S 5 7
  (.S 3 7 (.L [5,7]) (.S 3 5 (.L [5,7]) (.S 3 9 (.L [5,9]) (.C 4)))) (.S 4 6 (.S 4 8 (.L [4,6])
  (.S 6 8 (.L [4,6]) (.S 3 5 (.S 7 9 (.L [5,9]) (.C 3)) (.C 9)))) (.S 7 8 (.S 3 5 (.S 6 8 (.L
  [5,8]) (.S 7 9 (.L [5,9]) (.S 3 7 (.S 3 9 (.L [3,7]) (.C 8)) (.C 9)))) (.S 3 9 (.S 7 9 (.L
  [5,9]) (.S 3 7 (.S 8 9 (.L [3,9]) (.C 6)) (.C 8))) (.C 8))) (.C 9)))) (.S 4 8 (.S 7 8 (.S 8 9
  (.S 6 8 (.L [4,8]) (.S 4 6 (.L [4,8]) (.S 3 7 (.S 3 9 (.L [3,9]) (.C 7)) (.C 9)))) (.S 3 5 (.S 6
  8 (.L [5,8]) (.C 7)) (.C 7))) (.S 3 5 (.S 5 7 (.S 6 8 (.L [5,8]) (.C 9)) (.C 9)) (.C 9))) (.C
  3))) (.S 7 8 (.S 3 7 (.S 3 5 (.S 3 9 (.L [3,7]) (.S 7 9 (.L [3,7]) (.S 4 5 (.S 5 7 (.L [5,7])
  (.C 8)) (.C 8)))) (.S 4 8 (.S 5 7 (.S 4 5 (.L [5,7]) (.S 3 9 (.L [3,7]) (.S 7 9 (.L [3,7]) (.C
  8)))) (.C 8)) (.C 7))) (.S 3 5 (.S 4 5 (.S 5 7 (.L [5,7]) (.C 8)) (.C 8)) (.C 8))) (.C 5))) (.S
  6 9 (.S 8 9 (.S 3 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.S 4 5 (.S 5 7 (.L [5,9]) (.C 8)) (.C
  8)))) (.S 3 5 (.S 4 5 (.S 5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.C 8))) (.C 8)) (.C 8))) (.C 5))
  (.C 8)))))

def T3M34_29 : Tree := (.S 6 9 (.S 5 6 (.S 4 5 (.L [5,6]) (.S 4 6 (.L [5,6]) (.S 4 8 (.S 8 9 (.S 7
  8 (.L [5,8]) (.S 5 7 (.L [5,8]) (.C 9))) (.S 4 9 (.S 6 8 (.S 7 8 (.L [4,8]) (.C 6)) (.C 7)) (.C
  7))) (.C 3)))) (.S 4 5 (.S 4 6 (.S 4 8 (.L [4,6]) (.S 6 8 (.L [4,6]) (.S 7 9 (.S 5 7 (.L [5,7])
  (.S 3 7 (.S 7 8 (.L [3,7]) (.C 9)) (.C 9))) (.C 3)))) (.S 7 9 (.S 5 7 (.L [5,7]) (.S 7 8 (.S 3 7
  (.L [3,7]) (.S 6 8 (.S 8 9 (.L [5,8]) (.C 4)) (.C 9))) (.C 9))) (.S 3 7 (.S 3 9 (.S 7 8 (.L
  [3,7]) (.S 8 9 (.L [3,9]) (.C 6))) (.C 8)) (.C 8)))) (.S 4 8 (.S 7 8 (.S 3 7 (.S 3 9 (.L [3,7])
  (.S 7 9 (.L [3,7]) (.C 8))) (.S 3 9 (.S 7 9 (.S 8 9 (.L [3,9]) (.S 4 9 (.S 4 6 (.L [4,8]) (.S 6
  8 (.L [4,8]) (.C 9))) (.C 7))) (.C 8)) (.C 8))) (.S 5 7 (.S 6 8 (.S 8 9 (.L [5,8]) (.C 6)) (.C
  9)) (.C 9))) (.C 3)))) (.S 4 9 (.S 7 8 (.S 3 7 (.S 7 9 (.L [3,7]) (.S 3 9 (.L [3,7]) (.S 4 6 (.S
  4 8 (.L [4,8]) (.S 4 5 (.S 6 8 (.L [4,6]) (.C 5)) (.C 6))) (.C 8)))) (.S 4 6 (.S 4 8 (.L [4,8])
  (.S 4 5 (.S 6 8 (.L [4,6]) (.S 8 9 (.S 7 9 (.L [4,9]) (.S 5 6 (.L [5,8]) (.C 4))) (.C 7))) (.S 3
  9 (.S 5 6 (.S 6 8 (.L [4,6]) (.C 7)) (.C 9)) (.C 6)))) (.S 4 5 (.S 5 7 (.S 7 9 (.L [5,7]) (.C
  8)) (.C 8)) (.C 8)))) (.S 5 7 (.S 7 9 (.S 4 5 (.L [5,7]) (.S 8 9 (.S 4 8 (.S 5 6 (.L [5,8]) (.S
  6 8 (.L [5,8]) (.C 9))) (.S 3 9 (.S 4 6 (.S 5 6 (.S 6 8 (.L [4,6]) (.C 7)) (.C 9)) (.C 7)) (.C
  6))) (.C 6))) (.S 8 9 (.S 4 6 (.S 4 8 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6]) (.S 6 8 (.L [5,8])
  (.C 9)))) (.S 4 5 (.S 6 8 (.L [4,6]) (.S 5 6 (.L [5,8]) (.C 3))) (.S 3 7 (.S 3 9 (.S 5 6 (.S 6 8
  (.L [4,6]) (.C 7)) (.C 9)) (.C 6)) (.C 6)))) (.S 3 7 (.S 3 9 (.S 4 8 (.S 5 6 (.L [5,8]) (.S 6 8
  (.L [5,8]) (.C 7))) (.S 4 5 (.S 5 6 (.L [5,8]) (.S 6 8 (.L [5,8]) (.C 7))) (.C 7))) (.C 8)) (.C
  8))) (.C 6))) (.C 4))) (.S 7 8 (.S 8 9 (.S 3 7 (.S 7 9 (.L [3,7]) (.S 3 9 (.L [3,7]) (.C 8)))
  (.S 4 5 (.S 5 6 (.L [5,8]) (.S 6 8 (.L [5,8]) (.S 4 6 (.S 4 8 (.L [4,8]) (.C 7)) (.C 7)))) (.C
  8))) (.C 7)) (.C 5))))

def T3M34_33 : Tree := (.S 6 7 (.S 6 8 (.S 6 9 (.S 5 6 (.L [5,6]) (.S 7 9 (.S 4 8 (.L [4,9]) (.S 3
  8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 3 4 (.S 4 6 (.L [4,6]) (.C 7)) (.C 7))))) (.S 3 7 (.S 3 8
  (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 3 4 (.S 7 8 (.L [3,7]) (.C 6)) (.C 6)))) (.S 3 4 (.S 4 6 (.L
  [4,6]) (.C 8)) (.C 8))))) (.S 4 6 (.S 3 4 (.L [4,6]) (.S 7 9 (.S 4 8 (.L [4,9]) (.S 8 9 (.L
  [4,9]) (.C 7))) (.C 8))) (.S 7 8 (.S 3 4 (.S 3 7 (.L [3,7]) (.S 3 8 (.L [3,8]) (.S 4 8 (.L
  [4,8]) (.C 7)))) (.S 3 8 (.S 4 8 (.L [3,8]) (.C 7)) (.C 7))) (.C 3)))) (.S 4 6 (.S 7 9 (.S 4 8
  (.L [4,9]) (.S 8 9 (.L [4,9]) (.S 3 8 (.S 6 9 (.L [3,9]) (.C 7)) (.C 7)))) (.S 3 7 (.S 3 4 (.S 4
  8 (.L [4,6]) (.S 3 8 (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 9)))) (.S 6 9 (.S 3 8 (.L [3,9]) (.S 8 9
  (.L [3,9]) (.C 6))) (.C 8))) (.C 4))) (.S 6 9 (.S 7 9 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S
  4 8 (.L [4,9]) (.C 7)))) (.C 3)) (.C 7)))) (.S 6 8 (.S 6 9 (.S 7 9 (.S 3 8 (.L [3,9]) (.S 4 8
  (.L [4,9]) (.S 8 9 (.L [3,9]) (.S 5 6 (.S 5 7 (.L [5,6]) (.C 9)) (.C 9))))) (.S 3 7 (.S 3 8 (.L
  [3,9]) (.S 8 9 (.L [3,9]) (.S 3 4 (.S 5 7 (.S 5 6 (.L [5,6]) (.S 4 8 (.S 7 8 (.L [4,8]) (.C 9))
  (.C 9))) (.C 4)) (.C 6)))) (.S 5 6 (.S 5 7 (.L [5,6]) (.C 8)) (.C 8)))) (.S 7 9 (.S 4 6 (.S 4 8
  (.L [4,9]) (.S 8 9 (.L [4,9]) (.S 3 4 (.S 5 6 (.S 3 8 (.S 7 8 (.L [3,8]) (.S 3 7 (.L [3,8]) (.C
  4))) (.S 5 7 (.S 7 8 (.L [5,7]) (.C 6)) (.C 9))) (.C 3)) (.C 7)))) (.S 5 6 (.S 5 7 (.S 7 8 (.L
  [5,7]) (.C 3)) (.C 8)) (.C 8))) (.C 8))) (.S 7 8 (.S 4 6 (.S 4 8 (.S 7 9 (.L [4,9]) (.S 3 8 (.L
  [4,8]) (.S 3 4 (.L [4,8]) (.S 3 7 (.S 5 6 (.S 5 7 (.S 6 9 (.S 8 9 (.L [3,9]) (.C 6)) (.C 8)) (.C
  9)) (.C 9)) (.C 6))))) (.S 5 6 (.S 5 7 (.S 7 9 (.L [5,7]) (.S 3 7 (.S 6 9 (.S 3 8 (.L [3,9]) (.S
  8 9 (.L [3,9]) (.C 7))) (.C 8)) (.C 4))) (.C 9)) (.C 9))) (.S 5 6 (.S 5 7 (.S 7 9 (.L [5,7]) (.C
  3)) (.C 9)) (.C 9))) (.C 9))))

def T3M34_32 : Tree := (.S 4 5 T3M34_33 (.S 4 6 (.S 5 6 (.S 6 7 (.S 3 4 (.S 6 8 (.L [4,6]) (.S 4 8
  (.L [4,6]) (.S 3 7 (.S 3 8 (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 9))) (.C 9)))) (.S 6 8 (.S 6 9 (.L
  [5,6]) (.C 8)) (.C 9))) (.S 6 8 (.S 6 9 (.S 5 7 (.L [5,6]) (.S 3 8 (.S 3 7 (.L [3,9]) (.S 7 9
  (.L [3,9]) (.C 8))) (.C 9))) (.C 8)) (.C 9))) (.C 3)) (.C 3)))

def T3M34_31 : Tree := (.S 3 5 T3M34_32 (.S 3 7 (.S 5 7 (.S 4 5 (.S 6 7 (.S 3 4 (.S 7 8 (.L [3,7])
  (.S 3 8 (.L [3,7]) (.S 4 6 (.S 4 8 (.L [4,6]) (.S 6 8 (.L [4,6]) (.C 9))) (.C 9)))) (.S 7 8 (.S
  7 9 (.L [5,7]) (.C 8)) (.C 9))) (.S 7 8 (.S 7 9 (.S 5 6 (.L [5,7]) (.S 4 8 (.S 4 6 (.L [4,9])
  (.S 6 9 (.L [4,9]) (.C 8))) (.C 9))) (.C 8)) (.C 9))) (.S 3 4 (.S 4 6 (.S 5 6 (.S 6 7 (.S 3 8
  (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 6))) (.C 9)) (.C 3)) (.C 7)) (.C 9))) (.C 4)) (.C 4)))

def T3M34_30 : Tree := (.S 5 9 (.L [2,9]) T3M34_31)

def T3M34_34 : Tree := (.S 6 8 (.S 6 9 (.S 4 6 (.L [4,6]) (.S 3 5 (.S 5 6 (.L [5,6]) (.S 7 8 (.S 3
  8 (.L [3,8]) (.S 3 7 (.L [3,7]) (.S 8 9 (.S 4 8 (.L [4,8]) (.S 7 9 (.L [3,9]) (.C 5))) (.C 7))))
  (.S 3 7 (.S 3 8 (.L [3,7]) (.C 9)) (.C 9)))) (.S 5 9 (.S 3 7 (.S 8 9 (.L [3,9]) (.S 3 8 (.L
  [3,9]) (.C 7))) (.S 4 8 (.S 7 8 (.S 8 9 (.L [4,8]) (.S 3 8 (.S 7 9 (.L [3,9]) (.C 6)) (.C 7)))
  (.C 9)) (.C 9))) (.S 3 7 (.S 4 8 (.S 5 7 (.S 7 8 (.L [3,7]) (.S 3 8 (.L [3,7]) (.C 9))) (.C 8))
  (.C 7)) (.C 8))))) (.S 7 8 (.S 3 5 (.S 3 8 (.L [3,8]) (.S 3 7 (.L [3,7]) (.S 4 8 (.S 8 9 (.L
  [4,8]) (.C 5)) (.C 5)))) (.S 8 9 (.S 4 8 (.L [4,8]) (.S 5 6 (.S 5 9 (.S 5 7 (.L [5,9]) (.S 7 9
  (.L [5,9]) (.C 8))) (.C 7)) (.C 7))) (.C 7))) (.S 3 8 (.S 5 6 (.S 3 7 (.S 3 5 (.L [3,7]) (.S 5 7
  (.L [3,7]) (.S 4 6 (.S 5 9 (.S 7 9 (.S 8 9 (.L [5,9]) (.C 7)) (.C 8)) (.C 8)) (.C 9)))) (.S 4 8
  (.S 5 9 (.S 3 5 (.L [5,6]) (.S 4 6 (.S 8 9 (.S 5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.C 8))) (.C
  7)) (.C 9))) (.C 4)) (.C 5))) (.C 3)) (.C 5)))) (.S 6 9 (.S 4 6 (.S 4 8 (.L [4,6]) (.S 3 7 (.S 3
  8 (.S 5 7 (.L [3,7]) (.S 3 5 (.L [3,7]) (.C 9))) (.S 7 8 (.S 5 7 (.L [3,7]) (.S 3 5 (.L [3,7])
  (.C 9))) (.C 9))) (.S 3 5 (.S 5 7 (.S 7 8 (.S 7 9 (.L [5,7]) (.C 5)) (.C 9)) (.C 9)) (.C 9))))
  (.S 5 7 (.S 7 8 (.S 3 7 (.L [3,7]) (.S 3 5 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 4))) (.C
  9))) (.S 3 7 (.S 3 8 (.L [3,7]) (.C 9)) (.C 9))) (.S 3 5 (.S 3 7 (.S 8 9 (.L [3,9]) (.C 3)) (.C
  9)) (.C 9)))) (.S 8 9 (.S 4 8 (.S 7 8 (.S 4 6 (.L [4,8]) (.S 5 6 (.S 5 9 (.S 5 7 (.L [5,9]) (.S
  7 9 (.L [5,9]) (.C 3))) (.C 7)) (.C 7))) (.S 3 8 (.S 5 6 (.S 3 7 (.S 5 7 (.L [3,7]) (.S 3 5 (.L
  [3,7]) (.S 4 6 (.S 5 9 (.S 7 9 (.L [5,9]) (.C 8)) (.C 8)) (.C 9)))) (.S 4 6 (.S 5 9 (.S 5 7 (.L
  [5,9]) (.S 7 9 (.L [5,9]) (.C 6))) (.C 4)) (.C 9))) (.C 3)) (.C 5))) (.S 3 7 (.S 5 6 (.S 5 9 (.S
  5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.S 3 5 (.S 3 8 (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 9))) (.C
  9)))) (.C 7)) (.C 7)) (.C 5))) (.C 7))))

def T3M34_35 : Tree := (.S 6 8 (.S 7 8 (.S 7 9 (.S 3 7 (.L [3,7]) (.S 8 9 (.S 3 8 (.L [3,8]) (.S 4
  5 (.S 4 8 (.L [4,8]) (.S 5 7 (.L [5,7]) (.S 6 9 (.S 4 6 (.L [4,6]) (.S 4 9 (.L [4,9]) (.C 5)))
  (.S 4 6 (.S 4 9 (.L [4,6]) (.C 5)) (.C 5))))) (.S 4 6 (.S 4 9 (.S 5 6 (.L [4,6]) (.C 9)) (.C 6))
  (.C 9)))) (.S 4 5 (.S 5 7 (.L [5,7]) (.S 4 8 (.S 4 9 (.L [4,8]) (.C 6)) (.C 6))) (.S 4 8 (.S 4 9
  (.S 5 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 7))) (.C 6)) (.C 6)) (.C 6))))) (.S 8 9 (.S 3
  8 (.L [3,8]) (.S 4 5 (.S 4 8 (.L [4,8]) (.S 4 6 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 5)))
  (.C 5))) (.S 4 9 (.S 5 7 (.S 5 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 8))) (.C 6)) (.C 6))
  (.C 6)))) (.S 4 5 (.S 4 9 (.S 4 8 (.L [4,8]) (.S 4 6 (.L [4,6]) (.C 5))) (.S 5 7 (.S 5 9 (.L
  [5,7]) (.C 6)) (.C 6))) (.C 6)))) (.S 7 9 (.S 3 7 (.S 3 8 (.L [3,7]) (.S 4 9 (.S 4 6 (.S 5 6 (.L
  [4,6]) (.S 4 5 (.L [4,6]) (.C 9))) (.S 4 5 (.S 5 6 (.S 6 9 (.L [5,6]) (.C 5)) (.C 9)) (.C 9)))
  (.S 4 5 (.S 4 6 (.S 6 9 (.L [4,6]) (.C 5)) (.C 5)) (.C 6)))) (.S 5 6 (.S 5 9 (.S 4 6 (.L [5,6])
  (.S 4 5 (.L [5,6]) (.C 9))) (.S 4 5 (.S 6 9 (.L [5,6]) (.C 4)) (.C 6))) (.S 4 5 (.S 4 6 (.S 6 9
  (.L [4,6]) (.C 4)) (.C 9)) (.C 9)))) (.S 8 9 (.S 3 8 (.S 3 7 (.L [3,8]) (.S 5 7 (.S 5 9 (.S 5 6
  (.S 4 6 (.L [5,6]) (.S 4 5 (.L [5,6]) (.C 9))) (.S 4 5 (.S 6 9 (.L [5,9]) (.C 4)) (.C 9))) (.C
  6)) (.C 6))) (.S 4 6 (.S 5 7 (.S 5 9 (.S 5 6 (.L [5,6]) (.S 4 5 (.S 6 9 (.L [4,6]) (.S 4 9 (.L
  [4,6]) (.C 5))) (.C 9))) (.C 6)) (.C 6)) (.C 5))) (.C 6)))) (.S 4 8 (.S 7 9 (.S 3 7 (.S 7 8 (.L
  [3,7]) (.S 3 8 (.L [3,7]) (.S 4 6 (.S 4 9 (.S 5 9 (.L [4,9]) (.S 4 5 (.L [4,6]) (.C 6))) (.S 4 5
  (.S 6 9 (.L [4,6]) (.C 5)) (.C 6))) (.C 9)))) (.S 4 6 (.S 4 5 (.S 4 9 (.L [4,6]) (.S 6 9 (.L
  [4,6]) (.S 8 9 (.S 7 8 (.L [4,8]) (.S 3 8 (.S 5 6 (.S 5 9 (.L [5,9]) (.C 6)) (.C 4)) (.C 5)))
  (.C 7)))) (.S 5 6 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.C 9))) (.S 4 5 (.S 5 7 (.S 7
  8 (.L [5,7]) (.C 9)) (.C 9)) (.C 9)))) (.S 5 7 (.S 4 6 (.S 4 5 (.S 4 9 (.L [4,6]) (.S 6 9 (.L
  [4,6]) (.S 5 9 (.S 7 8 (.L [5,7]) (.S 3 8 (.S 5 6 (.S 8 9 (.L [5,9]) (.C 7)) (.C 3)) (.C 5)))
  (.C 8)))) (.S 8 9 (.S 5 6 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.S 3 7 (.S 4 9 (.S 5 9
  (.S 6 9 (.L [5,9]) (.C 8)) (.C 8)) (.C 8)) (.C 9))) (.C 6))) (.S 3 8 (.S 5 9 (.S 4 5 (.S 7 8 (.L
  [5,7]) (.S 3 7 (.S 8 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 7))) (.C 6)) (.C 9))) (.S 3 7
  (.S 4 9 (.S 8 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 8))) (.C 6)) (.C 7)) (.C 9))) (.C 3))
  (.C 5))) (.C 4))) (.S 7 9 (.S 8 9 (.S 3 7 (.S 7 8 (.L [3,7]) (.S 3 8 (.L [3,7]) (.C 9))) (.S 4 5
  (.S 4 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 5))) (.C 5)) (.C 9))) (.C 7)) (.C 5))))

def T3M34_36 : Tree := (.S 5 7 (.S 6 8 (.S 8 9 (.S 3 8 (.S 7 8 (.L [3,8]) (.S 3 7 (.L [3,8]) (.S 5
  6 (.S 5 9 (.S 4 9 (.L [5,9]) (.S 4 5 (.L [5,6]) (.C 6))) (.S 4 5 (.S 6 9 (.L [5,6]) (.C 4)) (.C
  6))) (.C 9)))) (.S 5 6 (.S 4 5 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.S 7 9 (.S 7 8 (.L [5,7])
  (.S 3 7 (.S 4 6 (.S 4 9 (.L [4,9]) (.C 6)) (.C 5)) (.C 4))) (.C 8)))) (.S 4 6 (.S 5 9 (.L [5,6])
  (.S 6 9 (.L [5,6]) (.C 8))) (.C 9))) (.S 4 5 (.S 4 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C 9)) (.C
  9)))) (.S 4 8 (.S 4 9 (.S 7 8 (.S 4 5 (.L [4,8]) (.S 7 9 (.S 5 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L
  [4,9]) (.C 7))) (.S 3 7 (.S 4 6 (.S 5 6 (.S 6 9 (.L [5,6]) (.C 8)) (.C 8)) (.C 8)) (.C 6))) (.C
  6))) (.S 7 9 (.S 5 6 (.S 4 6 (.S 5 9 (.L [4,9]) (.S 4 5 (.L [4,9]) (.S 6 9 (.L [5,6]) (.C 8))))
  (.S 4 5 (.S 6 9 (.L [4,9]) (.S 5 9 (.L [5,6]) (.C 3))) (.S 3 7 (.S 3 8 (.S 5 9 (.S 6 9 (.L
  [4,9]) (.C 7)) (.C 8)) (.C 9)) (.C 9)))) (.S 3 7 (.S 3 8 (.S 5 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L
  [4,9]) (.C 8))) (.S 4 5 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 8))) (.C 8))) (.C 9)) (.C 9)))
  (.C 6))) (.S 3 8 (.S 5 6 (.S 4 5 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 7))) (.S 3 7 (.S 4 6
  (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 8))) (.C 7)) (.C 6))) (.C 3)) (.C 5))) (.C 5))) (.S 4
  5 (.S 7 8 (.S 5 6 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.S 3 7 (.S 4 6 (.S 4 8 (.S 4 9 (.L
  [4,8]) (.S 8 9 (.L [4,8]) (.C 6))) (.C 5)) (.C 3)) (.C 4)))) (.S 4 6 (.S 4 8 (.S 4 9 (.L [4,8])
  (.S 8 9 (.L [4,8]) (.C 3))) (.C 9)) (.C 9))) (.C 9)) (.C 9))) (.S 7 9 (.S 8 9 (.S 6 8 (.S 3 8
  (.S 7 8 (.L [3,8]) (.S 3 7 (.L [3,8]) (.C 9))) (.S 4 5 (.S 4 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C
  9)) (.C 9))) (.S 4 5 (.S 4 6 (.S 4 9 (.L [4,9]) (.S 4 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C 9))) (.C
  9)) (.C 9))) (.C 4)) (.C 8)))

def T3M34 : Tree := (.S 3 6 (.S 4 6 (.S 5 6 (.L [2,6]) (.S 3 7 (.S 3 8 T3M34_0 (.S 4 7 (.S 5 7 (.L
  [2,7]) (.S 3 5 (.S 3 9 (.S 6 8 (.L [3,6]) (.S 7 8 (.L [3,7]) (.S 4 8 (.S 4 9 (.L [1,4]) (.S 4 5
  (.S 6 9 (.L [4,6]) (.S 7 9 (.L [4,7]) (.S 3 4 (.S 8 9 (.L [3,9]) (.C 7)) (.C 7)))) (.S 3 4 (.S 8
  9 (.L [3,9]) (.C 7)) (.C 7)))) (.C 9)))) (.S 6 8 (.S 6 9 (.L [3,6]) (.S 7 8 (.S 7 9 (.L [3,7])
  (.S 4 9 (.S 4 8 (.L [1,4]) (.S 4 5 (.L [4,6]) (.S 3 4 (.S 5 8 (.S 5 9 (.S 8 9 (.L [4,9]) (.C 7))
  (.C 7)) (.C 4)) (.C 7)))) (.C 8))) (.C 4))) (.S 7 9 (.S 7 8 (.L [3,7]) (.S 4 8 (.S 4 9 (.L
  [1,4]) (.S 4 5 (.L [4,7]) (.S 3 4 (.S 5 8 (.S 8 9 (.L [4,8]) (.C 7)) (.C 7)) (.C 7)))) (.C 9)))
  (.C 4)))) (.S 3 9 (.S 5 9 (.S 4 9 (.L [2,9]) (.S 8 9 (.S 3 4 (.L [3,9]) (.S 4 5 (.S 6 9 (.S 7 9
  (.L [5,9]) (.C 6)) (.C 7)) (.C 7))) (.S 4 5 (.S 6 9 (.S 4 8 (.L [4,6]) (.S 6 8 (.L [4,6]) (.S 5
  8 (.S 7 9 (.L [5,9]) (.C 6)) (.C 7)))) (.C 7)) (.C 7)))) (.C 4)) (.C 4)))) (.S 3 9 (.S 4 9 (.S 5
  9 (.L [2,9]) (.S 3 5 (.S 6 8 (.L [3,6]) (.S 8 9 (.L [3,9]) (.S 4 8 (.S 4 5 (.S 6 7 (.L [4,6])
  (.S 7 9 (.L [4,9]) (.S 3 4 (.S 7 8 (.L [3,7]) (.C 9)) (.C 9)))) (.S 3 4 (.S 7 8 (.L [3,7]) (.C
  9)) (.C 9))) (.C 7)))) (.S 5 7 (.S 7 8 (.S 3 4 (.L [3,7]) (.S 4 5 (.S 6 7 (.S 7 9 (.L [5,7]) (.C
  6)) (.C 9)) (.C 9))) (.S 4 5 (.S 6 7 (.S 4 8 (.L [4,6]) (.S 6 8 (.L [4,6]) (.S 5 8 (.S 7 9 (.L
  [5,7]) (.C 6)) (.C 9)))) (.C 9)) (.C 9))) (.C 4)))) (.S 4 5 (.S 6 8 (.S 3 5 (.L [3,6]) (.S 6 7
  (.S 6 9 (.L [4,6]) (.S 3 4 (.S 8 9 (.S 5 9 (.L [3,9]) (.S 4 8 (.S 7 8 (.L [4,8]) (.S 5 7 (.S 5 8
  (.S 7 9 (.L [5,7]) (.C 6)) (.C 6)) (.C 6))) (.C 7))) (.C 7)) (.C 7))) (.S 3 4 (.S 7 8 (.S 5 7
  (.L [3,7]) (.S 4 8 (.S 8 9 (.L [4,8]) (.S 5 8 (.S 5 9 (.S 6 9 (.S 7 9 (.L [5,9]) (.C 6)) (.C 7))
  (.C 6)) (.C 6))) (.C 9))) (.C 9)) (.C 9)))) (.S 3 4 (.S 7 8 (.S 5 7 (.L [3,7]) (.S 3 5 (.L
  [3,7]) (.S 4 8 (.S 8 9 (.L [4,8]) (.S 5 8 (.S 5 9 (.S 6 9 (.S 7 9 (.L [5,9]) (.C 6)) (.C 7)) (.C
  6)) (.C 6))) (.C 9)))) (.S 6 7 (.S 8 9 (.S 5 9 (.L [3,9]) (.S 3 5 (.L [3,9]) (.S 4 8 (.S 6 9 (.L
  [4,6]) (.S 5 7 (.S 5 8 (.S 7 9 (.L [5,7]) (.C 6)) (.C 6)) (.C 6))) (.C 7)))) (.S 5 8 (.S 6 9 (.S
  4 8 (.L [4,6]) (.S 5 7 (.S 5 9 (.L [5,7]) (.C 7)) (.C 9))) (.C 7)) (.C 6))) (.C 9))) (.S 6 7 (.S
  6 9 (.S 4 8 (.L [4,6]) (.S 5 7 (.S 5 9 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.C 9))) (.C 7))
  (.C 9))) (.C 7)) (.C 9)))) (.S 4 8 (.S 5 8 (.S 6 8 (.S 3 5 (.L [3,6]) (.S 3 4 (.S 7 8 (.S 8 9
  (.L [4,8]) (.C 7)) (.C 9)) (.C 9))) (.S 3 4 (.S 7 8 (.S 8 9 (.L [4,8]) (.C 7)) (.C 9)) (.C 9)))
  (.C 3)) (.C 3)))) T3M34_2))) (.S 4 8 (.S 4 9 (.S 4 7 (.L [1,4]) (.S 6 7 (.S 4 5 (.L [4,6]) (.S 5
  8 (.S 3 8 (.L [2,8]) (.S 7 8 (.S 3 4 (.L [4,8]) (.S 3 5 (.S 6 8 (.S 5 9 (.L [5,8]) (.S 8 9 (.L
  [5,8]) (.C 6))) (.C 9)) (.C 9))) (.S 3 5 (.S 6 8 (.S 3 9 (.L [3,6]) (.S 6 9 (.L [3,6]) (.S 3 4
  (.S 5 7 (.S 5 9 (.L [5,8]) (.C 8)) (.C 4)) (.C 8)))) (.C 9)) (.C 9)))) (.S 3 5 (.S 5 9 (.S 3 9
  (.L [2,9]) (.S 6 9 (.S 3 8 (.L [3,6]) (.S 6 8 (.L [3,6]) (.C 9))) (.S 3 4 (.S 7 9 (.L [4,9]) (.C
  8)) (.C 8)))) (.C 3)) (.C 9)))) (.S 5 8 (.S 3 8 (.L [2,8]) (.S 5 9 (.S 3 9 (.L [2,9]) (.S 3 5
  (.S 6 8 (.S 7 8 (.L [5,8]) (.S 5 7 (.L [5,8]) (.C 9))) (.S 3 4 (.S 7 8 (.L [4,8]) (.C 9)) (.C
  9))) (.C 4))) (.S 3 5 (.S 7 9 (.S 8 9 (.S 3 9 (.L [3,9]) (.S 3 4 (.S 4 5 (.L [4,9]) (.C 8)) (.C
  8))) (.C 4)) (.C 8)) (.C 4)))) (.S 7 8 (.S 4 5 (.S 3 8 (.L [4,8]) (.S 3 4 (.L [4,8]) (.C 9)))
  (.S 3 5 (.S 3 8 (.S 3 9 (.L [3,8]) (.S 8 9 (.L [3,8]) (.C 4))) (.C 9)) (.C 9))) (.C 9))))) (.S 3
  8 (.S 5 8 (.L [2,8]) (.S 3 5 (.S 4 5 (.S 6 7 (.S 6 9 (.L [3,6]) (.S 3 9 (.L [3,6]) (.S 7 8 (.S 8
  9 (.L [3,8]) (.C 7)) (.C 4)))) (.S 4 7 (.S 6 9 (.L [4,6]) (.S 8 9 (.L [4,8]) (.S 3 4 (.S 7 9 (.L
  [4,7]) (.C 8)) (.C 8)))) (.S 7 8 (.S 8 9 (.L [3,8]) (.C 3)) (.C 9)))) (.S 4 7 (.S 5 7 (.S 6 7
  (.S 3 9 (.L [3,6]) (.S 6 9 (.L [3,6]) (.S 7 8 (.S 8 9 (.L [3,8]) (.C 7)) (.C 4)))) (.S 3 4 (.S 7
  9 (.L [4,7]) (.C 8)) (.C 8))) (.C 3)) (.C 3))) (.S 3 9 (.S 5 9 (.S 7 9 (.S 3 4 (.L [3,9]) (.S 4
  5 (.S 6 9 (.S 8 9 (.L [5,9]) (.C 6)) (.C 8)) (.C 8))) (.S 4 5 (.S 6 9 (.S 4 7 (.L [4,6]) (.S 6 7
  (.L [4,6]) (.S 5 7 (.S 8 9 (.L [5,9]) (.C 6)) (.C 8)))) (.C 8)) (.C 8))) (.C 4)) (.C 4))))
  T3M34_4)) (.S 3 9 (.S 4 9 (.S 5 9 (.L [2,9]) (.S 3 5 (.S 4 5 (.S 6 7 (.S 6 8 (.L [3,6]) (.S 3 8
  (.L [3,6]) (.S 7 9 (.S 8 9 (.L [3,9]) (.C 7)) (.C 4)))) (.S 4 7 (.S 6 8 (.L [4,6]) (.S 8 9 (.L
  [4,9]) (.S 3 4 (.S 7 8 (.L [4,7]) (.C 9)) (.C 9)))) (.S 7 9 (.S 8 9 (.L [3,9]) (.C 3)) (.C 8))))
  (.S 4 7 (.S 5 7 (.S 6 7 (.S 3 8 (.L [3,6]) (.S 6 8 (.L [3,6]) (.S 7 9 (.S 8 9 (.L [3,9]) (.C 7))
  (.C 4)))) (.S 3 4 (.S 7 8 (.L [4,7]) (.C 9)) (.C 9))) (.C 3)) (.C 3))) (.S 3 8 (.S 5 8 (.S 7 8
  (.S 3 4 (.L [3,8]) (.S 4 5 (.S 6 8 (.S 8 9 (.L [5,8]) (.C 6)) (.C 9)) (.C 9))) (.S 4 5 (.S 6 8
  (.S 4 7 (.L [4,6]) (.S 6 7 (.L [4,6]) (.S 5 7 (.S 8 9 (.L [5,8]) (.C 6)) (.C 9)))) (.C 9)) (.C
  9))) (.C 4)) (.C 4)))) T3M34_6) (.S 3 5 (.S 3 4 T3M34_9 (.S 6 8 (.S 6 7 (.S 6 9 (.L [3,6]) (.S 4
  5 (.S 4 9 (.L [4,6]) (.S 5 7 (.S 5 8 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 8))) (.C 7)) (.C
  8))) (.C 7))) (.S 4 5 (.S 4 7 (.S 6 9 (.L [4,6]) (.S 4 9 (.L [4,6]) (.C 8))) (.S 5 8 (.S 5 9 (.S
  5 7 (.L [5,8]) (.S 7 8 (.L [5,8]) (.C 9))) (.C 8)) (.C 9))) (.C 9))) (.S 6 7 (.S 6 9 (.S 3 8 (.L
  [3,6]) (.S 5 7 (.S 5 9 (.S 5 8 (.S 4 7 (.L [5,7]) (.S 4 5 (.L [5,7]) (.C 9))) (.S 7 8 (.S 4 7
  (.L [5,7]) (.S 4 5 (.L [5,7]) (.C 9))) (.C 9))) (.C 7)) (.C 9))) (.C 7)) (.C 9)))) (.S 3 8 (.S 5
  8 (.S 6 8 (.S 4 5 (.S 7 8 (.S 8 9 (.L [5,8]) (.S 5 9 (.L [5,8]) (.S 3 4 (.S 4 7 (.S 4 9 (.L
  [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.C 6)) (.C 6)))) (.S 5 7 (.S 8 9 (.L [5,8]) (.S 5 9 (.L
  [5,8]) (.C 6))) (.S 3 4 (.S 4 9 (.S 4 7 (.L [4,6]) (.S 6 7 (.L [4,6]) (.C 9))) (.C 6)) (.C 6))))
  (.S 3 4 (.S 7 8 (.S 8 9 (.L [3,8]) (.C 7)) (.C 9)) (.C 9))) (.S 3 4 (.S 7 8 (.S 8 9 (.L [3,8])
  (.C 7)) (.C 9)) (.C 9))) (.C 4)) (.C 4))))))) (.S 3 7 (.S 3 8 T3M34_10 (.S 5 7 (.S 4 7 (.L
  [2,7]) (.S 3 4 (.S 7 8 (.S 3 9 (.L [3,7]) (.S 7 9 (.L [3,7]) (.S 6 8 (.S 6 9 (.S 5 6 (.L [3,6])
  (.S 3 5 (.L [3,6]) (.S 4 5 (.S 5 9 (.S 6 7 (.L [5,7]) (.C 8)) (.C 8)) (.C 8)))) (.S 4 8 (.S 5 9
  (.S 4 5 (.S 5 6 (.L [5,6]) (.S 6 7 (.L [5,7]) (.C 8))) (.S 5 6 (.S 5 8 (.L [1,5]) (.S 3 5 (.S 4
  9 (.S 8 9 (.L [5,9]) (.C 7)) (.C 7)) (.C 7))) (.C 8))) (.C 8)) (.C 5))) (.C 5)))) (.S 5 8 (.S 5
  9 (.S 5 6 (.L [1,5]) (.S 3 9 (.S 4 9 (.L [2,9]) (.S 8 9 (.L [3,9]) (.S 6 8 (.S 3 5 (.L [3,6])
  (.S 4 5 (.S 6 7 (.L [5,7]) (.C 9)) (.C 9))) (.C 5)))) (.S 6 9 (.S 3 5 (.S 6 8 (.L [3,6]) (.S 4 5
  (.L [5,9]) (.C 9))) (.S 4 5 (.S 6 7 (.L [5,7]) (.C 9)) (.C 9))) (.C 5)))) (.S 4 5 (.S 7 9 (.S 5
  6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.S 3 5 (.S 6 8 (.S 8 9 (.L [5,8]) (.S 6 9 (.L [3,6]) (.S 3 9
  (.L [3,6]) (.C 5)))) (.C 9)) (.C 9)))) (.S 3 5 (.S 8 9 (.S 3 9 (.L [3,9]) (.S 6 8 (.L [5,8]) (.C
  5))) (.C 6)) (.C 6))) (.S 3 5 (.S 4 8 (.S 8 9 (.S 3 9 (.L [3,9]) (.S 6 8 (.L [5,8]) (.S 5 6 (.L
  [5,8]) (.C 9)))) (.C 6)) (.C 3)) (.C 6)))) (.S 6 8 (.S 6 9 (.S 5 6 (.L [3,6]) (.S 3 5 (.L [3,6])
  (.C 9))) (.S 3 9 (.S 5 6 (.L [3,6]) (.S 3 5 (.L [3,6]) (.C 9))) (.C 5))) (.C 9)))) (.S 3 9 (.S 4
  9 (.S 5 9 (.L [2,9]) (.S 8 9 (.S 3 5 (.L [3,9]) (.S 4 5 (.S 6 9 (.S 7 9 (.L [4,9]) (.C 6)) (.C
  7)) (.C 7))) (.S 4 5 (.S 6 9 (.S 7 9 (.S 4 8 (.L [4,9]) (.S 5 6 (.S 5 8 (.L [5,6]) (.S 6 8 (.L
  [5,6]) (.C 7))) (.C 7))) (.C 6)) (.C 7)) (.C 7)))) (.C 5)) (.C 5)))) (.S 3 9 (.S 4 9 (.S 5 9 (.L
  [2,9]) (.S 3 5 (.S 8 9 (.L [3,9]) (.S 3 4 (.S 6 8 (.L [3,6]) (.S 7 8 (.L [3,7]) (.S 4 5 (.S 4 8
  (.S 5 6 (.S 6 7 (.S 4 7 (.L [4,7]) (.S 5 8 (.S 6 9 (.L [5,6]) (.C 7)) (.C 9))) (.C 9)) (.C 4))
  (.C 6)) (.C 9)))) (.S 4 5 (.S 6 9 (.S 4 8 (.S 4 7 (.L [4,9]) (.S 7 9 (.L [4,9]) (.C 6))) (.S 4 7
  (.S 7 8 (.L [3,7]) (.C 6)) (.C 6))) (.C 7)) (.C 7)))) (.S 5 6 (.S 6 8 (.S 3 4 (.L [3,6]) (.S 4 5
  (.S 6 7 (.S 6 9 (.L [5,6]) (.C 7)) (.C 9)) (.C 9))) (.S 4 5 (.S 6 7 (.S 6 9 (.S 5 8 (.L [5,6])
  (.S 4 7 (.S 4 8 (.L [4,7]) (.S 7 8 (.L [4,7]) (.C 9))) (.C 9))) (.C 7)) (.C 9)) (.C 9))) (.C
  4)))) (.S 4 5 (.S 3 4 (.S 3 5 (.S 6 8 (.L [3,6]) (.S 7 8 (.L [3,7]) (.S 8 9 (.L [3,9]) (.S 4 7
  (.S 5 8 (.S 6 7 (.S 7 9 (.S 4 8 (.L [4,7]) (.S 5 6 (.S 5 9 (.L [5,6]) (.C 6)) (.C 9))) (.C 6))
  (.C 9)) (.C 7)) (.C 5))))) (.S 5 6 (.S 6 8 (.L [3,6]) (.S 6 7 (.S 5 8 (.S 5 9 (.L [5,6]) (.S 6 9
  (.L [5,6]) (.C 7))) (.S 4 7 (.S 5 9 (.S 8 9 (.L [3,9]) (.C 7)) (.C 7)) (.C 9))) (.C 9))) (.S 5 9
  (.S 8 9 (.L [3,9]) (.S 5 8 (.S 6 9 (.S 7 9 (.L [5,9]) (.C 6)) (.C 7)) (.C 7))) (.C 4)))) (.S 4 7
  (.S 7 8 (.S 3 5 (.L [3,7]) (.S 6 7 (.S 7 9 (.L [4,7]) (.C 6)) (.C 9))) (.S 6 7 (.S 7 9 (.S 4 8
  (.L [4,7]) (.S 5 6 (.S 5 9 (.S 5 8 (.L [5,6]) (.S 6 8 (.L [5,6]) (.C 9))) (.C 6)) (.C 9))) (.C
  6)) (.C 9))) (.C 5))) (.S 4 8 (.S 5 8 (.S 3 4 (.S 3 5 (.S 7 8 (.L [3,7]) (.S 6 8 (.L [3,6]) (.C
  9))) (.S 6 8 (.S 5 6 (.L [3,6]) (.S 5 9 (.S 8 9 (.L [3,9]) (.C 7)) (.C 4))) (.C 9))) (.S 3 5 (.S
  4 7 (.S 7 8 (.L [3,7]) (.C 9)) (.C 5)) (.C 9))) (.C 3)) (.C 3)))) T3M34_12))) (.S 5 8 (.S 3 8
  (.S 4 8 (.L [2,8]) (.S 3 4 (.S 7 8 (.S 3 9 (.L [3,8]) (.S 8 9 (.L [3,8]) (.S 6 7 (.S 6 9 (.S 5 6
  (.L [3,6]) (.S 3 5 (.L [3,6]) (.S 4 5 (.S 5 9 (.S 6 8 (.L [5,8]) (.C 7)) (.C 7)) (.C 7)))) (.S 4
  7 (.S 5 9 (.S 4 5 (.S 5 6 (.L [5,6]) (.S 6 8 (.L [5,8]) (.C 7))) (.S 5 6 (.S 5 7 (.L [1,5]) (.S
  3 5 (.S 4 9 (.S 7 9 (.L [5,9]) (.C 8)) (.C 8)) (.C 8))) (.C 7))) (.C 7)) (.C 5))) (.C 5)))) (.S
  5 7 (.S 5 9 (.S 5 6 (.L [1,5]) (.S 3 9 (.S 4 9 (.L [2,9]) (.S 7 9 (.L [3,9]) (.S 6 7 (.S 3 5 (.L
  [3,6]) (.S 4 5 (.S 6 8 (.L [5,8]) (.C 9)) (.C 9))) (.C 5)))) (.S 6 9 (.S 3 5 (.S 6 7 (.L [3,6])
  (.S 4 5 (.L [5,9]) (.C 9))) (.S 4 5 (.S 6 8 (.L [5,8]) (.C 9)) (.C 9))) (.C 5)))) (.S 4 5 (.S 8
  9 (.S 5 6 (.L [5,8]) (.S 6 8 (.L [5,8]) (.S 3 5 (.S 6 7 (.S 7 9 (.L [5,7]) (.S 6 9 (.L [3,6])
  (.S 3 9 (.L [3,6]) (.C 5)))) (.C 9)) (.C 9)))) (.S 3 5 (.S 7 9 (.S 3 9 (.L [3,9]) (.S 6 7 (.L
  [5,7]) (.C 5))) (.C 6)) (.C 6))) (.S 3 5 (.S 4 7 (.S 7 9 (.S 3 9 (.L [3,9]) (.S 6 7 (.L [5,7])
  (.S 5 6 (.L [5,7]) (.C 9)))) (.C 6)) (.C 3)) (.C 6)))) (.S 6 7 (.S 6 9 (.S 5 6 (.L [3,6]) (.S 3
  5 (.L [3,6]) (.C 9))) (.S 3 9 (.S 5 6 (.L [3,6]) (.S 3 5 (.L [3,6]) (.C 9))) (.C 5))) (.C 9))))
  (.S 3 9 (.S 4 9 (.S 5 9 (.L [2,9]) (.S 7 9 (.S 3 5 (.L [3,9]) (.S 4 5 (.S 6 9 (.S 8 9 (.L [4,9])
  (.C 6)) (.C 8)) (.C 8))) (.S 4 5 (.S 6 9 (.S 8 9 (.S 4 7 (.L [4,9]) (.S 5 6 (.S 5 7 (.L [5,6])
  (.S 6 7 (.L [5,6]) (.C 8))) (.C 8))) (.C 6)) (.C 8)) (.C 8)))) (.C 5)) (.C 5)))) (.S 3 4 (.S 5 9
  T3M34_14 T3M34_15) (.S 3 9 (.S 4 9 (.S 5 9 (.L [2,9]) (.S 3 5 (.S 7 9 (.S 8 9 (.L [3,9]) (.S 4 5
  (.S 6 9 (.S 4 8 (.L [4,9]) (.S 5 6 (.S 5 7 (.L [5,6]) (.C 6)) (.C 7))) (.C 7)) (.C 7))) (.S 4 5
  (.S 6 9 (.S 4 7 (.S 8 9 (.L [4,9]) (.S 4 8 (.L [4,9]) (.C 6))) (.S 5 6 (.S 5 7 (.L [5,6]) (.S 6
  7 (.L [5,6]) (.C 8))) (.C 8))) (.C 8)) (.C 8))) (.S 4 5 (.S 5 6 (.S 6 9 (.S 5 7 (.L [5,6]) (.S 6
  7 (.L [5,6]) (.C 9))) (.C 8)) (.C 9)) (.C 8)))) (.C 5)) (.C 5)))) (.S 3 9 (.S 4 9 (.S 5 9 (.L
  [2,9]) (.S 4 5 (.S 3 5 (.S 7 9 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 4 8 (.S 6 9 (.L [4,9])
  (.S 3 4 (.S 6 8 (.S 6 7 (.L [3,6]) (.S 7 8 (.L [4,8]) (.S 4 7 (.L [4,8]) (.C 3)))) (.C 7)) (.C
  7))) (.S 6 8 (.S 7 8 (.S 5 7 (.S 6 7 (.L [5,7]) (.S 5 6 (.L [5,7]) (.C 9))) (.S 3 4 (.S 6 7 (.L
  [3,6]) (.C 9)) (.C 6))) (.C 6)) (.C 7))))) (.S 4 7 (.S 6 9 (.S 4 8 (.L [4,9]) (.S 8 9 (.L [4,9])
  (.S 3 4 (.S 7 8 (.S 6 7 (.L [4,7]) (.S 3 8 (.L [3,8]) (.S 5 6 (.S 5 7 (.S 6 8 (.L [5,6]) (.C 7))
  (.C 9)) (.C 9)))) (.C 6)) (.C 6)))) (.S 3 4 (.S 6 7 (.S 3 8 (.L [3,6]) (.S 6 8 (.L [3,6]) (.S 4
  8 (.L [4,7]) (.S 7 8 (.L [4,7]) (.C 9))))) (.C 8)) (.C 8))) (.S 6 8 (.S 7 8 (.S 3 4 (.S 4 8 (.L
  [4,8]) (.S 3 8 (.L [3,8]) (.C 6))) (.S 3 8 (.S 4 8 (.L [3,8]) (.C 6)) (.C 6))) (.C 6)) (.C 3))))
  (.S 5 6 (.S 6 7 (.S 3 4 (.S 6 8 (.L [3,6]) (.S 3 8 (.L [3,6]) (.S 4 7 (.S 4 8 (.L [4,7]) (.S 7 8
  (.L [4,7]) (.C 9))) (.C 9)))) (.S 6 8 (.S 6 9 (.L [5,6]) (.C 8)) (.C 9))) (.S 6 8 (.S 6 9 (.S 5
  7 (.L [5,6]) (.S 4 8 (.S 4 7 (.L [4,9]) (.S 7 9 (.L [4,9]) (.C 8))) (.C 9))) (.C 8)) (.C 9)))
  (.C 4))) (.S 4 7 (.S 5 7 (.S 3 5 (.S 7 9 (.S 3 8 (.L [3,9]) (.S 8 9 (.L [3,9]) (.S 3 4 (.S 6 8
  (.S 6 7 (.L [3,6]) (.S 5 6 (.S 7 8 (.L [5,7]) (.C 9)) (.C 9))) (.C 7)) (.C 7)))) (.S 3 4 (.S 6 7
  (.S 3 8 (.L [3,6]) (.S 6 8 (.L [3,6]) (.S 4 8 (.L [4,7]) (.S 7 8 (.L [4,7]) (.C 9))))) (.C 8))
  (.C 8))) (.S 3 4 (.S 5 6 (.S 6 7 (.S 3 8 (.L [3,6]) (.S 6 8 (.L [3,6]) (.C 7))) (.C 9)) (.C 4))
  (.C 9))) (.C 3)) (.C 3)))) T3M34_17) (.S 3 4 (.S 3 5 (.S 6 7 (.S 6 9 (.S 6 8 (.L [3,6]) (.S 3 8
  (.L [3,6]) (.S 4 7 (.S 4 9 (.S 4 8 (.S 5 7 (.L [4,7]) (.S 4 5 (.L [4,7]) (.C 9))) (.S 7 8 (.S 5
  7 (.L [4,7]) (.S 4 5 (.L [4,7]) (.C 9))) (.C 9))) (.S 4 5 (.S 5 9 (.S 7 9 (.S 8 9 (.L [5,9]) (.C
  7)) (.C 5)) (.C 7)) (.C 7))) (.S 4 5 (.S 4 9 (.S 5 7 (.S 7 8 (.S 7 9 (.L [5,7]) (.C 5)) (.C 9))
  (.C 9)) (.C 5)) (.C 9))))) (.S 8 9 (.S 7 8 (.S 3 8 (.L [3,8]) (.S 5 6 (.S 5 9 (.S 4 5 (.S 6 8
  (.L [5,6]) (.S 5 7 (.L [5,7]) (.S 7 9 (.L [5,9]) (.S 4 7 (.S 4 9 (.L [4,7]) (.C 5)) (.C 9)))))
  (.S 4 9 (.S 5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.C 8))) (.C 7))) (.S 4 5 (.S 4 8 (.S 6 8 (.L
  [4,8]) (.C 7)) (.C 7)) (.C 7))) (.S 4 5 (.S 4 8 (.S 6 8 (.L [4,8]) (.C 7)) (.C 7)) (.C 7)))) (.S
  4 8 (.S 5 6 (.S 4 7 (.S 4 5 (.S 6 8 (.L [4,8]) (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.S 3 8 (.S
  5 7 (.S 5 9 (.L [5,9]) (.C 8)) (.C 3)) (.C 5))))) (.S 5 7 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7])
  (.C 6))) (.S 4 9 (.S 5 9 (.S 7 9 (.L [5,9]) (.C 8)) (.C 8)) (.C 8)))) (.S 3 8 (.S 5 9 (.S 4 5
  (.S 6 8 (.L [5,6]) (.S 5 7 (.L [5,9]) (.S 7 9 (.L [5,9]) (.C 6)))) (.S 4 9 (.S 5 7 (.L [5,9])
  (.S 7 9 (.L [5,9]) (.C 8))) (.C 6))) (.C 3)) (.C 5))) (.C 4)) (.C 5))) (.S 4 5 (.S 6 8 (.S 5 6
  (.S 5 9 (.L [5,6]) (.S 4 8 (.S 4 9 (.S 4 7 (.L [4,7]) (.S 7 8 (.L [4,8]) (.C 3))) (.C 7)) (.C
  7))) (.S 4 8 (.S 4 9 (.S 7 8 (.L [4,8]) (.C 4)) (.C 7)) (.C 7))) (.C 7)) (.C 7)))) (.S 5 6 (.S 7
  8 (.S 8 9 (.S 3 8 (.L [3,8]) (.S 5 7 (.S 4 5 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.S 6 9 (.S 6
  8 (.L [5,6]) (.S 4 7 (.S 4 9 (.L [4,9]) (.C 7)) (.C 5))) (.C 8)))) (.S 4 7 (.S 5 9 (.L [5,7])
  (.S 7 9 (.L [5,7]) (.C 8))) (.C 9))) (.S 4 5 (.S 4 8 (.S 6 8 (.L [4,8]) (.C 9)) (.C 9)) (.C
  9)))) (.S 4 8 (.S 4 9 (.S 6 8 (.S 4 5 (.L [4,8]) (.S 6 9 (.S 5 9 (.S 4 7 (.L [4,9]) (.S 7 9 (.L
  [4,9]) (.C 6))) (.S 4 7 (.S 5 7 (.S 7 9 (.L [5,7]) (.C 8)) (.C 8)) (.C 8))) (.C 7))) (.S 6 9 (.S
  4 7 (.S 5 9 (.L [4,9]) (.S 4 5 (.L [4,9]) (.S 3 8 (.S 5 7 (.S 7 9 (.L [5,7]) (.C 8)) (.C 8)) (.C
  7)))) (.S 7 9 (.S 4 5 (.L [4,9]) (.S 5 9 (.L [4,9]) (.C 8))) (.S 3 8 (.S 4 5 (.S 5 7 (.S 5 9 (.L
  [5,7]) (.C 3)) (.C 8)) (.C 6)) (.C 5)))) (.C 7))) (.S 3 8 (.S 5 7 (.S 4 5 (.S 5 9 (.L [5,7]) (.S
  7 9 (.L [5,7]) (.C 6))) (.S 4 7 (.S 5 9 (.L [5,7]) (.S 7 9 (.L [5,7]) (.C 8))) (.C 6))) (.C 3))
  (.C 5))) (.C 5))) (.S 4 5 (.S 6 8 (.S 5 7 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.S 4 7 (.S 4 8
  (.S 4 9 (.L [4,8]) (.S 8 9 (.L [4,8]) (.C 7))) (.C 5)) (.C 3)))) (.S 4 7 (.S 4 8 (.S 4 9 (.L
  [4,8]) (.S 8 9 (.L [4,8]) (.C 3))) (.C 9)) (.C 9))) (.C 9)) (.C 9))) (.S 6 9 (.S 8 9 (.S 7 8 (.S
  3 8 (.L [3,8]) (.S 4 5 (.S 4 8 (.S 6 8 (.L [4,8]) (.C 9)) (.C 9)) (.C 9))) (.S 4 5 (.S 4 7 (.S 4
  9 (.L [4,9]) (.S 4 8 (.S 6 8 (.L [4,8]) (.C 9)) (.C 9))) (.C 9)) (.C 9))) (.C 4)) (.C 8)))) (.S
  5 6 (.S 6 8 (.S 6 7 (.S 6 9 (.L [3,6]) (.S 4 5 (.S 5 9 (.L [5,6]) (.S 4 7 (.S 4 8 (.S 4 9 (.L
  [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.C 7)) (.C 8))) (.C 7))) (.S 4 5 (.S 5 7 (.S 6 9 (.L [5,6])
  (.S 5 9 (.L [5,6]) (.C 8))) (.S 4 8 (.S 4 9 (.S 4 7 (.L [4,8]) (.S 7 8 (.L [4,8]) (.C 9))) (.C
  8)) (.C 9))) (.C 9))) (.S 6 7 (.S 6 9 (.S 3 8 (.L [3,6]) (.S 4 7 (.S 4 9 (.S 4 8 (.S 5 7 (.L
  [4,7]) (.S 4 5 (.L [4,7]) (.C 9))) (.S 7 8 (.S 5 7 (.L [4,7]) (.S 4 5 (.L [4,7]) (.C 9))) (.C
  9))) (.C 7)) (.C 9))) (.C 7)) (.C 9))) (.C 4))) (.S 3 8 (.S 4 8 (.S 3 5 (.S 7 8 (.S 8 9 (.L
  [3,8]) (.S 4 5 (.S 6 8 (.S 4 9 (.L [4,8]) (.S 5 6 (.S 5 7 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6])
  (.C 7))) (.C 6)) (.C 7))) (.C 7)) (.C 7))) (.S 4 5 (.S 6 8 (.S 4 7 (.S 8 9 (.L [4,8]) (.S 4 9
  (.L [4,8]) (.C 6))) (.S 5 6 (.S 5 9 (.S 5 7 (.L [5,6]) (.S 6 7 (.L [5,6]) (.C 9))) (.C 6)) (.C
  9))) (.C 9)) (.C 9))) (.S 4 5 (.S 5 6 (.S 6 8 (.S 4 7 (.S 4 9 (.L [4,8]) (.S 8 9 (.L [4,8]) (.C
  6))) (.S 7 8 (.S 8 9 (.L [4,8]) (.S 4 9 (.L [4,8]) (.C 6))) (.C 6))) (.C 9)) (.C 8)) (.C 9)))
  (.C 5)) (.C 5))))))) (.S 4 7 (.S 5 7 (.S 3 7 (.L [2,7]) (.S 4 8 (.S 4 9 (.S 4 6 (.L [1,4]) (.S 5
  8 (.S 3 8 (.L [2,8]) (.S 5 9 (.S 3 9 (.L [2,9]) (.S 5 6 (.L [1,5]) (.S 3 4 (.S 6 7 (.L [4,7])
  (.S 6 8 (.L [4,8]) (.C 9))) (.C 5)))) (.S 3 5 (.S 3 4 (.S 6 7 (.L [4,7]) (.S 6 8 (.L [4,8]) (.S
  5 6 (.S 7 9 (.L [5,7]) (.S 8 9 (.L [5,8]) (.S 4 5 (.S 6 9 (.L [4,9]) (.C 8)) (.C 8)))) (.C 9))))
  (.S 3 9 (.S 7 9 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.S 6 8 (.S 8 9 (.L [5,8]) (.C 4)) (.C
  9)))) (.S 4 5 (.S 6 9 (.L [4,9]) (.C 8)) (.C 8))) (.C 5))) (.C 4)))) (.S 5 9 (.S 3 9 (.L [2,9])
  (.S 3 5 (.S 3 4 (.S 6 7 (.L [4,7]) (.S 6 9 (.L [4,9]) (.S 5 6 (.S 7 8 (.L [5,7]) (.S 8 9 (.L
  [5,9]) (.S 4 5 (.S 6 8 (.L [4,8]) (.C 9)) (.C 9)))) (.C 8)))) (.S 3 8 (.S 7 8 (.S 5 6 (.L [5,7])
  (.S 6 7 (.L [5,7]) (.S 6 8 (.S 8 9 (.L [3,8]) (.C 4)) (.C 9)))) (.S 4 5 (.S 6 8 (.L [4,8]) (.C
  9)) (.C 9))) (.C 5))) (.C 4))) (.S 3 5 (.S 6 8 (.S 4 5 (.S 3 8 (.L [4,8]) (.S 3 4 (.L [4,8]) (.S
  3 9 (.S 6 9 (.L [4,9]) (.C 7)) (.C 5)))) (.S 6 7 (.S 3 4 (.L [4,7]) (.S 7 8 (.S 7 9 (.L [5,7])
  (.C 8)) (.C 9))) (.S 7 8 (.S 7 9 (.S 5 6 (.L [5,7]) (.S 3 8 (.S 3 9 (.L [3,8]) (.C 8)) (.C 9)))
  (.C 8)) (.C 9)))) (.S 6 9 (.S 7 9 (.S 3 9 (.S 4 5 (.L [4,9]) (.S 3 8 (.L [3,9]) (.S 8 9 (.L
  [3,9]) (.C 7)))) (.S 3 4 (.S 4 5 (.L [4,9]) (.C 7)) (.C 7))) (.C 4)) (.C 7))) (.C 4)))))
  T3M34_18) (.S 3 4 (.S 5 9 T3M34_19 T3M34_20) (.S 3 9 (.S 4 9 (.S 5 9 (.L [2,9]) (.S 3 5 (.S 8 9
  (.S 4 5 (.S 6 9 (.L [4,9]) (.S 4 6 (.L [4,9]) (.S 5 8 (.S 5 6 (.L [5,8]) (.S 6 8 (.L [5,8]) (.C
  7))) (.C 7)))) (.S 6 9 (.S 7 9 (.L [3,9]) (.C 6)) (.C 7))) (.S 6 9 (.S 7 9 (.S 3 8 (.L [3,9])
  (.S 5 6 (.S 5 8 (.L [5,7]) (.S 7 8 (.L [5,7]) (.C 6))) (.C 7))) (.C 6)) (.C 7))) (.S 3 8 (.S 4 5
  (.S 5 8 (.S 8 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 8))) (.C 7)) (.C 9)) (.C 7)) (.C 4))))
  (.C 5)) (.C 5))))) (.S 4 8 (.S 4 9 (.S 4 6 (.L [1,4]) (.S 5 8 (.S 3 8 (.L [2,8]) (.S 5 9 (.S 3 9
  (.L [2,9]) (.S 3 5 (.S 3 4 (.S 6 8 (.L [4,8]) (.S 6 9 (.L [4,9]) (.S 5 6 (.S 7 8 (.L [5,8]) (.S
  7 9 (.L [5,9]) (.S 4 5 (.S 6 7 (.L [4,7]) (.C 9)) (.C 9)))) (.C 7)))) (.S 3 7 (.S 7 8 (.S 5 6
  (.L [5,8]) (.S 6 8 (.L [5,8]) (.S 6 7 (.S 7 9 (.L [3,7]) (.C 4)) (.C 9)))) (.S 4 5 (.S 6 7 (.L
  [4,7]) (.C 9)) (.C 9))) (.C 5))) (.C 4))) (.S 3 5 (.S 6 7 (.S 4 5 (.S 3 7 (.L [4,7]) (.S 3 4 (.L
  [4,7]) (.S 3 9 (.S 6 9 (.L [4,9]) (.C 8)) (.C 5)))) (.S 6 8 (.S 3 4 (.L [4,8]) (.S 7 8 (.S 8 9
  (.L [5,8]) (.C 7)) (.C 9))) (.S 7 8 (.S 8 9 (.S 5 6 (.L [5,8]) (.S 3 7 (.S 3 9 (.L [3,7]) (.C
  7)) (.C 9))) (.C 7)) (.C 9)))) (.S 6 9 (.S 8 9 (.S 3 9 (.S 4 5 (.L [4,9]) (.S 3 7 (.L [3,9]) (.S
  7 9 (.L [3,9]) (.C 8)))) (.S 3 4 (.S 4 5 (.L [4,9]) (.C 8)) (.C 8))) (.C 4)) (.C 8))) (.C 4))))
  (.S 5 9 (.S 3 9 (.L [2,9]) (.S 3 5 (.S 6 7 (.S 4 5 (.S 3 7 (.L [4,7]) (.S 3 4 (.L [4,7]) (.S 3 8
  (.S 6 8 (.L [4,8]) (.C 9)) (.C 5)))) (.S 6 9 (.S 3 4 (.L [4,9]) (.S 7 9 (.S 8 9 (.L [5,9]) (.C
  7)) (.C 8))) (.S 7 9 (.S 8 9 (.S 5 6 (.L [5,9]) (.S 3 7 (.S 3 8 (.L [3,7]) (.C 7)) (.C 8))) (.C
  7)) (.C 8)))) (.S 6 8 (.S 8 9 (.S 3 8 (.S 4 5 (.L [4,8]) (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8])
  (.C 9)))) (.S 3 4 (.S 4 5 (.L [4,8]) (.C 9)) (.C 9))) (.C 4)) (.C 9))) (.C 4))) (.S 3 5 (.S 4 5
  (.S 6 7 (.S 3 7 (.L [4,7]) (.S 3 4 (.L [4,7]) (.S 6 8 (.S 3 8 (.L [4,8]) (.S 3 9 (.S 6 9 (.L
  [4,9]) (.C 8)) (.C 5))) (.C 9)))) (.S 6 8 (.S 3 8 (.L [4,8]) (.S 3 4 (.L [4,8]) (.C 9))) (.C
  9))) (.C 3)) (.C 4))))) (.S 3 8 (.S 5 8 (.L [2,8]) (.S 3 5 (.S 4 5 (.S 8 9 (.S 6 8 (.L [4,8])
  (.S 4 6 (.L [4,8]) (.S 6 7 (.S 7 9 (.S 3 7 (.L [3,7]) (.S 3 4 (.L [4,7]) (.C 9))) (.C 3)) (.C
  9)))) (.S 3 9 (.S 6 8 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.S 3 4 (.S 7 9 (.S 6 9 (.L [3,9])
  (.S 6 7 (.L [4,7]) (.S 4 6 (.L [4,7]) (.C 3)))) (.C 6)) (.C 6)))) (.S 3 4 (.S 6 9 (.S 4 6 (.L
  [4,6]) (.S 7 9 (.L [3,9]) (.C 3))) (.C 7)) (.C 7))) (.S 6 7 (.S 7 9 (.S 3 7 (.L [3,7]) (.S 3 4
  (.L [4,7]) (.C 6))) (.C 6)) (.C 4)))) (.S 4 6 (.S 5 6 (.S 6 9 (.S 3 4 (.L [4,6]) (.S 6 7 (.S 6 8
  (.L [5,6]) (.C 7)) (.C 8))) (.S 6 7 (.S 6 8 (.S 5 9 (.L [5,6]) (.S 3 7 (.S 3 9 (.L [3,7]) (.S 7
  9 (.L [3,7]) (.C 8))) (.C 8))) (.C 7)) (.C 8))) (.C 3)) (.C 3))) (.S 3 9 (.S 5 9 (.S 4 5 (.S 8 9
  (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.S 6 7 (.S 7 9 (.S 6 9 (.L [5,9]) (.S 5 6 (.L [5,9]) (.C
  7))) (.C 3)) (.C 9)))) (.S 3 4 (.S 6 9 (.S 4 6 (.L [4,6]) (.S 7 9 (.L [3,9]) (.S 3 7 (.L [3,9])
  (.C 8)))) (.C 7)) (.C 7))) (.S 3 4 (.S 4 6 (.S 5 6 (.S 6 9 (.L [4,6]) (.C 8)) (.C 3)) (.C 9))
  (.C 8))) (.C 4)) (.C 4)))) (.S 3 5 T3M34_21 (.S 3 9 (.S 5 9 (.S 3 4 (.S 7 9 (.S 4 5 (.S 4 6 (.L
  [4,7]) (.S 6 7 (.L [4,7]) (.S 6 8 (.S 8 9 (.L [4,8]) (.S 3 7 (.S 5 8 (.S 5 6 (.L [5,9]) (.S 6 9
  (.L [5,9]) (.C 8))) (.C 7)) (.C 5))) (.C 9)))) (.S 6 9 (.S 8 9 (.L [3,9]) (.C 6)) (.C 8))) (.S 6
  9 (.S 8 9 (.S 3 7 (.L [3,9]) (.S 4 6 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6]) (.C 8))) (.C 8))) (.C
  6)) (.C 8))) (.S 3 7 (.S 4 5 (.S 7 9 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.C 9))) (.C 8)) (.C
  8)) (.C 5))) (.C 4)) (.C 4))))) (.S 3 9 (.S 4 9 (.S 5 9 (.L [2,9]) (.S 3 5 (.S 4 5 (.S 8 9 (.S 6
  9 (.L [4,9]) (.S 4 6 (.L [4,9]) (.S 6 7 (.S 7 8 (.S 3 7 (.L [3,7]) (.S 3 4 (.L [4,7]) (.C 8)))
  (.C 3)) (.C 8)))) (.S 3 8 (.S 6 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.S 3 4 (.S 7 8 (.S 6 8
  (.L [3,8]) (.S 6 7 (.L [4,7]) (.S 4 6 (.L [4,7]) (.C 3)))) (.C 6)) (.C 6)))) (.S 3 4 (.S 6 8 (.S
  4 6 (.L [4,6]) (.S 7 8 (.L [3,8]) (.C 3))) (.C 7)) (.C 7))) (.S 6 7 (.S 7 8 (.S 3 7 (.L [3,7])
  (.S 3 4 (.L [4,7]) (.C 6))) (.C 6)) (.C 4)))) (.S 4 6 (.S 5 6 (.S 6 8 (.S 3 4 (.L [4,6]) (.S 6 7
  (.S 6 9 (.L [5,6]) (.C 7)) (.C 9))) (.S 6 7 (.S 6 9 (.S 5 8 (.L [5,6]) (.S 3 7 (.S 3 8 (.L
  [3,7]) (.S 7 8 (.L [3,7]) (.C 9))) (.C 9))) (.C 7)) (.C 9))) (.C 3)) (.C 3))) (.S 3 8 (.S 5 8
  (.S 4 5 (.S 8 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.S 6 7 (.S 7 8 (.S 6 8 (.L [5,8]) (.S 5 6
  (.L [5,8]) (.C 7))) (.C 3)) (.C 8)))) (.S 3 4 (.S 6 8 (.S 4 6 (.L [4,6]) (.S 7 8 (.L [3,8]) (.S
  3 7 (.L [3,8]) (.C 9)))) (.C 7)) (.C 7))) (.S 3 4 (.S 4 6 (.S 5 6 (.S 6 8 (.L [4,6]) (.C 9)) (.C
  3)) (.C 8)) (.C 9))) (.C 4)) (.C 4)))) (.S 4 5 T3M34_23 (.S 4 6 (.S 5 6 (.S 3 4 (.S 6 8 (.S 6 9
  (.L [4,6]) (.S 3 5 (.S 6 7 (.S 5 9 (.L [5,6]) (.S 3 7 (.S 3 8 (.L [3,7]) (.C 7)) (.C 8))) (.C
  8)) (.C 8))) (.S 3 5 (.S 6 7 (.S 5 8 (.S 6 9 (.L [5,6]) (.S 5 9 (.L [5,6]) (.C 7))) (.S 3 7 (.S
  3 8 (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 9))) (.C 9))) (.C 9)) (.C 9))) (.S 3 5 (.S 3 7 (.S 6 7 (.S
  3 8 (.L [3,7]) (.S 7 8 (.L [3,7]) (.C 6))) (.C 9)) (.C 6)) (.C 9))) (.C 3)) (.C 3)))) (.S 3 5
  (.S 3 4 (.S 6 7 T3M34_25 (.S 6 8 (.S 8 9 (.S 3 8 (.S 7 8 (.L [3,8]) (.S 3 7 (.L [3,8]) (.S 4 6
  (.S 4 9 (.S 5 9 (.L [4,9]) (.S 4 5 (.L [4,6]) (.C 6))) (.S 4 5 (.S 6 9 (.L [4,6]) (.C 5)) (.C
  6))) (.C 9)))) (.S 4 6 (.S 4 5 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.S 7 9 (.S 7 8 (.L [4,7])
  (.S 3 7 (.S 5 6 (.S 5 9 (.L [5,9]) (.C 6)) (.C 4)) (.C 5))) (.C 8)))) (.S 5 6 (.S 4 9 (.L [4,6])
  (.S 6 9 (.L [4,6]) (.C 8))) (.C 9))) (.S 4 5 (.S 5 8 (.S 7 8 (.L [5,8]) (.C 9)) (.C 9)) (.C
  9)))) (.S 5 8 (.S 4 6 (.S 4 5 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.S 5 9 (.S 7 8 (.L [5,8])
  (.S 3 7 (.S 5 6 (.S 7 9 (.L [5,9]) (.C 8)) (.C 3)) (.C 5))) (.C 7)))) (.S 7 9 (.S 5 6 (.S 4 9
  (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 8))) (.S 3 8 (.S 4 9 (.S 5 9 (.S 6 9 (.L [5,9]) (.C 7)) (.C
  7)) (.C 8)) (.C 9))) (.C 6))) (.S 3 7 (.S 5 9 (.S 4 5 (.S 7 8 (.L [5,8]) (.S 3 8 (.S 7 9 (.S 5 6
  (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 8))) (.C 6)) (.C 9))) (.S 3 8 (.S 4 9 (.S 7 9 (.S 5 6 (.L
  [5,9]) (.S 6 9 (.L [5,9]) (.C 8))) (.C 6)) (.C 8)) (.C 9))) (.C 3)) (.C 5))) (.C 4))) (.S 4 5
  (.S 7 8 (.S 4 6 (.S 4 9 (.L [4,7]) (.S 7 9 (.L [4,7]) (.S 3 7 (.S 5 6 (.S 5 8 (.S 5 9 (.L [5,8])
  (.S 8 9 (.L [5,8]) (.C 6))) (.C 4)) (.C 3)) (.C 5)))) (.S 5 6 (.S 5 8 (.S 5 9 (.L [5,8]) (.S 8 9
  (.L [5,8]) (.C 3))) (.C 9)) (.C 9))) (.C 9)) (.C 9)))) (.S 3 7 (.S 7 8 (.S 6 7 (.S 7 9 (.L
  [3,7]) (.S 4 5 (.S 4 9 (.L [4,7]) (.S 5 6 (.S 5 8 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.C 8)))
  (.C 6)) (.C 8))) (.C 6))) (.S 4 5 (.S 4 6 (.S 7 9 (.L [4,7]) (.S 4 9 (.L [4,7]) (.C 8))) (.S 5 8
  (.S 5 9 (.S 5 6 (.L [5,8]) (.S 6 8 (.L [5,8]) (.C 9))) (.C 8)) (.C 9))) (.C 9))) (.S 6 7 (.S 7 9
  (.S 3 8 (.L [3,7]) (.S 5 6 (.S 5 9 (.S 5 8 (.S 4 6 (.L [5,6]) (.S 4 5 (.L [5,6]) (.C 9))) (.S 6
  8 (.S 4 6 (.L [5,6]) (.S 4 5 (.L [5,6]) (.C 9))) (.C 9))) (.C 6)) (.C 9))) (.C 6)) (.C 9))) (.C
  5))) (.S 3 8 (.S 5 8 (.S 3 4 (.S 7 8 (.S 6 8 (.S 8 9 (.L [3,8]) (.S 4 5 (.S 5 9 (.L [5,8]) (.S 4
  6 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 7))) (.C 7))) (.C 6))) (.S 4 5 (.S 5 6 (.S 8 9 (.L
  [5,8]) (.S 5 9 (.L [5,8]) (.C 7))) (.S 4 9 (.S 4 6 (.L [4,7]) (.S 6 7 (.L [4,7]) (.C 9))) (.C
  7))) (.C 9))) (.S 6 8 (.S 8 9 (.S 3 7 (.L [3,8]) (.S 4 6 (.S 4 9 (.S 5 6 (.L [4,6]) (.S 4 5 (.L
  [4,6]) (.C 9))) (.C 6)) (.C 9))) (.C 6)) (.C 9))) (.S 3 7 (.S 4 5 (.S 7 8 (.S 4 6 (.S 4 9 (.L
  [4,7]) (.S 7 9 (.L [4,7]) (.C 8))) (.S 6 7 (.S 7 9 (.L [4,7]) (.S 4 9 (.L [4,7]) (.C 8))) (.C
  8))) (.C 9)) (.C 9)) (.C 5))) (.C 4)) (.C 4)))))) (.S 5 8 (.S 3 8 (.S 4 8 (.L [2,8]) (.S 3 4 (.S
  5 9 T3M34_26 T3M34_27) (.S 3 9 (.S 4 9 (.S 5 9 (.L [2,9]) (.S 4 5 (.S 6 9 (.S 3 5 (.S 7 9 (.L
  [3,9]) (.S 3 7 (.L [3,9]) (.S 5 6 (.S 5 7 (.L [5,6]) (.S 6 7 (.L [5,6]) (.C 8))) (.C 8)))) (.S 7
  9 (.S 8 9 (.L [4,9]) (.C 7)) (.C 8))) (.S 7 9 (.S 8 9 (.S 4 6 (.L [4,9]) (.S 5 7 (.S 5 6 (.L
  [5,8]) (.S 6 8 (.L [5,8]) (.C 7))) (.C 8))) (.C 7)) (.C 8))) (.S 3 5 (.S 4 6 (.S 5 6 (.S 6 9 (.S
  3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.C 6))) (.C 8)) (.C 9)) (.C 3)) (.C 8)))) (.C 5)) (.C 5))))
  (.S 3 4 (.S 5 9 T3M34_28 (.S 3 5 (.S 6 7 T3M34_29 (.S 5 7 (.S 6 9 (.S 5 6 (.S 4 5 (.L [5,6]) (.S
  4 6 (.L [5,6]) (.S 3 9 (.S 4 8 (.S 8 9 (.L [5,8]) (.S 4 9 (.S 6 8 (.S 7 8 (.L [4,8]) (.C 6)) (.C
  7)) (.C 7))) (.C 3)) (.C 8)))) (.S 8 9 (.S 3 9 (.S 7 9 (.L [3,9]) (.S 3 7 (.L [3,9]) (.C 8)))
  (.S 4 5 (.S 6 8 (.L [5,8]) (.S 3 7 (.S 4 6 (.S 4 8 (.S 7 8 (.L [4,8]) (.C 9)) (.C 9)) (.C 9))
  (.C 4))) (.C 8))) (.S 3 7 (.S 4 8 (.S 4 9 (.S 7 8 (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.C 9)))
  (.S 4 5 (.S 7 9 (.L [4,9]) (.C 6)) (.C 6))) (.C 5)) (.C 3)) (.C 4)))) (.S 4 5 (.S 7 9 (.S 5 6
  (.L [5,7]) (.S 4 6 (.S 4 9 (.S 4 8 (.L [4,9]) (.S 8 9 (.L [4,9]) (.C 3))) (.C 8)) (.C 8))) (.C
  8)) (.C 8))) (.S 7 8 (.S 8 9 (.S 4 5 (.S 5 6 (.L [5,8]) (.S 6 8 (.L [5,8]) (.S 3 9 (.S 4 6 (.S 4
  8 (.L [4,8]) (.C 9)) (.C 9)) (.C 4)))) (.S 3 9 (.S 4 8 (.S 4 6 (.L [4,8]) (.S 6 8 (.L [4,8]) (.S
  5 6 (.L [5,8]) (.C 9)))) (.C 9)) (.C 8))) (.C 4)) (.C 9)))) (.S 3 7 (.S 5 7 (.S 7 9 (.S 4 5 (.S
  6 7 (.L [5,7]) (.S 5 6 (.L [5,7]) (.S 4 8 (.S 4 9 (.S 4 6 (.L [4,9]) (.S 6 9 (.L [4,9]) (.C 8)))
  (.C 8)) (.C 9)))) (.S 6 7 (.S 7 8 (.L [3,7]) (.C 6)) (.C 8))) (.S 6 7 (.S 7 8 (.S 3 9 (.L [3,7])
  (.S 4 6 (.S 4 8 (.S 4 9 (.L [4,8]) (.S 8 9 (.L [4,8]) (.C 6))) (.C 6)) (.C 8))) (.C 6)) (.C 8)))
  (.C 4)) (.C 4)))) (.S 3 9 (.S 4 9 (.S 5 9 (.L [2,9]) (.S 3 5 (.S 7 9 (.S 6 9 (.S 8 9 (.L [3,9])
  (.S 4 5 (.S 4 8 (.L [4,9]) (.S 5 6 (.S 5 7 (.L [5,6]) (.C 6)) (.C 7))) (.C 6))) (.S 4 5 (.S 4 6
  (.S 8 9 (.L [4,9]) (.S 4 8 (.L [4,9]) (.C 7))) (.S 5 7 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.C
  8))) (.C 8))) (.C 8))) (.S 6 9 (.S 8 9 (.S 3 7 (.L [3,9]) (.S 5 6 (.S 5 7 (.S 4 6 (.L [5,6]) (.S
  4 5 (.L [5,6]) (.C 8))) (.S 6 7 (.S 4 6 (.L [5,6]) (.S 4 5 (.L [5,6]) (.C 8))) (.C 8))) (.C 8)))
  (.C 6)) (.C 8))) (.S 3 7 (.S 4 5 (.S 5 7 (.S 7 9 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.C 9)))
  (.C 8)) (.C 9)) (.C 8)) (.C 4)))) (.C 5)) (.C 5)))) (.S 3 9 (.S 4 9 T3M34_30 (.S 3 4 (.S 4 5 (.S
  6 7 T3M34_34 (.S 5 6 (.S 7 8 (.S 8 9 (.S 4 8 (.S 6 8 (.L [4,8]) (.S 4 6 (.L [4,8]) (.S 5 7 (.S 5
  9 (.L [5,9]) (.S 3 5 (.S 7 9 (.L [5,7]) (.C 3)) (.C 7))) (.C 9)))) (.S 5 7 (.S 5 9 (.L [5,9])
  (.S 3 5 (.S 7 9 (.L [5,7]) (.S 6 9 (.S 6 8 (.L [5,6]) (.S 3 7 (.L [3,9]) (.C 5))) (.C 8))) (.S 3
  7 (.S 7 9 (.L [5,7]) (.C 8)) (.C 9)))) (.S 3 5 (.S 3 8 (.S 6 8 (.L [3,8]) (.C 9)) (.C 9)) (.C
  9)))) (.S 3 8 (.S 6 8 (.S 3 5 (.L [3,8]) (.S 6 9 (.S 5 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9])
  (.C 6))) (.S 3 7 (.S 4 6 (.S 5 7 (.S 7 9 (.L [5,7]) (.C 8)) (.C 8)) (.C 7)) (.C 8))) (.C 7)))
  (.S 6 9 (.S 5 7 (.S 3 7 (.S 5 9 (.L [3,9]) (.S 3 5 (.L [3,9]) (.S 7 9 (.L [5,7]) (.C 8)))) (.S 3
  5 (.S 7 9 (.L [3,9]) (.S 5 9 (.L [5,7]) (.C 4))) (.S 4 6 (.S 4 8 (.S 5 9 (.S 7 9 (.L [3,9]) (.C
  6)) (.C 8)) (.C 9)) (.C 9)))) (.S 4 6 (.S 4 8 (.S 5 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.C
  8))) (.S 3 5 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.C 8))) (.C 8))) (.C 9)) (.C 9))) (.C 7)))
  (.C 5))) (.S 3 5 (.S 6 8 (.S 5 7 (.S 5 9 (.L [5,6]) (.S 6 9 (.L [5,6]) (.S 3 7 (.S 3 8 (.L
  [3,8]) (.C 5)) (.C 4)))) (.S 3 7 (.S 3 8 (.L [3,8]) (.C 9)) (.C 9))) (.C 9)) (.C 9))) (.S 6 9
  (.S 8 9 (.S 5 9 (.S 3 7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.S 5 7 (.L [5,9]) (.C 8)))) (.S 3 5 (.S 3
  7 (.L [3,9]) (.S 7 9 (.L [3,9]) (.C 8))) (.C 8))) (.C 3)) (.C 8)))) (.S 4 6 (.S 5 6 (.S 6 8 (.S
  6 7 (.S 6 9 (.L [4,6]) (.S 3 5 (.S 5 9 (.L [5,6]) (.S 3 7 (.S 3 8 (.L [3,7]) (.C 7)) (.C 8)))
  (.C 7))) (.S 3 5 (.S 5 7 (.S 6 9 (.L [5,6]) (.S 5 9 (.L [5,6]) (.C 8))) (.S 3 8 (.S 3 7 (.L
  [3,8]) (.S 7 8 (.L [3,8]) (.C 9))) (.C 9))) (.C 9))) (.S 6 7 (.S 6 9 (.S 4 8 (.L [4,6]) (.S 3 7
  (.S 3 8 (.S 5 7 (.L [3,7]) (.S 3 5 (.L [3,7]) (.C 9))) (.S 7 8 (.S 5 7 (.L [3,7]) (.S 3 5 (.L
  [3,7]) (.C 9))) (.C 9))) (.C 9))) (.C 7)) (.C 9))) (.C 3)) (.C 3))) (.S 3 8 (.S 4 8 (.S 4 5 (.S
  6 8 (.S 3 5 (.S 7 8 (.L [3,8]) (.S 3 7 (.L [3,8]) (.S 5 6 (.S 5 9 (.S 5 7 (.L [5,6]) (.S 6 7 (.L
  [5,6]) (.C 9))) (.C 6)) (.C 9)))) (.S 7 8 (.S 8 9 (.L [4,8]) (.C 7)) (.C 9))) (.S 7 8 (.S 8 9
  (.S 4 6 (.L [4,8]) (.S 5 7 (.S 5 9 (.S 5 6 (.L [5,9]) (.S 6 9 (.L [5,9]) (.C 7))) (.C 7)) (.C
  9))) (.C 7)) (.C 9))) (.S 3 5 (.S 4 6 (.S 5 6 (.S 6 8 (.S 3 7 (.L [3,8]) (.S 7 8 (.L [3,8]) (.C
  6))) (.C 9)) (.C 8)) (.C 3)) (.C 9))) (.C 5)) (.C 5)))) (.S 3 4 (.S 3 5 (.S 6 7 T3M34_35
  T3M34_36) (.S 3 7 (.S 5 7 (.S 7 8 (.S 6 7 (.S 7 9 (.L [3,7]) (.S 4 5 (.S 5 9 (.L [5,7]) (.S 4 6
  (.S 4 8 (.S 4 9 (.L [4,6]) (.S 6 9 (.L [4,6]) (.C 8))) (.C 6)) (.C 8))) (.C 6))) (.S 4 5 (.S 5 6
  (.S 7 9 (.L [5,7]) (.S 5 9 (.L [5,7]) (.C 8))) (.S 4 8 (.S 4 9 (.S 4 6 (.L [4,8]) (.S 6 8 (.L
  [4,8]) (.C 9))) (.C 8)) (.C 9))) (.C 9))) (.S 6 7 (.S 7 9 (.S 3 8 (.L [3,7]) (.S 4 6 (.S 4 9 (.S
  4 8 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6]) (.C 9))) (.S 6 8 (.S 5 6 (.L [4,6]) (.S 4 5 (.L [4,6])
  (.C 9))) (.C 9))) (.C 6)) (.C 9))) (.C 6)) (.C 9))) (.C 4)) (.C 4))) (.S 3 8 (.S 4 8 (.S 3 5 (.S
  7 8 (.S 6 8 (.S 8 9 (.L [3,8]) (.S 4 5 (.S 4 9 (.L [4,8]) (.S 5 6 (.S 5 7 (.S 5 9 (.L [5,6]) (.S
  6 9 (.L [5,6]) (.C 7))) (.C 6)) (.C 7))) (.C 6))) (.S 4 5 (.S 4 6 (.S 8 9 (.L [4,8]) (.S 4 9 (.L
  [4,8]) (.C 7))) (.S 5 7 (.S 5 9 (.S 5 6 (.L [5,7]) (.S 6 7 (.L [5,7]) (.C 9))) (.C 7)) (.C 9)))
  (.C 9))) (.S 6 8 (.S 8 9 (.S 3 7 (.L [3,8]) (.S 5 6 (.S 5 9 (.S 5 7 (.S 4 6 (.L [5,6]) (.S 4 5
  (.L [5,6]) (.C 9))) (.S 6 7 (.S 4 6 (.L [5,6]) (.S 4 5 (.L [5,6]) (.C 9))) (.C 9))) (.C 6)) (.C
  9))) (.C 6)) (.C 9))) (.S 3 7 (.S 4 5 (.S 5 7 (.S 7 8 (.S 4 6 (.S 4 9 (.L [4,8]) (.S 8 9 (.L
  [4,8]) (.C 7))) (.S 6 8 (.S 8 9 (.L [4,8]) (.S 4 9 (.L [4,8]) (.C 7))) (.C 7))) (.C 9)) (.C 8))
  (.C 9)) (.C 4))) (.C 5)) (.C 5)))))))

def KT3M34 : Fin 10 → Code 2 := ![none, some (false, 0), some (false, 1), some (true, 0), some
  (true, 0), some (true, 0), some (true, 1), some (true, 1), some (true, 1), some (true, 1)]

def YT3M34 : ℕ := 6195750734251066632945333240

def NT3M34 : ℕ := 2478300293703582254217759751

def OT3M34 : List ℕ := [1, 2, 0, 3, 4, 5, 6, 7, 8, 9]

lemma T3M34_ok : T3M34.check 10 3 OT3M34 YT3M34 NT3M34 = true := by decide +kernel

lemma T3M34_Y : ∀ p q : Fin 10, YT3M34.testBit (p * 10 + q) = true →
    known (rM 2) (KT3M34 p) (KT3M34 q) = some true := by decide +kernel

lemma T3M34_N : ∀ p q : Fin 10, NT3M34.testBit (p * 10 + q) = true →
    known (rM 2) (KT3M34 p) (KT3M34 q) = some false := by decide +kernel

def T4P12 : Tree := (.S 4 5 (.L [2,3,5]) (.C 6))

def KT4P12 : Fin 7 → Code 3 := ![none, some (false, 0), some (false, 1), some (false, 2), some
  (true, 0), some (true, 1), some (true, 1)]

def YT4P12 : ℕ := 22162850843760

def NT4P12 : ℕ := 44327537865615

def OT4P12 : List ℕ := [1, 2, 3, 0, 4, 5, 6]

lemma T4P12_ok : T4P12.check 7 4 OT4P12 YT4P12 NT4P12 = true := by decide +kernel

lemma T4P12_Y : ∀ p q : Fin 7, YT4P12.testBit (p * 7 + q) = true →
    known rP (KT4P12 p) (KT4P12 q) = some true := by decide +kernel

lemma T4P12_N : ∀ p q : Fin 7, NT4P12.testBit (p * 7 + q) = true →
    known rP (KT4P12 p) (KT4P12 q) = some false := by decide +kernel

def T4P14 : Tree := (.S 4 5 (.L [2,3,5]) (.S 4 6 (.L [2,3,6]) (.S 4 7 (.L [2,3,7]) (.C 8))))

def KT4P14 : Fin 9 → Code 3 := ![none, some (false, 0), some (false, 1), some (false, 2), some
  (true, 0), some (true, 1), some (true, 1), some (true, 1), some (true, 1)]

def YT4P14 : ℕ := 23658039522653999477232

def NT4P14 : ℕ := 47316079045786235555343

def OT4P14 : List ℕ := [1, 2, 3, 0, 4, 5, 6, 7, 8]

lemma T4P14_ok : T4P14.check 9 4 OT4P14 YT4P14 NT4P14 = true := by decide +kernel

lemma T4P14_Y : ∀ p q : Fin 9, YT4P14.testBit (p * 9 + q) = true →
    known rP (KT4P14 p) (KT4P14 q) = some true := by decide +kernel

lemma T4P14_N : ∀ p q : Fin 9, NT4P14.testBit (p * 9 + q) = true →
    known rP (KT4P14 p) (KT4P14 q) = some false := by decide +kernel

def T4P23 : Tree := (.S 4 5 (.S 4 6 (.L [2,4,6]) (.S 5 7 (.L [2,5,7]) (.S 4 8 (.L [2,4,8]) (.S 4 7
  (.L [2,4,7]) (.C 5))))) (.S 4 6 (.S 5 6 (.L [2,3,6]) (.S 4 7 (.S 4 8 (.L [1,3,4]) (.S 6 8 (.L
  [1,4,6]) (.C 7))) (.S 6 7 (.S 4 8 (.L [1,4,6]) (.S 6 8 (.L [1,4,6]) (.C 7))) (.C 8)))) (.S 5 7
  (.S 4 7 (.L [2,3,7]) (.S 4 8 (.S 5 8 (.L [2,3,8]) (.S 6 8 (.S 7 8 (.L [1,4,8]) (.C 6)) (.C 7)))
  (.C 5))) (.S 6 7 (.S 4 8 (.S 5 8 (.L [2,3,8]) (.S 4 7 (.L [1,4,7]) (.S 5 6 (.S 6 8 (.L [1,5,6])
  (.C 7)) (.C 8)))) (.S 4 7 (.S 7 8 (.L [1,4,7]) (.C 6)) (.C 5))) (.C 8)))))

def KT4P23 : Fin 9 → Code 3 := ![none, some (false, 0), some (false, 1), some (false, 2), some
  (true, 0), some (true, 0), some (true, 1), some (true, 1), some (true, 1)]

def YT4P23 : ℕ := 23658039452285246927344

def NT4P23 : ℕ := 47316079116154988105231

def OT4P23 : List ℕ := [1, 2, 3, 0, 4, 5, 6, 7, 8]

lemma T4P23_ok : T4P23.check 9 4 OT4P23 YT4P23 NT4P23 = true := by decide +kernel

lemma T4P23_Y : ∀ p q : Fin 9, YT4P23.testBit (p * 9 + q) = true →
    known rP (KT4P23 p) (KT4P23 q) = some true := by decide +kernel

lemma T4P23_N : ∀ p q : Fin 9, NT4P23.testBit (p * 9 + q) = true →
    known rP (KT4P23 p) (KT4P23 q) = some false := by decide +kernel

def T4P16 : Tree := (.S 4 5 (.L [2,3,5]) (.S 4 6 (.L [2,3,6]) (.S 4 7 (.L [2,3,7]) (.S 4 8 (.L
  [2,3,8]) (.S 4 9 (.L [2,3,9]) (.C 10))))))

def KT4P16 : Fin 11 → Code 3 := ![none, some (false, 0), some (false, 1), some (false, 2), some
  (true, 0), some (true, 1), some (true, 1), some (true, 1), some (true, 1), some (true, 1), some
  (true, 1)]

def YT4P16 : ℕ := 6493541747850101968229644900550640

def NT4P16 : ℕ := 12987083495700203936582255016622095

def OT4P16 : List ℕ := [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]

lemma T4P16_ok : T4P16.check 11 4 OT4P16 YT4P16 NT4P16 = true := by decide +kernel

lemma T4P16_Y : ∀ p q : Fin 11, YT4P16.testBit (p * 11 + q) = true →
    known rP (KT4P16 p) (KT4P16 q) = some true := by decide +kernel

lemma T4P16_N : ∀ p q : Fin 11, NT4P16.testBit (p * 11 + q) = true →
    known rP (KT4P16 p) (KT4P16 q) = some false := by decide +kernel

def T4P25_0 : Tree := (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 8 (.S 6 9 (.S 6 10 (.S 5 6 (.L
  [1,5,6]) (.S 7 10 (.S 4 8 (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.S 6 7 (.S 7 8 (.S 7 9
  (.L [1,5,7]) (.C 8)) (.C 10)) (.C 8)))) (.S 7 9 (.S 4 9 (.S 8 9 (.L [1,4,9]) (.S 8 10 (.L
  [1,4,10]) (.C 7))) (.S 6 7 (.S 7 8 (.L [1,5,7]) (.C 10)) (.C 10))) (.C 10))) (.S 4 8 (.S 4 9 (.S
  7 8 (.L [1,4,8]) (.C 9)) (.C 8)) (.C 9)))) (.S 7 8 (.S 7 9 (.S 4 8 (.S 4 9 (.L [1,4,8]) (.S 8 9
  (.L [1,4,8]) (.C 7))) (.S 4 9 (.S 8 9 (.L [1,4,9]) (.C 7)) (.C 7))) (.C 8)) (.C 9))) (.S 7 8 (.S
  7 10 (.S 4 8 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L [1,4,8]) (.S 6 10 (.S 9 10 (.L [1,4,10]) (.C 7))
  (.C 7)))) (.S 6 10 (.S 7 9 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 10))) (.C 10)) (.C 7)))
  (.C 8)) (.C 10))) (.S 7 9 (.S 7 10 (.S 7 8 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.S 4 9 (.S
  6 9 (.S 4 8 (.L [1,4,9]) (.S 8 9 (.L [1,4,9]) (.C 10))) (.C 10)) (.C 10)))) (.S 4 9 (.S 6 9 (.S
  4 8 (.L [1,4,9]) (.S 8 9 (.L [1,4,9]) (.C 10))) (.C 10)) (.C 10))) (.C 9)) (.C 10)))) (.S 6 8
  (.S 6 9 (.S 5 6 (.S 5 10 (.L [1,5,6]) (.S 6 10 (.L [1,5,6]) (.S 7 8 (.S 7 9 (.S 7 10 (.L
  [1,5,7]) (.S 4 8 (.S 4 9 (.S 8 10 (.L [1,4,8]) (.C 9)) (.C 8)) (.C 9))) (.C 8)) (.C 9)))) (.S 7
  8 (.S 7 9 (.S 6 7 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.S 4 8 (.S 4 9 (.S 8 10 (.L
  [1,4,8]) (.C 9)) (.C 8)) (.C 9)))) (.S 8 10 (.S 9 10 (.S 4 8 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L
  [1,4,8]) (.C 10))) (.S 4 9 (.S 8 9 (.L [1,4,9]) (.C 10)) (.C 10))) (.C 8)) (.C 9))) (.S 4 8 (.S
  5 10 (.S 6 10 (.S 8 10 (.S 9 10 (.L [1,5,10]) (.C 8)) (.C 6)) (.C 8)) (.C 8)) (.C 10))) (.S 4 9
  (.S 5 10 (.S 6 10 (.S 7 9 (.S 8 10 (.S 9 10 (.L [1,5,10]) (.C 6)) (.C 9)) (.C 10)) (.C 9)) (.C
  9)) (.C 10)))) (.S 7 8 (.S 8 10 (.S 4 8 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L [1,4,8]) (.S 5 10 (.S 7
  9 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 10))) (.C 10)) (.C 7)))) (.S 4 9 (.S 5 10 (.S 7
  9 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 10))) (.C 10)) (.C 7)) (.C 5))) (.C 7)) (.C
  10))) (.S 7 9 (.S 9 10 (.S 4 9 (.S 6 9 (.S 4 8 (.L [1,4,9]) (.S 8 9 (.L [1,4,9]) (.S 5 10 (.S 7
  8 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 10))) (.C 10)) (.C 7)))) (.S 5 10 (.S 7 8 (.S 5
  6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 10))) (.C 10)) (.C 7))) (.S 4 8 (.S 5 10 (.S 7 8 (.S 5 6
  (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 10))) (.C 10)) (.C 7)) (.C 5))) (.C 7)) (.C 10))))

def T4P25_1 : Tree := (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 7 (.S 7 9 (.S 4 7 (.L [1,4,7]) (.S 6 8
  (.S 8 9 (.S 7 8 (.L [1,4,8]) (.S 6 10 (.S 9 10 (.S 7 10 (.L [1,4,10]) (.S 5 6 (.S 5 9 (.L
  [1,5,6]) (.C 6)) (.C 9))) (.C 6)) (.C 9))) (.S 5 6 (.S 6 10 (.S 5 9 (.L [1,5,6]) (.S 6 9 (.L
  [1,5,6]) (.C 10))) (.C 7)) (.C 10))) (.S 5 9 (.S 6 10 (.S 7 10 (.S 9 10 (.L [1,4,10]) (.C 7))
  (.C 9)) (.C 9)) (.C 10)))) (.S 6 8 (.S 6 10 (.S 5 6 (.S 5 9 (.L [1,5,6]) (.S 6 9 (.L [1,5,6])
  (.S 8 9 (.S 4 7 (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.C 10))) (.C 10)))) (.S 5 9 (.S 8 9 (.S 4 7
  (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.C 10))) (.C 10)) (.C 4))) (.C 8)) (.C 10))) (.S 8 9 (.S 9 10
  (.S 6 8 (.S 4 7 (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.S 5 9 (.S 6 10 (.S 7 10 (.L [1,4,10]) (.C
  9)) (.C 9)) (.C 10)))) (.S 5 9 (.S 6 10 (.S 4 7 (.L [1,4,10]) (.S 7 10 (.L [1,4,10]) (.C 9)))
  (.C 9)) (.C 10))) (.C 8)) (.C 10)))) (.S 6 7 (.S 6 8 (.S 7 9 (.S 7 10 (.S 4 7 (.L [1,4,7]) (.S 8
  9 (.S 8 10 (.S 7 8 (.L [1,4,8]) (.S 5 6 (.S 5 9 (.S 5 10 (.L [1,5,6]) (.S 6 10 (.L [1,5,6]) (.C
  9))) (.S 5 10 (.S 6 9 (.L [1,5,6]) (.C 10)) (.C 6))) (.S 5 9 (.S 5 10 (.S 6 9 (.L [1,5,9]) (.C
  10)) (.C 9)) (.C 10)))) (.S 5 6 (.S 5 9 (.S 5 10 (.L [1,5,6]) (.S 6 10 (.L [1,5,6]) (.C 9))) (.C
  6)) (.C 9))) (.S 5 6 (.S 5 10 (.S 5 9 (.L [1,5,6]) (.S 6 9 (.L [1,5,6]) (.C 10))) (.C 6)) (.C
  10)))) (.S 8 9 (.S 8 10 (.S 4 7 (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.S 5 6 (.S 5 9 (.S 5 10 (.L
  [1,5,6]) (.S 6 10 (.L [1,5,6]) (.C 9))) (.C 6)) (.C 9)))) (.S 5 6 (.S 5 9 (.S 5 10 (.L [1,5,6])
  (.S 6 10 (.L [1,5,6]) (.C 9))) (.C 6)) (.C 9))) (.C 6))) (.S 8 10 (.S 8 9 (.S 4 7 (.L [1,4,8])
  (.S 7 8 (.L [1,4,8]) (.S 5 6 (.S 5 10 (.S 5 9 (.L [1,5,6]) (.S 6 9 (.L [1,5,6]) (.C 10))) (.C
  6)) (.C 10)))) (.S 5 6 (.S 5 10 (.S 5 9 (.L [1,5,6]) (.S 6 9 (.L [1,5,6]) (.C 10))) (.C 6)) (.C
  10))) (.C 6))) (.S 7 9 (.S 7 10 (.S 4 7 (.L [1,4,7]) (.S 5 9 (.S 5 10 (.S 8 9 (.S 5 6 (.L
  [1,5,9]) (.S 6 9 (.L [1,5,9]) (.C 10))) (.C 10)) (.C 9)) (.C 10))) (.C 9)) (.C 10))) (.S 8 9 (.S
  8 10 (.S 6 8 (.S 4 7 (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.S 5 9 (.S 5 10 (.S 7 9 (.S 5 6 (.L
  [1,5,9]) (.S 6 9 (.L [1,5,9]) (.C 10))) (.C 10)) (.C 9)) (.C 10)))) (.S 5 9 (.S 5 10 (.S 7 9 (.S
  5 6 (.L [1,5,9]) (.S 6 9 (.L [1,5,9]) (.C 10))) (.C 10)) (.C 9)) (.C 10))) (.C 9)) (.C 10))))

def T4P25_3 : Tree := (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 7 (.S 6 10 (.S 5 6 (.S 5 8 (.L
  [1,5,6]) (.S 6 8 (.L [1,5,6]) (.S 7 9 (.S 9 10 (.S 8 9 (.L [1,5,9]) (.S 4 7 (.S 7 8 (.L [1,4,7])
  (.C 10)) (.C 10))) (.C 7)) (.C 10)))) (.S 9 10 (.S 8 10 (.S 4 7 (.L [1,4,10]) (.S 7 10 (.L
  [1,4,10]) (.S 5 8 (.S 6 8 (.S 7 8 (.L [1,5,8]) (.C 9)) (.C 9)) (.C 9)))) (.S 4 7 (.S 6 9 (.S 7 8
  (.S 7 9 (.L [1,4,7]) (.C 6)) (.C 9)) (.C 7)) (.C 9))) (.S 4 7 (.S 5 8 (.S 6 8 (.S 7 8 (.S 7 9
  (.L [1,4,7]) (.C 8)) (.C 6)) (.C 7)) (.C 7)) (.C 8)))) (.S 7 8 (.S 7 9 (.S 4 7 (.L [1,4,7]) (.S
  5 8 (.S 8 10 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 9))) (.C 8)) (.C
  9))) (.S 8 10 (.S 9 10 (.S 6 10 (.S 4 7 (.L [1,4,10]) (.S 7 10 (.L [1,4,10]) (.S 5 8 (.S 7 8 (.S
  5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 9)))) (.S 5 8 (.S 7 8 (.S 5 6 (.L
  [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 9))) (.C 8)) (.C 9)))) (.S 4 7 (.S 6 7 (.S 7
  8 (.S 7 9 (.S 7 10 (.L [1,4,7]) (.S 5 6 (.S 5 8 (.S 5 10 (.L [1,5,6]) (.S 6 10 (.L [1,5,6]) (.S
  8 10 (.L [1,5,8]) (.C 9)))) (.S 6 8 (.S 5 10 (.L [1,5,6]) (.S 6 10 (.L [1,5,6]) (.C 9))) (.C
  9))) (.S 5 8 (.S 6 8 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 9)))) (.S
  5 6 (.S 5 8 (.S 5 10 (.L [1,5,6]) (.S 6 10 (.L [1,5,6]) (.C 8))) (.S 5 10 (.S 6 8 (.L [1,5,6])
  (.C 10)) (.C 6))) (.S 5 8 (.S 5 10 (.S 6 8 (.L [1,5,8]) (.C 10)) (.C 8)) (.C 10)))) (.S 5 6 (.S
  5 10 (.S 5 8 (.L [1,5,6]) (.S 6 8 (.L [1,5,6]) (.S 7 9 (.S 8 9 (.L [1,5,9]) (.C 10)) (.C 10))))
  (.S 6 10 (.S 5 8 (.L [1,5,6]) (.S 6 8 (.L [1,5,6]) (.C 9))) (.C 9))) (.S 5 10 (.S 6 9 (.S 6 10
  (.S 7 9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L [1,5,9]) (.C 10))) (.C 10)) (.C 9)) (.C 10)) (.C 9))))
  (.S 5 8 (.S 5 10 (.S 7 8 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.S 6 9 (.S 7 9 (.L [1,5,9])
  (.C 10)) (.C 10)))) (.S 7 9 (.S 5 6 (.L [1,5,9]) (.S 6 9 (.L [1,5,9]) (.C 10))) (.C 10))) (.S 7
  8 (.S 7 9 (.S 8 10 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)))
  (.S 5 10 (.S 7 9 (.S 7 10 (.S 8 9 (.S 5 6 (.L [1,5,9]) (.S 6 9 (.L [1,5,9]) (.C 10))) (.C 10))
  (.C 9)) (.C 10)) (.C 9)))) (.C 5)))

def T4P25_2 : Tree := (.S 4 9 (.L [2,3,9]) T4P25_3)

def T4P25_4 : Tree := (.S 6 7 (.S 6 9 (.S 7 8 (.S 7 10 (.S 4 7 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L
  [1,4,7]) (.S 5 6 (.S 5 8 (.S 5 10 (.L [1,5,6]) (.S 6 10 (.L [1,5,6]) (.C 8))) (.S 5 10 (.S 6 8
  (.L [1,5,6]) (.C 10)) (.C 6))) (.S 5 8 (.S 5 10 (.S 6 8 (.S 8 9 (.L [1,5,8]) (.C 10)) (.C 10))
  (.C 8)) (.C 10))))) (.S 4 9 (.S 8 9 (.S 9 10 (.S 7 9 (.L [1,4,9]) (.S 5 6 (.S 5 8 (.S 5 10 (.L
  [1,5,6]) (.S 6 10 (.L [1,5,6]) (.C 8))) (.S 5 10 (.S 6 8 (.L [1,5,6]) (.C 10)) (.C 6))) (.S 5 8
  (.S 5 10 (.S 6 8 (.L [1,5,8]) (.C 10)) (.C 8)) (.C 10)))) (.S 5 6 (.S 5 8 (.S 5 10 (.L [1,5,6])
  (.S 6 10 (.L [1,5,6]) (.C 8))) (.C 6)) (.C 8))) (.S 5 6 (.S 5 10 (.S 5 8 (.L [1,5,6]) (.S 6 8
  (.L [1,5,6]) (.C 10))) (.C 6)) (.C 10))) (.C 5))) (.S 8 9 (.S 5 6 (.S 5 8 (.S 5 10 (.L [1,5,6])
  (.S 6 10 (.L [1,5,6]) (.S 8 10 (.L [1,5,8]) (.C 9)))) (.S 4 9 (.S 6 8 (.S 5 10 (.L [1,5,6]) (.S
  6 10 (.L [1,5,6]) (.C 9))) (.C 9)) (.C 6))) (.S 4 9 (.S 5 8 (.S 6 8 (.S 5 10 (.L [1,5,8]) (.S 8
  10 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 9)) (.C 8))) (.C 6))) (.S 9 10 (.S 5 6 (.S 5 10 (.S 5 8 (.L
  [1,5,6]) (.S 6 8 (.L [1,5,6]) (.S 4 9 (.S 7 10 (.S 8 10 (.L [1,5,10]) (.C 9)) (.C 9)) (.C 10))))
  (.S 4 9 (.S 6 10 (.S 5 8 (.L [1,5,6]) (.S 6 8 (.L [1,5,6]) (.C 9))) (.C 9)) (.C 6))) (.S 4 9 (.S
  5 10 (.S 6 10 (.S 7 10 (.S 5 8 (.L [1,5,10]) (.S 8 10 (.L [1,5,10]) (.C 9))) (.C 9)) (.C 9)) (.C
  9)) (.C 10))) (.C 6))) (.S 7 8 (.S 7 10 (.S 4 7 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L [1,4,7]) (.S 5
  8 (.S 5 10 (.S 8 9 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 10))) (.C 10)) (.C 8)) (.C
  10)))) (.S 4 9 (.S 5 8 (.S 5 10 (.S 8 9 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 10))) (.C
  10)) (.C 8)) (.C 10)) (.C 5))) (.C 8)) (.C 10))) (.S 8 9 (.S 9 10 (.S 4 9 (.S 6 9 (.S 4 7 (.L
  [1,4,9]) (.S 7 9 (.L [1,4,9]) (.S 5 8 (.S 5 10 (.S 7 8 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8])
  (.C 10))) (.C 10)) (.C 8)) (.C 10)))) (.S 5 8 (.S 5 10 (.S 7 8 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L
  [1,5,8]) (.C 10))) (.C 10)) (.C 8)) (.C 10))) (.S 4 7 (.S 5 8 (.S 5 10 (.S 7 8 (.S 5 6 (.L
  [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 10))) (.C 10)) (.C 8)) (.C 10)) (.C 5))) (.C 8)) (.C 10)))

def T4P25 : Tree := (.S 4 5 (.S 4 6 (.L [2,4,6]) (.S 5 7 (.L [2,5,7]) (.S 4 8 (.L [2,4,8]) (.S 5 9
  (.L [2,5,9]) (.S 4 10 (.L [2,4,10]) (.S 4 7 (.L [2,4,7]) (.S 4 9 (.L [2,4,9]) (.C 5)))))))) (.S
  4 6 (.S 5 6 (.L [2,3,6]) (.S 4 7 (.S 5 7 (.L [2,3,7]) (.S 4 8 (.S 5 8 (.L [2,3,8]) (.S 4 9 (.S 4
  10 (.L [1,3,4]) (.S 5 9 (.L [2,3,9]) (.S 6 10 (.L [1,4,6]) (.S 7 10 (.L [1,4,7]) (.S 8 10 (.L
  [1,4,8]) (.C 9)))))) (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 9 (.L [1,4,6]) (.S 7 9 (.L [1,4,7])
  (.S 8 9 (.L [1,4,8]) (.C 10))))) (.S 6 9 (.S 6 10 (.L [1,4,6]) (.S 7 9 (.S 7 10 (.L [1,4,7]) (.S
  5 9 (.S 8 9 (.S 8 10 (.L [1,4,8]) (.C 9)) (.C 7)) (.C 8))) (.C 8))) (.S 7 10 (.S 7 9 (.L
  [1,4,7]) (.S 5 10 (.S 6 10 (.S 8 9 (.S 8 10 (.L [1,4,8]) (.C 7)) (.C 10)) (.C 8)) (.C 8))) (.C
  8)))))) (.S 4 9 (.S 5 9 (.L [2,3,9]) (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 8 (.L [1,4,6]) (.S 7
  8 (.L [1,4,7]) (.S 8 9 (.L [1,4,9]) (.C 10))))) (.S 6 8 (.S 6 10 (.L [1,4,6]) (.S 7 8 (.S 7 10
  (.L [1,4,7]) (.S 5 8 (.S 8 9 (.S 9 10 (.L [1,4,9]) (.C 8)) (.C 7)) (.C 9))) (.C 9))) (.S 7 10
  (.S 7 8 (.L [1,4,7]) (.S 5 10 (.S 6 10 (.S 8 9 (.S 9 10 (.L [1,4,9]) (.C 7)) (.C 10)) (.C 9))
  (.C 9))) (.C 9))))) (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 8 (.S 6 9 (.L [1,4,6]) (.S 7 8 (.S 7 9
  (.L [1,4,7]) (.S 5 8 (.S 8 10 (.S 9 10 (.L [1,4,10]) (.C 8)) (.C 7)) (.C 10))) (.C 10))) (.S 7 9
  (.S 7 8 (.L [1,4,7]) (.S 5 9 (.S 6 9 (.S 8 10 (.S 9 10 (.L [1,4,10]) (.C 7)) (.C 9)) (.C 10))
  (.C 10))) (.C 10)))) (.S 6 8 (.S 6 9 (.S 6 10 (.L [1,4,6]) (.S 7 8 (.S 7 9 (.S 7 10 (.L [1,4,7])
  (.S 5 8 (.S 5 9 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 9))) (.C 8)) (.C 9))) (.C 8))
  (.C 9))) (.S 7 8 (.S 7 10 (.S 7 9 (.L [1,4,7]) (.S 5 8 (.S 5 10 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L
  [1,5,8]) (.C 10))) (.C 8)) (.C 10))) (.C 8)) (.C 10))) (.S 7 9 (.S 7 10 (.S 7 8 (.L [1,4,7]) (.S
  5 9 (.S 5 10 (.S 6 9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L [1,5,9]) (.C 10))) (.C 10)) (.C 9)) (.C
  10))) (.C 9)) (.C 10))))))) (.S 4 8 (.S 5 8 (.L [2,3,8]) (.S 4 9 (.S 5 9 (.L [2,3,9]) (.S 4 10
  (.S 5 10 (.L [2,3,10]) (.S 6 7 (.L [1,4,6]) (.S 7 8 (.L [1,4,8]) (.S 7 9 (.L [1,4,9]) (.C
  10))))) (.S 6 7 (.S 6 10 (.L [1,4,6]) (.S 7 8 (.S 8 10 (.L [1,4,8]) (.S 5 7 (.S 7 9 (.S 9 10 (.L
  [1,4,9]) (.C 7)) (.C 8)) (.C 9))) (.C 9))) (.S 8 10 (.S 7 8 (.L [1,4,8]) (.S 5 10 (.S 6 10 (.S 7
  9 (.S 9 10 (.L [1,4,9]) (.C 8)) (.C 10)) (.C 9)) (.C 9))) (.C 9))))) (.S 4 10 (.S 5 10 (.L
  [2,3,10]) (.S 6 7 (.S 6 9 (.L [1,4,6]) (.S 7 8 (.S 8 9 (.L [1,4,8]) (.S 5 7 (.S 7 10 (.S 9 10
  (.L [1,4,10]) (.C 7)) (.C 8)) (.C 10))) (.C 10))) (.S 8 9 (.S 7 8 (.L [1,4,8]) (.S 5 9 (.S 6 9
  (.S 7 10 (.S 9 10 (.L [1,4,10]) (.C 8)) (.C 9)) (.C 10)) (.C 10))) (.C 10)))) (.S 6 7 (.S 6 9
  (.S 6 10 (.L [1,4,6]) (.S 7 8 (.S 8 9 (.S 8 10 (.L [1,4,8]) (.S 5 7 (.S 5 9 (.S 5 10 (.L
  [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 9))) (.C 7)) (.C 9))) (.C 7)) (.C 9))) (.S 7 8 (.S 8 10 (.S 8
  9 (.L [1,4,8]) (.S 5 7 (.S 5 10 (.S 5 9 (.L [1,5,7]) (.S 7 9 (.L [1,5,7]) (.C 10))) (.C 7)) (.C
  10))) (.C 7)) (.C 10))) (.S 8 9 (.S 8 10 (.S 7 8 (.L [1,4,8]) (.S 5 9 (.S 5 10 (.S 6 9 (.S 5 7
  (.L [1,5,9]) (.S 7 9 (.L [1,5,9]) (.C 10))) (.C 10)) (.C 9)) (.C 10))) (.C 9)) (.C 10)))))) (.S
  5 9 (.S 4 9 (.L [2,3,9]) (.S 5 10 (.S 4 10 (.L [2,3,10]) (.S 6 7 (.S 5 7 (.S 5 8 (.L [1,5,7])
  (.S 7 8 (.L [1,5,7]) (.S 6 9 (.S 8 9 (.L [1,5,9]) (.S 6 8 (.S 6 10 (.L [1,4,6]) (.C 9)) (.C
  10))) (.C 10)))) (.S 6 9 (.S 6 10 (.S 6 8 (.L [1,4,6]) (.S 7 9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L
  [1,5,9]) (.C 10))) (.C 10))) (.S 5 8 (.S 7 9 (.L [1,5,9]) (.C 8)) (.C 9))) (.S 5 8 (.S 6 8 (.S 7
  8 (.L [1,5,8]) (.C 10)) (.C 10)) (.C 10)))) (.S 5 8 (.S 6 8 (.S 5 7 (.L [1,5,8]) (.S 7 8 (.L
  [1,5,8]) (.S 6 9 (.S 7 9 (.L [1,5,9]) (.C 10)) (.C 10)))) (.S 6 9 (.S 5 7 (.L [1,5,9]) (.S 7 9
  (.L [1,5,9]) (.C 10))) (.C 10))) (.S 6 9 (.S 6 10 (.S 8 9 (.S 5 7 (.L [1,5,9]) (.S 7 9 (.L
  [1,5,9]) (.C 10))) (.C 10)) (.C 9)) (.C 10))))) (.S 6 7 (.S 6 8 (.S 6 9 (.S 4 10 (.L [1,4,6])
  (.S 6 10 (.L [1,4,6]) (.S 5 7 (.S 5 8 (.S 7 10 (.L [1,5,7]) (.S 8 10 (.L [1,5,8]) (.C 9))) (.S 7
  8 (.S 7 10 (.L [1,5,7]) (.C 9)) (.C 9))) (.S 5 8 (.S 7 8 (.S 8 10 (.L [1,5,8]) (.C 9)) (.C 9))
  (.C 9))))) (.S 7 10 (.S 8 10 (.S 5 7 (.S 5 8 (.L [1,5,7]) (.S 7 8 (.L [1,5,7]) (.C 10))) (.S 4
  10 (.S 9 10 (.L [1,4,10]) (.C 8)) (.C 8))) (.C 7)) (.C 8))) (.S 7 10 (.S 9 10 (.S 5 7 (.S 5 8
  (.L [1,5,7]) (.S 7 8 (.L [1,5,7]) (.S 4 10 (.S 8 10 (.L [1,4,10]) (.C 9)) (.C 9)))) (.S 4 10 (.S
  8 10 (.L [1,4,10]) (.C 9)) (.C 9))) (.C 7)) (.C 9))) (.S 8 10 (.S 9 10 (.S 4 10 (.S 7 10 (.L
  [1,4,10]) (.S 5 8 (.S 6 8 (.S 5 7 (.L [1,5,8]) (.S 7 8 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 9)))
  (.S 5 8 (.S 6 8 (.S 5 7 (.L [1,5,8]) (.S 7 8 (.L [1,5,8]) (.C 9))) (.C 9)) (.C 9))) (.C 8)) (.C
  9))))) (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 7 (.S 6 8 (.S 4 9 (.L [1,4,6]) (.S 6 9 (.L [1,4,6])
  (.S 7 10 (.S 8 10 (.S 9 10 (.L [1,4,10]) (.S 5 7 (.S 5 8 (.S 7 9 (.L [1,5,7]) (.C 8)) (.C 7))
  (.C 8))) (.C 7)) (.C 8)))) (.S 7 9 (.S 7 10 (.S 5 7 (.S 5 8 (.L [1,5,7]) (.S 7 8 (.L [1,5,7])
  (.S 4 9 (.S 8 9 (.L [1,4,9]) (.C 10)) (.C 10)))) (.S 4 9 (.S 8 9 (.L [1,4,9]) (.C 10)) (.C 10)))
  (.C 9)) (.C 10))) (.S 8 9 (.S 8 10 (.S 4 9 (.S 7 9 (.L [1,4,9]) (.S 7 10 (.L [1,4,10]) (.C 8)))
  (.S 5 8 (.S 6 8 (.S 5 7 (.L [1,5,8]) (.S 7 8 (.L [1,5,8]) (.C 10))) (.C 10)) (.C 10))) (.C 9))
  (.C 10)))) (.S 6 7 (.S 6 8 (.S 6 10 (.S 4 9 (.L [1,4,6]) (.S 6 9 (.L [1,4,6]) (.S 5 7 (.S 5 8
  (.S 5 10 (.S 7 9 (.L [1,5,7]) (.S 8 9 (.L [1,5,8]) (.C 10))) (.S 7 9 (.S 7 10 (.L [1,5,7]) (.C
  8)) (.C 8))) (.S 5 10 (.S 7 8 (.S 7 9 (.L [1,5,7]) (.C 10)) (.C 10)) (.C 7))) (.S 5 8 (.S 5 10
  (.S 7 8 (.S 8 9 (.L [1,5,8]) (.C 10)) (.C 10)) (.C 8)) (.C 10))))) (.S 7 9 (.S 8 9 (.S 4 9 (.S 9
  10 (.L [1,4,9]) (.S 5 7 (.S 5 8 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 8))) (.C 7)) (.C
  8))) (.S 5 7 (.S 5 8 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 8))) (.C 7)) (.C 8))) (.C
  7)) (.C 8))) (.S 7 9 (.S 9 10 (.S 4 9 (.S 8 9 (.L [1,4,9]) (.S 5 7 (.S 5 10 (.S 5 8 (.L [1,5,7])
  (.S 7 8 (.L [1,5,7]) (.C 10))) (.C 7)) (.C 10))) (.S 5 7 (.S 5 10 (.S 5 8 (.L [1,5,7]) (.S 7 8
  (.L [1,5,7]) (.C 10))) (.C 7)) (.C 10))) (.C 7)) (.C 10))) (.S 8 9 (.S 9 10 (.S 4 9 (.S 7 9 (.L
  [1,4,9]) (.S 5 8 (.S 5 10 (.S 6 8 (.S 5 7 (.L [1,5,8]) (.S 7 8 (.L [1,5,8]) (.C 10))) (.C 10))
  (.C 8)) (.C 10))) (.S 5 8 (.S 5 10 (.S 6 8 (.S 5 7 (.L [1,5,8]) (.S 7 8 (.L [1,5,8]) (.C 10)))
  (.C 10)) (.C 8)) (.C 10))) (.C 8)) (.C 10)))))))) (.S 5 7 (.S 4 7 (.L [2,3,7]) (.S 5 8 (.S 4 8
  (.L [2,3,8]) (.S 4 9 (.S 5 9 (.L [2,3,9]) (.S 5 10 (.S 4 10 (.L [2,3,10]) (.S 5 6 (.S 6 9 (.L
  [1,5,6]) (.S 7 9 (.L [1,5,7]) (.S 8 9 (.L [1,5,8]) (.C 10)))) (.S 7 9 (.S 6 7 (.L [1,5,7]) (.S 8
  9 (.S 6 8 (.L [1,5,8]) (.S 6 9 (.S 9 10 (.L [1,4,9]) (.C 8)) (.C 10))) (.C 10))) (.S 6 8 (.S 8 9
  (.L [1,5,8]) (.C 10)) (.C 10))))) (.S 6 9 (.S 6 10 (.S 5 6 (.L [1,5,6]) (.S 7 9 (.S 8 9 (.S 4 10
  (.L [1,4,9]) (.S 9 10 (.L [1,4,9]) (.S 6 7 (.S 7 10 (.L [1,5,7]) (.C 8)) (.C 8)))) (.S 4 10 (.S
  6 7 (.S 7 10 (.L [1,5,7]) (.C 6)) (.C 10)) (.C 7))) (.S 4 10 (.S 6 8 (.S 7 10 (.S 8 10 (.L
  [1,4,10]) (.C 6)) (.C 8)) (.C 10)) (.C 8)))) (.S 7 9 (.S 8 9 (.S 4 10 (.L [1,4,9]) (.S 9 10 (.L
  [1,4,9]) (.S 7 10 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 8))) (.C 8)))) (.C 7)) (.C 8)))
  (.S 7 10 (.S 8 10 (.S 7 9 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.S 4 10 (.S 6 10 (.L
  [1,4,10]) (.C 8)) (.C 8)))) (.S 4 10 (.S 6 10 (.L [1,4,10]) (.C 8)) (.C 8))) (.C 7)) (.C 8)))))
  (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 10 (.S 5 6 (.S 5 9 (.L [1,5,6]) (.S 6 9 (.L [1,5,6]) (.S 7
  10 (.S 7 9 (.L [1,5,7]) (.S 8 9 (.S 8 10 (.L [1,5,8]) (.C 7)) (.C 10))) (.C 8)))) (.S 7 10 (.S 8
  10 (.S 9 10 (.L [1,4,10]) (.S 6 7 (.S 5 9 (.L [1,5,7]) (.S 7 9 (.L [1,5,7]) (.C 8))) (.C 8)))
  (.S 5 9 (.S 6 7 (.L [1,5,7]) (.C 9)) (.C 7))) (.S 5 9 (.S 6 8 (.S 8 10 (.L [1,5,8]) (.C 9)) (.C
  9)) (.C 8)))) (.S 5 9 (.S 7 10 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.S 6 8 (.S 8 10 (.L
  [1,5,8]) (.C 9)) (.C 9)))) (.S 8 10 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.C 9))) (.C 9)))
  (.S 7 9 (.S 7 10 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 8))) (.C 8)) (.C 8))))) (.C 5))))
  (.S 5 9 (.S 4 9 (.L [2,3,9]) (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 8 (.S 6 10 (.S 5 6 (.L
  [1,5,6]) (.S 7 10 (.S 9 10 (.S 4 8 (.L [1,4,10]) (.S 8 10 (.L [1,4,10]) (.S 6 7 (.S 7 8 (.L
  [1,5,7]) (.C 9)) (.C 9)))) (.S 4 8 (.S 6 7 (.S 7 8 (.L [1,5,7]) (.C 6)) (.C 8)) (.C 7))) (.S 4 8
  (.S 6 9 (.S 7 8 (.S 8 9 (.L [1,4,8]) (.C 6)) (.C 9)) (.C 8)) (.C 9)))) (.S 7 8 (.S 8 9 (.S 4 8
  (.L [1,4,8]) (.S 7 10 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 9))) (.C 9))) (.C 7)) (.C
  9))) (.S 7 10 (.S 9 10 (.S 6 10 (.S 4 8 (.L [1,4,10]) (.S 8 10 (.L [1,4,10]) (.S 7 8 (.S 5 6 (.L
  [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 9))) (.C 9)))) (.S 7 8 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L
  [1,5,7]) (.C 9))) (.C 9))) (.C 7)) (.C 9)))) (.S 4 8 (.S 6 8 (.S 5 6 (.S 5 10 (.L [1,5,6]) (.S 6
  10 (.L [1,5,6]) (.S 7 8 (.S 7 10 (.L [1,5,7]) (.S 8 9 (.S 8 10 (.L [1,4,8]) (.C 9)) (.C 7))) (.C
  9)))) (.S 7 8 (.S 8 9 (.S 8 10 (.L [1,4,8]) (.S 6 7 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7])
  (.C 9))) (.C 9))) (.S 5 10 (.S 6 7 (.L [1,5,7]) (.C 10)) (.C 7))) (.S 5 10 (.S 6 9 (.S 8 9 (.L
  [1,5,9]) (.C 10)) (.C 10)) (.C 9)))) (.S 5 10 (.S 7 8 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7])
  (.S 6 9 (.S 8 9 (.L [1,5,9]) (.C 10)) (.C 10)))) (.S 8 9 (.S 5 6 (.L [1,5,9]) (.S 6 9 (.L
  [1,5,9]) (.C 10))) (.C 10))) (.S 7 8 (.S 7 10 (.S 5 6 (.L [1,5,7]) (.S 6 7 (.L [1,5,7]) (.C 9)))
  (.C 9)) (.C 9)))) (.C 5)))) T4P25_0))) (.S 4 8 (.S 5 8 (.L [2,3,8]) (.S 4 9 (.S 5 9 (.L [2,3,9])
  (.S 5 10 (.S 4 10 (.L [2,3,10]) (.S 6 7 (.S 7 10 (.S 4 7 (.L [1,4,7]) (.S 8 10 (.S 9 10 (.S 5 6
  (.L [1,5,10]) (.S 6 10 (.L [1,5,10]) (.S 6 8 (.S 7 8 (.L [1,4,8]) (.C 9)) (.C 9)))) (.S 5 6 (.S
  6 8 (.S 6 9 (.L [1,5,6]) (.C 8)) (.C 7)) (.C 8))) (.S 5 6 (.S 6 8 (.S 6 9 (.L [1,5,6]) (.C 7))
  (.C 9)) (.C 9)))) (.S 6 8 (.S 6 9 (.S 5 6 (.L [1,5,6]) (.S 8 10 (.S 4 7 (.L [1,4,8]) (.S 7 8 (.L
  [1,4,8]) (.C 9))) (.C 9))) (.C 8)) (.C 9))) (.S 8 10 (.S 9 10 (.S 7 10 (.S 5 6 (.L [1,5,10]) (.S
  6 10 (.L [1,5,10]) (.S 6 8 (.S 4 7 (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.C 9))) (.C 9)))) (.S 6 8
  (.S 4 7 (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.C 9))) (.C 9))) (.C 8)) (.C 9)))) (.S 5 6 (.S 6 7
  (.S 4 7 (.S 4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7]) (.S 6 8 (.S 8 10 (.L [1,4,8]) (.S 6 9 (.S 6
  10 (.L [1,5,6]) (.C 9)) (.C 8))) (.C 9)))) (.S 6 8 (.S 6 9 (.S 6 10 (.L [1,5,6]) (.S 7 8 (.S 4
  10 (.L [1,4,8]) (.S 8 10 (.L [1,4,8]) (.C 9))) (.C 9))) (.S 4 10 (.S 7 8 (.L [1,4,8]) (.C 10))
  (.C 8))) (.S 4 10 (.S 6 9 (.S 7 9 (.L [1,4,9]) (.C 10)) (.C 10)) (.C 9)))) (.S 4 10 (.S 6 8 (.S
  4 7 (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.S 6 9 (.S 7 9 (.L [1,4,9]) (.C 10)) (.C 10)))) (.S 6 9
  (.S 4 7 (.L [1,4,9]) (.S 7 9 (.L [1,4,9]) (.C 10))) (.C 10))) (.S 6 8 (.S 6 9 (.S 8 10 (.S 4 7
  (.L [1,4,8]) (.S 7 8 (.L [1,4,8]) (.C 9))) (.C 9)) (.C 8)) (.C 9)))) (.C 4)))) T4P25_1)) (.S 5 9
  T4P25_2 (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 6 7 (.S 6 9 (.S 6 10 (.S 5 6 (.S 5 8 (.L [1,5,6])
  (.S 6 8 (.L [1,5,6]) (.S 4 7 (.S 4 9 (.S 7 8 (.L [1,4,7]) (.S 8 9 (.L [1,4,9]) (.C 10))) (.S 7 8
  (.S 7 9 (.L [1,4,7]) (.C 10)) (.C 10))) (.S 4 9 (.S 7 9 (.S 8 9 (.L [1,4,9]) (.C 10)) (.C 10))
  (.C 10))))) (.S 5 8 (.S 8 10 (.S 4 7 (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.S 6 8 (.S 7
  8 (.S 7 9 (.L [1,4,7]) (.C 8)) (.C 10)) (.C 7)))) (.S 8 9 (.S 4 9 (.S 7 9 (.L [1,4,9]) (.S 7 10
  (.L [1,4,10]) (.C 8))) (.S 6 8 (.S 7 8 (.L [1,5,8]) (.C 10)) (.C 10))) (.C 10))) (.S 4 7 (.S 4 9
  (.S 7 8 (.L [1,4,7]) (.C 9)) (.C 7)) (.C 9))) (.C 4))) (.S 7 8 (.S 8 9 (.S 4 7 (.S 4 9 (.L
  [1,4,7]) (.S 7 9 (.L [1,4,7]) (.C 8))) (.S 4 9 (.S 7 9 (.L [1,4,9]) (.C 8)) (.C 8))) (.C 7)) (.C
  9))) (.S 7 8 (.S 8 10 (.S 4 7 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L [1,4,7]) (.S 5 8 (.S 6 10 (.S 9
  10 (.L [1,4,10]) (.C 8)) (.C 8)) (.C 10)))) (.S 5 8 (.S 6 10 (.S 7 10 (.S 4 9 (.L [1,4,10]) (.S
  9 10 (.L [1,4,10]) (.C 8))) (.C 8)) (.C 8)) (.C 10))) (.C 7)) (.C 10))) (.S 8 9 (.S 8 10 (.S 5 8
  (.S 7 8 (.S 5 6 (.L [1,5,8]) (.S 6 8 (.L [1,5,8]) (.S 4 9 (.S 6 9 (.S 4 7 (.L [1,4,9]) (.S 7 9
  (.L [1,4,9]) (.C 10))) (.C 10)) (.C 10)))) (.S 4 9 (.S 6 9 (.S 4 7 (.L [1,4,9]) (.S 7 9 (.L
  [1,4,9]) (.C 10))) (.C 10)) (.C 10))) (.S 4 9 (.S 5 6 (.S 6 9 (.S 4 7 (.L [1,4,9]) (.S 7 9 (.L
  [1,4,9]) (.C 10))) (.C 10)) (.C 4)) (.C 10))) (.C 9)) (.C 10)))) T4P25_4))))))

def KT4P25 : Fin 11 → Code 3 := ![none, some (false, 0), some (false, 1), some (false, 2), some
  (true, 0), some (true, 0), some (true, 1), some (true, 1), some (true, 1), some (true, 1), some
  (true, 1)]

def YT4P25 : ℕ := 6493541747850101896172050728470512

def NT4P25 : ℕ := 12987083495700204008639849188702223

def OT4P25 : List ℕ := [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]

lemma T4P25_ok : T4P25.check 11 4 OT4P25 YT4P25 NT4P25 = true := by decide +kernel

lemma T4P25_Y : ∀ p q : Fin 11, YT4P25.testBit (p * 11 + q) = true →
    known rP (KT4P25 p) (KT4P25 q) = some true := by decide +kernel

lemma T4P25_N : ∀ p q : Fin 11, NT4P25.testBit (p * 11 + q) = true →
    known rP (KT4P25 p) (KT4P25 q) = some false := by decide +kernel

def T4P34_0 : Tree := (.S 4 9 (.S 4 10 (.L [1,3,4]) (.S 7 10 (.L [1,4,7]) (.S 8 10 (.L [1,4,8])
  (.S 9 10 (.L [1,4,9]) (.S 6 8 (.S 5 8 (.L [2,3,8]) (.S 4 5 (.L [2,4,8]) (.S 7 8 (.S 5 9 (.S 6 9
  (.L [2,3,9]) (.S 5 10 (.L [1,5,7]) (.C 8))) (.S 6 10 (.S 6 9 (.L [1,6,8]) (.S 8 9 (.L [1,6,8])
  (.C 7))) (.C 7))) (.C 9)))) (.S 5 10 (.S 6 9 (.S 5 9 (.L [2,3,9]) (.S 4 5 (.L [2,4,9]) (.S 7 9
  (.S 5 8 (.L [1,5,7]) (.S 7 8 (.L [1,5,7]) (.C 9))) (.C 8)))) (.C 5)) (.C 9))))))) (.S 4 10 (.S 7
  9 (.L [1,4,7]) (.S 8 9 (.L [1,4,8]) (.S 9 10 (.L [1,4,10]) (.S 6 8 (.S 5 8 (.L [2,3,8]) (.S 4 5
  (.L [2,4,8]) (.S 7 8 (.S 5 10 (.S 6 10 (.L [2,3,10]) (.S 5 9 (.L [1,5,7]) (.C 8))) (.S 6 9 (.S 6
  10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.C 7))) (.C 7))) (.C 10)))) (.S 5 9 (.S 6 10 (.S 5 10 (.L
  [2,3,10]) (.S 4 5 (.L [2,4,10]) (.S 7 10 (.S 5 8 (.L [1,5,7]) (.S 7 8 (.L [1,5,7]) (.C 10))) (.C
  8)))) (.C 5)) (.C 10)))))) (.S 6 8 (.S 5 8 (.L [2,3,8]) (.S 4 5 (.L [2,4,8]) (.S 7 9 (.S 7 10
  (.L [1,4,7]) (.S 7 8 (.S 5 10 (.L [1,5,7]) (.S 6 9 (.S 8 10 (.L [1,6,8]) (.S 6 10 (.L [1,6,8])
  (.C 9))) (.S 5 9 (.S 8 9 (.S 9 10 (.L [1,5,9]) (.C 8)) (.C 4)) (.C 8)))) (.S 8 10 (.S 8 9 (.L
  [1,4,8]) (.S 5 10 (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,5,10]) (.S 6 9 (.S 6 10 (.L [1,6,9]) (.C
  4)) (.C 7)))) (.S 6 9 (.S 6 10 (.L [1,6,9]) (.S 9 10 (.L [1,6,9]) (.C 8))) (.C 4)))) (.C 9))))
  (.S 8 9 (.S 8 10 (.L [1,4,8]) (.S 5 9 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.S 6 10 (.S 7
  8 (.L [1,6,8]) (.S 6 9 (.S 7 10 (.L [1,6,10]) (.C 9)) (.C 4))) (.C 7)))) (.S 6 10 (.S 7 8 (.L
  [1,6,8]) (.S 7 10 (.S 6 9 (.L [1,6,10]) (.S 9 10 (.L [1,6,10]) (.C 8))) (.C 9))) (.C 4)))) (.S 7
  8 (.S 5 9 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.S 6 9 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L
  [1,6,8]) (.C 9))) (.C 4)))) (.S 6 9 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.C 4))) (.C
  10))) (.C 10)))))) (.S 7 9 (.S 7 10 (.L [1,4,7]) (.S 8 9 (.S 8 10 (.L [1,4,8]) (.S 5 10 (.S 5 8
  (.L [1,5,7]) (.S 5 9 (.L [1,5,9]) (.S 7 8 (.L [1,5,7]) (.S 4 5 (.S 6 10 (.L [2,5,10]) (.C 9))
  (.C 9))))) (.C 9))) (.C 5))) (.S 8 10 (.S 8 9 (.L [1,4,8]) (.S 5 9 (.S 5 8 (.L [1,5,8]) (.S 5 10
  (.L [1,5,10]) (.S 6 10 (.S 7 10 (.S 6 9 (.L [1,6,10]) (.S 7 8 (.L [1,5,7]) (.C 10))) (.C 5)) (.C
  5)))) (.C 10))) (.C 5))))))

def T4P34_1 : Tree := (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 4 5 (.L [2,4,10]) (.S 4 9 (.S 7 8 (.L
  [1,4,7]) (.S 8 9 (.L [1,4,9]) (.S 8 10 (.L [1,4,10]) (.S 6 8 (.S 7 9 (.S 6 9 (.L [1,6,9]) (.S 5
  8 (.S 7 10 (.L [1,5,7]) (.C 9)) (.C 10))) (.C 10)) (.C 7))))) (.S 7 9 (.S 7 8 (.L [1,4,7]) (.S 6
  9 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9]) (.S 5 8 (.S 7 10 (.L [1,5,7]) (.C 4)) (.C 10)))) (.S
  5 8 (.S 7 10 (.L [1,5,7]) (.S 8 10 (.S 8 9 (.L [1,5,8]) (.S 9 10 (.L [1,4,10]) (.C 7))) (.C 9)))
  (.C 10)))) (.S 9 10 (.S 8 10 (.L [1,4,10]) (.S 6 8 (.S 7 10 (.L [1,6,10]) (.S 7 8 (.S 6 9 (.L
  [1,6,8]) (.S 8 9 (.L [1,6,8]) (.C 10))) (.C 9))) (.C 4))) (.S 6 9 (.S 7 10 (.S 6 8 (.L [1,6,10])
  (.S 8 10 (.L [1,6,10]) (.C 4))) (.C 8)) (.C 8))))))) (.S 5 10 (.S 4 5 (.L [2,5,10]) (.S 5 8 (.S
  7 9 (.L [1,5,7]) (.S 8 9 (.L [1,5,8]) (.S 9 10 (.L [1,5,10]) (.S 6 9 (.S 7 8 (.S 6 8 (.L
  [1,6,8]) (.S 4 9 (.S 7 10 (.L [1,4,7]) (.C 8)) (.C 10))) (.C 10)) (.C 7))))) (.S 7 8 (.S 7 9 (.L
  [1,5,7]) (.S 6 8 (.S 6 9 (.L [1,6,8]) (.S 8 9 (.L [1,6,8]) (.S 4 9 (.S 7 10 (.L [1,4,7]) (.C 5))
  (.C 10)))) (.S 4 9 (.S 7 10 (.L [1,4,7]) (.S 9 10 (.S 8 9 (.L [1,4,9]) (.S 8 10 (.L [1,5,10])
  (.C 7))) (.C 8))) (.C 10)))) (.S 8 10 (.S 9 10 (.L [1,5,10]) (.S 6 9 (.S 7 10 (.L [1,6,10]) (.S
  7 9 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9]) (.C 10))) (.C 8))) (.C 5))) (.S 6 8 (.S 7 10 (.S 6
  9 (.L [1,6,10]) (.S 9 10 (.L [1,6,10]) (.C 5))) (.C 9)) (.C 9)))))) (.S 7 10 (.S 6 8 (.S 6 9 (.L
  [1,6,10]) (.S 9 10 (.L [1,6,10]) (.S 7 8 (.S 8 9 (.L [1,6,8]) (.S 7 9 (.L [1,4,7]) (.S 4 9 (.L
  [1,4,7]) (.C 8)))) (.C 5)))) (.S 8 10 (.S 6 9 (.L [1,6,10]) (.S 9 10 (.L [1,6,10]) (.S 5 8 (.S 8
  9 (.L [1,5,8]) (.C 7)) (.C 7)))) (.S 7 9 (.S 7 8 (.L [1,4,7]) (.S 5 8 (.L [1,5,7]) (.C 9))) (.C
  4)))) (.S 6 8 (.S 6 9 (.S 7 8 (.L [1,6,8]) (.S 7 9 (.L [1,6,9]) (.S 4 9 (.S 4 5 (.L [2,4,9]) (.S
  5 8 (.S 8 9 (.S 8 10 (.L [1,5,8]) (.C 9)) (.C 10)) (.C 9))) (.C 8)))) (.S 4 9 (.S 8 9 (.S 9 10
  (.L [1,4,9]) (.C 8)) (.C 5)) (.C 8))) (.S 5 8 (.S 8 9 (.S 8 10 (.L [1,5,8]) (.C 9)) (.C 4)) (.C
  9))))))

def T4P34_2 : Tree := (.S 4 9 (.S 4 10 (.L [1,3,4]) (.S 7 10 (.L [1,4,7]) (.S 8 10 (.L [1,4,8])
  (.S 9 10 (.L [1,4,9]) (.S 5 8 (.S 6 8 (.L [2,3,8]) (.S 4 6 (.L [2,4,8]) (.S 7 8 (.S 5 9 (.S 6 9
  (.L [2,3,9]) (.S 5 10 (.L [1,5,8]) (.C 7))) (.S 6 10 (.S 6 9 (.L [1,6,7]) (.S 7 9 (.L [1,6,7])
  (.C 8))) (.C 8))) (.C 9)))) (.S 5 9 (.S 6 9 (.L [2,3,9]) (.S 4 6 (.L [2,4,9]) (.S 6 10 (.S 7 9
  (.S 6 8 (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.C 9))) (.C 8)) (.C 9)))) (.C 6))))))) (.S 4 10 (.S 7
  9 (.L [1,4,7]) (.S 8 9 (.L [1,4,8]) (.S 9 10 (.L [1,4,10]) (.S 5 8 (.S 6 8 (.L [2,3,8]) (.S 4 6
  (.L [2,4,8]) (.S 7 8 (.S 5 10 (.S 6 10 (.L [2,3,10]) (.S 5 9 (.L [1,5,8]) (.C 7))) (.S 6 9 (.S 6
  10 (.L [1,6,7]) (.S 7 10 (.L [1,6,7]) (.C 8))) (.C 8))) (.C 10)))) (.S 5 10 (.S 6 10 (.L
  [2,3,10]) (.S 4 6 (.L [2,4,10]) (.S 6 9 (.S 7 10 (.S 6 8 (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.C
  10))) (.C 8)) (.C 10)))) (.C 6)))))) (.S 5 8 (.S 6 8 (.L [2,3,8]) (.S 4 6 (.L [2,4,8]) (.S 7 9
  (.S 7 10 (.L [1,4,7]) (.S 7 8 (.S 6 10 (.L [1,6,7]) (.S 5 9 (.S 8 10 (.L [1,5,8]) (.S 5 10 (.L
  [1,5,8]) (.C 9))) (.S 6 9 (.S 8 9 (.S 9 10 (.L [1,6,9]) (.C 8)) (.C 4)) (.C 8)))) (.S 8 10 (.S 8
  9 (.L [1,4,8]) (.S 5 9 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.S 6 9 (.S 6 10 (.L
  [1,6,10]) (.C 8)) (.C 4)))) (.S 6 10 (.S 6 9 (.L [1,6,10]) (.S 9 10 (.L [1,6,10]) (.C 7))) (.C
  4)))) (.C 9)))) (.S 8 9 (.S 8 10 (.L [1,4,8]) (.S 6 9 (.S 6 10 (.L [1,6,9]) (.S 9 10 (.L
  [1,6,9]) (.S 5 10 (.S 7 8 (.L [1,5,8]) (.S 5 9 (.S 7 10 (.L [1,5,10]) (.C 9)) (.C 4))) (.C 7))))
  (.S 5 10 (.S 7 8 (.L [1,5,8]) (.S 7 10 (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,5,10]) (.C 8))) (.C
  9))) (.C 4)))) (.S 7 8 (.S 5 9 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.S 6 9 (.S 6 10 (.L
  [1,6,7]) (.S 7 10 (.L [1,6,7]) (.C 9))) (.C 4)))) (.S 6 9 (.S 6 10 (.L [1,6,7]) (.S 7 10 (.L
  [1,6,7]) (.C 4))) (.C 10))) (.C 10)))))) (.S 7 9 (.S 7 10 (.L [1,4,7]) (.S 8 9 (.S 8 10 (.L
  [1,4,8]) (.S 5 9 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.C 6))) (.C 6))) (.C 6))) (.S 8 10
  (.S 8 9 (.L [1,4,8]) (.S 5 10 (.S 6 9 (.S 6 8 (.L [1,6,8]) (.S 6 10 (.L [1,6,10]) (.S 7 10 (.S 5
  9 (.L [1,5,10]) (.S 7 8 (.L [1,6,7]) (.C 10))) (.C 6)))) (.C 10)) (.C 6))) (.C 6))))))

def T4P34_3 : Tree := (.S 4 10 (.S 6 10 (.L [2,3,10]) (.S 4 6 (.L [2,4,10]) (.S 4 9 (.S 7 8 (.L
  [1,4,7]) (.S 8 9 (.L [1,4,9]) (.S 8 10 (.L [1,4,10]) (.S 5 8 (.S 7 9 (.S 5 9 (.L [1,5,9]) (.S 6
  8 (.S 7 10 (.L [1,6,7]) (.C 9)) (.C 10))) (.C 10)) (.C 7))))) (.S 7 9 (.S 7 8 (.L [1,4,7]) (.S 5
  9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L [1,5,9]) (.S 6 8 (.S 7 10 (.L [1,6,7]) (.C 4)) (.C 10)))) (.S
  6 8 (.S 7 10 (.L [1,6,7]) (.S 8 10 (.S 8 9 (.L [1,6,8]) (.S 9 10 (.L [1,4,10]) (.C 7))) (.C 9)))
  (.C 10)))) (.S 9 10 (.S 8 10 (.L [1,4,10]) (.S 5 8 (.S 7 10 (.L [1,5,10]) (.S 7 8 (.S 5 9 (.L
  [1,5,8]) (.S 8 9 (.L [1,5,8]) (.C 10))) (.C 9))) (.C 4))) (.S 5 9 (.S 7 10 (.S 5 8 (.L [1,5,10])
  (.S 8 10 (.L [1,5,10]) (.C 4))) (.C 8)) (.C 8))))))) (.S 6 10 (.S 4 6 (.L [2,6,10]) (.S 6 8 (.S
  7 9 (.L [1,6,7]) (.S 8 9 (.L [1,6,8]) (.S 9 10 (.L [1,6,10]) (.S 5 9 (.S 7 8 (.S 5 8 (.L
  [1,5,8]) (.S 4 9 (.S 7 10 (.L [1,4,7]) (.C 8)) (.C 10))) (.C 10)) (.C 7))))) (.S 7 8 (.S 7 9 (.L
  [1,6,7]) (.S 5 8 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L [1,5,8]) (.S 4 9 (.S 7 10 (.L [1,4,7]) (.C 6))
  (.C 10)))) (.S 4 9 (.S 7 10 (.L [1,4,7]) (.S 9 10 (.S 8 9 (.L [1,4,9]) (.S 8 10 (.L [1,6,10])
  (.C 7))) (.C 8))) (.C 10)))) (.S 8 10 (.S 9 10 (.L [1,6,10]) (.S 5 9 (.S 7 10 (.L [1,5,10]) (.S
  7 9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L [1,5,9]) (.C 10))) (.C 8))) (.C 6))) (.S 5 8 (.S 7 10 (.S 5
  9 (.L [1,5,10]) (.S 9 10 (.L [1,5,10]) (.C 6))) (.C 9)) (.C 9)))))) (.S 7 10 (.S 5 8 (.S 5 9 (.L
  [1,5,10]) (.S 9 10 (.L [1,5,10]) (.S 7 8 (.S 8 9 (.L [1,5,8]) (.S 7 9 (.L [1,4,7]) (.S 4 9 (.L
  [1,4,7]) (.C 8)))) (.C 6)))) (.S 8 10 (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,5,10]) (.S 6 8 (.S 8
  9 (.L [1,6,8]) (.C 7)) (.C 7)))) (.S 7 9 (.S 7 8 (.L [1,4,7]) (.S 6 8 (.L [1,6,7]) (.C 9))) (.C
  4)))) (.S 5 8 (.S 5 9 (.S 7 8 (.L [1,5,8]) (.S 7 9 (.L [1,5,9]) (.S 4 9 (.S 4 6 (.L [2,4,9]) (.S
  6 8 (.S 8 9 (.S 8 10 (.L [1,6,8]) (.C 9)) (.C 10)) (.C 9))) (.C 8)))) (.S 4 9 (.S 8 9 (.S 9 10
  (.L [1,4,9]) (.C 8)) (.C 6)) (.C 8))) (.S 6 8 (.S 8 9 (.S 8 10 (.L [1,6,8]) (.C 9)) (.C 4)) (.C
  9))))))

def T4P34_5 : Tree := (.S 6 9 (.S 4 9 (.L [2,4,9]) (.S 5 9 (.L [2,5,9]) (.S 6 10 (.S 4 10 (.L
  [2,4,10]) (.S 5 10 (.L [2,5,10]) (.S 8 9 (.S 7 9 (.L [1,6,9]) (.S 7 10 (.S 8 10 (.L [1,6,10])
  (.C 5)) (.C 8))) (.S 7 9 (.S 7 10 (.S 8 10 (.L [1,6,10]) (.C 7)) (.C 5)) (.C 10))))) (.S 8 9 (.S
  9 10 (.S 7 9 (.L [1,6,9]) (.S 4 8 (.S 4 10 (.L [1,4,8]) (.S 8 10 (.L [1,4,8]) (.C 5))) (.S 4 10
  (.S 8 10 (.L [1,4,10]) (.C 5)) (.C 5)))) (.S 5 8 (.S 7 8 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L
  [1,5,8]) (.C 4))) (.C 4)) (.C 4))) (.S 5 10 (.S 7 9 (.S 7 10 (.S 4 8 (.L [1,4,7]) (.S 7 8 (.L
  [1,4,7]) (.C 10))) (.C 4)) (.C 10)) (.C 4)))))) (.S 6 10 (.S 4 10 (.L [2,4,10]) (.S 5 10 (.L
  [2,5,10]) (.S 8 10 (.S 9 10 (.S 7 10 (.L [1,6,10]) (.S 4 8 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L
  [1,4,8]) (.C 5))) (.S 4 9 (.S 8 9 (.L [1,4,9]) (.C 5)) (.C 5)))) (.S 5 8 (.S 7 8 (.S 5 9 (.L
  [1,5,8]) (.S 8 9 (.L [1,5,8]) (.C 4))) (.C 4)) (.C 4))) (.S 5 9 (.S 7 9 (.S 7 10 (.S 4 8 (.L
  [1,4,7]) (.S 7 8 (.L [1,4,7]) (.C 9))) (.C 9)) (.C 4)) (.C 4))))) (.S 4 8 (.S 4 9 (.S 4 10 (.L
  [1,3,4]) (.S 7 10 (.L [1,4,7]) (.S 8 10 (.L [1,4,8]) (.S 9 10 (.L [1,4,9]) (.C 5))))) (.S 4 10
  (.S 7 9 (.L [1,4,7]) (.S 8 9 (.L [1,4,8]) (.S 9 10 (.L [1,4,10]) (.C 5)))) (.S 7 9 (.S 7 10 (.L
  [1,4,7]) (.S 5 9 (.S 8 9 (.S 8 10 (.L [1,4,8]) (.C 5)) (.C 5)) (.C 8))) (.S 5 10 (.S 7 10 (.S 8
  9 (.S 8 10 (.L [1,4,8]) (.C 5)) (.C 5)) (.C 8)) (.C 8))))) (.S 7 8 (.S 4 9 (.S 4 10 (.L [1,4,7])
  (.S 7 10 (.L [1,4,7]) (.S 5 8 (.S 8 9 (.S 9 10 (.L [1,4,9]) (.C 5)) (.C 5)) (.C 9)))) (.S 7 9
  (.S 4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7]) (.C 5))) (.S 4 10 (.S 5 8 (.S 8 10 (.S 9 10 (.L
  [1,4,10]) (.C 5)) (.C 5)) (.C 10)) (.C 5)))) (.S 4 9 (.S 8 9 (.S 4 10 (.L [1,4,9]) (.S 9 10 (.L
  [1,4,9]) (.C 5))) (.S 4 10 (.S 8 10 (.L [1,4,10]) (.C 5)) (.C 5))) (.S 4 10 (.S 5 9 (.S 7 9 (.S
  8 10 (.S 9 10 (.L [1,4,10]) (.C 5)) (.C 5)) (.C 10)) (.C 10)) (.C 5)))))))

def T4P34_4 : Tree := (.S 6 8 (.S 4 8 (.L [2,4,8]) (.S 5 8 (.L [2,5,8]) (.S 6 9 (.S 4 9 (.L
  [2,4,9]) (.S 5 9 (.L [2,5,9]) (.S 6 10 (.S 5 10 (.L [2,5,10]) (.S 4 10 (.L [2,4,10]) (.S 7 8 (.L
  [1,6,8]) (.S 7 9 (.L [1,6,9]) (.C 10))))) (.S 8 10 (.S 7 8 (.L [1,6,8]) (.S 7 9 (.S 9 10 (.L
  [1,6,9]) (.C 5)) (.C 10))) (.S 7 8 (.S 7 9 (.S 9 10 (.L [1,6,9]) (.C 7)) (.C 5)) (.C 9)))))) (.S
  6 10 (.S 4 10 (.L [2,4,10]) (.S 5 10 (.L [2,5,10]) (.S 8 9 (.S 7 8 (.L [1,6,8]) (.S 7 10 (.S 9
  10 (.L [1,6,10]) (.C 5)) (.C 9))) (.S 7 8 (.S 7 10 (.S 9 10 (.L [1,6,10]) (.C 7)) (.C 5)) (.C
  10))))) (.S 8 9 (.S 8 10 (.S 7 8 (.L [1,6,8]) (.S 4 9 (.S 4 10 (.L [1,4,9]) (.S 9 10 (.L
  [1,4,9]) (.C 5))) (.S 4 10 (.S 9 10 (.L [1,4,10]) (.C 5)) (.C 5)))) (.S 5 9 (.S 7 8 (.S 7 9 (.S
  4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7]) (.C 9))) (.C 4)) (.C 9)) (.C 4))) (.S 5 10 (.S 7 8 (.S 7
  10 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L [1,4,7]) (.C 10))) (.C 4)) (.C 10)) (.C 4))))))) T4P34_5)

def T4P34_6 : Tree := (.S 5 10 (.S 4 10 (.S 6 10 (.L [2,3,10]) (.S 4 6 (.L [2,4,10]) (.S 5 6 (.L
  [2,5,10]) (.S 7 8 (.S 7 9 (.L [1,4,7]) (.S 8 10 (.S 9 10 (.L [1,4,10]) (.S 5 9 (.S 7 10 (.L
  [1,5,10]) (.C 8)) (.C 8))) (.C 5))) (.S 7 9 (.S 9 10 (.S 8 10 (.L [1,4,10]) (.S 5 8 (.S 7 10 (.L
  [1,5,10]) (.C 9)) (.C 9))) (.C 5)) (.C 10)))))) (.S 4 6 (.S 6 10 (.L [2,6,10]) (.S 6 8 (.S 5 8
  (.L [2,6,8]) (.S 5 6 (.L [2,6,8]) (.S 7 10 (.S 8 10 (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,5,10])
  (.S 7 8 (.S 7 9 (.L [1,4,7]) (.C 8)) (.C 6)))) (.S 7 8 (.S 7 9 (.L [1,4,7]) (.C 6)) (.C 9))) (.S
  5 9 (.S 6 9 (.L [2,6,9]) (.S 7 8 (.S 7 9 (.S 8 9 (.L [1,5,9]) (.C 6)) (.C 8)) (.C 9))) (.C
  6))))) (.S 6 9 (.S 5 9 (.L [2,6,9]) (.S 5 6 (.L [2,6,9]) (.S 7 10 (.S 9 10 (.S 5 8 (.L [1,5,10])
  (.S 8 10 (.L [1,5,10]) (.S 7 8 (.S 7 9 (.L [1,4,7]) (.C 10)) (.C 9)))) (.S 5 8 (.S 7 8 (.S 7 9
  (.L [1,4,7]) (.C 8)) (.C 6)) (.C 7))) (.S 5 8 (.S 7 8 (.S 8 9 (.L [1,5,8]) (.C 6)) (.C 9)) (.C
  9))))) (.S 7 10 (.S 7 8 (.S 7 9 (.L [1,4,7]) (.S 5 8 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L [1,5,8])
  (.C 10))) (.C 10))) (.S 5 9 (.S 5 8 (.L [1,5,10]) (.S 8 10 (.L [1,5,10]) (.C 9))) (.C 10))) (.S
  5 8 (.S 5 9 (.S 7 8 (.L [1,5,8]) (.C 9)) (.C 8)) (.C 9)))))) (.S 7 8 (.S 7 9 (.S 7 10 (.L
  [1,4,7]) (.S 8 9 (.S 5 8 (.L [1,5,8]) (.S 5 9 (.L [1,5,9]) (.C 6))) (.S 5 8 (.S 5 9 (.L [1,5,8])
  (.C 6)) (.C 6)))) (.S 7 10 (.S 5 8 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L [1,5,8]) (.S 9 10 (.L
  [1,5,10]) (.C 6)))) (.S 6 8 (.S 8 10 (.S 6 9 (.L [1,6,8]) (.S 8 9 (.L [1,6,8]) (.C 10))) (.C 6))
  (.C 10))) (.C 8))) (.S 7 9 (.S 7 10 (.S 5 9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L [1,5,9]) (.S 8 10
  (.L [1,5,10]) (.C 6)))) (.S 6 9 (.S 9 10 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9]) (.C 10))) (.C
  6)) (.C 10))) (.C 9)) (.C 10))))) (.S 7 8 (.S 7 9 (.S 4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7])
  (.S 5 8 (.S 5 9 (.S 8 10 (.L [1,5,8]) (.S 9 10 (.L [1,5,9]) (.C 6))) (.S 8 9 (.S 8 10 (.L
  [1,5,8]) (.C 6)) (.C 6))) (.S 5 9 (.S 8 9 (.S 9 10 (.L [1,5,9]) (.C 6)) (.C 6)) (.C 6))))) (.S 8
  10 (.S 5 8 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L [1,5,8]) (.S 4 10 (.S 9 10 (.L [1,4,10]) (.C 6)) (.C
  6)))) (.S 4 10 (.S 9 10 (.L [1,4,10]) (.C 6)) (.C 6))) (.C 6))) (.S 9 10 (.S 4 10 (.S 8 10 (.L
  [1,4,10]) (.S 5 9 (.S 7 9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L [1,5,9]) (.C 6))) (.C 6)) (.C 6)))
  (.S 5 9 (.S 7 9 (.S 5 8 (.L [1,5,9]) (.S 8 9 (.L [1,5,9]) (.C 6))) (.C 6)) (.C 6))) (.C 6))))

def T4P34_7 : Tree := (.S 6 10 (.S 6 9 (.S 6 7 (.L [1,3,6]) (.S 7 9 (.L [1,6,9]) (.S 7 10 (.L
  [1,6,10]) (.S 7 8 (.L [1,6,8]) (.S 5 6 (.S 4 10 (.L [2,6,10]) (.S 4 9 (.L [2,6,9]) (.C 5))) (.S
  5 7 (.S 5 10 (.S 8 9 (.L [1,5,8]) (.C 10)) (.C 8)) (.C 10))))))) (.S 8 9 (.S 6 7 (.L [1,6,8])
  (.S 7 8 (.L [1,6,8]) (.S 5 7 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.S 7 9 (.S 7 10 (.L
  [1,5,7]) (.S 4 9 (.S 4 10 (.L [1,4,9]) (.C 9)) (.C 6))) (.C 6)))) (.S 4 9 (.S 7 9 (.S 4 10 (.L
  [1,4,9]) (.S 9 10 (.L [1,4,9]) (.C 8))) (.C 10)) (.C 10))))) (.S 7 9 (.S 6 7 (.L [1,6,7]) (.S 5
  7 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 6))) (.C 10))) (.C 10)))) (.S 5 10 (.S 5 7 (.S
  7 9 (.L [1,5,7]) (.S 9 10 (.L [1,5,10]) (.S 8 9 (.L [1,5,8]) (.S 4 10 (.S 5 6 (.L [2,5,10]) (.S
  6 9 (.S 7 10 (.S 6 7 (.L [1,6,7]) (.S 4 9 (.S 8 10 (.L [1,4,10]) (.C 7)) (.C 8))) (.C 8)) (.C
  10))) (.C 6))))) (.S 7 10 (.S 9 10 (.L [1,5,10]) (.S 4 10 (.S 5 6 (.L [2,5,10]) (.S 6 7 (.S 6 9
  (.L [1,6,7]) (.S 7 9 (.L [1,6,7]) (.S 4 9 (.S 8 10 (.L [1,4,10]) (.C 5)) (.C 8)))) (.S 4 9 (.S 8
  10 (.L [1,4,10]) (.S 8 9 (.S 7 8 (.L [1,5,8]) (.S 7 9 (.L [1,4,9]) (.C 10))) (.C 7))) (.C 8))))
  (.S 7 8 (.S 8 9 (.L [1,5,8]) (.C 6)) (.C 6)))) (.S 8 9 (.S 7 8 (.L [1,5,8]) (.S 4 10 (.S 5 6 (.L
  [2,5,10]) (.S 6 7 (.S 8 10 (.L [1,6,8]) (.C 9)) (.C 9))) (.S 4 9 (.S 6 7 (.S 8 10 (.L [1,6,8])
  (.C 9)) (.C 9)) (.C 6)))) (.S 4 10 (.S 5 6 (.L [2,5,10]) (.S 6 9 (.S 9 10 (.S 6 7 (.L [1,6,9])
  (.S 7 9 (.L [1,6,9]) (.C 8))) (.S 4 9 (.S 7 9 (.S 8 10 (.S 6 7 (.L [1,6,8]) (.S 7 8 (.L [1,6,8])
  (.C 9))) (.C 7)) (.C 8)) (.C 8))) (.C 5))) (.C 6))))) (.S 7 10 (.S 7 9 (.S 6 7 (.L [1,6,7]) (.S
  5 7 (.L [1,5,7]) (.S 8 10 (.S 4 10 (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.C 8))) (.S 7 8
  (.S 8 9 (.L [1,5,8]) (.C 6)) (.C 9))) (.C 9)))) (.S 8 10 (.S 8 9 (.S 6 7 (.L [1,6,8]) (.S 7 8
  (.L [1,5,8]) (.S 5 7 (.L [1,5,8]) (.S 4 9 (.S 4 10 (.L [1,4,10]) (.C 9)) (.C 10))))) (.S 4 10
  (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.C 6))) (.C 6))) (.C 6))) (.S 8 9 (.S 8 10 (.S 6 7
  (.L [1,6,8]) (.S 7 8 (.L [1,5,8]) (.S 5 7 (.L [1,5,8]) (.C 9)))) (.C 9)) (.C 6)))))

def T4P34_8 : Tree := (.S 4 10 (.S 5 10 (.L [2,3,10]) (.S 4 5 (.L [2,4,10]) (.S 4 9 (.S 7 8 (.L
  [1,4,8]) (.S 7 9 (.L [1,4,9]) (.S 7 10 (.L [1,4,10]) (.S 6 7 (.S 8 9 (.S 6 9 (.L [1,6,9]) (.S 5
  7 (.S 8 10 (.L [1,5,8]) (.C 9)) (.C 10))) (.C 10)) (.C 8))))) (.S 8 9 (.S 7 8 (.L [1,4,8]) (.S 6
  9 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L [1,6,9]) (.S 5 7 (.S 8 10 (.L [1,5,8]) (.C 4)) (.C 10)))) (.S
  5 7 (.S 8 10 (.L [1,5,8]) (.S 7 10 (.S 7 9 (.L [1,5,7]) (.S 9 10 (.L [1,4,10]) (.C 8))) (.C 9)))
  (.C 10)))) (.S 9 10 (.S 7 10 (.L [1,4,10]) (.S 6 7 (.S 8 10 (.L [1,6,10]) (.S 7 8 (.S 6 9 (.L
  [1,6,7]) (.S 7 9 (.L [1,6,7]) (.C 10))) (.C 9))) (.C 4))) (.S 6 9 (.S 8 10 (.S 6 7 (.L [1,6,10])
  (.S 7 10 (.L [1,6,10]) (.C 4))) (.C 7)) (.C 7))))))) (.S 5 10 (.S 4 5 (.L [2,5,10]) (.S 5 7 (.S
  8 9 (.L [1,5,8]) (.S 7 9 (.L [1,5,7]) (.S 9 10 (.L [1,5,10]) (.S 6 9 (.S 7 8 (.S 6 7 (.L
  [1,6,7]) (.S 4 9 (.S 8 10 (.L [1,4,8]) (.C 7)) (.C 10))) (.C 10)) (.C 8))))) (.S 7 8 (.S 8 9 (.L
  [1,5,8]) (.S 6 7 (.S 6 9 (.L [1,6,7]) (.S 7 9 (.L [1,6,7]) (.S 4 9 (.S 8 10 (.L [1,4,8]) (.C 5))
  (.C 10)))) (.S 4 9 (.S 8 10 (.L [1,4,8]) (.S 9 10 (.S 7 9 (.L [1,4,9]) (.S 7 10 (.L [1,5,10])
  (.C 8))) (.C 7))) (.C 10)))) (.S 7 10 (.S 9 10 (.L [1,5,10]) (.S 6 9 (.S 8 10 (.L [1,6,10]) (.S
  8 9 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L [1,6,9]) (.C 10))) (.C 7))) (.C 5))) (.S 6 7 (.S 8 10 (.S 6
  9 (.L [1,6,10]) (.S 9 10 (.L [1,6,10]) (.C 5))) (.C 9)) (.C 9)))))) (.S 8 10 (.S 6 7 (.S 6 9 (.L
  [1,6,10]) (.S 9 10 (.L [1,6,10]) (.S 7 8 (.S 7 9 (.L [1,6,7]) (.S 8 9 (.L [1,4,8]) (.S 4 9 (.L
  [1,4,8]) (.C 7)))) (.C 5)))) (.S 7 10 (.S 6 9 (.L [1,6,10]) (.S 9 10 (.L [1,6,10]) (.S 5 7 (.S 7
  9 (.L [1,5,7]) (.C 8)) (.C 8)))) (.S 8 9 (.S 7 8 (.L [1,4,8]) (.S 5 7 (.L [1,5,8]) (.C 9))) (.C
  4)))) (.S 6 7 (.S 6 9 (.S 7 8 (.L [1,6,7]) (.S 8 9 (.L [1,6,9]) (.S 4 9 (.S 4 5 (.L [2,4,9]) (.S
  5 7 (.S 7 9 (.S 7 10 (.L [1,5,7]) (.C 9)) (.C 10)) (.C 9))) (.C 7)))) (.S 4 9 (.S 7 9 (.S 9 10
  (.L [1,4,9]) (.C 7)) (.C 5)) (.C 7))) (.S 5 7 (.S 7 9 (.S 7 10 (.L [1,5,7]) (.C 9)) (.C 4)) (.C
  9))))))

def T4P34_10 : Tree := (.S 6 9 (.S 5 9 (.L [2,5,9]) (.S 4 9 (.L [2,4,9]) (.S 6 10 (.S 5 10 (.L
  [2,5,10]) (.S 4 10 (.L [2,4,10]) (.S 8 9 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L [1,6,9]) (.S 7 10 (.S
  8 10 (.L [1,6,10]) (.C 4)) (.C 8)))) (.S 8 10 (.S 6 7 (.L [1,6,10]) (.S 7 10 (.L [1,6,10]) (.C
  4))) (.C 7))))) (.S 5 7 (.S 6 7 (.L [2,5,7]) (.S 7 9 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7])
  (.S 8 9 (.S 9 10 (.L [1,6,9]) (.S 8 10 (.L [1,5,8]) (.C 4))) (.C 4)))) (.S 8 9 (.S 5 10 (.L
  [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 4))) (.C 10)))) (.S 8 9 (.S 9 10 (.S 6 7 (.L [1,6,9]) (.S 7 9
  (.L [1,6,9]) (.S 7 8 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 4))) (.C 10)))) (.S 7 8 (.S
  5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.S 4 6 (.S 4 10 (.L [2,4,10]) (.C 7)) (.C 7)))) (.C
  4))) (.S 6 7 (.S 7 8 (.S 7 10 (.L [1,6,7]) (.C 4)) (.C 10)) (.C 10))))))) (.S 6 10 (.S 5 10 (.L
  [2,5,10]) (.S 4 10 (.L [2,4,10]) (.S 5 7 (.S 6 7 (.L [2,5,7]) (.S 7 10 (.S 5 9 (.L [1,5,7]) (.S
  7 9 (.L [1,5,7]) (.S 8 10 (.S 9 10 (.L [1,6,10]) (.S 8 9 (.L [1,5,8]) (.C 4))) (.C 4)))) (.S 8
  10 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L [1,5,8]) (.C 4))) (.C 9)))) (.S 8 10 (.S 9 10 (.S 6 7 (.L
  [1,6,10]) (.S 7 10 (.L [1,6,10]) (.S 7 8 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L [1,5,8]) (.C 4))) (.C
  9)))) (.S 7 8 (.S 5 9 (.L [1,5,8]) (.S 8 9 (.L [1,5,8]) (.S 4 6 (.S 4 9 (.L [2,4,9]) (.C 7)) (.C
  7)))) (.C 4))) (.S 6 7 (.S 7 8 (.S 7 9 (.L [1,6,7]) (.C 4)) (.C 9)) (.C 9)))))) (.S 4 6 (.S 4 9
  (.L [2,4,9]) (.S 4 10 (.L [2,4,10]) (.S 6 7 (.S 5 7 (.L [2,5,7]) (.S 7 8 (.S 7 9 (.S 7 10 (.L
  [1,6,7]) (.S 5 9 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 9))) (.C 8))) (.S 5 10 (.S 5 9
  (.L [1,5,8]) (.S 8 9 (.L [1,5,8]) (.C 10))) (.C 8))) (.S 5 9 (.S 5 10 (.S 7 9 (.L [1,5,9]) (.C
  10)) (.C 9)) (.C 10)))) (.C 5)))) (.S 7 9 (.S 7 10 (.S 5 7 (.L [1,5,7]) (.S 5 9 (.S 5 10 (.L
  [1,5,9]) (.S 9 10 (.L [1,5,9]) (.S 7 8 (.S 8 10 (.L [1,5,8]) (.S 6 7 (.L [1,6,7]) (.C 9))) (.C
  4)))) (.S 7 8 (.S 6 7 (.L [1,6,7]) (.S 8 9 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 9)))
  (.C 10))) (.S 4 9 (.S 5 10 (.S 9 10 (.L [1,5,10]) (.C 4)) (.C 4)) (.C 10))))) (.S 4 9 (.S 8 9
  (.S 4 10 (.L [1,4,9]) (.S 9 10 (.L [1,4,9]) (.C 5))) (.C 5)) (.C 5))) (.S 4 10 (.S 7 10 (.S 8 10
  (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.C 5))) (.C 5)) (.C 5)) (.C 5))))))

def T4P34_9 : Tree := (.S 5 6 (.L [2,5,8]) T4P34_10)

def T4P34_11 : Tree := (.S 5 9 (.S 5 10 (.S 5 7 (.L [1,3,5]) (.S 7 8 (.L [1,5,8]) (.S 7 9 (.L
  [1,5,9]) (.S 7 10 (.L [1,5,10]) (.S 4 9 (.S 6 9 (.L [2,3,9]) (.S 5 6 (.L [2,5,9]) (.S 4 6 (.L
  [2,4,9]) (.C 10)))) (.S 4 10 (.S 6 10 (.L [2,3,10]) (.S 4 6 (.L [2,4,10]) (.S 5 6 (.L [2,5,10])
  (.C 9)))) (.C 6))))))) (.S 4 9 (.S 6 9 (.L [2,3,9]) (.S 5 6 (.L [2,5,9]) (.S 4 6 (.L [2,4,9])
  (.S 5 7 (.S 8 10 (.L [1,5,8]) (.S 7 10 (.L [1,5,7]) (.S 9 10 (.L [1,5,9]) (.S 4 10 (.S 6 7 (.S 6
  10 (.S 7 8 (.S 7 9 (.L [1,6,7]) (.C 8)) (.C 9)) (.C 9)) (.C 9)) (.C 7))))) (.S 8 10 (.S 7 8 (.L
  [1,5,8]) (.S 7 9 (.S 9 10 (.L [1,5,9]) (.C 4)) (.C 10))) (.S 6 7 (.S 7 8 (.S 7 9 (.S 9 10 (.L
  [1,5,9]) (.S 6 10 (.L [1,6,7]) (.S 7 10 (.L [1,6,7]) (.C 9)))) (.C 4)) (.C 9)) (.C 9))))))) (.S
  5 7 (.S 8 10 (.L [1,5,8]) (.S 7 10 (.L [1,5,7]) (.S 9 10 (.L [1,5,9]) (.C 6)))) (.S 8 10 (.S 7 8
  (.L [1,5,8]) (.S 9 10 (.S 7 9 (.L [1,5,9]) (.S 4 10 (.S 7 10 (.L [1,4,10]) (.C 6)) (.C 6))) (.C
  6))) (.S 7 9 (.S 9 10 (.L [1,5,9]) (.C 6)) (.C 6)))))) (.S 5 10 (.S 4 10 (.S 6 10 (.L [2,3,10])
  (.S 5 6 (.L [2,5,10]) (.S 4 6 (.L [2,4,10]) (.S 5 7 (.S 8 9 (.L [1,5,8]) (.S 7 9 (.L [1,5,7])
  (.S 9 10 (.L [1,5,10]) (.S 4 9 (.S 6 7 (.S 6 9 (.S 7 8 (.S 7 10 (.L [1,6,7]) (.C 8)) (.C 10))
  (.C 10)) (.C 10)) (.C 7))))) (.S 8 9 (.S 7 8 (.L [1,5,8]) (.S 7 10 (.S 9 10 (.L [1,5,10]) (.C
  4)) (.C 9))) (.S 6 7 (.S 7 8 (.S 7 10 (.S 9 10 (.L [1,5,10]) (.S 6 9 (.L [1,6,7]) (.S 7 9 (.L
  [1,6,7]) (.C 10)))) (.C 4)) (.C 10)) (.C 10))))))) (.S 5 7 (.S 8 9 (.L [1,5,8]) (.S 7 9 (.L
  [1,5,7]) (.S 9 10 (.L [1,5,10]) (.C 6)))) (.S 8 9 (.S 7 8 (.L [1,5,8]) (.S 9 10 (.S 7 10 (.L
  [1,5,10]) (.S 4 9 (.S 7 9 (.L [1,4,9]) (.C 6)) (.C 6))) (.C 6))) (.S 7 10 (.S 9 10 (.L [1,5,10])
  (.C 6)) (.C 6))))) (.S 8 9 (.S 8 10 (.S 5 7 (.L [1,5,8]) (.S 7 8 (.L [1,5,8]) (.S 4 9 (.S 4 10
  (.S 7 9 (.L [1,4,9]) (.S 7 10 (.L [1,4,10]) (.C 6))) (.S 7 9 (.S 9 10 (.L [1,4,9]) (.C 6)) (.C
  6))) (.S 4 10 (.S 7 10 (.S 9 10 (.L [1,4,10]) (.C 6)) (.C 6)) (.C 6))))) (.S 7 9 (.S 4 9 (.S 4
  10 (.L [1,4,9]) (.S 9 10 (.L [1,4,9]) (.S 5 7 (.S 7 10 (.L [1,5,7]) (.C 6)) (.C 6)))) (.S 5 7
  (.S 7 10 (.L [1,5,7]) (.C 6)) (.C 6))) (.C 6))) (.S 7 10 (.S 5 7 (.S 7 9 (.L [1,5,7]) (.S 4 10
  (.S 8 10 (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.C 6))) (.C 6)) (.C 6))) (.S 4 10 (.S 8
  10 (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.C 6))) (.C 6)) (.C 6))) (.C 6)))))

def T4P34_15 : Tree := (.S 6 10 (.S 6 7 (.S 6 8 (.L [1,3,6]) (.S 7 8 (.L [1,6,7]) (.S 8 10 (.L
  [1,6,10]) (.S 8 9 (.L [1,6,9]) (.S 4 6 (.S 5 10 (.L [2,6,10]) (.S 5 7 (.L [2,6,7]) (.C 4))) (.S
  4 8 (.S 4 10 (.S 7 9 (.L [1,4,9]) (.C 10)) (.C 9)) (.C 10))))))) (.S 7 9 (.S 6 8 (.L [1,6,9])
  (.S 8 9 (.L [1,6,9]) (.S 4 8 (.S 4 10 (.L [1,4,9]) (.S 9 10 (.L [1,4,9]) (.S 7 8 (.S 8 10 (.L
  [1,4,8]) (.S 4 6 (.S 5 10 (.L [2,6,10]) (.C 7)) (.C 7))) (.C 6)))) (.S 5 7 (.S 7 8 (.S 5 10 (.L
  [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 9))) (.C 10)) (.C 10))))) (.S 7 8 (.S 6 8 (.L [1,6,8]) (.S 4
  8 (.S 4 10 (.L [1,4,8]) (.S 8 10 (.L [1,4,8]) (.C 6))) (.C 10))) (.C 10)))) (.S 4 10 (.S 4 8 (.S
  7 8 (.L [1,4,8]) (.S 7 10 (.L [1,4,10]) (.S 7 9 (.L [1,4,9]) (.S 5 10 (.S 4 6 (.L [2,4,10]) (.S
  6 7 (.S 8 10 (.S 6 8 (.L [1,6,8]) (.S 5 7 (.S 9 10 (.L [1,5,10]) (.C 8)) (.C 9))) (.C 9)) (.C
  10))) (.C 6))))) (.S 8 10 (.S 7 10 (.L [1,4,10]) (.S 5 10 (.S 4 6 (.L [2,4,10]) (.S 6 8 (.S 6 7
  (.L [1,6,8]) (.S 7 8 (.L [1,6,8]) (.S 5 7 (.S 9 10 (.L [1,5,10]) (.C 4)) (.C 9)))) (.S 5 7 (.S 9
  10 (.L [1,5,10]) (.S 7 9 (.S 7 8 (.L [1,5,7]) (.S 8 9 (.L [1,4,9]) (.C 10))) (.C 8))) (.C 9))))
  (.S 7 9 (.S 8 9 (.L [1,4,9]) (.C 6)) (.C 6)))) (.S 7 9 (.S 8 9 (.L [1,4,9]) (.S 5 10 (.S 4 6 (.L
  [2,4,10]) (.S 6 8 (.S 9 10 (.L [1,6,9]) (.C 7)) (.C 7))) (.S 5 7 (.S 6 8 (.S 9 10 (.L [1,6,9])
  (.C 7)) (.C 7)) (.C 6)))) (.S 5 10 (.S 4 6 (.L [2,4,10]) (.S 6 7 (.S 7 10 (.S 6 8 (.L [1,6,7])
  (.S 7 8 (.L [1,6,7]) (.C 9))) (.S 5 7 (.S 7 8 (.S 9 10 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9])
  (.C 7))) (.C 8)) (.C 9)) (.C 9))) (.C 4))) (.C 6))))) (.S 8 10 (.S 7 8 (.S 6 8 (.L [1,6,8]) (.S
  4 8 (.L [1,4,8]) (.S 9 10 (.S 5 10 (.S 5 7 (.L [1,5,10]) (.S 7 10 (.L [1,5,10]) (.C 9))) (.S 7 9
  (.S 8 9 (.L [1,4,9]) (.C 7)) (.C 6))) (.C 7)))) (.S 9 10 (.S 7 9 (.S 6 8 (.L [1,6,9]) (.S 8 9
  (.L [1,4,9]) (.S 4 8 (.L [1,4,9]) (.S 4 6 (.S 5 7 (.S 5 10 (.L [1,5,10]) (.C 7)) (.C 10)) (.C
  10))))) (.S 5 10 (.S 5 7 (.L [1,5,10]) (.S 7 10 (.L [1,5,10]) (.C 6))) (.C 6))) (.C 6))) (.S 7 9
  (.S 9 10 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L [1,4,9]) (.S 4 8 (.L [1,4,9]) (.C 7)))) (.C 7)) (.C
  6)))))

def T4P34_14 : Tree := (.S 5 6 (.L [2,6,9]) T4P34_15)

def T4P34_13 : Tree := (.S 4 5 (.L [2,4,9]) T4P34_14)

def T4P34_12 : Tree := (.S 5 9 (.L [2,3,9]) T4P34_13)

def T4P34_18 : Tree := (.S 6 10 (.S 6 8 (.S 6 7 (.L [1,3,6]) (.S 7 8 (.L [1,6,8]) (.S 7 10 (.L
  [1,6,10]) (.S 7 9 (.L [1,6,9]) (.S 5 6 (.S 4 10 (.L [2,6,10]) (.S 4 8 (.L [2,6,8]) (.C 5))) (.S
  5 7 (.S 5 10 (.S 8 9 (.L [1,5,9]) (.C 10)) (.C 9)) (.C 10))))))) (.S 8 9 (.S 6 7 (.L [1,6,9])
  (.S 7 9 (.L [1,6,9]) (.S 5 7 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.S 7 8 (.S 7 10 (.L
  [1,5,7]) (.S 4 8 (.S 4 10 (.L [1,4,8]) (.C 8)) (.C 6))) (.C 6)))) (.S 4 8 (.S 7 8 (.S 4 10 (.L
  [1,4,8]) (.S 8 10 (.L [1,4,8]) (.C 9))) (.C 10)) (.C 10))))) (.S 7 8 (.S 6 7 (.L [1,6,7]) (.S 5
  7 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 6))) (.C 10))) (.C 10)))) (.S 5 10 (.S 5 7 (.S
  7 8 (.L [1,5,7]) (.S 8 10 (.L [1,5,10]) (.S 8 9 (.L [1,5,9]) (.S 4 10 (.S 5 6 (.L [2,5,10]) (.S
  6 8 (.S 7 10 (.S 6 7 (.L [1,6,7]) (.S 4 8 (.S 9 10 (.L [1,4,10]) (.C 7)) (.C 9))) (.C 9)) (.C
  10))) (.C 6))))) (.S 7 10 (.S 8 10 (.L [1,5,10]) (.S 4 10 (.S 5 6 (.L [2,5,10]) (.S 6 7 (.S 6 8
  (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.S 4 8 (.S 9 10 (.L [1,4,10]) (.C 5)) (.C 9)))) (.S 4 8 (.S 9
  10 (.L [1,4,10]) (.S 8 9 (.S 7 8 (.L [1,4,8]) (.S 7 9 (.L [1,5,9]) (.C 10))) (.C 7))) (.C 9))))
  (.S 7 9 (.S 8 9 (.L [1,5,9]) (.C 6)) (.C 6)))) (.S 8 9 (.S 7 9 (.L [1,5,9]) (.S 4 10 (.S 5 6 (.L
  [2,5,10]) (.S 6 7 (.S 9 10 (.L [1,6,9]) (.C 8)) (.C 8))) (.S 4 8 (.S 6 7 (.S 9 10 (.L [1,6,9])
  (.C 8)) (.C 8)) (.C 6)))) (.S 4 10 (.S 5 6 (.L [2,5,10]) (.S 6 8 (.S 8 10 (.S 6 7 (.L [1,6,8])
  (.S 7 8 (.L [1,6,8]) (.C 9))) (.S 4 8 (.S 7 8 (.S 9 10 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L [1,6,9])
  (.C 8))) (.C 7)) (.C 9)) (.C 9))) (.C 5))) (.C 6))))) (.S 7 10 (.S 7 8 (.S 6 7 (.L [1,6,7]) (.S
  5 7 (.L [1,5,7]) (.S 9 10 (.S 4 10 (.S 4 8 (.L [1,4,10]) (.S 8 10 (.L [1,4,10]) (.C 9))) (.S 7 9
  (.S 8 9 (.L [1,5,9]) (.C 6)) (.C 8))) (.C 8)))) (.S 9 10 (.S 8 9 (.S 6 7 (.L [1,6,9]) (.S 7 9
  (.L [1,5,9]) (.S 5 7 (.L [1,5,9]) (.S 4 8 (.S 4 10 (.L [1,4,10]) (.C 8)) (.C 10))))) (.S 4 10
  (.S 4 8 (.L [1,4,10]) (.S 8 10 (.L [1,4,10]) (.C 6))) (.C 6))) (.C 6))) (.S 8 9 (.S 9 10 (.S 6 7
  (.L [1,6,9]) (.S 7 9 (.L [1,5,9]) (.S 5 7 (.L [1,5,9]) (.C 8)))) (.C 8)) (.C 6)))))

def T4P34_17 : Tree := (.S 4 6 (.L [2,6,9]) T4P34_18)

def T4P34_16 : Tree := (.S 4 5 (.L [2,5,9]) T4P34_17)

def T4P34_19 : Tree := (.S 6 10 (.S 6 8 (.S 6 7 (.L [1,3,6]) (.S 7 8 (.L [1,6,8]) (.S 7 10 (.L
  [1,6,10]) (.S 7 9 (.L [1,6,9]) (.S 4 5 (.S 5 10 (.L [2,5,10]) (.S 4 8 (.L [2,4,8]) (.S 4 10 (.L
  [2,4,10]) (.C 5)))) (.S 4 8 (.S 5 6 (.L [2,6,8]) (.C 10)) (.C 10))))))) (.S 4 10 (.S 5 10 (.L
  [2,3,10]) (.S 4 5 (.L [2,4,10]) (.S 5 6 (.L [2,6,10]) (.S 8 9 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L
  [1,6,9]) (.S 4 8 (.S 7 8 (.L [1,4,8]) (.C 10)) (.C 10)))) (.S 7 8 (.S 6 7 (.L [1,6,7]) (.S 5 7
  (.S 7 9 (.S 7 10 (.L [1,5,7]) (.C 6)) (.C 10)) (.C 10))) (.C 10)))))) (.S 6 7 (.S 7 8 (.L
  [1,6,7]) (.S 8 10 (.L [1,6,10]) (.S 8 9 (.L [1,6,9]) (.C 5)))) (.S 8 9 (.S 7 9 (.L [1,6,9]) (.S
  8 10 (.S 7 10 (.L [1,6,10]) (.S 4 8 (.S 7 8 (.L [1,4,8]) (.C 5)) (.C 5))) (.C 5))) (.S 5 7 (.S 7
  10 (.S 8 10 (.L [1,6,10]) (.C 5)) (.C 5)) (.C 10)))))) (.S 6 8 (.S 6 7 (.S 9 10 (.L [1,6,9]) (.S
  7 10 (.L [1,6,7]) (.S 8 10 (.L [1,6,8]) (.S 4 8 (.S 5 6 (.L [2,6,8]) (.S 4 5 (.L [2,4,8]) (.S 4
  10 (.S 5 7 (.S 5 10 (.S 7 8 (.S 7 9 (.L [1,5,7]) (.C 8)) (.C 9)) (.C 8)) (.C 8)) (.C 7)))) (.C
  5))))) (.S 4 8 (.S 5 6 (.L [2,6,8]) (.S 4 5 (.L [2,4,8]) (.S 9 10 (.S 7 9 (.L [1,6,9]) (.S 7 8
  (.S 8 10 (.L [1,6,8]) (.C 4)) (.C 10))) (.S 5 7 (.S 7 8 (.S 8 10 (.L [1,6,8]) (.S 4 10 (.S 8 9
  (.L [1,4,8]) (.C 7)) (.C 7))) (.C 4)) (.C 8))))) (.S 8 10 (.S 7 8 (.L [1,6,8]) (.S 9 10 (.S 7 9
  (.L [1,6,9]) (.S 4 5 (.S 4 10 (.S 7 10 (.L [1,4,10]) (.C 5)) (.C 5)) (.C 10))) (.C 5))) (.S 7 9
  (.S 9 10 (.L [1,6,9]) (.C 5)) (.C 5))))) (.S 7 8 (.S 7 10 (.S 6 7 (.L [1,6,7]) (.S 8 9 (.S 4 8
  (.S 4 10 (.L [1,4,8]) (.S 8 10 (.L [1,4,8]) (.S 7 9 (.S 9 10 (.L [1,6,9]) (.C 5)) (.C 5)))) (.S
  9 10 (.S 7 9 (.L [1,6,9]) (.S 4 5 (.S 4 10 (.S 8 10 (.L [1,4,10]) (.C 5)) (.C 5)) (.C 10))) (.C
  5))) (.S 4 10 (.S 5 7 (.S 7 9 (.L [1,5,7]) (.S 4 5 (.S 5 6 (.L [2,5,7]) (.C 10)) (.C 10))) (.C
  10)) (.C 5)))) (.S 8 9 (.S 9 10 (.S 7 9 (.L [1,6,9]) (.S 6 7 (.L [1,6,9]) (.S 4 8 (.S 8 10 (.L
  [1,4,8]) (.S 4 10 (.L [1,4,8]) (.C 5))) (.C 5)))) (.S 4 8 (.S 4 10 (.L [1,4,8]) (.S 8 10 (.L
  [1,4,8]) (.C 5))) (.C 5))) (.C 5))) (.S 9 10 (.S 8 9 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L [1,6,9])
  (.S 4 5 (.S 4 10 (.S 5 6 (.S 5 7 (.L [2,5,7]) (.C 10)) (.C 10)) (.C 5)) (.C 10)))) (.S 4 5 (.S 4
  10 (.S 5 7 (.S 5 6 (.L [2,5,7]) (.S 6 7 (.L [2,5,7]) (.C 10))) (.C 10)) (.C 5)) (.C 10))) (.C
  5)))))

def T4P34_20 : Tree := (.S 4 5 (.S 4 6 (.L [2,4,10]) (.S 5 7 (.S 5 6 (.L [2,5,7]) (.S 6 7 (.L
  [2,5,7]) (.S 7 8 (.S 7 10 (.S 5 9 (.L [1,5,7]) (.S 7 9 (.L [1,5,7]) (.S 6 8 (.S 4 8 (.L [2,4,8])
  (.S 8 9 (.S 8 10 (.L [1,6,8]) (.C 5)) (.C 10))) (.C 4)))) (.S 8 9 (.S 4 8 (.L [1,4,8]) (.S 6 8
  (.S 8 10 (.L [1,6,8]) (.C 9)) (.C 9))) (.C 4))) (.S 5 9 (.S 8 9 (.S 9 10 (.L [1,5,9]) (.C 4))
  (.C 4)) (.C 4))))) (.S 4 8 (.S 6 8 (.L [2,4,8]) (.S 7 8 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L
  [1,4,8]) (.S 7 10 (.S 9 10 (.L [1,4,10]) (.S 5 6 (.S 5 9 (.L [2,5,9]) (.C 7)) (.C 7))) (.C 5))))
  (.S 7 10 (.S 4 9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.C 5))) (.C 9)))) (.S 7 10 (.S 8 10 (.S 4
  9 (.L [1,4,10]) (.S 9 10 (.L [1,4,10]) (.S 5 9 (.S 5 6 (.L [2,5,9]) (.S 6 7 (.S 6 8 (.S 7 9 (.L
  [1,6,7]) (.C 8)) (.C 7)) (.C 8))) (.S 6 7 (.S 6 8 (.S 7 9 (.L [1,6,7]) (.C 8)) (.C 7)) (.C
  8))))) (.S 6 7 (.S 7 9 (.S 6 8 (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.C 9))) (.C 5)) (.C 9))) (.S 6
  8 (.S 8 9 (.S 8 10 (.S 6 7 (.L [1,6,8]) (.S 7 8 (.L [1,6,8]) (.C 9))) (.C 9)) (.C 5)) (.C
  9)))))) (.S 4 9 (.S 4 8 (.S 7 10 (.L [1,4,10]) (.S 7 8 (.L [1,4,8]) (.S 7 9 (.L [1,4,9]) (.S 5 9
  (.S 4 6 (.L [2,4,9]) (.S 5 6 (.L [2,5,9]) (.S 5 7 (.S 6 7 (.S 6 8 (.S 8 9 (.S 8 10 (.L [1,6,8])
  (.C 9)) (.C 10)) (.C 9)) (.C 9)) (.C 8)))) (.C 6))))) (.S 5 9 (.S 4 6 (.L [2,4,9]) (.S 5 6 (.L
  [2,5,9]) (.S 7 10 (.S 8 10 (.L [1,4,10]) (.S 7 9 (.S 8 9 (.L [1,4,9]) (.C 7)) (.C 5))) (.S 6 8
  (.S 8 9 (.S 7 9 (.L [1,4,9]) (.S 5 7 (.S 9 10 (.L [1,5,9]) (.C 8)) (.C 8))) (.C 5)) (.C 9)))))
  (.S 7 9 (.S 8 9 (.L [1,4,9]) (.S 7 10 (.S 8 10 (.L [1,4,10]) (.S 4 6 (.S 5 6 (.S 6 8 (.L
  [2,6,8]) (.C 7)) (.C 7)) (.C 7))) (.C 6))) (.S 7 10 (.S 8 10 (.L [1,4,10]) (.C 6)) (.C 6)))))
  (.S 7 10 (.S 9 10 (.S 4 8 (.L [1,4,10]) (.S 8 10 (.L [1,4,10]) (.S 5 9 (.S 8 9 (.S 5 7 (.L
  [1,5,9]) (.S 7 9 (.L [1,5,9]) (.C 6))) (.S 4 6 (.S 5 6 (.S 6 8 (.L [2,6,8]) (.C 7)) (.C 7)) (.C
  7))) (.S 4 6 (.S 5 6 (.S 6 8 (.L [2,6,8]) (.C 7)) (.C 7)) (.C 7))))) (.S 7 8 (.S 5 7 (.S 7 9 (.L
  [1,5,7]) (.S 5 9 (.L [1,5,7]) (.S 4 6 (.S 6 7 (.L [2,6,7]) (.C 8)) (.C 8)))) (.S 4 8 (.S 8 9 (.L
  [1,4,8]) (.C 6)) (.C 6))) (.C 6))) (.S 8 9 (.S 4 8 (.S 7 8 (.L [1,4,8]) (.S 5 9 (.S 9 10 (.S 5 7
  (.L [1,5,9]) (.S 7 9 (.L [1,5,9]) (.C 6))) (.C 6)) (.C 6))) (.S 5 9 (.S 9 10 (.S 5 7 (.L
  [1,5,9]) (.S 7 9 (.L [1,5,9]) (.C 6))) (.C 6)) (.C 6))) (.C 6)))))

def T4P34_23 : Tree := (.S 6 8 (.S 4 8 (.S 4 5 (.L [2,4,8]) (.S 7 8 (.S 8 10 (.L [1,4,8]) (.S 8 9
  (.S 6 10 (.L [1,6,8]) (.S 5 7 (.S 7 10 (.L [1,5,7]) (.S 5 10 (.L [1,5,7]) (.C 9))) (.S 6 7 (.S 7
  9 (.S 7 10 (.L [1,6,7]) (.C 9)) (.C 4)) (.C 9)))) (.S 9 10 (.S 7 9 (.L [1,4,9]) (.S 5 7 (.S 5 10
  (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.S 6 7 (.S 6 10 (.L [1,6,10]) (.C 9)) (.C 4)))) (.S 6 10 (.S
  6 7 (.L [1,6,10]) (.S 7 10 (.L [1,6,10]) (.C 8))) (.C 4)))) (.C 7)))) (.S 7 9 (.S 9 10 (.L
  [1,4,9]) (.S 6 7 (.S 6 10 (.L [1,6,7]) (.S 7 10 (.L [1,6,7]) (.S 5 10 (.S 8 9 (.L [1,5,9]) (.S 5
  7 (.S 8 10 (.L [1,5,10]) (.C 9)) (.C 4))) (.C 8)))) (.S 5 10 (.S 8 9 (.L [1,5,9]) (.S 8 10 (.S 5
  7 (.L [1,5,10]) (.S 7 10 (.L [1,5,10]) (.C 9))) (.C 7))) (.C 4)))) (.S 8 9 (.S 5 7 (.S 5 10 (.L
  [1,5,9]) (.S 9 10 (.L [1,5,9]) (.S 6 7 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.C 7))) (.C
  4)))) (.S 6 7 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.C 4))) (.C 10))) (.C 10))))) (.S 8 9
  (.S 6 7 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.S 7 9 (.S 9 10 (.L [1,4,9]) (.S 5 10 (.L
  [1,5,9]) (.C 7))) (.C 5)))) (.S 7 8 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.S 5 7 (.S 9 10
  (.L [1,5,9]) (.C 5)) (.C 9)))) (.S 9 10 (.S 7 9 (.L [1,4,9]) (.S 5 7 (.L [1,5,9]) (.C 10))) (.C
  5)))) (.S 6 7 (.S 6 10 (.S 7 9 (.L [1,6,7]) (.S 9 10 (.L [1,6,10]) (.C 5))) (.S 5 10 (.S 7 9 (.S
  7 10 (.L [1,6,7]) (.C 5)) (.C 5)) (.C 7))) (.S 5 7 (.S 6 10 (.S 7 8 (.S 7 10 (.L [1,5,7]) (.C
  5)) (.C 10)) (.C 5)) (.C 10))))) (.S 7 8 (.S 8 10 (.S 4 8 (.L [1,4,8]) (.S 5 7 (.S 5 10 (.L
  [1,5,7]) (.S 7 10 (.L [1,5,7]) (.S 6 7 (.S 4 5 (.L [2,5,7]) (.S 6 10 (.S 9 10 (.L [1,6,10]) (.C
  7)) (.C 9))) (.C 9)))) (.S 7 9 (.S 6 7 (.S 6 10 (.L [1,6,7]) (.S 7 10 (.L [1,6,7]) (.C 9))) (.S
  8 9 (.S 9 10 (.L [1,4,9]) (.C 5)) (.C 10))) (.C 10)))) (.S 7 9 (.S 9 10 (.S 8 9 (.L [1,4,9]) (.S
  4 8 (.L [1,4,9]) (.S 4 5 (.S 5 10 (.S 6 10 (.L [2,5,10]) (.C 7)) (.C 7)) (.C 7)))) (.S 5 10 (.S
  5 7 (.L [1,5,7]) (.S 8 9 (.L [1,5,9]) (.S 4 5 (.S 6 10 (.L [2,5,10]) (.C 7)) (.C 7)))) (.C 7)))
  (.C 5))) (.S 9 10 (.S 7 9 (.S 8 9 (.L [1,4,9]) (.S 4 8 (.L [1,4,9]) (.S 4 5 (.S 5 7 (.S 6 7 (.L
  [2,5,7]) (.C 10)) (.C 10)) (.C 10)))) (.S 5 7 (.S 8 9 (.L [1,5,9]) (.S 4 5 (.S 6 7 (.L [2,5,7])
  (.C 10)) (.C 10))) (.C 10))) (.C 5))))

def T4P34_22 : Tree := (.S 5 6 (.L [2,5,9]) T4P34_23)

def T4P34_21 : Tree := (.S 4 6 (.L [2,4,9]) T4P34_22)

def T4P34_24 : Tree := (.S 4 5 (.S 5 6 (.L [2,5,9]) (.S 4 8 (.S 6 8 (.L [2,4,8]) (.S 4 6 (.L
  [2,4,8]) (.S 7 8 (.S 8 10 (.S 8 9 (.L [1,4,8]) (.S 5 7 (.S 5 10 (.L [1,5,7]) (.S 6 7 (.L
  [2,5,7]) (.S 7 10 (.L [1,5,7]) (.C 5)))) (.S 6 7 (.S 7 9 (.S 6 10 (.L [1,6,7]) (.S 7 10 (.L
  [1,6,7]) (.C 5))) (.C 10)) (.C 10)))) (.S 6 7 (.S 5 7 (.L [2,5,7]) (.S 7 9 (.S 6 10 (.L [1,6,7])
  (.S 7 10 (.L [1,6,7]) (.C 9))) (.C 5))) (.C 5))) (.S 6 10 (.S 5 10 (.L [2,5,10]) (.S 8 10 (.S 9
  10 (.S 6 7 (.L [1,6,10]) (.S 7 10 (.L [1,6,10]) (.C 9))) (.C 5)) (.C 5))) (.C 5))))) (.S 5 7 (.S
  6 7 (.L [2,5,7]) (.S 7 8 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.S 6 8 (.S 8 9 (.S 9 10
  (.L [1,5,9]) (.C 8)) (.C 4)) (.C 9)))) (.S 8 9 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.C
  4))) (.C 10)))) (.S 7 9 (.S 8 9 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.S 6 7 (.S 6 8 (.S
  6 10 (.L [1,6,7]) (.S 7 10 (.L [1,6,7]) (.C 8))) (.C 7)) (.C 8)))) (.S 6 7 (.S 6 10 (.S 5 10 (.L
  [2,5,10]) (.S 6 8 (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.C 10)))) (.S 5 10 (.S 7 10 (.S 8 10 (.L
  [1,5,10]) (.C 7)) (.C 4)) (.C 7))) (.C 10))) (.S 6 8 (.S 8 9 (.S 6 10 (.S 5 10 (.L [2,5,10]) (.S
  6 7 (.L [1,6,8]) (.S 7 8 (.L [1,6,8]) (.C 10)))) (.S 5 10 (.S 7 10 (.S 8 10 (.L [1,5,10]) (.C
  4)) (.C 8)) (.C 8))) (.C 10)) (.C 10)))))) (.S 8 9 (.S 5 7 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L
  [1,5,9]) (.S 7 8 (.S 7 10 (.L [1,5,7]) (.S 4 8 (.S 8 10 (.L [1,4,8]) (.C 6)) (.C 6))) (.C 6))))
  (.S 7 9 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.S 4 8 (.S 7 8 (.S 8 10 (.L [1,4,8]) (.C
  6)) (.C 6)) (.C 6)))) (.S 8 10 (.S 7 8 (.S 6 8 (.L [1,6,8]) (.S 4 8 (.L [1,4,8]) (.S 4 6 (.S 5 6
  (.S 6 7 (.L [2,6,7]) (.C 10)) (.C 10)) (.C 10)))) (.S 5 10 (.S 7 10 (.L [1,5,10]) (.C 6)) (.C
  6))) (.C 6)))) (.S 5 7 (.S 5 10 (.S 7 8 (.L [1,5,7]) (.S 8 10 (.L [1,5,10]) (.C 6))) (.S 7 8 (.S
  7 10 (.L [1,5,7]) (.C 6)) (.C 6))) (.S 5 10 (.S 7 10 (.S 8 10 (.L [1,5,10]) (.C 6)) (.C 6)) (.C
  6)))))

def T4P34_26 : Tree := (.S 5 7 (.S 6 7 (.L [2,5,7]) (.S 5 6 (.L [2,5,7]) (.S 4 8 (.S 6 8 (.L
  [2,4,8]) (.S 8 10 (.S 7 8 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L [1,4,8]) (.S 6 10 (.S 5 10 (.L
  [2,5,10]) (.S 7 9 (.S 7 10 (.L [1,5,7]) (.C 8)) (.C 10))) (.C 5)))) (.S 4 9 (.S 7 9 (.S 9 10 (.L
  [1,4,9]) (.C 5)) (.C 10)) (.C 10))) (.S 4 9 (.S 7 9 (.S 9 10 (.L [1,4,9]) (.C 5)) (.C 5)) (.C
  5)))) (.S 8 9 (.S 7 8 (.S 6 8 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.S 4 9 (.S 7 9 (.S 9
  10 (.L [1,4,9]) (.C 7)) (.C 5)) (.C 7)))) (.S 7 9 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7])
  (.C 9))) (.C 10))) (.S 4 9 (.S 7 9 (.S 9 10 (.L [1,4,9]) (.C 5)) (.C 10)) (.C 10))) (.S 6 10 (.S
  5 10 (.L [2,5,10]) (.S 7 8 (.S 7 9 (.S 7 10 (.L [1,5,7]) (.C 5)) (.C 10)) (.C 10))) (.C 5))))))
  (.S 5 10 (.S 6 10 (.L [2,5,10]) (.S 5 6 (.L [2,5,10]) (.S 7 10 (.S 8 10 (.S 9 10 (.L [1,5,10])
  (.S 6 7 (.S 7 9 (.S 6 8 (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.C 5))) (.C 8)) (.C 8))) (.S 6 7 (.S
  7 9 (.S 6 8 (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.C 9))) (.C 4)) (.C 4))) (.S 4 9 (.S 6 8 (.S 4 8
  (.L [2,4,8]) (.S 7 9 (.S 8 9 (.S 9 10 (.L [1,4,9]) (.C 8)) (.C 5)) (.C 8))) (.C 4)) (.C 8)))))
  (.S 4 8 (.S 6 8 (.L [2,4,8]) (.S 7 8 (.S 8 10 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L [1,4,8]) (.S 6 7
  (.S 6 10 (.S 7 9 (.L [1,6,7]) (.C 10)) (.C 7)) (.C 10)))) (.S 4 9 (.S 6 7 (.S 7 9 (.S 9 10 (.L
  [1,4,9]) (.C 7)) (.C 5)) (.C 9)) (.C 7))) (.S 4 9 (.S 6 10 (.S 7 9 (.S 9 10 (.L [1,4,9]) (.C 5))
  (.C 10)) (.C 9)) (.C 10)))) (.S 4 9 (.S 7 9 (.S 8 9 (.S 9 10 (.L [1,4,9]) (.S 6 7 (.S 6 8 (.S 6
  10 (.L [1,6,7]) (.S 7 10 (.L [1,6,7]) (.C 8))) (.C 7)) (.C 8))) (.S 6 7 (.S 6 10 (.S 6 8 (.L
  [1,6,7]) (.S 7 8 (.L [1,6,7]) (.C 10))) (.C 7)) (.C 10))) (.S 6 8 (.S 6 10 (.S 8 9 (.S 6 7 (.L
  [1,6,8]) (.S 7 8 (.L [1,6,8]) (.C 10))) (.C 10)) (.C 8)) (.C 10))) (.C 6)))))

def T4P34_25 : Tree := (.S 4 6 (.S 4 8 (.L [2,4,8]) (.S 4 9 (.L [2,4,9]) (.S 5 6 (.S 6 7 (.L
  [2,6,7]) (.S 5 7 (.L [2,5,7]) (.S 5 10 (.L [2,5,10]) (.C 6)))) (.S 6 7 (.S 5 7 (.L [2,5,7]) (.S
  5 10 (.S 6 10 (.L [2,5,10]) (.S 7 10 (.S 8 10 (.S 9 10 (.L [1,5,10]) (.S 6 8 (.S 7 9 (.L
  [1,6,7]) (.C 8)) (.C 7))) (.C 7)) (.C 8))) (.C 6))) (.S 7 8 (.S 5 10 (.S 6 10 (.L [2,5,10]) (.S
  6 8 (.S 8 10 (.S 8 9 (.L [1,6,8]) (.S 5 7 (.S 7 9 (.L [1,5,7]) (.C 10)) (.C 10))) (.C 7)) (.C
  5))) (.S 5 7 (.S 7 10 (.S 7 9 (.L [1,5,7]) (.S 6 8 (.S 6 10 (.S 8 9 (.L [1,6,8]) (.C 10)) (.C
  8)) (.C 10))) (.C 8)) (.C 6))) (.C 10)))))) T4P34_26)

def T4P34 : Tree := (.S 4 7 (.S 5 7 (.S 6 7 (.L [2,3,7]) (.S 4 6 (.L [2,4,7]) (.S 5 6 (.L [2,5,7])
  (.S 4 8 T4P34_0 (.S 5 9 (.S 5 10 (.S 5 8 (.L [1,3,5]) (.S 7 8 (.L [1,5,7]) (.S 8 9 (.L [1,5,9])
  (.S 8 10 (.L [1,5,10]) (.S 6 9 (.S 4 9 (.L [2,3,9]) (.S 4 5 (.L [2,5,9]) (.S 6 8 (.S 6 10 (.S 7
  9 (.L [1,6,9]) (.C 10)) (.C 9)) (.C 10)))) (.C 10)))))) (.S 5 8 (.S 7 10 (.L [1,5,7]) (.S 8 10
  (.L [1,5,8]) (.S 9 10 (.L [1,5,9]) (.S 6 9 (.S 4 9 (.L [2,3,9]) (.S 4 5 (.L [2,5,9]) (.S 6 10
  (.S 7 8 (.S 6 8 (.L [1,6,8]) (.S 4 10 (.S 7 9 (.L [1,4,7]) (.C 8)) (.C 9))) (.C 9)) (.C 7))))
  (.S 4 10 (.S 6 8 (.S 4 5 (.L [2,5,8]) (.S 7 8 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L [1,4,7]) (.C 8)))
  (.C 9))) (.C 4)) (.C 8)))))) (.S 6 9 (.S 4 9 (.L [2,3,9]) (.S 4 5 (.L [2,5,9]) (.S 7 8 (.S 7 10
  (.L [1,5,7]) (.S 6 8 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.S 4 10 (.S 7 9 (.L [1,4,7])
  (.C 5)) (.C 9)))) (.S 4 10 (.S 7 9 (.L [1,4,7]) (.S 9 10 (.S 8 9 (.L [1,5,9]) (.S 8 10 (.L
  [1,4,10]) (.C 7))) (.C 8))) (.C 9)))) (.S 8 9 (.S 9 10 (.L [1,5,9]) (.S 6 10 (.S 7 9 (.L
  [1,6,9]) (.S 7 10 (.S 6 8 (.L [1,6,10]) (.S 8 10 (.L [1,6,10]) (.C 9))) (.C 8))) (.C 5))) (.S 6
  8 (.S 7 9 (.S 6 10 (.L [1,6,9]) (.S 9 10 (.L [1,6,9]) (.C 5))) (.C 10)) (.C 10)))))) (.S 7 8 (.S
  7 10 (.L [1,5,7]) (.S 8 9 (.S 9 10 (.L [1,5,9]) (.S 4 10 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L
  [1,4,7]) (.S 4 5 (.S 6 10 (.L [2,4,10]) (.C 8)) (.C 8)))) (.C 8))) (.C 4))) (.S 8 9 (.S 9 10 (.L
  [1,5,9]) (.C 4)) (.C 10)))))) (.S 6 10 T4P34_1 (.S 4 9 (.S 4 10 (.S 7 8 (.L [1,4,7]) (.S 8 9 (.L
  [1,4,9]) (.S 8 10 (.L [1,4,10]) (.S 5 8 (.S 6 9 (.S 4 5 (.L [2,4,9]) (.S 7 9 (.S 5 10 (.L
  [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 9))) (.C 10))) (.C 5)) (.C 9))))) (.S 9 10 (.S 8 9 (.L
  [1,4,9]) (.S 6 9 (.S 4 5 (.L [2,4,9]) (.S 5 10 (.S 5 8 (.L [1,5,10]) (.S 8 10 (.L [1,5,10]) (.S
  6 8 (.S 7 9 (.L [1,6,9]) (.C 4)) (.C 7)))) (.S 6 8 (.S 7 9 (.L [1,6,9]) (.S 7 8 (.S 7 10 (.L
  [1,4,7]) (.S 8 10 (.L [1,6,8]) (.C 9))) (.C 10))) (.C 7)))) (.S 7 8 (.S 7 10 (.L [1,4,7]) (.C
  5)) (.C 5)))) (.S 7 8 (.S 7 10 (.L [1,4,7]) (.S 6 9 (.S 4 5 (.L [2,4,9]) (.S 5 10 (.S 7 9 (.L
  [1,5,7]) (.C 8)) (.C 8))) (.S 5 10 (.S 7 9 (.L [1,5,7]) (.C 8)) (.C 8)))) (.S 5 8 (.S 6 9 (.S 4
  5 (.L [2,4,9]) (.S 8 9 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 7))) (.S 6 8 (.S 7 9 (.S
  5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.C 8))) (.C 10)) (.C 7)))) (.C 5)) (.C 4))))) (.S 7 9
  (.S 7 8 (.S 5 10 (.L [1,5,7]) (.S 4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7]) (.S 6 9 (.S 9 10 (.S 6
  8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9]) (.C 7))) (.C 8)) (.C 8))))) (.S 9 10 (.S 6 9 (.S 6 8 (.L
  [1,6,9]) (.S 8 9 (.L [1,6,9]) (.S 4 10 (.S 8 10 (.L [1,4,10]) (.C 5)) (.C 5)))) (.S 4 10 (.S 8
  10 (.L [1,4,10]) (.C 5)) (.C 5))) (.C 5))) (.S 8 10 (.S 9 10 (.S 4 10 (.L [1,4,10]) (.S 5 10 (.L
  [1,5,10]) (.C 8))) (.C 8)) (.C 5)))))))))) (.S 6 7 (.S 4 5 (.L [2,4,7]) (.S 5 6 (.L [2,6,7]) (.S
  4 8 T4P34_2 (.S 6 9 (.S 6 10 (.S 6 8 (.L [1,3,6]) (.S 7 8 (.L [1,6,7]) (.S 8 9 (.L [1,6,9]) (.S
  8 10 (.L [1,6,10]) (.S 5 9 (.S 4 9 (.L [2,3,9]) (.S 4 6 (.L [2,6,9]) (.S 5 8 (.S 5 10 (.S 7 9
  (.L [1,5,9]) (.C 10)) (.C 9)) (.C 10)))) (.C 10)))))) (.S 6 8 (.S 7 10 (.L [1,6,7]) (.S 8 10 (.L
  [1,6,8]) (.S 9 10 (.L [1,6,9]) (.S 5 9 (.S 4 9 (.L [2,3,9]) (.S 4 6 (.L [2,6,9]) (.S 5 10 (.S 7
  8 (.S 5 8 (.L [1,5,8]) (.S 4 10 (.S 7 9 (.L [1,4,7]) (.C 8)) (.C 9))) (.C 9)) (.C 7)))) (.S 4 10
  (.S 5 8 (.S 4 6 (.L [2,6,8]) (.S 7 8 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L [1,4,7]) (.C 8))) (.C 9)))
  (.C 4)) (.C 8)))))) (.S 5 9 (.S 4 9 (.L [2,3,9]) (.S 4 6 (.L [2,6,9]) (.S 7 8 (.S 7 10 (.L
  [1,6,7]) (.S 5 8 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.S 4 10 (.S 7 9 (.L [1,4,7]) (.C
  6)) (.C 9)))) (.S 4 10 (.S 7 9 (.L [1,4,7]) (.S 9 10 (.S 8 9 (.L [1,6,9]) (.S 8 10 (.L [1,4,10])
  (.C 7))) (.C 8))) (.C 9)))) (.S 8 9 (.S 9 10 (.L [1,6,9]) (.S 5 10 (.S 7 9 (.L [1,5,9]) (.S 7 10
  (.S 5 8 (.L [1,5,10]) (.S 8 10 (.L [1,5,10]) (.C 9))) (.C 8))) (.C 6))) (.S 5 8 (.S 7 9 (.S 5 10
  (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.C 6))) (.C 10)) (.C 10)))))) (.S 7 8 (.S 7 10 (.L [1,6,7])
  (.S 8 9 (.S 9 10 (.L [1,6,9]) (.S 4 10 (.S 4 9 (.L [1,4,7]) (.S 7 9 (.L [1,4,7]) (.S 4 6 (.S 5
  10 (.L [2,4,10]) (.C 8)) (.C 8)))) (.C 8))) (.C 4))) (.S 8 9 (.S 9 10 (.L [1,6,9]) (.C 4)) (.C
  10)))))) (.S 5 10 T4P34_3 (.S 4 9 (.S 4 10 (.S 7 8 (.L [1,4,7]) (.S 8 9 (.L [1,4,9]) (.S 8 10
  (.L [1,4,10]) (.S 5 9 (.S 4 6 (.L [2,4,9]) (.S 6 8 (.S 7 9 (.S 6 10 (.L [1,6,7]) (.S 7 10 (.L
  [1,6,7]) (.C 9))) (.C 10)) (.C 9))) (.C 6))))) (.S 9 10 (.S 8 9 (.L [1,4,9]) (.S 5 9 (.S 4 6 (.L
  [2,4,9]) (.S 6 10 (.S 6 8 (.L [1,6,10]) (.S 8 10 (.L [1,6,10]) (.S 5 8 (.S 7 9 (.L [1,5,9]) (.C
  4)) (.C 7)))) (.S 5 8 (.S 7 9 (.L [1,5,9]) (.S 7 8 (.S 7 10 (.L [1,4,7]) (.S 8 10 (.L [1,5,8])
  (.C 9))) (.C 10))) (.C 7)))) (.S 7 8 (.S 7 10 (.L [1,4,7]) (.C 6)) (.C 6)))) (.S 7 8 (.S 7 10
  (.L [1,4,7]) (.S 5 9 (.S 4 6 (.L [2,4,9]) (.S 6 10 (.S 7 9 (.L [1,6,7]) (.C 8)) (.C 8))) (.S 5 8
  (.S 6 10 (.S 7 9 (.L [1,6,7]) (.C 8)) (.C 8)) (.C 6)))) (.S 5 9 (.S 4 6 (.L [2,4,9]) (.S 6 8 (.S
  8 9 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.C 7))) (.S 5 8 (.S 7 9 (.S 6 10 (.L [1,6,7])
  (.S 7 10 (.L [1,6,7]) (.C 8))) (.C 10)) (.C 7))) (.C 4))) (.C 6))))) (.S 7 9 (.S 7 8 (.S 6 10
  (.L [1,6,7]) (.S 4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7]) (.S 5 9 (.S 9 10 (.S 5 8 (.L [1,5,9])
  (.S 8 9 (.L [1,5,9]) (.C 7))) (.C 8)) (.C 8))))) (.S 9 10 (.S 5 9 (.S 5 8 (.L [1,5,9]) (.S 8 9
  (.L [1,5,9]) (.S 4 10 (.S 8 10 (.L [1,4,10]) (.C 6)) (.C 6)))) (.S 4 10 (.S 8 10 (.L [1,4,10])
  (.C 6)) (.C 6))) (.C 6))) (.S 8 10 (.S 9 10 (.S 4 10 (.L [1,4,10]) (.S 6 10 (.L [1,6,10]) (.C
  8))) (.C 8)) (.C 6))))))))) (.S 4 5 (.S 4 6 (.L [2,4,7]) (.S 5 6 (.S 5 8 (.L [2,5,8]) (.S 5 9
  (.L [2,5,9]) (.S 5 10 (.L [2,5,10]) (.S 4 8 (.S 6 8 (.L [2,4,8]) (.S 4 9 (.S 4 10 (.L [1,3,4])
  (.S 6 9 (.L [2,4,9]) (.S 7 10 (.L [1,4,7]) (.S 8 10 (.L [1,4,8]) (.C 9))))) (.S 7 9 (.S 4 10 (.L
  [1,4,7]) (.S 7 10 (.L [1,4,7]) (.S 6 9 (.S 8 9 (.S 8 10 (.L [1,4,8]) (.C 9)) (.C 5)) (.C 8))))
  (.S 8 9 (.S 4 10 (.L [1,4,8]) (.S 8 10 (.L [1,4,8]) (.C 5))) (.C 10))))) (.S 4 9 (.S 6 9 (.L
  [2,4,9]) (.S 7 8 (.S 4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7]) (.S 6 8 (.S 8 9 (.S 9 10 (.L
  [1,4,9]) (.C 8)) (.C 5)) (.C 9)))) (.S 8 9 (.S 4 10 (.L [1,4,9]) (.S 9 10 (.L [1,4,9]) (.C 5)))
  (.C 10)))) (.S 7 8 (.S 7 9 (.S 4 10 (.L [1,4,7]) (.S 7 10 (.L [1,4,7]) (.S 6 8 (.S 6 9 (.S 6 10
  (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.C 9))) (.C 8)) (.C 9)))) (.S 6 8 (.S 6 10 (.S 4 10 (.L
  [2,4,10]) (.S 6 9 (.L [1,6,8]) (.S 8 9 (.L [1,6,8]) (.C 10)))) (.S 4 10 (.S 8 10 (.S 9 10 (.L
  [1,4,10]) (.C 8)) (.C 5)) (.C 8))) (.C 10))) (.S 6 9 (.S 7 9 (.S 6 10 (.S 4 10 (.L [2,4,10]) (.S
  6 8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9]) (.C 10)))) (.S 4 10 (.S 8 10 (.S 9 10 (.L [1,4,10]) (.C
  5)) (.C 9)) (.C 9))) (.C 10)) (.C 10)))))))) T4P34_4)) (.S 4 8 (.S 4 9 (.S 4 10 (.L [1,3,4]) (.S
  7 10 (.L [1,4,7]) (.S 8 10 (.L [1,4,8]) (.S 9 10 (.L [1,4,9]) (.S 5 8 (.S 6 8 (.L [2,3,8]) (.S 4
  6 (.L [2,4,8]) (.S 5 6 (.L [2,5,8]) (.S 5 10 (.S 6 9 (.S 5 9 (.L [2,3,9]) (.S 6 10 (.S 7 8 (.S 8
  9 (.L [1,5,8]) (.C 7)) (.C 9)) (.C 8))) (.C 5)) (.C 9))))) (.S 5 9 (.S 6 9 (.L [2,3,9]) (.S 4 6
  (.L [2,4,9]) (.S 5 6 (.L [2,5,9]) (.S 5 10 (.S 6 8 (.S 6 10 (.S 7 8 (.S 8 9 (.L [1,6,8]) (.C 7))
  (.C 9)) (.C 9)) (.C 9)) (.C 8))))) (.C 6))))))) (.S 4 10 (.S 7 9 (.L [1,4,7]) (.S 8 9 (.L
  [1,4,8]) (.S 9 10 (.L [1,4,10]) (.S 5 8 (.S 6 8 (.L [2,3,8]) (.S 4 6 (.L [2,4,8]) (.S 5 6 (.L
  [2,5,8]) (.S 5 9 (.S 6 10 (.S 5 10 (.L [2,3,10]) (.S 6 9 (.S 7 8 (.S 8 10 (.L [1,5,8]) (.C 7))
  (.C 10)) (.C 8))) (.C 5)) (.C 10))))) (.S 5 10 (.S 6 10 (.L [2,3,10]) (.S 4 6 (.L [2,4,10]) (.S
  5 6 (.L [2,5,10]) (.S 5 9 (.S 6 8 (.S 6 9 (.S 7 8 (.S 8 10 (.L [1,6,8]) (.C 7)) (.C 10)) (.C
  10)) (.C 10)) (.C 8))))) (.C 6)))))) (.S 5 8 (.S 6 8 (.L [2,3,8]) (.S 4 6 (.L [2,4,8]) (.S 5 6
  (.L [2,5,8]) (.S 7 9 (.S 7 10 (.L [1,4,7]) (.S 8 9 (.S 8 10 (.L [1,4,8]) (.S 5 10 (.S 7 8 (.L
  [1,5,8]) (.C 9)) (.C 9))) (.C 5))) (.S 7 10 (.S 8 10 (.S 8 9 (.L [1,4,8]) (.S 5 9 (.S 7 8 (.L
  [1,5,8]) (.C 10)) (.C 10))) (.C 5)) (.C 8)))))) (.S 7 9 (.S 7 10 (.L [1,4,7]) (.S 8 9 (.S 8 10
  (.L [1,4,8]) (.S 5 9 (.S 5 10 (.L [1,5,9]) (.S 9 10 (.L [1,5,9]) (.C 6))) (.C 6))) (.C 6))) (.S
  8 10 (.S 8 9 (.L [1,4,8]) (.S 5 10 (.S 7 10 (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,5,10]) (.C
  6))) (.C 6)) (.C 6))) (.C 6)))))) (.S 4 9 (.S 4 10 (.S 7 8 (.L [1,4,7]) (.S 8 9 (.L [1,4,9]) (.S
  8 10 (.L [1,4,10]) (.S 5 9 (.S 6 9 (.L [2,3,9]) (.S 4 6 (.L [2,4,9]) (.S 5 6 (.L [2,5,9]) (.S 5
  8 (.S 6 10 (.S 5 10 (.L [2,3,10]) (.S 6 8 (.S 7 9 (.S 9 10 (.L [1,5,9]) (.C 7)) (.C 10)) (.C
  9))) (.C 5)) (.C 10))))) (.S 5 10 (.S 6 10 (.L [2,3,10]) (.S 4 6 (.L [2,4,10]) (.S 5 6 (.L
  [2,5,10]) (.S 5 8 (.S 6 8 (.S 6 9 (.S 7 9 (.S 9 10 (.L [1,6,9]) (.C 7)) (.C 10)) (.C 10)) (.C
  10)) (.C 9))))) (.C 6)))))) (.S 5 9 (.S 6 9 (.L [2,3,9]) (.S 4 6 (.L [2,4,9]) (.S 5 6 (.L
  [2,5,9]) (.S 7 8 (.S 7 10 (.L [1,4,7]) (.S 8 9 (.S 9 10 (.L [1,4,9]) (.S 5 10 (.S 7 9 (.L
  [1,5,9]) (.C 8)) (.C 8))) (.C 5))) (.S 7 10 (.S 9 10 (.S 8 9 (.L [1,4,9]) (.S 5 8 (.S 7 9 (.L
  [1,5,9]) (.C 10)) (.C 10))) (.C 5)) (.C 9)))))) (.S 7 8 (.S 7 10 (.L [1,4,7]) (.S 8 9 (.S 9 10
  (.L [1,4,9]) (.S 5 8 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 6))) (.C 6))) (.C 6))) (.S
  9 10 (.S 8 9 (.L [1,4,9]) (.S 5 10 (.S 7 10 (.S 5 8 (.L [1,5,10]) (.S 8 10 (.L [1,5,10]) (.C
  6))) (.C 6)) (.C 6))) (.C 6))))) T4P34_6))))) (.S 5 8 (.S 6 8 (.S 4 8 (.L [2,3,8]) (.S 4 5 (.L
  [2,5,8]) (.S 4 6 (.L [2,6,8]) (.S 5 9 (.S 5 10 (.S 5 7 (.L [1,3,5]) (.S 7 9 (.L [1,5,9]) (.S 7
  10 (.L [1,5,10]) (.S 7 8 (.L [1,5,8]) (.S 4 9 (.S 6 9 (.L [2,3,9]) (.S 5 6 (.L [2,5,9]) (.S 6 7
  (.S 6 10 (.S 8 9 (.L [1,6,8]) (.C 10)) (.C 8)) (.C 10)))) (.S 4 10 (.S 6 10 (.L [2,3,10]) (.S 5
  6 (.L [2,5,10]) (.S 6 7 (.S 6 9 (.S 8 10 (.L [1,6,8]) (.C 9)) (.C 8)) (.C 10)))) (.C 6)))))))
  (.S 5 7 (.S 7 10 (.L [1,5,7]) (.S 8 10 (.L [1,5,8]) (.S 9 10 (.L [1,5,9]) (.S 4 9 (.S 6 9 (.L
  [2,3,9]) (.S 5 6 (.L [2,5,9]) (.S 6 10 (.S 7 9 (.S 6 7 (.L [1,6,7]) (.S 4 10 (.S 8 9 (.L
  [1,4,9]) (.C 7)) (.C 8))) (.C 8)) (.C 9)))) (.C 6))))) (.S 4 9 (.S 6 9 (.L [2,3,9]) (.S 5 6 (.L
  [2,5,9]) (.S 7 9 (.S 9 10 (.L [1,5,9]) (.S 6 7 (.S 6 10 (.L [1,6,7]) (.S 7 10 (.L [1,6,7]) (.S 4
  10 (.S 8 9 (.L [1,4,9]) (.C 5)) (.C 8)))) (.S 4 10 (.S 8 9 (.L [1,4,9]) (.S 8 10 (.S 7 8 (.L
  [1,5,8]) (.S 7 10 (.L [1,4,10]) (.C 9))) (.C 7))) (.C 8)))) (.S 7 8 (.S 8 10 (.L [1,5,8]) (.S 6
  10 (.S 8 9 (.L [1,6,8]) (.S 9 10 (.S 6 7 (.L [1,6,10]) (.S 7 10 (.L [1,6,10]) (.C 8))) (.C 7)))
  (.C 5))) (.S 6 7 (.S 8 9 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.C 5))) (.C 10)) (.C
  10)))))) (.S 8 10 (.S 7 8 (.L [1,5,8]) (.S 9 10 (.S 7 9 (.L [1,5,9]) (.S 4 10 (.S 7 10 (.L
  [1,4,10]) (.C 6)) (.C 6))) (.C 6))) (.S 7 9 (.S 9 10 (.L [1,5,9]) (.C 6)) (.C 6))))))
  T4P34_7)))) (.S 4 8 (.S 4 6 (.L [2,4,8]) (.S 5 6 (.L [2,5,8]) (.S 5 9 (.S 5 10 (.S 5 7 (.L
  [1,3,5]) (.S 7 8 (.L [1,5,8]) (.S 7 9 (.L [1,5,9]) (.S 7 10 (.L [1,5,10]) (.S 6 9 (.S 4 9 (.L
  [2,3,9]) (.S 4 5 (.L [2,5,9]) (.S 6 7 (.S 6 10 (.S 8 9 (.L [1,6,9]) (.C 10)) (.C 9)) (.C 10))))
  (.C 10)))))) (.S 5 7 (.S 8 10 (.L [1,5,8]) (.S 7 10 (.L [1,5,7]) (.S 9 10 (.L [1,5,9]) (.S 6 9
  (.S 4 9 (.L [2,3,9]) (.S 4 5 (.L [2,5,9]) (.S 6 10 (.S 7 8 (.S 6 7 (.L [1,6,7]) (.S 4 10 (.S 8 9
  (.L [1,4,8]) (.C 7)) (.C 9))) (.C 9)) (.C 8)))) (.S 4 10 (.S 6 7 (.S 4 5 (.L [2,5,7]) (.S 7 8
  (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L [1,4,8]) (.C 7))) (.C 9))) (.C 4)) (.C 7)))))) (.S 6 9 (.S 4 9
  (.L [2,3,9]) (.S 4 5 (.L [2,5,9]) (.S 7 8 (.S 8 10 (.L [1,5,8]) (.S 6 7 (.S 6 10 (.L [1,6,7])
  (.S 7 10 (.L [1,6,7]) (.S 4 10 (.S 8 9 (.L [1,4,8]) (.C 5)) (.C 9)))) (.S 4 10 (.S 8 9 (.L
  [1,4,8]) (.S 9 10 (.S 7 9 (.L [1,5,9]) (.S 7 10 (.L [1,4,10]) (.C 8))) (.C 7))) (.C 9)))) (.S 7
  9 (.S 9 10 (.L [1,5,9]) (.S 6 10 (.S 8 9 (.L [1,6,9]) (.S 8 10 (.S 6 7 (.L [1,6,10]) (.S 7 10
  (.L [1,6,10]) (.C 9))) (.C 7))) (.C 5))) (.S 6 7 (.S 8 9 (.S 6 10 (.L [1,6,9]) (.S 9 10 (.L
  [1,6,9]) (.C 5))) (.C 10)) (.C 10)))))) (.S 7 8 (.S 8 10 (.L [1,5,8]) (.S 7 9 (.S 9 10 (.L
  [1,5,9]) (.S 4 10 (.S 4 9 (.L [1,4,8]) (.S 8 9 (.L [1,4,8]) (.S 4 5 (.S 6 10 (.L [2,4,10]) (.C
  7)) (.C 7)))) (.C 7))) (.C 4))) (.S 7 9 (.S 9 10 (.L [1,5,9]) (.C 4)) (.C 10)))))) (.S 6 10
  T4P34_8 (.S 4 9 (.S 4 10 (.S 7 8 (.L [1,4,8]) (.S 7 9 (.L [1,4,9]) (.S 7 10 (.L [1,4,10]) (.S 5
  7 (.S 6 9 (.S 4 5 (.L [2,4,9]) (.S 8 9 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C 9))) (.C
  10))) (.C 5)) (.C 9))))) (.S 9 10 (.S 7 9 (.L [1,4,9]) (.S 6 9 (.S 4 5 (.L [2,4,9]) (.S 5 10 (.S
  5 7 (.L [1,5,10]) (.S 7 10 (.L [1,5,10]) (.S 6 7 (.S 8 9 (.L [1,6,9]) (.C 4)) (.C 8)))) (.S 6 7
  (.S 8 9 (.L [1,6,9]) (.S 7 8 (.S 7 10 (.L [1,6,7]) (.S 8 10 (.L [1,4,8]) (.C 9))) (.C 10))) (.C
  8)))) (.S 7 8 (.S 8 10 (.L [1,4,8]) (.C 5)) (.C 5)))) (.S 7 8 (.S 8 10 (.L [1,4,8]) (.S 6 9 (.S
  4 5 (.L [2,4,9]) (.S 5 10 (.S 8 9 (.L [1,5,8]) (.C 7)) (.C 7))) (.S 5 10 (.S 8 9 (.L [1,5,8])
  (.C 7)) (.C 7)))) (.S 5 7 (.S 6 9 (.S 4 5 (.L [2,4,9]) (.S 7 9 (.S 5 10 (.L [1,5,7]) (.S 7 10
  (.L [1,5,7]) (.C 8))) (.S 6 7 (.S 7 10 (.S 8 9 (.S 5 10 (.L [1,5,8]) (.S 8 10 (.L [1,5,8]) (.C
  7))) (.C 10)) (.C 8)) (.C 8)))) (.C 5)) (.C 4))))) (.S 8 9 (.S 7 8 (.S 5 10 (.L [1,5,8]) (.S 4
  10 (.L [1,4,8]) (.S 8 10 (.L [1,4,8]) (.S 6 9 (.S 9 10 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L [1,6,9])
  (.C 8))) (.C 7)) (.C 7))))) (.S 9 10 (.S 6 9 (.S 6 7 (.L [1,6,9]) (.S 7 9 (.L [1,6,9]) (.S 4 10
  (.S 7 10 (.L [1,4,10]) (.C 5)) (.C 5)))) (.S 4 10 (.S 7 10 (.L [1,4,10]) (.C 5)) (.C 5))) (.C
  5))) (.S 7 10 (.S 9 10 (.S 4 10 (.L [1,4,10]) (.S 5 10 (.L [1,5,10]) (.C 7))) (.C 7)) (.C
  5)))))))) (.S 4 5 T4P34_9 T4P34_11))) (.S 6 9 (.S 4 9 T4P34_12 (.S 5 9 T4P34_16 (.S 4 6 (.S 5 6
  (.L [2,6,9]) (.S 5 10 (.S 6 10 (.L [2,6,10]) (.S 4 10 (.L [2,4,10]) (.S 6 7 (.S 5 7 (.L [2,6,7])
  (.S 7 10 (.S 6 8 (.L [1,6,7]) (.S 7 8 (.L [1,6,7]) (.S 9 10 (.S 8 10 (.L [1,5,10]) (.S 8 9 (.L
  [1,6,9]) (.C 4))) (.C 4)))) (.S 9 10 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9]) (.C 4))) (.C
  8)))) (.S 9 10 (.S 8 10 (.S 5 7 (.L [1,5,10]) (.S 7 10 (.L [1,5,10]) (.S 7 9 (.S 6 8 (.L
  [1,6,9]) (.S 8 9 (.L [1,6,9]) (.C 4))) (.C 8)))) (.S 7 9 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L
  [1,6,9]) (.S 4 5 (.S 4 8 (.L [2,4,8]) (.C 7)) (.C 7)))) (.C 4))) (.S 5 7 (.S 7 8 (.S 7 9 (.L
  [1,5,7]) (.C 8)) (.C 4)) (.C 8)))))) (.S 4 5 (.S 4 8 (.L [2,4,8]) (.S 4 10 (.L [2,4,10]) (.S 5 7
  (.S 6 7 (.L [2,5,7]) (.S 7 9 (.S 7 8 (.S 7 10 (.L [1,5,7]) (.S 6 8 (.S 6 10 (.L [1,6,8]) (.S 8
  10 (.L [1,6,8]) (.C 9))) (.C 9))) (.S 6 10 (.S 6 8 (.L [1,6,9]) (.S 8 9 (.L [1,6,9]) (.C 10)))
  (.C 9))) (.S 6 8 (.S 6 10 (.S 7 8 (.L [1,6,8]) (.C 10)) (.C 8)) (.C 10)))) (.C 6)))) (.S 7 8 (.S
  7 10 (.S 6 7 (.L [1,6,7]) (.S 6 8 (.S 6 10 (.L [1,6,8]) (.S 8 10 (.L [1,6,8]) (.S 7 9 (.S 9 10
  (.L [1,6,9]) (.S 5 7 (.L [1,5,7]) (.C 8))) (.C 4)))) (.S 7 9 (.S 5 7 (.L [1,5,7]) (.S 8 9 (.S 6
  10 (.L [1,6,9]) (.S 9 10 (.L [1,6,9]) (.C 8))) (.C 10))) (.S 4 8 (.S 6 10 (.S 8 10 (.L [1,6,10])
  (.C 4)) (.C 4)) (.C 10))))) (.S 4 8 (.S 8 9 (.S 4 10 (.L [1,4,8]) (.S 8 10 (.L [1,4,8]) (.C 6)))
  (.C 6)) (.C 6))) (.S 4 10 (.S 7 10 (.S 9 10 (.S 4 8 (.L [1,4,10]) (.S 8 10 (.L [1,4,10]) (.C
  6))) (.C 6)) (.C 6)) (.C 6)))))) T4P34_19))) (.S 4 10 (.S 5 10 (.S 6 10 (.L [2,3,10]) (.S 4 6
  (.L [2,4,10]) (.S 5 6 (.L [2,5,10]) (.S 4 8 (.S 4 9 (.S 7 9 (.L [1,4,9]) (.S 7 8 (.L [1,4,8])
  (.S 7 10 (.L [1,4,10]) (.S 5 7 (.S 6 8 (.S 4 5 (.L [2,4,8]) (.S 8 9 (.S 5 9 (.L [1,5,9]) (.S 6 7
  (.S 8 10 (.L [1,6,8]) (.C 9)) (.C 10))) (.C 10))) (.C 5)) (.C 8))))) (.S 8 9 (.S 7 8 (.L
  [1,4,8]) (.S 6 8 (.S 4 5 (.L [2,4,8]) (.S 5 9 (.S 5 7 (.L [1,5,9]) (.S 7 9 (.L [1,5,9]) (.S 6 7
  (.S 8 10 (.L [1,6,8]) (.C 4)) (.C 10)))) (.S 6 7 (.S 8 10 (.L [1,6,8]) (.S 7 10 (.S 7 9 (.L
  [1,6,7]) (.S 9 10 (.L [1,4,10]) (.C 8))) (.C 9))) (.C 10)))) (.S 7 10 (.S 9 10 (.L [1,4,10]) (.C
  5)) (.C 5)))) (.S 7 10 (.S 9 10 (.L [1,4,10]) (.S 6 8 (.S 4 5 (.L [2,4,8]) (.S 5 9 (.S 8 10 (.L
  [1,5,10]) (.C 7)) (.C 7))) (.S 5 9 (.S 8 10 (.L [1,5,10]) (.C 7)) (.C 7)))) (.S 5 7 (.S 6 8 (.S
  4 5 (.L [2,4,8]) (.S 7 8 (.S 5 9 (.L [1,5,7]) (.S 7 9 (.L [1,5,7]) (.C 10))) (.S 6 7 (.S 7 9 (.S
  8 10 (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,5,10]) (.C 7))) (.C 9)) (.C 10)) (.C 10)))) (.C 5))
  (.C 4))))) (.S 8 9 (.S 7 9 (.S 5 9 (.L [1,5,9]) (.S 4 9 (.L [1,4,9]) (.S 8 10 (.S 6 8 (.S 6 7
  (.L [1,6,8]) (.S 7 8 (.L [1,6,8]) (.C 10))) (.S 7 10 (.S 9 10 (.L [1,4,10]) (.C 7)) (.C 5))) (.C
  7)))) (.S 8 10 (.S 7 10 (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,4,10]) (.S 4 9 (.L [1,4,10]) (.S 4
  5 (.S 5 7 (.S 6 7 (.L [2,5,7]) (.C 8)) (.C 8)) (.C 8))))) (.S 5 7 (.S 5 9 (.L [1,5,9]) (.S 9 10
  (.L [1,5,10]) (.S 4 5 (.S 6 7 (.L [2,5,7]) (.C 8)) (.C 8)))) (.C 8))) (.C 5))) (.S 7 10 (.S 8 10
  (.S 5 9 (.L [1,5,10]) (.S 9 10 (.L [1,4,10]) (.S 4 9 (.L [1,4,10]) (.C 7)))) (.C 7)) (.C
  5))))))) (.S 6 10 (.S 4 5 (.L [2,4,10]) (.S 5 6 (.L [2,6,10]) (.S 4 9 (.S 4 8 (.S 7 8 (.L
  [1,4,8]) (.S 7 9 (.L [1,4,9]) (.S 7 10 (.L [1,4,10]) (.S 5 9 (.S 4 6 (.L [2,4,9]) (.S 6 7 (.S 8
  9 (.S 6 8 (.L [1,6,8]) (.S 5 7 (.S 9 10 (.L [1,5,9]) (.C 8)) (.C 10))) (.C 10)) (.C 9))) (.C
  6))))) (.S 8 9 (.S 7 9 (.L [1,4,9]) (.S 5 9 (.S 4 6 (.L [2,4,9]) (.S 6 8 (.S 6 7 (.L [1,6,8])
  (.S 7 8 (.L [1,6,8]) (.S 5 7 (.S 9 10 (.L [1,5,9]) (.C 4)) (.C 10)))) (.S 5 7 (.S 9 10 (.L
  [1,5,9]) (.S 7 10 (.S 7 8 (.L [1,5,7]) (.S 8 10 (.L [1,4,10]) (.C 9))) (.C 8))) (.C 10)))) (.S 7
  10 (.S 8 10 (.L [1,4,10]) (.C 6)) (.C 6)))) (.S 7 10 (.S 8 10 (.L [1,4,10]) (.S 5 9 (.S 4 6 (.L
  [2,4,9]) (.S 6 8 (.S 9 10 (.L [1,6,10]) (.C 7)) (.C 7))) (.S 5 7 (.S 6 8 (.S 9 10 (.L [1,6,10])
  (.C 7)) (.C 7)) (.C 6)))) (.S 5 9 (.S 4 6 (.L [2,4,9]) (.S 6 7 (.S 7 9 (.S 6 8 (.L [1,6,7]) (.S
  7 8 (.L [1,6,7]) (.C 10))) (.S 5 7 (.S 7 8 (.S 9 10 (.S 6 8 (.L [1,6,10]) (.S 8 10 (.L [1,6,10])
  (.C 7))) (.C 8)) (.C 10)) (.C 10))) (.C 4))) (.C 6))))) (.S 8 9 (.S 7 8 (.S 6 8 (.L [1,6,8]) (.S
  4 8 (.L [1,4,8]) (.S 9 10 (.S 5 9 (.S 5 7 (.L [1,5,9]) (.S 7 9 (.L [1,5,9]) (.C 10))) (.S 7 10
  (.S 8 10 (.L [1,4,10]) (.C 7)) (.C 6))) (.C 7)))) (.S 9 10 (.S 7 10 (.S 6 8 (.L [1,6,10]) (.S 8
  10 (.L [1,4,10]) (.S 4 8 (.L [1,4,10]) (.S 4 6 (.S 5 7 (.S 5 9 (.L [1,5,9]) (.C 7)) (.C 9)) (.C
  9))))) (.S 5 9 (.S 5 7 (.L [1,5,9]) (.S 7 9 (.L [1,5,9]) (.C 6))) (.C 6))) (.C 6))) (.S 7 10 (.S
  9 10 (.S 6 8 (.L [1,6,10]) (.S 8 10 (.L [1,4,10]) (.S 4 8 (.L [1,4,10]) (.C 7)))) (.C 7)) (.C
  6)))))) T4P34_20)) (.S 5 9 (.S 4 9 T4P34_21 T4P34_24) (.S 4 5 T4P34_25 (.S 7 9 (.S 9 10 (.S 4 9
  (.S 4 8 (.L [1,4,9]) (.S 8 9 (.L [1,4,9]) (.S 5 7 (.S 5 10 (.S 7 8 (.L [1,5,7]) (.S 8 10 (.L
  [1,5,10]) (.C 6))) (.S 7 8 (.S 7 10 (.L [1,5,7]) (.C 6)) (.C 6))) (.S 5 10 (.S 7 10 (.S 8 10 (.L
  [1,5,10]) (.C 6)) (.C 6)) (.C 6))))) (.S 7 8 (.S 5 7 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7])
  (.S 4 8 (.S 8 9 (.S 8 10 (.L [1,4,8]) (.C 6)) (.C 6)) (.C 6)))) (.S 8 10 (.S 7 10 (.S 6 10 (.L
  [1,6,10]) (.S 6 7 (.L [1,6,7]) (.S 5 10 (.L [1,5,10]) (.C 8)))) (.S 4 8 (.S 8 9 (.L [1,4,8]) (.C
  6)) (.C 6))) (.C 6))) (.S 5 10 (.S 8 10 (.S 5 7 (.L [1,5,10]) (.S 7 10 (.L [1,5,10]) (.C 6)))
  (.C 6)) (.C 6)))) (.S 7 8 (.S 5 7 (.S 5 10 (.L [1,5,7]) (.S 7 10 (.L [1,5,7]) (.S 4 8 (.S 8 10
  (.S 8 9 (.L [1,4,8]) (.S 4 9 (.L [1,4,8]) (.C 6))) (.C 6)) (.C 6)))) (.S 4 8 (.S 8 10 (.S 8 9
  (.L [1,4,8]) (.S 4 9 (.L [1,4,8]) (.C 6))) (.C 6)) (.C 6))) (.C 6))) (.S 8 10 (.S 9 10 (.S 5 10
  (.S 5 7 (.L [1,5,10]) (.S 7 10 (.L [1,5,10]) (.S 4 8 (.S 7 8 (.S 8 9 (.L [1,4,8]) (.S 4 9 (.L
  [1,4,8]) (.C 6))) (.C 6)) (.C 6)))) (.S 4 8 (.S 7 8 (.S 8 9 (.L [1,4,8]) (.S 4 9 (.L [1,4,8])
  (.C 6))) (.C 6)) (.C 6))) (.S 4 6 (.S 4 8 (.S 7 8 (.S 8 9 (.L [1,4,8]) (.S 4 9 (.L [1,4,8]) (.C
  6))) (.C 6)) (.C 6)) (.C 8))) (.C 6)))))))))

def KT4P34 : Fin 11 → Code 3 := ![none, some (false, 0), some (false, 1), some (false, 2), some
  (true, 0), some (true, 0), some (true, 0), some (true, 1), some (true, 1), some (true, 1), some
  (true, 1)]

def YT4P34 : ℕ := 6493541747849954322219460783753200

def NT4P34 : ℕ := 12987083495700351582592439133419535

def OT4P34 : List ℕ := [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]

lemma T4P34_ok : T4P34.check 11 4 OT4P34 YT4P34 NT4P34 = true := by decide +kernel

lemma T4P34_Y : ∀ p q : Fin 11, YT4P34.testBit (p * 11 + q) = true →
    known rP (KT4P34 p) (KT4P34 q) = some true := by decide +kernel

lemma T4P34_N : ∀ p q : Fin 11, NT4P34.testBit (p * 11 + q) = true →
    known rP (KT4P34 p) (KT4P34 q) = some false := by decide +kernel

def T5M1112 : Tree := (.S 7 8 (.L [1,2,4,8]) (.S 5 6 (.L [2,3,4,6]) (.S 7 9 (.L [1,2,4,9]) (.S 5 7
  (.S 6 8 (.L [1,4,5,8]) (.S 6 9 (.L [1,4,5,9]) (.S 5 8 (.S 6 7 (.L [2,4,6,8]) (.C 9)) (.C 9))))
  (.S 5 8 (.S 6 7 (.L [2,4,6,8]) (.C 9)) (.C 9))))))

def KT5M1112 : Fin 10 → Code 4 := ![none, some (false, 0), some (false, 1), some (false, 2), some
  (false, 3), some (true, 0), some (true, 1), some (true, 2), some (true, 3), some (true, 3)]

def YT5M1112 : ℕ := 21065543037878338424422831072

def NT5M1112 : ℕ := 17348111514493341281447537695

def OT5M1112 : List ℕ := [1, 2, 3, 4, 0, 5, 6, 7, 8, 9]

lemma T5M1112_ok : T5M1112.check 10 5 OT5M1112 YT5M1112 NT5M1112 = true := by decide +kernel

lemma T5M1112_Y : ∀ p q : Fin 10, YT5M1112.testBit (p * 10 + q) = true →
    known (rM 4) (KT5M1112 p) (KT5M1112 q) = some true := by decide +kernel

lemma T5M1112_N : ∀ p q : Fin 10, NT5M1112.testBit (p * 10 + q) = true →
    known (rM 4) (KT5M1112 p) (KT5M1112 q) = some false := by decide +kernel

def T7M111112_3 : Tree := (.S 7 11 (.S 8 12 (.L [1,3,4,6,7,12]) (.S 8 13 (.L [1,3,4,6,7,13]) (.S 8
  9 (.S 10 12 (.L [1,3,6,7,9,12]) (.S 7 10 (.L [2,4,5,6,8,10]) (.S 10 13 (.L [1,3,6,7,9,13]) (.S 8
  10 (.S 7 12 (.L [4,6,7,8,10,12]) (.S 9 12 (.L [1,4,6,7,10,12]) (.S 7 9 (.L [2,3,5,6,8,9]) (.C
  13)))) (.S 10 11 (.S 7 12 (.L [2,4,6,8,10,12]) (.S 9 12 (.L [1,2,4,6,10,12]) (.C 13))) (.S 7 12
  (.S 8 11 (.L [2,3,4,6,8,12]) (.C 13)) (.C 13))))))) (.S 8 10 (.S 9 12 (.L [1,4,6,7,10,12]) (.S 7
  9 (.L [2,3,5,6,8,9]) (.S 9 13 (.L [1,4,6,7,10,13]) (.S 9 11 (.S 7 12 (.L [2,3,6,8,9,12]) (.S 10
  12 (.L [1,2,3,6,9,12]) (.C 13))) (.S 7 12 (.S 8 11 (.L [2,3,4,6,8,12]) (.C 13)) (.C 13)))))) (.S
  8 11 (.S 7 12 (.L [2,3,4,6,8,12]) (.S 7 13 (.L [2,3,4,6,8,13]) (.S 9 12 (.S 10 11 (.L
  [1,2,4,6,10,12]) (.S 7 10 (.L [2,4,6,8,10,12]) (.S 10 12 (.S 10 13 (.L [2,4,8,10,11,12]) (.C
  12)) (.C 13)))) (.S 10 12 (.S 9 11 (.L [1,2,3,6,9,12]) (.S 7 9 (.L [2,3,6,8,9,12]) (.C 13))) (.C
  13))))) (.S 9 11 (.S 10 12 (.L [1,2,3,6,9,12]) (.S 10 13 (.L [1,2,3,6,9,13]) (.S 9 12 (.S 10 11
  (.L [1,2,4,6,10,12]) (.C 13)) (.C 13)))) (.S 9 12 (.S 10 11 (.L [1,2,4,6,10,12]) (.C 13)) (.C
  13)))))))) (.S 9 11 (.S 10 12 (.L [1,2,3,6,9,12]) (.S 10 13 (.L [1,2,3,6,9,13]) (.S 7 10 (.S 8
  12 (.L [1,3,6,7,9,12]) (.S 8 9 (.L [2,4,5,6,8,10]) (.S 8 13 (.L [1,3,6,7,9,13]) (.S 8 10 (.S 9
  12 (.L [2,6,8,9,10,12]) (.S 7 12 (.L [2,3,6,8,9,12]) (.S 7 9 (.L [2,3,5,6,8,9]) (.C 13)))) (.S 8
  11 (.S 9 12 (.L [2,4,6,8,10,12]) (.S 7 12 (.L [2,3,4,6,8,12]) (.C 13))) (.S 9 12 (.S 10 11 (.L
  [1,2,4,6,10,12]) (.C 13)) (.C 13))))))) (.S 8 10 (.S 7 12 (.L [2,3,6,8,9,12]) (.S 7 9 (.L
  [2,3,5,6,8,9]) (.S 7 13 (.L [2,3,6,8,9,13]) (.S 9 12 (.S 10 11 (.L [1,2,4,6,10,12]) (.C 13)) (.C
  13))))) (.S 10 11 (.S 9 12 (.L [1,2,4,6,10,12]) (.S 9 13 (.L [1,2,4,6,10,13]) (.S 7 12 (.S 8 11
  (.L [2,3,4,6,8,12]) (.S 8 9 (.L [2,4,6,8,10,12]) (.S 8 12 (.S 8 13 (.L [2,4,8,10,11,12]) (.C
  12)) (.C 13)))) (.S 7 9 (.S 8 12 (.L [1,4,6,7,10,12]) (.C 13)) (.C 13))))) (.S 7 12 (.S 8 11 (.L
  [2,3,4,6,8,12]) (.C 13)) (.C 13))))))) (.S 8 11 (.S 7 12 (.L [2,3,4,6,8,12]) (.S 7 13 (.L
  [2,3,4,6,8,13]) (.S 7 9 (.S 10 12 (.L [2,3,6,8,9,12]) (.S 8 10 (.L [2,3,5,6,8,9]) (.S 10 13 (.L
  [2,3,6,8,9,13]) (.S 7 10 (.S 8 9 (.L [2,4,5,6,8,10]) (.S 8 12 (.L [4,6,7,8,10,12]) (.S 9 12 (.L
  [2,4,6,8,10,12]) (.C 13)))) (.S 10 11 (.S 9 12 (.L [1,2,4,6,10,12]) (.S 8 12 (.L
  [1,4,6,7,10,12]) (.C 13))) (.C 13)))))) (.S 7 10 (.S 9 12 (.L [2,4,6,8,10,12]) (.S 8 9 (.L
  [2,4,5,6,8,10]) (.C 13))) (.S 9 12 (.S 10 11 (.L [1,2,4,6,10,12]) (.C 13)) (.C 13)))))) (.S 10
  11 (.S 9 12 (.L [1,2,4,6,10,12]) (.S 9 13 (.L [1,2,4,6,10,13]) (.S 7 9 (.S 8 10 (.L
  [2,3,5,6,8,9]) (.S 8 12 (.L [1,4,6,7,10,12]) (.S 8 13 (.L [1,4,6,7,10,13]) (.S 8 9 (.S 10 12 (.L
  [2,6,8,9,10,12]) (.S 7 10 (.L [2,4,5,6,8,10]) (.S 7 12 (.L [2,4,6,8,10,12]) (.C 13)))) (.C
  13))))) (.S 8 9 (.S 7 10 (.L [2,4,5,6,8,10]) (.S 7 12 (.L [2,4,6,8,10,12]) (.C 13))) (.C 13)))))
  (.S 7 9 (.S 8 10 (.L [2,3,5,6,8,9]) (.S 7 10 (.S 8 9 (.L [2,4,5,6,8,10]) (.C 13)) (.C 13))) (.S
  7 10 (.S 8 9 (.L [2,4,5,6,8,10]) (.C 13)) (.C 13)))))))

def T7M111112_2 : Tree := (.S 11 13 (.L [1,2,3,4,6,13]) T7M111112_3)

def T7M111112_1 : Tree := (.S 9 10 (.L [1,2,4,5,6,10]) T7M111112_2)

def T7M111112_0 : Tree := (.S 7 8 (.L [2,3,4,5,6,8]) T7M111112_1)

def T7M111112 : Tree := (.S 11 12 (.L [1,2,3,4,6,12]) T7M111112_0)

def KT7M111112 : Fin 14 → Code 6 := ![none, some (false, 0), some (false, 1), some (false, 2),
  some (false, 3), some (false, 4), some (false, 5), some (true, 0), some (true, 1), some (true,
  2), some (true, 3), some (true, 4), some (true, 5), some (true, 5)]

def YT7M111112 : ℕ := 398473160765986766453910680606007778408529355080806252416

def NT7M111112 : ℕ := 380082093235462010455954674524902933722796443053449986175

def OT7M111112 : List ℕ := [1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11, 12, 13]

lemma T7M111112_ok : T7M111112.check 14 7 OT7M111112 YT7M111112 NT7M111112 = true := by decide +kernel

lemma T7M111112_Y : ∀ p q : Fin 14, YT7M111112.testBit (p * 14 + q) = true →
    known (rM 6) (KT7M111112 p) (KT7M111112 q) = some true := by decide +kernel

lemma T7M111112_N : ∀ p q : Fin 14, NT7M111112.testBit (p * 14 + q) = true →
    known (rM 6) (KT7M111112 p) (KT7M111112 q) = some false := by decide +kernel

end certificates

/-! ### The necessary conditions -/

section necessary

variable [Fintype V] {G : SimpleGraph V} {k : ℕ} {v : V} {N S : Finset V}

/-- Hypothesis of the matching case. -/
abbrev Matched (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ s ∈ S, ∃ t ∈ S, G.Adj s t ∧ ∀ u ∈ S, G.Adj s u → u = t

omit [Fintype V] in
/-- A fixed-point-free involution forces an even number of vertices. -/
lemma Matched.even (hm : Matched G S) : Even S.card := by
  classical
  choose! σ hσ using hm
  have h2 : ∀ s ∈ S, σ (σ s) = s := fun s hs =>
    ((hσ (σ s) (hσ s hs).1).2.2 s hs (hσ s hs).2.1.symm).symm
  have key : ∀ n (T : Finset V), T.card = n → T ⊆ S → (∀ s ∈ T, σ s ∈ T) → Even n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hTn hTS hTσ
      rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · rw [card_empty] at hTn; rw [← hTn]; exact Even.zero
      · have hne : σ s ≠ s := (hσ s (hTS hs)).2.1.ne'
        have h1 : σ s ∈ T.erase s := mem_erase.2 ⟨hne, hTσ s hs⟩
        have hc : ((T.erase s).erase (σ s)).card + 2 = n := by
          have := card_erase_add_one h1
          have := card_erase_add_one hs
          omega
        have := ih (((T.erase s).erase (σ s)).card) (by omega) _ rfl
          (fun z hz => hTS (mem_of_mem_erase (mem_of_mem_erase hz))) (by
            intro z hz
            have hz1 := ne_of_mem_erase hz
            have hz2 := mem_of_mem_erase hz
            have hz3 := ne_of_mem_erase hz2
            have hz4 := mem_of_mem_erase hz2
            refine mem_erase.2 ⟨fun e => hz3 ?_, mem_erase.2 ⟨fun e => hz1 ?_, hTσ z hz4⟩⟩
            · rw [← h2 z (hTS hz4), e, h2 s (hTS hs)]
            · rw [← h2 z (hTS hz4), e])
        rw [← hc]
        exact this.add (by decide)
  exact key _ S rfl le_rfl (fun s hs => (hσ s hs).1)

lemma Ext.card_le_of_matched (h : Ext G k v N S) (hm : Matched G S) : S.card ≤ N.card := by
  rw [← h.sum_dN hm, card_eq_sum_ones]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨t, -, -, ht⟩ := hm s hs
  exact h.dN_pos hs ht

omit [Fintype V] in
lemma card_filter_dN {β : V → Prop} {s : V} [DecidablePred β] (hβ : ∀ x ∈ N, β x ↔ G.Adj x s) :
    (N.filter β).card = dN G N s := by
  classical
  unfold dN
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (hβ x hx).1 h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, (hβ x hx).2 h⟩

/-- Case `k = 3`. -/
lemma Ext.no3 (h : Ext G 3 v N S) (hG : Crit G 3) (hm : Matched G S)
    (hN : N.card = 3 ∨ N.card = 5 ∨ N.card = 7) : False := by
  classical
  have hS : S.card = 2 := by have := h.cardS; omega
  obtain ⟨s, t, hst, rfl⟩ := card_eq_two.1 hS
  have hadj : G.Adj s t := by
    obtain ⟨u, hu, hadj, -⟩ := hm s (by simp)
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exact hadj
  have hsum := h.sum_dN hm
  rw [sum_pair hst] at hsum
  have hpos : ∀ z ∈ ({s, t} : Finset V), 1 ≤ dN G N z := fun z hz => by
    obtain ⟨t, -, -, ht⟩ := hm z hz
    exact h.dN_pos hz ht
  have hs1 := hpos s (by simp)
  have ht1 := hpos t (by simp)
  have aux : ∀ p q : V, p ∈ ({s, t} : Finset V) → q ∈ ({s, t} : Finset V) → p ≠ q → G.Adj p q →
      ((dN G N p = 1 ∧ dN G N q = 2) ∨ (dN G N p = 1 ∧ dN G N q = 4) ∨
       (dN G N p = 2 ∧ dN G N q = 3) ∨ (dN G N p = 1 ∧ dN G N q = 6) ∨
       (dN G N p = 2 ∧ dN G N q = 5) ∨ (dN G N p = 3 ∧ dN G N q = 4)) → False := by
    intro p q hp hq hpq hadj hd
    have hinj : Function.Injective ![p, q] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hpq]
    have hPS : ∀ i, ![p, q] i ∈ ({s, t} : Finset V) := by
      intro i
      fin_cases i
      · exact hp
      · exact hq
    have hπ : ∀ i, G.Adj (![p, q] i) (![p, q] (![1, 0] i)) := by
      intro i
      fin_cases i
      · exact hadj
      · exact hadj.symm
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.refute_matching hG hm ![p, q] hinj hPS rfl ![1, 0] hπ (by decide) KT3M12 (by decide)
        (by decide) (Fin.forall_fin_two.2 ⟨Eq.trans (by decide) h1.symm,
          Eq.trans (by decide) h2.symm⟩) _ _ _ _ T3M12_Y T3M12_N (by decide) T3M12_ok
    · exact h.refute_matching hG hm ![p, q] hinj hPS rfl ![1, 0] hπ (by decide) KT3M14 (by decide)
        (by decide) (Fin.forall_fin_two.2 ⟨Eq.trans (by decide) h1.symm,
          Eq.trans (by decide) h2.symm⟩) _ _ _ _ T3M14_Y T3M14_N (by decide) T3M14_ok
    · exact h.refute_matching hG hm ![p, q] hinj hPS rfl ![1, 0] hπ (by decide) KT3M23 (by decide)
        (by decide) (Fin.forall_fin_two.2 ⟨Eq.trans (by decide) h1.symm,
          Eq.trans (by decide) h2.symm⟩) _ _ _ _ T3M23_Y T3M23_N (by decide) T3M23_ok
    · exact h.refute_matching hG hm ![p, q] hinj hPS rfl ![1, 0] hπ (by decide) KT3M16 (by decide)
        (by decide) (Fin.forall_fin_two.2 ⟨Eq.trans (by decide) h1.symm,
          Eq.trans (by decide) h2.symm⟩) _ _ _ _ T3M16_Y T3M16_N (by decide) T3M16_ok
    · exact h.refute_matching hG hm ![p, q] hinj hPS rfl ![1, 0] hπ (by decide) KT3M25 (by decide)
        (by decide) (Fin.forall_fin_two.2 ⟨Eq.trans (by decide) h1.symm,
          Eq.trans (by decide) h2.symm⟩) _ _ _ _ T3M25_Y T3M25_N (by decide) T3M25_ok
    · exact h.refute_matching hG hm ![p, q] hinj hPS rfl ![1, 0] hπ (by decide) KT3M34 (by decide)
        (by decide) (Fin.forall_fin_two.2 ⟨Eq.trans (by decide) h1.symm,
          Eq.trans (by decide) h2.symm⟩) _ _ _ _ T3M34_Y T3M34_N (by decide) T3M34_ok
  by_cases hle : dN G N s ≤ dN G N t
  · exact aux s t (by simp) (by simp) hst hadj (by omega)
  · exact aux t s (by simp) (by simp) hst.symm hadj.symm (by omega)

/-- Case `k = 4`. -/
lemma Ext.no4 (h : Ext G 4 v N S) (hG : Crit G 4) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hS : ∀ s, s ∈ S ↔ s = a ∨ s = b ∨ s = c) (hac' : G.Adj a c) (hbc' : G.Adj b c)
    (hab' : ¬ G.Adj a b) (hcx : ∀ x ∈ N, ¬ G.Adj c x)
    (hN : N.card = 3 ∨ N.card = 5 ∨ N.card = 7) : False := by
  classical
  have haS : a ∈ S := (hS a).2 (Or.inl rfl)
  have hbS : b ∈ S := (hS b).2 (Or.inr (Or.inl rfl))
  have hcS : c ∈ S := (hS c).2 (Or.inr (Or.inr rfl))
  have hdom : ∀ x ∈ N, G.Adj x a ∨ G.Adj x b := by
    intro x hx
    have hxv : x ≠ v := by
      rintro rfl
      exact G.loopless.irrefl _ ((h.memN _).1 hx)
    obtain ⟨u, hu, hadj⟩ := h.dom x hxv
    rcases (hS u).1 hu with rfl | rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr hadj
    · exact absurd hadj.symm (hcx x hx)
  have hdisj : ∀ x ∈ N, G.Adj x a → G.Adj x b → False := by
    intro x hx hxa hxb
    have := h.swap {x} {c, b} (by simpa using hx) (by simp)
      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by
        intro q hq
        rcases (hS q).1 hq with rfl | rfl | rfl
        · exact Or.inr ⟨x, by simp, hxa.symm⟩
        · exact Or.inr ⟨x, by simp, hxb.symm⟩
        · exact Or.inl ⟨a, haS, by simp [hac, hab], hac'.symm⟩)
    rw [card_pair hbc.symm, card_singleton] at this
    omega
  have hda : 1 ≤ dN G N a := h.dN_pos (t := c) haS (by
    intro u hu hadj
    rcases (hS u).1 hu with rfl | rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exact absurd hadj hab'
    · rfl)
  have hdb : 1 ≤ dN G N b := h.dN_pos (t := c) hbS (by
    intro u hu hadj
    rcases (hS u).1 hu with rfl | rfl | rfl
    · exact absurd hadj.symm hab'
    · exact absurd hadj (G.loopless.irrefl _)
    · rfl)
  have hsum : dN G N a + dN G N b = N.card := by
    unfold dN
    rw [← card_filter_add_card_filter_not (s := N) (p := fun x => G.Adj x a)]
    congr 1
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hxb⟩; exact ⟨hx, fun hxa => hdisj x hx hxa hxb⟩
    · rintro ⟨hx, hxa⟩; exact ⟨hx, (hdom x hx).resolve_left hxa⟩
  have aux : ∀ p q : V, p ∈ S → q ∈ S → p ≠ q → p ≠ c → q ≠ c →
      (∀ s, s ∈ S ↔ s = p ∨ s = q ∨ s = c) → G.Adj p c → G.Adj q c → ¬ G.Adj p q →
      (∀ x ∈ N, G.Adj x p ∨ G.Adj x q) → (∀ x ∈ N, G.Adj x p → G.Adj x q → False) →
      ((dN G N p = 1 ∧ dN G N q = 2) ∨ (dN G N p = 1 ∧ dN G N q = 4) ∨
       (dN G N p = 2 ∧ dN G N q = 3) ∨ (dN G N p = 1 ∧ dN G N q = 6) ∨
       (dN G N p = 2 ∧ dN G N q = 5) ∨ (dN G N p = 3 ∧ dN G N q = 4)) → False := by
    intro p q hp hq hpq hpc hqc hS hpc' hqc' hpq' hdom hdisj hd
    have hinj : Function.Injective ![p, q, c] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [Ne.symm hpq, Ne.symm hpc, Ne.symm hqc]
    have hPS : ∀ s, s ∈ S ↔ ∃ i, ![p, q, c] i = s := by
      intro s
      rw [hS, Fin.exists_fin_succ, Fin.exists_fin_two]
      simp [eq_comm]
    have hr : ∀ i j, G.Adj (![p, q, c] i) (![p, q, c] j) ↔ rP i j = true := by
      intro i j
      have hqp' : ¬ G.Adj q p := fun h => hpq' h.symm
      fin_cases i <;> fin_cases j <;>
        simp [rP, hpc', hqc', hpc'.symm, hqc'.symm, hpq', hqp']
    let β : V → Fin 3 := fun x => if G.Adj x p then 0 else 1
    have hβ : ∀ x ∈ N, ∀ i, G.Adj x (![p, q, c] i) ↔ i = β x := by
      intro x hx i
      have h3 : ¬ G.Adj x c := fun h => hcx x hx h.symm
      by_cases hxp : G.Adj x p
      · have hxq : ¬ G.Adj x q := fun h => hdisj x hx hxp h
        fin_cases i <;> simp [β, hxp, hxq, h3]
      · have hxq : G.Adj x q := (hdom x hx).resolve_left hxp
        fin_cases i <;> simp [β, hxp, hxq, h3]
    have e0 : (N.filter fun x => β x = 0).card = dN G N p :=
      card_filter_dN fun x hx => by rw [eq_comm]; exact (hβ x hx 0).symm
    have e1 : (N.filter fun x => β x = 1).card = dN G N q :=
      card_filter_dN fun x hx => by rw [eq_comm]; exact (hβ x hx 1).symm
    have e2 : (N.filter fun x => β x = 2).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hx2
      exact hcx x hx ((hβ x hx 2).2 hx2.symm).symm
    have htrue : ∀ {n : ℕ} (κ : Fin n → Code 3),
        (univ.filter fun a => κ a = some (true, 0)).card = dN G N p →
        (univ.filter fun a => κ a = some (true, 1)).card = dN G N q →
        (univ.filter fun a => κ a = some (true, 2)).card = 0 →
        ∀ i, (univ.filter fun a => κ a = some (true, i)).card = (N.filter fun x => β x = i).card := by
      intro n κ h0 h1 h2 i
      fin_cases i
      · exact h0.trans e0.symm
      · exact h1.trans e1.symm
      · exact h2.trans e2.symm
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨e, he⟩ := h.label _ hinj hPS rP hr β hβ KT4P12 (by decide) (by decide)
        (htrue _ (Eq.trans (by decide) h1.symm) (Eq.trans (by decide) h2.symm) (by decide))
      exact refute hG rP _ e he _ _ _ _ T4P12_Y T4P12_N (by decide) T4P12_ok
    · obtain ⟨e, he⟩ := h.label _ hinj hPS rP hr β hβ KT4P14 (by decide) (by decide)
        (htrue _ (Eq.trans (by decide) h1.symm) (Eq.trans (by decide) h2.symm) (by decide))
      exact refute hG rP _ e he _ _ _ _ T4P14_Y T4P14_N (by decide) T4P14_ok
    · obtain ⟨e, he⟩ := h.label _ hinj hPS rP hr β hβ KT4P23 (by decide) (by decide)
        (htrue _ (Eq.trans (by decide) h1.symm) (Eq.trans (by decide) h2.symm) (by decide))
      exact refute hG rP _ e he _ _ _ _ T4P23_Y T4P23_N (by decide) T4P23_ok
    · obtain ⟨e, he⟩ := h.label _ hinj hPS rP hr β hβ KT4P16 (by decide) (by decide)
        (htrue _ (Eq.trans (by decide) h1.symm) (Eq.trans (by decide) h2.symm) (by decide))
      exact refute hG rP _ e he _ _ _ _ T4P16_Y T4P16_N (by decide) T4P16_ok
    · obtain ⟨e, he⟩ := h.label _ hinj hPS rP hr β hβ KT4P25 (by decide) (by decide)
        (htrue _ (Eq.trans (by decide) h1.symm) (Eq.trans (by decide) h2.symm) (by decide))
      exact refute hG rP _ e he _ _ _ _ T4P25_Y T4P25_N (by decide) T4P25_ok
    · obtain ⟨e, he⟩ := h.label _ hinj hPS rP hr β hβ KT4P34 (by decide) (by decide)
        (htrue _ (Eq.trans (by decide) h1.symm) (Eq.trans (by decide) h2.symm) (by decide))
      exact refute hG rP _ e he _ _ _ _ T4P34_Y T4P34_N (by decide) T4P34_ok
  by_cases hle : dN G N a ≤ dN G N b
  · exact aux a b haS hbS hab hac hbc hS hac' hbc' hab' hdom hdisj (by omega)
  · refine aux b a hbS haS hab.symm hbc hac (fun s => ?_) hbc' hac' (fun h => hab' h.symm)
      (fun x hx => (hdom x hx).symm) (fun x hx h1 h2 => hdisj x hx h2 h1) (by omega)
    rw [hS s]; tauto

/-- When `|N| = |S| + 1` exactly one block has two vertices and the others one. -/
lemma Ext.one_double (h : Ext G k v N S) (hm : Matched G S) (hN : N.card = S.card + 1) :
    ∃ p ∈ S, dN G N p = 2 ∧ ∀ s ∈ S, s ≠ p → dN G N s = 1 := by
  classical
  have hsum := h.sum_dN hm
  have hpos : ∀ z ∈ S, 1 ≤ dN G N z := fun z hz => by
    obtain ⟨t, -, -, ht⟩ := hm z hz
    exact h.dN_pos hz ht
  have hex : ∃ p ∈ S, dN G N p ≠ 1 := by
    by_contra hcon
    push Not at hcon
    rw [sum_congr rfl hcon, sum_const, smul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨p, hp, hp1⟩ := hex
  have hp2 : 2 ≤ dN G N p := by have := hpos p hp; omega
  rw [← add_sum_erase S _ hp] at hsum
  have hc := card_erase_add_one hp
  have hle : (S.erase p).card ≤ ∑ s ∈ S.erase p, dN G N s := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun s hs => hpos s (mem_of_mem_erase hs)
  refine ⟨p, hp, by omega, fun s hs hsp => ?_⟩
  have hs' : s ∈ S.erase p := mem_erase.2 ⟨hsp, hs⟩
  have heq : ∑ s ∈ S.erase p, 1 = ∑ s ∈ S.erase p, dN G N s := by
    rw [← card_eq_sum_ones]; omega
  exact ((sum_eq_sum_iff_of_le fun s hs => hpos s (mem_of_mem_erase hs)).1 heq s hs').symm

/-- Case `(k, Δ) = (5, 5)`. -/
lemma Ext.no5 (h : Ext G 5 v N S) (hG : Crit G 5) (hm : Matched G S) (hN : N.card = 5) :
    False := by
  classical
  have hS : S.card = 4 := by have := h.cardS; omega
  obtain ⟨p, hp, hp2, hp1⟩ := h.one_double hm (by omega)
  obtain ⟨p', hp', hpp, -⟩ := hm p hp
  have hex : ∃ s ∈ S, s ∉ ({p, p'} : Finset V) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show S ⊆ {p, p'} from hcon)
    have := card_le_two (a := p) (b := p')
    omega
  obtain ⟨s, hs, hsn⟩ := hex
  simp only [mem_insert, mem_singleton, not_or] at hsn
  obtain ⟨s', hs', hss, hsu⟩ := hm s hs
  have hsym : ∀ {x y z : V}, x ∈ S → y ∈ S → z ∈ S → G.Adj x z → G.Adj y z → x = y := by
    intro x y z hx hy hz hxz hyz
    obtain ⟨w, -, -, hw⟩ := hm z hz
    rw [hw x hx hxz.symm, hw y hy hyz.symm]
  have hs'p' : s' ≠ p' := by rintro rfl; exact hsn.1 (hsym hs hp hp' hss hpp)
  have hs'p : s' ≠ p := by rintro rfl; exact hsn.2 (hsym hs hp' hp hss hpp.symm)
  have h1 : s ≠ p := hsn.1
  have h2 : s ≠ p' := hsn.2
  have h3 := hss.ne
  have h4 := hpp.ne
  have hinj : Function.Injective ![s, s', p', p] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first
      | exact h1 hij | exact h2 hij | exact h3 hij | exact h4 hij | exact hs'p hij
      | exact hs'p' hij | exact h1 hij.symm | exact h2 hij.symm | exact h3 hij.symm
      | exact h4 hij.symm | exact hs'p hij.symm | exact hs'p' hij.symm)
  have hPS : ∀ i, ![s, s', p', p] i ∈ S := by
    intro i; fin_cases i <;> assumption
  have hπ : ∀ i, G.Adj (![s, s', p', p] i) (![s, s', p', p] (![1, 0, 3, 2] i)) := by
    intro i
    fin_cases i
    · exact hss
    · exact hss.symm
    · exact hpp.symm
    · exact hpp
  refine h.refute_matching hG hm ![s, s', p', p] hinj hPS rfl ![1, 0, 3, 2] hπ (by decide)
    KT5M1112 (by decide) (by decide) (fun i => ?_) _ _ _ _ T5M1112_Y T5M1112_N (by decide)
    T5M1112_ok
  fin_cases i
  · exact Eq.trans (by decide) (hp1 s hs h1).symm
  · exact Eq.trans (by decide) (hp1 s' hs' hs'p).symm
  · exact Eq.trans (by decide) (hp1 p' hp' h4.symm).symm
  · exact Eq.trans (by decide) hp2.symm

/-- Case `(k, Δ) = (7, 7)`. -/
lemma Ext.no7 (h : Ext G 7 v N S) (hG : Crit G 7) (hm : Matched G S) (hN : N.card = 7) :
    False := by
  classical
  have hS : S.card = 6 := by have := h.cardS; omega
  obtain ⟨p, hp, hp2, hp1⟩ := h.one_double hm (by omega)
  obtain ⟨p', hp', hpp, -⟩ := hm p hp
  have hsym : ∀ {x y z : V}, x ∈ S → y ∈ S → z ∈ S → G.Adj x z → G.Adj y z → x = y := by
    intro x y z hx hy hz hxz hyz
    obtain ⟨w, -, -, hw⟩ := hm z hz
    rw [hw x hx hxz.symm, hw y hy hyz.symm]
  have hex : ∃ s ∈ S, s ∉ ({p, p'} : Finset V) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show S ⊆ {p, p'} from hcon)
    have := card_le_two (a := p) (b := p')
    omega
  obtain ⟨s, hs, hsn⟩ := hex
  simp only [mem_insert, mem_singleton, not_or] at hsn
  obtain ⟨s', hs', hss, -⟩ := hm s hs
  have hex : ∃ t ∈ S, t ∉ ({p, p', s, s'} : Finset V) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show S ⊆ {p, p', s, s'} from hcon)
    have := card_le_four (a := p) (b := p') (c := s) (d := s')
    omega
  obtain ⟨t, ht, htn⟩ := hex
  simp only [mem_insert, mem_singleton, not_or] at htn
  obtain ⟨t', ht', htt, -⟩ := hm t ht
  have d1 : s ≠ p := hsn.1
  have d2 : s ≠ p' := hsn.2
  have d3 : s' ≠ p' := by rintro rfl; exact hsn.1 (hsym hs hp hp' hss hpp)
  have d4 : s' ≠ p := by rintro rfl; exact hsn.2 (hsym hs hp' hp hss hpp.symm)
  have d5 : t ≠ p := htn.1
  have d6 : t ≠ p' := htn.2.1
  have d7 : t ≠ s := htn.2.2.1
  have d8 : t ≠ s' := htn.2.2.2
  have d9 : t' ≠ p' := by rintro rfl; exact htn.1 (hsym ht hp hp' htt hpp)
  have d10 : t' ≠ p := by rintro rfl; exact htn.2.1 (hsym ht hp' hp htt hpp.symm)
  have d11 : t' ≠ s' := by rintro rfl; exact htn.2.2.1 (hsym ht hs hs' htt hss)
  have d12 : t' ≠ s := by rintro rfl; exact htn.2.2.2 (hsym ht hs' hs htt hss.symm)
  have d13 := hss.ne
  have d14 := hpp.ne
  have d15 := htt.ne
  have hinj : Function.Injective ![s, s', t, t', p', p] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first
      | exact d1 hij | exact d2 hij | exact d3 hij | exact d4 hij | exact d5 hij | exact d6 hij
      | exact d7 hij | exact d8 hij | exact d9 hij | exact d10 hij | exact d11 hij | exact d12 hij
      | exact d13 hij | exact d14 hij | exact d15 hij | exact d1 hij.symm | exact d2 hij.symm
      | exact d3 hij.symm | exact d4 hij.symm | exact d5 hij.symm | exact d6 hij.symm
      | exact d7 hij.symm | exact d8 hij.symm | exact d9 hij.symm | exact d10 hij.symm
      | exact d11 hij.symm | exact d12 hij.symm | exact d13 hij.symm | exact d14 hij.symm
      | exact d15 hij.symm)
  have hPS : ∀ i, ![s, s', t, t', p', p] i ∈ S := by
    intro i; fin_cases i <;> assumption
  have hπ : ∀ i, G.Adj (![s, s', t, t', p', p] i)
      (![s, s', t, t', p', p] (![1, 0, 3, 2, 5, 4] i)) := by
    intro i
    fin_cases i
    · exact hss
    · exact hss.symm
    · exact htt
    · exact htt.symm
    · exact hpp.symm
    · exact hpp
  refine h.refute_matching hG hm ![s, s', t, t', p', p] hinj hPS rfl ![1, 0, 3, 2, 5, 4] hπ
    (by decide) KT7M111112 (by decide) (by decide) (fun i => ?_) _ _ _ _ T7M111112_Y T7M111112_N
    (by decide) T7M111112_ok
  fin_cases i
  · exact Eq.trans (by decide) (hp1 s hs d1).symm
  · exact Eq.trans (by decide) (hp1 s' hs' d4).symm
  · exact Eq.trans (by decide) (hp1 t ht d5).symm
  · exact Eq.trans (by decide) (hp1 t' ht' d10).symm
  · exact Eq.trans (by decide) (hp1 p' hp' d14.symm).symm
  · exact Eq.trans (by decide) hp2.symm

/-- The admissible pairs `(k, Δ)`. -/
def Admissible (k Δ : ℕ) : Prop :=
  (k = 4 ∧ 2 ≤ Δ ∧ Δ ≠ 3 ∧ Δ ≠ 5 ∧ Δ ≠ 7) ∨
  (Odd k ∧ 3 ≤ k ∧ k ≤ Δ + 1 ∧ ¬ (k = 3 ∧ (Δ = 3 ∨ Δ = 5 ∨ Δ = 7)) ∧
    ¬ (k = 5 ∧ Δ = 5) ∧ ¬ (k = 7 ∧ Δ = 7))

/-- Necessity: a `k`-critical graph of order `Δ + k` with a vertex of degree `Δ` and minimum
degree at least two has admissible parameters. -/
theorem Crit.admissible (hG : Crit G k) (v : V) (N : Finset V) (hN : ∀ y, y ∈ N ↔ G.Adj v y)
    (hc : Fintype.card V = N.card + k) : Admissible k N.card := by
  classical
  obtain ⟨S, h⟩ := hG.ext v N hN hc
  have hcS := h.cardS
  rcases h.dichotomy with ⟨a, b, c, hab, hac, hbc, hS, hac', hbc', hab', hcx⟩ | hm
  · left
    have hS3 : S = {a, b, c} := by
      ext s; rw [hS s]; simp
    have hk : k = 4 := by
      rw [← hcS, hS3, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
    subst hk
    have hN2 : 2 ≤ N.card := by
      obtain ⟨x, y, hxy, hx, hy⟩ := h.mind v
      rw [← card_pair hxy]
      apply card_le_card
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (hN _).2 hx
      · exact (hN _).2 hy
    have := h.no4 hG hab hac hbc hS hac' hbc' hab' hcx
    exact ⟨rfl, hN2, fun e => this (Or.inl e), fun e => this (Or.inr (Or.inl e)),
      fun e => this (Or.inr (Or.inr e))⟩
  · right
    have hev := Matched.even hm
    have hle := h.card_le_of_matched hm
    have hSpos : 0 < S.card := by
      obtain ⟨x, hx⟩ := h.N_nonempty
      have hxv : x ≠ v := by
        rintro rfl
        exact G.loopless.irrefl _ ((h.memN _).1 hx)
      obtain ⟨u, hu, -⟩ := h.dom x hxv
      exact card_pos.2 ⟨u, hu⟩
    refine ⟨hcS ▸ hev.add_one, ?_, by omega, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hev
      omega
    · rintro ⟨rfl, h'⟩; exact h.no3 hG hm h'
    · rintro ⟨rfl, h'⟩; exact h.no5 hG hm h'
    · rintro ⟨rfl, h'⟩; exact h.no7 hG hm h'

end necessary

/-! ### Constructions -/

section constructions

/-- A `k`-critical graph of order `Δ + k` with a distinguished vertex `v` of degree `Δ`, in a form
suitable for attaching 5-cycles at `v`. -/
structure Good [Fintype V] (G : SimpleGraph V) (v : V) (k Δ : ℕ) : Prop where
  crit : Crit G k
  deg : ∃ N : Finset V, N.card = Δ ∧ ∀ y, y ∈ N ↔ G.Adj v y
  card : Fintype.card V = Δ + k
  rest : ∀ D : Finset V, (∀ y, y ≠ v → ¬ G.Adj v y → ∃ u ∈ D, G.Adj y u) → k ≤ D.card + 1

/-- Attach a 5-cycle at the vertex `v`. -/
def attach (G : SimpleGraph V) (v : V) : SimpleGraph (V ⊕ Fin 4) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr j => a = v ∧ (j = 0 ∨ j = 3)
    | .inr i, .inl b => b = v ∧ (i = 0 ∨ i = 3)
    | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact G.loopless.irrefl _ h
    · have : i.val + 1 = i.val ∨ i.val + 1 = i.val := h
      omega⟩

lemma f41 : ∀ i : Fin 4, ((1 : Fin 4).val + 1 = i.val ∨ i.val + 1 = (1 : Fin 4).val) →
    i = 0 ∨ i = 2 := by decide

lemma f42 : ∀ i : Fin 4, ((2 : Fin 4).val + 1 = i.val ∨ i.val + 1 = (2 : Fin 4).val) →
    i = 1 ∨ i = 3 := by decide

lemma f40 : ∀ i : Fin 4, ((0 : Fin 4).val + 1 = i.val ∨ i.val + 1 = (0 : Fin 4).val) →
    i = 1 := by decide

lemma f43 : ∀ i : Fin 4, ((3 : Fin 4).val + 1 = i.val ∨ i.val + 1 = (3 : Fin 4).val) →
    i = 2 := by decide

theorem Good.attach [Fintype V] {G : SimpleGraph V} {v : V} {k Δ : ℕ} (h : Good G v k Δ) :
    Good (attach G v) (.inl v) (k + 2) (Δ + 2) := by
  classical
  set G' := TDC.attach G v with hG'
  have hll : ∀ a b, G'.Adj (.inl a) (.inl b) ↔ G.Adj a b := fun a b => Iff.rfl
  have hlr : ∀ a j, G'.Adj (.inl a) (.inr j) ↔ a = v ∧ (j = 0 ∨ j = 3) := fun a j => Iff.rfl
  have hrl : ∀ i b, G'.Adj (.inr i) (.inl b) ↔ b = v ∧ (i = 0 ∨ i = 3) := fun i b => Iff.rfl
  have hrr : ∀ i j, G'.Adj (.inr i) (.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
    fun i j => Iff.rfl
  -- splitting a set into its two parts
  let L : Finset (V ⊕ Fin 4) → Finset V := fun D => univ.filter fun a => Sum.inl a ∈ D
  let R : Finset (V ⊕ Fin 4) → Finset (Fin 4) := fun D => univ.filter fun i => Sum.inr i ∈ D
  have hcard : ∀ D, D.card = (L D).card + (R D).card := by
    intro D
    have : D = (L D).map .inl ∪ (R D).map .inr := by
      ext (a | i) <;> simp [L, R]
    conv_lhs => rw [this]
    rw [card_union_of_disjoint, card_map, card_map]
    rw [disjoint_left]
    rintro (a | i) h1 h2 <;> simp at h1 h2
  have hR2 : ∀ D, (∃ u ∈ D, G'.Adj (.inr 1) u) → (∃ u ∈ D, G'.Adj (.inr 2) u) →
      2 ≤ (R D).card := by
    rintro D ⟨u, hu, hu'⟩ ⟨w, hw, hw'⟩
    rcases u with a | i
    · have := (hrl _ _).1 hu'; simp at this
    rcases w with b | j
    · have := (hrl _ _).1 hw'; simp at this
    have hi : i = 0 ∨ i = 2 := f41 i ((hrr _ _).1 hu')
    have hj : j = 1 ∨ j = 3 := f42 j ((hrr _ _).1 hw')
    have hij : i ≠ j := by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    rw [← card_pair hij]
    apply card_le_card
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa [R] using hu
    · simpa [R] using hw
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (x | i)
    · obtain ⟨a, b, hab, ha, hb⟩ := h.crit.mind x
      exact ⟨.inl a, .inl b, by simpa using hab, ha, hb⟩
    · fin_cases i
      · exact ⟨.inl v, .inr 1, by simp, (hrl _ _).2 ⟨rfl, by simp⟩, (hrr _ _).2 (by simp)⟩
      · exact ⟨.inr 0, .inr 2, by simp, (hrr _ _).2 (by simp), (hrr _ _).2 (by simp)⟩
      · exact ⟨.inr 1, .inr 3, by simp, (hrr _ _).2 (by simp), (hrr _ _).2 (by simp)⟩
      · exact ⟨.inl v, .inr 2, by simp, (hrl _ _).2 ⟨rfl, by simp⟩, (hrr _ _).2 (by simp)⟩
  · intro D hD
    have hr2 := hR2 D (hD _) (hD _)
    rw [hcard D]
    -- the left part dominates everything except possibly `v`
    have hL : ∀ y, y ≠ v → ∃ u ∈ L D, G.Adj y u := by
      intro y hy
      obtain ⟨u, hu, hadj⟩ := hD (.inl y)
      rcases u with a | j
      · exact ⟨a, by simpa [L] using hu, hadj⟩
      · exact absurd ((hlr _ _).1 hadj).1 hy
    by_cases hvL : ∃ u ∈ L D, G.Adj v u
    · have := h.crit.lower (L D) (fun y => by
        by_cases hy : y = v
        · subst hy; exact hvL
        · exact hL y hy)
      omega
    · -- `v` is dominated by the new cycle only
      have h03 : ∃ j ∈ R D, j = 0 ∨ j = 3 := by
        obtain ⟨u, hu, hadj⟩ := hD (.inl v)
        rcases u with a | j
        · exact absurd ⟨a, by simpa [L] using hu, hadj⟩ hvL
        · exact ⟨j, by simpa [R] using hu, ((hlr _ _).1 hadj).2⟩
      by_cases hv : v ∈ L D
      · have := h.rest ((L D).erase v) (fun y hy hvy => by
          obtain ⟨u, hu, hadj⟩ := hL y hy
          refine ⟨u, mem_erase.2 ⟨?_, hu⟩, hadj⟩
          rintro rfl
          exact hvy hadj.symm)
        rw [card_erase_of_mem hv] at this
        have hpos : 0 < (L D).card := card_pos.2 ⟨v, hv⟩
        omega
      · obtain ⟨a, -, -, ha, -⟩ := h.crit.mind v
        have h1 := h.crit.lower (insert a (L D)) (fun y => by
          by_cases hy : y = v
          · subst hy; exact ⟨a, by simp, ha⟩
          · obtain ⟨u, hu, hadj⟩ := hL y hy
            exact ⟨u, by simp [hu], hadj⟩)
        have h2 := card_insert_le a (L D)
        -- `1` and `2` are needed to dominate `0` and `3`
        have hm1 : (1 : Fin 4) ∈ R D := by
          obtain ⟨u, hu, hadj⟩ := hD (.inr 0)
          rcases u with a | j
          · have := ((hrl _ _).1 hadj).1
            subst this
            exact absurd (by simpa [L] using hu) hv
          · have : j = 1 := f40 j ((hrr _ _).1 hadj)
            subst this; simpa [R] using hu
        have hm2 : (2 : Fin 4) ∈ R D := by
          obtain ⟨u, hu, hadj⟩ := hD (.inr 3)
          rcases u with a | j
          · have := ((hrl _ _).1 hadj).1
            subst this
            exact absurd (by simpa [L] using hu) hv
          · have : j = 2 := f43 j ((hrr _ _).1 hadj)
            subst this; simpa [R] using hu
        obtain ⟨j, hj, hj03⟩ := h03
        have h3 : 3 ≤ (R D).card := by
          have : ({j, 1, 2} : Finset (Fin 4)).card = 3 := by
            rcases hj03 with rfl | rfl <;> decide
          rw [← this]
          apply card_le_card
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        omega
  · -- criticality
    have build : ∀ (x : V ⊕ Fin 4) (D : Finset V) (E : Finset (V ⊕ Fin 4)), E.card ≤ 2 →
        D.card + 1 ≤ k → x ∉ D.map ⟨Sum.inl, Sum.inl_injective⟩ → x ∉ E →
        (∀ y, y ≠ x → ∃ u, (u ∈ D.map ⟨Sum.inl, Sum.inl_injective⟩ ∨ u ∈ E) ∧ G'.Adj y u) →
        ∃ D' : Finset (V ⊕ Fin 4), x ∉ D' ∧ D'.card + 1 ≤ k + 2 ∧
          ∀ y, y ≠ x → ∃ u ∈ D', G'.Adj y u := by
      intro x D E hE hD hxD hxE hdom
      refine ⟨D.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ E, ?_, ?_, ?_⟩
      · rw [mem_union, not_or]; exact ⟨hxD, hxE⟩
      · have := card_union_le (D.map ⟨Sum.inl, Sum.inl_injective⟩) E
        rw [card_map] at this
        omega
      · intro y hy
        obtain ⟨u, hu, hadj⟩ := hdom y hy
        exact ⟨u, mem_union.2 hu, hadj⟩
    obtain ⟨Dv, hvv, hDv, hdomv⟩ := h.crit.crit v
    rintro (x | i)
    · obtain ⟨D, hx, hD, hdom⟩ := h.crit.crit x
      refine build _ D {.inr 1, .inr 2} card_le_two hD (by simpa using hx) (by simp) ?_
      rintro (y | j) hy
      · obtain ⟨u, hu, hadj⟩ := hdom y (by simpa using hy)
        exact ⟨.inl u, Or.inl (by simpa using hu), hadj⟩
      · fin_cases j
        · exact ⟨.inr 1, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
        · exact ⟨.inr 2, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
        · exact ⟨.inr 1, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
        · exact ⟨.inr 2, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
    · have hleft : ∀ y : V, y ≠ v → ∃ u, (u ∈ Dv.map ⟨Sum.inl, Sum.inl_injective⟩) ∧
          G'.Adj (.inl y) u := by
        intro y hy
        obtain ⟨u, hu, hadj⟩ := hdomv y hy
        exact ⟨.inl u, by simpa using hu, hadj⟩
      fin_cases i
      · refine build _ Dv {.inr 3, .inr 2} card_le_two hDv (by simp) (by simp) ?_
        rintro (y | j) hy
        · by_cases hyv : y = v
          · subst hyv; exact ⟨.inr 3, Or.inr (by simp), (hlr _ _).2 ⟨rfl, by simp⟩⟩
          · obtain ⟨u, hu, hadj⟩ := hleft y hyv
            exact ⟨u, Or.inl hu, hadj⟩
        · fin_cases j
          · exact absurd rfl hy
          · exact ⟨.inr 2, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
          · exact ⟨.inr 3, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
          · exact ⟨.inr 2, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
      · refine build _ Dv {.inl v, .inr 3} card_le_two hDv (by simp) (by simp) ?_
        rintro (y | j) hy
        · by_cases hyv : y = v
          · subst hyv; exact ⟨.inr 3, Or.inr (by simp), (hlr _ _).2 ⟨rfl, by simp⟩⟩
          · obtain ⟨u, hu, hadj⟩ := hleft y hyv
            exact ⟨u, Or.inl hu, hadj⟩
        · fin_cases j
          · exact ⟨.inl v, Or.inr (by simp), (hrl _ _).2 ⟨rfl, by simp⟩⟩
          · exact absurd rfl hy
          · exact ⟨.inr 3, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
          · exact ⟨.inl v, Or.inr (by simp), (hrl _ _).2 ⟨rfl, by simp⟩⟩
      · refine build _ Dv {.inl v, .inr 0} card_le_two hDv (by simp) (by simp) ?_
        rintro (y | j) hy
        · by_cases hyv : y = v
          · subst hyv; exact ⟨.inr 0, Or.inr (by simp), (hlr _ _).2 ⟨rfl, by simp⟩⟩
          · obtain ⟨u, hu, hadj⟩ := hleft y hyv
            exact ⟨u, Or.inl hu, hadj⟩
        · fin_cases j
          · exact ⟨.inl v, Or.inr (by simp), (hrl _ _).2 ⟨rfl, by simp⟩⟩
          · exact ⟨.inr 0, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
          · exact absurd rfl hy
          · exact ⟨.inl v, Or.inr (by simp), (hrl _ _).2 ⟨rfl, by simp⟩⟩
      · refine build _ Dv {.inr 0, .inr 1} card_le_two hDv (by simp) (by simp) ?_
        rintro (y | j) hy
        · by_cases hyv : y = v
          · subst hyv; exact ⟨.inr 0, Or.inr (by simp), (hlr _ _).2 ⟨rfl, by simp⟩⟩
          · obtain ⟨u, hu, hadj⟩ := hleft y hyv
            exact ⟨u, Or.inl hu, hadj⟩
        · fin_cases j
          · exact ⟨.inr 1, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
          · exact ⟨.inr 0, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
          · exact ⟨.inr 1, Or.inr (by simp), (hrr _ _).2 (by simp)⟩
          · exact absurd rfl hy
  · obtain ⟨N, hN, hNm⟩ := h.deg
    refine ⟨N.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {.inr 0, .inr 3}, ?_, ?_⟩
    · rw [card_union_of_disjoint, card_map, hN, card_pair (by simp)]
      rw [disjoint_left]
      rintro (a | i) h1 h2 <;> simp at h1 h2
    · rintro (y | j)
      · rw [hll, ← hNm]; simp
      · rw [hlr]; simp
  · rw [Fintype.card_sum, h.card, Fintype.card_fin]; omega
  · intro D hD
    have hr2 := hR2 D (hD _ (by simp) (by rw [hlr]; simp)) (hD _ (by simp) (by rw [hlr]; simp))
    have := h.rest (L D) (fun y hy hvy => by
      obtain ⟨u, hu, hadj⟩ := hD (.inl y) (by simpa using hy) (by rwa [hll])
      rcases u with a | j
      · exact ⟨a, by simpa [L] using hu, hadj⟩
      · exact absurd ((hlr _ _).1 hadj).1 hy)
    rw [hcard D]
    omega

end constructions

/-! ### The cases `k = 3` and `k = 4`: cores

A core is a graph on the neighbourhood of `v`, split into two sides. -/

section cores

variable {N : Type} {H : SimpleGraph N} {side : N → Bool}

/-- Conditions on a core that make the associated graph `3`-critical. -/
structure Core3 (H : SimpleGraph N) (side : N → Bool) : Prop where
  ne : ∀ b, ∃ a, side a = b
  A : ∀ a, ∃ b, side b ≠ side a ∧ ¬ H.Adj b a
  B : ∀ a b, side a ≠ side b → ∃ c, ¬ H.Adj c a ∧ ¬ H.Adj c b
  C : ∀ a, (∃ b, side b ≠ side a ∧ ∀ c, side c = side a → c ≠ a → H.Adj c b) ∨
    (∃ b c, side b ≠ side c ∧ b ≠ a ∧ c ≠ a ∧ ∀ d, d ≠ a → H.Adj d b ∨ H.Adj d c)

/-- Conditions on a core that make the associated graph `4`-critical. -/
structure Core4 (H : SimpleGraph N) (side : N → Bool) : Prop where
  ne : ∀ b, ∃ a, side a = b
  B : ∀ a b, side a ≠ side b → ∃ c, side c = side a ∧ ¬ H.Adj c a ∧ ¬ H.Adj c b
  C : ∀ a, (∃ b, side b ≠ side a ∧ ∀ c, side c = side a → c ≠ a → H.Adj c b) ∨
    (∃ b c, side b = side a ∧ b ≠ a ∧ side c ≠ side a ∧
      ∀ d, side d = side a → d ≠ a → H.Adj d b ∨ H.Adj d c)

/-- Enlarge a core by one vertex on each side. -/
def join (H : SimpleGraph N) (side : N → Bool) : SimpleGraph (N ⊕ Bool) where
  Adj x y := match x, y with
    | .inl a, .inl b => H.Adj a b
    | .inl a, .inr s => side a ≠ s
    | .inr s, .inl a => side a ≠ s
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | s) (b | t) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | s) h
    · exact H.loopless.irrefl _ h
    · exact h⟩

def joinSide (side : N → Bool) : N ⊕ Bool → Bool := Sum.elim side id

lemma bool_eq {a b c : Bool} (h1 : a ≠ b) (h2 : c ≠ b) : a = c := by
  revert h1 h2; revert a b c; decide

lemma eq_not {b u : Bool} (h : b ≠ u) : u = !b := by
  revert h; revert b u; decide

lemma Core3.join (h : Core3 H side) : Core3 (join H side) (joinSide side) := by
  refine ⟨fun b => ⟨.inr b, rfl⟩, ?_, ?_, ?_⟩
  · rintro (a | s)
    · obtain ⟨b, hb, hb'⟩ := h.A a
      exact ⟨.inl b, hb, hb'⟩
    · exact ⟨.inr (!s), by simp [joinSide], id⟩
  · rintro (a | s) (b | t) hab
    · obtain ⟨c, hc⟩ := h.B a b hab
      exact ⟨.inl c, hc⟩
    · obtain ⟨c, hc, hc'⟩ := h.A a
      exact ⟨.inl c, hc', fun h => h (bool_eq hc (Ne.symm hab))⟩
    · obtain ⟨c, hc, hc'⟩ := h.A b
      exact ⟨.inl c, fun h => h (bool_eq hc hab), hc'⟩
    · exact ⟨.inr s, id, id⟩
  · rintro (a | s)
    · rcases h.C a with ⟨b, hb, hb'⟩ | ⟨b, c, hbc, hba, hca, hd⟩
      · refine Or.inl ⟨.inl b, hb, ?_⟩
        rintro (c | t) hc hca
        · exact hb' c hc (by simpa using hca)
        · have hc' : t = side a := hc
          show side b ≠ t
          rw [hc']; exact hb
      · refine Or.inr ⟨.inl b, .inl c, hbc, by simpa using hba, by simpa using hca, ?_⟩
        rintro (d | t) hda
        · exact hd d (by simpa using hda)
        · by_cases hbt : side b = t
          · right
            show side c ≠ t
            rw [← hbt]; exact hbc.symm
          · exact Or.inl hbt
    · refine Or.inl ⟨.inr (!s), by simp [joinSide], ?_⟩
      rintro (c | t) hc hca
      · have hc' : side c = s := hc
        show side c ≠ !s
        rw [hc']; simp
      · have hc' : t = s := hc
        rw [hc'] at hca
        exact absurd rfl hca

lemma Core4.A (h : Core4 H side) (a : N) : ∃ b, side b ≠ side a ∧ ¬ H.Adj b a := by
  obtain ⟨b, hb⟩ := h.ne (!side a)
  have hba : side b ≠ side a := by rw [hb]; simp
  obtain ⟨c, hc, -, hc'⟩ := h.B b a hba
  exact ⟨c, hc ▸ hba, hc'⟩

lemma Core4.join (h : Core4 H side) : Core4 (TDC.join H side) (joinSide side) := by
  refine ⟨fun b => ⟨.inr b, rfl⟩, ?_, ?_⟩
  · rintro (a | s) (b | t) hab
    · obtain ⟨c, hc⟩ := h.B a b hab
      exact ⟨.inl c, hc⟩
    · exact ⟨.inr (side a), rfl, fun h => h rfl, id⟩
    · obtain ⟨c, hc, hc'⟩ := h.A b
      have hcs : side c = s := bool_eq hc hab
      exact ⟨.inl c, hcs, fun h => h hcs, hc'⟩
    · exact ⟨.inr s, rfl, id, id⟩
  · rintro (a | s)
    · rcases h.C a with ⟨b, hb, hb'⟩ | ⟨b, c, hba, hne, hca, hd⟩
      · refine Or.inl ⟨.inl b, hb, ?_⟩
        rintro (c | t) hc hca
        · exact hb' c hc (by simpa using hca)
        · have hc' : t = side a := hc
          show side b ≠ t
          rw [hc']; exact hb
      · refine Or.inr ⟨.inl b, .inl c, hba, by simpa using hne, hca, ?_⟩
        rintro (d | t) hds hda
        · exact hd d hds (by simpa using hda)
        · have ht : t = side a := hds
          right
          show side c ≠ t
          rw [ht]; exact hca
    · refine Or.inl ⟨.inr (!s), by simp [joinSide], ?_⟩
      rintro (c | t) hc hca
      · have hc' : side c = s := hc
        show side c ≠ !s
        rw [hc']; simp
      · have hc' : t = s := hc
        rw [hc'] at hca
        exact absurd rfl hca

/-- The graph with `v`, an edge of two poles and the core `H`. -/
def G3 (H : SimpleGraph N) (side : N → Bool) : SimpleGraph (Unit ⊕ Bool ⊕ N) where
  Adj x y := match x, y with
    | .inl _, .inr (.inr _) => True
    | .inr (.inr _), .inl _ => True
    | .inr (.inl b), .inr (.inl b') => b ≠ b'
    | .inr (.inl b), .inr (.inr x) => side x = b
    | .inr (.inr x), .inr (.inl b) => side x = b
    | .inr (.inr x), .inr (.inr y) => H.Adj x y
    | _, _ => False
  symm := ⟨by
    rintro (a | a | a) (b | b | b) h
    all_goals first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (a | a | a) h
    · exact h
    · exact h rfl
    · exact H.loopless.irrefl _ h⟩

theorem Core3.good [Fintype N] (h : Core3 H side) :
    Good (G3 H side) (.inl ()) 3 (Fintype.card N) := by
  classical
  -- elements dominating the two poles
  have poles : ∀ D : Finset (Unit ⊕ Bool ⊕ N),
      (∀ b, ∃ u ∈ D, (G3 H side).Adj (.inr (.inl b)) u) →
      ∀ b, (Sum.inr (Sum.inl (!b)) ∈ D) ∨ ∃ x, side x = b ∧ Sum.inr (Sum.inr x) ∈ D := by
    intro D hD b
    obtain ⟨(u | u | u), hu, hadj⟩ := hD b
    · exact hadj.elim
    · left
      have : u = !b := eq_not hadj
      rw [← this]; exact hu
    · exact Or.inr ⟨u, hadj, hu⟩
  have two : ∀ D : Finset (Unit ⊕ Bool ⊕ N),
      (∀ b, ∃ u ∈ D, (G3 H side).Adj (.inr (.inl b)) u) → 2 ≤ D.card := by
    intro D hD
    have key : ∀ p q, p ∈ D → q ∈ D → p ≠ q → 2 ≤ D.card := by
      intro p q hp hq hpq
      rw [← card_pair hpq]
      apply card_le_card
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rcases poles D hD true with h1 | ⟨x, hx, h1⟩ <;>
      rcases poles D hD false with h2 | ⟨y, hy, h2⟩
    · exact key _ _ h1 h2 (by simp)
    · exact key _ _ h1 h2 (by simp)
    · exact key _ _ h1 h2 (by simp)
    · refine key _ _ h1 h2 ?_
      simp only [ne_eq, Sum.inr.injEq]
      rintro rfl
      rw [hx] at hy
      exact absurd hy (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨univ.image fun x => .inr (.inr x), ?_, ?_⟩, ?_, ?_⟩
  · rintro (x | b | x)
    · obtain ⟨a, ha⟩ := h.ne true
      obtain ⟨b, hb⟩ := h.ne false
      refine ⟨.inr (.inr a), .inr (.inr b), ?_, trivial, trivial⟩
      simp only [ne_eq, Sum.inr.injEq]
      rintro rfl
      rw [ha] at hb; exact absurd hb (by simp)
    · obtain ⟨a, ha⟩ := h.ne b
      exact ⟨.inr (.inl (!b)), .inr (.inr a), by simp, by
        show b ≠ !b
        simp, ha⟩
    · exact ⟨.inl (), .inr (.inl (side x)), by simp, trivial, rfl⟩
  · intro D hD
    by_contra hlt
    have hD2 : D.card ≤ 2 := by omega
    have mem : ∀ p q, p ∈ D → q ∈ D → p ≠ q → ∀ z ∈ D, z = p ∨ z = q := by
      intro p q hp hq hpq z hz
      by_contra hcon
      push Not at hcon
      have h3 : ({z, p, q} : Finset (Unit ⊕ Bool ⊕ N)).card = 3 :=
        card_eq_three.2 ⟨z, p, q, hcon.1, hcon.2, hpq, rfl⟩
      have : ({z, p, q} : Finset (Unit ⊕ Bool ⊕ N)) ⊆ D := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have := card_le_card this
      omega
    -- a pole and a vertex on the side it does not dominate
    have mixed : ∀ b x, side x = b → Sum.inr (Sum.inl b) ∈ D → Sum.inr (Sum.inr x) ∈ D →
        False := by
      intro b x hx h1 h2
      obtain ⟨c, hc, hc'⟩ := h.A x
      obtain ⟨u, hu, hadj⟩ := hD (.inr (.inr c))
      rcases mem _ _ h1 h2 (by simp) u hu with rfl | rfl
      · have : side c = b := hadj
        exact hc (this.trans hx.symm)
      · exact hc' hadj
    rcases poles D (fun b => hD _) true with h1 | ⟨x, hx, h1⟩ <;>
      rcases poles D (fun b => hD _) false with h2 | ⟨y, hy, h2⟩
    · obtain ⟨u, hu, hadj⟩ := hD (.inl ())
      rcases mem _ _ h1 h2 (by simp) u hu with rfl | rfl
      · exact hadj
      · exact hadj
    · exact mixed false y hy h1 h2
    · exact mixed true x hx h2 h1
    · have hxy : side x ≠ side y := by rw [hx, hy]; simp
      obtain ⟨c, hc1, hc2⟩ := h.B x y hxy
      obtain ⟨u, hu, hadj⟩ := hD (.inr (.inr c))
      rcases mem _ _ h1 h2 (by
        simp only [ne_eq, Sum.inr.injEq]
        rintro rfl; exact hxy rfl) u hu with rfl | rfl
      · exact hc1 hadj
      · exact hc2 hadj
  · rintro (x | b | x)
    · refine ⟨{.inr (.inl true), .inr (.inl false)}, by simp, by simp, ?_⟩
      rintro (y | b | y) hy
      · exact absurd rfl hy
      · cases b
        · exact ⟨.inr (.inl true), by simp, by show false ≠ true; simp⟩
        · exact ⟨.inr (.inl false), by simp, by show true ≠ false; simp⟩
      · cases hs : side y
        · exact ⟨.inr (.inl false), by simp, hs⟩
        · exact ⟨.inr (.inl true), by simp, hs⟩
    · obtain ⟨a, ha⟩ := h.ne (!b)
      refine ⟨{.inl (), .inr (.inr a)}, by simp, by simp, ?_⟩
      rintro (y | b' | y) hy
      · exact ⟨.inr (.inr a), by simp, trivial⟩
      · refine ⟨.inr (.inr a), by simp, ?_⟩
        show side a = b'
        have : b' ≠ b := by simpa using hy
        rw [ha, eq_not this.symm]
      · exact ⟨.inl (), by simp, trivial⟩
    · rcases h.C x with ⟨b, hb, hb'⟩ | ⟨b, c, hbc, hba, hca, hd⟩
      · refine ⟨{.inr (.inl (side b)), .inr (.inr b)}, ?_, by simp, ?_⟩
        · simp only [mem_insert, mem_singleton, not_or]
          refine ⟨by simp, ?_⟩
          simp only [Sum.inr.injEq]
          rintro rfl; exact hb rfl
        rintro (y | s | y) hy
        · exact ⟨.inr (.inr b), by simp, trivial⟩
        · by_cases hs : side b = s
          · exact ⟨.inr (.inr b), by simp, hs⟩
          · exact ⟨.inr (.inl (side b)), by simp, fun e => hs e.symm⟩
        · by_cases hs : side y = side b
          · exact ⟨.inr (.inl (side b)), by simp, hs⟩
          · exact ⟨.inr (.inr b), by simp, hb' y (bool_eq hs hb.symm) (by simpa using hy)⟩
      · refine ⟨{.inr (.inr b), .inr (.inr c)}, ?_, card_le_two.trans' (by
          exact le_rfl) |> fun h => Nat.succ_le_succ h, ?_⟩
        · simp only [mem_insert, mem_singleton, not_or, Sum.inr.injEq]
          exact ⟨hba.symm, hca.symm⟩
        rintro (y | s | y) hy
        · exact ⟨.inr (.inr b), by simp, trivial⟩
        · by_cases hs : side b = s
          · exact ⟨.inr (.inr b), by simp, hs⟩
          · refine ⟨.inr (.inr c), by simp, ?_⟩
            show side c = s
            exact bool_eq hbc.symm (Ne.symm hs)
        · rcases hd y (by simpa using hy) with e | e
          · exact ⟨.inr (.inr b), by simp, e⟩
          · exact ⟨.inr (.inr c), by simp, e⟩
  · rw [card_image_of_injective, card_univ]
    intro a b hab
    simpa using hab
  · rintro (y | b | y)
    · simp [G3]
    · simp [G3]
    · simp [G3]
  · simp; omega
  · intro D hD
    have := two D (fun b => hD _ (by simp) (fun h => h))
    omega

/-- The graph with `v`, a path of three poles (`none` in the middle) and the core `H`. -/
def G4 (H : SimpleGraph N) (side : N → Bool) : SimpleGraph (Unit ⊕ Option Bool ⊕ N) where
  Adj x y := match x, y with
    | .inl _, .inr (.inr _) => True
    | .inr (.inr _), .inl _ => True
    | .inr (.inl none), .inr (.inl (some _)) => True
    | .inr (.inl (some _)), .inr (.inl none) => True
    | .inr (.inl (some b)), .inr (.inr x) => side x = b
    | .inr (.inr x), .inr (.inl (some b)) => side x = b
    | .inr (.inr x), .inr (.inr y) => H.Adj x y
    | _, _ => False
  symm := ⟨by
    rintro (a | (_ | a) | a) (b | (_ | b) | b) h
    all_goals first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (a | (_ | a) | a) h
    · exact h
    · exact h
    · exact h
    · exact H.loopless.irrefl _ h⟩

theorem Core4.crit [Fintype N] (h : Core4 H side) : Crit (G4 H side) 4 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | (_ | b) | x)
    · obtain ⟨a, ha⟩ := h.ne true
      obtain ⟨b, hb⟩ := h.ne false
      refine ⟨.inr (.inr a), .inr (.inr b), ?_, trivial, trivial⟩
      simp only [ne_eq, Sum.inr.injEq]
      rintro rfl
      rw [ha] at hb; exact absurd hb (by simp)
    · exact ⟨.inr (.inl (some true)), .inr (.inl (some false)), by simp, trivial, trivial⟩
    · obtain ⟨a, ha⟩ := h.ne b
      exact ⟨.inr (.inl none), .inr (.inr a), by simp, trivial, ha⟩
    · exact ⟨.inl (), .inr (.inl (some (side x))), by simp, trivial, rfl⟩
  · intro D hD
    by_contra hlt
    have hD3 : D.card ≤ 3 := by omega
    have mem : ∀ p q r, p ∈ D → q ∈ D → r ∈ D → p ≠ q → p ≠ r → q ≠ r →
        ∀ z ∈ D, z = p ∨ z = q ∨ z = r := by
      intro p q r hp hq hr hpq hpr hqr z hz
      by_contra hcon
      push Not at hcon
      have h4 : ({z, p, q, r} : Finset (Unit ⊕ Option Bool ⊕ N)).card = 4 := by
        rw [card_insert_of_notMem, card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩]
        simp only [mem_insert, mem_singleton, not_or]
        exact hcon
      have : ({z, p, q, r} : Finset (Unit ⊕ Option Bool ⊕ N)) ⊆ D := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      have := card_le_card this
      omega
    -- one of the two end poles is chosen
    obtain ⟨b, hb⟩ : ∃ b, Sum.inr (Sum.inl (some b)) ∈ D := by
      obtain ⟨(u | (_ | u) | u), hu, hadj⟩ := hD (.inr (.inl none))
      · exact hadj.elim
      · exact hadj.elim
      · exact ⟨u, hu⟩
      · exact hadj.elim
    have pole : ∀ s, Sum.inr (Sum.inl none) ∈ D ∨ ∃ x, side x = s ∧ Sum.inr (Sum.inr x) ∈ D := by
      intro s
      obtain ⟨(u | (_ | u) | u), hu, hadj⟩ := hD (.inr (.inl (some s)))
      · exact hadj.elim
      · exact Or.inl hu
      · exact hadj.elim
      · exact Or.inr ⟨u, hadj, hu⟩
    by_cases hz : Sum.inr (Sum.inl none) ∈ D
    · obtain ⟨(u | (_ | u) | x), hx, hadj⟩ := hD (.inl ())
      · exact hadj
      · exact hadj
      · exact hadj
      have hm := mem _ _ _ hb hz hx (by simp) (by simp) (by simp)
      by_cases hs : side x = b
      · obtain ⟨c, hc, hc'⟩ := h.A x
        obtain ⟨u, hu, hadj⟩ := hD (.inr (.inr c))
        rcases hm u hu with rfl | rfl | rfl
        · have : side c = b := hadj
          exact hc (this.trans hs.symm)
        · exact hadj
        · exact hc' hadj
      · obtain ⟨u, hu, hadj⟩ := hD (.inr (.inr x))
        rcases hm u hu with rfl | rfl | rfl
        · exact hs hadj
        · exact hadj
        · exact H.loopless.irrefl _ hadj
    · obtain ⟨x, hx, hxD⟩ := (pole b).resolve_left hz
      obtain ⟨y, hy, hyD⟩ := (pole (!b)).resolve_left hz
      have hxy : side y ≠ side x := by rw [hx, hy]; simp
      have hm := mem _ _ _ hb hxD hyD (by simp) (by simp) (by
        simp only [ne_eq, Sum.inr.injEq]
        rintro rfl; exact hxy rfl)
      obtain ⟨c, hc, hc1, hc2⟩ := h.B y x hxy
      obtain ⟨u, hu, hadj⟩ := hD (.inr (.inr c))
      rcases hm u hu with rfl | rfl | rfl
      · have : side c = b := hadj
        rw [hc, hy] at this
        exact absurd this (by simp)
      · exact hc2 hadj
      · exact hc1 hadj
  · have three : ∀ a b c : Unit ⊕ Option Bool ⊕ N, ({a, b, c} : Finset _).card + 1 ≤ 4 :=
      fun a b c => Nat.succ_le_succ card_le_three
    rintro (x | (_ | b) | x)
    · refine ⟨{.inr (.inl (some true)), .inr (.inl (some false)), .inr (.inl none)}, by simp,
        three _ _ _, ?_⟩
      rintro (y | (_ | s) | y) hy
      · exact absurd rfl hy
      · exact ⟨.inr (.inl (some true)), by simp, trivial⟩
      · exact ⟨.inr (.inl none), by simp, trivial⟩
      · cases hs : side y
        · exact ⟨.inr (.inl (some false)), by simp, hs⟩
        · exact ⟨.inr (.inl (some true)), by simp, hs⟩
    · obtain ⟨a, ha⟩ := h.ne true
      obtain ⟨b, hb⟩ := h.ne false
      refine ⟨{.inl (), .inr (.inr a), .inr (.inr b)}, by simp, three _ _ _, ?_⟩
      rintro (y | (_ | s) | y) hy
      · exact ⟨.inr (.inr a), by simp, trivial⟩
      · exact absurd rfl hy
      · cases s
        · exact ⟨.inr (.inr b), by simp, hb⟩
        · exact ⟨.inr (.inr a), by simp, ha⟩
      · exact ⟨.inl (), by simp, trivial⟩
    · obtain ⟨a, ha⟩ := h.ne (!b)
      refine ⟨{.inl (), .inr (.inr a), .inr (.inl (some (!b)))}, by simp, three _ _ _, ?_⟩
      rintro (y | (_ | s) | y) hy
      · exact ⟨.inr (.inr a), by simp, trivial⟩
      · exact ⟨.inr (.inl (some (!b))), by simp, trivial⟩
      · refine ⟨.inr (.inr a), by simp, ?_⟩
        show side a = s
        have : s ≠ b := by simpa using hy
        rw [ha, eq_not this.symm]
      · exact ⟨.inl (), by simp, trivial⟩
    · rcases h.C x with ⟨b, hb, hb'⟩ | ⟨b, c, hbs, hba, hca, hd⟩
      · refine ⟨{.inr (.inl (some (side b))), .inr (.inl none), .inr (.inr b)}, ?_,
          three _ _ _, ?_⟩
        · simp only [mem_insert, mem_singleton, not_or]
          refine ⟨by simp, by simp, ?_⟩
          simp only [Sum.inr.injEq]
          rintro rfl; exact hb rfl
        rintro (y | (_ | s) | y) hy
        · exact ⟨.inr (.inr b), by simp, trivial⟩
        · exact ⟨.inr (.inl (some (side b))), by simp, trivial⟩
        · exact ⟨.inr (.inl none), by simp, trivial⟩
        · by_cases hs : side y = side b
          · exact ⟨.inr (.inl (some (side b))), by simp, hs⟩
          · exact ⟨.inr (.inr b), by simp, hb' y (bool_eq hs hb.symm) (by simpa using hy)⟩
      · refine ⟨{.inr (.inl (some (side c))), .inr (.inr b), .inr (.inr c)}, ?_,
          three _ _ _, ?_⟩
        · simp only [mem_insert, mem_singleton, not_or]
          refine ⟨by simp, ?_, ?_⟩
          · simp only [Sum.inr.injEq]; exact hba.symm
          · simp only [Sum.inr.injEq]; rintro rfl; exact hca rfl
        rintro (y | (_ | s) | y) hy
        · exact ⟨.inr (.inr b), by simp, trivial⟩
        · exact ⟨.inr (.inl (some (side c))), by simp, trivial⟩
        · by_cases hs : side b = s
          · exact ⟨.inr (.inr b), by simp, hs⟩
          · refine ⟨.inr (.inr c), by simp, ?_⟩
            show side c = s
            refine bool_eq (b := side b) ?_ (Ne.symm hs)
            rw [hbs]; exact hca
        · by_cases hs : side y = side c
          · exact ⟨.inr (.inl (some (side c))), by simp, hs⟩
          · rcases hd y (bool_eq hs hca.symm) (by simpa using hy) with e | e
            · exact ⟨.inr (.inr b), by simp, e⟩
            · exact ⟨.inr (.inr c), by simp, e⟩

/-- Base core of a 5-cycle (`k = 3`) and of a 6-cycle (`k = 4`). -/
lemma core3_bot : Core3 (⊥ : SimpleGraph Bool) id :=
  ⟨fun b => ⟨b, rfl⟩, fun a => ⟨!a, by cases a <;> simp, by simp⟩,
    fun a b _ => ⟨a, by simp, by simp⟩,
    fun a => Or.inl ⟨!a, by cases a <;> simp, fun c hc hca => absurd hc hca⟩⟩

lemma core4_bot : Core4 (⊥ : SimpleGraph Bool) id :=
  ⟨fun b => ⟨b, rfl⟩, fun a b _ => ⟨a, rfl, by simp, by simp⟩,
    fun a => Or.inl ⟨!a, by cases a <;> simp, fun c hc hca => absurd hc hca⟩⟩

/-- A core for `(k, Δ) = (3, 9)`. -/
def H39 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(1, 3), s(1, 5), s(1, 8),
    s(2, 4), s(2, 5), s(2, 8), s(3, 4), s(3, 6), s(3, 8), s(4, 5), s(5, 7), s(6, 7), s(6, 8),
    s(7, 8)}

instance : DecidableRel H39.Adj := by unfold H39; infer_instance

lemma core39 : Core3 H39 (fun i => decide (4 ≤ i.val)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A core for `(k, Δ) = (4, 9)`: vertices `0,1,2` on one side, `3 + 2j + l` on the other. -/
def H49 : SimpleGraph (Fin 9) where
  Adj a b := (a.val < 3 ∧ 3 ≤ b.val ∧ (b.val - 3) / 2 ≠ a.val) ∨
    (b.val < 3 ∧ 3 ≤ a.val ∧ (a.val - 3) / 2 ≠ b.val) ∨
    (3 ≤ a.val ∧ 3 ≤ b.val ∧ (a.val - 3) / 2 ≠ (b.val - 3) / 2 ∧ a.val % 2 ≠ b.val % 2)
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel H49.Adj := by unfold H49; infer_instance

lemma core49 : Core4 H49 (fun i => decide (3 ≤ i.val)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- There is a core for `k = 3` with `Δ` vertices. -/
def HasCore3 (Δ : ℕ) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (H : SimpleGraph N) (side : N → Bool),
    Fintype.card N = Δ ∧ Core3 H side

def HasCore4 (Δ : ℕ) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (H : SimpleGraph N) (side : N → Bool),
    Fintype.card N = Δ ∧ Core4 H side

lemma HasCore3.step {Δ : ℕ} (h : HasCore3 Δ) : HasCore3 (Δ + 2) := by
  obtain ⟨N, _, H, side, rfl, h⟩ := h
  exact ⟨N ⊕ Bool, inferInstance, TDC.join H side, joinSide side, by simp, h.join⟩

lemma HasCore4.step {Δ : ℕ} (h : HasCore4 Δ) : HasCore4 (Δ + 2) := by
  obtain ⟨N, _, H, side, rfl, h⟩ := h
  exact ⟨N ⊕ Bool, inferInstance, TDC.join H side, joinSide side, by simp, h.join⟩

lemma hasCore3 {Δ : ℕ} (h2 : 2 ≤ Δ) (h : Even Δ ∨ 9 ≤ Δ) : HasCore3 Δ := by
  have he : ∀ j, HasCore3 (2 + 2 * j) := by
    intro j
    induction j with
    | zero => exact ⟨Bool, inferInstance, ⊥, id, rfl, core3_bot⟩
    | succ j ih => exact ih.step
  have ho : ∀ j, HasCore3 (9 + 2 * j) := by
    intro j
    induction j with
    | zero => exact ⟨Fin 9, inferInstance, H39, _, rfl, core39⟩
    | succ j ih => exact ih.step
  rcases Nat.even_or_odd' Δ with ⟨c, rfl | rfl⟩
  · have := he (c - 1)
    rwa [show 2 + 2 * (c - 1) = 2 * c by omega] at this
  · have h9 : 9 ≤ 2 * c + 1 := by
      rcases h with h | h
      · exact absurd h (by simp)
      · exact h
    have := ho (c - 4)
    rwa [show 9 + 2 * (c - 4) = 2 * c + 1 by omega] at this

lemma hasCore4 {Δ : ℕ} (h2 : 2 ≤ Δ) (h : Even Δ ∨ 9 ≤ Δ) : HasCore4 Δ := by
  have he : ∀ j, HasCore4 (2 + 2 * j) := by
    intro j
    induction j with
    | zero => exact ⟨Bool, inferInstance, ⊥, id, rfl, core4_bot⟩
    | succ j ih => exact ih.step
  have ho : ∀ j, HasCore4 (9 + 2 * j) := by
    intro j
    induction j with
    | zero => exact ⟨Fin 9, inferInstance, H49, _, rfl, core49⟩
    | succ j ih => exact ih.step
  rcases Nat.even_or_odd' Δ with ⟨c, rfl | rfl⟩
  · have := he (c - 1)
    rwa [show 2 + 2 * (c - 1) = 2 * c by omega] at this
  · have h9 : 9 ≤ 2 * c + 1 := by
      rcases h with h | h
      · exact absurd h (by simp)
      · exact h
    have := ho (c - 4)
    rwa [show 9 + 2 * (c - 4) = 2 * c + 1 by omega] at this

end cores

/-! ### Three explicit graphs -/

section explicit

/-- The graph on `Fin n` whose adjacency matrix is stored in the bits of `A`. -/
def ofMask (n A : ℕ) (hs : ∀ i j : Fin n, A.testBit (i * n + j) = A.testBit (j * n + i))
    (hl : ∀ i : Fin n, A.testBit (i * n + i) = false) : SimpleGraph (Fin n) where
  Adj i j := A.testBit (i * n + j) = true
  symm := ⟨fun i j h => by rw [hs j i]; exact h⟩
  loopless := ⟨fun i h => by
    have h' : A.testBit (i * n + i) = true := h
    rw [hl i] at h'
    exact absurd h' (by simp)⟩

/-- Check of the criticality witnesses: `Ds` lists, for each vertex `x`, a total dominating set of
the graph minus `x`. -/
def critB (n k A : ℕ) (Ds : List (List ℕ)) : Bool :=
  (List.range n).all fun x =>
    let D := Ds.getD x []
    (D.all fun d => decide (d < n)) && decide (D.length + 1 ≤ k) && !D.contains x &&
      (List.range n).all fun y => y == x || D.any fun d => A.testBit (y * n + d)

theorem good_ofMask {n k Δ A : ℕ} (hs hl) (v : Fin n) (o S : List ℕ) (Ds : List (List ℕ))
    (ho : ∀ y ∈ o, y < n) (hSv : ∀ y ∈ S, y < n ∧ y ≠ v ∧ A.testBit (v * n + y) = false)
    (hk : 1 ≤ k)
    (hmind : ∀ x : Fin n, ∃ a b : Fin n, a ≠ b ∧ A.testBit (x * n + a) = true ∧
      A.testBit (x * n + b) = true)
    (hlower : noHit n (o.map (row n A)) (k - 1) 0 = true)
    (hcrit : critB n k A Ds = true)
    (hdeg : (univ.filter fun y : Fin n => A.testBit (v * n + y) = true).card = Δ)
    (hcard : n = Δ + k)
    (hrest : k = 1 ∨ noHit n (S.map (row n A)) (k - 2) 0 = true) :
    Good (ofMask n A hs hl) v k Δ := by
  classical
  -- a set which dominates all the vertices in a list meets all the corresponding rows
  have meets : ∀ (o : List ℕ) (ho : ∀ y ∈ o, y < n) (D : Finset (Fin n)) (d : ℕ),
      noHit n (o.map (row n A)) d 0 = true → D.card ≤ d →
      (∀ y (hy : y ∈ o), ∃ u ∈ D, (ofMask n A hs hl).Adj ⟨y, ho y hy⟩ u) → False := by
    intro o ho D d hno hD hdom
    refine noHit_sound n _ d 0 hno (D.map Fin.valEmbedding) ?_ ?_ ?_
    · intro i hi
      rw [mem_map] at hi
      obtain ⟨j, -, rfl⟩ := hi
      exact j.2
    · refine (card_filter_le _ _).trans ?_
      rwa [card_map]
    · intro m hm
      rw [List.mem_map] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      obtain ⟨u, hu, hadj⟩ := hdom y hy
      refine ⟨u, mem_map.2 ⟨u, hu, rfl⟩, ?_⟩
      rw [testBit_row u.2]; exact hadj
  refine ⟨⟨hmind, ?_, ?_⟩, ⟨_, hdeg, fun y => by simp [ofMask]⟩, by simpa using hcard, ?_⟩
  · intro D hD
    by_contra hlt
    exact meets o ho D (k - 1) hlower (by omega) fun y hy => hD _
  · intro x
    simp only [critB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcrit
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcrit x x.2
    refine ⟨univ.filter fun i : Fin n => (i : ℕ) ∈ Ds.getD x [], ?_, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro hmem
      rw [← List.contains_iff_mem] at hmem
      rw [hmem] at h3
      exact absurd h3 (by simp)
    · have e1 : (univ.filter fun i : Fin n => (i : ℕ) ∈ Ds.getD x []).card
          ≤ (Ds.getD x []).toFinset.card := by
        apply card_le_card_of_injOn (fun i : Fin n => (i : ℕ))
        · intro i hi; simpa using hi
        · intro i _ j _ h; exact Fin.ext h
      have e2 := List.toFinset_card_le (Ds.getD x [])
      omega
    · intro y hy
      rcases h4 y y.2 with e | ⟨d, hd, hb⟩
      · exact absurd (Fin.ext e) hy
      · exact ⟨⟨d, h1 d hd⟩, by simpa using hd, hb⟩
  · intro D hD
    rcases hrest with rfl | hrest
    · omega
    by_contra hlt
    refine meets S (fun y hy => (hSv y hy).1) D (k - 2) hrest (by omega) fun y hy => ?_
    obtain ⟨h1, h2, h3⟩ := hSv y hy
    refine hD ⟨y, h1⟩ (fun e => h2 (congrArg Fin.val e)) fun hadj => ?_
    have h' : A.testBit (v * n + y) = true := hadj
    rw [h3] at h'
    exact absurd h' (by simp)

/-- Adjacency matrix of a graph of order 12 for `(k, Δ) = (5, 7)`. -/
def A57 : ℕ := 963787375055166735368979993135106847035360

/-- Adjacency matrix of a graph of order 14 for `(k, Δ) = (5, 9)`. -/
def A59 : ℕ := 2065846291912984700039534503336002515657357577197999177696

/-- Adjacency matrix of a graph of order 18 for `(k, Δ) = (9, 9)`. -/
def A99 : ℕ := 4305495600396193750641874714772583574022982421651249785340077399534067547424332025445666862136832

lemma s57 : ∀ i j : Fin 12, A57.testBit (i * 12 + j) = A57.testBit (j * 12 + i) := by
  decide +kernel
lemma l57 : ∀ i : Fin 12, A57.testBit (i * 12 + i) = false := by decide +kernel
lemma s59 : ∀ i j : Fin 14, A59.testBit (i * 14 + j) = A59.testBit (j * 14 + i) := by
  decide +kernel
lemma l59 : ∀ i : Fin 14, A59.testBit (i * 14 + i) = false := by decide +kernel
lemma s99 : ∀ i j : Fin 18, A99.testBit (i * 18 + j) = A99.testBit (j * 18 + i) := by
  decide +kernel
lemma l99 : ∀ i : Fin 18, A99.testBit (i * 18 + i) = false := by decide +kernel

theorem good57 : Good (ofMask 12 A57 s57 l57) 0 5 7 :=
  good_ofMask s57 l57 0 [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11] [1, 2, 3, 4]
    [[1, 2, 3, 4], [0, 3, 4, 6], [0, 3, 4, 5], [0, 1, 2, 10], [0, 1, 2, 8], [2, 3, 4, 6],
      [4, 5, 7, 11], [3, 5, 6, 8], [2, 4, 7, 11], [2, 4, 6, 11], [2, 3, 7, 8], [2, 3, 6, 8]]
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (Or.inr (by decide +kernel))

theorem good59 : Good (ofMask 14 A59 s59 l59) 0 5 9 :=
  good_ofMask s59 l59 0 [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 4]
    [[1, 2, 3, 4], [0, 3, 4, 6], [0, 3, 4, 5], [0, 1, 2, 10], [0, 1, 2, 8], [2, 3, 4, 6],
      [1, 4, 5, 10], [1, 4, 5, 12], [2, 4, 7, 11], [1, 2, 4, 10], [5, 6, 9, 12], [2, 3, 6, 8],
      [2, 7, 8, 10], [5, 7, 9, 12]]
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (Or.inr (by decide +kernel))

theorem good99 : Good (ofMask 18 A99 s99 l99) 0 9 9 :=
  good_ofMask s99 l99 0 [1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17]
    [1, 2, 3, 4, 5, 6, 7, 8]
    [[1, 2, 3, 4, 5, 6, 7, 8], [0, 3, 4, 5, 6, 7, 8, 10], [0, 3, 4, 5, 6, 7, 8, 9],
      [0, 1, 2, 5, 6, 7, 8, 12], [0, 1, 2, 5, 6, 7, 8, 11], [0, 1, 2, 3, 4, 7, 8, 15],
      [0, 1, 2, 3, 4, 7, 8, 13], [0, 1, 2, 3, 4, 5, 6, 17], [0, 1, 2, 3, 4, 5, 6, 16],
      [2, 3, 4, 5, 6, 7, 8, 10], [1, 3, 4, 5, 6, 7, 8, 9], [1, 2, 4, 5, 6, 7, 8, 12],
      [1, 2, 3, 5, 6, 7, 8, 11], [1, 2, 3, 7, 11, 14, 15, 16], [1, 3, 4, 7, 9, 13, 15, 16],
      [1, 2, 3, 4, 5, 7, 8, 13], [1, 2, 3, 4, 5, 6, 8, 17], [1, 2, 3, 4, 5, 6, 7, 16]]
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (Or.inr (by decide +kernel))

end explicit

/-! ### The main theorem -/

/-- There is a good graph with parameters `k` and `Δ`. -/
def HasGood (k Δ : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (v : V), Good G v k Δ

lemma HasGood.step {k Δ : ℕ} (h : HasGood k Δ) : HasGood (k + 2) (Δ + 2) := by
  obtain ⟨V, _, G, v, h⟩ := h
  exact ⟨V ⊕ Fin 4, inferInstance, attach G v, .inl v, h.attach⟩

lemma HasGood.steps {k Δ : ℕ} (h : HasGood k Δ) (j : ℕ) : HasGood (k + 2 * j) (Δ + 2 * j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.step

/-- Existence for odd `k`. -/
lemma hasGood_odd {k Δ : ℕ} (hk : Odd k) (h3 : 3 ≤ k) (hle : k ≤ Δ + 1)
    (hn3 : ¬ (k = 3 ∧ (Δ = 3 ∨ Δ = 5 ∨ Δ = 7))) (hn5 : ¬ (k = 5 ∧ Δ = 5))
    (hn7 : ¬ (k = 7 ∧ Δ = 7)) : HasGood k Δ := by
  obtain ⟨i, hi⟩ := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = 3 + 2 * j := ⟨i - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 2 * j := ⟨Δ - 2 * j, by omega⟩
  by_cases hd : Even d ∨ 9 ≤ d
  · obtain ⟨N, _, H, side, rfl, h⟩ := hasCore3 (Δ := d) (by omega) hd
    exact HasGood.steps ⟨_, inferInstance, _, _, h.good⟩ j
  · push Not at hd
    obtain ⟨hodd, hd9⟩ := hd
    obtain ⟨c, hc⟩ := hodd
    have hd357 : d = 3 ∨ d = 5 ∨ d = 7 := by omega
    rcases hd357 with rfl | rfl | rfl
    · have := HasGood.steps ⟨_, inferInstance, _, _, good99⟩ (j - 3)
      rwa [show 9 + 2 * (j - 3) = 3 + 2 * j by omega] at this
    · have := HasGood.steps ⟨_, inferInstance, _, _, good57⟩ (j - 1)
      rwa [show 5 + 2 * (j - 1) = 3 + 2 * j by omega,
        show 7 + 2 * (j - 1) = 5 + 2 * j by omega] at this
    · have := HasGood.steps ⟨_, inferInstance, _, _, good59⟩ (j - 1)
      rwa [show 5 + 2 * (j - 1) = 3 + 2 * j by omega,
        show 9 + 2 * (j - 1) = 7 + 2 * j by omega] at this

lemma realizable_of_crit {k Δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} (h : Crit G k)
    (v : V) (hdeg : ∃ N : Finset V, N.card = Δ ∧ ∀ y, y ∈ N ↔ G.Adj v y)
    (hc : Fintype.card V = Δ + k) : Realizable k Δ := by
  classical
  let e : Fin (Δ + k) ≃ V := (Fintype.equivFinOfCardEq hc).symm
  have : Nonempty (Fin (Δ + k)) := ⟨e.symm v⟩
  have h' := h.comap e
  obtain ⟨h1, h2⟩ := h'.to_critical
  refine ⟨G.comap e, h1, h2, ?_, ?_⟩
  · apply le_antisymm
    · apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have key := h'.card_nbr_le x _ (fun y => SimpleGraph.mem_neighborFinset _ _ _)
      rw [Fintype.card_fin] at key
      exact Nat.le_of_add_le_add_right key
    · refine le_trans ?_ ((G.comap e).degree_le_maxDegree (e.symm v))
      obtain ⟨N, hN, hNm⟩ := hdeg
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine le_trans (le_of_eq (hN.symm.trans (card_map e.symm.toEmbedding).symm))
        (card_le_card ?_)
      intro y hy
      rw [mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa using (hNm z).1 hz
  · apply SimpleGraph.le_minDegree_of_forall_le_degree
    intro x
    obtain ⟨a, b, hab, ha, hb⟩ := h'.mind x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair hab]
    apply card_le_card
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa

/-- **The existence problem for `k`-`γₜ`-critical graphs of order `Δ + k`.**  There is a
`k`-`γₜ`-critical graph `G` of order `Δ(G) + k` with `Δ(G) = Δ` and `δ(G) ≥ 2` if and only if either
`k = 4`, `Δ ≥ 2` and `Δ ∉ {3, 5, 7}`, or `k ≥ 3` is odd, `Δ ≥ k - 1` and `(k, Δ)` is none of
`(3,3), (3,5), (3,7), (5,5), (7,7)`. -/
theorem existence_problem (k Δ : ℕ) : Realizable k Δ ↔
    (k = 4 ∧ 2 ≤ Δ ∧ Δ ≠ 3 ∧ Δ ≠ 5 ∧ Δ ≠ 7) ∨
    (Odd k ∧ 3 ≤ k ∧ k ≤ Δ + 1 ∧ ¬ (k = 3 ∧ (Δ = 3 ∨ Δ = 5 ∨ Δ = 7)) ∧
      ¬ (k = 5 ∧ Δ = 5) ∧ ¬ (k = 7 ∧ Δ = 7)) := by
  classical
  constructor
  · rintro ⟨G, hG, hk, hmax, hmin⟩
    have hne : Nonempty (Fin (Δ + k)) := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      rw [SimpleGraph.minDegree_of_subsingleton] at hmin
      omega
    have hd : ∀ x, ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
      intro x
      have h2 := hmin.trans (G.minDegree_le_degree x)
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h2
      exact ⟨a, b, hab, by simpa using ha, by simpa using hb⟩
    have hC := Crit.of_critical hG hk hd
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hN : (G.neighborFinset v).card = Δ := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← hv, hmax]
    have := hC.admissible v (G.neighborFinset v) (by simp) (by rw [hN, Fintype.card_fin])
    rw [hN] at this
    exact this
  · rintro (⟨rfl, h2, h3, h5, h7⟩ | ⟨hk, h3, hle, hn3, hn5, hn7⟩)
    · have : Even Δ ∨ 9 ≤ Δ := by
        rcases Nat.even_or_odd' Δ with ⟨c, hc | hc⟩
        · exact Or.inl ⟨c, by omega⟩
        · exact Or.inr (by omega)
      obtain ⟨N, _, H, side, rfl, h⟩ := hasCore4 h2 this
      refine realizable_of_crit h.crit (.inl ()) ⟨univ.image fun x => .inr (.inr x), ?_, ?_⟩ ?_
      · rw [card_image_of_injective, card_univ]
        intro a b hab
        simpa using hab
      · rintro (y | (_ | y) | y)
        · simp [G4]
        · simp [G4]
        · simp [G4]
        · simp [G4]
      · simp; omega
    · obtain ⟨V, _, G, v, h⟩ := hasGood_odd hk h3 hle hn3 hn5 hn7
      exact realizable_of_crit h.crit v h.deg h.card

/-- The two cases that the literature leaves open, `(k, Δ) = (5, 9)` and `(7, 11)`, are both
realizable. -/
theorem last_open_cases : Realizable 5 9 ∧ Realizable 7 11 := by
  constructor
  · rw [existence_problem]; right; decide
  · rw [existence_problem]; right; decide

/-- The complete answer for `k = 5`. -/
theorem five (Δ : ℕ) : Realizable 5 Δ ↔ 4 ≤ Δ ∧ Δ ≠ 5 := by
  rw [existence_problem]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, h, -, h5, -⟩)
    · omega
    · exact ⟨by omega, fun e => h5 ⟨rfl, e⟩⟩
  · rintro ⟨h4, h5⟩
    exact Or.inr ⟨by decide, by omega, by omega, by omega, by omega, by omega⟩

/-- The complete answer for `k = 7`. -/
theorem seven (Δ : ℕ) : Realizable 7 Δ ↔ 6 ≤ Δ ∧ Δ ≠ 7 := by
  rw [existence_problem]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, h, -, -, h7⟩)
    · omega
    · exact ⟨by omega, fun e => h7 ⟨rfl, e⟩⟩
  · rintro ⟨h6, h7⟩
    exact Or.inr ⟨by decide, by omega, by omega, by omega, by omega, by omega⟩

/-! ### The hypothesis `δ ≥ 2` cannot be dropped -/

/-- The corona of the complete graph `K_k`: every vertex `(i, false)` gets a leaf `(i, true)`. -/
def corona (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj x y := (x.2 = false ∧ y.2 = false ∧ x.1 ≠ y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨by
    rintro x y (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨-, -, h⟩ | ⟨-, h⟩) <;> exact h rfl⟩

/-- For every `k ≥ 3`, even or odd, the corona of `K_k` is a `k`-`γₜ`-critical graph of order
`Δ + k` with `Δ = k`. It has leaves, so it is not covered by `existence_problem`; without the
hypothesis `δ ≥ 2` the parity restriction on `k` is false. -/
theorem corona_critical {k : ℕ} (hk : 3 ≤ k) :
    IsCritical (corona k) ∧ gammaT (corona k) = k ∧ Fintype.card (Fin k × Bool) = k + k ∧
      (∀ x, ∃ N : Finset (Fin k × Bool), N.card ≤ k ∧ ∀ y, y ∈ N ↔ (corona k).Adj x y) ∧
      (∃ x, ∃ N : Finset (Fin k × Bool), N.card = k ∧ ∀ y, y ∈ N ↔ (corona k).Adj x y) := by
  classical
  have other : ∀ i j : Fin k, ∃ l : Fin k, l ≠ i ∧ l ≠ j := by
    intro i j
    by_contra hcon
    push Not at hcon
    have : (univ : Finset (Fin k)) ⊆ {i, j} := by
      intro l _
      by_cases h : l = i
      · simp [h]
      · simp [hcon l h]
    have := card_le_card this
    rw [card_univ, Fintype.card_fin] at this
    have := card_le_two (a := i) (b := j)
    omega
  have hk' : gammaT (corona k) = k := by
    apply le_antisymm
    · have hT : IsTDS (corona k) (univ.image fun i : Fin k => (i, false)) := by
        rintro ⟨i, _ | _⟩
        · obtain ⟨l, hl, -⟩ := other i i
          exact ⟨(l, false), by simp, Or.inl ⟨rfl, rfl, hl.symm⟩⟩
        · exact ⟨(i, false), by simp, Or.inr ⟨rfl, by simp⟩⟩
      refine (gammaT_le hT).trans ?_
      have : (univ.image fun i : Fin k => (i, false)).card ≤ k := by
        refine card_image_le.trans ?_
        simp
      exact_mod_cast this
    · refine le_gammaT fun S hS => ?_
      have : (univ.image fun i : Fin k => (i, false)) ⊆ S := by
        intro z hz
        rw [mem_image] at hz
        obtain ⟨i, -, rfl⟩ := hz
        obtain ⟨⟨j, b⟩, hu, hadj⟩ := hS (i, true)
        rcases hadj with ⟨h, -, -⟩ | ⟨h1, h2⟩
        · exact absurd h (by simp)
        · have hj : i = j := h1
          have hb : b = false := eq_not (b := true) h2
          rw [hj, ← hb]; exact hu
      have h1 := card_le_card this
      rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ,
        Fintype.card_fin] at h1
      exact_mod_cast h1
  refine ⟨⟨?_, ?_⟩, hk', by simp; omega, ?_, ?_⟩
  · rintro ⟨i, b⟩
    exact ⟨(i, !b), Or.inr ⟨rfl, by simp⟩⟩
  · rintro ⟨i, _ | _⟩ hv
    · exfalso
      refine hv ⟨(i, true), Or.inr ⟨rfl, by simp⟩, ?_⟩
      rintro ⟨j, b⟩ (⟨h, -, -⟩ | ⟨h1, h2⟩)
      · exact absurd h (by simp)
      · have hb : b = false := eq_not (b := true) h2
        have hj : i = j := h1
        rw [hb, hj]
    · rw [hk']
      have hT : IsTDS (del (corona k) (i, true))
          ((univ.filter fun j : Fin k => j ≠ i).image fun j => (⟨(j, false), by simp⟩ :
            {w : Fin k × Bool // w ≠ (i, true)})) := by
        rintro ⟨⟨j, _ | _⟩, hj⟩
        · obtain ⟨l, hl1, hl2⟩ := other i j
          refine ⟨⟨(l, false), by simp⟩, ?_, Or.inl ⟨rfl, rfl, hl2.symm⟩⟩
          rw [mem_image]
          exact ⟨l, by simp [hl1], rfl⟩
        · refine ⟨⟨(j, false), by simp⟩, ?_, Or.inr ⟨rfl, by simp⟩⟩
          rw [mem_image]
          refine ⟨j, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          rintro rfl
          exact hj rfl
      refine lt_of_le_of_lt (gammaT_le hT) ?_
      have h1 : (univ.filter fun j : Fin k => j ≠ i).card < k := by
        have : (univ.filter fun j : Fin k => j ≠ i) = univ.erase i := by
          ext j; simp
        rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      have h2 := lt_of_le_of_lt (card_image_le (s := univ.filter fun j : Fin k => j ≠ i)
        (f := fun j => (⟨(j, false), by simp⟩ : {w : Fin k × Bool // w ≠ (i, true)}))) h1
      exact_mod_cast h2
  · rintro ⟨i, b⟩
    refine ⟨univ.filter fun y => (corona k).Adj (i, b) y, ?_, fun y => by simp⟩
    have hsub : (univ.filter fun y => (corona k).Adj (i, b) y) ⊆
        univ.image fun j : Fin k => if j = i then (i, !b) else (j, false) := by
      rintro ⟨j, c⟩ hy
      rw [mem_filter] at hy
      rw [mem_image]
      rcases hy.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · have h3' : j ≠ i := Ne.symm h3
        have h2' : c = false := h2
        exact ⟨j, mem_univ _, by simp [h3', h2']⟩
      · have h1' : i = j := h1
        have h2' : c = !b := eq_not h2
        exact ⟨i, mem_univ _, by simp [h1', h2']⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp
  · have h0 : 0 < k := by omega
    refine ⟨(⟨0, h0⟩, false), univ.image fun j : Fin k =>
      if j = ⟨0, h0⟩ then ((⟨0, h0⟩ : Fin k), true) else (j, false), ?_, ?_⟩
    · rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b hab
      by_cases ha : a = ⟨0, h0⟩ <;> by_cases hb : b = ⟨0, h0⟩ <;> simp_all
    · rintro ⟨j, c⟩
      rw [mem_image]
      constructor
      · rintro ⟨l, -, hl⟩
        by_cases h : l = ⟨0, h0⟩
        · rw [ite_eq_left h] at hl
          rw [← hl]
          exact Or.inr ⟨rfl, by simp⟩
        · rw [ite_eq_right h] at hl
          rw [← hl]
          exact Or.inl ⟨rfl, rfl, Ne.symm h⟩
      · rintro (⟨-, h2, h3⟩ | ⟨h1, h2⟩)
        · have h2' : c = false := h2
          have h3' : j ≠ ⟨0, h0⟩ := Ne.symm h3
          exact ⟨j, mem_univ _, by simp [h2', h3']⟩
        · have h1' : (⟨0, h0⟩ : Fin k) = j := h1
          have h2' : c = !false := eq_not h2
          exact ⟨j, mem_univ _, by simp [h2', ← h1']⟩

end TDC
