import Mathlib

/-!
# Weak circular flow conjecture: what is settled and where the wording matters (FORM-22027)

Thomassen (doi:10.1016/j.jctb.2011.09.003) proves the weak 3-flow and the weak circular flow conjectures, so
the titled problem is closed by its own source. This file proves, for finite multigraphs, the boundary facts
that a formal restatement must respect. None of them is claimed as new.

* `even_modulus_fails`: for an even modulus no edge-connectivity whatsoever gives a modulo orientation, so the
  word "odd" cannot be dropped from the weak circular flow conjecture (noted in doi:10.1016/j.jctb.2014.01.002).
* `prescribed_needs_sum`: prescribed outdegrees modulo `k` must sum to the number of edges modulo `k`.
* `prescribed_lower_bound`: with prescribed outdegrees modulo `k`, edge-connectivity `k - 2` is not enough.
* `complete_no_modOrientation`: for every odd modulus `2p+1`, `p ≥ 1`, the complete graph on `4p` vertices is
  `(4p-1)`-edge-connected (and simple) and has no modulo `(2p+1)`-orientation, so no bound below `4p` is true.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ModOrientation

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Finite loopless multigraph; `fst`, `snd` name the two ends of an edge (a reference direction). -/
structure MGraph (V E : Type*) where
  fst : E → V
  snd : E → V
  loopless : ∀ e, fst e ≠ snd e

namespace MGraph

/-- Tail of `e` in the orientation `o` (`o e = true` keeps the reference direction). -/
def tail (G : MGraph V E) (o : E → Bool) (e : E) : V := if o e then G.fst e else G.snd e

/-- Head of `e` in the orientation `o`. -/
def head (G : MGraph V E) (o : E → Bool) (e : E) : V := if o e then G.snd e else G.fst e

def outdeg (G : MGraph V E) (o : E → Bool) (v : V) : ℕ := #{e | G.tail o e = v}

def indeg (G : MGraph V E) (o : E → Bool) (v : V) : ℕ := #{e | G.head o e = v}

/-- Edges with exactly one end in `S`. -/
def cut (G : MGraph V E) (S : Finset V) : Finset E := {e | ¬ (G.fst e ∈ S ↔ G.snd e ∈ S)}

/-- Every cut has at least `m` edges. -/
def EdgeConnected (G : MGraph V E) (m : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ → m ≤ #(G.cut S)

/-- Modulo `k`-orientation: indegree and outdegree agree modulo `k` at every vertex. -/
def HasModOrientation (G : MGraph V E) (k : ℕ) : Prop :=
  ∃ o : E → Bool, ∀ v, G.outdeg o v ≡ G.indeg o v [MOD k]

/-- Orientation with outdegrees congruent to `d` modulo `k`. -/
def Realizes (G : MGraph V E) (k : ℕ) (d : V → ℕ) : Prop :=
  ∃ o : E → Bool, ∀ v, G.outdeg o v ≡ d v [MOD k]

end MGraph

open MGraph

lemma sum_outdeg (G : MGraph V E) (o : E → Bool) : ∑ v, G.outdeg o v = Fintype.card E := by
  have := (card_eq_sum_card_fiberwise (f := G.tail o) (s := univ) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _)))
  rw [← card_univ, this]
  rfl

/-- The obvious necessary condition on prescribed outdegrees. -/
theorem prescribed_needs_sum (G : MGraph V E) (k : ℕ) (d : V → ℕ) (h : G.Realizes k d) :
    ∑ v, d v ≡ Fintype.card E [MOD k] := by
  obtain ⟨o, ho⟩ := h
  rw [← sum_outdeg G o]
  have : ∀ s : Finset V, ∑ v ∈ s, d v ≡ ∑ v ∈ s, G.outdeg o v [MOD k] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact Nat.ModEq.add (ho a).symm ih
  exact this univ

/-! ## Two vertices joined by `m` edges -/

/-- `m` parallel edges between two vertices. -/
def dipole (m : ℕ) : MGraph Bool (Fin m) := ⟨fun _ => false, fun _ => true, fun _ => by simp⟩

lemma dipole_edgeConnected (m : ℕ) : (dipole m).EdgeConnected m := by
  intro S hne hun
  have : (dipole m).cut S = univ := by
    refine eq_univ_iff_forall.mpr fun e => mem_filter.mpr ⟨mem_univ _, fun hiff => hun ?_⟩
    have hiff' : false ∈ S ↔ true ∈ S := hiff
    obtain ⟨b, hb⟩ := hne
    refine eq_univ_iff_forall.mpr fun c => ?_
    cases b <;> cases c <;> tauto
  rw [this]; simp

lemma dipole_out_add_in (m : ℕ) (o : Fin m → Bool) :
    (dipole m).outdeg o false + (dipole m).indeg o false = m := by
  have h1 : ({e | (dipole m).tail o e = false} : Finset (Fin m)) = univ.filter (fun e => o e = true) := by
    ext e; cases h : o e <;> simp [MGraph.tail, dipole, h]
  have h2 : ({e | (dipole m).head o e = false} : Finset (Fin m)) = univ.filter (fun e => ¬ o e = true) := by
    ext e; cases h : o e <;> simp [MGraph.head, dipole, h]
  unfold MGraph.outdeg MGraph.indeg
  rw [h1, h2, card_filter_add_card_filter_not]
  simp

/-- **Even modulus**: for every positive even `k` and every `m` there is an `m`-edge-connected multigraph with no
modulo `k`-orientation. -/
theorem even_modulus_fails (k : ℕ) (hk : Even k) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ (dipole n).EdgeConnected n ∧ ¬ (dipole n).HasModOrientation k := by
  refine ⟨2 * m + 1, by omega, dipole_edgeConnected _, ?_⟩
  rintro ⟨o, ho⟩
  have h1 := dipole_out_add_in (2 * m + 1) o
  have h2 : (dipole (2 * m + 1)).outdeg o false ≡ (dipole (2 * m + 1)).indeg o false [MOD 2] :=
    (ho false).of_dvd hk.two_dvd
  unfold Nat.ModEq at h2
  omega

/-- **Prescribed outdegrees**: `(k-2)`-edge-connectivity is not enough, for every `k ≥ 2`, even though the sum
condition is satisfied. -/
theorem prescribed_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ d : Bool → ℕ, (dipole (k - 2)).EdgeConnected (k - 2) ∧
      (∑ v, d v ≡ Fintype.card (Fin (k - 2)) [MOD k]) ∧ ¬ (dipole (k - 2)).Realizes k d := by
  refine ⟨fun _ => k - 1, dipole_edgeConnected _, ?_, ?_⟩
  · simp only [Fintype.sum_bool, Fintype.card_fin]
    have : k - 1 + (k - 1) = (k - 2) + k := by omega
    rw [this]
    simp [Nat.ModEq]
  · rintro ⟨o, ho⟩
    have h1 := dipole_out_add_in (k - 2) o
    have h2 := ho false
    have h2' : (dipole (k - 2)).outdeg o false % k = (k - 1) % k := h2
    have a1 : (dipole (k - 2)).outdeg o false % k = (dipole (k - 2)).outdeg o false :=
      Nat.mod_eq_of_lt (by omega)
    have a2 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [a1, a2] at h2'
    omega

/-! ## Complete graphs -/

/-- Edges of the complete graph on `Fin n`. -/
abbrev KEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The complete graph on `n` vertices. -/
def complete (n : ℕ) : MGraph (Fin n) (KEdge n) := ⟨fun e => e.1.1, fun e => e.1.2, fun e => e.2.ne⟩

/-- Edges with both ends in `B`. -/
def inner {n : ℕ} (B : Finset (Fin n)) : Finset (KEdge n) := {e | e.1.1 ∈ B ∧ e.1.2 ∈ B}

lemma card_cut_complete {n : ℕ} (S : Finset (Fin n)) : #S * #Sᶜ ≤ #((complete n).cut S) := by
  rw [← card_product]
  apply card_le_card_of_surjOn (fun e : KEdge n => if e.1.1 ∈ S then (e.1.1, e.1.2) else (e.1.2, e.1.1))
  rintro ⟨a, b⟩ hab
  simp only [coe_product, Set.mem_prod, mem_coe, mem_compl] at hab
  obtain ⟨ha, hb⟩ := hab
  have hne : a ≠ b := fun h => hb (h ▸ ha)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨(a, b), h⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun hiff => hb (hiff.mp ha)⟩), ?_⟩
    simp [ha]
  · refine ⟨⟨(b, a), h⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun hiff => hb (hiff.mpr ha)⟩), ?_⟩
    simp [hb]

/-- The complete graph on `n` vertices is `(n-1)`-edge-connected. -/
lemma complete_edgeConnected (n : ℕ) : (complete n).EdgeConnected (n - 1) := by
  intro S hne hun
  refine le_trans ?_ (card_cut_complete S)
  have h1 : 1 ≤ #S := hne.card_pos
  have h2 : 1 ≤ #Sᶜ := by
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    intro h
    exact hun ((compl_eq_empty_iff S).mp h)
  have h3 : #S + #Sᶜ = n := by rw [card_add_card_compl]; simp
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h2
  rw [ha, hb] at h3 ⊢
  have : n - 1 = 1 + a + b := by omega
  rw [this]
  nlinarith [Nat.zero_le (a * b)]

lemma two_mul_inner {n : ℕ} (B : Finset (Fin n)) : #B * #B - #B ≤ 2 * #(inner B) := by
  rw [← offDiag_card]
  have : #(inner B ×ˢ (univ : Finset Bool)) = 2 * #(inner B) := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [← this]
  apply card_le_card_of_surjOn (fun q : KEdge n × Bool => if q.2 then (q.1.1.1, q.1.1.2) else (q.1.1.2, q.1.1.1))
  rintro ⟨a, b⟩ hab
  simp only [coe_offDiag, Set.mem_offDiag, mem_coe] at hab
  obtain ⟨ha, hb, hne⟩ := hab
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(⟨(a, b), h⟩, true), by simp [inner, ha, hb], by simp⟩
  · exact ⟨(⟨(b, a), h⟩, false), by simp [inner, ha, hb], by simp⟩

lemma out_add_in {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (o : E → Bool) (v : V) :
    G.outdeg o v + G.indeg o v = #{e | G.fst e = v ∨ G.snd e = v} := by
  have ht : ∀ e, o e = true → G.tail o e = G.fst e := fun e h => ite_eq_left h
  have hh : ∀ e, o e = true → G.head o e = G.snd e := fun e h => ite_eq_left h
  have ht' : ∀ e, o e = false → G.tail o e = G.snd e := fun e h => ite_eq_right (by rw [h]; decide)
  have hh' : ∀ e, o e = false → G.head o e = G.fst e := fun e h => ite_eq_right (by rw [h]; decide)
  unfold MGraph.outdeg MGraph.indeg
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases h : o e
    · rw [ht' e h, hh' e h]; tauto
    · rw [ht e h, hh e h]
  · rw [disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    cases h : o e
    · rw [ht' e h] at h1; rw [hh' e h] at h2; exact G.loopless e (h2.trans h1.symm)
    · rw [ht e h] at h1; rw [hh e h] at h2; exact G.loopless e (h1.trans h2.symm)

lemma complete_degree {n : ℕ} (v : Fin n) :
    #{e : KEdge n | (complete n).fst e = v ∨ (complete n).snd e = v} = n - 1 := by
  have : #((univ : Finset (Fin n)).erase v) = n - 1 := by rw [card_erase_of_mem (mem_univ v)]; simp
  rw [← this]
  refine card_bij (fun e _ => if e.1.1 = v then e.1.2 else e.1.1) ?_ ?_ ?_
  · intro e _
    have := e.2
    simp only [mem_erase, mem_univ, and_true]
    split_ifs with h
    · intro h'; rw [h, h'] at this; exact lt_irrefl _ this
    · exact h
  · rintro ⟨⟨a, b⟩, hab⟩ he ⟨⟨c, d⟩, hcd⟩ hf heq
    have he' : a = v ∨ b = v := (mem_filter.mp he).2
    have hf' : c = v ∨ d = v := (mem_filter.mp hf).2
    have hab' : a < b := hab
    have hcd' : c < d := hcd
    have heq' : (if a = v then b else a) = (if c = v then d else c) := heq
    have hgoal : a = c ∧ b = d := by
      split_ifs at heq' with h1 h2 h2
      · exact ⟨h1.trans h2.symm, heq'⟩
      · have h3 : d = v := hf'.resolve_left h2
        rw [heq', h1] at hab'
        rw [h3] at hcd'
        exact absurd hab' (lt_asymm hcd')
      · have h3 : b = v := he'.resolve_left h1
        rw [h3, heq'] at hab'
        rw [h2] at hcd'
        exact absurd hab' (lt_asymm hcd')
      · exact ⟨heq', (he'.resolve_left h1).trans (hf'.resolve_left h2).symm⟩
    obtain ⟨rfl, rfl⟩ := hgoal
    rfl
  · intro w hw
    simp only [mem_erase, mem_univ, and_true] at hw
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨⟨(w, v), h⟩, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩, by simp [hw]⟩
    · exact ⟨⟨(v, w), h⟩, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, by simp⟩

lemma sum_indeg (G : MGraph V E) (o : E → Bool) : ∑ v, G.indeg o v = Fintype.card E := by
  have := (card_eq_sum_card_fiberwise (f := G.head o) (s := univ) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _)))
  rw [← card_univ, this]
  rfl

/-- The edges inside `B` are all counted by the outdegrees of `B`. -/
lemma inner_le_sum {n : ℕ} (o : KEdge n → Bool) (B : Finset (Fin n)) :
    #(inner B) ≤ ∑ v ∈ B, (complete n).outdeg o v := by
  have hmaps : ∀ e ∈ inner B, (complete n).tail o e ∈ B := by
    intro e he
    simp only [inner, mem_filter, mem_univ, true_and] at he
    simp only [MGraph.tail, complete]
    split_ifs
    · exact he.1
    · exact he.2
  rw [card_eq_sum_card_fiberwise (f := (complete n).tail o) (s := inner B) (t := B)
    (fun e he => mem_coe.mpr (hmaps e (mem_coe.mp he)))]
  apply sum_le_sum
  intro v _
  exact card_le_card (filter_subset_filter _ (subset_univ _))

/-- **Odd modulus `2p+1`**: the complete graph on `4p` vertices, a simple `(4p-1)`-edge-connected graph, has no
modulo `(2p+1)`-orientation. For `p = 1` this is `K₄`, the standard witness for the 3-flow conjecture. -/
theorem complete_no_modOrientation (p : ℕ) (hp : 1 ≤ p) :
    (complete (4 * p)).EdgeConnected (4 * p - 1) ∧ ¬ (complete (4 * p)).HasModOrientation (2 * p + 1) := by
  refine ⟨complete_edgeConnected _, ?_⟩
  rintro ⟨o, ho⟩
  set a : Fin (4 * p) → ℕ := fun v => (complete (4 * p)).outdeg o v with ha
  have hdeg : ∀ v, a v + (complete (4 * p)).indeg o v = 4 * p - 1 := fun v => by
    rw [ha]; simp only; rw [out_add_in, complete_degree]
  have hval : ∀ v, a v = p - 1 ∨ a v = 3 * p := by
    intro v
    have h1 := hdeg v
    have h2 : a v ≡ (complete (4 * p)).indeg o v [MOD (2 * p + 1)] := ho v
    have h3 : a v + a v + 3 ≡ 0 [MOD (2 * p + 1)] := by
      have e : a v + a v + 3 ≡ a v + (complete (4 * p)).indeg o v + 3 [MOD (2 * p + 1)] :=
        (Nat.ModEq.rfl.add h2).add_right 3
      rw [h1] at e
      have e2 : 4 * p - 1 + 3 = 2 * (2 * p + 1) := by omega
      rw [e2] at e
      exact e.trans (Nat.modEq_zero_iff_dvd.mpr ⟨2, by ring⟩)
    obtain ⟨j, hj⟩ := Nat.modEq_zero_iff_dvd.mp h3
    have hj5 : j < 5 := by
      by_contra hcon
      push Not at hcon
      have : (2 * p + 1) * 5 ≤ (2 * p + 1) * j := Nat.mul_le_mul_left _ hcon
      omega
    interval_cases j <;> omega
  have hsum : ∑ v, a v = 2 * p * (4 * p - 1) := by
    have h1 : ∑ v, a v = Fintype.card (KEdge (4 * p)) := sum_outdeg _ o
    have h2 : ∑ v, (complete (4 * p)).indeg o v = Fintype.card (KEdge (4 * p)) := sum_indeg _ o
    have h3 : ∑ v, (a v + (complete (4 * p)).indeg o v) = 4 * p * (4 * p - 1) := by
      rw [sum_congr rfl (fun v _ => hdeg v)]; simp
    rw [sum_add_distrib, h1, h2] at h3
    rw [h1]
    have : 4 * p * (4 * p - 1) = 2 * (2 * p * (4 * p - 1)) := by ring
    omega
  set B : Finset (Fin (4 * p)) := {v | a v = p - 1} with hB
  have hsB : ∑ v ∈ B, a v = #B * (p - 1) := by
    rw [sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul]
  have hsA : ∑ v ∈ Bᶜ, a v = #Bᶜ * (3 * p) := by
    have : ∀ v ∈ Bᶜ, a v = 3 * p := by
      intro v hv
      rcases hval v with h | h
      · exact absurd (mem_filter.mpr ⟨mem_univ v, h⟩) (mem_compl.mp hv)
      · exact h
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  have hc : #B + #Bᶜ = 4 * p := by rw [card_add_card_compl]; simp
  have htot : #B * (p - 1) + #Bᶜ * (3 * p) = 2 * p * (4 * p - 1) := by
    rw [← hsB, ← hsA, sum_add_sum_compl, hsum]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  have e1 : 1 + q - 1 = q := by omega
  have e2 : 4 * (1 + q) - 1 = 4 * q + 3 := by omega
  rw [e1, e2] at htot
  have hb : #B = 2 * (1 + q) := by
    have hc' : #Bᶜ = 4 * (1 + q) - #B := by omega
    have hle : #B ≤ 4 * (1 + q) := by omega
    zify [hle] at *
    rw [hc'] at htot
    have : ((2 : ℤ) * q + 3) * (#B : ℤ) = (2 * q + 3) * (2 * (1 + q)) := by nlinarith
    exact mul_left_cancel₀ (by positivity) this
  have hin := inner_le_sum o B
  have h2 := two_mul_inner B
  have hsB' : ∑ v ∈ B, (complete (4 * (1 + q))).outdeg o v = #B * q := by
    have := hsB; rw [e1] at this; exact this
  rw [hsB', hb] at hin
  rw [hb] at h2
  have e3 : 2 * (1 + q) * (2 * (1 + q)) - 2 * (1 + q) = 4 * q ^ 2 + 6 * q + 2 := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e3] at h2
  nlinarith

end ModOrientation
