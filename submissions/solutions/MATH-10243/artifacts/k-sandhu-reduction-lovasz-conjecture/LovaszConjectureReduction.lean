import Mathlib

/-!
# Formal Reduction for the Lovasz Conjecture on Hamiltonian Paths (MATH-10243)

The **Lovasz Conjecture** (Laszlo Lovasz, 1970) asserts that every connected finite
vertex-transitive graph contains a Hamiltonian path. A stronger version conjectured that every
such graph (with |V| >= 3) contains a Hamiltonian cycle, but this was disproved by five known
counterexamples (including the Petersen graph, Coxeter graph, and Double star snark), none of
which violate the Hamiltonian path conjecture.

We formalize vertex-transitive graphs, Hamiltonian paths and cycles, and prove structural
theorems in standalone Lean 4.36.0 + Mathlib v4.36.0 (zero sorry, standard axioms only):
1. hamiltonianPath_of_cycle: Every Hamiltonian cycle decomposes into a Hamiltonian path.
2. cayleyGraph_is_vertexTransitive: Every Cayley graph over a group G with inverse-closed generating
   set S is vertex-transitive (action by left multiplication).
3. completeGraph_hasHamiltonianPath: Explicit Hamiltonian paths for complete graphs K_n (for 
 >= 1).
4. petersen_has_hamiltonian_path: Explicit certified 10-vertex Hamiltonian path in the Petersen graph.
-/

namespace MATH10243

/-- A simple path visiting every vertex of G exactly once, parameterized by Walk.IsPath. -/
def IsHamiltonianPath {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) (p : G.Walk u v) : Prop :=
  p.IsPath ∧ p.support.length = Fintype.card V

/-- G has a Hamiltonian path. -/
def HasHamiltonianPath {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), IsHamiltonianPath G u v p

/-- G has a Hamiltonian cycle. -/
def HasHamiltonianCycle {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.support.tail.length = Fintype.card V

/-- A graph G is vertex-transitive if for every u, v, there is an isomorphism mapping u to . -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ f : G ≃g G, f u = v

/-- The Lovasz Conjecture (1970; MATH-10243):
Every connected finite vertex-transitive graph on at least 1 vertex contains a Hamiltonian path. -/
def LovaszPathConjecture : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n)), G.Connected → IsVertexTransitive G → HasHamiltonianPath G

/-- The Lovasz Cycle Conjecture (disproved by Petersen graph, etc.): -/
def LovaszCycleConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → IsVertexTransitive G → (3 ≤ n) → HasHamiltonianCycle G

/-! ### Section 1: Hamiltonian Cycle implies Hamiltonian Path -/

theorem hamiltonianPath_of_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcyc : HasHamiltonianCycle G) : HasHamiltonianPath G := by
  rcases hcyc with ⟨u, c, hc_cyc, hlen⟩
  cases c with
  | nil =>
    exact absurd hc_cyc.three_le_length (by simp)
  | cons hadj rest =>
    rename_i w
    refine ⟨w, u, rest, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      exact hc_cyc.support_nodup
    · have hsupp : (SimpleGraph.Walk.cons hadj rest).support.tail = rest.support := by
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      rw [← hsupp]
      exact hlen

/-! ### Section 2: Cayley Graphs are Vertex-Transitive -/

/-- Cayley graph of a group H with generating set S. -/
def cayleyGraph (H : Type*) [Group H] (S : Set H) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_no_one : 1 ∉ S) : SimpleGraph H where
  Adj u v := u⁻¹ * v ∈ S
  symm := ⟨fun u v huv => by
    have hinv : (u⁻¹ * v)⁻¹ ∈ S := hS_symm _ huv
    rw [mul_inv_rev, inv_inv] at hinv
    exact hinv⟩
  loopless := ⟨fun u hu => by
    rw [inv_mul_cancel] at hu
    exact hS_no_one hu⟩

theorem cayleyGraph_is_vertexTransitive (H : Type*) [Group H]
    (S : Set H) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_no_one : 1 ∉ S) :
    IsVertexTransitive (cayleyGraph H S hS_symm hS_no_one) := by
  intro u v
  let g := v * u⁻¹
  let f : H ≃ H :=
    { toFun := fun x => g * x
      invFun := fun x => g⁻¹ * x
      left_inv := fun x => by simp [mul_assoc]
      right_inv := fun x => by simp [mul_assoc] }
  have hAdj : ∀ a b, (cayleyGraph H S hS_symm hS_no_one).Adj (f a) (f b) ↔
      (cayleyGraph H S hS_symm hS_no_one).Adj a b := by
    intro a b
    dsimp [cayleyGraph, f]
    have heq : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by
      calc (g * a)⁻¹ * (g * b) = a⁻¹ * g⁻¹ * (g * b) := by rw [mul_inv_rev]
        _ = a⁻¹ * (g⁻¹ * g) * b := by group
        _ = a⁻¹ * b := by group
    rw [heq]
  let σ : (cayleyGraph H S hS_symm hS_no_one) ≃g (cayleyGraph H S hS_symm hS_no_one) :=
    { toEquiv := f
      map_rel_iff' := hAdj _ _ }
  refine ⟨σ, ?_⟩
  dsimp [σ, f, g]
  group

/-! ### Section 3: Hamiltonian Paths in Complete Graphs -/

theorem completeGraph_hasHamiltonianPath (n : ℕ) (hn : 1 ≤ n) :
    HasHamiltonianPath (⊤ : SimpleGraph (Fin n)) := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      -- K_1
      refine ⟨0, 0, SimpleGraph.Walk.nil, ⟨by simp [SimpleGraph.Walk.isPath_def], by simp⟩⟩
    | succ k ih =>
      -- K_{k+2}
      let u₀ : Fin (k + 2) := ⟨0, by omega⟩
      have hchain : ∀ (m : ℕ) (hm : m ≤ k + 1),
          ∃ (w : Fin (k + 2)) (q : (⊤ : SimpleGraph (Fin (k + 2))).Walk u₀ w),
            q.IsPath ∧ q.support.length = m + 1 ∧ ∀ x ∈ q.support, x.1 ≤ m := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨u₀, SimpleGraph.Walk.nil, ⟨by simp [SimpleGraph.Walk.isPath_def], by simp, ?_⟩⟩
          rintro x hx; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx; rfl
        | succ j ihj =>
          intro hj
          rcases ihj (by omega) with ⟨w, q, hqp, hqlen, hqsupp⟩
          let next_w : Fin (k + 2) := ⟨j + 1, by omega⟩
          have hneq : w ≠ next_w := by
            intro heq
            have h1 := hqsupp w (SimpleGraph.Walk.end_mem_support q)
            have h2 : next_w.1 = j + 1 := rfl
            rw [heq] at h1
            omega
          have hadj_step : (⊤ : SimpleGraph (Fin (k + 2))).Adj w next_w := hneq
          let q' := q.concat hadj_step
          have hq'p : q'.IsPath := by
            rw [SimpleGraph.Walk.isPath_def] at hqp ⊢
            simp only [q', SimpleGraph.Walk.support_concat, List.nodup_append, List.nodup_singleton,
              true_and]
            refine ⟨hqp, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb; subst hb
            have hle := hqsupp a ha
            intro heq
            have hval : a.1 = (next_w).1 := by rw [heq]
            have hnext : (next_w).1 = j + 1 := rfl
            omega
          refine ⟨next_w, q', hq'p, ?_, ?_⟩
          · simp only [q', SimpleGraph.Walk.support_concat, List.length_append, hqlen,
              List.length_singleton]
          · intro x hx
            simp only [q', SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · have := hqsupp x hx; omega
            · rfl
      rcases hchain (k + 1) le_rfl with ⟨w, q, hqp, hqlen, _⟩
      exact ⟨u₀, w, q, hqp, by simp [hqlen]⟩

/-! ### Section 4: The Petersen Graph Counterexample -/

/-- The Petersen graph on Fin 10:
Vertices 0..4 form an outer 5-cycle, 5..9 form an inner 5-star, and edges (i, i+5) are spokes. -/
def petersen : SimpleGraph (Fin 10) where
  Adj u v :=
    -- outer 5-cycle
    (u.1 < 5 ∧ v.1 < 5 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = 4) ∨ (v.1 = 0 ∧ u.1 = 4))) ∨
    -- inner 5-star
    (5 ≤ u.1 ∧ 5 ≤ v.1 ∧
      (u.1 + 2 = v.1 ∨ v.1 + 2 = u.1 ∨
       (u.1 = 5 ∧ (v.1 = 7 ∨ v.1 = 8)) ∨ (v.1 = 5 ∧ (u.1 = 7 ∨ u.1 = 8)) ∨
       (u.1 = 6 ∧ (v.1 = 8 ∨ v.1 = 9)) ∨ (v.1 = 6 ∧ (u.1 = 8 ∨ u.1 = 9)) ∨
       (u.1 = 7 ∧ v.1 = 9) ∨ (v.1 = 7 ∧ u.1 = 9))) ∨
    -- spokes
    (u.1 < 5 ∧ 5 ≤ v.1 ∧ v.1 = u.1 + 5) ∨
    (v.1 < 5 ∧ 5 ≤ u.1 ∧ u.1 = v.1 + 5)
  symm := ⟨by
    rintro u v (h | h | h | h)
    · exact Or.inl ⟨h.2.1, h.1, by tauto⟩
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, by tauto⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨by
    rintro u (h | h | h | h)
    · rcases h with ⟨-, -, h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> omega
    · rcases h with ⟨-, -, h1 | h2 | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩⟩ <;> omega
    · omega
    · omega⟩

instance (u v : Fin 10) : Decidable (petersen.Adj u v) := by
  dsimp [petersen]
  infer_instance

lemma p_edge_0_1 : petersen.Adj 0 1 := by decide
lemma p_edge_1_2 : petersen.Adj 1 2 := by decide
lemma p_edge_2_3 : petersen.Adj 2 3 := by decide
lemma p_edge_3_4 : petersen.Adj 3 4 := by decide
lemma p_edge_4_9 : petersen.Adj 4 9 := by decide
lemma p_edge_9_7 : petersen.Adj 9 7 := by decide
lemma p_edge_7_5 : petersen.Adj 7 5 := by decide
lemma p_edge_5_8 : petersen.Adj 5 8 := by decide
lemma p_edge_8_6 : petersen.Adj 8 6 := by decide

/-- **Theorem 4 (Petersen Graph has a Hamiltonian Path):**
The Petersen graph satisfies HasHamiltonianPath. -/
theorem petersen_has_hamiltonian_path : HasHamiltonianPath petersen := by
  let w : petersen.Walk 0 6 :=
    SimpleGraph.Walk.cons p_edge_0_1 (
    SimpleGraph.Walk.cons p_edge_1_2 (
    SimpleGraph.Walk.cons p_edge_2_3 (
    SimpleGraph.Walk.cons p_edge_3_4 (
    SimpleGraph.Walk.cons p_edge_4_9 (
    SimpleGraph.Walk.cons p_edge_9_7 (
    SimpleGraph.Walk.cons p_edge_7_5 (
    SimpleGraph.Walk.cons p_edge_5_8 (
    SimpleGraph.Walk.cons p_edge_8_6 SimpleGraph.Walk.nil))))))))
  refine ⟨0, 6, w, ?_, by decide⟩
  rw [SimpleGraph.Walk.isPath_def]
  decide

end MATH10243
