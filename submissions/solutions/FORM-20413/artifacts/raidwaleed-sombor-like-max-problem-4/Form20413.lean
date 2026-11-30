import Mathlib

/-!
# FORM-20413: maximum of `SO3` and `SO4` over graphs of order `n` (Ali et al., Proposition 4)

Source: A. Ali, I. Z. Milovanovic, A. M. Albalahi, A. M. Alanazi, A. E. Hamza, "Solutions to Some Open
Problems About Four Sombor-Index-Like Graph Invariants", MATCH Commun. Math. Comput. Chem. 90 (2023) 505-512,
Proposition 4 (solution of Problem 4 of Tang-Li-Deng).  PARTIAL: only Problem 4 is formalized.
-/

open Finset

namespace Form20413

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(a² + b²) / (a + b)`, the edge weight of `SO3`, `SO4`. -/
noncomputable def term (a b : ℕ) : ℝ := ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / ((a : ℝ) + b)

/-- `Σ_{uv ∈ E} f (d_u, d_v)` for symmetric `f`, written as half of the sum over ordered adjacent pairs. -/
noncomputable def edgeSum (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → ℕ → ℝ) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, if G.Adj u v then f (G.degree u) (G.degree v) else 0

/-- `SO3 (G) = √2 π Σ_{vw ∈ E} (d_v² + d_w²)/(d_v + d_w)`. -/
noncomputable def SO3 (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt 2 * Real.pi * edgeSum G term

/-- `SO4 (G) = (π/2) Σ_{vw ∈ E} ((d_v² + d_w²)/(d_v + d_w))²`. -/
noncomputable def SO4 (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Real.pi / 2 * edgeSum G (fun a b => term a b ^ 2)

lemma term_le {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ n) (hb' : b ≤ n) :
    term a b ≤ n := by
  unfold term
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have han : (a : ℝ) ≤ n := by exact_mod_cast ha'
  have hbn : (b : ℝ) ≤ n := by exact_mod_cast hb'
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma term_eq {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ n) (hb' : b ≤ n)
    (h : term a b = n) : a = n ∧ b = n := by
  unfold term at h
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have han : (a : ℝ) ≤ n := by exact_mod_cast ha'
  have hbn : (b : ℝ) ≤ n := by exact_mod_cast hb'
  rw [div_eq_iff (by linarith)] at h
  have h1 : ((a : ℝ) - n) * a + ((b : ℝ) - n) * b = 0 := by nlinarith
  have h2 : ((a : ℝ) - n) * a ≤ 0 := by nlinarith
  have h3 : ((b : ℝ) - n) * b ≤ 0 := by nlinarith
  have h4 : ((a : ℝ) - n) * a = 0 := by linarith
  have h5 : ((b : ℝ) - n) * b = 0 := by linarith
  have h6 : (a : ℝ) = n := by
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · linarith
  have h7 : (b : ℝ) = n := by
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linarith
  exact ⟨by exact_mod_cast h6, by exact_mod_cast h7⟩

lemma sum_adj_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (∑ v, if G.Adj u v then (1 : ℝ) else 0) = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u ≤ Fintype.card V - 1 := by
  have := G.degree_lt_card_verts u
  omega

lemma degree_eq_top (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ u, G.degree u = Fintype.card V - 1) : G = ⊤ := by
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · intro hadj
    exact hadj.ne
  · intro hne
    by_contra hnot
    have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, (G.ne_of_adj hw).symm⟩
      rintro rfl
      exact hnot hw
    have hcard := Finset.card_le_card hsub
    have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ v⟩
    have c1 : ((Finset.univ.erase u).erase v).card = Fintype.card V - 1 - 1 := by
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    rw [SimpleGraph.card_neighborFinset_eq_degree, h u, c1] at hcard
    have : 0 < Fintype.card V - 1 := by
      have h2 : 2 ≤ Fintype.card V := by
        have := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
        rw [Finset.card_pair hne, Finset.card_univ] at this
        exact this
      omega
    omega

/-- Generic bound: if every edge term is at most `c` (and `= c` only when both degrees are `n - 1`),
the edge sum is at most `c n (n-1) / 2`, with equality only for the complete graph. -/
lemma edgeSum_bound (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hle : ∀ a b, 1 ≤ a → 1 ≤ b → a ≤ Fintype.card V - 1 → b ≤ Fintype.card V - 1 → f a b ≤ c)
    (heq : ∀ a b, 1 ≤ a → 1 ≤ b → a ≤ Fintype.card V - 1 → b ≤ Fintype.card V - 1 → f a b = c →
      a = Fintype.card V - 1 ∧ b = Fintype.card V - 1) :
    edgeSum G f ≤ c * Fintype.card V * (Fintype.card V - 1 : ℕ) / 2 ∧
      (edgeSum G f = c * Fintype.card V * (Fintype.card V - 1 : ℕ) / 2 → G = ⊤) := by
  set n := Fintype.card V with hn
  have hpos : ∀ u v, G.Adj u v → 1 ≤ G.degree u := by
    intro u v h
    exact (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
  -- ordered sum ≤ c * Σ deg ≤ c * n * (n-1)
  have h1 : (∑ u, ∑ v, if G.Adj u v then f (G.degree u) (G.degree v) else 0)
      ≤ ∑ u, ∑ v, if G.Adj u v then c else 0 := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h
    · exact hle _ _ (hpos u v h) (hpos v u h.symm) (degree_le G u) (degree_le G v)
    · exact le_refl 0
  have h2 : (∑ u, ∑ v, if G.Adj u v then c else 0) = c * ∑ u, (G.degree u : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← sum_adj_eq_degree G u, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  have h3 : ∑ u, (G.degree u : ℝ) ≤ n * (n - 1 : ℕ) := by
    have : ∀ u ∈ (Finset.univ : Finset V), (G.degree u : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      intro u _
      exact_mod_cast degree_le G u
    have := Finset.sum_le_sum this
    simpa [Finset.sum_const, Finset.card_univ] using this
  unfold edgeSum
  constructor
  · nlinarith
  · intro hE
    have hS : (∑ u, ∑ v, if G.Adj u v then f (G.degree u) (G.degree v) else 0)
        = c * n * (n - 1 : ℕ) := by linarith
    by_cases hn1 : n ≤ 1
    · -- at most one vertex: every graph is ⊤
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hn1
      ext u v
      have : u = v := Subsingleton.elim u v
      subst this
      simp
    · have hn2 : 2 ≤ n := by omega
      have hdeg : ∑ u, (G.degree u : ℝ) = n * (n - 1 : ℕ) := by
        have h4 : c * ∑ u, (G.degree u : ℝ) ≥ c * n * (n - 1 : ℕ) := by linarith
        have h5 : c * (n * (n - 1 : ℕ)) ≥ c * n * (n - 1 : ℕ) := by linarith
        nlinarith
      apply degree_eq_top
      intro u
      by_contra hne
      have hlt : (G.degree u : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have := degree_le G u
        have : G.degree u < n - 1 := lt_of_le_of_ne this hne
        exact_mod_cast this
      have hsum_lt : ∑ w, (G.degree w : ℝ) < ∑ w : V, ((n - 1 : ℕ) : ℝ) := by
        apply Finset.sum_lt_sum
        · intro w _
          exact_mod_cast degree_le G w
        · exact ⟨u, Finset.mem_univ u, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
      linarith

/-- The complete graph attains the value: for `G = ⊤` every degree is `n - 1`. -/
lemma degree_top [DecidableRel (⊤ : SimpleGraph V).Adj] (u : V) :
    (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have : (Finset.univ.filter fun x : V => (⊤ : SimpleGraph V).Adj u x) = Finset.univ.erase u := by
    ext x
    simp [eq_comm]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

lemma edgeSum_top [DecidableRel (⊤ : SimpleGraph V).Adj] (f : ℕ → ℕ → ℝ) :
    edgeSum (⊤ : SimpleGraph V) f =
      (1 / 2) * (Fintype.card V * (Fintype.card V - 1 : ℕ) * f (Fintype.card V - 1) (Fintype.card V - 1)) := by
  unfold edgeSum
  congr 1
  have h : ∀ u v : V, (if (⊤ : SimpleGraph V).Adj u v then f ((⊤ : SimpleGraph V).degree u)
      ((⊤ : SimpleGraph V).degree v) else 0) =
      if u ≠ v then f (Fintype.card V - 1) (Fintype.card V - 1) else 0 := by
    intro u v
    simp only [SimpleGraph.top_adj, degree_top]
  simp only [h]
  have h2 : ∀ u : V, (∑ v : V, if u ≠ v then f (Fintype.card V - 1) (Fintype.card V - 1) else 0)
      = ((Fintype.card V - 1 : ℕ) : ℝ) * f (Fintype.card V - 1) (Fintype.card V - 1) := by
    intro u
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : (Finset.univ.filter fun v : V => u ≠ v) = Finset.univ.erase u := by
      ext v
      simp [eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  rw [Finset.sum_congr rfl (fun u _ => h2 u), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Proposition 4, `SO3` part: for every graph of order `n`, `SO3 ≤ π n (n-1)² / √2`, with equality iff
`G` is the complete graph. (Connectedness is not needed.) -/
theorem SO3_max (G : SimpleGraph V) [DecidableRel G.Adj] :
    SO3 G ≤ Real.pi * Fintype.card V * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 / Real.sqrt 2 ∧
      (SO3 G = Real.pi * Fintype.card V * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 2 / Real.sqrt 2 ↔
        G = ⊤) := by
  set n := Fintype.card V with hn
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi := Real.pi_pos
  by_cases hn1 : n ≤ 1
  · -- degenerate case: no edges possible
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hn1
    have htop : G = ⊤ := by
      ext u v
      have : u = v := Subsingleton.elim u v
      subst this
      simp
    have hzero : edgeSum G term = 0 := by
      unfold edgeSum
      have : ∀ u v : V, ¬ G.Adj u v := fun u v h => h.ne (Subsingleton.elim u v)
      simp [this]
    have hn0 : ((n - 1 : ℕ) : ℝ) = 0 := by
      have : n - 1 = 0 := by omega
      simp [this]
    refine ⟨?_, ?_⟩
    · unfold SO3; rw [hzero, hn0]; simp
    · constructor
      · intro _; exact htop
      · intro _; unfold SO3; rw [hzero, hn0]; simp
  · have hn2 : 1 ≤ n - 1 := by omega
    have hcpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn2
    obtain ⟨hb, he⟩ := edgeSum_bound G term ((n - 1 : ℕ) : ℝ) hcpos
      (fun a b ha hb ha' hb' => by
        have := term_le (n := n - 1) ha hb ha' hb'
        exact this)
      (fun a b ha hb ha' hb' h => term_eq (n := n - 1) ha hb ha' hb' h)
    have key : Real.pi * n * ((n - 1 : ℕ) : ℝ) ^ 2 / Real.sqrt 2
        = Real.sqrt 2 * Real.pi * (((n - 1 : ℕ) : ℝ) * n * (n - 1 : ℕ) / 2) := by
      field_simp
      nlinarith [hs2]
    unfold SO3
    rw [key]
    have hc : 0 < Real.sqrt 2 * Real.pi := mul_pos hs hpi
    refine ⟨mul_le_mul_of_nonneg_left hb hc.le, ?_⟩
    constructor
    · intro h
      apply he
      exact (mul_left_cancel₀ hc.ne' h)
    · intro h
      subst h
      have := edgeSum_top (V := V) term
      have ht : term (n - 1) (n - 1) = ((n - 1 : ℕ) : ℝ) := by
        unfold term
        rw [div_eq_iff (add_pos hcpos hcpos).ne']
        ring
      rw [this, ht]
      congr 1
      ring

/-- Proposition 4, `SO4` part: `SO4 ≤ π n (n-1)³ / 4`, with equality iff `G` is complete. -/
theorem SO4_max (G : SimpleGraph V) [DecidableRel G.Adj] :
    SO4 G ≤ Real.pi * Fintype.card V * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 3 / 4 ∧
      (SO4 G = Real.pi * Fintype.card V * ((Fintype.card V - 1 : ℕ) : ℝ) ^ 3 / 4 ↔ G = ⊤) := by
  set n := Fintype.card V with hn
  have hpi := Real.pi_pos
  by_cases hn1 : n ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hn1
    have htop : G = ⊤ := by
      ext u v
      have : u = v := Subsingleton.elim u v
      subst this
      simp
    have hzero : edgeSum G (fun a b => term a b ^ 2) = 0 := by
      unfold edgeSum
      have : ∀ u v : V, ¬ G.Adj u v := fun u v h => h.ne (Subsingleton.elim u v)
      simp [this]
    have hn0 : ((n - 1 : ℕ) : ℝ) = 0 := by
      have : n - 1 = 0 := by omega
      simp [this]
    refine ⟨?_, ?_⟩
    · unfold SO4; rw [hzero, hn0]; simp
    · constructor
      · intro _; exact htop
      · intro _; unfold SO4; rw [hzero, hn0]; simp
  · have hn2 : 1 ≤ n - 1 := by omega
    have hc1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn2
    have hcpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) ^ 2 := by positivity
    obtain ⟨hb, he⟩ := edgeSum_bound G (fun a b => term a b ^ 2) (((n - 1 : ℕ) : ℝ) ^ 2) hcpos
      (fun a b ha hb ha' hb' => by
        have h0 : 0 ≤ term a b := by
          unfold term
          positivity
        have := term_le (n := n - 1) ha hb ha' hb'
        nlinarith)
      (fun a b ha hb ha' hb' h => by
        have h0 : 0 ≤ term a b := by
          unfold term
          positivity
        have hc0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by positivity
        have : term a b = ((n - 1 : ℕ) : ℝ) := by
          have := (sq_eq_sq₀ h0 hc0).1 h
          exact this
        exact term_eq (n := n - 1) ha hb ha' hb' this)
    have key : Real.pi * n * ((n - 1 : ℕ) : ℝ) ^ 3 / 4
        = Real.pi / 2 * (((n - 1 : ℕ) : ℝ) ^ 2 * n * (n - 1 : ℕ) / 2) := by
      ring
    unfold SO4
    rw [key]
    have hc : 0 < Real.pi / 2 := by positivity
    refine ⟨mul_le_mul_of_nonneg_left hb hc.le, ?_⟩
    constructor
    · intro h
      apply he
      exact (mul_left_cancel₀ hc.ne' h)
    · intro h
      subst h
      have := edgeSum_top (V := V) (fun a b => term a b ^ 2)
      have ht : term (n - 1) (n - 1) = ((n - 1 : ℕ) : ℝ) := by
        unfold term
        rw [div_eq_iff (add_pos hc1 hc1).ne']
        ring
      rw [this, ht]
      congr 1
      ring

/-! ### Checked instance: the complete graph on three vertices attains the bounds -/

example : SO3 (⊤ : SimpleGraph (Fin 3)) = Real.pi * 3 * 2 ^ 2 / Real.sqrt 2 := by
  have := (SO3_max (⊤ : SimpleGraph (Fin 3))).2.2 rfl
  simpa using this

end Form20413
