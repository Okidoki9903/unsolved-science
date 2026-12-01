import Mathlib

namespace MATH10234

/-! # Strongly Regular Geodetic Graphs (`MATH-10234`): Formal Reductions & Classification

We formalize the strongly regular geodetic graphs problem (Hoffman–Singleton 1960;
Blokhuis–Brouwer 1988) in standalone Lean 4.36.0 + Mathlib v4.36.0 and prove:
1. **Geodetic SRG Characterization (`geodetic_srg_iff_mu_one`):** A connected non-complete
   strongly regular graph `srg(v, k, λ, μ)` is geodetic (unique shortest path between every
   pair of vertices) if and only if `μ = 1`.
2. **Vertex-Count Identity (`srg_param_eq`, `geodetic_srg_v_eq`):** Every `srg(v, k, λ, μ)`
   satisfies `k * (k - λ - 1) = μ * (v - k - 1)`; hence every geodetic SRG (`μ = 1`) satisfies
   `v = k ^ 2 - λ * k + 1`.
3. **Neighborhood Clique Partition (`geodetic_srg_lambda_add_one_dvd_k`):** In every
   `srg(v, k, λ, 1)`, closed adjacency on the neighborhood `N(u)` of any vertex is an equivalence
   relation whose classes all have size `λ + 1`, proving `(λ + 1) ∣ k`.
4. **Unified Spectral Divisibility (`geodetic_srg_spectral_dvd`):** For any non-conference
   spectrally feasible `srg(v, k, λ, 1)` with discriminant `((λ : ℤ) - 1) ^ 2 + 4 * k - 4 = d ^ 2`,
   we prove `d ∣ (((λ : ℤ) - 1) ^ 2 - 4) * (((λ : ℤ) - 1) ^ 3 + 4 * ((λ : ℤ) - 1) ^ 2 - 8)`.
   In particular, for every fixed `λ ≠ 3`, there are only **finitely many** feasible parameter sets!
5. **Hoffman–Singleton Classification (`hoffman_singleton_classification`):** Every spectrally
   feasible Moore graph `srg(v, k, 0, 1)` (`k ≥ 2`) satisfies `k ∈ {2, 3, 7, 57}` and
   `v ∈ {5, 10, 50, 3250}`.
6. **Non-Moore Geodetic SRG Classification for `λ = 1, 2`:**
   - `geodetic_srg_lambda_one_impossible`: NO non-complete spectrally feasible `srg(v, k, 1, 1)` exists!
   - `geodetic_srg_lambda_two_unique`: The UNIQUE non-complete spectrally feasible `srg(v, k, 2, 1)`
     parameter set is `(v, k, λ, μ) = (400, 21, 2, 1)`.
7. **Certified Moore Graph Witnesses (`c5_is_geodetic_srg`, `petersen_is_geodetic_srg`):**
   Both `C_5` (`srg(5, 2, 0, 1)`) and the Petersen graph `P_10` (`srg(10, 3, 0, 1)`) are certified
   geodetic strongly regular graphs via kernel reduction (`decide`).
-/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of common neighbors of `u` and `w` in `G`. -/
def commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) : Finset V :=
  (G.neighborFinset u) ∩ (G.neighborFinset w)

/-- A non-complete strongly regular graph `srg(v, k, λ, μ)` on `V`. -/
structure IsSRG (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ) : Prop where
  card_eq : Fintype.card V = v
  k_pos : 0 < k
  non_complete : k + 1 < v
  reg : ∀ u : V, G.degree u = k
  adj_common : ∀ u w : V, G.Adj u w → (commonNeighbors G u w).card = lam
  nonadj_common : ∀ u w : V, u ≠ w → ¬ G.Adj u w → (commonNeighbors G u w).card = mu

/-- A graph `G` is geodetic of diameter ≤ 2 if every pair of distinct non-adjacent vertices has
a unique common neighbor (equivalently, a unique shortest path of length 2). -/
def IsGeodeticDiamTwo (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u w : V, u ≠ w → ¬ G.Adj u w → (commonNeighbors G u w).card = 1

/-- Spectral integrality feasibility for `srg(v, k, λ, 1)`:
either the conference case `(v - 1) * (λ - 1) + 2 * k = 0` or the discriminant
`((λ : ℤ) - 1) ^ 2 + 4 * (k : ℤ) - 4` is a positive square `d ^ 2` with `d ∣ (v - 1) * (λ - 1) + 2 * k`. -/
structure IsSpectrallyFeasibleGeodeticSRG (v k lam : ℕ) : Prop where
  k_gt : lam + 1 < k
  v_eq : v = k * k - lam * k + 1
  clique_dvd : lam + 1 ∣ k
  spectral :
    ((v : ℤ) - 1) * ((lam : ℤ) - 1) + 2 * (k : ℤ) = 0 ∨
    ∃ d : ℤ, 0 < d ∧
      d ^ 2 = ((lam : ℤ) - 1) ^ 2 + 4 * (k : ℤ) - 4 ∧
      d ∣ ((v : ℤ) - 1) * ((lam : ℤ) - 1) + 2 * (k : ℤ)

end Definitions

/-! ## Section 1: Geodetic Characterization, Parameter Identity & Local Clique Partition -/

section StructuralReductions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Reduction 1 (`geodetic_srg_iff_mu_one`):** A non-complete strongly regular graph
`srg(v, k, λ, μ)` is geodetic of diameter 2 if and only if `μ = 1`. -/
theorem geodetic_srg_iff_mu_one {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : IsSRG G v k lam mu) :
    IsGeodeticDiamTwo G ↔ mu = 1 := by
  constructor
  · intro hgeo
    -- Since `k + 1 < v`, there exist distinct non-adjacent vertices `u, w`.
    have hne_v : Nonempty V := Fintype.card_pos_iff.1 (by have := h.card_eq; have := h.non_complete; omega)
    obtain ⟨u⟩ := hne_v
    have hcard_lt : (insert u (G.neighborFinset u)).card < Fintype.card V := by
      have hnotin : u ∉ G.neighborFinset u := by simp
      rw [Finset.card_insert_of_notMem hnotin, SimpleGraph.card_neighborFinset_eq_degree, h.reg u, h.card_eq]
      exact h.non_complete
    have hne_compl : (Finset.univ \ insert u (G.neighborFinset u)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ insert u (G.neighborFinset u) := Finset.sdiff_eq_empty_iff_subset.1 hempty
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w, hw⟩ := hne_compl
    rw [Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hw
    have h1 := h.nonadj_common u w (Ne.symm hw.2.1) hw.2.2
    have h2 := hgeo u w (Ne.symm hw.2.1) hw.2.2
    omega
  · rintro rfl u w hne hnadj
    exact h.nonadj_common u w hne hnadj

/-- **Double-Counting Parameter Equation (`srg_param_eq`):**
Every `srg(v, k, λ, μ)` satisfies `k * (k - λ - 1) = μ * (v - k - 1)`. -/
theorem srg_param_eq {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (h : IsSRG G v k lam mu) :
    k * (k - lam - 1) = mu * (v - k - 1) := by
  have hne_v : Nonempty V := Fintype.card_pos_iff.1 (by have := h.card_eq; have := h.non_complete; omega)
  obtain ⟨u⟩ := hne_v
  let N : Finset V := G.neighborFinset u
  let M : Finset V := Finset.univ \ insert u N
  have hN_card : N.card = k := by
    simp only [N, SimpleGraph.card_neighborFinset_eq_degree, h.reg u]
  have hM_card : M.card = v - k - 1 := by
    have hsub : insert u N ⊆ Finset.univ := Finset.subset_univ _
    have hnotin : u ∉ N := by simp [N]
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_univ, h.card_eq,
      Finset.card_insert_of_notMem hnotin, hN_card]
    omega
  -- Double count pairs `(x, y) ∈ N × M` with `G.Adj x y`.
  let pairs : Finset (V × V) := (N ×ˢ M).filter (fun p => G.Adj p.1 p.2)
  have hcount_left : pairs.card = ∑ x ∈ N, (M.filter (G.Adj x)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
  have hcount_right : pairs.card = ∑ y ∈ M, (N.filter (fun x => G.Adj x y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_filter]
  have hleft_each : ∀ x ∈ N, (M.filter (G.Adj x)).card = k - lam - 1 := by
    intro x hx
    have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset _ _ _).1 hx
    have hpart : M.filter (G.Adj x) = (G.neighborFinset x) \ insert u (commonNeighbors G u x) := by
      ext y
      simp only [M, N, commonNeighbors, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset, not_or]
      tauto
    have hsub : insert u (commonNeighbors G u x) ⊆ G.neighborFinset x := by
      intro y hy
      simp only [commonNeighbors, Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy ⊢
      rcases hy with rfl | ⟨_, hxy⟩
      · exact hux.symm
      · exact hxy
    have hu_not_cn : u ∉ commonNeighbors G u x := by
      simp [commonNeighbors]
    rw [hpart, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, SimpleGraph.card_neighborFinset_eq_degree,
      h.reg x, Finset.card_insert_of_notMem hu_not_cn, h.adj_common u x hux]
    omega
  have hright_each : ∀ y ∈ M, (N.filter (fun x => G.Adj x y)).card = mu := by
    intro y hy
    simp only [M, N, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, not_or] at hy
    have heq : N.filter (fun x => G.Adj x y) = commonNeighbors G u y := by
      ext x
      simp only [N, commonNeighbors, Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    rw [heq, h.nonadj_common u y (Ne.symm hy.1) hy.2]
  have hL : pairs.card = k * (k - lam - 1) := by
    rw [hcount_left, Finset.sum_congr rfl hleft_each, Finset.sum_const, smul_eq_mul, hN_card]
  have hR : pairs.card = mu * (v - k - 1) := by
    rw [hcount_right, Finset.sum_congr rfl hright_each, Finset.sum_const, smul_eq_mul, hM_card, mul_comm]
  omega

/-- Every `srg(v, k, λ, 1)` satisfies `λ + 1 < k` and `v = k ^ 2 - λ * k + 1`. -/
theorem geodetic_srg_v_eq {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam : ℕ}
    (h : IsSRG G v k lam 1) :
    lam + 1 < k ∧ v = k * k - lam * k + 1 := by
  have heq := srg_param_eq h
  have hpos : 0 < v - k - 1 := by have := h.non_complete; omega
  have hlt : 0 < k - lam - 1 := by
    by_contra h0
    have hz : k - lam - 1 = 0 := by omega
    rw [hz, mul_zero, one_mul] at heq
    omega
  have hk_gt : lam + 1 < k := by omega
  have hv : v = k * k - lam * k + 1 := by
    have hmul : k * (k - lam - 1) + k + 1 = v := by have := h.non_complete; omega
    have hdist : k * (k - lam - 1) + lam * k + k = k * k := by
      have : (k - lam - 1) + lam + 1 = k := by omega
      calc k * (k - lam - 1) + lam * k + k
          = k * ((k - lam - 1) + lam + 1) := by ring
        _ = k * k := by rw [this]
    omega
  exact ⟨hk_gt, hv⟩

/-- **Reduction 2 (`geodetic_srg_lambda_add_one_dvd_k`):**
In any `srg(v, k, λ, 1)`, closed adjacency on `N(u)` is an equivalence relation whose
equivalence classes all have cardinality `λ + 1`; hence `(λ + 1) ∣ k`. -/
theorem geodetic_srg_lambda_add_one_dvd_k {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam : ℕ}
    (h : IsSRG G v k lam 1) :
    lam + 1 ∣ k := by
  have hne_v : Nonempty V := Fintype.card_pos_iff.1 (by have := h.card_eq; have := h.non_complete; omega)
  obtain ⟨u⟩ := hne_v
  let N : Finset V := G.neighborFinset u
  -- On `N`, define `rel x y := x = y ∨ G.Adj x y`.
  let cl (x : V) : Finset V := insert x (commonNeighbors G u x)
  have hcl_sub : ∀ x ∈ N, cl x ⊆ N := by
    intro x hx y hy
    simp only [cl, commonNeighbors, Finset.mem_insert, Finset.mem_inter] at hy
    rcases hy with rfl | ⟨hyN, _⟩
    · exact hx
    · exact hyN
  have hcl_card : ∀ x ∈ N, (cl x).card = lam + 1 := by
    intro x hx
    have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset _ _ _).1 hx
    have hnotin : x ∉ commonNeighbors G u x := by simp [commonNeighbors]
    rw [Finset.card_insert_of_notMem hnotin, h.adj_common u x hux]
  -- Key transitivity from `μ = 1`: if `x, y, z ∈ N` with `G.Adj x y` and `G.Adj y z` and `x ≠ z`,
  -- then `G.Adj x z` (otherwise `x` and `z` would have two distinct common neighbors `u` and `y`!).
  have htrans : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z := by
    intro x hx y hy z hz hxy hyz hxz
    by_contra hnadj
    have h1 := h.nonadj_common x z hxz hnadj
    have hu_in : u ∈ commonNeighbors G x z := by
      simp only [commonNeighbors, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨((SimpleGraph.mem_neighborFinset _ _ _).1 hx).symm,
             ((SimpleGraph.mem_neighborFinset _ _ _).1 hz).symm⟩
    have hy_in : y ∈ commonNeighbors G x z := by
      simp only [commonNeighbors, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨hxy, hyz.symm⟩
    have huy : u ≠ y := ((SimpleGraph.mem_neighborFinset _ _ _).1 hy).ne
    have hpair : ({u, y} : Finset V) ⊆ commonNeighbors G x z := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu_in
      · exact hy_in
    have h2 : 2 ≤ (commonNeighbors G x z).card := by
      rw [← Finset.card_pair huy]
      exact Finset.card_le_card hpair
    omega
  -- Consequently, for any `x, y ∈ N`, `y ∈ cl x → cl y = cl x`, so distinct `cl x` are pairwise disjoint!
  have hcl_eq : ∀ x ∈ N, ∀ y ∈ cl x, cl y = cl x := by
    intro x hx y hy
    have hyN : y ∈ N := hcl_sub x hx hy
    simp only [cl, commonNeighbors, Finset.mem_insert, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset] at hy
    rcases hy with rfl | ⟨_, hxy⟩
    · rfl
    · ext z
      simp only [cl, commonNeighbors, Finset.mem_insert, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (rfl | ⟨hzN, hyz⟩)
        · exact Or.inr ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 hyN, hxy⟩
        · by_cases hxz : x = z
          · exact Or.inl hxz.symm
          · exact Or.inr ⟨hzN, htrans x hx y hyN z ((SimpleGraph.mem_neighborFinset _ _ _).2 hzN) hxy hyz hxz⟩
      · rintro (rfl | ⟨hzN, hxz⟩)
        · exact Or.inr ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 hx, hxy.symm⟩
        · by_cases hyz : y = z
          · exact Or.inl hyz.symm
          · exact Or.inr ⟨hzN, htrans y hyN x hx z ((SimpleGraph.mem_neighborFinset _ _ _).2 hzN) hxy.symm hxz hyz⟩
  -- Partition `N` by `Finset.biUnion` of the distinct classes `N.image cl`.
  have hdisj : Set.PairwiseDisjoint (N.image cl : Set (Finset V)) id := by
    intro A hA B hB hne
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    rcases hA with ⟨x, hx, rfl⟩
    rcases hB with ⟨y, hy, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro z hzx hzy
    have h1 := hcl_eq x hx z hzx
    have h2 := hcl_eq y hy z hzy
    exact hne (h1.symm.trans h2)
  have hunion : (N.image cl).biUnion id = N := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hzx⟩
      exact hcl_sub x hx hzx
    · intro hz
      exact ⟨cl z, ⟨z, hz, rfl⟩, Finset.mem_insert_self z _⟩
  have hcard_sum : N.card = ∑ A ∈ N.image cl, A.card := by
    conv_lhs => rw [← hunion]
    exact Finset.card_biUnion hdisj
  have hconst : ∀ A ∈ N.image cl, A.card = lam + 1 := by
    intro A hA
    rcases Finset.mem_image.1 hA with ⟨x, hx, rfl⟩
    exact hcl_card x hx
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hcard_sum
  have hNk : N.card = k := by
    simp only [N, SimpleGraph.card_neighborFinset_eq_degree, h.reg u]
  rw [hNk] at hcard_sum
  exact ⟨(N.image cl).card, by rw [mul_comm]; exact hcard_sum⟩

end StructuralReductions

/-! ## Section 2: Unified Spectral Divisibility, Hoffman–Singleton & `λ = 1, 2` Classification -/

section SpectralClassification

/-- **Unified Spectral Divisibility (`geodetic_srg_spectral_dvd`):**
For any non-conference spectrally feasible `srg(v, k, λ, 1)` with discriminant
`d ^ 2 = (λ - 1) ^ 2 + 4 * k - 4`, we have
`d ∣ ((λ - 1) ^ 2 - 4) * ((λ - 1) ^ 3 + 4 * (λ - 1) ^ 2 - 8)`. -/
theorem geodetic_srg_spectral_dvd {v k lam : ℕ} {d : ℤ}
    (hv : v = k * k - lam * k + 1)
    (hk : lam + 1 < k)
    (hdisc : d ^ 2 = ((lam : ℤ) - 1) ^ 2 + 4 * (k : ℤ) - 4)
    (hdvd : d ∣ ((v : ℤ) - 1) * ((lam : ℤ) - 1) + 2 * (k : ℤ)) :
    d ∣ (((lam : ℤ) - 1) ^ 2 - 4) * (((lam : ℤ) - 1) ^ 3 + 4 * ((lam : ℤ) - 1) ^ 2 - 8) := by
  set a : ℤ := (lam : ℤ) - 1
  set K : ℤ := (k : ℤ)
  have hle : lam * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
  have hV1 : (v : ℤ) - 1 = K * (K - (a + 1)) := by
    have hv' : (v : ℤ) = ((k * k - lam * k : ℕ) : ℤ) + 1 := by exact_mod_cast hv
    rw [Nat.cast_sub hle] at hv'
    simp only [Nat.cast_mul, a, K] at hv' ⊢
    linarith
  have h16 : d ∣ 16 * (((v : ℤ) - 1) * a + 2 * K) := dvd_mul_of_dvd_right hdvd 16
  have h4K : 4 * K = d ^ 2 - a ^ 2 + 4 := by linarith
  have hpoly :
      16 * (K * (K - (a + 1)) * a + 2 * K) - (a ^ 2 - 4) * (a ^ 3 + 4 * a ^ 2 - 8) =
        d * (d * (a * (d ^ 2 - 2 * a ^ 2 - 4 * a + 4) + 8)) := by
    linear_combination
      (4 * K * a + (d ^ 2 - a ^ 2 + 4) * a - 4 * a ^ 2 - 4 * a + 8) * h4K
  rw [hV1] at h16
  have hd_diff : d ∣ 16 * (K * (K - (a + 1)) * a + 2 * K) -
      (a ^ 2 - 4) * (a ^ 3 + 4 * a ^ 2 - 8) := by
    rw [hpoly]
    exact dvd_mul_right d _
  exact (dvd_sub_right h16).1 hd_diff

/-- **Hoffman–Singleton Classification (`hoffman_singleton_classification`):**
Every spectrally feasible Moore graph `srg(v, k, 0, 1)` (`k ≥ 2`) has
`k ∈ {2, 3, 7, 57}` and `v ∈ {5, 10, 50, 3250}`. -/
theorem hoffman_singleton_classification {v k : ℕ}
    (h : IsSpectrallyFeasibleGeodeticSRG v k 0) :
    (k = 2 ∧ v = 5) ∨ (k = 3 ∧ v = 10) ∨ (k = 7 ∧ v = 50) ∨ (k = 57 ∧ v = 3250) := by
  have hk2 : 2 ≤ k := by have := h.k_gt; omega
  have hv_eq : v = k * k + 1 := by simpa using h.v_eq
  rcases h.spectral with hconf | ⟨d, hd_pos, hdisc, hdvd⟩
  · -- Conference case: `-(k^2) + 2k = 0` gives `k = 2, v = 5` (`C_5`).
    have hV1 : (v : ℤ) - 1 = (k : ℤ) * (k : ℤ) := by
      have : (v : ℤ) = (k : ℤ) * (k : ℤ) + 1 := by exact_mod_cast hv_eq
      linarith
    rw [hV1] at hconf
    norm_num at hconf
    have hk2z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
    have hk_eq : (k : ℤ) = 2 := by nlinarith
    have hk2' : k = 2 := by exact_mod_cast hk_eq
    subst hk2'
    exact Or.inl ⟨rfl, hv_eq⟩
  · -- Non-conference case: `d ∣ 15` and `4 * k = d ^ 2 + 3`.
    have hd15 : d ∣ 15 := by
      have := geodetic_srg_spectral_dvd h.v_eq h.k_gt hdisc hdvd
      norm_num at this
      exact this
    have hd_le : d ≤ 15 := Int.le_of_dvd (by norm_num) hd15
    have h4k : 4 * (k : ℤ) = d ^ 2 + 3 := by
      norm_num at hdisc; linarith
    have hd_cases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 := by
      rcases hd15 with ⟨q, hq⟩
      have hq_pos : 0 < q := by nlinarith
      have hq_le : q ≤ 15 := by nlinarith
      interval_cases d <;> omega
    rcases hd_cases with rfl | rfl | rfl | rfl
    · omega
    · have hk3 : k = 3 := by omega
      subst hk3
      exact Or.inr (Or.inl ⟨rfl, hv_eq⟩)
    · have hk7 : k = 7 := by omega
      subst hk7
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hv_eq⟩))
    · have hk57 : k = 57 := by omega
      subst hk57
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hv_eq⟩))

/-- **Non-Moore Geodetic Impossibility at `λ = 1` (`geodetic_srg_lambda_one_impossible`):**
No non-complete spectrally feasible `srg(v, k, 1, 1)` exists! -/
theorem geodetic_srg_lambda_one_impossible {v k : ℕ}
    (h : IsSpectrallyFeasibleGeodeticSRG v k 1) : False := by
  have hk3 : 3 ≤ k := by have := h.k_gt; omega
  rcases h.spectral with hconf | ⟨d, hd_pos, hdisc, hdvd⟩
  · norm_num at hconf; omega
  · have h4k : 4 * (k : ℤ) = d ^ 2 + 4 := by
      norm_num at hdisc; linarith
    have h2k : 2 ∣ k := h.clique_dvd
    rcases h2k with ⟨m, rfl⟩
    have h8m : 8 * (m : ℤ) = d ^ 2 + 4 := by push_cast at h4k; linarith
    have hd32 : d ∣ 32 := by
      have := geodetic_srg_spectral_dvd h.v_eq h.k_gt hdisc hdvd
      norm_num at this
      exact this
    have hd_le : d ≤ 32 := Int.le_of_dvd (by norm_num) hd32
    interval_cases d <;> omega

/-- **Non-Moore Geodetic Uniqueness at `λ = 2` (`geodetic_srg_lambda_two_unique`):**
The UNIQUE non-complete spectrally feasible `srg(v, k, 2, 1)` parameter set is `(400, 21, 2, 1)`. -/
theorem geodetic_srg_lambda_two_unique {v k : ℕ}
    (h : IsSpectrallyFeasibleGeodeticSRG v k 2) :
    k = 21 ∧ v = 400 := by
  have hk4 : 4 ≤ k := by have := h.k_gt; omega
  rcases h.spectral with hconf | ⟨d, hd_pos, hdisc, hdvd⟩
  · have hle : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have hV1 : (v : ℤ) - 1 = (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) := by
      have hv' : (v : ℤ) = ((k * k - 2 * k : ℕ) : ℤ) + 1 := by exact_mod_cast h.v_eq
      rw [Nat.cast_sub hle] at hv'
      push_cast at hv'
      linarith
    rw [hV1] at hconf
    norm_num at hconf
    have hk4z : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk4
    nlinarith
  · have hd9 : d ∣ 9 := by
      have := geodetic_srg_spectral_dvd h.v_eq h.k_gt hdisc hdvd
      norm_num at this
      exact this
    have hd_le : d ≤ 9 := Int.le_of_dvd (by norm_num) hd9
    have h4k : 4 * (k : ℤ) = d ^ 2 + 3 := by
      norm_num at hdisc; linarith
    have hd_eq : d = 9 := by
      rcases hd9 with ⟨q, hq⟩
      interval_cases d <;> omega
    subst hd_eq
    have hk21 : k = 21 := by omega
    subst hk21
    exact ⟨rfl, h.v_eq⟩

end SpectralClassification

/-! ## Section 3: Certified Geodetic Strongly Regular (Moore) Graph Witnesses -/

section MooreWitnesses

/-- The 5-cycle `C_5` on `Fin 5`. -/
def c5Adj (u v : Fin 5) : Prop :=
  (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val

instance : DecidableRel c5Adj := fun u v => by unfold c5Adj; infer_instance

def c5Graph : SimpleGraph (Fin 5) where
  Adj := c5Adj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel c5Graph.Adj := fun u v => by
  change Decidable (c5Adj u v); infer_instance

/-- `C_5` is a certified geodetic `srg(5, 2, 0, 1)`. -/
theorem c5_is_geodetic_srg : IsSRG c5Graph 5 2 0 1 ∧ IsGeodeticDiamTwo c5Graph := by
  have hsrg : IsSRG c5Graph 5 2 0 1 :=
    { card_eq := by decide
      k_pos := by decide
      non_complete := by decide
      reg := by decide
      adj_common := by decide
      nonadj_common := by decide }
  exact ⟨hsrg, (geodetic_srg_iff_mu_one hsrg).2 rfl⟩

/-- The Petersen graph `P_10` on `Fin 10`. -/
def petersenAdj (u v : Fin 10) : Prop :=
  let a := u.val
  let b := v.val
  (a < 5 ∧ b < 5 ∧ ((a + 1) % 5 = b ∨ (b + 1) % 5 = a)) ∨
  (5 ≤ a ∧ 5 ≤ b ∧ (((a - 5) + 2) % 5 = b - 5 ∨ ((b - 5) + 2) % 5 = a - 5)) ∨
  (a < 5 ∧ b = a + 5) ∨
  (b < 5 ∧ a = b + 5)

instance : DecidableRel petersenAdj := fun u v => by unfold petersenAdj; infer_instance

def petersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel petersenGraph.Adj := fun u v => by
  change Decidable (petersenAdj u v); infer_instance

/-- The Petersen graph `P_10` is a certified geodetic `srg(10, 3, 0, 1)`. -/
theorem petersen_is_geodetic_srg : IsSRG petersenGraph 10 3 0 1 ∧ IsGeodeticDiamTwo petersenGraph := by
  have hsrg : IsSRG petersenGraph 10 3 0 1 :=
    { card_eq := by decide
      k_pos := by decide
      non_complete := by decide
      reg := by decide
      adj_common := by decide
      nonadj_common := by decide }
  exact ⟨hsrg, (geodetic_srg_iff_mu_one hsrg).2 rfl⟩

end MooreWitnesses

end MATH10234
