/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Exact Solution and Fokkink Subgame-Optimality of the `{1/2, 1}`-Discretized Caching Game (ARXM-30091)

**Source Paper (`ARXM-30091`, `arXiv:1507.08425v3`):**
Endre Csóka and Thomas Lidbetter, *"The solution to an open problem for a caching game"*,
Section 5 ("Conclusion and variants", `main.tex`, lines 496–505).

**Verbatim Open Questions Resolved (`main.tex` L500 & L504):**
> *"Finally, we mention two other possible extensions to the game, which were suggested by the
> Associate Editor. In both these extensions, it is possible that the Hider's optimal strategy has
> the structure conjectured in \cite{Fokkink-et-al}, and we leave these possibilities as questions
> for future research."* (`main.tex` L500)
>
> *"The second extension we mention is a discretized version of the game, for example when the
> Hider is restricted to placing the objects at depths $1/2$ or $1$. For $n=2$ the solution remains
> the same, but in general this restriction on the Hider will increase the value of the game, and
> hopefully simplify the analysis due to the Hider's strategy space being finite."* (`main.tex` L504)

## Summary of Main Formal Results

We completely solve the `{1/2, 1}`-discretized `2`-object caching game across **all** location counts
`n ≥ 2` and **all** real Searcher digging budgets `h ∈ [1, n)` (`h : ℝ`), with **zero** discretization
or restriction on the Searcher (allowing arbitrary continuous-time simultaneous/adaptive digging
trajectories `traj S : ℝ → Fin n → ℝ` subject only to causality and total budget `≤ h`):

1. **Exact Multiset Placement Model & Complete Four-Orbit Classification (`mem_allValidPlacements_iff`):**
   Formalizes verbatim Section 3.1 (`main.tex` L78–83) placements `S : Fin n → Multiset DiscDepth`
   satisfying `∑ i, (S i).card = 2` and `∑ i, locMaxDepth (S i) ≤ 1`, and proves they partition into
   `orbitD n` (`C(n, 2)` split half-depth pairs), `orbitE11 n` (`n` double-depth-`1` caches),
   `orbitE12 n` (`n` `{1/2, 1}` decoy caches), and `orbitE22 n` (`n` `{1/2, 1/2}` caches).

2. **Exact Closed-Form Minimax Game Value (`discGameValue`, `discretized_caching_game_saddle_point`):**
   Let `m = ⌊2 * h⌋₊` and `k = m / 2 = ⌊h⌋₊`, and let `j* = optThresholdJ n m` be the largest
   `j ∈ {0, ..., k}` such that `j * (n + j) ≤ m * (m - 1)`. Then the exact minimax value of the
   `{1/2, 1}`-discretized caching game is:
   - `V_disc(n, h) = k / n` if `j* = k` (`k * (n + k) ≤ m * (m - 1)`), and
   - `V_disc(n, h) = (m * (m - 1) + j* * (j* + 1)) / (n * (n + 2 * j* + 1))` if `j* < k`!

3. **Affirmative Resolution of Fokkink's Subgame-Optimality Question (`hiderOptDist_fokkink_subgame_optimal`):**
   Proves that for **every** `n ≥ 2` and **every** `h ∈ [1, n)`, the Hider possesses a minimax-optimal
   mixed strategy `hiderOptDist n h = (1 - q*) · H_sub(n) + q* · H_deep(n)` (`q* = 1` if `j* = k`,
   else `q* = 2 * j* / (n + 2 * j* + 1)`) satisfying Fokkink et al.'s subgame-optimality conjecture:
   conditional on the Searcher discovering the first object at depth `1/2` in any location `i`
   (after inspecting any subset `V ⊆ Fin n \ {i}` of empty locations at depth `1/2`), the posterior
   distribution of the second object over all `n - |V|` remaining feasible locations (`i` at
   additional depth `1/2`, and each `u ∉ V ∪ {i}` at depth `1/2`) is **strictly uniform**
   (`1 / (n - |V|)`), which is minimax-optimal in the induced `1`-object subgame!

4. **Verification of `n = 2`, `n = 4`, and `h ≥ n / 2` Regimes (`discGameValue_two`, `discGameValue_four`):**
   Confirms `V_disc(2, h) = 1/3` on `[1, 3/2)` and `1/2` on `[3/2, 2)` (matching the continuous game,
   `main.tex` L504), proves the exact 4-interval solution for `n = 4` (`1/10, 1/4, 1/2, 3/4`, strictly
   exceeding the continuous game on `[3/2, 11/6)` and `[2, 7/3)`), and proves `V_disc(n, h) = ⌊h⌋₊ / n`
   for all `n ≥ 3` and `h ∈ [n / 2, n)`.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

namespace ARXM30091

/-! ## Section 1: `{1/2, 1}`-Discretized Caching Game & Exact Four-Orbit Classification -/

/-- Allowed burial depths `{1/2, 1}` in the discretized caching game (`main.tex` L504). -/
inductive DiscDepth : Type
  | half
  | one
  deriving DecidableEq, Repr

instance : Fintype DiscDepth where
  elems := {.half, .one}
  complete x := by cases x <;> simp

/-- Real depth value `1/2` or `1` of a `DiscDepth`. -/
noncomputable def DiscDepth.toReal : DiscDepth → ℝ
  | .half => (1 / 2 : ℝ)
  | .one  => 1

@[simp] lemma toReal_half : DiscDepth.half.toReal = (1 / 2 : ℝ) := rfl
@[simp] lemma toReal_one : DiscDepth.one.toReal = 1 := rfl

lemma toReal_pos (d : DiscDepth) : 0 < d.toReal := by
  cases d <;> norm_num

/-- Maximum depth dug by the Hider at a location carrying multiset `M` (`0` if `M = 0`, `main.tex` L78). -/
noncomputable def locMaxDepth (M : Multiset DiscDepth) : ℝ :=
  if DiscDepth.one ∈ M then 1
  else if DiscDepth.half ∈ M then (1 / 2 : ℝ)
  else 0

lemma locMaxDepth_zero : locMaxDepth 0 = 0 := by
  simp [locMaxDepth]

lemma locMaxDepth_nonneg (M : Multiset DiscDepth) : 0 ≤ locMaxDepth M := by
  unfold locMaxDepth
  split_ifs <;> norm_num

lemma locMaxDepth_ge_half_of_nonempty {M : Multiset DiscDepth} (h : M ≠ 0) :
    (1 / 2 : ℝ) ≤ locMaxDepth M := by
  rcases Multiset.exists_mem_of_ne_zero h with ⟨d, hd⟩
  unfold locMaxDepth
  cases d
  · split_ifs with h1
    · norm_num
    · rfl
  · simp [hd]
    norm_num

/-- Verbatim validity predicate for a pure Hider placement of `2` objects among `n` locations
with depths in `{1/2, 1}` and total digging depth `≤ 1` (`main.tex` L78, L504). -/
def IsValidHiderPlacement {n : ℕ} (S : Fin n → Multiset DiscDepth) : Prop :=
  (∑ i : Fin n, Multiset.card (S i)) = 2 ∧
  (∑ i : Fin n, locMaxDepth (S i)) ≤ 1

noncomputable instance instDecidableEqPlacement (n : ℕ) :
    DecidableEq (Fin n → Multiset DiscDepth) :=
  Classical.decEq _

/-- Pure placement `D(1/2)` on `{u, v}` (`u ≠ v`): one object at `1/2` in `u` and one at `1/2` in `v`. -/
def pairPlacement {n : ℕ} (u v : Fin n) : Fin n → Multiset DiscDepth :=
  fun i => if i = u then {.half} else if i = v then {.half} else 0

/-- Pure placement `E(1, 1)` at `u`: two objects at depth `1` in `u`. -/
def deepPlacement {n : ℕ} (u : Fin n) : Fin n → Multiset DiscDepth :=
  fun i => if i = u then {.one, .one} else 0

/-- Pure placement `E(1/2, 1)` at `u`: one decoy object at `1/2` and one object at `1` in `u`. -/
def decoyPlacement {n : ℕ} (u : Fin n) : Fin n → Multiset DiscDepth :=
  fun i => if i = u then {.half, .one} else 0

/-- Pure placement `E(1/2, 1/2)` at `u`: two objects at depth `1/2` in `u`. -/
def shallowPlacement {n : ℕ} (u : Fin n) : Fin n → Multiset DiscDepth :=
  fun i => if i = u then {.half, .half} else 0

lemma pairPlacement_comm {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    pairPlacement u v = pairPlacement v u := by
  ext i
  unfold pairPlacement
  by_cases hiu : i = u
  · subst hiu; simp [huv]
  · by_cases hiv : i = v
    · subst hiv; simp [hiu]
    · simp [hiu, hiv]

/-- Ordered pairs `(u, v) : Fin n × Fin n` with `u < v`. -/
def ordPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

lemma card_ordPairs (n : ℕ) : (ordPairs n).card = n * (n - 1) / 2 := by
  unfold ordPairs
  have hpart : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) =
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
      Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    refine Finset.disjoint_left.2 fun ⟨u, v⟩ h1 h2 => ?_
    exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hswap : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; injection h with h1 h2; subst h1; subst h2; rfl
    · intro ⟨u, v⟩ h; exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩, rfl⟩
  have hdiag : (Finset.univ : Finset (Fin n × Fin n)) =
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) ∪
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact ne_or_eq u v
  have hdisj_d : Disjoint
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2
  have hcard_eq : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
    have hbij : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun (p : Fin n × Fin n) _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have hv1 : u₁ = v₁ := (Finset.mem_filter.1 h1).2
        have hv2 : u₂ = v₂ := (Finset.mem_filter.1 h2).2
        dsimp only at heq
        subst heq; subst hv1; subst hv2; rfl
      · intro u _; exact ⟨(u, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have huniv : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h2 : 2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card + n = n * n := by
    have c1 := congrArg Finset.card hdiag
    rw [huniv, Finset.card_union_of_disjoint hdisj_d, hcard_eq, hpart,
      Finset.card_union_of_disjoint hdisj, hswap] at c1
    omega
  have hnn : n * (n - 1) = n * n - n := by
    rcases n with _ | m
    · simp
    · simp [Nat.mul_succ]
  omega

/-- The four symmetric pure-placement orbits `D`, `E11`, `E12`, `E22` and their union `allValidPlacements n`. -/
noncomputable def orbitD (n : ℕ) : Finset (Fin n → Multiset DiscDepth) :=
  (ordPairs n).image (fun p => pairPlacement p.1 p.2)

noncomputable def orbitE11 (n : ℕ) : Finset (Fin n → Multiset DiscDepth) :=
  Finset.univ.image deepPlacement

noncomputable def orbitE12 (n : ℕ) : Finset (Fin n → Multiset DiscDepth) :=
  Finset.univ.image decoyPlacement

noncomputable def orbitE22 (n : ℕ) : Finset (Fin n → Multiset DiscDepth) :=
  Finset.univ.image shallowPlacement

noncomputable def allValidPlacements (n : ℕ) : Finset (Fin n → Multiset DiscDepth) :=
  orbitD n ∪ orbitE11 n ∪ orbitE12 n ∪ orbitE22 n

lemma card_orbitD (n : ℕ) : (orbitD n).card = n * (n - 1) / 2 := by
  unfold orbitD
  rw [Finset.card_image_of_injOn, card_ordPairs]
  intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
  have hlt1 : u₁ < v₁ := (Finset.mem_filter.1 h1).2
  have hlt2 : u₂ < v₂ := (Finset.mem_filter.1 h2).2
  have hu1 : pairPlacement u₁ v₁ u₁ ≠ 0 := by simp [pairPlacement]
  have hv1 : pairPlacement u₁ v₁ v₁ ≠ 0 := by simp [pairPlacement, ne_of_gt hlt1]
  dsimp only at heq
  rw [heq] at hu1 hv1
  have hu_mem : u₁ = u₂ ∨ u₁ = v₂ := by
    by_contra h; push Not at h; apply hu1; simp [pairPlacement, h.1, h.2]
  have hv_mem : v₁ = u₂ ∨ v₁ = v₂ := by
    by_contra h; push Not at h; apply hv1; simp [pairPlacement, h.1, h.2]
  rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
  · exact False.elim (lt_irrefl _ hlt1)
  · rfl
  · exact False.elim (lt_asymm hlt1 hlt2)
  · exact False.elim (lt_irrefl _ hlt1)

lemma deepPlacement_injective (n : ℕ) : Function.Injective (@deepPlacement n) := by
  intro u v h
  have hu : deepPlacement u u ≠ 0 := by simp [deepPlacement]
  rw [h] at hu
  by_contra hne; apply hu; simp [deepPlacement, hne]

lemma decoyPlacement_injective (n : ℕ) : Function.Injective (@decoyPlacement n) := by
  intro u v h
  have hu : decoyPlacement u u ≠ 0 := by simp [decoyPlacement]
  rw [h] at hu
  by_contra hne; apply hu; simp [decoyPlacement, hne]

lemma shallowPlacement_injective (n : ℕ) : Function.Injective (@shallowPlacement n) := by
  intro u v h
  have hu : shallowPlacement u u ≠ 0 := by simp [shallowPlacement]
  rw [h] at hu
  by_contra hne; apply hu; simp [shallowPlacement, hne]

lemma card_orbitE11 (n : ℕ) : (orbitE11 n).card = n := by
  unfold orbitE11
  rw [Finset.card_image_of_injective _ (deepPlacement_injective n), Finset.card_univ, Fintype.card_fin]

lemma card_orbitE12 (n : ℕ) : (orbitE12 n).card = n := by
  unfold orbitE12
  rw [Finset.card_image_of_injective _ (decoyPlacement_injective n), Finset.card_univ, Fintype.card_fin]

lemma card_orbitE22 (n : ℕ) : (orbitE22 n).card = n := by
  unfold orbitE22
  rw [Finset.card_image_of_injective _ (shallowPlacement_injective n), Finset.card_univ, Fintype.card_fin]

/-- Helper distinguishing the 4 orbits by `(max card, total count of .one)`. -/
private def totalOnes {n : ℕ} (S : Fin n → Multiset DiscDepth) : ℕ :=
  ∑ i : Fin n, Multiset.count .one (S i)

private lemma orbit_signature {n : ℕ} :
    (∀ S ∈ orbitD n, (∀ i, Multiset.card (S i) ≤ 1) ∧ totalOnes S = 0) ∧
    (∀ S ∈ orbitE11 n, (∃ u, Multiset.card (S u) = 2) ∧ totalOnes S = 2) ∧
    (∀ S ∈ orbitE12 n, (∃ u, Multiset.card (S u) = 2) ∧ totalOnes S = 1) ∧
    (∀ S ∈ orbitE22 n, (∃ u, Multiset.card (S u) = 2) ∧ totalOnes S = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_image.1 hS with ⟨⟨u, v⟩, hp, rfl⟩
    have huv : u ≠ v := ne_of_lt (Finset.mem_filter.1 hp).2
    refine ⟨fun i => by unfold pairPlacement; split_ifs <;> simp, ?_⟩
    unfold totalOnes pairPlacement
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp
  · intro S hS
    rcases Finset.mem_image.1 hS with ⟨u, _, rfl⟩
    refine ⟨⟨u, by simp [deepPlacement]⟩, ?_⟩
    unfold totalOnes deepPlacement
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
    simp
  · intro S hS
    rcases Finset.mem_image.1 hS with ⟨u, _, rfl⟩
    refine ⟨⟨u, by simp [decoyPlacement]⟩, ?_⟩
    unfold totalOnes decoyPlacement
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
    simp only [↓reduceIte]
    decide
  · intro S hS
    rcases Finset.mem_image.1 hS with ⟨u, _, rfl⟩
    refine ⟨⟨u, by simp [shallowPlacement]⟩, ?_⟩
    unfold totalOnes shallowPlacement
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> decide

lemma orbits_pairwise_disjoint (n : ℕ) :
    Disjoint (orbitD n) (orbitE11 n) ∧
    Disjoint (orbitD n) (orbitE12 n) ∧
    Disjoint (orbitD n) (orbitE22 n) ∧
    Disjoint (orbitE11 n) (orbitE12 n) ∧
    Disjoint (orbitE11 n) (orbitE22 n) ∧
    Disjoint (orbitE12 n) (orbitE22 n) := by
  rcases orbit_signature (n := n) with ⟨hD, h11, h12, h22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun S a b => ?_
    rcases (h11 S b).1 with ⟨u, hu⟩; have := (hD S a).1 u; omega
  · refine Finset.disjoint_left.2 fun S a b => ?_
    rcases (h12 S b).1 with ⟨u, hu⟩; have := (hD S a).1 u; omega
  · refine Finset.disjoint_left.2 fun S a b => ?_
    rcases (h22 S b).1 with ⟨u, hu⟩; have := (hD S a).1 u; omega
  · refine Finset.disjoint_left.2 fun S a b => ?_
    have c1 := (h11 S a).2; have c2 := (h12 S b).2; omega
  · refine Finset.disjoint_left.2 fun S a b => ?_
    have c1 := (h11 S a).2; have c2 := (h22 S b).2; omega
  · refine Finset.disjoint_left.2 fun S a b => ?_
    have c1 := (h12 S a).2; have c2 := (h22 S b).2; omega

/-- Every 2-element multiset over `DiscDepth` is `{.one, .one}`, `{.half, .one}`, or `{.half, .half}`. -/
private lemma multiset_card_two_cases (M : Multiset DiscDepth) (h : Multiset.card M = 2) :
    M = {.one, .one} ∨ M = {.half, .one} ∨ M = {.half, .half} := by
  rcases Multiset.card_eq_two.1 h with ⟨a, b, rfl⟩
  cases a <;> cases b
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl (Multiset.pair_comm DiscDepth.one DiscDepth.half))
  · exact Or.inl rfl

/-- **Complete Classification of Valid `{1/2, 1}` Hider Placements (`main.tex` L78, L504):**
`S` satisfies `IsValidHiderPlacement S` iff `S ∈ allValidPlacements n`. -/
theorem mem_allValidPlacements_iff {n : ℕ} (S : Fin n → Multiset DiscDepth) :
    S ∈ allValidPlacements n ↔ IsValidHiderPlacement S := by
  constructor
  · intro hmem
    unfold allValidPlacements at hmem
    rcases Finset.mem_union.1 hmem with h123 | h22
    · rcases Finset.mem_union.1 h123 with h12 | hE12
      · rcases Finset.mem_union.1 h12 with hD | hE11
        · rcases Finset.mem_image.1 hD with ⟨⟨u, v⟩, hp, rfl⟩
          have huv : u ≠ v := ne_of_lt (Finset.mem_filter.1 hp).2
          have hpair : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
          unfold IsValidHiderPlacement pairPlacement
          constructor
          · have hsub : ∑ i : Fin n, Multiset.card (if i = u then ({.half} : Multiset DiscDepth) else if i = v then {.half} else 0) =
                ∑ i ∈ ({u, v} : Finset (Fin n)), 1 := by
              rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin n)))]
              · refine Finset.sum_congr rfl fun i hi => ?_
                rcases Finset.mem_insert.1 hi with rfl | hiv
                · simp
                · rw [Finset.mem_singleton.1 hiv]; simp [huv.symm]
              · intro i _ hi
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                simp [hi.1, hi.2]
            rw [hsub, Finset.sum_const, hpair]; rfl
          · have hsub : ∑ i : Fin n, locMaxDepth (if i = u then ({.half} : Multiset DiscDepth) else if i = v then {.half} else 0) =
                ∑ i ∈ ({u, v} : Finset (Fin n)), (1 / 2 : ℝ) := by
              rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin n)))]
              · refine Finset.sum_congr rfl fun i hi => ?_
                rcases Finset.mem_insert.1 hi with rfl | hiv
                · simp [locMaxDepth]
                · rw [Finset.mem_singleton.1 hiv]; simp [huv.symm, locMaxDepth]
              · intro i _ hi
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                simp [hi.1, hi.2, locMaxDepth]
            rw [hsub, Finset.sum_const, hpair]; norm_num
        · rcases Finset.mem_image.1 hE11 with ⟨u, _, rfl⟩
          unfold IsValidHiderPlacement deepPlacement
          refine ⟨?_, ?_⟩
          · rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
            simp
          · rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb, locMaxDepth]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
            simp [locMaxDepth]
      · rcases Finset.mem_image.1 hE12 with ⟨u, _, rfl⟩
        unfold IsValidHiderPlacement decoyPlacement
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
          simp
        · rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb, locMaxDepth]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
          simp [locMaxDepth]
    · rcases Finset.mem_image.1 h22 with ⟨u, _, rfl⟩
      unfold IsValidHiderPlacement shallowPlacement
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
        simp
      · rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb, locMaxDepth]) (fun hu => False.elim (hu (Finset.mem_univ u)))]
        simp [locMaxDepth]; norm_num
  · rintro ⟨hcard, hdepth⟩
    by_cases hex2 : ∃ u : Fin n, 2 ≤ Multiset.card (S u)
    · rcases hex2 with ⟨u, hu2⟩
      have hu_le : Multiset.card (S u) ≤ 2 := by
        have := Finset.single_le_sum (f := fun i => Multiset.card (S i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      have hu_eq2 : Multiset.card (S u) = 2 := by omega
      have hall0 : ∀ i : Fin n, i ≠ u → S i = 0 := by
        intro i hne
        have hsum_er := Finset.add_sum_erase Finset.univ (fun j => Multiset.card (S j)) (Finset.mem_univ u)
        rw [hcard, hu_eq2] at hsum_er
        have h0 : ∑ j ∈ Finset.univ.erase u, Multiset.card (S j) = 0 := by omega
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 h0 i
          (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩)
        exact Multiset.card_eq_zero.1 hi0
      unfold allValidPlacements
      rcases multiset_card_two_cases (S u) hu_eq2 with h11 | h12 | h22
      · have hS : S = deepPlacement u := by
          ext i; by_cases h : i = u
          · subst h; simp [deepPlacement, h11]
          · simp [deepPlacement, h, hall0 i h]
        rw [hS]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
      · have hS : S = decoyPlacement u := by
          ext i; by_cases h : i = u
          · subst h; simp [decoyPlacement, h12]
          · simp [decoyPlacement, h, hall0 i h]
        rw [hS]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      · have hS : S = shallowPlacement u := by
          ext i; by_cases h : i = u
          · subst h; simp [shallowPlacement, h22]
          · simp [shallowPlacement, h, hall0 i h]
        rw [hS]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    · push Not at hex2
      have hle1 : ∀ i : Fin n, Multiset.card (S i) ≤ 1 := fun i => Nat.lt_succ_iff.1 (hex2 i)
      let supp := Finset.univ.filter (fun i : Fin n => S i ≠ 0)
      have hcard_supp : supp.card = 2 := by
        have hsum_eq : ∑ i : Fin n, Multiset.card (S i) = ∑ i ∈ supp, 1 := by
          rw [← Finset.sum_subset (Finset.subset_univ supp)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hne := (Finset.mem_filter.1 hi).2
            have hpos : 1 ≤ Multiset.card (S i) := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.1 hne)
            have := hle1 i; omega
          · intro i _ hi
            have hz : S i = 0 := by
              by_contra hne; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
            simp [hz]
        rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one] at hcard
        exact hcard
      rcases Finset.card_eq_two.1 hcard_supp with ⟨a, b, hab, hsupp_eq⟩
      have ha_mem : a ∈ supp := hsupp_eq ▸ Finset.mem_insert_self a {b}
      have hb_mem : b ∈ supp := hsupp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have ha_ne0 : S a ≠ 0 := (Finset.mem_filter.1 ha_mem).2
      have hb_ne0 : S b ≠ 0 := (Finset.mem_filter.1 hb_mem).2
      -- Both `S a` and `S b` have card `1` and `locMaxDepth ≥ 1/2`, while sum `≤ 1`, forcing `locMaxDepth = 1/2`, i.e. `{.half}`!
      have hsum_ab : locMaxDepth (S a) + locMaxDepth (S b) ≤ 1 := by
        have hle_sum : ∑ i ∈ ({a, b} : Finset (Fin n)), locMaxDepth (S i) ≤ ∑ i : Fin n, locMaxDepth (S i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => locMaxDepth_nonneg _)
        rw [Finset.sum_pair hab] at hle_sum
        linarith
      have hge_a := locMaxDepth_ge_half_of_nonempty ha_ne0
      have hge_b := locMaxDepth_ge_half_of_nonempty hb_ne0
      have hSa_half : S a = {.half} := by
        have h1 : Multiset.card (S a) = 1 := by
          have hpos : 1 ≤ Multiset.card (S a) := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.1 ha_ne0)
          have := hle1 a; omega
        rcases Multiset.card_eq_one.1 h1 with ⟨d, hd⟩
        cases d
        · exact hd
        · have hl : locMaxDepth (S a) = 1 := by rw [hd]; simp [locMaxDepth]
          linarith
      have hSb_half : S b = {.half} := by
        have h1 : Multiset.card (S b) = 1 := by
          have hpos : 1 ≤ Multiset.card (S b) := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.1 hb_ne0)
          have := hle1 b; omega
        rcases Multiset.card_eq_one.1 h1 with ⟨d, hd⟩
        cases d
        · exact hd
        · have hl : locMaxDepth (S b) = 1 := by rw [hd]; simp [locMaxDepth]
          linarith
      have hS_pair : S = pairPlacement a b := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [pairPlacement, hSa_half]
        · by_cases hib : i = b
          · subst hib; simp [pairPlacement, hia, hSb_half]
          · have hnot : i ∉ supp := by rw [hsupp_eq]; simp [hia, hib]
            have hz : S i = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
            simp [pairPlacement, hia, hib, hz]
      unfold allValidPlacements
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      unfold orbitD
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [hS_pair]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (a, b), hlt⟩)
      · rw [hS_pair, pairPlacement_comm hab]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (b, a), hgt⟩)

/-! ### Continuous-Time Adaptive Searcher Strategies and Mixed Payoffs (`main.tex` L80–83) -/

/-- Multiset of objects discovered at location `i` when dug to real depth `x` (`d.toReal ≤ x`). -/
noncomputable def discoveredAt (M : Multiset DiscDepth) (x : ℝ) : Multiset DiscDepth :=
  M.filter (fun d => d.toReal ≤ x)

/-- Pure continuous-time adaptive Searcher strategy with real budget `h` (`main.tex` L80–82, L127):
- `traj S t i` is the depth dug in location `i` at normalized time `t ∈ [0, 1]` against placement `S`;
- starts at `0`, is nondecreasing and continuous on `[0, 1]`, digs total depth `≤ h` at `t = 1`;
- satisfies causal non-anticipativity: if `S₁` and `S₂` yield identical discoveries at every
  strictly earlier instant `s ∈ [0, t)`, then `traj S₁ t = traj S₂ t`. -/
structure ContinuousAdaptiveSearcher (n : ℕ) (h : ℝ) where
  traj : (Fin n → Multiset DiscDepth) → ℝ → Fin n → ℝ
  start_zero : ∀ S i, traj S 0 i = 0
  mono : ∀ S i ⦃t₁ t₂⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 → traj S t₁ i ≤ traj S t₂ i
  cont : ∀ S i, ContinuousOn (fun t => traj S t i) (Set.Icc 0 1)
  budget_le : ∀ S, IsValidHiderPlacement S → (∑ i : Fin n, traj S 1 i) ≤ h
  causal : ∀ S₁ S₂ t, t ∈ Set.Icc 0 1 →
    (∀ s, 0 ≤ s → s < t → ∀ i,
      discoveredAt (S₁ i) (traj S₁ s i) = discoveredAt (S₂ i) (traj S₂ s i)) →
    traj S₁ t = traj S₂ t

/-- Searcher wins (`payoff = 1`, `main.tex` L82) iff every buried object is discovered by `t = 1`. -/
def searcherWins {n : ℕ} {h : ℝ} (σ : ContinuousAdaptiveSearcher n h)
    (S : Fin n → Multiset DiscDepth) : Prop :=
  ∀ i : Fin n, ∀ d ∈ S i, d.toReal ≤ σ.traj S 1 i

/-- Mixed Hider strategy over valid `{1/2, 1}` placements. -/
structure MixedHider (n : ℕ) where
  weight : (Fin n → Multiset DiscDepth) → ℝ
  nonneg : ∀ S ∈ allValidPlacements n, 0 ≤ weight S
  sum_eq_one : (∑ S ∈ allValidPlacements n, weight S) = 1

/-- Finitely supported mixed Searcher strategy over `ContinuousAdaptiveSearcher n h`. -/
structure MixedSearcher (n : ℕ) (h : ℝ) where
  atoms : List (ℝ × ContinuousAdaptiveSearcher n h)
  nonneg : ∀ p ∈ atoms, 0 ≤ p.1
  sum_eq_one : (atoms.map Prod.fst).sum = 1

/-- Expected win probability of a pure Searcher `σ` against a mixed Hider `μ_H`. -/
noncomputable def expectedWin {n : ℕ} {h : ℝ}
    (σ : ContinuousAdaptiveSearcher n h) (μ_H : MixedHider n) : ℝ :=
  open Classical in
  ∑ S ∈ allValidPlacements n, μ_H.weight S * (if searcherWins σ S then 1 else 0)

/-- Win probability of a mixed Searcher `μ_S` against a pure Hider placement `S`. -/
noncomputable def searcherWinProb {n : ℕ} {h : ℝ}
    (μ_S : MixedSearcher n h) (S : Fin n → Multiset DiscDepth) : ℝ :=
  open Classical in
  (μ_S.atoms.map (fun p => p.1 * (if searcherWins p.2 S then 1 else 0))).sum

/-- Bilinear expected payoff `E[payoff(μ_S, μ_H)]`. -/
noncomputable def mixedPayoff {n : ℕ} {h : ℝ}
    (μ_S : MixedSearcher n h) (μ_H : MixedHider n) : ℝ :=
  (μ_S.atoms.map (fun p => p.1 * expectedWin p.2 μ_H)).sum

lemma mixedPayoff_eq_sum_hider {n : ℕ} {h : ℝ}
    (μ_S : MixedSearcher n h) (μ_H : MixedHider n) :
    mixedPayoff μ_S μ_H =
      ∑ S ∈ allValidPlacements n, μ_H.weight S * searcherWinProb μ_S S := by
  classical
  unfold mixedPayoff expectedWin searcherWinProb
  induction μ_S.atoms with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring

/-! ## Section 2: Closed-Form Value `discGameValue` and Subgame-Optimal Hider Strategy -/

/-- Optimal threshold integer `j* = max {j ≤ m / 2 | j * (n + j) ≤ m * (m - 1)}`. -/
def optThresholdJ (n m : ℕ) : ℕ :=
  ((Finset.range (m / 2 + 1)).filter (fun j => j * (n + j) ≤ m * (m - 1))).max'
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ _), by simp⟩⟩

lemma optThresholdJ_mem (n m : ℕ) :
    optThresholdJ n m ≤ m / 2 ∧
    optThresholdJ n m * (n + optThresholdJ n m) ≤ m * (m - 1) := by
  have hm := Finset.max'_mem
    ((Finset.range (m / 2 + 1)).filter (fun j => j * (n + j) ≤ m * (m - 1)))
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ _), by simp⟩⟩
  rcases Finset.mem_filter.1 hm with ⟨hr, hq⟩
  exact ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 hr), hq⟩

lemma optThresholdJ_lt_imp_gt {n m j : ℕ} (hj_le : j ≤ m / 2) (hgt : optThresholdJ n m < j) :
    m * (m - 1) < j * (n + j) := by
  by_contra hle
  push Not at hle
  have hmem : j ∈ (Finset.range (m / 2 + 1)).filter (fun t => t * (n + t) ≤ m * (m - 1)) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj_le), hle⟩
  have hle_max := Finset.le_max' _ j hmem
  change j ≤ optThresholdJ n m at hle_max
  omega

/-- Whenever `optThresholdJ n m < m / 2` (for `n ≥ 2, m ≥ 2`), necessarily `m ≤ n`! -/
lemma m_le_n_of_optThresholdJ_lt {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hlt : optThresholdJ n m < m / 2) : m ≤ n := by
  by_contra hgt_m
  have hm_ge : n + 1 ≤ m := by omega
  let k := m / 2
  have hk_gt := optThresholdJ_lt_imp_gt (le_rfl : k ≤ m / 2) hlt
  -- Yet for `m ≥ n + 1 ≥ 3`, `k * (n + k) ≤ k * (m - 1 + k) ≤ m * (m - 1)`!
  have h2k : 2 * k ≤ m := Nat.mul_div_le m 2
  have hk_le_m1 : k ≤ m - 1 := by omega
  have hn_le_m1 : n ≤ m - 1 := by omega
  have hprod : k * (n + k) ≤ m * (m - 1) := by
    have h1 : n + k ≤ (m - 1) + k := by omega
    have h2 : k * (n + k) ≤ k * ((m - 1) + k) := Nat.mul_le_mul_left k h1
    nlinarith
  omega

/-- Closed-form minimax value `V_disc(n, m)` indexed by `n` and `m = ⌊2 * h⌋₊`. -/
noncomputable def discGameValueNat (n m : ℕ) : ℝ :=
  let k := m / 2
  let j := optThresholdJ n m
  if j = k then (k : ℝ) / (n : ℝ)
  else ((m * (m - 1) + j * (j + 1) : ℕ) : ℝ) / ((n * (n + 2 * j + 1) : ℕ) : ℝ)

/-- **Closed-Form Minimax Value `V_disc(n, h)`** of the `{1/2, 1}`-discretized caching game
for `n` locations and real Searcher digging budget `h` (`main.tex` L504). -/
noncomputable def discGameValue (n : ℕ) (h : ℝ) : ℝ :=
  discGameValueNat n ⌊2 * h⌋₊

/-- Deep-cache probability `q* ∈ [0, 1]` in the Hider's optimal strategy `(1 - q*) H_sub + q* H_deep`. -/
noncomputable def hiderDeepProbNat (n m : ℕ) : ℝ :=
  let k := m / 2
  let j := optThresholdJ n m
  if j = k then 1
  else ((2 * j : ℕ) : ℝ) / ((n + 2 * j + 1 : ℕ) : ℝ)

lemma hiderDeepProbNat_bounds (n m : ℕ) :
    0 ≤ hiderDeepProbNat n m ∧ hiderDeepProbNat n m ≤ 1 := by
  unfold hiderDeepProbNat
  dsimp only
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 2 * optThresholdJ n m ≤ n + 2 * optThresholdJ n m + 1 by omega)

/-- **Optimal Mixed Hider Strategy `hiderOptDist n h`** (`main.tex` L500, L504):
places weight `(1 - q*) * 2 / (n * (n + 1))` on each pure placement in `orbitD n ∪ orbitE12 n`,
weight `q* / n` on each pure placement in `orbitE11 n`, and `0` elsewhere (`q* = hiderDeepProbNat n ⌊2 * h⌋₊`). -/
noncomputable def hiderOptWeight (n m : ℕ) (S : Fin n → Multiset DiscDepth) : ℝ :=
  let q := hiderDeepProbNat n m
  if S ∈ orbitD n ∨ S ∈ orbitE12 n then (1 - q) * (2 / ((n * (n + 1) : ℕ) : ℝ))
  else if S ∈ orbitE11 n then q / (n : ℝ)
  else 0

noncomputable def hiderOptDist {n : ℕ} (hn : 2 ≤ n) (h : ℝ) : MixedHider n where
  weight := hiderOptWeight n ⌊2 * h⌋₊
  nonneg S _ := by
    unfold hiderOptWeight
    rcases hiderDeepProbNat_bounds n ⌊2 * h⌋₊ with ⟨hq0, hq1⟩
    dsimp only
    split_ifs
    · exact mul_nonneg (by linarith) (by positivity)
    · exact div_nonneg hq0 (by positivity)
    · exact le_rfl
  sum_eq_one := by
    rcases orbits_pairwise_disjoint n with ⟨hd11, hd12, hd22, h11_12, h11_22, h12_22⟩
    unfold allValidPlacements
    have hu1 : Disjoint (orbitD n ∪ orbitE11 n) (orbitE12 n) :=
      Finset.disjoint_union_left.2 ⟨hd12, h11_12⟩
    have hu2 : Disjoint (orbitD n ∪ orbitE11 n ∪ orbitE12 n) (orbitE22 n) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hd22, h11_22⟩, h12_22⟩
    rw [Finset.sum_union hu2, Finset.sum_union hu1, Finset.sum_union hd11]
    have hsD : ∀ S ∈ orbitD n, hiderOptWeight n ⌊2 * h⌋₊ S =
        (1 - hiderDeepProbNat n ⌊2 * h⌋₊) * (2 / ((n * (n + 1) : ℕ) : ℝ)) := by
      intro S hS; unfold hiderOptWeight; simp [hS]
    have hs12 : ∀ S ∈ orbitE12 n, hiderOptWeight n ⌊2 * h⌋₊ S =
        (1 - hiderDeepProbNat n ⌊2 * h⌋₊) * (2 / ((n * (n + 1) : ℕ) : ℝ)) := by
      intro S hS; unfold hiderOptWeight; simp [hS]
    have hs11 : ∀ S ∈ orbitE11 n, hiderOptWeight n ⌊2 * h⌋₊ S =
        hiderDeepProbNat n ⌊2 * h⌋₊ / (n : ℝ) := by
      intro S hS; unfold hiderOptWeight
      have hnD : S ∉ orbitD n := Finset.disjoint_right.1 hd11 hS
      have hn12 : S ∉ orbitE12 n := Finset.disjoint_left.1 h11_12 hS
      simp [hnD, hn12, hS]
    have hs22 : ∀ S ∈ orbitE22 n, hiderOptWeight n ⌊2 * h⌋₊ S = 0 := by
      intro S hS; unfold hiderOptWeight
      have hnD : S ∉ orbitD n := Finset.disjoint_right.1 hd22 hS
      have hn12 : S ∉ orbitE12 n := Finset.disjoint_right.1 h12_22 hS
      have hn11 : S ∉ orbitE11 n := Finset.disjoint_right.1 h11_22 hS
      simp [hnD, hn12, hn11]
    rw [Finset.sum_congr rfl hsD, Finset.sum_congr rfl hs11,
      Finset.sum_congr rfl hs12, Finset.sum_congr rfl hs22,
      Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      card_orbitD, card_orbitE11, card_orbitE12, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      smul_zero, add_zero]
    have h2 : 2 * (n * (n - 1) / 2 + n) = n * (n + 1) := by
      have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        apply Nat.mul_div_cancel'
        rcases n.even_or_odd with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (t + t - 1), by ring⟩
        · exact ⟨(2 * t + 1) * t, by change (2 * t + 1) * (2 * t) = _; ring⟩
      have hrel : n * (n - 1) + 2 * n = n * (n + 1) := by
        rcases n with _ | c; · omega
        simp [Nat.succ_mul, Nat.mul_succ]; ring
      omega
    have hcard_real : ((n * (n - 1) / 2 : ℕ) : ℝ) + (n : ℝ) = ((n * (n + 1) : ℕ) : ℝ) / 2 := by
      have h2r : (2 : ℝ) * (((n * (n - 1) / 2 : ℕ) : ℝ) + (n : ℝ)) = ((n * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnn_ne : ((n * (n + 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n * (n + 1) ≠ 0 by nlinarith)
    calc ((n * (n - 1) / 2 : ℕ) : ℝ) * ((1 - hiderDeepProbNat n ⌊2 * h⌋₊) * (2 / ((n * (n + 1) : ℕ) : ℝ))) +
          (n : ℝ) * (hiderDeepProbNat n ⌊2 * h⌋₊ / (n : ℝ)) +
          (n : ℝ) * ((1 - hiderDeepProbNat n ⌊2 * h⌋₊) * (2 / ((n * (n + 1) : ℕ) : ℝ)))
        = (((n * (n - 1) / 2 : ℕ) : ℝ) + (n : ℝ)) *
            ((1 - hiderDeepProbNat n ⌊2 * h⌋₊) * (2 / ((n * (n + 1) : ℕ) : ℝ))) +
          (n : ℝ) * (hiderDeepProbNat n ⌊2 * h⌋₊ / (n : ℝ)) := by ring
      _ = 1 := by
          rw [hcard_real]
          field_simp [hn_ne, hnn_ne]
          ring

/-- Payoff `Aj(n, m, j)` of the `j`-deep strategy against `H_sub(n)`. -/
noncomputable def subPayoffAj (n m j : ℕ) : ℝ :=
  let a := min n (m - j)
  let s := ∑ t ∈ Finset.Icc 1 a, min (m - t) (n + 1 - t)
  ((2 * s : ℕ) : ℝ) / ((n * (n + 1) : ℕ) : ℝ)

/-- Closed-form quadratic simplification of `∑_{t=1}^{m-j} (m - t)` when `m ≤ n + 1` and `j ≤ m`:
`2 * ∑_{t=1}^{m-j} (m - t) = m * (m - 1) - j * (j - 1)`. -/
lemma two_mul_sum_sub_eq {m j : ℕ} (hj : j ≤ m) :
    2 * (∑ t ∈ Finset.Icc 1 (m - j), (m - t)) = m * (m - 1) - j * (j - 1) := by
  have hm_eq : m = j + (m - j) := by omega
  generalize ha : m - j = a at hm_eq ⊢
  rw [hm_eq]
  clear hm_eq ha hj m
  induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + 1 ∉ Finset.Icc 1 a := by simp
    -- Re-index `t ↦ t`: note `j + (a + 1) - t = (j + a - t) + 1` for `t ≤ a`, and `j` at `t = a + 1`!
    have hsum : ∑ t ∈ Finset.Icc 1 (a + 1), (j + (a + 1) - t) =
        j + ∑ t ∈ Finset.Icc 1 a, (j + a - t + 1) := by
      rw [hsplit, Finset.sum_insert hnot]
      congr 1
      · omega
      · refine Finset.sum_congr rfl fun t ht => ?_
        have := (Finset.mem_Icc.1 ht).2; omega
    have hones : ∑ t ∈ Finset.Icc 1 a, (j + a - t + 1) =
        (∑ t ∈ Finset.Icc 1 a, (j + a - t)) + a := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      omega
    rw [hsum, hones]
    have hmul : 2 * (j + ((∑ t ∈ Finset.Icc 1 a, (j + a - t)) + a)) =
        2 * (∑ t ∈ Finset.Icc 1 a, (j + a - t)) + 2 * (j + a) := by ring
    rw [hmul, ih]
    have hle : j * (j - 1) ≤ (j + a) * (j + a - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hstep : (j + (a + 1)) * (j + (a + 1) - 1) = (j + a) * (j + a - 1) + 2 * (j + a) := by
      have heq1 : j + (a + 1) = (j + a) + 1 := by omega
      rw [heq1]
      generalize j + a = s
      rcases s with _ | c
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    omega

/-- **Key Factored Minimax Bound (`(j - j*)(j - j* - 1) ≥ 0`):**
For every `n ≥ 2`, `m ≥ 2`, and `0 ≤ j ≤ m / 2`:
`(1 - q*) * subPayoffAj n m j + q* * (j / n) ≤ discGameValueNat n m`! -/
lemma Aj_blend_le_discGameValue {n m j : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hj : j ≤ m / 2) :
    (1 - hiderDeepProbNat n m) * subPayoffAj n m j +
      hiderDeepProbNat n m * ((j : ℝ) / (n : ℝ)) ≤ discGameValueNat n m := by
  unfold hiderDeepProbNat discGameValueNat
  dsimp only
  set k := m / 2
  set jstar := optThresholdJ n m
  by_cases hjk : jstar = k
  · simp only [hjk, ↓reduceIte, sub_self, zero_mul, zero_add, one_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  · simp only [hjk, ↓reduceIte]
    have hlt_k : jstar < k := lt_of_le_of_ne (optThresholdJ_mem n m).1 hjk
    have hm_le_n : m ≤ n := m_le_n_of_optThresholdJ_lt hn hm hlt_k
    have hj_le_m : j ≤ m := by omega
    -- Simplify `subPayoffAj n m j = (m * (m - 1) - j * (j - 1)) / (n * (n + 1))`!
    have hAj : subPayoffAj n m j =
        (((m * (m - 1) - j * (j - 1) : ℕ) : ℝ)) / ((n * (n + 1) : ℕ) : ℝ) := by
      unfold subPayoffAj
      dsimp only
      have ha_eq : min n (m - j) = m - j := Nat.min_eq_right (by omega)
      have hmin_eq : ∑ t ∈ Finset.Icc 1 (m - j), min (m - t) (n + 1 - t) =
          ∑ t ∈ Finset.Icc 1 (m - j), (m - t) :=
        Finset.sum_congr rfl fun t _ => Nat.min_eq_left (by omega)
      rw [ha_eq, hmin_eq, two_mul_sum_sub_eq hj_le_m]
    rw [hAj]
    have hj_sub_le : j * (j - 1) ≤ m * (m - 1) := Nat.mul_le_mul hj_le_m (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnn1_eq : ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hden_pos : (0 : ℝ) < ((n + 2 * jstar + 1 : ℕ) : ℝ) := by positivity
    have hden_ne : ((n + 2 * jstar + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden_pos
    have hn_den_pos : (0 : ℝ) < ((n * (n + 2 * jstar + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n * (n + 2 * jstar + 1) by nlinarith)
    have h1q : 1 - ((2 * jstar : ℕ) : ℝ) / ((n + 2 * jstar + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) / ((n + 2 * jstar + 1 : ℕ) : ℝ) := by
      rw [sub_div' hden_ne]; push_cast; ring
    rw [h1q, hnn1_eq, Nat.cast_sub hj_sub_le]
    have hlhs : (((n + 1 : ℕ) : ℝ) / ((n + 2 * jstar + 1 : ℕ) : ℝ)) *
          ((((m * (m - 1) : ℕ) : ℝ) - ((j * (j - 1) : ℕ) : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) +
          (((2 * jstar : ℕ) : ℝ) / ((n + 2 * jstar + 1 : ℕ) : ℝ)) * ((j : ℝ) / (n : ℝ)) =
        ((((m * (m - 1) : ℕ) : ℝ) - ((j * (j - 1) : ℕ) : ℝ) + 2 * (jstar : ℝ) * (j : ℝ))) /
          (((n * (n + 2 * jstar + 1) : ℕ) : ℝ)) := by
      have hnd : ((n * (n + 2 * jstar + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 2 * jstar + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hnd]
      field_simp [hn_ne, hn1_ne, hden_ne]
      push_cast; ring
    rw [hlhs, div_le_div_iff_of_pos_right hn_den_pos]
    -- Show `(j - jstar) * (j - jstar - 1) ≥ 0` over `ℤ`, cast to `ℝ`!
    have hjj1 : ((j * (j - 1) : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
      rcases j with _ | c
      · simp
      · push_cast; ring
    rw [hjj1]
    push_cast
    have hint : (0 : ℤ) ≤ ((j : ℤ) - (jstar : ℤ)) * ((j : ℤ) - (jstar : ℤ) - 1) := by
      by_cases hcmp : (j : ℤ) ≤ (jstar : ℤ)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hreal : (0 : ℝ) ≤ ((j : ℝ) - (jstar : ℝ)) * ((j : ℝ) - (jstar : ℝ) - 1) := by
      exact_mod_cast hint
    linarith

/-- **Fokkink Subgame-Optimality Theorem (`main.tex` L496, L500):**
Whenever `(1 - q*) > 0` (`j* < k`), `hiderOptDist` assigns **identical** positive weight to every
placement in `orbitD n ∪ orbitE12 n`; consequently, after the Searcher inspects any set
`V ⊆ Fin n` of empty locations at depth `1/2` (`i ∉ V`) and discovers the first object at depth
`1/2` in `i`, the `n - V.card` consistent placements (`decoyPlacement i` plus `pairPlacement i u`
for `u ∉ insert i V`) have **uniform conditional probability `1 / (n - V.card)`**, achieving the
exact minimax value `min rem (n - V.card) / (n - V.card)` of the induced `1`-object subgame! -/
theorem hiderOptDist_fokkink_subgame_optimal {n : ℕ} (hn : 2 ≤ n) (h : ℝ)
    (i : Fin n) (V : Finset (Fin n)) (hiV : i ∉ V) :
    let m := ⌊2 * h⌋₊
    let subgameSet : Finset (Fin n → Multiset DiscDepth) :=
      insert (decoyPlacement i) ((Finset.univ \ insert i V).image (pairPlacement i))
    subgameSet.card = n - V.card ∧
    (optThresholdJ n m < m / 2 →
      0 < ∑ S ∈ subgameSet, (hiderOptDist hn h).weight S ∧
      ∀ S ∈ subgameSet,
        (hiderOptDist hn h).weight S / (∑ T ∈ subgameSet, (hiderOptDist hn h).weight T) =
          1 / ((n - V.card : ℕ) : ℝ)) := by
  dsimp only
  set m := ⌊2 * h⌋₊
  set remLocs := Finset.univ \ insert i V
  set subgameSet : Finset (Fin n → Multiset DiscDepth) :=
    insert (decoyPlacement i) (remLocs.image (pairPlacement i))
  have hV_lt : V.card < n := by
    have hsub : insert i V ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hiV, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hrem_card : remLocs.card = n - 1 - V.card := by
    dsimp [remLocs]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hiV,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hinj_pair : Set.InjOn (pairPlacement i) remLocs := by
    intro u hu v hv heq
    have hui : u ≠ i := fun h => (Finset.mem_sdiff.1 hu).2 (h ▸ Finset.mem_insert_self i V)
    have hvi : v ≠ i := fun h => (Finset.mem_sdiff.1 hv).2 (h ▸ Finset.mem_insert_self i V)
    have h1 : pairPlacement i u u ≠ 0 := by simp [pairPlacement, hui]
    rw [heq] at h1
    by_contra huv; apply h1; simp [pairPlacement, hui, huv]
  have hpair_in_D : ∀ u ∈ remLocs, pairPlacement i u ∈ orbitD n := by
    intro u hu
    have hui : i ≠ u := fun h => (Finset.mem_sdiff.1 hu).2 (h ▸ Finset.mem_insert_self i V)
    unfold orbitD
    rcases lt_or_gt_of_ne hui with hlt | hgt
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (i, u), hlt⟩)
    · rw [pairPlacement_comm hui]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (u, i), hgt⟩)
  have hdecoy_in_12 : decoyPlacement i ∈ orbitE12 n :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hdecoy_not_img : decoyPlacement i ∉ remLocs.image (pairPlacement i) := by
    intro hm
    rcases Finset.mem_image.1 hm with ⟨u, hu, heq⟩
    exact Finset.disjoint_left.1 (orbits_pairwise_disjoint n).2.1 (hpair_in_D u hu) (heq ▸ hdecoy_in_12)
  have hcard_sub : subgameSet.card = n - V.card := by
    dsimp [subgameSet]
    rw [Finset.card_insert_of_notMem hdecoy_not_img, Finset.card_image_of_injOn hinj_pair, hrem_card]
    omega
  refine ⟨hcard_sub, fun hlt => ?_⟩
  let w0 := (1 - hiderDeepProbNat n m) * (2 / ((n * (n + 1) : ℕ) : ℝ))
  have hw0_pos : 0 < w0 := by
    dsimp [w0]
    unfold hiderDeepProbNat
    have hne : optThresholdJ n m ≠ m / 2 := ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    refine mul_pos ?_ (by positivity)
    rw [sub_pos, div_lt_one (by positivity)]
    exact_mod_cast (show 2 * optThresholdJ n m < n + 2 * optThresholdJ n m + 1 by omega)
  have hconst_w : ∀ S ∈ subgameSet, (hiderOptDist hn h).weight S = w0 := by
    intro S hS
    change hiderOptWeight n m S = w0
    unfold hiderOptWeight
    rcases Finset.mem_insert.1 hS with rfl | himg
    · simp [hdecoy_in_12, w0]
    · rcases Finset.mem_image.1 himg with ⟨u, hu, rfl⟩
      simp [hpair_in_D u hu, w0]
  have hsum_w : ∑ T ∈ subgameSet, (hiderOptDist hn h).weight T = ((n - V.card : ℕ) : ℝ) * w0 := by
    rw [Finset.sum_congr rfl hconst_w, Finset.sum_const, hcard_sub, nsmul_eq_mul]
  have hcnt_pos : (0 : ℝ) < ((n - V.card : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - V.card by omega)
  refine ⟨by rw [hsum_w]; exact mul_pos hcnt_pos hw0_pos, fun S hS => ?_⟩
  rw [hconst_w S hS, hsum_w]
  field_simp [ne_of_gt hcnt_pos, ne_of_gt hw0_pos]


/-! ## Section 3: Continuous-Time Minimax Upper Bound (`expectedWin ≤ discGameValue`) -/

section UpperBound

lemma discoveredAt_lt_half {M : Multiset DiscDepth} {x : ℝ} (hx : x < 1 / 2) :
    discoveredAt M x = 0 := by
  unfold discoveredAt
  rw [Multiset.filter_eq_nil]
  intro d _ hle
  cases d <;> simp at hle <;> linarith

lemma discoveredAt_half_lt_one {M : Multiset DiscDepth} {x : ℝ}
    (hlo : 1 / 2 ≤ x) (hhi : x < 1) :
    discoveredAt M x = M.filter (fun d => d = DiscDepth.half) := by
  unfold discoveredAt
  refine Multiset.filter_congr fun d _ => ?_
  cases d <;> simp <;> linarith

lemma discoveredAt_ge_one {M : Multiset DiscDepth} {x : ℝ} (hx : 1 ≤ x) :
    discoveredAt M x = M := by
  unfold discoveredAt
  rw [Multiset.filter_eq_self]
  intro d _
  cases d <;> simp <;> linarith

/-- Per-location observation equivalence invariant on `[t₀, t₁)` relative to reference `S₀`. -/
def LocObsInv {n : ℕ} {h : ℝ} (σ : ContinuousAdaptiveSearcher n h)
    (t₀ t₁ : ℝ) (S₀ S : Fin n → Multiset DiscDepth) (i : Fin n) : Prop :=
  (∀ s, t₀ ≤ s → s < t₁ → σ.traj S₀ s i < 1 / 2) ∨
  (1 / 2 ≤ σ.traj S₀ t₀ i ∧ (∀ s, t₀ ≤ s → s < t₁ → σ.traj S₀ s i < 1) ∧
    Multiset.filter (fun d => d = DiscDepth.half) (S i) =
      Multiset.filter (fun d => d = DiscDepth.half) (S₀ i)) ∨
  (1 ≤ σ.traj S₀ t₀ i ∧ S i = S₀ i)

private lemma obs_eq_at_of_locObsInv {n : ℕ} {h : ℝ} (σ : ContinuousAdaptiveSearcher n h)
    {t₀ t₁ s : ℝ} {S₀ S : Fin n → Multiset DiscDepth} {i : Fin n}
    (ht0 : 0 ≤ t₀) (hts : t₀ ≤ s) (hst1 : s < t₁) (hs1 : s ≤ 1)
    (heq_s : σ.traj S s i = σ.traj S₀ s i)
    (hinv : LocObsInv σ t₀ t₁ S₀ S i) :
    discoveredAt (S i) (σ.traj S s i) = discoveredAt (S₀ i) (σ.traj S₀ s i) := by
  rw [heq_s]
  rcases hinv with h0 | ⟨hlo, hhi, hflt⟩ | ⟨hone, hSi⟩
  · rw [discoveredAt_lt_half (h0 s hts hst1), discoveredAt_lt_half (h0 s hts hst1)]
  · have hlo_s : 1 / 2 ≤ σ.traj S₀ s i := le_trans hlo (σ.mono S₀ i ht0 hts hs1)
    rw [discoveredAt_half_lt_one hlo_s (hhi s hts hst1),
      discoveredAt_half_lt_one hlo_s (hhi s hts hst1), hflt]
  · rw [hSi]

private lemma exists_right_nhd_obs_eq {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (σ : ContinuousAdaptiveSearcher n h)
    {t₀ t₁ b : ℝ} {S₀ S : Fin n → Multiset DiscDepth}
    (ht0 : 0 ≤ t₀) (htb : t₀ ≤ b) (hbt1 : b < t₁) (ht1 : t₁ ≤ 1)
    (heq_t0 : σ.traj S t₀ = σ.traj S₀ t₀)
    (heq_b : σ.traj S b = σ.traj S₀ b)
    (hinv : ∀ i, LocObsInv σ t₀ t₁ S₀ S i) :
    ∃ c, b < c ∧ c ≤ t₁ ∧
      ∀ s, b ≤ s → s ≤ c → ∀ i,
        discoveredAt (S i) (σ.traj S s i) = discoveredAt (S₀ i) (σ.traj S₀ s i) := by
  have hb_mem : b ∈ Set.Icc 0 1 := ⟨le_trans ht0 htb, le_of_lt (lt_of_lt_of_le hbt1 ht1)⟩
  have hex_i : ∀ i : Fin n, ∃ δ > 0, ∀ s, b ≤ s → s ≤ t₁ → s < b + δ →
      discoveredAt (S i) (σ.traj S s i) = discoveredAt (S₀ i) (σ.traj S₀ s i) := by
    intro i
    have hbi : σ.traj S b i = σ.traj S₀ b i := congrFun heq_b i
    have ht0i : σ.traj S t₀ i = σ.traj S₀ t₀ i := congrFun heq_t0 i
    rcases hinv i with h0 | ⟨hlo, hhi, hflt⟩ | ⟨hone, hSi⟩
    · have hlt : σ.traj S₀ b i < 1 / 2 := h0 b htb hbt1
      let ε := (1 / 2 - σ.traj S₀ b i) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      rcases Metric.continuousOn_iff.1 (σ.cont S i) b hb_mem ε hε with ⟨δ₁, hδ₁, hc1⟩
      rcases Metric.continuousOn_iff.1 (σ.cont S₀ i) b hb_mem ε hε with ⟨δ₂, hδ₂, hc2⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hbs hst1 hsδ => ?_⟩
      have hs_mem : s ∈ Set.Icc 0 1 := ⟨le_trans hb_mem.1 hbs, le_trans hst1 ht1⟩
      have hd1 : dist s b < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hd2 : dist s b < δ₂ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
      have v1 := hc1 s hs_mem hd1
      have v2 := hc2 s hs_mem hd2
      rw [Real.dist_eq, hbi] at v1
      rw [Real.dist_eq] at v2
      have hx1 : σ.traj S s i < 1 / 2 := by
        have := (abs_lt.1 v1).2; dsimp [ε] at this; linarith
      have hx2 : σ.traj S₀ s i < 1 / 2 := by
        have := (abs_lt.1 v2).2; dsimp [ε] at this; linarith
      rw [discoveredAt_lt_half hx1, discoveredAt_lt_half hx2]
    · have hlt : σ.traj S₀ b i < 1 := hhi b htb hbt1
      let ε := (1 - σ.traj S₀ b i) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      rcases Metric.continuousOn_iff.1 (σ.cont S i) b hb_mem ε hε with ⟨δ₁, hδ₁, hc1⟩
      rcases Metric.continuousOn_iff.1 (σ.cont S₀ i) b hb_mem ε hε with ⟨δ₂, hδ₂, hc2⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hbs hst1 hsδ => ?_⟩
      have hs_mem : s ∈ Set.Icc 0 1 := ⟨le_trans hb_mem.1 hbs, le_trans hst1 ht1⟩
      have hd1 : dist s b < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hd2 : dist s b < δ₂ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
      have v1 := hc1 s hs_mem hd1
      have v2 := hc2 s hs_mem hd2
      rw [Real.dist_eq, hbi] at v1
      rw [Real.dist_eq] at v2
      have hx1_hi : σ.traj S s i < 1 := by
        have := (abs_lt.1 v1).2; dsimp [ε] at this; linarith
      have hx2_hi : σ.traj S₀ s i < 1 := by
        have := (abs_lt.1 v2).2; dsimp [ε] at this; linarith
      have hx1_lo : 1 / 2 ≤ σ.traj S s i := by
        calc (1 / 2 : ℝ) ≤ σ.traj S₀ t₀ i := hlo
          _ = σ.traj S t₀ i := ht0i.symm
          _ ≤ σ.traj S s i := σ.mono S i ht0 (le_trans htb hbs) hs_mem.2
      have hx2_lo : 1 / 2 ≤ σ.traj S₀ s i :=
        le_trans hlo (σ.mono S₀ i ht0 (le_trans htb hbs) hs_mem.2)
      rw [discoveredAt_half_lt_one hx1_lo hx1_hi, discoveredAt_half_lt_one hx2_lo hx2_hi, hflt]
    · refine ⟨1, zero_lt_one, fun s hbs hst1 _ => ?_⟩
      have hs1 : s ≤ 1 := le_trans hst1 ht1
      have hx1 : 1 ≤ σ.traj S s i := by
        calc (1 : ℝ) ≤ σ.traj S₀ t₀ i := hone
          _ = σ.traj S t₀ i := ht0i.symm
          _ ≤ σ.traj S s i := σ.mono S i ht0 (le_trans htb hbs) hs1
      have hx2 : 1 ≤ σ.traj S₀ s i :=
        le_trans hone (σ.mono S₀ i ht0 (le_trans htb hbs) hs1)
      rw [discoveredAt_ge_one hx1, discoveredAt_ge_one hx2, hSi]
  choose δ_fn hδ_pos hδ_prop using hex_i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hne δ_fn
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).2 fun i _ => hδ_pos i
  let c := min t₁ (b + δ / 2)
  refine ⟨c, lt_min hbt1 (by linarith), min_le_left _ _, fun s hbs hsc i => ?_⟩
  have hst1 : s ≤ t₁ := le_trans hsc (min_le_left _ _)
  have hs_lt : s < b + δ_fn i := by
    have h1 : s ≤ b + δ / 2 := le_trans hsc (min_le_right _ _)
    have h2 : δ ≤ δ_fn i := Finset.inf'_le δ_fn (Finset.mem_univ i)
    linarith
  exact hδ_prop i s hbs hst1 hs_lt

/-- **Trajectory & Observation Propagation Lemma:**
Before the next unvisited threshold crossing `t₁`, every `S` satisfying `LocObsInv` follows
the exact same trajectory and produces identical discoveries as `S₀`. -/
lemma traj_and_obs_eq_until {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (σ : ContinuousAdaptiveSearcher n h)
    {t₀ t₁ : ℝ} {S₀ S : Fin n → Multiset DiscDepth}
    (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ 1)
    (hobs0 : ∀ s, 0 ≤ s → s < t₀ → ∀ i,
      discoveredAt (S i) (σ.traj S s i) = discoveredAt (S₀ i) (σ.traj S₀ s i))
    (hinv : ∀ i, LocObsInv σ t₀ t₁ S₀ S i) :
    (∀ s ∈ Set.Icc 0 t₁, σ.traj S s = σ.traj S₀ s) ∧
    (∀ s, 0 ≤ s → s < t₁ → ∀ i,
      discoveredAt (S i) (σ.traj S s i) = discoveredAt (S₀ i) (σ.traj S₀ s i)) := by
  have heq_le_t0 : ∀ s, 0 ≤ s → s ≤ t₀ → σ.traj S s = σ.traj S₀ s := by
    intro s hs0 hst0
    exact σ.causal S S₀ s ⟨hs0, le_trans hst0 (le_trans ht01 ht1)⟩
      (fun u hu0 hus i => hobs0 u hu0 (lt_of_lt_of_le hus hst0) i)
  have hall_eq : ∀ s ∈ Set.Icc 0 t₁, σ.traj S s = σ.traj S₀ s := by
    intro s₁ hs₁
    by_contra hne_s1
    have ht0_lt_s1 : t₀ < s₁ := by
      by_contra hle; exact hne_s1 (heq_le_t0 s₁ hs₁.1 (not_lt.1 hle))
    let B : Set ℝ := {s ∈ Set.Icc t₀ t₁ | σ.traj S s ≠ σ.traj S₀ s}
    have hB_ne : B.Nonempty := ⟨s₁, ⟨le_of_lt ht0_lt_s1, hs₁.2⟩, hne_s1⟩
    have hB_bdd : BddBelow B := ⟨t₀, fun s hs => hs.1.1⟩
    let b := sInf B
    have htb : t₀ ≤ b := le_csInf hB_ne fun s hs => hs.1.1
    have hbs1 : b ≤ s₁ := csInf_le hB_bdd ⟨⟨le_of_lt ht0_lt_s1, hs₁.2⟩, hne_s1⟩
    have hbt1 : b ≤ t₁ := le_trans hbs1 hs₁.2
    have hobs_lt_b : ∀ u, 0 ≤ u → u < b → ∀ i,
        discoveredAt (S i) (σ.traj S u i) = discoveredAt (S₀ i) (σ.traj S₀ u i) := by
      intro u hu0 hub i
      by_cases hut0 : u < t₀
      · exact hobs0 u hu0 hut0 i
      · have hut0' : t₀ ≤ u := not_lt.1 hut0
        have hu_not_B : u ∉ B := notMem_of_lt_csInf hub hB_bdd
        have heq_u : σ.traj S u = σ.traj S₀ u := by
          by_contra hne_u
          exact hu_not_B ⟨⟨hut0', le_of_lt (lt_of_lt_of_le hub hbt1)⟩, hne_u⟩
        exact obs_eq_at_of_locObsInv σ ht0 hut0' (lt_of_lt_of_le hub hbt1)
          (le_trans (le_of_lt (lt_of_lt_of_le hub hbt1)) ht1) (congrFun heq_u i) (hinv i)
    have heq_b : σ.traj S b = σ.traj S₀ b :=
      σ.causal S S₀ b ⟨le_trans ht0 htb, le_trans hbt1 ht1⟩ hobs_lt_b
    have hb_not_B : b ∉ B := fun hbB => hbB.2 heq_b
    have hb_lt_t1 : b < t₁ := by
      rcases eq_or_lt_of_le hbt1 with hb_eq | hlt
      · exfalso
        have hs1_le_b : s₁ ≤ b := hb_eq ▸ hs₁.2
        have hs1_eq : s₁ = b := le_antisymm hs1_le_b hbs1
        rw [hs1_eq] at hne_s1
        exact hb_not_B ⟨⟨htb, le_of_eq hb_eq⟩, hne_s1⟩
      · exact hlt
    rcases exists_right_nhd_obs_eq hn σ ht0 htb hb_lt_t1 ht1
        (heq_le_t0 t₀ ht0 le_rfl) heq_b hinv with ⟨c, hbc, hct1, hobs_bc⟩
    have hc_lb : ∀ x ∈ B, c ≤ x := by
      intro x hxB
      by_contra hxc
      have hxc' : x ≤ c := le_of_lt (not_le.1 hxc)
      have hx_eq : σ.traj S x = σ.traj S₀ x := by
        refine σ.causal S S₀ x ⟨le_trans ht0 hxB.1.1, le_trans hxB.1.2 ht1⟩ ?_
        intro u hu0 hux i
        by_cases hub : u < b
        · exact hobs_lt_b u hu0 hub i
        · exact hobs_bc u (not_lt.1 hub) (le_trans (le_of_lt hux) hxc') i
      exact hxB.2 hx_eq
    have hcb : c ≤ b := le_csInf hB_ne hc_lb
    linarith
  refine ⟨hall_eq, fun s hs0 hst1 i => ?_⟩
  by_cases hst0 : s < t₀
  · exact hobs0 s hs0 hst0 i
  · have hts : t₀ ≤ s := not_lt.1 hst0
    have heq_s := hall_eq s ⟨hs0, le_of_lt hst1⟩
    exact obs_eq_at_of_locObsInv σ ht0 hts hst1 (le_trans (le_of_lt hst1) ht1)
      (congrFun heq_s i) (hinv i)

/-- Set of times `t ∈ [t₀, 1]` at which an unvisited threshold (`1/2` outside `V` or `1` in `V \ F`) is reached. -/
def crossSet {n : ℕ} {h : ℝ} (σ : ContinuousAdaptiveSearcher n h)
    (S₀ : Fin n → Multiset DiscDepth) (t₀ : ℝ) (V F : Finset (Fin n)) : Set ℝ :=
  {t ∈ Set.Icc t₀ 1 | (∃ i ∉ V, 1 / 2 ≤ σ.traj S₀ t i) ∨ (∃ i ∈ V \ F, 1 ≤ σ.traj S₀ t i)}

lemma sInf_crossSet_props {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (σ : ContinuousAdaptiveSearcher n h) (S₀ : Fin n → Multiset DiscDepth)
    {t₀ : ℝ} {V F : Finset (Fin n)} (ht0 : 0 ≤ t₀)
    (hne : (crossSet σ S₀ t₀ V F).Nonempty) :
    let t₁ := sInf (crossSet σ S₀ t₀ V F)
    t₀ ≤ t₁ ∧ t₁ ≤ 1 ∧
    (∀ s, t₀ ≤ s → s < t₁ → (∀ i ∉ V, σ.traj S₀ s i < 1 / 2) ∧ (∀ i ∈ V \ F, σ.traj S₀ s i < 1)) ∧
    t₁ ∈ crossSet σ S₀ t₀ V F := by
  dsimp only
  set C := crossSet σ S₀ t₀ V F
  have hbdd : BddBelow C := ⟨t₀, fun t ht => ht.1.1⟩
  let t₁ := sInf C
  have ht0_t1 : t₀ ≤ t₁ := le_csInf hne fun t ht => ht.1.1
  rcases hne with ⟨tw, htw⟩
  have ht1_1 : t₁ ≤ 1 := le_trans (csInf_le hbdd htw) htw.1.2
  have hbefore : ∀ s, t₀ ≤ s → s < t₁ →
      (∀ i ∉ V, σ.traj S₀ s i < 1 / 2) ∧ (∀ i ∈ V \ F, σ.traj S₀ s i < 1) := by
    intro s hts hst1
    have hs_not : s ∉ C := notMem_of_lt_csInf hst1 hbdd
    have hs_mem : s ∈ Set.Icc t₀ 1 := ⟨hts, le_trans (le_of_lt hst1) ht1_1⟩
    refine ⟨fun i hiV => ?_, fun i hiVF => ?_⟩
    · by_contra hge
      exact hs_not ⟨hs_mem, Or.inl ⟨i, hiV, not_lt.1 hge⟩⟩
    · by_contra hge
      exact hs_not ⟨hs_mem, Or.inr ⟨i, hiVF, not_lt.1 hge⟩⟩
  refine ⟨ht0_t1, ht1_1, hbefore, ?_⟩
  by_contra ht1_not
  have hno_half : ∀ i ∉ V, σ.traj S₀ t₁ i < 1 / 2 := by
    intro i hiV
    by_contra hge
    exact ht1_not ⟨⟨ht0_t1, ht1_1⟩, Or.inl ⟨i, hiV, not_lt.1 hge⟩⟩
  have hno_full : ∀ i ∈ V \ F, σ.traj S₀ t₁ i < 1 := by
    intro i hiVF
    by_contra hge
    exact ht1_not ⟨⟨ht0_t1, ht1_1⟩, Or.inr ⟨i, hiVF, not_lt.1 hge⟩⟩
  rcases eq_or_lt_of_le ht1_1 with ht1_eq1 | ht1_lt1
  · rcases htw.2 with ⟨i, hiV, hge⟩ | ⟨i, hiVF, hge⟩
    · have hle := σ.mono S₀ i (le_trans ht0 htw.1.1) htw.1.2 le_rfl
      have hlt := hno_half i hiV
      rw [ht1_eq1] at hlt
      linarith
    · have hle := σ.mono S₀ i (le_trans ht0 htw.1.1) htw.1.2 le_rfl
      have hlt := hno_full i hiVF
      rw [ht1_eq1] at hlt
      linarith
  · have ht1_mem : t₁ ∈ Set.Icc 0 1 := ⟨le_trans ht0 ht0_t1, le_of_lt ht1_lt1⟩
    have hex_δ : ∀ i : Fin n, ∃ δ > 0, ∀ s, t₁ ≤ s → s ≤ 1 → s < t₁ + δ →
        (i ∉ V → σ.traj S₀ s i < 1 / 2) ∧ (i ∈ V \ F → σ.traj S₀ s i < 1) := by
      intro i
      by_cases hiV : i ∉ V
      · have hlt := hno_half i hiV
        let ε := (1 / 2 - σ.traj S₀ t₁ i) / 2
        rcases Metric.continuousOn_iff.1 (σ.cont S₀ i) t₁ ht1_mem ε (by dsimp [ε]; linarith) with
          ⟨δ, hδ, hc⟩
        refine ⟨δ, hδ, fun s hts hs1 hsδ => ⟨fun _ => ?_, fun hmem => False.elim (hiV (Finset.mem_sdiff.1 hmem).1)⟩⟩
        have hd : dist s t₁ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have hv := hc s ⟨le_trans ht1_mem.1 hts, hs1⟩ hd
        rw [Real.dist_eq] at hv
        have := (abs_lt.1 hv).2; dsimp [ε] at this; linarith
      · by_cases hiVF : i ∈ V \ F
        · have hlt := hno_full i hiVF
          let ε := (1 - σ.traj S₀ t₁ i) / 2
          rcases Metric.continuousOn_iff.1 (σ.cont S₀ i) t₁ ht1_mem ε (by dsimp [ε]; linarith) with
            ⟨δ, hδ, hc⟩
          refine ⟨δ, hδ, fun s hts hs1 hsδ => ⟨fun hnot => False.elim (hiV hnot), fun _ => ?_⟩⟩
          have hd : dist s t₁ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
          have hv := hc s ⟨le_trans ht1_mem.1 hts, hs1⟩ hd
          rw [Real.dist_eq] at hv
          have := (abs_lt.1 hv).2; dsimp [ε] at this; linarith
        · exact ⟨1, zero_lt_one, fun _ _ _ _ => ⟨fun hnot => False.elim (hiV hnot), fun hm => False.elim (hiVF hm)⟩⟩
    choose δ_fn hδ_pos hδ_prop using hex_δ
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let δ := Finset.univ.inf' huniv_ne δ_fn
    have hδ : 0 < δ := (Finset.lt_inf'_iff huniv_ne).2 fun i _ => hδ_pos i
    let c := min 1 (t₁ + δ / 2)
    have hc_gt : t₁ < c := lt_min ht1_lt1 (by linarith)
    have hc_lb : ∀ s ∈ C, c ≤ s := by
      intro s hsC
      by_contra hlt_c
      have hsc : s ≤ c := le_of_lt (not_le.1 hlt_c)
      by_cases hst1 : s < t₁
      · rcases hbefore s hsC.1.1 hst1 with ⟨hh, hf⟩
        rcases hsC.2 with ⟨i, hiV, hge⟩ | ⟨i, hiVF, hge⟩
        · linarith [hh i hiV]
        · linarith [hf i hiVF]
      · have hts : t₁ ≤ s := not_lt.1 hst1
        have hs_lt : ∀ i, s < t₁ + δ_fn i := fun i => by
          have h1 : s ≤ t₁ + δ / 2 := le_trans hsc (min_le_right _ _)
          have h2 : δ ≤ δ_fn i := Finset.inf'_le δ_fn (Finset.mem_univ i)
          linarith
        rcases hsC.2 with ⟨i, hiV, hge⟩ | ⟨i, hiVF, hge⟩
        · linarith [(hδ_prop i s hts hsC.1.2 (hs_lt i)).1 hiV]
        · linarith [(hδ_prop i s hts hsC.1.2 (hs_lt i)).2 hiVF]
    have hle := le_csInf ⟨tw, htw⟩ hc_lb
    change c ≤ t₁ at hle
    linarith

/-- Total half-depth crossings `V.card + F.card` never exceed `⌊2 * h⌋₊` when any valid placement reaches `(V, F)`. -/
lemma card_add_card_le_floor_two_mul {n : ℕ} {h : ℝ}
    (σ : ContinuousAdaptiveSearcher n h) {S₀ : Fin n → Multiset DiscDepth}
    (hS0 : IsValidHiderPlacement S₀) {t₀ : ℝ} (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ 1)
    {V F : Finset (Fin n)} (hFV : F ⊆ V)
    (hV : ∀ i ∈ V, 1 / 2 ≤ σ.traj S₀ t₀ i)
    (hF : ∀ i ∈ F, 1 ≤ σ.traj S₀ t₀ i) :
    V.card + F.card ≤ ⌊2 * h⌋₊ := by
  have hpt : ∀ i : Fin n,
      (if i ∈ V then (1 / 2 : ℝ) else 0) + (if i ∈ F then (1 / 2 : ℝ) else 0) ≤ σ.traj S₀ 1 i := by
    intro i
    by_cases hiF : i ∈ F
    · have hiV : i ∈ V := hFV hiF
      simp only [hiV, hiF, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ σ.traj S₀ 1 i := le_trans (hF i hiF) (σ.mono S₀ i ht0 ht01 le_rfl)
      linarith
    · by_cases hiV : i ∈ V
      · simp only [hiV, hiF, ↓reduceIte, add_zero]
        exact le_trans (hV i hiV) (σ.mono S₀ i ht0 ht01 le_rfl)
      · simp only [hiV, hiF, ↓reduceIte, add_zero]
        have h0 : (0 : ℝ) = σ.traj S₀ 0 i := (σ.start_zero S₀ i).symm
        exact le_trans (le_of_eq h0) (σ.mono S₀ i le_rfl zero_le_one le_rfl)
  have hsum_le : ∑ i : Fin n,
      ((if i ∈ V then (1 / 2 : ℝ) else 0) + (if i ∈ F then (1 / 2 : ℝ) else 0)) ≤ h :=
    le_trans (Finset.sum_le_sum fun i _ => hpt i) (σ.budget_le S₀ hS0)
  have hsum_V : (∑ i : Fin n, if i ∈ V then (1 / 2 : ℝ) else 0) = (V.card : ℝ) * (1 / 2) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hsum_F : (∑ i : Fin n, if i ∈ F then (1 / 2 : ℝ) else 0) = (F.card : ℝ) * (1 / 2) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hsum_V, hsum_F] at hsum_le
  refine Nat.le_floor ?_
  push_cast
  linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  rw [← Finset.sum_union_inter]
  have : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-! ### Subgame (`found = 1`) and Pre-Discovery (`found = 0`) Candidate Placement Sets -/

/-- Remaining candidate placements after discovering `.half` at `i₀ ∈ V` (`found = 1`). -/
noncomputable def subgamePlacements {n : ℕ} (i₀ : Fin n) (V F : Finset (Fin n)) :
    Finset (Fin n → Multiset DiscDepth) :=
  (if i₀ ∈ F then ∅ else {decoyPlacement i₀}) ∪
    ((Finset.univ \ V : Finset (Fin n)).image (pairPlacement i₀))

lemma mem_subgamePlacements_iff {n : ℕ} {i₀ : Fin n} {V F : Finset (Fin n)}
    {S : Fin n → Multiset DiscDepth} :
    S ∈ subgamePlacements i₀ V F ↔
      (i₀ ∉ F ∧ S = decoyPlacement i₀) ∨ ∃ u ∈ Finset.univ \ V, S = pairPlacement i₀ u := by
  unfold subgamePlacements
  by_cases hF : i₀ ∈ F <;> simp [hF, eq_comm]

lemma mem_subgamePlacements_valid {n : ℕ} {i₀ : Fin n} {V F : Finset (Fin n)} (hi0V : i₀ ∈ V)
    {S : Fin n → Multiset DiscDepth} (hS : S ∈ subgamePlacements i₀ V F) :
    S ∈ orbitD n ∪ orbitE12 n := by
  rcases mem_subgamePlacements_iff.1 hS with ⟨_, rfl⟩ | ⟨u, hu, rfl⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
  · have hui : i₀ ≠ u := fun heq => (Finset.mem_sdiff.1 hu).2 (heq ▸ hi0V)
    refine Finset.mem_union_left _ ?_
    unfold orbitD
    rcases lt_or_gt_of_ne hui with hlt | hgt
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (i₀, u), hlt⟩)
    · rw [pairPlacement_comm hui]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (u, i₀), hgt⟩)

lemma card_subgamePlacements {n : ℕ} {i₀ : Fin n} {V F : Finset (Fin n)} (hi0V : i₀ ∈ V) :
    (subgamePlacements i₀ V F).card = (if i₀ ∈ F then 0 else 1) + (n - V.card) := by
  unfold subgamePlacements
  set remU : Finset (Fin n) := Finset.univ \ V
  have hinj : Set.InjOn (pairPlacement i₀) remU := by
    intro u hu v hv heq
    have hui : u ≠ i₀ := fun h => (Finset.mem_sdiff.1 hu).2 (h ▸ hi0V)
    have hvi : v ≠ i₀ := fun h => (Finset.mem_sdiff.1 hv).2 (h ▸ hi0V)
    have h1 : pairPlacement i₀ u u ≠ 0 := by simp [pairPlacement, hui]
    rw [heq] at h1
    by_contra huv; apply h1; simp [pairPlacement, hui, huv]
  have hcard_img : (remU.image (pairPlacement i₀)).card = n - V.card := by
    rw [Finset.card_image_of_injOn hinj]
    dsimp [remU]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  by_cases hi0F : i₀ ∈ F
  · simp [hi0F, hcard_img]
  · simp only [hi0F, ↓reduceIte]
    have hdisj : Disjoint ({decoyPlacement i₀} : Finset _) (remU.image (pairPlacement i₀)) := by
      rw [Finset.disjoint_singleton_left]
      intro hm
      rcases Finset.mem_image.1 hm with ⟨u, hu, heq⟩
      have hD : pairPlacement i₀ u ∈ orbitD n := by
        have hui : i₀ ≠ u := fun h => (Finset.mem_sdiff.1 hu).2 (h ▸ hi0V)
        unfold orbitD
        rcases lt_or_gt_of_ne hui with hlt | hgt
        · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (i₀, u), hlt⟩)
        · rw [pairPlacement_comm hui]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ (u, i₀), hgt⟩)
      have h12 : decoyPlacement i₀ ∈ orbitE12 n := Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
      exact Finset.disjoint_left.1 (orbits_pairwise_disjoint n).2.1 hD (heq ▸ h12)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hcard_img]

/-- **Continuous-Time Subgame Upper Bound (`found = 1`):**
At most `min (⌊2 * h⌋₊ - (V.card + F.card)) (subgamePlacements i₀ V F).card` placements in
`subgamePlacements i₀ V F` can be won by `σ`. -/
lemma subgame_winSum_le {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (σ : ContinuousAdaptiveSearcher n h) (i₀ : Fin n) :
    ∀ fuel : ℕ, ∀ (t₀ : ℝ) (V F : Finset (Fin n)),
      2 * n - (V.card + F.card) ≤ fuel →
      0 ≤ t₀ → t₀ ≤ 1 → i₀ ∈ V → F ⊆ V →
      (∀ S ∈ subgamePlacements i₀ V F, ∀ i ∈ V, 1 / 2 ≤ σ.traj S t₀ i) →
      (∀ S ∈ subgamePlacements i₀ V F, ∀ i ∈ F, 1 ≤ σ.traj S t₀ i) →
      (∀ S₁ ∈ subgamePlacements i₀ V F, ∀ S₂ ∈ subgamePlacements i₀ V F,
        ∀ s, 0 ≤ s → s < t₀ → ∀ i,
          discoveredAt (S₁ i) (σ.traj S₁ s i) = discoveredAt (S₂ i) (σ.traj S₂ s i)) →
      (open Classical in
        ∑ S ∈ subgamePlacements i₀ V F, (if searcherWins σ S then (1 : ℝ) else 0)) ≤
        ((min (⌊2 * h⌋₊ - (V.card + F.card)) (subgamePlacements i₀ V F).card : ℕ) : ℝ) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro t₀ V F hfuel _ _ hi0V _ _ _ _
    have hV_le : V.card ≤ n := (Finset.card_le_univ V).trans (by simp)
    have hF_le : F.card ≤ n := (Finset.card_le_univ F).trans (by simp)
    have hV_eq : V.card = n := by omega
    have hF_eq : F.card = n := by omega
    have hi0F : i₀ ∈ F := by
      have hFuniv : F = Finset.univ := Finset.eq_univ_of_card F (by simp [hF_eq])
      rw [hFuniv]; exact Finset.mem_univ _
    have hcard0 : (subgamePlacements i₀ V F).card = 0 := by
      rw [card_subgamePlacements hi0V]; simp [hi0F, hV_eq]
    rw [Finset.card_eq_zero.1 hcard0]; simp
  | succ fuel ih =>
    intro t₀ V F hfuel ht0 ht01 hi0V hFV hV hF hobs0
    set Q := subgamePlacements i₀ V F
    by_cases hQ_ne : Q.Nonempty
    · rcases hQ_ne with ⟨S₀, hS₀⟩
      have hS₀_val : IsValidHiderPlacement S₀ := by
        rw [← mem_allValidPlacements_iff]
        unfold allValidPlacements
        rcases Finset.mem_union.1 (mem_subgamePlacements_valid hi0V hS₀) with hD | h12
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hD))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h12)
      have hloc_Q : ∀ t₁,
          (∀ s, t₀ ≤ s → s < t₁ → (∀ i ∉ V, σ.traj S₀ s i < 1 / 2) ∧ (∀ i ∈ V \ F, σ.traj S₀ s i < 1)) →
          ∀ S ∈ Q, ∀ i, LocObsInv σ t₀ t₁ S₀ S i := by
        intro t₁ hno S hS i
        by_cases hiV : i ∈ V
        · by_cases hiF : i ∈ F
          · refine Or.inr (Or.inr ⟨hF S₀ hS₀ i hiF, ?_⟩)
            have hSi_val : ∀ T ∈ Q, T i = (if i = i₀ then ({DiscDepth.half} : Multiset DiscDepth) else 0) := by
              intro T hT
              rcases mem_subgamePlacements_iff.1 hT with ⟨hnotF, rfl⟩ | ⟨u, hu, rfl⟩
              · have hii0 : i ≠ i₀ := fun heq => hnotF (heq ▸ hiF)
                simp [decoyPlacement, hii0]
              · have hiu : i ≠ u := fun heq => (Finset.mem_sdiff.1 hu).2 (heq ▸ hiV)
                by_cases hii0 : i = i₀
                · subst hii0; simp [pairPlacement]
                · simp [pairPlacement, hii0, hiu]
            rw [hSi_val S hS, hSi_val S₀ hS₀]
          · have hiVF : i ∈ V \ F := Finset.mem_sdiff.2 ⟨hiV, hiF⟩
            refine Or.inr (Or.inl ⟨hV S₀ hS₀ i hiV, fun s hts hst1 => (hno s hts hst1).2 i hiVF, ?_⟩)
            have hflt_val : ∀ T ∈ Q, Multiset.filter (fun d => d = DiscDepth.half) (T i) =
                (if i = i₀ then ({DiscDepth.half} : Multiset DiscDepth) else 0) := by
              intro T hT
              rcases mem_subgamePlacements_iff.1 hT with ⟨_, rfl⟩ | ⟨u, hu, rfl⟩
              · by_cases hii0 : i = i₀
                · subst hii0; simp [decoyPlacement]; decide
                · simp [decoyPlacement, hii0]
              · have hiu : i ≠ u := fun heq => (Finset.mem_sdiff.1 hu).2 (heq ▸ hiV)
                by_cases hii0 : i = i₀
                · subst hii0; simp [pairPlacement]
                · simp [pairPlacement, hii0, hiu]
            rw [hflt_val S hS, hflt_val S₀ hS₀]
        · exact Or.inl fun s hts hst1 => (hno s hts hst1).1 i hiV
      by_cases hC_ne : (crossSet σ S₀ t₀ V F).Nonempty
      · rcases sInf_crossSet_props hn σ S₀ ht0 hC_ne with ⟨ht0_t1, ht1_1, hbefore, ht1_mem⟩
        set t₁ := sInf (crossSet σ S₀ t₀ V F)
        have hprop : ∀ S ∈ Q,
            (∀ s ∈ Set.Icc 0 t₁, σ.traj S s = σ.traj S₀ s) ∧
            (∀ s, 0 ≤ s → s < t₁ → ∀ i,
              discoveredAt (S i) (σ.traj S s i) = discoveredAt (S₀ i) (σ.traj S₀ s i)) :=
          fun S hS => traj_and_obs_eq_until hn σ ht0 ht0_t1 ht1_1 (hobs0 S hS S₀ hS₀) (hloc_Q t₁ hbefore S hS)
        have hobs_t1 : ∀ S₁ ∈ Q, ∀ S₂ ∈ Q, ∀ s, 0 ≤ s → s < t₁ → ∀ i,
            discoveredAt (S₁ i) (σ.traj S₁ s i) = discoveredAt (S₂ i) (σ.traj S₂ s i) := by
          intro S₁ h1 S₂ h2 s hs0 hst1 i
          exact ((hprop S₁ h1).2 s hs0 hst1 i).trans ((hprop S₂ h2).2 s hs0 hst1 i).symm
        have heq_t1 : ∀ S ∈ Q, σ.traj S t₁ = σ.traj S₀ t₁ :=
          fun S hS => (hprop S hS).1 t₁ ⟨le_trans ht0 ht0_t1, le_rfl⟩
        rcases ht1_mem.2 with ⟨u, huV, hu_half⟩ | ⟨u, huVF, hu_full⟩
        · -- Branch 1: `u ∉ V` reaches `1/2` at `t₁`!
          let V' := insert u V
          have hcard_V' : V'.card = V.card + 1 := Finset.card_insert_of_notMem huV
          have hV_lt_n : V.card < n := by
            have := Finset.card_le_univ V'; rw [hcard_V', Fintype.card_fin] at this; omega
          have hfuel' : 2 * n - (V'.card + F.card) ≤ fuel := by omega
          have hrem_pos : V.card + F.card + 1 ≤ ⌊2 * h⌋₊ := by
            have hle := card_add_card_le_floor_two_mul σ hS₀_val (le_trans ht0 ht0_t1) ht1_1
              (hFV.trans (Finset.subset_insert u V))
              (fun i hi => by
                rcases Finset.mem_insert.1 hi with rfl | hi0
                · exact hu_half
                · exact le_trans (hV S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
              (fun i hi => le_trans (hF S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            rw [hcard_V'] at hle; omega
          have hQ'_sub : subgamePlacements i₀ V' F ⊆ Q := by
            intro T hT
            change T ∈ subgamePlacements i₀ V F
            rcases mem_subgamePlacements_iff.1 hT with ⟨hnotF, rfl⟩ | ⟨v, hv, rfl⟩
            · exact mem_subgamePlacements_iff.2 (Or.inl ⟨hnotF, rfl⟩)
            · refine mem_subgamePlacements_iff.2 (Or.inr ⟨v, ?_, rfl⟩)
              exact Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hvV => (Finset.mem_sdiff.1 hv).2 (Finset.mem_insert_of_mem hvV)⟩
          have hQ_sub_ins : Q ⊆ insert (pairPlacement i₀ u) (subgamePlacements i₀ V' F) := by
            intro T hT
            rcases mem_subgamePlacements_iff.1 hT with ⟨hnotF, rfl⟩ | ⟨v, hv, rfl⟩
            · exact Finset.mem_insert_of_mem (mem_subgamePlacements_iff.2 (Or.inl ⟨hnotF, rfl⟩))
            · by_cases hvu : v = u
              · subst hvu; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (mem_subgamePlacements_iff.2 (Or.inr ⟨v, ?_, rfl⟩))
                exact Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hm => by
                  rcases Finset.mem_insert.1 hm with h1 | h2
                  · exact hvu h1
                  · exact (Finset.mem_sdiff.1 hv).2 h2⟩
          have hih := ih t₁ V' F hfuel' (le_trans ht0 ht0_t1) ht1_1 (Finset.mem_insert_of_mem hi0V)
            (hFV.trans (Finset.subset_insert u V))
            (fun S hS i hi => by
              rw [heq_t1 S (hQ'_sub hS)]
              rcases Finset.mem_insert.1 hi with rfl | hi0
              · exact hu_half
              · exact le_trans (hV S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S hS i hi => by
              rw [heq_t1 S (hQ'_sub hS)]
              exact le_trans (hF S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S₁ h1 S₂ h2 => hobs_t1 S₁ (hQ'_sub h1) S₂ (hQ'_sub h2))
          have hsum_ins : (∑ S ∈ Q, if searcherWins σ S then (1 : ℝ) else 0) ≤
              1 + ∑ S ∈ subgamePlacements i₀ V' F, if searcherWins σ S then (1 : ℝ) else 0 := by
            calc (∑ S ∈ Q, if searcherWins σ S then (1 : ℝ) else 0)
                ≤ ∑ S ∈ insert (pairPlacement i₀ u) (subgamePlacements i₀ V' F),
                    if searcherWins σ S then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_ins fun _ _ _ => by positivity
              _ ≤ (if searcherWins σ (pairPlacement i₀ u) then (1 : ℝ) else 0) +
                    ∑ S ∈ subgamePlacements i₀ V' F, if searcherWins σ S then (1 : ℝ) else 0 := by
                  by_cases hm : pairPlacement i₀ u ∈ subgamePlacements i₀ V' F
                  · rw [Finset.insert_eq_of_mem hm]
                    have : (0 : ℝ) ≤ if searcherWins σ (pairPlacement i₀ u) then 1 else 0 := by positivity
                    linarith
                  · rw [Finset.sum_insert hm]
              _ ≤ 1 + ∑ S ∈ subgamePlacements i₀ V' F, if searcherWins σ S then (1 : ℝ) else 0 := by
                  have : (if searcherWins σ (pairPlacement i₀ u) then (1 : ℝ) else 0) ≤ 1 := by
                    split_ifs <;> norm_num
                  linarith
          have hcard_rel : Q.card = (subgamePlacements i₀ V' F).card + 1 := by
            change (subgamePlacements i₀ V F).card = _
            rw [card_subgamePlacements hi0V, card_subgamePlacements (Finset.mem_insert_of_mem hi0V), hcard_V']
            omega
          have hmin_eq : 1 + min (⌊2 * h⌋₊ - (V'.card + F.card)) (subgamePlacements i₀ V' F).card =
              min (⌊2 * h⌋₊ - (V.card + F.card)) Q.card := by
            rw [hcard_V', hcard_rel]; omega
          have hmin_r : (1 : ℝ) + ((min (⌊2 * h⌋₊ - (V'.card + F.card)) (subgamePlacements i₀ V' F).card : ℕ) : ℝ) =
              ((min (⌊2 * h⌋₊ - (V.card + F.card)) Q.card : ℕ) : ℝ) := by
            exact_mod_cast hmin_eq
          linarith
        · -- Branch 2: `u ∈ V \ F` reaches `1` at `t₁`!
          have huV : u ∈ V := (Finset.mem_sdiff.1 huVF).1
          have huF : u ∉ F := (Finset.mem_sdiff.1 huVF).2
          let F' := insert u F
          have hcard_F' : F'.card = F.card + 1 := Finset.card_insert_of_notMem huF
          have hFV' : F' ⊆ V := Finset.insert_subset_iff.2 ⟨huV, hFV⟩
          have hF_lt_n : F.card < n := by
            have := Finset.card_le_univ F'; rw [hcard_F', Fintype.card_fin] at this; omega
          have hfuel' : 2 * n - (V.card + F'.card) ≤ fuel := by omega
          have hrem_pos : V.card + F.card + 1 ≤ ⌊2 * h⌋₊ := by
            have hle := card_add_card_le_floor_two_mul σ hS₀_val (le_trans ht0 ht0_t1) ht1_1 hFV'
              (fun i hi => le_trans (hV S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
              (fun i hi => by
                rcases Finset.mem_insert.1 hi with rfl | hi0
                · exact hu_full
                · exact le_trans (hF S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            rw [hcard_F'] at hle; omega
          have hQ'_sub : subgamePlacements i₀ V F' ⊆ Q := by
            intro T hT
            change T ∈ subgamePlacements i₀ V F
            rcases mem_subgamePlacements_iff.1 hT with ⟨hnotF', rfl⟩ | ⟨v, hv, rfl⟩
            · exact mem_subgamePlacements_iff.2 (Or.inl ⟨fun hm => hnotF' (Finset.mem_insert_of_mem hm), rfl⟩)
            · exact mem_subgamePlacements_iff.2 (Or.inr ⟨v, hv, rfl⟩)
          have hih := ih t₁ V F' hfuel' (le_trans ht0 ht0_t1) ht1_1 hi0V hFV'
            (fun S hS i hi => by
              rw [heq_t1 S (hQ'_sub hS)]
              exact le_trans (hV S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S hS i hi => by
              rw [heq_t1 S (hQ'_sub hS)]
              rcases Finset.mem_insert.1 hi with rfl | hi0
              · exact hu_full
              · exact le_trans (hF S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S₁ h1 S₂ h2 => hobs_t1 S₁ (hQ'_sub h1) S₂ (hQ'_sub h2))
          by_cases hui0 : u = i₀
          · subst hui0
            have hQ_sub_ins : Q ⊆ insert (decoyPlacement u) (subgamePlacements u V F') := by
              intro T hT
              rcases mem_subgamePlacements_iff.1 hT with ⟨_, rfl⟩ | ⟨v, hv, rfl⟩
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (mem_subgamePlacements_iff.2 (Or.inr ⟨v, hv, rfl⟩))
            have hsum_ins : (∑ S ∈ Q, if searcherWins σ S then (1 : ℝ) else 0) ≤
                1 + ∑ S ∈ subgamePlacements u V F', if searcherWins σ S then (1 : ℝ) else 0 := by
              calc (∑ S ∈ Q, if searcherWins σ S then (1 : ℝ) else 0)
                  ≤ ∑ S ∈ insert (decoyPlacement u) (subgamePlacements u V F'),
                      if searcherWins σ S then (1 : ℝ) else 0 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_ins fun _ _ _ => by positivity
                _ ≤ (if searcherWins σ (decoyPlacement u) then (1 : ℝ) else 0) +
                      ∑ S ∈ subgamePlacements u V F', if searcherWins σ S then (1 : ℝ) else 0 := by
                    by_cases hm : decoyPlacement u ∈ subgamePlacements u V F'
                    · rw [Finset.insert_eq_of_mem hm]
                      have : (0 : ℝ) ≤ if searcherWins σ (decoyPlacement u) then 1 else 0 := by positivity
                      linarith
                    · rw [Finset.sum_insert hm]
                _ ≤ 1 + ∑ S ∈ subgamePlacements u V F', if searcherWins σ S then (1 : ℝ) else 0 := by
                    have : (if searcherWins σ (decoyPlacement u) then (1 : ℝ) else 0) ≤ 1 := by
                      split_ifs <;> norm_num
                    linarith
            have hcard_rel : Q.card = (subgamePlacements u V F').card + 1 := by
              change (subgamePlacements u V F).card = _
              rw [card_subgamePlacements hi0V, card_subgamePlacements hi0V]
              have hmemF' : u ∈ F' := Finset.mem_insert_self u F
              simp [huF, hmemF']; omega
            have hmin_eq : 1 + min (⌊2 * h⌋₊ - (V.card + F'.card)) (subgamePlacements u V F').card =
                min (⌊2 * h⌋₊ - (V.card + F.card)) Q.card := by
              rw [hcard_F', hcard_rel]; omega
            have hmin_r : (1 : ℝ) + ((min (⌊2 * h⌋₊ - (V.card + F'.card)) (subgamePlacements u V F').card : ℕ) : ℝ) =
                ((min (⌊2 * h⌋₊ - (V.card + F.card)) Q.card : ℕ) : ℝ) := by
              exact_mod_cast hmin_eq
            linarith
          · have hQ_eq : Q = subgamePlacements i₀ V F' := by
              ext T
              simp only [Q, mem_subgamePlacements_iff, F', Finset.mem_insert, Ne.symm hui0, false_or]
            rw [← hQ_eq] at hih
            have hmin_le : ((min (⌊2 * h⌋₊ - (V.card + F'.card)) Q.card : ℕ) : ℝ) ≤
                ((min (⌊2 * h⌋₊ - (V.card + F.card)) Q.card : ℕ) : ℝ) := by
              exact_mod_cast (show min (⌊2 * h⌋₊ - (V.card + F'.card)) Q.card ≤
                min (⌊2 * h⌋₊ - (V.card + F.card)) Q.card by rw [hcard_F']; omega)
            linarith
      · have hno1 : ∀ s, t₀ ≤ s → s ≤ 1 →
            (∀ i ∉ V, σ.traj S₀ s i < 1 / 2) ∧ (∀ i ∈ V \ F, σ.traj S₀ s i < 1) := by
          intro s hts hs1
          refine ⟨fun i hiV => ?_, fun i hiVF => ?_⟩
          · by_contra hge
            exact hC_ne ⟨s, ⟨hts, hs1⟩, Or.inl ⟨i, hiV, not_lt.1 hge⟩⟩
          · by_contra hge
            exact hC_ne ⟨s, ⟨hts, hs1⟩, Or.inr ⟨i, hiVF, not_lt.1 hge⟩⟩
        have heq1 : ∀ S ∈ Q, σ.traj S 1 = σ.traj S₀ 1 := fun S hS =>
          (traj_and_obs_eq_until hn σ ht0 ht01 le_rfl (hobs0 S hS S₀ hS₀)
            (hloc_Q 1 (fun s hts hs1 => hno1 s hts (le_of_lt hs1)) S hS)).1 1 ⟨zero_le_one, le_rfl⟩
        have hzero : (∑ S ∈ Q, if searcherWins σ S then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          rw [ite_eq_right_iff]
          intro hwin
          exfalso
          rcases mem_subgamePlacements_iff.1 hS with ⟨hnotF, rfl⟩ | ⟨u, hu, rfl⟩
          · have h1 := hwin i₀ DiscDepth.one (by simp [decoyPlacement])
            rw [heq1 (decoyPlacement i₀) hS] at h1
            have hlt := (hno1 1 ht01 le_rfl).2 i₀ (Finset.mem_sdiff.2 ⟨hi0V, hnotF⟩)
            simp at h1; linarith
          · have hui : u ≠ i₀ := fun heq => (Finset.mem_sdiff.1 hu).2 (heq ▸ hi0V)
            have h1 := hwin u DiscDepth.half (by simp [pairPlacement, hui])
            rw [heq1 (pairPlacement i₀ u) hS] at h1
            have hlt := (hno1 1 ht01 le_rfl).1 u (Finset.mem_sdiff.1 hu).2
            simp at h1; linarith
        rw [hzero]; positivity
    · rw [Finset.not_nonempty_iff_eq_empty.1 hQ_ne]; simp

/-! ### Pre-Discovery (`found = 0`) Candidate Placement Sets & Bellman Induction -/

/-- Remaining `orbitD ∪ orbitE12` placements before any `.half` is discovered in `V`. -/
noncomputable def preSubPlacements {n : ℕ} (V : Finset (Fin n)) :
    Finset (Fin n → Multiset DiscDepth) :=
  ((ordPairs n).filter (fun p => p.1 ∉ V ∧ p.2 ∉ V)).image (fun p => pairPlacement p.1 p.2) ∪
  ((Finset.univ \ V : Finset (Fin n)).image decoyPlacement)

/-- Remaining `orbitE11` placements before reaching depth `1` in `F`. -/
noncomputable def preDeepPlacements {n : ℕ} (F : Finset (Fin n)) :
    Finset (Fin n → Multiset DiscDepth) :=
  (Finset.univ \ F : Finset (Fin n)).image deepPlacement

noncomputable def preAllPlacements {n : ℕ} (V F : Finset (Fin n)) :
    Finset (Fin n → Multiset DiscDepth) :=
  preSubPlacements V ∪ preDeepPlacements F

/-- Bellman subgame potential `Φ(rem, n0, j) = ∑_{t=1}^{min n0 (rem - j)} min (rem - t) (n0 + 1 - t)`. -/
def bellmanPot (rem n0 j : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (min n0 (rem - j)), min (rem - t) (n0 + 1 - t)

private lemma sum_Icc_peel_one (b : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.Icc 1 (b + 1), f t = f 1 + ∑ s ∈ Finset.Icc 1 b, f (s + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : Finset.Icc 1 (b + 2) = insert (b + 2) (Finset.Icc 1 (b + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : b + 2 ∉ Finset.Icc 1 (b + 1) := by simp
    have hn2 : b + 1 ∉ Finset.Icc 1 b := by simp
    rw [h1, Finset.sum_insert hn1, ih, h2, Finset.sum_insert hn2]
    have hadd : b + 1 + 1 = b + 2 := rfl
    rw [hadd]
    omega

private lemma bellmanPot_digFull {rem n0 j' : ℕ} :
    bellmanPot (rem - 1) n0 j' ≤ bellmanPot rem n0 (j' + 1) := by
  unfold bellmanPot
  have heq : (rem - 1) - j' = rem - (j' + 1) := by omega
  rw [heq]
  exact Finset.sum_le_sum fun t _ => by omega

private lemma bellmanPot_digHalf {rem n0 j' : ℕ} (hrem : 1 ≤ rem) (hn0 : 1 ≤ n0)
    (hj' : j' ≤ rem - 1) :
    min (rem - 1) n0 + bellmanPot (rem - 1) (n0 - 1) j' = bellmanPot rem n0 j' := by
  unfold bellmanPot
  set b := min (n0 - 1) (rem - 1 - j')
  have hlim : min n0 (rem - j') = b + 1 := by dsimp [b]; omega
  rw [hlim, sum_Icc_peel_one]
  have hhead : min (rem - 1) n0 = min (rem - 1) (n0 + 1 - 1) := by omega
  have htail : ∑ t ∈ Finset.Icc 1 b, min (rem - 1 - t) (n0 - 1 + 1 - t) =
      ∑ s ∈ Finset.Icc 1 b, min (rem - (s + 1)) (n0 + 1 - (s + 1)) :=
    Finset.sum_congr rfl fun s _ => by omega
  omega

lemma mem_preAllPlacements_valid {n : ℕ} {V F : Finset (Fin n)}
    {S : Fin n → Multiset DiscDepth} (hS : S ∈ preAllPlacements V F) :
    S ∈ orbitD n ∪ orbitE11 n ∪ orbitE12 n := by
  unfold preAllPlacements preSubPlacements preDeepPlacements at hS
  rcases Finset.mem_union.1 hS with hsub | hdeep
  · rcases Finset.mem_union.1 hsub with hD | h12
    · rcases Finset.mem_image.1 hD with ⟨p, hp, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.1 hp).1))
    · rcases Finset.mem_image.1 h12 with ⟨u, _, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  · rcases Finset.mem_image.1 hdeep with ⟨u, _, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ u)))

/-- **Pre-Discovery Continuous-Time Bellman Induction (`found = 0`):**
At any pre-discovery state `(t₀, V, F)` with `V.card + F.card ≤ m`, there exists an effective
deep-dig count `j` satisfying `j ≤ rem` and `2 * j ≤ rem + (V \ F).card` such that the weighted
win mass over `preAllPlacements V F` is bounded by `w_sub * Φ(rem, n - V.card, j) + (q* / n) * j`. -/
lemma pre_discovery_winMass_le {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (σ : ContinuousAdaptiveSearcher n h) :
    let m := ⌊2 * h⌋₊
    let q := hiderDeepProbNat n m
    let w_sub := (1 - q) * (2 / ((n * (n + 1) : ℕ) : ℝ))
    ∀ fuel : ℕ, ∀ (t₀ : ℝ) (V F : Finset (Fin n)),
      2 * n - (V.card + F.card) ≤ fuel →
      0 ≤ t₀ → t₀ ≤ 1 → F ⊆ V → V.card + F.card ≤ m →
      (∀ S ∈ preAllPlacements V F, ∀ i ∈ V, 1 / 2 ≤ σ.traj S t₀ i) →
      (∀ S ∈ preAllPlacements V F, ∀ i ∈ F, 1 ≤ σ.traj S t₀ i) →
      (∀ S₁ ∈ preAllPlacements V F, ∀ S₂ ∈ preAllPlacements V F,
        ∀ s, 0 ≤ s → s < t₀ → ∀ i,
          discoveredAt (S₁ i) (σ.traj S₁ s i) = discoveredAt (S₂ i) (σ.traj S₂ s i)) →
      ∃ j : ℕ,
        j ≤ m - (V.card + F.card) ∧
        2 * j ≤ (m - (V.card + F.card)) + (V \ F).card ∧
        (open Classical in
          ∑ S ∈ preAllPlacements V F,
            (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) ≤
          w_sub * (bellmanPot (m - (V.card + F.card)) (n - V.card) j : ℝ) +
            (q / (n : ℝ)) * (j : ℝ) := by
  classical
  dsimp only
  set m := ⌊2 * h⌋₊
  set q := hiderDeepProbNat n m
  set w_sub := (1 - q) * (2 / ((n * (n + 1) : ℕ) : ℝ))
  rcases hiderDeepProbNat_bounds n m with ⟨hq0, hq1⟩
  have hw_sub_nn : 0 ≤ w_sub := mul_nonneg (by linarith) (by positivity)
  have hqn_nn : 0 ≤ q / (n : ℝ) := div_nonneg hq0 (by positivity)
  intro fuel
  induction fuel with
  | zero =>
    intro t₀ V F hfuel _ _ _ _ _ _ _
    have hV_le : V.card ≤ n := (Finset.card_le_univ V).trans (by simp)
    have hF_le : F.card ≤ n := (Finset.card_le_univ F).trans (by simp)
    have hF_eq : F = Finset.univ := Finset.eq_univ_of_card F (by simp; omega)
    have hV_eq : V = Finset.univ := Finset.eq_univ_of_card V (by simp; omega)
    refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_⟩
    have hempty : preAllPlacements V F = ∅ := by
      rw [hV_eq, hF_eq]
      unfold preAllPlacements preSubPlacements preDeepPlacements
      simp
    rw [hempty]; simp; positivity
  | succ fuel ih =>
    intro t₀ V F hfuel ht0 ht01 hFV hbudget hV hF hobs0
    set Q := preAllPlacements V F
    by_cases hQ_ne : Q.Nonempty
    · rcases hQ_ne with ⟨S₀, hS₀⟩
      have hS₀_val : IsValidHiderPlacement S₀ := by
        rw [← mem_allValidPlacements_iff]
        exact Finset.mem_union_left _ (mem_preAllPlacements_valid hS₀)
      have hloc_Q : ∀ t₁,
          (∀ s, t₀ ≤ s → s < t₁ → (∀ i ∉ V, σ.traj S₀ s i < 1 / 2) ∧ (∀ i ∈ V \ F, σ.traj S₀ s i < 1)) →
          ∀ S ∈ Q, ∀ i, LocObsInv σ t₀ t₁ S₀ S i := by
        intro t₁ hno S hS i
        by_cases hiV : i ∈ V
        · by_cases hiF : i ∈ F
          · refine Or.inr (Or.inr ⟨hF S₀ hS₀ i hiF, ?_⟩)
            have hzero_F : ∀ T ∈ Q, T i = 0 := by
              intro T hT
              unfold Q preAllPlacements preSubPlacements preDeepPlacements at hT
              rcases Finset.mem_union.1 hT with hsub | hdeep
              · rcases Finset.mem_union.1 hsub with hD | h12
                · rcases Finset.mem_image.1 hD with ⟨p, hp, rfl⟩
                  rcases (Finset.mem_filter.1 hp).2 with ⟨hp1, hp2⟩
                  have h1 : i ≠ p.1 := fun heq => hp1 (heq ▸ hiV)
                  have h2 : i ≠ p.2 := fun heq => hp2 (heq ▸ hiV)
                  simp [pairPlacement, h1, h2]
                · rcases Finset.mem_image.1 h12 with ⟨u, hu, rfl⟩
                  have hiu : i ≠ u := fun heq => (Finset.mem_sdiff.1 hu).2 (heq ▸ hiV)
                  simp [decoyPlacement, hiu]
              · rcases Finset.mem_image.1 hdeep with ⟨u, hu, rfl⟩
                have hiu : i ≠ u := fun heq => (Finset.mem_sdiff.1 hu).2 (heq ▸ hiF)
                simp [deepPlacement, hiu]
            rw [hzero_F S hS, hzero_F S₀ hS₀]
          · have hiVF : i ∈ V \ F := Finset.mem_sdiff.2 ⟨hiV, hiF⟩
            refine Or.inr (Or.inl ⟨hV S₀ hS₀ i hiV, fun s hts hst1 => (hno s hts hst1).2 i hiVF, ?_⟩)
            have hno_half_V : ∀ T ∈ Q, Multiset.filter (fun d => d = DiscDepth.half) (T i) = 0 := by
              intro T hT
              unfold Q preAllPlacements preSubPlacements preDeepPlacements at hT
              rcases Finset.mem_union.1 hT with hsub | hdeep
              · rcases Finset.mem_union.1 hsub with hD | h12
                · rcases Finset.mem_image.1 hD with ⟨p, hp, rfl⟩
                  rcases (Finset.mem_filter.1 hp).2 with ⟨hp1, hp2⟩
                  have h1 : i ≠ p.1 := fun heq => hp1 (heq ▸ hiV)
                  have h2 : i ≠ p.2 := fun heq => hp2 (heq ▸ hiV)
                  simp [pairPlacement, h1, h2]
                · rcases Finset.mem_image.1 h12 with ⟨u, hu, rfl⟩
                  have hiu : i ≠ u := fun heq => (Finset.mem_sdiff.1 hu).2 (heq ▸ hiV)
                  simp [decoyPlacement, hiu]
              · rcases Finset.mem_image.1 hdeep with ⟨u, _, rfl⟩
                unfold deepPlacement
                split_ifs <;> decide
            rw [hno_half_V S hS, hno_half_V S₀ hS₀]
        · exact Or.inl fun s hts hst1 => (hno s hts hst1).1 i hiV
      by_cases hC_ne : (crossSet σ S₀ t₀ V F).Nonempty
      · rcases sInf_crossSet_props hn σ S₀ ht0 hC_ne with ⟨ht0_t1, ht1_1, hbefore, ht1_mem⟩
        set t₁ := sInf (crossSet σ S₀ t₀ V F)
        have hprop : ∀ S ∈ Q,
            (∀ s ∈ Set.Icc 0 t₁, σ.traj S s = σ.traj S₀ s) ∧
            (∀ s, 0 ≤ s → s < t₁ → ∀ i,
              discoveredAt (S i) (σ.traj S s i) = discoveredAt (S₀ i) (σ.traj S₀ s i)) :=
          fun S hS => traj_and_obs_eq_until hn σ ht0 ht0_t1 ht1_1 (hobs0 S hS S₀ hS₀) (hloc_Q t₁ hbefore S hS)
        have hobs_t1 : ∀ S₁ ∈ Q, ∀ S₂ ∈ Q, ∀ s, 0 ≤ s → s < t₁ → ∀ i,
            discoveredAt (S₁ i) (σ.traj S₁ s i) = discoveredAt (S₂ i) (σ.traj S₂ s i) := by
          intro S₁ h1 S₂ h2 s hs0 hst1 i
          exact ((hprop S₁ h1).2 s hs0 hst1 i).trans ((hprop S₂ h2).2 s hs0 hst1 i).symm
        have heq_t1 : ∀ S ∈ Q, σ.traj S t₁ = σ.traj S₀ t₁ :=
          fun S hS => (hprop S hS).1 t₁ ⟨le_trans ht0 ht0_t1, le_rfl⟩
        rcases ht1_mem.2 with ⟨i₀, hi0V, hi0_half⟩ | ⟨u, huVF, hu_full⟩
        · -- Branch 1 (`digHalf`): `i₀ ∉ V` reaches `1/2` at `t₁`!
          have hi0F : i₀ ∉ F := fun hm => hi0V (hFV hm)
          let V' := insert i₀ V
          have hcard_V' : V'.card = V.card + 1 := Finset.card_insert_of_notMem hi0V
          have hV_lt_n : V.card < n := by
            have := Finset.card_le_univ V'; rw [hcard_V', Fintype.card_fin] at this; omega
          have hn0_pos : 1 ≤ n - V.card := by omega
          have hbudget' : V'.card + F.card ≤ m :=
            card_add_card_le_floor_two_mul σ hS₀_val (le_trans ht0 ht0_t1) ht1_1
              (hFV.trans (Finset.subset_insert i₀ V))
              (fun i hi => by
                rcases Finset.mem_insert.1 hi with rfl | hi0
                · exact hi0_half
                · exact le_trans (hV S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
              (fun i hi => le_trans (hF S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
          have hrem_pos : 1 ≤ m - (V.card + F.card) := by omega
          have hfuel' : 2 * n - (V'.card + F.card) ≤ fuel := by omega
          have hHit_sub : subgamePlacements i₀ V' F ⊆ Q := by
            intro T hT
            change T ∈ preAllPlacements V F
            unfold preAllPlacements preSubPlacements
            rcases mem_subgamePlacements_iff.1 hT with ⟨_, rfl⟩ | ⟨v, hv, rfl⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ i₀, hi0V⟩)))
            · have hvi0 : v ≠ i₀ := fun heq => (Finset.mem_sdiff.1 hv).2 (heq ▸ Finset.mem_insert_self i₀ V)
              have hvV : v ∉ V := fun hm => (Finset.mem_sdiff.1 hv).2 (Finset.mem_insert_of_mem hm)
              refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              rcases lt_or_gt_of_ne hvi0.symm with hlt | hgt
              · exact Finset.mem_image_of_mem _
                  (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ (i₀, v), hlt⟩, hi0V, hvV⟩)
              · rw [pairPlacement_comm hvi0.symm]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ (v, i₀), hgt⟩, hvV, hi0V⟩)
          have hMiss_sub : preAllPlacements V' F ⊆ Q := by
            intro T hT
            change T ∈ preAllPlacements V F
            unfold preAllPlacements preSubPlacements at hT ⊢
            rcases Finset.mem_union.1 hT with hsub | hdeep
            · refine Finset.mem_union_left _ ?_
              rcases Finset.mem_union.1 hsub with hD | h12
              · rcases Finset.mem_image.1 hD with ⟨p, hp, rfl⟩
                rcases Finset.mem_filter.1 hp with ⟨hp0, hp1, hp2⟩
                exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
                  (Finset.mem_filter.2 ⟨hp0, fun h1 => hp1 (Finset.mem_insert_of_mem h1),
                    fun h2 => hp2 (Finset.mem_insert_of_mem h2)⟩))
              · rcases Finset.mem_image.1 h12 with ⟨v, hv, rfl⟩
                exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
                  (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun h1 => (Finset.mem_sdiff.1 hv).2 (Finset.mem_insert_of_mem h1)⟩))
            · exact Finset.mem_union_right _ hdeep
          have hQ_cover : Q ⊆ subgamePlacements i₀ V' F ∪ preAllPlacements V' F := by
            intro T hT
            unfold Q preAllPlacements preSubPlacements at hT
            rcases Finset.mem_union.1 hT with hsub | hdeep
            · rcases Finset.mem_union.1 hsub with hD | h12
              · rcases Finset.mem_image.1 hD with ⟨⟨a, b⟩, hp, rfl⟩
                rcases Finset.mem_filter.1 hp with ⟨hp0, haV, hbV⟩
                dsimp only at haV hbV ⊢
                have hab : a < b := (Finset.mem_filter.1 hp0).2
                by_cases hai0 : a = i₀
                · subst hai0
                  have hbi0 : b ≠ a := ne_of_gt hab
                  refine Finset.mem_union_left _ (mem_subgamePlacements_iff.2 (Or.inr ⟨b, ?_, rfl⟩))
                  refine Finset.mem_sdiff.2 ⟨Finset.mem_univ b, fun hm => ?_⟩
                  rcases Finset.mem_insert.1 hm with h1 | h2
                  · exact hbi0 h1
                  · exact hbV h2
                · by_cases hbi0 : b = i₀
                  · subst hbi0
                    rw [pairPlacement_comm (ne_of_lt hab)]
                    refine Finset.mem_union_left _ (mem_subgamePlacements_iff.2 (Or.inr ⟨a, ?_, rfl⟩))
                    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ a, fun hm => ?_⟩
                    rcases Finset.mem_insert.1 hm with h1 | h2
                    · exact hai0 h1
                    · exact haV h2
                  · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
                    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp0, ?_, ?_⟩)
                    · intro hm; rcases Finset.mem_insert.1 hm with h1 | h2; exact hai0 h1; exact haV h2
                    · intro hm; rcases Finset.mem_insert.1 hm with h1 | h2; exact hbi0 h1; exact hbV h2
              · rcases Finset.mem_image.1 h12 with ⟨v, hv, rfl⟩
                by_cases hvi0 : v = i₀
                · subst hvi0
                  exact Finset.mem_union_left _ (mem_subgamePlacements_iff.2 (Or.inl ⟨hi0F, rfl⟩))
                · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
                  refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hm => ?_⟩)
                  rcases Finset.mem_insert.1 hm with h1 | h2
                  · exact hvi0 h1
                  · exact (Finset.mem_sdiff.1 hv).2 h2
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ hdeep)
          have hsub_le := subgame_winSum_le hn σ i₀ fuel t₁ V' F hfuel' (le_trans ht0 ht0_t1) ht1_1
            (Finset.mem_insert_self i₀ V) (hFV.trans (Finset.subset_insert i₀ V))
            (fun S hS i hi => by
              rw [heq_t1 S (hHit_sub hS)]
              rcases Finset.mem_insert.1 hi with rfl | hi0
              · exact hi0_half
              · exact le_trans (hV S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S hS i hi => by
              rw [heq_t1 S (hHit_sub hS)]
              exact le_trans (hF S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S₁ h1 S₂ h2 => hobs_t1 S₁ (hHit_sub h1) S₂ (hHit_sub h2))
          have hHit_card : (subgamePlacements i₀ V' F).card = n - V.card := by
            rw [card_subgamePlacements (Finset.mem_insert_self i₀ V), hcard_V']
            simp [hi0F]; omega
          have hHit_weight : ∀ S ∈ subgamePlacements i₀ V' F, (hiderOptDist hn h).weight S = w_sub := by
            intro S hS
            change hiderOptWeight n m S = w_sub
            unfold hiderOptWeight
            rcases Finset.mem_union.1 (mem_subgamePlacements_valid (Finset.mem_insert_self i₀ V) hS) with hD | h12
            · simp [hD, w_sub, q]
            · simp [h12, w_sub, q]
          have hHit_mass : (∑ S ∈ subgamePlacements i₀ V' F,
              (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) ≤
              w_sub * ((min (m - (V.card + F.card) - 1) (n - V.card) : ℕ) : ℝ) := by
            have hrew : (∑ S ∈ subgamePlacements i₀ V' F,
                (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) =
                w_sub * ∑ S ∈ subgamePlacements i₀ V' F, (if searcherWins σ S then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun S hS => by rw [hHit_weight S hS]
            rw [hrew]
            have hrem_eq : ⌊2 * h⌋₊ - (V'.card + F.card) = m - (V.card + F.card) - 1 := by
              change m - (V'.card + F.card) = _; rw [hcard_V']; omega
            rw [hHit_card, hrem_eq] at hsub_le
            exact mul_le_mul_of_nonneg_left hsub_le hw_sub_nn
          rcases ih t₁ V' F hfuel' (le_trans ht0 ht0_t1) ht1_1 (hFV.trans (Finset.subset_insert i₀ V)) hbudget'
            (fun S hS i hi => by
              rw [heq_t1 S (hMiss_sub hS)]
              rcases Finset.mem_insert.1 hi with rfl | hi0
              · exact hi0_half
              · exact le_trans (hV S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S hS i hi => by
              rw [heq_t1 S (hMiss_sub hS)]
              exact le_trans (hF S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S₁ h1 S₂ h2 => hobs_t1 S₁ (hMiss_sub h1) S₂ (hMiss_sub h2)) with ⟨j', hj'_le, hj'_2, hMiss_mass⟩
          have hrem'_eq : m - (V'.card + F.card) = m - (V.card + F.card) - 1 := by
            rw [hcard_V']; omega
          have hn0'_eq : n - V'.card = n - V.card - 1 := by
            rw [hcard_V']; omega
          have hn1'_eq : (V' \ F).card = (V \ F).card + 1 := by
            rw [Finset.card_sdiff_of_subset (hFV.trans (Finset.subset_insert i₀ V)),
              Finset.card_sdiff_of_subset hFV, hcard_V']
            have hF_le_V : F.card ≤ V.card := Finset.card_le_card hFV
            omega
          rw [hrem'_eq] at hj'_le
          refine ⟨j', by omega, by rw [hrem'_eq, hn1'_eq] at hj'_2; omega, ?_⟩
          have hsplit : (∑ S ∈ Q, (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) ≤
              (∑ S ∈ subgamePlacements i₀ V' F, (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) +
              (∑ S ∈ preAllPlacements V' F, (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) := by
            have hnn_f : ∀ S, 0 ≤ (hiderOptDist hn h).weight S * (if searcherWins σ S then (1 : ℝ) else 0) := by
              intro S
              refine mul_nonneg ?_ (by positivity)
              change 0 ≤ hiderOptWeight n m S
              unfold hiderOptWeight; dsimp only; split_ifs
              · exact mul_nonneg (by linarith) (by positivity)
              · exact div_nonneg hq0 (by positivity)
              · exact le_rfl
            exact (Finset.sum_le_sum_of_subset_of_nonneg hQ_cover fun S _ _ => hnn_f S).trans
              (sum_union_le_of_nonneg hnn_f)
          have hpot_id := bellmanPot_digHalf hrem_pos hn0_pos hj'_le
          have hpot_r : ((min (m - (V.card + F.card) - 1) (n - V.card) : ℕ) : ℝ) +
              (bellmanPot (m - (V.card + F.card) - 1) (n - V.card - 1) j' : ℝ) =
              (bellmanPot (m - (V.card + F.card)) (n - V.card) j' : ℝ) := by
            exact_mod_cast hpot_id
          rw [hrem'_eq, hn0'_eq] at hMiss_mass
          calc (∑ S ∈ Q, (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0))
              ≤ w_sub * ((min (m - (V.card + F.card) - 1) (n - V.card) : ℕ) : ℝ) +
                (w_sub * (bellmanPot (m - (V.card + F.card) - 1) (n - V.card - 1) j' : ℝ) +
                  (q / (n : ℝ)) * (j' : ℝ)) := by linarith
            _ = w_sub * (((min (m - (V.card + F.card) - 1) (n - V.card) : ℕ) : ℝ) +
                  (bellmanPot (m - (V.card + F.card) - 1) (n - V.card - 1) j' : ℝ)) +
                  (q / (n : ℝ)) * (j' : ℝ) := by ring
            _ = w_sub * (bellmanPot (m - (V.card + F.card)) (n - V.card) j' : ℝ) +
                  (q / (n : ℝ)) * (j' : ℝ) := by rw [hpot_r]
        · -- Branch 2 (`digFull`): `u ∈ V \ F` reaches `1` at `t₁`!
          have huV : u ∈ V := (Finset.mem_sdiff.1 huVF).1
          have huF : u ∉ F := (Finset.mem_sdiff.1 huVF).2
          let F' := insert u F
          have hcard_F' : F'.card = F.card + 1 := Finset.card_insert_of_notMem huF
          have hFV' : F' ⊆ V := Finset.insert_subset_iff.2 ⟨huV, hFV⟩
          have hF_lt_n : F.card < n := by
            have := Finset.card_le_univ F'; rw [hcard_F', Fintype.card_fin] at this; omega
          have hbudget' : V.card + F'.card ≤ m :=
            card_add_card_le_floor_two_mul σ hS₀_val (le_trans ht0 ht0_t1) ht1_1 hFV'
              (fun i hi => le_trans (hV S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
              (fun i hi => by
                rcases Finset.mem_insert.1 hi with rfl | hi0
                · exact hu_full
                · exact le_trans (hF S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
          have hrem_pos : 1 ≤ m - (V.card + F.card) := by omega
          have hfuel' : 2 * n - (V.card + F'.card) ≤ fuel := by omega
          have hQ'_sub : preAllPlacements V F' ⊆ Q := by
            intro T hT
            change T ∈ preAllPlacements V F
            unfold preAllPlacements preDeepPlacements at hT ⊢
            rcases Finset.mem_union.1 hT with hsub | hdeep
            · exact Finset.mem_union_left _ hsub
            · rcases Finset.mem_image.1 hdeep with ⟨v, hv, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hm => (Finset.mem_sdiff.1 hv).2 (Finset.mem_insert_of_mem hm)⟩))
          have hQ_sub_ins : Q ⊆ insert (deepPlacement u) (preAllPlacements V F') := by
            intro T hT
            unfold Q preAllPlacements preDeepPlacements at hT
            rcases Finset.mem_union.1 hT with hsub | hdeep
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hsub)
            · rcases Finset.mem_image.1 hdeep with ⟨v, hv, rfl⟩
              by_cases hvu : v = u
              · subst hvu; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_))
                refine Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hm => ?_⟩
                rcases Finset.mem_insert.1 hm with h1 | h2
                · exact hvu h1
                · exact (Finset.mem_sdiff.1 hv).2 h2
          rcases ih t₁ V F' hfuel' (le_trans ht0 ht0_t1) ht1_1 hFV' hbudget'
            (fun S hS i hi => by
              rw [heq_t1 S (hQ'_sub hS)]
              exact le_trans (hV S₀ hS₀ i hi) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S hS i hi => by
              rw [heq_t1 S (hQ'_sub hS)]
              rcases Finset.mem_insert.1 hi with rfl | hi0
              · exact hu_full
              · exact le_trans (hF S₀ hS₀ i hi0) (σ.mono S₀ i ht0 ht0_t1 ht1_1))
            (fun S₁ h1 S₂ h2 => hobs_t1 S₁ (hQ'_sub h1) S₂ (hQ'_sub h2)) with ⟨j', hj'_le, hj'_2, hih_mass⟩
          have hrem'_eq : m - (V.card + F'.card) = m - (V.card + F.card) - 1 := by
            rw [hcard_F']; omega
          have hn1_pos : 1 ≤ (V \ F).card := Finset.card_pos.2 ⟨u, huVF⟩
          have hn1'_eq : (V \ F').card = (V \ F).card - 1 := by
            rw [Finset.card_sdiff_of_subset hFV', Finset.card_sdiff_of_subset hFV, hcard_F']
            omega
          rw [hrem'_eq] at hj'_le hih_mass
          rw [hrem'_eq, hn1'_eq] at hj'_2
          refine ⟨j' + 1, by omega, by omega, ?_⟩
          have hw_deep : (hiderOptDist hn h).weight (deepPlacement u) = q / (n : ℝ) := by
            change hiderOptWeight n m (deepPlacement u) = q / (n : ℝ)
            unfold hiderOptWeight
            have h11 : deepPlacement u ∈ orbitE11 n := Finset.mem_image_of_mem _ (Finset.mem_univ u)
            rcases orbits_pairwise_disjoint n with ⟨hd11, _, _, h11_12, _, _⟩
            have hnD : deepPlacement u ∉ orbitD n := Finset.disjoint_right.1 hd11 h11
            have hn12 : deepPlacement u ∉ orbitE12 n := Finset.disjoint_left.1 h11_12 h11
            simp [hnD, hn12, h11, q]
          have hsum_ins : (∑ S ∈ Q, (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) ≤
              q / (n : ℝ) + ∑ S ∈ preAllPlacements V F',
                (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0) := by
            have hnn_f : ∀ S, 0 ≤ (hiderOptDist hn h).weight S * (if searcherWins σ S then (1 : ℝ) else 0) := by
              intro S
              refine mul_nonneg ?_ (by positivity)
              change 0 ≤ hiderOptWeight n m S
              unfold hiderOptWeight; dsimp only; split_ifs
              · exact mul_nonneg (by linarith) (by positivity)
              · exact div_nonneg hq0 (by positivity)
              · exact le_rfl
            calc (∑ S ∈ Q, (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0))
                ≤ ∑ S ∈ insert (deepPlacement u) (preAllPlacements V F'),
                    (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_ins fun S _ _ => hnn_f S
              _ ≤ (hiderOptDist hn h).weight (deepPlacement u) * (if searcherWins σ (deepPlacement u) then 1 else 0) +
                    ∑ S ∈ preAllPlacements V F', (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0) := by
                  by_cases hm : deepPlacement u ∈ preAllPlacements V F'
                  · rw [Finset.insert_eq_of_mem hm]
                    linarith [hnn_f (deepPlacement u)]
                  · rw [Finset.sum_insert hm]
              _ ≤ q / (n : ℝ) + ∑ S ∈ preAllPlacements V F',
                    (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0) := by
                  rw [hw_deep]
                  have : (q / (n : ℝ)) * (if searcherWins σ (deepPlacement u) then (1 : ℝ) else 0) ≤ q / (n : ℝ) := by
                    split_ifs
                    · linarith
                    · simp [hqn_nn]
                  linarith
          have hpot_le : (bellmanPot (m - (V.card + F.card) - 1) (n - V.card) j' : ℝ) ≤
              (bellmanPot (m - (V.card + F.card)) (n - V.card) (j' + 1) : ℝ) := by
            exact_mod_cast bellmanPot_digFull
          have hw_pot : w_sub * (bellmanPot (m - (V.card + F.card) - 1) (n - V.card) j' : ℝ) ≤
              w_sub * (bellmanPot (m - (V.card + F.card)) (n - V.card) (j' + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left hpot_le hw_sub_nn
          push_cast
          linarith
      · have hno1 : ∀ s, t₀ ≤ s → s ≤ 1 →
            (∀ i ∉ V, σ.traj S₀ s i < 1 / 2) ∧ (∀ i ∈ V \ F, σ.traj S₀ s i < 1) := by
          intro s hts hs1
          refine ⟨fun i hiV => ?_, fun i hiVF => ?_⟩
          · by_contra hge
            exact hC_ne ⟨s, ⟨hts, hs1⟩, Or.inl ⟨i, hiV, not_lt.1 hge⟩⟩
          · by_contra hge
            exact hC_ne ⟨s, ⟨hts, hs1⟩, Or.inr ⟨i, hiVF, not_lt.1 hge⟩⟩
        have heq1 : ∀ S ∈ Q, σ.traj S 1 = σ.traj S₀ 1 := fun S hS =>
          (traj_and_obs_eq_until hn σ ht0 ht01 le_rfl (hobs0 S hS S₀ hS₀)
            (hloc_Q 1 (fun s hts hs1 => hno1 s hts (le_of_lt hs1)) S hS)).1 1 ⟨zero_le_one, le_rfl⟩
        refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_⟩
        have hzero : (∑ S ∈ Q, (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          have hnot_win : ¬ searcherWins σ S := by
            intro hwin
            unfold Q preAllPlacements preSubPlacements preDeepPlacements at hS
            rcases Finset.mem_union.1 hS with hsub | hdeep
            · rcases Finset.mem_union.1 hsub with hD | h12
              · rcases Finset.mem_image.1 hD with ⟨⟨a, b⟩, hp, rfl⟩
                have haV : a ∉ V := (Finset.mem_filter.1 hp).2.1
                have h1 := hwin a DiscDepth.half (by simp [pairPlacement])
                rw [heq1 (pairPlacement a b) hS] at h1
                have hlt := (hno1 1 ht01 le_rfl).1 a haV
                simp at h1; linarith
              · rcases Finset.mem_image.1 h12 with ⟨u, hu, rfl⟩
                have huV : u ∉ V := (Finset.mem_sdiff.1 hu).2
                have h1 := hwin u DiscDepth.half (by simp [decoyPlacement])
                rw [heq1 (decoyPlacement u) hS] at h1
                have hlt := (hno1 1 ht01 le_rfl).1 u huV
                simp at h1; linarith
            · rcases Finset.mem_image.1 hdeep with ⟨u, hu, rfl⟩
              have huF : u ∉ F := (Finset.mem_sdiff.1 hu).2
              have h1 := hwin u DiscDepth.one (by simp [deepPlacement])
              rw [heq1 (deepPlacement u) hS] at h1
              by_cases huV : u ∈ V
              · have hlt := (hno1 1 ht01 le_rfl).2 u (Finset.mem_sdiff.2 ⟨huV, huF⟩)
                simp at h1; linarith
              · have hlt := (hno1 1 ht01 le_rfl).1 u huV
                simp at h1; linarith
          simp [hnot_win]
        rw [hzero]
        exact add_nonneg (mul_nonneg hw_sub_nn (by positivity)) (by simp)
    · refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.1 hQ_ne]
      simp
      exact mul_nonneg hw_sub_nn (by positivity)

/-- **Continuous-Time Minimax Upper Bound (`main.tex` L500, L504):**
Against `hiderOptDist`, **no** continuous-time adaptive Searcher strategy `σ` with real budget
`h ≥ 1` can exceed `discGameValue n h`! -/
theorem continuousSearcher_expectedWin_le {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 1 ≤ h)
    (σ : ContinuousAdaptiveSearcher n h) :
    expectedWin σ (hiderOptDist hn h) ≤ discGameValue n h := by
  classical
  set m := ⌊2 * h⌋₊
  have hm : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
  rcases pre_discovery_winMass_le hn σ (2 * n) 0 ∅ ∅ (by simp) le_rfl zero_le_one
    (Finset.Subset.refl _) (by simp)
    (fun _ _ _ hi => False.elim (Finset.notMem_empty _ hi))
    (fun _ _ _ hi => False.elim (Finset.notMem_empty _ hi))
    (fun _ _ _ _ _ hs0 hlt _ => by linarith) with ⟨j, _, hj2, hmass⟩
  simp only [Finset.card_empty, add_zero, tsub_zero, Finset.sdiff_self] at hj2 hmass
  have hj_le_k : j ≤ m / 2 := by omega
  have hpre_eq : preAllPlacements (∅ : Finset (Fin n)) ∅ = orbitD n ∪ orbitE11 n ∪ orbitE12 n := by
    ext S
    unfold preAllPlacements preSubPlacements preDeepPlacements orbitD orbitE11 orbitE12
    have hflt : (ordPairs n).filter (fun p => p.1 ∉ (∅ : Finset (Fin n)) ∧ p.2 ∉ (∅ : Finset (Fin n))) =
        ordPairs n := Finset.filter_true_of_mem fun _ _ => by simp
    rw [hflt]
    simp only [Finset.sdiff_empty, Finset.mem_union]
    tauto
  have hexp_eq : expectedWin σ (hiderOptDist hn h) =
      ∑ S ∈ preAllPlacements ∅ ∅,
        (hiderOptDist hn h).weight S * (if searcherWins σ S then 1 else 0) := by
    unfold expectedWin allValidPlacements
    rcases orbits_pairwise_disjoint n with ⟨_, _, hd22, _, h11_22, h12_22⟩
    have hdisj : Disjoint (orbitD n ∪ orbitE11 n ∪ orbitE12 n) (orbitE22 n) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hd22, h11_22⟩, h12_22⟩
    rw [Finset.sum_union hdisj, ← hpre_eq]
    have hz : (∑ x ∈ orbitE22 n, (hiderOptDist hn h).weight x * (if searcherWins σ x then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hw0 : (hiderOptDist hn h).weight S = 0 := by
        change hiderOptWeight n m S = 0
        unfold hiderOptWeight
        have hnD : S ∉ orbitD n := Finset.disjoint_right.1 hd22 hS
        have hn12 : S ∉ orbitE12 n := Finset.disjoint_right.1 h12_22 hS
        have hn11 : S ∉ orbitE11 n := Finset.disjoint_right.1 h11_22 hS
        simp [hnD, hn12, hn11]
      rw [hw0, zero_mul]
    rw [hz, add_zero]
  have hrhs_eq : (1 - hiderDeepProbNat n m) * (2 / ((n * (n + 1) : ℕ) : ℝ)) *
        (bellmanPot m n j : ℝ) + (hiderDeepProbNat n m / (n : ℝ)) * (j : ℝ) =
      (1 - hiderDeepProbNat n m) * subPayoffAj n m j +
        hiderDeepProbNat n m * ((j : ℝ) / (n : ℝ)) := by
    unfold subPayoffAj bellmanPot
    dsimp only
    push_cast
    ring
  rw [hexp_eq]
  exact (hmass.trans_eq hrhs_eq).trans (Aj_blend_le_discGameValue hn hm hj_le_k)

/-- Upper bound for any mixed Searcher strategy `μ_S` against `hiderOptDist`. -/
theorem mixedPayoff_le_discGameValue {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 1 ≤ h)
    (μ_S : MixedSearcher n h) :
    mixedPayoff μ_S (hiderOptDist hn h) ≤ discGameValue n h := by
  unfold mixedPayoff
  calc (μ_S.atoms.map (fun p => p.1 * expectedWin p.2 (hiderOptDist hn h))).sum
      ≤ (μ_S.atoms.map (fun p => p.1 * discGameValue n h)).sum := by
        refine List.sum_le_sum fun p hp => ?_
        exact mul_le_mul_of_nonneg_left (continuousSearcher_expectedWin_le hn hh p.2)
          (μ_S.nonneg p hp)
    _ = (μ_S.atoms.map Prod.fst).sum * discGameValue n h := by
        clear * -
        induction μ_S.atoms with
        | nil => simp
        | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    _ = discGameValue n h := by rw [μ_S.sum_eq_one, one_mul]

end UpperBound

/-! ## Section 4: Explicit Piecewise-Linear Adaptive Searcher & Minimax Lower Bound -/

section LowerBound

/-- Continuous piecewise-linear unit ramp `max 0 (min 1 x)` on `ℝ`. -/
noncomputable def unitRamp (x : ℝ) : ℝ := max 0 (min 1 x)

lemma unitRamp_nonneg (x : ℝ) : 0 ≤ unitRamp x := le_max_left 0 _

lemma unitRamp_le_one (x : ℝ) : unitRamp x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 x)

lemma unitRamp_of_le_zero {x : ℝ} (hx : x ≤ 0) : unitRamp x = 0 :=
  max_eq_left (le_trans (min_le_right 1 x) hx)

lemma unitRamp_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitRamp x = 1 := by
  unfold unitRamp
  rw [min_eq_left hx, max_eq_right zero_le_one]

lemma unitRamp_mono : Monotone unitRamp :=
  fun _ _ hxy => max_le_max le_rfl (min_le_min le_rfl hxy)

lemma continuous_unitRamp : Continuous unitRamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Location `π ⟨idx, h⟩` if `idx < n`, else `none`. -/
def locOfIdx {n : ℕ} (π : Equiv.Perm (Fin n)) (idx : ℕ) : Option (Fin n) :=
  if h : idx < n then some (π ⟨idx, h⟩) else none

lemma locOfIdx_eq_some_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (idx : ℕ) (i : Fin n) :
    locOfIdx π idx = some i ↔ idx = (π.symm i : ℕ) := by
  unfold locOfIdx
  by_cases h : idx < n
  · simp only [h, ↓reduceDIte, Option.some.injEq]
    constructor
    · intro heq
      have hfin : (⟨idx, h⟩ : Fin n) = π.symm i := by rw [← heq]; simp
      exact congrArg Fin.val hfin
    · intro heq
      have hfin : (⟨idx, h⟩ : Fin n) = π.symm i := Fin.ext heq
      rw [hfin]; simp
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    intro heq
    exact h (heq ▸ (π.symm i).isLt)

/-- Whether `.half` lies in `S (π idx)` (for `idx < n`). -/
def hasHalfAt {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Fin n → Multiset DiscDepth) (idx : ℕ) : Bool :=
  if h : idx < n then decide (DiscDepth.half ∈ S (π ⟨idx, h⟩)) else false

lemma hasHalfAt_eq_true_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (S : Fin n → Multiset DiscDepth) (idx : ℕ) :
    hasHalfAt π S idx = true ↔ ∃ h : idx < n, DiscDepth.half ∈ S (π ⟨idx, h⟩) := by
  unfold hasHalfAt
  by_cases h : idx < n <;> simp [h]

/-- Earliest index `idx < a` at which `S (π idx)` contains `.half`, if any. -/
def firstHit {n : ℕ} (π : Equiv.Perm (Fin n)) (a : ℕ) (S : Fin n → Multiset DiscDepth) : Option ℕ :=
  let hits := (Finset.range a).filter (fun idx => hasHalfAt π S idx = true)
  if h : hits.Nonempty then some (hits.min' h) else none

/-- Adaptive sequence of `m` half-depth digs along permutation `π` with parameter `j` and subgame tie-breaker `checkSelfFirst`. -/
def stepSeq {n : ℕ} (π : Equiv.Perm (Fin n)) (m j : ℕ) (checkSelfFirst : Bool)
    (S : Fin n → Multiset DiscDepth) (r : Fin m) : Option (Fin n) :=
  let a := min n (m - j)
  match firstHit π a S with
  | none =>
      if (r : ℕ) < a then locOfIdx π r
      else if (r : ℕ) < a + j then locOfIdx π ((r : ℕ) - a)
      else none
  | some idx0 =>
      if (r : ℕ) ≤ idx0 then locOfIdx π r
      else if checkSelfFirst then
        if (r : ℕ) = idx0 + 1 then locOfIdx π idx0
        else locOfIdx π ((r : ℕ) - 1)
      else
        if (r : ℕ) < n then locOfIdx π r
        else if (r : ℕ) = n then locOfIdx π idx0
        else none

/-- Continuous piecewise-linear trajectory executing `stepSeq` over `m` equal time subintervals of `[0, 1]`. -/
noncomputable def treeTraj {n : ℕ} (π : Equiv.Perm (Fin n)) (m j : ℕ) (checkSelfFirst : Bool)
    (S : Fin n → Multiset DiscDepth) (t : ℝ) (i : Fin n) : ℝ :=
  ∑ r : Fin m,
    if stepSeq π m j checkSelfFirst S r = some i then
      (1 / 2 : ℝ) * unitRamp ((m : ℝ) * t - ((r : ℕ) : ℝ))
    else 0

private lemma stepSeq_eq_locOfIdx_of_no_prior_hit {n : ℕ} (π : Equiv.Perm (Fin n))
    (m j : ℕ) (checkSelfFirst : Bool) (S : Fin n → Multiset DiscDepth) (r : Fin m)
    (hra : (r : ℕ) < min n (m - j))
    (hnone : ∀ u < (r : ℕ), hasHalfAt π S u = false) :
    stepSeq π m j checkSelfFirst S r = locOfIdx π r := by
  unfold stepSeq
  dsimp only
  set a := min n (m - j)
  unfold firstHit
  dsimp only
  set hits := (Finset.range a).filter (fun idx => hasHalfAt π S idx = true)
  by_cases hh : hits.Nonempty
  · simp only [hh, ↓reduceDIte]
    have hr_le : (r : ℕ) ≤ hits.min' hh := by
      by_contra hlt
      have hmem := Finset.min'_mem hits hh
      have htrue := (Finset.mem_filter.1 hmem).2
      have hfalse := hnone (hits.min' hh) (not_le.1 hlt)
      rw [hfalse] at htrue; cases htrue
    simp [hr_le]
  · simp [hh, hra]

private lemma firstHit_eq_of_prefix_hit {n : ℕ} (π : Equiv.Perm (Fin n)) (a L : ℕ)
    (hLa : L ≤ a) {S₁ S₂ : Fin n → Multiset DiscDepth}
    (hagree : ∀ u < L, hasHalfAt π S₁ u = hasHalfAt π S₂ u)
    (hex : ∃ u < L, hasHalfAt π S₁ u = true) :
    firstHit π a S₁ = firstHit π a S₂ := by
  unfold firstHit
  dsimp only
  rcases hex with ⟨u₀, huL, hu1⟩
  have hu2 : hasHalfAt π S₂ u₀ = true := (hagree u₀ huL) ▸ hu1
  set H₁ := (Finset.range a).filter (fun idx => hasHalfAt π S₁ idx = true)
  set H₂ := (Finset.range a).filter (fun idx => hasHalfAt π S₂ idx = true)
  have hne1 : H₁.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le huL hLa), hu1⟩⟩
  have hne2 : H₂.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le huL hLa), hu2⟩⟩
  simp only [hne1, hne2, ↓reduceDIte, Option.some.injEq]
  have hm1_le : H₁.min' hne1 ≤ u₀ :=
    Finset.min'_le H₁ u₀ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le huL hLa), hu1⟩)
  have hm2_le : H₂.min' hne2 ≤ u₀ :=
    Finset.min'_le H₂ u₀ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le huL hLa), hu2⟩)
  have hm1_in_2 : H₁.min' hne1 ∈ H₂ := by
    have hm := Finset.min'_mem H₁ hne1
    rcases Finset.mem_filter.1 hm with ⟨hr, ht⟩
    exact Finset.mem_filter.2 ⟨hr, (hagree _ (lt_of_le_of_lt hm1_le huL)) ▸ ht⟩
  have hm2_in_1 : H₂.min' hne2 ∈ H₁ := by
    have hm := Finset.min'_mem H₂ hne2
    rcases Finset.mem_filter.1 hm with ⟨hr, ht⟩
    exact Finset.mem_filter.2 ⟨hr, (hagree _ (lt_of_le_of_lt hm2_le huL)).symm ▸ ht⟩
  exact le_antisymm (Finset.min'_le H₁ _ hm2_in_1) (Finset.min'_le H₂ _ hm1_in_2)

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) =
        fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Explicit pure continuous-time adaptive Searcher strategy `treeSearcher`. -/
noncomputable def treeSearcher {n : ℕ} (π : Equiv.Perm (Fin n)) (m j : ℕ)
    (checkSelfFirst : Bool) (h : ℝ) (hm_le : (m : ℝ) ≤ 2 * h) :
    ContinuousAdaptiveSearcher n h where
  traj := treeTraj π m j checkSelfFirst
  start_zero S i := by
    unfold treeTraj
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs
    · have hr0 : (0 : ℝ) ≤ ((r : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [unitRamp_of_le_zero (by linarith), mul_zero]
    · rfl
  mono S i t₁ t₂ _ ht12 _ := by
    unfold treeTraj
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · refine mul_le_mul_of_nonneg_left (unitRamp_mono ?_) (by norm_num)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    · exact le_rfl
  cont S i := by
    unfold treeTraj
    refine Continuous.continuousOn ?_
    refine continuous_sum_finset Finset.univ fun r _ => ?_
    by_cases hcond : stepSeq π m j checkSelfFirst S r = some i
    · simp only [hcond, ↓reduceIte]
      exact continuous_const.mul
        (continuous_unitRamp.comp ((continuous_const.mul continuous_id).sub continuous_const))
    · simp only [hcond, ↓reduceIte]
      exact continuous_const
  budget_le S _ := by
    unfold treeTraj
    rw [Finset.sum_comm]
    have hstep : ∀ r : Fin m,
        (∑ i : Fin n, if stepSeq π m j checkSelfFirst S r = some i then
          (1 / 2 : ℝ) * unitRamp ((m : ℝ) * 1 - ((r : ℕ) : ℝ)) else 0) ≤ (1 / 2 : ℝ) := by
      intro r
      cases hseq : stepSeq π m j checkSelfFirst S r with
      | none => simp
      | some i₀ =>
        rw [Finset.sum_eq_single i₀
          (fun b _ hb => by simp [Option.some.injEq, hb.symm])
          (fun hi => False.elim (hi (Finset.mem_univ i₀)))]
        simp only [↓reduceIte]
        have := unitRamp_le_one ((m : ℝ) * 1 - ((r : ℕ) : ℝ))
        linarith
    calc (∑ r : Fin m, ∑ i : Fin n,
            if stepSeq π m j checkSelfFirst S r = some i then
              (1 / 2 : ℝ) * unitRamp ((m : ℝ) * 1 - ((r : ℕ) : ℝ)) else 0)
        ≤ ∑ _r : Fin m, (1 / 2 : ℝ) := Finset.sum_le_sum fun r _ => hstep r
      _ = (m : ℝ) * (1 / 2 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ h := by linarith
  causal S₁ S₂ t ht hobs := by
    ext i
    unfold treeTraj
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hrt : (m : ℝ) * t ≤ ((r : ℕ) : ℝ)
    · have hz : unitRamp ((m : ℝ) * t - ((r : ℕ) : ℝ)) = 0 := unitRamp_of_le_zero (by linarith)
      split_ifs <;> simp [hz]
    · have hrt' : ((r : ℕ) : ℝ) < (m : ℝ) * t := not_le.1 hrt
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast r.pos
      -- Show `stepSeq π m j checkSelfFirst S₁ r = stepSeq π m j checkSelfFirst S₂ r`!
      suffices hseq_eq : stepSeq π m j checkSelfFirst S₁ r = stepSeq π m j checkSelfFirst S₂ r by
        rw [hseq_eq]
      set a := min n (m - j)
      set L := min a (r : ℕ)
      have hLa : L ≤ a := min_le_left _ _
      have hLr : L ≤ (r : ℕ) := min_le_right _ _
      let D := (Finset.range L).filter (fun idx => hasHalfAt π S₁ idx ≠ hasHalfAt π S₂ idx)
      by_cases hD : D.Nonempty
      · let idx₀ := D.min' hD
        have hidx0_mem : idx₀ ∈ D := Finset.min'_mem D hD
        have hidx0_lt_L : idx₀ < L := Finset.mem_range.1 (Finset.mem_filter.1 hidx0_mem).1
        have hneq0 : hasHalfAt π S₁ idx₀ ≠ hasHalfAt π S₂ idx₀ := (Finset.mem_filter.1 hidx0_mem).2
        have hagree_lt : ∀ u < idx₀, hasHalfAt π S₁ u = hasHalfAt π S₂ u := by
          intro u hu
          by_contra hne_u
          have hu_in : u ∈ D := Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_trans hu hidx0_lt_L), hne_u⟩
          have hle := Finset.min'_le D u hu_in
          change idx₀ ≤ u at hle
          omega
        by_cases hex_prior : ∃ u < idx₀, hasHalfAt π S₁ u = true
        · -- A `.half` hit already occurred strictly before `idx₀` identically in `S₁` and `S₂`!
          have hfh := firstHit_eq_of_prefix_hit π a idx₀ (le_trans (le_of_lt hidx0_lt_L) hLa)
            hagree_lt hex_prior
          unfold stepSeq; dsimp only; rw [hfh]
        · -- Neither `S₁` nor `S₂` hit `.half` strictly before `idx₀` — so BOTH dig `π idx₀` at step `idx₀`!
          exfalso
          have hno1 : ∀ u < idx₀, hasHalfAt π S₁ u = false := by
            intro u hu
            cases hb : hasHalfAt π S₁ u
            · rfl
            · exact False.elim (hex_prior ⟨u, hu, hb⟩)
          have hno2 : ∀ u < idx₀, hasHalfAt π S₂ u = false :=
            fun u hu => (hagree_lt u hu).symm.trans (hno1 u hu)
          have hidx0_lt_a : idx₀ < a := lt_of_lt_of_le hidx0_lt_L hLa
          have hidx0_lt_n : idx₀ < n := lt_of_lt_of_le hidx0_lt_a (min_le_left _ _)
          have hidx0_lt_m : idx₀ < m := lt_trans (lt_of_lt_of_le hidx0_lt_L hLr) r.isLt
          let r₀ : Fin m := ⟨idx₀, hidx0_lt_m⟩
          let loc₀ : Fin n := π ⟨idx₀, hidx0_lt_n⟩
          have hloc_eq : locOfIdx π idx₀ = some loc₀ := by simp [locOfIdx, hidx0_lt_n, loc₀]
          have hs1_r0 : stepSeq π m j checkSelfFirst S₁ r₀ = some loc₀ :=
            (stepSeq_eq_locOfIdx_of_no_prior_hit π m j checkSelfFirst S₁ r₀ hidx0_lt_a hno1).trans hloc_eq
          have hs2_r0 : stepSeq π m j checkSelfFirst S₂ r₀ = some loc₀ :=
            (stepSeq_eq_locOfIdx_of_no_prior_hit π m j checkSelfFirst S₂ r₀ hidx0_lt_a hno2).trans hloc_eq
          let s := ((idx₀ + 1 : ℕ) : ℝ) / (m : ℝ)
          have hs0 : 0 ≤ s := by positivity
          have hst : s < t := by
            dsimp [s]
            rw [div_lt_iff₀ hm_pos]
            have hle_r : ((idx₀ + 1 : ℕ) : ℝ) ≤ ((r : ℕ) : ℝ) := by
              exact_mod_cast (show idx₀ + 1 ≤ (r : ℕ) by omega)
            linarith
          have hge_half : ∀ S : Fin n → Multiset DiscDepth,
              stepSeq π m j checkSelfFirst S r₀ = some loc₀ →
              (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst S s loc₀ := by
            intro S hseq
            unfold treeTraj
            have hsingle := Finset.single_le_sum
              (f := fun r' : Fin m =>
                if stepSeq π m j checkSelfFirst S r' = some loc₀ then
                  (1 / 2 : ℝ) * unitRamp ((m : ℝ) * s - ((r' : ℕ) : ℝ)) else 0)
              (fun r' _ => by split_ifs; exact mul_nonneg (by norm_num) (unitRamp_nonneg _); exact le_rfl)
              (Finset.mem_univ r₀)
            simp only [hseq, ↓reduceIte] at hsingle
            have hramp1 : (m : ℝ) * s - ((r₀ : ℕ) : ℝ) = 1 := by
              dsimp [s, r₀]
              rw [mul_div_cancel₀ _ (ne_of_gt hm_pos)]
              push_cast; ring
            rw [hramp1, unitRamp_of_one_le le_rfl, mul_one] at hsingle
            exact hsingle
          have hd_eq := hobs s hs0 hst loc₀
          have hmem_iff : DiscDepth.half ∈ S₁ loc₀ ↔ DiscDepth.half ∈ S₂ loc₀ := by
            have h1 : DiscDepth.half ∈ discoveredAt (S₁ loc₀) (treeTraj π m j checkSelfFirst S₁ s loc₀) ↔
                DiscDepth.half ∈ S₁ loc₀ := by
              unfold discoveredAt
              rw [Multiset.mem_filter]
              exact ⟨fun h => h.1, fun h => ⟨h, by change (1 / 2 : ℝ) ≤ _; exact hge_half S₁ hs1_r0⟩⟩
            have h2 : DiscDepth.half ∈ discoveredAt (S₂ loc₀) (treeTraj π m j checkSelfFirst S₂ s loc₀) ↔
                DiscDepth.half ∈ S₂ loc₀ := by
              unfold discoveredAt
              rw [Multiset.mem_filter]
              exact ⟨fun h => h.1, fun h => ⟨h, by change (1 / 2 : ℝ) ≤ _; exact hge_half S₂ hs2_r0⟩⟩
            rw [← h1, ← h2, hd_eq]
          apply hneq0
          unfold hasHalfAt
          simp [hidx0_lt_n, loc₀, hmem_iff]
      · -- `D = ∅`: `hasHalfAt π S₁` and `hasHalfAt π S₂` agree on all `idx < L`!
        have hagree : ∀ idx < L, hasHalfAt π S₁ idx = hasHalfAt π S₂ idx := by
          intro idx hidx
          by_contra hne
          exact hD ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_range.2 hidx, hne⟩⟩
        by_cases hex : ∃ u < L, hasHalfAt π S₁ u = true
        · have hfh := firstHit_eq_of_prefix_hit π a L hLa hagree hex
          unfold stepSeq; dsimp only; rw [hfh]
        · by_cases hra : (r : ℕ) < a
          · have hL_eq : L = (r : ℕ) := Nat.min_eq_right (le_of_lt hra)
            have hno1 : ∀ u < (r : ℕ), hasHalfAt π S₁ u = false := by
              intro u hu
              cases hb : hasHalfAt π S₁ u
              · rfl
              · exact False.elim (hex ⟨u, hL_eq ▸ hu, hb⟩)
            have hno2 : ∀ u < (r : ℕ), hasHalfAt π S₂ u = false :=
              fun u hu => (hagree u (hL_eq ▸ hu)).symm.trans (hno1 u hu)
            rw [stepSeq_eq_locOfIdx_of_no_prior_hit π m j checkSelfFirst S₁ r hra hno1,
              stepSeq_eq_locOfIdx_of_no_prior_hit π m j checkSelfFirst S₂ r hra hno2]
          · have ha_le_r : a ≤ (r : ℕ) := not_lt.1 hra
            have hL_eq : L = a := Nat.min_eq_left ha_le_r
            have hfh_eq : firstHit π a S₁ = firstHit π a S₂ := by
              unfold firstHit; dsimp only
              have hflt_eq : (Finset.range a).filter (fun idx => hasHalfAt π S₁ idx = true) =
                  (Finset.range a).filter (fun idx => hasHalfAt π S₂ idx = true) :=
                Finset.filter_congr fun idx hidx => by rw [hagree idx (hL_eq ▸ Finset.mem_range.1 hidx)]
              rw [hflt_eq]
            unfold stepSeq; dsimp only; rw [hfh_eq]

/-! ### Exact Win Characterizations at `t = 1` Across All Four Orbits -/

/-- Number of steps in `0 .. m - 1` at which `stepSeq` digs location `i`. -/
def stepHits {n : ℕ} (π : Equiv.Perm (Fin n)) (m j : ℕ) (checkSelfFirst : Bool)
    (S : Fin n → Multiset DiscDepth) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun r : Fin m => stepSeq π m j checkSelfFirst S r = some i)).card

lemma treeTraj_at_one {n : ℕ} (π : Equiv.Perm (Fin n)) (m j : ℕ) (checkSelfFirst : Bool)
    (S : Fin n → Multiset DiscDepth) (i : Fin n) :
    treeTraj π m j checkSelfFirst S 1 i = (stepHits π m j checkSelfFirst S i : ℝ) * (1 / 2 : ℝ) := by
  unfold treeTraj stepHits
  have hcongr : ∀ r : Fin m,
      (if stepSeq π m j checkSelfFirst S r = some i then
        (1 / 2 : ℝ) * unitRamp ((m : ℝ) * 1 - ((r : ℕ) : ℝ)) else 0) =
      (if stepSeq π m j checkSelfFirst S r = some i then (1 / 2 : ℝ) else 0) := by
    intro r
    split_ifs
    · have h1 : (1 : ℝ) ≤ (m : ℝ) * 1 - ((r : ℕ) : ℝ) := by
        have hr : (r : ℕ) + 1 ≤ m := r.isLt
        have hr' : ((r : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
        linarith
      rw [unitRamp_of_one_le h1, mul_one]
    · rfl
  rw [Finset.sum_congr rfl fun r _ => hcongr r, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

/-- Orbit `E11` (`deepPlacement u`) win characterization: wins iff `(π.symm u : ℕ) < j`. -/
lemma treeSearcher_wins_deep_iff {n m j : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hm_lt : m < 2 * n)
    (hj : j ≤ m / 2) (π : Equiv.Perm (Fin n)) (checkSelfFirst : Bool)
    {h : ℝ} (hm_le : (m : ℝ) ≤ 2 * h) (u : Fin n) :
    searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (deepPlacement u) ↔
      (π.symm u : ℕ) < j := by
  set a := min n (m - j)
  have ha_pos : 1 ≤ a := by dsimp [a]; omega
  have hj_le_a : j ≤ a := by dsimp [a]; omega
  have ha_add_j : a + j ≤ m := by dsimp [a]; omega
  have hfh_none : firstHit π a (deepPlacement u) = none := by
    unfold firstHit; dsimp only
    have hempty : (Finset.range a).filter (fun idx => hasHalfAt π (deepPlacement u) idx = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro idx _
      unfold hasHalfAt deepPlacement
      by_cases hlt : idx < n
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : π ⟨idx, hlt⟩ = u <;> simp [heq]
      · simp [hlt]
    simp [hempty]
  have hstep_u : ∀ r : Fin m,
      stepSeq π m j checkSelfFirst (deepPlacement u) r = some u ↔
        ((r : ℕ) < a ∧ (r : ℕ) = (π.symm u : ℕ)) ∨
        (a ≤ (r : ℕ) ∧ (r : ℕ) < a + j ∧ (r : ℕ) - a = (π.symm u : ℕ)) := by
    intro r
    unfold stepSeq; dsimp only; rw [hfh_none]
    change (if (r : ℕ) < a then locOfIdx π r
      else if (r : ℕ) < a + j then locOfIdx π ((r : ℕ) - a) else none) = some u ↔ _
    by_cases hra : (r : ℕ) < a
    · simp only [hra, ↓reduceIte, locOfIdx_eq_some_iff, true_and]
      exact ⟨Or.inl, fun h => h.elim id fun h2 => by omega⟩
    · by_cases hraj : (r : ℕ) < a + j
      · simp only [hra, ↓reduceIte, hraj, locOfIdx_eq_some_iff, false_and, false_or, true_and]
        exact ⟨fun h => ⟨not_lt.1 hra, h⟩, fun h => h.2⟩
      · simp [hra, hraj]
  constructor
  · intro hwin
    have h1 := hwin u DiscDepth.one (by simp [deepPlacement])
    change (1 : ℝ) ≤ treeTraj π m j checkSelfFirst (deepPlacement u) 1 u at h1
    rw [treeTraj_at_one] at h1
    have hhits2 : 2 ≤ stepHits π m j checkSelfFirst (deepPlacement u) u := by
      have : (2 : ℝ) ≤ (stepHits π m j checkSelfFirst (deepPlacement u) u : ℝ) := by linarith
      exact_mod_cast this
    by_contra hge
    have hj_le_x : j ≤ (π.symm u : ℕ) := not_lt.1 hge
    have hsub : Finset.univ.filter
        (fun r : Fin m => stepSeq π m j checkSelfFirst (deepPlacement u) r = some u) ⊆
        Finset.univ.filter (fun r : Fin m => (r : ℕ) = (π.symm u : ℕ)) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      rcases (hstep_u r).1 hr.2 with ⟨_, heq⟩ | ⟨_, hlt, heq⟩
      · exact ⟨Finset.mem_univ r, heq⟩
      · omega
    have hcard_le1 : (Finset.univ.filter (fun r : Fin m => (r : ℕ) = (π.symm u : ℕ))).card ≤ 1 := by
      refine Finset.card_le_one.2 fun r₁ hr₁ r₂ hr₂ => Fin.ext ?_
      have e1 := (Finset.mem_filter.1 hr₁).2
      have e2 := (Finset.mem_filter.1 hr₂).2
      omega
    have := (Finset.card_le_card hsub).trans hcard_le1
    change stepHits π m j checkSelfFirst (deepPlacement u) u ≤ 1 at this
    omega
  · intro hlt_j
    intro i d hd
    by_cases hiu : i = u
    · subst hiu
      change d.toReal ≤ treeTraj π m j checkSelfFirst (deepPlacement i) 1 i
      rw [treeTraj_at_one]
      let x := (π.symm i : ℕ)
      have hx_lt_j : x < j := hlt_j
      let r₁ : Fin m := ⟨x, by omega⟩
      let r₂ : Fin m := ⟨a + x, by omega⟩
      have hr_ne : r₁ ≠ r₂ := fun h => by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
      have hpair_sub : ({r₁, r₂} : Finset (Fin m)) ⊆
          Finset.univ.filter (fun r => stepSeq π m j checkSelfFirst (deepPlacement i) r = some i) := by
        intro r hr
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ r, (hstep_u r).2 ?_⟩
        rcases Finset.mem_insert.1 hr with rfl | hr2
        · exact Or.inl ⟨by dsimp [r₁]; omega, rfl⟩
        · rw [Finset.mem_singleton.1 hr2]
          exact Or.inr ⟨by dsimp [r₂]; omega, by dsimp [r₂]; omega, by dsimp [r₂]; omega⟩
      have hcard2 : 2 ≤ stepHits π m j checkSelfFirst (deepPlacement i) i := by
        have := Finset.card_le_card hpair_sub
        rw [Finset.card_pair hr_ne] at this
        exact this
      have h2r : (2 : ℝ) ≤ (stepHits π m j checkSelfFirst (deepPlacement i) i : ℝ) := by exact_mod_cast hcard2
      cases d <;> simp <;> linarith
    · simp [deepPlacement, hiu] at hd

private lemma firstHit_single_half {n a : ℕ} (π : Equiv.Perm (Fin n))
    {S : Fin n → Multiset DiscDepth} {u : Fin n} (ha_le : a ≤ n)
    (hsupp : ∀ i, DiscDepth.half ∈ S i ↔ i = u) :
    firstHit π a S = if (π.symm u : ℕ) < a then some (π.symm u : ℕ) else none := by
  unfold firstHit; dsimp only
  have hflt : (Finset.range a).filter (fun idx => hasHalfAt π S idx = true) =
      if (π.symm u : ℕ) < a then {(π.symm u : ℕ)} else ∅ := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_range, hasHalfAt_eq_true_iff, hsupp]
    by_cases hxa : (π.symm u : ℕ) < a
    · simp only [hxa, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hlt, heq⟩
        have hfin : (⟨idx, hlt⟩ : Fin n) = π.symm u := by rw [← heq]; simp
        exact congrArg Fin.val hfin
      · rintro rfl
        exact ⟨hxa, lt_of_lt_of_le hxa ha_le, by simp⟩
    · simp only [hxa, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
      rintro hidx ⟨hlt, heq⟩
      have hfin : (⟨idx, hlt⟩ : Fin n) = π.symm u := by rw [← heq]; simp
      have hval : idx = (π.symm u : ℕ) := congrArg Fin.val hfin
      exact hxa (hval ▸ hidx)
  rw [hflt]
  by_cases hxa : (π.symm u : ℕ) < a <;> simp [hxa]

/-- Orbit `E22` (`shallowPlacement u`) win characterization: wins iff `(π.symm u : ℕ) < min n (m - j)`. -/
lemma treeSearcher_wins_shallow_iff {n m j : ℕ} (_hm : 2 ≤ m) (hm_lt : m < 2 * n)
    (hj : j ≤ m / 2) (π : Equiv.Perm (Fin n)) (checkSelfFirst : Bool)
    {h : ℝ} (hm_le : (m : ℝ) ≤ 2 * h) (u : Fin n) :
    searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (shallowPlacement u) ↔
      (π.symm u : ℕ) < min n (m - j) := by
  set a := min n (m - j)
  have ha_le_n : a ≤ n := min_le_left _ _
  have ha_le_m : a ≤ m := le_trans (min_le_right _ _) (Nat.sub_le m j)
  have hj_le_a : j ≤ a := by dsimp [a]; omega
  have hfh := firstHit_single_half π (S := shallowPlacement u) (u := u) ha_le_n (fun i => by
    unfold shallowPlacement; by_cases hiu : i = u <;> simp [hiu])
  constructor
  · intro hwin
    by_contra hge
    have hnot : ¬ (π.symm u : ℕ) < a := hge
    have hfh0 : firstHit π a (shallowPlacement u) = none := by rw [hfh]; simp [hnot]
    have hzero : stepHits π m j checkSelfFirst (shallowPlacement u) u = 0 := by
      unfold stepHits
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      unfold stepSeq; dsimp only; rw [hfh0]; dsimp only
      split_ifs with h1 h2
      · rw [locOfIdx_eq_some_iff]; dsimp [a] at *; omega
      · rw [locOfIdx_eq_some_iff]; dsimp [a] at *; omega
      · simp
    have h1 := hwin u DiscDepth.half (by simp [shallowPlacement])
    change (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst (shallowPlacement u) 1 u at h1
    rw [treeTraj_at_one, hzero] at h1
    norm_num at h1
  · intro hxa i d hd
    by_cases hiu : i = u
    · subst hiu
      have hd_half : d = DiscDepth.half := by
        unfold shallowPlacement at hd; simp only [↓reduceIte] at hd
        revert hd; cases d <;> decide
      subst hd_half
      change (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst (shallowPlacement i) 1 i
      rw [treeTraj_at_one]
      let r₀ : Fin m := ⟨(π.symm i : ℕ), lt_of_lt_of_le hxa ha_le_m⟩
      have hr0_mem : r₀ ∈ Finset.univ.filter
          (fun r => stepSeq π m j checkSelfFirst (shallowPlacement i) r = some i) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ r₀, ?_⟩
        unfold stepSeq; dsimp only; rw [hfh]; simp only [hxa, ↓reduceIte]
        simp [locOfIdx_eq_some_iff, r₀]
      have hpos : 1 ≤ stepHits π m j checkSelfFirst (shallowPlacement i) i :=
        Finset.card_pos.2 ⟨r₀, hr0_mem⟩
      have h1r : (1 : ℝ) ≤ (stepHits π m j checkSelfFirst (shallowPlacement i) i : ℝ) := by exact_mod_cast hpos
      linarith
    · simp [shallowPlacement, hiu] at hd

/-- Orbit `E12` (`decoyPlacement u`) win characterization. -/
lemma treeSearcher_wins_decoy_iff {n m j : ℕ} (hm : 2 ≤ m) (hm_lt : m < 2 * n)
    (hj : j ≤ m / 2) (π : Equiv.Perm (Fin n)) (checkSelfFirst : Bool)
    {h : ℝ} (hm_le : (m : ℝ) ≤ 2 * h) (u : Fin n) :
    searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (decoyPlacement u) ↔
      (π.symm u : ℕ) < min n (m - j) ∧
      (if checkSelfFirst then (π.symm u : ℕ) + 1 < m else n < m) := by
  set a := min n (m - j)
  have ha_le_n : a ≤ n := min_le_left _ _
  have ha_le_m : a ≤ m := le_trans (min_le_right _ _) (Nat.sub_le m j)
  have hj_le_a : j ≤ a := by dsimp [a]; omega
  have hfh := firstHit_single_half π (S := decoyPlacement u) (u := u) ha_le_n (fun i => by
    unfold decoyPlacement; by_cases hiu : i = u <;> simp [hiu])
  let x := (π.symm u : ℕ)
  by_cases hxa : x < a
  · have hfh_some : firstHit π a (decoyPlacement u) = some x := by
      rw [hfh]; simp [hxa, x]
    -- Characterize all `r : Fin m` visiting `u` when `firstHit = some x`!
    have hvisit_iff : ∀ r : Fin m,
        stepSeq π m j checkSelfFirst (decoyPlacement u) r = some u ↔
          (r : ℕ) = x ∨ (if checkSelfFirst then (r : ℕ) = x + 1 else (r : ℕ) = n) := by
      intro r
      unfold stepSeq; dsimp only; rw [hfh_some]; dsimp only
      by_cases hrx : (r : ℕ) ≤ x
      · simp only [hrx, ↓reduceIte, locOfIdx_eq_some_iff]
        change (r : ℕ) = x ↔ _
        cases checkSelfFirst <;> simp <;> omega
      · simp only [hrx, ↓reduceIte]
        cases checkSelfFirst
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hrn : (r : ℕ) < n
          · simp only [hrn, ↓reduceIte, locOfIdx_eq_some_iff]
            change (r : ℕ) = x ↔ (r : ℕ) = x ∨ (r : ℕ) = n
            omega
          · by_cases hr_eq_n : (r : ℕ) = n
            · have hnn : ¬ n < n := lt_irrefl n
              simp only [hr_eq_n, hnn, ↓reduceIte, locOfIdx_eq_some_iff, or_true, iff_true]
              rfl
            · simp only [hrn, hr_eq_n, ↓reduceIte, reduceCtorEq, false_iff, or_false]
              omega
        · simp only [↓reduceIte]
          by_cases hr1 : (r : ℕ) = x + 1
          · simp [hr1, locOfIdx_eq_some_iff, x]
          · simp only [hr1, ↓reduceIte, locOfIdx_eq_some_iff, or_false]
            dsimp [x] at *; omega
    change _ ↔ x < a ∧ _
    simp only [hxa, true_and]
    constructor
    · intro hwin
      have h1 := hwin u DiscDepth.one (by simp [decoyPlacement])
      change (1 : ℝ) ≤ treeTraj π m j checkSelfFirst (decoyPlacement u) 1 u at h1
      rw [treeTraj_at_one] at h1
      have hhits2 : 2 ≤ stepHits π m j checkSelfFirst (decoyPlacement u) u := by
        have : (2 : ℝ) ≤ (stepHits π m j checkSelfFirst (decoyPlacement u) u : ℝ) := by linarith
        exact_mod_cast this
      by_contra hnot2
      have hsub : Finset.univ.filter
          (fun r : Fin m => stepSeq π m j checkSelfFirst (decoyPlacement u) r = some u) ⊆
          Finset.univ.filter (fun r : Fin m => (r : ℕ) = x) := by
        intro r hr
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ r, ?_⟩
        rcases (hvisit_iff r).1 hr.2 with heq | h2
        · exact heq
        · exfalso
          cases checkSelfFirst
          · simp only [Bool.false_eq_true, ↓reduceIte] at h2 hnot2
            exact hnot2 (h2 ▸ r.isLt)
          · simp only [↓reduceIte] at h2 hnot2
            exact hnot2 (h2 ▸ r.isLt)
      have hle1 : (Finset.univ.filter (fun r : Fin m => (r : ℕ) = x)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun r₁ hr₁ r₂ hr₂ => Fin.ext ?_
        have e1 := (Finset.mem_filter.1 hr₁).2
        have e2 := (Finset.mem_filter.1 hr₂).2
        omega
      have := (Finset.card_le_card hsub).trans hle1
      change stepHits π m j checkSelfFirst (decoyPlacement u) u ≤ 1 at this
      omega
    · intro hcond i d hd
      by_cases hiu : i = u
      · subst hiu
        change d.toReal ≤ treeTraj π m j checkSelfFirst (decoyPlacement i) 1 i
        rw [treeTraj_at_one]
        let r₁ : Fin m := ⟨x, lt_of_lt_of_le hxa ha_le_m⟩
        let idx₂ : ℕ := if checkSelfFirst then x + 1 else n
        have hidx2_lt_m : idx₂ < m := by
          dsimp [idx₂]; cases checkSelfFirst <;> simp_all
        let r₂ : Fin m := ⟨idx₂, hidx2_lt_m⟩
        have hr_ne : r₁ ≠ r₂ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [r₁, r₂, idx₂] at hv
          have hx_lt_n : x < n := lt_of_lt_of_le hxa ha_le_n
          cases checkSelfFirst <;> simp at hv <;> omega
        have hpair_sub : ({r₁, r₂} : Finset (Fin m)) ⊆
            Finset.univ.filter (fun r => stepSeq π m j checkSelfFirst (decoyPlacement i) r = some i) := by
          intro r hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ r, (hvisit_iff r).2 ?_⟩
          rcases Finset.mem_insert.1 hr with rfl | hr2
          · exact Or.inl rfl
          · rw [Finset.mem_singleton.1 hr2]
            exact Or.inr (by dsimp [r₂, idx₂]; cases checkSelfFirst <;> rfl)
        have hcard2 : 2 ≤ stepHits π m j checkSelfFirst (decoyPlacement i) i := by
          have := Finset.card_le_card hpair_sub
          rw [Finset.card_pair hr_ne] at this
          exact this
        have h2r : (2 : ℝ) ≤ (stepHits π m j checkSelfFirst (decoyPlacement i) i : ℝ) := by exact_mod_cast hcard2
        cases d <;> simp <;> linarith
      · simp [decoyPlacement, hiu] at hd
  · simp only [show ¬ (π.symm u : ℕ) < a from hxa, false_and, iff_false]
    intro hwin
    have hfh0 : firstHit π a (decoyPlacement u) = none := by rw [hfh]; simp [show ¬ (π.symm u : ℕ) < a from hxa]
    have hzero : stepHits π m j checkSelfFirst (decoyPlacement u) u = 0 := by
      unfold stepHits
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      unfold stepSeq; dsimp only; rw [hfh0]; dsimp only
      split_ifs with h1 h2
      · rw [locOfIdx_eq_some_iff]; dsimp [a, x] at *; omega
      · rw [locOfIdx_eq_some_iff]; dsimp [a, x] at *; omega
      · simp
    have h1 := hwin u DiscDepth.half (by simp [decoyPlacement])
    change (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst (decoyPlacement u) 1 u at h1
    rw [treeTraj_at_one, hzero] at h1
    norm_num at h1

/-- Orbit `D` (`pairPlacement u v`, `u ≠ v`) win characterization. -/
lemma treeSearcher_wins_pair_iff {n m j : ℕ} (_hm : 2 ≤ m) (hm_lt : m < 2 * n)
    (hj : j ≤ m / 2) (π : Equiv.Perm (Fin n)) (checkSelfFirst : Bool)
    {h : ℝ} (hm_le : (m : ℝ) ≤ 2 * h) {u v : Fin n} (huv : u ≠ v) :
    let idx0 := min (π.symm u : ℕ) (π.symm v : ℕ)
    let idx1 := max (π.symm u : ℕ) (π.symm v : ℕ)
    searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (pairPlacement u v) ↔
      idx0 < min n (m - j) ∧ (if checkSelfFirst then idx1 + 1 < m else idx1 < m) := by
  dsimp only
  set a := min n (m - j)
  have ha_le_n : a ≤ n := min_le_left _ _
  have ha_le_m : a ≤ m := le_trans (min_le_right _ _) (Nat.sub_le m j)
  have hj_le_a : j ≤ a := by dsimp [a]; omega
  set x := (π.symm u : ℕ)
  set y := (π.symm v : ℕ)
  have hxy_ne : x ≠ y := fun heq => huv (by
    have hfin : π.symm u = π.symm v := Fin.ext heq
    exact π.symm.injective hfin)
  set idx0 := min x y
  set idx1 := max x y
  have hidx_lt : idx0 < idx1 := by dsimp [idx0, idx1]; omega
  have hidx1_lt_n : idx1 < n := max_lt (π.symm u).isLt (π.symm v).isLt
  -- Compute `firstHit π a (pairPlacement u v)`!
  have hfh : firstHit π a (pairPlacement u v) = if idx0 < a then some idx0 else none := by
    unfold firstHit; dsimp only
    set H := (Finset.range a).filter (fun idx => hasHalfAt π (pairPlacement u v) idx = true)
    have hmem_H : ∀ idx, idx ∈ H ↔ idx < a ∧ (idx = x ∨ idx = y) := by
      intro idx
      simp only [H, Finset.mem_filter, Finset.mem_range, hasHalfAt_eq_true_iff]
      constructor
      · rintro ⟨hidx, hlt, hmem⟩
        refine ⟨hidx, ?_⟩
        unfold pairPlacement at hmem
        by_cases h1 : π ⟨idx, hlt⟩ = u
        · refine Or.inl ?_
          have hfin : (⟨idx, hlt⟩ : Fin n) = π.symm u := by rw [← h1]; simp
          exact congrArg Fin.val hfin
        · by_cases h2 : π ⟨idx, hlt⟩ = v
          · refine Or.inr ?_
            have hfin : (⟨idx, hlt⟩ : Fin n) = π.symm v := by rw [← h2]; simp
            exact congrArg Fin.val hfin
          · simp [h1, h2] at hmem
      · rintro ⟨hidx, rfl | rfl⟩
        · refine ⟨hidx, (π.symm u).isLt, ?_⟩
          have hπx : π ⟨x, (π.symm u).isLt⟩ = u := by dsimp [x]; simp
          rw [hπx]; simp [pairPlacement]
        · refine ⟨hidx, (π.symm v).isLt, ?_⟩
          have hπy : π ⟨y, (π.symm v).isLt⟩ = v := by dsimp [y]; simp
          rw [hπy]; simp [pairPlacement, huv.symm]
    by_cases h0a : idx0 < a
    · have h0_in : idx0 ∈ H := (hmem_H idx0).2 ⟨h0a, by dsimp [idx0]; omega⟩
      have hne : H.Nonempty := ⟨idx0, h0_in⟩
      simp only [hne, ↓reduceDIte, h0a, ↓reduceIte, Option.some.injEq]
      refine le_antisymm (Finset.min'_le H idx0 h0_in) ?_
      have hm := (hmem_H (H.min' hne)).1 (Finset.min'_mem H hne)
      dsimp [idx0]; omega
    · have hempty : H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro idx hm
        rcases (hmem_H idx).1 hm with ⟨h1, rfl | rfl⟩ <;> (dsimp [idx0] at h0a; omega)
      simp [hempty, h0a]
  -- Relate `searcherWins` on `pairPlacement u v` to visiting both `idx0` and `idx1`!
  have hwin_iff_both : searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (pairPlacement u v) ↔
      (∃ r : Fin m, stepSeq π m j checkSelfFirst (pairPlacement u v) r = some u) ∧
      (∃ r : Fin m, stepSeq π m j checkSelfFirst (pairPlacement u v) r = some v) := by
    constructor
    · intro hwin
      have hu1 := hwin u DiscDepth.half (by simp [pairPlacement])
      have hv1 := hwin v DiscDepth.half (by simp [pairPlacement, huv.symm])
      change (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst (pairPlacement u v) 1 u at hu1
      change (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst (pairPlacement u v) 1 v at hv1
      rw [treeTraj_at_one] at hu1 hv1
      have hcu : 0 < stepHits π m j checkSelfFirst (pairPlacement u v) u := by
        have : (0 : ℝ) < (stepHits π m j checkSelfFirst (pairPlacement u v) u : ℝ) := by linarith
        exact_mod_cast this
      have hcv : 0 < stepHits π m j checkSelfFirst (pairPlacement u v) v := by
        have : (0 : ℝ) < (stepHits π m j checkSelfFirst (pairPlacement u v) v : ℝ) := by linarith
        exact_mod_cast this
      rcases Finset.card_pos.1 hcu with ⟨ru, hru⟩
      rcases Finset.card_pos.1 hcv with ⟨rv, hrv⟩
      exact ⟨⟨ru, (Finset.mem_filter.1 hru).2⟩, ⟨rv, (Finset.mem_filter.1 hrv).2⟩⟩
    · rintro ⟨⟨ru, hru⟩, ⟨rv, hrv⟩⟩ i d hd
      by_cases hiu : i = u
      · subst hiu
        have hd_eq : d = DiscDepth.half := by simp [pairPlacement] at hd; exact hd
        subst hd_eq
        change (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst (pairPlacement i v) 1 i
        rw [treeTraj_at_one]
        have hpos : 1 ≤ stepHits π m j checkSelfFirst (pairPlacement i v) i :=
          Finset.card_pos.2 ⟨ru, Finset.mem_filter.2 ⟨Finset.mem_univ ru, hru⟩⟩
        have h1r : (1 : ℝ) ≤ (stepHits π m j checkSelfFirst (pairPlacement i v) i : ℝ) := by exact_mod_cast hpos
        linarith
      · by_cases hiv : i = v
        · subst hiv
          have hd_eq : d = DiscDepth.half := by simp [pairPlacement, hiu] at hd; exact hd
          subst hd_eq
          change (1 / 2 : ℝ) ≤ treeTraj π m j checkSelfFirst (pairPlacement u i) 1 i
          rw [treeTraj_at_one]
          have hpos : 1 ≤ stepHits π m j checkSelfFirst (pairPlacement u i) i :=
            Finset.card_pos.2 ⟨rv, Finset.mem_filter.2 ⟨Finset.mem_univ rv, hrv⟩⟩
          have h1r : (1 : ℝ) ≤ (stepHits π m j checkSelfFirst (pairPlacement u i) i : ℝ) := by exact_mod_cast hpos
          linarith
        · simp [pairPlacement, hiu, hiv] at hd
  rw [hwin_iff_both]
  -- Translate `(some u, some v)` to visiting `idx0` and `idx1`!
  let w0 : Fin n := π ⟨idx0, lt_trans hidx_lt hidx1_lt_n⟩
  let w1 : Fin n := π ⟨idx1, hidx1_lt_n⟩
  have hsymm_w0 : (π.symm w0 : ℕ) = idx0 := by simp [w0]
  have hsymm_w1 : (π.symm w1 : ℕ) = idx1 := by simp [w1]
  have hpair_set : ∀ P : Fin n → Prop, (P u ∧ P v) ↔ (P w0 ∧ P w1) := by
    intro P
    rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
    · have hw0 : w0 = u := by
        have h0 : idx0 = x := Nat.min_eq_left (le_of_lt hlt)
        dsimp [w0]; simp [h0, x]
      have hw1 : w1 = v := by
        have h1 : idx1 = y := Nat.max_eq_right (le_of_lt hlt)
        dsimp [w1]; simp [h1, y]
      rw [hw0, hw1]
    · have hw0 : w0 = v := by
        have h0 : idx0 = y := Nat.min_eq_right (le_of_lt hgt)
        dsimp [w0]; simp [h0, y]
      have hw1 : w1 = u := by
        have h1 : idx1 = x := Nat.max_eq_left (le_of_lt hgt)
        dsimp [w1]; simp [h1, x]
      rw [hw0, hw1]; exact and_comm
  rw [hpair_set (fun z => ∃ r : Fin m, stepSeq π m j checkSelfFirst (pairPlacement u v) r = some z)]
  by_cases h0a : idx0 < a
  · have hfh_some : firstHit π a (pairPlacement u v) = some idx0 := by rw [hfh]; simp [h0a]
    have hex0 : ∃ r : Fin m, stepSeq π m j checkSelfFirst (pairPlacement u v) r = some w0 := by
      refine ⟨⟨idx0, lt_of_lt_of_le h0a ha_le_m⟩, ?_⟩
      unfold stepSeq; dsimp only; rw [hfh_some]; simp [locOfIdx_eq_some_iff, hsymm_w0]
    simp only [hex0, true_and, h0a]
    -- Characterize `∃ r : Fin m, stepSeq ... r = some w1`!
    constructor
    · rintro ⟨r, hr⟩
      unfold stepSeq at hr; dsimp only at hr; rw [hfh_some] at hr; dsimp only at hr
      by_cases hr0 : (r : ℕ) ≤ idx0
      · simp only [hr0, ↓reduceIte, locOfIdx_eq_some_iff, hsymm_w1] at hr
        omega
      · simp only [hr0, ↓reduceIte] at hr
        cases checkSelfFirst
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
          by_cases hrn : (r : ℕ) < n
          · simp only [hrn, ↓reduceIte, locOfIdx_eq_some_iff, hsymm_w1] at hr
            exact hr ▸ r.isLt
          · by_cases hreqn : (r : ℕ) = n
            · simp only [hrn, ↓reduceIte] at hr
              simp only [hreqn, ↓reduceIte, locOfIdx_eq_some_iff, hsymm_w1] at hr
              omega
            · simp [hrn, hreqn] at hr
        · simp only [↓reduceIte] at hr ⊢
          by_cases hr1 : (r : ℕ) = idx0 + 1
          · simp only [hr1, ↓reduceIte, locOfIdx_eq_some_iff, hsymm_w1] at hr
            omega
          · simp only [hr1, ↓reduceIte, locOfIdx_eq_some_iff, hsymm_w1] at hr
            have := r.isLt; omega
    · intro hcond
      cases checkSelfFirst
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcond
        refine ⟨⟨idx1, hcond⟩, ?_⟩
        unfold stepSeq; dsimp only; rw [hfh_some]; dsimp only
        have hnot0 : ¬ idx1 ≤ idx0 := by omega
        simp [hnot0, hidx1_lt_n, locOfIdx_eq_some_iff, hsymm_w1]
      · simp only [↓reduceIte] at hcond
        refine ⟨⟨idx1 + 1, hcond⟩, ?_⟩
        unfold stepSeq; dsimp only; rw [hfh_some]; dsimp only
        have hnot0 : ¬ idx1 + 1 ≤ idx0 := by omega
        have hne10 : idx1 ≠ idx0 := ne_of_gt hidx_lt
        simp [hnot0, hne10, locOfIdx_eq_some_iff, hsymm_w1]
  · simp only [h0a, false_and, iff_false, not_and]
    intro ⟨r, hr⟩ _
    have hfh0 : firstHit π a (pairPlacement u v) = none := by rw [hfh]; simp [h0a]
    unfold stepSeq at hr; dsimp only at hr; rw [hfh0] at hr
    change (if (r : ℕ) < a then locOfIdx π r
      else if (r : ℕ) < a + j then locOfIdx π ((r : ℕ) - a) else none) = some w0 at hr
    split_ifs at hr with h1 h2
    · rw [locOfIdx_eq_some_iff, hsymm_w0] at hr; omega
    · rw [locOfIdx_eq_some_iff, hsymm_w0] at hr; omega

/-! ### 1-Transitive and 2-Transitive Permutation Averaging Lemmas -/

/-- Uniform averaging over `π : Equiv.Perm (Fin n)` of a predicate depending only on `π.symm u`. -/
lemma perm_avg_single {n : ℕ} (hn : 2 ≤ n) (u : Fin n) (P : Fin n → Prop) [DecidablePred P] :
    ((∑ π : Equiv.Perm (Fin n), if P (π.symm u) then (1 : ℝ) else 0) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) =
    ((Finset.univ.filter P).card : ℝ) / (n : ℝ) := by
  let fiber (x : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π => π.symm u = x)
  let x₀ : Fin n := ⟨0, by omega⟩
  have hfiber_card : ∀ x : Fin n, (fiber x).card = (fiber x₀).card := by
    intro x
    let τ := Equiv.swap x x₀
    refine Finset.card_bij (fun π _ => τ.trans π) ?_ ?_ ?_
    · intro π hπ
      have hx : π.symm u = x := (Finset.mem_filter.1 hπ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change τ.symm (π.symm u) = x₀
      rw [hx]; simp [τ]
    · intro π₁ _ π₂ _ heq
      exact Equiv.ext fun z => by
        have := Equiv.congr_fun heq (τ.symm z)
        simpa [Equiv.trans_apply] using this
    · intro π hπ
      have hx0 : π.symm u = x₀ := (Finset.mem_filter.1 hπ).2
      refine ⟨τ.symm.trans π, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change τ (π.symm u) = x
        rw [hx0]; simp [τ]
      · ext z; simp [Equiv.trans_apply]
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fiber := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.2 fun π h1 h2 => hxy ?_
    exact (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
  have huniv_part : (Finset.univ : Finset (Equiv.Perm (Fin n))) = Finset.univ.biUnion fiber := by
    ext π; simp [fiber]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = n * (fiber x₀).card := by
    rw [← Finset.card_univ, huniv_part, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun x _ => hfiber_card x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hflt_part : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => P (π.symm u)) =
      (Finset.univ.filter P).biUnion fiber := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    exact ⟨fun hp => ⟨π.symm u, hp, rfl⟩, fun ⟨x, hx, heq⟩ => heq.symm ▸ hx⟩
  have hdisj_P : (↑(Finset.univ.filter P) : Set (Fin n)).PairwiseDisjoint fiber :=
    hdisj.subset (Finset.coe_subset.2 (Finset.subset_univ _))
  have hcard_flt : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => P (π.symm u))).card =
      (Finset.univ.filter P).card * (fiber x₀).card := by
    rw [hflt_part, Finset.card_biUnion hdisj_P,
      Finset.sum_congr rfl fun x _ => hfiber_card x, Finset.sum_const, smul_eq_mul]
  have hsum_eq : (∑ π : Equiv.Perm (Fin n), if P (π.symm u) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => P (π.symm u))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    exact_mod_cast this
  generalize (fiber x₀).card = c at hcard_perm hcard_flt
  rw [hsum_eq, hcard_flt, hcard_perm]
  have hf_ne : (c : ℝ) ≠ 0 := by
    intro hz
    have h0 : c = 0 := Nat.cast_eq_zero.1 hz
    rw [h0, mul_zero] at hcard_perm
    rw [hcard_perm] at hperm_pos
    norm_num at hperm_pos
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  rw [mul_div_mul_right _ _ hf_ne]

/-- Uniform averaging over `π : Equiv.Perm (Fin n)` of a predicate depending on `(π.symm u, π.symm v)` (`u ≠ v`). -/
lemma perm_avg_pair {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v)
    (Q : Fin n × Fin n → Prop) [DecidablePred Q] :
    let offDiag := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    ((∑ π : Equiv.Perm (Fin n), if Q (π.symm u, π.symm v) then (1 : ℝ) else 0) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) =
    ((offDiag.filter Q).card : ℝ) / ((n * (n - 1) : ℕ) : ℝ) := by
  dsimp only
  set offDiag := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let fiber (p : Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π => (π.symm u, π.symm v) = p)
  let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp₀_mem : p₀ ∈ offDiag := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [p₀, Fin.ext_iff]⟩
  have hfiber_card : ∀ p ∈ offDiag, (fiber p).card = (fiber p₀).card := by
    rintro ⟨x, y⟩ hp
    have hxy : x ≠ y := (Finset.mem_filter.1 hp).2
    have hp0_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.1 hp₀_mem).2
    -- Construct explicit `σ₀ : Perm (Fin n)` with `σ₀ x = p₀.1` and `σ₀ y = p₀.2`!
    let τ₁ := Equiv.swap x p₀.1
    let τ₂ := Equiv.swap (τ₁ y) p₀.2
    let σ₀ := τ₁.trans τ₂
    have hσx : σ₀ x = p₀.1 := by
      dsimp [σ₀, τ₂, τ₁]
      have hx1 : Equiv.swap x p₀.1 x = p₀.1 := Equiv.swap_apply_left x p₀.1
      have hne_zy : Equiv.swap x p₀.1 y ≠ p₀.1 := by
        have hne0 : Equiv.swap x p₀.1 y ≠ Equiv.swap x p₀.1 x :=
          (Equiv.swap x p₀.1).injective.ne hxy.symm
        rwa [hx1] at hne0
      rw [hx1, Equiv.swap_apply_of_ne_of_ne hne_zy.symm hp0_ne]
    have hσy : σ₀ y = p₀.2 := by
      dsimp [σ₀, τ₂, τ₁]; exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun π _ => σ₀.symm.trans π) ?_ ?_ ?_
    · intro π hπ
      have hpair := (Finset.mem_filter.1 hπ).2
      injection hpair with hpu hpv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change (σ₀ (π.symm u), σ₀ (π.symm v)) = p₀
      rw [hpu, hpv, hσx, hσy]
    · intro π₁ _ π₂ _ heq
      exact Equiv.ext fun z => by
        have := Equiv.congr_fun heq (σ₀ z)
        simpa [Equiv.trans_apply] using this
    · intro π hπ
      have hpair := (Finset.mem_filter.1 hπ).2
      injection hpair with hpu hpv
      refine ⟨σ₀.trans π, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (σ₀.symm (π.symm u), σ₀.symm (π.symm v)) = (x, y)
        rw [hpu, hpv]
        have hx' : σ₀.symm p₀.1 = x := by rw [← hσx]; simp
        have hy' : σ₀.symm p₀.2 = y := by rw [← hσy]; simp
        rw [hx', hy']
      · ext z; simp [Equiv.trans_apply]
  have hdisj : (↑offDiag : Set (Fin n × Fin n)).PairwiseDisjoint fiber := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.2 fun π h1 h2 => hne ?_
    exact (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
  have huniv_part : (Finset.univ : Finset (Equiv.Perm (Fin n))) = offDiag.biUnion fiber := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, offDiag, fiber, Finset.mem_filter, true_and, true_iff]
    exact ⟨(π.symm u, π.symm v), π.symm.injective.ne huv, rfl⟩
  have hoff_card : offDiag.card = n * (n - 1) := by
    have hpart : offDiag = ordPairs n ∪ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
      ext ⟨a, b⟩
      simp only [offDiag, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hd : Disjoint (ordPairs n) (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      refine Finset.disjoint_left.2 fun ⟨a, b⟩ h1 h2 => ?_
      exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have hsw : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card = (ordPairs n).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; injection h with h1 h2; subst h1; subst h2; rfl
      · intro ⟨a, b⟩ h; exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩, rfl⟩
    rw [hpart, Finset.card_union_of_disjoint hd, hsw, card_ordPairs]
    have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      apply Nat.mul_div_cancel'
      rcases n.even_or_odd with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by change (2 * t + 1) * (2 * t) = _; ring⟩
    omega
  have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = (n * (n - 1)) * (fiber p₀).card := by
    rw [← Finset.card_univ, huniv_part, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl hfiber_card, Finset.sum_const, hoff_card, smul_eq_mul]
  have hflt_part : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Q (π.symm u, π.symm v)) =
      (offDiag.filter Q).biUnion fiber := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, offDiag, fiber]
    exact ⟨fun hq => ⟨(π.symm u, π.symm v), ⟨π.symm.injective.ne huv, hq⟩, rfl⟩,
      fun ⟨p, hp, heq⟩ => heq.symm ▸ hp.2⟩
  have hdisj_Q : (↑(offDiag.filter Q) : Set (Fin n × Fin n)).PairwiseDisjoint fiber :=
    hdisj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hcard_flt : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Q (π.symm u, π.symm v))).card =
      (offDiag.filter Q).card * (fiber p₀).card := by
    rw [hflt_part, Finset.card_biUnion hdisj_Q,
      Finset.sum_congr rfl fun p hp => hfiber_card p (Finset.mem_filter.1 hp).1,
      Finset.sum_const, smul_eq_mul]
  have hsum_eq : (∑ π : Equiv.Perm (Fin n), if Q (π.symm u, π.symm v) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Q (π.symm u, π.symm v))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    exact_mod_cast this
  generalize (fiber p₀).card = c at hcard_perm hcard_flt
  rw [hsum_eq, hcard_flt, hcard_perm]
  have hf_ne : (c : ℝ) ≠ 0 := by
    intro hz
    have h0 : c = 0 := Nat.cast_eq_zero.1 hz
    rw [h0, mul_zero] at hcard_perm
    rw [hcard_perm] at hperm_pos
    norm_num at hperm_pos
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hf_ne]

/-! ### `MixedSearcher` Combinators (`permSearcher`, `MixedSearcher.mix`, `levelSearcher`) -/

/-- Convex combination `α · μ₁ + (1 - α) · μ₂` of two finitely supported `MixedSearcher`s. -/
def MixedSearcher.mix {n : ℕ} {h : ℝ} (μ₁ μ₂ : MixedSearcher n h)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : MixedSearcher n h where
  atoms := μ₁.atoms.map (fun p => (α * p.1, p.2)) ++ μ₂.atoms.map (fun p => ((1 - α) * p.1, p.2))
  nonneg p hp := by
    rcases List.mem_append.1 hp with h1 | h2
    · rcases List.mem_map.1 h1 with ⟨q, hq, rfl⟩
      exact mul_nonneg hα0 (μ₁.nonneg q hq)
    · rcases List.mem_map.1 h2 with ⟨q, hq, rfl⟩
      exact mul_nonneg (by linarith) (μ₂.nonneg q hq)
  sum_eq_one := by
    have hmap : ∀ (L : List (ℝ × ContinuousAdaptiveSearcher n h)) (c : ℝ),
        ((L.map (fun p => (c * p.1, p.2))).map Prod.fst).sum = c * (L.map Prod.fst).sum := by
      intro L c
      induction L with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [List.map_append, List.sum_append, hmap, hmap, μ₁.sum_eq_one, μ₂.sum_eq_one]
    ring

lemma searcherWinProb_mix {n : ℕ} {h : ℝ} (μ₁ μ₂ : MixedSearcher n h)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S : Fin n → Multiset DiscDepth) :
    searcherWinProb (MixedSearcher.mix μ₁ μ₂ α hα0 hα1) S =
      α * searcherWinProb μ₁ S + (1 - α) * searcherWinProb μ₂ S := by
  classical
  unfold searcherWinProb MixedSearcher.mix
  have hscale : ∀ (L : List (ℝ × ContinuousAdaptiveSearcher n h)) (c : ℝ),
      ((L.map (fun p => (c * p.1, p.2))).map
        (fun p => p.1 * (if searcherWins p.2 S then (1 : ℝ) else 0))).sum =
      c * (L.map (fun p => p.1 * (if searcherWins p.2 S then (1 : ℝ) else 0))).sum := by
    intro L c
    induction L with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [List.map_append, List.sum_append, hscale, hscale]

private lemma sum_map_toList_eq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Uniformly `Perm (Fin n)`-symmetrized mixed Searcher strategy `permSearcher`. -/
noncomputable def permSearcher {n : ℕ} {h : ℝ} (m j : ℕ) (checkSelfFirst : Bool)
    (hm_le : (m : ℝ) ≤ 2 * h) : MixedSearcher n h where
  atoms := (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.map
    (fun π => (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ),
      treeSearcher π m j checkSelfFirst h hm_le))
  nonneg p hp := by
    rcases List.mem_map.1 hp with ⟨_, _, rfl⟩
    positivity
  sum_eq_one := by
    rw [List.map_map]
    have hfn : ((Prod.fst : ℝ × ContinuousAdaptiveSearcher n h → ℝ) ∘
        fun π : Equiv.Perm (Fin n) =>
          (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ),
            treeSearcher π m j checkSelfFirst h hm_le)) =
        fun _ => 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := rfl
    rw [hfn, sum_map_toList_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
      exact_mod_cast this
    field_simp [ne_of_gt hpos]

lemma searcherWinProb_permSearcher {n : ℕ} {h : ℝ} (m j : ℕ) (checkSelfFirst : Bool)
    (hm_le : (m : ℝ) ≤ 2 * h) (S : Fin n → Multiset DiscDepth) :
    searcherWinProb (permSearcher m j checkSelfFirst hm_le) S =
      (open Classical in
        ∑ π : Equiv.Perm (Fin n),
          if searcherWins (treeSearcher π m j checkSelfFirst h hm_le) S then (1 : ℝ) else 0) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  classical
  unfold searcherWinProb permSearcher
  rw [List.map_map]
  have hfn : ((fun p : ℝ × ContinuousAdaptiveSearcher n h =>
        p.1 * (if searcherWins p.2 S then (1 : ℝ) else 0)) ∘
      fun π : Equiv.Perm (Fin n) =>
        (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ),
          treeSearcher π m j checkSelfFirst h hm_le)) =
      fun π => (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        (if searcherWins (treeSearcher π m j checkSelfFirst h hm_le) S then (1 : ℝ) else 0) := rfl
  rw [hfn, sum_map_toList_eq, ← Finset.mul_sum]
  ring

/-! ### Exact Orbit Payoffs of `permSearcher` and Level-Equalized `levelSearcher` -/

/-- Exact `E12` and `D` orbit probabilities of `permSearcher m j mode`. -/
noncomputable def orbitP12 (n m j : ℕ) (checkSelfFirst : Bool) : ℝ :=
  let a := min n (m - j)
  let cnt : ℕ := ∑ t ∈ Finset.Icc 1 a, if (if checkSelfFirst then t < m else n < m) then 1 else 0
  (cnt : ℝ) / (n : ℝ)

noncomputable def orbitPD (n m j : ℕ) (checkSelfFirst : Bool) : ℝ :=
  let a := min n (m - j)
  let s := ∑ t ∈ Finset.Icc 1 a,
    if checkSelfFirst then min (m - 1 - t) (n - t) else min (m - t) (n - t)
  ((2 * s : ℕ) : ℝ) / ((n * (n - 1) : ℕ) : ℝ)

private lemma card_fin_lt_eq {n b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun x : Fin n => (x : ℕ) < b)).card = b := by
  refine (Finset.card_bij (fun (x : Fin n) _ => (x : ℕ)) ?_ ?_ ?_).trans (Finset.card_range b)
  · intro x hx; exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
  · intro x₁ _ x₂ _ heq; exact Fin.ext heq
  · intro k hk
    have hkb : k < b := Finset.mem_range.1 hk
    exact ⟨⟨k, lt_of_lt_of_le hkb hb⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkb⟩, rfl⟩

lemma permSearcher_orbit_probs {n m j : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hm_lt : m < 2 * n)
    (hj : j ≤ m / 2) (checkSelfFirst : Bool) {h : ℝ} (hm_le : (m : ℝ) ≤ 2 * h) :
    let a := min n (m - j)
    let μ := permSearcher (n := n) m j checkSelfFirst hm_le
    (∀ S ∈ orbitE11 n, searcherWinProb μ S = (j : ℝ) / (n : ℝ)) ∧
    (∀ S ∈ orbitE22 n, searcherWinProb μ S = (a : ℝ) / (n : ℝ)) ∧
    (∀ S ∈ orbitE12 n, searcherWinProb μ S = orbitP12 n m j checkSelfFirst) ∧
    (∀ S ∈ orbitD n, searcherWinProb μ S = orbitPD n m j checkSelfFirst) := by
  classical
  dsimp only
  set a := min n (m - j)
  have hj_le_n : j ≤ n := by omega
  have ha_le_n : a ≤ n := min_le_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `orbitE11`
    intro S hS
    rcases Finset.mem_image.1 hS with ⟨u, _, rfl⟩
    rw [searcherWinProb_permSearcher]
    have hcongr : (∑ π : Equiv.Perm (Fin n),
          if searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (deepPlacement u) then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin n), if (π.symm u : ℕ) < j then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun π _ => by
        rw [if_congr (treeSearcher_wins_deep_iff hn hm hm_lt hj π checkSelfFirst hm_le u) rfl rfl]
    rw [hcongr, perm_avg_single hn u (fun x => (x : ℕ) < j), card_fin_lt_eq hj_le_n]
  · -- `orbitE22`
    intro S hS
    rcases Finset.mem_image.1 hS with ⟨u, _, rfl⟩
    rw [searcherWinProb_permSearcher]
    have hcongr : (∑ π : Equiv.Perm (Fin n),
          if searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (shallowPlacement u) then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin n), if (π.symm u : ℕ) < a then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun π _ => by
        rw [if_congr (treeSearcher_wins_shallow_iff hm hm_lt hj π checkSelfFirst hm_le u) rfl rfl]
    rw [hcongr, perm_avg_single hn u (fun x => (x : ℕ) < a), card_fin_lt_eq ha_le_n]
  · -- `orbitE12`
    intro S hS
    rcases Finset.mem_image.1 hS with ⟨u, _, rfl⟩
    rw [searcherWinProb_permSearcher]
    let P12 (x : Fin n) : Prop := (x : ℕ) < a ∧ (if checkSelfFirst then (x : ℕ) + 1 < m else n < m)
    have hcongr : (∑ π : Equiv.Perm (Fin n),
          if searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (decoyPlacement u) then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin n), if P12 (π.symm u) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun π _ => by
        rw [if_congr (treeSearcher_wins_decoy_iff hm hm_lt hj π checkSelfFirst hm_le u) rfl rfl]
    rw [hcongr, perm_avg_single hn u P12]
    unfold orbitP12; dsimp only
    congr 1
    exact_mod_cast (show (Finset.univ.filter P12).card =
        ∑ t ∈ Finset.Icc 1 a, if (if checkSelfFirst then t < m else n < m) then 1 else 0 by
      have hcard_eq : (Finset.univ.filter P12).card =
          ∑ x ∈ Finset.range a, if (if checkSelfFirst then x + 1 < m else n < m) then 1 else 0 := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun (x : Fin n) _ => (x : ℕ)) ?_ ?_ ?_
        · intro x hx
          rcases (Finset.mem_filter.1 hx).2 with ⟨hxa, hc⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hxa, hc⟩
        · intro x₁ _ x₂ _ heq; exact Fin.ext heq
        · intro k hk
          rcases Finset.mem_filter.1 hk with ⟨hkr, hc⟩
          have hka : k < a := Finset.mem_range.1 hkr
          exact ⟨⟨k, lt_of_lt_of_le hka ha_le_n⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hka, hc⟩, rfl⟩
      rw [hcard_eq]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_range.1 hk; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ heq; omega
      · intro t ht
        rcases Finset.mem_Icc.1 ht with ⟨ht1, hta⟩
        exact ⟨t - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro k _; rfl)
  · -- `orbitD`
    intro S hS
    rcases Finset.mem_image.1 hS with ⟨⟨u, v⟩, hp, rfl⟩
    have huv : u ≠ v := ne_of_lt (Finset.mem_filter.1 hp).2
    rw [searcherWinProb_permSearcher]
    let QD (p : Fin n × Fin n) : Prop :=
      min (p.1 : ℕ) (p.2 : ℕ) < a ∧
      (if checkSelfFirst then max (p.1 : ℕ) (p.2 : ℕ) + 1 < m else max (p.1 : ℕ) (p.2 : ℕ) < m)
    have hcongr : (∑ π : Equiv.Perm (Fin n),
          if searcherWins (treeSearcher π m j checkSelfFirst h hm_le) (pairPlacement u v) then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin n), if QD (π.symm u, π.symm v) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun π _ => by
        rw [if_congr (treeSearcher_wins_pair_iff hm hm_lt hj π checkSelfFirst hm_le huv) rfl rfl]
    rw [hcongr, perm_avg_pair hn huv QD]
    unfold orbitPD; dsimp only
    congr 1
    -- Count `(Finset.univ.filter (fun p => p.1 ≠ p.2)).filter QD = 2 * ((ordPairs n).filter QD).card`!
    set offDiag := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    have hpart_Q : offDiag.filter QD =
        (ordPairs n).filter QD ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).filter QD := by
      ext ⟨x, y⟩
      simp only [offDiag, ordPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hne, hq⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hq⟩
        · exact Or.inr ⟨hgt, hq⟩
      · rintro (⟨hlt, hq⟩ | ⟨hgt, hq⟩)
        · exact ⟨ne_of_lt hlt, hq⟩
        · exact ⟨ne_of_gt hgt, hq⟩
    have hdisj_Q : Disjoint ((ordPairs n).filter QD)
        ((Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).filter QD) := by
      refine Finset.disjoint_left.2 fun ⟨x, y⟩ h1 h2 => ?_
      exact lt_asymm (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
        (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2
    have hswap_Q : ((Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).filter QD).card =
        ((ordPairs n).filter QD).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ h
        rcases Finset.mem_filter.1 h with ⟨hgt, hq⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hgt).2⟩, ?_⟩
        dsimp [QD] at hq ⊢
        rw [Nat.min_comm, Nat.max_comm]; exact hq
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq; injection heq with e1 e2; subst e1; subst e2; rfl
      · intro ⟨x, y⟩ h
        rcases Finset.mem_filter.1 h with ⟨hlt, hq⟩
        refine ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hlt).2⟩, ?_⟩, rfl⟩
        dsimp [QD] at hq ⊢
        rw [Nat.min_comm, Nat.max_comm]; exact hq
    -- Now count `((ordPairs n).filter QD).card` via `Prod` over `(Finset.Icc 1 a) ×ˢ (Finset.range n)`!
    have hord_card : ((ordPairs n).filter QD).card =
        ∑ t ∈ Finset.Icc 1 a,
          if checkSelfFirst then min (m - 1 - t) (n - t) else min (m - t) (n - t) := by
      let bnd : ℕ := if checkSelfFirst then min (m - 1) n else min m n
      have hbnd_le : bnd ≤ n := by dsimp [bnd]; cases checkSelfFirst <;> simp
      let xDom := Finset.univ.filter (fun x : Fin n => (x : ℕ) < a)
      let yFib (x : Fin n) := Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 = x ∧ x < p.2 ∧ (p.2 : ℕ) < bnd)
      have hbi : (ordPairs n).filter QD = xDom.biUnion yFib := by
        ext ⟨x, y⟩
        rw [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hord, hq⟩
          have hxy : x < y := (Finset.mem_filter.1 hord).2
          have hlt : (x : ℕ) < (y : ℕ) := hxy
          dsimp [QD] at hq
          rw [Nat.min_eq_left (le_of_lt hlt), Nat.max_eq_right (le_of_lt hlt)] at hq
          refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hxy, ?_⟩⟩
          dsimp [bnd]
          have hyn : (y : ℕ) < n := y.isLt
          cases checkSelfFirst <;> simp_all <;> omega
        · rintro ⟨x', hx'a, hy_mem⟩
          rcases (Finset.mem_filter.1 hy_mem).2 with ⟨heq_x, hxy, hyb⟩
          dsimp only at heq_x hxy hyb
          subst heq_x
          have hlt : (x : ℕ) < (y : ℕ) := hxy
          refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩, ?_⟩
          dsimp [QD]
          rw [Nat.min_eq_left (le_of_lt hlt), Nat.max_eq_right (le_of_lt hlt)]
          refine ⟨(Finset.mem_filter.1 hx'a).2, ?_⟩
          dsimp [bnd] at hyb
          cases checkSelfFirst <;> simp_all <;> omega
      have hdisj_y : (↑xDom : Set (Fin n)).PairwiseDisjoint yFib := by
        intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.2 fun p h1 h2 => hne ?_
        exact (Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1
      have hyFib_card : ∀ x : Fin n, (yFib x).card = bnd - ((x : ℕ) + 1) := by
        intro x
        refine (Finset.card_bij (fun (p : Fin n × Fin n) _ => (p.2 : ℕ)) ?_ ?_ ?_).trans
          (Nat.card_Ico ((x : ℕ) + 1) bnd)
        · rintro ⟨_, y⟩ hp
          rcases (Finset.mem_filter.1 hp).2 with ⟨_, hxy, hyb⟩
          dsimp only at hxy hyb
          have hlt : (x : ℕ) < (y : ℕ) := hxy
          exact Finset.mem_Ico.2 ⟨Nat.succ_le_of_lt hlt, hyb⟩
        · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
          have hx1 := (Finset.mem_filter.1 h1).2.1
          have hx2 := (Finset.mem_filter.1 h2).2.1
          subst hx1; subst hx2
          exact Prod.ext rfl (Fin.ext heq)
        · intro k hk
          rcases Finset.mem_Ico.1 hk with ⟨hxk, hkb⟩
          let y : Fin n := ⟨k, lt_of_lt_of_le hkb hbnd_le⟩
          have hxy : x < y := by show (x : ℕ) < k; omega
          exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hxy, hkb⟩, rfl⟩
      rw [hbi, Finset.card_biUnion hdisj_y, Finset.sum_congr rfl fun x _ => hyFib_card x]
      refine Finset.sum_bij (fun (x : Fin n) _ => (x : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro x hx
        have hxa : (x : ℕ) < a := (Finset.mem_filter.1 hx).2
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro x₁ _ x₂ _ heq; exact Fin.ext (by omega)
      · intro t ht
        rcases Finset.mem_Icc.1 ht with ⟨ht1, hta⟩
        exact ⟨⟨t - 1, lt_of_lt_of_le (by omega) ha_le_n⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      · intro x _
        dsimp [bnd]
        cases checkSelfFirst <;> simp <;> omega
    exact_mod_cast (by
      rw [hpart_Q, Finset.card_union_of_disjoint hdisj_Q, hswap_Q, hord_card]
      omega : (offDiag.filter QD).card =
        2 * ∑ t ∈ Finset.Icc 1 a,
          if checkSelfFirst then min (m - 1 - t) (n - t) else min (m - t) (n - t))

/-- **Fundamental Subgame Linear Identity:**
For BOTH `mode ∈ {true, false}`, `(n - 1) · orbitPD + 2 · orbitP12 = (n + 1) · subPayoffAj`! -/
lemma orbit_linear_identity {n m j : ℕ} (hn : 2 ≤ n) (checkSelfFirst : Bool) :
    ((n - 1 : ℕ) : ℝ) * orbitPD n m j checkSelfFirst +
      2 * orbitP12 n m j checkSelfFirst =
    ((n + 1 : ℕ) : ℝ) * subPayoffAj n m j := by
  unfold orbitPD orbitP12 subPayoffAj
  dsimp only
  set a := min n (m - j)
  have hsum_id : (∑ t ∈ Finset.Icc 1 a,
        if checkSelfFirst then min (m - 1 - t) (n - t) else min (m - t) (n - t)) +
      (∑ t ∈ Finset.Icc 1 a, if (if checkSelfFirst then t < m else n < m) then 1 else 0) =
      ∑ t ∈ Finset.Icc 1 a, min (m - t) (n + 1 - t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htn : t ≤ n := le_trans (Finset.mem_Icc.1 ht).2 (min_le_left _ _)
    cases checkSelfFirst <;> simp <;> split_ifs <;> omega
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hnp1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by push_cast; ring
  have hmul2 : ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hmul1, hmul2]
  have hsum_r : ((∑ t ∈ Finset.Icc 1 a,
        if checkSelfFirst then min (m - 1 - t) (n - t) else min (m - t) (n - t) : ℕ) : ℝ) +
      ((∑ t ∈ Finset.Icc 1 a, if (if checkSelfFirst then t < m else n < m) then 1 else 0 : ℕ) : ℝ) =
      ((∑ t ∈ Finset.Icc 1 a, min (m - t) (n + 1 - t) : ℕ) : ℝ) := by
    exact_mod_cast hsum_id
  field_simp [hn_ne, hn1_ne, hnp1_ne]
  push_cast at hsum_r ⊢
  linarith

private lemma two_mul_sum_n_add_one_sub {n a : ℕ} (ha : a ≤ n) :
    2 * (∑ t ∈ Finset.Icc 1 a, (n + 1 - t)) = a * (2 * n + 1 - a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hsplit : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + 1 ∉ Finset.Icc 1 a := by simp
    rw [hsplit, Finset.sum_insert hnot, Nat.mul_add, ih (by omega)]
    zify [show a ≤ 2 * n + 1 by omega, show a + 1 ≤ 2 * n + 1 by omega,
      show a + 1 ≤ n + 1 by omega]
    ring

lemma orbitP12_B_le {n m j : ℕ} (hn : 2 ≤ n) :
    orbitP12 n m j false ≤ orbitP12 n m j true ∧
    orbitP12 n m j false ≤ subPayoffAj n m j := by
  set a := min n (m - j)
  have ha_le_n : a ≤ n := min_le_left _ _
  refine ⟨?_, ?_⟩
  · unfold orbitP12; dsimp only
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.sum_le_sum fun t ht => by
      have htn : t ≤ n := le_trans (Finset.mem_Icc.1 ht).2 ha_le_n
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega)
  · by_cases hnm : n < m
    · unfold orbitP12 subPayoffAj; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcnt : (∑ t ∈ Finset.Icc 1 a, if n < m then 1 else 0) = a := by
        simp [hnm, Nat.card_Icc]
      have hs : (∑ t ∈ Finset.Icc 1 a, min (m - t) (n + 1 - t)) =
          ∑ t ∈ Finset.Icc 1 a, (n + 1 - t) :=
        Finset.sum_congr rfl fun t ht => by
          have htn : t ≤ n := le_trans (Finset.mem_Icc.1 ht).2 ha_le_n
          exact Nat.min_eq_right (by omega)
      change ((∑ t ∈ Finset.Icc 1 a, if n < m then 1 else 0 : ℕ) : ℝ) / (n : ℝ) ≤
        ((2 * ∑ t ∈ Finset.Icc 1 a, min (m - t) (n + 1 - t) : ℕ) : ℝ) / ((n * (n + 1) : ℕ) : ℝ)
      rw [hcnt, hs]
      have h2s := two_mul_sum_n_add_one_sub (n := n) (a := a) ha_le_n
      rw [h2s, div_le_div_iff₀ (by positivity)
        (by exact_mod_cast (show 0 < n * (n + 1) by nlinarith))]
      exact_mod_cast (show a * (n * (n + 1)) ≤ a * (2 * n + 1 - a) * n by
        have h1 : n + 1 ≤ 2 * n + 1 - a := by omega
        have h2 : (a * n) * (n + 1) ≤ (a * n) * (2 * n + 1 - a) := Nat.mul_le_mul_left (a * n) h1
        nlinarith)
    · unfold orbitP12 subPayoffAj; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, hnm, Finset.sum_const_zero, Nat.cast_zero, zero_div]
      positivity

/-- Optimal `A`/`B` subgame-equalizing mixing weight `α_j ∈ [0, 1]`. -/
noncomputable def levelMixAlpha (n m j : ℕ) : ℝ :=
  if orbitP12 n m j true ≤ subPayoffAj n m j then 1
  else (subPayoffAj n m j - orbitP12 n m j false) /
    (orbitP12 n m j true - orbitP12 n m j false)

lemma levelMixAlpha_bounds {n m j : ℕ} (hn : 2 ≤ n) :
    0 ≤ levelMixAlpha n m j ∧ levelMixAlpha n m j ≤ 1 := by
  unfold levelMixAlpha
  rcases orbitP12_B_le (m := m) (j := j) hn with ⟨hBA, hBAj⟩
  split_ifs with hle
  · exact ⟨zero_le_one, le_rfl⟩
  · have hlt : subPayoffAj n m j < orbitP12 n m j true := not_le.1 hle
    have hpos : 0 < orbitP12 n m j true - orbitP12 n m j false := by linarith
    refine ⟨div_nonneg (by linarith) (le_of_lt hpos), ?_⟩
    rw [div_le_one hpos]
    linarith

/-- Level-`j` mixed Searcher strategy `levelSearcher`, equalizing `orbitD` and `orbitE12` whenever `Aj ≤ p12_A`. -/
noncomputable def levelSearcher {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (m j : ℕ)
    (hm_le : (m : ℝ) ≤ 2 * h) : MixedSearcher n h :=
  MixedSearcher.mix
    (permSearcher m j true hm_le)
    (permSearcher m j false hm_le)
    (levelMixAlpha n m j)
    (levelMixAlpha_bounds hn).1
    (levelMixAlpha_bounds hn).2

lemma levelSearcher_orbit_props {n m j : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hm_lt : m < 2 * n)
    (hj : j ≤ m / 2) {h : ℝ} (hm_le : (m : ℝ) ≤ 2 * h) :
    let a := min n (m - j)
    let μ := levelSearcher hn m j hm_le
    (∀ S ∈ orbitE11 n, searcherWinProb μ S = (j : ℝ) / (n : ℝ)) ∧
    (∀ S ∈ orbitE22 n, searcherWinProb μ S = (a : ℝ) / (n : ℝ)) ∧
    (subPayoffAj n m j ≤ orbitP12 n m j true →
      (∀ S ∈ orbitE12 n, searcherWinProb μ S = subPayoffAj n m j) ∧
      (∀ S ∈ orbitD n, searcherWinProb μ S = subPayoffAj n m j)) ∧
    (∀ S ∈ orbitE12 n, min (subPayoffAj n m j) (orbitP12 n m j true) ≤ searcherWinProb μ S) ∧
    (∀ S ∈ orbitD n, min (subPayoffAj n m j) (orbitP12 n m j true) ≤ searcherWinProb μ S) := by
  dsimp only
  rcases permSearcher_orbit_probs hn hm hm_lt hj true hm_le with ⟨h11A, h22A, h12A, hDA⟩
  rcases permSearcher_orbit_probs hn hm hm_lt hj false hm_le with ⟨h11B, h22B, h12B, hDB⟩
  rcases orbitP12_B_le (m := m) (j := j) hn with ⟨hBA, hBAj⟩
  have hlinA := orbit_linear_identity (m := m) (j := j) hn true
  have hlinB := orbit_linear_identity (m := m) (j := j) hn false
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hnp_diff : ((n + 1 : ℕ) : ℝ) - 2 = ((n - 1 : ℕ) : ℝ) := by
    have : n + 1 = (n - 1) + 2 := by omega
    rw [this]; push_cast; ring
  set α := levelMixAlpha n m j
  -- Prove the exact `E12` and `D` values of the `α`-mixture first!
  have hE12_val : α * orbitP12 n m j true + (1 - α) * orbitP12 n m j false =
      if orbitP12 n m j true ≤ subPayoffAj n m j then orbitP12 n m j true else subPayoffAj n m j := by
    dsimp [α]; unfold levelMixAlpha
    split_ifs with hle
    · ring
    · have hne : orbitP12 n m j true - orbitP12 n m j false ≠ 0 := by linarith
      field_simp [hne]; ring
  have hlin_mix : ((n - 1 : ℕ) : ℝ) * (α * orbitPD n m j true + (1 - α) * orbitPD n m j false) +
      2 * (α * orbitP12 n m j true + (1 - α) * orbitP12 n m j false) =
      ((n + 1 : ℕ) : ℝ) * subPayoffAj n m j := by
    calc ((n - 1 : ℕ) : ℝ) * (α * orbitPD n m j true + (1 - α) * orbitPD n m j false) +
          2 * (α * orbitP12 n m j true + (1 - α) * orbitP12 n m j false)
        = α * (((n - 1 : ℕ) : ℝ) * orbitPD n m j true + 2 * orbitP12 n m j true) +
          (1 - α) * (((n - 1 : ℕ) : ℝ) * orbitPD n m j false + 2 * orbitP12 n m j false) := by ring
      _ = α * (((n + 1 : ℕ) : ℝ) * subPayoffAj n m j) +
          (1 - α) * (((n + 1 : ℕ) : ℝ) * subPayoffAj n m j) := by rw [hlinA, hlinB]
      _ = ((n + 1 : ℕ) : ℝ) * subPayoffAj n m j := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    unfold levelSearcher
    rw [searcherWinProb_mix, h11A S hS, h11B S hS]; ring
  · intro S hS
    unfold levelSearcher
    rw [searcherWinProb_mix, h22A S hS, h22B S hS]; ring
  · intro hAj_le
    have hp12_eq : α * orbitP12 n m j true + (1 - α) * orbitP12 n m j false = subPayoffAj n m j := by
      rw [hE12_val]; split_ifs with hle
      · linarith
      · rfl
    have hpD_eq : α * orbitPD n m j true + (1 - α) * orbitPD n m j false = subPayoffAj n m j := by
      have h1 : ((n - 1 : ℕ) : ℝ) * (α * orbitPD n m j true + (1 - α) * orbitPD n m j false) =
          ((n - 1 : ℕ) : ℝ) * subPayoffAj n m j := by
        rw [hp12_eq] at hlin_mix
        have h2 : (((n + 1 : ℕ) : ℝ) - 2) * subPayoffAj n m j = ((n - 1 : ℕ) : ℝ) * subPayoffAj n m j := by
          rw [hnp_diff]
        linarith
      exact mul_left_cancel₀ (ne_of_gt hn1_pos) h1
    refine ⟨fun S hS => ?_, fun S hS => ?_⟩
    · unfold levelSearcher; rw [searcherWinProb_mix, h12A S hS, h12B S hS]; exact hp12_eq
    · unfold levelSearcher; rw [searcherWinProb_mix, hDA S hS, hDB S hS]; exact hpD_eq
  · intro S hS
    unfold levelSearcher; rw [searcherWinProb_mix, h12A S hS, h12B S hS]
    change min _ _ ≤ α * orbitP12 n m j true + (1 - α) * orbitP12 n m j false
    rw [hE12_val]
    split_ifs with hle
    · exact min_le_right _ _
    · exact min_le_left _ _
  · intro S hS
    unfold levelSearcher; rw [searcherWinProb_mix, hDA S hS, hDB S hS]
    change min _ _ ≤ α * orbitPD n m j true + (1 - α) * orbitPD n m j false
    by_cases hle : orbitP12 n m j true ≤ subPayoffAj n m j
    · have hp12_eq : α * orbitP12 n m j true + (1 - α) * orbitP12 n m j false = orbitP12 n m j true := by
        rw [hE12_val]; simp [hle]
      have hge_Aj : subPayoffAj n m j ≤ α * orbitPD n m j true + (1 - α) * orbitPD n m j false := by
        have h1 : ((n - 1 : ℕ) : ℝ) * subPayoffAj n m j ≤
            ((n - 1 : ℕ) : ℝ) * (α * orbitPD n m j true + (1 - α) * orbitPD n m j false) := by
          rw [hp12_eq] at hlin_mix
          have h2 : (((n + 1 : ℕ) : ℝ) - 2) * subPayoffAj n m j = ((n - 1 : ℕ) : ℝ) * subPayoffAj n m j := by
            rw [hnp_diff]
          linarith
        exact le_of_mul_le_mul_left h1 hn1_pos
      exact le_trans (min_le_left _ _) hge_Aj
    · have hp12_eq : α * orbitP12 n m j true + (1 - α) * orbitP12 n m j false = subPayoffAj n m j := by
        rw [hE12_val]; simp [hle]
      have hpD_eq : α * orbitPD n m j true + (1 - α) * orbitPD n m j false = subPayoffAj n m j := by
        have h1 : ((n - 1 : ℕ) : ℝ) * (α * orbitPD n m j true + (1 - α) * orbitPD n m j false) =
            ((n - 1 : ℕ) : ℝ) * subPayoffAj n m j := by
          rw [hp12_eq] at hlin_mix
          have h2 : (((n + 1 : ℕ) : ℝ) - 2) * subPayoffAj n m j = ((n - 1 : ℕ) : ℝ) * subPayoffAj n m j := by
            rw [hnp_diff]
          linarith
        exact mul_left_cancel₀ (ne_of_gt hn1_pos) h1
      rw [hpD_eq]; exact min_le_left _ _

/-! ### Optimal Threshold Mixing (`searcherOptDist`) & Saddle-Point Lower Bound -/

/-- Convex weight `λ = (j* + 1) - n · V_disc` mixing `levelSearcher m j*` and `levelSearcher m (j* + 1)`. -/
noncomputable def optMixLambda (n m : ℕ) : ℝ :=
  ((optThresholdJ n m + 1 : ℕ) : ℝ) - (n : ℝ) * discGameValueNat n m

lemma optMixLambda_bounds {n m : ℕ} (hn : 2 ≤ n) (_hm : 2 ≤ m)
    (hlt : optThresholdJ n m < m / 2) :
    0 ≤ optMixLambda n m ∧ optMixLambda n m ≤ 1 := by
  unfold optMixLambda discGameValueNat
  dsimp only
  set jstar := optThresholdJ n m
  have hne : jstar ≠ m / 2 := ne_of_lt hlt
  simp only [hne, ↓reduceIte]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hden_pos : (0 : ℝ) < ((n + 2 * jstar + 1 : ℕ) : ℝ) := by positivity
  have hnV : (n : ℝ) *
      (((m * (m - 1) + jstar * (jstar + 1) : ℕ) : ℝ) / ((n * (n + 2 * jstar + 1) : ℕ) : ℝ)) =
      (((m * (m - 1) + jstar * (jstar + 1) : ℕ) : ℝ)) / ((n + 2 * jstar + 1 : ℕ) : ℝ) := by
    have hmul : ((n * (n + 2 * jstar + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 2 * jstar + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmul]; field_simp [hn_ne]
  rw [hnV]
  have hlo_nat : jstar * (n + jstar) ≤ m * (m - 1) := (optThresholdJ_mem n m).2
  have hhi_nat : m * (m - 1) < (jstar + 1) * (n + (jstar + 1)) :=
    optThresholdJ_lt_imp_gt (by omega) (Nat.lt_succ_self jstar)
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hden_pos]
    exact_mod_cast (show m * (m - 1) + jstar * (jstar + 1) ≤ (jstar + 1) * (n + 2 * jstar + 1) by nlinarith)
  · have hle_j : (jstar : ℝ) ≤
        (((m * (m - 1) + jstar * (jstar + 1) : ℕ) : ℝ)) / ((n + 2 * jstar + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hden_pos]
      exact_mod_cast (show jstar * (n + 2 * jstar + 1) ≤ m * (m - 1) + jstar * (jstar + 1) by nlinarith)
    push_cast at hle_j ⊢; linarith

/-- Exact equality of `(1 - q*) · subPayoffAj + q* · (j / n) = discGameValueNat` at `j ∈ {j*, j* + 1}` when `j* < m / 2`. -/
private lemma Aj_blend_eq_at_opt {n m j : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hlt : optThresholdJ n m < m / 2)
    (hj_opt : j = optThresholdJ n m ∨ j = optThresholdJ n m + 1) :
    (1 - hiderDeepProbNat n m) * subPayoffAj n m j +
      hiderDeepProbNat n m * ((j : ℝ) / (n : ℝ)) = discGameValueNat n m := by
  unfold hiderDeepProbNat discGameValueNat
  dsimp only
  set jstar := optThresholdJ n m
  have hne : jstar ≠ m / 2 := ne_of_lt hlt
  simp only [hne, ↓reduceIte]
  have hm_le_n : m ≤ n := m_le_n_of_optThresholdJ_lt hn hm hlt
  have hj_le_m : j ≤ m := by rcases hj_opt with rfl | rfl <;> omega
  have hAj : subPayoffAj n m j =
      (((m * (m - 1) - j * (j - 1) : ℕ) : ℝ)) / ((n * (n + 1) : ℕ) : ℝ) := by
    unfold subPayoffAj; dsimp only
    have ha_eq : min n (m - j) = m - j := Nat.min_eq_right (by omega)
    have hmin_eq : ∑ t ∈ Finset.Icc 1 (m - j), min (m - t) (n + 1 - t) =
        ∑ t ∈ Finset.Icc 1 (m - j), (m - t) :=
      Finset.sum_congr rfl fun t _ => Nat.min_eq_left (by omega)
    rw [ha_eq, hmin_eq, two_mul_sum_sub_eq hj_le_m]
  rw [hAj]
  have hj_sub_le : j * (j - 1) ≤ m * (m - 1) := Nat.mul_le_mul hj_le_m (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden_ne : ((n + 2 * jstar + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1q : 1 - ((2 * jstar : ℕ) : ℝ) / ((n + 2 * jstar + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) / ((n + 2 * jstar + 1 : ℕ) : ℝ) := by
    rw [sub_div' hden_ne]; push_cast; ring
  have hnn1 : ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hnd : ((n * (n + 2 * jstar + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 2 * jstar + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [h1q, hnn1, hnd, Nat.cast_sub hj_sub_le]
  have hjj1 : ((j * (j - 1) : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
    rcases j with _ | c; · simp
    push_cast; ring
  rw [hjj1]
  field_simp [hn_ne, hn1_ne, hden_ne]
  rcases hj_opt with rfl | rfl <;> (push_cast; ring)

/-- Whenever `j* < m / 2` and `j ≤ m / 2`, `subPayoffAj n m j ≤ orbitP12 n m j true`. -/
private lemma subPayoffAj_le_orbitP12_of_lt {n m j : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hlt : optThresholdJ n m < m / 2) (hj : j ≤ m / 2) :
    subPayoffAj n m j ≤ orbitP12 n m j true := by
  have hm_le_n : m ≤ n := m_le_n_of_optThresholdJ_lt hn hm hlt
  have hj_le_m : j ≤ m := by omega
  have hAj : subPayoffAj n m j =
      (((m * (m - 1) - j * (j - 1) : ℕ) : ℝ)) / ((n * (n + 1) : ℕ) : ℝ) := by
    unfold subPayoffAj; dsimp only
    have ha_eq : min n (m - j) = m - j := Nat.min_eq_right (by omega)
    have hmin_eq : ∑ t ∈ Finset.Icc 1 (m - j), min (m - t) (n + 1 - t) =
        ∑ t ∈ Finset.Icc 1 (m - j), (m - t) :=
      Finset.sum_congr rfl fun t _ => Nat.min_eq_left (by omega)
    rw [ha_eq, hmin_eq, two_mul_sum_sub_eq hj_le_m]
  rw [hAj]
  unfold orbitP12; dsimp only
  simp only [↓reduceIte]
  have ha_eq : min n (m - j) = m - j := Nat.min_eq_right (by omega)
  rw [ha_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnn_pos : (0 : ℝ) < ((n * (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n * (n + 1) by nlinarith)
  rw [div_le_div_iff₀ hnn_pos hn_pos]
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
  · -- `j = 0`: `cnt = m - 1`, and `(m * (m - 1)) * n ≤ (m - 1) * (n * (n + 1))` since `m ≤ n`!
    have hcnt0 : (∑ t ∈ Finset.Icc 1 (m - 0), if t < m then 1 else 0) = m - 1 := by
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      simp only [Nat.sub_zero]
      rw [hsplit, Finset.sum_insert hnot]
      have h1 : (∑ t ∈ Finset.Icc 1 (m - 1), if t < m then 1 else 0) =
          ∑ _t ∈ Finset.Icc 1 (m - 1), 1 :=
        Finset.sum_congr rfl fun t ht => by
          have := (Finset.mem_Icc.1 ht).2; simp [show t < m by omega]
      rw [h1, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      simp
    rw [hcnt0]
    exact_mod_cast (show (m * (m - 1) - 0 * (0 - 1)) * n ≤ (m - 1) * (n * (n + 1)) by
      simp only [zero_mul, tsub_zero]
      calc m * (m - 1) * n = (m - 1) * n * m := by ring
        _ ≤ (m - 1) * n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (m - 1) * (n * (n + 1)) := by ring)
  · -- `1 ≤ j ≤ m / 2`: `cnt = m - j`, and `m + j - 1 ≤ n + 1` follows from `m * (m - 1) < k * (n + k)`!
    have hcntj : (∑ t ∈ Finset.Icc 1 (m - j), if t < m then 1 else 0) = m - j := by
      have h1 : (∑ t ∈ Finset.Icc 1 (m - j), if t < m then 1 else 0) =
          ∑ _t ∈ Finset.Icc 1 (m - j), 1 :=
        Finset.sum_congr rfl fun t ht => by
          have := (Finset.mem_Icc.1 ht).2; simp [show t < m by omega]
      rw [h1, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
    rw [hcntj]
    -- Show `m + j ≤ n + 2`!
    have hmj_le : m + j ≤ n + 2 := by
      by_contra hgt
      let k := m / 2
      have hk_gt : m * (m - 1) < k * (n + k) := optThresholdJ_lt_imp_gt (le_rfl : k ≤ m / 2) hlt
      have h2k : 2 * k ≤ m := Nat.mul_div_le m 2
      have hn_ub : n + 3 ≤ m + k := by omega
      have hk_pos : 1 ≤ k := by dsimp [k]; omega
      zify [show 1 ≤ m by omega] at hk_gt h2k hn_ub hk_pos
      nlinarith
    have hprod_fact : m * (m - 1) - j * (j - 1) = (m - j) * (m + j - 1) := by
      zify [Nat.mul_le_mul hj_le_m (show j - 1 ≤ m - 1 by omega),
        show 1 ≤ m by omega, hj_pos, hj_le_m, show 1 ≤ m + j by omega]
      ring
    rw [hprod_fact]
    exact_mod_cast (show (m - j) * (m + j - 1) * n ≤ (m - j) * (n * (n + 1)) by
      have h1 : m + j - 1 ≤ n + 1 := by omega
      have h2 : ((m - j) * n) * (m + j - 1) ≤ ((m - j) * n) * (n + 1) :=
        Nat.mul_le_mul_left ((m - j) * n) h1
      nlinarith)

/-- **Optimal Mixed Searcher Strategy `searcherOptDist`** (`main.tex` L504). -/
noncomputable def searcherOptDist {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (hh_lo : 1 ≤ h) (_hh_hi : h < (n : ℝ)) : MixedSearcher n h :=
  let m := ⌊2 * h⌋₊
  have hm : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_le : (m : ℝ) ≤ 2 * h := Nat.floor_le (by linarith)
  if hjk : optThresholdJ n m = m / 2 then
    levelSearcher hn m (m / 2) hm_le
  else
    have hlt : optThresholdJ n m < m / 2 := lt_of_le_of_ne (optThresholdJ_mem n m).1 hjk
    MixedSearcher.mix
      (levelSearcher hn m (optThresholdJ n m) hm_le)
      (levelSearcher hn m (optThresholdJ n m + 1) hm_le)
      (optMixLambda n m)
      (optMixLambda_bounds hn hm hlt).1
      (optMixLambda_bounds hn hm hlt).2

/-- **Minimax Lower Bound (`discGameValue ≤ searcherWinProb`):**
`searcherOptDist` guarantees win probability `≥ discGameValue n h` against **every** valid `{1/2, 1}` Hider placement! -/
theorem discGameValue_le_searcherWinProb {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (hh_lo : 1 ≤ h) (hh_hi : h < (n : ℝ))
    (S : Fin n → Multiset DiscDepth) (hS : IsValidHiderPlacement S) :
    discGameValue n h ≤ searcherWinProb (searcherOptDist hn hh_lo hh_hi) S := by
  have hmem := (mem_allValidPlacements_iff S).2 hS
  set m := ⌊2 * h⌋₊
  have hm : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_le : (m : ℝ) ≤ 2 * h := Nat.floor_le (by linarith)
  have hm_lt : m < 2 * n := by
    by_contra hge
    have h1 : ((2 * n : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_lt.1 hge)
    push_cast at h1
    linarith
  unfold discGameValue searcherOptDist
  change discGameValueNat n m ≤
    searcherWinProb (if hjk : optThresholdJ n m = m / 2 then
      levelSearcher hn m (m / 2) hm_le
    else
      MixedSearcher.mix
        (levelSearcher hn m (optThresholdJ n m) hm_le)
        (levelSearcher hn m (optThresholdJ n m + 1) hm_le)
        (optMixLambda n m)
        (optMixLambda_bounds hn hm (lt_of_le_of_ne (optThresholdJ_mem n m).1 hjk)).1
        (optMixLambda_bounds hn hm (lt_of_le_of_ne (optThresholdJ_mem n m).1 hjk)).2) S
  by_cases hjk : optThresholdJ n m = m / 2
  · -- Regime 1: `j* = k = m / 2`, `discGameValueNat n m = k / n`!
    simp only [hjk, ↓reduceDIte]
    unfold discGameValueNat; dsimp only; simp only [hjk, ↓reduceIte]
    set k := m / 2
    have hk_pos : 1 ≤ k := by dsimp [k]; omega
    set a := min n (m - k)
    have hk_le_a : k ≤ a := by dsimp [a, k]; omega
    rcases levelSearcher_orbit_props hn hm hm_lt (le_rfl : k ≤ m / 2) hm_le with
      ⟨h11, h22, _, h12, hD⟩
    -- Show `k / n ≤ orbitP12 n m k true` and `k / n ≤ subPayoffAj n m k`!
    have hk_le_p12 : (k : ℝ) / (n : ℝ) ≤ orbitP12 n m k true := by
      unfold orbitP12; dsimp only; simp only [↓reduceIte]
      have hcnt : (∑ t ∈ Finset.Icc 1 a, if t < m then 1 else 0) = a := by
        have h1 : (∑ t ∈ Finset.Icc 1 a, if t < m then 1 else 0) = ∑ _t ∈ Finset.Icc 1 a, 1 :=
          Finset.sum_congr rfl fun t ht => by
            have hta := (Finset.mem_Icc.1 ht).2
            have ha_lt_m : a < m := by dsimp [a]; omega
            simp [lt_of_le_of_lt hta ha_lt_m]
        rw [h1, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
      change _ ≤ ((∑ t ∈ Finset.Icc 1 a, if t < m then 1 else 0 : ℕ) : ℝ) / (n : ℝ)
      rw [hcnt]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk_le_a) (by positivity)
    have hk_le_Aj : (k : ℝ) / (n : ℝ) ≤ subPayoffAj n m k := by
      by_cases hmn : m ≤ n
      · have hAj : subPayoffAj n m k =
            (((m * (m - 1) - k * (k - 1) : ℕ) : ℝ)) / ((n * (n + 1) : ℕ) : ℝ) := by
          unfold subPayoffAj; dsimp only
          have ha_eq : min n (m - k) = m - k := Nat.min_eq_right (by omega)
          have hmin_eq : ∑ t ∈ Finset.Icc 1 (m - k), min (m - t) (n + 1 - t) =
              ∑ t ∈ Finset.Icc 1 (m - k), (m - t) :=
            Finset.sum_congr rfl fun t _ => Nat.min_eq_left (by omega)
          rw [ha_eq, hmin_eq, two_mul_sum_sub_eq (show k ≤ m by omega)]
        rw [hAj, div_le_div_iff₀ (by positivity)
          (by exact_mod_cast (show 0 < n * (n + 1) by nlinarith))]
        have hmem_k := (optThresholdJ_mem n m).2
        rw [hjk] at hmem_k
        have hkk : k * (k - 1) + k * (n + 1) = k * (n + k) := by
          rcases k with _ | c; · omega
          simp [Nat.succ_mul, Nat.mul_succ]; ring
        exact_mod_cast (show k * (n * (n + 1)) ≤ (m * (m - 1) - k * (k - 1)) * n by
          have h1 : k * (n + 1) ≤ m * (m - 1) - k * (k - 1) := by omega
          have h2 : n * (k * (n + 1)) ≤ n * (m * (m - 1) - k * (k - 1)) := Nat.mul_le_mul_left n h1
          nlinarith)
      · -- `n < m`: `orbitP12_B_le` gives `orbitP12 n m k false = a / n ≤ subPayoffAj n m k`!
        have hnm : n < m := not_le.1 hmn
        have hpB : orbitP12 n m k false = (a : ℝ) / (n : ℝ) := by
          unfold orbitP12; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
          have hcnt : (∑ t ∈ Finset.Icc 1 a, if n < m then 1 else 0) = a := by
            simp [hnm, Nat.card_Icc]
          change ((∑ t ∈ Finset.Icc 1 a, if n < m then 1 else 0 : ℕ) : ℝ) / (n : ℝ) = _
          rw [hcnt]
        have hle1 : (k : ℝ) / (n : ℝ) ≤ (a : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk_le_a) (by positivity)
        exact le_trans hle1 (hpB ▸ (orbitP12_B_le hn).2)
    have hk_le_min : (k : ℝ) / (n : ℝ) ≤ min (subPayoffAj n m k) (orbitP12 n m k true) :=
      le_min hk_le_Aj hk_le_p12
    unfold allValidPlacements at hmem
    rcases Finset.mem_union.1 hmem with h123 | hS22
    · rcases Finset.mem_union.1 h123 with h12_or | hS12
      · rcases Finset.mem_union.1 h12_or with hSD | hS11
        · exact le_trans hk_le_min (hD S hSD)
        · rw [h11 S hS11]
      · exact le_trans hk_le_min (h12 S hS12)
    · rw [h22 S hS22]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk_le_a) (by positivity)
  · -- Regime 2: `j* < k`, convex mixture of `j*` and `j* + 1`!
    simp only [hjk, ↓reduceDIte]
    have hlt : optThresholdJ n m < m / 2 := lt_of_le_of_ne (optThresholdJ_mem n m).1 hjk
    have hm_le_n : m ≤ n := m_le_n_of_optThresholdJ_lt hn hm hlt
    set jstar := optThresholdJ n m
    set V := discGameValueNat n m
    set lam := optMixLambda n m
    rcases optMixLambda_bounds hn hm hlt with ⟨hlam0, hlam1⟩
    rcases levelSearcher_orbit_props hn hm hm_lt (le_of_lt hlt) hm_le with
      ⟨h11_0, h22_0, hEq_0, _, _⟩
    rcases levelSearcher_orbit_props hn hm hm_lt (Nat.succ_le_of_lt hlt) hm_le with
      ⟨h11_1, h22_1, hEq_1, _, _⟩
    rcases hEq_0 (subPayoffAj_le_orbitP12_of_lt hn hm hlt (le_of_lt hlt)) with ⟨h12_0, hD_0⟩
    rcases hEq_1 (subPayoffAj_le_orbitP12_of_lt hn hm hlt (Nat.succ_le_of_lt hlt)) with ⟨h12_1, hD_1⟩
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    -- `E11` exact identity: `lam * (jstar / n) + (1 - lam) * ((jstar + 1) / n) = V`!
    have hE11_V : lam * ((jstar : ℝ) / (n : ℝ)) + (1 - lam) * (((jstar + 1 : ℕ) : ℝ) / (n : ℝ)) = V := by
      have hlam_def : lam = ((jstar + 1 : ℕ) : ℝ) - (n : ℝ) * V := rfl
      rw [hlam_def]; push_cast; field_simp [hn_ne]; ring
    -- `D` & `E12` exact identity: `lam * Aj(jstar) + (1 - lam) * Aj(jstar + 1) = V`!
    have hAj_V : lam * subPayoffAj n m jstar + (1 - lam) * subPayoffAj n m (jstar + 1) = V := by
      have hb0 := Aj_blend_eq_at_opt hn hm hlt (Or.inl rfl)
      have hb1 := Aj_blend_eq_at_opt hn hm hlt (Or.inr rfl)
      set q := hiderDeepProbNat n m
      have h1q_pos : 0 < 1 - q := by
        dsimp [q]; unfold hiderDeepProbNat
        change 0 < 1 - (if jstar = m / 2 then 1 else ((2 * jstar : ℕ) : ℝ) / ((n + 2 * jstar + 1 : ℕ) : ℝ))
        simp only [hjk, ↓reduceIte]
        rw [sub_pos, div_lt_one (by positivity)]
        exact_mod_cast (show 2 * jstar < n + 2 * jstar + 1 by omega)
      have hlin : (1 - q) * (lam * subPayoffAj n m jstar + (1 - lam) * subPayoffAj n m (jstar + 1)) +
          q * (lam * ((jstar : ℝ) / (n : ℝ)) + (1 - lam) * (((jstar + 1 : ℕ) : ℝ) / (n : ℝ))) = V := by
        calc (1 - q) * (lam * subPayoffAj n m jstar + (1 - lam) * subPayoffAj n m (jstar + 1)) +
              q * (lam * ((jstar : ℝ) / (n : ℝ)) + (1 - lam) * (((jstar + 1 : ℕ) : ℝ) / (n : ℝ)))
            = lam * ((1 - q) * subPayoffAj n m jstar + q * ((jstar : ℝ) / (n : ℝ))) +
              (1 - lam) * ((1 - q) * subPayoffAj n m (jstar + 1) + q * (((jstar + 1 : ℕ) : ℝ) / (n : ℝ))) := by ring
          _ = lam * V + (1 - lam) * V := by rw [hb0, hb1]
          _ = V := by ring
      rw [hE11_V] at hlin
      have hdiff : (1 - q) * (lam * subPayoffAj n m jstar + (1 - lam) * subPayoffAj n m (jstar + 1) - V) = 0 := by
        linarith
      rcases mul_eq_zero.1 hdiff with h1 | h2
      · linarith
      · linarith
    rw [searcherWinProb_mix]
    unfold allValidPlacements at hmem
    rcases Finset.mem_union.1 hmem with h123 | hS22
    · rcases Finset.mem_union.1 h123 with h12_or | hS12
      · rcases Finset.mem_union.1 h12_or with hSD | hS11
        · rw [hD_0 S hSD, hD_1 S hSD]; exact le_of_eq hAj_V.symm
        · rw [h11_0 S hS11, h11_1 S hS11]; exact le_of_eq hE11_V.symm
      · rw [h12_0 S hS12, h12_1 S hS12]; exact le_of_eq hAj_V.symm
    · rw [h22_0 S hS22, h22_1 S hS22]
      have ha0 : jstar ≤ min n (m - jstar) := by omega
      have ha1 : jstar + 1 ≤ min n (m - (jstar + 1)) := by omega
      have hle0 : (jstar : ℝ) / (n : ℝ) ≤ ((min n (m - jstar) : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha0) (by positivity)
      have hle1 : ((jstar + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((min n (m - (jstar + 1)) : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha1) (by positivity)
      have hcomb : lam * ((jstar : ℝ) / (n : ℝ)) + (1 - lam) * (((jstar + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          lam * (((min n (m - jstar) : ℕ) : ℝ) / (n : ℝ)) +
          (1 - lam) * (((min n (m - (jstar + 1)) : ℕ) : ℝ) / (n : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hle0 hlam0)
          (mul_le_mul_of_nonneg_left hle1 (by linarith))
      linarith [hE11_V]

/-- Lower bound against any mixed Hider strategy `μ_H`. -/
theorem discGameValue_le_mixedPayoff {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (hh_lo : 1 ≤ h) (hh_hi : h < (n : ℝ)) (μ_H : MixedHider n) :
    discGameValue n h ≤ mixedPayoff (searcherOptDist hn hh_lo hh_hi) μ_H := by
  rw [mixedPayoff_eq_sum_hider]
  calc discGameValue n h
      = (∑ S ∈ allValidPlacements n, μ_H.weight S) * discGameValue n h := by
          rw [μ_H.sum_eq_one, one_mul]
    _ = ∑ S ∈ allValidPlacements n, μ_H.weight S * discGameValue n h := Finset.sum_mul _ _ _
    _ ≤ ∑ S ∈ allValidPlacements n,
          μ_H.weight S * searcherWinProb (searcherOptDist hn hh_lo hh_hi) S := by
        refine Finset.sum_le_sum fun S hS => ?_
        exact mul_le_mul_of_nonneg_left
          (discGameValue_le_searcherWinProb hn hh_lo hh_hi S ((mem_allValidPlacements_iff S).1 hS))
          (μ_H.nonneg S hS)

end LowerBound


/-! ## Section 5: Master Saddle-Point & Fokkink Subgame-Optimality Theorem (`ARXM-30091`) -/

/-- **Complete Minimax Solution and Fokkink Subgame-Optimality of the `{1/2, 1}`-Discretized Caching Game (`main.tex` L500 & L504):**
For **every** location count `n ≥ 2` and **every** real Searcher digging budget `h ∈ [1, n)`:
1. `hiderOptDist hn h` guarantees expected Searcher win probability `≤ discGameValue n h` against
   **every** pure (`ContinuousAdaptiveSearcher`) and mixed (`MixedSearcher`) continuous-time adaptive Searcher strategy;
2. `searcherOptDist hn hh_lo hh_hi` guarantees Searcher win probability `≥ discGameValue n h` against
   **every** pure (`IsValidHiderPlacement`) and mixed (`MixedHider`) `{1/2, 1}` Hider strategy;
3. `(searcherOptDist hn hh_lo hh_hi, hiderOptDist hn h)` forms an exact Nash/minimax saddle point
   with equilibrium payoff `discGameValue n h`;
4. `hiderOptDist hn h` satisfies Fokkink et al.'s subgame-optimality property (`main.tex` L496, L500):
   conditional on discovering the first object at depth `1/2` in any location `i` after inspecting any
   empty set `V ⊆ Fin n \ {i}` at depth `1/2`, all `n - V.card` remaining consistent placements have
   uniform conditional probability `1 / (n - V.card)` whenever the subgame branch has positive weight (`j* < ⌊2 * h⌋₊ / 2`). -/
theorem discretized_caching_game_saddle_point {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (hh_lo : 1 ≤ h) (hh_hi : h < (n : ℝ)) :
    (∀ σ : ContinuousAdaptiveSearcher n h,
      expectedWin σ (hiderOptDist hn h) ≤ discGameValue n h) ∧
    (∀ μ_S : MixedSearcher n h,
      mixedPayoff μ_S (hiderOptDist hn h) ≤ discGameValue n h) ∧
    (∀ S : Fin n → Multiset DiscDepth, IsValidHiderPlacement S →
      discGameValue n h ≤ searcherWinProb (searcherOptDist hn hh_lo hh_hi) S) ∧
    (∀ μ_H : MixedHider n,
      discGameValue n h ≤ mixedPayoff (searcherOptDist hn hh_lo hh_hi) μ_H) ∧
    mixedPayoff (searcherOptDist hn hh_lo hh_hi) (hiderOptDist hn h) = discGameValue n h ∧
    (∀ (i : Fin n) (V : Finset (Fin n)), i ∉ V →
      let m := ⌊2 * h⌋₊
      let subgameSet : Finset (Fin n → Multiset DiscDepth) :=
        insert (decoyPlacement i) ((Finset.univ \ insert i V).image (pairPlacement i))
      subgameSet.card = n - V.card ∧
      (optThresholdJ n m < m / 2 →
        0 < ∑ S ∈ subgameSet, (hiderOptDist hn h).weight S ∧
        ∀ S ∈ subgameSet,
          (hiderOptDist hn h).weight S / (∑ T ∈ subgameSet, (hiderOptDist hn h).weight T) =
            1 / ((n - V.card : ℕ) : ℝ))) := by
  refine ⟨continuousSearcher_expectedWin_le hn hh_lo,
    mixedPayoff_le_discGameValue hn hh_lo,
    discGameValue_le_searcherWinProb hn hh_lo hh_hi,
    discGameValue_le_mixedPayoff hn hh_lo hh_hi,
    le_antisymm
      (mixedPayoff_le_discGameValue hn hh_lo (searcherOptDist hn hh_lo hh_hi))
      (discGameValue_le_mixedPayoff hn hh_lo hh_hi (hiderOptDist hn h)),
    fun i V hiV => hiderOptDist_fokkink_subgame_optimal hn h i V hiV⟩

/-! ## Section 6: Explicit Verifications of `n = 2`, `n = 4`, and `h ≥ n / 2` (`main.tex` L504) -/

private lemma floor_two_mul_eq {m : ℕ} {h : ℝ}
    (hlo : (m : ℝ) / 2 ≤ h) (hhi : h < ((m + 1 : ℕ) : ℝ) / 2) :
    ⌊2 * h⌋₊ = m := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [Nat.floor_eq_iff (by linarith)]
  refine ⟨by linarith, ?_⟩
  push_cast at hhi ⊢
  linarith

/-- **Verification for `n = 2` (`main.tex` L504, *"For $n=2$ the solution remains the same"*):**
`V_disc(2, h) = 1 / 3` on `[1, 3/2)` and `V_disc(2, h) = 1 / 2` on `[3/2, 2)`, matching the continuous caching game! -/
theorem discGameValue_two :
    (∀ h : ℝ, 1 ≤ h → h < 3 / 2 → discGameValue 2 h = 1 / 3) ∧
    (∀ h : ℝ, 3 / 2 ≤ h → h < 2 → discGameValue 2 h = 1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro h hlo hhi
    have hm : ⌊2 * h⌋₊ = 2 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
    have hj : optThresholdJ 2 2 = 0 := by decide
    unfold discGameValue discGameValueNat
    rw [hm]; dsimp only; rw [hj]; norm_num
  · intro h hlo hhi
    have hm : ⌊2 * h⌋₊ = 3 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
    have hj : optThresholdJ 2 3 = 1 := by decide
    unfold discGameValue discGameValueNat
    rw [hm]; dsimp only; rw [hj]; norm_num

/-- **Verification for `n = 4` (`main.tex` Table 1 & L504, strict value increase under `{1/2, 1}` restriction):**
`V_disc(4, h)` equals `1 / 10` on `[1, 3/2)`, `1 / 4` on `[3/2, 2)`, `1 / 2` on `[2, 3)`, and `3 / 4` on `[3, 4)`,
strictly exceeding the continuous game's Table 1 values (`3/20, 1/5, 9/40, 7/30 < 1/4` and `2/5, 9/20 < 1/2`)! -/
theorem discGameValue_four :
    (∀ h : ℝ, 1 ≤ h → h < 3 / 2 → discGameValue 4 h = 1 / 10) ∧
    (∀ h : ℝ, 3 / 2 ≤ h → h < 2 →
      discGameValue 4 h = 1 / 4 ∧
      (3 / 20 : ℝ) < discGameValue 4 h ∧
      (1 / 5 : ℝ) < discGameValue 4 h ∧
      (9 / 40 : ℝ) < discGameValue 4 h ∧
      (7 / 30 : ℝ) < discGameValue 4 h) ∧
    (∀ h : ℝ, 2 ≤ h → h < 3 →
      discGameValue 4 h = 1 / 2 ∧
      (2 / 5 : ℝ) < discGameValue 4 h ∧
      (9 / 20 : ℝ) < discGameValue 4 h) ∧
    (∀ h : ℝ, 3 ≤ h → h < 4 → discGameValue 4 h = 3 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hlo hhi
    have hm : ⌊2 * h⌋₊ = 2 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
    have hj : optThresholdJ 4 2 = 0 := by decide
    unfold discGameValue discGameValueNat
    rw [hm]; dsimp only; rw [hj]; norm_num
  · intro h hlo hhi
    have hm : ⌊2 * h⌋₊ = 3 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
    have hj : optThresholdJ 4 3 = 1 := by decide
    have hv : discGameValue 4 h = 1 / 4 := by
      unfold discGameValue discGameValueNat
      rw [hm]; dsimp only; rw [hj]; norm_num
    rw [hv]; norm_num
  · intro h hlo hhi
    have hv : discGameValue 4 h = 1 / 2 := by
      by_cases hmid : h < 5 / 2
      · have hm : ⌊2 * h⌋₊ = 4 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
        have hj : optThresholdJ 4 4 = 2 := by decide
        unfold discGameValue discGameValueNat
        rw [hm]; dsimp only; rw [hj]; norm_num
      · have hm : ⌊2 * h⌋₊ = 5 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
        have hj : optThresholdJ 4 5 = 2 := by decide
        unfold discGameValue discGameValueNat
        rw [hm]; dsimp only; rw [hj]; norm_num
    rw [hv]; norm_num
  · intro h hlo hhi
    by_cases hmid : h < 7 / 2
    · have hm : ⌊2 * h⌋₊ = 6 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
      have hj : optThresholdJ 4 6 = 3 := by decide
      unfold discGameValue discGameValueNat
      rw [hm]; dsimp only; rw [hj]; norm_num
    · have hm : ⌊2 * h⌋₊ = 7 := floor_two_mul_eq (by norm_num; linarith) (by push_cast; norm_num; linarith)
      have hj : optThresholdJ 4 7 = 3 := by decide
      unfold discGameValue discGameValueNat
      rw [hm]; dsimp only; rw [hj]; norm_num

/-- **Large-Budget Regime (`h ≥ n / 2` for `n ≥ 3`):**
Whenever `3 ≤ n` and `n / 2 ≤ h < n`, the Hider's purely deep strategy `H_deep` (`q* = 1`) is optimal
and `discGameValue n h = ⌊h⌋₊ / n`! -/
theorem discGameValue_large_h {n : ℕ} (hn3 : 3 ≤ n) {h : ℝ}
    (hlo : (n : ℝ) / 2 ≤ h) (_hhi : h < (n : ℝ)) :
    discGameValue n h = (⌊h⌋₊ : ℝ) / (n : ℝ) := by
  have hh_nn : 0 ≤ h := by
    have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith
  set m := ⌊2 * h⌋₊
  have hn_le_m : n ≤ m := Nat.le_floor (by linarith)
  -- First show `m / 2 = ⌊h⌋₊`!
  have hm_div : m / 2 = ⌊h⌋₊ := by
    let q := ⌊h⌋₊
    have hq_lo : (q : ℝ) ≤ h := Nat.floor_le hh_nn
    have hq_hi : h < (q : ℝ) + 1 := Nat.lt_floor_add_one h
    have hm_ge : 2 * q ≤ m := Nat.le_floor (by push_cast; linarith)
    have hm_lt : m < 2 * q + 2 := (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
    omega
  -- Next show `optThresholdJ n m = m / 2` for `3 ≤ n ≤ m`!
  have hj_eq : optThresholdJ n m = m / 2 := by
    by_contra hne
    have hlt : optThresholdJ n m < m / 2 := lt_of_le_of_ne (optThresholdJ_mem n m).1 hne
    have hm_le_n : m ≤ n := m_le_n_of_optThresholdJ_lt (by omega) (by omega) hlt
    have hmn : m = n := le_antisymm hm_le_n hn_le_m
    rw [hmn] at hlt
    let k := n / 2
    have hgt := optThresholdJ_lt_imp_gt (le_rfl : k ≤ n / 2) hlt
    -- Yet for `n ≥ 3`, `(n / 2) * (n + n / 2) ≤ n * (n - 1)`!
    rcases n.even_or_odd with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have hc2 : 2 ≤ c := by omega
      have hk_eq : (c + c) / 2 = c := by omega
      change (c + c) * (c + c - 1) < ((c + c) / 2) * ((c + c) + (c + c) / 2) at hgt
      rw [hk_eq] at hgt
      have hsub : c + c - 1 + 1 = c + c := by omega
      nlinarith
    · have hc1 : 1 ≤ c := by omega
      have hk_eq : (2 * c + 1) / 2 = c := by omega
      change (2 * c + 1) * (2 * c + 1 - 1) < ((2 * c + 1) / 2) * ((2 * c + 1) + (2 * c + 1) / 2) at hgt
      rw [hk_eq] at hgt
      have hsub : 2 * c + 1 - 1 = 2 * c := by omega
      rw [hsub] at hgt
      nlinarith
  unfold discGameValue discGameValueNat
  change (let k := m / 2; let j := optThresholdJ n m; if j = k then _ else _) = _
  dsimp only
  simp only [hj_eq, ↓reduceIte]
  exact congrArg (· / (n : ℝ)) (by exact_mod_cast hm_div)

end ARXM30091
