/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Verifying Strict Core Stability in Altruistic Hedonic Games is coNP-Complete (ARXC-30109)

**Source Paper (`ARXC-30109`, `arXiv:2511.22370v1`):**
Jörg Rothe and Ildikó Schlotter, *"Solving Four Open Problems about Core Stability in Altruistic
Hedonic Games"*, November 2025 (`main.tex`).

**Verbatim Open Question Resolved (`main.tex`, Section 4 "Conclusions and Open Questions", L1220–1221):**
> *"For example, we only have an upper bound of containment in `coNP` for verifying **strict** core
> stability, and it remains to show a matching lower bound of `coNP`-hardness. A coalition structure
> `Γ` is **strictly core-stable** if it is not weakly blocked by any coalition, i.e., for each
> coalition `C ⊆ N`, we either have `Γ(i) ≻_i Γ_{C → ∅}(i)` for some player `i ∈ C`, or we have
> `Γ(i) ∼_i Γ_{C → ∅}(i)` for all players `i ∈ C`."*

## Summary of Main Formal Results

We resolve this open problem **completely and unconditionally across all six** altruistic hedonic
game (AHG) preference models introduced by Kerkmann et al. and defined in Section 2 of Rothe and
Schlotter (`avgSF`, `minSF`, `avgEQ`, `minEQ`, `avgAL`, `minAL`; `main.tex` L311–360):

1. **Exact Section 2 & Section 4 Formalization (`AHGModel`, `util`, `WeaklyBlocks`, `IsStrictlyCoreStable`):**
   Formalizes the friend-oriented valuation `val_i(C) = n · |F_i ∩ C| - |E_i ∩ C|`, the four friend
   aggregators (`avg_i^F`, `avg_i^{F+}`, `min_i^F`, `min_i^{F+}` with empty-set convention `0`),
   all six AHG utility functions with weight `w ≥ n^4`, coalition deviation `Γ_{C → ∅}`, weak
   blocking, and strict core stability (together with the verbatim L1221 characterization
   `not_weaklyBlocks_iff_strict_or_all_indiff`).

2. **`coNP` Membership via Polynomial-Bounded Certificate Verification (`strictCoreStable_iff_forall_cert_false`):**
   Constructs an explicit computable `Bool`-valued certificate checker `checkWeaklyBlocking` over
   `n`-bit coalition certificates `Fin numPlayers → Bool` and proves exact soundness and completeness
   for every AHG model `φ`.

3. **Matching `coNP`-Hardness via Computable Polynomial-Size Many-One Reductions from `Clique`
   Across All Six Models (`reduceCliqueToStrictAHG`, `strictCoreStability_coNP_complete_all_six_models`):**
   By setting the gadget size `k'` equal to the exact target clique-coalition size (eliminating the
   `+1` slack used for ordinary blocking in Rothe & Schlotter), we construct computable,
   polynomially-bounded reductions from `Clique` to the complement of Strict-Core-Stability
   Verification for **every** `φ : AHGModel`:
   - **Construction 1 (`minSF`, `avgSF`, `minEQ`, `minAL`):** `(k - 1, k')`-circulant gadgets of
     size `k' = k · C(k, 2) + k` (`k ≥ 5` odd) with dummy `(k - 3)`-cliques `A_e`, where a `k`-clique
     keeps `V'_K ∪ E'_K ∪ B_K` indifferent and strictly improves all dummy players in `A_K`.
   - **Construction 2 (`avgEQ`):** normal `(k - 1, k')`- and `(2, k')`-dome gadgets of size
     `k' = k + 3 · C(k, 2)` (`k ≥ 4`), where a `k`-clique keeps `V'_K ∪ E'_K` indifferent and
     strictly improves all incidence players `B_K`.
   - **Construction 3 (`avgAL`):** pinched `(2, k')`- and `((k + 1) / 3, k')`-dome gadgets of size
     `k' = k + 3 · C(k, 2)` (`k ≥ 5`, `3 ∣ k + 1`), where a `k`-clique ties all friend averages and
     strictly improves every player's own-valuation tie-breaker.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sum.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

namespace ARXC30109

/-! ## Section 1: Altruistic Hedonic Games and Strict Core Stability (`main.tex` L280–369, L1220–1221) -/

/-- The six altruistic hedonic game (AHG) preference models (`main.tex` L325–362):
selfish-first (`SF`), equal-treatment (`EQ`), and altruistic-treatment (`AL`), each combined with
either average-based (`avg`) or minimum-based (`min`) aggregation. -/
inductive AHGModel : Type
  | avgSF
  | minSF
  | avgEQ
  | minEQ
  | avgAL
  | minAL
  deriving DecidableEq, Repr

/-- A coalition structure `Γ` over a finite player set `N` (`main.tex` L284–295), represented by
each player's coalition `home i ⊆ N` satisfying reflexivity `i ∈ home i` and the partition law
`j ∈ home i ↔ home j = home i`. -/
structure CoalitionStructure (N : Type*) [DecidableEq N] where
  home : N → Finset N
  mem_home : ∀ i : N, i ∈ home i
  home_eq_iff : ∀ i j : N, j ∈ home i ↔ home j = home i

section AHGDefs

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Friends of player `i` inside coalition `C`: `F_i ∩ C = {j ∈ C | G.Adj i j}` (`main.tex` L312). -/
def friends (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) : Finset N :=
  C.filter (fun j => G.Adj i j)

/-- Enemies of player `i` inside coalition `C`: `E_i ∩ C = {j ∈ C | j ≠ i ∧ ¬ G.Adj i j}` (`main.tex` L312). -/
def enemies (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) : Finset N :=
  C.filter (fun j => j ≠ i ∧ ¬ G.Adj i j)

/-- Friend-oriented valuation `val_i(C) = n · |F_i ∩ C| - |E_i ∩ C|` (`main.tex` L314). -/
def val (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) : ℚ :=
  (Fintype.card N : ℚ) * ((friends G C i).card : ℚ) - ((enemies G C i).card : ℚ)

/-- Average friend valuation `avg_i^F(C)` (`main.tex` L335), equal to `0` when `C ∩ F_i = ∅`
(since division by `0` in `ℚ` evaluates to `0`). -/
def avgFriends (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) : ℚ :=
  (∑ c ∈ friends G C i, val G C c) / ((friends G C i).card : ℚ)

/-- Self-inclusive average friend valuation `avg_i^{F+}(C)` (`main.tex` L338). -/
def avgFriendsSelf (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) : ℚ :=
  (∑ c ∈ insert i (friends G C i), val G C c) / ((insert i (friends G C i)).card : ℚ)

/-- Minimum friend valuation `min_i^F(C)` (`main.tex` L340), with empty-set convention `0`. -/
def minFriends (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) : ℚ :=
  if h : (friends G C i).Nonempty then
    ((friends G C i).image (val G C)).min' (h.image _)
  else
    0

/-- Self-inclusive minimum friend valuation `min_i^{F+}(C)` (`main.tex` L342). -/
def minFriendsSelf (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) : ℚ :=
  ((insert i (friends G C i)).image (val G C)).min'
    ⟨val G C i, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩

/-- Player `i`'s utility `util_i^φ(C)` under model `φ : AHGModel` and weight `w : ℚ` (`main.tex` L348–357). -/
def util (φ : AHGModel) (G : SimpleGraph N) [DecidableRel G.Adj] (w : ℚ) (C : Finset N) (i : N) : ℚ :=
  match φ with
  | .avgSF => w * val G C i + avgFriends G C i
  | .minSF => w * val G C i + minFriends G C i
  | .avgEQ => avgFriendsSelf G C i
  | .minEQ => minFriendsSelf G C i
  | .avgAL => val G C i + w * avgFriends G C i
  | .minAL => val G C i + w * minFriends G C i

/-- In `Γ_{C → ∅}` (`main.tex` L293), every player `i ∈ C` has new coalition `C`, while `i ∉ C` has
`Γ(i) \ C`. A coalition `C ⊆ N` **weakly blocks** `Γ` (`main.tex` L1221) iff every player in `C`
weakly prefers `C` to `Γ(i)` and at least one player in `C` strictly prefers `C` to `Γ(i)`. -/
def WeaklyBlocks (φ : AHGModel) (G : SimpleGraph N) [DecidableRel G.Adj] (w : ℚ)
    (Γ : CoalitionStructure N) (C : Finset N) : Prop :=
  (∀ i ∈ C, util φ G w C i ≥ util φ G w (Γ.home i) i) ∧
  (∃ i ∈ C, util φ G w C i > util φ G w (Γ.home i) i)

/-- A coalition structure `Γ` is **strictly core-stable** (`main.tex` L1220–1221) if no coalition
`C ⊆ N` weakly blocks `Γ`. -/
def IsStrictlyCoreStable (φ : AHGModel) (G : SimpleGraph N) [DecidableRel G.Adj] (w : ℚ)
    (Γ : CoalitionStructure N) : Prop :=
  ∀ C : Finset N, ¬ WeaklyBlocks φ G w Γ C

/-- Ordinary (strong) blocking (`main.tex` L298–306): nonempty `C` with strict improvement for all `i ∈ C`. -/
def Blocks (φ : AHGModel) (G : SimpleGraph N) [DecidableRel G.Adj] (w : ℚ)
    (Γ : CoalitionStructure N) (C : Finset N) : Prop :=
  C.Nonempty ∧ ∀ i ∈ C, util φ G w C i > util φ G w (Γ.home i) i

/-- Ordinary core stability (`main.tex` L306). -/
def IsCoreStable (φ : AHGModel) (G : SimpleGraph N) [DecidableRel G.Adj] (w : ℚ)
    (Γ : CoalitionStructure N) : Prop :=
  ∀ C : Finset N, ¬ Blocks φ G w Γ C

/-- Verbatim equivalence to the sentence in `main.tex` L1221: `C` does not weakly block `Γ` iff
either `Γ(i) ≻_i C` for some `i ∈ C`, or `Γ(i) ∼_i C` for all `i ∈ C`. -/
lemma not_weaklyBlocks_iff_strict_or_all_indiff (φ : AHGModel) (G : SimpleGraph N)
    [DecidableRel G.Adj] (w : ℚ) (Γ : CoalitionStructure N) (C : Finset N) :
    ¬ WeaklyBlocks φ G w Γ C ↔
      (∃ i ∈ C, util φ G w (Γ.home i) i > util φ G w C i) ∨
      (∀ i ∈ C, util φ G w (Γ.home i) i = util φ G w C i) := by
  unfold WeaklyBlocks
  constructor
  · intro hnot
    by_cases hall : ∀ i ∈ C, util φ G w C i ≥ util φ G w (Γ.home i) i
    · right
      intro i hi
      have hnot_gt : ¬ (util φ G w C i > util φ G w (Γ.home i) i) :=
        fun hgt => hnot ⟨hall, i, hi, hgt⟩
      linarith [hall i hi]
    · left
      push Not at hall
      rcases hall with ⟨i, hi, hlt⟩
      exact ⟨i, hi, hlt⟩
  · rintro (⟨i, hi, hlt⟩ | heq) ⟨hall, j, hj, hgt⟩
    · linarith [hall i hi]
    · linarith [heq j hj]

/-- Strict core stability implies ordinary core stability. -/
lemma IsStrictlyCoreStable.isCoreStable {φ : AHGModel} {G : SimpleGraph N} [DecidableRel G.Adj]
    {w : ℚ} {Γ : CoalitionStructure N} (h : IsStrictlyCoreStable φ G w Γ) :
    IsCoreStable φ G w Γ := by
  intro C ⟨⟨i₀, hi₀⟩, hstr⟩
  exact h C ⟨fun i hi => le_of_lt (hstr i hi), i₀, hi₀, hstr i₀ hi₀⟩

/-- No existing coalition `Γ.home p` can ever weakly block `Γ` (every member is indifferent). -/
lemma not_weaklyBlocks_home (φ : AHGModel) (G : SimpleGraph N) [DecidableRel G.Adj]
    (w : ℚ) (Γ : CoalitionStructure N) (p : N) :
    ¬ WeaklyBlocks φ G w Γ (Γ.home p) := by
  rintro ⟨_, i, hi, hgt⟩
  have hhome : Γ.home i = Γ.home p := (Γ.home_eq_iff p i).1 hi
  rw [hhome] at hgt
  exact lt_irrefl _ hgt

/-! ### Basic Valuation and Utility Identities -/

omit [Fintype N] [DecidableEq N] in
lemma notMem_friends_self (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    i ∉ friends G C i := by
  simp [friends]

omit [Fintype N] in
lemma card_insert_friends (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    (insert i (friends G C i)).card = (friends G C i).card + 1 :=
  Finset.card_insert_of_notMem (notMem_friends_self G C i)

omit [Fintype N] in
lemma friends_card_add_enemies_card_of_mem (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hi : i ∈ C) :
    (friends G C i).card + (enemies G C i).card + 1 = C.card := by
  have hdisj : Disjoint (friends G C i) (enemies G C i) := by
    refine Finset.disjoint_left.2 fun j hj1 hj2 => ?_
    exact (Finset.mem_filter.1 hj2).2.2 (Finset.mem_filter.1 hj1).2
  have hunion : friends G C i ∪ enemies G C i = C.erase i := by
    ext j
    simp only [Finset.mem_union, friends, enemies, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hjC, hadj⟩ | ⟨hjC, hne, _⟩)
      · exact ⟨fun h => G.loopless.irrefl i (h ▸ hadj), hjC⟩
      · exact ⟨hne, hjC⟩
    · rintro ⟨hne, hjC⟩
      by_cases hadj : G.Adj i j
      · exact Or.inl ⟨hjC, hadj⟩
      · exact Or.inr ⟨hjC, hne, hadj⟩
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem hi] at hcard_u
  have hpos : 1 ≤ C.card := Finset.card_pos.2 ⟨i, hi⟩
  omega

/-- Exact identity for `i ∈ C`:
`val G C i = n * |F_i ∩ C| - (|C| - 1 - |F_i ∩ C|) = (n + 1) * |F_i ∩ C| - (|C| - 1)`. -/
lemma val_eq_of_mem (G : SimpleGraph N) [DecidableRel G.Adj] {C : Finset N} {i : N} (hi : i ∈ C) :
    val G C i =
      ((Fintype.card N : ℚ) + 1) * ((friends G C i).card : ℚ) - ((C.card : ℚ) - 1) := by
  have hsum := friends_card_add_enemies_card_of_mem G hi
  have hen : (enemies G C i).card = C.card - 1 - (friends G C i).card := by omega
  have hle1 : 1 ≤ C.card := Finset.card_pos.2 ⟨i, hi⟩
  have hle2 : (friends G C i).card ≤ C.card - 1 := by omega
  unfold val
  have hq : ((enemies G C i).card : ℚ) =
      (C.card : ℚ) - 1 - ((friends G C i).card : ℚ) := by
    rw [hen, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_one]
  rw [hq]
  ring

/-- Upper bound `val G C i ≤ n * |F_i ∩ C|`. -/
lemma val_le_card_mul_friends (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    val G C i ≤ (Fintype.card N : ℚ) * ((friends G C i).card : ℚ) := by
  unfold val
  have : (0 : ℚ) ≤ ((enemies G C i).card : ℚ) := Nat.cast_nonneg _
  linarith

/-- Universal upper bound `val G C i ≤ n^2`. -/
lemma val_le_card_sq (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    val G C i ≤ (Fintype.card N : ℚ) ^ 2 := by
  have h1 := val_le_card_mul_friends G C i
  have h2 : (friends G C i).card ≤ Fintype.card N := Finset.card_le_univ _
  have h2q : ((friends G C i).card : ℚ) ≤ (Fintype.card N : ℚ) := by exact_mod_cast h2
  nlinarith [ (Nat.cast_nonneg (Fintype.card N) : (0 : ℚ) ≤ Fintype.card N) ]

/-- Universal lower bound `-(n : ℚ) ≤ val G C i`. -/
lemma neg_card_le_val (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    -(Fintype.card N : ℚ) ≤ val G C i := by
  unfold val
  have h1 : (0 : ℚ) ≤ (Fintype.card N : ℚ) * ((friends G C i).card : ℚ) := by positivity
  have h2 : (enemies G C i).card ≤ Fintype.card N := Finset.card_le_univ _
  have h2q : ((enemies G C i).card : ℚ) ≤ (Fintype.card N : ℚ) := by exact_mod_cast h2
  linarith

/-- When `friends G C i = ∅` and `i ∈ C`, `val G C i ≤ 0`, `avgFriends = 0`, `minFriends = 0`. -/
lemma val_nonpos_of_friends_empty (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hi : i ∈ C) (hf : friends G C i = ∅) :
    val G C i ≤ 0 := by
  rw [val_eq_of_mem G hi, hf, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub]
  have hpos : (1 : ℚ) ≤ (C.card : ℚ) := by exact_mod_cast (Finset.card_pos.2 ⟨i, hi⟩)
  linarith

lemma avgFriends_of_empty (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hf : friends G C i = ∅) :
    avgFriends G C i = 0 := by
  simp [avgFriends, hf]

lemma minFriends_of_empty (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hf : friends G C i = ∅) :
    minFriends G C i = 0 := by
  simp [minFriends, hf]

lemma minFriends_le_of_mem (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i j : N} (hj : j ∈ friends G C i) :
    minFriends G C i ≤ val G C j := by
  have hne : (friends G C i).Nonempty := ⟨j, hj⟩
  unfold minFriends
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

lemma le_minFriends_of_forall (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hne : (friends G C i).Nonempty) {b : ℚ}
    (hb : ∀ j ∈ friends G C i, b ≤ val G C j) :
    b ≤ minFriends G C i := by
  unfold minFriends
  simp only [hne, ↓reduceDIte]
  refine Finset.le_min' _ _ _ fun y hy => ?_
  rcases Finset.mem_image.1 hy with ⟨j, hj, rfl⟩
  exact hb j hj

lemma minFriends_eq_of_const (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hne : (friends G C i).Nonempty) {v₀ : ℚ}
    (hconst : ∀ j ∈ friends G C i, val G C j = v₀) :
    minFriends G C i = v₀ := by
  rcases hne with ⟨j₀, hj₀⟩
  apply le_antisymm
  · exact (minFriends_le_of_mem G hj₀).trans (le_of_eq (hconst j₀ hj₀))
  · exact le_minFriends_of_forall G ⟨j₀, hj₀⟩ fun j hj => le_of_eq (hconst j hj).symm

lemma minFriendsSelf_le_of_mem (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i j : N} (hj : j ∈ insert i (friends G C i)) :
    minFriendsSelf G C i ≤ val G C j :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

lemma minFriendsSelf_le_self (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    minFriendsSelf G C i ≤ val G C i :=
  minFriendsSelf_le_of_mem G (Finset.mem_insert_self _ _)

lemma le_minFriendsSelf_of_forall (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} {b : ℚ}
    (hb : ∀ j ∈ insert i (friends G C i), b ≤ val G C j) :
    b ≤ minFriendsSelf G C i := by
  refine Finset.le_min' _ _ _ fun y hy => ?_
  rcases Finset.mem_image.1 hy with ⟨j, hj, rfl⟩
  exact hb j hj

lemma minFriendsSelf_eq_of_const (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} {v₀ : ℚ}
    (hconst : ∀ j ∈ insert i (friends G C i), val G C j = v₀) :
    minFriendsSelf G C i = v₀ := by
  apply le_antisymm
  · exact (minFriendsSelf_le_self G C i).trans (le_of_eq (hconst i (Finset.mem_insert_self _ _)))
  · exact le_minFriendsSelf_of_forall G fun j hj => le_of_eq (hconst j hj).symm

lemma avgFriends_eq_of_const (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hne : (friends G C i).Nonempty) {v₀ : ℚ}
    (hconst : ∀ j ∈ friends G C i, val G C j = v₀) :
    avgFriends G C i = v₀ := by
  unfold avgFriends
  have hsum : (∑ c ∈ friends G C i, val G C c) = ((friends G C i).card : ℚ) * v₀ := by
    rw [Finset.sum_congr rfl fun c hc => hconst c hc, Finset.sum_const, nsmul_eq_mul]
  have hpos : ((friends G C i).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 hne).ne'
  rw [hsum, mul_div_cancel_left₀ _ hpos]

lemma avgFriends_le_of_forall (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} (hne : (friends G C i).Nonempty) {b : ℚ}
    (hb : ∀ j ∈ friends G C i, val G C j ≤ b) :
    avgFriends G C i ≤ b := by
  unfold avgFriends
  have hpos : (0 : ℚ) < ((friends G C i).card : ℚ) := by exact_mod_cast Finset.card_pos.2 hne
  rw [div_le_iff₀ hpos]
  calc (∑ c ∈ friends G C i, val G C c)
      ≤ ∑ _c ∈ friends G C i, b := Finset.sum_le_sum hb
    _ = ((friends G C i).card : ℚ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = b * ((friends G C i).card : ℚ) := mul_comm _ _

lemma avgFriends_le_card_sq (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    avgFriends G C i ≤ (Fintype.card N : ℚ) ^ 2 := by
  by_cases hne : (friends G C i).Nonempty
  · exact avgFriends_le_of_forall G hne fun j _ => val_le_card_sq G C j
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [avgFriends_of_empty G hne]
    positivity

lemma neg_card_le_avgFriends (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    -(Fintype.card N : ℚ) ≤ avgFriends G C i := by
  by_cases hne : (friends G C i).Nonempty
  · unfold avgFriends
    have hpos : (0 : ℚ) < ((friends G C i).card : ℚ) := by exact_mod_cast Finset.card_pos.2 hne
    rw [le_div_iff₀ hpos]
    calc -(Fintype.card N : ℚ) * ((friends G C i).card : ℚ)
        = ∑ _c ∈ friends G C i, -(Fintype.card N : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ c ∈ friends G C i, val G C c :=
          Finset.sum_le_sum fun c _ => neg_card_le_val G C c
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [avgFriends_of_empty G hne]
    linarith [(Nat.cast_nonneg (Fintype.card N) : (0 : ℚ) ≤ Fintype.card N)]

lemma minFriends_le_card_sq (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    minFriends G C i ≤ (Fintype.card N : ℚ) ^ 2 := by
  by_cases hne : (friends G C i).Nonempty
  · rcases hne with ⟨j, hj⟩
    exact (minFriends_le_of_mem G hj).trans (val_le_card_sq G C j)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [minFriends_of_empty G hne]
    positivity

lemma neg_card_le_minFriends (G : SimpleGraph N) [DecidableRel G.Adj] (C : Finset N) (i : N) :
    -(Fintype.card N : ℚ) ≤ minFriends G C i := by
  by_cases hne : (friends G C i).Nonempty
  · exact le_minFriends_of_forall G hne fun j _ => neg_card_le_val G C j
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [minFriends_of_empty G hne]
    linarith [(Nat.cast_nonneg (Fintype.card N) : (0 : ℚ) ≤ Fintype.card N)]

lemma avgFriendsSelf_eq_of_const (G : SimpleGraph N) [DecidableRel G.Adj]
    {C : Finset N} {i : N} {v₀ : ℚ}
    (hconst : ∀ j ∈ insert i (friends G C i), val G C j = v₀) :
    avgFriendsSelf G C i = v₀ := by
  unfold avgFriendsSelf
  have hsum : (∑ c ∈ insert i (friends G C i), val G C c) =
      ((insert i (friends G C i)).card : ℚ) * v₀ := by
    rw [Finset.sum_congr rfl fun c hc => hconst c hc, Finset.sum_const, nsmul_eq_mul]
  have hpos : ((insert i (friends G C i)).card : ℚ) ≠ 0 := by
    rw [card_insert_friends]; positivity
  rw [hsum, mul_div_cancel_left₀ _ hpos]

end AHGDefs

/-! ## Section 2: Observation 3.1 (`obs:clique`) & `Clique` Padding Normalization -/

/-- Ordered undirected edge `(u, v)` (`u < v` and `H.Adj u v`) of a simple graph on `Fin m`. -/
abbrev OrdEdge {m : ℕ} (H : SimpleGraph (Fin m)) :=
  { p : Fin m × Fin m // p.1 < p.2 ∧ H.Adj p.1 p.2 }

/-- Endpoint `(false ↦ left, true ↦ right)` of an ordered edge `e : OrdEdge H`. -/
def edgeEnd {m : ℕ} {H : SimpleGraph (Fin m)} (e : OrdEdge H) (side : Bool) : Fin m :=
  if side then e.1.2 else e.1.1

lemma edgeEnd_ne {m : ℕ} {H : SimpleGraph (Fin m)} (e : OrdEdge H) (side : Bool) :
    edgeEnd e (!side) ≠ edgeEnd e side := by
  cases side <;> simp [edgeEnd, ne_of_lt e.2.1, ne_of_gt e.2.1]

/-- Standard `k`-clique decision predicate on a finite simple graph `H`. -/
def HasClique {V : Type*} [Fintype V] (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ K : Finset V, K.card = k ∧ H.IsClique (K : Set V)

/-- Number of ordered edges inside a `k`-clique `K ⊆ Fin m` is `k * (k - 1) / 2`. -/
lemma card_ordEdges_of_isClique {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {K : Finset (Fin m)} (hclq : H.IsClique (K : Set (Fin m))) :
    (Finset.univ.filter (fun e : OrdEdge H => e.1.1 ∈ K ∧ e.1.2 ∈ K)).card =
      K.card * (K.card - 1) / 2 := by
  let S := (K ×ˢ K).filter (fun p : Fin m × Fin m => p.1 < p.2)
  have hbij : (Finset.univ.filter (fun e : OrdEdge H => e.1.1 ∈ K ∧ e.1.2 ∈ K)).card = S.card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rcases (Finset.mem_filter.1 he).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, e.2.1⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.1 hprod with ⟨h1, h2⟩
      have hadj : H.Adj p.1 p.2 := hclq h1 h2 (ne_of_lt hlt)
      exact ⟨⟨p, hlt, hadj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  rw [hbij]
  let S_gt := (K ×ˢ K).filter (fun p : Fin m × Fin m => p.2 < p.1)
  have hswap : S.card = S_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.1 hprod with ⟨h1, h2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hprod, hlt⟩
      rcases Finset.mem_product.1 hprod with ⟨h1, h2⟩
      exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩, rfl⟩
  have hdisj : Disjoint S S_gt := by
    refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
    exact lt_asymm (Finset.mem_filter.1 hp1).2 (Finset.mem_filter.1 hp2).2
  have hunion : S ∪ S_gt = K.offDiag := by
    ext p
    simp only [Finset.mem_union, S, S_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
      · exact ⟨h1, h2, ne_of_lt hlt⟩
      · exact ⟨h1, h2, ne_of_gt hgt⟩
    · rintro ⟨h1, h2, hne⟩
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact False.elim (hne heq)
      · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.offDiag_card, ← hswap] at hcard_u
  have hmul : 2 * S.card = K.card * (K.card - 1) := by
    have hsub : K.card * K.card - K.card = K.card * (K.card - 1) := by
      cases K.card with
      | zero => simp
      | succ c => simp [Nat.mul_succ]
    omega
  omega

/-- **Observation 3.1 (`main.tex` L563, `obs:clique`):**
If a nonempty subgraph `(V_sub, E_sub)` of `H` has minimum degree `≥ k - 1` (`k ≥ 2`) and satisfies
`V_sub.card + α * E_sub.card ≤ k + α * (k * (k - 1) / 2)` for some `α ≥ 1`, then `V_sub` is a
clique of size `k` in `H`! -/
lemma obs_clique {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {k α : ℕ} (hk : 2 ≤ k) (hα : 1 ≤ α)
    (V_sub : Finset (Fin m)) (E_sub : Finset (OrdEdge H))
    (hV_ne : V_sub.Nonempty)
    (hends : ∀ e ∈ E_sub, e.1.1 ∈ V_sub ∧ e.1.2 ∈ V_sub)
    (hmindeg : ∀ v ∈ V_sub,
      k - 1 ≤ (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card)
    (hbound : V_sub.card + α * E_sub.card ≤ k + α * (k * (k - 1) / 2)) :
    HasClique H k := by
  rcases hV_ne with ⟨v₀, hv₀⟩
  -- Every incident edge of `v₀` gives a distinct neighbor in `V_sub \ {v₀}`, so `k ≤ V_sub.card`
  have hV_ge_k : k ≤ V_sub.card := by
    let inc₀ := E_sub.filter (fun e => e.1.1 = v₀ ∨ e.1.2 = v₀)
    have hcard_le : inc₀.card ≤ (V_sub.erase v₀).card := by
      refine Finset.card_le_card_of_injOn
        (fun e => if e.1.1 = v₀ then e.1.2 else e.1.1) ?_ ?_
      · intro e he
        rcases Finset.mem_filter.1 he with ⟨heE, hcase⟩
        rcases hends e heE with ⟨h1, h2⟩
        have hne_e : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
        rcases hcase with rfl | rfl
        · simp [hne_e.symm, h2]
        · simp [hne_e, h1]
      · intro e₁ he₁ e₂ he₂ heq
        rcases Finset.mem_filter.1 he₁ with ⟨_, hc₁⟩
        rcases Finset.mem_filter.1 he₂ with ⟨_, hc₂⟩
        have hne₁ : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2.1
        have hne₂ : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2.1
        apply Subtype.ext
        dsimp only at heq
        by_cases hif1 : e₁.1.1 = v₀ <;> by_cases hif2 : e₂.1.1 = v₀ <;>
          simp only [hif1, hif2, ↓reduceIte] at heq
        · have he2 : e₂.1.1 = v₀ := hif2
          exact Prod.ext (hif1.trans he2.symm) heq
        · rcases hc₂ with h2 | h2
          · exact False.elim (hif2 h2)
          · have hlt₂ := e₂.2.1
            rw [← heq, h2, ← hif1] at hlt₂
            exact False.elim (lt_asymm e₁.2.1 hlt₂)
        · rcases hc₁ with h1 | h1
          · exact False.elim (hif1 h1)
          · rcases hc₂ with h2 | h2
            · have hlt₂ := e₂.2.1
              rw [h2, ← heq, ← h1] at hlt₂
              exact False.elim (lt_asymm e₁.2.1 hlt₂)
            · exact False.elim (hne₂ (hif2.trans h2.symm))
        · rcases hc₁ with h1 | h1
          · exact False.elim (hif1 h1)
          · rcases hc₂ with h2 | h2
            · exact False.elim (hif2 h2)
            · exact Prod.ext heq (h1.trans h2.symm)
    dsimp only [inc₀] at hcard_le
    have hdeg₀ := hmindeg v₀ hv₀
    have her := Finset.card_erase_of_mem hv₀
    omega
  -- Handshaking lemma on `(V_sub, E_sub)`: `∑ v ∈ V_sub, deg(v) = 2 * E_sub.card`
  have hhandshake :
      (∑ v ∈ V_sub, (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card) = 2 * E_sub.card := by
    have hterm : ∀ v ∈ V_sub,
        (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card =
        ∑ e ∈ E_sub, (if e.1.1 = v ∨ e.1.2 = v then 1 else 0) := by
      intro v _
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hedge : ∀ e ∈ E_sub,
        (∑ v ∈ V_sub, (if e.1.1 = v ∨ e.1.2 = v then 1 else 0)) = 2 := by
      intro e he
      rcases hends e he with ⟨h1, h2⟩
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
      have hfilt : V_sub.filter (fun v => e.1.1 = v ∨ e.1.2 = v) = {e.1.1, e.1.2} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨h1, Or.inl rfl⟩
          · exact ⟨h2, Or.inr rfl⟩
      rw [← Finset.card_filter, hfilt, Finset.card_pair hne]
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_ge : V_sub.card * (k - 1) ≤ 2 * E_sub.card := by
    rw [← hhandshake, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hmindeg
  have h2_dvd : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * (k - 1), ?_⟩; rw [hr]; ring
    · refine ⟨k * r, ?_⟩; rw [hr]; simp; ring
  have hchoose2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' h2_dvd
  have hE_ge : k * (k - 1) / 2 ≤ E_sub.card := by
    have : k * (k - 1) ≤ 2 * E_sub.card :=
      le_trans (Nat.mul_le_mul_right (k - 1) hV_ge_k) hsum_ge
    omega
  have hV_eq_k : V_sub.card = k := by nlinarith
  have hE_eq : E_sub.card = k * (k - 1) / 2 := by nlinarith
  refine ⟨V_sub, hV_eq_k, ?_⟩
  -- Every pair `u ≠ v` in `V_sub` must be adjacent in `H`!
  intro u hu v hv huv
  wlog hlt : u < v generalizing u v
  · exact (this hv hu huv.symm (lt_of_le_of_ne (le_of_not_gt hlt) huv.symm)).symm
  -- If `¬ H.Adj u v`, then `E_sub` embeds into `(V_sub ×ˢ V_sub).filter (<) \ {(u, v)}` of size `< k(k-1)/2`
  by_contra hnot_adj
  let pairs := ((V_sub ×ˢ V_sub).filter (fun p : Fin m × Fin m => p.1 < p.2)).erase (u, v)
  have huv_mem : (u, v) ∈ (V_sub ×ˢ V_sub).filter (fun p : Fin m × Fin m => p.1 < p.2) :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hlt⟩
  have hsub_pairs : E_sub.image Subtype.val ⊆ pairs := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨e, he, rfl⟩
    rcases hends e he with ⟨h1, h2⟩
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, e.2.1⟩⟩
    intro heq
    have h1u : e.1.1 = u := congrArg Prod.fst heq
    have h2v : e.1.2 = v := congrArg Prod.snd heq
    exact hnot_adj (h1u ▸ h2v ▸ e.2.2)
  have hinj : Function.Injective (Subtype.val : OrdEdge H → Fin m × Fin m) := Subtype.val_injective
  have hcard_img : (E_sub.image Subtype.val).card = E_sub.card :=
    Finset.card_image_of_injective _ hinj
  have hle_pairs : E_sub.card ≤ pairs.card := hcard_img ▸ Finset.card_le_card hsub_pairs
  -- Compute `((V_sub ×ˢ V_sub).filter (<)).card = k * (k - 1) / 2`
  let P_lt := (V_sub ×ˢ V_sub).filter (fun p : Fin m × Fin m => p.1 < p.2)
  let P_gt := (V_sub ×ˢ V_sub).filter (fun p : Fin m × Fin m => p.2 < p.1)
  have hswap : P_lt.card = P_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpr, hl⟩
      rcases Finset.mem_product.1 hpr with ⟨ha, hb⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, ha⟩, hl⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hpr, hl⟩
      rcases Finset.mem_product.1 hpr with ⟨ha, hb⟩
      exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, ha⟩, hl⟩, rfl⟩
  have hdisj : Disjoint P_lt P_gt :=
    Finset.disjoint_left.2 fun p hp1 hp2 =>
      lt_asymm (Finset.mem_filter.1 hp1).2 (Finset.mem_filter.1 hp2).2
  have hun : P_lt ∪ P_gt = V_sub.offDiag := by
    ext p
    simp only [Finset.mem_union, P_lt, P_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hl⟩ | ⟨⟨ha, hb⟩, hg⟩)
      · exact ⟨ha, hb, ne_of_lt hl⟩
      · exact ⟨ha, hb, ne_of_gt hg⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_trichotomy p.1 p.2 with hl | heq | hg
      · exact Or.inl ⟨⟨ha, hb⟩, hl⟩
      · exact False.elim (hne heq)
      · exact Or.inr ⟨⟨ha, hb⟩, hg⟩
  have hcard_off := Finset.card_union_of_disjoint hdisj
  rw [hun, Finset.offDiag_card, hV_eq_k, ← hswap] at hcard_off
  have hPlt_card : P_lt.card = k * (k - 1) / 2 := by
    have : k * k - k = k * (k - 1) := by
      cases k with
      | zero => simp
      | succ c => simp [Nat.mul_succ]
    omega
  have hpairs_card : pairs.card = P_lt.card - 1 := Finset.card_erase_of_mem huv_mem
  have hpos_Plt : 1 ≤ P_lt.card := Finset.card_pos.2 ⟨(u, v), huv_mem⟩
  omega

/-! ### Graph Padding Operations Preserving `HasClique` (`main.tex` L590, L932, L1092) -/

/-- Graph-bijection invariance of `HasClique`. -/
lemma hasClique_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : V₁ ≃ V₂)
    (hadj : ∀ x y : V₁, G₁.Adj x y ↔ G₂.Adj (e x) (e y)) (k : ℕ) :
    HasClique G₁ k ↔ HasClique G₂ k := by
  constructor
  · rintro ⟨K, hcard, hclq⟩
    refine ⟨K.map e.toEmbedding, (Finset.card_map _).trans hcard, fun u hu v hv huv => ?_⟩
    rcases Finset.mem_map.1 hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.1 hv with ⟨y, hy, rfl⟩
    exact (hadj x y).1 (hclq hx hy (fun h => huv (congrArg e h)))
  · rintro ⟨K, hcard, hclq⟩
    refine ⟨K.map e.symm.toEmbedding, (Finset.card_map _).trans hcard, fun u hu v hv huv => ?_⟩
    rcases Finset.mem_map.1 hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.1 hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (congrArg e.symm h)
    have h := hclq hx hy hxy
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y] at h
    exact (hadj (e.symm x) (e.symm y)).2 h

/-- Capping `k` at `m + 1` preserves `HasClique` on `Fin m` while bounding `k ≤ m + 1`. -/
lemma hasClique_min_succ {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :
    HasClique H (min k (m + 1)) ↔ HasClique H k := by
  by_cases hk : k ≤ m + 1
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right (by omega)]
    constructor
    · rintro ⟨K, hcard, _⟩
      have hle : K.card ≤ m := by simpa using (Finset.card_le_univ K)
      omega
    · rintro ⟨K, hcard, _⟩
      have hle : K.card ≤ m := by simpa using (Finset.card_le_univ K)
      omega

/-- Adding one universal vertex (at index `m : Fin (m + 1)`) to `H : SimpleGraph (Fin m)`. -/
def addUniversal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    if hu : u.val < m then
      if hv : v.val < m then H.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else True
    else
      if hv : v.val < m then True else False
  symm := ⟨fun u v h => by
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact h.symm
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte] at h ⊢⟩
  loopless := ⟨fun u h => by
    by_cases hu : u.val < m
    · simp only [hu, ↓reduceDIte] at h
      exact H.loopless.irrefl ⟨u.val, hu⟩ h
    · simp only [hu, ↓reduceDIte] at h⟩

instance decidableAdj_addUniversal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    DecidableRel (addUniversal H).Adj := by
  intro u v
  unfold addUniversal
  dsimp only
  infer_instance

lemma hasClique_addUniversal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) :
    HasClique (addUniversal H) (k + 1) ↔ HasClique H k := by
  let topV : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let emb : Fin m ↪ Fin (m + 1) :=
    ⟨fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩,
     fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb_val : ∀ x : Fin m, (emb x).val = x.val := fun _ => rfl
  constructor
  · rintro ⟨K', hcard', hclq'⟩
    by_cases htop : topV ∈ K'
    · -- `K' \ {topV}` pulls back to a `k`-clique in `H`
      let K : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => emb x ∈ K')
      have hbij : K.card = (K'.erase topV).card := by
        refine Finset.card_bij (fun x _ => emb x) ?_ ?_ ?_
        · intro x hx
          have hxK' := (Finset.mem_filter.1 hx).2
          refine Finset.mem_erase.2 ⟨?_, hxK'⟩
          intro heq
          exact ne_of_lt x.isLt (congrArg Fin.val heq)
        · intro x _ y _ h; exact emb.injective h
        · intro u hu
          rcases Finset.mem_erase.1 hu with ⟨hne, huK'⟩
          have hlt : u.val < m := by
            have := u.isLt
            have hval_ne : u.val ≠ m := fun h => hne (Fin.ext h)
            omega
          exact ⟨⟨u.val, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, huK'⟩, Fin.ext rfl⟩
      have hK_card : K.card = k := by
        rw [hbij, Finset.card_erase_of_mem htop, hcard']
        omega
      refine ⟨K, hK_card, fun x hx y hy hxy => ?_⟩
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      have hadj' := hclq' hx' hy' (fun h => hxy (emb.injective h))
      unfold addUniversal at hadj'
      dsimp only at hadj'
      simp only [hemb_val, x.isLt, y.isLt, ↓reduceDIte] at hadj'
      exact hadj'
    · -- `topV ∉ K'`, so erase any element of `K'` and pull back to `H`
      have hne' : K'.Nonempty := Finset.card_pos.1 (by omega)
      rcases hne' with ⟨u₀, hu₀⟩
      let K'' := K'.erase u₀
      let K : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => emb x ∈ K'')
      have hbij : K.card = K''.card := by
        refine Finset.card_bij (fun x _ => emb x) ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.1 hx).2
        · intro x _ y _ h; exact emb.injective h
        · intro u hu
          have huK' : u ∈ K' := Finset.mem_of_mem_erase hu
          have hne : u ≠ topV := fun h => htop (h ▸ huK')
          have hlt : u.val < m := by
            have := u.isLt
            have hval_ne : u.val ≠ m := fun h => hne (Fin.ext h)
            omega
          exact ⟨⟨u.val, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, Fin.ext rfl⟩
      have hK_card : K.card = k := by
        rw [hbij, Finset.card_erase_of_mem hu₀, hcard']
        omega
      refine ⟨K, hK_card, fun x hx y hy hxy => ?_⟩
      have hx' := Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).2
      have hy' := Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).2
      have hadj' := hclq' hx' hy' (fun h => hxy (emb.injective h))
      unfold addUniversal at hadj'
      dsimp only at hadj'
      simp only [hemb_val, x.isLt, y.isLt, ↓reduceDIte] at hadj'
      exact hadj'
  · rintro ⟨K, hcard, hclq⟩
    let K' : Finset (Fin (m + 1)) := insert topV (K.map emb)
    have hnot : topV ∉ K.map emb := by
      intro hm
      rcases Finset.mem_map.1 hm with ⟨x, _, hx⟩
      exact ne_of_lt x.isLt (congrArg Fin.val hx)
    refine ⟨K', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard]
    · intro u hu v hv huv
      rcases Finset.mem_insert.1 hu with rfl | hu' <;>
        rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact False.elim (huv rfl)
      · rcases Finset.mem_map.1 hv' with ⟨y, _, rfl⟩
        unfold addUniversal; dsimp only
        have htop_lt : ¬ topV.val < m := Nat.lt_irrefl m
        simp only [htop_lt, hemb_val, y.isLt, ↓reduceDIte]
      · rcases Finset.mem_map.1 hu' with ⟨x, _, rfl⟩
        unfold addUniversal; dsimp only
        have htop_lt : ¬ topV.val < m := Nat.lt_irrefl m
        simp only [htop_lt, hemb_val, x.isLt, ↓reduceDIte]
      · rcases Finset.mem_map.1 hu' with ⟨x, hxK, rfl⟩
        rcases Finset.mem_map.1 hv' with ⟨y, hyK, rfl⟩
        have hxy : x ≠ y := fun h => huv (congrArg emb h)
        have hadj := hclq hxK hyK hxy
        unfold addUniversal; dsimp only
        simp only [hemb_val, x.isLt, y.isLt, ↓reduceDIte]
        exact hadj

/-- Direct simultaneous padding `padGraph H t D` on `Fin (m + t + D)`:
- indices `0 .. m - 1`: original graph `H`;
- indices `m .. m + t - 1`: `t` universal vertices (adjacent to all `0 .. m + t - 1` except self);
- indices `m + t .. m + t + D - 1`: `D` isolated vertices (degree `0`). -/
def padGraph {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (t D : ℕ) :
    SimpleGraph (Fin (m + t + D)) where
  Adj u v :=
    u.val < m + t ∧ v.val < m + t ∧ u ≠ v ∧
      (if hu : u.val < m then
        if hv : v.val < m then H.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else True
      else True)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu_mt, hv_mt, hne, hcore⟩
    refine ⟨hv_mt, hu_mt, hne.symm, ?_⟩
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · simp only [hu, hv, ↓reduceDIte] at hcore ⊢
      exact hcore.symm
    · simp only [hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hv, ↓reduceDIte]⟩
  loopless := ⟨fun u h => h.2.2.1 rfl⟩

instance decidableAdj_padGraph {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (t D : ℕ) :
    DecidableRel (padGraph H t D).Adj := by
  intro u v
  unfold padGraph
  dsimp only
  infer_instance

/-- Adding `D` isolated vertices preserves `HasClique` whenever target clique size is `≥ 2`. -/
lemma hasClique_padGraph_isolated {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (t D : ℕ) {k' : ℕ} (hk' : 2 ≤ k') :
    HasClique (padGraph H t D) k' ↔ HasClique (padGraph H t 0) k' := by
  let emb : Fin (m + t + 0) ↪ Fin (m + t + D) :=
    ⟨fun x => ⟨x.val, by omega⟩,
     fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb_val : ∀ x : Fin (m + t + 0), (emb x).val = x.val := fun _ => rfl
  constructor
  · rintro ⟨K, hcard, hclq⟩
    have hall_lt : ∀ u ∈ K, u.val < m + t := by
      intro u hu
      have hcard_er : 1 ≤ (K.erase u).card := by
        rw [Finset.card_erase_of_mem hu]; omega
      rcases Finset.card_pos.1 hcard_er with ⟨v, hv⟩
      rcases Finset.mem_erase.1 hv with ⟨hne, hvK⟩
      exact (hclq hu hvK hne.symm).1
    let K₀ : Finset (Fin (m + t + 0)) := Finset.univ.filter (fun x => emb x ∈ K)
    have hbij : K₀.card = K.card := by
      refine Finset.card_bij (fun x _ => emb x) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.1 hx).2
      · intro x _ y _ h; exact emb.injective h
      · intro u hu
        exact ⟨⟨u.val, by have := hall_lt u hu; omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, Fin.ext rfl⟩
    refine ⟨K₀, hbij.trans hcard, fun x hx y hy hxy => ?_⟩
    have hxK := (Finset.mem_filter.1 hx).2
    have hyK := (Finset.mem_filter.1 hy).2
    have hadj := hclq hxK hyK (fun h => hxy (emb.injective h))
    unfold padGraph at hadj ⊢
    rcases hadj with ⟨hx_lt, hy_lt, _, hcore⟩
    simp only [hemb_val] at hx_lt hy_lt hcore
    exact ⟨hx_lt, hy_lt, hxy, hcore⟩
  · rintro ⟨K₀, hcard₀, hclq₀⟩
    refine ⟨K₀.map emb, (Finset.card_map _).trans hcard₀, fun u hu v hv huv => ?_⟩
    rcases Finset.mem_map.1 hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.1 hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (congrArg emb h)
    have hadj := hclq₀ hx hy hxy
    unfold padGraph at hadj ⊢
    rcases hadj with ⟨hx_lt, hy_lt, _, hcore⟩
    simp only [hemb_val]
    exact ⟨hx_lt, hy_lt, huv, hcore⟩

/-- Induction on `t` showing `HasClique (padGraph H t 0) (k + t) ↔ HasClique H k`. -/
lemma hasClique_padGraph_zero {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    ∀ (t k : ℕ), HasClique (padGraph H t 0) (k + t) ↔ HasClique H k
  | 0, k => by
      let e0 : Fin (m + 0 + 0) ≃ Fin m := Fin.castOrderIso (by omega) |>.toEquiv
      refine hasClique_congr e0 ?_ k
      intro x y
      unfold padGraph; dsimp only
      have hx : x.val < m := by omega
      have hy : y.val < m := by omega
      split_ifs
      constructor
      · rintro ⟨_, _, _, h⟩; exact h
      · intro h
        refine ⟨by omega, by omega, ?_, h⟩
        intro heq
        have he0 : e0 x = e0 y := congrArg e0 heq
        exact H.loopless.irrefl (e0 x) (by convert h using 2)
  | t + 1, k => by
      let et : Fin (m + (t + 1) + 0) ≃ Fin ((m + t + 0) + 1) :=
        { toFun := fun x => ⟨x.val, by omega⟩
          invFun := fun x => ⟨x.val, by omega⟩
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      have hstep : HasClique (padGraph H (t + 1) 0) ((k + t) + 1) ↔
          HasClique (addUniversal (padGraph H t 0)) ((k + t) + 1) := by
        refine hasClique_congr et ?_ ((k + t) + 1)
        intro x y
        have hx_le : x.val < m + (t + 1) := by omega
        have hy_le : y.val < m + (t + 1) := by omega
        change (x.val < m + (t + 1) ∧ y.val < m + (t + 1) ∧ x ≠ y ∧
          (if hu : x.val < m then if hv : y.val < m then H.Adj ⟨x.val, hu⟩ ⟨y.val, hv⟩ else True else True)) ↔
          (if hu : x.val < m + t + 0 then
            if hv : y.val < m + t + 0 then
              (padGraph H t 0).Adj ⟨x.val, hu⟩ ⟨y.val, hv⟩
            else True
          else if hv : y.val < m + t + 0 then True else False)
        by_cases hx_mt : x.val < m + t <;> by_cases hy_mt : y.val < m + t
        · have hx0 : x.val < m + t + 0 := hx_mt
          have hy0 : y.val < m + t + 0 := hy_mt
          simp only [hx0, hy0, ↓reduceDIte]
          unfold padGraph; dsimp only
          have hne_iff : x ≠ y ↔ (⟨x.val, hx0⟩ : Fin (m + t + 0)) ≠ ⟨y.val, hy0⟩ :=
            ⟨fun h heq => by
               have hv : x.val = y.val := congrArg (Fin.val : Fin (m + t + 0) → ℕ) heq
               exact h (Fin.ext hv),
             fun h heq => by
               have hv : x.val = y.val := congrArg (Fin.val : Fin (m + (t + 1) + 0) → ℕ) heq
               exact h (Fin.ext hv)⟩
          exact ⟨fun ⟨_, _, hne, hc⟩ => ⟨hx_mt, hy_mt, hne_iff.1 hne, hc⟩,
                 fun ⟨_, _, hne, hc⟩ => ⟨hx_le, hy_le, hne_iff.2 hne, hc⟩⟩
        · have hx0 : x.val < m + t + 0 := hx_mt
          have hy0 : ¬ y.val < m + t + 0 := hy_mt
          have hx_ne_y : x ≠ y := fun h => hy_mt (h ▸ hx_mt)
          have hhm : ¬ y.val < m := by omega
          simp only [hx0, hy0, hx_le, hy_le, hhm, ↓reduceDIte, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨hx_ne_y, by split_ifs⟩⟩
        · have hx0 : ¬ x.val < m + t + 0 := hx_mt
          have hy0 : y.val < m + t + 0 := hy_mt
          have hx_ne_y : x ≠ y := fun h => hx_mt (h.symm ▸ hy_mt)
          have hxm : ¬ x.val < m := by omega
          simp only [hx0, hy0, hx_le, hy_le, hxm, ↓reduceDIte, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨hx_ne_y, trivial⟩⟩
        · have hx0 : ¬ x.val < m + t + 0 := hx_mt
          have hy0 : ¬ y.val < m + t + 0 := hy_mt
          have heq_xy : x = y := Fin.ext (by omega)
          subst heq_xy
          simp only [hx0, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceDIte]
      rw [show k + (t + 1) = (k + t) + 1 by omega, hstep, hasClique_addUniversal,
        hasClique_padGraph_zero H t k]

/-- Combined padding theorem: for any `t, D, k` with `2 ≤ k + t`,
`HasClique (padGraph H t D) (k + t) ↔ HasClique H k`. -/
lemma hasClique_padGraph {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (t D k : ℕ) (hkt : 2 ≤ k + t) :
    HasClique (padGraph H t D) (k + t) ↔ HasClique H k :=
  (hasClique_padGraph_isolated H t D hkt).trans (hasClique_padGraph_zero H t k)

/-- Whenever `2 ≤ t`, `padGraph H t D` has at least one edge (`OrdEdge` is nonempty). -/
lemma nonempty_ordEdge_padGraph {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {t : ℕ} (ht : 2 ≤ t) (D : ℕ) :
    Nonempty (OrdEdge (padGraph H t D)) := by
  let u : Fin (m + t + D) := ⟨m, by omega⟩
  let v : Fin (m + t + D) := ⟨m + 1, by omega⟩
  have hlt : u < v := by change m < m + 1; omega
  have hadj : (padGraph H t D).Adj u v := by
    unfold padGraph
    refine ⟨by change m < m + t; omega, by change m + 1 < m + t; omega, ne_of_lt hlt, ?_⟩
    have hum : ¬ u.val < m := by change ¬ m < m; omega
    simp [hum]
  exact ⟨⟨(u, v), hlt, hadj⟩⟩

/-! ## Section 3: Construction 1 (`(k - 1, k')`-Circulant Gadgets for `minSF`, `avgSF`, `minEQ`, `minAL`) -/

section CirculantGadget

/-- Adjacency on the `(2 * hd, kp)`-circulant graph over `Fin kp`: distinct `r, s` at cyclic
distance `≤ hd`. -/
def circAdj (kp hd : ℕ) (r s : Fin kp) : Prop :=
  r ≠ s ∧ ((r.val + kp - s.val) % kp ≤ hd ∨ (s.val + kp - r.val) % kp ≤ hd)

instance decidable_circAdj (kp hd : ℕ) : DecidableRel (circAdj kp hd) := by
  intro r s; unfold circAdj; infer_instance

lemma circAdj_symm {kp hd : ℕ} {r s : Fin kp} (h : circAdj kp hd r s) : circAdj kp hd s r :=
  ⟨h.1.symm, h.2.symm⟩

lemma circAdj_irrefl {kp hd : ℕ} (r : Fin kp) : ¬ circAdj kp hd r r :=
  fun h => h.1 rfl

/-- Exact degree `2 * hd` of every vertex `r : Fin kp` in the `(2 * hd, kp)`-circulant graph
whenever `1 ≤ hd` and `2 * hd + 1 ≤ kp`. -/
lemma card_circAdj_filter {kp hd : ℕ} (hhd : 1 ≤ hd) (hkp : 2 * hd + 1 ≤ kp) (r : Fin kp) :
    (Finset.univ.filter (fun s : Fin kp => circAdj kp hd r s)).card = 2 * hd := by
  let S_nat := Finset.Icc 1 hd ∪ Finset.Ico (kp - hd) kp
  have hbij : (Finset.univ.filter (fun s : Fin kp => circAdj kp hd r s)).card = S_nat.card := by
    refine Finset.card_bij (fun s _ => (s.val + kp - r.val) % kp) ?_ ?_ ?_
    · intro s hs
      have hcirc := (Finset.mem_filter.1 hs).2
      have hrs_ne : r ≠ s := hcirc.1
      have hs_lt := s.isLt
      have hr_lt := r.isLt
      set d := (s.val + kp - r.val) % kp
      have hd_lt : d < kp := Nat.mod_lt _ (by omega)
      have hd_ne0 : d ≠ 0 := by
        intro hd0
        have hdiv : kp ∣ s.val + kp - r.val := Nat.dvd_of_mod_eq_zero hd0
        rcases hdiv with ⟨q, hq⟩
        have heq_val : s.val = r.val := by
          by_cases hle : r.val ≤ s.val
          · have hq1 : q = 1 := by
              by_contra hne1
              rcases lt_or_gt_of_ne hne1 with hq0 | hq2
              · have : q = 0 := by omega
                subst this; omega
              · have : 2 * kp ≤ kp * q := by nlinarith
                omega
            subst hq1; omega
          · have hq0 : q = 0 := by
              by_contra hne0
              have : 1 ≤ q := by omega
              have : kp ≤ kp * q := by nlinarith
              omega
            subst hq0; omega
        exact hrs_ne (Fin.ext heq_val.symm)
      have hrev : (r.val + kp - s.val) % kp = kp - d := by
        by_cases hle : r.val ≤ s.val
        · have hd_eq : d = s.val - r.val := by
            dsimp only [d]
            have : s.val + kp - r.val = kp + (s.val - r.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hrev_eq : (r.val + kp - s.val) % kp = kp - (s.val - r.val) := by
            have : r.val + kp - s.val = kp - (s.val - r.val) := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hd_eq : d = s.val + kp - r.val := by
            dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
          have hrev_eq : (r.val + kp - s.val) % kp = r.val - s.val := by
            have : r.val + kp - s.val = kp + (r.val - s.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      unfold circAdj at hcirc
      rw [hrev] at hcirc
      refine Finset.mem_union.2 ?_
      rcases hcirc.2 with h1 | h2
      · exact Or.inr (Finset.mem_Ico.2 ⟨by omega, hd_lt⟩)
      · exact Or.inl (Finset.mem_Icc.2 ⟨by omega, h2⟩)
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1_lt := s₁.isLt; have h2_lt := s₂.isLt; have hr_lt := r.isLt
      have hmod1 : (r.val + ((s₁.val + kp - r.val) % kp)) % kp = s₁.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : r.val + (s₁.val + kp - r.val) = kp + s₁.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h1_lt]
      have hmod2 : (r.val + ((s₂.val + kp - r.val) % kp)) % kp = s₂.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : r.val + (s₂.val + kp - r.val) = kp + s₂.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2_lt]
      apply Fin.ext
      rw [← hmod1, heq, hmod2]
    · intro d hd_mem
      have hd_range : 1 ≤ d ∧ d < kp ∧ (d ≤ hd ∨ kp - d ≤ hd) := by
        rcases Finset.mem_union.1 hd_mem with h1 | h2
        · have := Finset.mem_Icc.1 h1; omega
        · have := Finset.mem_Ico.1 h2; omega
      let s : Fin kp := ⟨(r.val + d) % kp, Nat.mod_lt _ (by omega)⟩
      have hs_diff : (s.val + kp - r.val) % kp = d := by
        dsimp only [s]
        by_cases hlt : r.val + d < kp
        · rw [Nat.mod_eq_of_lt hlt]
          have : r.val + d + kp - r.val = kp + d := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hd_range.2.1]
        · have hmod_s : (r.val + d) % kp = r.val + d - kp := by
            have hdecomp : r.val + d = kp + (r.val + d - kp) := by omega
            conv_lhs => rw [hdecomp]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
          rw [hmod_s]
          have : r.val + d - kp + kp - r.val = d := by omega
          rw [this, Nat.mod_eq_of_lt hd_range.2.1]
      have hrs_ne : r ≠ s := by
        intro heq
        have : (s.val + kp - r.val) % kp = 0 := by
          rw [← heq]
          have : r.val + kp - r.val = kp := by omega
          rw [this, Nat.mod_self]
        omega
      have hcirc : circAdj kp hd r s := by
        refine ⟨hrs_ne, ?_⟩
        rcases hd_range.2.2 with h1 | h2
        · exact Or.inr (hs_diff ▸ h1)
        · left
          by_cases hle : r.val ≤ s.val
          · have hd_eq : d = s.val - r.val := by
              rw [← hs_diff]
              have : s.val + kp - r.val = kp + (s.val - r.val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := s.isLt; omega)]
            have : r.val + kp - s.val = kp - d := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
            exact h2
          · have hd_eq : d = s.val + kp - r.val := by
              rw [← hs_diff]
              exact Nat.mod_eq_of_lt (show s.val + kp - r.val < kp by have := r.isLt; omega)
            have : r.val + kp - s.val = kp + (kp - d) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            exact h2
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcirc⟩, hs_diff⟩
  rw [hbij]
  have hdisj : Disjoint (Finset.Icc 1 hd) (Finset.Ico (kp - hd) kp) := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    have := Finset.mem_Icc.1 hx1; have := Finset.mem_Ico.1 hx2; omega
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Ico]
  omega

/-- Adjacent step `+1` and `-1` along `Fin kp` in `circAdj kp hd` (`1 ≤ hd`, `3 ≤ kp`). -/
lemma circAdj_succ {kp hd : ℕ} (hhd : 1 ≤ hd) (hkp : 3 ≤ kp)
    {a : ℕ} (ha : a + 1 < kp) :
    circAdj kp hd ⟨a, by omega⟩ ⟨a + 1, ha⟩ := by
  refine ⟨fun h => by have hv : a = a + 1 := congrArg Fin.val h; omega, Or.inr ?_⟩
  change ((a + 1 + kp - a) % kp) ≤ hd
  have : a + 1 + kp - a = kp + 1 := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact hhd

lemma circAdj_last_zero {kp hd : ℕ} (hhd : 1 ≤ hd) (hkp : 3 ≤ kp) :
    circAdj kp hd ⟨kp - 1, by omega⟩ ⟨0, by omega⟩ := by
  refine ⟨fun h => by have hv : kp - 1 = 0 := congrArg Fin.val h; omega, Or.inr ?_⟩
  change ((0 + kp - (kp - 1)) % kp) ≤ hd
  have : 0 + kp - (kp - 1) = 1 := by omega
  rw [this, Nat.mod_eq_of_lt (by omega)]
  exact hhd

/-- Propagation lemma on the base cycle of `Fin kp`: if `S ⊆ Fin kp` contains some `r₀` with
`r₀.val ≠ 0` and every `r ∈ S` with `r.val ≠ 0` has all its `circAdj`-neighbors in `S`, then
`S = Finset.univ`! -/
lemma circulant_closed_eq_univ {kp hd : ℕ} (hhd : 1 ≤ hd) (hkp : 3 ≤ kp)
    {S : Finset (Fin kp)} {r₀ : Fin kp} (hr₀_ne : r₀.val ≠ 0) (hr₀_mem : r₀ ∈ S)
    (hclosed : ∀ r ∈ S, r.val ≠ 0 → ∀ s : Fin kp, circAdj kp hd r s → s ∈ S) :
    S = Finset.univ := by
  -- Step 1: Upward induction from `r₀.val` to `kp - 1`
  have hup : ∀ d : ℕ, (hlt : r₀.val + d < kp) → (⟨r₀.val + d, hlt⟩ : Fin kp) ∈ S := by
    intro d
    induction d with
    | zero => intro _; simpa using hr₀_mem
    | succ d ih =>
        intro hlt
        have hprev_lt : r₀.val + d < kp := by omega
        have hprev_mem := ih hprev_lt
        have hprev_ne : (⟨r₀.val + d, hprev_lt⟩ : Fin kp).val ≠ 0 := by change r₀.val + d ≠ 0; omega
        exact hclosed _ hprev_mem hprev_ne ⟨r₀.val + (d + 1), hlt⟩
          (by simpa [Nat.add_assoc] using circAdj_succ hhd hkp hlt)
  -- Step 2: Downward induction from `r₀.val` to `1`
  have hdown : ∀ d : ℕ, d < r₀.val → (⟨r₀.val - d, by have := r₀.isLt; omega⟩ : Fin kp) ∈ S := by
    intro d
    induction d with
    | zero => intro _; simpa using hr₀_mem
    | succ d ih =>
        intro hlt
        have hprev_mem := ih (by omega)
        have hprev_ne : (⟨r₀.val - d, by have := r₀.isLt; omega⟩ : Fin kp).val ≠ 0 := by
          change r₀.val - d ≠ 0; omega
        have hlt_step : (r₀.val - (d + 1)) + 1 < kp := by have := r₀.isLt; omega
        have hadj := circAdj_symm (circAdj_succ hhd hkp hlt_step)
        have heq_prev : (⟨(r₀.val - (d + 1)) + 1, hlt_step⟩ : Fin kp) =
            ⟨r₀.val - d, by have := r₀.isLt; omega⟩ :=
          Fin.ext (show (r₀.val - (d + 1)) + 1 = r₀.val - d by omega)
        rw [heq_prev] at hadj
        exact hclosed _ hprev_mem hprev_ne _ hadj
  -- Step 3: `kp - 1 ∈ S` and hence `0 ∈ S`
  have hlast_mem : (⟨kp - 1, by omega⟩ : Fin kp) ∈ S := by
    have hd_lt : r₀.val + (kp - 1 - r₀.val) < kp := by have := r₀.isLt; omega
    have hm := hup (kp - 1 - r₀.val) hd_lt
    have heq : (⟨r₀.val + (kp - 1 - r₀.val), hd_lt⟩ : Fin kp) = ⟨kp - 1, by omega⟩ :=
      Fin.ext (show r₀.val + (kp - 1 - r₀.val) = kp - 1 by have := r₀.isLt; omega)
    rwa [heq] at hm
  have hzero_mem : (⟨0, by omega⟩ : Fin kp) ∈ S :=
    hclosed _ hlast_mem (by change kp - 1 ≠ 0; omega) _ (circAdj_last_zero hhd hkp)
  ext s
  simp only [Finset.mem_univ, iff_true]
  by_cases hs0 : s.val = 0
  · have heq : s = ⟨0, by omega⟩ := Fin.ext hs0
    rwa [heq]
  · by_cases hle : r₀.val ≤ s.val
    · have hm := hup (s.val - r₀.val) (by have := s.isLt; omega)
      have heq : (⟨r₀.val + (s.val - r₀.val), by have := s.isLt; omega⟩ : Fin kp) = s :=
        Fin.ext (show r₀.val + (s.val - r₀.val) = s.val by omega)
      rwa [← heq]
    · have hm := hdown (r₀.val - s.val) (by omega)
      have heq : (⟨r₀.val - (r₀.val - s.val), by have := r₀.isLt; omega⟩ : Fin kp) = s :=
        Fin.ext (show r₀.val - (r₀.val - s.val) = s.val by omega)
      rwa [← heq]

/-- Antipodal player `⟨hd + 1, _⟩` is nonzero and NOT adjacent to `⟨0, _⟩` when `2 * hd + 2 ≤ kp`. -/
lemma antipodal_not_circAdj_zero {kp hd : ℕ} (hhd : 1 ≤ hd) (hkp : 2 * hd + 2 ≤ kp) :
    ¬ circAdj kp hd ⟨0, by omega⟩ ⟨hd + 1, by omega⟩ := by
  rintro ⟨_, h1 | h2⟩
  · change (0 + kp - (hd + 1)) % kp ≤ hd at h1
    have : 0 + kp - (hd + 1) = kp - hd - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · change (hd + 1 + kp - 0) % kp ≤ hd at h2
    have : hd + 1 + kp - 0 = kp + (hd + 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2
    omega

end CirculantGadget

section Construction1

/-- Target gadget size `k' = k * (k * (k - 1) / 2) + k` for Construction 1 (`minSF`, `avgSF`,
`minEQ`, `minAL`). Dropping the `+1` slack of ordinary blocking makes a `k`-clique coalition have
exact size `k'`, keeping core players indifferent while strictly improving all dummy players. -/
def c1Kp (k : ℕ) : ℕ := k * (k * (k - 1) / 2) + k

lemma c1Kp_ge {k : ℕ} (hk : 5 ≤ k) : 55 ≤ c1Kp k := by
  unfold c1Kp
  have h1 : 20 ≤ k * (k - 1) := by
    have : 4 ≤ k - 1 := by omega
    nlinarith
  have h2 : 10 ≤ k * (k - 1) / 2 := by omega
  nlinarith

/-- Index of all `(k - 1, k')`-circulant gadgets in Construction 1 (`V`, `E`, and incidences `B`). -/
abbrev CoreKey {m : ℕ} (H : SimpleGraph (Fin m)) :=
  Fin m ⊕ OrdEdge H ⊕ (OrdEdge H × Bool)

instance instDecidableEqCoreKey {m : ℕ} (H : SimpleGraph (Fin m)) :
    DecidableEq (CoreKey H) :=
  inferInstanceAs (DecidableEq (Fin m ⊕ OrdEdge H ⊕ (OrdEdge H × Bool)))

/-- Player set `N` of Construction 1: `(k - 1, k')`-circulant gadgets `P_g` plus `(k - 3)`-cliques `A_e`. -/
abbrev C1Player {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :=
  (CoreKey H × Fin (c1Kp k)) ⊕ (OrdEdge H × Fin (k - 3))

instance instDecidableEqC1Player {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :
    DecidableEq (C1Player H k) :=
  inferInstanceAs (DecidableEq ((CoreKey H × Fin (c1Kp k)) ⊕ (OrdEdge H × Fin (k - 3))))

/-- Symmetric external adjacency between distinguished core players `(g₁, 0)` and `(g₂, 0)`
in Construction 1 (`b_{v,e} ~ v'` and `b_{v,e} ~ e'`). -/
def c1ExtAdj {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (g₁ g₂ : CoreKey H) : Prop :=
  (∃ e side, g₁ = Sum.inr (Sum.inr (e, side)) ∧
    (g₂ = Sum.inl (edgeEnd e side) ∨ g₂ = Sum.inr (Sum.inl e))) ∨
  (∃ e side, g₂ = Sum.inr (Sum.inr (e, side)) ∧
    (g₁ = Sum.inl (edgeEnd e side) ∨ g₁ = Sum.inr (Sum.inl e)))

instance decidable_c1ExtAdj {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    DecidableRel (c1ExtAdj H) := by
  intro g₁ g₂
  rcases g₁ with v₁ | (e₁ | ⟨e₁, s₁⟩) <;> rcases g₂ with v₂ | (e₂ | ⟨e₂, s₂⟩)
  · exact isFalse (by rintro (⟨e, s, h, _⟩ | ⟨e, s, h, _⟩) <;> cases h)
  · exact isFalse (by rintro (⟨e, s, h, _⟩ | ⟨e, s, h, _⟩) <;> cases h)
  · refine decidable_of_iff (v₁ = edgeEnd e₂ s₂) ?_
    constructor
    · intro h; exact Or.inr ⟨e₂, s₂, rfl, Or.inl (congrArg Sum.inl h)⟩
    · rintro (⟨e, s, h, _⟩ | ⟨e, s, h, hc⟩)
      · cases h
      · injection h with h'; injection h' with h''; injection h'' with he hs
        subst he; subst hs
        rcases hc with hc | hc
        · injection hc
        · cases hc
  · exact isFalse (by rintro (⟨e, s, h, _⟩ | ⟨e, s, h, _⟩) <;> cases h)
  · exact isFalse (by rintro (⟨e, s, h, _⟩ | ⟨e, s, h, _⟩) <;> cases h)
  · refine decidable_of_iff (e₁ = e₂) ?_
    constructor
    · intro h; exact Or.inr ⟨e₂, s₂, rfl, Or.inr (by rw [h])⟩
    · rintro (⟨e, s, h, _⟩ | ⟨e, s, h, hc⟩)
      · cases h
      · injection h with h'; injection h' with h''; injection h'' with he hs
        subst he; subst hs
        rcases hc with hc | hc
        · cases hc
        · injection hc with hc'; injection hc'
  · refine decidable_of_iff (v₂ = edgeEnd e₁ s₁) ?_
    constructor
    · intro h; exact Or.inl ⟨e₁, s₁, rfl, Or.inl (congrArg Sum.inl h)⟩
    · rintro (⟨e, s, h, hc⟩ | ⟨e, s, h, _⟩)
      · injection h with h'; injection h' with h''; injection h'' with he hs
        subst he; subst hs
        rcases hc with hc | hc
        · injection hc
        · cases hc
      · cases h
  · refine decidable_of_iff (e₂ = e₁) ?_
    constructor
    · intro h; exact Or.inl ⟨e₁, s₁, rfl, Or.inr (by rw [h])⟩
    · rintro (⟨e, s, h, hc⟩ | ⟨e, s, h, _⟩)
      · injection h with h'; injection h' with h''; injection h'' with he hs
        subst he; subst hs
        rcases hc with hc | hc
        · cases hc
        · injection hc with hc'; injection hc'
      · cases h
  · exact isFalse (by
      rintro (⟨e, s, h, hc | hc⟩ | ⟨e, s, h, hc | hc⟩) <;> cases hc)

lemma c1ExtAdj_symm {m : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    {g₁ g₂ : CoreKey H} (h : c1ExtAdj H g₁ g₂) : c1ExtAdj H g₂ g₁ :=
  h.symm

/-- Predicate saying core key `g` is one of the 3 non-dummy neighbors `{e', b_{x,e}, b_{y,e}}` of `A_e`. -/
def c1DummyCore {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (e : OrdEdge H) (g : CoreKey H) : Prop :=
  g = Sum.inr (Sum.inl e) ∨ g = Sum.inr (Sum.inr (e, false)) ∨ g = Sum.inr (Sum.inr (e, true))

instance decidable_c1DummyCore {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (e : OrdEdge H) (g : CoreKey H) : Decidable (c1DummyCore H e g) := by
  unfold c1DummyCore; infer_instance

/-- Friendship graph `G` of Construction 1 (`main.tex` L597–710). -/
def c1Graph {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) :
    SimpleGraph (C1Player H k) where
  Adj p q :=
    match p, q with
    | Sum.inl (g₁, r₁), Sum.inl (g₂, r₂) =>
        if g₁ = g₂ then circAdj (c1Kp k) ((k - 1) / 2) r₁ r₂
        else r₁.val = 0 ∧ r₂.val = 0 ∧ c1ExtAdj H g₁ g₂
    | Sum.inl (g, r), Sum.inr (e, _) => r.val = 0 ∧ c1DummyCore H e g
    | Sum.inr (e, _), Sum.inl (g, r) => r.val = 0 ∧ c1DummyCore H e g
    | Sum.inr (e₁, t₁), Sum.inr (e₂, t₂) => e₁ = e₂ ∧ t₁ ≠ t₂
  symm := ⟨fun p q h => by
    rcases p with ⟨g₁, r₁⟩ | ⟨e₁, t₁⟩ <;> rcases q with ⟨g₂, r₂⟩ | ⟨e₂, t₂⟩
    · dsimp only at h ⊢
      by_cases hgg : g₁ = g₂
      · subst hgg; simp only [↓reduceIte] at h ⊢; exact circAdj_symm h
      · have hgg' : g₂ ≠ g₁ := Ne.symm hgg
        simp only [hgg, hgg', ↓reduceIte] at h ⊢
        exact ⟨h.2.1, h.1, c1ExtAdj_symm h.2.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases p with ⟨g, r⟩ | ⟨e, t⟩
    · dsimp only at h; simp only [↓reduceIte] at h; exact circAdj_irrefl r h
    · exact h.2 rfl⟩

instance decidableAdj_c1Graph {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) :
    DecidableRel (c1Graph H k).Adj := by
  intro p q
  rcases p with ⟨g₁, r₁⟩ | ⟨e₁, t₁⟩ <;> rcases q with ⟨g₂, r₂⟩ | ⟨e₂, t₂⟩ <;>
    (unfold c1Graph; dsimp only; infer_instance)

/-- Home coalition of `g : CoreKey H`: `P_g = {Sum.inl (g, r) | r : Fin (c1Kp k)}`. -/
def c1CoreCoal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) (g : CoreKey H) :
    Finset (C1Player H k) :=
  Finset.univ.image (fun r : Fin (c1Kp k) => Sum.inl (g, r))

/-- Home coalition of dummy clique `A_e = {Sum.inr (e, t) | t : Fin (k - 3)}`. -/
def c1DummyCoal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) (e : OrdEdge H) :
    Finset (C1Player H k) :=
  Finset.univ.image (fun t : Fin (k - 3) => Sum.inr (e, t))

/-- Coalition structure `Γ` of Construction 1 (`main.tex` L713). -/
def c1Struct {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) :
    CoalitionStructure (C1Player H k) where
  home p := match p with
    | Sum.inl (g, _) => c1CoreCoal H k g
    | Sum.inr (e, _) => c1DummyCoal H k e
  mem_home p := by
    rcases p with ⟨g, r⟩ | ⟨e, t⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
  home_eq_iff p q := by
    rcases p with ⟨g₁, r₁⟩ | ⟨e₁, t₁⟩ <;> rcases q with ⟨g₂, r₂⟩ | ⟨e₂, t₂⟩
    · simp only [c1CoreCoal, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr⟩
        injection hr with hpair
        have hg : g₁ = g₂ := congrArg Prod.fst hpair
        rw [hg]
      · intro heq
        have hm : (Sum.inl (g₂, r₂) : C1Player H k) ∈
            Finset.univ.image (fun r : Fin (c1Kp k) => Sum.inl (g₂, r)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ r₂)
        rw [heq] at hm
        simpa [Finset.mem_image] using hm
    · simp only [c1CoreCoal, c1DummyCoal, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr⟩; cases hr
      · intro heq
        have hm : (Sum.inr (e₂, t₂) : C1Player H k) ∈
            Finset.univ.image (fun t : Fin (k - 3) => Sum.inr (e₂, t)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ t₂)
        rw [heq] at hm
        rcases Finset.mem_image.1 hm with ⟨r, _, hr⟩
        cases hr
    · simp only [c1CoreCoal, c1DummyCoal, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht⟩; cases ht
      · intro heq
        have hm : (Sum.inl (g₂, r₂) : C1Player H k) ∈
            Finset.univ.image (fun r : Fin (c1Kp k) => Sum.inl (g₂, r)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ r₂)
        rw [heq] at hm
        rcases Finset.mem_image.1 hm with ⟨t, _, ht⟩
        cases ht
    · simp only [c1DummyCoal, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht⟩
        injection ht with hpair
        have he : e₁ = e₂ := congrArg Prod.fst hpair
        rw [he]
      · intro heq
        have hm : (Sum.inr (e₂, t₂) : C1Player H k) ∈
            Finset.univ.image (fun t : Fin (k - 3) => Sum.inr (e₂, t)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ t₂)
        rw [heq] at hm
        simpa [Finset.mem_image] using hm

/-- Canonical altruism weight `w = n^4` (`main.tex` L359). -/
def c1Weight {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) : ℚ :=
  (Fintype.card (C1Player H k) : ℚ) ^ 4

/-- Whether model `φ` belongs to the four models handled by Construction 1. -/
def IsC1Model (φ : AHGModel) : Prop :=
  φ = .minSF ∨ φ = .avgSF ∨ φ = .minEQ ∨ φ = .minAL

/-- Positive scaling factor `c1Scale φ w` (`1` for `minEQ`, `w + 1` for `minSF`, `avgSF`, `minAL`). -/
def c1Scale (φ : AHGModel) (w : ℚ) : ℚ :=
  if φ = .minEQ then 1 else w + 1

lemma c1Scale_pos {φ : AHGModel} {w : ℚ} (hw : 0 ≤ w) : 0 < c1Scale φ w := by
  unfold c1Scale
  split_ifs <;> linarith

/-- Whenever `val G C c = v₀` for all `c ∈ insert i (friends G C i)` and `(friends G C i).Nonempty`,
`util φ G w C i = c1Scale φ w * v₀` for all four `C1` models! -/
lemma util_eq_c1Scale_of_const {N : Type*} [Fintype N] [DecidableEq N]
    {φ : AHGModel} (hφ : IsC1Model φ)
    (G : SimpleGraph N) [DecidableRel G.Adj] (w : ℚ)
    {C : Finset N} {i : N} (hne : (friends G C i).Nonempty) {v₀ : ℚ}
    (hconst : ∀ c ∈ insert i (friends G C i), val G C c = v₀) :
    util φ G w C i = c1Scale φ w * v₀ := by
  have hi_val : val G C i = v₀ := hconst i (Finset.mem_insert_self _ _)
  have hf_const : ∀ c ∈ friends G C i, val G C c = v₀ :=
    fun c hc => hconst c (Finset.mem_insert_of_mem hc)
  rcases hφ with rfl | rfl | rfl | rfl
  · simp [util, c1Scale, hi_val, minFriends_eq_of_const G hne hf_const]; ring
  · simp [util, c1Scale, hi_val, avgFriends_eq_of_const G hne hf_const]; ring
  · simp [util, c1Scale, minFriendsSelf_eq_of_const G hconst]
  · simp [util, c1Scale, hi_val, minFriends_eq_of_const G hne hf_const]; ring

lemma card_c1CoreCoal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ)
    (g : CoreKey H) : (c1CoreCoal H k g).card = c1Kp k := by
  unfold c1CoreCoal
  rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by injection h with hp; exact congrArg Prod.snd hp),
    Finset.card_univ, Fintype.card_fin]

lemma card_c1DummyCoal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ)
    (e : OrdEdge H) : (c1DummyCoal H k e).card = k - 3 := by
  unfold c1DummyCoal
  rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by injection h with hp; exact congrArg Prod.snd hp),
    Finset.card_univ, Fintype.card_fin]

lemma card_c1Player_ge {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {k : ℕ} (hk : 5 ≤ k) (hne : Nonempty (OrdEdge H)) :
    4 * c1Kp k + 2 ≤ Fintype.card (C1Player H k) := by
  have hedge_pos : 1 ≤ Fintype.card (OrdEdge H) := Fintype.card_pos_iff.2 hne
  have hm_ge2 : 2 ≤ m := by
    rcases hne with ⟨e⟩
    have := e.1.2.isLt; have := e.2.1; omega
  have hcard_eq : Fintype.card (C1Player H k) =
      (m + Fintype.card (OrdEdge H) + Fintype.card (OrdEdge H) * 2) * c1Kp k +
      Fintype.card (OrdEdge H) * (k - 3) := by
    simp [C1Player, CoreKey, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.add_assoc]
  rw [hcard_eq]
  have hk3 : 2 ≤ k - 3 := by omega
  nlinarith [c1Kp_ge hk]

/-- Standard valuation `(k - 1) * n - (k' - k)` of every non-dummy player in `c1Struct`. -/
def c1StdVal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) : ℚ :=
  (Fintype.card (C1Player H k) : ℚ) * ((k - 1 : ℕ) : ℚ) - ((c1Kp k - k : ℕ) : ℚ)

/-- Dummy valuation `(k - 4) * n` of every dummy player in `c1Struct`. -/
def c1DummyVal {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) : ℚ :=
  (Fintype.card (C1Player H k) : ℚ) * ((k - 4 : ℕ) : ℚ)

lemma friends_c1CoreCoal_card {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (g : CoreKey H) (r : Fin (c1Kp k)) :
    (friends (c1Graph H k) (c1CoreCoal H k g) (Sum.inl (g, r))).card = k - 1 := by
  have hhd : 1 ≤ (k - 1) / 2 := by omega
  have h2hd : 2 * ((k - 1) / 2) = k - 1 := by
    rcases hodd with ⟨t, rfl⟩; omega
  have hkp : 2 * ((k - 1) / 2) + 1 ≤ c1Kp k := by
    have hk_le : k ≤ c1Kp k := by unfold c1Kp; omega
    omega
  have himg : friends (c1Graph H k) (c1CoreCoal H k g) (Sum.inl (g, r)) =
      (Finset.univ.filter (fun s : Fin (c1Kp k) => circAdj (c1Kp k) ((k - 1) / 2) r s)).image
        (fun s => Sum.inl (g, s)) := by
    ext q
    simp only [friends, c1CoreCoal, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, hadj⟩
      refine ⟨s, ?_, rfl⟩
      unfold c1Graph at hadj; simpa using hadj
    · rintro ⟨s, hcirc, rfl⟩
      refine ⟨⟨s, rfl⟩, ?_⟩
      unfold c1Graph; simpa using hcirc
  rw [himg, Finset.card_image_of_injective _ (fun s₁ s₂ h => by
    injection h with hp; exact congrArg Prod.snd hp),
    card_circAdj_filter hhd hkp r, h2hd]

lemma val_c1CoreCoal_eq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (g : CoreKey H) (r : Fin (c1Kp k)) :
    val (c1Graph H k) (c1CoreCoal H k g) (Sum.inl (g, r)) = c1StdVal H k := by
  have hmem : (Sum.inl (g, r) : C1Player H k) ∈ c1CoreCoal H k g :=
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  rw [val_eq_of_mem _ hmem, friends_c1CoreCoal_card H hk hodd g r, card_c1CoreCoal]
  unfold c1StdVal
  have hkp_ge_k : k ≤ c1Kp k := by unfold c1Kp; omega
  have h1 : (1 : ℚ) ≤ ((k : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ k by omega)
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub hkp_ge_k, Nat.cast_one]
  ring

lemma util_c1CoreCoal_eq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {φ : AHGModel} (hφ : IsC1Model φ) {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k)
    (w : ℚ) (g : CoreKey H) (r : Fin (c1Kp k)) :
    util φ (c1Graph H k) w ((c1Struct H k).home (Sum.inl (g, r))) (Sum.inl (g, r)) =
      c1Scale φ w * c1StdVal H k := by
  change util φ (c1Graph H k) w (c1CoreCoal H k g) (Sum.inl (g, r)) = _
  have hne : (friends (c1Graph H k) (c1CoreCoal H k g) (Sum.inl (g, r))).Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [friends_c1CoreCoal_card H hk hodd g r]; omega
  refine util_eq_c1Scale_of_const hφ _ w hne fun c hc => ?_
  have hc_mem : c ∈ c1CoreCoal H k g := by
    rcases Finset.mem_insert.1 hc with rfl | hcf
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    · exact (Finset.mem_filter.1 hcf).1
  rcases Finset.mem_image.1 hc_mem with ⟨s, _, rfl⟩
  exact val_c1CoreCoal_eq H hk hodd g s

lemma friends_c1DummyCoal_card {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (k : ℕ) (e : OrdEdge H) (t : Fin (k - 3)) :
    (friends (c1Graph H k) (c1DummyCoal H k e) (Sum.inr (e, t))).card = k - 4 := by
  have heq : friends (c1Graph H k) (c1DummyCoal H k e) (Sum.inr (e, t)) =
      (c1DummyCoal H k e).erase (Sum.inr (e, t)) := by
    ext q
    simp only [friends, c1DummyCoal, Finset.mem_filter, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, hadj⟩
      have hne_st : t ≠ s := hadj.2
      exact ⟨fun h => hne_st (by injection h with hp; exact (congrArg Prod.snd hp).symm), s, rfl⟩
    · rintro ⟨hne, s, rfl⟩
      refine ⟨⟨s, rfl⟩, ?_⟩
      exact ⟨rfl, fun h => hne (by rw [h])⟩
  have hm : (Sum.inr (e, t) : C1Player H k) ∈ c1DummyCoal H k e :=
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  rw [heq, Finset.card_erase_of_mem hm, card_c1DummyCoal]
  omega

lemma val_c1DummyCoal_eq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {k : ℕ} (hk : 5 ≤ k) (e : OrdEdge H) (t : Fin (k - 3)) :
    val (c1Graph H k) (c1DummyCoal H k e) (Sum.inr (e, t)) = c1DummyVal H k := by
  have hmem : (Sum.inr (e, t) : C1Player H k) ∈ c1DummyCoal H k e :=
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  rw [val_eq_of_mem _ hmem, friends_c1DummyCoal_card H k e t, card_c1DummyCoal]
  unfold c1DummyVal
  have hk4 : ((k - 3 : ℕ) : ℚ) = ((k - 4 : ℕ) : ℚ) + 1 := by
    exact_mod_cast (show k - 3 = (k - 4) + 1 by omega)
  rw [hk4]
  ring

lemma util_c1DummyCoal_eq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {φ : AHGModel} (hφ : IsC1Model φ) {k : ℕ} (hk : 5 ≤ k)
    (w : ℚ) (e : OrdEdge H) (t : Fin (k - 3)) :
    util φ (c1Graph H k) w ((c1Struct H k).home (Sum.inr (e, t))) (Sum.inr (e, t)) =
      c1Scale φ w * c1DummyVal H k := by
  change util φ (c1Graph H k) w (c1DummyCoal H k e) (Sum.inr (e, t)) = _
  have hne : (friends (c1Graph H k) (c1DummyCoal H k e) (Sum.inr (e, t))).Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [friends_c1DummyCoal_card H k e t]; omega
  refine util_eq_c1Scale_of_const hφ _ w hne fun c hc => ?_
  have hc_mem : c ∈ c1DummyCoal H k e := by
    rcases Finset.mem_insert.1 hc with rfl | hcf
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    · exact (Finset.mem_filter.1 hcf).1
  rcases Finset.mem_image.1 hc_mem with ⟨s, _, rfl⟩
  exact val_c1DummyCoal_eq H hk e s

end Construction1

section Construction1Proof

variable {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- Key algebraic gap: for `5 ≤ k` and `Nonempty (OrdEdge H)`,
`(n : ℚ) * (k - 2) + 2 ≤ c1StdVal H k` and `0 < c1DummyVal H k < c1StdVal H k`. -/
lemma c1StdVal_gap {k : ℕ} (hk : 5 ≤ k) (hne : Nonempty (OrdEdge H)) :
    (Fintype.card (C1Player H k) : ℚ) * ((k - 2 : ℕ) : ℚ) + 2 ≤ c1StdVal H k ∧
    0 < c1DummyVal H k ∧ c1DummyVal H k < c1StdVal H k := by
  have hn_nat := card_c1Player_ge H hk hne
  have hkp_ge_k : k ≤ c1Kp k := by unfold c1Kp; omega
  have hkp_ge55 := c1Kp_ge hk
  have hn_q : (4 * (c1Kp k : ℚ) + 2) ≤ (Fintype.card (C1Player H k) : ℚ) := by exact_mod_cast hn_nat
  have hkp_q : (55 : ℚ) ≤ (c1Kp k : ℚ) := by exact_mod_cast hkp_ge55
  have hk_q : (5 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  unfold c1StdVal c1DummyVal
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
    Nat.cast_sub (show 4 ≤ k by omega), Nat.cast_sub hkp_ge_k]
  push_cast
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma c1_weight_empty_contra {w val0 u : ℚ}
    (hw : 0 ≤ w) (hpos : 0 < val0) (hu_hi : u ≤ 0) (hu_lo : (w + 1) * val0 ≤ u) : False := by
  have h1 : 0 < w + 1 := by linarith
  have h2 : 0 < (w + 1) * val0 := mul_pos h1 hpos
  linarith

private lemma c1_weight_sf_contra {n1 n2 w val0 δ a b : ℚ}
    (hw : w = n1 ^ 4) (hn : 222 ≤ n1)
    (hpos : 0 < val0) (hδ : 1 ≤ δ)
    (ha : a ≤ val0 - δ) (hb : b ≤ n2 ^ 2) (hn_eq : n2 = n1)
    (hu_lo : (w + 1) * val0 ≤ w * a + b) : False := by
  subst hw; subst hn_eq
  have hn2 : 0 ≤ n2 ^ 2 := sq_nonneg n2
  have hn2_ge : 222 ≤ n2 ^ 2 := by nlinarith
  have hn4 : 222 * n2 ^ 2 ≤ n2 ^ 2 * n2 ^ 2 := mul_le_mul_of_nonneg_right hn2_ge hn2
  have hpow4 : n2 ^ 2 * n2 ^ 2 = n2 ^ 4 := by ring
  have hwa : n2 ^ 4 * a ≤ n2 ^ 4 * (val0 - δ) := mul_le_mul_of_nonneg_left ha (by positivity)
  have hδn4 : n2 ^ 4 ≤ n2 ^ 4 * δ := le_mul_of_one_le_right (by positivity) hδ
  nlinarith

private lemma c1_weight_al_contra {n1 n2 w val0 δ a b : ℚ}
    (hw : w = n1 ^ 4) (hn : 222 ≤ n1)
    (hpos : 0 < val0) (hδ : 1 ≤ δ)
    (ha : a ≤ val0 - δ) (hb : b ≤ n2 ^ 2) (hn_eq : n2 = n1)
    (hu_lo : (w + 1) * val0 ≤ b + w * a) : False := by
  exact c1_weight_sf_contra hw hn hpos hδ ha hb hn_eq (by linarith)

/-- Core degree lower bound under `WeaklyBlocks` in Construction 1:
- For `φ ∈ {minSF, avgSF, minEQ}`, every `q = Sum.inl (g, r) ∈ C` has `k - 1 ≤ (friends G C q).card`.
- For `φ = minAL`, `(friends G C q).Nonempty` and every `z ∈ friends G C q` has
  `k - 1 ≤ (friends G C z).card`. -/
lemma c1_core_deg_props {φ : AHGModel} (hφ : IsC1Model φ)
    {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hne : Nonempty (OrdEdge H))
    {C : Finset (C1Player H k)}
    (hwb : WeaklyBlocks φ (c1Graph H k) (c1Weight H k) (c1Struct H k) C)
    {g : CoreKey H} {r : Fin (c1Kp k)} (hq : Sum.inl (g, r) ∈ C) :
    (friends (c1Graph H k) C (Sum.inl (g, r))).Nonempty ∧
    ((φ = .minSF ∨ φ = .avgSF ∨ φ = .minEQ) →
      k - 1 ≤ (friends (c1Graph H k) C (Sum.inl (g, r))).card) ∧
    (φ = .minAL → ∀ z ∈ friends (c1Graph H k) C (Sum.inl (g, r)),
      k - 1 ≤ (friends (c1Graph H k) C z).card) := by
  have hn_ge : (222 : ℚ) ≤ (Fintype.card (C1Player H k) : ℚ) := by
    have h1 := card_c1Player_ge H hk hne
    have h2 := c1Kp_ge hk
    exact_mod_cast (show 222 ≤ Fintype.card (C1Player H k) by omega)
  have hw_eq : c1Weight H k = (Fintype.card (C1Player H k) : ℚ) ^ 4 := by
    unfold c1Weight
    exact congrArg (fun x : ℕ => (x : ℚ) ^ 4) (Fintype.card_congr (Equiv.refl _))
  have hw_pos : 0 ≤ c1Weight H k := by
    rw [hw_eq]; exact pow_nonneg (Nat.cast_nonneg _) 4
  have hgap := c1StdVal_gap H hk hne
  have hstd_pos : 0 < c1StdVal H k := lt_trans hgap.2.1 hgap.2.2
  have hu_ge : util φ (c1Graph H k) (c1Weight H k) C (Sum.inl (g, r)) ≥
      c1Scale φ (c1Weight H k) * c1StdVal H k := by
    have h1 := hwb.1 (Sum.inl (g, r)) hq
    rwa [util_c1CoreCoal_eq H hφ hk hodd (c1Weight H k) g r] at h1
  have hval_drop : ∀ z : C1Player H k, (friends (c1Graph H k) C z).card ≤ k - 2 →
      val (c1Graph H k) C z ≤ c1StdVal H k - 2 := by
    intro z hz
    have h1 := val_le_card_mul_friends (c1Graph H k) C z
    have hzq : ((friends (c1Graph H k) C z).card : ℚ) ≤ ((k - 2 : ℕ) : ℚ) := by exact_mod_cast hz
    have hmul : (Fintype.card (C1Player H k) : ℚ) * ((friends (c1Graph H k) C z).card : ℚ) ≤
        (Fintype.card (C1Player H k) : ℚ) * ((k - 2 : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_left hzq (Nat.cast_nonneg _)
    have hc_eq : (Fintype.card (C1Player H k) : ℚ) * ((friends (c1Graph H k) C z).card : ℚ) ≤
        c1StdVal H k - 2 := by
      have hgap1 := hgap.1
      have hce : _ = _ := congrArg (fun x : ℕ => (x : ℚ) * ((k - 2 : ℕ) : ℚ))
        (Fintype.card_congr (Equiv.refl (C1Player H k)))
      linarith
    have h1' : val (c1Graph H k) C z ≤
        (Fintype.card (C1Player H k) : ℚ) * ((friends (c1Graph H k) C z).card : ℚ) := by
      exact h1.trans_eq (congrArg (fun x : ℕ => (x : ℚ) * ((friends (c1Graph H k) C z).card : ℚ))
        (Fintype.card_congr (Equiv.refl (C1Player H k))))
    linarith
  have hne_f : (friends (c1Graph H k) C (Sum.inl (g, r))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv_nonpos : val (c1Graph H k) C (Sum.inl (g, r)) ≤ 0 :=
      val_nonpos_of_friends_empty (c1Graph H k) hq hemp
    rcases hφ with rfl | rfl | rfl | rfl
    · change c1Weight H k * val (c1Graph H k) C (Sum.inl (g, r)) +
        minFriends (c1Graph H k) C (Sum.inl (g, r)) ≥
          (c1Weight H k + 1) * c1StdVal H k at hu_ge
      rw [minFriends_of_empty (c1Graph H k) hemp, add_zero] at hu_ge
      exact c1_weight_empty_contra hw_pos hstd_pos
        (mul_nonpos_of_nonneg_of_nonpos hw_pos hv_nonpos) hu_ge
    · change c1Weight H k * val (c1Graph H k) C (Sum.inl (g, r)) +
        avgFriends (c1Graph H k) C (Sum.inl (g, r)) ≥
          (c1Weight H k + 1) * c1StdVal H k at hu_ge
      rw [avgFriends_of_empty (c1Graph H k) hemp, add_zero] at hu_ge
      exact c1_weight_empty_contra hw_pos hstd_pos
        (mul_nonpos_of_nonneg_of_nonpos hw_pos hv_nonpos) hu_ge
    · have hle0 : minFriendsSelf (c1Graph H k) C (Sum.inl (g, r)) ≤ 0 :=
        (minFriendsSelf_le_self (c1Graph H k) C (Sum.inl (g, r))).trans hv_nonpos
      change minFriendsSelf (c1Graph H k) C (Sum.inl (g, r)) ≥ 1 * c1StdVal H k at hu_ge
      linarith
    · change val (c1Graph H k) C (Sum.inl (g, r)) +
        c1Weight H k * minFriends (c1Graph H k) C (Sum.inl (g, r)) ≥
          (c1Weight H k + 1) * c1StdVal H k at hu_ge
      rw [minFriends_of_empty (c1Graph H k) hemp, mul_zero, add_zero] at hu_ge
      exact c1_weight_empty_contra hw_pos hstd_pos hv_nonpos hu_ge
  refine ⟨hne_f, ?_, ?_⟩
  · intro hφ3
    by_contra hlt
    have hle : (friends (c1Graph H k) C (Sum.inl (g, r))).card ≤ k - 2 := by omega
    have hvq := hval_drop (Sum.inl (g, r)) hle
    rcases hφ3 with rfl | rfl | rfl
    · have hmf := minFriends_le_card_sq (c1Graph H k) C (Sum.inl (g, r))
      change c1Weight H k * val (c1Graph H k) C (Sum.inl (g, r)) +
        minFriends (c1Graph H k) C (Sum.inl (g, r)) ≥
          (c1Weight H k + 1) * c1StdVal H k at hu_ge
      exact c1_weight_sf_contra hw_eq hn_ge hstd_pos (by norm_num : (1 : ℚ) ≤ 2) hvq hmf
        (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))) hu_ge
    · have haf := avgFriends_le_card_sq (c1Graph H k) C (Sum.inl (g, r))
      change c1Weight H k * val (c1Graph H k) C (Sum.inl (g, r)) +
        avgFriends (c1Graph H k) C (Sum.inl (g, r)) ≥
          (c1Weight H k + 1) * c1StdVal H k at hu_ge
      exact c1_weight_sf_contra hw_eq hn_ge hstd_pos (by norm_num : (1 : ℚ) ≤ 2) hvq haf
        (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))) hu_ge
    · have hmfs : minFriendsSelf (c1Graph H k) C (Sum.inl (g, r)) ≤ c1StdVal H k - 2 :=
        (minFriendsSelf_le_self (c1Graph H k) C (Sum.inl (g, r))).trans hvq
      change minFriendsSelf (c1Graph H k) C (Sum.inl (g, r)) ≥ 1 * c1StdVal H k at hu_ge
      linarith
  · rintro rfl z hz
    by_contra hlt
    have hle : (friends (c1Graph H k) C z).card ≤ k - 2 := by omega
    have hvz := hval_drop z hle
    have hmf : minFriends (c1Graph H k) C (Sum.inl (g, r)) ≤ c1StdVal H k - 2 :=
      (minFriends_le_of_mem (c1Graph H k) hz).trans hvz
    have hvq := val_le_card_sq (c1Graph H k) C (Sum.inl (g, r))
    change val (c1Graph H k) C (Sum.inl (g, r)) +
      c1Weight H k * minFriends (c1Graph H k) C (Sum.inl (g, r)) ≥
        (c1Weight H k + 1) * c1StdVal H k at hu_ge
    exact c1_weight_al_contra hw_eq hn_ge hstd_pos (by norm_num : (1 : ℚ) ≤ 2) hmf hvq
      (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))) hu_ge

/-- Total neighbors in `c1Graph H k` of any internal gadget player `Sum.inl (g, r)` (`r.val ≠ 0`). -/
lemma friends_subset_c1CoreCoal_of_ne_zero {k : ℕ} (C : Finset (C1Player H k))
    (g : CoreKey H) {r : Fin (c1Kp k)} (hr : r.val ≠ 0) :
    friends (c1Graph H k) C (Sum.inl (g, r)) =
      (Finset.univ.filter (fun s : Fin (c1Kp k) =>
        circAdj (c1Kp k) ((k - 1) / 2) r s ∧ Sum.inl (g, s) ∈ C)).image
          (fun s => Sum.inl (g, s)) := by
  ext q
  simp only [friends, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hqC, hadj⟩
    rcases q with ⟨g', s⟩ | ⟨e, t⟩
    · unfold c1Graph at hadj; dsimp only at hadj
      by_cases hgg : g = g'
      · subst hgg; simp only [↓reduceIte] at hadj
        exact ⟨s, ⟨hadj, hqC⟩, rfl⟩
      · simp only [hgg, ↓reduceIte] at hadj
        exact False.elim (hr hadj.1)
    · unfold c1Graph at hadj; dsimp only at hadj
      exact False.elim (hr hadj.1)
  · rintro ⟨s, ⟨hcirc, hsC⟩, rfl⟩
    refine ⟨hsC, ?_⟩
    unfold c1Graph; dsimp only; simp [hcirc]

/-- **Claim 3.3 (`clm:circulant`) for Weak Blocking Across All 4 `C1` Models:**
If `WeaklyBlocks φ (c1Graph H k) (c1Weight H k) (c1Struct H k) C`, then no internal gadget player
`Sum.inl (g, r)` with `r.val ≠ 0` belongs to `C` (`C ∩ P_g ⊆ {(g, 0)}`)! -/
lemma c1_circulant_isolation {φ : AHGModel} (hφ : IsC1Model φ)
    {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hne : Nonempty (OrdEdge H))
    {C : Finset (C1Player H k)}
    (hwb : WeaklyBlocks φ (c1Graph H k) (c1Weight H k) (c1Struct H k) C)
    (g : CoreKey H) (r₀ : Fin (c1Kp k)) (hmem₀ : Sum.inl (g, r₀) ∈ C) :
    r₀.val = 0 := by
  by_contra hr₀_ne
  have hhd : 1 ≤ (k - 1) / 2 := by omega
  have h2hd : 2 * ((k - 1) / 2) = k - 1 := by rcases hodd with ⟨t, rfl⟩; omega
  have hkp55 := c1Kp_ge hk
  have hk_le_kp : k ≤ c1Kp k := by unfold c1Kp; omega
  -- Every `r` with `r.val ≠ 0` and `Sum.inl (g, r) ∈ C` has `≥ k - 1` friends in `C`!
  have hdeg_ge : ∀ r : Fin (c1Kp k), Sum.inl (g, r) ∈ C → r.val ≠ 0 →
      k - 1 ≤ (friends (c1Graph H k) C (Sum.inl (g, r))).card := by
    intro r hrC hr_ne
    have hprops := c1_core_deg_props H hφ hk hodd hne hwb hrC
    rcases hφ with rfl | rfl | rfl | rfl
    · exact hprops.2.1 (Or.inl rfl)
    · exact hprops.2.1 (Or.inr (Or.inl rfl))
    · exact hprops.2.1 (Or.inr (Or.inr rfl))
    · -- In `minAL`, pick a friend `q ∈ friends G C (Sum.inl (g, r))`; since `r.val ≠ 0`, `q = Sum.inl (g, s)`!
      rcases hprops.1 with ⟨q, hq_f⟩
      have hq_img := hq_f
      rw [friends_subset_c1CoreCoal_of_ne_zero H C g hr_ne] at hq_img
      rcases Finset.mem_image.1 hq_img with ⟨s, hs_filt, rfl⟩
      rcases (Finset.mem_filter.1 hs_filt).2 with ⟨hcirc, hsC⟩
      have hs_props := c1_core_deg_props H (Or.inr (Or.inr (Or.inr rfl))) hk hodd hne hwb hsC
      have hr_in_fs : (Sum.inl (g, r) : C1Player H k) ∈ friends (c1Graph H k) C (Sum.inl (g, s)) := by
        refine Finset.mem_filter.2 ⟨hrC, ?_⟩
        unfold c1Graph; dsimp only; simp [circAdj_symm hcirc]
      exact hs_props.2.2 rfl _ hr_in_fs
  -- Hence `S = {r | Sum.inl (g, r) ∈ C}` is closed under `circAdj` from nonzero indices, so `S = univ`!
  let S : Finset (Fin (c1Kp k)) := Finset.univ.filter (fun r => Sum.inl (g, r) ∈ C)
  have hS_univ : S = Finset.univ := by
    refine circulant_closed_eq_univ hhd (by omega) hr₀_ne
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem₀⟩) fun r hrS hr_ne s hcirc => ?_
    have hrC : Sum.inl (g, r) ∈ C := (Finset.mem_filter.1 hrS).2
    have hge := hdeg_ge r hrC hr_ne
    rw [friends_subset_c1CoreCoal_of_ne_zero H C g hr_ne,
      Finset.card_image_of_injective _ (fun a b h => by injection h with hp; exact congrArg Prod.snd hp)] at hge
    let U_all := Finset.univ.filter (fun t : Fin (c1Kp k) => circAdj (c1Kp k) ((k - 1) / 2) r t)
    let U_in := Finset.univ.filter (fun t : Fin (c1Kp k) =>
      circAdj (c1Kp k) ((k - 1) / 2) r t ∧ Sum.inl (g, t) ∈ C)
    have hsub : U_in ⊆ U_all := fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩
    have hU_card : U_all.card = k - 1 := by
      dsimp only [U_all]; rw [card_circAdj_filter hhd (by omega) r, h2hd]
    have heq_U : U_in = U_all := Finset.eq_of_subset_of_card_le hsub (by dsimp only [U_in]; omega)
    have hs_in : s ∈ U_in := heq_U ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hcirc⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs_in).2.2⟩
  have hP_sub : c1CoreCoal H k g ⊆ C := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨r, _, rfl⟩
    have hrS : r ∈ S := hS_univ ▸ Finset.mem_univ r
    exact (Finset.mem_filter.1 hrS).2
  have hC_ge : c1Kp k ≤ C.card := by
    simpa [card_c1CoreCoal] using Finset.card_le_card hP_sub
  -- Pick antipodal index `r_ant = ⟨(k - 1) / 2 + 1, _⟩`: nonzero and not `circAdj` to `0`!
  have hkp_ant : 2 * ((k - 1) / 2) + 2 ≤ c1Kp k := by
    have hk_le : k + 2 ≤ c1Kp k := by
      unfold c1Kp
      have h4 : 4 ≤ k - 1 := by omega
      have h20 : 20 ≤ k * (k - 1) := by nlinarith
      have h10 : 10 ≤ k * (k - 1) / 2 := by omega
      have h2 : 2 ≤ k * (k * (k - 1) / 2) := by nlinarith
      omega
    omega
  let r_ant : Fin (c1Kp k) := ⟨(k - 1) / 2 + 1, by omega⟩
  have hr_ant_ne : r_ant.val ≠ 0 := by change (k - 1) / 2 + 1 ≠ 0; omega
  have hnot0 : ¬ circAdj (c1Kp k) ((k - 1) / 2) ⟨0, by omega⟩ r_ant :=
    antipodal_not_circAdj_zero hhd (by omega)
  let q_ant : C1Player H k := Sum.inl (g, r_ant)
  have hq_ant_C : q_ant ∈ C := hP_sub (Finset.mem_image_of_mem _ (Finset.mem_univ r_ant))
  -- Every `z ∈ insert q_ant (friends G C q_ant)` has nonzero index in `g`, hence exact degree `k - 1` in `C`!
  have hall_deg : ∀ z ∈ insert q_ant (friends (c1Graph H k) C q_ant),
      z ∈ C ∧ (friends (c1Graph H k) C z).card = k - 1 := by
    have h_of_ne0 : ∀ t : Fin (c1Kp k), t.val ≠ 0 →
        (Sum.inl (g, t) : C1Player H k) ∈ C ∧
        (friends (c1Graph H k) C (Sum.inl (g, t))).card = k - 1 := by
      intro t ht_ne
      have htC : (Sum.inl (g, t) : C1Player H k) ∈ C :=
        hP_sub (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      refine ⟨htC, ?_⟩
      rw [friends_subset_c1CoreCoal_of_ne_zero H C g ht_ne,
        Finset.card_image_of_injective _ (fun a b h => by injection h with hp; exact congrArg Prod.snd hp)]
      have heq_f : Finset.univ.filter (fun s : Fin (c1Kp k) =>
          circAdj (c1Kp k) ((k - 1) / 2) t s ∧ Sum.inl (g, s) ∈ C) =
          Finset.univ.filter (fun s : Fin (c1Kp k) => circAdj (c1Kp k) ((k - 1) / 2) t s) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro _; exact hP_sub (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      rw [heq_f, card_circAdj_filter hhd (by omega) t, h2hd]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzf
    · exact h_of_ne0 r_ant hr_ant_ne
    · rw [friends_subset_c1CoreCoal_of_ne_zero H C g hr_ant_ne] at hzf
      rcases Finset.mem_image.1 hzf with ⟨s, hs_filt, rfl⟩
      have hcirc := (Finset.mem_filter.1 hs_filt).2.1
      have hs_ne : s.val ≠ 0 := by
        intro hs0
        have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs_eq] at hcirc
        exact hnot0 (circAdj_symm hcirc)
      exact h_of_ne0 s hs_ne
  -- Compute exact utility of `q_ant` in `C`
  let v_ant : ℚ := ((Fintype.card (C1Player H k) : ℚ) + 1) * ((k - 1 : ℕ) : ℚ) - ((C.card : ℚ) - 1)
  have hne_q_ant : (friends (c1Graph H k) C q_ant).Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [(hall_deg q_ant (Finset.mem_insert_self _ _)).2]; omega
  have hu_ant : util φ (c1Graph H k) (c1Weight H k) C q_ant =
      c1Scale φ (c1Weight H k) * v_ant := by
    refine util_eq_c1Scale_of_const hφ _ _ hne_q_ant fun z hz => ?_
    rcases hall_deg z hz with ⟨hzC, hz_deg⟩
    rw [val_eq_of_mem _ hzC, hz_deg]
  by_cases hcard_eq : C.card = c1Kp k
  · have hC_eq : C = c1CoreCoal H k g :=
      (Finset.eq_of_subset_of_card_le hP_sub (by rw [hcard_eq, card_c1CoreCoal])).symm
    have hhome_eq : (c1Struct H k).home q_ant = C := hC_eq.symm
    exact not_weaklyBlocks_home φ (c1Graph H k) (c1Weight H k) (c1Struct H k) q_ant
      (hhome_eq.symm ▸ hwb)
  · have hC_gt : c1Kp k + 1 ≤ C.card := by omega
    have hv_lt : v_ant < c1StdVal H k := by
      dsimp only [v_ant]
      unfold c1StdVal
      have hkp_ge_k : k ≤ c1Kp k := by unfold c1Kp; omega
      have hC_q : ((c1Kp k : ℚ) + 1) ≤ (C.card : ℚ) := by exact_mod_cast hC_gt
      rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub hkp_ge_k]
      push_cast
      linarith
    have hsc_pos : 0 < c1Scale φ (c1Weight H k) := c1Scale_pos (by unfold c1Weight; positivity)
    have hu_lt : util φ (c1Graph H k) (c1Weight H k) C q_ant <
        util φ (c1Graph H k) (c1Weight H k) ((c1Struct H k).home q_ant) q_ant := by
      rw [hu_ant, util_c1CoreCoal_eq H hφ hk hodd _ g r_ant]
      exact mul_lt_mul_of_pos_left hv_lt hsc_pos
    linarith [hwb.1 q_ant hq_ant_C]

end Construction1Proof

section Construction1Finish

variable {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- Index `0 : Fin (c1Kp k)` for `5 ≤ k`. -/
def c1Zero {k : ℕ} (hk : 5 ≤ k) : Fin (c1Kp k) :=
  ⟨0, by have := c1Kp_ge hk; omega⟩

/-- Distinguished vertex player `v'`, edge player `e'`, and incidence player `b_{e, s}`. -/
def c1Vert {k : ℕ} (hk : 5 ≤ k) (v : Fin m) : C1Player H k :=
  Sum.inl (Sum.inl v, c1Zero hk)

def c1Edge {k : ℕ} (hk : 5 ≤ k) (e : OrdEdge H) : C1Player H k :=
  Sum.inl (Sum.inr (Sum.inl e), c1Zero hk)

def c1Inc {k : ℕ} (hk : 5 ≤ k) (e : OrdEdge H) (s : Bool) : C1Player H k :=
  Sum.inl (Sum.inr (Sum.inr (e, s)), c1Zero hk)

/-- The `k`-player edge block `{e', b_{e, false}, b_{e, true}} ∪ A_e`. -/
def c1EdgeBlock {k : ℕ} (hk : 5 ≤ k) (e : OrdEdge H) : Finset (C1Player H k) :=
  insert (c1Edge H hk e)
    (insert (c1Inc H hk e false)
      (insert (c1Inc H hk e true) (c1DummyCoal H k e)))

lemma card_c1EdgeBlock {k : ℕ} (hk : 5 ≤ k) (e : OrdEdge H) :
    (c1EdgeBlock H hk e).card = k := by
  unfold c1EdgeBlock
  have h1 : c1Edge H hk e ∉ insert (c1Inc H hk e false)
      (insert (c1Inc H hk e true) (c1DummyCoal H k e)) := by
    simp [c1Edge, c1Inc, c1DummyCoal]
  have h2 : c1Inc H hk e false ∉ insert (c1Inc H hk e true) (c1DummyCoal H k e) := by
    simp [c1Inc, c1DummyCoal]
  have h3 : c1Inc H hk e true ∉ c1DummyCoal H k e := by
    simp [c1Inc, c1DummyCoal]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, card_c1DummyCoal]
  omega

/-- Exact `(k - 1)`-element external neighbor sets when `C` contains no `r.val ≠ 0` core players. -/
def IsDistinguished {k : ℕ} (C : Finset (C1Player H k)) : Prop :=
  ∀ g : CoreKey H, ∀ r : Fin (c1Kp k), Sum.inl (g, r) ∈ C → r.val = 0

lemma friends_c1Edge_subset {k : ℕ} (hk : 5 ≤ k) {C : Finset (C1Player H k)}
    (hdist : IsDistinguished H C) (e : OrdEdge H) :
    friends (c1Graph H k) C (c1Edge H hk e) ⊆
      insert (c1Inc H hk e false) (insert (c1Inc H hk e true) (c1DummyCoal H k e)) := by
  intro q hq
  rcases Finset.mem_filter.1 hq with ⟨hqC, hadj⟩
  rcases q with ⟨g, r⟩ | ⟨e', t⟩
  · have hr0 : r = c1Zero hk := Fin.ext (hdist g r hqC)
    subst hr0
    unfold c1Graph c1Edge at hadj; dsimp only at hadj
    by_cases hgg : (Sum.inr (Sum.inl e) : CoreKey H) = g
    · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (circAdj_irrefl _ hadj)
    · simp only [hgg, ↓reduceIte] at hadj
      rcases hadj.2.2 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
      · cases hh
      · cases hc
      · injection hc with hc'; injection hc' with he_eq
        subst he_eq
        cases s₁ <;> simp [c1Inc]
  · unfold c1Graph c1Edge c1DummyCore at hadj; dsimp only at hadj
    rcases hadj.2 with h1 | h2 | h3
    · injection h1 with h1'; injection h1' with he_eq
      subst he_eq
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    · cases h2
    · cases h3

lemma card_c1Edge_cand {k : ℕ} (hk : 5 ≤ k) (e : OrdEdge H) :
    (insert (c1Inc H hk e false) (insert (c1Inc H hk e true) (c1DummyCoal H k e))).card = k - 1 := by
  have h1 : c1Inc H hk e false ∉ insert (c1Inc H hk e true) (c1DummyCoal H k e) := by
    simp [c1Inc, c1DummyCoal]
  have h2 : c1Inc H hk e true ∉ c1DummyCoal H k e := by
    simp [c1Inc, c1DummyCoal]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, card_c1DummyCoal]
  omega

lemma friends_c1Inc_subset {k : ℕ} (hk : 5 ≤ k) {C : Finset (C1Player H k)}
    (hdist : IsDistinguished H C) (e : OrdEdge H) (s : Bool) :
    friends (c1Graph H k) C (c1Inc H hk e s) ⊆
      insert (c1Vert H hk (edgeEnd e s)) (insert (c1Edge H hk e) (c1DummyCoal H k e)) := by
  intro q hq
  rcases Finset.mem_filter.1 hq with ⟨hqC, hadj⟩
  rcases q with ⟨g, r⟩ | ⟨e', t⟩
  · have hr0 : r = c1Zero hk := Fin.ext (hdist g r hqC)
    subst hr0
    unfold c1Graph c1Inc at hadj; dsimp only at hadj
    by_cases hgg : (Sum.inr (Sum.inr (e, s)) : CoreKey H) = g
    · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (circAdj_irrefl _ hadj)
    · simp only [hgg, ↓reduceIte] at hadj
      rcases hadj.2.2 with ⟨e₁, s₁, hh, hc⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
      · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
        subst he_eq; subst hs_eq
        rcases hc with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · cases hc
      · cases hc
  · unfold c1Graph c1Inc c1DummyCore at hadj; dsimp only at hadj
    rcases hadj.2 with h1 | h2 | h3
    · cases h1
    · injection h2 with h2'; injection h2' with h2''; injection h2'' with he_eq _
      subst he_eq
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    · injection h3 with h3'; injection h3' with h3''; injection h3'' with he_eq _
      subst he_eq
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ t)))

lemma card_c1Inc_cand {k : ℕ} (hk : 5 ≤ k) (e : OrdEdge H) (s : Bool) :
    (insert (c1Vert H hk (edgeEnd e s))
      (insert (c1Edge H hk e) (c1DummyCoal H k e))).card = k - 1 := by
  have h1 : c1Vert H hk (edgeEnd e s) ∉ insert (c1Edge H hk e) (c1DummyCoal H k e) := by
    simp [c1Vert, c1Edge, c1DummyCoal]
  have h2 : c1Edge H hk e ∉ c1DummyCoal H k e := by
    simp [c1Edge, c1DummyCoal]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, card_c1DummyCoal]
  omega

/-- All neighbors in `c1Graph H k` of any dummy player `Sum.inr (e, t)` lie in
`(c1EdgeBlock H hk e).erase (Sum.inr (e, t))` (of exact size `k - 1`). -/
lemma friends_c1Dummy_subset {k : ℕ} (hk : 5 ≤ k) (C : Finset (C1Player H k))
    (e : OrdEdge H) (t : Fin (k - 3)) :
    friends (c1Graph H k) C (Sum.inr (e, t)) ⊆
      (c1EdgeBlock H hk e).erase (Sum.inr (e, t)) := by
  intro q hq
  rcases Finset.mem_filter.1 hq with ⟨_, hadj⟩
  rcases q with ⟨g, r⟩ | ⟨e', s⟩
  · unfold c1Graph c1DummyCore at hadj; dsimp only at hadj
    have hr0 : r = c1Zero hk := Fin.ext hadj.1
    subst hr0
    refine Finset.mem_erase.2 ⟨by simp, ?_⟩
    rcases hadj.2 with rfl | rfl | rfl <;>
      simp [c1EdgeBlock, c1Edge, c1Inc]
  · unfold c1Graph at hadj; dsimp only at hadj
    rcases hadj with ⟨rfl, hne⟩
    refine Finset.mem_erase.2 ⟨fun h => hne (by injection h with hp; exact (congrArg Prod.snd hp).symm), ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ s))))

/-- **Sublemma B2 (`clm:min-degree` on Core Players Across All 4 `C1` Models):**
Every `Sum.inl (g, c1Zero hk) ∈ C` has `k - 1 ≤ (friends G C (Sum.inl (g, c1Zero hk))).card`! -/
lemma c1_core_zero_min_deg {φ : AHGModel} (hφ : IsC1Model φ)
    {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hne : Nonempty (OrdEdge H))
    {C : Finset (C1Player H k)}
    (hwb : WeaklyBlocks φ (c1Graph H k) (c1Weight H k) (c1Struct H k) C)
    (g : CoreKey H) (hgC : Sum.inl (g, c1Zero hk) ∈ C) :
    k - 1 ≤ (friends (c1Graph H k) C (Sum.inl (g, c1Zero hk))).card := by
  have hdist : IsDistinguished H C :=
    fun g' r' hm => c1_circulant_isolation H hφ hk hodd hne hwb g' r' hm
  have hprops := c1_core_deg_props H hφ hk hodd hne hwb hgC
  rcases hφ with rfl | rfl | rfl | rfl
  · exact hprops.2.1 (Or.inl rfl)
  · exact hprops.2.1 (Or.inr (Or.inl rfl))
  · exact hprops.2.1 (Or.inr (Or.inr rfl))
  · -- `minAL`: either `q = Sum.inl (g, 0)` has a core friend in `C` or a dummy friend `Sum.inr (e, t) ∈ C`
    rcases hprops.1 with ⟨z, hz_f⟩
    rcases z with ⟨g', r'⟩ | ⟨e, t⟩
    · have hzC : Sum.inl (g', r') ∈ C := (Finset.mem_filter.1 hz_f).1
      have hz_props := c1_core_deg_props H (Or.inr (Or.inr (Or.inr rfl))) hk hodd hne hwb hzC
      have hq_in_fz : (Sum.inl (g, c1Zero hk) : C1Player H k) ∈
          friends (c1Graph H k) C (Sum.inl (g', r')) :=
        Finset.mem_filter.2 ⟨hgC, ((Finset.mem_filter.1 hz_f).2).symm⟩
      exact hz_props.2.2 rfl _ hq_in_fz
    · -- Dummy friend `Sum.inr (e, t)` must have `≥ k - 1` friends in `C`, forcing all of `c1EdgeBlock H hk e ⊆ C`!
      have ha_deg : k - 1 ≤ (friends (c1Graph H k) C (Sum.inr (e, t))).card :=
        hprops.2.2 rfl _ hz_f
      have hsub := friends_c1Dummy_subset H hk C e t
      have hcard_cand : ((c1EdgeBlock H hk e).erase (Sum.inr (e, t))).card = k - 1 := by
        have hm_blk : (Sum.inr (e, t) : C1Player H k) ∈ c1EdgeBlock H hk e :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
        rw [Finset.card_erase_of_mem hm_blk, card_c1EdgeBlock H hk e]
      have heq_f : friends (c1Graph H k) C (Sum.inr (e, t)) =
          (c1EdgeBlock H hk e).erase (Sum.inr (e, t)) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      -- Both `c1Edge H hk e` and `c1Inc H hk e false` lie in `(c1EdgeBlock H hk e).erase (Sum.inr (e, t))`, hence in `C`!
      have he_in : c1Edge H hk e ∈ C := by
        have hm : c1Edge H hk e ∈ (c1EdgeBlock H hk e).erase (Sum.inr (e, t)) :=
          Finset.mem_erase.2 ⟨by simp [c1Edge], Finset.mem_insert_self _ _⟩
        rw [← heq_f] at hm; exact (Finset.mem_filter.1 hm).1
      have hb_in : c1Inc H hk e false ∈ C := by
        have hm : c1Inc H hk e false ∈ (c1EdgeBlock H hk e).erase (Sum.inr (e, t)) :=
          Finset.mem_erase.2 ⟨by simp [c1Inc],
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        rw [← heq_f] at hm; exact (Finset.mem_filter.1 hm).1
      -- Since `Sum.inl (g, 0)` is adjacent to `Sum.inr (e, t)`, `g` is `e'` or `b_{e, false}` or `b_{e, true}`!
      have hadj_gt := (Finset.mem_filter.1 hz_f).2
      unfold c1Graph c1DummyCore at hadj_gt; dsimp only at hadj_gt
      rcases hadj_gt.2 with rfl | rfl | rfl
      · -- `q = e'`, which is adjacent to `b_{e, false} ∈ C`!
        have hb_props := c1_core_deg_props H (Or.inr (Or.inr (Or.inr rfl))) hk hodd hne hwb hb_in
        have he_in_fb : c1Edge H hk e ∈ friends (c1Graph H k) C (c1Inc H hk e false) := by
          refine Finset.mem_filter.2 ⟨he_in, ?_⟩
          unfold c1Graph c1Inc c1Edge c1Zero; dsimp only
          have hne_g : (Sum.inr (Sum.inr (e, false)) : CoreKey H) ≠ Sum.inr (Sum.inl e) := by simp
          simp only [hne_g, ↓reduceIte, true_and]
          exact Or.inl ⟨e, false, rfl, Or.inr rfl⟩
        exact hb_props.2.2 rfl _ he_in_fb
      · -- `q = b_{e, false}`, adjacent to `e' ∈ C`!
        have he_props := c1_core_deg_props H (Or.inr (Or.inr (Or.inr rfl))) hk hodd hne hwb he_in
        have hb_in_fe : c1Inc H hk e false ∈ friends (c1Graph H k) C (c1Edge H hk e) := by
          refine Finset.mem_filter.2 ⟨hb_in, ?_⟩
          unfold c1Graph c1Inc c1Edge c1Zero; dsimp only
          have hne_g : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, false)) := by simp
          simp only [hne_g, ↓reduceIte, true_and]
          exact Or.inr ⟨e, false, rfl, Or.inr rfl⟩
        exact he_props.2.2 rfl _ hb_in_fe
      · -- `q = b_{e, true}`, adjacent to `e' ∈ C`!
        have he_props := c1_core_deg_props H (Or.inr (Or.inr (Or.inr rfl))) hk hodd hne hwb he_in
        have hb2_in_fe : c1Inc H hk e true ∈ friends (c1Graph H k) C (c1Edge H hk e) := by
          refine Finset.mem_filter.2 ⟨hgC, ?_⟩
          unfold c1Graph c1Inc c1Edge c1Zero; dsimp only
          have hne_g : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, true)) := by simp
          simp only [hne_g, ↓reduceIte, true_and]
          exact Or.inr ⟨e, true, rfl, Or.inr rfl⟩
        exact he_props.2.2 rfl _ hb2_in_fe

/-- **Sublemma B1 (Dummy Isolation Across All 4 `C1` Models):**
If `Sum.inr (e, t) ∈ C` under `WeaklyBlocks`, then `C` contains at least one of `{e', b_{e, false}, b_{e, true}}`. -/
lemma c1_dummy_has_core_neighbor {φ : AHGModel} (hφ : IsC1Model φ)
    {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hne : Nonempty (OrdEdge H))
    {C : Finset (C1Player H k)}
    (hwb : WeaklyBlocks φ (c1Graph H k) (c1Weight H k) (c1Struct H k) C)
    (e : OrdEdge H) (t : Fin (k - 3)) (htC : Sum.inr (e, t) ∈ C) :
    c1Edge H hk e ∈ C ∨ c1Inc H hk e false ∈ C ∨ c1Inc H hk e true ∈ C := by
  have hdist : IsDistinguished H C :=
    fun g' r' hm => c1_circulant_isolation H hφ hk hodd hne hwb g' r' hm
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hne_e, hne_b0, hne_b1⟩
  let De := C ∩ c1DummyCoal H k e
  have ht_De : (Sum.inr (e, t) : C1Player H k) ∈ De :=
    Finset.mem_inter.2 ⟨htC, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  -- For every `z ∈ De`, `friends G C z = De.erase z`!
  have hf_De : ∀ z ∈ De, friends (c1Graph H k) C z = De.erase z := by
    intro z hz
    rcases Finset.mem_image.1 (Finset.mem_inter.1 hz).2 with ⟨s, _, rfl⟩
    ext q
    simp only [friends, De, Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨hqC, hadj⟩
      have hsub := friends_c1Dummy_subset H hk C e s (Finset.mem_filter.2 ⟨hqC, hadj⟩)
      rcases Finset.mem_erase.1 hsub with ⟨hne_qs, hmem_blk⟩
      refine ⟨hne_qs, hqC, ?_⟩
      unfold c1EdgeBlock at hmem_blk
      rcases Finset.mem_insert.1 hmem_blk with rfl | h1
      · exact False.elim (hne_e hqC)
      · rcases Finset.mem_insert.1 h1 with rfl | h2
        · exact False.elim (hne_b0 hqC)
        · rcases Finset.mem_insert.1 h2 with rfl | h3
          · exact False.elim (hne_b1 hqC)
          · exact h3
    · rintro ⟨hne_qs, hqC, hq_dum⟩
      rcases Finset.mem_image.1 hq_dum with ⟨s', _, rfl⟩
      refine ⟨hqC, ?_⟩
      unfold c1Graph; dsimp only
      exact ⟨rfl, fun h => hne_qs (by rw [h])⟩
  have hDe_sub_A : De ⊆ c1DummyCoal H k e := Finset.inter_subset_right
  have hDe_le : De.card ≤ k - 3 :=
    (Finset.card_le_card hDe_sub_A).trans (le_of_eq (card_c1DummyCoal H k e))
  have hDe_sub_C : De ⊆ C := Finset.inter_subset_left
  have hDe_le_C : De.card ≤ C.card := Finset.card_le_card hDe_sub_C
  -- Could `De.card = k - 3` AND `C.card = De.card`? Then `C = c1DummyCoal H k e = home (Sum.inr (e, t))`!
  by_cases hfull_eq : De.card = k - 3 ∧ C.card = De.card
  · have hDe_eq_A : De = c1DummyCoal H k e :=
      Finset.eq_of_subset_of_card_le hDe_sub_A (by rw [hfull_eq.1, card_c1DummyCoal])
    have hC_eq_De : C = De :=
      (Finset.eq_of_subset_of_card_le hDe_sub_C (by omega)).symm
    have hhome_eq : (c1Struct H k).home (Sum.inr (e, t)) = C :=
      (hC_eq_De.trans hDe_eq_A).symm
    exact not_weaklyBlocks_home φ (c1Graph H k) (c1Weight H k) (c1Struct H k)
      (Sum.inr (e, t)) (hhome_eq.symm ▸ hwb)
  · -- Otherwise, EVERY `z ∈ De` satisfies `val G C z ≤ c1DummyVal H k - 1`!
    have hn_ge : (222 : ℚ) ≤ (Fintype.card (C1Player H k) : ℚ) := by
      have h1 := card_c1Player_ge H hk hne; have h2 := c1Kp_ge hk
      exact_mod_cast (show 222 ≤ Fintype.card (C1Player H k) by omega)
    have hval_De : ∀ z ∈ De, val (c1Graph H k) C z ≤ c1DummyVal H k - 1 := by
      intro z hz
      have hzC : z ∈ C := hDe_sub_C hz
      rw [val_eq_of_mem (c1Graph H k) hzC, hf_De z hz, Finset.card_erase_of_mem hz]
      unfold c1DummyVal
      have hDe_pos : 1 ≤ De.card := Finset.card_pos.2 ⟨z, hz⟩
      rw [Nat.cast_sub hDe_pos, Nat.cast_sub (show 4 ≤ k by omega), Nat.cast_one]
      push_cast
      have hn_nonneg : 0 ≤ (Fintype.card (C1Player H k) : ℚ) := Nat.cast_nonneg _
      by_cases hcard_lt : De.card < k - 3
      · have hnat : De.card + 4 ≤ k := by omega
        have hq : (De.card : ℚ) + 4 ≤ (k : ℚ) := by exact_mod_cast hnat
        have hd_q : (De.card : ℚ) - 1 ≤ (k : ℚ) - 5 := by linarith
        have hmul : ((Fintype.card (C1Player H k) : ℚ) + 1) * ((De.card : ℚ) - 1) ≤
            ((Fintype.card (C1Player H k) : ℚ) + 1) * ((k : ℚ) - 5) :=
          mul_le_mul_of_nonneg_left hd_q (by linarith)
        have hexp : ((Fintype.card (C1Player H k) : ℚ) + 1) * ((k : ℚ) - 5) =
            (Fintype.card (C1Player H k) : ℚ) * ((k : ℚ) - 4) -
              (Fintype.card (C1Player H k) : ℚ) + (k : ℚ) - 5 := by ring
        have hC_ge1 : (1 : ℚ) ≤ (C.card : ℚ) := by
          exact_mod_cast (show 1 ≤ C.card by omega)
        have hce := congrArg (fun x : ℕ => (x : ℚ) * ((k : ℚ) - 4))
          (Fintype.card_congr (Equiv.refl (C1Player H k)))
        have hce2 := congrArg (fun x : ℕ => ((x : ℚ) + 1) * ((De.card : ℚ) - 1))
          (Fintype.card_congr (Equiv.refl (C1Player H k)))
        have hk_le_n : (k : ℚ) - 5 ≤ (Fintype.card (C1Player H k) : ℚ) - 1 := by
          have hk_le_kp : k ≤ c1Kp k := by unfold c1Kp; omega
          have hkp_le_n := card_c1Player_ge H hk hne
          have hkn : k ≤ Fintype.card (C1Player H k) := by omega
          have hkn_q : (k : ℚ) ≤ (Fintype.card (C1Player H k) : ℚ) := by exact_mod_cast hkn
          linarith
        linarith
      · have hDe_eq : De.card = k - 3 := by omega
        have hC_gt : De.card + 1 ≤ C.card := by omega
        have hnat : De.card + 3 = k := by omega
        have hq : (De.card : ℚ) + 3 = (k : ℚ) := by exact_mod_cast hnat
        have hDe_q : (De.card : ℚ) = (k : ℚ) - 3 := by linarith
        have hC_q : (De.card : ℚ) + 1 ≤ (C.card : ℚ) := by exact_mod_cast hC_gt
        have hmul_eq : ((Fintype.card (C1Player H k) : ℚ) + 1) * ((De.card : ℚ) - 1) =
            (Fintype.card (C1Player H k) : ℚ) * ((k : ℚ) - 4) + ((k : ℚ) - 4) := by
          rw [hDe_q]; ring
        linarith
    -- Now player `a₀ := Sum.inr (e, t) ∈ De` violates `util φ G w C a₀ ≥ util_home`!
    let a₀ : C1Player H k := Sum.inr (e, t)
    have hu_ge := hwb.1 a₀ htC
    rw [util_c1DummyCoal_eq H hφ hk (c1Weight H k) e t] at hu_ge
    have hva₀ := hval_De a₀ ht_De
    have hdum_pos : 0 < c1DummyVal H k := (c1StdVal_gap H hk hne).2.1
    have hw_eq : c1Weight H k = (Fintype.card (C1Player H k) : ℚ) ^ 4 := by
      unfold c1Weight
      exact congrArg (fun x : ℕ => (x : ℚ) ^ 4) (Fintype.card_congr (Equiv.refl _))
    have hw_pos : 0 ≤ c1Weight H k := by
      rw [hw_eq]; exact pow_nonneg (Nat.cast_nonneg _) 4
    rcases hφ with rfl | rfl | rfl | rfl
    · have hmf := minFriends_le_card_sq (c1Graph H k) C a₀
      change c1Weight H k * val (c1Graph H k) C a₀ +
        minFriends (c1Graph H k) C a₀ ≥
          (c1Weight H k + 1) * c1DummyVal H k at hu_ge
      exact c1_weight_sf_contra hw_eq hn_ge hdum_pos le_rfl hva₀ hmf
        (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))) hu_ge
    · have haf := avgFriends_le_card_sq (c1Graph H k) C a₀
      change c1Weight H k * val (c1Graph H k) C a₀ +
        avgFriends (c1Graph H k) C a₀ ≥
          (c1Weight H k + 1) * c1DummyVal H k at hu_ge
      exact c1_weight_sf_contra hw_eq hn_ge hdum_pos le_rfl hva₀ haf
        (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))) hu_ge
    · have hmfs : minFriendsSelf (c1Graph H k) C a₀ ≤ c1DummyVal H k - 1 :=
        (minFriendsSelf_le_self (c1Graph H k) C a₀).trans hva₀
      change minFriendsSelf (c1Graph H k) C a₀ ≥ 1 * c1DummyVal H k at hu_ge
      linarith
    · by_cases hne_fa₀ : (friends (c1Graph H k) C a₀).Nonempty
      · rcases hne_fa₀ with ⟨z, hz⟩
        have hz_De : z ∈ De := Finset.mem_of_mem_erase (hf_De a₀ ht_De ▸ hz)
        have hmf : minFriends (c1Graph H k) C a₀ ≤ c1DummyVal H k - 1 :=
          (minFriends_le_of_mem (c1Graph H k) hz).trans (hval_De z hz_De)
        have hv_sq := val_le_card_sq (c1Graph H k) C a₀
        change val (c1Graph H k) C a₀ +
          c1Weight H k * minFriends (c1Graph H k) C a₀ ≥
            (c1Weight H k + 1) * c1DummyVal H k at hu_ge
        exact c1_weight_al_contra hw_eq hn_ge hdum_pos le_rfl hmf hv_sq
          (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))) hu_ge
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_fa₀
        have hv0 : val (c1Graph H k) C a₀ ≤ 0 := val_nonpos_of_friends_empty (c1Graph H k) htC hne_fa₀
        change val (c1Graph H k) C a₀ +
          c1Weight H k * minFriends (c1Graph H k) C a₀ ≥
            (c1Weight H k + 1) * c1DummyVal H k at hu_ge
        rw [minFriends_of_empty (c1Graph H k) hne_fa₀, mul_zero, add_zero] at hu_ge
        exact c1_weight_empty_contra hw_pos hdum_pos hv0 hu_ge

/-- All neighbors of `c1Vert H hk v` inside a distinguished coalition `C` are the incidence
players `c1Inc H hk e s ∈ C` with `edgeEnd e s = v`. -/
lemma friends_c1Vert_eq {k : ℕ} (hk : 5 ≤ k) {C : Finset (C1Player H k)}
    (hdist : IsDistinguished H C) (v : Fin m) :
    friends (c1Graph H k) C (c1Vert H hk v) =
      (Finset.univ.filter (fun p : OrdEdge H × Bool =>
        edgeEnd p.1 p.2 = v ∧ c1Inc H hk p.1 p.2 ∈ C)).image
          (fun p => c1Inc H hk p.1 p.2) := by
  ext q
  simp only [friends, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hqC, hadj⟩
    rcases q with ⟨g, r⟩ | ⟨e, t⟩
    · have hr0 : r = c1Zero hk := Fin.ext (hdist g r hqC)
      subst hr0
      unfold c1Graph c1Vert at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inl v : CoreKey H) = g
      · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (circAdj_irrefl _ hadj)
      · simp only [hgg, ↓reduceIte] at hadj
        rcases hadj.2.2 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
        · cases hh
        · injection hc with hv_eq
          exact ⟨(e₁, s₁), ⟨hv_eq.symm, hqC⟩, rfl⟩
        · cases hc
    · unfold c1Graph c1Vert c1DummyCore at hadj; dsimp only at hadj
      rcases hadj.2 with h1 | h2 | h3 <;> cases ‹_›
  · rintro ⟨⟨e, s⟩, ⟨hend, hbC⟩, rfl⟩
    refine ⟨hbC, ?_⟩
    unfold c1Graph c1Vert c1Inc c1Zero; dsimp only
    have hne_g : (Sum.inl v : CoreKey H) ≠ Sum.inr (Sum.inr (e, s)) := by simp
    simp only [hne_g, ↓reduceIte, true_and]
    exact Or.inr ⟨e, s, rfl, Or.inl (congrArg Sum.inl hend.symm)⟩

/-- **Main Correctness Theorem for Construction 1 (`minSF`, `avgSF`, `minEQ`, `minAL`):**
For every `φ ∈ {minSF, avgSF, minEQ, minAL}`, odd `k ≥ 5`, and `H : SimpleGraph (Fin m)` with
at least one edge, `HasClique H k` iff `c1Struct H k` is NOT strictly core-stable! -/
theorem c1_hasClique_iff_not_strictlyCoreStable
    {φ : AHGModel} (hφ : IsC1Model φ)
    {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hne : Nonempty (OrdEdge H)) :
    HasClique H k ↔
      ¬ IsStrictlyCoreStable φ (c1Graph H k) (c1Weight H k) (c1Struct H k) := by
  constructor
  · -- `(⇒)` Given a `k`-clique `K` in `H`, construct the `k'`-player weakly blocking coalition `C_wit`
    rintro ⟨K, hK_card, hK_clq⟩
    simp only [IsStrictlyCoreStable, not_forall, not_not]
    let EK : Finset (OrdEdge H) := Finset.univ.filter (fun e => e.1.1 ∈ K ∧ e.1.2 ∈ K)
    have hEK_card : EK.card = k * (k - 1) / 2 := by
      rw [card_ordEdges_of_isClique H hK_clq, hK_card]
    let VK : Finset (C1Player H k) := K.image (c1Vert H hk)
    let BK : Finset (C1Player H k) := EK.biUnion (c1EdgeBlock H hk)
    let C_wit : Finset (C1Player H k) := VK ∪ BK
    have hVK_card : VK.card = k := by
      rw [Finset.card_image_of_injective _ (fun u v h => by
        unfold c1Vert at h; injection h with hp; injection (congrArg Prod.fst hp)), hK_card]
    have hBK_disj : (EK : Set (OrdEdge H)).PairwiseDisjoint (c1EdgeBlock H hk) := by
      intro e₁ _ e₂ _ hne_e
      refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
      have he_of : ∀ e, p ∈ c1EdgeBlock H hk e →
          (∃ r, p = c1Edge H hk e ∧ r = ()) ∨
          p = c1Inc H hk e false ∨ p = c1Inc H hk e true ∨ p ∈ c1DummyCoal H k e := by
        intro e hp
        unfold c1EdgeBlock at hp
        rcases Finset.mem_insert.1 hp with rfl | h1
        · exact Or.inl ⟨(), rfl, rfl⟩
        · rcases Finset.mem_insert.1 h1 with rfl | h2
          · exact Or.inr (Or.inl rfl)
          · rcases Finset.mem_insert.1 h2 with rfl | h3
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr h3))
      rcases he_of e₁ hp1 with ⟨_, rfl, _⟩ | rfl | rfl | hd1 <;>
        rcases he_of e₂ hp2 with ⟨_, h2, _⟩ | h2 | h2 | hd2
      · unfold c1Edge at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with he; exact hne_e he
      · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
      · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
      · rcases Finset.mem_image.1 hd2 with ⟨_, _, h2⟩; cases h2
      · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
      · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
      · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
      · rcases Finset.mem_image.1 hd2 with ⟨_, _, h2⟩; cases h2
      · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
      · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
      · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
      · rcases Finset.mem_image.1 hd2 with ⟨_, _, h2⟩; cases h2
      · rcases Finset.mem_image.1 hd1 with ⟨_, _, rfl⟩; cases h2
      · rcases Finset.mem_image.1 hd1 with ⟨_, _, rfl⟩; cases h2
      · rcases Finset.mem_image.1 hd1 with ⟨_, _, rfl⟩; cases h2
      · rcases Finset.mem_image.1 hd1 with ⟨t₁, _, rfl⟩
        rcases Finset.mem_image.1 hd2 with ⟨t₂, _, h2⟩
        injection h2 with hp; exact hne_e (congrArg Prod.fst hp).symm
    have hBK_card : BK.card = k * (k * (k - 1) / 2) := by
      rw [Finset.card_biUnion hBK_disj,
        Finset.sum_congr rfl fun e _ => card_c1EdgeBlock H hk e,
        Finset.sum_const, smul_eq_mul, hEK_card, mul_comm]
    have hdisj_VB : Disjoint VK BK := by
      refine Finset.disjoint_left.2 fun p hpV hpB => ?_
      rcases Finset.mem_image.1 hpV with ⟨v, _, rfl⟩
      rcases Finset.mem_biUnion.1 hpB with ⟨e, _, hpE⟩
      unfold c1EdgeBlock at hpE
      rcases Finset.mem_insert.1 hpE with h | h1
      · unfold c1Vert c1Edge at h; injection h with hp; cases congrArg Prod.fst hp
      · rcases Finset.mem_insert.1 h1 with h | h2
        · unfold c1Vert c1Inc at h; injection h with hp; cases congrArg Prod.fst hp
        · rcases Finset.mem_insert.1 h2 with h | h3
          · unfold c1Vert c1Inc at h; injection h with hp; cases congrArg Prod.fst hp
          · rcases Finset.mem_image.1 h3 with ⟨_, _, h⟩; cases h
    have hC_card : C_wit.card = c1Kp k := by
      dsimp only [C_wit]
      rw [Finset.card_union_of_disjoint hdisj_VB, hVK_card, hBK_card]
      unfold c1Kp; omega
    have hdist_wit : IsDistinguished H C_wit := by
      intro g r hmem
      rcases Finset.mem_union.1 hmem with hV | hB
      · rcases Finset.mem_image.1 hV with ⟨v, _, hv⟩
        injection hv with hp
        have hr : c1Zero hk = r := congrArg Prod.snd hp
        rw [← hr]; rfl
      · rcases Finset.mem_biUnion.1 hB with ⟨e, _, hpE⟩
        unfold c1EdgeBlock at hpE
        rcases Finset.mem_insert.1 hpE with h | h1
        · injection h with hp
          have hr : r = c1Zero hk := congrArg Prod.snd hp
          rw [hr]; rfl
        · rcases Finset.mem_insert.1 h1 with h | h2
          · injection h with hp
            have hr : r = c1Zero hk := congrArg Prod.snd hp
            rw [hr]; rfl
          · rcases Finset.mem_insert.1 h2 with h | h3
            · injection h with hp
              have hr : r = c1Zero hk := congrArg Prod.snd hp
              rw [hr]; rfl
            · rcases Finset.mem_image.1 h3 with ⟨_, _, h⟩; cases h
    -- Every `p ∈ C_wit` has exact friend count `k - 1` in `C_wit`!
    have hdeg_wit : ∀ p ∈ C_wit, (friends (c1Graph H k) C_wit p).card = k - 1 := by
      intro p hp
      rcases Finset.mem_union.1 hp with hpV | hpB
      · rcases Finset.mem_image.1 hpV with ⟨v, hvK, rfl⟩
        rw [friends_c1Vert_eq H hk hdist_wit v,
          Finset.card_image_of_injective _ (fun a b h => by
            unfold c1Inc at h; injection h with hp'; injection (congrArg Prod.fst hp') with h'; injection h')]
        -- Bijection between `{ (e, s) | edgeEnd e s = v ∧ c1Inc e s ∈ C_wit }` and `K.erase v`!
        have hbij_v : (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
            edgeEnd ps.1 ps.2 = v ∧ c1Inc H hk ps.1 ps.2 ∈ C_wit)).card = (K.erase v).card := by
          refine Finset.card_bij (fun ps _ => edgeEnd ps.1 (!ps.2)) ?_ ?_ ?_
          · intro ⟨e, s⟩ hps
            rcases (Finset.mem_filter.1 hps).2 with ⟨hend, hb_in⟩
            have he_EK : e ∈ EK := by
              rcases Finset.mem_union.1 hb_in with hV | hB
              · rcases Finset.mem_image.1 hV with ⟨_, _, h⟩
                unfold c1Inc c1Vert at h; injection h with hp'; cases congrArg Prod.fst hp'
              · rcases Finset.mem_biUnion.1 hB with ⟨e', he'EK, hpE⟩
                unfold c1EdgeBlock at hpE
                rcases Finset.mem_insert.1 hpE with h | h1
                · unfold c1Inc c1Edge at h; injection h with hp'; injection (congrArg Prod.fst hp') with h'; cases h'
                · rcases Finset.mem_insert.1 h1 with h | h2
                  · unfold c1Inc at h; injection h with hp'; injection (congrArg Prod.fst hp') with h'; injection h' with h''
                    have he_eq : e = e' := congrArg Prod.fst h''; rwa [he_eq]
                  · rcases Finset.mem_insert.1 h2 with h | h3
                    · unfold c1Inc at h; injection h with hp'; injection (congrArg Prod.fst hp') with h'; injection h' with h''
                      have he_eq : e = e' := congrArg Prod.fst h''; rwa [he_eq]
                    · rcases Finset.mem_image.1 h3 with ⟨_, _, h⟩; cases h
            rcases (Finset.mem_filter.1 he_EK).2 with ⟨h1K, h2K⟩
            refine Finset.mem_erase.2 ⟨hend ▸ edgeEnd_ne e s, ?_⟩
            cases s <;> simp [edgeEnd, h1K, h2K]
          · intro ⟨e₁, s₁⟩ hps₁ ⟨e₂, s₂⟩ hps₂ heq_other
            have hend₁ := (Finset.mem_filter.1 hps₁).2.1
            have hend₂ := (Finset.mem_filter.1 hps₂).2.1
            cases s₁ <;> cases s₂
            · simp [edgeEnd] at hend₁ hend₂ heq_other
              have he_eq : e₁ = e₂ := Subtype.ext (Prod.ext (hend₁.trans hend₂.symm) heq_other)
              exact Prod.ext he_eq rfl
            · simp [edgeEnd] at hend₁ hend₂ heq_other
              have hlt2 := e₂.2.1
              rw [← heq_other, hend₂, ← hend₁] at hlt2
              exact False.elim (lt_asymm e₁.2.1 hlt2)
            · simp [edgeEnd] at hend₁ hend₂ heq_other
              have hlt2 := e₂.2.1
              rw [hend₂, ← hend₁, ← heq_other] at hlt2
              exact False.elim (lt_asymm e₁.2.1 hlt2)
            · simp [edgeEnd] at hend₁ hend₂ heq_other
              have he_eq : e₁ = e₂ := Subtype.ext (Prod.ext heq_other (hend₁.trans hend₂.symm))
              exact Prod.ext he_eq rfl
          · intro u hu
            rcases Finset.mem_erase.1 hu with ⟨huv, huK⟩
            have hadj_uv : H.Adj u v := hK_clq huK hvK huv
            by_cases hlt : u < v
            · let e : OrdEdge H := ⟨(u, v), hlt, hadj_uv⟩
              have he_EK : e ∈ EK := Finset.mem_filter.2 ⟨Finset.mem_univ _, huK, hvK⟩
              have hb_in : c1Inc H hk e true ∈ C_wit :=
                Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he_EK,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩)
              exact ⟨(e, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hb_in⟩, rfl⟩
            · have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
              let e : OrdEdge H := ⟨(v, u), hgt, hadj_uv.symm⟩
              have he_EK : e ∈ EK := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvK, huK⟩
              have hb_in : c1Inc H hk e false ∈ C_wit :=
                Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he_EK,
                  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
              exact ⟨(e, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hb_in⟩, rfl⟩
        rw [hbij_v, Finset.card_erase_of_mem hvK, hK_card]
      · rcases Finset.mem_biUnion.1 hpB with ⟨e, heEK, hpE⟩
        rcases (Finset.mem_filter.1 heEK).2 with ⟨he1K, he2K⟩
        have hblk_sub : c1EdgeBlock H hk e ⊆ C_wit :=
          fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, heEK, hz⟩)
        unfold c1EdgeBlock at hpE
        rcases Finset.mem_insert.1 hpE with rfl | h1
        · have heq_f : friends (c1Graph H k) C_wit (c1Edge H hk e) =
              insert (c1Inc H hk e false) (insert (c1Inc H hk e true) (c1DummyCoal H k e)) := by
            apply Finset.Subset.antisymm (friends_c1Edge_subset H hk hdist_wit e)
            intro q hq
            have hqC : q ∈ C_wit := hblk_sub (Finset.mem_insert_of_mem hq)
            refine Finset.mem_filter.2 ⟨hqC, ?_⟩
            rcases Finset.mem_insert.1 hq with rfl | hq1
            · unfold c1Graph c1Edge c1Inc c1Zero; dsimp only
              have hne_g : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, false)) := by simp
              simp only [hne_g, ↓reduceIte, true_and]; exact Or.inr ⟨e, false, rfl, Or.inr rfl⟩
            · rcases Finset.mem_insert.1 hq1 with rfl | hq2
              · unfold c1Graph c1Edge c1Inc c1Zero; dsimp only
                have hne_g : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, true)) := by simp
                simp only [hne_g, ↓reduceIte, true_and]; exact Or.inr ⟨e, true, rfl, Or.inr rfl⟩
              · rcases Finset.mem_image.1 hq2 with ⟨t, _, rfl⟩
                exact ⟨rfl, Or.inl rfl⟩
          rw [heq_f, card_c1Edge_cand H hk e]
        · rcases Finset.mem_insert.1 h1 with rfl | h2
          · have heq_f : friends (c1Graph H k) C_wit (c1Inc H hk e false) =
                insert (c1Vert H hk (edgeEnd e false)) (insert (c1Edge H hk e) (c1DummyCoal H k e)) := by
              apply Finset.Subset.antisymm (friends_c1Inc_subset H hk hdist_wit e false)
              intro q hq
              rcases Finset.mem_insert.1 hq with rfl | hq1
              · refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he1K), ?_⟩
                unfold c1Graph c1Inc c1Vert c1Zero; dsimp only
                have hne_g : (Sum.inr (Sum.inr (e, false)) : CoreKey H) ≠ Sum.inl (edgeEnd e false) := by simp
                simp only [hne_g, ↓reduceIte, true_and]; exact Or.inl ⟨e, false, rfl, Or.inl rfl⟩
              · rcases Finset.mem_insert.1 hq1 with rfl | hq2
                · refine Finset.mem_filter.2 ⟨hblk_sub (Finset.mem_insert_self _ _), ?_⟩
                  unfold c1Graph c1Inc c1Edge c1Zero; dsimp only
                  have hne_g : (Sum.inr (Sum.inr (e, false)) : CoreKey H) ≠ Sum.inr (Sum.inl e) := by simp
                  simp only [hne_g, ↓reduceIte, true_and]; exact Or.inl ⟨e, false, rfl, Or.inr rfl⟩
                · rcases Finset.mem_image.1 hq2 with ⟨t, _, rfl⟩
                  refine Finset.mem_filter.2 ⟨hblk_sub (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq2))), ?_⟩
                  exact ⟨rfl, Or.inr (Or.inl rfl)⟩
            rw [heq_f, card_c1Inc_cand H hk e false]
          · rcases Finset.mem_insert.1 h2 with rfl | h3
            · have heq_f : friends (c1Graph H k) C_wit (c1Inc H hk e true) =
                  insert (c1Vert H hk (edgeEnd e true)) (insert (c1Edge H hk e) (c1DummyCoal H k e)) := by
                apply Finset.Subset.antisymm (friends_c1Inc_subset H hk hdist_wit e true)
                intro q hq
                rcases Finset.mem_insert.1 hq with rfl | hq1
                · refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he2K), ?_⟩
                  unfold c1Graph c1Inc c1Vert c1Zero; dsimp only
                  have hne_g : (Sum.inr (Sum.inr (e, true)) : CoreKey H) ≠ Sum.inl (edgeEnd e true) := by simp
                  simp only [hne_g, ↓reduceIte, true_and]; exact Or.inl ⟨e, true, rfl, Or.inl rfl⟩
                · rcases Finset.mem_insert.1 hq1 with rfl | hq2
                  · refine Finset.mem_filter.2 ⟨hblk_sub (Finset.mem_insert_self _ _), ?_⟩
                    unfold c1Graph c1Inc c1Edge c1Zero; dsimp only
                    have hne_g : (Sum.inr (Sum.inr (e, true)) : CoreKey H) ≠ Sum.inr (Sum.inl e) := by simp
                    simp only [hne_g, ↓reduceIte, true_and]; exact Or.inl ⟨e, true, rfl, Or.inr rfl⟩
                  · rcases Finset.mem_image.1 hq2 with ⟨t, _, rfl⟩
                    refine Finset.mem_filter.2 ⟨hblk_sub (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq2))), ?_⟩
                    exact ⟨rfl, Or.inr (Or.inr rfl)⟩
              rw [heq_f, card_c1Inc_cand H hk e true]
            · rcases Finset.mem_image.1 h3 with ⟨t, _, rfl⟩
              have heq_f : friends (c1Graph H k) C_wit (Sum.inr (e, t)) =
                  (c1EdgeBlock H hk e).erase (Sum.inr (e, t)) := by
                apply Finset.Subset.antisymm (friends_c1Dummy_subset H hk C_wit e t)
                intro q hq
                rcases Finset.mem_erase.1 hq with ⟨hne_qt, hq_blk⟩
                refine Finset.mem_filter.2 ⟨hblk_sub hq_blk, ?_⟩
                unfold c1EdgeBlock at hq_blk
                rcases Finset.mem_insert.1 hq_blk with rfl | hq1
                · exact ⟨rfl, Or.inl rfl⟩
                · rcases Finset.mem_insert.1 hq1 with rfl | hq2
                  · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
                  · rcases Finset.mem_insert.1 hq2 with rfl | hq3
                    · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
                    · rcases Finset.mem_image.1 hq3 with ⟨t', _, rfl⟩
                      exact ⟨rfl, fun h => hne_qt (by rw [h])⟩
              have hm_blk : (Sum.inr (e, t) : C1Player H k) ∈ c1EdgeBlock H hk e :=
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem h3))
              rw [heq_f, Finset.card_erase_of_mem hm_blk, card_c1EdgeBlock H hk e]
    -- Every `p ∈ C_wit` therefore has `val = c1StdVal H k` and `util = c1Scale φ w * c1StdVal H k`!
    have hval_wit : ∀ p ∈ C_wit, val (c1Graph H k) C_wit p = c1StdVal H k := by
      intro p hp
      rw [val_eq_of_mem _ hp, hdeg_wit p hp, hC_card]
      unfold c1StdVal
      have hkp_ge_k : k ≤ c1Kp k := by unfold c1Kp; omega
      rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub hkp_ge_k, Nat.cast_one]
      ring
    have hutil_wit : ∀ p ∈ C_wit,
        util φ (c1Graph H k) (c1Weight H k) C_wit p =
          c1Scale φ (c1Weight H k) * c1StdVal H k := by
      intro p hp
      have hne_fp : (friends (c1Graph H k) C_wit p).Nonempty := by
        refine Finset.card_pos.1 ?_; rw [hdeg_wit p hp]; omega
      refine util_eq_c1Scale_of_const hφ _ _ hne_fp fun z hz => ?_
      rcases Finset.mem_insert.1 hz with rfl | hzf
      · exact hval_wit z hp
      · exact hval_wit z (Finset.mem_filter.1 hzf).1
    have hsc_pos : 0 < c1Scale φ (c1Weight H k) :=
      c1Scale_pos (pow_nonneg (Nat.cast_nonneg _) 4)
    have hgap := c1StdVal_gap H hk hne
    refine ⟨C_wit, ?_, ?_⟩
    · intro p hp
      rw [hutil_wit p hp]
      rcases p with ⟨g, r⟩ | ⟨e, t⟩
      · rw [util_c1CoreCoal_eq H hφ hk hodd]
      · rw [util_c1DummyCoal_eq H hφ hk]
        exact le_of_lt (mul_lt_mul_of_pos_left hgap.2.2 hsc_pos)
    · -- Pick a dummy player in `C_wit` (`EK` has size `k(k-1)/2 ≥ 10 ≥ 1`, `k - 3 ≥ 2`)
      have hEK_ne : EK.Nonempty := Finset.card_pos.1 (by
        rw [hEK_card]
        have h4 : 4 ≤ k - 1 := by omega
        have h20 : 20 ≤ k * (k - 1) := by nlinarith
        omega)
      rcases hEK_ne with ⟨e₀, he₀⟩
      let t₀ : Fin (k - 3) := ⟨0, by omega⟩
      let a₀ : C1Player H k := Sum.inr (e₀, t₀)
      have ha₀_in : a₀ ∈ C_wit :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e₀, he₀,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_univ t₀))))⟩)
      refine ⟨a₀, ha₀_in, ?_⟩
      rw [hutil_wit a₀ ha₀_in, util_c1DummyCoal_eq H hφ hk]
      exact mul_lt_mul_of_pos_left hgap.2.2 hsc_pos
  · -- `(⇐)` Given a weakly blocking coalition `C`, extract a `k`-clique via `obs_clique`!
    intro hnot_st
    simp only [IsStrictlyCoreStable, not_forall, not_not] at hnot_st
    rcases hnot_st with ⟨C, hwb⟩
    have hdist : IsDistinguished H C :=
      fun g r hm => c1_circulant_isolation H hφ hk hodd hne hwb g r hm
    -- Edge-block closure properties inside `C`:
    have hb_imp : ∀ (e : OrdEdge H) (s : Bool), c1Inc H hk e s ∈ C →
        c1Vert H hk (edgeEnd e s) ∈ C ∧ c1Edge H hk e ∈ C ∧ c1DummyCoal H k e ⊆ C := by
      intro e s hbC
      have hdeg := c1_core_zero_min_deg H hφ hk hodd hne hwb _ hbC
      have hsub := friends_c1Inc_subset H hk hdist e s
      have heq_f : friends (c1Graph H k) C (c1Inc H hk e s) =
          insert (c1Vert H hk (edgeEnd e s)) (insert (c1Edge H hk e) (c1DummyCoal H k e)) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [card_c1Inc_cand H hk e s]; exact hdeg)
      have hmem_C : ∀ q ∈ insert (c1Vert H hk (edgeEnd e s))
          (insert (c1Edge H hk e) (c1DummyCoal H k e)), q ∈ C := by
        intro q hq; rw [← heq_f] at hq; exact (Finset.mem_filter.1 hq).1
      exact ⟨hmem_C _ (Finset.mem_insert_self _ _),
             hmem_C _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
             fun z hz => hmem_C z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))⟩
    have he_imp : ∀ e : OrdEdge H, c1Edge H hk e ∈ C →
        c1Inc H hk e false ∈ C ∧ c1Inc H hk e true ∈ C ∧ c1DummyCoal H k e ⊆ C := by
      intro e heC
      have hdeg := c1_core_zero_min_deg H hφ hk hodd hne hwb _ heC
      have hsub := friends_c1Edge_subset H hk hdist e
      have heq_f : friends (c1Graph H k) C (c1Edge H hk e) =
          insert (c1Inc H hk e false) (insert (c1Inc H hk e true) (c1DummyCoal H k e)) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [card_c1Edge_cand H hk e]; exact hdeg)
      have hmem_C : ∀ q ∈ insert (c1Inc H hk e false)
          (insert (c1Inc H hk e true) (c1DummyCoal H k e)), q ∈ C := by
        intro q hq; rw [← heq_f] at hq; exact (Finset.mem_filter.1 hq).1
      exact ⟨hmem_C _ (Finset.mem_insert_self _ _),
             hmem_C _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
             fun z hz => hmem_C z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))⟩
    have hdum_imp_e : ∀ (e : OrdEdge H) (t : Fin (k - 3)), Sum.inr (e, t) ∈ C →
        c1Edge H hk e ∈ C := by
      intro e t htC
      rcases c1_dummy_has_core_neighbor H hφ hk hodd hne hwb e t htC with heC | hb0 | hb1
      · exact heC
      · exact (hb_imp e false hb0).2.1
      · exact (hb_imp e true hb1).2.1
    -- Define `V_sub` and `E_sub`
    let V_sub : Finset (Fin m) := Finset.univ.filter (fun v => c1Vert H hk v ∈ C)
    let E_sub : Finset (OrdEdge H) := Finset.univ.filter (fun e => c1Edge H hk e ∈ C)
    have hends : ∀ e ∈ E_sub, e.1.1 ∈ V_sub ∧ e.1.2 ∈ V_sub := by
      intro e he
      have heC := (Finset.mem_filter.1 he).2
      rcases he_imp e heC with ⟨hb0, hb1, _⟩
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hb_imp e false hb0).1⟩,
             Finset.mem_filter.2 ⟨Finset.mem_univ _, (hb_imp e true hb1).1⟩⟩
    -- Minimum degree `k - 1` of every `v ∈ V_sub` in `(V_sub, E_sub)`
    have hmindeg : ∀ v ∈ V_sub,
        k - 1 ≤ (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card := by
      intro v hv
      have hvC := (Finset.mem_filter.1 hv).2
      have hdeg : k - 1 ≤ (friends (c1Graph H k) C (c1Vert H hk v)).card :=
        c1_core_zero_min_deg H hφ hk hodd hne hwb _ hvC
      rw [friends_c1Vert_eq H hk hdist v,
        Finset.card_image_of_injective _ (fun a b h => by
          unfold c1Inc at h; injection h with hp'; injection (congrArg Prod.fst hp') with h'; injection h')] at hdeg
      have hcard_le : (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
          edgeEnd ps.1 ps.2 = v ∧ c1Inc H hk ps.1 ps.2 ∈ C)).card ≤
          (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card := by
        refine Finset.card_le_card_of_injOn (fun ps => ps.1) ?_ ?_
        · intro ⟨e, s⟩ hps
          rcases (Finset.mem_filter.1 hps).2 with ⟨hend, hbC⟩
          have he_E : e ∈ E_sub := Finset.mem_filter.2 ⟨Finset.mem_univ _, (hb_imp e s hbC).2.1⟩
          refine Finset.mem_filter.2 ⟨he_E, ?_⟩
          cases s <;> simp [edgeEnd] at hend <;> simp [hend]
        · intro ⟨e₁, s₁⟩ hps₁ ⟨e₂, s₂⟩ hps₂ (he_eq : e₁ = e₂)
          subst he_eq
          have h1 := (Finset.mem_filter.1 hps₁).2.1
          have h2 := (Finset.mem_filter.1 hps₂).2.1
          have hs_eq : s₁ = s₂ := by
            cases s₁ <;> cases s₂
            · rfl
            · simp [edgeEnd] at h1 h2; exact False.elim ((ne_of_lt e₁.2.1) (h1.trans h2.symm))
            · simp [edgeEnd] at h1 h2; exact False.elim ((ne_of_lt e₁.2.1) (h2.trans h1.symm))
            · rfl
          exact Prod.ext rfl hs_eq
      omega
    -- Nonemptiness of `E_sub` and `V_sub` from `hwb.2` (`∃ p₀ ∈ C`)
    have hE_ne : E_sub.Nonempty := by
      rcases hwb.2 with ⟨p₀, hp₀C, _⟩
      rcases p₀ with ⟨g, r⟩ | ⟨e, t⟩
      · have hr0 : r = c1Zero hk := Fin.ext (hdist g r hp₀C)
        subst hr0
        rcases g with v | (e | ⟨e, s⟩)
        · have hv_sub : v ∈ V_sub := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀C⟩
          have hdeg_v := hmindeg v hv_sub
          have hpos_v : 0 < (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card :=
            lt_of_lt_of_le (by omega : 0 < k - 1) hdeg_v
          rcases Finset.card_pos.1 hpos_v with ⟨e, he⟩
          exact ⟨e, (Finset.mem_filter.1 he).1⟩
        · exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀C⟩⟩
        · exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hb_imp e s hp₀C).2.1⟩⟩
      · exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdum_imp_e e t hp₀C⟩⟩
    rcases hE_ne with ⟨e₀, he₀_E⟩
    have hv₀_V : e₀.1.1 ∈ V_sub := (hends e₀ he₀_E).1
    -- Exact decomposition `C = V_sub.image (c1Vert H hk) ∪ E_sub.biUnion (c1EdgeBlock H hk)`!
    have hC_decomp : C = V_sub.image (c1Vert H hk) ∪ E_sub.biUnion (c1EdgeBlock H hk) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
      constructor
      · intro hpC
        rcases p with ⟨g, r⟩ | ⟨e, t⟩
        · have hr0 : r = c1Zero hk := Fin.ext (hdist g r hpC)
          subst hr0
          rcases g with v | (e | ⟨e, s⟩)
          · exact Or.inl ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpC⟩, rfl⟩
          · exact Or.inr ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpC⟩, Finset.mem_insert_self _ _⟩
          · have heE : e ∈ E_sub := Finset.mem_filter.2 ⟨Finset.mem_univ _, (hb_imp e s hpC).2.1⟩
            refine Or.inr ⟨e, heE, ?_⟩
            cases s
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have heE : e ∈ E_sub := Finset.mem_filter.2 ⟨Finset.mem_univ _, hdum_imp_e e t hpC⟩
          exact Or.inr ⟨e, heE, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t))))⟩
      · rintro (⟨v, hvV, rfl⟩ | ⟨e, heE, hpBlk⟩)
        · exact (Finset.mem_filter.1 hvV).2
        · have heC := (Finset.mem_filter.1 heE).2
          rcases he_imp e heC with ⟨hb0, hb1, hdum⟩
          unfold c1EdgeBlock at hpBlk
          rcases Finset.mem_insert.1 hpBlk with rfl | h1
          · exact heC
          · rcases Finset.mem_insert.1 h1 with rfl | h2
            · exact hb0
            · rcases Finset.mem_insert.1 h2 with rfl | h3
              · exact hb1
              · exact hdum h3
    -- Cardinality `C.card = V_sub.card + k * E_sub.card`
    have hC_card_eq : C.card = V_sub.card + k * E_sub.card := by
      have hdisj_VB : Disjoint (V_sub.image (c1Vert H hk)) (E_sub.biUnion (c1EdgeBlock H hk)) := by
        refine Finset.disjoint_left.2 fun p hpV hpB => ?_
        rcases Finset.mem_image.1 hpV with ⟨v, _, rfl⟩
        rcases Finset.mem_biUnion.1 hpB with ⟨e, _, hpE⟩
        unfold c1EdgeBlock at hpE
        rcases Finset.mem_insert.1 hpE with h | h1
        · unfold c1Vert c1Edge at h; injection h with hp; cases congrArg Prod.fst hp
        · rcases Finset.mem_insert.1 h1 with h | h2
          · unfold c1Vert c1Inc at h; injection h with hp; cases congrArg Prod.fst hp
          · rcases Finset.mem_insert.1 h2 with h | h3
            · unfold c1Vert c1Inc at h; injection h with hp; cases congrArg Prod.fst hp
            · rcases Finset.mem_image.1 h3 with ⟨_, _, h⟩; cases h
      have hE_disj : (E_sub : Set (OrdEdge H)).PairwiseDisjoint (c1EdgeBlock H hk) := by
        intro e₁ _ e₂ _ hne_e
        refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
        unfold c1EdgeBlock at hp1 hp2
        rcases Finset.mem_insert.1 hp1 with rfl | h1 <;>
          rcases Finset.mem_insert.1 hp2 with h2 | h2
        · unfold c1Edge at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with he; exact hne_e he
        · rcases Finset.mem_insert.1 h2 with h2 | h2
          · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
          · rcases Finset.mem_insert.1 h2 with h2 | h2
            · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
            · rcases Finset.mem_image.1 h2 with ⟨_, _, h2⟩; cases h2
        · rcases Finset.mem_insert.1 h1 with rfl | h1
          · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
          · rcases Finset.mem_insert.1 h1 with rfl | h1
            · unfold c1Edge c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; cases h'
            · rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩; cases h2
        · rcases Finset.mem_insert.1 h1 with rfl | h1 <;>
            rcases Finset.mem_insert.1 h2 with h2 | h2
          · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
          · rcases Finset.mem_insert.1 h2 with h2 | h2
            · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
            · rcases Finset.mem_image.1 h2 with ⟨_, _, h2⟩; cases h2
          · rcases Finset.mem_insert.1 h1 with rfl | h1
            · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
            · rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩; cases h2
          · rcases Finset.mem_insert.1 h1 with rfl | h1 <;>
              rcases Finset.mem_insert.1 h2 with h2 | h2
            · unfold c1Inc at h2; injection h2 with hp; injection (congrArg Prod.fst hp) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
            · rcases Finset.mem_image.1 h2 with ⟨_, _, h2⟩; cases h2
            · rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩; cases h2
            · rcases Finset.mem_image.1 h1 with ⟨t₁, _, rfl⟩
              rcases Finset.mem_image.1 h2 with ⟨t₂, _, h2⟩
              injection h2 with hp; exact hne_e (congrArg Prod.fst hp).symm
      conv_lhs => rw [hC_decomp]
      rw [Finset.card_union_of_disjoint hdisj_VB,
        Finset.card_image_of_injective _ (fun u v h => by
          unfold c1Vert at h; injection h with hp; injection (congrArg Prod.fst hp)),
        Finset.card_biUnion hE_disj,
        Finset.sum_congr rfl fun e _ => card_c1EdgeBlock H hk e,
        Finset.sum_const, smul_eq_mul, mul_comm]
    -- Upper bound `C.card ≤ c1Kp k` from edge player `c1Edge H hk e₀ ∈ C`!
    have hC_le_kp : C.card ≤ c1Kp k := by
      have he₀C : c1Edge H hk e₀ ∈ C := (Finset.mem_filter.1 he₀_E).2
      have hdeg_e₀ : ∀ z ∈ insert (c1Edge H hk e₀) (friends (c1Graph H k) C (c1Edge H hk e₀)),
          z ∈ C ∧ (friends (c1Graph H k) C z).card = k - 1 := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzf
        · refine ⟨he₀C, le_antisymm ?_ (c1_core_zero_min_deg H hφ hk hodd hne hwb _ he₀C)⟩
          exact (Finset.card_le_card (friends_c1Edge_subset H hk hdist e₀)).trans
            (le_of_eq (card_c1Edge_cand H hk e₀))
        · have hzC := (Finset.mem_filter.1 hzf).1
          have hz_cand := friends_c1Edge_subset H hk hdist e₀ hzf
          rcases Finset.mem_insert.1 hz_cand with rfl | hz1
          · refine ⟨hzC, le_antisymm ?_ (c1_core_zero_min_deg H hφ hk hodd hne hwb _ hzC)⟩
            exact (Finset.card_le_card (friends_c1Inc_subset H hk hdist e₀ false)).trans
              (le_of_eq (card_c1Inc_cand H hk e₀ false))
          · rcases Finset.mem_insert.1 hz1 with rfl | hz2
            · refine ⟨hzC, le_antisymm ?_ (c1_core_zero_min_deg H hφ hk hodd hne hwb _ hzC)⟩
              exact (Finset.card_le_card (friends_c1Inc_subset H hk hdist e₀ true)).trans
                (le_of_eq (card_c1Inc_cand H hk e₀ true))
            · rcases Finset.mem_image.1 hz2 with ⟨t, _, rfl⟩
              refine ⟨hzC, ?_⟩
              -- All of `c1EdgeBlock H hk e₀` is in `C`!
              rcases he_imp e₀ he₀C with ⟨hb0, hb1, hdum⟩
              have heq_ft : friends (c1Graph H k) C (Sum.inr (e₀, t)) =
                  (c1EdgeBlock H hk e₀).erase (Sum.inr (e₀, t)) := by
                apply Finset.Subset.antisymm (friends_c1Dummy_subset H hk C e₀ t)
                intro q hq
                rcases Finset.mem_erase.1 hq with ⟨hne_qt, hq_blk⟩
                unfold c1EdgeBlock at hq_blk
                rcases Finset.mem_insert.1 hq_blk with rfl | hq1
                · exact Finset.mem_filter.2 ⟨he₀C, rfl, Or.inl rfl⟩
                · rcases Finset.mem_insert.1 hq1 with rfl | hq2
                  · exact Finset.mem_filter.2 ⟨hb0, rfl, Or.inr (Or.inl rfl)⟩
                  · rcases Finset.mem_insert.1 hq2 with rfl | hq3
                    · exact Finset.mem_filter.2 ⟨hb1, rfl, Or.inr (Or.inr rfl)⟩
                    · rcases Finset.mem_image.1 hq3 with ⟨t', _, rfl⟩
                      exact Finset.mem_filter.2 ⟨hdum hq3, rfl, fun h => hne_qt (by rw [h])⟩
              have hm_blk : (Sum.inr (e₀, t) : C1Player H k) ∈ c1EdgeBlock H hk e₀ :=
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem hz2))
              rw [heq_ft, Finset.card_erase_of_mem hm_blk, card_c1EdgeBlock H hk e₀]
      let v_e₀ : ℚ := ((Fintype.card (C1Player H k) : ℚ) + 1) * ((k - 1 : ℕ) : ℚ) - ((C.card : ℚ) - 1)
      have hne_fe₀ : (friends (c1Graph H k) C (c1Edge H hk e₀)).Nonempty := by
        refine Finset.card_pos.1 ?_
        rw [(hdeg_e₀ _ (Finset.mem_insert_self _ _)).2]; omega
      have hu_e₀ : util φ (c1Graph H k) (c1Weight H k) C (c1Edge H hk e₀) =
          c1Scale φ (c1Weight H k) * v_e₀ := by
        refine util_eq_c1Scale_of_const hφ _ _ hne_fe₀ fun z hz => ?_
        rcases hdeg_e₀ z hz with ⟨hzC, hzd⟩
        rw [val_eq_of_mem _ hzC, hzd]
      have hu_ge := hwb.1 (c1Edge H hk e₀) he₀C
      rw [hu_e₀] at hu_ge
      unfold c1Edge at hu_ge
      rw [util_c1CoreCoal_eq H hφ hk hodd] at hu_ge
      have hsc_pos : 0 < c1Scale φ (c1Weight H k) :=
        c1Scale_pos (pow_nonneg (Nat.cast_nonneg _) 4)
      have hv_ge : c1StdVal H k ≤ v_e₀ := le_of_mul_le_mul_left hu_ge hsc_pos
      dsimp only [v_e₀] at hv_ge
      unfold c1StdVal at hv_ge
      have hkp_ge_k : k ≤ c1Kp k := by unfold c1Kp; omega
      rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub hkp_ge_k] at hv_ge
      push_cast at hv_ge
      have hCq_le : (C.card : ℚ) ≤ (c1Kp k : ℚ) := by linarith
      exact_mod_cast hCq_le
    exact obs_clique H (by omega) (by omega : 1 ≤ k) V_sub E_sub ⟨e₀.1.1, hv₀_V⟩
      hends hmindeg (by rw [← hC_card_eq]; unfold c1Kp at hC_le_kp; omega)

end Construction1Finish

/-! ## Section 4: Unified `(d, k')`-Dome Gadgets & Proposition 3.5 for `avgEQ` and `avgAL` -/

section DomeGadgets

/-- Start index of the base clique inside `Fin kp`: `2` for a pinched dome, `d + 1` for a normal dome. -/
def domeB0 (pinched : Bool) (d : ℕ) : ℕ :=
  if pinched then 2 else d + 1

/-- Ordered local adjacency `a < b` inside a `(d, kp)`-dome (normal when `pinched = false`,
pinched when `pinched = true`). -/
def domeOrderedAdj (pinched : Bool) (d a b : ℕ) : Prop :=
  let b0 := domeB0 pinched d
  (a = 0 ∧ 1 ≤ b ∧ b < b0) ∨
  (1 ≤ a ∧ a < b0 ∧ b0 ≤ b ∧ b < b0 + d ∧ (pinched = true ∨ b = a + d)) ∨
  (b0 ≤ a ∧ a < b)

instance decidable_domeOrderedAdj (pinched : Bool) (d a b : ℕ) :
    Decidable (domeOrderedAdj pinched d a b) := by
  unfold domeOrderedAdj; infer_instance

/-- Symmetric irreflexive local adjacency on `Fin kp` for a `(d, kp)`-dome. -/
def domeLocalAdj (pinched : Bool) (kp d : ℕ) (r s : Fin kp) : Prop :=
  (r.val < s.val ∧ domeOrderedAdj pinched d r.val s.val) ∨
  (s.val < r.val ∧ domeOrderedAdj pinched d s.val r.val)

instance decidable_domeLocalAdj (pinched : Bool) (kp d : ℕ) :
    DecidableRel (domeLocalAdj pinched kp d) := by
  intro r s; unfold domeLocalAdj; infer_instance

lemma domeLocalAdj_symm {pinched : Bool} {kp d : ℕ} {r s : Fin kp}
    (h : domeLocalAdj pinched kp d r s) : domeLocalAdj pinched kp d s r :=
  h.symm

lemma domeLocalAdj_irrefl {pinched : Bool} {kp d : ℕ} (r : Fin kp) :
    ¬ domeLocalAdj pinched kp d r r := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact Nat.lt_irrefl _ h

/-- Unique mid-player partner index `midIdx pinched r < b0` of a fringe index
`b0 ≤ r < b0 + d` (`1` if `pinched = true`, `r - d` if `pinched = false`). -/
def fringeMid (pinched : Bool) (d r : ℕ) : ℕ :=
  if pinched then 1 else r - d

lemma domeB0_ge2 (pinched : Bool) {d : ℕ} (hd : 1 ≤ d) : 2 ≤ domeB0 pinched d := by
  cases pinched
  · change 2 ≤ d + 1; omega
  · exact le_rfl

lemma domeLocalAdj_nonfringe_iff {pinched : Bool} {kp d : ℕ}
    (hd : 1 ≤ d) (_hkp : domeB0 pinched d + 2 * d + 3 ≤ kp)
    {r s : Fin kp} (hr : domeB0 pinched d + d ≤ r.val) :
    domeLocalAdj pinched kp d r s ↔ domeB0 pinched d ≤ s.val ∧ s ≠ r := by
  have hb0_ge2 := domeB0_ge2 pinched hd
  constructor
  · rintro (⟨hlt, hord⟩ | ⟨hgt, hord⟩)
    · refine ⟨by omega, fun h => Nat.ne_of_gt hlt (congrArg Fin.val h)⟩
    · unfold domeOrderedAdj at hord
      rcases hord with ⟨_, _, h2⟩ | ⟨_, _, _, h4, _⟩ | ⟨hs_b0, _⟩
      · change r.val < domeB0 pinched d at h2; omega
      · change r.val < domeB0 pinched d + d at h4; omega
      · exact ⟨hs_b0, fun h => Nat.ne_of_lt hgt (congrArg Fin.val h)⟩
  · rintro ⟨hs_b0, hne⟩
    have hval_ne : s.val ≠ r.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hgt | hlt
    · exact Or.inr ⟨hgt, Or.inr (Or.inr ⟨hs_b0, hgt⟩)⟩
    · exact Or.inl ⟨hlt, Or.inr (Or.inr ⟨by omega, hlt⟩)⟩

lemma domeLocalAdj_fringe_iff {pinched : Bool} {kp d : ℕ}
    (hd : 1 ≤ d) (hkp : domeB0 pinched d + 2 * d + 3 ≤ kp)
    {r s : Fin kp} (hr_lo : domeB0 pinched d ≤ r.val) (hr_hi : r.val < domeB0 pinched d + d) :
    domeLocalAdj pinched kp d r s ↔
      s.val = fringeMid pinched d r.val ∨ (domeB0 pinched d ≤ s.val ∧ s ≠ r) := by
  have hb0_ge2 := domeB0_ge2 pinched hd
  constructor
  · rintro (⟨hlt, hord⟩ | ⟨hgt, hord⟩)
    · exact Or.inr ⟨by omega, fun h => Nat.ne_of_gt hlt (congrArg Fin.val h)⟩
    · unfold domeOrderedAdj at hord
      rcases hord with ⟨_, _, h2⟩ | ⟨ha1, hab0, _, _, hmatch⟩ | ⟨hs_b0, _⟩
      · change r.val < domeB0 pinched d at h2; omega
      · left
        cases pinched
        · dsimp [domeB0, fringeMid] at hr_lo hr_hi hab0 hmatch ⊢
          rcases hmatch with hfalse | heq
          · cases hfalse
          · omega
        · dsimp [domeB0, fringeMid] at hr_lo hr_hi hab0 ⊢
          omega
      · exact Or.inr ⟨hs_b0, fun h => Nat.ne_of_lt hgt (congrArg Fin.val h)⟩
  · rintro (hmid | ⟨hs_b0, hne⟩)
    · right
      cases pinched
      · unfold domeOrderedAdj
        dsimp [domeB0, fringeMid] at hkp hr_lo hr_hi hmid ⊢
        refine ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, hr_lo, hr_hi, Or.inr (by omega)⟩)⟩
      · unfold domeOrderedAdj
        dsimp [domeB0, fringeMid] at hkp hr_lo hr_hi hmid ⊢
        refine ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, hr_lo, hr_hi, Or.inl rfl⟩)⟩
    · have hval_ne : s.val ≠ r.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hgt | hlt
      · exact Or.inr ⟨hgt, Or.inr (Or.inr ⟨hs_b0, hgt⟩)⟩
      · exact Or.inl ⟨hlt, Or.inr (Or.inr ⟨hr_lo, hlt⟩)⟩

lemma domeLocalAdj_mid_iff {pinched : Bool} {kp d : ℕ}
    (_hd : 1 ≤ d) (_hkp : domeB0 pinched d + 2 * d + 3 ≤ kp)
    {r s : Fin kp} (hr_lo : 1 ≤ r.val) (hr_hi : r.val < domeB0 pinched d) :
    domeLocalAdj pinched kp d r s ↔
      s.val = 0 ∨ (domeB0 pinched d ≤ s.val ∧ s.val < domeB0 pinched d + d ∧
        (pinched = true ∨ s.val = r.val + d)) := by
  constructor
  · rintro (⟨hlt, hord⟩ | ⟨hgt, hord⟩)
    · unfold domeOrderedAdj at hord
      rcases hord with ⟨h0, _⟩ | ⟨_, _, hs_lo, hs_hi, hm⟩ | ⟨hb0_le, _⟩
      · omega
      · exact Or.inr ⟨hs_lo, hs_hi, hm⟩
      · change domeB0 pinched d ≤ r.val at hb0_le; omega
    · unfold domeOrderedAdj at hord
      rcases hord with ⟨hs0, _⟩ | ⟨_, _, hb0_le, _⟩ | ⟨hb0_le, _⟩
      · exact Or.inl hs0
      · change domeB0 pinched d ≤ r.val at hb0_le; omega
      · change domeB0 pinched d ≤ s.val at hb0_le; omega
  · rintro (hs0 | ⟨hs_lo, hs_hi, hm⟩)
    · exact Or.inr ⟨by omega, Or.inl ⟨hs0, hr_lo, hr_hi⟩⟩
    · exact Or.inl ⟨by omega, Or.inr (Or.inl ⟨hr_lo, hr_hi, hs_lo, hs_hi, hm⟩)⟩

lemma domeLocalAdj_top_iff {pinched : Bool} {kp d : ℕ}
    (hd : 1 ≤ d) (_hkp : domeB0 pinched d + 2 * d + 3 ≤ kp)
    {r s : Fin kp} (hr0 : r.val = 0) :
    domeLocalAdj pinched kp d r s ↔ 1 ≤ s.val ∧ s.val < domeB0 pinched d := by
  constructor
  · rintro (⟨hlt, hord⟩ | ⟨hgt, _⟩)
    · unfold domeOrderedAdj at hord
      rcases hord with ⟨_, h1, h2⟩ | ⟨ha1, _⟩ | ⟨hb0_le, _⟩
      · exact ⟨h1, h2⟩
      · omega
      · have := domeB0_ge2 pinched hd
        omega
    · omega
  · rintro ⟨hs1, hs_hi⟩
    exact Or.inl ⟨by omega, Or.inl ⟨hr0, hs1, hs_hi⟩⟩

end DomeGadgets

section DomeFramework

/-- Target gadget size `k' = k + 3 * (k * (k - 1) / 2)` for Constructions 2 (`avgEQ`) and 3 (`avgAL`).
Dropping the `+1` slack of ordinary blocking makes a `k`-clique coalition have exact size `k'`. -/
def domeKp (k : ℕ) : ℕ := k + 3 * (k * (k - 1) / 2)

lemma domeKp_ge {k : ℕ} (hk : 4 ≤ k) : 22 ≤ domeKp k := by
  unfold domeKp
  have h3 : 3 ≤ k - 1 := by omega
  have h12 : 12 ≤ k * (k - 1) := by nlinarith
  have h6 : 6 ≤ k * (k - 1) / 2 := by omega
  omega

/-- Player set `N` of Constructions 2 and 3: one `(d_g, k')`-dome gadget per `g : CoreKey H`. -/
abbrev DomePlayer {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :=
  CoreKey H × Fin (domeKp k)

instance instDecidableEqDomePlayer {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :
    DecidableEq (DomePlayer H k) :=
  inferInstanceAs (DecidableEq (CoreKey H × Fin (domeKp k)))

/-- Parameterized friendship graph on `DomePlayer H k`:
- Inside gadget `g`, local edges are `domeLocalAdj pinched (domeKp k) (dOf g)`.
- Between distinct gadgets `g₁ ≠ g₂`, external edges connect top players `(g₁, 0)` and `(g₂, 0)`
  according to symmetric predicate `extAdj`. -/
def domeGraph {m : ℕ} (H : SimpleGraph (Fin m))
    (pinched : Bool) (dOf : CoreKey H → ℕ)
    (extAdj : CoreKey H → CoreKey H → Prop) [DecidableRel extAdj]
    (extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁)
    (k : ℕ) : SimpleGraph (DomePlayer H k) where
  Adj p q :=
    if p.1 = q.1 then domeLocalAdj pinched (domeKp k) (dOf p.1) p.2 q.2
    else p.2.val = 0 ∧ q.2.val = 0 ∧ extAdj p.1 q.1
  symm := ⟨fun p q h => by
    by_cases hgg : p.1 = q.1
    · simp only [hgg, ↓reduceIte] at h
      rw [← hgg] at h ⊢
      simp only [↓reduceIte]
      exact domeLocalAdj_symm h
    · have hgg' : q.1 ≠ p.1 := Ne.symm hgg
      simp only [hgg, hgg', ↓reduceIte] at h ⊢
      exact ⟨h.2.1, h.1, extSymm h.2.2⟩⟩
  loopless := ⟨fun p h => by
    simp only [↓reduceIte] at h
    exact domeLocalAdj_irrefl p.2 h⟩

instance decidableAdj_domeGraph {m : ℕ} (H : SimpleGraph (Fin m))
    (pinched : Bool) (dOf : CoreKey H → ℕ)
    (extAdj : CoreKey H → CoreKey H → Prop) [DecidableRel extAdj]
    (extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁)
    (k : ℕ) : DecidableRel (domeGraph H pinched dOf extAdj extSymm k).Adj := by
  intro p q
  unfold domeGraph; dsimp only; infer_instance

/-- Home coalition `P_g = {(g, r) | r : Fin (domeKp k)}` in Constructions 2 and 3. -/
def domeHome {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) (g : CoreKey H) :
    Finset (DomePlayer H k) :=
  Finset.univ.image (fun r : Fin (domeKp k) => (g, r))

lemma card_domeHome {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) (g : CoreKey H) :
    (domeHome H k g).card = domeKp k := by
  unfold domeHome
  rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => congrArg Prod.snd h),
    Finset.card_univ, Fintype.card_fin]

lemma mem_domeHome_iff {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ)
    (g : CoreKey H) (p : DomePlayer H k) :
    p ∈ domeHome H k g ↔ p.1 = g := by
  rcases p with ⟨g', r⟩
  simp only [domeHome, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩; exact (congrArg Prod.fst hs).symm
  · intro h; subst h; exact ⟨r, rfl⟩

/-- Coalition structure `Γ` of Constructions 2 and 3. -/
def domeStruct {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :
    CoalitionStructure (DomePlayer H k) where
  home p := domeHome H k p.1
  mem_home p := (mem_domeHome_iff H k p.1 p).2 rfl
  home_eq_iff p q := by
    rw [mem_domeHome_iff]
    constructor
    · intro h; rw [h]
    · intro h
      have hq : q ∈ domeHome H k q.1 := (mem_domeHome_iff H k q.1 q).2 rfl
      rw [h] at hq
      exact (mem_domeHome_iff H k p.1 q).1 hq

/-- Canonical altruism weight `w = n^4` on `DomePlayer H k`. -/
def domeWeight {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) : ℚ :=
  (Fintype.card (DomePlayer H k) : ℚ) ^ 4

lemma domeWeight_eq_pow4 {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) :
    domeWeight H k = (Fintype.card (DomePlayer H k) : ℚ) ^ 4 := rfl

lemma card_domePlayer_eq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ) :
    Fintype.card (DomePlayer H k) = (m + 3 * Fintype.card (OrdEdge H)) * domeKp k := by
  have h : Fintype.card (DomePlayer H k) =
      (m + (Fintype.card (OrdEdge H) + Fintype.card (OrdEdge H) * 2)) * domeKp k := by
    simp [DomePlayer, CoreKey, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
  have h1 : m + (Fintype.card (OrdEdge H) + Fintype.card (OrdEdge H) * 2) =
      m + 3 * Fintype.card (OrdEdge H) := by omega
  rw [h, h1]

/-- Exact average-valuation identity over any nonempty subset `T ⊆ S`:
`(∑ c ∈ T, val G S c) / |T| = (n + 1) * ((∑ c ∈ T, |F_c ∩ S|) / |T|) - (|S| - 1)`. -/
lemma avg_val_eq_of_subset {N : Type*} [Fintype N] [DecidableEq N]
    (G : SimpleGraph N) [DecidableRel G.Adj] {S T : Finset N}
    (hTS : T ⊆ S) (hT : T.Nonempty) :
    (∑ c ∈ T, val G S c) / (T.card : ℚ) =
      ((Fintype.card N : ℚ) + 1) * ((∑ c ∈ T, ((friends G S c).card : ℚ)) / (T.card : ℚ)) -
        ((S.card : ℚ) - 1) := by
  have hcard_ne : (T.card : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.2 hT))
  have hsum : ∑ c ∈ T, val G S c =
      ((Fintype.card N : ℚ) + 1) * (∑ c ∈ T, ((friends G S c).card : ℚ)) -
        (T.card : ℚ) * ((S.card : ℚ) - 1) := by
    calc ∑ c ∈ T, val G S c
        = ∑ c ∈ T, (((Fintype.card N : ℚ) + 1) * ((friends G S c).card : ℚ) - ((S.card : ℚ) - 1)) :=
            Finset.sum_congr rfl fun c hc => val_eq_of_mem G (hTS hc)
      _ = (∑ c ∈ T, ((Fintype.card N : ℚ) + 1) * ((friends G S c).card : ℚ)) -
            (∑ _c ∈ T, ((S.card : ℚ) - 1)) := Finset.sum_sub_distrib _ _
      _ = ((Fintype.card N : ℚ) + 1) * (∑ c ∈ T, ((friends G S c).card : ℚ)) -
            (T.card : ℚ) * ((S.card : ℚ) - 1) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hcard_ne]

/-- Pure-`ℚ` inequality: when `2 * kp^2 ≤ n`, `kp ≥ 7`, `1 ≤ cardC`, and average friend degree drops
by at least `1 / kp` (`avgC ≤ avgP - 1 / kp`), average valuation drops by at least `kp ≥ 7`, which
strictly decreases BOTH `avgEQ` and `avgAL` (`w = n^4`) utilities! -/
private lemma avgEQ_lt_of_avgDeg_drop {n kp cardC avgC avgP : ℚ}
    (hkp : 7 ≤ kp) (hn : 2 * kp ^ 2 ≤ n) (hC : 1 ≤ cardC)
    (hdrop : avgC + 1 / kp ≤ avgP) :
    (n + 1) * avgC - (cardC - 1) < (n + 1) * avgP - (kp - 1) := by
  have hkp_pos : 0 < kp := by linarith
  have hn_pos : 0 < n + 1 := by nlinarith
  have h1 : (n + 1) * (1 / kp) ≤ (n + 1) * (avgP - avgC) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hn_pos)
  have h2 : 2 * kp ≤ (n + 1) * (1 / kp) := by
    rw [mul_one_div, le_div_iff₀ hkp_pos]
    nlinarith
  linarith

private lemma avgAL_lt_of_avgDeg_drop {n w kp cardC avgC avgP vC vP : ℚ}
    (hw : w = n ^ 4) (hkp : 7 ≤ kp) (hn : 2 * kp ^ 2 ≤ n) (hC : 1 ≤ cardC)
    (hvC : vC ≤ n ^ 2) (hvP : -(kp - 1) ≤ vP)
    (hdrop : avgC + 1 / kp ≤ avgP) :
    vC + w * ((n + 1) * avgC - (cardC - 1)) < vP + w * ((n + 1) * avgP - (kp - 1)) := by
  subst hw
  have hkp_pos : 0 < kp := by linarith
  have hn_ge98 : 98 ≤ n := by nlinarith
  have h1 : (n + 1) * (1 / kp) ≤ (n + 1) * (avgP - avgC) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 2 * kp ≤ (n + 1) * (1 / kp) := by
    rw [mul_one_div, le_div_iff₀ hkp_pos]
    nlinarith
  have havg_gap : 1 ≤ ((n + 1) * avgP - (kp - 1)) - ((n + 1) * avgC - (cardC - 1)) := by linarith
  have hn2_ge : 98 ≤ n ^ 2 := by nlinarith
  have hn4 : 98 * n ^ 2 ≤ n ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hn2_ge (sq_nonneg n)
  have hpow4 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
  have hw_gap : n ^ 4 ≤ n ^ 4 * (((n + 1) * avgP - (kp - 1)) - ((n + 1) * avgC - (cardC - 1))) :=
    le_mul_of_one_le_right (by positivity) havg_gap
  have hkp_le_n : kp ≤ n := by nlinarith
  nlinarith

/-- Any internal gadget player `(g, r)` with `1 ≤ r.val` has NO external neighbors in `domeGraph`,
so its friends in any coalition `S` lie strictly inside gadget `g`. -/
lemma friends_dome_internal {m : ℕ} (H : SimpleGraph (Fin m))
    (pinched : Bool) (dOf : CoreKey H → ℕ)
    (extAdj : CoreKey H → CoreKey H → Prop) [DecidableRel extAdj]
    (extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁)
    {k : ℕ} (S : Finset (DomePlayer H k)) (g : CoreKey H)
    {r : Fin (domeKp k)} (hr : 1 ≤ r.val) :
    friends (domeGraph H pinched dOf extAdj extSymm k) S (g, r) =
      (Finset.univ.filter (fun s : Fin (domeKp k) =>
        domeLocalAdj pinched (domeKp k) (dOf g) r s ∧ (g, s) ∈ S)).image (fun s => (g, s)) := by
  ext ⟨g', s⟩
  simp only [friends, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hS, hadj⟩
    unfold domeGraph at hadj; dsimp only at hadj
    by_cases hgg : g = g'
    · subst hgg
      simp only [↓reduceIte] at hadj
      exact ⟨s, ⟨hadj, hS⟩, rfl⟩
    · simp only [hgg, ↓reduceIte] at hadj
      omega
  · rintro ⟨s', ⟨hl, hS⟩, heq⟩
    injection heq with hg' hs'
    subst hg'; subst hs'
    refine ⟨hS, ?_⟩
    unfold domeGraph; dsimp only; simp [hl]

/-- Base-index subset `{s : Fin kp | b0 ≤ s.val}` and fringe subset `{s : Fin kp | b0 ≤ s.val < b0 + d}`. -/
def baseIdxSet (pinched : Bool) (kp d : ℕ) : Finset (Fin kp) :=
  Finset.univ.filter (fun s : Fin kp => domeB0 pinched d ≤ s.val)

def fringeIdxSet (pinched : Bool) (kp d : ℕ) : Finset (Fin kp) :=
  Finset.univ.filter (fun s : Fin kp => domeB0 pinched d ≤ s.val ∧ s.val < domeB0 pinched d + d)

lemma card_baseIdxSet {pinched : Bool} {kp d : ℕ} (_hkp : domeB0 pinched d ≤ kp) :
    (baseIdxSet pinched kp d).card = kp - domeB0 pinched d := by
  have hbij : (baseIdxSet pinched kp d).card = (Finset.Ico (domeB0 pinched d) kp).card := by
    refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hs).2, s.isLt⟩
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro a ha
      rcases Finset.mem_Ico.1 ha with ⟨hlo, hhi⟩
      exact ⟨⟨a, hhi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

lemma card_fringeIdxSet {pinched : Bool} {kp d : ℕ} (hkp : domeB0 pinched d + d ≤ kp) :
    (fringeIdxSet pinched kp d).card = d := by
  have hbij : (fringeIdxSet pinched kp d).card =
      (Finset.Ico (domeB0 pinched d) (domeB0 pinched d + d)).card := by
    refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
    · intro s hs
      rcases (Finset.mem_filter.1 hs).2 with ⟨hlo, hhi⟩
      exact Finset.mem_Ico.2 ⟨hlo, hhi⟩
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro a ha
      rcases Finset.mem_Ico.1 ha with ⟨hlo, hhi⟩
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo, hhi⟩, rfl⟩
  rw [hbij, Nat.card_Ico]; omega

lemma fringeMid_bounds {pinched : Bool} {kp d : ℕ}
    (hd : 1 ≤ d) (hkp : domeB0 pinched d + 2 * d + 3 ≤ kp)
    {s : Fin kp} (hlo : domeB0 pinched d ≤ s.val) (hhi : s.val < domeB0 pinched d + d) :
    1 ≤ fringeMid pinched d s.val ∧ fringeMid pinched d s.val < domeB0 pinched d ∧
    fringeMid pinched d s.val < kp := by
  cases pinched <;> dsimp [domeB0, fringeMid] at hkp hlo hhi ⊢ <;> omega

/-- Total (non-dependent) partner index in `Fin kp` for a fringe index `s`. -/
def fringePartnerIdx (pinched : Bool) (kp d : ℕ) (s : Fin kp) : Fin kp :=
  if h : fringeMid pinched d s.val < kp then ⟨fringeMid pinched d s.val, h⟩ else s

lemma fringePartnerIdx_val {pinched : Bool} {kp d : ℕ}
    (hd : 1 ≤ d) (hkp : domeB0 pinched d + 2 * d + 3 ≤ kp)
    {s : Fin kp} (hlo : domeB0 pinched d ≤ s.val) (hhi : s.val < domeB0 pinched d + d) :
    (fringePartnerIdx pinched kp d s).val = fringeMid pinched d s.val := by
  unfold fringePartnerIdx
  have hlt := (fringeMid_bounds hd hkp hlo hhi).2.2
  simp only [hlt, ↓reduceDIte]

/-- Exact degree in `S` of any base player `(g, s)` (`b0 ≤ s.val`) with `(g, s) ∈ S`:
Let `SB := {t ∈ baseIdxSet | (g, t) ∈ S}`.
`(friends G S (g, s)).card = (SB.card - 1) + (if s ∈ fringeIdxSet ∧ (g, fringePartnerIdx s) ∈ S then 1 else 0)`. -/
lemma dome_base_player_deg {m : ℕ} (H : SimpleGraph (Fin m))
    (pinched : Bool) (dOf : CoreKey H → ℕ)
    (extAdj : CoreKey H → CoreKey H → Prop) [DecidableRel extAdj]
    (extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁)
    {k : ℕ} (S : Finset (DomePlayer H k)) (g : CoreKey H)
    (hd : 1 ≤ dOf g) (hkp : domeB0 pinched (dOf g) + 2 * dOf g + 3 ≤ domeKp k)
    {s : Fin (domeKp k)} (hs_b0 : domeB0 pinched (dOf g) ≤ s.val) (hs_S : (g, s) ∈ S) :
    (friends (domeGraph H pinched dOf extAdj extSymm k) S (g, s)).card =
      (((baseIdxSet pinched (domeKp k) (dOf g)).filter (fun t => (g, t) ∈ S)).card - 1) +
        (if s ∈ fringeIdxSet pinched (domeKp k) (dOf g) ∧
            (g, fringePartnerIdx pinched (domeKp k) (dOf g) s) ∈ S then 1 else 0) := by
  have hb0_ge2 := domeB0_ge2 pinched hd
  have hs_ge1 : 1 ≤ s.val := by omega
  rw [friends_dome_internal H pinched dOf extAdj extSymm S g hs_ge1,
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  let SB := (baseIdxSet pinched (domeKp k) (dOf g)).filter (fun t => (g, t) ∈ S)
  have hs_SB : s ∈ SB := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_b0⟩, hs_S⟩
  by_cases hfr : s.val < domeB0 pinched (dOf g) + dOf g
  · have hs_fr : s ∈ fringeIdxSet pinched (domeKp k) (dOf g) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_b0, hfr⟩
    let mIdx := fringePartnerIdx pinched (domeKp k) (dOf g) s
    have hm_val : mIdx.val = fringeMid pinched (dOf g) s.val :=
      fringePartnerIdx_val hd hkp hs_b0 hfr
    have hm_lt_b0 : mIdx.val < domeB0 pinched (dOf g) := by
      rw [hm_val]; exact (fringeMid_bounds hd hkp hs_b0 hfr).2.1
    have hm_not_SB : mIdx ∉ SB.erase s := by
      intro hm
      have hb := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hm)).1).2
      omega
    by_cases hmS : (g, mIdx) ∈ S
    · simp only [hs_fr, hmS, mIdx, and_self, ↓reduceIte]
      have heq : Finset.univ.filter (fun t : Fin (domeKp k) =>
          domeLocalAdj pinched (domeKp k) (dOf g) s t ∧ (g, t) ∈ S) = insert mIdx (SB.erase s) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, SB, baseIdxSet, domeLocalAdj_fringe_iff hd hkp hs_b0 hfr]
        constructor
        · rintro ⟨ht_mid | ⟨ht_b0, hne⟩, htS⟩
          · exact Or.inl (Fin.ext (ht_mid.trans hm_val.symm))
          · exact Or.inr ⟨hne, ht_b0, htS⟩
        · rintro (rfl | ⟨hne, ht_b0, htS⟩)
          · exact ⟨Or.inl hm_val, hmS⟩
          · exact ⟨Or.inr ⟨ht_b0, hne⟩, htS⟩
      rw [heq, Finset.card_insert_of_notMem hm_not_SB, Finset.card_erase_of_mem hs_SB, add_comm]
    · simp only [hs_fr, hmS, mIdx, and_false, ↓reduceIte, add_zero]
      have heq : Finset.univ.filter (fun t : Fin (domeKp k) =>
          domeLocalAdj pinched (domeKp k) (dOf g) s t ∧ (g, t) ∈ S) = SB.erase s := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          SB, baseIdxSet, domeLocalAdj_fringe_iff hd hkp hs_b0 hfr]
        constructor
        · rintro ⟨ht_mid | ⟨ht_b0, hne⟩, htS⟩
          · have htm : t = mIdx := Fin.ext (ht_mid.trans hm_val.symm)
            subst htm; exact False.elim (hmS htS)
          · exact ⟨hne, ht_b0, htS⟩
        · rintro ⟨hne, ht_b0, htS⟩
          exact ⟨Or.inr ⟨ht_b0, hne⟩, htS⟩
      rw [heq, Finset.card_erase_of_mem hs_SB]
  · have hs_not_fr : s ∉ fringeIdxSet pinched (domeKp k) (dOf g) :=
      fun hm => hfr (Finset.mem_filter.1 hm).2.2
    simp only [hs_not_fr, false_and, ↓reduceIte, add_zero]
    have hs_nf : domeB0 pinched (dOf g) + dOf g ≤ s.val := by omega
    have heq : Finset.univ.filter (fun t : Fin (domeKp k) =>
        domeLocalAdj pinched (domeKp k) (dOf g) s t ∧ (g, t) ∈ S) = SB.erase s := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        SB, baseIdxSet, domeLocalAdj_nonfringe_iff hd hkp hs_nf]
      exact ⟨fun ⟨⟨hb, hne⟩, htS⟩ => ⟨hne, hb, htS⟩, fun ⟨hne, hb, htS⟩ => ⟨⟨hb, hne⟩, htS⟩⟩
    rw [heq, Finset.card_erase_of_mem hs_SB]

/-- Pure-`ℚ` rational degree-drop lemma covering BOTH `avgEQ` (`M_P = kpp, M_C = mB`) and
`avgAL` (`M_P = kpp - 1, M_C = mB - 1`) in Sublemma 4b.1 whenever `mB < kpp ∨ dC < d`:
`((mB - 1) + dC / M_C) + 1 / kp ≤ (kpp - 1) + d / M_P`! -/
private lemma base_avgDeg_drop_ineq {kp kpp mB d dC M_P M_C : ℕ}
    (hd : 1 ≤ d) (hkpp : 2 * d + 3 ≤ kpp) (hkp_ge : kpp ≤ kp)
    (hmB_pos : 1 ≤ mB) (hmB_le : mB ≤ kpp)
    (hdC_d : dC ≤ d) (hdC_mB : dC ≤ mB - 1)
    (hM_rel : (M_P = kpp ∧ M_C = mB) ∨ (2 ≤ mB ∧ M_P = kpp - 1 ∧ M_C = mB - 1))
    (hstrict : mB < kpp ∨ dC < d) :
    (((mB - 1 : ℕ) : ℚ) + (dC : ℚ) / (M_C : ℚ)) + 1 / (kp : ℚ) ≤
      ((kpp - 1 : ℕ) : ℚ) + (d : ℚ) / (M_P : ℚ) := by
  have hMC_pos_nat : 1 ≤ M_C := by rcases hM_rel with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  have hMP_pos_nat : 1 ≤ M_P := by rcases hM_rel with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  have hMC_pos : (0 : ℚ) < (M_C : ℚ) := by exact_mod_cast hMC_pos_nat
  have hMP_pos : (0 : ℚ) < (M_P : ℚ) := by exact_mod_cast hMP_pos_nat
  have hkp_pos : (0 : ℚ) < (kp : ℚ) := by exact_mod_cast (show 1 ≤ kp by omega)
  have hMP_le_kp : (M_P : ℚ) ≤ (kp : ℚ) := by
    exact_mod_cast (show M_P ≤ kp by rcases hM_rel with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega)
  by_cases hmB_eq : mB = kpp
  · -- `mB = kpp`, so `M_C = M_P` and `dC + 1 ≤ d`!
    have hdC_lt : dC + 1 ≤ d := by omega
    have hMC_eq_MP : M_C = M_P := by
      rcases hM_rel with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega
    rw [hmB_eq, hMC_eq_MP]
    have h1 : 1 / (kp : ℚ) ≤ 1 / (M_P : ℚ) := one_div_le_one_div_of_le hMP_pos hMP_le_kp
    have h2 : ((dC : ℚ) + 1) / (M_P : ℚ) ≤ (d : ℚ) / (M_P : ℚ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hMP_pos)
      exact_mod_cast hdC_lt
    rw [add_div] at h2
    linarith
  · -- `mB ≤ kpp - 1`!
    have hmB_lt : mB + 1 ≤ kpp := by omega
    have hm1_le : ((mB - 1 : ℕ) : ℚ) + 1 ≤ ((kpp - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show (mB - 1) + 1 ≤ kpp - 1 by omega)
    have hd_div_nonneg : 0 ≤ (d : ℚ) / (M_P : ℚ) := by positivity
    rcases hM_rel with ⟨hMP, hMC⟩ | ⟨hmB2, hMP, hMC⟩
    · -- `avgEQ`: `M_C = mB ≤ kp`, `dC ≤ mB - 1`!
      rw [hMP, hMC]
      have hmB_pos_q : (0 : ℚ) < (mB : ℚ) := by exact_mod_cast hmB_pos
      have hd_nn : (0 : ℚ) ≤ (d : ℚ) / (kpp : ℚ) := by positivity
      have hmB_le_kp : (mB : ℚ) ≤ (kp : ℚ) := by exact_mod_cast (show mB ≤ kp by omega)
      have h1 : 1 / (kp : ℚ) ≤ 1 / (mB : ℚ) := one_div_le_one_div_of_le hmB_pos_q hmB_le_kp
      have h2 : ((dC : ℚ) + 1) / (mB : ℚ) ≤ 1 := by
        rw [div_le_one hmB_pos_q]
        exact_mod_cast (show dC + 1 ≤ mB by omega)
      rw [add_div] at h2
      linarith
    · -- `avgAL`: `M_C = mB - 1 ≥ 1`!
      rw [hMP, hMC]
      have hm1_pos_q : (0 : ℚ) < ((mB - 1 : ℕ) : ℚ) := by
        exact_mod_cast (show 1 ≤ mB - 1 by omega)
      have hd_nn : (0 : ℚ) ≤ (d : ℚ) / ((kpp - 1 : ℕ) : ℚ) := by positivity
      by_cases hlow : mB - 1 ≤ d
      · -- `mB - 1 ≤ d ≤ kpp - 3`, so `mB - 1 ≤ kpp - 3` (gap of `2` in `mB - 1` vs `kpp - 1`), and `dC / (mB - 1) ≤ 1`!
        have hm2_le : ((mB - 1 : ℕ) : ℚ) + 2 ≤ ((kpp - 1 : ℕ) : ℚ) := by
          exact_mod_cast (show (mB - 1) + 2 ≤ kpp - 1 by omega)
        have hdC_div_le1 : (dC : ℚ) / ((mB - 1 : ℕ) : ℚ) ≤ 1 := by
          rw [div_le_one hm1_pos_q]
          exact_mod_cast hdC_mB
        have h1_kp : 1 / (kp : ℚ) ≤ 1 := by
          rw [div_le_one hkp_pos]
          exact_mod_cast (show 1 ≤ kp by omega)
        linarith
      · -- `d + 1 ≤ mB - 1 ≤ kp`, so `dC / (mB - 1) ≤ (mB - 2) / (mB - 1) = 1 - 1 / (mB - 1)`!
        have hdC_le_m2 : dC + 1 ≤ mB - 1 := by omega
        have hm1_le_kp : ((mB - 1 : ℕ) : ℚ) ≤ (kp : ℚ) := by
          exact_mod_cast (show mB - 1 ≤ kp by omega)
        have h1 : 1 / (kp : ℚ) ≤ 1 / ((mB - 1 : ℕ) : ℚ) :=
          one_div_le_one_div_of_le hm1_pos_q hm1_le_kp
        have h2 : ((dC : ℚ) + 1) / ((mB - 1 : ℕ) : ℚ) ≤ 1 := by
          rw [div_le_one hm1_pos_q]
          exact_mod_cast hdC_le_m2
        rw [add_div] at h2
        linarith

end DomeFramework

section DomeProp35

variable {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- Unified utility-drop wrapper on `DomePlayer H k` for `φ ∈ {.avgEQ, .avgAL}`:
if `(g, r) ∈ C`, `7 ≤ domeKp k`, `2 * domeKp k ≤ m`, `(friends G P (g, r)).Nonempty`, and
average friend degree drops by `≥ 1 / kp` (or `friends G C (g, r) = ∅` in `avgAL`), then
`util φ G (domeWeight H k) C (g, r) < util φ G (domeWeight H k) P (g, r)`. -/
lemma dome_util_lt_of_avgDeg_drop
    {pinched : Bool} {dOf : CoreKey H → ℕ}
    {extAdj : CoreKey H → CoreKey H → Prop} [DecidableRel extAdj]
    {extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁}
    {k : ℕ} (hkp7 : 7 ≤ domeKp k) (hm_pad : 2 * domeKp k ≤ m)
    {C : Finset (DomePlayer H k)} {g : CoreKey H} {r : Fin (domeKp k)}
    (hrC : (g, r) ∈ C)
    (hP_f_pos : 1 ≤ (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card)
    (hP_f_deg_pos : ∀ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r),
      1 ≤ (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card)
    {φ : AHGModel} (hφ : φ = .avgEQ ∨ φ = .avgAL)
    (hdrop_EQ : φ = .avgEQ →
      ((∑ c ∈ insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r)),
          ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)) /
        ((insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r))).card : ℚ)) +
          1 / (domeKp k : ℚ) ≤
      ((∑ c ∈ insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)),
          ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ)) /
        ((insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r))).card : ℚ)))
    (hdrop_AL : φ = .avgAL →
      friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r) = ∅ ∨
      ((friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r)).Nonempty ∧
       ((∑ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r),
          ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)) /
        ((friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r)).card : ℚ)) +
          1 / (domeKp k : ℚ) ≤
       ((∑ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r),
          ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ)) /
        ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card : ℚ)))) :
    util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) C (g, r) <
      util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) (domeHome H k g) (g, r) := by
  have hrP : (g, r) ∈ domeHome H k g := (mem_domeHome_iff H k g (g, r)).2 rfl
  have hn_nat : 2 * domeKp k * domeKp k ≤ Fintype.card (DomePlayer H k) := by
    rw [card_domePlayer_eq H k]
    nlinarith
  have hn_q : 2 * (domeKp k : ℚ) ^ 2 ≤ (Fintype.card (DomePlayer H k) : ℚ) := by
    have hq : (2 * (domeKp k : ℚ) * (domeKp k : ℚ)) ≤ (Fintype.card (DomePlayer H k) : ℚ) := by
      exact_mod_cast hn_nat
    nlinarith
  have hkp_q : (7 : ℚ) ≤ (domeKp k : ℚ) := by exact_mod_cast hkp7
  have hC_q : (1 : ℚ) ≤ (C.card : ℚ) := by exact_mod_cast (Finset.card_pos.2 ⟨(g, r), hrC⟩)
  have hsub_C : insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r)) ⊆ C := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hcf
    · exact hrC
    · exact (Finset.mem_filter.1 hcf).1
  have hsub_P : insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)) ⊆
      domeHome H k g := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hcf
    · exact hrP
    · exact (Finset.mem_filter.1 hcf).1
  rcases hφ with rfl | rfl
  · change avgFriendsSelf _ C (g, r) < avgFriendsSelf _ (domeHome H k g) (g, r)
    unfold avgFriendsSelf
    rw [avg_val_eq_of_subset _ hsub_C ⟨(g, r), Finset.mem_insert_self _ _⟩,
      avg_val_eq_of_subset _ hsub_P ⟨(g, r), Finset.mem_insert_self _ _⟩,
      card_domeHome H k g]
    exact avgEQ_lt_of_avgDeg_drop hkp_q hn_q hC_q (hdrop_EQ rfl)
  · have hw_eq : domeWeight H k = (Fintype.card (DomePlayer H k) : ℚ) ^ 4 := rfl
    have hvP_ge : -((domeKp k : ℚ) - 1) ≤
        val (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r) := by
      rw [val_eq_of_mem _ hrP, card_domeHome H k g]
      have hf1 : (1 : ℚ) ≤
          ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card : ℚ) := by
        exact_mod_cast hP_f_pos
      have hn0 : (0 : ℚ) ≤ (Fintype.card (DomePlayer H k) : ℚ) := Nat.cast_nonneg _
      nlinarith
    have hP_f_ne : (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).Nonempty :=
      Finset.card_pos.1 (by omega)
    have hsub_FC : friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r) ⊆ C :=
      fun c hc => (Finset.mem_filter.1 hc).1
    have hsub_FP : friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r) ⊆
        domeHome H k g :=
      fun c hc => (Finset.mem_filter.1 hc).1
    rcases hdrop_AL rfl with hemp | ⟨hC_f_ne, hdrop⟩
    · have hvC0 : val (domeGraph H pinched dOf extAdj extSymm k) C (g, r) ≤ 0 :=
        val_nonpos_of_friends_empty _ hrC hemp
      have haf_P_pos : 0 < avgFriends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r) := by
        unfold avgFriends
        rw [avg_val_eq_of_subset _ hsub_FP hP_f_ne,
          card_domeHome H k g]
        have hsum_ge : ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card : ℚ) ≤
            ∑ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r),
              ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ) := by
          have h1 : ∀ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r),
              (1 : ℚ) ≤ ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ) :=
            fun c hc => by exact_mod_cast (hP_f_deg_pos c hc)
          simpa using Finset.sum_le_sum h1
        have hc_pos : (0 : ℚ) < ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card : ℚ) := by
          exact_mod_cast hP_f_pos
        have hdiv_ge1 : (1 : ℚ) ≤
            (∑ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r),
              ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ)) /
              ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card : ℚ) :=
          (one_le_div hc_pos).2 hsum_ge
        nlinarith
      have hvP_pos : 0 < val (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r) := by
        rw [val_eq_of_mem _ hrP, card_domeHome H k g]
        have hf1 : (1 : ℚ) ≤
            ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card : ℚ) := by
          exact_mod_cast hP_f_pos
        nlinarith
      have hw_nonneg : 0 ≤ domeWeight H k := pow_nonneg (Nat.cast_nonneg _) 4
      change val _ C (g, r) + domeWeight H k * avgFriends _ C (g, r) <
        val _ (domeHome H k g) (g, r) + domeWeight H k * avgFriends _ (domeHome H k g) (g, r)
      rw [avgFriends_of_empty _ hemp, mul_zero, add_zero]
      have hw_af_nonneg : 0 ≤ domeWeight H k * avgFriends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r) :=
        mul_nonneg hw_nonneg (le_of_lt haf_P_pos)
      linarith
    · have hvC_sq := val_le_card_sq (domeGraph H pinched dOf extAdj extSymm k) C (g, r)
      change val _ C (g, r) + domeWeight H k * avgFriends _ C (g, r) <
        val _ (domeHome H k g) (g, r) + domeWeight H k * avgFriends _ (domeHome H k g) (g, r)
      unfold avgFriends
      rw [avg_val_eq_of_subset _ hsub_FC hC_f_ne,
        avg_val_eq_of_subset _ hsub_FP hP_f_ne,
        card_domeHome H k g]
      exact avgAL_lt_of_avgDeg_drop hw_eq hkp_q hn_q hC_q hvC_sq hvP_ge hdrop

omit [DecidableRel H.Adj] in
/-- Degree of a mid player `(g, r)` (`1 ≤ r.val < b0`) inside any coalition `S` containing `Base_g`
equals `(fringeNeighbors r).card + (if (g, 0) ∈ S then 1 else 0)`, and in `P_g` is at least `2`,
while in ANY coalition `S` is at most `d + 1`. -/
lemma dome_mid_deg_props
    {pinched : Bool} {dOf : CoreKey H → ℕ}
    {extAdj : CoreKey H → CoreKey H → Prop} [DecidableRel extAdj]
    {extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁}
    {k : ℕ} (g : CoreKey H) (hd : 1 ≤ dOf g)
    (hkp : domeB0 pinched (dOf g) + 2 * dOf g + 3 ≤ domeKp k)
    {r : Fin (domeKp k)} (hr1 : 1 ≤ r.val) (hr_b0 : r.val < domeB0 pinched (dOf g)) :
    (∀ S : Finset (DomePlayer H k),
      (∀ t ∈ baseIdxSet pinched (domeKp k) (dOf g), (g, t) ∈ S) →
      (friends (domeGraph H pinched dOf extAdj extSymm k) S (g, r)).card =
        ((fringeIdxSet pinched (domeKp k) (dOf g)).filter
          (fun s => pinched = true ∨ s.val = r.val + dOf g)).card +
          (if (g, ⟨0, by have := domeB0_ge2 pinched hd; omega⟩) ∈ S then 1 else 0)) ∧
    2 ≤ (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card ∧
    (∀ S : Finset (DomePlayer H k),
      (friends (domeGraph H pinched dOf extAdj extSymm k) S (g, r)).card ≤ dOf g + 1) := by
  have hb0_ge2 := domeB0_ge2 pinched hd
  let zIdx : Fin (domeKp k) := ⟨0, by omega⟩
  let MF := (fringeIdxSet pinched (domeKp k) (dOf g)).filter
    (fun s => pinched = true ∨ s.val = r.val + dOf g)
  have hz_not_MF : zIdx ∉ MF := by
    intro hm
    have hb := (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).2.1
    change domeB0 pinched (dOf g) ≤ 0 at hb; omega
  have h1 : ∀ S : Finset (DomePlayer H k),
      (∀ t ∈ baseIdxSet pinched (domeKp k) (dOf g), (g, t) ∈ S) →
      (friends (domeGraph H pinched dOf extAdj extSymm k) S (g, r)).card =
        MF.card + (if (g, zIdx) ∈ S then 1 else 0) := by
    intro S hBase
    rw [friends_dome_internal H pinched dOf extAdj extSymm S g hr1,
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
    by_cases hzS : (g, zIdx) ∈ S
    · simp only [hzS, ↓reduceIte]
      have heq : Finset.univ.filter (fun s : Fin (domeKp k) =>
          domeLocalAdj pinched (domeKp k) (dOf g) r s ∧ (g, s) ∈ S) = insert zIdx MF := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          MF, fringeIdxSet, domeLocalAdj_mid_iff hd hkp hr1 hr_b0]
        constructor
        · rintro ⟨hs0 | ⟨hlo, hhi, hm⟩, _⟩
          · exact Or.inl (Fin.ext hs0)
          · exact Or.inr ⟨⟨hlo, hhi⟩, hm⟩
        · rintro (rfl | ⟨⟨hlo, hhi⟩, hm⟩)
          · exact ⟨Or.inl rfl, hzS⟩
          · exact ⟨Or.inr ⟨hlo, hhi, hm⟩, hBase s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo⟩)⟩
      rw [heq, Finset.card_insert_of_notMem hz_not_MF, add_comm]
    · simp only [hzS, ↓reduceIte, add_zero]
      have heq : Finset.univ.filter (fun s : Fin (domeKp k) =>
          domeLocalAdj pinched (domeKp k) (dOf g) r s ∧ (g, s) ∈ S) = MF := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          MF, fringeIdxSet, domeLocalAdj_mid_iff hd hkp hr1 hr_b0]
        constructor
        · rintro ⟨hs0 | ⟨hlo, hhi, hm⟩, hsS⟩
          · have hsz : s = zIdx := Fin.ext hs0
            subst hsz; exact False.elim (hzS hsS)
          · exact ⟨⟨hlo, hhi⟩, hm⟩
        · rintro ⟨⟨hlo, hhi⟩, hm⟩
          exact ⟨Or.inr ⟨hlo, hhi, hm⟩, hBase s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo⟩)⟩
      rw [heq]
  have hMF_pos : 1 ≤ MF.card := by
    refine Finset.card_pos.2 ?_
    cases pinched
    · dsimp [domeB0] at hr_b0 hkp
      have hlo : domeB0 false (dOf g) ≤ r.val + dOf g := by dsimp [domeB0]; omega
      have hhi : r.val + dOf g < domeB0 false (dOf g) + dOf g := by dsimp [domeB0]; omega
      exact ⟨⟨r.val + dOf g, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo, hhi⟩, Or.inr rfl⟩⟩
    · dsimp [domeB0] at hr_b0 hkp
      have hlo : domeB0 true (dOf g) ≤ 2 := le_rfl
      have hhi : 2 < domeB0 true (dOf g) + dOf g := by dsimp [domeB0]; omega
      exact ⟨⟨2, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo, hhi⟩, Or.inl rfl⟩⟩
  refine ⟨h1, ?_, ?_⟩
  · rw [h1 (domeHome H k g) (fun t _ => (mem_domeHome_iff H k g (g, t)).2 rfl)]
    have hzP : (g, zIdx) ∈ domeHome H k g := (mem_domeHome_iff H k g (g, zIdx)).2 rfl
    simp only [hzP, ↓reduceIte]
    omega
  · intro S
    rw [friends_dome_internal H pinched dOf extAdj extSymm S g hr1,
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
    have hsub : Finset.univ.filter (fun s : Fin (domeKp k) =>
        domeLocalAdj pinched (domeKp k) (dOf g) r s ∧ (g, s) ∈ S) ⊆
        insert zIdx (fringeIdxSet pinched (domeKp k) (dOf g)) := by
      intro s hs
      rcases (domeLocalAdj_mid_iff hd hkp hr1 hr_b0).1 (Finset.mem_filter.1 hs).2.1 with hs0 | ⟨hlo, hhi, _⟩
      · exact Finset.mem_insert.2 (Or.inl (Fin.ext hs0))
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo, hhi⟩))
    have hz_not_F : zIdx ∉ fringeIdxSet pinched (domeKp k) (dOf g) := by
      intro hm; have hb := (Finset.mem_filter.1 hm).2.1
      change domeB0 pinched (dOf g) ≤ 0 at hb; omega
    calc (Finset.univ.filter _).card
        ≤ (insert zIdx (fringeIdxSet pinched (domeKp k) (dOf g))).card := Finset.card_le_card hsub
      _ = 1 + (fringeIdxSet pinched (domeKp k) (dOf g)).card := by
          rw [Finset.card_insert_of_notMem hz_not_F, add_comm]
      _ = dOf g + 1 := by rw [card_fringeIdxSet (by omega)]; omega

omit [DecidableRel H.Adj] in
/-- Exact neighbor set in `S` of a non-fringe base player `(g, r₀)` (`b0 + d ≤ r₀.val`). -/
lemma friends_dome_nonfringe_eq
    {pinched : Bool} {dOf : CoreKey H → ℕ}
    {extAdj : CoreKey H → CoreKey H → Prop} [DecidableRel extAdj]
    {extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁}
    {k : ℕ} (S : Finset (DomePlayer H k)) (g : CoreKey H)
    (hd : 1 ≤ dOf g) (hkp : domeB0 pinched (dOf g) + 2 * dOf g + 3 ≤ domeKp k)
    {r₀ : Fin (domeKp k)} (hr₀_nf : domeB0 pinched (dOf g) + dOf g ≤ r₀.val) :
    friends (domeGraph H pinched dOf extAdj extSymm k) S (g, r₀) =
      (((baseIdxSet pinched (domeKp k) (dOf g)).filter (fun t => (g, t) ∈ S)).erase r₀).image
        (fun t => (g, t)) := by
  have hb0_ge2 := domeB0_ge2 pinched hd
  rw [friends_dome_internal H pinched dOf extAdj extSymm S g (by omega)]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    baseIdxSet, domeLocalAdj_nonfringe_iff hd hkp hr₀_nf]
  exact ⟨fun ⟨⟨hb, hne⟩, htS⟩ => ⟨hne, hb, htS⟩, fun ⟨hne, hb, htS⟩ => ⟨⟨hb, hne⟩, htS⟩⟩

/-- **Proposition 3.5 (`prop:dome`, `main.tex` L896–917) for Weak Blocking:**
In any `(dOf, k')`-dome graph on `DomePlayer H k` with `φ ∈ {.avgEQ, .avgAL}`, if `1 ≤ dOf g`,
`b0 + 2 * dOf g + 3 ≤ domeKp k`, `2 * domeKp k ≤ m`, and `C` weakly blocks `domeStruct H k`,
then `C` contains NO player from the base clique of gadget `g`! -/
theorem dome_base_clique_disjoint
    {pinched : Bool} {dOf : CoreKey H → ℕ}
    {extAdj : CoreKey H → CoreKey H → Prop} [DecidableRel extAdj]
    {extSymm : ∀ {g₁ g₂}, extAdj g₁ g₂ → extAdj g₂ g₁}
    {k : ℕ} (hm_pad : 2 * domeKp k ≤ m)
    {φ : AHGModel} (hφ : φ = .avgEQ ∨ φ = .avgAL)
    {C : Finset (DomePlayer H k)}
    (hwb : WeaklyBlocks φ (domeGraph H pinched dOf extAdj extSymm k)
      (domeWeight H k) (domeStruct H k) C)
    (g : CoreKey H) (hd : 1 ≤ dOf g)
    (hkp : domeB0 pinched (dOf g) + 2 * dOf g + 3 ≤ domeKp k)
    (r : Fin (domeKp k)) (hr_base : domeB0 pinched (dOf g) ≤ r.val) :
    (g, r) ∉ C := by
  have hb0_ge2 := domeB0_ge2 pinched hd
  have hkp7 : 7 ≤ domeKp k := by omega
  let BAll := baseIdxSet pinched (domeKp k) (dOf g)
  let FAll := fringeIdxSet pinched (domeKp k) (dOf g)
  let kpp := domeKp k - domeB0 pinched (dOf g)
  have hBAll_card : BAll.card = kpp := card_baseIdxSet (by omega)
  have hFAll_card : FAll.card = dOf g := card_fringeIdxSet (by omega)
  have hkpp_ge : 2 * dOf g + 3 ≤ kpp := by omega
  -- Helper: in `P_g`, `SB = BAll` and every fringe partner is in `P_g`!
  have hSB_P : BAll.filter (fun t => (g, t) ∈ domeHome H k g) = BAll := by
    ext t; simp [mem_domeHome_iff]
  have hFP_P : ∀ t ∈ BAll,
      (t ∈ FAll ∧ (g, fringePartnerIdx pinched (domeKp k) (dOf g) t) ∈ domeHome H k g) ↔
        t ∈ FAll := by
    intro t _; simp [mem_domeHome_iff]
  -- Step 1: Show NO non-fringe base player `(g, r₀)` (`b0 + d ≤ r₀.val`) belongs to `C`!
  have hno_nonfringe : ∀ r₀ : Fin (domeKp k),
      domeB0 pinched (dOf g) + dOf g ≤ r₀.val → (g, r₀) ∉ C := by
    intro r₀ hr₀_nf hr₀_C
    have hr₀_b0 : domeB0 pinched (dOf g) ≤ r₀.val := by omega
    have hr₀_not_F : r₀ ∉ FAll := fun hm => by
      have := (Finset.mem_filter.1 hm).2.2; omega
    let SB := BAll.filter (fun t => (g, t) ∈ C)
    let FC := FAll.filter (fun t => (g, t) ∈ C ∧
      (g, fringePartnerIdx pinched (domeKp k) (dOf g) t) ∈ C)
    have hr₀_SB : r₀ ∈ SB :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hr₀_b0⟩, hr₀_C⟩
    have hSB_pos : 1 ≤ SB.card := Finset.card_pos.2 ⟨r₀, hr₀_SB⟩
    have hSB_le : SB.card ≤ kpp := hBAll_card ▸ Finset.card_filter_le _ _
    have hFC_le_d : FC.card ≤ dOf g := hFAll_card ▸ Finset.card_filter_le _ _
    have hFC_sub_er : FC ⊆ SB.erase r₀ := by
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htF, htC, _⟩
      have htb0 := (Finset.mem_filter.1 htF).2.1
      have hne : t ≠ r₀ := fun h => hr₀_not_F (h ▸ htF)
      exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, htb0⟩, htC⟩⟩
    have hFC_le_mB1 : FC.card ≤ SB.card - 1 := by
      simpa [Finset.card_erase_of_mem hr₀_SB] using Finset.card_le_card hFC_sub_er
    -- Sum of degrees over `SB` and `SB.erase r₀` in `C`, and over `BAll` and `BAll.erase r₀` in `P_g`!
    have hdeg_C : ∀ t ∈ SB,
        (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, t)).card =
          (SB.card - 1) + (if t ∈ FC then 1 else 0) := by
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htB, htC⟩
      have htb0 := (Finset.mem_filter.1 htB).2
      rw [dome_base_player_deg H pinched dOf extAdj extSymm C g hd hkp htb0 htC]
      change (SB.card - 1) + (if t ∈ FAll ∧ (g, fringePartnerIdx pinched (domeKp k) (dOf g) t) ∈ C then 1 else 0) = _
      have hiff : (t ∈ FAll ∧ (g, fringePartnerIdx pinched (domeKp k) (dOf g) t) ∈ C) ↔ t ∈ FC := by
        simp only [FC, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, htC, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      by_cases hq : t ∈ FC
      · simp only [hiff.2 hq, hq, and_self, ↓reduceIte]
      · have hnq : ¬ (t ∈ FAll ∧ (g, fringePartnerIdx pinched (domeKp k) (dOf g) t) ∈ C) := mt hiff.1 hq
        simp only [hnq, hq, ↓reduceIte]
    have hdeg_P : ∀ t ∈ BAll,
        (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, t)).card =
          (kpp - 1) + (if t ∈ FAll then 1 else 0) := by
      intro t htB
      have htb0 := (Finset.mem_filter.1 htB).2
      have htP : (g, t) ∈ domeHome H k g := (mem_domeHome_iff H k g (g, t)).2 rfl
      rw [dome_base_player_deg H pinched dOf extAdj extSymm (domeHome H k g) g hd hkp htb0 htP,
        hSB_P, hBAll_card]
      change (kpp - 1) + (if t ∈ FAll ∧ (g, fringePartnerIdx pinched (domeKp k) (dOf g) t) ∈ domeHome H k g then 1 else 0) = _
      have hp : (g, fringePartnerIdx pinched (domeKp k) (dOf g) t) ∈ domeHome H k g :=
        (mem_domeHome_iff H k g _).2 rfl
      by_cases hq : t ∈ FAll
      · simp only [hq, hp, and_self, ↓reduceIte]
      · simp only [hq, false_and, ↓reduceIte]
    have hFAll_sub_er : FAll ⊆ BAll.erase r₀ := by
      intro t htF
      have htb0 := (Finset.mem_filter.1 htF).2.1
      exact Finset.mem_erase.2 ⟨fun h => hr₀_not_F (h ▸ htF),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, htb0⟩⟩
    have hr₀_BAll : r₀ ∈ BAll := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr₀_b0⟩
    have hP_r₀_deg : (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r₀)).card =
        kpp - 1 := by
      rw [hdeg_P r₀ hr₀_BAll]; simp [hr₀_not_F]
    have hP_f_deg_pos : ∀ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r₀),
        1 ≤ (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card := by
      intro c hc
      rw [friends_dome_nonfringe_eq H (domeHome H k g) g hd hkp hr₀_nf, hSB_P] at hc
      rcases Finset.mem_image.1 hc with ⟨t, ht_er, rfl⟩
      rw [hdeg_P t (Finset.mem_of_mem_erase ht_er)]; omega
    -- Substep 1a: If `SB.card < kpp ∨ FC.card < dOf g`, `dome_util_lt_of_avgDeg_drop` contradicts `hwb.1`!
    have hfull_BF : SB.card = kpp ∧ FC.card = dOf g := by
      by_contra hnot_full
      have hstrict : SB.card < kpp ∨ FC.card < dOf g := by omega
      have hlt_u : util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) C (g, r₀) <
          util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) (domeHome H k g) (g, r₀) := by
        refine dome_util_lt_of_avgDeg_drop H hkp7 hm_pad hr₀_C (by rw [hP_r₀_deg]; omega)
          hP_f_deg_pos hφ ?_ ?_
        · intro _
          have hins_C : insert (g, r₀) (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r₀)) =
              SB.image (fun t => (g, t)) := by
            rw [friends_dome_nonfringe_eq H C g hd hkp hr₀_nf, ← Finset.image_insert,
              Finset.insert_erase hr₀_SB]
          have hins_P : insert (g, r₀) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r₀)) =
              BAll.image (fun t => (g, t)) := by
            rw [friends_dome_nonfringe_eq H (domeHome H k g) g hd hkp hr₀_nf, hSB_P,
              ← Finset.image_insert, Finset.insert_erase hr₀_BAll]
          have hinj : Function.Injective (fun t : Fin (domeKp k) => ((g, t) : DomePlayer H k)) :=
            fun a b h => congrArg Prod.snd h
          rw [hins_C, hins_P, Finset.card_image_of_injective _ hinj,
            Finset.card_image_of_injective _ hinj, hBAll_card,
            Finset.sum_image (fun a _ b _ h => hinj h),
            Finset.sum_image (fun a _ b _ h => hinj h)]
          have hsum_C : ∑ t ∈ SB, ((friends (domeGraph H pinched dOf extAdj extSymm k) C (g, t)).card : ℚ) =
              (SB.card : ℚ) * ((SB.card - 1 : ℕ) : ℚ) + (FC.card : ℚ) := by
            have h1 : ∑ t ∈ SB, ((friends (domeGraph H pinched dOf extAdj extSymm k) C (g, t)).card : ℚ) =
                ∑ t ∈ SB, (((SB.card - 1 : ℕ) : ℚ) + (if t ∈ FC then (1 : ℚ) else 0)) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [hdeg_C t ht]; split_ifs <;> push_cast <;> ring
            rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole,
              Finset.filter_mem_eq_inter, Finset.inter_eq_right.2
                (hFC_sub_er.trans (Finset.erase_subset _ _))]
          have hsum_P : ∑ t ∈ BAll, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, t)).card : ℚ) =
              (kpp : ℚ) * ((kpp - 1 : ℕ) : ℚ) + (dOf g : ℚ) := by
            have h1 : ∑ t ∈ BAll, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, t)).card : ℚ) =
                ∑ t ∈ BAll, (((kpp - 1 : ℕ) : ℚ) + (if t ∈ FAll then (1 : ℚ) else 0)) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [hdeg_P t ht]; split_ifs <;> push_cast <;> ring
            rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.2 (hFAll_sub_er.trans (Finset.erase_subset _ _)),
              hFAll_card, hBAll_card]
          have hSB_ne : (SB.card : ℚ) ≠ 0 := by exact_mod_cast (show SB.card ≠ 0 by omega)
          have hkpp_ne : (kpp : ℚ) ≠ 0 := by exact_mod_cast (show kpp ≠ 0 by omega)
          rw [hsum_C, hsum_P, add_div, mul_div_cancel_left₀ _ hSB_ne,
            add_div, mul_div_cancel_left₀ _ hkpp_ne]
          exact base_avgDeg_drop_ineq hd hkpp_ge (by omega) hSB_pos hSB_le hFC_le_d hFC_le_mB1
            (Or.inl ⟨rfl, rfl⟩) hstrict
        · intro _
          by_cases hmB1 : SB.card = 1
          · left
            rw [friends_dome_nonfringe_eq H C g hd hkp hr₀_nf, Finset.image_eq_empty,
              ← Finset.card_eq_zero, Finset.card_erase_of_mem hr₀_SB, hmB1]
          · right
            have hmB2 : 2 ≤ SB.card := by omega
            have hinj : Function.Injective (fun t : Fin (domeKp k) => ((g, t) : DomePlayer H k)) :=
              fun a b h => congrArg Prod.snd h
            have hfC_ne : (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r₀)).Nonempty := by
              refine Finset.card_pos.1 ?_
              rw [friends_dome_nonfringe_eq H C g hd hkp hr₀_nf,
                Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hr₀_SB]
              omega
            refine ⟨hfC_ne, ?_⟩
            rw [friends_dome_nonfringe_eq H C g hd hkp hr₀_nf,
              friends_dome_nonfringe_eq H (domeHome H k g) g hd hkp hr₀_nf, hSB_P,
              Finset.card_image_of_injective _ hinj,
              Finset.card_image_of_injective _ hinj,
              Finset.sum_image (fun a _ b _ h => hinj h),
              Finset.sum_image (fun a _ b _ h => hinj h),
              Finset.card_erase_of_mem hr₀_SB, Finset.card_erase_of_mem hr₀_BAll, hBAll_card]
            have hsum_C : ∑ t ∈ SB.erase r₀, ((friends (domeGraph H pinched dOf extAdj extSymm k) C (g, t)).card : ℚ) =
                ((SB.card - 1 : ℕ) : ℚ) * ((SB.card - 1 : ℕ) : ℚ) + (FC.card : ℚ) := by
              have h1 : ∑ t ∈ SB.erase r₀, ((friends (domeGraph H pinched dOf extAdj extSymm k) C (g, t)).card : ℚ) =
                  ∑ t ∈ SB.erase r₀, (((SB.card - 1 : ℕ) : ℚ) + (if t ∈ FC then (1 : ℚ) else 0)) := by
                refine Finset.sum_congr rfl fun t ht => ?_
                rw [hdeg_C t (Finset.mem_of_mem_erase ht)]; split_ifs <;> push_cast <;> ring
              rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hr₀_SB,
                nsmul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.2 hFC_sub_er]
            have hsum_P : ∑ t ∈ BAll.erase r₀, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, t)).card : ℚ) =
                ((kpp - 1 : ℕ) : ℚ) * ((kpp - 1 : ℕ) : ℚ) + (dOf g : ℚ) := by
              have h1 : ∑ t ∈ BAll.erase r₀, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, t)).card : ℚ) =
                  ∑ t ∈ BAll.erase r₀, (((kpp - 1 : ℕ) : ℚ) + (if t ∈ FAll then (1 : ℚ) else 0)) := by
                refine Finset.sum_congr rfl fun t ht => ?_
                rw [hdeg_P t (Finset.mem_of_mem_erase ht)]; split_ifs <;> push_cast <;> ring
              rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hr₀_BAll,
                hBAll_card, nsmul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.2 hFAll_sub_er, hFAll_card]
            have hMC_ne : ((SB.card - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show SB.card - 1 ≠ 0 by omega)
            have hMP_ne : ((kpp - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show kpp - 1 ≠ 0 by omega)
            rw [hsum_C, hsum_P, add_div, mul_div_cancel_left₀ _ hMC_ne,
              add_div, mul_div_cancel_left₀ _ hMP_ne]
            exact base_avgDeg_drop_ineq hd hkpp_ge (by omega) hSB_pos hSB_le hFC_le_d hFC_le_mB1
              (Or.inr ⟨hmB2, rfl, rfl⟩) hstrict
      have hu_ge := hwb.1 (g, r₀) hr₀_C
      change util _ _ _ C (g, r₀) ≥ util _ _ _ (domeHome H k g) (g, r₀) at hu_ge
      linarith
    -- Substep 1b: Hence `SB = BAll` and `FC = FAll` (`Base_g ⊆ C` and all mid players are in `C`)!
    have hSB_eq : SB = BAll :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hfull_BF.1, hBAll_card])
    have hFC_eq : FC = FAll :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hfull_BF.2, hFAll_card])
    have hBase_in_C : ∀ t ∈ BAll, (g, t) ∈ C := by
      intro t ht
      have ht_SB : t ∈ SB := hSB_eq.symm ▸ ht
      exact (Finset.mem_filter.1 ht_SB).2
    have hMid_in_C : ∀ t : Fin (domeKp k), 1 ≤ t.val → t.val < domeB0 pinched (dOf g) → (g, t) ∈ C := by
      intro t ht1 htb0
      cases pinched
      · dsimp [domeB0] at htb0 hkp
        let s : Fin (domeKp k) := ⟨t.val + dOf g, by omega⟩
        have hsF : s ∈ FAll := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [domeB0, s]; omega⟩
        have hsFC : s ∈ FC := hFC_eq ▸ hsF
        have hpC := (Finset.mem_filter.1 hsFC).2.2
        have hpeq : fringePartnerIdx false (domeKp k) (dOf g) s = t := by
          apply Fin.ext
          rw [fringePartnerIdx_val hd hkp (Finset.mem_filter.1 hsF).2.1 (Finset.mem_filter.1 hsF).2.2]
          dsimp [fringeMid, s]; omega
        rwa [hpeq] at hpC
      · dsimp [domeB0] at htb0 hkp
        have ht_eq1 : t.val = 1 := by omega
        let s : Fin (domeKp k) := ⟨2, by omega⟩
        have hsF : s ∈ FAll := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [domeB0, s]; omega⟩
        have hsFC : s ∈ FC := hFC_eq ▸ hsF
        have hpC := (Finset.mem_filter.1 hsFC).2.2
        have hpeq : fringePartnerIdx true (domeKp k) (dOf g) s = t := by
          apply Fin.ext
          rw [fringePartnerIdx_val hd hkp (Finset.mem_filter.1 hsF).2.1 (Finset.mem_filter.1 hsF).2.2]
          dsimp [fringeMid]; omega
        rwa [hpeq] at hpC
    -- Substep 1c: First fringe player `j₀ = ⟨b0, _⟩ ∈ C` forces top player `(g, 0) ∈ C`!
    let jIdx : Fin (domeKp k) := ⟨domeB0 pinched (dOf g), by omega⟩
    have hj_lo : domeB0 pinched (dOf g) ≤ jIdx.val := le_rfl
    have hj_hi : jIdx.val < domeB0 pinched (dOf g) + dOf g := by dsimp [jIdx]; omega
    have hj_BAll : jIdx ∈ BAll := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_lo⟩
    have hj_C : (g, jIdx) ∈ C := hBase_in_C jIdx hj_BAll
    let m₀ := fringePartnerIdx pinched (domeKp k) (dOf g) jIdx
    have hm₀_val : m₀.val = fringeMid pinched (dOf g) jIdx.val :=
      fringePartnerIdx_val hd hkp hj_lo hj_hi
    have hm₀_1 : 1 ≤ m₀.val := hm₀_val ▸ (fringeMid_bounds hd hkp hj_lo hj_hi).1
    have hm₀_b0 : m₀.val < domeB0 pinched (dOf g) := hm₀_val ▸ (fringeMid_bounds hd hkp hj_lo hj_hi).2.1
    have hm₀_C : (g, m₀) ∈ C := hMid_in_C m₀ hm₀_1 hm₀_b0
    let zIdx : Fin (domeKp k) := ⟨0, by omega⟩
    -- Notice `friends G C (g, jIdx) = friends G P_g (g, jIdx)`!
    have hfj_eq : friends (domeGraph H pinched dOf extAdj extSymm k) C (g, jIdx) =
        friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, jIdx) := by
      rw [friends_dome_internal H pinched dOf extAdj extSymm C g (by dsimp [jIdx]; omega),
        friends_dome_internal H pinched dOf extAdj extSymm (domeHome H k g) g (by dsimp [jIdx]; omega)]
      congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_domeHome_iff, and_true,
        and_iff_left_iff_imp, domeLocalAdj_fringe_iff hd hkp hj_lo hj_hi]
      rintro (hsm | ⟨hs_b0, _⟩)
      · have hseq : s = m₀ := Fin.ext (hsm.trans hm₀_val.symm)
        subst hseq; exact hm₀_C
      · exact hBase_in_C s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_b0⟩)
    -- Every base player `t ∈ BAll` now has EQUAL degree in `C` and in `P_g`!
    have hbase_deg_eq : ∀ t ∈ BAll,
        (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, t)).card =
          (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, t)).card := by
      intro t htB
      rw [hdeg_C t (hSB_eq ▸ htB), hdeg_P t htB, hfull_BF.1, hFC_eq]
    have hz_in_C : (g, zIdx) ∈ C := by
      by_contra hz_not_C
      have hm_props := dome_mid_deg_props H (extAdj := extAdj) (extSymm := extSymm) g hd hkp hm₀_1 hm₀_b0
      have hm₀_deg_drop : (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, m₀)).card + 1 =
          (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, m₀)).card := by
        rw [hm_props.1 C hBase_in_C,
          hm_props.1 (domeHome H k g) (fun t _ => (mem_domeHome_iff H k g (g, t)).2 rfl)]
        have hzP : (g, zIdx) ∈ domeHome H k g := (mem_domeHome_iff H k g (g, zIdx)).2 rfl
        simp only [zIdx] at hz_not_C hzP
        simp only [hz_not_C, hzP, ↓reduceIte, add_zero]
      -- For every other `c ∈ insert (g, jIdx) (friends G P_g (g, jIdx))`, `c ≠ (g, m₀)` implies `c` is in `Base_g`, so `deg_C(c) = deg_P(c)`!
      have hc_deg_eq : ∀ c ∈ insert (g, jIdx) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, jIdx)),
          c ≠ (g, m₀) →
          (friends (domeGraph H pinched dOf extAdj extSymm k) C c).card =
            (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card := by
        intro c hc hne_m
        rcases Finset.mem_insert.1 hc with rfl | hcf
        · exact hbase_deg_eq jIdx hj_BAll
        · rw [friends_dome_internal H pinched dOf extAdj extSymm (domeHome H k g) g (by dsimp [jIdx]; omega)] at hcf
          rcases Finset.mem_image.1 hcf with ⟨s, hs_f, rfl⟩
          rcases (domeLocalAdj_fringe_iff hd hkp hj_lo hj_hi).1 (Finset.mem_filter.1 hs_f).2.1 with hsm | ⟨hs_b0, _⟩
          · exact False.elim (hne_m (congrArg (Prod.mk g) (Fin.ext (hsm.trans hm₀_val.symm))))
          · exact hbase_deg_eq s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_b0⟩)
      have hm₀_in_fj : (g, m₀) ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, jIdx) := by
        rw [friends_dome_internal H pinched dOf extAdj extSymm (domeHome H k g) g (by dsimp [jIdx]; omega)]
        refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, (mem_domeHome_iff H k g _).2 rfl⟩)
        exact (domeLocalAdj_fringe_iff hd hkp hj_lo hj_hi).2 (Or.inl hm₀_val)
      have hfj_card : (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, jIdx)).card = kpp := by
        have htP : (g, jIdx) ∈ domeHome H k g := (mem_domeHome_iff H k g _).2 rfl
        have hjF : jIdx ∈ FAll := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_lo, hj_hi⟩
        rw [hdeg_P jIdx hj_BAll]; simp only [hjF, ↓reduceIte]; omega
      have hfj_deg_pos : ∀ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, jIdx),
          1 ≤ (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card := by
        intro c hc
        by_cases hcm : c = (g, m₀)
        · subst hcm; have := hm_props.2.1; omega
        · rw [friends_dome_internal H pinched dOf extAdj extSymm (domeHome H k g) g (by dsimp [jIdx]; omega)] at hc
          rcases Finset.mem_image.1 hc with ⟨s, hs_f, rfl⟩
          rcases (domeLocalAdj_fringe_iff hd hkp hj_lo hj_hi).1 (Finset.mem_filter.1 hs_f).2.1 with hsm | ⟨hs_b0, _⟩
          · exact False.elim (hcm (congrArg (Prod.mk g) (Fin.ext (hsm.trans hm₀_val.symm))))
          · rw [hdeg_P s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_b0⟩)]; omega
      -- Sum drops by `1` over both `insert (g, jIdx) fj` (size `kpp + 1 ≤ kp`) and `fj` (size `kpp ≤ kp`)!
      have hsum_drop : ∀ T : Finset (DomePlayer H k),
          T ⊆ insert (g, jIdx) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, jIdx)) →
          (g, m₀) ∈ T → T.card ≤ domeKp k →
          ((∑ c ∈ T, ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)) / (T.card : ℚ)) +
            1 / (domeKp k : ℚ) ≤
          ((∑ c ∈ T, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ)) / (T.card : ℚ)) := by
        intro T hT_sub hmT hT_le
        have hT_pos_nat : 1 ≤ T.card := Finset.card_pos.2 ⟨(g, m₀), hmT⟩
        have hT_pos : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast hT_pos_nat
        have hT_ne : (T.card : ℚ) ≠ 0 := ne_of_gt hT_pos
        have h1_div : 1 / (domeKp k : ℚ) ≤ 1 / (T.card : ℚ) :=
          one_div_le_one_div_of_le hT_pos (by exact_mod_cast hT_le)
        have hsum_eq : (∑ c ∈ T, ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)) + 1 =
            ∑ c ∈ T, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ) := by
          rw [← Finset.add_sum_erase _ _ hmT, ← Finset.add_sum_erase _ _ hmT]
          have her_eq : ∑ c ∈ T.erase (g, m₀),
              ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ) =
              ∑ c ∈ T.erase (g, m₀),
                ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [hc_deg_eq c (hT_sub (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)]
          have hm_q : ((friends (domeGraph H pinched dOf extAdj extSymm k) C (g, m₀)).card : ℚ) + 1 =
              ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, m₀)).card : ℚ) := by
            exact_mod_cast hm₀_deg_drop
          linarith
        rw [← hsum_eq, add_div]
        linarith
      have hlt_j : util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) C (g, jIdx) <
          util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) (domeHome H k g) (g, jIdx) := by
        refine dome_util_lt_of_avgDeg_drop H hkp7 hm_pad hj_C (by rw [hfj_card]; omega)
          hfj_deg_pos hφ ?_ ?_
        · intro _
          rw [hfj_eq]
          refine hsum_drop _ (Finset.Subset.refl _) (Finset.mem_insert_of_mem hm₀_in_fj) ?_
          rw [card_insert_friends, hfj_card]; omega
        · intro _
          right
          rw [hfj_eq]
          exact ⟨⟨(g, m₀), hm₀_in_fj⟩,
            hsum_drop _ (Finset.subset_insert _ _) hm₀_in_fj (by rw [hfj_card]; omega)⟩
      have hu_ge_j := hwb.1 (g, jIdx) hj_C
      change util _ _ _ C (g, jIdx) ≥ util _ _ _ (domeHome H k g) (g, jIdx) at hu_ge_j
      linarith
    -- Substep 1d: Now EVERY player of `domeHome H k g` belongs to `C` (`P_g ⊆ C`)!
    have hP_sub_C : domeHome H k g ⊆ C := by
      intro p hp
      rcases p with ⟨g', t⟩
      have hg' : g' = g := (mem_domeHome_iff H k g (g', t)).1 hp
      rw [hg']
      by_cases ht0 : t.val = 0
      · have hteq : t = zIdx := Fin.ext ht0
        subst hteq; exact hz_in_C
      · by_cases htb0 : t.val < domeB0 pinched (dOf g)
        · exact hMid_in_C t (by omega) htb0
        · exact hBase_in_C t (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
    have hC_ge_kp : domeKp k ≤ C.card := by
      simpa [card_domeHome H k g] using Finset.card_le_card hP_sub_C
    by_cases hC_eq_kp : C.card = domeKp k
    · have hC_eq_P : C = domeHome H k g :=
        (Finset.eq_of_subset_of_card_le hP_sub_C (by rw [hC_eq_kp, card_domeHome H k g])).symm
      have hhome_eq : (domeStruct H k).home (g, r₀) = C := hC_eq_P.symm
      exact not_weaklyBlocks_home φ _ (domeWeight H k) (domeStruct H k) (g, r₀) (hhome_eq.symm ▸ hwb)
    · -- `domeKp k + 1 ≤ C.card`: every `c ∈ BAll.image (g, ·)` has identical friend count and strictly larger `C.card`!
      have hC_gt : domeKp k + 1 ≤ C.card := by omega
      have hval_lt : ∀ t ∈ BAll,
          val (domeGraph H pinched dOf extAdj extSymm k) C (g, t) <
            val (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, t) := by
        intro t htB
        rw [val_eq_of_mem _ (hBase_in_C t htB),
          val_eq_of_mem _ ((mem_domeHome_iff H k g (g, t)).2 rfl),
          hbase_deg_eq t htB, card_domeHome H k g]
        have hCq : ((domeKp k : ℚ) + 1) ≤ (C.card : ℚ) := by exact_mod_cast hC_gt
        linarith
      have hSB_eq' : (baseIdxSet pinched (domeKp k) (dOf g)).filter (fun t => (g, t) ∈ C) = BAll := hSB_eq
      have hSB_P' : (baseIdxSet pinched (domeKp k) (dOf g)).filter (fun t => (g, t) ∈ domeHome H k g) = BAll := hSB_P
      have hf_eq_r₀ : friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r₀) =
          friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r₀) := by
        rw [friends_dome_nonfringe_eq H C g hd hkp hr₀_nf,
          friends_dome_nonfringe_eq H (domeHome H k g) g hd hkp hr₀_nf, hSB_eq', hSB_P']
      have hu_ge_r₀ := hwb.1 (g, r₀) hr₀_C
      change util _ _ _ C (g, r₀) ≥ util _ _ _ (domeHome H k g) (g, r₀) at hu_ge_r₀
      rcases hφ with rfl | rfl
      · change avgFriendsSelf _ C (g, r₀) ≥ avgFriendsSelf _ (domeHome H k g) (g, r₀) at hu_ge_r₀
        unfold avgFriendsSelf at hu_ge_r₀
        rw [hf_eq_r₀] at hu_ge_r₀
        let T := insert (g, r₀) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r₀))
        have hT_pos : (0 : ℚ) < (T.card : ℚ) := by
          exact_mod_cast (Finset.card_pos.2 ⟨(g, r₀), Finset.mem_insert_self _ _⟩)
        have hsum_lt : ∑ c ∈ T, val (domeGraph H pinched dOf extAdj extSymm k) C c <
            ∑ c ∈ T, val (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c := by
          refine Finset.sum_lt_sum_of_nonempty ⟨(g, r₀), Finset.mem_insert_self _ _⟩ fun c hc => ?_
          rcases Finset.mem_insert.1 hc with rfl | hcf
          · exact hval_lt r₀ hr₀_BAll
          · rw [friends_dome_nonfringe_eq H (domeHome H k g) g hd hkp hr₀_nf, hSB_P] at hcf
            rcases Finset.mem_image.1 hcf with ⟨t, ht_er, rfl⟩
            exact hval_lt t (Finset.mem_of_mem_erase ht_er)
        have hdiv_lt := div_lt_div_of_pos_right hsum_lt hT_pos
        linarith
      · change val _ C (g, r₀) + domeWeight H k * avgFriends _ C (g, r₀) ≥
          val _ (domeHome H k g) (g, r₀) + domeWeight H k * avgFriends _ (domeHome H k g) (g, r₀) at hu_ge_r₀
        unfold avgFriends at hu_ge_r₀
        rw [hf_eq_r₀] at hu_ge_r₀
        let T := friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r₀)
        have hT_ne : T.Nonempty := Finset.card_pos.1 (by dsimp [T]; rw [hP_r₀_deg]; omega)
        have hT_pos : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast (Finset.card_pos.2 hT_ne)
        have hsum_lt : ∑ c ∈ T, val (domeGraph H pinched dOf extAdj extSymm k) C c <
            ∑ c ∈ T, val (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c := by
          refine Finset.sum_lt_sum_of_nonempty hT_ne fun c hcf => ?_
          dsimp [T] at hcf
          rw [friends_dome_nonfringe_eq H (domeHome H k g) g hd hkp hr₀_nf, hSB_P] at hcf
          rcases Finset.mem_image.1 hcf with ⟨t, ht_er, rfl⟩
          exact hval_lt t (Finset.mem_of_mem_erase ht_er)
        have hdiv_lt := div_lt_div_of_pos_right hsum_lt hT_pos
        have hw_nonneg : 0 ≤ domeWeight H k := by
          unfold domeWeight; exact pow_nonneg (Nat.cast_nonneg _) 4
        have hw_le := mul_le_mul_of_nonneg_left (le_of_lt hdiv_lt) hw_nonneg
        have hv_lt := hval_lt r₀ hr₀_BAll
        linarith
  -- Step 2: Now `C` contains NO non-fringe base players; deduce `C` contains NO fringe players either!
  by_cases hr_fr : r.val < domeB0 pinched (dOf g) + dOf g
  · intro hrC
    -- Since non-fringe base players are disjoint from `C`, `BAll.filter ((g, ·) ∈ C) ⊆ FAll` (size `≤ d`)!
    have hSB_sub_F : BAll.filter (fun t => (g, t) ∈ C) ⊆ FAll := by
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htB, htC⟩
      have htb0 := (Finset.mem_filter.1 htB).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, htb0, ?_⟩
      by_contra hnf
      exact hno_nonfringe t (by omega) htC
    have hSB_card_le_d : (BAll.filter (fun t => (g, t) ∈ C)).card ≤ dOf g :=
      hFAll_card ▸ Finset.card_le_card hSB_sub_F
    -- Hence EVERY `c ∈ insert (g, r) (friends G C (g, r))` has `(friends G C c).card ≤ d + 1`!
    have hC_deg_ub : ∀ c ∈ insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r)),
        (friends (domeGraph H pinched dOf extAdj extSymm k) C c).card ≤ dOf g + 1 := by
      have hfr_deg_ub : ∀ s : Fin (domeKp k), domeB0 pinched (dOf g) ≤ s.val →
          s.val < domeB0 pinched (dOf g) + dOf g → (g, s) ∈ C →
          (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, s)).card ≤ dOf g + 1 := by
        intro s hs_lo _ hsC
        rw [dome_base_player_deg H pinched dOf extAdj extSymm C g hd hkp hs_lo hsC]
        change (BAll.filter (fun t => (g, t) ∈ C)).card - 1 + _ ≤ dOf g + 1
        split_ifs <;> omega
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hcf
      · exact hfr_deg_ub r hr_base hr_fr hrC
      · rw [friends_dome_internal H pinched dOf extAdj extSymm C g (by omega)] at hcf
        rcases Finset.mem_image.1 hcf with ⟨s, hs_f, rfl⟩
        rcases Finset.mem_filter.1 hs_f with ⟨_, ⟨hl, hsC⟩⟩
        rcases (domeLocalAdj_fringe_iff hd hkp hr_base hr_fr).1 hl with hsm | ⟨hs_b0, _⟩
        · have hs1 : 1 ≤ s.val := hsm ▸ (fringeMid_bounds hd hkp hr_base hr_fr).1
          have hsb0 : s.val < domeB0 pinched (dOf g) := hsm ▸ (fringeMid_bounds hd hkp hr_base hr_fr).2.1
          exact (dome_mid_deg_props H g hd hkp hs1 hsb0).2.2 C
        · have hs_hi : s.val < domeB0 pinched (dOf g) + dOf g := by
            by_contra hnf; exact hno_nonfringe s (by omega) hsC
          exact hfr_deg_ub s hs_b0 hs_hi hsC
    -- Meanwhile in `P_g`, `friends G P_g (g, r) = insert (g, m_r) ((BAll.erase r).image (g, ·))` of size `kpp`,
    -- with `m_r` of degree `≥ 2` and `kpp - 1` base players of degree `≥ kpp - 1`, and `(g, r)` of degree `kpp`!
    let m_r := fringePartnerIdx pinched (domeKp k) (dOf g) r
    have hm_r_val : m_r.val = fringeMid pinched (dOf g) r.val :=
      fringePartnerIdx_val hd hkp hr_base hr_fr
    have hm_r_1 : 1 ≤ m_r.val := hm_r_val ▸ (fringeMid_bounds hd hkp hr_base hr_fr).1
    have hm_r_b0 : m_r.val < domeB0 pinched (dOf g) := hm_r_val ▸ (fringeMid_bounds hd hkp hr_base hr_fr).2.1
    have hm_r_deg2 : 2 ≤ (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, m_r)).card :=
      (dome_mid_deg_props H g hd hkp hm_r_1 hm_r_b0).2.1
    have hr_BAll : r ∈ BAll := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr_base⟩
    have hr_FAll : r ∈ FAll := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr_base, hr_fr⟩
    have hP_r_deg : (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)).card = kpp := by
      rw [dome_base_player_deg H pinched dOf extAdj extSymm (domeHome H k g) g hd hkp hr_base
        ((mem_domeHome_iff H k g (g, r)).2 rfl), hSB_P, hBAll_card]
      have hp : (g, m_r) ∈ domeHome H k g := (mem_domeHome_iff H k g _).2 rfl
      change (kpp - 1) + (if r ∈ FAll ∧ (g, m_r) ∈ domeHome H k g then 1 else 0) = kpp
      split_ifs with hif
      · omega
      · exact False.elim (hif ⟨hr_FAll, hp⟩)
    have hfP_r_eq : friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r) =
        insert (g, m_r) ((BAll.erase r).image (fun s => (g, s))) := by
      rw [friends_dome_internal H pinched dOf extAdj extSymm (domeHome H k g) g (by omega),
        ← Finset.image_insert]
      congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_domeHome_iff, and_true,
        Finset.mem_insert, Finset.mem_erase, BAll, baseIdxSet,
        domeLocalAdj_fringe_iff hd hkp hr_base hr_fr]
      exact ⟨fun h => h.elim (fun hsm => Or.inl (Fin.ext (hsm.trans hm_r_val.symm)))
        (fun ⟨hb, hne⟩ => Or.inr ⟨hne, hb⟩),
        fun h => h.elim (fun hsm => Or.inl (hsm ▸ hm_r_val)) (fun ⟨hne, hb⟩ => Or.inr ⟨hb, hne⟩)⟩
    have hm_not_Ber : (g, m_r) ∉ (BAll.erase r).image (fun s => (g, s)) := by
      intro hm
      rcases Finset.mem_image.1 hm with ⟨s, hs, heq⟩
      injection heq with _ hsm
      have hb := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hs)).2
      subst hsm; omega
    have hfP_deg_pos : ∀ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r),
        1 ≤ (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card := by
      intro c hc
      rw [hfP_r_eq] at hc
      rcases Finset.mem_insert.1 hc with rfl | hcb
      · omega
      · rcases Finset.mem_image.1 hcb with ⟨s, hs_er, rfl⟩
        have hsb0 := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hs_er)).2
        rw [dome_base_player_deg H pinched dOf extAdj extSymm (domeHome H k g) g hd hkp hsb0
          ((mem_domeHome_iff H k g _).2 rfl), hSB_P, hBAll_card]
        split_ifs <;> omega
    -- Lower bound `(kpp - 2) * T_P.card ≤ ∑ c ∈ T_P, deg_P(c)` for both `fj` and `insert (g, r) fj`!
    have hfP_sum_ge : kpp * (kpp - 2) ≤
        ∑ c ∈ friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r),
          (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card := by
      rw [hfP_r_eq, Finset.sum_insert hm_not_Ber]
      have hber_ge : (kpp - 1) * (kpp - 1) ≤
          ∑ c ∈ (BAll.erase r).image (fun s => (g, s)),
            (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card := by
        have hinj : Function.Injective (fun s : Fin (domeKp k) => ((g, s) : DomePlayer H k)) :=
          fun a b h => congrArg Prod.snd h
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        calc (kpp - 1) * (kpp - 1)
            = ∑ _s ∈ BAll.erase r, (kpp - 1) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hr_BAll, hBAll_card, smul_eq_mul]
          _ ≤ ∑ s ∈ BAll.erase r,
                (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, s)).card := by
                refine Finset.sum_le_sum fun s hs => ?_
                have hsb0 := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hs)).2
                rw [dome_base_player_deg H pinched dOf extAdj extSymm (domeHome H k g) g hd hkp hsb0
                  ((mem_domeHome_iff H k g _).2 rfl), hSB_P, hBAll_card]
                split_ifs <;> omega
      have h1 : kpp * (kpp - 2) ≤ 2 + (kpp - 1) * (kpp - 1) := by
        have hk2 : 2 ≤ kpp := by omega
        zify [hk2, (show 1 ≤ kpp by omega)]
        nlinarith
      omega
    have hlt_r : util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) C (g, r) <
        util φ (domeGraph H pinched dOf extAdj extSymm k) (domeWeight H k) (domeHome H k g) (g, r) := by
      refine dome_util_lt_of_avgDeg_drop H hkp7 hm_pad hrC (by rw [hP_r_deg]; omega)
        hfP_deg_pos hφ ?_ ?_
      · intro _
        let TC := insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r))
        let TP := insert (g, r) (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r))
        have hTC_pos : (0 : ℚ) < (TC.card : ℚ) := by
          exact_mod_cast (Finset.card_pos.2 ⟨(g, r), Finset.mem_insert_self _ _⟩)
        have hTP_card : TP.card = kpp + 1 := by
          dsimp [TP]; rw [card_insert_friends, hP_r_deg]
        have hTP_pos : (0 : ℚ) < (TP.card : ℚ) := by rw [hTP_card]; exact_mod_cast (show 0 < kpp + 1 by omega)
        have hC_ub_div : (∑ c ∈ TC, ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)) / (TC.card : ℚ) ≤
            ((dOf g + 1 : ℕ) : ℚ) := by
          rw [div_le_iff₀ hTC_pos]
          calc ∑ c ∈ TC, ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)
              ≤ ∑ _c ∈ TC, ((dOf g + 1 : ℕ) : ℚ) :=
                Finset.sum_le_sum fun c hc => by exact_mod_cast (hC_deg_ub c hc)
            _ = ((dOf g + 1 : ℕ) : ℚ) * (TC.card : ℚ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hP_lb_div : ((kpp - 2 : ℕ) : ℚ) ≤
            (∑ c ∈ TP, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ)) / (TP.card : ℚ) := by
          rw [le_div_iff₀ hTP_pos, hTP_card]
          have hsum_TP : (kpp + 1) * (kpp - 2) ≤
              ∑ c ∈ TP, (friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card := by
            dsimp [TP]
            rw [Finset.sum_insert (notMem_friends_self _ _ _), hP_r_deg]
            have h2 : (kpp + 1) * (kpp - 2) = kpp * (kpp - 2) + (kpp - 2) :=
              Nat.succ_mul kpp (kpp - 2)
            omega
          exact_mod_cast (mul_comm (kpp - 2) (kpp + 1) ▸ hsum_TP)
        have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (show 0 < domeKp k by omega))]
          exact_mod_cast (show 1 ≤ domeKp k by omega)
        have hgap_dk : ((dOf g + 1 : ℕ) : ℚ) + 1 ≤ ((kpp - 2 : ℕ) : ℚ) := by
          exact_mod_cast (show (dOf g + 1) + 1 ≤ kpp - 2 by omega)
        linarith
      · intro _
        by_cases hemp : friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r) = ∅
        · exact Or.inl hemp
        · right
          have hne_fC : (friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r)).Nonempty :=
            Finset.nonempty_iff_ne_empty.2 hemp
          refine ⟨hne_fC, ?_⟩
          let TC := friends (domeGraph H pinched dOf extAdj extSymm k) C (g, r)
          let TP := friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) (g, r)
          have hTC_pos : (0 : ℚ) < (TC.card : ℚ) := by exact_mod_cast (Finset.card_pos.2 hne_fC)
          have hTP_pos : (0 : ℚ) < (TP.card : ℚ) := by
            dsimp [TP]; rw [hP_r_deg]; exact_mod_cast (show 0 < kpp by omega)
          have hC_ub_div : (∑ c ∈ TC, ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)) / (TC.card : ℚ) ≤
              ((dOf g + 1 : ℕ) : ℚ) := by
            rw [div_le_iff₀ hTC_pos]
            calc ∑ c ∈ TC, ((friends (domeGraph H pinched dOf extAdj extSymm k) C c).card : ℚ)
                ≤ ∑ _c ∈ TC, ((dOf g + 1 : ℕ) : ℚ) :=
                  Finset.sum_le_sum fun c hc => by exact_mod_cast (hC_deg_ub c (Finset.mem_insert_of_mem hc))
              _ = ((dOf g + 1 : ℕ) : ℚ) * (TC.card : ℚ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hP_lb_div : ((kpp - 2 : ℕ) : ℚ) ≤
              (∑ c ∈ TP, ((friends (domeGraph H pinched dOf extAdj extSymm k) (domeHome H k g) c).card : ℚ)) / (TP.card : ℚ) := by
            rw [le_div_iff₀ hTP_pos]
            have hTP_card : TP.card = kpp := hP_r_deg
            rw [hTP_card]
            exact_mod_cast (mul_comm (kpp - 2) kpp ▸ hfP_sum_ge)
          have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (show 0 < domeKp k by omega))]
            exact_mod_cast (show 1 ≤ domeKp k by omega)
          have hgap_dk : ((dOf g + 1 : ℕ) : ℚ) + 1 ≤ ((kpp - 2 : ℕ) : ℚ) := by
            exact_mod_cast (show (dOf g + 1) + 1 ≤ kpp - 2 by omega)
          linarith
    have hu_ge_r := hwb.1 (g, r) hrC
    change util _ _ _ C (g, r) ≥ util _ _ _ (domeHome H k g) (g, r) at hu_ge_r
    linarith
  · exact hno_nonfringe r (by omega)

end DomeProp35

/-! ## Section 5: Constructions 2 (`avgEQ`) and 3 (`avgAL`) via `(d, k')`-Dome Gadgets -/

section DomeSharedTop

variable {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- Index `0 : Fin (domeKp k)` for `4 ≤ k`. -/
def domeZero {k : ℕ} (hk : 4 ≤ k) : Fin (domeKp k) :=
  ⟨0, by have := domeKp_ge hk; omega⟩

/-- Distinguished top players `v'`, `e'`, and `b_{e, s}` in `DomePlayer H k`. -/
def domeVert {k : ℕ} (hk : 4 ≤ k) (v : Fin m) : DomePlayer H k :=
  (Sum.inl v, domeZero hk)

def domeEdge {k : ℕ} (hk : 4 ≤ k) (e : OrdEdge H) : DomePlayer H k :=
  (Sum.inr (Sum.inl e), domeZero hk)

def domeInc {k : ℕ} (hk : 4 ≤ k) (e : OrdEdge H) (s : Bool) : DomePlayer H k :=
  (Sum.inr (Sum.inr (e, s)), domeZero hk)

/-- The 3-player edge triple `{e', b_{e, false}, b_{e, true}}` in `DomePlayer H k`. -/
def domeEdgeTriple {k : ℕ} (hk : 4 ≤ k) (e : OrdEdge H) : Finset (DomePlayer H k) :=
  insert (domeEdge H hk e) (insert (domeInc H hk e false) {domeInc H hk e true})

omit [DecidableRel H.Adj] in
lemma card_domeEdgeTriple {k : ℕ} (hk : 4 ≤ k) (e : OrdEdge H) :
    (domeEdgeTriple H hk e).card = 3 := by
  unfold domeEdgeTriple
  have h1 : domeEdge H hk e ∉
      insert (domeInc H hk e false) ({domeInc H hk e true} : Finset (DomePlayer H k)) := by
    simp [domeEdge, domeInc]
  have h2 : domeInc H hk e false ∉ ({domeInc H hk e true} : Finset (DomePlayer H k)) := by
    simp [domeInc]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

lemma card_finset_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    (insert a (insert b ({c} : Finset α))).card ≤ 3 := by
  calc (insert a (insert b ({c} : Finset α))).card
      ≤ (insert b ({c} : Finset α)).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({c} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = 3 := by rw [Finset.card_singleton]

lemma card_finset_quad_le {α : Type*} [DecidableEq α] (a b c d : α) :
    (insert a (insert b (insert c ({d} : Finset α)))).card ≤ 4 := by
  calc (insert a (insert b (insert c ({d} : Finset α)))).card
      ≤ (insert b (insert c ({d} : Finset α))).card + 1 := Finset.card_insert_le _ _
    _ ≤ (insert c ({d} : Finset α)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ ({d} : Finset α).card + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
    _ = 4 := by rw [Finset.card_singleton]

lemma insert_empty_finset {α : Type*} [DecidableEq α] (a : α) :
    insert a (∅ : Finset α) = {a} := by
  ext x; simp

omit [DecidableRel H.Adj] in
lemma card_domeSubgraphPlayers {k : ℕ} (hk : 4 ≤ k)
    (V_sub : Finset (Fin m)) (E_sub : Finset (OrdEdge H)) :
    (V_sub.image (domeVert H hk) ∪ E_sub.biUnion (domeEdgeTriple H hk)).card =
      V_sub.card + 3 * E_sub.card := by
  have hdisj : Disjoint (V_sub.image (domeVert H hk)) (E_sub.biUnion (domeEdgeTriple H hk)) := by
    refine Finset.disjoint_left.2 fun p hpV hpB => ?_
    rcases Finset.mem_image.1 hpV with ⟨v, _, rfl⟩
    rcases Finset.mem_biUnion.1 hpB with ⟨e, _, hpE⟩
    unfold domeEdgeTriple at hpE
    rcases Finset.mem_insert.1 hpE with h | h1
    · unfold domeVert domeEdge at h; cases congrArg Prod.fst h
    · rcases Finset.mem_insert.1 h1 with h | h2
      · unfold domeVert domeInc at h; cases congrArg Prod.fst h
      · rw [Finset.mem_singleton] at h2
        unfold domeVert domeInc at h2; cases congrArg Prod.fst h2
  have hE_disj : (E_sub : Set (OrdEdge H)).PairwiseDisjoint (domeEdgeTriple H hk) := by
    intro e₁ _ e₂ _ hne_e
    refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
    unfold domeEdgeTriple at hp1 hp2
    rcases Finset.mem_insert.1 hp1 with rfl | h1 <;>
      rcases Finset.mem_insert.1 hp2 with h2 | h2
    · unfold domeEdge at h2; injection (congrArg Prod.fst h2) with h'; injection h' with he; exact hne_e he
    · rcases Finset.mem_insert.1 h2 with h2 | h2
      · unfold domeEdge domeInc at h2; injection (congrArg Prod.fst h2) with h'; cases h'
      · rw [Finset.mem_singleton] at h2; unfold domeEdge domeInc at h2; injection (congrArg Prod.fst h2) with h'; cases h'
    · rcases Finset.mem_insert.1 h1 with rfl | h1
      · unfold domeEdge domeInc at h2; injection (congrArg Prod.fst h2) with h'; cases h'
      · rw [Finset.mem_singleton] at h1; subst h1; unfold domeEdge domeInc at h2; injection (congrArg Prod.fst h2) with h'; cases h'
    · rcases Finset.mem_insert.1 h1 with rfl | h1 <;>
        rcases Finset.mem_insert.1 h2 with h2 | h2
      · unfold domeInc at h2; injection (congrArg Prod.fst h2) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
      · rw [Finset.mem_singleton] at h2; unfold domeInc at h2; injection (congrArg Prod.fst h2) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
      · rw [Finset.mem_singleton] at h1; subst h1; unfold domeInc at h2; injection (congrArg Prod.fst h2) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
      · rw [Finset.mem_singleton] at h1 h2; subst h1
        unfold domeInc at h2; injection (congrArg Prod.fst h2) with h'; injection h' with h''; exact hne_e (congrArg Prod.fst h'')
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun u v h => by
      unfold domeVert at h; injection (congrArg Prod.fst h)),
    Finset.card_biUnion hE_disj,
    Finset.sum_congr rfl fun e _ => card_domeEdgeTriple H hk e,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- `k ^ 2 ≤ domeKp k` holds for ALL `k : ℕ` (`2 * k^2 ≤ 2 * k + 3 * k * (k - 1)`). -/
lemma sq_le_domeKp (k : ℕ) : k * k ≤ domeKp k := by
  unfold domeKp
  rcases k with _ | _ | c
  · simp
  · simp
  · have hsub : c + 2 - 1 = c + 1 := by omega
    rw [hsub]
    change (c + 2) * (c + 2) ≤ (c + 2) + 3 * ((c + 2) * (c + 1) / 2)
    have hmul : (c + 2) * (c + 1) = 2 * ((c + 2) * (c + 1) / 2) := by
      have heven : Even ((c + 2) * (c + 1)) := by
        rcases Nat.even_or_odd c with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
      rcases heven with ⟨q, hq⟩; omega
    have hstep : (c + 2) * (c + 2) = (c + 2) * (c + 1) + (c + 2) := by ring
    omega

end DomeSharedTop

/-- Parameter `d_g` in Construction 2 (`avgEQ`, `main.tex` L941–949):
`k - 1` for vertex gadgets, `2` for edge and incidence gadgets. -/
def c2DOf {m : ℕ} {H : SimpleGraph (Fin m)} (k : ℕ) (g : CoreKey H) : ℕ :=
  match g with
  | Sum.inl _ => k - 1
  | Sum.inr _ => 2

lemma c2DOf_bounds {m : ℕ} {H : SimpleGraph (Fin m)} {k : ℕ} (hk : 4 ≤ k) (g : CoreKey H) :
    1 ≤ c2DOf k g ∧ domeB0 false (c2DOf k g) + 2 * c2DOf k g + 3 ≤ domeKp k := by
  rcases g with v | _
  · dsimp [c2DOf, domeB0]
    refine ⟨by omega, ?_⟩
    have hsq := sq_le_domeKp k
    have hlin : (k - 1) + 1 + 2 * (k - 1) + 3 = 3 * k + 1 := by omega
    nlinarith
  · dsimp [c2DOf, domeB0]
    have := domeKp_ge hk
    omega

section Construction2AvgEQ

variable {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- Friendship graph `G` of Construction 2 (`avgEQ`, normal domes + subdivision external edges). -/
abbrev c2Graph (k : ℕ) : SimpleGraph (DomePlayer H k) :=
  domeGraph H false (c2DOf k) (c1ExtAdj H) (@c1ExtAdj_symm m H _) k

instance decidableAdj_c2Graph (k : ℕ) : DecidableRel (c2Graph H k).Adj :=
  decidableAdj_domeGraph H false (c2DOf k) (c1ExtAdj H) (@c1ExtAdj_symm m H _) k

/-- Home degree of `(g, 0)` and mid players in `P_g` under `c2Graph`:
- `(g, 0)` has `c2DOf k g` friends in `P_g`, namely `(g, 1 .. c2DOf k g)`, each of degree `2` in `P_g`!
- Every mid player `(g, r)` (`1 ≤ r.val ≤ c2DOf k g`) has `2` friends in `P_g`: `(g, 0)` (degree `c2DOf k g`)
  and `(g, r + c2DOf k g)` (fringe, degree `domeKp k - c2DOf k g - 1`)! -/
lemma c2_home_top_friends {k : ℕ} (hk : 4 ≤ k) (g : CoreKey H) :
    friends (c2Graph H k) (domeHome H k g) (g, domeZero hk) =
      (Finset.univ.filter (fun s : Fin (domeKp k) =>
        1 ≤ s.val ∧ s.val < c2DOf k g + 1)).image (fun s => (g, s)) := by
  rcases c2DOf_bounds (H := H) hk g with ⟨hd, hkp⟩
  ext ⟨g', s⟩
  simp only [friends, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp, hadj⟩
    have hg' : g' = g := (mem_domeHome_iff H k g (g', s)).1 hp
    subst hg'
    unfold c2Graph domeGraph at hadj; dsimp only at hadj
    simp only [↓reduceIte] at hadj
    have htop := (domeLocalAdj_top_iff (pinched := false) hd hkp (r := domeZero hk) rfl).1 hadj
    dsimp [domeB0] at htop
    exact ⟨s, htop, rfl⟩
  · rintro ⟨s', hs', heq⟩
    injection heq with hg' hss; subst hg'; subst hss
    refine ⟨(mem_domeHome_iff H k g _).2 rfl, ?_⟩
    unfold c2Graph domeGraph; dsimp only; simp only [↓reduceIte]
    exact (domeLocalAdj_top_iff (pinched := false) hd hkp (r := domeZero hk) rfl).2 hs'

lemma c2_home_top_deg {k : ℕ} (hk : 4 ≤ k) (g : CoreKey H) :
    (friends (c2Graph H k) (domeHome H k g) (g, domeZero hk)).card = c2DOf k g := by
  rcases c2DOf_bounds (H := H) hk g with ⟨_, hkp⟩
  dsimp [domeB0] at hkp
  rw [c2_home_top_friends H hk g,
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  have hbij : (Finset.univ.filter (fun s : Fin (domeKp k) =>
      1 ≤ s.val ∧ s.val < c2DOf k g + 1)).card = (Finset.Ico 1 (c2DOf k g + 1)).card := by
    refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
    · intro s hs; exact Finset.mem_Ico.2 (Finset.mem_filter.1 hs).2
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro a ha
      rcases Finset.mem_Ico.1 ha with ⟨h1, h2⟩
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  rw [hbij, Nat.card_Ico]; omega

lemma c2_home_mid_friends {k : ℕ} (hk : 4 ≤ k) (g : CoreKey H)
    {r : Fin (domeKp k)} (hr1 : 1 ≤ r.val) (hrd : r.val < c2DOf k g + 1) :
    friends (c2Graph H k) (domeHome H k g) (g, r) =
      insert (g, domeZero hk) {(g, ⟨r.val + c2DOf k g, by
        have := (c2DOf_bounds (H := H) hk g).2; dsimp [domeB0] at this; omega⟩)} := by
  rcases c2DOf_bounds (H := H) hk g with ⟨hd, hkp⟩
  rw [friends_dome_internal H false (c2DOf k) _ _ (domeHome H k g) g hr1]
  ext ⟨g', s⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_domeHome_iff, and_true, Finset.mem_insert, Finset.mem_singleton,
    domeLocalAdj_mid_iff (pinched := false) hd hkp hr1 hrd]
  dsimp [domeB0]
  constructor
  · rintro ⟨t, hs0 | ⟨_, _, hfalse | hsum⟩, heq⟩
    · injection heq with hg' ht; subst hg'; subst ht
      exact Or.inl (congrArg (Prod.mk g) (Fin.ext hs0))
    · cases hfalse
    · injection heq with hg' ht; subst hg'; subst ht
      exact Or.inr (congrArg (Prod.mk g) (Fin.ext hsum))
  · rintro (heq | heq)
    · injection heq with hg' hs0; subst hg'; subst hs0
      exact ⟨domeZero hk, Or.inl rfl, rfl⟩
    · injection heq with hg' hsum
      rw [hg', hsum]
      have hkp' : c2DOf k g + 1 + 2 * c2DOf k g + 3 ≤ domeKp k := by
        simpa [domeB0] using hkp
      refine ⟨⟨r.val + c2DOf k g, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega, Or.inr rfl⟩, rfl⟩

lemma c2_home_mid_deg {k : ℕ} (hk : 4 ≤ k) (g : CoreKey H)
    {r : Fin (domeKp k)} (hr1 : 1 ≤ r.val) (hrd : r.val < c2DOf k g + 1) :
    (friends (c2Graph H k) (domeHome H k g) (g, r)).card = 2 := by
  rw [c2_home_mid_friends H hk g hr1 hrd, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]
  intro h; injection h with _ hf
  have hv := congrArg Fin.val hf
  dsimp [domeZero] at hv; omega

/-- Exact `avgDeg_EQ` in `domeHome H k g` for `(g, 0)`:
- `3 * (k - 1) / k` if `g = Sum.inl v`,
- `2` if `g = Sum.inr _`! -/
lemma c2_home_top_avgDeg {k : ℕ} (hk : 4 ≤ k) (g : CoreKey H) :
    (∑ c ∈ insert (g, domeZero hk) (friends (c2Graph H k) (domeHome H k g) (g, domeZero hk)),
        ((friends (c2Graph H k) (domeHome H k g) c).card : ℚ)) /
      ((insert (g, domeZero hk) (friends (c2Graph H k) (domeHome H k g) (g, domeZero hk))).card : ℚ) =
      match g with
      | Sum.inl _ => (3 * ((k - 1 : ℕ) : ℚ)) / (k : ℚ)
      | Sum.inr _ => 2 := by
  rw [Finset.sum_insert (notMem_friends_self _ _ _), card_insert_friends, c2_home_top_deg H hk g]
  have hsum_f : ∑ c ∈ friends (c2Graph H k) (domeHome H k g) (g, domeZero hk),
      ((friends (c2Graph H k) (domeHome H k g) c).card : ℚ) = 2 * (c2DOf k g : ℚ) := by
    have hconst : ∀ c ∈ friends (c2Graph H k) (domeHome H k g) (g, domeZero hk),
        ((friends (c2Graph H k) (domeHome H k g) c).card : ℚ) = 2 := by
      intro c hc
      rw [c2_home_top_friends H hk g] at hc
      rcases Finset.mem_image.1 hc with ⟨s, hs, rfl⟩
      rcases (Finset.mem_filter.1 hs).2 with ⟨hs1, hsd⟩
      exact_mod_cast (c2_home_mid_deg H hk g hs1 hsd)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, c2_home_top_deg H hk g, nsmul_eq_mul]
    ring
  rw [hsum_f]
  rcases g with v | rest
  · dsimp [c2DOf]
    have hk_eq : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
      exact_mod_cast (show (k - 1) + 1 = k by omega)
    have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    push_cast
    rw [hk_eq]
    ring
  · dsimp [c2DOf]; norm_num

/-- Total degree in the ENTIRE graph `c2Graph H k` of any edge or incidence top player `(Sum.inr rest, 0)`
is `4` (`2` local mid players + `2` external players). -/
lemma c2_nonvert_top_deg_le_four {k : ℕ} (hk : 4 ≤ k)
    (S : Finset (DomePlayer H k)) (rest : OrdEdge H ⊕ (OrdEdge H × Bool)) :
    (friends (c2Graph H k) S (Sum.inr rest, domeZero hk)).card ≤ 4 := by
  rcases c2DOf_bounds (H := H) hk (Sum.inr rest) with ⟨hd, hkp⟩
  dsimp [c2DOf, domeB0] at hkp
  let r1 : Fin (domeKp k) := ⟨1, by omega⟩
  let r2 : Fin (domeKp k) := ⟨2, by omega⟩
  rcases rest with e | ⟨e, side⟩
  · -- Edge top player: neighbors in `G` are a subset of `{(g, 1), (g, 2), b_{e, false}, b_{e, true}}`
    let cand : Finset (DomePlayer H k) :=
      insert (Sum.inr (Sum.inl e), r1)
        (insert (Sum.inr (Sum.inl e), r2)
          (insert (domeInc H hk e false) {domeInc H hk e true}))
    have hsub : friends (c2Graph H k) S (Sum.inr (Sum.inl e), domeZero hk) ⊆ cand := by
      intro ⟨g', s⟩ hq
      have hadj := (Finset.mem_filter.1 hq).2
      unfold c2Graph domeGraph at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inl e) : CoreKey H) = g'
      · subst hgg; simp only [↓reduceIte] at hadj
        have htop := (domeLocalAdj_top_iff (pinched := false) hd hkp (r := domeZero hk) rfl).1 hadj
        dsimp [c2DOf, domeB0] at htop
        have h12 : s = r1 ∨ s = r2 := by
          rcases (show s.val = 1 ∨ s.val = 2 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases h12 with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · simp only [hgg, ↓reduceIte] at hadj
        have hs0 : s = domeZero hk := Fin.ext hadj.2.1
        subst hs0
        rcases hadj.2.2 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
        · cases hh
        · cases hc
        · injection hc with hc'; injection hc' with he_eq; subst he_eq
          cases s₁
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact (Finset.card_le_card hsub).trans (card_finset_quad_le _ _ _ _)
  · -- Incidence top player: neighbors in `G` are a subset of `{(g, 1), (g, 2), v', e'}`
    let cand : Finset (DomePlayer H k) :=
      insert (Sum.inr (Sum.inr (e, side)), r1)
        (insert (Sum.inr (Sum.inr (e, side)), r2)
          (insert (domeVert H hk (edgeEnd e side)) {domeEdge H hk e}))
    have hsub : friends (c2Graph H k) S (Sum.inr (Sum.inr (e, side)), domeZero hk) ⊆ cand := by
      intro ⟨g', s⟩ hq
      have hadj := (Finset.mem_filter.1 hq).2
      unfold c2Graph domeGraph at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inr (e, side)) : CoreKey H) = g'
      · subst hgg; simp only [↓reduceIte] at hadj
        have htop := (domeLocalAdj_top_iff (pinched := false) hd hkp (r := domeZero hk) rfl).1 hadj
        dsimp [c2DOf, domeB0] at htop
        have h12 : s = r1 ∨ s = r2 := by
          rcases (show s.val = 1 ∨ s.val = 2 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases h12 with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · simp only [hgg, ↓reduceIte] at hadj
        have hs0 : s = domeZero hk := Fin.ext hadj.2.1
        subst hs0
        rcases hadj.2.2 with ⟨e₁, s₁, hh, hc⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
        · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
          subst he_eq; subst hs_eq
          rcases hc with rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · cases hc
        · cases hc
    exact (Finset.card_le_card hsub).trans (card_finset_quad_le _ _ _ _)

/-- Under `WeaklyBlocks .avgEQ`, `C` contains NO internal players (`r.val ≥ 1`) of edge or
incidence gadgets (`g = Sum.inr rest`), and NO base players (`r.val ≥ k`) of vertex gadgets! -/
lemma c2_isolation {k : ℕ} (hk : 4 ≤ k) (hm_pad : 2 * domeKp k ≤ m)
    {C : Finset (DomePlayer H k)}
    (hwb : WeaklyBlocks .avgEQ (c2Graph H k) (domeWeight H k) (domeStruct H k) C) :
    (∀ (v : Fin m) (r : Fin (domeKp k)), (Sum.inl v, r) ∈ C → r.val < k) ∧
    (∀ (rest : OrdEdge H ⊕ (OrdEdge H × Bool)) (r : Fin (domeKp k)),
      (Sum.inr rest, r) ∈ C → r.val = 0) := by
  have hbase_disj : ∀ (g : CoreKey H) (r : Fin (domeKp k)),
      domeB0 false (c2DOf k g) ≤ r.val → (g, r) ∉ C := by
    intro g r hr
    rcases c2DOf_bounds (H := H) hk g with ⟨hd, hkp⟩
    exact dome_base_clique_disjoint H hm_pad (Or.inl rfl) hwb g hd hkp r hr
  refine ⟨?_, ?_⟩
  · intro v r hvC
    by_contra hge
    have hb0 : domeB0 false (c2DOf k (Sum.inl v : CoreKey H)) ≤ r.val := by
      dsimp [domeB0, c2DOf]; omega
    exact hbase_disj (Sum.inl v) r hb0 hvC
  · intro rest r hrC
    by_contra hne0
    have hlt3 : r.val < 3 := by
      by_contra hge3
      exact hbase_disj (Sum.inr rest) r (by dsimp [domeB0, c2DOf]; omega) hrC
    have hr1 : 1 ≤ r.val := by omega
    let g : CoreKey H := Sum.inr rest
    have hd_g : c2DOf k g = 2 := rfl
    rcases c2DOf_bounds (H := H) hk g with ⟨hd, hkp⟩
    have hkp22 := domeKp_ge hk
    have hfC_sub : friends (c2Graph H k) C (g, r) ⊆ {(g, domeZero hk)} := by
      rw [friends_dome_internal H false (c2DOf k) _ _ C g hr1]
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨s, hs, rfl⟩
      rcases Finset.mem_filter.1 hs with ⟨_, ⟨hl, hsC⟩⟩
      rcases (domeLocalAdj_mid_iff (pinched := false) hd hkp hr1 (by dsimp [domeB0]; omega)).1 hl
        with hs0 | ⟨hs_b0, _, _⟩
      · exact Finset.mem_singleton.2 (congrArg (Prod.mk g) (Fin.ext hs0))
      · exact False.elim (hbase_disj g s hs_b0 hsC)
    have hC_deg_le4 : ∀ c ∈ insert (g, r) (friends (c2Graph H k) C (g, r)),
        (friends (c2Graph H k) C c).card ≤ 4 := by
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hcf
      · exact (Finset.card_le_card hfC_sub).trans (by simp)
      · rw [Finset.mem_singleton.1 (hfC_sub hcf)]
        exact c2_nonvert_top_deg_le_four H hk C rest
    -- Compute `avgDeg_EQ` in `P_g` on `(g, r)`
    let frIdx : Fin (domeKp k) := ⟨r.val + 2, by omega⟩
    have hfr_deg : (friends (c2Graph H k) (domeHome H k g) (g, frIdx)).card = domeKp k - 3 := by
      have hlo : domeB0 false (c2DOf k g) ≤ frIdx.val := by dsimp [domeB0, frIdx]; omega
      have hhi : frIdx.val < domeB0 false (c2DOf k g) + c2DOf k g := by dsimp [domeB0, frIdx]; omega
      rw [dome_base_player_deg H false (c2DOf k) _ _ (domeHome H k g) g hd hkp hlo
        ((mem_domeHome_iff H k g _).2 rfl)]
      have hSB_P : (baseIdxSet false (domeKp k) (c2DOf k g)).filter
          (fun t => (g, t) ∈ domeHome H k g) = baseIdxSet false (domeKp k) (c2DOf k g) := by
        ext t; simp [mem_domeHome_iff]
      have hfr_in : frIdx ∈ fringeIdxSet false (domeKp k) (c2DOf k g) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo, hhi⟩
      have hp_in : (g, fringePartnerIdx false (domeKp k) (c2DOf k g) frIdx) ∈ domeHome H k g :=
        (mem_domeHome_iff H k g _).2 rfl
      rw [hSB_P, card_baseIdxSet (by dsimp [domeB0]; omega)]
      simp only [hfr_in, hp_in, and_self, ↓reduceIte]
      dsimp [domeB0]; omega
    have hfP_eq : friends (c2Graph H k) (domeHome H k g) (g, r) =
        insert (g, domeZero hk) {(g, frIdx)} := c2_home_mid_friends H hk g hr1 (by omega)
    have hlt_u : util .avgEQ (c2Graph H k) (domeWeight H k) C (g, r) <
        util .avgEQ (c2Graph H k) (domeWeight H k) (domeHome H k g) (g, r) := by
      refine dome_util_lt_of_avgDeg_drop H (by omega) hm_pad hrC
        (by rw [c2_home_mid_deg H hk g hr1 (by omega)]; omega)
        (fun c hc => by
          rw [hfP_eq] at hc
          rcases Finset.mem_insert.1 hc with rfl | hcf
          · rw [c2_home_top_deg H hk g]; omega
          · rw [Finset.mem_singleton.1 hcf, hfr_deg]; omega)
        (Or.inl rfl) ?_ (fun h => by cases h)
      intro _
      change ((∑ c ∈ insert (g, r) (friends (c2Graph H k) C (g, r)),
          ((friends (c2Graph H k) C c).card : ℚ)) /
        ((insert (g, r) (friends (c2Graph H k) C (g, r))).card : ℚ)) + 1 / (domeKp k : ℚ) ≤
        (∑ c ∈ insert (g, r) (friends (c2Graph H k) (domeHome H k g) (g, r)),
          ((friends (c2Graph H k) (domeHome H k g) c).card : ℚ)) /
        ((insert (g, r) (friends (c2Graph H k) (domeHome H k g) (g, r))).card : ℚ)
      let TC := insert (g, r) (friends (c2Graph H k) C (g, r))
      have hTC_pos : (0 : ℚ) < (TC.card : ℚ) := by
        exact_mod_cast (Finset.card_pos.2 ⟨(g, r), Finset.mem_insert_self _ _⟩)
      have hC_ub : (∑ c ∈ TC, ((friends (c2Graph H k) C c).card : ℚ)) / (TC.card : ℚ) ≤ 4 := by
        rw [div_le_iff₀ hTC_pos]
        have hs : ∑ c ∈ TC, ((friends (c2Graph H k) C c).card : ℚ) ≤ ∑ _c ∈ TC, (4 : ℚ) :=
          Finset.sum_le_sum fun c hc => by exact_mod_cast (hC_deg_le4 c hc)
        simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs
      have h0_ne_fr : (g, domeZero hk) ≠ (g, frIdx) := by
        intro h; have hv := congrArg (fun p => p.2.val) h; dsimp [domeZero, frIdx] at hv; omega
      have hP_sum : ∑ c ∈ insert (g, r) (friends (c2Graph H k) (domeHome H k g) (g, r)),
          ((friends (c2Graph H k) (domeHome H k g) c).card : ℚ) = ((domeKp k : ℚ) + 1) := by
        rw [Finset.sum_insert (notMem_friends_self _ _ _),
          c2_home_mid_deg H hk g hr1 (by omega),
          hfP_eq, Finset.sum_insert (by simpa using h0_ne_fr), Finset.sum_singleton,
          c2_home_top_deg H hk g, hfr_deg, hd_g]
        rw [Nat.cast_sub (by omega : 3 ≤ domeKp k)]
        push_cast; ring
      rw [hP_sum, card_insert_friends _ (domeHome H k g), c2_home_mid_deg H hk g hr1 (by omega)]
      have hkp_q : (22 : ℚ) ≤ (domeKp k : ℚ) := by exact_mod_cast hkp22
      have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      push_cast; linarith
    have hu_ge := hwb.1 (g, r) hrC
    change util _ _ _ C (g, r) ≥ util _ _ _ (domeHome H k g) (g, r) at hu_ge
    linarith

/-- Pure-`ℚ` vertex degree inequality (`main.tex` L1031–1037):
When `4 ≤ k` and `a ≤ k - 2`, for every `ℓ : ℕ`:
`(3 * a + 2 * ℓ) / (1 + a + ℓ) + 1 / domeKp k ≤ (3 * (k - 1)) / k`! -/
private lemma c2_vert_avgDeg_drop_ineq {k a ℓ : ℕ} (hk : 4 ≤ k) (ha : a ≤ k - 2) :
    ((3 * (a : ℚ) + 2 * (ℓ : ℚ)) / (1 + (a : ℚ) + (ℓ : ℚ))) + 1 / (domeKp k : ℚ) ≤
      (3 * ((k - 1 : ℕ) : ℚ)) / (k : ℚ) := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have ha_q : (a : ℚ) ≤ (k : ℚ) - 2 := by
    have hnat : a + 2 ≤ k := by omega
    have hq : (a : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast hnat
    linarith
  have hℓ_q : (0 : ℚ) ≤ (ℓ : ℚ) := Nat.cast_nonneg _
  have hk1_eq : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hk1_eq]
  have hden1_pos : (0 : ℚ) < 1 + (a : ℚ) + (ℓ : ℚ) := by positivity
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hsq_le : (k : ℚ) ^ 2 ≤ (domeKp k : ℚ) := by
    have h := sq_le_domeKp k
    have hq : (k : ℚ) * (k : ℚ) ≤ (domeKp k : ℚ) := by exact_mod_cast h
    nlinarith
  have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 / ((k : ℚ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hsq_le
  suffices hmain : ((3 * (a : ℚ) + 2 * (ℓ : ℚ)) / (1 + (a : ℚ) + (ℓ : ℚ))) + 1 / ((k : ℚ) ^ 2) ≤
      (3 * ((k : ℚ) - 1)) / (k : ℚ) by linarith
  rw [div_add_div _ _ (ne_of_gt hden1_pos) (ne_of_gt (sq_pos_of_pos hk_pos)),
    div_le_div_iff₀ (mul_pos hden1_pos (sq_pos_of_pos hk_pos)) hk_pos]
  -- Cross-multiplied polynomial difference:
  -- `(3*(k - 1)) * ((1 + a + ℓ) * k^2) - ((3*a + 2*ℓ)*k^2 + (1 + a + ℓ)) * k`
  -- `= k^3 * (3*(k - 2 - a) + 3) + k^2 * ((k - 3)*ℓ) - k*(1 + a + ℓ)`
  -- `≥ 3*k^3 + k^2*ℓ - k*(k - 1 + ℓ) = 3*k^3 - k^2 + k + (k^2 - k)*ℓ > 0`!
  have hdiff : 0 ≤ (3 * ((k : ℚ) - 1)) * ((1 + (a : ℚ) + (ℓ : ℚ)) * (k : ℚ) ^ 2) -
      ((3 * (a : ℚ) + 2 * (ℓ : ℚ)) * (k : ℚ) ^ 2 + (1 + (a : ℚ) + (ℓ : ℚ))) * (k : ℚ) := by
    have hid : (3 * ((k : ℚ) - 1)) * ((1 + (a : ℚ) + (ℓ : ℚ)) * (k : ℚ) ^ 2) -
        ((3 * (a : ℚ) + 2 * (ℓ : ℚ)) * (k : ℚ) ^ 2 + (1 + (a : ℚ) + (ℓ : ℚ))) * (k : ℚ) =
        (3 * (k : ℚ) ^ 2 + (k : ℚ)) * ((k : ℚ) - 2 - (a : ℚ)) +
        (2 * (k : ℚ) ^ 2 + (k : ℚ)) +
        ((k : ℚ) ^ 2 * ((k : ℚ) - 3) - (k : ℚ)) * (ℓ : ℚ) := by ring
    rw [hid]
    have ht1 : 0 ≤ (3 * (k : ℚ) ^ 2 + (k : ℚ)) * ((k : ℚ) - 2 - (a : ℚ)) :=
      mul_nonneg (by positivity) (by linarith)
    have ht2 : 0 ≤ 2 * (k : ℚ) ^ 2 + (k : ℚ) := by positivity
    have ht3 : 0 ≤ ((k : ℚ) ^ 2 * ((k : ℚ) - 3) - (k : ℚ)) * (ℓ : ℚ) := by
      refine mul_nonneg ?_ hℓ_q
      have hk2 : 16 ≤ (k : ℚ) ^ 2 := by nlinarith
      nlinarith
    linarith
  linarith

/-- **Main Correctness Theorem for Construction 2 (`avgEQ`):**
For `4 ≤ k` and `2 * domeKp k ≤ m`, `HasClique H k` iff `domeStruct H k` is NOT strictly
core-stable in `c2Graph H k` under `avgEQ`! -/
theorem c2_avgEQ_hasClique_iff_not_strictlyCoreStable
    {k : ℕ} (hk : 4 ≤ k) (hm_pad : 2 * domeKp k ≤ m) :
    HasClique H k ↔
      ¬ IsStrictlyCoreStable .avgEQ (c2Graph H k) (domeWeight H k) (domeStruct H k) := by
  constructor
  · -- `(⇒)` Given a `k`-clique `K`, construct `C_wit = K.image domeVert ∪ EK.biUnion domeEdgeTriple`!
    rintro ⟨K, hK_card, hK_clq⟩
    unfold IsStrictlyCoreStable
    push Not
    let EK : Finset (OrdEdge H) := Finset.univ.filter (fun e => e.1.1 ∈ K ∧ e.1.2 ∈ K)
    have hEK_card : EK.card = k * (k - 1) / 2 := by
      rw [card_ordEdges_of_isClique H hK_clq, hK_card]
    let C_wit : Finset (DomePlayer H k) :=
      K.image (domeVert H hk) ∪ EK.biUnion (domeEdgeTriple H hk)
    have hC_card : C_wit.card = domeKp k := by
      rw [card_domeSubgraphPlayers H hk K EK, hK_card, hEK_card]
      rfl
    -- Every `p ∈ C_wit` has `p.2 = domeZero hk`!
    have hC_zero : ∀ p ∈ C_wit, p.2 = domeZero hk := by
      intro p hp
      rcases Finset.mem_union.1 hp with hpV | hpB
      · rcases Finset.mem_image.1 hpV with ⟨v, _, rfl⟩; rfl
      · rcases Finset.mem_biUnion.1 hpB with ⟨e, _, hpE⟩
        unfold domeEdgeTriple at hpE
        rcases Finset.mem_insert.1 hpE with rfl | h1
        · rfl
        · rcases Finset.mem_insert.1 h1 with rfl | h2
          · rfl
          · rw [Finset.mem_singleton] at h2; subst h2; rfl
    -- Exact friend sets in `C_wit`:
    -- 1. `domeEdge H hk e` (`e ∈ EK`): `{domeInc e false, domeInc e true}` (size `2`).
    -- 2. `domeInc H hk e s` (`e ∈ EK`): `{domeVert (edgeEnd e s), domeEdge e}` (size `2`).
    -- 3. `domeVert H hk v` (`v ∈ K`): `{(e, s) | edgeEnd e s = v ∧ e ∈ EK}.image domeInc` (size `k - 1`).
    have hf_edge : ∀ e ∈ EK, friends (c2Graph H k) C_wit (domeEdge H hk e) =
        insert (domeInc H hk e false) {domeInc H hk e true} := by
      intro e he
      ext q
      simp only [friends, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hqC, hadj⟩
        rcases q with ⟨g', r'⟩
        have hr0 : r' = domeZero hk := hC_zero _ hqC
        subst hr0
        unfold c2Graph domeGraph domeEdge at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inr (Sum.inl e) : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
        · simp only [hgg, ↓reduceIte] at hadj
          rcases hadj.2.2 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · cases hh
          · cases hc
          · injection hc with hc'; injection hc' with he_eq; subst he_eq
            cases s₁ <;> simp [domeInc]
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩), ?_⟩
          unfold c2Graph domeGraph domeEdge domeInc; dsimp only
          have hne : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, false)) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inr ⟨e, false, rfl, Or.inr rfl⟩
        · refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩), ?_⟩
          unfold c2Graph domeGraph domeEdge domeInc; dsimp only
          have hne : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, true)) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inr ⟨e, true, rfl, Or.inr rfl⟩
    have hf_inc : ∀ e ∈ EK, ∀ s : Bool, friends (c2Graph H k) C_wit (domeInc H hk e s) =
        insert (domeVert H hk (edgeEnd e s)) {domeEdge H hk e} := by
      intro e he s
      rcases (Finset.mem_filter.1 he).2 with ⟨h1K, h2K⟩
      have hendK : edgeEnd e s ∈ K := by cases s <;> simp [edgeEnd, h1K, h2K]
      ext q
      simp only [friends, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hqC, hadj⟩
        rcases q with ⟨g', r'⟩
        have hr0 : r' = domeZero hk := hC_zero _ hqC
        subst hr0
        unfold c2Graph domeGraph domeInc at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inr (Sum.inr (e, s)) : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
        · simp only [hgg, ↓reduceIte] at hadj
          rcases hadj.2.2 with ⟨e₁, s₁, hh, hc⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
            subst he_eq; subst hs_eq
            rcases hc with rfl | rfl <;> simp [domeVert, domeEdge]
          · cases hc
          · cases hc
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hendK), ?_⟩
          unfold c2Graph domeGraph domeInc domeVert; dsimp only
          have hne : (Sum.inr (Sum.inr (e, s)) : CoreKey H) ≠ Sum.inl (edgeEnd e s) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inl ⟨e, s, rfl, Or.inl rfl⟩
        · refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_insert_self _ _⟩), ?_⟩
          unfold c2Graph domeGraph domeInc domeEdge; dsimp only
          have hne : (Sum.inr (Sum.inr (e, s)) : CoreKey H) ≠ Sum.inr (Sum.inl e) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inl ⟨e, s, rfl, Or.inr rfl⟩
    have hf_vert : ∀ v ∈ K, friends (c2Graph H k) C_wit (domeVert H hk v) =
        (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
          edgeEnd ps.1 ps.2 = v ∧ ps.1 ∈ EK)).image (fun ps => domeInc H hk ps.1 ps.2) := by
      intro v hv
      ext q
      simp only [friends, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hqC, hadj⟩
        rcases q with ⟨g', r'⟩
        have hr0 : r' = domeZero hk := hC_zero _ hqC
        subst hr0
        unfold c2Graph domeGraph domeVert at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inl v : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
        · simp only [hgg, ↓reduceIte] at hadj
          rcases hadj.2.2 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · cases hh
          · injection hc with hv_eq; subst hv_eq
            -- `(Sum.inr (Sum.inr (e₁, s₁)), 0) ∈ C_wit` implies `e₁ ∈ EK`!
            have he₁_EK : e₁ ∈ EK := by
              rcases Finset.mem_union.1 hqC with hV | hB
              · rcases Finset.mem_image.1 hV with ⟨_, _, h⟩; unfold domeVert at h; cases congrArg Prod.fst h
              · rcases Finset.mem_biUnion.1 hB with ⟨e', he'EK, hpE⟩
                unfold domeEdgeTriple at hpE
                rcases Finset.mem_insert.1 hpE with h | h1
                · unfold domeEdge at h; injection (congrArg Prod.fst h) with h'; cases h'
                · rcases Finset.mem_insert.1 h1 with h | h2
                  · unfold domeInc at h; injection (congrArg Prod.fst h) with h'; injection h' with h''
                    have heq : e₁ = e' := congrArg Prod.fst h''; rwa [heq]
                  · rw [Finset.mem_singleton] at h2; unfold domeInc at h2
                    injection (congrArg Prod.fst h2) with h'; injection h' with h''
                    have heq : e₁ = e' := congrArg Prod.fst h''; rwa [heq]
            exact ⟨(e₁, s₁), ⟨rfl, he₁_EK⟩, rfl⟩
          · cases hc
      · rintro ⟨⟨e, s⟩, ⟨hend, heEK⟩, rfl⟩
        have hbC : domeInc H hk e s ∈ C_wit := by
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, heEK, ?_⟩)
          cases s
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        refine ⟨hbC, ?_⟩
        unfold c2Graph domeGraph domeVert domeInc; dsimp only
        have hne : (Sum.inl v : CoreKey H) ≠ Sum.inr (Sum.inr (e, s)) := by simp
        simp only [hne, ↓reduceIte, domeZero, true_and]
        exact Or.inr ⟨e, s, rfl, Or.inl (congrArg Sum.inl hend.symm)⟩
    have hf_vert_card : ∀ v ∈ K, (friends (c2Graph H k) C_wit (domeVert H hk v)).card = k - 1 := by
      intro v hvK
      rw [hf_vert v hvK, Finset.card_image_of_injective _ (fun a b h => by
        unfold domeInc at h; injection (congrArg Prod.fst h) with h'; injection h')]
      have hbij : (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
          edgeEnd ps.1 ps.2 = v ∧ ps.1 ∈ EK)).card = (K.erase v).card := by
        refine Finset.card_bij (fun ps _ => edgeEnd ps.1 (!ps.2)) ?_ ?_ ?_
        · intro ⟨e, s⟩ hps
          rcases (Finset.mem_filter.1 hps).2 with ⟨hend, heEK⟩
          rcases (Finset.mem_filter.1 heEK).2 with ⟨h1K, h2K⟩
          refine Finset.mem_erase.2 ⟨hend ▸ edgeEnd_ne e s, ?_⟩
          cases s <;> simp [edgeEnd, h1K, h2K]
        · intro ⟨e₁, s₁⟩ hps₁ ⟨e₂, s₂⟩ hps₂ heq_o
          have hend₁ := (Finset.mem_filter.1 hps₁).2.1
          have hend₂ := (Finset.mem_filter.1 hps₂).2.1
          cases s₁ <;> cases s₂
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            exact Prod.ext (Subtype.ext (Prod.ext (hend₁.trans hend₂.symm) heq_o)) rfl
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            have hlt2 := e₂.2.1; rw [← heq_o, hend₂, ← hend₁] at hlt2
            exact False.elim (lt_asymm e₁.2.1 hlt2)
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            have hlt2 := e₂.2.1; rw [hend₂, ← hend₁, ← heq_o] at hlt2
            exact False.elim (lt_asymm e₁.2.1 hlt2)
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            exact Prod.ext (Subtype.ext (Prod.ext heq_o (hend₁.trans hend₂.symm))) rfl
        · intro u hu
          rcases Finset.mem_erase.1 hu with ⟨huv, huK⟩
          have hadj_uv : H.Adj u v := hK_clq huK hvK huv
          by_cases hlt : u < v
          · let e : OrdEdge H := ⟨(u, v), hlt, hadj_uv⟩
            exact ⟨(e, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, huK, hvK⟩⟩, rfl⟩
          · have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
            let e : OrdEdge H := ⟨(v, u), hgt, hadj_uv.symm⟩
            exact ⟨(e, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hvK, huK⟩⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem hvK, hK_card]
    have hf_edge_card : ∀ e ∈ EK, (friends (c2Graph H k) C_wit (domeEdge H hk e)).card = 2 := by
      intro e he
      rw [hf_edge e he, Finset.card_insert_of_notMem (by simp [domeInc]), Finset.card_singleton]
    have hf_inc_card : ∀ e ∈ EK, ∀ s : Bool, (friends (c2Graph H k) C_wit (domeInc H hk e s)).card = 2 := by
      intro e he s
      rw [hf_inc e he s, Finset.card_insert_of_notMem (by simp [domeVert, domeEdge]), Finset.card_singleton]
    -- Helper comparing `util .avgEQ` in `C_wit` vs `domeHome` via `avg_val_eq_of_subset` + `c2_home_top_avgDeg`!
    have hutil_cmp : ∀ p ∈ C_wit,
        (∀ e ∈ EK, ∀ s : Bool, p = domeInc H hk e s →
          util .avgEQ (c2Graph H k) (domeWeight H k) C_wit p >
            util .avgEQ (c2Graph H k) (domeWeight H k) ((domeStruct H k).home p) p) ∧
        util .avgEQ (c2Graph H k) (domeWeight H k) C_wit p ≥
          util .avgEQ (c2Graph H k) (domeWeight H k) ((domeStruct H k).home p) p := by
      intro p hp
      have hsub_C : insert p (friends (c2Graph H k) C_wit p) ⊆ C_wit := by
        intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hcf
        · exact hp
        · exact (Finset.mem_filter.1 hcf).1
      have hp_home : p ∈ domeHome H k p.1 := (mem_domeHome_iff H k p.1 p).2 rfl
      have hsub_P : insert p (friends (c2Graph H k) (domeHome H k p.1) p) ⊆ domeHome H k p.1 := by
        intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hcf
        · exact hp_home
        · exact (Finset.mem_filter.1 hcf).1
      rcases Finset.mem_union.1 hp with hpV | hpB
      · rcases Finset.mem_image.1 hpV with ⟨v, hvK, rfl⟩
        refine ⟨(fun e _ s h => by unfold domeVert domeInc at h; cases congrArg Prod.fst h), ?_⟩
        have hsub_P' : insert (domeVert H hk v)
            (friends (c2Graph H k) (domeHome H k (Sum.inl v)) (domeVert H hk v)) ⊆
            domeHome H k (Sum.inl v) := hsub_P
        change avgFriendsSelf _ C_wit (domeVert H hk v) ≥
          avgFriendsSelf _ (domeHome H k (Sum.inl v)) (domeVert H hk v)
        unfold avgFriendsSelf
        rw [avg_val_eq_of_subset _ hsub_C ⟨_, Finset.mem_insert_self _ _⟩,
          avg_val_eq_of_subset _ hsub_P' ⟨_, Finset.mem_insert_self _ _⟩,
          hC_card, card_domeHome]
        have havg_C : (∑ c ∈ insert (domeVert H hk v) (friends (c2Graph H k) C_wit (domeVert H hk v)),
            ((friends (c2Graph H k) C_wit c).card : ℚ)) /
            ((insert (domeVert H hk v) (friends (c2Graph H k) C_wit (domeVert H hk v))).card : ℚ) =
            (3 * ((k - 1 : ℕ) : ℚ)) / (k : ℚ) := by
          rw [Finset.sum_insert (notMem_friends_self _ _ _), card_insert_friends, hf_vert_card v hvK]
          have hconst : ∀ c ∈ friends (c2Graph H k) C_wit (domeVert H hk v),
              ((friends (c2Graph H k) C_wit c).card : ℚ) = 2 := by
            intro c hc
            rw [hf_vert v hvK] at hc
            rcases Finset.mem_image.1 hc with ⟨⟨e, s⟩, hps, rfl⟩
            exact_mod_cast (hf_inc_card e (Finset.mem_filter.1 hps).2.2 s)
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hf_vert_card v hvK, nsmul_eq_mul]
          have hk_eq : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
            exact_mod_cast (show (k - 1) + 1 = k by omega)
          push_cast; rw [hk_eq]; ring
        have havg_P := c2_home_top_avgDeg H hk (Sum.inl v)
        dsimp only at havg_P
        unfold domeVert at havg_C ⊢
        rw [havg_C, havg_P]
      · rcases Finset.mem_biUnion.1 hpB with ⟨e, heEK, hpE⟩
        rcases (Finset.mem_filter.1 heEK).2 with ⟨h1K, h2K⟩
        unfold domeEdgeTriple at hpE
        rcases Finset.mem_insert.1 hpE with rfl | h1
        · -- `domeEdge H hk e`: exact tie `2 = 2`!
          refine ⟨(fun e' _ s h => by unfold domeEdge domeInc at h; injection (congrArg Prod.fst h) with h'; cases h'), ?_⟩
          have hsub_P' : insert (domeEdge H hk e)
              (friends (c2Graph H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk e)) ⊆
              domeHome H k (Sum.inr (Sum.inl e)) := hsub_P
          change avgFriendsSelf _ C_wit (domeEdge H hk e) ≥
            avgFriendsSelf _ (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk e)
          unfold avgFriendsSelf
          rw [avg_val_eq_of_subset _ hsub_C ⟨_, Finset.mem_insert_self _ _⟩,
            avg_val_eq_of_subset _ hsub_P' ⟨_, Finset.mem_insert_self _ _⟩,
            hC_card, card_domeHome]
          have havg_C : (∑ c ∈ insert (domeEdge H hk e) (friends (c2Graph H k) C_wit (domeEdge H hk e)),
              ((friends (c2Graph H k) C_wit c).card : ℚ)) /
              ((insert (domeEdge H hk e) (friends (c2Graph H k) C_wit (domeEdge H hk e))).card : ℚ) = 2 := by
            rw [Finset.sum_insert (notMem_friends_self _ _ _), card_insert_friends,
              hf_edge_card e heEK, hf_edge e heEK,
              Finset.sum_insert (by simp [domeInc]), Finset.sum_singleton,
              hf_inc_card e heEK false, hf_inc_card e heEK true]
            norm_num
          have havg_P := c2_home_top_avgDeg H hk (Sum.inr (Sum.inl e))
          dsimp only at havg_P
          unfold domeEdge at havg_C ⊢
          rw [havg_C, havg_P]
        · -- `domeInc H hk e s`: strict improvement `(k + 3) / 3 > 2` (since `k ≥ 4`)!
          have hs_eq : ∃ s : Bool, p = domeInc H hk e s := by
            rcases Finset.mem_insert.1 h1 with rfl | h2
            · exact ⟨false, rfl⟩
            · rw [Finset.mem_singleton] at h2; exact ⟨true, h2⟩
          rcases hs_eq with ⟨s, rfl⟩
          have hsub_P' : insert (domeInc H hk e s)
              (friends (c2Graph H k) (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk e s)) ⊆
              domeHome H k (Sum.inr (Sum.inr (e, s))) := hsub_P
          have hendK : edgeEnd e s ∈ K := by cases s <;> simp [edgeEnd, h1K, h2K]
          have hstrict : util .avgEQ (c2Graph H k) (domeWeight H k) C_wit (domeInc H hk e s) >
              util .avgEQ (c2Graph H k) (domeWeight H k) ((domeStruct H k).home (domeInc H hk e s)) (domeInc H hk e s) := by
            change avgFriendsSelf _ C_wit (domeInc H hk e s) >
              avgFriendsSelf _ (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk e s)
            unfold avgFriendsSelf
            rw [avg_val_eq_of_subset _ hsub_C ⟨_, Finset.mem_insert_self _ _⟩,
              avg_val_eq_of_subset _ hsub_P' ⟨_, Finset.mem_insert_self _ _⟩,
              hC_card, card_domeHome]
            have havg_C' : (∑ c ∈ insert (domeInc H hk e s) (friends (c2Graph H k) C_wit (domeInc H hk e s)),
                ((friends (c2Graph H k) C_wit c).card : ℚ)) /
                ((insert (domeInc H hk e s) (friends (c2Graph H k) C_wit (domeInc H hk e s))).card : ℚ) =
                (((k - 1 : ℕ) : ℚ) + 4) / 3 := by
              rw [Finset.sum_insert (notMem_friends_self _ _ _), card_insert_friends,
                hf_inc_card e heEK s, hf_inc e heEK s,
                Finset.sum_insert (by simp [domeVert, domeEdge]), Finset.sum_singleton,
                hf_vert_card (edgeEnd e s) hendK, hf_edge_card e heEK]
              push_cast; ring
            have havg_P := c2_home_top_avgDeg H hk (Sum.inr (Sum.inr (e, s)))
            dsimp only at havg_P
            unfold domeInc at havg_C' ⊢
            rw [havg_C', havg_P]
            have hk1_ge3 : (3 : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 3 ≤ k - 1 by omega)
            have hn_pos : (0 : ℚ) < (Fintype.card (DomePlayer H k) : ℚ) + 1 := by positivity
            have hgt_deg : (2 : ℚ) < (((k - 1 : ℕ) : ℚ) + 4) / 3 := by linarith
            have hmul := mul_lt_mul_of_pos_left hgt_deg hn_pos
            linarith
          exact ⟨fun _ _ _ _ => hstrict, le_of_lt hstrict⟩
    have hEK_ne : EK.Nonempty := Finset.card_pos.1 (by
      rw [hEK_card]
      have h3 : 3 ≤ k - 1 := by omega
      have h12 : 12 ≤ k * (k - 1) := by nlinarith
      omega)
    rcases hEK_ne with ⟨e₀, he₀⟩
    have hb₀_in : domeInc H hk e₀ false ∈ C_wit :=
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e₀, he₀,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
    exact ⟨C_wit, fun p hp => (hutil_cmp p hp).2,
      domeInc H hk e₀ false, hb₀_in, (hutil_cmp _ hb₀_in).1 e₀ he₀ false rfl⟩
  · -- `(⇐)` Given `WeaklyBlocks .avgEQ`, extract a `k`-clique via `c2_isolation` + Claim 3.6 + `obs_clique`!
    intro hnot_st
    unfold IsStrictlyCoreStable at hnot_st
    push Not at hnot_st
    rcases hnot_st with ⟨C, hwb⟩
    rcases c2_isolation H hk hm_pad hwb with ⟨hV_iso, hEB_iso⟩
    have hkp22 := domeKp_ge hk
    -- Friends of `domeEdge H hk e` in `C` are a subset of `{domeInc e false, domeInc e true}`!
    have hfC_edge_sub : ∀ e : OrdEdge H,
        friends (c2Graph H k) C (domeEdge H hk e) ⊆
          insert (domeInc H hk e false) {domeInc H hk e true} := by
      intro e ⟨g', r'⟩ hq
      rcases Finset.mem_filter.1 hq with ⟨hqC, hadj⟩
      unfold c2Graph domeGraph domeEdge at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inl e) : CoreKey H) = g'
      · subst hgg
        have hr0 := hEB_iso (Sum.inl e) r' hqC
        have hreq : r' = domeZero hk := Fin.ext hr0
        subst hreq; simp only [↓reduceIte] at hadj
        exact False.elim (domeLocalAdj_irrefl _ hadj)
      · simp only [hgg, ↓reduceIte] at hadj
        have hreq : r' = domeZero hk := Fin.ext hadj.2.1
        subst hreq
        rcases hadj.2.2 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
        · cases hh
        · cases hc
        · injection hc with hc'; injection hc' with he_eq; subst he_eq
          cases s₁ <;> simp [domeInc]
    -- Friends of `domeInc H hk e s` in `C` are a subset of `{domeVert (edgeEnd e s), domeEdge e}`!
    have hfC_inc_sub : ∀ (e : OrdEdge H) (s : Bool),
        friends (c2Graph H k) C (domeInc H hk e s) ⊆
          insert (domeVert H hk (edgeEnd e s)) {domeEdge H hk e} := by
      intro e s ⟨g', r'⟩ hq
      rcases Finset.mem_filter.1 hq with ⟨hqC, hadj⟩
      unfold c2Graph domeGraph domeInc at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inr (e, s)) : CoreKey H) = g'
      · subst hgg
        have hr0 := hEB_iso (Sum.inr (e, s)) r' hqC
        have hreq : r' = domeZero hk := Fin.ext hr0
        subst hreq; simp only [↓reduceIte] at hadj
        exact False.elim (domeLocalAdj_irrefl _ hadj)
      · simp only [hgg, ↓reduceIte] at hadj
        have hreq : r' = domeZero hk := Fin.ext hadj.2.1
        subst hreq
        rcases hadj.2.2 with ⟨e₁, s₁, hh, hc⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
        · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
          subst he_eq; subst hs_eq
          rcases hc with rfl | rfl <;> simp [domeVert, domeEdge]
        · cases hc
        · cases hc
    -- Hence every `domeEdge` and `domeInc` has `≤ 2` friends in `C`!
    have hfC_edge_le2 : ∀ e : OrdEdge H, (friends (c2Graph H k) C (domeEdge H hk e)).card ≤ 2 := by
      intro e
      exact (Finset.card_le_card (hfC_edge_sub e)).trans
        (by rw [Finset.card_insert_of_notMem (by simp [domeInc]), Finset.card_singleton])
    have hfC_inc_le2 : ∀ (e : OrdEdge H) (s : Bool),
        (friends (c2Graph H k) C (domeInc H hk e s)).card ≤ 2 := by
      intro e s
      exact (Finset.card_le_card (hfC_inc_sub e s)).trans
        (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge]), Finset.card_singleton])
    -- **Claim 3.6 (`clm:dome-min-degree`)**: If `domeEdge H hk e ∈ C`, then
    -- `{domeInc e false, domeInc e true, domeVert e.1.1, domeVert e.1.2} ⊆ C` AND `C.card ≤ domeKp k`!
    have hclm_edge : ∀ e : OrdEdge H, domeEdge H hk e ∈ C →
        domeInc H hk e false ∈ C ∧ domeInc H hk e true ∈ C ∧
        domeVert H hk e.1.1 ∈ C ∧ domeVert H hk e.1.2 ∈ C ∧ C.card ≤ domeKp k := by
      intro e heC
      -- First show all elements of `insert (domeEdge e) (friends C (domeEdge e))` have degree `2`,
      -- AND `(friends C (domeEdge e)).card = 2`!
      have hall2 : (friends (c2Graph H k) C (domeEdge H hk e)).card = 2 ∧
          ∀ c ∈ friends (c2Graph H k) C (domeEdge H hk e),
            (friends (c2Graph H k) C c).card = 2 := by
        by_contra hnot
        have hlt_u : util .avgEQ (c2Graph H k) (domeWeight H k) C (domeEdge H hk e) <
            util .avgEQ (c2Graph H k) (domeWeight H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk e) := by
          refine dome_util_lt_of_avgDeg_drop H (by omega) hm_pad heC
            (by rw [c2_home_top_deg H hk (Sum.inr (Sum.inl e))]; dsimp [c2DOf]; omega)
            (fun c hc => by
              rw [c2_home_top_friends H hk (Sum.inr (Sum.inl e))] at hc
              rcases Finset.mem_image.1 hc with ⟨s, hs, rfl⟩
              rcases (Finset.mem_filter.1 hs).2 with ⟨hs1, hsd⟩
              rw [c2_home_mid_deg H hk _ hs1 hsd]; omega)
            (Or.inl rfl) ?_ (fun h => by cases h)
          intro _
          have havg_P := c2_home_top_avgDeg H hk (Sum.inr (Sum.inl e))
          dsimp only at havg_P
          unfold c2Graph at havg_P
          rw [havg_P]
          change ((∑ c ∈ insert (domeEdge H hk e) (friends (c2Graph H k) C (domeEdge H hk e)),
              ((friends (c2Graph H k) C c).card : ℚ)) /
            ((insert (domeEdge H hk e) (friends (c2Graph H k) C (domeEdge H hk e))).card : ℚ)) +
              1 / (domeKp k : ℚ) ≤ 2
          have hfe_le2 := hfC_edge_le2 e
          have hfc_le2 : ∀ c ∈ friends (c2Graph H k) C (domeEdge H hk e),
              (friends (c2Graph H k) C c).card ≤ 2 := by
            intro c hc
            rcases Finset.mem_insert.1 (hfC_edge_sub e hc) with rfl | h1
            · exact hfC_inc_le2 e false
            · rw [Finset.mem_singleton.1 h1]; exact hfC_inc_le2 e true
          -- Since `¬ hall2`, either `(friends C e').card ≤ 1` or some `c ∈ friends C e'` has `deg ≤ 1`!
          -- In EITHER case, `∑_{insert} deg ≤ 2 * |insert| - 1`, while `|insert| ≤ 3 ≤ kp`!
          let T := insert (domeEdge H hk e) (friends (c2Graph H k) C (domeEdge H hk e))
          have hT_card_le3 : T.card ≤ 3 := by dsimp [T]; rw [card_insert_friends]; omega
          have hT_pos_nat : 1 ≤ T.card := Finset.card_pos.2 ⟨_, Finset.mem_insert_self _ _⟩
          have hsum_strict : (∑ c ∈ T, (friends (c2Graph H k) C c).card) + 1 ≤ 2 * T.card := by
            dsimp [T]
            rw [Finset.sum_insert (notMem_friends_self _ _ _), card_insert_friends]
            by_cases hfe2 : (friends (c2Graph H k) C (domeEdge H hk e)).card = 2
            · have hex : ∃ c₀ ∈ friends (c2Graph H k) C (domeEdge H hk e),
                  (friends (c2Graph H k) C c₀).card ≤ 1 := by
                by_contra hall_ge2
                apply hnot
                refine ⟨hfe2, fun c hc => ?_⟩
                have hle := hfc_le2 c hc
                have hnot1 : ¬ (friends (c2Graph H k) C c).card ≤ 1 := fun h1 => hall_ge2 ⟨c, hc, h1⟩
                omega
              rcases hex with ⟨c₀, hc₀, hc₀_le1⟩
              rw [← Finset.add_sum_erase _ _ hc₀]
              have her : ∑ c ∈ (friends (c2Graph H k) C (domeEdge H hk e)).erase c₀,
                  (friends (c2Graph H k) C c).card ≤ 2 := by
                have h1 : ∑ c ∈ (friends (c2Graph H k) C (domeEdge H hk e)).erase c₀,
                    (friends (c2Graph H k) C c).card ≤
                    ∑ _c ∈ (friends (c2Graph H k) C (domeEdge H hk e)).erase c₀, 2 :=
                  Finset.sum_le_sum fun c hc => hfc_le2 c (Finset.mem_of_mem_erase hc)
                simpa [Finset.sum_const, Finset.card_erase_of_mem hc₀, hfe2] using h1
              omega
            · have hfe_le1 : (friends (c2Graph H k) C (domeEdge H hk e)).card ≤ 1 := by omega
              have hsum_le : ∑ c ∈ friends (c2Graph H k) C (domeEdge H hk e),
                  (friends (c2Graph H k) C c).card ≤ 2 * (friends (c2Graph H k) C (domeEdge H hk e)).card := by
                have h1 : ∑ c ∈ friends (c2Graph H k) C (domeEdge H hk e),
                    (friends (c2Graph H k) C c).card ≤
                    ∑ _c ∈ friends (c2Graph H k) C (domeEdge H hk e), 2 :=
                  Finset.sum_le_sum fun c hc => hfc_le2 c hc
                simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
              omega
          have hT_pos : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast hT_pos_nat
          have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 / (T.card : ℚ) :=
            one_div_le_one_div_of_le hT_pos (by exact_mod_cast (show T.card ≤ domeKp k by omega))
          have hdiv : ((∑ c ∈ T, ((friends (c2Graph H k) C c).card : ℚ)) + 1) / (T.card : ℚ) ≤ 2 := by
            rw [div_le_iff₀ hT_pos]
            exact_mod_cast hsum_strict
          rw [add_div] at hdiv
          linarith
        have hu_ge := hwb.1 (domeEdge H hk e) heC
        change util _ _ _ C (domeEdge H hk e) ≥ util _ _ _ (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk e) at hu_ge
        linarith
      -- Since `friends C e' ⊆ {b0, b1}` and has card `2`, `friends C e' = {b0, b1}`!
      have hfe_eq : friends (c2Graph H k) C (domeEdge H hk e) =
          insert (domeInc H hk e false) {domeInc H hk e true} :=
        Finset.eq_of_subset_of_card_le (hfC_edge_sub e)
          (by rw [Finset.card_insert_of_notMem (by simp [domeInc]), Finset.card_singleton, hall2.1])
      have hb0_f : domeInc H hk e false ∈ friends (c2Graph H k) C (domeEdge H hk e) :=
        hfe_eq ▸ Finset.mem_insert_self _ _
      have hb1_f : domeInc H hk e true ∈ friends (c2Graph H k) C (domeEdge H hk e) :=
        hfe_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hb0_C : domeInc H hk e false ∈ C := (Finset.mem_filter.1 hb0_f).1
      have hb1_C : domeInc H hk e true ∈ C := (Finset.mem_filter.1 hb1_f).1
      have hfb0_eq : friends (c2Graph H k) C (domeInc H hk e false) =
          insert (domeVert H hk e.1.1) {domeEdge H hk e} := by
        have h := Finset.eq_of_subset_of_card_le (hfC_inc_sub e false)
          (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge]), Finset.card_singleton,
            hall2.2 _ hb0_f])
        simpa [edgeEnd] using h
      have hfb1_eq : friends (c2Graph H k) C (domeInc H hk e true) =
          insert (domeVert H hk e.1.2) {domeEdge H hk e} := by
        have h := Finset.eq_of_subset_of_card_le (hfC_inc_sub e true)
          (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge]), Finset.card_singleton,
            hall2.2 _ hb1_f])
        simpa [edgeEnd] using h
      have hx_C : domeVert H hk e.1.1 ∈ C :=
        (Finset.mem_filter.1 (hfb0_eq ▸ Finset.mem_insert_self _ _)).1
      have hy_C : domeVert H hk e.1.2 ∈ C :=
        (Finset.mem_filter.1 (hfb1_eq ▸ Finset.mem_insert_self _ _)).1
      -- Finally deduce `C.card ≤ domeKp k` from `hwb.1 (domeEdge H hk e) heC`!
      have hC_le : C.card ≤ domeKp k := by
        have hu_ge := hwb.1 (domeEdge H hk e) heC
        change avgFriendsSelf _ C (domeEdge H hk e) ≥
          avgFriendsSelf _ (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk e) at hu_ge
        unfold avgFriendsSelf at hu_ge
        have hsub_C : insert (domeEdge H hk e) (friends (c2Graph H k) C (domeEdge H hk e)) ⊆ C := by
          intro c hc
          rcases Finset.mem_insert.1 hc with rfl | hcf
          · exact heC
          · exact (Finset.mem_filter.1 hcf).1
        have hsub_P : insert (domeEdge H hk e)
            (friends (c2Graph H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk e)) ⊆
            domeHome H k (Sum.inr (Sum.inl e)) := by
          intro c hc
          rcases Finset.mem_insert.1 hc with rfl | hcf
          · exact (mem_domeHome_iff H k _ _).2 rfl
          · exact (Finset.mem_filter.1 hcf).1
        rw [avg_val_eq_of_subset _ hsub_C ⟨_, Finset.mem_insert_self _ _⟩,
          avg_val_eq_of_subset _ hsub_P ⟨_, Finset.mem_insert_self _ _⟩,
          card_domeHome] at hu_ge
        have havg_C2 : (∑ c ∈ insert (domeEdge H hk e) (friends (c2Graph H k) C (domeEdge H hk e)),
            ((friends (c2Graph H k) C c).card : ℚ)) /
            ((insert (domeEdge H hk e) (friends (c2Graph H k) C (domeEdge H hk e))).card : ℚ) = 2 := by
          rw [Finset.sum_insert (notMem_friends_self _ _ _), card_insert_friends, hall2.1,
            Finset.sum_congr rfl (fun c hc => show ((friends (c2Graph H k) C c).card : ℚ) = 2 by
              exact_mod_cast (hall2.2 c hc)),
            Finset.sum_const, hall2.1, nsmul_eq_mul]
          norm_num
        have havg_P2 := c2_home_top_avgDeg H hk (Sum.inr (Sum.inl e))
        dsimp only at havg_P2
        unfold domeEdge at havg_C2 hu_ge
        rw [havg_C2, havg_P2] at hu_ge
        have hCq : (C.card : ℚ) ≤ (domeKp k : ℚ) := by linarith
        exact_mod_cast hCq
      exact ⟨hb0_C, hb1_C, hx_C, hy_C, hC_le⟩
    -- Define `V_sub` and `E_sub`
    let V_sub : Finset (Fin m) := Finset.univ.filter (fun v => domeVert H hk v ∈ C)
    let E_sub : Finset (OrdEdge H) := Finset.univ.filter (fun e => domeEdge H hk e ∈ C)
    have hends : ∀ e ∈ E_sub, e.1.1 ∈ V_sub ∧ e.1.2 ∈ V_sub := by
      intro e he
      rcases hclm_edge e (Finset.mem_filter.1 he).2 with ⟨_, _, hx, hy, _⟩
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
             Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    -- Vertex minimum degree `k - 1` (`main.tex` L1026–1041)!
    have hmindeg : ∀ v ∈ V_sub,
        k - 1 ≤ (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card := by
      intro v hv
      have hvC := (Finset.mem_filter.1 hv).2
      by_contra hlt_deg
      -- Split `friends G C v'` into `F2` (those `b_{v, e} ∈ C` with `e' ∈ C`, degree `2` in `C`)
      -- and `F1 := friends G C v' \ F2` (vertex mid players and `b_{v, e}` with `e' ∉ C`, degree `≤ 1` in `C`)!
      let F_all := friends (c2Graph H k) C (domeVert H hk v)
      let isIncInE : DomePlayer H k → Prop := fun q =>
        match q.1 with
        | Sum.inr (Sum.inr (e, s)) => edgeEnd e s = v ∧ q.2 = domeZero hk ∧ domeEdge H hk e ∈ C
        | _ => False
      have decIsIncInE : DecidablePred isIncInE := fun q => by
        unfold isIncInE
        rcases q with ⟨v' | (e | ⟨e, s⟩), r⟩ <;> dsimp only <;> infer_instance
      let F2 := @Finset.filter _ isIncInE decIsIncInE F_all
      let F1 := F_all \ F2
      have hF_union : F2 ∪ F1 = F_all := Finset.union_sdiff_of_subset (@Finset.filter_subset _ isIncInE decIsIncInE _)
      have hF_disj : Disjoint F2 F1 := Finset.disjoint_sdiff
      have hF_card : F_all.card = F2.card + F1.card := by
        rw [← hF_union, Finset.card_union_of_disjoint hF_disj]
      -- Bound `F2.card ≤ (E_sub.filter (e.1.1 = v ∨ e.1.2 = v)).card ≤ k - 2`!
      have hF2_le_E : F2.card ≤ (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card := by
        have hF2_sub : F2 ⊆ (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
            edgeEnd ps.1 ps.2 = v ∧ ps.1 ∈ E_sub)).image (fun ps => domeInc H hk ps.1 ps.2) := by
          intro q hq
          have hprop : isIncInE q := (@Finset.mem_filter _ isIncInE decIsIncInE _ _).1 hq |>.2
          rcases q with ⟨v' | (e | ⟨e, s⟩), r⟩
          · cases hprop
          · cases hprop
          · rcases hprop with ⟨hend, rfl, heC⟩
            exact Finset.mem_image.2 ⟨(e, s), Finset.mem_filter.2 ⟨Finset.mem_univ _, hend,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, heC⟩⟩, rfl⟩
        have hinj_inc : Function.Injective (fun ps : OrdEdge H × Bool => domeInc H hk ps.1 ps.2) :=
          fun a b h => by unfold domeInc at h; injection (congrArg Prod.fst h) with h'; injection h'
        calc F2.card
            ≤ (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
                edgeEnd ps.1 ps.2 = v ∧ ps.1 ∈ E_sub)).card := by
                simpa [Finset.card_image_of_injective _ hinj_inc] using Finset.card_le_card hF2_sub
          _ ≤ (E_sub.filter (fun e => e.1.1 = v ∨ e.1.2 = v)).card := by
                refine Finset.card_le_card_of_injOn (fun ps => ps.1) ?_ ?_
                · intro ⟨e, s⟩ hps
                  rcases (Finset.mem_filter.1 hps).2 with ⟨hend, heE⟩
                  refine Finset.mem_filter.2 ⟨heE, ?_⟩
                  cases s <;> simp [edgeEnd] at hend <;> simp [hend]
                · intro ⟨e₁, s₁⟩ hps₁ ⟨e₂, s₂⟩ hps₂ (he_eq : e₁ = e₂)
                  subst he_eq
                  have h1 := (Finset.mem_filter.1 hps₁).2.1
                  have h2 := (Finset.mem_filter.1 hps₂).2.1
                  have hs_eq : s₁ = s₂ := by
                    cases s₁ <;> cases s₂
                    · rfl
                    · simp [edgeEnd] at h1 h2; exact False.elim ((ne_of_lt e₁.2.1) (h1.trans h2.symm))
                    · simp [edgeEnd] at h1 h2; exact False.elim ((ne_of_lt e₁.2.1) (h2.trans h1.symm))
                    · rfl
                  exact Prod.ext rfl hs_eq
      have hF2_le : F2.card ≤ k - 2 := by omega
      -- Every `q ∈ F2` has `(friends C q).card ≤ 2`, AND every `q ∈ F1` has `(friends C q).card ≤ 1`!
      have hdeg_F2 : ∀ q ∈ F2, (friends (c2Graph H k) C q).card ≤ 2 := by
        intro q hq
        have hprop : isIncInE q := (@Finset.mem_filter _ isIncInE decIsIncInE _ _).1 hq |>.2
        rcases q with ⟨v' | (e | ⟨e, s⟩), r⟩
        · cases hprop
        · cases hprop
        · rcases hprop with ⟨_, rfl, _⟩
          exact hfC_inc_le2 e s
      have hdeg_F1 : ∀ q ∈ F1, (friends (c2Graph H k) C q).card ≤ 1 := by
        intro q hq
        rcases Finset.mem_sdiff.1 hq with ⟨hqF, hq_not_F2⟩
        rcases Finset.mem_filter.1 hqF with ⟨hqC, hadj⟩
        rcases q with ⟨g', r'⟩
        unfold c2Graph domeGraph domeVert at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inl v : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj
          rcases c2DOf_bounds (H := H) hk (Sum.inl v) with ⟨hd, hkp⟩
          have htop := (domeLocalAdj_top_iff (pinched := false) hd hkp (r := domeZero hk) rfl).1 hadj
          -- Vertex mid player `(Sum.inl v, r')`: base clique of `Sum.inl v` is disjoint from `C`,
          -- so its ONLY friend in `C` is `(Sum.inl v, 0) = domeVert H hk v`!
          have hf_sub : friends (c2Graph H k) C (Sum.inl v, r') ⊆ {domeVert H hk v} := by
            rw [friends_dome_internal H false (c2DOf k) _ _ C (Sum.inl v) htop.1]
            intro z hz
            rcases Finset.mem_image.1 hz with ⟨s, hs, rfl⟩
            rcases Finset.mem_filter.1 hs with ⟨_, ⟨hl, hsC⟩⟩
            rcases (domeLocalAdj_mid_iff (pinched := false) hd hkp htop.1 htop.2).1 hl with hs0 | ⟨hs_b0, _, _⟩
            · exact Finset.mem_singleton.2 (congrArg (Prod.mk (Sum.inl v)) (Fin.ext hs0))
            · have hlt_k := hV_iso v s hsC
              dsimp [domeB0, c2DOf] at hs_b0; omega
          exact (Finset.card_le_card hf_sub).trans (by simp)
        · simp only [hgg, ↓reduceIte] at hadj
          have hreq : r' = domeZero hk := Fin.ext hadj.2.1
          subst hreq
          rcases hadj.2.2 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · cases hh
          · injection hc with hv_eq; subst hv_eq
            -- `q = domeInc H hk e₁ s₁ ∈ F1`, so `domeEdge H hk e₁ ∉ C`!
            have he_not_C : domeEdge H hk e₁ ∉ C := fun heC =>
              hq_not_F2 ((@Finset.mem_filter _ isIncInE decIsIncInE _ _).2 ⟨hqF, rfl, rfl, heC⟩)
            have hf_sub : friends (c2Graph H k) C (domeInc H hk e₁ s₁) ⊆
                {domeVert H hk (edgeEnd e₁ s₁)} := by
              intro z hz
              rcases Finset.mem_insert.1 (hfC_inc_sub e₁ s₁ hz) with rfl | hz_e
              · exact Finset.mem_singleton_self _
              · rw [Finset.mem_singleton] at hz_e; subst hz_e
                exact False.elim (he_not_C (Finset.mem_filter.1 hz).1)
            exact (Finset.card_le_card hf_sub).trans (by simp)
          · cases hc
      -- Now apply `dome_util_lt_of_avgDeg_drop` + `c2_vert_avgDeg_drop_ineq` to `domeVert H hk v`!
      have hlt_v : util .avgEQ (c2Graph H k) (domeWeight H k) C (domeVert H hk v) <
          util .avgEQ (c2Graph H k) (domeWeight H k) (domeHome H k (Sum.inl v)) (domeVert H hk v) := by
        refine dome_util_lt_of_avgDeg_drop H (by omega) hm_pad hvC
          (by rw [c2_home_top_deg H hk (Sum.inl v)]; dsimp [c2DOf]; omega)
          (fun c hc => by
            rw [c2_home_top_friends H hk (Sum.inl v)] at hc
            rcases Finset.mem_image.1 hc with ⟨s, hs, rfl⟩
            rcases (Finset.mem_filter.1 hs).2 with ⟨hs1, hsd⟩
            rw [c2_home_mid_deg H hk _ hs1 hsd]; omega)
          (Or.inl rfl) ?_ (fun h => by cases h)
        intro _
        have havg_P := c2_home_top_avgDeg H hk (Sum.inl v)
        dsimp only at havg_P
        unfold c2Graph at havg_P
        rw [havg_P]
        change ((∑ c ∈ insert (domeVert H hk v) F_all, ((friends (c2Graph H k) C c).card : ℚ)) /
          ((insert (domeVert H hk v) F_all).card : ℚ)) + 1 / (domeKp k : ℚ) ≤
          (3 * ((k - 1 : ℕ) : ℚ)) / (k : ℚ)
        have hF_union' : F2 ∪ F1 = friends (c2Graph H k) C (domeVert H hk v) := hF_union
        have hF_card' : (friends (c2Graph H k) C (domeVert H hk v)).card = F2.card + F1.card := hF_card
        have hsum_ub : ∑ c ∈ insert (domeVert H hk v) F_all, (friends (c2Graph H k) C c).card ≤
            3 * F2.card + 2 * F1.card := by
          dsimp [F_all]
          rw [Finset.sum_insert (notMem_friends_self _ _ _), hF_card', ← hF_union',
            Finset.sum_union hF_disj]
          have hs2 : ∑ c ∈ F2, (friends (c2Graph H k) C c).card ≤ 2 * F2.card := by
            have h1 : ∑ c ∈ F2, (friends (c2Graph H k) C c).card ≤ ∑ _c ∈ F2, 2 :=
              Finset.sum_le_sum hdeg_F2
            simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
          have hs1 : ∑ c ∈ F1, (friends (c2Graph H k) C c).card ≤ F1.card := by
            have h1 : ∑ c ∈ F1, (friends (c2Graph H k) C c).card ≤ ∑ _c ∈ F1, 1 :=
              Finset.sum_le_sum hdeg_F1
            simpa [Finset.sum_const] using h1
          omega
        have hcard_ins : (insert (domeVert H hk v) F_all).card = 1 + F2.card + F1.card := by
          dsimp [F_all]; rw [card_insert_friends, hF_card']; omega
        have hden_pos : (0 : ℚ) < (1 + (F2.card : ℚ) + (F1.card : ℚ)) := by positivity
        have hdiv_ub : (∑ c ∈ insert (domeVert H hk v) F_all, ((friends (c2Graph H k) C c).card : ℚ)) /
            ((insert (domeVert H hk v) F_all).card : ℚ) ≤
            (3 * (F2.card : ℚ) + 2 * (F1.card : ℚ)) / (1 + (F2.card : ℚ) + (F1.card : ℚ)) := by
          have hcard_q : ((insert (domeVert H hk v) F_all).card : ℚ) =
              1 + (F2.card : ℚ) + (F1.card : ℚ) := by exact_mod_cast hcard_ins
          rw [hcard_q]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
          exact_mod_cast hsum_ub
        have hc2 := c2_vert_avgDeg_drop_ineq (ℓ := F1.card) hk hF2_le
        linarith
      have hu_ge := hwb.1 (domeVert H hk v) hvC
      change util _ _ _ C (domeVert H hk v) ≥ util _ _ _ (domeHome H k (Sum.inl v)) (domeVert H hk v) at hu_ge
      linarith
    -- Nonemptiness of `V_sub` from `hwb.2` (`∃ p₀ ∈ C`)!
    have hV_ne : V_sub.Nonempty := by
      rcases hwb.2 with ⟨⟨g₀, r₀⟩, hp₀C, _⟩
      rcases g₀ with v | (e | ⟨e, s⟩)
      · by_cases hr0 : r₀.val = 0
        · have hreq : r₀ = domeZero hk := Fin.ext hr0
          subst hreq; exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀C⟩⟩
        · -- Vertex mid player `(Sum.inl v, r₀) ∈ C`: if `v' ∉ C`, it has `0` friends in `C`, impossible!
          have hvC : domeVert H hk v ∈ C := by
            by_contra hv_not_C
            have hlt_r₀ := hV_iso v r₀ hp₀C
            rcases c2DOf_bounds (H := H) hk (Sum.inl v) with ⟨hd, hkp⟩
            have hemp : friends (c2Graph H k) C (Sum.inl v, r₀) = ∅ := by
              rw [friends_dome_internal H false (c2DOf k) _ _ C (Sum.inl v) (by omega),
                Finset.image_eq_empty, Finset.filter_eq_empty_iff]
              intro t _ ⟨hl, htC⟩
              rcases (domeLocalAdj_mid_iff (pinched := false) hd hkp (by omega)
                (by dsimp [domeB0, c2DOf]; omega)).1 hl with ht0 | ⟨ht_b0, _, _⟩
              · have hteq : t = domeZero hk := Fin.ext ht0
                subst hteq; exact hv_not_C htC
              · have := hV_iso v t htC; dsimp [domeB0, c2DOf] at ht_b0; omega
            have hv0 : val (c2Graph H k) C (Sum.inl v, r₀) ≤ 0 :=
              val_nonpos_of_friends_empty _ hp₀C hemp
            have hu_C : util .avgEQ (c2Graph H k) (domeWeight H k) C (Sum.inl v, r₀) ≤ 0 := by
              change avgFriendsSelf _ C (Sum.inl v, r₀) ≤ 0
              unfold avgFriendsSelf
              rw [hemp, insert_empty_finset, Finset.sum_singleton, Finset.card_singleton,
                Nat.cast_one, div_one]
              exact hv0
            have hu_P_pos : 0 < util .avgEQ (c2Graph H k) (domeWeight H k)
                (domeHome H k (Sum.inl v)) (Sum.inl v, r₀) := by
              change 0 < avgFriendsSelf _ (domeHome H k (Sum.inl v)) (Sum.inl v, r₀)
              unfold avgFriendsSelf
              have hsub_P : insert (Sum.inl v, r₀)
                  (friends (c2Graph H k) (domeHome H k (Sum.inl v)) (Sum.inl v, r₀)) ⊆
                  domeHome H k (Sum.inl v) := by
                intro c hc
                rcases Finset.mem_insert.1 hc with rfl | hcf
                · exact (mem_domeHome_iff H k _ _).2 rfl
                · exact (Finset.mem_filter.1 hcf).1
              rw [avg_val_eq_of_subset _ hsub_P ⟨_, Finset.mem_insert_self _ _⟩,
                card_domeHome, Finset.sum_insert (notMem_friends_self _ _ _),
                card_insert_friends, c2_home_mid_deg H hk (Sum.inl v) (by omega) (by dsimp [c2DOf]; omega)]
              have hn_nat : 2 * domeKp k * domeKp k ≤ Fintype.card (DomePlayer H k) := by
                rw [card_domePlayer_eq H k]; nlinarith
              have hn_q : 2 * (domeKp k : ℚ) * (domeKp k : ℚ) ≤ (Fintype.card (DomePlayer H k) : ℚ) := by
                exact_mod_cast hn_nat
              have hkp_q : (22 : ℚ) ≤ (domeKp k : ℚ) := by exact_mod_cast hkp22
              have hsum_nonneg : 0 ≤ ∑ c ∈ friends (c2Graph H k) (domeHome H k (Sum.inl v)) (Sum.inl v, r₀),
                  ((friends (c2Graph H k) (domeHome H k (Sum.inl v)) c).card : ℚ) :=
                Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              have hdiv_ge : (2 : ℚ) / 3 ≤
                  ((2 : ℚ) + ∑ c ∈ friends (c2Graph H k) (domeHome H k (Sum.inl v)) (Sum.inl v, r₀),
                    ((friends (c2Graph H k) (domeHome H k (Sum.inl v)) c).card : ℚ)) / ((2 + 1 : ℕ) : ℚ) := by
                push_cast; linarith
              push_cast at hdiv_ge ⊢
              nlinarith
            have hu_ge := hwb.1 (Sum.inl v, r₀) hp₀C
            change util _ _ _ C _ ≥ util _ _ _ (domeHome H k (Sum.inl v)) _ at hu_ge
            linarith
          exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvC⟩⟩
      · have hreq : r₀ = domeZero hk := Fin.ext (hEB_iso (Sum.inl e) r₀ hp₀C)
        subst hreq
        exact ⟨e.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hclm_edge e hp₀C).2.2.1⟩⟩
      · have hreq : r₀ = domeZero hk := Fin.ext (hEB_iso (Sum.inr (e, s)) r₀ hp₀C)
        subst hreq
        -- If BOTH `domeVert (edgeEnd e s) ∉ C` and `domeEdge e ∉ C`, `domeInc e s` has `0` friends in `C`!
        by_cases hv_in : domeVert H hk (edgeEnd e s) ∈ C
        · exact ⟨edgeEnd e s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_in⟩⟩
        · by_cases he_in : domeEdge H hk e ∈ C
          · exact ⟨e.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hclm_edge e he_in).2.2.1⟩⟩
          · have hemp : friends (c2Graph H k) C (domeInc H hk e s) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro z hz
              rcases Finset.mem_insert.1 (hfC_inc_sub e s hz) with rfl | hz_e
              · exact hv_in (Finset.mem_filter.1 hz).1
              · rw [Finset.mem_singleton] at hz_e; subst hz_e
                exact he_in (Finset.mem_filter.1 hz).1
            have hv0 : val (c2Graph H k) C (domeInc H hk e s) ≤ 0 :=
              val_nonpos_of_friends_empty _ hp₀C hemp
            have hu_C : util .avgEQ (c2Graph H k) (domeWeight H k) C (domeInc H hk e s) ≤ 0 := by
              change avgFriendsSelf _ C (domeInc H hk e s) ≤ 0
              unfold avgFriendsSelf
              rw [hemp, insert_empty_finset, Finset.sum_singleton, Finset.card_singleton,
                Nat.cast_one, div_one]
              exact hv0
            have hu_P_pos : 0 < util .avgEQ (c2Graph H k) (domeWeight H k)
                (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk e s) := by
              change 0 < avgFriendsSelf _ (domeHome H k _) (domeInc H hk e s)
              unfold avgFriendsSelf
              have hsub_P : insert (domeInc H hk e s)
                  (friends (c2Graph H k) (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk e s)) ⊆
                  domeHome H k (Sum.inr (Sum.inr (e, s))) := by
                intro c hc
                rcases Finset.mem_insert.1 hc with rfl | hcf
                · exact (mem_domeHome_iff H k _ _).2 rfl
                · exact (Finset.mem_filter.1 hcf).1
              rw [avg_val_eq_of_subset _ hsub_P ⟨_, Finset.mem_insert_self _ _⟩, card_domeHome]
              have havg_P2 := c2_home_top_avgDeg H hk (Sum.inr (Sum.inr (e, s)))
              dsimp only at havg_P2
              unfold domeInc
              rw [havg_P2]
              have hn_nat : 2 * domeKp k * domeKp k ≤ Fintype.card (DomePlayer H k) := by
                rw [card_domePlayer_eq H k]; nlinarith
              have hn_q : 2 * (domeKp k : ℚ) * (domeKp k : ℚ) ≤ (Fintype.card (DomePlayer H k) : ℚ) := by
                exact_mod_cast hn_nat
              have hkp_q : (22 : ℚ) ≤ (domeKp k : ℚ) := by exact_mod_cast hkp22
              nlinarith
            have hu_ge := hwb.1 (domeInc H hk e s) hp₀C
            change util _ _ _ C _ ≥ util _ _ _ (domeHome H k (Sum.inr (Sum.inr (e, s)))) _ at hu_ge
            linarith
    rcases hV_ne with ⟨v₀, hv₀⟩
    have hpos_e : 0 < (E_sub.filter (fun e => e.1.1 = v₀ ∨ e.1.2 = v₀)).card :=
      lt_of_lt_of_le (by omega : 0 < k - 1) (hmindeg v₀ hv₀)
    rcases Finset.card_pos.1 hpos_e with ⟨e₀, he₀_f⟩
    have he₀C : domeEdge H hk e₀ ∈ C := (Finset.mem_filter.1 (Finset.mem_filter.1 he₀_f).1).2
    have hC_le_kp : C.card ≤ domeKp k := (hclm_edge e₀ he₀C).2.2.2.2
    -- Subset bound `V_sub.card + 3 * E_sub.card ≤ C.card ≤ domeKp k`!
    have hsub_VE : V_sub.image (domeVert H hk) ∪ E_sub.biUnion (domeEdgeTriple H hk) ⊆ C := by
      intro p hp
      rcases Finset.mem_union.1 hp with hpV | hpB
      · rcases Finset.mem_image.1 hpV with ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.1 hv).2
      · rcases Finset.mem_biUnion.1 hpB with ⟨e, he, hpE⟩
        have heC := (Finset.mem_filter.1 he).2
        rcases hclm_edge e heC with ⟨hb0, hb1, _, _, _⟩
        unfold domeEdgeTriple at hpE
        rcases Finset.mem_insert.1 hpE with rfl | h1
        · exact heC
        · rcases Finset.mem_insert.1 h1 with rfl | h2
          · exact hb0
          · rw [Finset.mem_singleton] at h2; subst h2; exact hb1
    have hVE_le_kp : V_sub.card + 3 * E_sub.card ≤ k + 3 * (k * (k - 1) / 2) := by
      have hle := (card_domeSubgraphPlayers H hk V_sub E_sub).symm.trans_le (Finset.card_le_card hsub_VE)
      exact hle.trans hC_le_kp
    exact obs_clique H (by omega) (by decide : 1 ≤ 3) V_sub E_sub ⟨v₀, hv₀⟩ hends hmindeg hVE_le_kp

end Construction2AvgEQ

/-- Parameter `d_g` in Construction 3 (`avgAL`, `main.tex` L1100–1105):
`(k + 1) / 3` for incidence gadgets `B`, `2` for vertex and edge gadgets `V' ∪ E'`. -/
def c3DOf {m : ℕ} {H : SimpleGraph (Fin m)} (k : ℕ) (g : CoreKey H) : ℕ :=
  match g with
  | Sum.inr (Sum.inr _) => (k + 1) / 3
  | _ => 2

lemma c3DOf_bounds {m : ℕ} {H : SimpleGraph (Fin m)} {k : ℕ} (hk : 5 ≤ k) (g : CoreKey H) :
    2 ≤ c3DOf k g ∧ domeB0 true (c3DOf k g) + 2 * c3DOf k g + 3 ≤ domeKp k := by
  have hkp35 : 35 ≤ domeKp k := by
    unfold domeKp
    have h4 : 4 ≤ k - 1 := by omega
    have h20 : 20 ≤ k * (k - 1) := by nlinarith
    have h10 : 10 ≤ k * (k - 1) / 2 := by omega
    omega
  rcases g with v | (e | ⟨e, s⟩)
  · dsimp [c3DOf, domeB0]; omega
  · dsimp [c3DOf, domeB0]; omega
  · dsimp [c3DOf, domeB0]
    refine ⟨by omega, ?_⟩
    have hle_k : 2 * ((k + 1) / 3) ≤ k := by omega
    have hk_le_kp : k + 30 ≤ domeKp k := by
      unfold domeKp
      have h4 : 4 ≤ k - 1 := by omega
      have h20 : 20 ≤ k * (k - 1) := by nlinarith
      have h10 : 10 ≤ k * (k - 1) / 2 := by omega
      omega
    omega

section Construction3AvgAL

variable {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- External adjacency in Construction 3 (`avgAL`, `main.tex` L1107):
`c1ExtAdj H` (`b_{x, e} ~ x'` and `b_{x, e} ~ e'`) PLUS `b_{x, e} ~ b_{y, e}`! -/
def c3ExtAdj (g₁ g₂ : CoreKey H) : Prop :=
  c1ExtAdj H g₁ g₂ ∨
  (∃ (e : OrdEdge H) (s : Bool),
    g₁ = Sum.inr (Sum.inr (e, s)) ∧ g₂ = Sum.inr (Sum.inr (e, !s)))

instance decidable_c3ExtAdj : DecidableRel (c3ExtAdj H) := by
  intro g₁ g₂
  unfold c3ExtAdj
  refine @instDecidableOr _ _ (decidable_c1ExtAdj H g₁ g₂) ?_
  rcases g₁ with v₁ | (e₁ | ⟨e₁, s₁⟩) <;> rcases g₂ with v₂ | (e₂ | ⟨e₂, s₂⟩)
  · exact isFalse (by rintro ⟨_, _, h, _⟩; cases h)
  · exact isFalse (by rintro ⟨_, _, h, _⟩; cases h)
  · exact isFalse (by rintro ⟨_, _, h, _⟩; cases h)
  · exact isFalse (by rintro ⟨_, _, h, _⟩; cases h)
  · exact isFalse (by rintro ⟨_, _, h, _⟩; cases h)
  · exact isFalse (by rintro ⟨_, _, h, _⟩; cases h)
  · exact isFalse (by rintro ⟨_, _, _, h⟩; cases h)
  · exact isFalse (by rintro ⟨_, _, _, h⟩; cases h)
  · refine decidable_of_iff (e₁ = e₂ ∧ s₂ = !s₁) ?_
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨e₁, s₁, rfl, rfl⟩
    · rintro ⟨e, s, h1, h2⟩
      injection h1 with h1'; injection h1' with h1''; injection h1'' with he1 hs1
      injection h2 with h2'; injection h2' with h2''; injection h2'' with he2 hs2
      subst he1; subst hs1; exact ⟨he2.symm, hs2⟩

lemma c3ExtAdj_symm {g₁ g₂ : CoreKey H} (h : c3ExtAdj H g₁ g₂) : c3ExtAdj H g₂ g₁ := by
  rcases h with h1 | ⟨e, s, rfl, rfl⟩
  · exact Or.inl (c1ExtAdj_symm h1)
  · exact Or.inr ⟨e, !s, rfl, by simp⟩

/-- Friendship graph `G` of Construction 3 (`avgAL`, pinched domes + `c3ExtAdj`). -/
abbrev c3Graph (k : ℕ) : SimpleGraph (DomePlayer H k) :=
  domeGraph H true (c3DOf k) (c3ExtAdj H) (@c3ExtAdj_symm m H _) k

instance decidableAdj_c3Graph (k : ℕ) : DecidableRel (c3Graph H k).Adj :=
  decidableAdj_domeGraph H true (c3DOf k) (c3ExtAdj H) (@c3ExtAdj_symm m H _) k

/-- Index `1 : Fin (domeKp k)` (the single mid player of every pinched dome) for `5 ≤ k`. -/
def c3MidIdx {k : ℕ} (hk : 5 ≤ k) : Fin (domeKp k) :=
  ⟨1, by have := domeKp_ge (by omega : 4 ≤ k); omega⟩

/-- Home friends of `(g, 0)` in `P_g` under `c3Graph` is the singleton `{(g, 1)}`! -/
lemma c3_home_top_friends {k : ℕ} (hk : 5 ≤ k) (g : CoreKey H) :
    friends (c3Graph H k) (domeHome H k g) (g, domeZero (by omega : 4 ≤ k)) =
      {(g, c3MidIdx hk)} := by
  rcases c3DOf_bounds (H := H) hk g with ⟨hd2, hkp⟩
  ext ⟨g', s⟩
  simp only [friends, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hadj⟩
    have hg' : g' = g := (mem_domeHome_iff H k g (g', s)).1 hp
    rw [hg'] at hadj ⊢
    unfold c3Graph domeGraph at hadj; dsimp only at hadj
    simp only [↓reduceIte] at hadj
    have htop := (domeLocalAdj_top_iff (pinched := true) (by omega) hkp
      (r := domeZero (by omega)) rfl).1 hadj
    dsimp [domeB0] at htop
    exact congrArg (Prod.mk g) (Fin.ext (by dsimp [c3MidIdx]; omega))
  · rintro heq
    injection heq with hg' hs1
    rw [hg', hs1]
    refine ⟨(mem_domeHome_iff H k g _).2 rfl, ?_⟩
    unfold c3Graph domeGraph; dsimp only; simp only [↓reduceIte]
    exact (domeLocalAdj_top_iff (pinched := true) (by omega) hkp
      (r := domeZero (by omega)) rfl).2 (by dsimp [c3MidIdx, domeB0]; omega)

/-- Home friends of `(g, 1)` in `P_g` under `c3Graph` has cardinality `c3DOf k g + 1`! -/
lemma c3_home_mid_deg {k : ℕ} (hk : 5 ≤ k) (g : CoreKey H) :
    (friends (c3Graph H k) (domeHome H k g) (g, c3MidIdx hk)).card = c3DOf k g + 1 := by
  rcases c3DOf_bounds (H := H) hk g with ⟨hd2, hkp⟩
  have hm_props := dome_mid_deg_props (H := H) (pinched := true) (dOf := c3DOf k)
    (extAdj := c3ExtAdj H) (extSymm := @c3ExtAdj_symm m H _) g (by omega) hkp
    (r := c3MidIdx hk) (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)
  rw [hm_props.1 (domeHome H k g) (fun t _ => (mem_domeHome_iff H k g _).2 rfl)]
  have hzP : (g, ⟨0, by dsimp [domeB0] at hkp; omega⟩) ∈ domeHome H k g :=
    (mem_domeHome_iff H k g _).2 rfl
  have hfilt : (fringeIdxSet true (domeKp k) (c3DOf k g)).filter
      (fun s => true = true ∨ s.val = (c3MidIdx hk).val + c3DOf k g) =
      fringeIdxSet true (domeKp k) (c3DOf k g) := by
    ext s; simp
  rw [hfilt, card_fringeIdxSet (by dsimp [domeB0] at hkp ⊢; omega)]
  simp only [hzP, ↓reduceIte]

/-- Exact `avgDeg_AL` in `domeHome H k g` for `(g, 0)`: `c3DOf k g + 1`! -/
lemma c3_home_top_avgDeg {k : ℕ} (hk : 5 ≤ k) (g : CoreKey H) :
    (∑ c ∈ friends (c3Graph H k) (domeHome H k g) (g, domeZero (by omega : 4 ≤ k)),
        ((friends (c3Graph H k) (domeHome H k g) c).card : ℚ)) /
      ((friends (c3Graph H k) (domeHome H k g) (g, domeZero (by omega : 4 ≤ k))).card : ℚ) =
      ((c3DOf k g + 1 : ℕ) : ℚ) := by
  rw [c3_home_top_friends H hk g, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, div_one, c3_home_mid_deg H hk g]

/-- Total degree in the ENTIRE graph `c3Graph H k` of any edge or incidence top player
`(Sum.inr rest, 0)` is at most `4` (`1` local mid player + at most `3` external players). -/
lemma c3_nonvert_top_deg_le_four {k : ℕ} (hk : 5 ≤ k)
    (S : Finset (DomePlayer H k)) (rest : OrdEdge H ⊕ (OrdEdge H × Bool)) :
    (friends (c3Graph H k) S (Sum.inr rest, domeZero (by omega : 4 ≤ k))).card ≤ 4 := by
  rcases c3DOf_bounds (H := H) hk (Sum.inr rest) with ⟨hd2, hkp⟩
  let hk4 : 4 ≤ k := by omega
  rcases rest with e | ⟨e, side⟩
  · -- Edge top player: neighbors in `G` are a subset of `{(g, 1), b_{e, false}, b_{e, true}}` (size `≤ 3 ≤ 4`)!
    let cand : Finset (DomePlayer H k) :=
      insert (Sum.inr (Sum.inl e), c3MidIdx hk)
        (insert (domeInc H hk4 e false) {domeInc H hk4 e true})
    have hsub : friends (c3Graph H k) S (Sum.inr (Sum.inl e), domeZero hk4) ⊆ cand := by
      intro ⟨g', s⟩ hq
      have hadj := (Finset.mem_filter.1 hq).2
      unfold c3Graph domeGraph at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inl e) : CoreKey H) = g'
      · subst hgg; simp only [↓reduceIte] at hadj
        have htop := (domeLocalAdj_top_iff (pinched := true) (by omega) hkp
          (r := domeZero hk4) rfl).1 hadj
        dsimp [domeB0] at htop
        have hs1 : s = c3MidIdx hk := Fin.ext (show s.val = 1 by omega)
        subst hs1; exact Finset.mem_insert_self _ _
      · simp only [hgg, ↓reduceIte] at hadj
        have hs0 : s = domeZero hk4 := Fin.ext hadj.2.1
        subst hs0
        rcases hadj.2.2 with h1 | ⟨_, _, hh, _⟩
        · rcases h1 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · cases hh
          · cases hc
          · injection hc with hc'; injection hc' with he_eq; subst he_eq
            cases s₁
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · cases hh
    exact (Finset.card_le_card hsub).trans ((card_finset_triple_le _ _ _).trans (by omega))
  · -- Incidence top player: neighbors in `G` are a subset of `{(g, 1), v', e', b_{e, !side}}` (size `≤ 4`)!
    let cand : Finset (DomePlayer H k) :=
      insert (Sum.inr (Sum.inr (e, side)), c3MidIdx hk)
        (insert (domeVert H hk4 (edgeEnd e side))
          (insert (domeEdge H hk4 e) {domeInc H hk4 e (!side)}))
    have hsub : friends (c3Graph H k) S (Sum.inr (Sum.inr (e, side)), domeZero hk4) ⊆ cand := by
      intro ⟨g', s⟩ hq
      have hadj := (Finset.mem_filter.1 hq).2
      unfold c3Graph domeGraph at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inr (e, side)) : CoreKey H) = g'
      · subst hgg; simp only [↓reduceIte] at hadj
        have htop := (domeLocalAdj_top_iff (pinched := true) (by omega) hkp
          (r := domeZero hk4) rfl).1 hadj
        dsimp [domeB0] at htop
        have hs1 : s = c3MidIdx hk := Fin.ext (show s.val = 1 by omega)
        subst hs1; exact Finset.mem_insert_self _ _
      · simp only [hgg, ↓reduceIte] at hadj
        have hs0 : s = domeZero hk4 := Fin.ext hadj.2.1
        subst hs0
        rcases hadj.2.2 with h1 | ⟨e₁, s₁, hh, rfl⟩
        · rcases h1 with ⟨e₁, s₁, hh, hc⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
            subst he_eq; subst hs_eq
            rcases hc with rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · cases hc
          · cases hc
        · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
          subst he_eq; subst hs_eq
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact (Finset.card_le_card hsub).trans (card_finset_quad_le _ _ _ _)

/-- Under `WeaklyBlocks .avgAL`, `C` contains NO internal players (`r.val ≥ 1`) of edge or
incidence gadgets, and NO base players (`r.val ≥ 2`) of vertex gadgets! -/
lemma c3_isolation {k : ℕ} (hk : 5 ≤ k) (hm_pad : 2 * domeKp k ≤ m)
    {C : Finset (DomePlayer H k)}
    (hwb : WeaklyBlocks .avgAL (c3Graph H k) (domeWeight H k) (domeStruct H k) C) :
    (∀ (v : Fin m) (r : Fin (domeKp k)), (Sum.inl v, r) ∈ C → r.val < 2) ∧
    (∀ (rest : OrdEdge H ⊕ (OrdEdge H × Bool)) (r : Fin (domeKp k)),
      (Sum.inr rest, r) ∈ C → r.val = 0) := by
  have hbase_disj : ∀ (g : CoreKey H) (r : Fin (domeKp k)),
      2 ≤ r.val → (g, r) ∉ C := by
    intro g r hr2
    rcases c3DOf_bounds (H := H) hk g with ⟨hd2, hkp⟩
    exact dome_base_clique_disjoint H hm_pad (Or.inr rfl) hwb g (by omega) hkp r hr2
  refine ⟨fun v r hvC => by by_contra hge; exact hbase_disj (Sum.inl v) r (by omega) hvC, ?_⟩
  intro rest r hrC
  by_contra hne0
  have hlt2 : r.val < 2 := by by_contra hge2; exact hbase_disj (Sum.inr rest) r (by omega) hrC
  have hr_eq1 : r = c3MidIdx hk := Fin.ext (show r.val = 1 by omega)
  subst hr_eq1
  -- `(Sum.inr rest, 1) ∈ C`: in `C` its ONLY possible friend is `(Sum.inr rest, 0)` (degree `≤ 4` in `C`),
  -- while in `P_g` it has `1` top friend (degree `1`) and `d ≥ 2` fringe friends (each of degree `kp - 2 ≥ 33`),
  -- so `avgDeg_AL(P_g) ≥ (1 + 2 * 33) / 3 > 5 ≥ 4 + 1 / kp`!
  let g : CoreKey H := Sum.inr rest
  rcases c3DOf_bounds (H := H) hk g with ⟨hd2, hkp⟩
  have hkp35 : 35 ≤ domeKp k := by
    unfold domeKp
    have h4 : 4 ≤ k - 1 := by omega
    have h20 : 20 ≤ k * (k - 1) := by nlinarith
    have h10 : 10 ≤ k * (k - 1) / 2 := by omega
    omega
  let hk4 : 4 ≤ k := by omega
  have hfC_sub : friends (c3Graph H k) C (g, c3MidIdx hk) ⊆ {(g, domeZero hk4)} := by
    rw [friends_dome_internal H true (c3DOf k) _ _ C g (by dsimp [c3MidIdx]; omega)]
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.1 hs with ⟨_, ⟨hl, hsC⟩⟩
    rcases (domeLocalAdj_mid_iff (pinched := true) (by omega) hkp
      (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)).1 hl with hs0 | ⟨hs_b0, _, _⟩
    · exact Finset.mem_singleton.2 (congrArg (Prod.mk g) (Fin.ext hs0))
    · exact False.elim (hbase_disj g s hs_b0 hsC)
  -- Friends of `(g, 1)` in `P_g`: `insert (g, 0) ((fringeIdxSet true kp d).image (g, ·))`!
  have hfP_eq : friends (c3Graph H k) (domeHome H k g) (g, c3MidIdx hk) =
      insert (g, domeZero hk4) ((fringeIdxSet true (domeKp k) (c3DOf k g)).image (fun s => (g, s))) := by
    rw [friends_dome_internal H true (c3DOf k) _ _ (domeHome H k g) g (by dsimp [c3MidIdx]; omega),
      ← Finset.image_insert]
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_domeHome_iff, and_true,
      Finset.mem_insert, fringeIdxSet]
    constructor
    · intro hl
      rcases (domeLocalAdj_mid_iff (pinched := true) (by omega) hkp
        (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)).1 hl with hs0 | ⟨hlo, hhi, _⟩
      · exact Or.inl (Fin.ext hs0)
      · exact Or.inr ⟨hlo, hhi⟩
    · rintro (rfl | ⟨hlo, hhi⟩)
      · exact (domeLocalAdj_mid_iff (pinched := true) (by omega) hkp
          (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)).2 (Or.inl rfl)
      · exact (domeLocalAdj_mid_iff (pinched := true) (by omega) hkp
          (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)).2 (Or.inr ⟨hlo, hhi, Or.inl rfl⟩)
  have hfr_deg_P : ∀ s ∈ fringeIdxSet true (domeKp k) (c3DOf k g),
      (friends (c3Graph H k) (domeHome H k g) (g, s)).card = domeKp k - 2 := by
    intro s hsF
    rcases (Finset.mem_filter.1 hsF).2 with ⟨hlo, _⟩
    rw [dome_base_player_deg H true (c3DOf k) _ _ (domeHome H k g) g (by omega) hkp hlo
      ((mem_domeHome_iff H k g _).2 rfl)]
    have hSB_P : (baseIdxSet true (domeKp k) (c3DOf k g)).filter
        (fun t => (g, t) ∈ domeHome H k g) = baseIdxSet true (domeKp k) (c3DOf k g) := by
      ext t; simp [mem_domeHome_iff]
    have hp_in : (g, fringePartnerIdx true (domeKp k) (c3DOf k g) s) ∈ domeHome H k g :=
      (mem_domeHome_iff H k g _).2 rfl
    rw [hSB_P, card_baseIdxSet (by dsimp [domeB0] at hkp ⊢; omega)]
    simp only [hsF, hp_in, and_self, ↓reduceIte]
    dsimp [domeB0]; omega
  have hlt_u : util .avgAL (c3Graph H k) (domeWeight H k) C (g, c3MidIdx hk) <
      util .avgAL (c3Graph H k) (domeWeight H k) (domeHome H k g) (g, c3MidIdx hk) := by
    refine dome_util_lt_of_avgDeg_drop H (by omega) hm_pad hrC
      (by rw [c3_home_mid_deg H hk g]; omega)
      (fun c hc => by
        rw [hfP_eq] at hc
        rcases Finset.mem_insert.1 hc with rfl | hcf
        · rw [c3_home_top_friends H hk g, Finset.card_singleton]
        · rcases Finset.mem_image.1 hcf with ⟨s, hsF, rfl⟩
          rw [hfr_deg_P s hsF]; omega)
      (Or.inr rfl) (fun h => by cases h) ?_
    intro _
    by_cases hemp : friends (c3Graph H k) C (g, c3MidIdx hk) = ∅
    · exact Or.inl hemp
    · right
      have hne_fC : (friends (c3Graph H k) C (g, c3MidIdx hk)).Nonempty :=
        Finset.nonempty_iff_ne_empty.2 hemp
      -- Since `friends C (g, 1)` is a nonempty subset of `{(g, 0)}`, it equals `{(g, 0)}`!
      have hfC_eq : friends (c3Graph H k) C (g, c3MidIdx hk) = {(g, domeZero hk4)} := by
        rcases hne_fC with ⟨x, hx⟩
        apply Finset.Subset.antisymm hfC_sub
        rw [Finset.singleton_subset_iff]
        rwa [← Finset.mem_singleton.1 (hfC_sub hx)]
      refine ⟨⟨_, hfC_eq ▸ Finset.mem_singleton_self _⟩, ?_⟩
      rw [hfC_eq, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
      have hC4 : ((friends (c3Graph H k) C (g, domeZero hk4)).card : ℚ) ≤ 4 := by
        exact_mod_cast (c3_nonvert_top_deg_le_four H hk C rest)
      -- Lower bound `avgDeg_AL(P_g) ≥ 6` (`1 + d * (kp - 2) ≥ 6 * (d + 1)` since `d ≥ 2` and `kp - 2 ≥ 33`)!
      have h0_not_img : (g, domeZero hk4) ∉
          (fringeIdxSet true (domeKp k) (c3DOf k g)).image (fun s => (g, s)) := by
        intro hm
        rcases Finset.mem_image.1 hm with ⟨s, hsF, heq⟩
        have hlo := (Finset.mem_filter.1 hsF).2.1
        have hs0 := congrArg (fun p => p.2.val) heq
        dsimp [domeZero, domeB0] at hs0 hlo; omega
      have hinj : Function.Injective (fun s : Fin (domeKp k) => ((g, s) : DomePlayer H k)) :=
        fun a b h => congrArg Prod.snd h
      have hP_sum : ∑ c ∈ friends (c3Graph H k) (domeHome H k g) (g, c3MidIdx hk),
          (friends (c3Graph H k) (domeHome H k g) c).card =
          1 + c3DOf k g * (domeKp k - 2) := by
        rw [hfP_eq, Finset.sum_insert h0_not_img, c3_home_top_friends H hk g,
          Finset.card_singleton, Finset.sum_image (fun a _ b _ h => hinj h),
          Finset.sum_congr rfl hfr_deg_P, Finset.sum_const,
          card_fringeIdxSet (by dsimp [domeB0]; omega), smul_eq_mul]
      have hP6 : (6 : ℚ) ≤ (∑ c ∈ friends (c3Graph H k) (domeHome H k g) (g, c3MidIdx hk),
          ((friends (c3Graph H k) (domeHome H k g) c).card : ℚ)) /
          ((friends (c3Graph H k) (domeHome H k g) (g, c3MidIdx hk)).card : ℚ) := by
        rw [c3_home_mid_deg H hk g, le_div_iff₀ (by exact_mod_cast (show 0 < c3DOf k g + 1 by omega))]
        have hnat : 6 * (c3DOf k g + 1) ≤ 1 + c3DOf k g * (domeKp k - 2) := by
          have hk33 : 33 ≤ domeKp k - 2 := by omega
          nlinarith
        have hsum_q : ∑ c ∈ friends (c3Graph H k) (domeHome H k g) (g, c3MidIdx hk),
            ((friends (c3Graph H k) (domeHome H k g) c).card : ℚ) =
            ((1 + c3DOf k g * (domeKp k - 2) : ℕ) : ℚ) := by exact_mod_cast hP_sum
        rw [hsum_q]
        exact_mod_cast hnat
      have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < domeKp k by omega))]
        exact_mod_cast (show 1 ≤ domeKp k by omega)
      linarith
  have hu_ge := hwb.1 (g, c3MidIdx hk) hrC
  change util _ _ _ C _ ≥ util _ _ _ (domeHome H k g) _ at hu_ge
  linarith

/-- Pure-`ℚ` inequality for vertex degree uniformity in Construction 3 (`main.tex` L1176–1182):
If `1 ≤ ℓ`, `2 * kp * ℓ ≤ n`, `7 ≤ kp`, `w = n^4`, `1 ≤ cardC`, and `avgC + 1 / ℓ ≤ 3`, then
`vC + w * ((n + 1) * avgC - (cardC - 1)) < vP + w * ((n + 1) * 3 - (kp - 1))`! -/
private lemma c3_vert_one_div_ell_contra {n w kp ℓ cardC avgC vC vP : ℚ}
    (hw : w = n ^ 4) (hkp : 7 ≤ kp) (hℓ : 1 ≤ ℓ) (hn_ell : 2 * kp * ℓ ≤ n)
    (hn_kp2 : 2 * kp ^ 2 ≤ n) (hC : 1 ≤ cardC)
    (hvC : vC ≤ n ^ 2) (hvP : -(kp - 1) ≤ vP)
    (hdrop : avgC + 1 / ℓ ≤ 3) :
    vC + w * ((n + 1) * avgC - (cardC - 1)) < vP + w * ((n + 1) * 3 - (kp - 1)) := by
  subst hw
  have hℓ_pos : 0 < ℓ := by linarith
  have h1 : (n + 1) * (1 / ℓ) ≤ (n + 1) * (3 - avgC) :=
    mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
  have h2 : 2 * kp ≤ (n + 1) * (1 / ℓ) := by
    rw [mul_one_div, le_div_iff₀ hℓ_pos]
    nlinarith
  have havg_gap : 1 ≤ ((n + 1) * 3 - (kp - 1)) - ((n + 1) * avgC - (cardC - 1)) := by linarith
  have hn_ge98 : 98 ≤ n := by nlinarith
  have hn2_ge : 98 ≤ n ^ 2 := by nlinarith
  have hn4 : 98 * n ^ 2 ≤ n ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hn2_ge (sq_nonneg n)
  have hpow4 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
  have hw_gap : n ^ 4 ≤ n ^ 4 * (((n + 1) * 3 - (kp - 1)) - ((n + 1) * avgC - (cardC - 1))) :=
    le_mul_of_one_le_right (by positivity) havg_gap
  have hkp_le_n : kp ≤ n := by nlinarith
  nlinarith

/-- **Main Correctness Theorem for Construction 3 (`avgAL`):**
For `5 ≤ k`, `3 ∣ k + 1`, and `2 * domeKp k ≤ m`, `HasClique H k` iff `domeStruct H k` is NOT
strictly core-stable in `c3Graph H k` under `avgAL`! -/
theorem c3_avgAL_hasClique_iff_not_strictlyCoreStable
    {k : ℕ} (hk : 5 ≤ k) (hdiv3 : 3 ∣ k + 1) (hm_pad : 2 * domeKp k ≤ m) :
    HasClique H k ↔
      ¬ IsStrictlyCoreStable .avgAL (c3Graph H k) (domeWeight H k) (domeStruct H k) := by
  let hk4 : 4 ≤ k := by omega
  have hkp35 : 35 ≤ domeKp k := by
    unfold domeKp
    have h4 : 4 ≤ k - 1 := by omega
    have h20 : 20 ≤ k * (k - 1) := by nlinarith
    have h10 : 10 ≤ k * (k - 1) / 2 := by omega
    omega
  constructor
  · -- `(⇒)` Given a `k`-clique `K`, construct `C_wit = K.image domeVert ∪ EK.biUnion domeEdgeTriple`!
    rintro ⟨K, hK_card, hK_clq⟩
    unfold IsStrictlyCoreStable
    push Not
    let EK : Finset (OrdEdge H) := Finset.univ.filter (fun e => e.1.1 ∈ K ∧ e.1.2 ∈ K)
    have hEK_card : EK.card = k * (k - 1) / 2 := by
      rw [card_ordEdges_of_isClique H hK_clq, hK_card]
    let C_wit : Finset (DomePlayer H k) :=
      K.image (domeVert H hk4) ∪ EK.biUnion (domeEdgeTriple H hk4)
    have hC_card : C_wit.card = domeKp k := by
      rw [card_domeSubgraphPlayers H hk4 K EK, hK_card, hEK_card]
      rfl
    have hC_zero : ∀ p ∈ C_wit, p.2 = domeZero hk4 := by
      intro p hp
      rcases Finset.mem_union.1 hp with hpV | hpB
      · rcases Finset.mem_image.1 hpV with ⟨v, _, rfl⟩; rfl
      · rcases Finset.mem_biUnion.1 hpB with ⟨e, _, hpE⟩
        unfold domeEdgeTriple at hpE
        rcases Finset.mem_insert.1 hpE with rfl | h1
        · rfl
        · rcases Finset.mem_insert.1 h1 with rfl | h2
          · rfl
          · rw [Finset.mem_singleton] at h2; subst h2; rfl
    -- Exact friend sets in `C_wit` under `c3Graph H k`:
    -- 1. `domeEdge H hk4 e`: `{domeInc e false, domeInc e true}` (size `2`).
    -- 2. `domeInc H hk4 e s`: `{domeVert (edgeEnd e s), domeEdge e, domeInc e (!s)}` (size `3`).
    -- 3. `domeVert H hk4 v`: `{(e, s) | edgeEnd e s = v ∧ e ∈ EK}.image domeInc` (size `k - 1`).
    have hf_edge : ∀ e ∈ EK, friends (c3Graph H k) C_wit (domeEdge H hk4 e) =
        insert (domeInc H hk4 e false) {domeInc H hk4 e true} := by
      intro e he; ext q
      simp only [friends, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hqC, hadj⟩
        rcases q with ⟨g', r'⟩
        have hr0 : r' = domeZero hk4 := hC_zero _ hqC; subst hr0
        unfold c3Graph domeGraph domeEdge at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inr (Sum.inl e) : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
        · simp only [hgg, ↓reduceIte] at hadj
          rcases hadj.2.2 with h1 | ⟨_, _, hh, _⟩
          · rcases h1 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
            · cases hh
            · cases hc
            · injection hc with hc'; injection hc' with he_eq; subst he_eq
              cases s₁ <;> simp [domeInc]
          · cases hh
      · rintro (rfl | rfl)
        · refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩), ?_⟩
          unfold c3Graph domeGraph domeEdge domeInc; dsimp only
          have hne : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, false)) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inl (Or.inr ⟨e, false, rfl, Or.inr rfl⟩)
        · refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩), ?_⟩
          unfold c3Graph domeGraph domeEdge domeInc; dsimp only
          have hne : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, true)) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inl (Or.inr ⟨e, true, rfl, Or.inr rfl⟩)
    have hf_inc : ∀ e ∈ EK, ∀ s : Bool, friends (c3Graph H k) C_wit (domeInc H hk4 e s) =
        insert (domeVert H hk4 (edgeEnd e s))
          (insert (domeEdge H hk4 e) {domeInc H hk4 e (!s)}) := by
      intro e he s
      rcases (Finset.mem_filter.1 he).2 with ⟨h1K, h2K⟩
      have hendK : edgeEnd e s ∈ K := by cases s <;> simp [edgeEnd, h1K, h2K]
      ext q
      simp only [friends, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hqC, hadj⟩
        rcases q with ⟨g', r'⟩
        have hr0 : r' = domeZero hk4 := hC_zero _ hqC; subst hr0
        unfold c3Graph domeGraph domeInc at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inr (Sum.inr (e, s)) : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
        · simp only [hgg, ↓reduceIte] at hadj
          rcases hadj.2.2 with h1 | ⟨e₁, s₁, hh, rfl⟩
          · rcases h1 with ⟨e₁, s₁, hh, hc⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
            · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
              subst he_eq; subst hs_eq
              rcases hc with rfl | rfl <;> simp [domeVert, domeEdge]
            · cases hc
            · cases hc
          · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
            subst he_eq; subst hs_eq
            exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hendK), ?_⟩
          unfold c3Graph domeGraph domeInc domeVert; dsimp only
          have hne : (Sum.inr (Sum.inr (e, s)) : CoreKey H) ≠ Sum.inl (edgeEnd e s) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inl (Or.inl ⟨e, s, rfl, Or.inl rfl⟩)
        · refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_insert_self _ _⟩), ?_⟩
          unfold c3Graph domeGraph domeInc domeEdge; dsimp only
          have hne : (Sum.inr (Sum.inr (e, s)) : CoreKey H) ≠ Sum.inr (Sum.inl e) := by simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inl (Or.inl ⟨e, s, rfl, Or.inr rfl⟩)
        · have hb_not_in : domeInc H hk4 e (!s) ∈ C_wit := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, ?_⟩)
            cases s
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          refine ⟨hb_not_in, ?_⟩
          unfold c3Graph domeGraph domeInc; dsimp only
          have hne : (Sum.inr (Sum.inr (e, s)) : CoreKey H) ≠ Sum.inr (Sum.inr (e, !s)) := by
            cases s <;> simp
          simp only [hne, ↓reduceIte, domeZero, true_and]
          exact Or.inr ⟨e, s, rfl, rfl⟩
    have hf_vert : ∀ v ∈ K, friends (c3Graph H k) C_wit (domeVert H hk4 v) =
        (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
          edgeEnd ps.1 ps.2 = v ∧ ps.1 ∈ EK)).image (fun ps => domeInc H hk4 ps.1 ps.2) := by
      intro v hv; ext q
      simp only [friends, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hqC, hadj⟩
        rcases q with ⟨g', r'⟩
        have hr0 : r' = domeZero hk4 := hC_zero _ hqC; subst hr0
        unfold c3Graph domeGraph domeVert at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inl v : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
        · simp only [hgg, ↓reduceIte] at hadj
          rcases hadj.2.2 with h1 | ⟨_, _, hh, _⟩
          · rcases h1 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
            · cases hh
            · injection hc with hv_eq; subst hv_eq
              have he₁_EK : e₁ ∈ EK := by
                rcases Finset.mem_union.1 hqC with hV | hB
                · rcases Finset.mem_image.1 hV with ⟨_, _, h⟩; unfold domeVert at h; cases congrArg Prod.fst h
                · rcases Finset.mem_biUnion.1 hB with ⟨e', he'EK, hpE⟩
                  unfold domeEdgeTriple at hpE
                  rcases Finset.mem_insert.1 hpE with h | h1'
                  · unfold domeEdge at h; injection (congrArg Prod.fst h) with h'; cases h'
                  · rcases Finset.mem_insert.1 h1' with h | h2
                    · unfold domeInc at h; injection (congrArg Prod.fst h) with h'; injection h' with h''
                      have heq : e₁ = e' := congrArg Prod.fst h''; rwa [heq]
                    · rw [Finset.mem_singleton] at h2; unfold domeInc at h2
                      injection (congrArg Prod.fst h2) with h'; injection h' with h''
                      have heq : e₁ = e' := congrArg Prod.fst h''; rwa [heq]
              exact ⟨(e₁, s₁), ⟨rfl, he₁_EK⟩, rfl⟩
            · cases hc
          · cases hh
      · rintro ⟨⟨e, s⟩, ⟨hend, heEK⟩, rfl⟩
        have hbC : domeInc H hk4 e s ∈ C_wit := by
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, heEK, ?_⟩)
          cases s
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        refine ⟨hbC, ?_⟩
        unfold c3Graph domeGraph domeVert domeInc; dsimp only
        have hne : (Sum.inl v : CoreKey H) ≠ Sum.inr (Sum.inr (e, s)) := by simp
        simp only [hne, ↓reduceIte, domeZero, true_and]
        exact Or.inl (Or.inr ⟨e, s, rfl, Or.inl (congrArg Sum.inl hend.symm)⟩)
    have hf_vert_card : ∀ v ∈ K, (friends (c3Graph H k) C_wit (domeVert H hk4 v)).card = k - 1 := by
      intro v hvK
      rw [hf_vert v hvK, Finset.card_image_of_injective _ (fun a b h => by
        unfold domeInc at h; injection (congrArg Prod.fst h) with h'; injection h')]
      have hbij : (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
          edgeEnd ps.1 ps.2 = v ∧ ps.1 ∈ EK)).card = (K.erase v).card := by
        refine Finset.card_bij (fun ps _ => edgeEnd ps.1 (!ps.2)) ?_ ?_ ?_
        · intro ⟨e, s⟩ hps
          rcases (Finset.mem_filter.1 hps).2 with ⟨hend, heEK⟩
          rcases (Finset.mem_filter.1 heEK).2 with ⟨h1K, h2K⟩
          refine Finset.mem_erase.2 ⟨hend ▸ edgeEnd_ne e s, ?_⟩
          cases s <;> simp [edgeEnd, h1K, h2K]
        · intro ⟨e₁, s₁⟩ hps₁ ⟨e₂, s₂⟩ hps₂ heq_o
          have hend₁ := (Finset.mem_filter.1 hps₁).2.1
          have hend₂ := (Finset.mem_filter.1 hps₂).2.1
          cases s₁ <;> cases s₂
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            exact Prod.ext (Subtype.ext (Prod.ext (hend₁.trans hend₂.symm) heq_o)) rfl
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            have hlt2 := e₂.2.1; rw [← heq_o, hend₂, ← hend₁] at hlt2
            exact False.elim (lt_asymm e₁.2.1 hlt2)
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            have hlt2 := e₂.2.1; rw [hend₂, ← hend₁, ← heq_o] at hlt2
            exact False.elim (lt_asymm e₁.2.1 hlt2)
          · simp [edgeEnd] at hend₁ hend₂ heq_o
            exact Prod.ext (Subtype.ext (Prod.ext heq_o (hend₁.trans hend₂.symm))) rfl
        · intro u hu
          rcases Finset.mem_erase.1 hu with ⟨huv, huK⟩
          have hadj_uv : H.Adj u v := hK_clq huK hvK huv
          by_cases hlt : u < v
          · let e : OrdEdge H := ⟨(u, v), hlt, hadj_uv⟩
            exact ⟨(e, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, huK, hvK⟩⟩, rfl⟩
          · have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
            let e : OrdEdge H := ⟨(v, u), hgt, hadj_uv.symm⟩
            exact ⟨(e, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hvK, huK⟩⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem hvK, hK_card]
    have hf_edge_card : ∀ e ∈ EK, (friends (c3Graph H k) C_wit (domeEdge H hk4 e)).card = 2 := by
      intro e he
      rw [hf_edge e he, Finset.card_insert_of_notMem (by simp [domeInc]), Finset.card_singleton]
    have hf_inc_card : ∀ e ∈ EK, ∀ s : Bool, (friends (c3Graph H k) C_wit (domeInc H hk4 e s)).card = 3 := by
      intro e he s
      rw [hf_inc e he s,
        Finset.card_insert_of_notMem (by simp [domeVert, domeEdge, domeInc]),
        Finset.card_insert_of_notMem (by simp [domeEdge, domeInc]), Finset.card_singleton]
    -- Every `p ∈ C_wit` strictly improves in `util .avgAL` (`avgFriends` ties `P_p`, `val` strictly improves since `deg_C ≥ 2 > 1`)!
    have hall_strict : ∀ p ∈ C_wit,
        util .avgAL (c3Graph H k) (domeWeight H k) C_wit p >
          util .avgAL (c3Graph H k) (domeWeight H k) ((domeStruct H k).home p) p := by
      intro p hp
      have hp_home : p ∈ domeHome H k p.1 := (mem_domeHome_iff H k p.1 p).2 rfl
      have hsub_FC : friends (c3Graph H k) C_wit p ⊆ C_wit := fun c hc => (Finset.mem_filter.1 hc).1
      have hsub_FP : friends (c3Graph H k) (domeHome H k p.1) p ⊆ domeHome H k p.1 :=
        fun c hc => (Finset.mem_filter.1 hc).1
      have hn_pos : (0 : ℚ) < (Fintype.card (DomePlayer H k) : ℚ) + 1 := by positivity
      rcases Finset.mem_union.1 hp with hpV | hpB
      · rcases Finset.mem_image.1 hpV with ⟨v, hvK, rfl⟩
        have hsub_FP' : friends (c3Graph H k) (domeHome H k (Sum.inl v)) (domeVert H hk4 v) ⊆
            domeHome H k (Sum.inl v) := hsub_FP
        have hp_home' : domeVert H hk4 v ∈ domeHome H k (Sum.inl v) := hp_home
        change val _ C_wit (domeVert H hk4 v) + domeWeight H k * avgFriends _ C_wit (domeVert H hk4 v) >
          val _ (domeHome H k (Sum.inl v)) (domeVert H hk4 v) +
            domeWeight H k * avgFriends _ (domeHome H k (Sum.inl v)) (domeVert H hk4 v)
        have hne_FC : (friends (c3Graph H k) C_wit (domeVert H hk4 v)).Nonempty :=
          Finset.card_pos.1 (by rw [hf_vert_card v hvK]; omega)
        have hne_FP : (friends (c3Graph H k) (domeHome H k (Sum.inl v)) (domeVert H hk4 v)).Nonempty :=
          Finset.card_pos.1 (by unfold domeVert; rw [c3_home_top_friends H hk, Finset.card_singleton]; omega)
        unfold avgFriends
        rw [avg_val_eq_of_subset _ hsub_FC hne_FC, avg_val_eq_of_subset _ hsub_FP' hne_FP,
          val_eq_of_mem _ hp, val_eq_of_mem _ hp_home', hC_card, card_domeHome]
        have havg_C : (∑ c ∈ friends (c3Graph H k) C_wit (domeVert H hk4 v),
            ((friends (c3Graph H k) C_wit c).card : ℚ)) /
            ((friends (c3Graph H k) C_wit (domeVert H hk4 v)).card : ℚ) = 3 := by
          have hconst : ∀ c ∈ friends (c3Graph H k) C_wit (domeVert H hk4 v),
              ((friends (c3Graph H k) C_wit c).card : ℚ) = 3 := by
            intro c hc
            rw [hf_vert v hvK] at hc
            rcases Finset.mem_image.1 hc with ⟨⟨e, s⟩, hps, rfl⟩
            exact_mod_cast (hf_inc_card e (Finset.mem_filter.1 hps).2.2 s)
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hf_vert_card v hvK, nsmul_eq_mul,
            mul_div_cancel_left₀ _ (by exact_mod_cast (show k - 1 ≠ 0 by omega))]
        have havg_P := c3_home_top_avgDeg H hk (Sum.inl v)
        dsimp [c3DOf] at havg_P
        rw [havg_C, hf_vert_card v hvK]
        unfold domeVert
        rw [havg_P, c3_home_top_friends H hk (Sum.inl v), Finset.card_singleton]
        have hk1_gt1 : (1 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 < k - 1 by omega)
        have hv_gt := mul_lt_mul_of_pos_left hk1_gt1 hn_pos
        push_cast at havg_P ⊢
        linarith
      · rcases Finset.mem_biUnion.1 hpB with ⟨e, heEK, hpE⟩
        rcases (Finset.mem_filter.1 heEK).2 with ⟨h1K, h2K⟩
        unfold domeEdgeTriple at hpE
        rcases Finset.mem_insert.1 hpE with rfl | h1
        · have hsub_FP' : friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e) ⊆
              domeHome H k (Sum.inr (Sum.inl e)) := hsub_FP
          have hp_home' : domeEdge H hk4 e ∈ domeHome H k (Sum.inr (Sum.inl e)) := hp_home
          change val _ C_wit (domeEdge H hk4 e) + domeWeight H k * avgFriends _ C_wit (domeEdge H hk4 e) >
            val _ (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e) +
              domeWeight H k * avgFriends _ (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e)
          have hne_FC : (friends (c3Graph H k) C_wit (domeEdge H hk4 e)).Nonempty :=
            Finset.card_pos.1 (by rw [hf_edge_card e heEK]; omega)
          have hne_FP : (friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e)).Nonempty :=
            Finset.card_pos.1 (by unfold domeEdge; rw [c3_home_top_friends H hk, Finset.card_singleton]; omega)
          unfold avgFriends
          rw [avg_val_eq_of_subset _ hsub_FC hne_FC, avg_val_eq_of_subset _ hsub_FP' hne_FP,
            val_eq_of_mem _ hp, val_eq_of_mem _ hp_home', hC_card, card_domeHome]
          have havg_C : (∑ c ∈ friends (c3Graph H k) C_wit (domeEdge H hk4 e),
              ((friends (c3Graph H k) C_wit c).card : ℚ)) /
              ((friends (c3Graph H k) C_wit (domeEdge H hk4 e)).card : ℚ) = 3 := by
            rw [hf_edge_card e heEK, hf_edge e heEK,
              Finset.sum_insert (by simp [domeInc]), Finset.sum_singleton,
              hf_inc_card e heEK false, hf_inc_card e heEK true]
            norm_num
          have havg_P := c3_home_top_avgDeg H hk (Sum.inr (Sum.inl e))
          dsimp [c3DOf] at havg_P
          rw [havg_C, hf_edge_card e heEK]
          unfold domeEdge
          rw [havg_P, c3_home_top_friends H hk (Sum.inr (Sum.inl e)), Finset.card_singleton]
          push_cast; linarith
        · have hs_eq : ∃ s : Bool, p = domeInc H hk4 e s := by
            rcases Finset.mem_insert.1 h1 with rfl | h2
            · exact ⟨false, rfl⟩
            · rw [Finset.mem_singleton] at h2; exact ⟨true, h2⟩
          rcases hs_eq with ⟨s, rfl⟩
          have hsub_FP' : friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk4 e s) ⊆
              domeHome H k (Sum.inr (Sum.inr (e, s))) := hsub_FP
          have hp_home' : domeInc H hk4 e s ∈ domeHome H k (Sum.inr (Sum.inr (e, s))) := hp_home
          have hendK : edgeEnd e s ∈ K := by cases s <;> simp [edgeEnd, h1K, h2K]
          change val _ C_wit (domeInc H hk4 e s) + domeWeight H k * avgFriends _ C_wit (domeInc H hk4 e s) >
            val _ (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk4 e s) +
              domeWeight H k * avgFriends _ (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk4 e s)
          have hne_FC : (friends (c3Graph H k) C_wit (domeInc H hk4 e s)).Nonempty :=
            Finset.card_pos.1 (by rw [hf_inc_card e heEK s]; omega)
          have hne_FP : (friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk4 e s)).Nonempty :=
            Finset.card_pos.1 (by unfold domeInc; rw [c3_home_top_friends H hk, Finset.card_singleton]; omega)
          unfold avgFriends
          rw [avg_val_eq_of_subset _ hsub_FC hne_FC, avg_val_eq_of_subset _ hsub_FP' hne_FP,
            val_eq_of_mem _ hp, val_eq_of_mem _ hp_home', hC_card, card_domeHome]
          have havg_C : (∑ c ∈ friends (c3Graph H k) C_wit (domeInc H hk4 e s),
              ((friends (c3Graph H k) C_wit c).card : ℚ)) /
              ((friends (c3Graph H k) C_wit (domeInc H hk4 e s)).card : ℚ) =
              ((c3DOf k (Sum.inr (Sum.inr (e, s))) + 1 : ℕ) : ℚ) := by
            rw [hf_inc_card e heEK s, hf_inc e heEK s,
              Finset.sum_insert (by simp [domeVert, domeEdge, domeInc]),
              Finset.sum_insert (by simp [domeEdge, domeInc]), Finset.sum_singleton,
              hf_vert_card (edgeEnd e s) hendK, hf_edge_card e heEK, hf_inc_card e heEK (!s)]
            rcases hdiv3 with ⟨q, hq3⟩
            dsimp [c3DOf]
            have hq_div : (k + 1) / 3 = q := by omega
            have hk_eq : k - 1 = 3 * q - 2 := by omega
            rw [hq_div, hk_eq, Nat.cast_sub (by omega : 2 ≤ 3 * q)]
            push_cast; ring
          have havg_P := c3_home_top_avgDeg H hk (Sum.inr (Sum.inr (e, s)))
          rw [havg_C, hf_inc_card e heEK s]
          unfold domeInc
          rw [havg_P, c3_home_top_friends H hk (Sum.inr (Sum.inr (e, s))), Finset.card_singleton]
          push_cast; linarith
    have hv₀_K : K.Nonempty := Finset.card_pos.1 (by omega)
    rcases hv₀_K with ⟨v₀, hv₀⟩
    have hv₀_C : domeVert H hk4 v₀ ∈ C_wit := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv₀)
    exact ⟨C_wit, fun p hp => le_of_lt (hall_strict p hp), _, hv₀_C, hall_strict _ hv₀_C⟩
  · -- `(⇐)` Given `WeaklyBlocks .avgAL`, extract a `k`-clique via `c3_isolation` + Claim 3.7 + `obs_clique`!
    intro hnot_st
    unfold IsStrictlyCoreStable at hnot_st
    push Not at hnot_st
    rcases hnot_st with ⟨C, hwb⟩
    rcases c3_isolation H hk hm_pad hwb with ⟨hV_iso, hEB_iso⟩
    -- Friends of `domeEdge` in `C` are a subset of `{domeInc e false, domeInc e true}` (size `≤ 2`)!
    have hfC_edge_sub : ∀ e : OrdEdge H,
        friends (c3Graph H k) C (domeEdge H hk4 e) ⊆
          insert (domeInc H hk4 e false) {domeInc H hk4 e true} := by
      intro e ⟨g', r'⟩ hq
      rcases Finset.mem_filter.1 hq with ⟨hqC, hadj⟩
      unfold c3Graph domeGraph domeEdge at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inl e) : CoreKey H) = g'
      · subst hgg
        have hreq : r' = domeZero hk4 := Fin.ext (hEB_iso (Sum.inl e) r' hqC)
        subst hreq; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
      · simp only [hgg, ↓reduceIte] at hadj
        have hreq : r' = domeZero hk4 := Fin.ext hadj.2.1; subst hreq
        rcases hadj.2.2 with h1 | ⟨_, _, hh, _⟩
        · rcases h1 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · cases hh
          · cases hc
          · injection hc with hc'; injection hc' with he_eq; subst he_eq
            cases s₁ <;> simp [domeInc]
        · cases hh
    -- Friends of `domeInc e s` in `C` are a subset of `{domeVert (edgeEnd e s), domeEdge e, domeInc e (!s)}` (size `≤ 3`)!
    have hfC_inc_sub : ∀ (e : OrdEdge H) (s : Bool),
        friends (c3Graph H k) C (domeInc H hk4 e s) ⊆
          insert (domeVert H hk4 (edgeEnd e s))
            (insert (domeEdge H hk4 e) {domeInc H hk4 e (!s)}) := by
      intro e s ⟨g', r'⟩ hq
      rcases Finset.mem_filter.1 hq with ⟨hqC, hadj⟩
      unfold c3Graph domeGraph domeInc at hadj; dsimp only at hadj
      by_cases hgg : (Sum.inr (Sum.inr (e, s)) : CoreKey H) = g'
      · subst hgg
        have hreq : r' = domeZero hk4 := Fin.ext (hEB_iso (Sum.inr (e, s)) r' hqC)
        subst hreq; simp only [↓reduceIte] at hadj; exact False.elim (domeLocalAdj_irrefl _ hadj)
      · simp only [hgg, ↓reduceIte] at hadj
        have hreq : r' = domeZero hk4 := Fin.ext hadj.2.1; subst hreq
        rcases hadj.2.2 with h1 | ⟨e₁, s₁, hh, rfl⟩
        · rcases h1 with ⟨e₁, s₁, hh, hc⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
          · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
            subst he_eq; subst hs_eq
            rcases hc with rfl | rfl <;> simp [domeVert, domeEdge]
          · cases hc
          · cases hc
        · injection hh with hh'; injection hh' with hh''; injection hh'' with he_eq hs_eq
          subst he_eq; subst hs_eq
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hfC_edge_le2 : ∀ e : OrdEdge H, (friends (c3Graph H k) C (domeEdge H hk4 e)).card ≤ 2 := by
      intro e
      exact (Finset.card_le_card (hfC_edge_sub e)).trans
        (by rw [Finset.card_insert_of_notMem (by simp [domeInc]), Finset.card_singleton])
    have hfC_inc_le3 : ∀ (e : OrdEdge H) (s : Bool),
        (friends (c3Graph H k) C (domeInc H hk4 e s)).card ≤ 3 := by
      intro e s
      exact (Finset.card_le_card (hfC_inc_sub e s)).trans
        (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge, domeInc]),
              Finset.card_insert_of_notMem (by simp [domeEdge, domeInc]), Finset.card_singleton])
    -- **Claim 3.7 (`clm:pinched-dome`)**: If `domeEdge H hk4 e ∈ C`, then
    -- `{domeInc e false, domeInc e true, domeVert e.1.1, domeVert e.1.2} ⊆ C` AND `C.card ≤ domeKp k`!
    have hclm_edge : ∀ e : OrdEdge H, domeEdge H hk4 e ∈ C →
        domeInc H hk4 e false ∈ C ∧ domeInc H hk4 e true ∈ C ∧
        domeVert H hk4 e.1.1 ∈ C ∧ domeVert H hk4 e.1.2 ∈ C ∧ C.card ≤ domeKp k := by
      intro e heC
      have hall3 : (friends (c3Graph H k) C (domeEdge H hk4 e)).Nonempty ∧
          ∀ c ∈ friends (c3Graph H k) C (domeEdge H hk4 e),
            (friends (c3Graph H k) C c).card = 3 := by
        by_contra hnot
        have hlt_u : util .avgAL (c3Graph H k) (domeWeight H k) C (domeEdge H hk4 e) <
            util .avgAL (c3Graph H k) (domeWeight H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e) := by
          refine dome_util_lt_of_avgDeg_drop H (by omega) hm_pad heC
            (by
              change 1 ≤ (friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inl e)))
                (Sum.inr (Sum.inl e), domeZero hk4)).card
              rw [c3_home_top_friends H hk, Finset.card_singleton])
            (fun c hc => by
              change c ∈ friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inl e)))
                (Sum.inr (Sum.inl e), domeZero hk4) at hc
              rw [c3_home_top_friends H hk, Finset.mem_singleton] at hc
              change 1 ≤ (friends (c3Graph H k) _ c).card
              rw [hc, c3_home_mid_deg H hk]; omega)
            (Or.inr rfl) (fun h => by cases h) ?_
          intro _
          by_cases hemp : friends (c3Graph H k) C (domeEdge H hk4 e) = ∅
          · exact Or.inl hemp
          · right
            have hne_fC : (friends (c3Graph H k) C (domeEdge H hk4 e)).Nonempty :=
              Finset.nonempty_iff_ne_empty.2 hemp
            refine ⟨hne_fC, ?_⟩
            have havg_P := c3_home_top_avgDeg H hk (Sum.inr (Sum.inl e))
            dsimp [c3DOf] at havg_P
            unfold c3Graph at havg_P
            rw [havg_P]
            change ((∑ c ∈ friends (c3Graph H k) C (domeEdge H hk4 e),
                ((friends (c3Graph H k) C c).card : ℚ)) /
              ((friends (c3Graph H k) C (domeEdge H hk4 e)).card : ℚ)) + 1 / (domeKp k : ℚ) ≤ 3
            have hfc_le3 : ∀ c ∈ friends (c3Graph H k) C (domeEdge H hk4 e),
                (friends (c3Graph H k) C c).card ≤ 3 := by
              intro c hc
              rcases Finset.mem_insert.1 (hfC_edge_sub e hc) with rfl | h1
              · exact hfC_inc_le3 e false
              · rw [Finset.mem_singleton.1 h1]; exact hfC_inc_le3 e true
            have hex : ∃ c₀ ∈ friends (c3Graph H k) C (domeEdge H hk4 e),
                (friends (c3Graph H k) C c₀).card ≤ 2 := by
              by_contra hall_ge3
              apply hnot
              refine ⟨hne_fC, fun c hc => ?_⟩
              have hle := hfc_le3 c hc
              have hn2 : ¬ (friends (c3Graph H k) C c).card ≤ 2 := fun h2 => hall_ge3 ⟨c, hc, h2⟩
              omega
            rcases hex with ⟨c₀, hc₀, hc₀_le2⟩
            let T := friends (c3Graph H k) C (domeEdge H hk4 e)
            have hT_le2 : T.card ≤ 2 := hfC_edge_le2 e
            have hT_pos_nat : 1 ≤ T.card := Finset.card_pos.2 hne_fC
            have hsum_strict : (∑ c ∈ T, (friends (c3Graph H k) C c).card) + 1 ≤ 3 * T.card := by
              have hsum_er : ∑ c ∈ T, (friends (c3Graph H k) C c).card =
                  (friends (c3Graph H k) C c₀).card + ∑ c ∈ T.erase c₀, (friends (c3Graph H k) C c).card :=
                (Finset.add_sum_erase _ _ hc₀).symm
              rw [hsum_er]
              have her : ∑ c ∈ T.erase c₀, (friends (c3Graph H k) C c).card ≤ 3 * (T.erase c₀).card := by
                have h1 : ∑ c ∈ T.erase c₀, (friends (c3Graph H k) C c).card ≤ ∑ _c ∈ T.erase c₀, 3 :=
                  Finset.sum_le_sum fun c hc => hfc_le3 c (Finset.mem_of_mem_erase hc)
                simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
              have hcard_er : (T.erase c₀).card = T.card - 1 := Finset.card_erase_of_mem hc₀
              omega
            have hT_pos : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast hT_pos_nat
            have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 / (T.card : ℚ) :=
              one_div_le_one_div_of_le hT_pos (by exact_mod_cast (show T.card ≤ domeKp k by omega))
            have hdiv : ((∑ c ∈ T, ((friends (c3Graph H k) C c).card : ℚ)) + 1) / (T.card : ℚ) ≤ 3 := by
              rw [div_le_iff₀ hT_pos]
              exact_mod_cast hsum_strict
            rw [add_div] at hdiv
            linarith
        have hu_ge := hwb.1 (domeEdge H hk4 e) heC
        change util _ _ _ C _ ≥ util _ _ _ (domeHome H k (Sum.inr (Sum.inl e))) _ at hu_ge
        linarith
      -- Pick `c₀ ∈ friends C e'`: `c₀ = domeInc e s₀` has `3` friends in `C`, forcing `{v₀', e', domeInc e (!s₀)} ⊆ C`!
      rcases hall3.1 with ⟨c₀, hc₀_f⟩
      have hs₀_ex : ∃ s₀ : Bool, c₀ = domeInc H hk4 e s₀ := by
        rcases Finset.mem_insert.1 (hfC_edge_sub e hc₀_f) with rfl | h1
        · exact ⟨false, rfl⟩
        · exact ⟨true, Finset.mem_singleton.1 h1⟩
      rcases hs₀_ex with ⟨s₀, rfl⟩
      have hfb₀_eq : friends (c3Graph H k) C (domeInc H hk4 e s₀) =
          insert (domeVert H hk4 (edgeEnd e s₀))
            (insert (domeEdge H hk4 e) {domeInc H hk4 e (!s₀)}) :=
        Finset.eq_of_subset_of_card_le (hfC_inc_sub e s₀)
          (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge, domeInc]),
                Finset.card_insert_of_notMem (by simp [domeEdge, domeInc]),
                Finset.card_singleton, hall3.2 _ hc₀_f])
      have hb_other_C : domeInc H hk4 e (!s₀) ∈ C :=
        (Finset.mem_filter.1 (hfb₀_eq ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
      have hb_other_f : domeInc H hk4 e (!s₀) ∈ friends (c3Graph H k) C (domeEdge H hk4 e) := by
        refine Finset.mem_filter.2 ⟨hb_other_C, ?_⟩
        unfold c3Graph domeGraph domeEdge domeInc; dsimp only
        have hne : (Sum.inr (Sum.inl e) : CoreKey H) ≠ Sum.inr (Sum.inr (e, !s₀)) := by simp
        simp only [hne, ↓reduceIte, domeZero, true_and]
        exact Or.inl (Or.inr ⟨e, !s₀, rfl, Or.inr rfl⟩)
      have hfb₁_eq : friends (c3Graph H k) C (domeInc H hk4 e (!s₀)) =
          insert (domeVert H hk4 (edgeEnd e (!s₀)))
            (insert (domeEdge H hk4 e) {domeInc H hk4 e (!!s₀)}) :=
        Finset.eq_of_subset_of_card_le (hfC_inc_sub e (!s₀))
          (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge, domeInc]),
                Finset.card_insert_of_notMem (by simp [domeEdge, domeInc]),
                Finset.card_singleton, hall3.2 _ hb_other_f])
      have hb0_C : domeInc H hk4 e false ∈ C := by
        cases s₀
        · exact (Finset.mem_filter.1 hc₀_f).1
        · exact hb_other_C
      have hb1_C : domeInc H hk4 e true ∈ C := by
        cases s₀
        · exact hb_other_C
        · exact (Finset.mem_filter.1 hc₀_f).1
      have hx_C : domeVert H hk4 e.1.1 ∈ C := by
        cases s₀
        · exact (Finset.mem_filter.1 (hfb₀_eq ▸ Finset.mem_insert_self _ _)).1
        · exact (Finset.mem_filter.1 (hfb₁_eq ▸ Finset.mem_insert_self _ _)).1
      have hy_C : domeVert H hk4 e.1.2 ∈ C := by
        cases s₀
        · exact (Finset.mem_filter.1 (hfb₁_eq ▸ Finset.mem_insert_self _ _)).1
        · exact (Finset.mem_filter.1 (hfb₀_eq ▸ Finset.mem_insert_self _ _)).1
      -- Moreover `friends C e' = {b0, b1}` (card `2`)!
      have hfe_eq : friends (c3Graph H k) C (domeEdge H hk4 e) =
          insert (domeInc H hk4 e false) {domeInc H hk4 e true} := by
        apply Finset.Subset.antisymm (hfC_edge_sub e)
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz1
        · cases s₀
          · exact hc₀_f
          · exact hb_other_f
        · rw [Finset.mem_singleton.1 hz1]
          cases s₀
          · exact hb_other_f
          · exact hc₀_f
      have hfe_card2 : (friends (c3Graph H k) C (domeEdge H hk4 e)).card = 2 := by
        rw [hfe_eq, Finset.card_insert_of_notMem (by simp [domeInc]), Finset.card_singleton]
      -- Deduce `C.card ≤ domeKp k` (`main.tex` L1171): if `C.card ≥ domeKp k + 1`,
      -- `util .avgAL C e' - util .avgAL P_e e' = (n + 1) - (n^4 + 1) * (C.card - kp) < 0`!
      have hC_le : C.card ≤ domeKp k := by
        by_contra hgt_kp
        have hC_ge_kp1 : domeKp k + 1 ≤ C.card := by omega
        have hu_ge := hwb.1 (domeEdge H hk4 e) heC
        change val _ C (domeEdge H hk4 e) + domeWeight H k * avgFriends _ C (domeEdge H hk4 e) ≥
          val _ (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e) +
            domeWeight H k * avgFriends _ (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e) at hu_ge
        unfold avgFriends at hu_ge
        have hsub_FC : friends (c3Graph H k) C (domeEdge H hk4 e) ⊆ C :=
          fun c hc => (Finset.mem_filter.1 hc).1
        have hsub_FP : friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e) ⊆
            domeHome H k (Sum.inr (Sum.inl e)) :=
          fun c hc => (Finset.mem_filter.1 hc).1
        have hne_FP : (friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inl e))) (domeEdge H hk4 e)).Nonempty :=
          Finset.card_pos.1 (by unfold domeEdge; rw [c3_home_top_friends H hk, Finset.card_singleton]; omega)
        rw [avg_val_eq_of_subset _ hsub_FC hall3.1, avg_val_eq_of_subset _ hsub_FP hne_FP,
          val_eq_of_mem _ heC,
          val_eq_of_mem _ ((mem_domeHome_iff H k (Sum.inr (Sum.inl e)) (domeEdge H hk4 e)).2 rfl),
          card_domeHome] at hu_ge
        have havg_C3 : (∑ c ∈ friends (c3Graph H k) C (domeEdge H hk4 e),
            ((friends (c3Graph H k) C c).card : ℚ)) /
            ((friends (c3Graph H k) C (domeEdge H hk4 e)).card : ℚ) = 3 := by
          rw [Finset.sum_congr rfl (fun c hc => show ((friends (c3Graph H k) C c).card : ℚ) = 3 by
            exact_mod_cast (hall3.2 c hc)),
            Finset.sum_const, hfe_card2, nsmul_eq_mul]
          norm_num
        have havg_P3 := c3_home_top_avgDeg H hk (Sum.inr (Sum.inl e))
        dsimp [c3DOf] at havg_P3
        rw [havg_C3, hfe_card2] at hu_ge
        unfold domeEdge at hu_ge
        rw [havg_P3, c3_home_top_friends H hk (Sum.inr (Sum.inl e)),
          Finset.card_singleton] at hu_ge
        have hw_eq : domeWeight H k = (Fintype.card (DomePlayer H k) : ℚ) ^ 4 := rfl
        rw [hw_eq] at hu_ge
        have hn_nat : 2 * domeKp k * domeKp k ≤ Fintype.card (DomePlayer H k) := by
          rw [card_domePlayer_eq H k]; nlinarith
        have hn_ge2 : (2 : ℚ) ≤ (Fintype.card (DomePlayer H k) : ℚ) := by
          exact_mod_cast (show 2 ≤ Fintype.card (DomePlayer H k) by nlinarith)
        have hn2_ge4 : 4 ≤ (Fintype.card (DomePlayer H k) : ℚ) ^ 2 := by nlinarith
        have hn4_ge : 4 * (Fintype.card (DomePlayer H k) : ℚ) ^ 2 ≤
            (Fintype.card (DomePlayer H k) : ℚ) ^ 2 * (Fintype.card (DomePlayer H k) : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right hn2_ge4 (sq_nonneg _)
        have hpow4 : (Fintype.card (DomePlayer H k) : ℚ) ^ 2 * (Fintype.card (DomePlayer H k) : ℚ) ^ 2 =
            (Fintype.card (DomePlayer H k) : ℚ) ^ 4 := by ring
        have hCq : (domeKp k : ℚ) + 1 ≤ (C.card : ℚ) := by exact_mod_cast hC_ge_kp1
        have hw_mul : (Fintype.card (DomePlayer H k) : ℚ) ^ 4 ≤
            (Fintype.card (DomePlayer H k) : ℚ) ^ 4 * ((C.card : ℚ) - (domeKp k : ℚ)) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        push_cast at hu_ge
        nlinarith
      exact ⟨hb0_C, hb1_C, hx_C, hy_C, hC_le⟩
    -- Define `V_sub` and `E_sub`
    let V_sub : Finset (Fin m) := Finset.univ.filter (fun v => domeVert H hk4 v ∈ C)
    let E_sub : Finset (OrdEdge H) := Finset.univ.filter (fun e => domeEdge H hk4 e ∈ C)
    have hends : ∀ e ∈ E_sub, e.1.1 ∈ V_sub ∧ e.1.2 ∈ V_sub := by
      intro e he
      rcases hclm_edge e (Finset.mem_filter.1 he).2 with ⟨_, _, hx, hy, _⟩
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
             Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    -- Vertex minimum degree `k - 1` (`main.tex` L1176–1199)!
    have hmindeg : ∀ x ∈ V_sub,
        k - 1 ≤ (E_sub.filter (fun e => e.1.1 = x ∨ e.1.2 = x)).card := by
      intro x hx
      have hxC := (Finset.mem_filter.1 hx).2
      let Fx := friends (c3Graph H k) C (domeVert H hk4 x)
      -- First: `Fx.Nonempty` (otherwise `dome_util_lt_of_avgDeg_drop` kills `x' ∈ C`)!
      have hFx_ne : Fx.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hlt_u : util .avgAL (c3Graph H k) (domeWeight H k) C (domeVert H hk4 x) <
            util .avgAL (c3Graph H k) (domeWeight H k) (domeHome H k (Sum.inl x)) (domeVert H hk4 x) :=
          dome_util_lt_of_avgDeg_drop H (by omega) hm_pad hxC
          (by
            change 1 ≤ (friends (c3Graph H k) (domeHome H k (Sum.inl x)) (Sum.inl x, domeZero hk4)).card
            rw [c3_home_top_friends H hk, Finset.card_singleton])
          (fun c hc => by
            change c ∈ friends (c3Graph H k) (domeHome H k (Sum.inl x)) (Sum.inl x, domeZero hk4) at hc
            rw [c3_home_top_friends H hk, Finset.mem_singleton] at hc
            change 1 ≤ (friends (c3Graph H k) _ c).card
            rw [hc, c3_home_mid_deg H hk]; omega)
          (Or.inr rfl) (fun h => by cases h) (fun _ => Or.inl hemp)
        have hu_ge := hwb.1 (domeVert H hk4 x) hxC
        change util _ _ _ C _ ≥ util _ _ _ (domeHome H k (Sum.inl x)) _ at hu_ge
        linarith
      -- Characterize every `z ∈ Fx`: either `(Sum.inl x, c3MidIdx hk)` (of degree `1` in `C`!),
      -- or `domeInc H hk4 e s` with `edgeEnd e s = x` (of degree `≤ 3` in `C`, and `= 3` implies `e ∈ E_sub`)!
      have hz_fx_props : ∀ z ∈ Fx,
          (z = (Sum.inl x, c3MidIdx hk) ∧ (friends (c3Graph H k) C z).card ≤ 1) ∨
          (∃ (e : OrdEdge H) (s : Bool), edgeEnd e s = x ∧ z = domeInc H hk4 e s ∧
            (friends (c3Graph H k) C z).card ≤ 3 ∧
            ((friends (c3Graph H k) C z).card = 3 → domeEdge H hk4 e ∈ C)) := by
        intro ⟨g', r'⟩ hz
        rcases Finset.mem_filter.1 hz with ⟨hzC, hadj⟩
        unfold c3Graph domeGraph domeVert at hadj; dsimp only at hadj
        by_cases hgg : (Sum.inl x : CoreKey H) = g'
        · subst hgg; simp only [↓reduceIte] at hadj
          rcases c3DOf_bounds (H := H) hk (Sum.inl x) with ⟨hd2, hkp⟩
          have htop := (domeLocalAdj_top_iff (pinched := true) (by omega) hkp
            (r := domeZero hk4) rfl).1 hadj
          dsimp [domeB0] at htop
          have hr1 : r' = c3MidIdx hk := Fin.ext (show r'.val = 1 by omega)
          subst hr1
          left; refine ⟨rfl, ?_⟩
          have hf_sub : friends (c3Graph H k) C (Sum.inl x, c3MidIdx hk) ⊆ {domeVert H hk4 x} := by
            rw [friends_dome_internal H true (c3DOf k) _ _ C (Sum.inl x) (by dsimp [c3MidIdx]; omega)]
            intro q hq
            rcases Finset.mem_image.1 hq with ⟨s, hs, rfl⟩
            rcases Finset.mem_filter.1 hs with ⟨_, ⟨hl, hsC⟩⟩
            rcases (domeLocalAdj_mid_iff (pinched := true) (by omega) hkp
              (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)).1 hl with hs0 | ⟨hs_b0, _, _⟩
            · exact Finset.mem_singleton.2 (congrArg (Prod.mk (Sum.inl x)) (Fin.ext hs0))
            · have := hV_iso x s hsC; dsimp [domeB0] at hs_b0; omega
          exact (Finset.card_le_card hf_sub).trans (by simp)
        · simp only [hgg, ↓reduceIte] at hadj
          have hreq : r' = domeZero hk4 := Fin.ext hadj.2.1; subst hreq
          rcases hadj.2.2 with h1 | ⟨_, _, hh, _⟩
          · rcases h1 with ⟨e₁, s₁, hh, _⟩ | ⟨e₁, s₁, rfl, hc | hc⟩
            · cases hh
            · injection hc with hx_eq
              right
              refine ⟨e₁, s₁, hx_eq.symm, rfl, hfC_inc_le3 e₁ s₁, fun hcard3 => ?_⟩
              change (friends (c3Graph H k) C (domeInc H hk4 e₁ s₁)).card = 3 at hcard3
              have hfeq := Finset.eq_of_subset_of_card_le (hfC_inc_sub e₁ s₁)
                (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge, domeInc]),
                      Finset.card_insert_of_notMem (by simp [domeEdge, domeInc]),
                      Finset.card_singleton, hcard3])
              exact (Finset.mem_filter.1 (hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
            · cases hc
          · cases hh
      -- Bound `Fx.card - 1 ≤ Fintype.card (OrdEdge H)` so `2 * domeKp k * Fx.card ≤ Fintype.card (DomePlayer H k)`!
      have hFx_erase_le_ord : (Fx.erase (Sum.inl x, c3MidIdx hk)).card ≤ Fintype.card (OrdEdge H) := by
        let projE : DomePlayer H k → Option (OrdEdge H) := fun p =>
          match p.1 with
          | Sum.inr (Sum.inr (e, _)) => some e
          | _ => none
        have hinj_E : Set.InjOn projE (Fx.erase (Sum.inl x, c3MidIdx hk)) := by
          intro p₁ hp₁ p₂ hp₂ heq_opt
          rcases Finset.mem_erase.1 hp₁ with ⟨hne₁, hp₁F⟩
          rcases Finset.mem_erase.1 hp₂ with ⟨hne₂, hp₂F⟩
          rcases hz_fx_props p₁ hp₁F with ⟨h1, _⟩ | ⟨e₁, s₁, hend₁, rfl, _, _⟩
          · exact False.elim (hne₁ h1)
          · rcases hz_fx_props p₂ hp₂F with ⟨h2, _⟩ | ⟨e₂, s₂, hend₂, rfl, _, _⟩
            · exact False.elim (hne₂ h2)
            · dsimp [projE, domeInc] at heq_opt
              injection heq_opt with he_eq; subst he_eq
              have hs_eq : s₁ = s₂ := by
                cases s₁ <;> cases s₂
                · rfl
                · simp [edgeEnd] at hend₁ hend₂; exact False.elim ((ne_of_lt e₁.2.1) (hend₁.trans hend₂.symm))
                · simp [edgeEnd] at hend₁ hend₂; exact False.elim ((ne_of_lt e₁.2.1) (hend₂.trans hend₁.symm))
                · rfl
              rw [hs_eq]
        have hsub_some : (Fx.erase (Sum.inl x, c3MidIdx hk)).image projE ⊆
            Finset.univ.image (Option.some : OrdEdge H → Option (OrdEdge H)) := by
          intro o ho
          rcases Finset.mem_image.1 ho with ⟨p, hp, rfl⟩
          rcases Finset.mem_erase.1 hp with ⟨hne, hpF⟩
          rcases hz_fx_props p hpF with ⟨h1, _⟩ | ⟨e, s, _, rfl, _, _⟩
          · exact False.elim (hne h1)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
        have hle := Finset.card_le_card hsub_some
        rw [Finset.card_image_of_injOn hinj_E,
          Finset.card_image_of_injective _ (Option.some_injective (OrdEdge H)), Finset.card_univ] at hle
        exact hle
      have hn_ell_nat : 2 * domeKp k * Fx.card ≤ Fintype.card (DomePlayer H k) := by
        have hFx_le : Fx.card ≤ (Fx.erase (Sum.inl x, c3MidIdx hk)).card + 1 := by
          by_cases hm : (Sum.inl x, c3MidIdx hk) ∈ Fx
          · rw [Finset.card_erase_of_mem hm]; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        have hm4 : 4 ≤ m := by omega
        have hcore_ge : 2 * Fx.card ≤ m + 3 * Fintype.card (OrdEdge H) := by omega
        rw [card_domePlayer_eq H k]
        calc 2 * domeKp k * Fx.card = (2 * Fx.card) * domeKp k := by ring
          _ ≤ (m + 3 * Fintype.card (OrdEdge H)) * domeKp k := Nat.mul_le_mul_right _ hcore_ge
      -- Deduce EVERY `z ∈ Fx` has `(friends C z).card = 3` (`main.tex` L1176–1182)!
      have hFx_all3 : ∀ z ∈ Fx, (friends (c3Graph H k) C z).card = 3 := by
        intro z₀ hz₀
        have hz₀_le3 : (friends (c3Graph H k) C z₀).card ≤ 3 := by
          rcases hz_fx_props z₀ hz₀ with ⟨_, h1⟩ | ⟨_, _, _, _, h3, _⟩ <;> omega
        by_contra hne3
        have hz₀_le2 : (friends (c3Graph H k) C z₀).card ≤ 2 := by omega
        have hfc_le3 : ∀ z ∈ Fx, (friends (c3Graph H k) C z).card ≤ 3 := by
          intro z hz
          rcases hz_fx_props z hz with ⟨_, h1⟩ | ⟨_, _, _, _, h3, _⟩ <;> omega
        have hsum_strict : (∑ z ∈ Fx, (friends (c3Graph H k) C z).card) + 1 ≤ 3 * Fx.card := by
          rw [← Finset.add_sum_erase _ _ hz₀]
          have her : ∑ z ∈ Fx.erase z₀, (friends (c3Graph H k) C z).card ≤ 3 * (Fx.erase z₀).card := by
            have h1 : ∑ z ∈ Fx.erase z₀, (friends (c3Graph H k) C z).card ≤ ∑ _z ∈ Fx.erase z₀, 3 :=
              Finset.sum_le_sum fun z hz => hfc_le3 z (Finset.mem_of_mem_erase hz)
            simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
          have hcard_er := Finset.card_erase_of_mem hz₀
          have hFx_pos : 1 ≤ Fx.card := Finset.card_pos.2 hFx_ne
          omega
        have hFx_pos_q : (0 : ℚ) < (Fx.card : ℚ) := by exact_mod_cast (Finset.card_pos.2 hFx_ne)
        have havg_drop : (∑ z ∈ Fx, ((friends (c3Graph H k) C z).card : ℚ)) / (Fx.card : ℚ) +
            1 / (Fx.card : ℚ) ≤ 3 := by
          rw [← add_div, div_le_iff₀ hFx_pos_q]
          exact_mod_cast hsum_strict
        have hu_ge := hwb.1 (domeVert H hk4 x) hxC
        change val _ C (domeVert H hk4 x) + domeWeight H k * avgFriends _ C (domeVert H hk4 x) ≥
          val _ (domeHome H k (Sum.inl x)) (domeVert H hk4 x) +
            domeWeight H k * avgFriends _ (domeHome H k (Sum.inl x)) (domeVert H hk4 x) at hu_ge
        unfold avgFriends at hu_ge
        have hsub_FC : friends (c3Graph H k) C (domeVert H hk4 x) ⊆ C :=
          fun c hc => (Finset.mem_filter.1 hc).1
        have hsub_FP : friends (c3Graph H k) (domeHome H k (Sum.inl x)) (domeVert H hk4 x) ⊆
            domeHome H k (Sum.inl x) :=
          fun c hc => (Finset.mem_filter.1 hc).1
        have hne_FP : (friends (c3Graph H k) (domeHome H k (Sum.inl x)) (domeVert H hk4 x)).Nonempty :=
          Finset.card_pos.1 (by unfold domeVert; rw [c3_home_top_friends H hk, Finset.card_singleton]; omega)
        rw [avg_val_eq_of_subset _ hsub_FC hFx_ne, avg_val_eq_of_subset _ hsub_FP hne_FP,
          card_domeHome] at hu_ge
        have havg_Px := c3_home_top_avgDeg H hk (Sum.inl x)
        dsimp [c3DOf] at havg_Px
        unfold domeVert at hu_ge
        rw [havg_Px] at hu_ge
        push_cast at hu_ge
        have hvC_sq := val_le_card_sq (c3Graph H k) C (domeVert H hk4 x)
        have hvP_ge : -((domeKp k : ℚ) - 1) ≤
            val (c3Graph H k) (domeHome H k (Sum.inl x)) (domeVert H hk4 x) := by
          rw [val_eq_of_mem _ ((mem_domeHome_iff H k (Sum.inl x) (domeVert H hk4 x)).2 rfl), card_domeHome]
          unfold domeVert
          rw [c3_home_top_friends H hk (Sum.inl x), Finset.card_singleton]
          have hn0 : (0 : ℚ) ≤ (Fintype.card (DomePlayer H k) : ℚ) := Nat.cast_nonneg _
          nlinarith
        have hn_kp2 : 2 * (domeKp k : ℚ) ^ 2 ≤ (Fintype.card (DomePlayer H k) : ℚ) := by
          have hn_nat2 : 2 * domeKp k * domeKp k ≤ Fintype.card (DomePlayer H k) := by
            rw [card_domePlayer_eq H k]; nlinarith
          have hq : 2 * (domeKp k : ℚ) * (domeKp k : ℚ) ≤ (Fintype.card (DomePlayer H k) : ℚ) := by
            exact_mod_cast hn_nat2
          nlinarith
        have hlt_u := c3_vert_one_div_ell_contra (rfl : domeWeight H k = _)
          (by exact_mod_cast (show 7 ≤ domeKp k by omega))
          (by exact_mod_cast (show 1 ≤ Fx.card from Finset.card_pos.2 hFx_ne))
          (by exact_mod_cast hn_ell_nat) hn_kp2
          (show (1 : ℚ) ≤ (C.card : ℚ) by exact_mod_cast (show 1 ≤ C.card from Finset.card_pos.2 ⟨_, hxC⟩))
          hvC_sq hvP_ge havg_drop
        dsimp [Fx] at hlt_u
        unfold domeVert at hlt_u
        linarith
      -- Therefore NO mid player is in `Fx`, AND every `z ∈ Fx` gives an incident edge `e ∈ E_sub`!
      -- Moreover pick one `z₀ ∈ Fx` (`z₀ = domeInc e₀ s₀` with `e₀ ∈ E_sub`) and inspect `b_{x, e₀}` (`main.tex` L1188–1198)!
      rcases hFx_ne with ⟨z₀, hz₀⟩
      have hex_e₀ : ∃ (e₀ : OrdEdge H) (s₀ : Bool),
          edgeEnd e₀ s₀ = x ∧ z₀ = domeInc H hk4 e₀ s₀ ∧ domeEdge H hk4 e₀ ∈ C := by
        rcases hz_fx_props z₀ hz₀ with ⟨_, h1⟩ | ⟨e₀, s₀, hend, rfl, _, himp⟩
        · have h3 := hFx_all3 z₀ hz₀; omega
        · exact ⟨e₀, s₀, hend, rfl, himp (hFx_all3 _ hz₀)⟩
      rcases hex_e₀ with ⟨e₀, s₀, hend₀, rfl, he₀C⟩
      have hb₀_C : domeInc H hk4 e₀ s₀ ∈ C := (Finset.mem_filter.1 hz₀).1
      -- Show `k - 1 ≤ Fx.card` by evaluating `util .avgAL` at `domeInc H hk4 e₀ s₀`!
      have hFx_ge_k1 : k - 1 ≤ Fx.card := by
        by_contra hlt_Fx
        have hFx_le_k2 : Fx.card ≤ k - 2 := by omega
        -- Friends of `b₀ = domeInc e₀ s₀` in `C` is `{domeVert x, domeEdge e₀, domeInc e₀ (!s₀)}` (size `3`),
        -- whose degrees in `C` are `Fx.card ≤ k - 2`, `2` (`hfC_edge_le2 e₀`), and `3` (`hfC_inc_le3 e₀ (!s₀)`)!
        have hfb₀_eq : friends (c3Graph H k) C (domeInc H hk4 e₀ s₀) =
            insert (domeVert H hk4 (edgeEnd e₀ s₀))
              (insert (domeEdge H hk4 e₀) {domeInc H hk4 e₀ (!s₀)}) :=
          Finset.eq_of_subset_of_card_le (hfC_inc_sub e₀ s₀)
            (by rw [Finset.card_insert_of_notMem (by simp [domeVert, domeEdge, domeInc]),
                  Finset.card_insert_of_notMem (by simp [domeEdge, domeInc]),
                  Finset.card_singleton, hFx_all3 _ hz₀])
        have hlt_b₀ : util .avgAL (c3Graph H k) (domeWeight H k) C (domeInc H hk4 e₀ s₀) <
            util .avgAL (c3Graph H k) (domeWeight H k)
              (domeHome H k (Sum.inr (Sum.inr (e₀, s₀)))) (domeInc H hk4 e₀ s₀) := by
          refine dome_util_lt_of_avgDeg_drop H (by omega) hm_pad hb₀_C
            (by
              change 1 ≤ (friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inr (e₀, s₀))))
                (Sum.inr (Sum.inr (e₀, s₀)), domeZero hk4)).card
              rw [c3_home_top_friends H hk, Finset.card_singleton])
            (fun c hc => by
              change c ∈ friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inr (e₀, s₀))))
                (Sum.inr (Sum.inr (e₀, s₀)), domeZero hk4) at hc
              rw [c3_home_top_friends H hk, Finset.mem_singleton] at hc
              change 1 ≤ (friends (c3Graph H k) _ c).card
              rw [hc, c3_home_mid_deg H hk]; omega)
            (Or.inr rfl) (fun h => by cases h) ?_
          intro _
          right
          refine ⟨Finset.card_pos.1 (by
            change 0 < (friends (c3Graph H k) C (domeInc H hk4 e₀ s₀)).card
            rw [hFx_all3 _ hz₀]; omega), ?_⟩
          have havg_P := c3_home_top_avgDeg H hk (Sum.inr (Sum.inr (e₀, s₀)))
          unfold c3Graph at havg_P
          rw [havg_P]
          change ((∑ c ∈ friends (c3Graph H k) C (domeInc H hk4 e₀ s₀),
              ((friends (c3Graph H k) C c).card : ℚ)) /
            ((friends (c3Graph H k) C (domeInc H hk4 e₀ s₀)).card : ℚ)) + 1 / (domeKp k : ℚ) ≤
            ((c3DOf k (Sum.inr (Sum.inr (e₀, s₀))) + 1 : ℕ) : ℚ)
          rw [hFx_all3 _ hz₀, hfb₀_eq,
            Finset.sum_insert (by simp [domeVert, domeEdge, domeInc]),
            Finset.sum_insert (by simp [domeEdge, domeInc]), Finset.sum_singleton, hend₀]
          have h1_le : (friends (c3Graph H k) C (domeVert H hk4 x)).card ≤ k - 2 := hFx_le_k2
          have h2_le := hfC_edge_le2 e₀
          have h3_le := hfC_inc_le3 e₀ (!s₀)
          rcases hdiv3 with ⟨q, hq3⟩
          dsimp [c3DOf]
          have hq_div : (k + 1) / 3 = q := by omega
          rw [hq_div]
          have hsum_nat : (friends (c3Graph H k) C (domeVert H hk4 x)).card +
              (friends (c3Graph H k) C (domeEdge H hk4 e₀)).card +
              (friends (c3Graph H k) C (domeInc H hk4 e₀ (!s₀))).card + 1 ≤ 3 * (q + 1) := by omega
          have hsum_q : ((friends (c3Graph H k) C (domeVert H hk4 x)).card : ℚ) +
              (((friends (c3Graph H k) C (domeEdge H hk4 e₀)).card : ℚ) +
                ((friends (c3Graph H k) C (domeInc H hk4 e₀ (!s₀))).card : ℚ)) + 1 ≤
              3 * ((q + 1 : ℕ) : ℚ) := by
            have hq_nat : (((friends (c3Graph H k) C (domeVert H hk4 x)).card +
                (friends (c3Graph H k) C (domeEdge H hk4 e₀)).card +
                (friends (c3Graph H k) C (domeInc H hk4 e₀ (!s₀))).card + 1 : ℕ) : ℚ) ≤
                ((3 * (q + 1) : ℕ) : ℚ) := by exact_mod_cast hsum_nat
            push_cast at hq_nat ⊢; linarith
          have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 3 ≤ domeKp k by omega))
          push_cast at hsum_q ⊢
          linarith
        have hu_ge := hwb.1 (domeInc H hk4 e₀ s₀) hb₀_C
        change util _ _ _ C _ ≥ util _ _ _ (domeHome H k (Sum.inr (Sum.inr (e₀, s₀)))) _ at hu_ge
        linarith
      -- Finally map `Fx` injectively into `E_sub.filter (e.1.1 = x ∨ e.1.2 = x)`!
      have hFx_le_E : Fx.card ≤ (E_sub.filter (fun e => e.1.1 = x ∨ e.1.2 = x)).card := by
        have hFx_sub : Fx ⊆ (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
            edgeEnd ps.1 ps.2 = x ∧ ps.1 ∈ E_sub)).image (fun ps => domeInc H hk4 ps.1 ps.2) := by
          intro z hz
          rcases hz_fx_props z hz with ⟨_, h1⟩ | ⟨e, s, hend, rfl, _, himp⟩
          · have h3 := hFx_all3 z hz; omega
          · exact Finset.mem_image.2 ⟨(e, s), Finset.mem_filter.2 ⟨Finset.mem_univ _, hend,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, himp (hFx_all3 _ hz)⟩⟩, rfl⟩
        have hinj_inc : Function.Injective (fun ps : OrdEdge H × Bool => domeInc H hk4 ps.1 ps.2) :=
          fun a b h => by unfold domeInc at h; injection (congrArg Prod.fst h) with h'; injection h'
        calc Fx.card
            ≤ (Finset.univ.filter (fun ps : OrdEdge H × Bool =>
                edgeEnd ps.1 ps.2 = x ∧ ps.1 ∈ E_sub)).card := by
                simpa [Finset.card_image_of_injective _ hinj_inc] using Finset.card_le_card hFx_sub
          _ ≤ (E_sub.filter (fun e => e.1.1 = x ∨ e.1.2 = x)).card := by
                refine Finset.card_le_card_of_injOn (fun ps => ps.1) ?_ ?_
                · intro ⟨e, s⟩ hps
                  rcases (Finset.mem_filter.1 hps).2 with ⟨hend, heE⟩
                  refine Finset.mem_filter.2 ⟨heE, ?_⟩
                  cases s <;> simp [edgeEnd] at hend <;> simp [hend]
                · intro ⟨e₁, s₁⟩ hps₁ ⟨e₂, s₂⟩ hps₂ (he_eq : e₁ = e₂)
                  subst he_eq
                  have h1 := (Finset.mem_filter.1 hps₁).2.1
                  have h2 := (Finset.mem_filter.1 hps₂).2.1
                  have hs_eq : s₁ = s₂ := by
                    cases s₁ <;> cases s₂
                    · rfl
                    · simp [edgeEnd] at h1 h2; exact False.elim ((ne_of_lt e₁.2.1) (h1.trans h2.symm))
                    · simp [edgeEnd] at h1 h2; exact False.elim ((ne_of_lt e₁.2.1) (h2.trans h1.symm))
                    · rfl
                  exact Prod.ext rfl hs_eq
      omega
    -- Nonemptiness of `V_sub` from `hwb.2` (`∃ p₀ ∈ C`)!
    have hV_ne : V_sub.Nonempty := by
      rcases hwb.2 with ⟨⟨g₀, r₀⟩, hp₀C, _⟩
      rcases g₀ with v | (e | ⟨e, s⟩)
      · by_cases hr0 : r₀.val = 0
        · have hreq : r₀ = domeZero hk4 := Fin.ext hr0
          subst hreq; exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀C⟩⟩
        · -- `(Sum.inl v, 1) ∈ C`: if `v' ∉ C`, it has `0` friends in `C`, killed by `dome_util_lt_of_avgDeg_drop`!
          have hvC : domeVert H hk4 v ∈ C := by
            by_contra hv_not_C
            have hlt2 := hV_iso v r₀ hp₀C
            have hr1_eq : r₀ = c3MidIdx hk := Fin.ext (show r₀.val = 1 by omega)
            subst hr1_eq
            rcases c3DOf_bounds (H := H) hk (Sum.inl v) with ⟨hd2, hkp⟩
            have hemp : friends (c3Graph H k) C (Sum.inl v, c3MidIdx hk) = ∅ := by
              rw [friends_dome_internal H true (c3DOf k) _ _ C (Sum.inl v) (by dsimp [c3MidIdx]; omega),
                Finset.image_eq_empty, Finset.filter_eq_empty_iff]
              intro t _ ⟨hl, htC⟩
              rcases (domeLocalAdj_mid_iff (pinched := true) (by omega) hkp
                (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)).1 hl with ht0 | ⟨ht_b0, _, _⟩
              · have hteq : t = domeZero hk4 := Fin.ext ht0
                subst hteq; exact hv_not_C htC
              · have := hV_iso v t htC; dsimp [domeB0] at ht_b0; omega
            have hlt_u : util .avgAL (c3Graph H k) (domeWeight H k) C (Sum.inl v, c3MidIdx hk) <
                util .avgAL (c3Graph H k) (domeWeight H k) (domeHome H k (Sum.inl v)) (Sum.inl v, c3MidIdx hk) :=
              dome_util_lt_of_avgDeg_drop H (by omega) hm_pad hp₀C
                (by
                  change 1 ≤ (friends (c3Graph H k) (domeHome H k (Sum.inl v)) (Sum.inl v, c3MidIdx hk)).card
                  rw [c3_home_mid_deg H hk (Sum.inl v)]; omega)
                (fun c hc => by
                  rw [friends_dome_internal H true (c3DOf k) _ _ (domeHome H k (Sum.inl v)) (Sum.inl v)
                    (by dsimp [c3MidIdx]; omega)] at hc
                  rcases Finset.mem_image.1 hc with ⟨s, hs, rfl⟩
                  rcases (domeLocalAdj_mid_iff (pinched := true) (by omega) hkp
                    (by dsimp [c3MidIdx]; omega) (by dsimp [c3MidIdx, domeB0]; omega)).1
                    (Finset.mem_filter.1 hs).2.1 with hs0 | ⟨hlo, _, _⟩
                  · have hseq : s = domeZero hk4 := Fin.ext hs0
                    subst hseq
                    change 1 ≤ (friends (c3Graph H k) (domeHome H k (Sum.inl v)) (Sum.inl v, domeZero hk4)).card
                    rw [c3_home_top_friends H hk, Finset.card_singleton]
                  · rw [dome_base_player_deg H true (c3DOf k) _ _ (domeHome H k _) _ (by omega) hkp hlo
                      ((mem_domeHome_iff H k _ _).2 rfl)]
                    have hSB_P : (baseIdxSet true (domeKp k) (c3DOf k (Sum.inl v : CoreKey H))).filter
                        (fun t => (Sum.inl v, t) ∈ domeHome H k (Sum.inl v)) =
                        baseIdxSet true (domeKp k) (c3DOf k (Sum.inl v : CoreKey H)) := by
                      ext t; simp [mem_domeHome_iff]
                    rw [hSB_P, card_baseIdxSet (by dsimp [domeB0] at hkp ⊢; omega)]
                    split_ifs <;> (dsimp [domeB0] at hkp ⊢; omega))
                (Or.inr rfl) (fun h => by cases h) (fun _ => Or.inl hemp)
            have hu_ge := hwb.1 (Sum.inl v, c3MidIdx hk) hp₀C
            change util _ _ _ C _ ≥ util _ _ _ (domeHome H k (Sum.inl v)) _ at hu_ge
            linarith
          exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvC⟩⟩
      · have hreq : r₀ = domeZero hk4 := Fin.ext (hEB_iso (Sum.inl e) r₀ hp₀C)
        subst hreq
        exact ⟨e.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hclm_edge e hp₀C).2.2.1⟩⟩
      · have hreq : r₀ = domeZero hk4 := Fin.ext (hEB_iso (Sum.inr (e, s)) r₀ hp₀C)
        subst hreq
        -- If NONE of `{e.1.1', e.1.2', e'}` is in `C`, then `b_{e, s}` has AT MOST `{b_{e, !s}}` as friend in `C`,
        -- AND `b_{e, !s}` has AT MOST `{b_{e, s}}` as friend in `C` (`deg ≤ 1 < 3`), killed by `dome_util_lt_of_avgDeg_drop`!
        by_cases hx_in : domeVert H hk4 e.1.1 ∈ C
        · exact ⟨e.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx_in⟩⟩
        · by_cases hy_in : domeVert H hk4 e.1.2 ∈ C
          · exact ⟨e.1.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_in⟩⟩
          · by_cases he_in : domeEdge H hk4 e ∈ C
            · exact ⟨e.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hclm_edge e he_in).2.2.1⟩⟩
            · have hf_sub_pair : ∀ side : Bool,
                  friends (c3Graph H k) C (domeInc H hk4 e side) ⊆ {domeInc H hk4 e (!side)} := by
                intro side z hz
                rcases Finset.mem_insert.1 (hfC_inc_sub e side hz) with rfl | hz1
                · cases side
                  · exact False.elim (hx_in (Finset.mem_filter.1 hz).1)
                  · exact False.elim (hy_in (Finset.mem_filter.1 hz).1)
                · rcases Finset.mem_insert.1 hz1 with rfl | hz2
                  · exact False.elim (he_in (Finset.mem_filter.1 hz).1)
                  · exact hz2
              have hlt_u : util .avgAL (c3Graph H k) (domeWeight H k) C (domeInc H hk4 e s) <
                  util .avgAL (c3Graph H k) (domeWeight H k)
                    (domeHome H k (Sum.inr (Sum.inr (e, s)))) (domeInc H hk4 e s) := by
                refine dome_util_lt_of_avgDeg_drop H (by omega) hm_pad hp₀C
                  (by
                    change 1 ≤ (friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inr (e, s))))
                      (Sum.inr (Sum.inr (e, s)), domeZero hk4)).card
                    rw [c3_home_top_friends H hk, Finset.card_singleton])
                  (fun c hc => by
                    change c ∈ friends (c3Graph H k) (domeHome H k (Sum.inr (Sum.inr (e, s))))
                      (Sum.inr (Sum.inr (e, s)), domeZero hk4) at hc
                    rw [c3_home_top_friends H hk, Finset.mem_singleton] at hc
                    change 1 ≤ (friends (c3Graph H k) _ c).card
                    rw [hc, c3_home_mid_deg H hk]; omega)
                  (Or.inr rfl) (fun h => by cases h) ?_
                intro _
                by_cases hemp : friends (c3Graph H k) C (domeInc H hk4 e s) = ∅
                · exact Or.inl hemp
                · right
                  have hne_fC : (friends (c3Graph H k) C (domeInc H hk4 e s)).Nonempty :=
                    Finset.nonempty_iff_ne_empty.2 hemp
                  have hfeq : friends (c3Graph H k) C (domeInc H hk4 e s) = {domeInc H hk4 e (!s)} := by
                    rcases hne_fC with ⟨z, hz⟩
                    apply Finset.Subset.antisymm (hf_sub_pair s)
                    rw [Finset.singleton_subset_iff]
                    rwa [← Finset.mem_singleton.1 (hf_sub_pair s hz)]
                  refine ⟨hne_fC, ?_⟩
                  have havg_P := c3_home_top_avgDeg H hk (Sum.inr (Sum.inr (e, s)))
                  unfold c3Graph at havg_P
                  rw [havg_P]
                  change ((∑ c ∈ friends (c3Graph H k) C (domeInc H hk4 e s),
                      ((friends (c3Graph H k) C c).card : ℚ)) /
                    ((friends (c3Graph H k) C (domeInc H hk4 e s)).card : ℚ)) + 1 / (domeKp k : ℚ) ≤
                    ((c3DOf k (Sum.inr (Sum.inr (e, s))) + 1 : ℕ) : ℚ)
                  rw [hfeq, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
                  have hd1 : ((friends (c3Graph H k) C (domeInc H hk4 e (!s))).card : ℚ) ≤ 1 := by
                    exact_mod_cast ((Finset.card_le_card (hf_sub_pair (!s))).trans (by simp))
                  have hP3 : (3 : ℚ) ≤ ((c3DOf k (Sum.inr (Sum.inr (e, s))) + 1 : ℕ) : ℚ) := by
                    have := (c3DOf_bounds (H := H) hk (Sum.inr (Sum.inr (e, s)))).1
                    exact_mod_cast (show 3 ≤ c3DOf k (Sum.inr (Sum.inr (e, s))) + 1 by omega)
                  have h1_kp : 1 / (domeKp k : ℚ) ≤ 1 := by
                    rw [div_le_one (by exact_mod_cast (show 0 < domeKp k by omega))]
                    exact_mod_cast (show 1 ≤ domeKp k by omega)
                  linarith
              have hu_ge := hwb.1 (domeInc H hk4 e s) hp₀C
              change util _ _ _ C _ ≥ util _ _ _ (domeHome H k (Sum.inr (Sum.inr (e, s)))) _ at hu_ge
              linarith
    rcases hV_ne with ⟨v₀, hv₀⟩
    have hpos_e : 0 < (E_sub.filter (fun e => e.1.1 = v₀ ∨ e.1.2 = v₀)).card :=
      lt_of_lt_of_le (by omega : 0 < k - 1) (hmindeg v₀ hv₀)
    rcases Finset.card_pos.1 hpos_e with ⟨e₀, he₀_f⟩
    have he₀C : domeEdge H hk4 e₀ ∈ C := (Finset.mem_filter.1 (Finset.mem_filter.1 he₀_f).1).2
    have hC_le_kp : C.card ≤ domeKp k := (hclm_edge e₀ he₀C).2.2.2.2
    have hsub_VE : V_sub.image (domeVert H hk4) ∪ E_sub.biUnion (domeEdgeTriple H hk4) ⊆ C := by
      intro p hp
      rcases Finset.mem_union.1 hp with hpV | hpB
      · rcases Finset.mem_image.1 hpV with ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.1 hv).2
      · rcases Finset.mem_biUnion.1 hpB with ⟨e, he, hpE⟩
        have heC := (Finset.mem_filter.1 he).2
        rcases hclm_edge e heC with ⟨hb0, hb1, _, _, _⟩
        unfold domeEdgeTriple at hpE
        rcases Finset.mem_insert.1 hpE with rfl | h1
        · exact heC
        · rcases Finset.mem_insert.1 h1 with rfl | h2
          · exact hb0
          · rw [Finset.mem_singleton] at h2; subst h2; exact hb1
    have hVE_le_kp : V_sub.card + 3 * E_sub.card ≤ k + 3 * (k * (k - 1) / 2) := by
      have hle := (card_domeSubgraphPlayers H hk4 V_sub E_sub).symm.trans_le (Finset.card_le_card hsub_VE)
      exact hle.trans hC_le_kp
    exact obs_clique H (by omega) (by decide : 1 ≤ 3) V_sub E_sub ⟨v₀, hv₀⟩ hends hmindeg hVE_le_kp

end Construction3AvgAL

/-! ## Section 6: `coNP` Membership, Polynomial-Size Reductions from `Clique`, and Master Theorem -/

section ComplexityAndMasterTheorem

/-- Concrete finite input instance `(H, k)` of the `NP`-complete `Clique` decision problem over
`Fin numVertices`. -/
structure CliqueInstance where
  numVertices : ℕ
  adj : Fin numVertices → Fin numVertices → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false
  k : ℕ

/-- Underlying `SimpleGraph (Fin I.numVertices)` of a `CliqueInstance`. -/
def CliqueInstance.toGraph (I : CliqueInstance) : SimpleGraph (Fin I.numVertices) where
  Adj u v := I.adj u v = true
  symm := ⟨fun u v h => by rw [I.symm v u]; exact h⟩
  loopless := ⟨fun u h => by rw [I.irrefl u] at h; cases h⟩

instance decidableAdj_cliqueToGraph (I : CliqueInstance) :
    DecidableRel I.toGraph.Adj := by
  intro u v; unfold CliqueInstance.toGraph; dsimp only; infer_instance

/-- Decision predicate `IsYes` of `CliqueInstance`: `H` contains a clique of size `k`. -/
def CliqueInstance.IsYes (I : CliqueInstance) : Prop :=
  HasClique I.toGraph I.k

/-- Concrete finite input instance `(G, w, Γ)` of the Strict-Core-Stability Verification problem
over `Fin numPlayers` in an Altruistic Hedonic Game (`main.tex` L359–369, L1220–1221). -/
structure AHGInstance where
  numPlayers : ℕ
  adj : Fin numPlayers → Fin numPlayers → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false
  weight : ℚ
  struct : CoalitionStructure (Fin numPlayers)

/-- Underlying friendship `SimpleGraph (Fin J.numPlayers)` of an `AHGInstance`. -/
def AHGInstance.toGraph (J : AHGInstance) : SimpleGraph (Fin J.numPlayers) where
  Adj u v := J.adj u v = true
  symm := ⟨fun u v h => by rw [J.symm v u]; exact h⟩
  loopless := ⟨fun u h => by rw [J.irrefl u] at h; cases h⟩

instance decidableAdj_ahgToGraph (J : AHGInstance) :
    DecidableRel J.toGraph.Adj := by
  intro u v; unfold AHGInstance.toGraph; dsimp only; infer_instance

/-- Decision predicate `IsStrictlyStable φ J`: `J.struct` is strictly core-stable under model `φ`. -/
def AHGInstance.IsStrictlyStable (φ : AHGModel) (J : AHGInstance) : Prop :=
  IsStrictlyCoreStable φ J.toGraph J.weight J.struct

/-! ### `coNP` Membership via Computable Polynomial-Bounded Certificate Verification -/

/-- Coalition `C ⊆ Fin n` decoded from an `n`-bit witness certificate `cert : Fin n → Bool`. -/
def certCoalition (n : ℕ) (cert : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => cert i = true)

/-- Explicit computable `Bool`-valued verifier checking whether an `n`-bit coalition certificate
`cert : Fin J.numPlayers → Bool` weakly blocks `J.struct` under model `φ`. -/
def checkWeaklyBlocking (φ : AHGModel) (J : AHGInstance)
    (cert : Fin J.numPlayers → Bool) : Bool :=
  let C := certCoalition J.numPlayers cert
  decide (∀ i ∈ C, util φ J.toGraph J.weight C i ≥ util φ J.toGraph J.weight (J.struct.home i) i) &&
  decide (∃ i ∈ C, util φ J.toGraph J.weight C i > util φ J.toGraph J.weight (J.struct.home i) i)

lemma checkWeaklyBlocking_eq_true_iff (φ : AHGModel) (J : AHGInstance)
    (cert : Fin J.numPlayers → Bool) :
    checkWeaklyBlocking φ J cert = true ↔
      WeaklyBlocks φ J.toGraph J.weight J.struct (certCoalition J.numPlayers cert) := by
  unfold checkWeaklyBlocking WeaklyBlocks
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- **`coNP` Membership Theorem (`main.tex` L1220):**
For every `φ : AHGModel` and `J : AHGInstance`, `J` is strictly core-stable iff NO `n`-bit
certificate `cert : Fin J.numPlayers → Bool` is accepted by `checkWeaklyBlocking φ J`. -/
theorem strictCoreStable_iff_forall_cert_false (φ : AHGModel) (J : AHGInstance) :
    J.IsStrictlyStable φ ↔
      ∀ cert : Fin J.numPlayers → Bool, checkWeaklyBlocking φ J cert = false := by
  unfold AHGInstance.IsStrictlyStable IsStrictlyCoreStable
  constructor
  · intro hst cert
    by_contra hne
    have htr : checkWeaklyBlocking φ J cert = true := by
      cases hc : checkWeaklyBlocking φ J cert
      · exact False.elim (hne hc)
      · rfl
    exact hst _ ((checkWeaklyBlocking_eq_true_iff φ J cert).1 htr)
  · intro hall C hwb
    let cert : Fin J.numPlayers → Bool := fun i => decide (i ∈ C)
    have hcert_eq : certCoalition J.numPlayers cert = C := by
      ext i; simp [certCoalition, cert]
    have htr : checkWeaklyBlocking φ J cert = true :=
      (checkWeaklyBlocking_eq_true_iff φ J cert).2 (hcert_eq.symm ▸ hwb)
    rw [hall cert] at htr
    cases htr

/-! ### Equivalence Transport of `IsStrictlyCoreStable` to Concrete `AHGInstance` -/

/-- Package any finite player game `(N, G, w, Γ)` together with a bijection `e : N ≃ Fin n`
into a concrete `AHGInstance` on `Fin n`. -/
def packAHGInstance {N : Type*} [Fintype N] [DecidableEq N]
    (G : SimpleGraph N) [DecidableRel G.Adj] (w : ℚ) (Γ : CoalitionStructure N)
    {n : ℕ} (e : N ≃ Fin n) : AHGInstance where
  numPlayers := n
  adj x y := decide (G.Adj (e.symm x) (e.symm y))
  symm x y := by
    simp only [decide_eq_decide]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  irrefl x := by
    simp only [decide_eq_false_iff_not]
    exact G.loopless.irrefl (e.symm x)
  weight := w
  struct :=
    { home := fun x => (Γ.home (e.symm x)).map e.toEmbedding
      mem_home := fun x => by
        rw [Finset.mem_map]
        exact ⟨e.symm x, Γ.mem_home (e.symm x), e.apply_symm_apply x⟩
      home_eq_iff := fun x y => by
        constructor
        · intro hy
          rcases Finset.mem_map.1 hy with ⟨z, hz, hez⟩
          have hzy : z = e.symm y := by
            simpa using congrArg e.symm hez
          subst hzy
          rw [(Γ.home_eq_iff (e.symm x) (e.symm y)).1 hz]
        · intro heq
          have hm : y ∈ (Γ.home (e.symm y)).map e.toEmbedding :=
            Finset.mem_map.2 ⟨e.symm y, Γ.mem_home (e.symm y), e.apply_symm_apply y⟩
          rwa [heq] at hm }

lemma packAHGInstance_isStrictlyStable_iff {N : Type*} [Fintype N] [DecidableEq N]
    (φ : AHGModel) (G : SimpleGraph N) [DecidableRel G.Adj]
    (w : ℚ) (Γ : CoalitionStructure N) {n : ℕ} (e : N ≃ Fin n) :
    (packAHGInstance G w Γ e).IsStrictlyStable φ ↔
      IsStrictlyCoreStable φ G w Γ := by
  let J := packAHGInstance G w Γ e
  let e' : N ≃ Fin J.numPlayers := e
  have hcard_N : Fintype.card N = Fintype.card (Fin J.numPlayers) := Fintype.card_congr e'
  have hadj_iff : ∀ a b : N, J.toGraph.Adj (e' a) (e' b) ↔ G.Adj a b := by
    intro a b
    change decide (G.Adj (e.symm (e a)) (e.symm (e b))) = true ↔ G.Adj a b
    simp [e.symm_apply_apply]
  have hfriends_map : ∀ (C : Finset N) (i : N),
      friends J.toGraph (C.map e'.toEmbedding) (e' i) = (friends G C i).map e'.toEmbedding := by
    intro C i
    ext y
    simp only [friends, Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨j, hjC, rfl⟩, hadj⟩
      exact ⟨j, ⟨hjC, (hadj_iff i j).1 hadj⟩, rfl⟩
    · rintro ⟨j, ⟨hjC, hadj⟩, rfl⟩
      exact ⟨⟨j, hjC, rfl⟩, (hadj_iff i j).2 hadj⟩
  have henemies_map : ∀ (C : Finset N) (i : N),
      enemies J.toGraph (C.map e'.toEmbedding) (e' i) = (enemies G C i).map e'.toEmbedding := by
    intro C i
    ext y
    simp only [enemies, Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨j, hjC, rfl⟩, hne, hnot⟩
      exact ⟨j, ⟨hjC, fun h => hne (congrArg e' h), fun h => hnot ((hadj_iff i j).2 h)⟩, rfl⟩
    · rintro ⟨j, ⟨hjC, hne, hnot⟩, rfl⟩
      exact ⟨⟨j, hjC, rfl⟩, fun h => hne (e'.injective h), fun h => hnot ((hadj_iff i j).1 h)⟩
  have hval_map : ∀ (C : Finset N) (i : N),
      val J.toGraph (C.map e'.toEmbedding) (e' i) = val G C i := by
    intro C i
    unfold val
    rw [hfriends_map C i, henemies_map C i, Finset.card_map, Finset.card_map, ← hcard_N]
  have hutil_map : ∀ (C : Finset N) (i : N),
      util φ J.toGraph w (C.map e'.toEmbedding) (e' i) = util φ G w C i := by
    intro C i
    have haf_eq : avgFriends J.toGraph (C.map e'.toEmbedding) (e' i) = avgFriends G C i := by
      unfold avgFriends
      rw [hfriends_map C i, Finset.card_map, Finset.sum_map]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hval_map C j
    have hafs_eq : avgFriendsSelf J.toGraph (C.map e'.toEmbedding) (e' i) = avgFriendsSelf G C i := by
      unfold avgFriendsSelf
      have hins : insert (e' i) (friends J.toGraph (C.map e'.toEmbedding) (e' i)) =
          (insert i (friends G C i)).map e'.toEmbedding := by
        rw [hfriends_map C i, Finset.map_insert]; rfl
      rw [hins, Finset.card_map, Finset.sum_map]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hval_map C j
    have hmf_eq : minFriends J.toGraph (C.map e'.toEmbedding) (e' i) = minFriends G C i := by
      unfold minFriends
      by_cases hne : (friends G C i).Nonempty
      · have hne' : (friends J.toGraph (C.map e'.toEmbedding) (e' i)).Nonempty := by
          rw [hfriends_map C i]; exact hne.map
        simp only [hne, hne', ↓reduceDIte]
        congr 1
        ext q
        simp only [hfriends_map C i, Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨j, hj, (hval_map C j).symm⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨e' j, ⟨j, hj, rfl⟩, hval_map C j⟩
      · have hne' : ¬ (friends J.toGraph (C.map e'.toEmbedding) (e' i)).Nonempty := by
          rw [hfriends_map C i, Finset.map_nonempty]; exact hne
        simp only [hne, hne', ↓reduceDIte]
    have hmfs_eq : minFriendsSelf J.toGraph (C.map e'.toEmbedding) (e' i) = minFriendsSelf G C i := by
      unfold minFriendsSelf
      congr 1
      ext q
      simp only [hfriends_map C i, Finset.mem_image, Finset.mem_insert,
        Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, rfl | ⟨j, hj, rfl⟩, rfl⟩
        · exact ⟨i, Or.inl rfl, (hval_map C i).symm⟩
        · exact ⟨j, Or.inr hj, (hval_map C j).symm⟩
      · rintro ⟨j, rfl | hj, rfl⟩
        · exact ⟨e' j, Or.inl rfl, hval_map C j⟩
        · exact ⟨e' j, Or.inr ⟨j, hj, rfl⟩, hval_map C j⟩
    cases φ <;> simp [util, hval_map, haf_eq, hafs_eq, hmf_eq, hmfs_eq]
  have hwJ : J.weight = w := rfl
  have hwb_iff : ∀ C : Finset N,
      WeaklyBlocks φ J.toGraph J.weight J.struct (C.map e'.toEmbedding) ↔
        WeaklyBlocks φ G w Γ C := by
    intro C
    unfold WeaklyBlocks
    rw [hwJ]
    have hhome_map : ∀ i : N, J.struct.home (e' i) = (Γ.home i).map e'.toEmbedding := by
      intro i
      change (Γ.home (e.symm (e i))).map e.toEmbedding = (Γ.home i).map e.toEmbedding
      rw [e.symm_apply_apply]
    constructor
    · rintro ⟨hall, y, hy, hgt⟩
      rcases Finset.mem_map.1 hy with ⟨i₀, hi₀, rfl⟩
      simp only [Equiv.toEmbedding_apply] at hgt
      rw [hhome_map i₀, hutil_map C i₀, hutil_map (Γ.home i₀) i₀] at hgt
      refine ⟨fun i hi => ?_, i₀, hi₀, hgt⟩
      have h := hall (e' i) (Finset.mem_map_of_mem _ hi)
      rwa [hhome_map i, hutil_map C i, hutil_map (Γ.home i) i] at h
    · rintro ⟨hall, i₀, hi₀, hgt⟩
      refine ⟨fun y hy => ?_, e' i₀, Finset.mem_map_of_mem _ hi₀, ?_⟩
      · rcases Finset.mem_map.1 hy with ⟨i, hi, rfl⟩
        simp only [Equiv.toEmbedding_apply]
        rw [hhome_map i, hutil_map C i, hutil_map (Γ.home i) i]
        exact hall i hi
      · rw [hhome_map i₀, hutil_map C i₀, hutil_map (Γ.home i₀) i₀]
        exact hgt
  change (∀ D, ¬ WeaklyBlocks φ J.toGraph J.weight J.struct D) ↔ IsStrictlyCoreStable φ G w Γ
  unfold IsStrictlyCoreStable
  constructor
  · intro hJ C hwbC
    exact hJ (C.map e'.toEmbedding) ((hwb_iff C).2 hwbC)
  · intro hG D hwbD
    let C : Finset N := D.map e'.symm.toEmbedding
    have hCD : C.map e'.toEmbedding = D := by
      ext y
      simp only [C, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        simpa [e'.apply_symm_apply] using hz
      · intro hy
        exact ⟨e'.symm y, ⟨y, hy, rfl⟩, e'.apply_symm_apply y⟩
    rw [← hCD] at hwbD
    exact hG C ((hwb_iff C).1 hwbD)

/-! ### Polynomial-Size Many-One Reduction `reduceCliqueToStrictAHG` Across All Six Models -/

/-- Upper bound `Fintype.card (OrdEdge H) ≤ m * m` for any `H : SimpleGraph (Fin m)`. -/
lemma card_ordEdge_le_sq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    Fintype.card (OrdEdge H) ≤ m * m := by
  have hle : Fintype.card (OrdEdge H) ≤ Fintype.card (Fin m × Fin m) :=
    Fintype.card_subtype_le _
  simpa [Fintype.card_prod, Fintype.card_fin] using hle

/-- Universal degree-6 polynomial `P(X) = 500 * (X + 8) ^ 6 : Polynomial ℕ` bounding the output
player count of `reduceCliqueToStrictAHG φ I` for every model `φ` and every `CliqueInstance` `I`! -/
noncomputable def reductionSizePoly : Polynomial ℕ :=
  500 * (Polynomial.X + Polynomial.C 8) ^ 6

lemma reductionSizePoly_eval (m : ℕ) :
    reductionSizePoly.eval m = 500 * (m + 8) ^ 6 := by
  simp [reductionSizePoly]

/-- Polynomial-size many-one reduction from `Clique` to the complement of Strict-Core-Stability
Verification for every `φ : AHGModel`:
- For `φ ∈ {minSF, avgSF, minEQ, minAL}`: pads `I.toGraph` with `t ∈ {5, 6}` universal vertices
  so `k₁ = min I.k (m + 1) + t` satisfies `5 ≤ k₁` and `Odd k₁`, then applies Construction 1.
- For `φ = avgEQ`: pads `I.toGraph` with `4` universal vertices and `2 * domeKp k₂` isolated
  vertices (`k₂ = min I.k (m + 1) + 4 ≥ 4`), then applies Construction 2.
- For `φ = avgAL`: pads `I.toGraph` with `t ∈ {5, 6, 7}` universal vertices and `2 * domeKp k₃`
  isolated vertices so `k₃ = min I.k (m + 1) + t ≥ 5` and `3 ∣ k₃ + 1`, then applies Construction 3. -/
noncomputable def reduceCliqueToStrictAHG (φ : AHGModel) (I : CliqueInstance) : AHGInstance :=
  let m := I.numVertices
  let k₀ := min I.k (m + 1)
  match φ with
  | .minSF | .avgSF | .minEQ | .minAL =>
      let t := if k₀ % 2 = 1 then 6 else 5
      let k₁ := k₀ + t
      let H₁ := padGraph I.toGraph t 0
      packAHGInstance (c1Graph H₁ k₁) (c1Weight H₁ k₁) (c1Struct H₁ k₁)
        (Fintype.equivFin (C1Player H₁ k₁))
  | .avgEQ =>
      let k₂ := k₀ + 4
      let D := 2 * domeKp k₂
      let H₂ := padGraph I.toGraph 4 D
      packAHGInstance (c2Graph H₂ k₂) (domeWeight H₂ k₂) (domeStruct H₂ k₂)
        (Fintype.equivFin (DomePlayer H₂ k₂))
  | .avgAL =>
      let t := 5 + (3 - (k₀ + 6) % 3) % 3
      let k₃ := k₀ + t
      let D := 2 * domeKp k₃
      let H₃ := padGraph I.toGraph t D
      packAHGInstance (c3Graph H₃ k₃) (domeWeight H₃ k₃) (domeStruct H₃ k₃)
        (Fintype.equivFin (DomePlayer H₃ k₃))

/-- Exact altruism-weight law `w = n^4` (`w ≥ n^4`, `main.tex` L359) on every reduced instance. -/
lemma reduceCliqueToStrictAHG_weight (φ : AHGModel) (I : CliqueInstance) :
    (reduceCliqueToStrictAHG φ I).weight =
      ((reduceCliqueToStrictAHG φ I).numPlayers : ℚ) ^ 4 := by
  cases φ <;> rfl

/-- Polynomial size bound on `reduceCliqueToStrictAHG φ I`:
`(reduceCliqueToStrictAHG φ I).numPlayers ≤ reductionSizePoly.eval I.numVertices`. -/
lemma reduceCliqueToStrictAHG_size_le (φ : AHGModel) (I : CliqueInstance) :
    (reduceCliqueToStrictAHG φ I).numPlayers ≤ reductionSizePoly.eval I.numVertices := by
  rw [reductionSizePoly_eval]
  set m := I.numVertices
  set k₀ := min I.k (m + 1)
  have hk₀_le : k₀ ≤ m + 1 := Nat.min_le_right _ _
  -- Helper bound: for `k ≤ m + 8`, `domeKp k ≤ 3 * (m + 8) ^ 2`!
  have hdome_le : ∀ k : ℕ, k ≤ m + 8 → domeKp k ≤ 3 * (m + 8) ^ 2 := by
    intro k hk_le
    unfold domeKp
    have h1 : k * (k - 1) ≤ (m + 8) ^ 2 := by
      have : k - 1 ≤ m + 8 := by omega
      nlinarith
    have h2 : 2 * (k * (k - 1) / 2) ≤ (m + 8) ^ 2 := (Nat.mul_div_le _ 2).trans h1
    have h8 : 8 ≤ m + 8 := by omega
    have hm_sq : m + 8 ≤ (m + 8) ^ 2 := by nlinarith
    omega
  -- Helper bound for Construction 1: for `k ≤ m + 8`, `c1Kp k ≤ 2 * (m + 8) ^ 3`!
  have hc1_le : ∀ k : ℕ, k ≤ m + 8 → c1Kp k ≤ 2 * (m + 8) ^ 3 := by
    intro k hk_le
    unfold c1Kp
    have h1 : k * (k - 1) ≤ (m + 8) ^ 2 := by
      have : k - 1 ≤ m + 8 := by omega
      nlinarith
    have h2 : k * (k - 1) / 2 ≤ (m + 8) ^ 2 := by omega
    have h3 : k * (k * (k - 1) / 2) ≤ (m + 8) * (m + 8) ^ 2 := Nat.mul_le_mul hk_le h2
    have h8 : 8 ≤ m + 8 := by omega
    nlinarith
  have h_c1_case : ∀ (t : ℕ), t ≤ 6 →
      Fintype.card (C1Player (padGraph I.toGraph t 0) (k₀ + t)) ≤ 500 * (m + 8) ^ 6 := by
    intro t ht
    let M := I.numVertices + t + 0
    let H₁ := padGraph I.toGraph t 0
    let k₁ := k₀ + t
    have hcard : Fintype.card (C1Player H₁ k₁) =
        (M + (Fintype.card (OrdEdge H₁) + Fintype.card (OrdEdge H₁) * 2)) * c1Kp k₁ +
        Fintype.card (OrdEdge H₁) * (k₁ - 3) := by
      simp [C1Player, CoreKey, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact Or.inl rfl
    rw [hcard]
    have hM_le : M ≤ m + 8 := by dsimp [M, m]; omega
    have he_le : Fintype.card (OrdEdge H₁) ≤ (m + 8) ^ 2 :=
      (card_ordEdge_le_sq H₁).trans (by dsimp [M] at hM_le; nlinarith)
    have hk₁_le : k₁ ≤ m + 8 := by dsimp [k₁]; omega
    have hkp_le := hc1_le k₁ hk₁_le
    have hcore_le : M + (Fintype.card (OrdEdge H₁) + Fintype.card (OrdEdge H₁) * 2) ≤
        4 * (m + 8) ^ 2 := by
      have : 1 ≤ m + 8 := by omega
      nlinarith
    have hprod1 : (M + (Fintype.card (OrdEdge H₁) + Fintype.card (OrdEdge H₁) * 2)) * c1Kp k₁ ≤
        (4 * (m + 8) ^ 2) * (2 * (m + 8) ^ 3) := Nat.mul_le_mul hcore_le hkp_le
    have hprod2 : Fintype.card (OrdEdge H₁) * (k₁ - 3) ≤ (m + 8) ^ 2 * (m + 8) :=
      Nat.mul_le_mul he_le (by omega)
    have h8 : 8 ≤ m + 8 := by omega
    have hpow5 : (4 * (m + 8) ^ 2) * (2 * (m + 8) ^ 3) = 8 * (m + 8) ^ 5 := by ring
    have hpow6 : 8 * (m + 8) ^ 5 ≤ (m + 8) ^ 6 := by
      calc 8 * (m + 8) ^ 5 ≤ (m + 8) * (m + 8) ^ 5 := Nat.mul_le_mul_right _ h8
        _ = (m + 8) ^ 6 := by ring
    have hpow3 : (m + 8) ^ 2 * (m + 8) ≤ (m + 8) ^ 6 := by
      have hsq1 : 1 ≤ (m + 8) ^ 3 := Nat.one_le_pow _ _ (by omega)
      calc (m + 8) ^ 2 * (m + 8) = (m + 8) ^ 3 * 1 := by ring
        _ ≤ (m + 8) ^ 3 * (m + 8) ^ 3 := Nat.mul_le_mul_left _ hsq1
        _ = (m + 8) ^ 6 := by ring
    omega
  have h_dome_case : ∀ (t : ℕ), t ≤ 7 →
      Fintype.card (DomePlayer (padGraph I.toGraph t (2 * domeKp (k₀ + t))) (k₀ + t)) ≤
        500 * (m + 8) ^ 6 := by
    intro t ht
    let k' := k₀ + t
    let D := 2 * domeKp k'
    let M := I.numVertices + t + D
    let H' := padGraph I.toGraph t D
    rw [card_domePlayer_eq H' k']
    change (M + 3 * Fintype.card (OrdEdge H')) * domeKp k' ≤ 500 * (m + 8) ^ 6
    have hk'_le : k' ≤ m + 8 := by dsimp [k']; omega
    have hkp_le := hdome_le k' hk'_le
    have hM_le : M ≤ 7 * (m + 8) ^ 2 := by
      dsimp [M, D, m]
      have : 1 ≤ m + 8 := by omega
      nlinarith
    have he_le : Fintype.card (OrdEdge H') ≤ 49 * (m + 8) ^ 4 := by
      have h1 : Fintype.card (OrdEdge H') ≤ M * M := card_ordEdge_le_sq H'
      have h2 : M * M ≤ (7 * (m + 8) ^ 2) * (7 * (m + 8) ^ 2) := Nat.mul_le_mul hM_le hM_le
      have h3 : (7 * (m + 8) ^ 2) * (7 * (m + 8) ^ 2) = 49 * (m + 8) ^ 4 := by ring
      omega
    have hcore_le : M + 3 * Fintype.card (OrdEdge H') ≤ 154 * (m + 8) ^ 4 := by
      have : 1 ≤ (m + 8) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have : (m + 8) ^ 2 ≤ (m + 8) ^ 4 := by nlinarith
      omega
    have hprod : (M + 3 * Fintype.card (OrdEdge H')) * domeKp k' ≤
        (154 * (m + 8) ^ 4) * (3 * (m + 8) ^ 2) := Nat.mul_le_mul hcore_le hkp_le
    have hpow6 : (154 * (m + 8) ^ 4) * (3 * (m + 8) ^ 2) = 462 * (m + 8) ^ 6 := by ring
    omega
  cases φ
  · exact h_c1_case _ (by split_ifs <;> omega)
  · exact h_c1_case _ (by split_ifs <;> omega)
  · exact h_dome_case 4 (by omega)
  · exact h_c1_case _ (by split_ifs <;> omega)
  · exact h_dome_case _ (by omega)
  · exact h_c1_case _ (by split_ifs <;> omega)

/-- **Exact Many-One Reduction Correctness Across All Six AHG Models:**
For every `φ : AHGModel` and every `CliqueInstance` `I`, `I.IsYes` holds iff
`reduceCliqueToStrictAHG φ I` is NOT strictly core-stable under `φ`! -/
theorem reduceCliqueToStrictAHG_correct (φ : AHGModel) (I : CliqueInstance) :
    I.IsYes ↔ ¬ (reduceCliqueToStrictAHG φ I).IsStrictlyStable φ := by
  unfold CliqueInstance.IsYes
  set m := I.numVertices
  set k₀ := min I.k (m + 1)
  rw [← hasClique_min_succ I.toGraph I.k]
  change HasClique I.toGraph k₀ ↔ _
  -- Helper for all four C1 models (`minSF`, `avgSF`, `minEQ`, `minAL`):
  have hc1_iff : ∀ (hφ : IsC1Model φ),
      let t := if k₀ % 2 = 1 then 6 else 5
      let k₁ := k₀ + t
      let H₁ := padGraph I.toGraph t 0
      HasClique I.toGraph k₀ ↔
        ¬ (packAHGInstance (c1Graph H₁ k₁) (c1Weight H₁ k₁) (c1Struct H₁ k₁)
            (Fintype.equivFin (C1Player H₁ k₁))).IsStrictlyStable φ := by
    intro hφ
    dsimp only
    let t := if k₀ % 2 = 1 then 6 else 5
    have ht2 : 2 ≤ t := by dsimp [t]; split_ifs <;> omega
    have hk₁_ge5 : 5 ≤ k₀ + t := by dsimp [t]; split_ifs <;> omega
    have hk₁_odd : Odd (k₀ + t) := by
      dsimp [t]
      by_cases hmod : k₀ % 2 = 1
      · simp only [hmod, ↓reduceIte]
        exact ⟨(k₀ + 5) / 2, by omega⟩
      · simp only [hmod, ↓reduceIte]
        exact ⟨(k₀ + 4) / 2, by omega⟩
    rw [packAHGInstance_isStrictlyStable_iff,
      ← c1_hasClique_iff_not_strictlyCoreStable (padGraph I.toGraph t 0) hφ hk₁_ge5 hk₁_odd
        (nonempty_ordEdge_padGraph I.toGraph ht2 0),
      hasClique_padGraph I.toGraph t 0 k₀ (by omega)]
  cases φ
  · exact hc1_iff (Or.inr (Or.inl rfl))
  · exact hc1_iff (Or.inl rfl)
  · -- `avgEQ`
    unfold reduceCliqueToStrictAHG; dsimp only
    rw [packAHGInstance_isStrictlyStable_iff,
      ← c2_avgEQ_hasClique_iff_not_strictlyCoreStable
        (padGraph I.toGraph 4 (2 * domeKp (min I.k (I.numVertices + 1) + 4)))
        (by omega) (by omega),
      hasClique_padGraph I.toGraph 4 _ k₀ (by omega)]
  · exact hc1_iff (Or.inr (Or.inr (Or.inl rfl)))
  · -- `avgAL`
    unfold reduceCliqueToStrictAHG; dsimp only
    let t := 5 + (3 - (min I.k (I.numVertices + 1) + 6) % 3) % 3
    let k₃ := min I.k (I.numVertices + 1) + t
    let D := 2 * domeKp k₃
    have hk₃_5 : 5 ≤ k₃ := by dsimp [k₃, t]; omega
    have hdiv3 : 3 ∣ k₃ + 1 := ⟨(k₃ + 1) / 3, by dsimp [k₃, t]; omega⟩
    rw [packAHGInstance_isStrictlyStable_iff,
      ← c3_avgAL_hasClique_iff_not_strictlyCoreStable (padGraph I.toGraph t D)
        hk₃_5 hdiv3 (by dsimp [D]; omega),
      hasClique_padGraph I.toGraph t D k₀ (by dsimp [t]; omega)]
  · exact hc1_iff (Or.inr (Or.inr (Or.inr rfl)))

/-- **Master Theorem (`ARXC-30109`, Rothe & Schlotter `arXiv:2511.22370v1`, Section 4 Open Question):**
Verifying **strict** core stability in altruistic hedonic games is **`coNP`-complete** across **all
six** preference models `φ ∈ {avgSF, minSF, avgEQ, minEQ, avgAL, minAL}`:
1. **`coNP` Membership**: Strict core stability is characterized by the universal negation of the
   computable polynomial-bounded certificate verifier `checkWeaklyBlocking`.
2. **Matching `coNP`-Hardness**: There exists an explicit universal polynomial `P ∈ ℕ[X]`
   (`reductionSizePoly`) and, for every model `φ : AHGModel`, a many-one reduction
   `reduceCliqueToStrictAHG φ : CliqueInstance → AHGInstance` producing valid `w = n^4` instances
   of player count `≤ P(|V(H)|)` such that `(H, k)` has a `k`-clique iff the reduced AHG instance
   is **not** strictly core-stable under `φ`! -/
theorem strictCoreStability_coNP_complete_all_six_models :
    (∀ (φ : AHGModel) (J : AHGInstance),
      J.IsStrictlyStable φ ↔
        ∀ cert : Fin J.numPlayers → Bool, checkWeaklyBlocking φ J cert = false) ∧
    (∃ P : Polynomial ℕ, ∀ (φ : AHGModel) (I : CliqueInstance),
      (reduceCliqueToStrictAHG φ I).numPlayers ≤ P.eval I.numVertices ∧
      (reduceCliqueToStrictAHG φ I).weight =
        ((reduceCliqueToStrictAHG φ I).numPlayers : ℚ) ^ 4 ∧
      (I.IsYes ↔ ¬ (reduceCliqueToStrictAHG φ I).IsStrictlyStable φ)) :=
  ⟨strictCoreStable_iff_forall_cert_false,
   reductionSizePoly,
   fun φ I => ⟨reduceCliqueToStrictAHG_size_le φ I,
               reduceCliqueToStrictAHG_weight φ I,
               reduceCliqueToStrictAHG_correct φ I⟩⟩

/-! ### Concrete Non-Vacuity Witnesses (YES and NO Instances Across All Six Models) -/

/-- Empty 1-vertex graph searching for a 1-clique (`IsYes` holds) vs searching for a 2-clique (`¬ IsYes`). -/
def yesCliqueInst : CliqueInstance where
  numVertices := 1
  adj _ _ := false
  symm _ _ := rfl
  irrefl _ := rfl
  k := 1

def noCliqueInst : CliqueInstance where
  numVertices := 1
  adj _ _ := false
  symm _ _ := rfl
  irrefl _ := rfl
  k := 2

theorem nonvacuity_witnesses_all_six_models :
    yesCliqueInst.IsYes ∧
    ¬ noCliqueInst.IsYes ∧
    (∀ φ : AHGModel, ¬ (reduceCliqueToStrictAHG φ yesCliqueInst).IsStrictlyStable φ) ∧
    (∀ φ : AHGModel, (reduceCliqueToStrictAHG φ noCliqueInst).IsStrictlyStable φ) := by
  have hyes : yesCliqueInst.IsYes :=
    ⟨{⟨0, Nat.zero_lt_one⟩}, Finset.card_singleton _,
      fun x hx y hy hne => False.elim (hne (by
        rw [Finset.mem_coe, Finset.mem_singleton] at hx hy; rw [hx, hy]))⟩
  have hno : ¬ noCliqueInst.IsYes := by
    rintro ⟨K, hcard, _⟩
    have hle : K.card ≤ Fintype.card (Fin noCliqueInst.numVertices) := Finset.card_le_univ K
    rw [Fintype.card_fin] at hle
    change K.card ≤ 1 at hle
    have hk2 : K.card = 2 := hcard
    omega
  exact ⟨hyes, hno,
    fun φ => (reduceCliqueToStrictAHG_correct φ yesCliqueInst).1 hyes,
    fun φ => not_not.1 (mt (reduceCliqueToStrictAHG_correct φ noCliqueInst).2 hno)⟩

end ComplexityAndMasterTheorem

end ARXC30109
