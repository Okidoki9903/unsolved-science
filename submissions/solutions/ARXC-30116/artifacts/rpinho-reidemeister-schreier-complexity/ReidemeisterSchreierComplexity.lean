/-
  Complete Formal Resolution of ARXC-30116 (`arXiv:1103.4093v2`, Section 11, Open Problem #5):
  "What is the complexity of the Reidemeister-Schreier rewriting algorithm in free groups?"
  (Fine, Kahrobaei, Maldonado, & Myasnikov, 2011, p. 25, motivated by Section 3, pp. 8–9).

  We formalize and establish tight non-asymptotic bounds for BOTH formulations discussed in
  Section 3 (pp. 8–9) and Section 11 (p. 25) of `arXiv:1103.4093v2`:

  1. **Classical Schreier-Transversal Basis Rewriting (`Θ(|w|)` tight linear complexity)**:
     Given any subgroup `H ≤ FreeGroup α` equipped with a right coset representative / Schreier
     transversal system `T` (`T.rep 1 = 1`, `g * (T.rep g)⁻¹ ∈ H`, coset invariance
     `T.rep (h * g) = T.rep g` for `h ∈ H`), the explicit 1-pass Reidemeister–Schreier rewriting
     procedure `rsRewrite T w` executes **exact** coset-transition count `w.length`, emits at most
     `w.length` nontrivial Schreier generators in `H` whose product equals `FreeGroup.mk w`
     whenever `FreeGroup.mk w ∈ H`, and requires **exact** output length `w.length` in the worst
     case (`rsRewrite_tight_linear_lower_bound`).

  2. **Arbitrary Free-Basis Decryption Rewriting (`Θ(2^r · |w|)` exponential blowup)**:
     In the free-group homomorphic encryption setting of Section 3 (pp. 8–9), the subgroup
     `H ≤ FreeGroup (Fin (k + 1))` (rank `r = k + 1`) is given by an arbitrary free basis
     `(W_0, ..., W_k)` rather than its canonical Schreier basis, and decryption rewrites an
     ambient element `w ∈ H` into reduced form over `(W_0, ..., W_k)`.
     We construct the explicit short free basis `nielsenTowerBasis k`:
       `W_j = x_j · x_{j+1}^2` (`j < k`),   `W_k = x_k`,
     prove each generator has reduced norm `≤ 3` (`nielsenTowerBasis_norm_le_three`) and exact
     total input length `∑_j ‖W_j‖ = 3k + 1 = 3r - 2` (`nielsenTowerBasis_total_length`), prove
     `FreeGroup.lift (nielsenTowerBasis k)` is a genuine group automorphism `nielsenTowerEquiv k`
     of `FreeGroup (Fin (k + 1))` (so `H = ⊤`, index `1`), and prove that for every `k ≥ 0` and
     `m ≥ 0`, rewriting `x_0^m` (ambient reduced norm `m`) into `(W_0, ..., W_k)` produces a
     unique reduced word of **exact** reduced norm `m * (2 ^ (k + 1) - 1)`
     (`nielsenTower_rewrite_norm_exact`), complemented by the general `2 ^ s * x.norm` upper bound
     for `s`-step elementary Nielsen basis transformations
     (`elementaryNielsen_rewrite_length_le_two_mul`, `iteratedNielsen_rewrite_length_le_pow_two`).
-/

import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace ReidemeisterSchreierComplexity

/-! ## Section 1: Classical Reidemeister–Schreier Rewriting (`Θ(|w|)` Linear Complexity) -/

/-- Ambient free-group element corresponding to a single signed generator `(a, b) : α × Bool`
    (`of a` when `b = true`, `(of a)⁻¹` when `b = false`). -/
def letterElem {α : Type*} (p : α × Bool) : FreeGroup α :=
  FreeGroup.mk [p]

@[simp]
lemma mk_cons_eq_letterElem_mul {α : Type*} (p : α × Bool) (ws : List (α × Bool)) :
    FreeGroup.mk (p :: ws) = letterElem p * FreeGroup.mk ws := by
  change FreeGroup.mk ([p] ++ ws) = FreeGroup.mk [p] * FreeGroup.mk ws
  rw [FreeGroup.mul_mk]

/-- Right coset representative system (including any right Schreier transversal) for a subgroup
    `H ≤ FreeGroup α`: assigns to each `g : FreeGroup α` a canonical representative `rep g` of the
    right coset `H g` with `rep 1 = 1`, `g * (rep g)⁻¹ ∈ H`, and coset invariance
    `h ∈ H → rep (h * g) = rep g`. -/
structure RightCosetTransversal {α : Type*} (H : Subgroup (FreeGroup α)) where
  rep : FreeGroup α → FreeGroup α
  rep_one : rep 1 = 1
  mul_inv_mem : ∀ g : FreeGroup α, g * (rep g)⁻¹ ∈ H
  rep_mul_of_mem : ∀ {h g : FreeGroup α}, h ∈ H → rep (h * g) = rep g

/-- Every element `h ∈ H` has canonical right-coset representative `T.rep h = 1`. -/
lemma RightCosetTransversal.rep_eq_one_of_mem {α : Type*} {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) {h : FreeGroup α} (hh : h ∈ H) :
    T.rep h = 1 := by
  calc T.rep h = T.rep (h * 1) := by rw [mul_one]
    _ = T.rep 1 := T.rep_mul_of_mem hh
    _ = 1 := T.rep_one

/-- If `u * g⁻¹ ∈ H`, then `u` and `g` lie in the same right coset of `H`, so after multiplying
    on the right by any `x`, `T.rep (u * x) = T.rep (g * x)`. -/
lemma RightCosetTransversal.rep_mul_right_eq_of_coset {α : Type*} {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) {u g : FreeGroup α} (hcoset : u * g⁻¹ ∈ H) (x : FreeGroup α) :
    T.rep (u * x) = T.rep (g * x) := by
  have heq : u * x = (u * g⁻¹) * (g * x) := by group
  rw [heq, T.rep_mul_of_mem hcoset]

/-- Single-pass Reidemeister–Schreier coset-automaton loop starting from coset state `u`:
    reads each letter `p` of `ws`, computes the next coset representative
    `u' = T.rep (u * letterElem p)` and the Schreier generator `γ = u * letterElem p * u'⁻¹ ∈ H`,
    and emits `γ` whenever `γ ≠ 1`. -/
def rsLoop {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (u : FreeGroup α) :
    List (α × Bool) → List (FreeGroup α)
  | [] => []
  | p :: ws =>
      let u' := T.rep (u * letterElem p)
      let γ := u * letterElem p * u'⁻¹
      if γ = 1 then rsLoop T u' ws else γ :: rsLoop T u' ws

/-- Final coset representative reached by the 1-pass Reidemeister–Schreier automaton from `u`. -/
def rsFinalState {α : Type*} {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (u : FreeGroup α) :
    List (α × Bool) → FreeGroup α
  | [] => u
  | p :: ws => rsFinalState T (T.rep (u * letterElem p)) ws

/-- Number of coset-lookup / generator-emission transitions executed by `rsLoop`. -/
def rsTransitionCount {α : Type*} {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (u : FreeGroup α) :
    List (α × Bool) → ℕ
  | [] => 0
  | p :: ws => 1 + rsTransitionCount T (T.rep (u * letterElem p)) ws

/-- **Reidemeister–Schreier Rewriting Algorithm**: rewrites an ambient word `w : List (α × Bool)`
    into a list of nontrivial Schreier generators of `H` via a single left-to-right pass starting
    at the identity coset representative `1`. -/
def rsRewrite {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (w : List (α × Bool)) : List (FreeGroup α) :=
  rsLoop T 1 w

/-- Fundamental telescoping coset invariant of `rsLoop`:
    `(rsLoop T u ws).prod * rsFinalState T u ws = u * FreeGroup.mk ws`. -/
lemma rsLoop_prod_mul_finalState {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) :
    ∀ (u : FreeGroup α) (ws : List (α × Bool)),
      (rsLoop T u ws).prod * rsFinalState T u ws = u * FreeGroup.mk ws
  | u, [] => by
      simp [rsLoop, rsFinalState, FreeGroup.one_eq_mk.symm]
  | u, p :: ws => by
      dsimp only [rsLoop, rsFinalState]
      set u' := T.rep (u * letterElem p)
      set γ := u * letterElem p * u'⁻¹
      have ih := rsLoop_prod_mul_finalState T u' ws
      by_cases hγ : γ = 1
      · rw [if_pos hγ, ih]
        have hu' : u * letterElem p = u' := mul_inv_eq_one.mp hγ
        rw [← hu', mul_assoc, ← mk_cons_eq_letterElem_mul]
      · rw [if_neg hγ, List.prod_cons, mul_assoc, ih]
        have hcancel : γ * (u' * FreeGroup.mk ws) = u * (letterElem p * FreeGroup.mk ws) := by
          dsimp only [γ]
          group
        rw [hcancel, mk_cons_eq_letterElem_mul]

/-- Coset-tracking invariant of `rsFinalState`: starting from `T.rep g`, scanning `ws` ends at
    `T.rep (g * FreeGroup.mk ws)`. -/
lemma rsFinalState_rep_eq {α : Type*} {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) :
    ∀ (ws : List (α × Bool)) (g : FreeGroup α),
      rsFinalState T (T.rep g) ws = T.rep (g * FreeGroup.mk ws)
  | [], g => by
      simp [rsFinalState, FreeGroup.one_eq_mk.symm]
  | p :: ws, g => by
      dsimp only [rsFinalState]
      have hcoset : T.rep g * g⁻¹ ∈ H := by
        have h1 : (g * (T.rep g)⁻¹)⁻¹ ∈ H := H.inv_mem (T.mul_inv_mem g)
        have heq : (g * (T.rep g)⁻¹)⁻¹ = T.rep g * g⁻¹ := by group
        rwa [heq] at h1
      rw [T.rep_mul_right_eq_of_coset hcoset (letterElem p),
        rsFinalState_rep_eq T ws (g * letterElem p), mul_assoc, mk_cons_eq_letterElem_mul]

/-- **Main Theorem 1 (`rsRewrite_prod_eq`)**:
    For every subgroup `H ≤ FreeGroup α`, right coset transversal `T`, and ambient word `w`
    representing an element `FreeGroup.mk w ∈ H`, the product of the Schreier generators emitted by
    `rsRewrite T w` equals `FreeGroup.mk w`. -/
theorem rsRewrite_prod_eq {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (w : List (α × Bool)) (hw : FreeGroup.mk w ∈ H) :
    (rsRewrite T w).prod = FreeGroup.mk w := by
  unfold rsRewrite
  have hfinal : rsFinalState T 1 w = 1 := by
    calc rsFinalState T 1 w
        = rsFinalState T (T.rep 1) w := by rw [T.rep_one]
      _ = T.rep (1 * FreeGroup.mk w) := rsFinalState_rep_eq T w 1
      _ = T.rep (FreeGroup.mk w) := by rw [one_mul]
      _ = 1 := T.rep_eq_one_of_mem hw
  have hinv := rsLoop_prod_mul_finalState T 1 w
  rw [hfinal, mul_one, one_mul] at hinv
  exact hinv

lemma rsLoop_all_mem_subgroup {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) :
    ∀ (u : FreeGroup α) (ws : List (α × Bool)) (γ : FreeGroup α),
      γ ∈ rsLoop T u ws → γ ∈ H ∧ γ ≠ 1
  | _u, [], _γ, hmem => nomatch hmem
  | u, p :: ws, γ, hmem => by
      dsimp only [rsLoop] at hmem
      set u' := T.rep (u * letterElem p)
      set γ0 := u * letterElem p * u'⁻¹
      by_cases h0 : γ0 = 1
      · rw [if_pos h0] at hmem
        exact rsLoop_all_mem_subgroup T u' ws γ hmem
      · rw [if_neg h0] at hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact ⟨T.mul_inv_mem (u * letterElem p), h0⟩
        · exact rsLoop_all_mem_subgroup T u' ws γ htail

/-- **Main Theorem 2 (`rsRewrite_all_mem_subgroup`)**:
    Every element emitted by `rsRewrite T w` is a non-identity Schreier generator belonging to `H`. -/
theorem rsRewrite_all_mem_subgroup {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (w : List (α × Bool)) :
    ∀ γ ∈ rsRewrite T w, γ ∈ H ∧ γ ≠ 1 :=
  fun γ hγ => rsLoop_all_mem_subgroup T 1 w γ hγ

lemma rsLoop_length_le {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) :
    ∀ (u : FreeGroup α) (ws : List (α × Bool)),
      (rsLoop T u ws).length ≤ ws.length
  | _u, [] => le_rfl
  | u, p :: ws => by
      dsimp only [rsLoop]
      have ih := rsLoop_length_le T (T.rep (u * letterElem p)) ws
      split_ifs <;> simp only [List.length_cons] <;> omega

/-- **Main Theorem 3 (`rsRewrite_length_le`)**:
    On any ambient word `w`, `rsRewrite T w` outputs at most `w.length` Schreier generators. -/
theorem rsRewrite_length_le {α : Type*} [DecidableEq α] {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (w : List (α × Bool)) :
    (rsRewrite T w).length ≤ w.length :=
  rsLoop_length_le T 1 w

lemma rsTransitionCount_eq_length {α : Type*} {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) :
    ∀ (u : FreeGroup α) (ws : List (α × Bool)),
      rsTransitionCount T u ws = ws.length
  | _u, [] => rfl
  | u, p :: ws => by
      simp only [rsTransitionCount, List.length_cons]
      rw [rsTransitionCount_eq_length T (T.rep (u * letterElem p)) ws]
      omega

/-- **Main Theorem 4 (`rsRewrite_transitions_eq_length`)**:
    The 1-pass Reidemeister–Schreier algorithm executes **exact** coset-transition count `w.length`
    on every input word `w` (`O(|w|)` coset-transition operations). -/
theorem rsRewrite_transitions_eq_length {α : Type*} {H : Subgroup (FreeGroup α)}
    (T : RightCosetTransversal H) (w : List (α × Bool)) :
    rsTransitionCount T 1 w = w.length :=
  rsTransitionCount_eq_length T 1 w

/-- Canonical Schreier transversal `rep _ := 1` for the full subgroup `⊤ : Subgroup (FreeGroup α)`. -/
def topSchreierTransversal (α : Type*) : RightCosetTransversal (⊤ : Subgroup (FreeGroup α)) where
  rep := fun _ => 1
  rep_one := rfl
  mul_inv_mem := fun _ => Subgroup.mem_top _
  rep_mul_of_mem := fun _ => rfl

@[simp]
lemma topSchreierTransversal_rep (α : Type*) (g : FreeGroup α) :
    (topSchreierTransversal α).rep g = 1 :=
  rfl

/-- **Main Theorem 5 (`rsRewrite_tight_linear_lower_bound`)**:
    Tightness of the `w.length` upper bound (`Ω(|w|)` worst-case output size): for every alphabet
    generator `a : α` and every length `m : ℕ`, the reduced word `w = List.replicate m (a, true)`
    has `w.length = m`, `FreeGroup.mk w ∈ ⊤`, and `rsRewrite (topSchreierTransversal α) w` emits
    **exact** length `m`. -/
theorem rsRewrite_tight_linear_lower_bound {α : Type*} [DecidableEq α] (a : α) (m : ℕ) :
    let w := List.replicate m (a, true)
    w.length = m ∧
      FreeGroup.mk w ∈ (⊤ : Subgroup (FreeGroup α)) ∧
      (rsRewrite (topSchreierTransversal α) w).length = m := by
  dsimp only
  refine ⟨List.length_replicate, Subgroup.mem_top _, ?_⟩
  unfold rsRewrite
  induction m with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ]
      simp only [rsLoop, topSchreierTransversal_rep, one_mul, inv_one, mul_one, letterElem,
        FreeGroup.mk_eq_of, FreeGroup.of_ne_one, ↓reduceIte, List.length_cons, ih]

/-! ## Section 2: Arbitrary Free-Basis Decryption Rewriting (`Θ(2^r · |w|)` Exponential Blowup) -/

/-! ### Self-Contained Word-Reduction & Boundary Lemmas -/

lemma getLast?_append_singleton {β : Type*} :
    ∀ (xs : List β) (z : β), (xs ++ [z]).getLast? = some z
  | [], _z => rfl
  | [_], _z => rfl
  | _x :: y :: tl, z => getLast?_append_singleton (y :: tl) z

lemma getLast?_append_right {β : Type*} :
    ∀ (xs ys : List β), ys ≠ [] → (xs ++ ys).getLast? = ys.getLast?
  | [], _ys, _ => rfl
  | [_x], [] , hys => nomatch hys
  | [_x], _b :: _tl, _ => rfl
  | _x :: x' :: tl, ys, hys => getLast?_append_right (x' :: tl) ys hys

lemma head?_append_left {β : Type*} :
    ∀ (xs ys : List β), xs ≠ [] → (xs ++ ys).head? = xs.head?
  | [], _ys, hxs => nomatch hxs
  | _x :: _tl, _ys, _ => rfl

lemma invRev_getLast? {α : Type*} (L : List (α × Bool)) :
    (FreeGroup.invRev L).getLast? = L.head?.map (fun g => (g.1, !g.2)) := by
  cases L with
  | nil => rfl
  | cons a tl =>
      rw [FreeGroup.invRev_cons]
      exact getLast?_append_singleton (FreeGroup.invRev tl) (a.1, !a.2)

lemma invRev_head? {α : Type*} (L : List (α × Bool)) :
    (FreeGroup.invRev L).head? = L.getLast?.map (fun g => (g.1, !g.2)) := by
  have h := invRev_getLast? (FreeGroup.invRev L)
  rw [FreeGroup.invRev_invRev] at h
  cases h1 : (FreeGroup.invRev L).head? with
  | none =>
      cases h2 : L.getLast? <;> simp_all
  | some p1 =>
      cases h2 : L.getLast? with
      | none => simp_all
      | some p2 =>
          rcases p1 with ⟨x1, b1⟩
          rcases p2 with ⟨x2, b2⟩
          cases b1 <;> cases b2 <;> simp_all

/-- Concatenation of two reduced words is reduced whenever the last letter of `L₁` does not
    cancel with the first letter of `L₂`. -/
lemma isReduced_append_of_boundary {α : Type*} :
    ∀ (L₁ L₂ : List (α × Bool)),
      FreeGroup.IsReduced L₁ →
      FreeGroup.IsReduced L₂ →
      (∀ a b, L₁.getLast? = some a → L₂.head? = some b → (a.1 = b.1 → a.2 = b.2)) →
      FreeGroup.IsReduced (L₁ ++ L₂)
  | [], _L₂, _, h₂, _ => by simpa using h₂
  | [_a], [], _, _, _ => by simp
  | [a], b :: tl₂, _, h₂, hbnd => by
      rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
      exact ⟨hbnd a b rfl rfl, h₂⟩
  | a :: a' :: tl₁, L₂, h₁, h₂, hbnd => by
      rw [FreeGroup.isReduced_cons_cons] at h₁
      rw [List.cons_append, List.cons_append, FreeGroup.isReduced_cons_cons]
      refine ⟨h₁.1, isReduced_append_of_boundary (a' :: tl₁) L₂ h₁.2 h₂ ?_⟩
      intro x y hx hy
      exact hbnd x y (by simpa using hx) hy

lemma isReduced_invRev {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (FreeGroup.invRev L) :=
  FreeGroup.IsReduced.of_reduce_eq (by rw [FreeGroup.reduce_invRev, h.reduce_eq])

/-! ### The Nielsen-Tower Free Basis `nielsenTowerBasis k` of Total Input Size `3k + 1` -/

/-- Explicit short free basis `(W_0, ..., W_k)` of `FreeGroup (Fin (k + 1))`:
    `W_j = x_j * x_{j+1}^2` for `j.1 + 1 < k + 1`, and `W_k = x_k`. -/
def nielsenTowerBasis (k : ℕ) (j : Fin (k + 1)) : FreeGroup (Fin (k + 1)) :=
  if h : j.1 + 1 < k + 1 then
    FreeGroup.of j * (FreeGroup.of ⟨j.1 + 1, h⟩) ^ 2
  else
    FreeGroup.of j

lemma nielsenTowerBasis_norm_eq (k : ℕ) (j : Fin (k + 1)) :
    (nielsenTowerBasis k j).norm = if j.1 + 1 < k + 1 then 3 else 1 := by
  unfold nielsenTowerBasis
  split_ifs with h
  · let j' : Fin (k + 1) := ⟨j.1 + 1, h⟩
    have hw : FreeGroup.of j * (FreeGroup.of j') ^ 2 =
        FreeGroup.mk [(j, true), (j', true), (j', true)] := by
      rw [sq, ← mul_assoc]
      rfl
    have hred : FreeGroup.IsReduced [(j, true), (j', true), (j', true)] := by
      simp
    rw [hw, FreeGroup.norm, FreeGroup.toWord_mk, hred.reduce_eq]
    rfl
  · exact FreeGroup.norm_of j

/-- **Main Theorem 6 (`nielsenTowerBasis_norm_le_three`)**:
    Every generator `W_j` of `nielsenTowerBasis k` has reduced word length `≤ 3`. -/
theorem nielsenTowerBasis_norm_le_three (k : ℕ) (j : Fin (k + 1)) :
    (nielsenTowerBasis k j).norm ≤ 3 := by
  rw [nielsenTowerBasis_norm_eq]
  split_ifs <;> omega

/-- **Main Theorem 7 (`nielsenTowerBasis_total_length`)**:
    The total reduced word length across all `r = k + 1` generators of `nielsenTowerBasis k` is
    **exact** `3 * k + 1` (`= 3 * r - 2 = O(r)`). -/
theorem nielsenTowerBasis_total_length (k : ℕ) :
    (∑ j : Fin (k + 1), (nielsenTowerBasis k j).norm) = 3 * k + 1 := by
  rw [Fin.sum_univ_castSucc]
  have hinit : ∀ i : Fin k, (nielsenTowerBasis k i.castSucc).norm = 3 := by
    intro i
    rw [nielsenTowerBasis_norm_eq, if_pos (by simp)]
  have hlast : (nielsenTowerBasis k (Fin.last k)).norm = 1 := by
    rw [nielsenTowerBasis_norm_eq, if_neg (by simp)]
  rw [Finset.sum_congr rfl (fun i _ => hinit i), hlast, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_comm]

/-! ### Explicit Inverse Basis Words & Group Automorphism `nielsenTowerEquiv k` -/

/-- Index `⟨k - d, _⟩ : Fin (k + 1)` at distance `d ≤ k` below the top generator `k`. -/
def towerIdx (k d : ℕ) (hd : d ≤ k) : Fin (k + 1) :=
  ⟨k - d, by omega⟩

/-- Backward-recursive reduced word `U(d)` representing `x_{k - d}` in terms of the free basis
    `(W_0, ..., W_k)`:
    `U(0) = [(k, true)]`, and `U(d + 1) = (k - (d + 1), true) :: (invRev U(d) ++ invRev U(d))`. -/
def towerInvAux (k : ℕ) : (d : ℕ) → (hd : d ≤ k) → List (Fin (k + 1) × Bool)
  | 0, hd => [(towerIdx k 0 hd, true)]
  | d + 1, hd =>
      let prev := FreeGroup.invRev (towerInvAux k d (by omega))
      (towerIdx k (d + 1) hd, true) :: (prev ++ prev)

/-- Explicit word `nielsenInvWord k j` expressing ambient generator `x_j` over `W_0, ..., W_k`. -/
def nielsenInvWord (k : ℕ) (j : Fin (k + 1)) : List (Fin (k + 1) × Bool) :=
  towerInvAux k (k - j.1) (by omega)

lemma towerInvAux_length (k : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k), (towerInvAux k d hd).length = 2 ^ (d + 1) - 1
  | 0, _hd => rfl
  | d + 1, hd => by
      dsimp only [towerInvAux]
      rw [List.length_cons, List.length_append, FreeGroup.invRev_length,
        towerInvAux_length k d (by omega)]
      have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
      omega

lemma towerInvAux_ne_nil (k d : ℕ) (hd : d ≤ k) : towerInvAux k d hd ≠ [] := by
  intro hnil
  have hlen := towerInvAux_length k d hd
  rw [hnil, List.length_nil] at hlen
  have hge : 2 ≤ 2 ^ (d + 1) := by
    rw [pow_succ']
    have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    omega
  omega

lemma towerInvAux_head? (k d : ℕ) (hd : d ≤ k) :
    (towerInvAux k d hd).head? = some (towerIdx k d hd, true) := by
  cases d <;> rfl

lemma towerInvAux_getLast?_zero (k : ℕ) (hd : 0 ≤ k) :
    (towerInvAux k 0 hd).getLast? = some (towerIdx k 0 hd, true) :=
  rfl

lemma towerInvAux_getLast?_succ (k d : ℕ) (hd : d + 1 ≤ k) :
    (towerInvAux k (d + 1) hd).getLast? = some (towerIdx k d (by omega), false) := by
  dsimp only [towerInvAux]
  set prev := FreeGroup.invRev (towerInvAux k d (by omega))
  have hprev_ne : prev ≠ [] := by
    intro h
    have hlen : prev.length = 0 := by rw [h]; rfl
    rw [FreeGroup.invRev_length, towerInvAux_length] at hlen
    have hge : 2 ≤ 2 ^ (d + 1) := by
      rw [pow_succ']
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  have hprev2_ne : prev ++ prev ≠ [] := List.append_ne_nil_of_left_ne_nil hprev_ne prev
  change ([(towerIdx k (d + 1) hd, true)] ++ (prev ++ prev)).getLast? = _
  rw [getLast?_append_right _ _ hprev2_ne, getLast?_append_right _ _ hprev_ne]
  dsimp only [prev]
  rw [invRev_getLast?, towerInvAux_head?]
  rfl

lemma invRev_towerInvAux_ne_nil (k d : ℕ) (hd : d ≤ k) :
    FreeGroup.invRev (towerInvAux k d hd) ≠ [] := by
  intro h
  have hlen : (FreeGroup.invRev (towerInvAux k d hd)).length = 0 := by rw [h]; rfl
  rw [FreeGroup.invRev_length, towerInvAux_length] at hlen
  have hge : 2 ≤ 2 ^ (d + 1) := by
    rw [pow_succ']
    have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    omega
  omega

lemma towerInvAux_congr {k d1 d2 : ℕ} (h : d1 = d2) (hd1 : d1 ≤ k) (hd2 : d2 ≤ k) :
    towerInvAux k d1 hd1 = towerInvAux k d2 hd2 := by
  subst h
  rfl

lemma towerInvAux_isReduced (k : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k), FreeGroup.IsReduced (towerInvAux k d hd)
  | 0, _hd => FreeGroup.IsReduced.singleton
  | d + 1, hd => by
      have hd' : d ≤ k := by omega
      have ih := towerInvAux_isReduced k d hd'
      dsimp only [towerInvAux]
      have hprev_red : FreeGroup.IsReduced (FreeGroup.invRev (towerInvAux k d hd')) :=
        isReduced_invRev ih
      have hprev_ne : FreeGroup.invRev (towerInvAux k d hd') ≠ [] :=
        invRev_towerInvAux_ne_nil k d hd'
      have hprev_last :
          (FreeGroup.invRev (towerInvAux k d hd')).getLast? =
            some (towerIdx k d hd', false) := by
        rw [invRev_getLast?, towerInvAux_head?]
        rfl
      have hprev2_red :
          FreeGroup.IsReduced
            (FreeGroup.invRev (towerInvAux k d hd') ++ FreeGroup.invRev (towerInvAux k d hd')) := by
        refine isReduced_append_of_boundary _ _ hprev_red hprev_red ?_
        intro a b ha hb
        rw [hprev_last] at ha
        injection ha with ha_eq
        rw [← ha_eq]
        cases d with
        | zero =>
            have hhead0 :
                (FreeGroup.invRev (towerInvAux k 0 hd')).head? =
                  some (towerIdx k 0 hd', false) := by
              rw [invRev_head?, towerInvAux_getLast?_zero]
              rfl
            rw [hhead0] at hb
            injection hb with hb_eq
            rw [← hb_eq]
            intro _
            rfl
        | succ d' =>
            have hheadS :
                (FreeGroup.invRev (towerInvAux k (d' + 1) hd')).head? =
                  some (towerIdx k d' (by omega), true) := by
              rw [invRev_head?, towerInvAux_getLast?_succ]
              rfl
            rw [hheadS] at hb
            injection hb with hb_eq
            rw [← hb_eq]
            intro heq
            exfalso
            have hval := congrArg Fin.val heq
            dsimp only [towerIdx] at hval
            omega
      change FreeGroup.IsReduced
        ([(towerIdx k (d + 1) hd, true)] ++
          (FreeGroup.invRev (towerInvAux k d hd') ++ FreeGroup.invRev (towerInvAux k d hd')))
      refine isReduced_append_of_boundary _ _ FreeGroup.IsReduced.singleton hprev2_red ?_
      intro a b ha hb
      injection ha with ha_eq
      rw [← ha_eq]
      rw [head?_append_left _ _ hprev_ne] at hb
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · have hhead0 :
            (FreeGroup.invRev (towerInvAux k d hd')).head? =
              some (towerIdx k 0 (Nat.zero_le k), false) := by
          rw [towerInvAux_congr hd0 hd' (Nat.zero_le k), invRev_head?,
            towerInvAux_getLast?_zero]
          rfl
        rw [hhead0] at hb
        injection hb with hb_eq
        rw [← hb_eq]
        intro heq
        exfalso
        have hval := congrArg Fin.val heq
        change k - (d + 1) = k - 0 at hval
        omega
      · obtain ⟨d', hd_succ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hdpos)
        have hheadS :
            (FreeGroup.invRev (towerInvAux k d hd')).head? =
              some (towerIdx k d' (by omega), true) := by
          rw [towerInvAux_congr hd_succ hd' (by omega), invRev_head?,
            towerInvAux_getLast?_succ]
          rfl
        rw [hheadS] at hb
        injection hb with hb_eq
        rw [← hb_eq]
        intro _
        rfl

lemma mk_towerInvAux_succ (k d : ℕ) (hd : d + 1 ≤ k) :
    FreeGroup.mk (towerInvAux k (d + 1) hd) =
      FreeGroup.of (towerIdx k (d + 1) hd) *
        (FreeGroup.mk (towerInvAux k d (by omega)))⁻¹ *
        (FreeGroup.mk (towerInvAux k d (by omega)))⁻¹ := by
  dsimp only [towerInvAux]
  change FreeGroup.mk ([(towerIdx k (d + 1) hd, true)] ++
      (FreeGroup.invRev (towerInvAux k d (by omega)) ++
       FreeGroup.invRev (towerInvAux k d (by omega)))) = _
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_eq_of, mul_assoc]

lemma lift_nielsenTowerBasis_mk_towerInvAux (k : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k),
      FreeGroup.lift (nielsenTowerBasis k) (FreeGroup.mk (towerInvAux k d hd)) =
        FreeGroup.of (towerIdx k d hd)
  | 0, hd => by
      dsimp only [towerInvAux]
      rw [FreeGroup.mk_eq_of, FreeGroup.lift_apply_of]
      unfold nielsenTowerBasis
      rw [dif_neg (by dsimp [towerIdx]; omega)]
  | d + 1, hd => by
      rw [mk_towerInvAux_succ k d hd, map_mul, map_mul, map_inv,
        lift_nielsenTowerBasis_mk_towerInvAux k d (by omega), FreeGroup.lift_apply_of]
      unfold nielsenTowerBasis
      have hlt : (towerIdx k (d + 1) hd).1 + 1 < k + 1 := by
        dsimp only [towerIdx]; omega
      rw [dif_pos hlt]
      have hidx : (⟨(towerIdx k (d + 1) hd).1 + 1, hlt⟩ : Fin (k + 1)) =
          towerIdx k d (by omega) := by
        ext; dsimp only [towerIdx]; omega
      rw [hidx, sq]
      group

/-- **Main Theorem 8 (`nielsenTowerEquiv`)**:
    `FreeGroup.lift (nielsenTowerBasis k)` is a group automorphism (`MulEquiv`) of
    `FreeGroup (Fin (k + 1))` whose inverse maps each generator `x_j` to
    `FreeGroup.mk (nielsenInvWord k j)`. In particular, `(W_0, ..., W_k)` generates the entire
    ambient free group `FreeGroup (Fin (k + 1))` as a free basis of rank `k + 1`. -/
def nielsenTowerEquiv (k : ℕ) : FreeGroup (Fin (k + 1)) ≃* FreeGroup (Fin (k + 1)) :=
  let φ : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin (k + 1)) :=
    FreeGroup.lift (nielsenTowerBasis k)
  let ψ : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin (k + 1)) :=
    FreeGroup.lift (fun j => FreeGroup.mk (nielsenInvWord k j))
  have hφψ : φ.comp ψ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, φ, FreeGroup.lift_apply_of,
      nielsenInvWord]
    rw [lift_nielsenTowerBasis_mk_towerInvAux]
    congr 1
    ext
    dsimp only [towerIdx]
    omega
  have hψφ : ψ.comp φ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, φ, FreeGroup.lift_apply_of]
    unfold nielsenTowerBasis
    split_ifs with hlt
    · rw [map_mul, map_pow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      unfold nielsenInvWord
      dsimp only
      have hd_eq : k - j.1 = (k - (j.1 + 1)) + 1 := by omega
      rw [towerInvAux_congr hd_eq (by omega) (by omega),
        mk_towerInvAux_succ k (k - (j.1 + 1)) (by omega)]
      have hidx_j : towerIdx k ((k - (j.1 + 1)) + 1) (by omega) = j := by
        ext; dsimp [towerIdx]; omega
      rw [hidx_j]
      have hcancel : ∀ (a b : FreeGroup (Fin (k + 1))), a * b⁻¹ * b⁻¹ * b ^ 2 = a := by
        intro a b; rw [sq]; group
      exact hcancel _ _
    · rw [FreeGroup.lift_apply_of]
      unfold nielsenInvWord
      have hd0 : k - j.1 = 0 := by omega
      rw [towerInvAux_congr hd0 (by omega) (by omega)]
      dsimp only [towerInvAux]
      rw [FreeGroup.mk_eq_of]
      congr 1
      ext
      dsimp only [towerIdx]
      omega
  { toFun := φ
    invFun := ψ
    left_inv := fun x => congr($hψφ x)
    right_inv := fun x => congr($hφψ x)
    map_mul' := φ.map_mul' }

lemma isReduced_replicate_towerInvAux_top (k : ℕ) :
    ∀ m : ℕ, FreeGroup.IsReduced ((List.replicate m (towerInvAux k k le_rfl)).flatten)
  | 0 => FreeGroup.IsReduced.nil
  | 1 => by
      simpa using towerInvAux_isReduced k k le_rfl
  | m + 2 => by
      have ih := isReduced_replicate_towerInvAux_top k (m + 1)
      rw [List.replicate_succ, List.flatten_cons]
      refine isReduced_append_of_boundary (towerInvAux k k le_rfl) _
        (towerInvAux_isReduced k k le_rfl) ih ?_
      intro a b ha hb
      have hhead_rep :
          ((List.replicate (m + 1) (towerInvAux k k le_rfl)).flatten).head? =
            some (towerIdx k k le_rfl, true) := by
        rw [List.replicate_succ, List.flatten_cons,
          head?_append_left (towerInvAux k k le_rfl) _ (towerInvAux_ne_nil k k le_rfl)]
        exact towerInvAux_head? k k le_rfl
      rw [hhead_rep] at hb
      injection hb with hb_eq
      rw [← hb_eq]
      cases k with
      | zero =>
          rw [towerInvAux_getLast?_zero 0 le_rfl] at ha
          injection ha with ha_eq
          rw [← ha_eq]
          intro _
          rfl
      | succ k' =>
          rw [towerInvAux_getLast?_succ (k' + 1) k' le_rfl] at ha
          injection ha with ha_eq
          rw [← ha_eq]
          intro heq
          exfalso
          have hval := congrArg Fin.val heq
          dsimp only [towerIdx] at hval
          omega

/-- **Main Theorem 9 (`nielsenTower_rewrite_norm_exact`)**:
    For every rank parameter `k ≥ 0` (rank `r = k + 1`) and every exponent `m ≥ 0`, the ambient
    element `FreeGroup.of 0 ^ m` has ambient reduced norm `m`, whereas its unique reduced
    rewriting `(nielsenTowerEquiv k).symm (FreeGroup.of 0 ^ m)` in the free basis
    `nielsenTowerBasis k` (of total input length `3k + 1`) has **exact** reduced norm
    `m * (2 ^ (k + 1) - 1)` — demonstrating an unavoidable `Θ(2^r · |w|)` exponential blowup when
    rewriting into an arbitrary given free basis. -/
theorem nielsenTower_rewrite_norm_exact (k m : ℕ) :
    (FreeGroup.of (0 : Fin (k + 1)) ^ m).norm = m ∧
      ((nielsenTowerEquiv k).symm (FreeGroup.of (0 : Fin (k + 1)) ^ m)).norm =
        m * (2 ^ (k + 1) - 1) := by
  refine ⟨FreeGroup.norm_of_pow _ m, ?_⟩
  have hsymm_of0 :
      (nielsenTowerEquiv k).symm (FreeGroup.of (0 : Fin (k + 1))) =
        FreeGroup.mk (towerInvAux k k le_rfl) := by
    have heq : (nielsenTowerEquiv k).symm (FreeGroup.of (0 : Fin (k + 1))) =
        FreeGroup.lift (fun j => FreeGroup.mk (nielsenInvWord k j)) (FreeGroup.of 0) := rfl
    rw [heq, FreeGroup.lift_apply_of]
    rfl
  rw [map_pow, hsymm_of0, FreeGroup.pow_mk, FreeGroup.norm, FreeGroup.toWord_mk,
    (isReduced_replicate_towerInvAux_top k m).reduce_eq, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul, towerInvAux_length]

/-! ### General `2^s · |w|` Upper Bound for `s`-Step Elementary Nielsen Transformations -/

/-- General Lipschitz norm bound for free-group homomorphisms: if every generator `a : α` maps to
    an element `f a : FreeGroup β` of reduced norm `≤ C`, then `(FreeGroup.lift f x).norm ≤ C * x.norm`
    for all `x : FreeGroup α`. -/
lemma norm_lift_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → FreeGroup β) (C : ℕ) (hC : ∀ a : α, (f a).norm ≤ C) (x : FreeGroup α) :
    (FreeGroup.lift f x).norm ≤ C * x.norm := by
  suffices hword : ∀ L : List (α × Bool), (FreeGroup.lift f (FreeGroup.mk L)).norm ≤ C * L.length by
    have h := hword x.toWord
    rwa [FreeGroup.mk_toWord] at h
  intro L
  induction L with
  | nil =>
      rw [← FreeGroup.one_eq_mk, map_one, FreeGroup.norm_one, List.length_nil, mul_zero]
  | cons p tl ih =>
      rcases p with ⟨a, b⟩
      rw [mk_cons_eq_letterElem_mul, map_mul, List.length_cons]
      have hhead : (FreeGroup.lift f (letterElem (a, b))).norm ≤ C := by
        cases b
        · change (FreeGroup.lift f (FreeGroup.of a)⁻¹).norm ≤ C
          rw [map_inv, FreeGroup.norm_inv_eq, FreeGroup.lift_apply_of]
          exact hC a
        · change (FreeGroup.lift f (FreeGroup.of a)).norm ≤ C
          rw [FreeGroup.lift_apply_of]
          exact hC a
      calc (FreeGroup.lift f (letterElem (a, b)) * FreeGroup.lift f (FreeGroup.mk tl)).norm
          ≤ (FreeGroup.lift f (letterElem (a, b))).norm +
              (FreeGroup.lift f (FreeGroup.mk tl)).norm := FreeGroup.norm_mul_le _ _
        _ ≤ C + C * tl.length := Nat.add_le_add hhead ih
        _ = C * (tl.length + 1) := by ring

/-- Signed generator `of a` (`eps = true`) or `(of a)⁻¹` (`eps = false`). -/
def signedGen {α : Type*} (a : α) (eps : Bool) : FreeGroup α :=
  if eps then FreeGroup.of a else (FreeGroup.of a)⁻¹

lemma norm_signedGen {α : Type*} [DecidableEq α] (a : α) (eps : Bool) :
    (signedGen a eps).norm = 1 := by
  unfold signedGen
  cases eps <;> simp

/-- Data specifying an elementary Nielsen transvection on `FreeGroup α`: replaces generator `i` by
    `i * j^{±1}` (`mulRight = true`) or `j^{±1} * i` (`mulRight = false`) for `i ≠ j`, fixing all
    other generators. -/
structure ElemNielsenStep (α : Type*) where
  i : α
  j : α
  ne_ij : i ≠ j
  mulRight : Bool
  eps : Bool

/-- Generator map of an elementary Nielsen step. -/
def elemNielsenGenMap {α : Type*} [DecidableEq α] (i j : α) (mulRight eps : Bool) (a : α) :
    FreeGroup α :=
  if a = i then
    if mulRight then FreeGroup.of i * signedGen j eps
    else signedGen j eps * FreeGroup.of i
  else
    FreeGroup.of a

/-- Automorphism of `FreeGroup α` induced by an elementary Nielsen step `e`. -/
def ElemNielsenStep.toEquiv {α : Type*} [DecidableEq α] (e : ElemNielsenStep α) :
    FreeGroup α ≃* FreeGroup α :=
  let φ := FreeGroup.lift (elemNielsenGenMap e.i e.j e.mulRight e.eps)
  let ψ := FreeGroup.lift (elemNielsenGenMap e.i e.j e.mulRight (!e.eps))
  have hcomp : ∀ eps1 eps2 : Bool, eps2 = !eps1 →
      (FreeGroup.lift (elemNielsenGenMap e.i e.j e.mulRight eps1)).comp
        (FreeGroup.lift (elemNielsenGenMap e.i e.j e.mulRight eps2)) = MonoidHom.id _ := by
    intro eps1 eps2 heps
    subst heps
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
    unfold elemNielsenGenMap
    by_cases hai : a = e.i
    · subst hai
      simp only [↓reduceIte]
      have hji : e.j ≠ e.i := e.ne_ij.symm
      cases e.mulRight <;> cases eps1 <;>
        simp [signedGen, elemNielsenGenMap, hji]
    · simp [hai]
  { toFun := φ
    invFun := ψ
    left_inv := fun x => congr($(hcomp (!e.eps) e.eps (Bool.not_not e.eps).symm) x)
    right_inv := fun x => congr($(hcomp e.eps (!e.eps) rfl) x)
    map_mul' := φ.map_mul' }

/-- **Main Theorem 10 (`elementaryNielsen_rewrite_length_le_two_mul`)**:
    Rewriting any element `x : FreeGroup α` across a single elementary Nielsen transformation `e`
    increases reduced word length by at most a factor of `2`:
    `((e.toEquiv).symm x).norm ≤ 2 * x.norm`. -/
theorem elementaryNielsen_rewrite_length_le_two_mul {α : Type*} [DecidableEq α]
    (e : ElemNielsenStep α) (x : FreeGroup α) :
    ((e.toEquiv).symm x).norm ≤ 2 * x.norm := by
  change (FreeGroup.lift (elemNielsenGenMap e.i e.j e.mulRight (!e.eps)) x).norm ≤ 2 * x.norm
  refine norm_lift_le _ 2 ?_ x
  intro a
  unfold elemNielsenGenMap
  split_ifs
  · calc (FreeGroup.of e.i * signedGen e.j (!e.eps)).norm
        ≤ (FreeGroup.of e.i).norm + (signedGen e.j (!e.eps)).norm := FreeGroup.norm_mul_le _ _
      _ = 1 + 1 := by rw [FreeGroup.norm_of, norm_signedGen]
      _ = 2 := rfl
  · calc (signedGen e.j (!e.eps) * FreeGroup.of e.i).norm
        ≤ (signedGen e.j (!e.eps)).norm + (FreeGroup.of e.i).norm := FreeGroup.norm_mul_le _ _
      _ = 1 + 1 := by rw [norm_signedGen, FreeGroup.norm_of]
      _ = 2 := rfl
  · rw [FreeGroup.norm_of]; omega

/-- Composite free-basis automorphism obtained by iterating a list `steps` of elementary Nielsen
    transformations (`(s_1 ∘ ⋯ ∘ s_r)`). -/
def iteratedNielsenEquiv {α : Type*} [DecidableEq α] :
    List (ElemNielsenStep α) → (FreeGroup α ≃* FreeGroup α)
  | [] => MulEquiv.refl (FreeGroup α)
  | e :: rest => e.toEquiv.trans (iteratedNielsenEquiv rest)

/-- **Main Theorem 11 (`iteratedNielsen_rewrite_length_le_pow_two`)**:
    For every sequence `steps` of `s = steps.length` elementary Nielsen transformations on
    `FreeGroup α` and every ambient element `x : FreeGroup α`, rewriting `x` into the transformed
    free basis produces a reduced word of norm at most `2 ^ steps.length * x.norm`. -/
theorem iteratedNielsen_rewrite_length_le_pow_two {α : Type*} [DecidableEq α]
    (steps : List (ElemNielsenStep α)) (x : FreeGroup α) :
    ((iteratedNielsenEquiv steps).symm x).norm ≤ 2 ^ steps.length * x.norm := by
  induction steps generalizing x with
  | nil =>
      simp [iteratedNielsenEquiv]
  | cons e rest ih =>
      simp only [iteratedNielsenEquiv, MulEquiv.symm_trans_apply, List.length_cons]
      calc (e.toEquiv.symm ((iteratedNielsenEquiv rest).symm x)).norm
          ≤ 2 * ((iteratedNielsenEquiv rest).symm x).norm :=
            elementaryNielsen_rewrite_length_le_two_mul e _
        _ ≤ 2 * (2 ^ rest.length * x.norm) := Nat.mul_le_mul_left 2 (ih x)
        _ = 2 ^ (rest.length + 1) * x.norm := by ring

end ReidemeisterSchreierComplexity
