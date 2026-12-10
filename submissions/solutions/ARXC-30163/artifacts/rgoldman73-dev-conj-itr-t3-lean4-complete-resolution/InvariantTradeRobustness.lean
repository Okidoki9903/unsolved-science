import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Complete Resolution of Conjecture `conj_itr_t3` and Formal Errata for ARXC-30163

Reference: J. Freixas, M. Freixas, and S. Kurz,
*Characterization of threshold functions: state of the art, some new contributions and open problems*,
arXiv:1603.00329v2 (2017).

## Main Results Formalized (complete kernel-checked proofs, standard axioms only)

1. **Complete Resolution of Conjecture `conj_itr_t3` (and repair of Lemma `lemma_t2r4_itr` at `m = 3`)**:
   For every `r ≥ 4` (in particular every `r ≥ 5`, as conjectured in Conjecture `conj_itr_t3`) and
   every `m ≥ 3`, we construct an explicit finite simple game `G(K, m)` (with `K = r - 2 ≥ 2`) on
   `N = Fin K ⊕ Fin m ⊕ Fin ((K - 1) * m + 2)` and prove directly from the coalition-level
   definitions that:
   - `G(K, m)` is a complete simple game (`game_isComplete`);
   - `G(K, m)` has **strictly `t = 3` desirability equivalence classes** of voters
     (`game_equiv_iff`, `game_class1_strictly_more_desirable`, `game_class2_strictly_more_desirable`);
   - `G(K, m)` has **strictly `r = K + 2` distinct shift-minimal winning coalition types**,
     characterized exactly by the Carreras–Freixas matrix `M_rows K m`
     (`game_shiftMinimal_iff`, `M_rows_injective`, `M_rows_antichain`, `M_rows_cf96_valid`);
   - `G(K, m)` is **`m`-invariant trade robust** at the coalition level (`game_m_invariant_trade_robust`);
   - `G(K, m)` is **not `(m + 1)`-invariant trade robust**, witnessed by an explicit player-by-player
     coalition `(m + 1)`-trade (`game_not_succ_invariant_trade_robust`).
   Top-level theorem: `conjecture_conj_itr_t3_resolved`.

2. **Formal Errata for Two Subtle Bugs in arXiv:1603.00329v2**:
   - `lemma_t2r4_itr_m3_violation`: In Lemma `lemma_t2r4_itr`, at `m = 3`, the row `(2, 0, 2)`
     shift-dominates `(1, 0, 3)`, violating the Carreras–Freixas antichain condition (so `r = 3`,
     not `4`). Our `K = 2, m = 3` game repairs `r = 4, m = 3`.
   - `lemma_itr_increase_t_counterexample`: Applying the column-appending construction of
     Lemma `lemma_itr_increase_t` (`n_{t+1} = 2, m^i_{t+1} = 1`) to the paper's own null-free
     3-invariant trade robust game from Lemma `lemma_t2r2_itr` (`m = 4`, `n = (2, 4, 4)`,
     `M = {(2,0,1), (1,1,3)}`) destroys 3-ITR and even 2-ITR, witnessed by the explicit 2-trade
     `(1,1,3,1) + (1,1,3,1) = (1,0,4,2) + (1,2,2,0)`.

3. **Sound Voter-Type Lifting Theorems (Null & Veto Voters)**:
   - `null_lifting_preserves_itr` and `veto_lifting_preserves_itr`: Appending a single null voter
     type (to a null-free game) or prepending a single veto voter type (to a veto-free game)
     strictly increases `t → t + 1` while preserving exact `r`, `m`-ITR, and `¬ (m + 1)`-ITR.
-/

namespace ARXC30163

open scoped BigOperators

/-! ## Section 1: Coalition-Level Simple Games, Completeness, and Invariant Trade Robustness -/

/-- A simple game `(N, W)` on a finite player set `N`. -/
structure SimpleGame (N : Type*) [Fintype N] [DecidableEq N] where
  W : Finset N → Prop
  mono : ∀ {S T : Finset N}, S ⊆ T → W S → W T
  empty_losing : ¬ W ∅
  univ_winning : W Finset.univ

namespace SimpleGame

variable {N : Type*} [Fintype N] [DecidableEq N] (G : SimpleGame N)

/-- Desirability preorder `a ⪰_D b`: whenever `b` turns a coalition `S` (disjoint from `{a, b}`)
winning, `a` also turns `S` winning. -/
def MoreDesirable (a b : N) : Prop :=
  ∀ S : Finset N, a ∉ S → b ∉ S → G.W (insert b S) → G.W (insert a S)

/-- Desirability equivalence `a ~_D b`. -/
def Equiv (a b : N) : Prop :=
  G.MoreDesirable a b ∧ G.MoreDesirable b a

/-- Strict desirability `a ≻_D b`. -/
def StrictlyMoreDesirable (a b : N) : Prop :=
  G.MoreDesirable a b ∧ ¬ G.MoreDesirable b a

/-- A simple game is complete (linear / swap-robust) iff the desirability preorder is total. -/
def IsComplete : Prop :=
  ∀ a b : N, G.MoreDesirable a b ∨ G.MoreDesirable b a

/-- A coalition `S` is shift-minimal winning iff it is winning, minimal winning (removing any
member makes it losing), and replacing any member by a strictly less desirable non-member makes
it losing. -/
def IsShiftMinimalWinning (S : Finset N) : Prop :=
  G.W S ∧
  (∀ a ∈ S, ¬ G.W (S.erase a)) ∧
  (∀ a ∈ S, ∀ b ∉ S, G.StrictlyMoreDesirable a b → ¬ G.W (insert b (S.erase a)))

/-- A trading transform of length `k`: every player appears in the exact same number of pre-trade
coalitions `X i` and post-trade coalitions `Y i`. -/
def IsTradingTransform {k : ℕ} (X Y : Fin k → Finset N) : Prop :=
  ∀ a : N,
    (Finset.univ.filter (fun i : Fin k => a ∈ X i)).card =
    (Finset.univ.filter (fun i : Fin k => a ∈ Y i)).card

/-- A simple game is `m`-invariant trade robust iff no trading transform of length `1 ≤ k ≤ m`
transforms `k` shift-minimal winning coalitions into `k` losing coalitions. -/
def IsInvariantTradeRobust (m : ℕ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k ≤ m →
    ∀ (X Y : Fin k → Finset N),
      (∀ i, G.IsShiftMinimalWinning (X i)) →
      (∀ i, ¬ G.W (Y i)) →
      ¬ IsTradingTransform X Y

end SimpleGame

/-! ## Section 2: Shift-Dominance Order and Carreras–Freixas Invariants on `Fin t → ℕ` -/

/-- Partial sum up to coordinate `k` (inclusive). -/
def partialSum {t : ℕ} (v : Fin t → ℕ) (k : Fin t) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin t => i ≤ k), v i

/-- Shift-dominance partial order `a ⪰ b` on coalitional vectors: partial sums of `a` dominate
partial sums of `b` at every prefix. -/
def Dom {t : ℕ} (a b : Fin t → ℕ) : Prop :=
  ∀ k : Fin t, partialSum b k ≤ partialSum a k

/-- Shift-incomparability `a ⋈ b`. -/
def Incomp {t : ℕ} (a b : Fin t → ℕ) : Prop :=
  ¬ Dom a b ∧ ¬ Dom b a

/-- Carreras–Freixas validity conditions (Theorem 4.1 of Carreras–Freixas 1996 / Theorem `theo:CF96`)
for a pair `(n, M)` with `t ≥ 2` voter types and `r` shift-minimal winning rows. -/
def CF96Valid {t r : ℕ} (n : Fin t → ℕ) (M : Fin r → (Fin t → ℕ)) : Prop :=
  (∀ i : Fin t, 0 < n i) ∧
  (∀ p : Fin r, ∀ i : Fin t, M p i ≤ n i) ∧
  (∀ p q : Fin r, p ≠ q → Incomp (M p) (M q)) ∧
  (∀ k : ℕ, (hk : k + 1 < t) →
    ∃ p : Fin r, 0 < M p ⟨k, Nat.lt_of_succ_lt hk⟩ ∧ M p ⟨k + 1, hk⟩ < n ⟨k + 1, hk⟩)

/-- Explicit 3-coordinate expansion of `Dom` for `t = 3`. -/
lemma dom3_iff (a b : Fin 3 → ℕ) :
    Dom a b ↔ b 0 ≤ a 0 ∧ b 0 + b 1 ≤ a 0 + a 1 ∧ b 0 + b 1 + b 2 ≤ a 0 + a 1 + a 2 := by
  unfold Dom partialSum
  have h0 : (Finset.univ.filter (fun i : Fin 3 => i ≤ 0)) = {0} := by decide
  have h1 : (Finset.univ.filter (fun i : Fin 3 => i ≤ 1)) = {0, 1} := by decide
  have h2 : (Finset.univ.filter (fun i : Fin 3 => i ≤ 2)) = {0, 1, 2} := by decide
  have s2 : ∀ v : Fin 3 → ℕ, ∑ x ∈ ({0, 1, 2} : Finset (Fin 3)), v x = v 0 + v 1 + v 2 := by
    intro v; simp [Finset.sum_insert, add_assoc]
  constructor
  · intro h
    have c0 := h 0; rw [h0] at c0; simp at c0
    have c1 := h 1; rw [h1] at c1; simp at c1
    have c2 := h 2; rw [h2, s2, s2] at c2
    exact ⟨c0, c1, c2⟩
  · rintro ⟨c0, c1, c2⟩ k
    match k with
    | 0 => rw [h0]; simpa using c0
    | 1 => rw [h1]; simpa using c1
    | 2 => rw [h2, s2, s2]; exact c2

lemma dom_refl {t : ℕ} (a : Fin t → ℕ) : Dom a a := fun _ => le_rfl

lemma dom_trans {t : ℕ} {a b c : Fin t → ℕ} (hab : Dom a b) (hbc : Dom b c) : Dom a c :=
  fun k => le_trans (hbc k) (hab k)

/-! ## Section 3: The Explicit Family `G(K, m)` for All `K ≥ 2` (`r = K + 2 ≥ 4`) and `m ≥ 3` -/

/-- Size of the third voter equivalence class: `n₃ = (K - 1) * m + 2`. -/
def n3 (K m : ℕ) : ℕ := (K - 1) * m + 2

/-- Cardinality vector `n̄ = (K, m, (K - 1) * m + 2)` of the three voter classes. -/
def nVec (K m : ℕ) : Fin 3 → ℕ
  | 0 => K
  | 1 => m
  | 2 => n3 K m

/-- The `r = K + 2` shift-minimal winning rows `M_rows K m`:
- `0`: `(K, 1, 0)`
- `1`: `(K, 0, 2)`
- `p` (`2 ≤ p ≤ K`): `(K - (p - 1), 0, (p - 1) * m + 1)`
- `K + 1`: `(0, m, (K - 1) * m + 1)`
-/
def M_rows (K m : ℕ) (p : Fin (K + 2)) : Fin 3 → ℕ :=
  if p.val = 0 then ![K, 1, 0]
  else if p.val = 1 then ![K, 0, 2]
  else if p.val ≤ K then ![K - (p.val - 1), 0, (p.val - 1) * m + 1]
  else ![0, m, (K - 1) * m + 1]

lemma M_rows_zero (K m : ℕ) (p : Fin (K + 2)) (hp : p.val = 0) :
    M_rows K m p = ![K, 1, 0] := by
  unfold M_rows; split_ifs <;> first | rfl | omega

lemma M_rows_one (K m : ℕ) (p : Fin (K + 2)) (hp : p.val = 1) :
    M_rows K m p = ![K, 0, 2] := by
  unfold M_rows; split_ifs <;> first | rfl | omega

lemma M_rows_mid (K m : ℕ) (p : Fin (K + 2)) (hp2 : 2 ≤ p.val) (hpK : p.val ≤ K) :
    M_rows K m p = ![K - (p.val - 1), 0, (p.val - 1) * m + 1] := by
  unfold M_rows; split_ifs <;> first | rfl | omega

lemma M_rows_last (K m : ℕ) (p : Fin (K + 2)) (hp : p.val = K + 1) (hK : 2 ≤ K) :
    M_rows K m p = ![0, m, (K - 1) * m + 1] := by
  unfold M_rows; split_ifs <;> first | rfl | omega

/-- Key linear functional `hFun m v = m * v 0 + v 1 + v 2`. -/
def hFun (m : ℕ) (v : Fin 3 → ℕ) : ℕ := m * v 0 + v 1 + v 2

/-- Threshold `QVal K m = K * m + 1`. -/
def QVal (K m : ℕ) : ℕ := K * m + 1

/-- `Dom` respects `hFun m` whenever `m ≥ 1`, since `m * v 0 + v 1 + v 2 = (m - 1) * s₁ + s₃`. -/
lemma hFun_mono_of_dom {m : ℕ} (hm : 1 ≤ m) {a b : Fin 3 → ℕ} (h : Dom a b) :
    hFun m b ≤ hFun m a := by
  rw [dom3_iff] at h
  rcases h with ⟨h1, _, h3⟩
  unfold hFun
  have h1' : (m - 1) * b 0 ≤ (m - 1) * a 0 := Nat.mul_le_mul_left (m - 1) h1
  have eq_a : m * a 0 + a 1 + a 2 = (m - 1) * a 0 + (a 0 + a 1 + a 2) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have eq_b : m * b 0 + b 1 + b 2 = (m - 1) * b 0 + (b 0 + b 1 + b 2) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [eq_a, eq_b]
  omega

/-- Every row of `M_rows K m` has `hFun m (M_rows K m p) ≥ QVal K m`, and equals `QVal K m`
for every row except index `1` (which has `QVal K m + 1`). -/
lemma hFun_M_rows {K m : ℕ} (hK : 2 ≤ K) (p : Fin (K + 2)) :
    (p.val = 1 → hFun m (M_rows K m p) = QVal K m + 1) ∧
    (p.val ≠ 1 → hFun m (M_rows K m p) = QVal K m) := by
  by_cases hp0 : p.val = 0
  · rw [M_rows_zero K m p hp0]
    refine ⟨by omega, fun _ => ?_⟩
    unfold hFun QVal; simp; ring
  · by_cases hp1 : p.val = 1
    · rw [M_rows_one K m p hp1]
      refine ⟨fun _ => ?_, by omega⟩
      unfold hFun QVal; simp; ring
    · by_cases hpK : p.val ≤ K
      · rw [M_rows_mid K m p (by omega) hpK]
        refine ⟨by omega, fun _ => ?_⟩
        unfold hFun QVal; simp
        have h1 : p.val - 1 ≤ K := by omega
        zify [h1]; ring
      · have hplast : p.val = K + 1 := by omega
        rw [M_rows_last K m p hplast hK]
        refine ⟨by omega, fun _ => ?_⟩
        unfold hFun QVal; simp
        have h1 : 1 ≤ K := by omega
        zify [h1]; ring

lemma hFun_M_rows_ge {K m : ℕ} (hK : 2 ≤ K) (p : Fin (K + 2)) :
    QVal K m ≤ hFun m (M_rows K m p) := by
  rcases hFun_M_rows (m := m) hK p with ⟨h1, h2⟩
  by_cases hp : p.val = 1
  · rw [h1 hp]; omega
  · rw [h2 hp]

/-- Vectorial winning predicate on `Fin 3 → ℕ`. -/
def VecWin (K m : ℕ) (v : Fin 3 → ℕ) : Prop :=
  ∃ p : Fin (K + 2), Dom v (M_rows K m p)

/-- Bounds predicate `v ≤ nVec K m`. -/
def InBox (K m : ℕ) (v : Fin 3 → ℕ) : Prop :=
  ∀ i : Fin 3, v i ≤ nVec K m i

/-- Every row of `M_rows K m` lies in `InBox K m`. -/
lemma M_rows_inBox {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) (p : Fin (K + 2)) :
    InBox K m (M_rows K m p) := by
  intro i
  by_cases hp0 : p.val = 0
  · rw [M_rows_zero K m p hp0]
    match i with | 0 => simp [nVec] | 1 => simp [nVec]; omega | 2 => simp [nVec]
  · by_cases hp1 : p.val = 1
    · rw [M_rows_one K m p hp1]
      match i with | 0 => simp [nVec] | 1 => simp [nVec] | 2 => simp [nVec, n3]
    · by_cases hpK : p.val ≤ K
      · rw [M_rows_mid K m p (by omega) hpK]
        match i with
        | 0 => simp [nVec]
        | 1 => simp [nVec]
        | 2 =>
          simp [nVec, n3]
          have hle : p.val - 1 ≤ K - 1 := by omega
          have : (p.val - 1) * m ≤ (K - 1) * m := Nat.mul_le_mul_right m hle
          omega
      · rw [M_rows_last K m p (by omega) hK]
        match i with | 0 => simp [nVec] | 1 => simp [nVec] | 2 => simp [nVec, n3]

/-- Key upper bound on `hFun m v` for ANY losing vector `v ∈ Λ(n̄) \ W`:
`hFun m v ≤ QVal K m`, and equality holds if and only if
`v = (K, 0, 1)` or `v = (0, m - 1, (K - 1) * m + 2)`. -/
lemma losing_vec_hFun_le {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) {v : Fin 3 → ℕ}
    (hbox : InBox K m v) (hlose : ¬ VecWin K m v) :
    hFun m v ≤ QVal K m ∧
    (hFun m v = QVal K m →
      (v 0 = K ∧ v 1 = 0 ∧ v 2 = 1) ∨ (v 0 = 0 ∧ v 1 = m - 1 ∧ v 2 = n3 K m)) := by
  have hv0 : v 0 ≤ K := hbox 0
  have hv1 : v 1 ≤ m := hbox 1
  have hv2 : v 2 ≤ n3 K m := hbox 2
  by_cases h0K : v 0 = K
  · -- Case v 0 = K
    have not_w1 : ¬ Dom v (M_rows K m ⟨0, by omega⟩) := fun h => hlose ⟨⟨0, by omega⟩, h⟩
    have not_w2 : ¬ Dom v (M_rows K m ⟨1, by omega⟩) := fun h => hlose ⟨⟨1, by omega⟩, h⟩
    rw [M_rows_zero K m _ rfl, dom3_iff] at not_w1
    rw [M_rows_one K m _ rfl, dom3_iff] at not_w2
    simp [h0K] at not_w1 not_w2
    have hv1_zero : v 1 = 0 := by omega
    have hv2_le1 : v 2 ≤ 1 := by omega
    unfold hFun QVal
    have hcomm : m * K = K * m := Nat.mul_comm m K
    constructor
    · rw [h0K, hv1_zero, hcomm]; omega
    · intro heq
      left
      rw [h0K, hv1_zero, hcomm] at heq
      exact ⟨h0K, hv1_zero, by omega⟩
  · by_cases h0pos : 1 ≤ v 0
    · -- Case 1 ≤ v 0 ≤ K - 1
      set j := K - v 0
      let p : Fin (K + 2) := ⟨j + 1, by omega⟩
      have not_up : ¬ Dom v (M_rows K m p) := fun h => hlose ⟨p, h⟩
      have hmid : M_rows K m p = ![v 0, 0, j * m + 1] := by
        rw [M_rows_mid K m p (by simp [p]; omega) (by simp [p]; omega)]
        have hpv : p.val - 1 = j := by simp [p]
        have hKv : K - j = v 0 := by omega
        rw [hpv, hKv]
      rw [hmid, dom3_iff] at not_up
      simp at not_up
      have hsum_lt : v 1 + v 2 ≤ j * m := by omega
      have hmul : m * v 0 + j * m = K * m := by
        have : v 0 + j = K := by omega
        calc m * v 0 + j * m = (v 0 + j) * m := by ring
          _ = K * m := by rw [this]
      unfold hFun QVal
      constructor
      · omega
      · intro heq; omega
    · -- Case v 0 = 0
      have hv0_zero : v 0 = 0 := by omega
      by_cases hv1m : v 1 = m
      · let pbot : Fin (K + 2) := ⟨K + 1, by omega⟩
        have not_bot : ¬ Dom v (M_rows K m pbot) := fun h => hlose ⟨pbot, h⟩
        rw [M_rows_last K m pbot rfl hK, dom3_iff] at not_bot
        simp [hv0_zero, hv1m] at not_bot
        have hv2_lt : v 2 ≤ (K - 1) * m := by omega
        unfold hFun QVal
        have h1 : 1 ≤ K := by omega
        have hmul : m + (K - 1) * m = K * m := by zify [h1]; ring
        constructor
        · rw [hv0_zero, hv1m]; omega
        · intro heq; rw [hv0_zero, hv1m] at heq; omega
      · have hv1_le : v 1 ≤ m - 1 := by omega
        unfold hFun
        have hbound : m - 1 + n3 K m = QVal K m := by
          unfold n3 QVal
          have h1 : 1 ≤ K := by omega
          have hm1 : 1 ≤ m := by omega
          zify [h1, hm1]; ring
        constructor
        · rw [hv0_zero]; simp; omega
        · intro heq
          right
          rw [hv0_zero] at heq
          simp at heq
          exact ⟨hv0_zero, by omega, by omega⟩

/-- The two exact boundary losing vectors `l₁ = (K, 0, 1)` and `l_bot = (0, m - 1, n3 K m)` are
indeed losing. -/
lemma l1_losing {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    ¬ VecWin K m ![K, 0, 1] := by
  rintro ⟨p, hp⟩
  rw [dom3_iff] at hp
  by_cases hp0 : p.val = 0
  · rw [M_rows_zero K m p hp0] at hp; simp at hp
  · by_cases hp1 : p.val = 1
    · rw [M_rows_one K m p hp1] at hp; simp at hp
    · by_cases hpK : p.val ≤ K
      · rw [M_rows_mid K m p (by omega) hpK] at hp; simp at hp
        have hge : 1 ≤ p.val - 1 := by omega
        have hmul : (p.val - 1) * 3 ≤ (p.val - 1) * m := Nat.mul_le_mul_left _ hm
        omega
      · rw [M_rows_last K m p (by omega) hK] at hp; simp at hp
        have h1 : 1 ≤ K := by omega
        have hmul : m + (K - 1) * m = K * m := by zify [h1]; ring
        have h3K : 3 * K ≤ K * m := by
          calc 3 * K = K * 3 := Nat.mul_comm _ _
            _ ≤ K * m := Nat.mul_le_mul_left K hm
        omega

lemma lbot_losing {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    ¬ VecWin K m ![0, m - 1, n3 K m] := by
  rintro ⟨p, hp⟩
  rw [dom3_iff] at hp
  by_cases hp0 : p.val = 0
  · rw [M_rows_zero K m p hp0] at hp; simp at hp; omega
  · by_cases hp1 : p.val = 1
    · rw [M_rows_one K m p hp1] at hp; simp at hp; omega
    · by_cases hpK : p.val ≤ K
      · rw [M_rows_mid K m p (by omega) hpK] at hp; simp at hp; omega
      · rw [M_rows_last K m p (by omega) hK] at hp; simp at hp; omega

/-- Helper identity for `s₃` of middle rows `u_j`. -/
lemma mid_s3_eq {K m t : ℕ} (ht : t ≤ K) (hm : 1 ≤ m) :
    K - t + (t * m + 1) = K + t * (m - 1) + 1 := by
  zify [ht, hm]; ring

/-- All `r = K + 2` rows of `M_rows K m` are pairwise incomparable under `Dom`. -/
lemma M_rows_antichain {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    ∀ p q : Fin (K + 2), p ≠ q → Incomp (M_rows K m p) (M_rows K m q) := by
  have h1K : 1 ≤ K := by omega
  have h1m : 1 ≤ m := by omega
  have hbot_s3 : m + ((K - 1) * m + 1) = K * m + 1 := by zify [h1K]; ring
  have h3K : K * 3 ≤ K * m := Nat.mul_le_mul_left K hm
  have not_dom : ∀ p q : Fin (K + 2), p ≠ q → ¬ Dom (M_rows K m p) (M_rows K m q) := by
    intro p q hpq hdom
    rw [dom3_iff] at hdom
    have hval : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    by_cases hp0 : p.val = 0
    · rw [M_rows_zero K m p hp0] at hdom
      by_cases hq0 : q.val = 0
      · omega
      · by_cases hq1 : q.val = 1
        · rw [M_rows_one K m q hq1] at hdom; simp at hdom
        · by_cases hqK : q.val ≤ K
          · rw [M_rows_mid K m q (by omega) hqK] at hdom; simp at hdom
            have hge : 1 ≤ q.val - 1 := by omega
            have hmul : (q.val - 1) * 3 ≤ (q.val - 1) * m := Nat.mul_le_mul_left _ hm
            omega
          · rw [M_rows_last K m q (by omega) hK] at hdom; simp at hdom; omega
    · by_cases hp1 : p.val = 1
      · rw [M_rows_one K m p hp1] at hdom
        by_cases hq0 : q.val = 0
        · rw [M_rows_zero K m q hq0] at hdom; simp at hdom
        · by_cases hq1 : q.val = 1
          · omega
          · by_cases hqK : q.val ≤ K
            · rw [M_rows_mid K m q (by omega) hqK] at hdom; simp at hdom
              have hge : 1 ≤ q.val - 1 := by omega
              have hmul : (q.val - 1) * 3 ≤ (q.val - 1) * m := Nat.mul_le_mul_left _ hm
              omega
            · rw [M_rows_last K m q (by omega) hK] at hdom; simp at hdom; omega
      · by_cases hpK : p.val ≤ K
        · rw [M_rows_mid K m p (by omega) hpK] at hdom
          by_cases hq0 : q.val = 0
          · rw [M_rows_zero K m q hq0] at hdom; simp at hdom; omega
          · by_cases hq1 : q.val = 1
            · rw [M_rows_one K m q hq1] at hdom; simp at hdom; omega
            · by_cases hqK : q.val ≤ K
              · rw [M_rows_mid K m q (by omega) hqK] at hdom; simp at hdom
                have hp_lt_q : p.val - 1 < q.val - 1 := by omega
                have h2 : (p.val - 1) * (m - 1) < (q.val - 1) * (m - 1) :=
                  Nat.mul_lt_mul_of_pos_right hp_lt_q (by omega)
                have eq_p := mid_s3_eq (K := K) (m := m) (t := p.val - 1) (by omega) h1m
                have eq_q := mid_s3_eq (K := K) (m := m) (t := q.val - 1) (by omega) h1m
                omega
              · rw [M_rows_last K m q (by omega) hK] at hdom; simp at hdom
                have eq_p := mid_s3_eq (K := K) (m := m) (t := p.val - 1) (by omega) h1m
                have hle : (p.val - 1) * (m - 1) ≤ (K - 1) * (m - 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                have hbot_eq : K * m + 1 = K + (K - 1) * (m - 1) + m := by
                  zify [h1K, h1m]; ring
                omega
        · rw [M_rows_last K m p (by omega) hK] at hdom
          by_cases hq0 : q.val = 0
          · rw [M_rows_zero K m q hq0] at hdom; simp at hdom; omega
          · by_cases hq1 : q.val = 1
            · rw [M_rows_one K m q hq1] at hdom; simp at hdom; omega
            · by_cases hqK : q.val ≤ K
              · rw [M_rows_mid K m q (by omega) hqK] at hdom; simp at hdom; omega
              · omega
  intro p q hpq
  exact ⟨not_dom p q hpq, not_dom q p hpq.symm⟩

lemma M_rows_injective {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    Function.Injective (M_rows K m) := by
  intro p q h
  by_contra hpq
  have hinc := M_rows_antichain hK hm p q hpq
  exact hinc.1 (by rw [h]; exact dom_refl _)

/-- `(nVec K m, M_rows K m)` satisfies all four Carreras–Freixas conditions `CF96Valid`. -/
theorem M_rows_cf96_valid {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    CF96Valid (nVec K m) (M_rows K m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; match i with | 0 => simp [nVec]; omega | 1 => simp [nVec]; omega | 2 => simp [nVec, n3]
  · intro p i; exact M_rows_inBox hK hm p i
  · exact M_rows_antichain hK hm
  · intro k hk
    match k with
    | 0 =>
      refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · rw [M_rows_one K m _ rfl]; simp; omega
      · rw [M_rows_one K m _ rfl]; simp [nVec]; omega
    | 1 =>
      refine ⟨⟨K + 1, by omega⟩, ?_, ?_⟩
      · rw [M_rows_last K m _ rfl hK]; simp; omega
      · rw [M_rows_last K m _ rfl hK]; simp [nVec, n3]
    | k + 2 => omega

/-! ## Section 4: Vectorial `m`-Invariant Trade Robustness Proof (Core Arithmetic Theorem) -/

/-- Core theorem: for every `K ≥ 2`, `m ≥ 3`, and `1 ≤ k ≤ m`, there exist NO `k` rows
`x_i = M_rows K m (px i)` and `k` losing vectors `y_i ∈ Λ(n̄) \ W` satisfying
`∑ x_i ≤ ∑ y_i` componentwise. -/
theorem vectorial_m_itr {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (px : Fin k → Fin (K + 2)) (y : Fin k → (Fin 3 → ℕ))
    (hy_box : ∀ i, InBox K m (y i))
    (hy_lose : ∀ i, ¬ VecWin K m (y i))
    (hle : ∀ c : Fin 3, ∑ i : Fin k, M_rows K m (px i) c ≤ ∑ i : Fin k, y i c) :
    False := by
  -- Step 1: Compare sums of `hFun m`.
  have hsum_x : k * QVal K m ≤ ∑ i : Fin k, hFun m (M_rows K m (px i)) := by
    calc k * QVal K m = ∑ _i : Fin k, QVal K m := by simp
      _ ≤ ∑ i : Fin k, hFun m (M_rows K m (px i)) :=
        Finset.sum_le_sum (fun i _ => hFun_M_rows_ge hK (px i))
  have hsum_y : ∑ i : Fin k, hFun m (y i) ≤ k * QVal K m := by
    calc ∑ i : Fin k, hFun m (y i) ≤ ∑ _i : Fin k, QVal K m :=
          Finset.sum_le_sum (fun i _ => (losing_vec_hFun_le hK hm (hy_box i) (hy_lose i)).1)
      _ = k * QVal K m := by simp
  have hsum_xy : ∑ i : Fin k, hFun m (M_rows K m (px i)) ≤ ∑ i : Fin k, hFun m (y i) := by
    unfold hFun
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have c0 := Nat.mul_le_mul_left m (hle 0)
    have c1 := hle 1
    have c2 := hle 2
    omega
  have hsum_eq_x : ∑ i : Fin k, hFun m (M_rows K m (px i)) = k * QVal K m := by omega
  have hsum_eq_y : ∑ i : Fin k, hFun m (y i) = k * QVal K m := by omega
  -- Hence every coordinate sum is an EXACT equality!
  have heq_coord : ∀ c : Fin 3, ∑ i : Fin k, M_rows K m (px i) c = ∑ i : Fin k, y i c := by
    have hxy_eq : ∑ i : Fin k, hFun m (M_rows K m (px i)) = ∑ i : Fin k, hFun m (y i) := by omega
    unfold hFun at hxy_eq
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hxy_eq
    have c0 := hle 0
    have c0m := Nat.mul_le_mul_left m c0
    have c1 := hle 1
    have c2 := hle 2
    intro c
    match c with
    | 0 =>
      by_contra hne
      have hlt : ∑ i : Fin k, M_rows K m (px i) 0 < ∑ i : Fin k, y i 0 := lt_of_le_of_ne c0 hne
      have : m * ∑ i : Fin k, M_rows K m (px i) 0 < m * ∑ i : Fin k, y i 0 :=
        Nat.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    | 1 => omega
    | 2 => omega
  -- Step 2: Every individual term achieves `hFun m = QVal K m`.
  have hx_eq : ∀ i : Fin k, hFun m (M_rows K m (px i)) = QVal K m := by
    intro i
    by_contra hne
    have hgt : QVal K m < hFun m (M_rows K m (px i)) :=
      lt_of_le_of_ne (hFun_M_rows_ge hK (px i)) (Ne.symm hne)
    have hlt : ∑ _j : Fin k, QVal K m < ∑ j : Fin k, hFun m (M_rows K m (px j)) :=
      Finset.sum_lt_sum (fun j _ => hFun_M_rows_ge hK (px j)) ⟨i, Finset.mem_univ i, hgt⟩
    simp at hlt
    omega
  have hy_eq : ∀ i : Fin k, hFun m (y i) = QVal K m := by
    intro i
    by_contra hne
    have hlt1 : hFun m (y i) < QVal K m :=
      lt_of_le_of_ne (losing_vec_hFun_le hK hm (hy_box i) (hy_lose i)).1 hne
    have hlt : ∑ j : Fin k, hFun m (y j) < ∑ _j : Fin k, QVal K m :=
      Finset.sum_lt_sum (fun j _ => (losing_vec_hFun_le hK hm (hy_box j) (hy_lose j)).1)
        ⟨i, Finset.mem_univ i, hlt1⟩
    simp at hlt
    omega
  -- Therefore no `px i` has index `1`, and every `y i` is either `l₁` or `l_bot`.
  have hx_ne1 : ∀ i : Fin k, (px i).val ≠ 1 := by
    intro i h1
    have := (hFun_M_rows (m := m) hK (px i)).1 h1
    have := hx_eq i
    omega
  have hy_dich : ∀ i : Fin k,
      (y i 0 = K ∧ y i 1 = 0 ∧ y i 2 = 1) ∨ (y i 0 = 0 ∧ y i 1 = m - 1 ∧ y i 2 = n3 K m) :=
    fun i => (losing_vec_hFun_le hK hm (hy_box i) (hy_lose i)).2 (hy_eq i)
  -- Step 3: Define the exact multiplicity counts.
  let S_a1 := Finset.univ.filter (fun i : Fin k => (px i).val = 0)
  let S_au := Finset.univ.filter (fun i : Fin k => 2 ≤ (px i).val ∧ (px i).val ≤ K)
  let S_abot := Finset.univ.filter (fun i : Fin k => (px i).val = K + 1)
  let S_b1 := Finset.univ.filter (fun i : Fin k => y i 0 = K)
  let S_b2 := Finset.univ.filter (fun i : Fin k => y i 0 = 0)
  set a1 := S_a1.card
  set au := S_au.card
  set abot := S_abot.card
  set b1 := S_b1.card
  set b2 := S_b2.card
  -- Partition of `Fin k` on the LHS:
  have hpart_x : a1 + au + abot = k := by
    have hd1 : Disjoint S_a1 S_au := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hd2 : Disjoint (S_a1 ∪ S_au) S_abot := by
      rw [Finset.disjoint_left]; intro i hi hbot
      simp only [S_a1, S_au, S_abot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi hbot
      omega
    have hunion : S_a1 ∪ S_au ∪ S_abot = Finset.univ := by
      ext i
      simp only [S_a1, S_au, S_abot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have hne1 := hx_ne1 i
      have hlt := (px i).isLt
      omega
    calc a1 + au + abot
        = (S_a1 ∪ S_au).card + S_abot.card := by rw [Finset.card_union_of_disjoint hd1]
      _ = (S_a1 ∪ S_au ∪ S_abot).card := by rw [Finset.card_union_of_disjoint hd2]
      _ = k := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  -- Partition of `Fin k` on the RHS:
  have hpart_y : b1 + b2 = k := by
    have hd : Disjoint S_b1 S_b2 := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : S_b1 ∪ S_b2 = Finset.univ := by
      ext i
      simp only [S_b1, S_b2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases hy_dich i with ⟨h1, _, _⟩ | ⟨h2, _, _⟩
      · left; exact h1
      · right; exact h2
    calc b1 + b2 = (S_b1 ∪ S_b2).card := by rw [Finset.card_union_of_disjoint hd]
      _ = k := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  -- Compute Coord 1 sum on RHS: `K * b1`
  have hrhs0 : ∑ i : Fin k, y i 0 = K * b1 := by
    have hsplit : ∑ i : Fin k, y i 0 = (∑ i ∈ S_b1, y i 0) + (∑ i ∈ S_b2, y i 0) := by
      have hd : Disjoint S_b1 S_b2 := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hunion : S_b1 ∪ S_b2 = Finset.univ := by
        ext i; simp only [S_b1, S_b2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases hy_dich i with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ <;> tauto
      rw [← Finset.sum_union hd, hunion]
    rw [hsplit]
    have s1 : ∑ i ∈ S_b1, y i 0 = K * b1 := by
      calc ∑ i ∈ S_b1, y i 0 = ∑ _i ∈ S_b1, K := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = b1 * K := by simp [b1]
        _ = K * b1 := Nat.mul_comm _ _
    have s2 : ∑ i ∈ S_b2, y i 0 = 0 :=
      Finset.sum_eq_zero (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [s1, s2, add_zero]
  -- Compute Coord 2 sum on RHS: `(m - 1) * b2`
  have hrhs1 : ∑ i : Fin k, y i 1 = (m - 1) * b2 := by
    have hsplit : ∑ i : Fin k, y i 1 = (∑ i ∈ S_b1, y i 1) + (∑ i ∈ S_b2, y i 1) := by
      have hd : Disjoint S_b1 S_b2 := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hunion : S_b1 ∪ S_b2 = Finset.univ := by
        ext i; simp only [S_b1, S_b2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases hy_dich i with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ <;> tauto
      rw [← Finset.sum_union hd, hunion]
    rw [hsplit]
    have s1 : ∑ i ∈ S_b1, y i 1 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h0 := (Finset.mem_filter.mp hi).2
      rcases hy_dich i with ⟨_, h1, _⟩ | ⟨h2, _, _⟩
      · exact h1
      · omega
    have s2 : ∑ i ∈ S_b2, y i 1 = (m - 1) * b2 := by
      calc ∑ i ∈ S_b2, y i 1 = ∑ _i ∈ S_b2, (m - 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have h0 := (Finset.mem_filter.mp hi).2
            rcases hy_dich i with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
            · omega
            · exact h2
        _ = b2 * (m - 1) := by simp [b2]
        _ = (m - 1) * b2 := Nat.mul_comm _ _
    rw [s1, s2, zero_add]
  -- Helper partition sum on LHS
  have hlhs_split : ∀ (f : Fin k → ℕ),
      ∑ i : Fin k, f i = (∑ i ∈ S_a1, f i) + (∑ i ∈ S_au, f i) + (∑ i ∈ S_abot, f i) := by
    intro f
    have hd1 : Disjoint S_a1 S_au := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hd2 : Disjoint (S_a1 ∪ S_au) S_abot := by
      rw [Finset.disjoint_left]; intro i hi hbot
      simp only [S_a1, S_au, S_abot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi hbot
      omega
    have hunion : S_a1 ∪ S_au ∪ S_abot = Finset.univ := by
      ext i
      simp only [S_a1, S_au, S_abot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have hne1 := hx_ne1 i
      have hlt := (px i).isLt
      omega
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, hunion]
  -- Compute Coord 2 sum on LHS: `a1 + m * abot`
  have hlhs1 : ∑ i : Fin k, M_rows K m (px i) 1 = a1 + m * abot := by
    rw [hlhs_split]
    have s1 : ∑ i ∈ S_a1, M_rows K m (px i) 1 = a1 := by
      calc ∑ i ∈ S_a1, M_rows K m (px i) 1 = ∑ _i ∈ S_a1, 1 := by
            apply Finset.sum_congr rfl; intro i hi
            rw [M_rows_zero K m (px i) (Finset.mem_filter.mp hi).2]; simp
        _ = a1 := by simp [a1]
    have s2 : ∑ i ∈ S_au, M_rows K m (px i) 1 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hle⟩
      rw [M_rows_mid K m (px i) hge hle]; simp
    have s3 : ∑ i ∈ S_abot, M_rows K m (px i) 1 = m * abot := by
      calc ∑ i ∈ S_abot, M_rows K m (px i) 1 = ∑ _i ∈ S_abot, m := by
            apply Finset.sum_congr rfl; intro i hi
            rw [M_rows_last K m (px i) (Finset.mem_filter.mp hi).2 hK]; simp
        _ = abot * m := by simp [abot]
        _ = m * abot := Nat.mul_comm _ _
    rw [s1, s2, s3, add_zero]
  -- Compute Coord 1 sum on LHS: `K * a1 + ∑_{i ∈ S_au} (K - ((px i).val - 1))`
  have hlhs0 : ∑ i : Fin k, M_rows K m (px i) 0 =
      K * a1 + ∑ i ∈ S_au, (K - ((px i).val - 1)) := by
    rw [hlhs_split]
    have s1 : ∑ i ∈ S_a1, M_rows K m (px i) 0 = K * a1 := by
      calc ∑ i ∈ S_a1, M_rows K m (px i) 0 = ∑ _i ∈ S_a1, K := by
            apply Finset.sum_congr rfl; intro i hi
            rw [M_rows_zero K m (px i) (Finset.mem_filter.mp hi).2]; simp
        _ = a1 * K := by simp [a1]
        _ = K * a1 := Nat.mul_comm _ _
    have s2 : ∑ i ∈ S_au, M_rows K m (px i) 0 = ∑ i ∈ S_au, (K - ((px i).val - 1)) := by
      apply Finset.sum_congr rfl; intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hle⟩
      rw [M_rows_mid K m (px i) hge hle]; simp
    have s3 : ∑ i ∈ S_abot, M_rows K m (px i) 0 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      rw [M_rows_last K m (px i) (Finset.mem_filter.mp hi).2 hK]; simp
    rw [s1, s2, s3, add_zero]
  -- Key two equations from Coord 1 and Coord 2:
  have hEq1 : K * a1 + ∑ i ∈ S_au, (K - ((px i).val - 1)) = K * b1 := by
    rw [← hlhs0, ← hrhs0]; exact heq_coord 0
  have hEq2 : a1 + m * abot = (m - 1) * b2 := by
    rw [← hlhs1, ← hrhs1]; exact heq_coord 1
  -- Step 4: Deduce `b2 ≥ 1`
  have hb2_pos : 1 ≤ b2 := by
    by_contra hb2_zero
    have hb2_0 : b2 = 0 := by omega
    have hEq2' : a1 + m * abot = 0 := by rw [hb2_0] at hEq2; simpa using hEq2
    have ha1_0 : a1 = 0 := by omega
    have habot_0 : abot = 0 := by
      have hmab : m * abot = 0 := by omega
      rcases Nat.mul_eq_zero.mp hmab with h | h <;> omega
    have hb1_k : b1 = k := by omega
    have hau_k : au = k := by omega
    have hsum_le : ∑ i ∈ S_au, (K - ((px i).val - 1)) ≤ (K - 1) * au := by
      calc ∑ i ∈ S_au, (K - ((px i).val - 1))
          ≤ ∑ _i ∈ S_au, (K - 1) := by
            apply Finset.sum_le_sum; intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hle⟩; omega
        _ = au * (K - 1) := by simp [au]
        _ = (K - 1) * au := Nat.mul_comm _ _
    rw [ha1_0, hb1_k] at hEq1
    rw [hau_k] at hsum_le
    simp at hEq1
    have : (K - 1) * k < K * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  -- Step 5: Deduce `abot < b2`, hence `a1 + abot = (m - 1) * (b2 - abot) ≥ m - 1`
  have habot_lt : abot < b2 := by
    by_contra hge
    have h1 : m * b2 ≤ m * abot := Nat.mul_le_mul_left m (by omega)
    have h2 : (m - 1) * b2 < m * b2 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have ha1_abot_ge : m - 1 ≤ a1 + abot := by
    have hdiff : 1 ≤ b2 - abot := by omega
    have hid : a1 + abot = (m - 1) * (b2 - abot) := by
      zify [le_of_lt habot_lt, (by omega : 1 ≤ m)] at hEq2 ⊢
      linarith
    have : (m - 1) * 1 ≤ (m - 1) * (b2 - abot) := Nat.mul_le_mul_left (m - 1) hdiff
    omega
  -- Step 6: Deduce `au ≥ 2` (neither `au = 0` nor `au = 1` is possible!)
  have hau_ge2 : 2 ≤ au := by
    by_contra hlt2
    by_cases hau0 : au = 0
    · have hSempty : S_au = ∅ := Finset.card_eq_zero.mp hau0
      rw [hSempty, Finset.sum_empty, add_zero] at hEq1
      have ha1_b1 : a1 = b1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) hEq1
      omega
    · have hau1 : au = 1 := by omega
      rcases Finset.card_eq_one.mp hau1 with ⟨i0, hi0⟩
      have hi0_mem : i0 ∈ S_au := by rw [hi0]; exact Finset.mem_singleton_self i0
      rcases (Finset.mem_filter.mp hi0_mem).2 with ⟨hge, hle⟩
      rw [hi0, Finset.sum_singleton] at hEq1
      set d := K - ((px i0).val - 1)
      have hd_pos : 1 ≤ d := by omega
      have hd_lt : d < K := by omega
      have hmod : (K * a1 + d) % K = (K * b1) % K := congrArg (· % K) hEq1
      rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hd_lt] at hmod
      omega
  -- Step 7: Final contradiction: `k = a1 + au + abot ≥ (m - 1) + 2 = m + 1 > m ≥ k`!
  omega

/-! ## Section 5: Concrete Coalition-Level Construction of `G(K, m)` -/

/-- Player set `N = Fin K ⊕ Fin m ⊕ Fin ((K - 1) * m + 2)`. -/
abbrev Player (K m : ℕ) : Type := Fin K ⊕ Fin m ⊕ Fin (n3 K m)

/-- Equivalence class index (`0`, `1`, or `2`) of a player. -/
def playerClass {K m : ℕ} : Player K m → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

@[simp] lemma playerClass_inl {K m : ℕ} (a : Fin K) :
    playerClass (K := K) (m := m) (Sum.inl a) = 0 := rfl

@[simp] lemma playerClass_inr_inl {K m : ℕ} (b : Fin m) :
    playerClass (K := K) (m := m) (Sum.inr (Sum.inl b)) = 1 := rfl

@[simp] lemma playerClass_inr_inr {K m : ℕ} (d : Fin (n3 K m)) :
    playerClass (K := K) (m := m) (Sum.inr (Sum.inr d)) = 2 := rfl

/-- Coalitional type vector `ctype S : Fin 3 → ℕ` counting players of `S` in each class. -/
def ctype {K m : ℕ} (S : Finset (Player K m)) : Fin 3 → ℕ :=
  fun c => (S.filter (fun x => playerClass x = c)).card

lemma ctype_inBox {K m : ℕ} (S : Finset (Player K m)) : InBox K m (ctype S) := by
  intro c
  unfold ctype nVec
  match c with
  | 0 =>
    have hsub : S.filter (fun x => playerClass x = 0) ⊆ Finset.univ.image Sum.inl := by
      intro x hx
      rcases x with a | (b | d)
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      · have h := (Finset.mem_filter.mp hx).2; simp [playerClass] at h
      · have h := (Finset.mem_filter.mp hx).2; simp [playerClass] at h
    calc (S.filter (fun x => playerClass x = 0)).card
        ≤ (Finset.univ.image (Sum.inl : Fin K → Player K m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
      _ = K := by simp
  | 1 =>
    have hsub : S.filter (fun x => playerClass x = 1) ⊆
        Finset.univ.image (fun b : Fin m => (Sum.inr (Sum.inl b) : Player K m)) := by
      intro x hx
      rcases x with a | (b | d)
      · have h := (Finset.mem_filter.mp hx).2; simp [playerClass] at h
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      · have h := (Finset.mem_filter.mp hx).2; simp [playerClass] at h
    calc (S.filter (fun x => playerClass x = 1)).card
        ≤ (Finset.univ.image (fun b : Fin m => (Sum.inr (Sum.inl b) : Player K m))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  | 2 =>
    have hsub : S.filter (fun x => playerClass x = 2) ⊆
        Finset.univ.image (fun d : Fin (n3 K m) => (Sum.inr (Sum.inr d) : Player K m)) := by
      intro x hx
      rcases x with a | (b | d)
      · have h := (Finset.mem_filter.mp hx).2; simp [playerClass] at h
      · have h := (Finset.mem_filter.mp hx).2; simp [playerClass] at h
      · exact Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩
    calc (S.filter (fun x => playerClass x = 2)).card
        ≤ (Finset.univ.image (fun d : Fin (n3 K m) => (Sum.inr (Sum.inr d) : Player K m))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (n3 K m))).card := Finset.card_image_le
      _ = n3 K m := by simp

lemma ctype_mono {K m : ℕ} {S T : Finset (Player K m)} (hST : S ⊆ T) (c : Fin 3) :
    ctype S c ≤ ctype T c :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

lemma ctype_empty {K m : ℕ} (c : Fin 3) : ctype (∅ : Finset (Player K m)) c = 0 := by
  simp [ctype]

lemma ctype_univ {K m : ℕ} (c : Fin 3) :
    ctype (Finset.univ : Finset (Player K m)) c = nVec K m c := by
  unfold ctype nVec
  match c with
  | 0 =>
    have heq : (Finset.univ : Finset (Player K m)).filter (fun x => playerClass x = 0) =
        Finset.univ.image Sum.inl := by
      ext x; rcases x with a | (b | d) <;> simp
    rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]; simp
  | 1 =>
    have heq : (Finset.univ : Finset (Player K m)).filter (fun x => playerClass x = 1) =
        Finset.univ.image (fun b : Fin m => (Sum.inr (Sum.inl b) : Player K m)) := by
      ext x; rcases x with a | (b | d) <;> simp
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]; simp
  | 2 =>
    have heq : (Finset.univ : Finset (Player K m)).filter (fun x => playerClass x = 2) =
        Finset.univ.image (fun d : Fin (n3 K m) => (Sum.inr (Sum.inr d) : Player K m)) := by
      ext x; rcases x with a | (b | d) <;> simp
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))]; simp

lemma ctype_insert {K m : ℕ} {S : Finset (Player K m)} {a : Player K m} (ha : a ∉ S) (c : Fin 3) :
    ctype (insert a S) c = ctype S c + if playerClass a = c then 1 else 0 := by
  unfold ctype
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [ha]
  · simp

lemma ctype_erase {K m : ℕ} {S : Finset (Player K m)} {a : Player K m} (ha : a ∈ S) (c : Fin 3) :
    ctype (S.erase a) c + (if playerClass a = c then 1 else 0) = ctype S c := by
  have h1 := ctype_insert (S := S.erase a) (a := a) (Finset.notMem_erase a S) c
  rw [Finset.insert_erase ha] at h1
  exact h1.symm

/-- Existence of a player of class `c` outside `S` whenever `ctype S c < nVec K m c`. -/
lemma exists_notMem_of_ctype_lt {K m : ℕ} {S : Finset (Player K m)} {c : Fin 3}
    (hlt : ctype S c < nVec K m c) :
    ∃ b : Player K m, b ∉ S ∧ playerClass b = c := by
  by_contra hall
  push_neg at hall
  have hsub : (Finset.univ : Finset (Player K m)).filter (fun x => playerClass x = c) ⊆
      S.filter (fun x => playerClass x = c) := by
    intro x hx
    have hxc := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨?_, hxc⟩
    by_contra hxS
    exact hall x hxS hxc
  have hle : ctype (Finset.univ : Finset (Player K m)) c ≤ ctype S c :=
    Finset.card_le_card hsub
  rw [ctype_univ] at hle
  omega

/-- Existence of a player of class `c` in `S` whenever `0 < ctype S c`. -/
lemma exists_mem_of_ctype_pos {K m : ℕ} {S : Finset (Player K m)} {c : Fin 3}
    (hpos : 0 < ctype S c) :
    ∃ a : Player K m, a ∈ S ∧ playerClass a = c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

/-- The concrete simple game `G(K, m)` on `Player K m`. -/
def game (K m : ℕ) (hK : 2 ≤ K) (hm : 3 ≤ m) : SimpleGame (Player K m) where
  W S := VecWin K m (ctype S)
  mono := by
    intro S T hST ⟨p, hp⟩
    refine ⟨p, dom_trans ?_ hp⟩
    rw [dom3_iff]
    have h0 := ctype_mono hST 0
    have h1 := ctype_mono hST 1
    have h2 := ctype_mono hST 2
    omega
  empty_losing := by
    rintro ⟨p, hp⟩
    have h1 := hFun_mono_of_dom (m := m) (by omega) hp
    have h2 := hFun_M_rows_ge (m := m) hK p
    have h0 : hFun m (ctype (∅ : Finset (Player K m))) = 0 := by
      simp [hFun, ctype_empty]
    unfold QVal at h2
    omega
  univ_winning := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [M_rows_zero K m _ rfl, dom3_iff]
    have h0 := ctype_univ (K := K) (m := m) 0
    have h1 := ctype_univ (K := K) (m := m) 1
    have h2 := ctype_univ (K := K) (m := m) 2
    simp [nVec, n3] at h0 h1 h2 ⊢
    omega

/-- Monotonicity of desirability with respect to `playerClass`: smaller class index is more desirable. -/
lemma game_moreDesirable_of_class_le {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m)
    {a b : Player K m} (h : playerClass a ≤ playerClass b) :
    (game K m hK hm).MoreDesirable a b := by
  intro S ha hb ⟨p, hp⟩
  refine ⟨p, dom_trans ?_ hp⟩
  rw [dom3_iff]
  have ha0 := ctype_insert ha 0
  have ha1 := ctype_insert ha 1
  have ha2 := ctype_insert ha 2
  have hb0 := ctype_insert hb 0
  have hb1 := ctype_insert hb 1
  have hb2 := ctype_insert hb 2
  generalize hca : playerClass a = ca at h ha0 ha1 ha2
  generalize hcb : playerClass b = cb at h hb0 hb1 hb2
  fin_cases ca <;> fin_cases cb <;> simp_all <;> omega

/-- `G(K, m)` is a complete simple game. -/
theorem game_isComplete {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    (game K m hK hm).IsComplete := by
  intro a b
  rcases le_total (playerClass a) (playerClass b) with h | h
  · left; exact game_moreDesirable_of_class_le hK hm h
  · right; exact game_moreDesirable_of_class_le hK hm h

/-- Every Class-1 player is strictly more desirable than every Class-2 player. -/
theorem game_class1_strictly_more_desirable {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m)
    (a : Fin K) (b : Fin m) :
    (game K m hK hm).StrictlyMoreDesirable (Sum.inl a) (Sum.inr (Sum.inl b)) := by
  refine ⟨game_moreDesirable_of_class_le hK hm (by simp [playerClass]), ?_⟩
  intro hrev
  let A : Finset (Player K m) := (Finset.univ.erase a).image Sum.inl
  let C : Finset (Player K m) :=
    (Finset.univ.filter (fun x : Fin (n3 K m) => x.val < 2)).image (fun d => Sum.inr (Sum.inr d))
  let S : Finset (Player K m) := A ∪ C
  have haS : Sum.inl a ∉ S := by simp [S, A, C]
  have hbS : Sum.inr (Sum.inl b) ∉ S := by simp [S, A, C]
  have hS0 : ctype S 0 = K - 1 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 0) = A := by
      ext x; rcases x with u | (v | w) <;> simp [S, A, C, playerClass]
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  have hS1 : ctype S 1 = 0 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 1) = ∅ := by
      ext x; rcases x with u | (v | w) <;> simp [S, A, C, playerClass]
    rw [hfilt]; simp
  have hS2 : ctype S 2 = 2 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 2) = C := by
      ext x; rcases x with u | (v | w) <;> simp [S, A, C, playerClass]
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))]
    have hn3 : 2 ≤ n3 K m := by unfold n3; omega
    have hbij : (Finset.univ.filter (fun x : Fin (n3 K m) => x.val < 2)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext x; simp [Fin.ext_iff]; omega
    rw [hbij, Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]
  have hwin : (game K m hK hm).W (insert (Sum.inl a) S) := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    rw [M_rows_one K m _ rfl, dom3_iff]
    have c0 := ctype_insert haS 0
    have c1 := ctype_insert haS 1
    have c2 := ctype_insert haS 2
    simp [playerClass, hS0, hS1, hS2] at c0 c1 c2
    simp [c0, c1, c2]; omega
  have hwin' := hrev S hbS haS hwin
  rcases hwin' with ⟨p, hp⟩
  have hle := hFun_mono_of_dom (m := m) (by omega) hp
  have hge := hFun_M_rows_ge (m := m) hK p
  have c0 := ctype_insert hbS 0
  have c1 := ctype_insert hbS 1
  have c2 := ctype_insert hbS 2
  simp [playerClass, hS0, hS1, hS2] at c0 c1 c2
  have hval : hFun m (ctype (insert (Sum.inr (Sum.inl b)) S)) = (K - 1) * m + 3 := by
    unfold hFun; rw [c0, c1, c2]; ring
  rw [hval] at hle
  unfold QVal at hge
  have h1 : 1 ≤ K := by omega
  have hmul : (K - 1) * m + m = K * m := by zify [h1]; ring
  omega

/-- Every Class-2 player is strictly more desirable than every Class-3 player. -/
theorem game_class2_strictly_more_desirable {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m)
    (b : Fin m) (d : Fin (n3 K m)) :
    (game K m hK hm).StrictlyMoreDesirable (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr d)) := by
  refine ⟨game_moreDesirable_of_class_le hK hm (by simp [playerClass]), ?_⟩
  intro hrev
  let S : Finset (Player K m) := Finset.univ.image Sum.inl
  have hbS : Sum.inr (Sum.inl b) ∉ S := by simp [S]
  have hdS : Sum.inr (Sum.inr d) ∉ S := by simp [S]
  have hS0 : ctype S 0 = K := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 0) = S := by
      ext x; rcases x with u | (v | w) <;> simp [S]
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective]; simp
  have hS1 : ctype S 1 = 0 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 1) = ∅ := by
      ext x; rcases x with u | (v | w) <;> simp [S]
    rw [hfilt]; simp
  have hS2 : ctype S 2 = 0 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 2) = ∅ := by
      ext x; rcases x with u | (v | w) <;> simp [S]
    rw [hfilt]; simp
  have hwin : (game K m hK hm).W (insert (Sum.inr (Sum.inl b)) S) := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [M_rows_zero K m _ rfl, dom3_iff]
    have c0 := ctype_insert hbS 0
    have c1 := ctype_insert hbS 1
    have c2 := ctype_insert hbS 2
    simp [playerClass, hS0, hS1, hS2] at c0 c1 c2
    simp [c0, c1, c2]
  have hwin' := hrev S hdS hbS hwin
  have hctype_eq : ctype (insert (Sum.inr (Sum.inr d)) S) = ![K, 0, 1] := by
    ext c
    have hc := ctype_insert hdS c
    match c with
    | 0 => simp [playerClass, hS0] at hc ⊢; exact hc
    | 1 => simp [playerClass, hS1] at hc ⊢; exact hc
    | 2 => simp [playerClass, hS2] at hc ⊢; exact hc
  exact l1_losing hK hm (hctype_eq ▸ hwin')

/-- Every Class-1 player is strictly more desirable than every Class-3 player. -/
lemma game_class1_not_le_class3 {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m)
    (a1 : Fin K) (a3 : Fin (n3 K m)) :
    ¬ (game K m hK hm).MoreDesirable (Sum.inr (Sum.inr a3)) (Sum.inl a1) := by
  intro hab
  let A : Finset (Player K m) := (Finset.univ.erase a1).image Sum.inl
  have hn3 : 3 ≤ n3 K m := by
    unfold n3
    have h1 : 1 ≤ K - 1 := by omega
    have hmul : 1 * 3 ≤ (K - 1) * m := Nat.mul_le_mul h1 hm
    omega
  let C3 : Finset (Fin (n3 K m)) := Finset.univ.erase a3
  have hC3 : 2 ≤ C3.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a3), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨C2, hC2sub, hC2card⟩ := Finset.exists_subset_card_eq hC3
  let S : Finset (Player K m) := A ∪ C2.image (fun d => Sum.inr (Sum.inr d))
  have ha1S : Sum.inl a1 ∉ S := by simp [S, A]
  have ha3S : Sum.inr (Sum.inr a3) ∉ S := by
    simp only [S, A, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨(fun _ _ h => by cases h), fun d hd h => ?_⟩
    have hda : d = a3 := Sum.inr.inj (Sum.inr.inj h)
    subst hda
    exact (Finset.mem_erase.mp (hC2sub hd)).1 rfl
  have hS0 : ctype S 0 = K - 1 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 0) = A := by
      ext x; rcases x with u | (v | w) <;> simp [S, A]
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ a1)]; simp
  have hS1 : ctype S 1 = 0 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 1) = ∅ := by
      ext x; rcases x with u | (v | w) <;> simp [S, A]
    rw [hfilt]; simp
  have hS2 : ctype S 2 = 2 := by
    unfold ctype
    have hfilt : S.filter (fun x => playerClass x = 2) = C2.image (fun d => Sum.inr (Sum.inr d)) := by
      ext x; rcases x with u | (v | w) <;> simp [S, A]
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)), hC2card]
  have hwin : (game K m hK hm).W (insert (Sum.inl a1) S) := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    rw [M_rows_one K m _ rfl, dom3_iff]
    have c0 := ctype_insert ha1S 0
    have c1 := ctype_insert ha1S 1
    have c2 := ctype_insert ha1S 2
    simp [playerClass, hS0, hS1, hS2] at c0 c1 c2
    simp [c0, c1, c2]; omega
  have hwin' := hab S ha3S ha1S hwin
  rcases hwin' with ⟨p, hp⟩
  have hle := hFun_mono_of_dom (m := m) (by omega) hp
  have hge := hFun_M_rows_ge (m := m) hK p
  have c0 := ctype_insert ha3S 0
  have c1 := ctype_insert ha3S 1
  have c2 := ctype_insert ha3S 2
  simp [playerClass, hS0, hS1, hS2] at c0 c1 c2
  have hval : hFun m (ctype (insert (Sum.inr (Sum.inr a3)) S)) = (K - 1) * m + 3 := by
    unfold hFun; rw [c0, c1, c2]; ring
  rw [hval] at hle
  unfold QVal at hge
  have h1 : 1 ≤ K := by omega
  have hmul : (K - 1) * m + m = K * m := by zify [h1]; ring
  omega

/-- Exact desirability equivalence characterization: `a ~_D b ↔ playerClass a = playerClass b`. -/
theorem game_equiv_iff {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) (a b : Player K m) :
    (game K m hK hm).Equiv a b ↔ playerClass a = playerClass b := by
  constructor
  · intro ⟨hab, hba⟩
    rcases a with a1 | (a2 | a3) <;> rcases b with b1 | (b2 | b3) <;> simp [playerClass]
    · exact (game_class1_strictly_more_desirable hK hm a1 b2).2 hba
    · exact game_class1_not_le_class3 hK hm a1 b3 hba
    · exact (game_class1_strictly_more_desirable hK hm b1 a2).2 hab
    · exact (game_class2_strictly_more_desirable hK hm a2 b3).2 hba
    · exact game_class1_not_le_class3 hK hm b1 a3 hab
    · exact (game_class2_strictly_more_desirable hK hm b2 a3).2 hab
  · intro heq
    exact ⟨game_moreDesirable_of_class_le hK hm (le_of_eq heq),
      game_moreDesirable_of_class_le hK hm (le_of_eq heq.symm)⟩

/-- Strict desirability characterization: `a ≻_D b ↔ playerClass a < playerClass b`. -/
lemma game_strictlyMoreDesirable_iff {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) (a b : Player K m) :
    (game K m hK hm).StrictlyMoreDesirable a b ↔ playerClass a < playerClass b := by
  constructor
  · intro ⟨_, hnba⟩
    by_contra hnot
    have hle : playerClass b ≤ playerClass a := not_lt.mp hnot
    exact hnba (game_moreDesirable_of_class_le hK hm hle)
  · intro hlt
    refine ⟨game_moreDesirable_of_class_le hK hm (le_of_lt hlt), ?_⟩
    intro hba
    have heq := (game_equiv_iff hK hm a b).mp
      ⟨game_moreDesirable_of_class_le hK hm (le_of_lt hlt), hba⟩
    exact (ne_of_lt hlt) heq

/-- Exact characterization of shift-minimal winning coalitions in `G(K, m)`:
a coalition `S` is shift-minimal winning iff `ctype S = M_rows K m p` for some `p : Fin (K + 2)`. -/
theorem game_shiftMinimal_iff {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) (S : Finset (Player K m)) :
    (game K m hK hm).IsShiftMinimalWinning S ↔ ∃ p : Fin (K + 2), ctype S = M_rows K m p := by
  constructor
  · rintro ⟨⟨p, hp⟩, hmin, hshift⟩
    refine ⟨p, ?_⟩
    by_contra hne
    have hab : Dom (ctype S) (M_rows K m p) := hp
    rw [dom3_iff] at hab
    rcases hab with ⟨hs1, hs2, hs3⟩
    have ha_box : InBox K m (ctype S) := ctype_inBox S
    have hb_box : InBox K m (M_rows K m p) := M_rows_inBox hK hm p
    by_cases hs3_gt : M_rows K m p 0 + M_rows K m p 1 + M_rows K m p 2 < ctype S 0 + ctype S 1 + ctype S 2
    · by_cases ha2 : 0 < ctype S 2
      · obtain ⟨x, hxS, hx2⟩ := exists_mem_of_ctype_pos ha2
        refine hmin x hxS ⟨p, ?_⟩
        rw [dom3_iff]
        have e0 := ctype_erase hxS 0
        have e1 := ctype_erase hxS 1
        have e2 := ctype_erase hxS 2
        simp [hx2] at e0 e1 e2
        omega
      · by_cases ha1 : 0 < ctype S 1
        · obtain ⟨x, hxS, hx1⟩ := exists_mem_of_ctype_pos ha1
          refine hmin x hxS ⟨p, ?_⟩
          rw [dom3_iff]
          have e0 := ctype_erase hxS 0
          have e1 := ctype_erase hxS 1
          have e2 := ctype_erase hxS 2
          simp [hx1] at e0 e1 e2
          omega
        · have ha0 : 0 < ctype S 0 := by omega
          obtain ⟨x, hxS, hx0⟩ := exists_mem_of_ctype_pos ha0
          refine hmin x hxS ⟨p, ?_⟩
          rw [dom3_iff]
          have e0 := ctype_erase hxS 0
          have e1 := ctype_erase hxS 1
          have e2 := ctype_erase hxS 2
          simp [hx0] at e0 e1 e2
          omega
    · have hs3_eq : ctype S 0 + ctype S 1 + ctype S 2 = M_rows K m p 0 + M_rows K m p 1 + M_rows K m p 2 := by omega
      have hs12_or : M_rows K m p 0 < ctype S 0 ∨ M_rows K m p 0 + M_rows K m p 1 < ctype S 0 + ctype S 1 := by
        by_contra hnot
        apply hne; ext i; match i with | 0 => omega | 1 => omega | 2 => omega
      rcases hs12_or with hs1_gt | hs2_gt
      · obtain ⟨x, hxS, hx0⟩ := exists_mem_of_ctype_pos (by omega : 0 < ctype S 0)
        by_cases ha1_lt : ctype S 1 < nVec K m 1
        · obtain ⟨y, hyS, hy1⟩ := exists_notMem_of_ctype_lt ha1_lt
          have hy_er : y ∉ S.erase x := fun h => hyS (Finset.mem_of_mem_erase h)
          have hstr : (game K m hK hm).StrictlyMoreDesirable x y :=
            (game_strictlyMoreDesirable_iff hK hm x y).mpr (by rw [hx0, hy1]; decide)
          refine hshift x hxS y hyS hstr ⟨p, ?_⟩
          rw [dom3_iff]
          have i0 := ctype_insert hy_er 0; have e0 := ctype_erase hxS 0
          have i1 := ctype_insert hy_er 1; have e1 := ctype_erase hxS 1
          have i2 := ctype_insert hy_er 2; have e2 := ctype_erase hxS 2
          simp [hx0, hy1] at i0 i1 i2 e0 e1 e2
          omega
        · have ha2_lt : ctype S 2 < nVec K m 2 := by
            have h1 := ha_box 1; have hb1 := hb_box 1; have hb2 := hb_box 2; omega
          obtain ⟨y, hyS, hy2⟩ := exists_notMem_of_ctype_lt ha2_lt
          have hy_er : y ∉ S.erase x := fun h => hyS (Finset.mem_of_mem_erase h)
          have hstr : (game K m hK hm).StrictlyMoreDesirable x y :=
            (game_strictlyMoreDesirable_iff hK hm x y).mpr (by rw [hx0, hy2]; decide)
          refine hshift x hxS y hyS hstr ⟨p, ?_⟩
          rw [dom3_iff]
          have i0 := ctype_insert hy_er 0; have e0 := ctype_erase hxS 0
          have i1 := ctype_insert hy_er 1; have e1 := ctype_erase hxS 1
          have i2 := ctype_insert hy_er 2; have e2 := ctype_erase hxS 2
          simp [hx0, hy2] at i0 i1 i2 e0 e1 e2
          have h1 := ha_box 1; have hb1 := hb_box 1
          omega
      · by_cases ha1_pos : 0 < ctype S 1
        · have ha2_lt : ctype S 2 < nVec K m 2 := by have hb2 := hb_box 2; omega
          obtain ⟨x, hxS, hx1⟩ := exists_mem_of_ctype_pos ha1_pos
          obtain ⟨y, hyS, hy2⟩ := exists_notMem_of_ctype_lt ha2_lt
          have hy_er : y ∉ S.erase x := fun h => hyS (Finset.mem_of_mem_erase h)
          have hstr : (game K m hK hm).StrictlyMoreDesirable x y :=
            (game_strictlyMoreDesirable_iff hK hm x y).mpr (by rw [hx1, hy2]; decide)
          refine hshift x hxS y hyS hstr ⟨p, ?_⟩
          rw [dom3_iff]
          have i0 := ctype_insert hy_er 0; have e0 := ctype_erase hxS 0
          have i1 := ctype_insert hy_er 1; have e1 := ctype_erase hxS 1
          have i2 := ctype_insert hy_er 2; have e2 := ctype_erase hxS 2
          simp [hx1, hy2] at i0 i1 i2 e0 e1 e2
          omega
        · have ha0_pos : 0 < ctype S 0 := by omega
          have ha2_lt : ctype S 2 < nVec K m 2 := by have hb2 := hb_box 2; omega
          obtain ⟨x, hxS, hx0⟩ := exists_mem_of_ctype_pos ha0_pos
          obtain ⟨y, hyS, hy2⟩ := exists_notMem_of_ctype_lt ha2_lt
          have hy_er : y ∉ S.erase x := fun h => hyS (Finset.mem_of_mem_erase h)
          have hstr : (game K m hK hm).StrictlyMoreDesirable x y :=
            (game_strictlyMoreDesirable_iff hK hm x y).mpr (by rw [hx0, hy2]; decide)
          refine hshift x hxS y hyS hstr ⟨p, ?_⟩
          rw [dom3_iff]
          have i0 := ctype_insert hy_er 0; have e0 := ctype_erase hxS 0
          have i1 := ctype_insert hy_er 1; have e1 := ctype_erase hxS 1
          have i2 := ctype_insert hy_er 2; have e2 := ctype_erase hxS 2
          simp [hx0, hy2] at i0 i1 i2 e0 e1 e2
          omega
  · rintro ⟨p, hSp⟩
    refine ⟨⟨p, by rw [hSp]; exact dom_refl _⟩, ?_, ?_⟩
    · -- Minimal winning
      intro a haS ⟨q, hq⟩
      have hle := hFun_mono_of_dom (m := m) (by omega) hq
      have hge := hFun_M_rows_ge (m := m) hK q
      have e0 := ctype_erase haS 0
      have e1 := ctype_erase haS 1
      have e2 := ctype_erase haS 2
      rw [hSp] at e0 e1 e2
      by_cases hp1 : p.val = 1
      · rw [M_rows_one K m p hp1] at e0 e1 e2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons] at e0 e1 e2
        generalize hca : playerClass a = ca at e0 e1 e2
        match ca with
        | 0 =>
          simp at e0 e1 e2
          have hc0 : ctype (S.erase a) 0 = K - 1 := by omega
          have hv : hFun m (ctype (S.erase a)) = m * (K - 1) + 2 := by
            unfold hFun; rw [hc0, e1, e2]
          rw [hv] at hle
          unfold QVal at hge
          have h1 : 1 ≤ K := by omega
          have : m * (K - 1) + m = K * m := by zify [h1]; ring
          omega
        | 1 => simp at e1
        | 2 =>
          simp at e0 e1 e2
          have hce : ctype (S.erase a) = ![K, 0, 1] := by
            ext c; match c with | 0 => simp; omega | 1 => simp; omega | 2 => simp; omega
          exact l1_losing hK hm ⟨q, hce ▸ hq⟩
      · have hpQ := (hFun_M_rows (m := m) hK p).2 hp1
        have hdrop : hFun m (ctype (S.erase a)) < hFun m (M_rows K m p) := by
          unfold hFun
          generalize hca : playerClass a = ca at e0 e1 e2
          match ca with
          | 0 =>
            simp at e0 e1 e2
            have : m * ctype (S.erase a) 0 + m = m * M_rows K m p 0 := by
              rw [← e0]; ring
            omega
          | 1 =>
            simp at e0 e1 e2
            rw [e0]; omega
          | 2 =>
            simp at e0 e1 e2
            rw [e0]; omega
        omega
    · -- Shift-minimality
      intro a haS b hbS hstr ⟨q, hq⟩
      have hlt : playerClass a < playerClass b := (game_strictlyMoreDesirable_iff hK hm a b).mp hstr
      have hb_er : b ∉ S.erase a := fun h => hbS (Finset.mem_of_mem_erase h)
      have i0 := ctype_insert hb_er 0; have e0 := ctype_erase haS 0
      have i1 := ctype_insert hb_er 1; have e1 := ctype_erase haS 1
      have i2 := ctype_insert hb_er 2; have e2 := ctype_erase haS 2
      rw [hSp] at e0 e1 e2
      have hle := hFun_mono_of_dom (m := m) (by omega) hq
      have hge := hFun_M_rows_ge (m := m) hK q
      generalize hca : playerClass a = ca at hlt e0 e1 e2
      generalize hcb : playerClass b = cb at hlt i0 i1 i2
      match ca, cb with
      | 0, 0 => simp at hlt
      | 0, 1 =>
        simp at i0 i1 i2 e0 e1 e2
        have hdrop : hFun m (ctype (insert b (S.erase a))) + (m - 1) = hFun m (M_rows K m p) := by
          unfold hFun
          rw [i0, i1, i2, e1, e2]
          have h1 : m * ctype (S.erase a) 0 + m = m * M_rows K m p 0 := by rw [← e0]; ring
          omega
        rcases hFun_M_rows (m := m) hK p with ⟨h1, h2⟩
        by_cases hp1 : p.val = 1
        · rw [h1 hp1] at hdrop; omega
        · rw [h2 hp1] at hdrop; omega
      | 0, 2 =>
        simp at i0 i1 i2 e0 e1 e2
        have hdrop : hFun m (ctype (insert b (S.erase a))) + (m - 1) = hFun m (M_rows K m p) := by
          unfold hFun
          rw [i0, i1, i2, e1, e2]
          have h1 : m * ctype (S.erase a) 0 + m = m * M_rows K m p 0 := by rw [← e0]; ring
          omega
        rcases hFun_M_rows (m := m) hK p with ⟨h1, h2⟩
        by_cases hp1 : p.val = 1
        · rw [h1 hp1] at hdrop; omega
        · rw [h2 hp1] at hdrop; omega
      | 1, 0 => simp at hlt
      | 1, 1 => simp at hlt
      | 1, 2 =>
        simp at i0 i1 i2 e0 e1 e2
        by_cases hp0 : p.val = 0
        · rw [M_rows_zero K m p hp0] at e0 e1 e2; simp at e0 e1 e2
          have hce : ctype (insert b (S.erase a)) = ![K, 0, 1] := by
            ext c; match c with | 0 => simp; omega | 1 => simp; omega | 2 => simp; omega
          exact l1_losing hK hm ⟨q, hce ▸ hq⟩
        · by_cases hp1 : p.val = 1
          · rw [M_rows_one K m p hp1] at e1; simp at e1
          · by_cases hpK : p.val ≤ K
            · rw [M_rows_mid K m p (by omega) hpK] at e1; simp at e1
            · rw [M_rows_last K m p (by omega) hK] at e0 e1 e2; simp at e0 e1 e2
              have hce : ctype (insert b (S.erase a)) = ![0, m - 1, n3 K m] := by
                ext c; match c with
                | 0 => simp; omega
                | 1 => simp; omega
                | 2 => simp [n3]; omega
              exact lbot_losing hK hm ⟨q, hce ▸ hq⟩
      | 2, 0 => simp at hlt
      | 2, 1 => simp at hlt
      | 2, 2 => simp at hlt

/-! ## Section 6: Coalition-Level `m`-ITR and Explicit `(m + 1)`-Trade Failure -/

/-- Double-counting lemma: a player-level trading transform projects to an exact vectorial trade. -/
lemma tradingTransform_sum_ctype {K m k : ℕ} {X Y : Fin k → Finset (Player K m)}
    (ht : SimpleGame.IsTradingTransform X Y) (c : Fin 3) :
    ∑ i : Fin k, ctype (X i) c = ∑ i : Fin k, ctype (Y i) c := by
  have hsum : ∀ Z : Fin k → Finset (Player K m),
      ∑ i : Fin k, ctype (Z i) c =
      ∑ a ∈ (Finset.univ : Finset (Player K m)).filter (fun x => playerClass x = c),
        (Finset.univ.filter (fun i : Fin k => a ∈ Z i)).card := by
    intro Z
    have hstep : ∀ i : Fin k, ctype (Z i) c =
        ∑ a : Player K m, if playerClass a = c ∧ a ∈ Z i then 1 else 0 := by
      intro i
      unfold ctype
      have hf : (Z i).filter (fun x => playerClass x = c) =
          (Finset.univ : Finset (Player K m)).filter (fun a => playerClass a = c ∧ a ∈ Z i) := by
        ext a; simp [and_comm]
      rw [hf, Finset.card_eq_sum_ones, Finset.sum_filter]
    calc ∑ i : Fin k, ctype (Z i) c
        = ∑ i : Fin k, ∑ a : Player K m, if playerClass a = c ∧ a ∈ Z i then 1 else 0 :=
          Finset.sum_congr rfl (fun i _ => hstep i)
      _ = ∑ a : Player K m, ∑ i : Fin k, if playerClass a = c ∧ a ∈ Z i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ a ∈ (Finset.univ : Finset (Player K m)).filter (fun x => playerClass x = c),
            (Finset.univ.filter (fun i : Fin k => a ∈ Z i)).card := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          by_cases hc : playerClass a = c
          · rw [if_pos hc, Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun i _ => by simp [hc])
          · rw [if_neg hc]
            exact Finset.sum_eq_zero (fun i _ => by simp [hc])
  rw [hsum X, hsum Y]
  exact Finset.sum_congr rfl (fun a _ => ht a)

/-- **Main Theorem A**: For all `K ≥ 2` (`r = K + 2 ≥ 4`) and `m ≥ 3`, `G(K, m)` is
`m`-invariant trade robust at the coalition level. -/
theorem game_m_invariant_trade_robust {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    (game K m hK hm).IsInvariantTradeRobust m := by
  intro k hk1 hkm X Y hX hY ht
  have hpx : ∀ i : Fin k, ∃ p : Fin (K + 2), ctype (X i) = M_rows K m p :=
    fun i => (game_shiftMinimal_iff hK hm (X i)).mp (hX i)
  choose px hpx_eq using hpx
  have hle : ∀ c : Fin 3, ∑ i : Fin k, M_rows K m (px i) c ≤ ∑ i : Fin k, ctype (Y i) c := by
    intro c
    have heq := tradingTransform_sum_ctype ht c
    have hrew : ∑ i : Fin k, M_rows K m (px i) c = ∑ i : Fin k, ctype (X i) c :=
      Finset.sum_congr rfl (fun i _ => (congrFun (hpx_eq i) c).symm)
    rw [hrew, heq]
  exact vectorial_m_itr hK hm hk1 hkm px (fun i => ctype (Y i))
    (fun i => ctype_inBox (Y i)) hY hle

/-- **Main Theorem B**: For all `K ≥ 2` (`r = K + 2 ≥ 4`) and `m ≥ 3`, `G(K, m)` is NOT
`(m + 1)`-invariant trade robust, witnessed by an explicit player-by-player coalition `(m + 1)`-trade. -/
theorem game_not_succ_invariant_trade_robust {K m : ℕ} (hK : 2 ≤ K) (hm : 3 ≤ m) :
    ¬ (game K m hK hm).IsInvariantTradeRobust (m + 1) := by
  intro hrob
  have hlt_m_n3 : m < n3 K m := by
    unfold n3
    have h1 : 1 ≤ K - 1 := by omega
    have : 1 * m ≤ (K - 1) * m := Nat.mul_le_mul_right m h1
    omega
  have hle_m1_n3 : m + 1 ≤ n3 K m := by omega
  -- Pre-trade coalitions `X : Fin (m + 1) → Finset (Player K m)`
  let X : Fin (m + 1) → Finset (Player K m) := fun i =>
    if h : i.val < m - 1 then
      Finset.univ.image Sum.inl ∪ {Sum.inr (Sum.inl ⟨i.val, by omega⟩)}
    else if i.val = m - 1 then
      (Finset.univ.filter (fun a : Fin K => a.val < K - 1)).image Sum.inl ∪
      (Finset.univ.filter (fun d : Fin (n3 K m) => d.val ≤ m)).image (fun d => Sum.inr (Sum.inr d))
    else
      {Sum.inl ⟨K - 1, by omega⟩} ∪
      (Finset.univ.filter (fun d : Fin (n3 K m) => d.val ≠ m)).image (fun d => Sum.inr (Sum.inr d))
  -- Post-trade coalitions `Y : Fin (m + 1) → Finset (Player K m)`
  let Y : Fin (m + 1) → Finset (Player K m) := fun i =>
    if h : i.val < m then
      Finset.univ.image Sum.inl ∪ {Sum.inr (Sum.inr ⟨i.val, by omega⟩)}
    else
      (Finset.univ.filter (fun b : Fin m => b.val < m - 1)).image (fun b => Sum.inr (Sum.inl b)) ∪
      Finset.univ.image (fun d : Fin (n3 K m) => Sum.inr (Sum.inr d))
  have hcard_lt : ∀ (N k : ℕ), k ≤ N →
      (Finset.univ.filter (fun x : Fin N => x.val < k)).card = k := by
    intro N k hk
    have hbij : (Finset.univ.filter (fun x : Fin N => x.val < k)) =
        (Finset.range k).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists]
      constructor
      · intro hx; exact ⟨x.val, Finset.mem_range.mpr hx, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact Subtype.ext (congrArg Fin.val h)
  -- Verify every `X i` is shift-minimal winning.
  have hX : ∀ i : Fin (m + 1), (game K m hK hm).IsShiftMinimalWinning (X i) := by
    intro i
    rw [game_shiftMinimal_iff hK hm]
    by_cases hi1 : i.val < m - 1
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [M_rows_zero K m _ rfl]
      ext c; unfold ctype
      match c with
      | 0 =>
        have hf : (X i).filter (fun x => playerClass x = 0) = Finset.univ.image Sum.inl := by
          ext x; rcases x with u | (v | w) <;> simp [X, hi1, playerClass]
        rw [hf, Finset.card_image_of_injective _ Sum.inl_injective]; simp
      | 1 =>
        have hf : (X i).filter (fun x => playerClass x = 1) =
            {Sum.inr (Sum.inl ⟨i.val, by omega⟩)} := by
          ext x; rcases x with u | (v | w) <;> simp [X, hi1, playerClass]
        rw [hf]; simp
      | 2 =>
        have hf : (X i).filter (fun x => playerClass x = 2) = ∅ := by
          ext x; rcases x with u | (v | w) <;> simp [X, hi1, playerClass]
        rw [hf]; simp
    · by_cases hi2 : i.val = m - 1
      · refine ⟨⟨2, by omega⟩, ?_⟩
        rw [M_rows_mid K m _ (by simp) (by simp; omega)]
        ext c; unfold ctype
        match c with
        | 0 =>
          have hf : (X i).filter (fun x => playerClass x = 0) =
              (Finset.univ.filter (fun a : Fin K => a.val < K - 1)).image Sum.inl := by
            ext x; rcases x with u | (v | w) <;> simp [X, hi2, playerClass]
          rw [hf, Finset.card_image_of_injective _ Sum.inl_injective, hcard_lt K (K - 1) (by omega)]
          simp
        | 1 =>
          have hf : (X i).filter (fun x => playerClass x = 1) = ∅ := by
            ext x; rcases x with u | (v | w) <;> simp [X, hi2, playerClass]
          rw [hf]; simp
        | 2 =>
          have hf : (X i).filter (fun x => playerClass x = 2) =
              (Finset.univ.filter (fun d : Fin (n3 K m) => d.val < m + 1)).image
                (fun d => Sum.inr (Sum.inr d)) := by
            ext x; rcases x with u | (v | w) <;> simp [X, hi2, playerClass]
          rw [hf, Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),
            hcard_lt (n3 K m) (m + 1) hle_m1_n3]
          simp
      · refine ⟨⟨K, by omega⟩, ?_⟩
        rw [M_rows_mid K m _ (by simp; omega) (by simp)]
        ext c; unfold ctype
        match c with
        | 0 =>
          have hf : (X i).filter (fun x => playerClass x = 0) = {Sum.inl ⟨K - 1, by omega⟩} := by
            ext x; rcases x with u | (v | w) <;> simp [X, hi1, hi2, playerClass]
          rw [hf]; simp; omega
        | 1 =>
          have hf : (X i).filter (fun x => playerClass x = 1) = ∅ := by
            ext x; rcases x with u | (v | w) <;> simp [X, hi1, hi2, playerClass]
          rw [hf]; simp
        | 2 =>
          have hf : (X i).filter (fun x => playerClass x = 2) =
              (Finset.univ.erase (⟨m, hlt_m_n3⟩ : Fin (n3 K m))).image
                (fun d => Sum.inr (Sum.inr d)) := by
            ext x; rcases x with u | (v | w) <;> simp [X, hi1, hi2, Fin.ext_iff]
          rw [hf, Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          simp [n3]
  -- Verify every `Y i` is losing.
  have hY : ∀ i : Fin (m + 1), ¬ (game K m hK hm).W (Y i) := by
    intro i
    by_cases hi : i.val < m
    · have hct : ctype (Y i) = ![K, 0, 1] := by
        ext c; unfold ctype
        match c with
        | 0 =>
          have hf : (Y i).filter (fun x => playerClass x = 0) = Finset.univ.image Sum.inl := by
            ext x; rcases x with u | (v | w) <;> simp [Y, hi, playerClass]
          rw [hf, Finset.card_image_of_injective _ Sum.inl_injective]; simp
        | 1 =>
          have hf : (Y i).filter (fun x => playerClass x = 1) = ∅ := by
            ext x; rcases x with u | (v | w) <;> simp [Y, hi, playerClass]
          rw [hf]; simp
        | 2 =>
          have hf : (Y i).filter (fun x => playerClass x = 2) =
              {Sum.inr (Sum.inr ⟨i.val, by omega⟩)} := by
            ext x; rcases x with u | (v | w) <;> simp [Y, hi, playerClass]
          rw [hf]; simp
      show ¬ VecWin K m (ctype (Y i))
      rw [hct]; exact l1_losing hK hm
    · have hct : ctype (Y i) = ![0, m - 1, n3 K m] := by
        ext c; unfold ctype
        match c with
        | 0 =>
          have hf : (Y i).filter (fun x => playerClass x = 0) = ∅ := by
            ext x; rcases x with u | (v | w) <;> simp [Y, hi, playerClass]
          rw [hf]; simp
        | 1 =>
          have hf : (Y i).filter (fun x => playerClass x = 1) =
              (Finset.univ.filter (fun b : Fin m => b.val < m - 1)).image
                (fun b => Sum.inr (Sum.inl b)) := by
            ext x; rcases x with u | (v | w) <;> simp [Y, hi, playerClass]
          rw [hf, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
            hcard_lt m (m - 1) (by omega)]; simp
        | 2 =>
          have hf : (Y i).filter (fun x => playerClass x = 2) =
              Finset.univ.image (fun d : Fin (n3 K m) => Sum.inr (Sum.inr d)) := by
            ext x; rcases x with u | (v | w) <;> simp [Y, hi, playerClass]
          rw [hf, Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))]; simp
      show ¬ VecWin K m (ctype (Y i))
      rw [hct]; exact lbot_losing hK hm
  -- Verify `IsTradingTransform X Y`: exact player-by-player multiplicity equality!
  have ht : SimpleGame.IsTradingTransform X Y := by
    intro a
    rcases a with a1 | (a2 | a3)
    · -- Class 1 player `a1 : Fin K`: appears in `m` coalitions on BOTH sides!
      have hY_card : (Finset.univ.filter (fun i : Fin (m + 1) => Sum.inl a1 ∈ Y i)).card = m := by
        have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inl a1 ∈ Y i) =
            Finset.univ.filter (fun i : Fin (m + 1) => i.val < m) := by
          ext i; by_cases hi : i.val < m <;> simp [Y, hi]
        rw [hfilt, hcard_lt (m + 1) m (by omega)]
      rw [hY_card]
      by_cases ha1 : a1.val < K - 1
      · have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inl a1 ∈ X i) =
            Finset.univ.filter (fun i : Fin (m + 1) => i.val < m) := by
          ext i
          by_cases h1 : i.val < m - 1
          · simp [X, h1]; omega
          · by_cases h2 : i.val = m - 1
            · simp [X, h2, ha1]; omega
            · have hne : a1.val ≠ K - 1 := by omega
              simp [X, h1, h2, Fin.ext_iff, hne]; omega
        rw [hfilt, hcard_lt (m + 1) m (by omega)]
      · have ha1_eq : a1.val = K - 1 := by omega
        have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inl a1 ∈ X i) =
            Finset.univ.erase ⟨m - 1, by omega⟩ := by
          ext i
          by_cases h1 : i.val < m - 1
          · simp [X, h1, Fin.ext_iff]; omega
          · by_cases h2 : i.val = m - 1
            · simp [X, h2, Fin.ext_iff, ha1_eq]
              intro x hx; omega
            · simp [X, h1, h2, Fin.ext_iff, ha1_eq]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    · -- Class 2 player `a2 : Fin m`: appears 1 time if `a2.val < m - 1`, else 0 times!
      by_cases ha2 : a2.val < m - 1
      · have hX_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inl a2) ∈ X i) =
            {⟨a2.val, by omega⟩} := by
          ext i
          by_cases h1 : i.val < m - 1
          · simp [X, h1, Fin.ext_iff]; omega
          · by_cases h2 : i.val = m - 1
            · simp [X, h2, Fin.ext_iff]; omega
            · simp [X, h1, h2, Fin.ext_iff]; omega
        have hY_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inl a2) ∈ Y i) =
            {⟨m, by omega⟩} := by
          ext i
          by_cases hi : i.val < m
          · simp [Y, hi, Fin.ext_iff]; omega
          · have hi_eq : i.val = m := by omega
            simp [Y, hi, Fin.ext_iff, hi_eq]
            exact ⟨a2, ha2, rfl⟩
        rw [hX_f, hY_f]; simp
      · have hX_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inl a2) ∈ X i) = ∅ := by
          ext i
          by_cases h1 : i.val < m - 1
          · simp [X, h1, Fin.ext_iff]; omega
          · by_cases h2 : i.val = m - 1
            · simp [X, h2]
            · simp [X, h1, h2]
        have hY_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inl a2) ∈ Y i) = ∅ := by
          ext i
          by_cases hi : i.val < m
          · simp [Y, hi]
          · simp [Y, hi, ha2]
        rw [hX_f, hY_f]
    · -- Class 3 player `a3 : Fin (n3 K m)`: appears 2 times if `a3.val < m`, else 1 time!
      by_cases ha3 : a3.val < m
      · have hX_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inr a3) ∈ X i) =
            {⟨m - 1, by omega⟩, ⟨m, by omega⟩} := by
          ext i
          by_cases h1 : i.val < m - 1
          · simp [X, h1, Fin.ext_iff]; omega
          · by_cases h2 : i.val = m - 1
            · simp [X, h2, Fin.ext_iff]
              exact ⟨a3, by omega, rfl⟩
            · have hi_m : i.val = m := by omega
              simp [X, h1, h2, Fin.ext_iff]
              constructor
              · intro _; exact hi_m
              · intro _; exact ⟨a3, by omega, rfl⟩
        have hY_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inr a3) ∈ Y i) =
            {⟨a3.val, by omega⟩, ⟨m, by omega⟩} := by
          ext i
          by_cases hi : i.val < m
          · simp [Y, hi, Fin.ext_iff]; omega
          · simp [Y, hi, Fin.ext_iff]; omega
        rw [hX_f, hY_f, Finset.card_pair (by intro h; simp [Fin.ext_iff] at h; omega),
          Finset.card_pair (by intro h; simp [Fin.ext_iff] at h; omega)]
      · by_cases ha3m : a3.val = m
        · have hX_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inr a3) ∈ X i) =
              {⟨m - 1, by omega⟩} := by
            ext i
            by_cases h1 : i.val < m - 1
            · simp [X, h1, Fin.ext_iff]; omega
            · by_cases h2 : i.val = m - 1
              · simp [X, h2, Fin.ext_iff]
                exact ⟨a3, by omega, rfl⟩
              · simp [X, h1, h2, ha3m, Fin.ext_iff]
          have hY_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inr a3) ∈ Y i) =
              {⟨m, by omega⟩} := by
            ext i
            by_cases hi : i.val < m
            · simp [Y, hi, Fin.ext_iff]; omega
            · simp [Y, hi, Fin.ext_iff]; omega
          rw [hX_f, hY_f]; simp
        · have hX_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inr a3) ∈ X i) =
              {⟨m, by omega⟩} := by
            ext i
            by_cases h1 : i.val < m - 1
            · simp [X, h1, Fin.ext_iff]; omega
            · by_cases h2 : i.val = m - 1
              · simp [X, h2, Fin.ext_iff]
                constructor
                · rintro ⟨d, hd, hdeq⟩; omega
                · intro heq; omega
              · have hi_m : i.val = m := by omega
                simp [X, h1, h2, Fin.ext_iff]
                constructor
                · intro _; exact hi_m
                · intro _; exact ⟨a3, ha3m, rfl⟩
          have hY_f : Finset.univ.filter (fun i : Fin (m + 1) => Sum.inr (Sum.inr a3) ∈ Y i) =
              {⟨m, by omega⟩} := by
            ext i
            by_cases hi : i.val < m
            · simp [Y, hi, Fin.ext_iff]; omega
            · have hi_m : i.val = m := by omega
              simp [Y, hi, Fin.ext_iff, hi_m]
          rw [hX_f, hY_f]
  exact hrob (m + 1) (by omega) le_rfl X Y hX hY ht

/-- **Top-Level Theorem (Complete Resolution of Conjecture `conj_itr_t3` in ARXC-30163)**:
For every `r ≥ 4` (in particular every `r ≥ 5`) and every `m ≥ 3`, there exists a complete
simple game `G` with `t = 3` desirability equivalence classes and `r` distinct shift-minimal
winning coalition types (satisfying all Carreras–Freixas invariants) that is `m`-invariant
trade robust and not `(m + 1)`-invariant trade robust. -/
theorem conjecture_conj_itr_t3_resolved (r m : ℕ) (hr : 4 ≤ r) (hm : 3 ≤ m) :
    let K := r - 2
    have hK : 2 ≤ K := by omega
    let G := game K m hK hm
    K + 2 = r ∧
    G.IsComplete ∧
    (∀ a b : Player K m, G.Equiv a b ↔ playerClass a = playerClass b) ∧
    (∀ S : Finset (Player K m), G.IsShiftMinimalWinning S ↔ ∃ p : Fin (K + 2), ctype S = M_rows K m p) ∧
    Function.Injective (M_rows K m) ∧
    CF96Valid (nVec K m) (M_rows K m) ∧
    G.IsInvariantTradeRobust m ∧
    ¬ G.IsInvariantTradeRobust (m + 1) := by
  intro K hK G
  exact ⟨by omega,
    game_isComplete hK hm,
    game_equiv_iff hK hm,
    game_shiftMinimal_iff hK hm,
    M_rows_injective hK hm,
    M_rows_cf96_valid hK hm,
    game_m_invariant_trade_robust hK hm,
    game_not_succ_invariant_trade_robust hK hm⟩

/-! ## Section 7: Formal Errata for Lemma `lemma_t2r4_itr` (`m = 3`) and Lemma `lemma_itr_increase_t` -/

/-- **Erratum 1 (Lemma `lemma_t2r4_itr` at `m = 3`)**:
In arXiv:1603.00329v2 Lemma `lemma_t2r4_itr`, at `m = 3`, the rows `w₂ = (2, 0, 2)` and
`w₃ = (1, 0, 3)` are shift-comparable (`Dom ![2, 0, 2] ![1, 0, 3]`), violating Carreras–Freixas
antichain condition (ii). Thus the paper's `r = 4` construction only has `3` shift-minimal rows
at `m = 3`. Our `game 2 3` (`n = (2, 3, 5)`) repairs `r = 4, m = 3`. -/
theorem lemma_t2r4_itr_m3_violation :
    Dom (![2, 0, 2] : Fin 3 → ℕ) (![1, 0, 3] : Fin 3 → ℕ) := by
  rw [dom3_iff]
  decide

/-- **Erratum 2 (Counterexample to Lemma `lemma_itr_increase_t`'s Construction)**:
Applying the column-appending construction of Lemma `lemma_itr_increase_t` (`n₄ = 2, m^i₄ = 1`)
to the paper's own null-free 3-invariant trade robust game from Lemma `lemma_t2r2_itr` (`m = 4`:
`n = (2, 4, 4)`, `w₁ = (2, 0, 1)`, `w₂ = (1, 1, 3)`) produces `n' = (2, 4, 4, 2)` with rows
`w₁' = (2, 0, 1, 1)` and `w₂' = (1, 1, 3, 1)`. We prove that:
1. `(1, 2, 2)` is winning in the base game (`Dom ![1, 2, 2] ![1, 1, 3]`),
2. `(1, 2, 2, 0)` and `(1, 0, 4, 2)` are BOTH losing in the extended game `G'`, and
3. `2 · (1, 1, 3, 1) = (1, 0, 4, 2) + (1, 2, 2, 0)` is an exact 2-invariant trade in `G'`,
so `G'` is not even 2-invariant trade robust. -/
theorem lemma_itr_increase_t_counterexample :
    let w2 : Fin 3 → ℕ := ![1, 1, 3]
    let w1' : Fin 4 → ℕ := ![2, 0, 1, 1]
    let w2' : Fin 4 → ℕ := ![1, 1, 3, 1]
    let y1' : Fin 4 → ℕ := ![1, 0, 4, 2]
    let y2' : Fin 4 → ℕ := ![1, 2, 2, 0]
    let n' : Fin 4 → ℕ := ![2, 4, 4, 2]
    Dom (![1, 2, 2] : Fin 3 → ℕ) w2 ∧
    (∀ i : Fin 4, y1' i ≤ n' i ∧ y2' i ≤ n' i) ∧
    (¬ Dom y1' w1' ∧ ¬ Dom y1' w2') ∧
    (¬ Dom y2' w1' ∧ ¬ Dom y2' w2') ∧
    (∀ i : Fin 4, w2' i + w2' i = y1' i + y2' i) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [dom3_iff]; decide
  · intro i; fin_cases i <;> decide
  · intro h; have := h 0; revert this; unfold partialSum; decide
  · intro h; have := h 1; revert this; unfold partialSum; decide
  · intro h; have := h 0; revert this; unfold partialSum; decide
  · intro h; have := h 3; revert this; unfold partialSum; decide
  · intro i; fin_cases i <;> decide

/-! ## Section 8: Sound Voter-Type Lifting Theorems (Null & Veto Voters) -/

/-- Adding a single null player (`Option N` with `none` having no effect on winning). -/
def addNull {N : Type*} [Fintype N] [DecidableEq N] (G : SimpleGame N) : SimpleGame (Option N) where
  W S := G.W (S.eraseNone)
  mono := by
    intro S T hST hW
    refine G.mono ?_ hW
    intro x hx
    rw [Finset.mem_eraseNone] at hx ⊢
    exact hST hx
  empty_losing := by
    simpa using G.empty_losing
  univ_winning := by
    have h : (Finset.univ : Finset (Option N)).eraseNone = Finset.univ := by
      ext x; simp [Finset.mem_eraseNone]
    rw [h]; exact G.univ_winning

/-- Every shift-minimal winning coalition of `addNull G` omits `none` and projects to a
shift-minimal winning coalition of `G`. -/
lemma addNull_shiftMinimal_iff {N : Type*} [Fintype N] [DecidableEq N] (G : SimpleGame N)
    (S : Finset (Option N)) :
    (addNull G).IsShiftMinimalWinning S ↔ none ∉ S ∧ G.IsShiftMinimalWinning S.eraseNone := by
  have hstr_some : ∀ a b : N,
      (addNull G).StrictlyMoreDesirable (some a) (some b) ↔ G.StrictlyMoreDesirable a b := by
    intro a b
    have hmd : ∀ u v : N,
        (addNull G).MoreDesirable (some u) (some v) ↔ G.MoreDesirable u v := by
      intro u v
      constructor
      · intro h T hu hv hW
        have h1 := h (T.map ⟨some, Option.some_injective N⟩) (by simpa using hu) (by simpa using hv)
        have heq_v : (insert (some v) (T.map ⟨some, Option.some_injective N⟩)).eraseNone = insert v T := by
          ext x; simp [Finset.mem_eraseNone]
        have heq_u : (insert (some u) (T.map ⟨some, Option.some_injective N⟩)).eraseNone = insert u T := by
          ext x; simp [Finset.mem_eraseNone]
        have hW' : (addNull G).W (insert (some v) (T.map ⟨some, Option.some_injective N⟩)) := by
          show G.W _; rw [heq_v]; exact hW
        have res : G.W (insert (some u) (T.map ⟨some, Option.some_injective N⟩)).eraseNone := h1 hW'
        rw [heq_u] at res
        exact res
      · intro h T hu hv hW
        show G.W (insert (some u) T).eraseNone
        have hW' : G.W (insert (some v) T).eraseNone := hW
        have hu' : u ∉ T.eraseNone := by simpa [Finset.mem_eraseNone] using hu
        have hv' : v ∉ T.eraseNone := by simpa [Finset.mem_eraseNone] using hv
        have heq_v : (insert (some v) T).eraseNone = insert v T.eraseNone := by
          ext x; simp [Finset.mem_eraseNone]
        have heq_u : (insert (some u) T).eraseNone = insert u T.eraseNone := by
          ext x; simp [Finset.mem_eraseNone]
        rw [heq_u]; rw [heq_v] at hW'
        exact h T.eraseNone hu' hv' hW'
    unfold SimpleGame.StrictlyMoreDesirable
    rw [hmd a b, hmd b a]
  constructor
  · rintro ⟨hW, hmin, hshift⟩
    have hnone : none ∉ S := by
      intro hn
      have h1 := hmin none hn
      have heq : (S.erase none).eraseNone = S.eraseNone := by
        ext x; simp [Finset.mem_eraseNone]
      exact h1 (by show G.W _; rw [heq]; exact hW)
    refine ⟨hnone, hW, ?_, ?_⟩
    · intro a ha
      have ha' : some a ∈ S := Finset.mem_eraseNone.mp ha
      have h1 := hmin (some a) ha'
      have heq : (S.erase (some a)).eraseNone = S.eraseNone.erase a := by
        ext x; simp [Finset.mem_eraseNone]
      intro hw; exact h1 (by show G.W _; rw [heq]; exact hw)
    · intro a ha b hb hstr
      have ha' : some a ∈ S := Finset.mem_eraseNone.mp ha
      have hb' : some b ∉ S := fun h => hb (Finset.mem_eraseNone.mpr h)
      have h1 := hshift (some a) ha' (some b) hb' ((hstr_some a b).mpr hstr)
      have heq : (insert (some b) (S.erase (some a))).eraseNone = insert b (S.eraseNone.erase a) := by
        ext x; simp [Finset.mem_eraseNone]
      intro hw; exact h1 (by show G.W _; rw [heq]; exact hw)
  · rintro ⟨hnone, hW, hmin, hshift⟩
    refine ⟨hW, ?_, ?_⟩
    · intro x hx
      rcases x with _ | a
      · exact (hnone hx).elim
      · have ha : a ∈ S.eraseNone := Finset.mem_eraseNone.mpr hx
        have heq : (S.erase (some a)).eraseNone = S.eraseNone.erase a := by
          ext y; simp [Finset.mem_eraseNone]
        intro hw
        have hw' : G.W (S.erase (some a)).eraseNone := hw
        rw [heq] at hw'; exact hmin a ha hw'
    · intro x hx y hy hstr
      rcases x with _ | a
      · exact (hnone hx).elim
      · rcases y with _ | b
        · have ha : a ∈ S.eraseNone := Finset.mem_eraseNone.mpr hx
          have heq : (insert none (S.erase (some a))).eraseNone = S.eraseNone.erase a := by
            ext z; simp [Finset.mem_eraseNone]
          intro hw
          have hw' : G.W (insert none (S.erase (some a))).eraseNone := hw
          rw [heq] at hw'; exact hmin a ha hw'
        · have ha : a ∈ S.eraseNone := Finset.mem_eraseNone.mpr hx
          have hb : b ∉ S.eraseNone := fun h => hy (Finset.mem_eraseNone.mp h)
          have hstr' : G.StrictlyMoreDesirable a b := (hstr_some a b).mp hstr
          have heq : (insert (some b) (S.erase (some a))).eraseNone = insert b (S.eraseNone.erase a) := by
            ext z; simp [Finset.mem_eraseNone]
          intro hw
          have hw' : G.W (insert (some b) (S.erase (some a))).eraseNone := hw
          rw [heq] at hw'; exact hshift a ha b hb hstr' hw'

/-- **Sound Null-Voter Lifting**: Adding a null voter preserves `m`-invariant trade robustness
and non-`m`-invariant trade robustness identically for every `m`! -/
theorem null_lifting_preserves_itr {N : Type*} [Fintype N] [DecidableEq N]
    (G : SimpleGame N) (m : ℕ) :
    (addNull G).IsInvariantTradeRobust m ↔ G.IsInvariantTradeRobust m := by
  constructor
  · intro hrob k hk1 hkm X Y hX hY ht
    let X' : Fin k → Finset (Option N) := fun i => (X i).map ⟨some, Option.some_injective N⟩
    let Y' : Fin k → Finset (Option N) := fun i => (Y i).map ⟨some, Option.some_injective N⟩
    have hX' : ∀ i, (addNull G).IsShiftMinimalWinning (X' i) := by
      intro i
      rw [addNull_shiftMinimal_iff]
      refine ⟨by simp [X'], ?_⟩
      have heq : (X' i).eraseNone = X i := by ext x; simp [X', Finset.mem_eraseNone]
      rw [heq]; exact hX i
    have hY' : ∀ i, ¬ (addNull G).W (Y' i) := by
      intro i
      have heq : (Y' i).eraseNone = Y i := by ext x; simp [Y', Finset.mem_eraseNone]
      show ¬ G.W (Y' i).eraseNone
      rw [heq]; exact hY i
    have ht' : SimpleGame.IsTradingTransform X' Y' := by
      intro x
      rcases x with _ | a
      · have h1 : Finset.univ.filter (fun i : Fin k => none ∈ X' i) = ∅ := by ext i; simp [X']
        have h2 : Finset.univ.filter (fun i : Fin k => none ∈ Y' i) = ∅ := by ext i; simp [Y']
        rw [h1, h2]
      · have h1 : Finset.univ.filter (fun i : Fin k => some a ∈ X' i) =
            Finset.univ.filter (fun i : Fin k => a ∈ X i) := by ext i; simp [X']
        have h2 : Finset.univ.filter (fun i : Fin k => some a ∈ Y' i) =
            Finset.univ.filter (fun i : Fin k => a ∈ Y i) := by ext i; simp [Y']
        rw [h1, h2]; exact ht a
    exact hrob k hk1 hkm X' Y' hX' hY' ht'
  · intro hrob k hk1 hkm X Y hX hY ht
    let X' : Fin k → Finset N := fun i => (X i).eraseNone
    let Y' : Fin k → Finset N := fun i => (Y i).eraseNone
    have hX' : ∀ i, G.IsShiftMinimalWinning (X' i) :=
      fun i => ((addNull_shiftMinimal_iff G (X i)).mp (hX i)).2
    have hY' : ∀ i, ¬ G.W (Y' i) := hY
    have ht' : SimpleGame.IsTradingTransform X' Y' := by
      intro a
      have h1 : Finset.univ.filter (fun i : Fin k => a ∈ X' i) =
          Finset.univ.filter (fun i : Fin k => some a ∈ X i) := by
        ext i; simp [X', Finset.mem_eraseNone]
      have h2 : Finset.univ.filter (fun i : Fin k => a ∈ Y' i) =
          Finset.univ.filter (fun i : Fin k => some a ∈ Y i) := by
        ext i; simp [Y', Finset.mem_eraseNone]
      rw [h1, h2]; exact ht (some a)
    exact hrob k hk1 hkm X' Y' hX' hY' ht'

/-- Adding a single veto player (`Option N` where `none` must belong to every winning coalition). -/
def addVeto {N : Type*} [Fintype N] [DecidableEq N] (G : SimpleGame N) : SimpleGame (Option N) where
  W S := none ∈ S ∧ G.W S.eraseNone
  mono := by
    intro S T hST ⟨hn, hW⟩
    refine ⟨hST hn, G.mono ?_ hW⟩
    intro x hx
    rw [Finset.mem_eraseNone] at hx ⊢
    exact hST hx
  empty_losing := by simp
  univ_winning := by
    refine ⟨Finset.mem_univ none, ?_⟩
    have h : (Finset.univ : Finset (Option N)).eraseNone = Finset.univ := by
      ext x; simp [Finset.mem_eraseNone]
    rw [h]; exact G.univ_winning

/-- Every shift-minimal winning coalition of `addVeto G` contains `none` and projects to a
shift-minimal winning coalition of `G`. -/
lemma addVeto_shiftMinimal_iff {N : Type*} [Fintype N] [DecidableEq N] (G : SimpleGame N)
    (S : Finset (Option N)) :
    (addVeto G).IsShiftMinimalWinning S ↔ none ∈ S ∧ G.IsShiftMinimalWinning S.eraseNone := by
  have hstr_some : ∀ a b : N,
      (addVeto G).StrictlyMoreDesirable (some a) (some b) ↔ G.StrictlyMoreDesirable a b := by
    intro a b
    have hmd : ∀ u v : N,
        (addVeto G).MoreDesirable (some u) (some v) ↔ G.MoreDesirable u v := by
      intro u v
      constructor
      · intro h T hu hv hW
        let T' : Finset (Option N) := insert none (T.map ⟨some, Option.some_injective N⟩)
        have h1 := h T' (by simp [T', hu]) (by simp [T', hv])
        have heq_v : (insert (some v) T').eraseNone = insert v T := by
          ext x; simp [T', Finset.mem_eraseNone]
        have heq_u : (insert (some u) T').eraseNone = insert u T := by
          ext x; simp [T', Finset.mem_eraseNone]
        have hW' : (addVeto G).W (insert (some v) T') :=
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self none _), by rw [heq_v]; exact hW⟩
        have res := (h1 hW').2
        rw [heq_u] at res; exact res
      · intro h T hu hv ⟨hn, hW⟩
        have hnT : none ∈ T := by
          rcases Finset.mem_insert.mp hn with h0 | h0
          · cases h0
          · exact h0
        refine ⟨Finset.mem_insert_of_mem hnT, ?_⟩
        have hu' : u ∉ T.eraseNone := by simpa [Finset.mem_eraseNone] using hu
        have hv' : v ∉ T.eraseNone := by simpa [Finset.mem_eraseNone] using hv
        have heq_v : (insert (some v) T).eraseNone = insert v T.eraseNone := by
          ext x; simp [Finset.mem_eraseNone]
        have heq_u : (insert (some u) T).eraseNone = insert u T.eraseNone := by
          ext x; simp [Finset.mem_eraseNone]
        rw [heq_u]; rw [heq_v] at hW
        exact h T.eraseNone hu' hv' hW
    unfold SimpleGame.StrictlyMoreDesirable
    rw [hmd a b, hmd b a]
  constructor
  · rintro ⟨⟨hn, hW⟩, hmin, hshift⟩
    refine ⟨hn, hW, ?_, ?_⟩
    · intro a ha
      have ha' : some a ∈ S := Finset.mem_eraseNone.mp ha
      have h1 := hmin (some a) ha'
      have heq : (S.erase (some a)).eraseNone = S.eraseNone.erase a := by
        ext x; simp [Finset.mem_eraseNone]
      intro hw
      exact h1 ⟨Finset.mem_erase.mpr ⟨by simp, hn⟩, by rw [heq]; exact hw⟩
    · intro a ha b hb hstr
      have ha' : some a ∈ S := Finset.mem_eraseNone.mp ha
      have hb' : some b ∉ S := fun h => hb (Finset.mem_eraseNone.mpr h)
      have h1 := hshift (some a) ha' (some b) hb' ((hstr_some a b).mpr hstr)
      have heq : (insert (some b) (S.erase (some a))).eraseNone = insert b (S.eraseNone.erase a) := by
        ext x; simp [Finset.mem_eraseNone]
      intro hw
      exact h1 ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hn⟩),
        by rw [heq]; exact hw⟩
  · rintro ⟨hn, hW, hmin, hshift⟩
    refine ⟨⟨hn, hW⟩, ?_, ?_⟩
    · intro x hx
      rcases x with _ | a
      · intro ⟨h0, _⟩; exact Finset.notMem_erase none S h0
      · have ha : a ∈ S.eraseNone := Finset.mem_eraseNone.mpr hx
        have heq : (S.erase (some a)).eraseNone = S.eraseNone.erase a := by
          ext y; simp [Finset.mem_eraseNone]
        intro ⟨_, hw⟩; rw [heq] at hw; exact hmin a ha hw
    · intro x hx y hy hstr
      rcases x with _ | a
      · intro ⟨h0, _⟩
        rcases Finset.mem_insert.mp h0 with h1 | h1
        · exact hy (h1 ▸ hn)
        · exact Finset.notMem_erase none S h1
      · rcases y with _ | b
        · exact (hy hn).elim
        · have ha : a ∈ S.eraseNone := Finset.mem_eraseNone.mpr hx
          have hb : b ∉ S.eraseNone := fun h => hy (Finset.mem_eraseNone.mp h)
          have hstr' : G.StrictlyMoreDesirable a b := (hstr_some a b).mp hstr
          have heq : (insert (some b) (S.erase (some a))).eraseNone = insert b (S.eraseNone.erase a) := by
            ext z; simp [Finset.mem_eraseNone]
          intro ⟨_, hw⟩; rw [heq] at hw; exact hshift a ha b hb hstr' hw

/-- **Sound Veto-Voter Lifting**: Adding a veto voter preserves `m`-invariant trade robustness
and non-`m`-invariant trade robustness identically for every `m`! -/
theorem veto_lifting_preserves_itr {N : Type*} [Fintype N] [DecidableEq N]
    (G : SimpleGame N) (m : ℕ) :
    (addVeto G).IsInvariantTradeRobust m ↔ G.IsInvariantTradeRobust m := by
  constructor
  · intro hrob k hk1 hkm X Y hX hY ht
    let X' : Fin k → Finset (Option N) := fun i => insert none ((X i).map ⟨some, Option.some_injective N⟩)
    let Y' : Fin k → Finset (Option N) := fun i => insert none ((Y i).map ⟨some, Option.some_injective N⟩)
    have hX' : ∀ i, (addVeto G).IsShiftMinimalWinning (X' i) := by
      intro i
      rw [addVeto_shiftMinimal_iff]
      refine ⟨Finset.mem_insert_self none _, ?_⟩
      have heq : (X' i).eraseNone = X i := by ext x; simp [X', Finset.mem_eraseNone]
      rw [heq]; exact hX i
    have hY' : ∀ i, ¬ (addVeto G).W (Y' i) := by
      intro i ⟨_, hw⟩
      have heq : (Y' i).eraseNone = Y i := by ext x; simp [Y', Finset.mem_eraseNone]
      rw [heq] at hw; exact hY i hw
    have ht' : SimpleGame.IsTradingTransform X' Y' := by
      intro x
      rcases x with _ | a
      · have h1 : Finset.univ.filter (fun i : Fin k => none ∈ X' i) = Finset.univ := by
          ext i; simp [X']
        have h2 : Finset.univ.filter (fun i : Fin k => none ∈ Y' i) = Finset.univ := by
          ext i; simp [Y']
        rw [h1, h2]
      · have h1 : Finset.univ.filter (fun i : Fin k => some a ∈ X' i) =
            Finset.univ.filter (fun i : Fin k => a ∈ X i) := by ext i; simp [X']
        have h2 : Finset.univ.filter (fun i : Fin k => some a ∈ Y' i) =
            Finset.univ.filter (fun i : Fin k => a ∈ Y i) := by ext i; simp [Y']
        rw [h1, h2]; exact ht a
    exact hrob k hk1 hkm X' Y' hX' hY' ht'
  · intro hrob k hk1 hkm X Y hX hY ht
    have hnone_X : ∀ i : Fin k, none ∈ X i :=
      fun i => ((addVeto_shiftMinimal_iff G (X i)).mp (hX i)).1
    have hcard_X : (Finset.univ.filter (fun i : Fin k => none ∈ X i)).card = k := by
      have hf : Finset.univ.filter (fun i : Fin k => none ∈ X i) = Finset.univ := by
        ext i; simp [hnone_X i]
      rw [hf, Finset.card_univ, Fintype.card_fin]
    have hcard_Y : (Finset.univ.filter (fun i : Fin k => none ∈ Y i)).card = k := by
      rw [← ht none, hcard_X]
    have hnone_Y : ∀ i : Fin k, none ∈ Y i := by
      have hf : Finset.univ.filter (fun i : Fin k => none ∈ Y i) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard_Y])
      intro i
      have : i ∈ Finset.univ.filter (fun i : Fin k => none ∈ Y i) := by rw [hf]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2
    let X' : Fin k → Finset N := fun i => (X i).eraseNone
    let Y' : Fin k → Finset N := fun i => (Y i).eraseNone
    have hX' : ∀ i, G.IsShiftMinimalWinning (X' i) :=
      fun i => ((addVeto_shiftMinimal_iff G (X i)).mp (hX i)).2
    have hY' : ∀ i, ¬ G.W (Y' i) := fun i hw => hY i ⟨hnone_Y i, hw⟩
    have ht' : SimpleGame.IsTradingTransform X' Y' := by
      intro a
      have h1 : Finset.univ.filter (fun i : Fin k => a ∈ X' i) =
          Finset.univ.filter (fun i : Fin k => some a ∈ X i) := by
        ext i; simp [X', Finset.mem_eraseNone]
      have h2 : Finset.univ.filter (fun i : Fin k => a ∈ Y' i) =
          Finset.univ.filter (fun i : Fin k => some a ∈ Y i) := by
        ext i; simp [Y', Finset.mem_eraseNone]
      rw [h1, h2]; exact ht (some a)
    exact hrob k hk1 hkm X' Y' hX' hY' ht'

end ARXC30163
