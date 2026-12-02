import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# An unconditional robust two-key MAC, and which XOR-based PQC+QKD combiners survive a corrupted KMS

Source survey (catalog entry ARXC-30187): Alotaibi et al., *Combining Post-Quantum Cryptography and
Quantum Key Distribution* (arXiv:2610.19039), Sect. 9, O3: "Define corruption models for KMS and
trusted-node compromise that fall between 'QKD ideal' and 'QKD fully broken', and relate per-key
corruption to the compromise of a relay or KMS that serves many sessions; determine which combiners
keep the PQC guarantee in that setting."

The open problem it reduces to, settled here: K. Hövelmanns, D. Planken, C. Schaffner, S. Verschoor, *QKD Oracles for
Authenticated Key Exchange* (arXiv:2509.12478, reference [69] of the survey), Sect. 3.1 and Sect. 6:
"We identified an open problem in Section 3.1 about the construction of robust one-time strong
unforgeable MACs for the XtM KEM combiner. Future work could explore the existence of such a MAC".
The game is Fig. 3 there, and Fig. 7 of Bindel, Brendel, Fischlin, Goncalves, Stebila (PQCrypto 2019,
full version), with classical verification queries.

Main results (all attackers are computationally unbounded):

* `xtag_robust`, `exists_robust`: such a MAC exists unconditionally. With `k₁, k₂ ∈ F²` and
  `(x, y) = k₁ + k₂`, the tag is `x y + x^(l+3) + ∑ mᵢ x^(i+2)`.
* `concat_broken`, `xorAggregate_broken`, `carterWegman_broken`: the three earlier candidates lose
  with probability one (attacks of [69], formalized).
* `adv_le`, `adv_of_forgery`: for an XOR-type combiner with a key-hiding tag, the best one-shot
  forgery probability `p` decides the matter: some single-attempt attacker has advantage
  `(1 - 1/|S|) p`, and every attacker with `Q` attempts has advantage at most `2 Q p`.
* `xtk_secure`, `xtk_kms_secure`: the combiner `XtK` is secure when the attacker controls the other
  component at every delivery, also jointly over the `n` sessions of a compromised KMS.
* `plainXor_broken`, `concat_combiner_broken`, `xorAggregate_combiner_broken`,
  `carterWegman_combiner_broken`, `tag_must_bind_key`: combiners that fail with a single attempt.
* `xtk_imperfect_secure`: an honest component of secrecy parameter `δ` costs an extra `2δ`.

This is a reduction, not a solution of O3: it covers XOR-type combiners with an idealized honest
component. Model limits are listed in REDUCTION.md.
-/

namespace RobustXtM

/-! ## Part 1. The tag and the counting bound -/

section corePart

open Finset Polynomial

section Tag
variable {F : Type*} [Field F]

/-- The tag of message `m` under the key `k = (x, y)`: `x*y + x^(l+3) + ∑ m i * x^(i+2)`. -/
def tag {l : ℕ} (k : F × F) (m : Fin l → F) : F :=
  k.1 * k.2 + k.1 ^ (l + 3) + ∑ i, m i * k.1 ^ ((i : ℕ) + 2)

/-- Message part of the tag polynomial. -/
noncomputable def R {l : ℕ} (m : Fin l → F) : F[X] := ∑ i, C (m i) * X ^ ((i : ℕ) + 2)

lemma R_natDegree {l : ℕ} (m : Fin l → F) : (R m).natDegree ≤ l + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := i.2; omega

lemma R_coeff {l : ℕ} (m : Fin l → F) (j : Fin l) : (R m).coeff ((j : ℕ) + 2) = m j := by
  simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [ite_eq_right (fun h => hb (Fin.ext (by omega))), mul_zero]
  · simp

lemma R_coeff_lt {l : ℕ} (m : Fin l → F) {n : ℕ} (hn : n < 2) : (R m).coeff n = 0 := by
  simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : n ≠ (i : ℕ) + 2 := by omega
  simp [this]

lemma tag_eq {l : ℕ} (k : F × F) (m : Fin l → F) :
    tag k m = k.1 * k.2 + (X ^ (l + 3) + R m : F[X]).eval k.1 := by
  simp [tag, R, eval_finsetSum, add_assoc]

/-- The forgery polynomial. -/
noncomputable def D {l : ℕ} (m m' : Fin l → F) (t t' d e : F) : F[X] :=
  X * (X ^ (l + 3) + R m').comp (X + C d) - (X + C d) * (X ^ (l + 3) + R m)
    + (X + C d) * (C t + C e * X) - C t' * X

lemma D_natDegree {l : ℕ} (m m' : Fin l → F) (t t' d e : F) :
    (D m m' t t' d e).natDegree ≤ l + 4 := by
  have hP : ∀ m : Fin l → F, (X ^ (l + 3) + R m : F[X]).natDegree ≤ l + 3 := fun m =>
    natDegree_add_le_of_degree_le (by simp) ((R_natDegree m).trans (by omega))
  have hX : (X + C d : F[X]).natDegree = 1 := natDegree_X_add_C d
  have h1 : (X * (X ^ (l + 3) + R m').comp (X + C d)).natDegree ≤ l + 4 := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_comp_le (p := (X ^ (l + 3) + R m' : F[X])) (q := X + C d)
    rw [hX, mul_one] at this
    have := hP m'
    simp only [natDegree_X]; omega
  have h2 : ((X + C d) * (X ^ (l + 3) + R m)).natDegree ≤ l + 4 := by
    refine natDegree_mul_le.trans ?_
    have := hP m
    rw [hX]; omega
  have h3 : ((X + C d) * (C t + C e * X)).natDegree ≤ l + 4 := by
    refine natDegree_mul_le.trans ?_
    have : (C t + C e * X : F[X]).natDegree ≤ 1 := by compute_degree
    rw [hX]; omega
  have h4 : (C t' * X).natDegree ≤ l + 4 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    simp only [natDegree_X]; omega
  have h12 := (natDegree_sub_le_of_le h1 h2).trans (max_self (l + 4)).le
  have h123 := natDegree_add_le_of_degree_le h12 h3
  exact (natDegree_sub_le_of_le h123 h4).trans (max_self (l + 4)).le

lemma D_coeff {l : ℕ} (m m' : Fin l → F) (t t' d e : F) :
    (D m m' t t' d e).coeff (l + 3) = ((l + 2 : ℕ) : F) * d := by
  have hR : ∀ m : Fin l → F, ∀ n, l + 2 ≤ n → (R m).coeff n = 0 := fun m n hn =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (R_natDegree m) (by omega))
  have h1 : (X * (X ^ (l + 3) + R m').comp (X + C d)).coeff (l + 3)
      = ((l + 3 : ℕ) : F) * d := by
    rw [show l + 3 = (l + 2) + 1 from rfl, coeff_X_mul, add_comp, coeff_add]
    have hc : ((R m').comp (X + C d)).coeff (l + 2) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have := natDegree_comp_le (p := R m') (q := X + C d)
      rw [natDegree_X_add_C, mul_one] at this
      have := R_natDegree m'
      omega
    rw [hc, add_zero, pow_comp, X_comp, coeff_X_add_C_pow]
    rw [show l + 2 + 1 - (l + 2) = 1 by omega, pow_one, Nat.choose_succ_self_right]
    ring
  have h2 : ((X + C d) * (X ^ (l + 3) + R m)).coeff (l + 3) = d := by
    rw [add_mul, coeff_add, show l + 3 = (l + 2) + 1 from rfl, coeff_X_mul, coeff_C_mul,
      coeff_add, coeff_add, hR m _ le_rfl, hR m _ (by omega), coeff_X_pow, coeff_X_pow]
    simp
  have h3 : ((X + C d) * (C t + C e * X)).coeff (l + 3) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have : (C t + C e * X : F[X]).natDegree ≤ 1 := by compute_degree
    rw [natDegree_X_add_C]; omega
  have h4 : (C t' * X).coeff (l + 3) = 0 := by
    rw [show l + 3 = (l + 2) + 1 from rfl, coeff_mul_X, coeff_C]; simp
  rw [D, coeff_sub, coeff_add, coeff_sub, h1, h2, h3, h4]
  push_cast; ring

lemma D_ne_zero {l : ℕ} (hl : ((l + 2 : ℕ) : F) ≠ 0) (m m' : Fin l → F) (t t' d e : F)
    (h : (m', t', (d, e)) ≠ (m, t, (0, 0))) : D m m' t t' d e ≠ 0 := by
  intro h0
  have hd : d = 0 := by
    have := D_coeff m m' t t' d e
    rw [h0, coeff_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hl
  subst hd
  have hD : D m m' t t' 0 e = X * (R m' - R m + C (t - t') + C e * X) := by
    simp only [D, C_0, add_zero, comp_X, C_sub]; ring
  rw [hD] at h0
  have hi := (mul_eq_zero.mp h0).resolve_left X_ne_zero
  have hc : ∀ n, (R m' - R m + C (t - t') + C e * X).coeff n = 0 := fun n => by
    rw [hi, coeff_zero]
  have ht : t' = t := by
    have := hc 0
    simp [R_coeff_lt] at this
    exact (sub_eq_zero.mp this).symm
  have he : e = 0 := by
    have := hc 1
    simpa [R_coeff_lt, coeff_C] using this
  have hm : m' = m := by
    funext j
    have := hc ((j : ℕ) + 2)
    simp [R_coeff, ht, he] at this
    exact sub_eq_zero.mp this
  exact h (by rw [ht, he, hm])

lemma D_root {l : ℕ} (m m' : Fin l → F) (t' x y d e : F)
    (h : tag ((x, y) + (d, e)) m' = t') :
    (D m m' (tag (x, y) m) t' d e).eval x = 0 := by
  rw [tag_eq] at h
  have ht := tag_eq (x, y) m
  simp only [Prod.mk_add_mk] at h ht
  simp only [D, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_comp] at *
  rw [← h, ht]
  ring

variable [Fintype F] [DecidableEq F]

/-- **Counting bound.** Whatever the forgery strategy `f` (it sees the tag, knows the message and
may shift the key by any amount), at most `(l+5)·|F|` of the `|F|^2` keys admit a forgery. -/
theorem tag_count {l : ℕ} (hl : ((l + 2 : ℕ) : F) ≠ 0) (m : Fin l → F)
    (f : F → (Fin l → F) × F × (F × F)) :
    #{k : F × F | f (tag k m) ≠ (m, tag k m, 0) ∧
        tag (k + (f (tag k m)).2.2) (f (tag k m)).1 = (f (tag k m)).2.1}
      ≤ (l + 5) * Fintype.card F := by
  classical
  set B : Finset (F × F) := {k : F × F | f (tag k m) ≠ (m, tag k m, 0) ∧
        tag (k + (f (tag k m)).2.2) (f (tag k m)).1 = (f (tag k m)).2.1} with hB
  let Dt : F → F[X] := fun t => D m (f t).1 t (f t).2.1 (f t).2.2.1 (f t).2.2.2
  let Z : Finset (F × F) := (univ : Finset F).image fun y => (0, y)
  let W : Finset (F × F) := univ.biUnion fun t =>
    (if f t = (m, t, 0) then ∅ else (Dt t).roots.toFinset).image fun x => (t, x)
  have hW : #W ≤ (l + 4) * Fintype.card F := by
    refine card_biUnion_le.trans ?_
    calc ∑ t : F, _ ≤ ∑ _t : F, (l + 4) := by
          refine Finset.sum_le_sum fun t _ => card_image_le.trans ?_
          split_ifs
          · simp
          · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (D_natDegree ..))
      _ = _ := by simp [mul_comm]
  have hsplit : B ⊆ Z ∪ (B.filter fun k => k.1 ≠ 0) := by
    intro k hk
    by_cases h : k.1 = 0
    · refine mem_union_left _ (mem_image.mpr ⟨k.2, mem_univ _, ?_⟩)
      exact Prod.ext h.symm rfl
    · exact mem_union_right _ (mem_filter.mpr ⟨hk, h⟩)
  have hmain : #(B.filter fun k => k.1 ≠ 0) ≤ #W := by
    refine card_le_card_of_injOn (fun k => (tag k m, k.1)) ?_ ?_
    · rintro ⟨x, y⟩ hk
      obtain ⟨hkB, -⟩ := mem_filter.mp hk
      obtain ⟨hne, hv⟩ := (mem_filter.mp hkB).2
      refine mem_biUnion.mpr ⟨tag (x, y) m, mem_univ _, mem_image.mpr ⟨x, ?_, rfl⟩⟩
      rw [ite_eq_right hne]
      have h0 : Dt (tag (x, y) m) ≠ 0 := D_ne_zero hl _ _ _ _ _ _ hne
      rw [Multiset.mem_toFinset, mem_roots h0]
      exact D_root _ _ _ _ _ _ _ hv
    · rintro ⟨x, y⟩ hk ⟨x', y'⟩ hk' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have hx : x ≠ 0 := (mem_filter.mp hk).2
      simp only [tag] at h1
      have : x * y = x * y' := by linear_combination h1
      rw [mul_left_cancel₀ hx this]
  have hZ : #Z ≤ Fintype.card F := card_image_le
  calc #B ≤ #(Z ∪ B.filter fun k => k.1 ≠ 0) := card_le_card hsplit
    _ ≤ #Z + #(B.filter fun k => k.1 ≠ 0) := card_union_le _ _
    _ ≤ Fintype.card F + (l + 4) * Fintype.card F := add_le_add hZ (hmain.trans hW)
    _ = (l + 5) * Fintype.card F := by ring

end Tag

end corePart

/-! ## Part 2. The robust one-time game -/

section macPart

open Finset
open scoped Classical
noncomputable section MacGame

/-- An attacker of the robust one-time game, with its coins fixed. It picks the message and the
corrupted key part, sees the tag, then makes verification queries `(message, tag, corrupted key)`,
each chosen from the tag and the previous verification answers. The query after the last one is the
final forgery. -/
structure MacAdv (Cc M T : Type*) where
  msg : M
  key : Cc
  next : T → List Bool → M × T × Cc

variable {H Cc M T : Type*}

/-- Verification by recomputation, with the honest key `h` and the attacker's key part. -/
def ver (mac : H → Cc → M → T) (h : H) (q : M × T × Cc) : Bool := decide (mac h q.2.2 q.1 = q.2.1)

/-- The answers of the verification oracle to the first `i` queries. -/
def answers (mac : H → Cc → M → T) (A : MacAdv Cc M T) (h : H) : ℕ → List Bool
  | 0 => []
  | i + 1 => answers mac A h i ++ [ver mac h (A.next (mac h A.key A.msg) (answers mac A h i))]

/-- The attacker wins: after `Q` verification queries it outputs a valid pair `(m', τ') ≠ (m*, τ*)`. -/
def Wins (mac : H → Cc → M → T) (A : MacAdv Cc M T) (Q : ℕ) (h : H) : Prop :=
  let q := A.next (mac h A.key A.msg) (answers mac A h Q)
  ver mac h q = true ∧ (q.1, q.2.1) ≠ (A.msg, mac h A.key A.msg)

/-- Winning probability over a uniform honest key. -/
def forgeProb [Fintype H] (mac : H → Cc → M → T) (A : MacAdv Cc M T) (Q : ℕ) : ℝ :=
  (#{h : H | Wins mac A Q h} : ℝ) / Fintype.card H

/-- **Robust one-time strong unforgeability** of a two-key MAC. The bound has to hold when the
attacker controls key 1 and when it controls key 2, and the attacker is computationally unbounded. -/
def RobustOTsEUF {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂]
    (mac : K₁ → K₂ → M → T) (Q : ℕ) (ε : ℝ) : Prop :=
  (∀ A : MacAdv K₁ M T, forgeProb (fun k₂ k₁ m => mac k₁ k₂ m) A Q ≤ ε) ∧
  (∀ A : MacAdv K₂ M T, forgeProb mac A Q ≤ ε)

/-- The event that the one-shot query `q` is a forgery: accepted and not an exact replay. -/
def Forged (mac : H → Cc → M → T) (m : M) (c : Cc) (h : H) (q : M × T × Cc) : Prop :=
  q ≠ (m, mac h c m, c) ∧ mac h q.2.2 q.1 = q.2.1

/-- Simulated answers: accept exact replays only. -/
def simAns (A : MacAdv Cc M T) (τ : T) : ℕ → List Bool
  | 0 => []
  | i + 1 => simAns A τ i ++ [decide (A.next τ (simAns A τ i) = (A.msg, τ, A.key))]

lemma answers_eq_sim (mac : H → Cc → M → T) (A : MacAdv Cc M T) (h : H) (i : ℕ)
    (hE : ∀ j < i, ¬ Forged mac A.msg A.key h
      (A.next (mac h A.key A.msg) (simAns A (mac h A.key A.msg) j))) :
    answers mac A h i = simAns A (mac h A.key A.msg) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi := ih fun j hj => hE j (by omega)
    simp only [answers, simAns, hi]
    congr 2
    have := hE i (by omega)
    simp only [Forged, not_and] at this
    by_cases hq : A.next (mac h A.key A.msg) (simAns A (mac h A.key A.msg) i)
        = (A.msg, mac h A.key A.msg, A.key)
    · rw [hq]; simp [ver]
    · simp only [ver, hq, decide_false, decide_eq_false_iff_not]
      exact this hq

/-- From one-shot forgeries to adaptive verification queries. -/
lemma card_wins_le [Fintype H] (mac : H → Cc → M → T) (A : MacAdv Cc M T) (Q B : ℕ)
    (h1 : ∀ f : T → M × T × Cc,
      #{h : H | Forged mac A.msg A.key h (f (mac h A.key A.msg))} ≤ B) :
    #{h : H | Wins mac A Q h} ≤ (Q + 1) * B := by
  have hsub : ({h : H | Wins mac A Q h} : Finset H) ⊆ (range (Q + 1)).biUnion fun j =>
      ({h : H | Forged mac A.msg A.key h
        ((fun τ => A.next τ (simAns A τ j)) (mac h A.key A.msg))} : Finset H) := by
    intro h hw
    simp only [mem_filter, mem_univ, true_and] at hw
    by_contra hcon
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, not_exists, not_and] at hcon
    have hs := answers_eq_sim mac A h Q fun j hj => hcon j (by omega)
    obtain ⟨hv, hne⟩ := hw
    rw [hs] at hv hne
    refine hcon Q (by omega) ⟨?_, by simpa [ver] using hv⟩
    intro he
    rw [he] at hne
    exact hne rfl
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ j ∈ range (Q + 1), B := card_biUnion_le.trans
        (sum_le_sum fun j _ => h1 fun τ => A.next τ (simAns A τ j))
    _ = _ := by simp

/-- The two-key MAC of this file: add (XOR, in characteristic 2) the keys, then apply `tag`. -/
def xtag {F : Type*} [Field F] {l : ℕ} (k₁ k₂ : F × F) (m : Fin l → F) : F := tag (k₁ + k₂) m

variable {F : Type*} [Field F] [Fintype F]

lemma xtag_oneShot {l : ℕ} (hl : ((l + 2 : ℕ) : F) ≠ 0) (m : Fin l → F) (c : F × F)
    (f : F → (Fin l → F) × F × (F × F)) :
    #{h : F × F | Forged xtag m c h (f (xtag h c m))} ≤ (l + 5) * Fintype.card F := by
  refine le_trans ?_ (tag_count hl m fun τ => ((f τ).1, (f τ).2.1, (f τ).2.2 - c))
  refine card_le_card_of_injOn (fun h => h + c) ?_ fun a _ b _ hab => add_right_cancel hab
  intro h hh
  obtain ⟨hne, hv⟩ := (mem_filter.mp hh).2
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
  · intro he
    apply hne
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    exact Prod.ext h1 (Prod.ext h2 (sub_eq_zero.mp h3))
  · simp only [xtag] at hv ⊢
    rw [show h + c + ((f (tag (h + c) m)).2.2 - c) = h + (f (tag (h + c) m)).2.2 by abel]
    exact hv

/-- **The open question of Hövelmanns–Planken–Schaffner–Verschoor, answered: yes.**
An explicit two-key MAC with keys in `F²`, tags in `F` and messages in `F^l` is robust one-time
strongly unforgeable with no computational assumption. -/
theorem xtag_robust {l : ℕ} (hl : ((l + 2 : ℕ) : F) ≠ 0) (Q : ℕ) :
    RobustOTsEUF (xtag : F × F → F × F → (Fin l → F) → F) Q
      ((Q + 1) * (l + 5) / Fintype.card F) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have key : ∀ A : MacAdv (F × F) (Fin l → F) F,
      forgeProb (xtag : F × F → F × F → (Fin l → F) → F) A Q
        ≤ (Q + 1) * (l + 5) / Fintype.card F := by
    intro A
    have h := card_wins_le (xtag : F × F → F × F → (Fin l → F) → F) A Q _
      (fun f => xtag_oneShot hl A.msg A.key f)
    rw [forgeProb, Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (by positivity) hq]
    have h' : (#{h : F × F | Wins (xtag : F × F → F × F → (Fin l → F) → F) A Q h} : ℝ)
        ≤ (Q + 1) * ((l + 5) * Fintype.card F) := by exact_mod_cast h
    nlinarith
  refine ⟨fun A => ?_, key⟩
  have : (fun k₂ k₁ m => xtag k₁ k₂ m : F × F → F × F → (Fin l → F) → F) = xtag := by
    funext a b m; simp only [xtag, add_comm]
  rw [this]; exact key A

/-- Existence at every security level, on bit strings: for odd `l`, over `GF(2^r)` with `r` large,
the success probability is as small as desired. -/
theorem exists_robust (l Q : ℕ) (hl : Odd l) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ _ : Fintype (GaloisField 2 r),
      RobustOTsEUF (xtag : GaloisField 2 r × GaloisField 2 r →
        GaloisField 2 r × GaloisField 2 r → (Fin l → GaloisField 2 r) → GaloisField 2 r) Q ε := by
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (((Q : ℝ) + 1) * (l + 5) / ε)
  refine ⟨r₀ + 1, fun r hr _ => ?_⟩
  have hl2 : ((l + 2 : ℕ) : GaloisField 2 r) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (GaloisField 2 r) 2]
    have := hl; rw [Nat.odd_iff] at this; omega
  have hcard : (Fintype.card (GaloisField 2 r) : ℝ) = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r (by omega)]; push_cast; rfl
  have hb : ((Q : ℝ) + 1) * (l + 5) / Fintype.card (GaloisField 2 r) ≤ ε := by
    rw [hcard, div_le_iff₀ (by positivity)]
    have h1 : (r : ℝ) < 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (r₀ : ℝ) ≤ r := by exact_mod_cast (by omega : r₀ ≤ r)
    rw [div_lt_iff₀ hε] at hr₀
    nlinarith
  obtain ⟨h1, h2⟩ := xtag_robust (F := GaloisField 2 r) (l := l) hl2 Q
  exact ⟨fun A => (h1 A).trans hb, fun A => (h2 A).trans hb⟩

/-! ### The three constructions proposed earlier are broken with probability one -/

lemma forgeProb_eq_one [Fintype H] [Nonempty H] (mac : H → Cc → M → T) (A : MacAdv Cc M T) (Q : ℕ)
    (h : ∀ k, Wins mac A Q k) : forgeProb mac A Q = 1 := by
  rw [forgeProb, filter_true_of_mem fun k _ => h k, card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

/-- Concatenating two MACs is not robust. -/
theorem concat_broken {K₁ K₂ T₁ T₂ : Type*} [Fintype K₁] [Nonempty K₁]
    (M₁ : K₁ → M → T₁) (M₂ : K₂ → M → T₂) (m : M) (c c' : K₂) (hc : M₂ c' m ≠ M₂ c m) (Q : ℕ) :
    ∃ A : MacAdv K₂ M (T₁ × T₂), forgeProb (fun k₁ k₂ m => (M₁ k₁ m, M₂ k₂ m)) A Q = 1 := by
  refine ⟨⟨m, c, fun τ _ => (m, (τ.1, M₂ c' m), c')⟩, forgeProb_eq_one _ _ _ fun k => ?_⟩
  simp [Wins, ver, hc]

/-- XOR-aggregating two MACs is not robust. -/
theorem xorAggregate_broken {K₁ K₂ T : Type*} [AddCommGroup T] [Fintype K₁] [Nonempty K₁]
    (M₁ : K₁ → M → T) (M₂ : K₂ → M → T) (m : M) (c c' : K₂) (hc : M₂ c' m ≠ M₂ c m) (Q : ℕ) :
    ∃ A : MacAdv K₂ M T, forgeProb (fun k₁ k₂ m => M₁ k₁ m + M₂ k₂ m) A Q = 1 := by
  refine ⟨⟨m, c, fun τ _ => (m, τ - M₂ c m + M₂ c' m, c')⟩, forgeProb_eq_one _ _ _ fun k => ?_⟩
  simp [Wins, ver, hc]

/-- Adding Carter–Wegman keys, `(a₁+a₂)m + (b₁+b₂)`, is not robust. -/
theorem carterWegman_broken (Q : ℕ) :
    ∃ A : MacAdv (F × F) F F, forgeProb
      (fun (k₁ k₂ : F × F) (m : F) => (k₁.1 + k₂.1) * m + (k₁.2 + k₂.2)) A Q = 1 := by
  refine ⟨⟨0, (0, 0), fun τ _ => (0, τ + 1, (0, 1))⟩, forgeProb_eq_one _ _ _ fun k => ?_⟩
  simp [Wins, ver]

end MacGame

end macPart

/-! ## Part 3. Combiners under a fully corrupted component -/

section combPart

open Finset
open scoped Classical
noncomputable section Combiner

/-- What an endpoint is given in one key-derivation attempt: a transcript, a tag, and the key share
and MAC key delivered for the corrupted component (e.g. by a compromised KMS or relay). -/
structure Attempt (S Cc Tr T : Type*) where
  tr : Tr
  tagv : T
  share : S
  mkey : Cc

/-- An attacker that fully controls one component, with its coins fixed. It chooses the transcript
and the corrupted key used by the first endpoint, sees the tag and the real-or-random session key,
and then makes adaptive attempts at the other endpoint. Each attempt may deliver a different
corrupted key. -/
structure Attacker (S Cc Tr T : Type*) where
  tr : Tr
  share : S
  mkey : Cc
  next : T → S → List (Option S) → Attempt S Cc Tr T
  guess : T → S → List (Option S) → Bool

variable {S H Cc Tr T : Type*} [AddCommGroup S]

/-- The session of the first endpoint, seen as an attempt. -/
def home (g : H → Cc → S → Tr → T) (A : Attacker S Cc Tr T) (k : S × H) : Attempt S Cc Tr T :=
  ⟨A.tr, g k.2 A.mkey (k.1 + A.share) A.tr, A.share, A.mkey⟩

/-- The attempt `q` is a *break*: it is not excluded by `x` (the replay relation), and the endpoint
accepts it. -/
def Breaks (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (k : S × H) (q : Attempt S Cc Tr T) : Prop :=
  ¬ x (home g A k) q ∧ g k.2 q.mkey (k.1 + q.share) q.tr = q.tagv

/-- Answer to an attempt: on acceptance the endpoint's session key `k₁ + k₂` (which the attacker may
reveal, since it belongs to a different session), otherwise an abort. -/
def answer (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (k : S × H) (q : Attempt S Cc Tr T) : Option S :=
  if Breaks g x A k q then some (k.1 + q.share) else none

/-- Transcript of the first `i` answers, when the attacker was shown the key `r`. -/
def view (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (k : S × H) (r : S) : ℕ → List (Option S)
  | 0 => []
  | i + 1 => view g x A k r i ++ [answer g x A k (A.next (home g A k).tagv r (view g x A k r i))]

/-- The attacker's final guess after `Q` attempts. -/
def out (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) (k : S × H) (r : S) : Bool :=
  A.guess (home g A k).tagv r (view g x A k r Q)

variable [Fintype S] [Fintype H]

/-- Probability of answering 1 when shown the real session key. -/
def pReal (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) : ℝ :=
  (#{k : S × H | out g x A Q k (k.1 + A.share) = true} : ℝ) / (Fintype.card S * Fintype.card H)

/-- Probability of answering 1 when shown an independent uniform key. -/
def pRand (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) : ℝ :=
  (#{p : (S × H) × S | out g x A Q p.1 p.2 = true} : ℝ)
    / (Fintype.card S * Fintype.card H * Fintype.card S)

/-- Distinguishing advantage. -/
def adv (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) : ℝ := |pReal g x A Q - pRand g x A Q|

/-- `N` bounds the number of honest keys for which a one-shot strategy breaks the combiner. -/
def OneShot (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (N : ℕ) : Prop :=
  ∀ f : T → S → Attempt S Cc Tr T,
    #{k : S × H | Breaks g x A k (f (home g A k).tagv (k.1 + A.share))} ≤ N

/-- The tag carries no information on the session key. -/
def Hiding (g : H → Cc → S → Tr → T) : Prop :=
  ∀ c t τ (K K' : S), #{h : H | g h c K t = τ} = #{h : H | g h c K' t = τ}

/-- The output if every attempt were rejected. -/
def idealOut (A : Attacker S Cc Tr T) (Q : ℕ) (τ : T) (r : S) : Bool :=
  A.guess τ r (List.replicate Q none)

omit [Fintype S] [Fintype H] in
lemma view_eq (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (k : S × H) (r : S) (i : ℕ)
    (h : ∀ j < i, ¬ Breaks g x A k (A.next (home g A k).tagv r (List.replicate j none))) :
    view g x A k r i = List.replicate i none := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [view, ih fun j hj => h j (by omega), answer, ite_eq_right (h i (by omega)),
      List.replicate_succ']

/-- The keys on which the real run can deviate from the all-rejected run. -/
def badSet (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) (r : S → S) : Finset (S × H) :=
  (range Q).biUnion fun j =>
    {k : S × H | Breaks g x A k (A.next (home g A k).tagv (r k.1) (List.replicate j none))}

lemma out_eq (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) (r : S → S) (k : S × H) (hk : k ∉ badSet g x A Q r) :
    out g x A Q k (r k.1) = idealOut A Q (home g A k).tagv (r k.1) := by
  simp only [badSet, mem_biUnion, mem_range, mem_filter, mem_univ, true_and, not_exists,
    not_and] at hk
  rw [out, idealOut, view_eq g x A k _ Q fun j hj => hk j hj]

omit [Fintype S] [Fintype H] in
lemma card_filter_le_add {α : Type*} [Fintype α] (P R : α → Prop)
    [DecidablePred P] [DecidablePred R] (B : Finset α)
    (h : ∀ a, a ∉ B → (P a ↔ R a)) : #{a | P a} ≤ #{a | R a} + #B := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro a ha
  by_cases hB : a ∈ B
  · exact mem_union_right _ hB
  · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (h a hB).mp (mem_filter.mp ha).2⟩)

omit [Fintype S] [Fintype H] in
lemma abs_card_sub_le {α : Type*} [Fintype α] (P R : α → Prop)
    [DecidablePred P] [DecidablePred R] (B : Finset α)
    (h : ∀ a, a ∉ B → (P a ↔ R a)) : |(#{a | P a} : ℝ) - #{a | R a}| ≤ #B := by
  have h1 := card_filter_le_add P R B h
  have h2 := card_filter_le_add R P B fun a ha => (h a ha).symm
  rw [abs_le]
  constructor
  · have : (#{a | R a} : ℝ) ≤ #{a | P a} + #B := by exact_mod_cast h2
    linarith
  · have : (#{a | P a} : ℝ) ≤ #{a | R a} + #B := by exact_mod_cast h1
    linarith

lemma ideal_count (g : H → Cc → S → Tr → T) (hg : Hiding g) (A : Attacker S Cc Tr T) (Q : ℕ) :
    #{p : (S × H) × S | idealOut A Q (home g A p.1).tagv p.2 = true}
      = Fintype.card S * #{k : S × H | idealOut A Q (home g A k).tagv (k.1 + A.share) = true} := by
  -- for a fixed shown key `r`, the number of `h` with positive guess does not depend on the key
  have key : ∀ K K' r : S, #{h : H | idealOut A Q (g h A.mkey K A.tr) r = true}
      = #{h : H | idealOut A Q (g h A.mkey K' A.tr) r = true} := by
    intro K K' r
    have e : ∀ K : S, #{h : H | idealOut A Q (g h A.mkey K A.tr) r = true}
        = ∑ τ ∈ (univ.image fun p : H × S => g p.1 A.mkey p.2 A.tr).filter
            (fun τ => idealOut A Q τ r = true), #{h : H | g h A.mkey K A.tr = τ} := by
      intro K
      rw [card_eq_sum_card_fiberwise (f := fun h => g h A.mkey K A.tr)
        (t := (univ.image fun p : H × S => g p.1 A.mkey p.2 A.tr).filter
            (fun τ => idealOut A Q τ r = true))]
      · refine sum_congr rfl fun τ hτ => ?_
        congr 1
        ext h
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨(mem_filter.mp hτ).2, rfl⟩
      · intro h hh
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_image.mpr ⟨(h, K), mem_univ _, rfl⟩, ?_⟩)
        exact (mem_filter.mp hh).2
    rw [e K, e K']
    exact sum_congr rfl fun τ _ => hg _ _ _ _ _
  have hL : #{p : (S × H) × S | idealOut A Q (home g A p.1).tagv p.2 = true}
      = ∑ s : S, ∑ r : S, #{h : H | idealOut A Q (g h A.mkey (s + A.share) A.tr) r = true} := by
    rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [card_filter]
    rfl
  have hR : #{k : S × H | idealOut A Q (home g A k).tagv (k.1 + A.share) = true}
      = ∑ r : S, #{h : H | idealOut A Q (g h A.mkey r A.tr) r = true} := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.addRight A.share) _ _ fun s => ?_
    rw [card_filter]
    rfl
  rw [hL, hR]
  have : ∀ s : S, ∑ r : S, #{h : H | idealOut A Q (g h A.mkey (s + A.share) A.tr) r = true}
      = ∑ r : S, #{h : H | idealOut A Q (g h A.mkey r A.tr) r = true} :=
    fun s => sum_congr rfl fun r _ => key _ _ _
  simp only [this, sum_const, card_univ, smul_eq_mul]

lemma badSet_card (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q N : ℕ) (hN : OneShot g x A N) (r : S → S)
    (hr : r = (fun s => s + A.share) ∨ ∃ a, r = fun _ => a) : #(badSet g x A Q r) ≤ Q * N := by
  have h1 : ∀ j ∈ range Q, #{k : S × H | Breaks g x A k
      (A.next (home g A k).tagv (r k.1) (List.replicate j none))} ≤ N := by
    intro j _
    rcases hr with rfl | ⟨a, rfl⟩
    · exact hN (fun τ K => A.next τ K (List.replicate j none))
    · exact hN (fun τ _ => A.next τ a (List.replicate j none))
  have h2 := card_biUnion_le_card_mul (range Q) (fun j => ({k : S × H | Breaks g x A k
      (A.next (home g A k).tagv (r k.1) (List.replicate j none))} : Finset (S × H))) N h1
  rw [card_range] at h2
  exact h2

/-- **Sufficiency.** If the tag hides the session key and one-shot forgeries succeed for at most `N`
of the honest keys, the combiner keeps the guarantee of the honest component: the advantage of any
unbounded attacker controlling the other component is at most `2 Q N / #keys`. -/
theorem adv_le [Nonempty H] (g : H → Cc → S → Tr → T) (hg : Hiding g)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (A : Attacker S Cc Tr T) (Q N : ℕ)
    (hN : OneShot g x A N) :
    adv g x A Q ≤ 2 * (Q * N) / (Fintype.card S * Fintype.card H) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have b1 : #(badSet g x A Q fun s => s + A.share) ≤ Q * N :=
    badSet_card g x A Q N hN (fun s => s + A.share) (Or.inl rfl)
  have b2 : ∀ r : S, #(badSet g x A Q fun _ => r) ≤ Q * N := fun r =>
    badSet_card g x A Q N hN (fun _ => r) (Or.inr ⟨r, rfl⟩)
  have c1 := abs_card_sub_le (fun k : S × H => out g x A Q k (k.1 + A.share) = true)
    (fun k : S × H => idealOut A Q (home g A k).tagv (k.1 + A.share) = true)
    (badSet g x A Q fun s => s + A.share)
    (fun k hk => by rw [out_eq g x A Q (fun s => s + A.share) k hk])
  let B : Finset ((S × H) × S) := univ.biUnion fun r : S =>
    (badSet g x A Q fun _ => r).image fun k => (k, r)
  have hB : #B ≤ Fintype.card S * (Q * N) := by
    have := card_biUnion_le_card_mul (univ : Finset S)
      (fun r : S => (badSet g x A Q fun _ => r).image fun k => (k, r)) (Q * N)
      (fun r _ => card_image_le.trans (b2 r))
    rwa [card_univ] at this
  have c2 := abs_card_sub_le (fun p : (S × H) × S => out g x A Q p.1 p.2 = true)
    (fun p : (S × H) × S => idealOut A Q (home g A p.1).tagv p.2 = true) B
    (fun p hp => by
      have hp' : p.1 ∉ badSet g x A Q fun _ => p.2 := fun hb =>
        hp (mem_biUnion.mpr ⟨p.2, mem_univ _, mem_image.mpr ⟨p.1, hb, rfl⟩⟩)
      rw [out_eq g x A Q (fun _ => p.2) p.1 hp'])
  rw [ideal_count g hg A Q, Nat.cast_mul] at c2
  generalize #{k : S × H | idealOut A Q (home g A k).tagv (k.1 + A.share) = true} = I at c1 c2
  have h1 : |(#{k : S × H | out g x A Q k (k.1 + A.share) = true} : ℝ) - I| ≤ Q * N :=
    c1.trans (by have := (Nat.cast_le (α := ℝ)).mpr b1; rwa [Nat.cast_mul] at this)
  have h2 : |(#{p : (S × H) × S | out g x A Q p.1 p.2 = true} : ℝ) - Fintype.card S * I|
      ≤ Fintype.card S * (Q * N) :=
    c2.trans (by
      have := (Nat.cast_le (α := ℝ)).mpr hB
      rwa [Nat.cast_mul, Nat.cast_mul] at this)
  have e : pReal g x A Q - pRand g x A Q
      = ((#{k : S × H | out g x A Q k (k.1 + A.share) = true} : ℝ) - I)
          / (Fintype.card S * Fintype.card H)
        - ((#{p : (S × H) × S | out g x A Q p.1 p.2 = true} : ℝ) - Fintype.card S * I)
          / (Fintype.card S * Fintype.card H * Fintype.card S) := by
    rw [pReal, pRand]; field_simp; ring
  rw [adv, e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card S * Fintype.card H),
    abs_of_pos (by positivity : (0 : ℝ) < Fintype.card S * Fintype.card H * Fintype.card S)]
  calc _ ≤ (Q * N : ℝ) / (Fintype.card S * Fintype.card H)
        + (Fintype.card S * (Q * N)) / (Fintype.card S * Fintype.card H * Fintype.card S) := by
          gcongr
    _ = _ := by field_simp; ring

/-- **Necessity.** A one-shot forgery strategy that works for `N` honest keys gives a single-attempt
attacker with advantage exactly `(1 - 1/|S|) · N / #keys`. -/
theorem adv_of_forgery [Nonempty H] (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (t : Tr) (s : S) (c : Cc) (f : T → S → Attempt S Cc Tr T) :
    ∃ A : Attacker S Cc Tr T, A.tr = t ∧ A.share = s ∧ A.mkey = c ∧
      adv g x A 1 = (1 - 1 / (Fintype.card S : ℝ)) *
        (#{k : S × H | Breaks g x A k (f (home g A k).tagv (k.1 + A.share))}
          / (Fintype.card S * Fintype.card H)) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  let A : Attacker S Cc Tr T := ⟨t, s, c, fun τ r _ => f τ r, fun τ r l =>
    decide (∃ a, l = [some a] ∧ a - (f τ r).share + s = r)⟩
  have hout : ∀ k r, out g x A 1 k r = true ↔
      Breaks g x A k (f (home g A k).tagv r) ∧ k.1 + s = r := by
    intro k r
    simp only [out, view, A, List.nil_append, decide_eq_true_eq, answer]
    split_ifs with hb
    · simp [hb]
    · simp [hb]
  refine ⟨A, rfl, rfl, rfl, ?_⟩
  set N := #{k : S × H | Breaks g x A k (f (home g A k).tagv (k.1 + A.share))} with hN
  have h1 : #{k : S × H | out g x A 1 k (k.1 + A.share) = true} = N := by
    rw [hN]; congr 1; ext k
    simp only [mem_filter, mem_univ, true_and, hout]
    exact and_iff_left rfl
  have h2 : #{p : (S × H) × S | out g x A 1 p.1 p.2 = true} = N := by
    rw [hN]
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨k, r⟩ hp
      obtain ⟨hb, hr⟩ := (hout k r).mp (mem_filter.mp hp).2
      simp only [mem_filter, mem_univ, true_and]
      change Breaks g x A k (f (home g A k).tagv (k.1 + s))
      rw [hr]; exact hb
    · rintro ⟨k, r⟩ hp ⟨k', r'⟩ hp' h
      have hk : k = k' := h
      subst hk
      have := ((hout k r).mp (mem_filter.mp hp).2).2
      have := ((hout k r').mp (mem_filter.mp hp').2).2
      simp_all
    · intro k hk
      refine ⟨(k, k.1 + s), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, hout] at hk ⊢
      exact ⟨hk, trivial⟩
  rw [adv, pReal, pRand, h1, h2]
  have hS1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have e : (N : ℝ) / (Fintype.card S * Fintype.card H)
      - N / (Fintype.card S * Fintype.card H * Fintype.card S)
      = (1 - 1 / (Fintype.card S : ℝ)) * (N / (Fintype.card S * Fintype.card H)) := by
    field_simp
  rw [e, abs_of_nonneg]
  refine mul_nonneg ?_ (by positivity)
  rw [sub_nonneg, div_le_one hS]; exact hS1

end Combiner

end combPart

/-! ## Part 4. Which combiners keep the guarantee -/

section instPart

open Finset
open scoped Classical
noncomputable section Instances

/-- *Full* replay relation: only the exact delivery used by the first endpoint is excluded. Two
endpoints that end up with different keys are different sessions, so the attacker may reveal one. -/
def sameDelivery {S Cc Tr T : Type*} (a b : Attempt S Cc Tr T) : Prop := b = a

lemma attempt_ext {S Cc Tr T : Type*} {a : Attempt S Cc Tr T} {tr : Tr} {tv : T} {sh : S} {mk : Cc}
    (h1 : a.tr = tr) (h2 : a.tagv = tv) (h3 : a.share = sh) (h4 : a.mkey = mk) :
    a = ⟨tr, tv, sh, mk⟩ := by
  cases a; simp_all

/-- *Transcript* replay relation: every attempt with the same transcript and tag is excluded,
whatever key was delivered (the matching-transcript notion of CK-style models, and the winning
condition of the robust one-time game). -/
def sameTranscript {S Cc Tr T : Type*} (a b : Attempt S Cc Tr T) : Prop :=
  b.tr = a.tr ∧ b.tagv = a.tagv

/-! ### Positive result: XOR, then MAC the transcript *and the session key* under the XORed key -/

variable {F : Type*} [Field F]

/-- The combiner `XtK`. Each component supplies a share in `F^r` and a MAC key in `F²`. The session
key is the sum of the shares, and the tag authenticates transcript and session key under the sum of
the MAC keys. Over `GF(2^n)` every sum is an XOR. -/
def xtk {l r : ℕ} (h c : F × F) (K : Fin r → F) (t : Fin l → F) : F := tag (h + c) (Fin.append t K)

/-- The two components play symmetric roles. -/
theorem xtk_symm {l r : ℕ} (h c : F × F) (K : Fin r → F) (t : Fin l → F) :
    xtk h c K t = xtk c h K t := by rw [xtk, xtk, add_comm h c]

lemma tag_zero {l : ℕ} (y : F) (m : Fin l → F) : tag (0, y) m = 0 := by simp [tag]

lemma tag_split {l : ℕ} (x y : F) (m : Fin l → F) : tag (x, y) m = x * y + tag (x, 0) m := by
  simp [tag]; ring

omit [Field F] in
lemma append_inj {l r : ℕ} {t t' : Fin l → F} {K K' : Fin r → F}
    (h : Fin.append t K = Fin.append t' K') : t = t' ∧ K = K' := by
  constructor
  · funext i; simpa using congrFun h (Fin.castAdd r i)
  · funext i; simpa using congrFun h (Fin.natAdd l i)

variable [Fintype F]

lemma xtk_hiding_le {l r : ℕ} (c : F × F) (t : Fin l → F) (τ : F) (K K' : Fin r → F) :
    #{h : F × F | xtk h c K t = τ} ≤ #{h : F × F | xtk h c K' t = τ} := by
  refine card_le_card_of_injOn (fun h => (h.1, h.2 +
    (tag (h.1 + c.1, 0) (Fin.append t K) - tag (h.1 + c.1, 0) (Fin.append t K')) / (h.1 + c.1)))
    ?_ ?_
  · rintro ⟨a, b⟩ hh
    have hh := (mem_filter.mp hh).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    obtain ⟨c₁, c₂⟩ := c
    simp only [xtk, Prod.mk_add_mk] at hh ⊢
    by_cases hx : a + c₁ = 0
    · rw [hx, tag_zero] at hh ⊢; exact hh
    · rw [tag_split] at hh ⊢
      rw [← hh]; field_simp; ring
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [add_right_cancel h]

lemma xtk_hiding {l r : ℕ} :
    Hiding (xtk : F × F → F × F → (Fin r → F) → (Fin l → F) → F) :=
  fun c t τ K K' => le_antisymm (xtk_hiding_le c t τ K K') (xtk_hiding_le c t τ K' K)

lemma xtk_oneShot {l r : ℕ} (hl : ((l + r + 2 : ℕ) : F) ≠ 0)
    (A : Attacker (Fin r → F) (F × F) (Fin l → F) F) :
    OneShot xtk sameDelivery A
      (Fintype.card (Fin r → F) * ((l + r + 5) * Fintype.card F)) := by
  intro f
  have hs : ∀ s : Fin r → F, #{h : F × F | Breaks xtk sameDelivery A (s, h)
      (f (home xtk A (s, h)).tagv (s + A.share))} ≤ (l + r + 5) * Fintype.card F := by
    intro s
    let f' : F → (Fin (l + r) → F) × F × (F × F) := fun τ =>
      (Fin.append (f τ (s + A.share)).tr (s + (f τ (s + A.share)).share),
        (f τ (s + A.share)).tagv, (f τ (s + A.share)).mkey - A.mkey)
    refine le_trans ?_ (tag_count hl (Fin.append A.tr (s + A.share)) f')
    refine card_le_card_of_injOn (fun h => h + A.mkey) ?_ fun a _ b _ hab => add_right_cancel hab
    intro h hh
    obtain ⟨hne, hv⟩ := (mem_filter.mp hh).2
    simp only [home, xtk] at hne hv
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
    · intro he
      apply hne
      simp only [f', Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      obtain ⟨h4, h5⟩ := append_inj h1
      have h5 := add_left_cancel h5
      have h3 := sub_eq_zero.mp h3
      unfold sameDelivery
      exact attempt_ext h4 h2 h5 h3
    · simp only [f']
      rw [show h + A.mkey + ((f (tag (h + A.mkey) (Fin.append A.tr (s + A.share)))
        (s + A.share)).mkey - A.mkey) = h + (f (tag (h + A.mkey)
          (Fin.append A.tr (s + A.share))) (s + A.share)).mkey by abel]
      exact hv
  rw [card_filter, Fintype.sum_prod_type]
  calc _ = ∑ s : Fin r → F, #{h : F × F | Breaks xtk sameDelivery A (s, h)
            (f (home xtk A (s, h)).tagv (s + A.share))} := by
        refine sum_congr rfl fun s _ => ?_
        rw [card_filter]
    _ ≤ ∑ _s : Fin r → F, (l + r + 5) * Fintype.card F := sum_le_sum fun s _ => hs s
    _ = _ := by simp

/-- **`XtK` keeps the guarantee of whichever component is honest.** The other component is fully
controlled by a computationally unbounded attacker, who picks the delivered share and MAC key afresh
for every delivery. The real session key cannot be told from a random one with advantage above
`2 Q (l+r+5) / |F|`, where `Q` is the number of attempts at the other endpoint. -/
theorem xtk_secure {l r : ℕ} (hl : ((l + r + 2 : ℕ) : F) ≠ 0)
    (A : Attacker (Fin r → F) (F × F) (Fin l → F) F) (Q : ℕ) :
    adv xtk sameDelivery A Q ≤ 2 * Q * (l + r + 5) / Fintype.card F := by
  refine (adv_le xtk xtk_hiding sameDelivery A Q _ (xtk_oneShot hl A)).trans (le_of_eq ?_)
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hS : (Fintype.card (Fin r → F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.card_prod]
  push_cast
  field_simp

/-! ### Negative results: combiners that lose the guarantee with a single attempt -/

variable {S H Cc Tr T : Type*} [AddCommGroup S] [Fintype S] [Fintype H] [Nonempty H]

/-- If some strategy always breaks the combiner, one attempt gives advantage `1 - 1/|S|`. -/
lemma adv_of_always (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (t : Tr) (s : S) (c : Cc)
    (f : T → S → Attempt S Cc Tr T)
    (h : ∀ A : Attacker S Cc Tr T, A.tr = t → A.share = s → A.mkey = c →
      ∀ k, Breaks g x A k (f (home g A k).tagv (k.1 + A.share))) :
    ∃ A : Attacker S Cc Tr T, adv g x A 1 = 1 - 1 / (Fintype.card S : ℝ) := by
  obtain ⟨A, h1, h2, h3, hA⟩ := adv_of_forgery g x t s c f
  refine ⟨A, ?_⟩
  rw [hA, filter_true_of_mem fun k _ => h A h1 h2 h3 k, card_univ, Fintype.card_prod, Nat.cast_mul,
    div_self, mul_one]
  have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_ne_zero hS hH

/-- Plain XOR (no tag) fails. -/
theorem plainXor_broken (t t' : Tr) (ht : t' ≠ t) (c : Cc) :
    ∃ A : Attacker S Cc Tr Unit,
      adv (fun (_ : H) _ _ _ => ()) sameTranscript A 1 = 1 - 1 / (Fintype.card S : ℝ) := by
  refine adv_of_always _ _ t 0 c (fun _ _ => ⟨t', (), 0, c⟩) ?_
  intro A h1 _ _ k
  refine ⟨fun hx => ht ?_, rfl⟩
  have := hx.1
  simpa [home, h1] using this

/-- XOR-then-MAC with two concatenated MACs of the transcript fails. -/
theorem concat_combiner_broken {T₁ T₂ : Type*} (M₁ : H → Tr → T₁) (M₂ : Cc → Tr → T₂) (t : Tr)
    (c c' : Cc) (hc : M₂ c' t ≠ M₂ c t) :
    ∃ A : Attacker S Cc Tr (T₁ × T₂),
      adv (fun (h : H) c _ t => (M₁ h t, M₂ c t)) sameTranscript A 1
        = 1 - 1 / (Fintype.card S : ℝ) := by
  refine adv_of_always _ _ t 0 c (fun τ _ => ⟨t, (τ.1, M₂ c' t), 0, c'⟩) ?_
  intro A h1 _ h3 k
  refine ⟨fun hx => hc ?_, ?_⟩
  · have := congrArg Prod.snd hx.2
    simpa [home, h1, h3] using this
  · simp [home, h1]

/-- XOR-then-MAC with two XOR-aggregated MACs of the transcript fails. -/
theorem xorAggregate_combiner_broken {T : Type*} [AddCommGroup T] (M₁ : H → Tr → T)
    (M₂ : Cc → Tr → T) (t : Tr) (c c' : Cc) (hc : M₂ c' t ≠ M₂ c t) :
    ∃ A : Attacker S Cc Tr T,
      adv (fun (h : H) c _ t => M₁ h t + M₂ c t) sameTranscript A 1
        = 1 - 1 / (Fintype.card S : ℝ) := by
  refine adv_of_always _ _ t 0 c (fun τ _ => ⟨t, τ - M₂ c t + M₂ c' t, 0, c'⟩) ?_
  intro A h1 _ h3 k
  refine ⟨fun hx => hc ?_, ?_⟩
  · have := hx.2
    simp only [home, h1, h3] at this
    have e : M₁ k.2 t + M₂ c t - M₂ c t + M₂ c' t = M₁ k.2 t + M₂ c t := this
    rw [add_sub_cancel_right] at e
    exact add_left_cancel e
  · simp [home, h1, h3]

/-- XOR-then-MAC with the Carter–Wegman MAC under added keys fails. -/
theorem carterWegman_combiner_broken :
    ∃ A : Attacker S (F × F) F F,
      adv (fun (h : F × F) c (_ : S) t => (h.1 + c.1) * t + (h.2 + c.2)) sameTranscript A 1
        = 1 - 1 / (Fintype.card S : ℝ) := by
  refine adv_of_always _ _ 0 0 (0, 0) (fun τ _ => ⟨0, τ + 1, 0, (0, 1)⟩) ?_
  intro A h1 _ h3 k
  refine ⟨fun hx => ?_, ?_⟩
  · have := hx.2
    simp [home, h1, h3] at this
  · simp [home, h1, h3]

/-- **Binding the session key is necessary.** Any combiner whose tag does not depend on the session
key fails against per-delivery overrides: the attacker delivers the same MAC key with another share.
Endpoints with equal transcripts then hold different, related keys. -/
theorem tag_must_bind_key [Nontrivial S] [Nonempty Tr] [Nonempty Cc] (g : H → Cc → S → Tr → T)
    (hg : ∀ h c K K' t, g h c K t = g h c K' t) :
    ∃ A : Attacker S Cc Tr T, adv g sameDelivery A 1 = 1 - 1 / (Fintype.card S : ℝ) := by
  obtain ⟨t⟩ := ‹Nonempty Tr›
  obtain ⟨c⟩ := ‹Nonempty Cc›
  obtain ⟨δ, hδ⟩ := exists_ne (0 : S)
  refine adv_of_always g _ t 0 c (fun τ _ => ⟨t, τ, δ, c⟩) ?_
  intro A h1 h2 h3 k
  refine ⟨fun hx => hδ ?_, ?_⟩
  · have := congrArg Attempt.share hx
    simpa [home, h2] using this
  · simp only [home, h1, h3]
    exact hg _ _ _ _ _

end Instances

end instPart

/-! ## Part 5. A compromised KMS serving many sessions -/

section multiPart

open Finset
open scoped Classical
noncomputable section Kms

/-- One move of an attacker that controls a KMS or relay serving `n` sessions. `chal` fixes the
transcript and the corrupted key used by the first endpoint of session `i`; `attempt` makes an attempt
at the other endpoint of session `i`. -/
inductive Act (n : ℕ) (S Cc Tr T : Type*)
  | chal (i : Fin n) (p : Tr × S × Cc)
  | attempt (i : Fin n) (q : Attempt S Cc Tr T)

/-- Responses: tag and real-or-random key of a session, or the outcome of an attempt. -/
inductive Resp (S T : Type*)
  | shown (τ : T) (K : S)
  | key (o : Option S)

/-- An attacker with its coins fixed. Every move depends on all responses so far, across sessions. -/
structure KmsAttacker (n : ℕ) (S Cc Tr T : Type*) where
  step : List (Resp S T) → Act n S Cc Tr T
  guess : List (Resp S T) → Bool

variable {S H Cc Tr T : Type*} {n : ℕ}

/-- Responses so far, and the transcripts and corrupted keys fixed so far. -/
structure St (n : ℕ) (S Cc Tr T : Type*) where
  log : List (Resp S T)
  ch : Fin n → Option (Tr × S × Cc)

/-- One step, for given challenge and attempt oracles. -/
def stepSt (B : KmsAttacker n S Cc Tr T) (cO : Fin n → Tr × S × Cc → Resp S T)
    (tO : Fin n → Tr × S × Cc → Attempt S Cc Tr T → Option S) (σ : St n S Cc Tr T) :
    St n S Cc Tr T :=
  match B.step σ.log with
  | .chal i p => match σ.ch i with
    | none => ⟨σ.log ++ [cO i p], Function.update σ.ch i (some p)⟩
    | some _ => ⟨σ.log ++ [.key none], σ.ch⟩
  | .attempt i q => match σ.ch i with
    | none => ⟨σ.log ++ [.key none], σ.ch⟩
    | some p => ⟨σ.log ++ [.key (tO i p q)], σ.ch⟩

/-- The first `m` steps. -/
def runSt (B : KmsAttacker n S Cc Tr T) (cO : Fin n → Tr × S × Cc → Resp S T)
    (tO : ℕ → Fin n → Tr × S × Cc → Attempt S Cc Tr T → Option S) : ℕ → St n S Cc Tr T
  | 0 => ⟨[], fun _ => none⟩
  | m + 1 => stepSt B cO (tO m) (runSt B cO tO m)

section generic
variable (B : KmsAttacker n S Cc Tr T)

lemma stepSt_some (cO : Fin n → Tr × S × Cc → Resp S T)
    (tO : Fin n → Tr × S × Cc → Attempt S Cc Tr T → Option S) (σ : St n S Cc Tr T) (j : Fin n)
    (p : Tr × S × Cc) (h : σ.ch j = some p) : (stepSt B cO tO σ).ch j = some p := by
  unfold stepSt
  cases hs : B.step σ.log with
  | chal i p' =>
    cases hi : σ.ch i with
    | none =>
      have : j ≠ i := by rintro rfl; rw [h] at hi; cases hi
      simp [hi, Function.update_of_ne this, h]
    | some _ => simpa [hi] using h
  | attempt i q =>
    cases hi : σ.ch i with
    | none => simpa [hi] using h
    | some _ => simpa [hi] using h

lemma runSt_some (cO : Fin n → Tr × S × Cc → Resp S T)
    (tO : ℕ → Fin n → Tr × S × Cc → Attempt S Cc Tr T → Option S) (j : Fin n)
    (p : Tr × S × Cc) {m M : ℕ} (hm : m ≤ M) (h : (runSt B cO tO m).ch j = some p) :
    (runSt B cO tO M).ch j = some p := by
  induction M, hm using Nat.le_induction with
  | base => exact h
  | succ M _ ih => exact stepSt_some B cO (tO M) _ j p ih

/-- Two runs whose oracles agree off session `j` fix the same parameters for session `j`. -/
lemma runSt_params (j : Fin n) (cO cO' : Fin n → Tr × S × Cc → Resp S T)
    (tO tO' : ℕ → Fin n → Tr × S × Cc → Attempt S Cc Tr T → Option S)
    (hc : ∀ i, i ≠ j → cO i = cO' i) (ht : ∀ m i, i ≠ j → tO m i = tO' m i) (m : ℕ) :
    (runSt B cO tO m = runSt B cO' tO' m ∧ (runSt B cO tO m).ch j = none) ∨
      ∃ p, (runSt B cO tO m).ch j = some p ∧ (runSt B cO' tO' m).ch j = some p := by
  induction m with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨he, hn⟩ | ⟨p, h1, h2⟩
    · simp only [runSt]
      rw [← he]
      generalize runSt B cO tO m = σ at hn
      unfold stepSt
      cases hs : B.step σ.log with
      | chal i p' =>
        by_cases hij : i = j
        · subst hij
          refine Or.inr ⟨p', ?_, ?_⟩ <;> simp [hn]
        · left
          cases hi : σ.ch i with
          | none =>
            have : j ≠ i := fun h => hij h.symm
            simp [hi, hc i hij, Function.update_of_ne this, hn]
          | some _ => simp [hi, hn]
      | attempt i q =>
        left
        by_cases hij : i = j
        · subst hij; simp [hn]
        · cases hi : σ.ch i with
          | none => simp [hi, hn]
          | some p => simp [hi, ht m i hij, hn]
    · exact Or.inr ⟨p, stepSt_some B _ _ _ j p h1, stepSt_some B _ _ _ j p h2⟩

/-- A run depends only on the attempt oracle of the steps performed. -/
lemma runSt_congr (cO : Fin n → Tr × S × Cc → Resp S T)
    (tO tO' : ℕ → Fin n → Tr × S × Cc → Attempt S Cc Tr T → Option S) (m : ℕ)
    (h : ∀ i < m, tO i = tO' i) : runSt B cO tO m = runSt B cO tO' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [runSt]
    rw [ih fun i hi => h i (by omega), h m (by omega)]

end generic

variable [AddCommGroup S]

/-- Answer of the other endpoint for a session with parameters `p` and honest key `k`. -/
def answerAt (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (p : Tr × S × Cc) (k : S × H) (q : Attempt S Cc Tr T) : Option S :=
  if ¬ x ⟨p.1, g k.2 p.2.2 (k.1 + p.2.1) p.1, p.2.1, p.2.2⟩ q ∧
      g k.2 q.mkey (k.1 + q.share) q.tr = q.tagv then some (k.1 + q.share) else none

lemma answer_eq_answerAt (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (A : Attacker S Cc Tr T) (k : S × H)
    (q : Attempt S Cc Tr T) : answer g x A k q = answerAt g x (A.tr, A.share, A.mkey) k q := by
  by_cases h : Breaks g x A k q
  · rw [answer, ite_eq_left h, answerAt]
    exact (ite_eq_left h).symm
  · rw [answer, ite_eq_right h, answerAt]
    exact (ite_eq_right h).symm

/-- Challenge oracle: session `i` has honest key `(z i).1` and random key `(z i).2`; `b i` tells
whether the real session key is shown. -/
def chalO (g : H → Cc → S → Tr → T) (z : Fin n → (S × H) × S) (b : Fin n → Bool) (i : Fin n)
    (p : Tr × S × Cc) : Resp S T :=
  .shown (g (z i).1.2 p.2.2 ((z i).1.1 + p.2.1) p.1)
    (if b i = true then (z i).1.1 + p.2.1 else (z i).2)

/-- Attempt oracle. -/
def tryO (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (z : Fin n → (S × H) × S) (_ : ℕ) (i : Fin n) (p : Tr × S × Cc) (q : Attempt S Cc Tr T) :
    Option S := answerAt g x p (z i).1 q

/-- Output of the attacker after `M` moves. -/
def outK (B : KmsAttacker n S Cc Tr T) (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (M : ℕ) (z : Fin n → (S × H) × S)
    (b : Fin n → Bool) : Bool := B.guess (runSt B (chalO g z b) (tryO g x z) M).log

section reduction
variable (B : KmsAttacker n S Cc Tr T) (g : H → Cc → S → Tr → T)
  (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (M : ℕ) (j : Fin n)
  (z : Fin n → (S × H) × S) (b : Fin n → Bool)

/-- Challenge oracle in which session `j` is answered with given values. -/
def simC (τ : T) (K : S) (i : Fin n) (p : Tr × S × Cc) : Resp S T :=
  if i = j then .shown τ K else chalO g z b i p

/-- Attempt oracle in which session `j` is answered from a list. -/
def simT (l : List (Option S)) (m : ℕ) (i : Fin n) (p : Tr × S × Cc) (q : Attempt S Cc Tr T) :
    Option S := if i = j then (l[m]?).getD none else tryO g x z m i p q

/-- Simulation of the multi-session run by an attacker of session `j`. -/
def sim (τ : T) (K : S) (l : List (Option S)) (m : ℕ) : St n S Cc Tr T :=
  runSt B (simC g j z b τ K) (simT g x j z l) m

/-- The single-session attacker against session `j` obtained by simulating all other sessions. -/
def single [Nonempty T] [Nonempty Tr] [Nonempty Cc] : Attacker S Cc Tr T :=
  let p := ((sim B g x j z b (Classical.arbitrary T) 0 [] M).ch j).getD
    (Classical.arbitrary Tr, 0, Classical.arbitrary Cc)
  { tr := p.1
    share := p.2.1
    mkey := p.2.2
    next := fun τ K l =>
      match B.step (sim B g x j z b τ K l l.length).log with
      | .chal _ _ => ⟨p.1, τ, p.2.1, p.2.2⟩
      | .attempt _ q => q
    guess := fun τ K l => B.guess (sim B g x j z b τ K l l.length).log }

lemma single_guess [Nonempty T] [Nonempty Tr] [Nonempty Cc] (τ : T) (K : S) (l : List (Option S)) :
    (single B g x M j z b).guess τ K l = B.guess (sim B g x j z b τ K l l.length).log := rfl

lemma view_length (A : Attacker S Cc Tr T) (k : S × H) (r : S) (m : ℕ) :
    (view g x A k r m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [view, List.length_append, ih]; rfl

/-- The key shown to the attacker of session `j`. -/
def shownKey (A : Attacker S Cc Tr T) : S :=
  if b j = true then (z j).1.1 + A.share else (z j).2

lemma run_eq_sim [Nonempty T] [Nonempty Tr] [Nonempty Cc] (m : ℕ) (hm : m ≤ M) :
    let A := single B g x M j z b
    runSt B (chalO g z b) (tryO g x z) m
      = sim B g x j z b (home g A (z j).1).tagv (shownKey j z b A)
          (view g x A (z j).1 (shownKey j z b A) m) m := by
  intro A
  set τ := (home g A (z j).1).tagv with hτ
  set K := shownKey j z b A with hK
  -- parameters of session `j`, once fixed, are those of `A`
  have params : ∀ m ≤ M, ∀ p, (runSt B (chalO g z b) (tryO g x z) m).ch j = some p →
      p = (A.tr, A.share, A.mkey) := by
    intro m hm p hp
    have hM := runSt_some B _ _ j p hm hp
    have := runSt_params B j (chalO g z b) (simC g j z b (Classical.arbitrary T) 0)
      (tryO g x z) (simT g x j z []) (fun i hi => by funext p; simp [simC, hi])
      (fun m i hi => by funext p q; simp [simT, hi]) M
    rcases this with ⟨-, hn⟩ | ⟨p', h1, h2⟩
    · rw [hM] at hn; cases hn
    · rw [hM] at h1
      obtain rfl := Option.some.inj h1
      have hA : (sim B g x j z b (Classical.arbitrary T) 0 [] M).ch j = some p := h2
      simp only [A, single, hA, Option.getD_some]
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih := ih (by omega)
    have hpre : sim B g x j z b τ K (view g x A (z j).1 K (m + 1)) m
        = sim B g x j z b τ K (view g x A (z j).1 K m) m := by
      refine runSt_congr B _ _ _ m fun i hi => ?_
      funext i' p q
      simp only [simT, view]
      rw [List.getElem?_append_left (by rw [view_length]; exact hi)]
    have hlast : (view g x A (z j).1 K (m + 1))[m]?
        = some (answer g x A (z j).1 (A.next τ K (view g x A (z j).1 K m))) := by
      rw [view, List.getElem?_append_right (by rw [view_length]), view_length]
      simp [hτ]
    change stepSt B _ _ _ = stepSt B _ _ (sim B g x j z b τ K (view g x A (z j).1 K (m + 1)) m)
    rw [hpre, ← ih]
    have hP1 := params (m + 1) hm
    have hP0 := params m (by omega)
    have hnext : ∀ i q, B.step (runSt B (chalO g z b) (tryO g x z) m).log = .attempt i q →
        A.next τ K (view g x A (z j).1 K m) = q := by
      intro i q h
      have e : sim B g x j z b τ K (view g x A (z j).1 K m)
          (view g x A (z j).1 K m).length = runSt B (chalO g z b) (tryO g x z) m := by
        rw [view_length, ih]
      simp only [A, single] at e ⊢
      rw [e, h]
    simp only [runSt] at hP1
    generalize runSt B (chalO g z b) (tryO g x z) m = σ at hP1 hP0 hnext
    unfold stepSt at hP1 ⊢
    cases hs : B.step σ.log with
    | chal i p =>
      cases hi : σ.ch i with
      | some _ => simp [hi]
      | none =>
        by_cases hij : i = j
        · subst hij
          have hp : p = (A.tr, A.share, A.mkey) := hP1 p (by simp [hs, hi])
          have e : simC g i z b τ K i p = chalO g z b i p := by
            simp only [simC, ite_true, chalO, hτ, hK, home, shownKey, hp]
          simp [hi, e]
        · simp [hi, simC, hij]
    | attempt i q =>
      cases hi : σ.ch i with
      | none => simp [hi]
      | some p =>
        by_cases hij : i = j
        · subst hij
          have hp : p = (A.tr, A.share, A.mkey) := hP0 p hi
          have e : simT g x i z (view g x A (z i).1 K (m + 1)) m i p q = tryO g x z m i p q := by
            simp only [simT, ite_true, hlast, hnext i q hs, Option.getD_some, hp]
            exact answer_eq_answerAt g x A (z i).1 q
          simp [hi, e]
        · simp [hi, simT, hij]

lemma outK_eq [Nonempty T] [Nonempty Tr] [Nonempty Cc] :
    outK B g x M z b = out g x (single B g x M j z b) M (z j).1
      (shownKey j z b (single B g x M j z b)) := by
  have h := run_eq_sim B g x M j z b M le_rfl
  simp only at h
  rw [outK, h, out, single_guess, view_length]

/-- The derived attacker does not depend on the keys or mode of session `j`. -/
lemma single_update [Nonempty T] [Nonempty Tr] [Nonempty Cc] (a : (S × H) × S) (b' : Fin n → Bool)
    (hb : ∀ i, i ≠ j → b' i = b i) :
    single B g x M j (Function.update z j a) b' = single B g x M j z b := by
  have hC : ∀ τ K, simC g j (Function.update z j a) b' τ K = simC g j z b τ K := by
    intro τ K; funext i p
    by_cases hi : i = j
    · simp [simC, hi]
    · simp [simC, hi, chalO, hb i hi]
  have hT : ∀ l, simT g x j (Function.update z j a) l = simT g x j z l := by
    intro l; funext m i p q
    by_cases hi : i = j
    · simp [simT, hi]
    · simp [simT, hi, tryO]
  have hS : sim B g x j (Function.update z j a) b' = sim B g x j z b := by
    funext τ K l m
    rw [sim, sim, hC, hT]
  simp only [single, hS]

end reduction

/-- Resampling one coordinate. -/
lemma sum_update {X : Type*} [Fintype X] (j : Fin n) (f : (Fin n → X) → ℝ) :
    ∑ z, ∑ a, f (Function.update z j a) = Fintype.card X * ∑ z, f z := by
  have e : ∑ p : (Fin n → X) × X, f (Function.update p.1 j p.2)
      = ∑ p : (Fin n → X) × X, f p.1 := by
    refine Fintype.sum_equiv
      ⟨fun p => (Function.update p.1 j p.2, p.1 j), fun p => (Function.update p.1 j p.2, p.1 j),
        fun p => by simp, fun p => by simp⟩ _ _ fun p => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  rw [e]
  simp [mul_sum]

variable [Fintype S] [Fintype H]

/-- Probability of answering 1 in mode `b`, over all honest and random keys. -/
def pK (B : KmsAttacker n S Cc Tr T) (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (M : ℕ) (b : Fin n → Bool) : ℝ :=
  (∑ z : Fin n → (S × H) × S, if outK B g x M z b = true then (1 : ℝ) else 0)
    / Fintype.card (Fin n → (S × H) × S)

/-- Advantage against all `n` sessions at once: all shown keys real, against all random. -/
def advK (B : KmsAttacker n S Cc Tr T) (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (M : ℕ) : ℝ :=
  |pK B g x M (fun _ => true) - pK B g x M (fun _ => false)|

lemma hybrid_step [Nonempty H] [Nonempty T] [Nonempty Tr] [Nonempty Cc]
    (B : KmsAttacker n S Cc Tr T) (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (M : ℕ) (ε : ℝ)
    (hA : ∀ A : Attacker S Cc Tr T, adv g x A M ≤ ε) (j : Fin n) (b b' : Fin n → Bool)
    (hb : ∀ i, i ≠ j → b' i = b i) (h1 : b j = true) (h0 : b' j = false) :
    |pK B g x M b - pK B g x M b'| ≤ ε := by
  have hX : (0 : ℝ) < Fintype.card ((S × H) × S) := by exact_mod_cast Fintype.card_pos
  have hZ : (0 : ℝ) < Fintype.card (Fin n → (S × H) × S) := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card ((S × H) × S) : ℝ)
      = Fintype.card S * Fintype.card H * Fintype.card S := by
    rw [Fintype.card_prod, Fintype.card_prod]; push_cast; ring
  -- one resampled coordinate: exactly the single-session experiment
  have key : ∀ z : Fin n → (S × H) × S,
      |(∑ a, if outK B g x M (Function.update z j a) b = true then (1 : ℝ) else 0)
        - ∑ a, if outK B g x M (Function.update z j a) b' = true then (1 : ℝ) else 0|
        ≤ Fintype.card ((S × H) × S) * ε := by
    intro z
    set A := single B g x M j z b with hAdef
    have e1 : ∀ a, outK B g x M (Function.update z j a) b = out g x A M a.1 (a.1.1 + A.share) := by
      intro a
      rw [outK_eq B g x M j, single_update B g x M j z b a b fun _ _ => rfl]
      simp [shownKey, h1, hAdef]
    have e0 : ∀ a, outK B g x M (Function.update z j a) b' = out g x A M a.1 a.2 := by
      intro a
      rw [outK_eq B g x M j, single_update B g x M j z b a b' hb]
      simp [shownKey, h0, hAdef]
    simp only [e1, e0]
    have r1 : (∑ a : (S × H) × S, if out g x A M a.1 (a.1.1 + A.share) = true then (1 : ℝ) else 0)
        = Fintype.card ((S × H) × S) * pReal g x A M := by
      have hk : ∀ k : S × H, (∑ _r : S, if out g x A M k (k.1 + A.share) = true then (1 : ℝ) else 0)
          = Fintype.card S * if out g x A M k (k.1 + A.share) = true then (1 : ℝ) else 0 := by
        intro k
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [Fintype.sum_prod_type]
      change (∑ k : S × H, ∑ _r : S, if out g x A M k (k.1 + A.share) = true then (1 : ℝ) else 0) = _
      rw [sum_congr rfl fun k _ => hk k, ← mul_sum, sum_boole, pReal, hcard]
      field_simp
    have r0 : (∑ a : (S × H) × S, if out g x A M a.1 a.2 = true then (1 : ℝ) else 0)
        = Fintype.card ((S × H) × S) * pRand g x A M := by
      rw [sum_boole, pRand, hcard]
      field_simp
    rw [r1, r0, ← mul_sub, abs_mul, abs_of_pos hX]
    exact mul_le_mul_of_nonneg_left (hA A) hX.le
  have s1 := sum_update j fun z : Fin n → (S × H) × S =>
    if outK B g x M z b = true then (1 : ℝ) else 0
  have s0 := sum_update j fun z : Fin n → (S × H) × S =>
    if outK B g x M z b' = true then (1 : ℝ) else 0
  have tot : |Fintype.card ((S × H) × S) * (∑ z, if outK B g x M z b = true then (1 : ℝ) else 0)
      - Fintype.card ((S × H) × S) * ∑ z, if outK B g x M z b' = true then (1 : ℝ) else 0|
      ≤ Fintype.card (Fin n → (S × H) × S) * (Fintype.card ((S × H) × S) * ε) := by
    rw [← s1, ← s0, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => key z).trans ?_)
    simp
  rw [← mul_sub, abs_mul, abs_of_pos hX] at tot
  rw [pK, pK, ← sub_div, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have : Fintype.card ((S × H) × S) *
      |(∑ z : Fin n → (S × H) × S, if outK B g x M z b = true then (1 : ℝ) else 0)
        - ∑ z, if outK B g x M z b' = true then (1 : ℝ) else 0|
      ≤ Fintype.card ((S × H) × S) * (ε * Fintype.card (Fin n → (S × H) × S)) := by
    linarith
  exact le_of_mul_le_mul_left this hX

/-- **From per-session to KMS-wide corruption.** If every single-session attacker with `M` attempts
has advantage at most `ε`, then an attacker that controls the corrupted component in all `n` sessions,
and moves adaptively between them (`M` moves in total), has advantage at most `n ε`. -/
theorem advK_le [Nonempty H] [Nonempty T] [Nonempty Tr] [Nonempty Cc]
    (B : KmsAttacker n S Cc Tr T) (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (M : ℕ) (ε : ℝ)
    (hA : ∀ A : Attacker S Cc Tr T, adv g x A M ≤ ε) : advK B g x M ≤ n * ε := by
  let b : ℕ → Fin n → Bool := fun m i => decide (m ≤ (i : ℕ))
  have hb0 : b 0 = fun _ => true := by funext i; simp [b]
  have hbn : b n = fun _ => false := by funext i; simp [b]
  have main : ∀ m ≤ n, |pK B g x M (b 0) - pK B g x M (b m)| ≤ m * ε := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hybrid_step B g x M ε hA ⟨m, by omega⟩ (b m) (b (m + 1))
        (fun i hi => by
          have : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
          simp only [b, decide_eq_decide]; omega)
        (by simp [b]) (by simp [b])
      have h3 := abs_sub_le (pK B g x M (b 0)) (pK B g x M (b m)) (pK B g x M (b (m + 1)))
      push_cast
      linarith
  have := main n le_rfl
  rwa [hb0, hbn] at this

/-- **A compromised KMS that serves `n` sessions does not break the post-quantum guarantee of
`XtK`.** With `M` adaptive moves in total, all `n` session keys are jointly indistinguishable from
random up to `2 n M (l+r+5) / |F|`. -/
theorem xtk_kms_secure {F : Type*} [Field F] [Fintype F] {l r : ℕ}
    (hl : ((l + r + 2 : ℕ) : F) ≠ 0)
    (B : KmsAttacker n (Fin r → F) (F × F) (Fin l → F) F) (M : ℕ) :
    advK B xtk sameDelivery M ≤ n * (2 * M * (l + r + 5) / Fintype.card F) :=
  advK_le B xtk sameDelivery M _ fun A => xtk_secure hl A M

end Kms

end multiPart

/-! ## Part 6. Randomized attackers and imperfect keys -/

section extraPart

open Finset
open scoped Classical
noncomputable section Extra

/-! ### Randomized attackers and imperfect keys -/

/-- Averaging a bound over the attacker's coins. -/
theorem randomized_le {Ω : Type*} [Fintype Ω] (w p : Ω → ℝ) (ε : ℝ) (hw : ∀ o, 0 ≤ w o)
    (h1 : ∑ o, w o = 1) (hp : ∀ o, p o ≤ ε) : ∑ o, w o * p o ≤ ε := by
  calc ∑ o, w o * p o ≤ ∑ o, w o * ε :=
        sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hp o) (hw o)
    _ = ε := by rw [← sum_mul, h1, one_mul]

variable {S H Cc Tr T E : Type*} [AddCommGroup S] [Fintype S] [Fintype H] [Fintype E]

/-- Real-minus-random contribution of one honest key. -/
def gap (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) (k : S × H) : ℝ :=
  (if out g x A Q k (k.1 + A.share) = true then 1 else 0)
    - (∑ r : S, if out g x A Q k r = true then (1 : ℝ) else 0) / Fintype.card S

/-- Advantage when the honest key and the attacker's (classical) side information `e` have joint
weights `w e k`; the attacker may depend on `e`. -/
def advImperfect (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (A : E → Attacker S Cc Tr T) (Q : ℕ)
    (w : E → S × H → ℝ) : ℝ := |∑ e, ∑ k, w e k * gap g x (A e) Q k|

omit [Fintype H] in
lemma gap_abs_le (g : H → Cc → S → Tr → T) (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) (k : S × H) : |gap g x A Q k| ≤ 1 := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ r : S, if out g x A Q k r = true then (1 : ℝ) else 0) / Fintype.card S :=
    div_nonneg (sum_nonneg fun r _ => by split_ifs <;> norm_num) hS.le
  have h1 : (∑ r : S, if out g x A Q k r = true then (1 : ℝ) else 0) / Fintype.card S ≤ 1 := by
    rw [div_le_one hS]
    calc _ ≤ ∑ _r : S, (1 : ℝ) := sum_le_sum fun r _ => by split_ifs <;> norm_num
      _ = _ := by simp
  rw [gap, abs_le]
  split_ifs <;> constructor <;> linarith

lemma sum_gap [Nonempty H] (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop)
    (A : Attacker S Cc Tr T) (Q : ℕ) :
    ∑ k, gap g x A Q k = Fintype.card (S × H) * (pReal g x A Q - pRand g x A Q) := by
  have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e2 : ∑ k : S × H, ∑ r : S, (if out g x A Q k r = true then (1 : ℝ) else 0)
      = #{p : (S × H) × S | out g x A Q p.1 p.2 = true} := by
    rw [← sum_boole]
    exact (Fintype.sum_prod_type fun p : (S × H) × S =>
      if out g x A Q p.1 p.2 = true then (1 : ℝ) else 0).symm
  simp only [gap]
  rw [sum_sub_distrib, sum_boole, ← sum_div, e2, pReal, pRand, Fintype.card_prod, Nat.cast_mul]
  field_simp

/-- **Imperfect keys.** If the honest key together with the attacker's classical side information is
within statistical distance `δ` of an independent uniform key, the advantage grows by at most `2δ`.
For the QKD component `δ` is its secrecy parameter. -/
theorem advImperfect_le [Nonempty H] (g : H → Cc → S → Tr → T)
    (x : Attempt S Cc Tr T → Attempt S Cc Tr T → Prop) (A : E → Attacker S Cc Tr T) (Q : ℕ)
    (w : E → S × H → ℝ) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (hv1 : ∑ e, v e = 1) {ε δ : ℝ}
    (hδ : ∑ e, ∑ k, |w e k - v e / Fintype.card (S × H)| ≤ 2 * δ)
    (hA : ∀ e, adv g x (A e) Q ≤ ε) : advImperfect g x A Q w ≤ ε + 2 * δ := by
  have hN : (Fintype.card (S × H) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : ∑ e, ∑ k, w e k * gap g x (A e) Q k
      = (∑ e, v e * (pReal g x (A e) Q - pRand g x (A e) Q))
        + ∑ e, ∑ k, (w e k - v e / Fintype.card (S × H)) * gap g x (A e) Q k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have : ∑ k, (w e k - v e / Fintype.card (S × H)) * gap g x (A e) Q k
        = ∑ k, w e k * gap g x (A e) Q k
          - v e / Fintype.card (S × H) * ∑ k, gap g x (A e) Q k := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [this, sum_gap]
    field_simp
    ring
  rw [advImperfect, e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ e, v e * ε := sum_le_sum fun e _ => by
          rw [abs_mul, abs_of_nonneg (hv e)]
          exact mul_le_mul_of_nonneg_left (hA e) (hv e)
      _ = ε := by rw [← sum_mul, hv1, one_mul]
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hδ)
    refine sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (gap_abs_le g x (A e) Q k) (abs_nonneg _)).trans
      (mul_one _).le

/-- `XtK` with an honest component of secrecy parameter `δ`, for example QKD with every post-quantum
assumption broken. -/
theorem xtk_imperfect_secure {F : Type*} [Field F] [Fintype F] {l r : ℕ}
    (hl : ((l + r + 2 : ℕ) : F) ≠ 0)
    (A : E → Attacker (Fin r → F) (F × F) (Fin l → F) F) (Q : ℕ)
    (w : E → (Fin r → F) × (F × F) → ℝ) (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (hv1 : ∑ e, v e = 1)
    {δ : ℝ} (hδ : ∑ e, ∑ k, |w e k - v e / Fintype.card ((Fin r → F) × (F × F))| ≤ 2 * δ) :
    advImperfect xtk sameDelivery A Q w
      ≤ 2 * Q * (l + r + 5) / Fintype.card F + 2 * δ :=
  advImperfect_le xtk sameDelivery A Q w v hv hv1 hδ fun e => xtk_secure hl (A e) Q

end Extra

end extraPart

end RobustXtM
