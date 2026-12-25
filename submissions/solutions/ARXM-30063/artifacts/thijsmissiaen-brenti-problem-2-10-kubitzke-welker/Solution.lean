import Mathlib

/-!
# Affirmative Resolution of Brenti's Problem 2.10 (Kubitzke–Welker Question 4.4)

This file formalizes a complete, self-contained proof of Problem 2.10 from
Francesco Brenti, *"Some open problems on Coxeter groups and unimodality"*
(arXiv:2410.09897v1), originally posed as Question 4.4 by M. Kubitzke and
V. Welker (Adv. in Appl. Math. 49 (2012), 307–325):

> Let $H(t) = \sum_{i=0}^{d} h_i t^i \in \mathbb{N}[t]$ be a polynomial with only
> real roots such that $h_0 = 1$ and $h_0 < h_1 < \dots < h_k$ for some $0 \le k \le d$.
> Then there exists a finite simplicial complex $\Delta$ whose $f$-vector is
> $(h_0, h_1 - h_0, \dots, h_k - h_{k-1})$.

Every theorem is proved from first principles using only the standard axioms of Lean 4
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no custom axioms.
-/

open scoped BigOperators
open Finset Polynomial

namespace BrentiProblem210

/-! ## Section 1: Simplicial Complexes and Kruskal–Katona Sufficiency (Colex Construction) -/

/-- A finite simplicial complex on `ℕ` is a finite family of finite subsets of `ℕ`
containing `∅` and closed under taking subsets. -/
def IsSimplicialComplex (Δ : Finset (Finset ℕ)) : Prop :=
  ∅ ∈ Δ ∧ ∀ s ∈ Δ, ∀ t ⊆ s, t ∈ Δ

/-- The number of faces of cardinality `i` in `Δ` (i.e. `(i - 1)`-simplices, with `i = 0`
counting the empty face). -/
def faceCount (Δ : Finset (Finset ℕ)) (i : ℕ) : ℕ :=
  (Δ.filter (fun s => s.card = i)).card

/-- A polynomial `P : ℕ[X]` has only real roots iff its image in `ℝ[X]` splits over `ℝ`. -/
def IsRealRooted (P : Polynomial ℕ) : Prop :=
  (P.map (Nat.castRingHom ℝ)).Splits

private lemma choose_ge_sub_add_one (r m : ℕ) : m + 1 ≤ (m + r + 1).choose (r + 1) := by
  induction m with
  | zero =>
    simp [Nat.choose_self]
  | succ m ih =>
    have hstep : (m + 1 + r + 1).choose (r + 1) =
        (m + r + 1).choose r + (m + r + 1).choose (r + 1) := by
      have : m + 1 + r + 1 = (m + r + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have hpos : 0 < (m + r + 1).choose r := Nat.choose_pos (by omega)
    omega

private lemma exists_lt_choose {r m : ℕ} (hr : 1 ≤ r) : ∃ b : ℕ, m < (b + 1).choose r := by
  cases r with
  | zero => omega
  | succ r' =>
    refine ⟨m + r', ?_⟩
    have := choose_ge_sub_add_one r' m
    omega

/-- For `r ≥ 1` and `m ≥ 1`, `kkMaxA r m` is the unique `a ≥ r` such that
`a.choose r ≤ m < (a + 1).choose r`. -/
noncomputable def kkMaxA (r m : ℕ) : ℕ :=
  if h : 1 ≤ r ∧ 1 ≤ m then Nat.find (exists_lt_choose (m := m) h.1) else 0

lemma kkMaxA_spec {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    r ≤ kkMaxA r m ∧ (kkMaxA r m).choose r ≤ m ∧ m < (kkMaxA r m + 1).choose r := by
  have hcond : 1 ≤ r ∧ 1 ≤ m := ⟨hr, hm⟩
  have hdef : kkMaxA r m = Nat.find (exists_lt_choose (m := m) hr) := by
    simp [kkMaxA, hr, hm]
  rw [hdef]
  set hex := exists_lt_choose (m := m) hr
  set a := Nat.find hex
  have hlt : m < (a + 1).choose r := Nat.find_spec hex
  have hle : a.choose r ≤ m := by
    by_cases h0 : a = 0
    · rw [h0, Nat.choose_eq_zero_of_lt (by omega)]; omega
    · have hprev : ¬(m < (a.pred + 1).choose r) := Nat.find_min hex (Nat.pred_lt h0)
      have hsucc : a.pred + 1 = a := Nat.succ_pred_eq_of_ne_zero h0
      rw [hsucc] at hprev
      exact Nat.le_of_not_lt hprev
  have hrle : r ≤ a := by
    by_contra hlt_r
    push Not at hlt_r
    have hle' : a + 1 ≤ r := hlt_r
    rcases lt_or_eq_of_le hle' with hstrict | heq
    · have := Nat.choose_eq_zero_of_lt hstrict
      omega
    · rw [heq, Nat.choose_self] at hlt
      omega
  exact ⟨hrle, hle, hlt⟩

lemma kkMaxA_unique {r m a : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hle : a.choose r ≤ m) (hlt : m < (a + 1).choose r) : kkMaxA r m = a := by
  have ⟨_, hle', hlt'⟩ := kkMaxA_spec hr hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have := Nat.choose_le_choose r (show kkMaxA r m + 1 ≤ a by omega)
    omega
  · have := Nat.choose_le_choose r (show a + 1 ≤ kkMaxA r m by omega)
    omega

/-- The Kruskal–Katona lower shadow operator `∂_r(m)`. -/
noncomputable def kkShadow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | r + 1, m + 1 =>
    let a := kkMaxA (r + 1) (m + 1)
    a.choose r + kkShadow r (m + 1 - a.choose (r + 1))

lemma kkShadow_zero_left (m : ℕ) : kkShadow 0 m = 0 := rfl

lemma kkShadow_zero_right (r : ℕ) : kkShadow r 0 = 0 := by
  cases r <;> rfl

lemma kkShadow_one (m : ℕ) (hm : 1 ≤ m) : kkShadow 1 m = 1 := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [kkShadow]
    have ha : kkMaxA 1 (m + 1) = m + 1 :=
      kkMaxA_unique (by omega) (by omega) (by simp) (by simp)
    rw [ha]
    simp

lemma kkShadow_choose (r a : ℕ) (hr : 1 ≤ r) (ha : r ≤ a) :
    kkShadow r (a.choose r) = a.choose (r - 1) := by
  cases r with
  | zero => omega
  | succ r =>
    have hpos : 0 < a.choose (r + 1) := Nat.choose_pos ha
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hm' : a.choose (r + 1) = m + 1 := hm
    rw [hm']
    simp only [kkShadow]
    have hmax : kkMaxA (r + 1) (m + 1) = a := by
      apply kkMaxA_unique (by omega) (by omega)
      · omega
      · have hpasc : (a + 1).choose (r + 1) = a.choose r + a.choose (r + 1) :=
          Nat.choose_succ_succ a r
        have : 0 < a.choose r := Nat.choose_pos (by omega)
        omega
    rw [hmax, ← hm', Nat.sub_self, kkShadow_zero_right, add_zero]
    simp

lemma kkShadow_le_choose {r m a : ℕ} (hr : 1 ≤ r) (hlt : m < a.choose r) :
    kkShadow r m ≤ a.choose (r - 1) := by
  induction r generalizing m a with
  | zero => omega
  | succ r ih =>
    cases m with
    | zero =>
      rw [kkShadow_zero_right]
      exact Nat.zero_le _
    | succ m =>
      simp only [kkShadow]
      have hspec := kkMaxA_spec (r := r + 1) (m := m + 1) (by omega) (by omega)
      set b := kkMaxA (r + 1) (m + 1)
      rcases hspec with ⟨hb_ge, hb_le, hb_lt⟩
      have hb_lt_a : b < a := by
        by_contra h
        push Not at h
        have := Nat.choose_le_choose (r + 1) h
        omega
      have hrem_lt : m + 1 - b.choose (r + 1) < b.choose r := by
        have hstep : (b + 1).choose (r + 1) = b.choose r + b.choose (r + 1) := Nat.choose_succ_succ b r
        omega
      cases r with
      | zero =>
        rw [kkShadow_zero_left, add_zero]
        simp
      | succ r' =>
        have hrec := ih (m := m + 1 - b.choose (r' + 1 + 1)) (a := b) (by omega) hrem_lt
        have hsub : r' + 1 - 1 = r' := by omega
        rw [hsub] at hrec
        have hpasc : (b + 1).choose (r' + 1) = b.choose r' + b.choose (r' + 1) :=
          Nat.choose_succ_succ b r'
        have hmon : (b + 1).choose (r' + 1) ≤ a.choose (r' + 1) :=
          Nat.choose_le_choose (r' + 1) hb_lt_a
        have hsub2 : r' + 1 + 1 - 1 = r' + 1 := by omega
        rw [hsub2]
        omega

lemma kkShadow_mono {r m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : kkShadow r m₁ ≤ kkShadow r m₂ := by
  induction r generalizing m₁ m₂ with
  | zero => simp [kkShadow]
  | succ r ih =>
    cases m₁ with
    | zero => simp [kkShadow]
    | succ m₁ =>
      cases m₂ with
      | zero => omega
      | succ m₂ =>
        simp only [kkShadow]
        have hspec₁ := kkMaxA_spec (r := r + 1) (m := m₁ + 1) (by omega) (by omega)
        have hspec₂ := kkMaxA_spec (r := r + 1) (m := m₂ + 1) (by omega) (by omega)
        set a₁ := kkMaxA (r + 1) (m₁ + 1)
        set a₂ := kkMaxA (r + 1) (m₂ + 1)
        rcases hspec₁ with ⟨ha₁_ge, ha₁_le, ha₁_lt⟩
        rcases hspec₂ with ⟨ha₂_ge, ha₂_le, ha₂_lt⟩
        have ha_le : a₁ ≤ a₂ := by
          by_contra hlt
          push Not at hlt
          have := Nat.choose_le_choose (r + 1) (show a₂ + 1 ≤ a₁ by omega)
          omega
        rcases eq_or_lt_of_le ha_le with heq | hlt
        · rw [heq]
          exact Nat.add_le_add_left (ih (by omega)) _
        · cases r with
          | zero =>
            simp [kkShadow_zero_left]
          | succ r' =>
            have hrem_lt : m₁ + 1 - a₁.choose (r' + 1 + 1) < a₁.choose (r' + 1) := by
              have hpasc : (a₁ + 1).choose (r' + 1 + 1) =
                  a₁.choose (r' + 1) + a₁.choose (r' + 1 + 1) :=
                Nat.choose_succ_succ a₁ (r' + 1)
              omega
            have hsh := kkShadow_le_choose (r := r' + 1) (by omega) hrem_lt
            have hsub : r' + 1 - 1 = r' := by omega
            rw [hsub] at hsh
            have hpasc : (a₁ + 1).choose (r' + 1) = a₁.choose r' + a₁.choose (r' + 1) :=
              Nat.choose_succ_succ a₁ r'
            have h2 : (a₁ + 1).choose (r' + 1) ≤ a₂.choose (r' + 1) :=
              Nat.choose_le_choose (r' + 1) hlt
            omega

/-- The initial segment of `m` subsets of `ℕ` of size `r` in colexicographic order. -/
noncomputable def colexSet : ℕ → ℕ → Finset (Finset ℕ)
  | 0, 0 => ∅
  | 0, _ + 1 => {∅}
  | _ + 1, 0 => ∅
  | r + 1, m + 1 =>
    let a := kkMaxA (r + 1) (m + 1)
    (Finset.range a).powersetCard (r + 1) ∪
      (colexSet r (m + 1 - a.choose (r + 1))).image (insert a)

lemma colexSet_zero_right (r : ℕ) : colexSet r 0 = ∅ := by
  cases r <;> rfl

lemma colexSet_subset_range {r m a : ℕ} (hlt : m < a.choose r) :
    ∀ s ∈ colexSet r m, s ⊆ Finset.range a := by
  induction r generalizing m a with
  | zero =>
    cases m with
    | zero => simp [colexSet]
    | succ m =>
      intro s hs
      simp [colexSet] at hs
      subst hs
      exact Finset.empty_subset _
  | succ r ih =>
    cases m with
    | zero => simp [colexSet]
    | succ m =>
      intro s hs
      simp only [colexSet, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image] at hs
      have hspec := kkMaxA_spec (r := r + 1) (m := m + 1) (by omega) (by omega)
      set b := kkMaxA (r + 1) (m + 1)
      rcases hspec with ⟨hb_ge, hb_le, hb_lt⟩
      have hb_lt_a : b < a := by
        by_contra h
        push Not at h
        have := Nat.choose_le_choose (r + 1) h
        omega
      rcases hs with ⟨hsub, _⟩ | ⟨t, ht, rfl⟩
      · exact hsub.trans (Finset.range_mono (le_of_lt hb_lt_a))
      · have hrem : m + 1 - b.choose (r + 1) < b.choose r := by
          have hpasc : (b + 1).choose (r + 1) = b.choose r + b.choose (r + 1) :=
            Nat.choose_succ_succ b r
          omega
        have ht_sub : t ⊆ Finset.range b := ih hrem t ht
        intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxt
        · exact Finset.mem_range.mpr hb_lt_a
        · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (ht_sub hxt)) hb_lt_a)

lemma colexSet_mem_card {r m : ℕ} : ∀ s ∈ colexSet r m, s.card = r := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => simp [colexSet]
    | succ m => simp [colexSet]
  | succ r ih =>
    cases m with
    | zero => simp [colexSet]
    | succ m =>
      intro s hs
      simp only [colexSet, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image] at hs
      have hspec := kkMaxA_spec (r := r + 1) (m := m + 1) (by omega) (by omega)
      set b := kkMaxA (r + 1) (m + 1)
      rcases hspec with ⟨_, _, hb_lt⟩
      rcases hs with ⟨_, hcard⟩ | ⟨t, ht, rfl⟩
      · exact hcard
      · have hrem : m + 1 - b.choose (r + 1) < b.choose r := by
          have hpasc : (b + 1).choose (r + 1) = b.choose r + b.choose (r + 1) :=
            Nat.choose_succ_succ b r
          omega
        have ht_sub := colexSet_subset_range hrem t ht
        have hb_not_mem : b ∉ t := fun h => by
          have := Finset.mem_range.mp (ht_sub h)
          omega
        rw [Finset.card_insert_of_notMem hb_not_mem, ih t ht]

lemma colexSet_card {r m : ℕ} (h : r = 0 → m ≤ 1) : (colexSet r m).card = m := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => simp [colexSet]
    | succ m =>
      have hm : m = 0 := by have := h rfl; omega
      subst hm
      simp [colexSet]
  | succ r ih =>
    cases m with
    | zero => simp [colexSet]
    | succ m =>
      simp only [colexSet]
      have hspec := kkMaxA_spec (r := r + 1) (m := m + 1) (by omega) (by omega)
      set b := kkMaxA (r + 1) (m + 1)
      rcases hspec with ⟨hb_ge, hb_le, hb_lt⟩
      have hrem : m + 1 - b.choose (r + 1) < b.choose r := by
        have hpasc : (b + 1).choose (r + 1) = b.choose r + b.choose (r + 1) :=
          Nat.choose_succ_succ b r
        omega
      have hdisj : Disjoint ((Finset.range b).powersetCard (r + 1))
          ((colexSet r (m + 1 - b.choose (r + 1))).image (insert b)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_powersetCard] at hs1
        simp only [Finset.mem_image] at hs2
        rcases hs2 with ⟨t, _, rfl⟩
        have hb_in : b ∈ Finset.range b := hs1.1 (Finset.mem_insert_self b t)
        simp at hb_in
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_range]
      have hinj : Set.InjOn (insert b) (colexSet r (m + 1 - b.choose (r + 1)) : Set (Finset ℕ)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : b ∉ t₁ := fun hmem => by
          have := Finset.mem_range.mp (colexSet_subset_range hrem t₁ ht₁ hmem); omega
        have h2 : b ∉ t₂ := fun hmem => by
          have := Finset.mem_range.mp (colexSet_subset_range hrem t₂ ht₂ hmem); omega
        have := congrArg (fun s => s.erase b) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      rw [Finset.card_image_of_injOn hinj]
      have hih : (colexSet r (m + 1 - b.choose (r + 1))).card = m + 1 - b.choose (r + 1) := by
        apply ih
        intro hr0
        subst hr0
        rw [Nat.choose_zero_right] at hrem
        omega
      rw [hih]
      omega

lemma colexSet_mono {r m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : colexSet r m₁ ⊆ colexSet r m₂ := by
  induction r generalizing m₁ m₂ with
  | zero =>
    cases m₁ with
    | zero => simp [colexSet]
    | succ m₁ =>
      cases m₂ with
      | zero => omega
      | succ m₂ => simp [colexSet]
  | succ r ih =>
    cases m₁ with
    | zero => simp [colexSet]
    | succ m₁ =>
      cases m₂ with
      | zero => omega
      | succ m₂ =>
        have hspec₁ := kkMaxA_spec (r := r + 1) (m := m₁ + 1) (by omega) (by omega)
        have hspec₂ := kkMaxA_spec (r := r + 1) (m := m₂ + 1) (by omega) (by omega)
        set a₁ := kkMaxA (r + 1) (m₁ + 1)
        set a₂ := kkMaxA (r + 1) (m₂ + 1)
        rcases hspec₁ with ⟨_, ha₁_le, ha₁_lt⟩
        rcases hspec₂ with ⟨_, ha₂_le, ha₂_lt⟩
        have ha_le : a₁ ≤ a₂ := by
          by_contra hlt
          push Not at hlt
          have := Nat.choose_le_choose (r + 1) (show a₂ + 1 ≤ a₁ by omega)
          omega
        rcases eq_or_lt_of_le ha_le with heq | hlt
        · simp only [colexSet]
          have h1 : kkMaxA (r + 1) (m₁ + 1) = a₂ := heq
          have h2 : kkMaxA (r + 1) (m₂ + 1) = a₂ := rfl
          rw [h1, h2]
          exact Finset.union_subset_union_right (Finset.image_subset_image (ih (by omega)))
        · intro s hs
          simp only [colexSet]
          apply Finset.mem_union_left
          rw [Finset.mem_powersetCard]
          have hlt_a₂ : m₁ + 1 < a₂.choose (r + 1) := by
            have := Nat.choose_le_choose (r + 1) (show a₁ + 1 ≤ a₂ by omega)
            omega
          exact ⟨colexSet_subset_range hlt_a₂ s hs, colexSet_mem_card s hs⟩

lemma powersetCard_subset_colexSet {r a m : ℕ} (hr : 1 ≤ r) (h : a.choose r ≤ m) :
    (Finset.range a).powersetCard r ⊆ colexSet r m := by
  cases r with
  | zero => omega
  | succ r =>
    by_cases ha : a < r + 1
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have := Finset.card_le_card hs.1
      rw [Finset.card_range] at this
      omega
    · push Not at ha
      have hpos : 0 < a.choose (r + 1) := Nat.choose_pos ha
      cases m with
      | zero => omega
      | succ m =>
        have hspec := kkMaxA_spec (r := r + 1) (m := m + 1) (by omega) (by omega)
        set b := kkMaxA (r + 1) (m + 1)
        rcases hspec with ⟨_, _, hb_lt⟩
        have hab : a ≤ b := by
          by_contra hlt
          push Not at hlt
          have := Nat.choose_le_choose (r + 1) (show b + 1 ≤ a by omega)
          omega
        simp only [colexSet]
        exact (Finset.powersetCard_mono (Finset.range_mono hab)).trans Finset.subset_union_left

/-- Core Kruskal–Katona shadow property of `colexSet`: removing any element from a set in
`colexSet (r + 1) m` lands in `colexSet r (kkShadow (r + 1) m)`. -/
lemma colexSet_erase_mem {r m : ℕ} :
    ∀ s ∈ colexSet (r + 1) m, ∀ x ∈ s, s.erase x ∈ colexSet r (kkShadow (r + 1) m) := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => simp [colexSet]
    | succ m =>
      intro s hs x hx
      have hcard : s.card = 1 := colexSet_mem_card s hs
      have hsh : kkShadow 1 (m + 1) = 1 := kkShadow_one (m + 1) (by omega)
      rw [hsh]
      simp only [colexSet, Finset.mem_singleton]
      have hcard0 : (s.erase x).card = 0 := by rw [Finset.card_erase_of_mem hx, hcard]
      exact Finset.card_eq_zero.mp hcard0
  | succ r ih =>
    cases m with
    | zero => simp [colexSet]
    | succ m =>
      intro s hs x hx
      simp only [colexSet, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image] at hs
      have hspec := kkMaxA_spec (r := r + 2) (m := m + 1) (by omega) (by omega)
      set a := kkMaxA (r + 2) (m + 1)
      rcases hspec with ⟨ha_ge, ha_le, ha_lt⟩
      have hrem : m + 1 - a.choose (r + 2) < a.choose (r + 1) := by
        have hpasc : (a + 1).choose (r + 2) = a.choose (r + 1) + a.choose (r + 2) :=
          Nat.choose_succ_succ a (r + 1)
        omega
      have hsh_def : kkShadow (r + 2) (m + 1) =
          a.choose (r + 1) + kkShadow (r + 1) (m + 1 - a.choose (r + 2)) := rfl
      rw [hsh_def]
      have hsh_le : kkShadow (r + 1) (m + 1 - a.choose (r + 2)) ≤ a.choose r := by
        have := kkShadow_le_choose (r := r + 1) (by omega) hrem
        simpa using this
      have hsum_pos : 1 ≤ a.choose (r + 1) + kkShadow (r + 1) (m + 1 - a.choose (r + 2)) := by
        have : 0 < a.choose (r + 1) := Nat.choose_pos (by omega); omega
      rcases hs with ⟨hsub, hcard⟩ | ⟨t, ht, rfl⟩
      · -- Case 1: s ⊆ range a
        apply powersetCard_subset_colexSet (by omega) (Nat.le_add_right _ _)
        rw [Finset.mem_powersetCard]
        refine ⟨(Finset.erase_subset x s).trans hsub, ?_⟩
        rw [Finset.card_erase_of_mem hx, hcard]
        omega
      · -- Case 2: s = insert a t with t ∈ colexSet (r + 1) (m + 1 - a.choose (r + 2))
        have ht_sub : t ⊆ Finset.range a := colexSet_subset_range hrem t ht
        have ha_not_t : a ∉ t := fun hmem => by
          have := Finset.mem_range.mp (ht_sub hmem); omega
        have ht_card : t.card = r + 1 := colexSet_mem_card t ht
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxt
        · -- Erasing a yields t ⊆ range a
          rw [Finset.erase_insert ha_not_t]
          apply powersetCard_subset_colexSet (by omega) (Nat.le_add_right _ _)
          rw [Finset.mem_powersetCard]
          exact ⟨ht_sub, ht_card⟩
        · -- Erasing x ∈ t yields insert a (t.erase x)
          have hne : a ≠ x := fun h => ha_not_t (h ▸ hxt)
          rw [Finset.erase_insert_of_ne hne]
          rcases lt_or_eq_of_le hsh_le with hsh_lt | hsh_eq
          · -- Strict inequality: kkMaxA of sum is a
            have ha_sh : kkMaxA (r + 1)
                (a.choose (r + 1) + kkShadow (r + 1) (m + 1 - a.choose (r + 2))) = a := by
              apply kkMaxA_unique (by omega) hsum_pos (by omega)
              have hpasc : (a + 1).choose (r + 1) = a.choose r + a.choose (r + 1) :=
                Nat.choose_succ_succ a r
              omega
            obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsum_pos)
            have hq' : a.choose (r + 1) + kkShadow (r + 1) (m + 1 - a.choose (r + 2)) = q + 1 := hq
            rw [hq']
            simp only [colexSet]
            apply Finset.mem_union_right
            rw [← hq', ha_sh, Nat.add_sub_cancel_left]
            exact Finset.mem_image_of_mem (insert a) (ih t ht x hxt)
          · -- Equality: sum = (a + 1).choose (r + 1), so full powersetCard (r + 1) (range (a + 1))
            have hsum_eq : a.choose (r + 1) + kkShadow (r + 1) (m + 1 - a.choose (r + 2)) =
                (a + 1).choose (r + 1) := by
              rw [hsh_eq, Nat.choose_succ_succ, Nat.add_comm]
            rw [hsum_eq]
            apply powersetCard_subset_colexSet (by omega) (le_refl _)
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro y hy
              rw [Finset.mem_insert] at hy
              rcases hy with rfl | hy'
              · exact Finset.mem_range.mpr (Nat.lt_succ_self a)
              · exact Finset.mem_range.mpr
                  (Nat.lt_succ_of_lt (Finset.mem_range.mp (ht_sub (Finset.erase_subset x t hy'))))
            · have ha_not_er : a ∉ t.erase x := fun h => ha_not_t (Finset.erase_subset x t h)
              rw [Finset.card_insert_of_notMem ha_not_er, Finset.card_erase_of_mem hxt, ht_card]
              omega

/-- The colex simplicial complex with face counts `f 0, f 1, ..., f k`. -/
noncomputable def colexComplex (f : ℕ → ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (k + 1)).biUnion (fun i => colexSet i (f i))

/-- **Kruskal–Katona Sufficiency Theorem**: If `f 0 = 1` and `∂_r(f r) ≤ f (r - 1)` for all
`1 ≤ r ≤ k`, then `colexComplex f k` is a finite simplicial complex with exact face counts
`f i` for `i ≤ k` and `0` for `i > k`. -/
theorem kruskal_katona_sufficiency (f : ℕ → ℕ) (k : ℕ)
    (hf0 : f 0 = 1)
    (hkk : ∀ r, 1 ≤ r → r ≤ k → kkShadow r (f r) ≤ f (r - 1)) :
    IsSimplicialComplex (colexComplex f k) ∧
      (∀ i ≤ k, faceCount (colexComplex f k) i = f i) ∧
      (∀ i, k < i → faceCount (colexComplex f k) i = 0) := by
  have hmem_iff : ∀ i ≤ k, ∀ s, s ∈ (colexComplex f k).filter (fun s => s.card = i) ↔
      s ∈ colexSet i (f i) := by
    intro i hik s
    simp only [Finset.mem_filter, colexComplex, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, hsj⟩, hcard⟩
      have hjeq : j = i := by rw [← colexSet_mem_card s hsj, hcard]
      rwa [← hjeq]
    · intro hsi
      exact ⟨⟨i, by omega, hsi⟩, colexSet_mem_card s hsi⟩
  have hface : ∀ i ≤ k, faceCount (colexComplex f k) i = f i := by
    intro i hik
    unfold faceCount
    have hfilt : (colexComplex f k).filter (fun s => s.card = i) = colexSet i (f i) := by
      ext s; exact hmem_iff i hik s
    rw [hfilt]
    exact colexSet_card (fun hi0 => by rw [hi0, hf0])
  have hface_gt : ∀ i, k < i → faceCount (colexComplex f k) i = 0 := by
    intro i hki
    unfold faceCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    simp only [colexComplex, Finset.mem_biUnion, Finset.mem_range] at hs
    rcases hs with ⟨j, hj, hsj⟩
    have := colexSet_mem_card s hsj
    omega
  refine ⟨⟨?_, ?_⟩, hface, hface_gt⟩
  · -- ∅ ∈ colexComplex f k
    simp only [colexComplex, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨0, by omega, ?_⟩
    rw [hf0]
    simp [colexSet]
  · -- Downward closure: prove by induction on (s \ t).card
    intro s hs t hts
    have hstep : ∀ u ∈ colexComplex f k, ∀ x ∈ u, u.erase x ∈ colexComplex f k := by
      intro u hu x hx
      simp only [colexComplex, Finset.mem_biUnion, Finset.mem_range] at hu ⊢
      rcases hu with ⟨j, hj, huj⟩
      cases j with
      | zero =>
        have h0 : u.card = 0 := colexSet_mem_card u huj
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      | succ j =>
        refine ⟨j, by omega, ?_⟩
        have h1 : u.erase x ∈ colexSet j (kkShadow (j + 1) (f (j + 1))) :=
          colexSet_erase_mem u huj x hx
        have h2 : kkShadow (j + 1) (f (j + 1)) ≤ f j := hkk (j + 1) (by omega) (by omega)
        exact colexSet_mono h2 h1
    have hdiff : ∀ n : ℕ, ∀ u ∈ colexComplex f k, t ⊆ u → (u \ t).card = n →
        t ∈ colexComplex f k := by
      intro n
      induction n with
      | zero =>
        intro u hu htu hcard
        have : u \ t = ∅ := Finset.card_eq_zero.mp hcard
        have heq : u = t := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp this) htu
        rwa [← heq]
      | succ n ih =>
        intro u hu htu hcard
        have hne : (u \ t).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hne
        rw [Finset.mem_sdiff] at hx
        have hu' : u.erase x ∈ colexComplex f k := hstep u hu x hx.1
        have htu' : t ⊆ u.erase x := Finset.subset_erase.mpr ⟨htu, hx.2⟩
        have hcard' : ((u.erase x) \ t).card = n := by
          have : (u.erase x) \ t = (u \ t).erase x := by
            ext y; simp [and_assoc]
          rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx), hcard]
          rfl
        exact ih (u.erase x) hu' htu' hcard'
    exact hdiff (s \ t).card s hs hts rfl

/-! ## Section 2: Real-Rooted Polynomials, Rolle's Theorem, and Newton's Inequalities -/

lemma pow_sub_dvd_derivative {P : Polynomial ℝ} {r : ℝ} {m : ℕ}
    (h : (X - C r) ^ (m + 1) ∣ P) : (X - C r) ^ m ∣ Polynomial.derivative P := by
  rcases h with ⟨Q, rfl⟩
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
  refine ⟨C (↑(m + 1) : ℝ) * Q + (X - C r) * Polynomial.derivative Q, ?_⟩
  ring

lemma rootMultiplicity_le_derivative_add_one {P : Polynomial ℝ} (hP : Polynomial.derivative P ≠ 0)
    (r : ℝ) : P.rootMultiplicity r - 1 ≤ (Polynomial.derivative P).rootMultiplicity r := by
  generalize hm : P.rootMultiplicity r = m
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hdvd : (X - C r) ^ (m + 1) ∣ P := by
      rw [← hm]; exact Polynomial.pow_rootMultiplicity_dvd P r
    have hdvd' : (X - C r) ^ m ∣ Polynomial.derivative P := pow_sub_dvd_derivative hdvd
    exact (Polynomial.le_rootMultiplicity_iff hP).mpr hdvd'

/-- **Rolle's theorem for splitting polynomials**: If `P : ℝ[X]` splits over `ℝ`, then
so does `Polynomial.derivative P`. -/
theorem splits_derivative {P : Polynomial ℝ} (hP : P.Splits) :
    (Polynomial.derivative P).Splits := by
  by_cases hP' : Polynomial.derivative P = 0
  · rw [hP']; exact Polynomial.Splits.zero
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.derivative_zero] at hP'; exact hP' rfl
  have hdeg_pos : 1 ≤ P.natDegree := by
    by_contra h
    push Not at h
    have hdeg0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C] at hP'
    exact hP' rfl
  have hdeg' : (Polynomial.derivative P).natDegree = P.natDegree - 1 := by
    rw [Polynomial.natDegree_derivative]
  -- Count roots of P' with multiplicity: ≥ sum_{r ∈ S} (m_r - 1) + (|S| - 1) = deg P - 1
  rw [Polynomial.splits_iff_card_roots]
  set S : Finset ℝ := P.roots.toFinset
  have hcardP : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.mp hP
  have hsum_mult : ∑ r ∈ S, P.rootMultiplicity r = P.natDegree := by
    rw [← hcardP]
    have h1 : P.roots.card = ∑ r ∈ P.roots.toFinset, P.roots.count r := by
      exact Multiset.toFinset_sum_count_eq P.roots |>.symm
    rw [h1]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    exact (Polynomial.count_roots P).symm
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_mult
    omega
  -- Sort the distinct roots of P into a strictly increasing list L
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_sorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnd : L.Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
    exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  -- For each adjacent pair (L[i], L[i+1]), Rolle's theorem gives a root c_i ∈ (L[i], L[i+1]) of P'
  have hrolle : ∀ i : Fin (L.length - 1),
      ∃ c : ℝ, L[i.1] < c ∧ c < L[i.1 + 1] ∧ (Polynomial.derivative P).eval c = 0 := by
    intro i
    have hi1 : i.1 < L.length := by omega
    have hi2 : i.1 + 1 < L.length := by omega
    have hlt : L[i.1] < L[i.1 + 1] := List.pairwise_iff_getElem.mp hL_sorted i.1 (i.1 + 1) hi1 hi2 (by omega)
    have hmem1 : L[i.1] ∈ S := (hL_mem _).mp (List.getElem_mem hi1)
    have hmem2 : L[i.1 + 1] ∈ S := (hL_mem _).mp (List.getElem_mem hi2)
    have hev1 : P.eval L[i.1] = 0 := (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hmem1)
    have hev2 : P.eval L[i.1 + 1] = 0 := (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hmem2)
    have hcont : ContinuousOn (fun t => P.eval t) (Set.Icc L[i.1] L[i.1 + 1]) :=
      P.continuous.continuousOn
    obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt hcont (by rw [hev1, hev2])
    refine ⟨c, hc_mem.1, hc_mem.2, ?_⟩
    have hd : deriv (fun t => P.eval t) c = (Polynomial.derivative P).eval c :=
      (P.hasDerivAt c).deriv
    rwa [← hd]
  choose c hc_gt hc_lt hc_zero using hrolle
  -- The Rolle roots c(i) are pairwise distinct and disjoint from S
  let T : Finset ℝ := Finset.univ.image c
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : L[i.1 + 1] ≤ L[j.1] := by
        rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by omega) with heq | hlt'
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted (i.1 + 1) j.1 (by omega) (by omega) hlt')
      linarith [hc_lt i, hc_gt j]
    · have hle : L[j.1 + 1] ≤ L[i.1] := by
        rcases eq_or_lt_of_le (show j.1 + 1 ≤ i.1 by omega) with heq | hlt'
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted (j.1 + 1) i.1 (by omega) (by omega) hlt')
      linarith [hc_lt j, hc_gt i]
  have hT_card : T.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin, hL_len]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    rw [Finset.mem_image] at hxT
    rcases hxT with ⟨i, _, rfl⟩
    have hxL : c i ∈ L := (hL_mem _).mpr hxS
    obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hxL
    rcases lt_or_ge j (i.1 + 1) with hlt | hge
    · have hle : j ≤ i.1 := by omega
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · linarith [hc_gt i]
      · have := List.pairwise_iff_getElem.mp hL_sorted j i.1 hj (by omega) hlt'
        linarith [hc_gt i]
    · rcases eq_or_lt_of_le hge with rfl | hlt'
      · linarith [hc_lt i]
      · have := List.pairwise_iff_getElem.mp hL_sorted (i.1 + 1) j (by omega) hj hlt'
        linarith [hc_lt i]
  -- Now lower bound (P'.roots).card using S ∪ T
  have hcard_ge : (Polynomial.derivative P).roots.card ≥
      ∑ x ∈ S ∪ T, (Polynomial.derivative P).rootMultiplicity x := by
    have hsub : (S ∪ T).filter (fun x => x ∈ (Polynomial.derivative P).roots) ⊆
        (Polynomial.derivative P).roots.toFinset := by
      intro x hx; exact Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    calc (Polynomial.derivative P).roots.card
        = ∑ x ∈ (Polynomial.derivative P).roots.toFinset, (Polynomial.derivative P).roots.count x :=
          (Multiset.toFinset_sum_count_eq _).symm
      _ ≥ ∑ x ∈ (S ∪ T).filter (fun x => x ∈ (Polynomial.derivative P).roots),
            (Polynomial.derivative P).roots.count x :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ x ∈ S ∪ T, (Polynomial.derivative P).roots.count x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs with h
          · rfl
          · exact (Multiset.count_eq_zero.mpr h).symm
      _ = ∑ x ∈ S ∪ T, (Polynomial.derivative P).rootMultiplicity x := by
          refine Finset.sum_congr rfl (fun x _ => Polynomial.count_roots _)
  rw [Finset.sum_union hdisj] at hcard_ge
  have hS_bound : ∑ x ∈ S, (Polynomial.derivative P).rootMultiplicity x ≥
      ∑ x ∈ S, (P.rootMultiplicity x - 1) :=
    Finset.sum_le_sum (fun x _ => rootMultiplicity_le_derivative_add_one hP' x)
  have hS_sub : ∑ x ∈ S, (P.rootMultiplicity x - 1) + S.card = P.natDegree := by
    have h1 : ∀ x ∈ S, (P.rootMultiplicity x - 1) + 1 = P.rootMultiplicity x := by
      intro x hx
      have hpos : 0 < P.rootMultiplicity x := by
        rw [Polynomial.rootMultiplicity_pos hP0]
        exact (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hx)
      omega
    calc ∑ x ∈ S, (P.rootMultiplicity x - 1) + S.card
        = ∑ x ∈ S, ((P.rootMultiplicity x - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ x ∈ S, P.rootMultiplicity x := Finset.sum_congr rfl h1
      _ = P.natDegree := hsum_mult
  have hT_bound : ∑ x ∈ T, (Polynomial.derivative P).rootMultiplicity x ≥ T.card := by
    calc ∑ x ∈ T, (Polynomial.derivative P).rootMultiplicity x
        ≥ ∑ _x ∈ T, 1 := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          rw [Finset.mem_image] at hx
          rcases hx with ⟨i, _, rfl⟩
          have hpos : 0 < (Polynomial.derivative P).rootMultiplicity (c i) := by
            rw [Polynomial.rootMultiplicity_pos hP']
            exact hc_zero i
          omega
      _ = T.card := by simp
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hle_deg : (Polynomial.derivative P).roots.card ≤ (Polynomial.derivative P).natDegree :=
    Polynomial.card_roots' _
  omega

lemma splits_iterate_derivative {P : Polynomial ℝ} (hP : P.Splits) (n : ℕ) :
    (Polynomial.derivative^[n] P).Splits := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative ih

lemma natDegree_reverse_of_coeff_zero_ne {P : Polynomial ℝ} (h0 : P.coeff 0 ≠ 0) :
    P.reverse.natDegree = P.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hn]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self]
    exact h0

/-- Reversing a splitting polynomial with nonzero constant term preserves splitting. -/
theorem splits_reverse {P : Polynomial ℝ} (hP : P.Splits) (h0 : P.coeff 0 ≠ 0) :
    P.reverse.Splits := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at h0; exact h0 rfl
  have hprod : P = C P.leadingCoeff * (P.roots.map (fun r => X - C r)).prod :=
    Polynomial.Splits.eq_prod_roots hP
  have hroot_ne : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr hzero
    subst hzero
    have hev : P.eval 0 = 0 := (Polynomial.mem_roots hP0).mp hr
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
    exact h0 hev
  have hgen : ∀ (s : Multiset ℝ), (∀ r ∈ s, r ≠ 0) →
      (s.map (fun r => X - C r)).prod.reverse =
        C ((s.map (fun r => -r)).prod) * (s.map (fun r => X - C r⁻¹)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp only [Multiset.map_zero, Multiset.prod_zero, map_one, mul_one]
      ext n
      rw [Polynomial.coeff_reverse]
      cases n <;> simp [Polynomial.revAt]
    | cons a s ih =>
      intro hne
      have ha : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
      have hs : ∀ r ∈ s, r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hlin_rev : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
        ext n
        rw [Polynomial.coeff_reverse]
        match n with
        | 0 =>
          simp [mul_inv_cancel₀ ha]
        | 1 =>
          simp
        | n + 2 =>
          have h1 : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
          rw [h1]
          have hrev : Polynomial.revAt 1 (n + 2) = n + 2 := Polynomial.revAt_eq_self_of_lt (by omega)
          rw [hrev]
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X]
      have hmon1 : (X - C a).Monic := Polynomial.monic_X_sub_C a
      have hmon2 : (s.map (fun r => X - C r)).prod.Monic :=
        Polynomial.monic_multiset_prod_of_monic _ _ (fun q _ => Polynomial.monic_X_sub_C q)
      have hlc_ne : (X - C a).leadingCoeff * (s.map (fun r => X - C r)).prod.leadingCoeff ≠ 0 := by
        rw [hmon1.leadingCoeff, hmon2.leadingCoeff]; norm_num
      rw [Polynomial.reverse_mul hlc_ne, hlin_rev, ih hs, map_mul]
      ring
  have hmonP : (P.roots.map (fun r => X - C r)).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ (fun q _ => Polynomial.monic_X_sub_C q)
  have hlc_ne : (C P.leadingCoeff).leadingCoeff * (P.roots.map (fun r => X - C r)).prod.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_C, hmonP.leadingCoeff, mul_one]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hrev_eq : P.reverse =
      C (P.leadingCoeff * (P.roots.map (fun r => -r)).prod) *
        (P.roots.map (fun r => X - C r⁻¹)).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.reverse_mul hlc_ne, Polynomial.reverse_C, hgen P.roots hroot_ne, map_mul]
    ring
  rw [hrev_eq]
  apply Polynomial.Splits.mul (Polynomial.Splits.C _)
  have hsplits_prod : ∀ (s : Multiset ℝ), (s.map (fun r => X - C r⁻¹)).prod.Splits := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C a⁻¹) ih
  exact hsplits_prod P.roots

/-- A quadratic polynomial over `ℝ` that splits over `ℝ` has nonnegative discriminant. -/
lemma splits_quadratic_disc {Q : Polynomial ℝ} (hQ : Q.Splits) (hdeg : Q.natDegree = 2) :
    (Q.coeff 1) ^ 2 ≥ 4 * Q.coeff 0 * Q.coeff 2 := by
  have hcard : Q.roots.card = 2 := by rw [Polynomial.splits_iff_card_roots.mp hQ, hdeg]
  obtain ⟨r₁, hr₁⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Q.roots.card by omega)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr₁
  have hs_card : s.card = 1 := by rw [hs, Multiset.card_cons] at hcard; omega
  obtain ⟨r₂, hr₂⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr₂
  have ht0 : t = 0 := Multiset.card_eq_zero.mp (by rw [ht, Multiset.card_cons] at hs_card; omega)
  have hroots : Q.roots = {r₁, r₂} := by rw [hs, ht, ht0]; rfl
  have hprod : Q = C Q.leadingCoeff * ((X - C r₁) * (X - C r₂)) := by
    have := Polynomial.Splits.eq_prod_roots hQ
    rw [hroots] at this
    simpa [mul_assoc] using this
  have hlc : Q.coeff 2 = Q.leadingCoeff := by rw [← hdeg]; rfl
  have hc0 : Q.coeff 0 = Q.leadingCoeff * (r₁ * r₂) := by
    have := congrArg (fun p => p.coeff 0) hprod
    simpa [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ] using this
  have hc1 : Q.coeff 1 = -Q.leadingCoeff * (r₁ + r₂) := by
    have := congrArg (fun p => p.coeff 1) hprod
    simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at this
    linarith
  rw [hlc, hc0, hc1]
  have hsq : (Q.leadingCoeff * (r₁ - r₂)) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith

lemma coeff_iterate_derivative (P : Polynomial ℝ) (k n : ℕ) :
    (Polynomial.derivative^[k] P).coeff n = (Nat.descFactorial (n + k) k : ℝ) * P.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (n + 1)]
    have hdesc : Nat.descFactorial (n + (k + 1)) (k + 1) =
        Nat.descFactorial (n + 1 + k) k * (n + 1) := by
      have : n + (k + 1) = (n + 1) + k := by omega
      rw [this, Nat.descFactorial_succ]
      have hsub : n + 1 + k - k = n + 1 := by omega
      rw [hsub, mul_comm]
    rw [hdesc]
    have hadd : n + 1 + k = n + (k + 1) := by omega
    rw [hadd]
    push_cast
    ring

private lemma descFactorial_mul_sub_factorial (n k : ℕ) (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, mul_assoc, mul_left_comm]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
      rw [hsub, Nat.factorial_succ]
    rw [hfac]
    exact ih (by omega)

/-- **Newton's Inequalities ($d$-ULC)**: If `P : ℝ[X]` splits over `ℝ` with `natDegree = d` and
nonnegative coefficients, then `u_i = coeff i / C(d, i)` satisfies `u_i^2 ≥ u_{i-1} * u_{i+1}`. -/
theorem newton_inequality {P : Polynomial ℝ} (hP : P.Splits) (_hnn : ∀ j, 0 ≤ P.coeff j)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ P.natDegree) :
    (P.coeff i / (P.natDegree.choose i : ℝ)) ^ 2 ≥
      (P.coeff (i - 1) / (P.natDegree.choose (i - 1) : ℝ)) *
      (P.coeff (i + 1) / (P.natDegree.choose (i + 1) : ℝ)) := by
  set d := P.natDegree
  have hc_pos : ∀ j ≤ d, (0 : ℝ) < (d.choose j : ℝ) := fun j hj =>
    Nat.cast_pos.mpr (Nat.choose_pos hj)
  by_cases h0 : P.coeff (i - 1) = 0
  · rw [h0, zero_div, zero_mul]
    exact sq_nonneg _
  -- Step 1: Differentiate P (i - 1) times -> P₁ splits, degree d - (i - 1), P₁.coeff 0 ≠ 0
  let P₁ := Polynomial.derivative^[i - 1] P
  have hP₁_splits : P₁.Splits := splits_iterate_derivative hP (i - 1)
  have hP₁_coeff : ∀ n, P₁.coeff n = (Nat.descFactorial (n + (i - 1)) (i - 1) : ℝ) * P.coeff (n + (i - 1)) :=
    fun n => coeff_iterate_derivative P (i - 1) n
  have hP₁_c0 : P₁.coeff 0 ≠ 0 := by
    rw [hP₁_coeff 0, zero_add]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (le_refl _)))) h0
  have hP₁_deg : P₁.natDegree = d - (i - 1) := by
    have hP0 : P ≠ 0 := by intro h; exact h0 (by simp [h])
    have hle : P₁.natDegree ≤ d - (i - 1) := by
      have : ∀ k, (Polynomial.derivative^[k] P).natDegree ≤ d - k := by
        intro k; induction k with
        | zero => simp [d]
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have := Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] P)
          omega
      exact this (i - 1)
    have hcoeff_top : P₁.coeff (d - (i - 1)) ≠ 0 := by
      rw [hP₁_coeff (d - (i - 1))]
      have hadd : d - (i - 1) + (i - 1) = d := by omega
      rw [hadd]
      have hlc : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))) hlc
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_top)
  -- Step 2: Reverse P₁ -> P₂ splits, degree d - (i - 1)
  let P₂ := P₁.reverse
  have hP₂_splits : P₂.Splits := splits_reverse hP₁_splits hP₁_c0
  have hP₂_deg : P₂.natDegree = d - (i - 1) := by
    rw [natDegree_reverse_of_coeff_zero_ne hP₁_c0, hP₁_deg]
  -- Step 3: Differentiate P₂ (d - i - 1) times -> Q splits, degree 2!
  let Q := Polynomial.derivative^[d - i - 1] P₂
  have hQ_splits : Q.Splits := splits_iterate_derivative hP₂_splits (d - i - 1)
  have hQ_coeff : ∀ n, Q.coeff n =
      (Nat.descFactorial (n + (d - i - 1)) (d - i - 1) : ℝ) * P₂.coeff (n + (d - i - 1)) :=
    fun n => coeff_iterate_derivative P₂ (d - i - 1) n
  have hP₂_coeff : ∀ j ≤ d - (i - 1), P₂.coeff j = P₁.coeff (d - (i - 1) - j) := by
    intro j hj
    dsimp [P₂]
    rw [Polynomial.coeff_reverse]
    simp [hP₁_deg, hj]
  have hQ_c2_ne : Q.coeff 2 ≠ 0 := by
    rw [hQ_coeff 2, hP₂_coeff (2 + (d - i - 1)) (by omega)]
    have hsub : d - (i - 1) - (2 + (d - i - 1)) = 0 := by omega
    rw [hsub]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))) hP₁_c0
  have hQ_deg : Q.natDegree = 2 := by
    have hle : Q.natDegree ≤ 2 := by
      have hiter : ∀ k, (Polynomial.derivative^[k] P₂).natDegree ≤ P₂.natDegree - k := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have := Polynomial.natDegree_derivative_le (Polynomial.derivative^[k] P₂)
          omega
      have h1 : Q.natDegree ≤ P₂.natDegree - (d - i - 1) := hiter (d - i - 1)
      omega
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hQ_c2_ne)
  -- Step 4: Apply quadratic discriminant to Q!
  have hdisc := splits_quadratic_disc hQ_splits hQ_deg
  have hq0 : Q.coeff 0 = ((d - i - 1).factorial : ℝ) * (Nat.descFactorial (i + 1) (i - 1) : ℝ) * P.coeff (i + 1) := by
    rw [hQ_coeff 0, zero_add, hP₂_coeff (d - i - 1) (by omega)]
    have hsub : d - (i - 1) - (d - i - 1) = 2 := by omega
    rw [hsub, hP₁_coeff 2]
    have hadd : 2 + (i - 1) = i + 1 := by omega
    rw [hadd, Nat.descFactorial_self]
    ring
  have hq1 : Q.coeff 1 = (Nat.descFactorial (d - i) (d - i - 1) : ℝ) * (Nat.descFactorial i (i - 1) : ℝ) * P.coeff i := by
    rw [hQ_coeff 1, hP₂_coeff (1 + (d - i - 1)) (by omega)]
    have hsub : d - (i - 1) - (1 + (d - i - 1)) = 1 := by omega
    have h1 : 1 + (d - i - 1) = d - i := by omega
    have h2 : 1 + (i - 1) = i := by omega
    rw [hsub, h1, hP₁_coeff 1, h2]
    ring
  have hq2 : Q.coeff 2 = (Nat.descFactorial (d - i + 1) (d - i - 1) : ℝ) * ((i - 1).factorial : ℝ) * P.coeff (i - 1) := by
    rw [hQ_coeff 2, hP₂_coeff (2 + (d - i - 1)) (by omega)]
    have hsub : d - (i - 1) - (2 + (d - i - 1)) = 0 := by omega
    have h1 : 2 + (d - i - 1) = d - i + 1 := by omega
    rw [hsub, h1, hP₁_coeff 0, zero_add, Nat.descFactorial_self]
    ring
  rw [hq0, hq1, hq2] at hdisc
  have hfac1 : (Nat.descFactorial (d - i) (d - i - 1) : ℝ) = ((d - i : ℕ) : ℝ) * ((d - i - 1).factorial : ℝ) := by
    have h1 : (d - i).descFactorial (d - i - 1) = (d - i) * (d - i - 1).factorial := by
      have hfac := descFactorial_mul_sub_factorial (d - i) (d - i - 1) (by omega)
      have hsub : d - i - (d - i - 1) = 1 := by omega
      have hLHS : (d - i).factorial = (d - i) * (d - i - 1).factorial := by
        have hb : d - i = (d - i - 1) + 1 := by omega
        conv_lhs => rw [hb]
        rw [Nat.factorial_succ, ← hb]
      rw [hsub, Nat.factorial_one, mul_one, hLHS] at hfac
      exact hfac
    exact_mod_cast h1
  have hfac2 : (Nat.descFactorial (d - i + 1) (d - i - 1) : ℝ) =
      ((d - i + 1 : ℕ) : ℝ) * ((d - i : ℕ) : ℝ) * ((d - i - 1).factorial : ℝ) / 2 := by
    have h1 : Nat.descFactorial (d - i + 1) (d - i - 1) * 2 =
        (d - i + 1) * (d - i) * (d - i - 1).factorial := by
      have hfac := descFactorial_mul_sub_factorial (d - i + 1) (d - i - 1) (by omega)
      have hsub : d - i + 1 - (d - i - 1) = 2 := by omega
      have hLHS : (d - i + 1).factorial = (d - i + 1) * (d - i) * (d - i - 1).factorial := by
        have hb : d - i = (d - i - 1) + 1 := by omega
        rw [Nat.factorial_succ]
        conv_lhs => rw [hb]
        rw [Nat.factorial_succ, ← hb]
        ring
      rw [hsub, hLHS] at hfac
      exact hfac
    have h1r : (Nat.descFactorial (d - i + 1) (d - i - 1) : ℝ) * 2 =
        ((d - i + 1 : ℕ) : ℝ) * ((d - i : ℕ) : ℝ) * ((d - i - 1).factorial : ℝ) := by
      exact_mod_cast h1
    linarith
  have hfac3 : (Nat.descFactorial i (i - 1) : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
    have h1 : i.descFactorial (i - 1) = i * (i - 1).factorial := by
      have hfac := descFactorial_mul_sub_factorial i (i - 1) (by omega)
      have hsub : i - (i - 1) = 1 := by omega
      have hLHS : i.factorial = i * (i - 1).factorial := by
        have hb : i = (i - 1) + 1 := by omega
        conv_lhs => rw [hb]
        rw [Nat.factorial_succ, ← hb]
      rw [hsub, Nat.factorial_one, mul_one, hLHS] at hfac
      exact hfac
    exact_mod_cast h1
  have hfac4 : (Nat.descFactorial (i + 1) (i - 1) : ℝ) =
      ((i + 1 : ℕ) : ℝ) * (i : ℝ) * ((i - 1).factorial : ℝ) / 2 := by
    have h1 : Nat.descFactorial (i + 1) (i - 1) * 2 = (i + 1) * i * (i - 1).factorial := by
      have hfac := descFactorial_mul_sub_factorial (i + 1) (i - 1) (by omega)
      have hsub : i + 1 - (i - 1) = 2 := by omega
      have hLHS : (i + 1).factorial = (i + 1) * i * (i - 1).factorial := by
        have hb : i = (i - 1) + 1 := by omega
        rw [Nat.factorial_succ]
        conv_lhs => rw [hb]
        rw [Nat.factorial_succ, ← hb]
        ring
      rw [hsub, hLHS] at hfac
      exact hfac
    have h1r : (Nat.descFactorial (i + 1) (i - 1) : ℝ) * 2 =
        ((i + 1 : ℕ) : ℝ) * (i : ℝ) * ((i - 1).factorial : ℝ) := by
      exact_mod_cast h1
    linarith
  rw [hfac1, hfac2, hfac3, hfac4] at hdisc
  have hf_pos1 : (0 : ℝ) < ((d - i - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf_pos2 : (0 : ℝ) < ((i - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdi_pos : (0 : ℝ) < ((d - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hraw : ((d - i : ℕ) : ℝ) * (i : ℝ) * (P.coeff i) ^ 2 ≥
      ((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ) * P.coeff (i + 1) * P.coeff (i - 1) := by
    have hfactor : (((d - i - 1).factorial : ℝ) * ((i - 1).factorial : ℝ)) ^ 2 *
        (((d - i : ℕ) : ℝ) * (i : ℝ)) > 0 := by positivity
    have hdiff : ((((d - i - 1).factorial : ℝ) * ((i - 1).factorial : ℝ)) ^ 2 *
        (((d - i : ℕ) : ℝ) * (i : ℝ))) *
        (((d - i : ℕ) : ℝ) * (i : ℝ) * (P.coeff i) ^ 2 -
          ((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ) * P.coeff (i + 1) * P.coeff (i - 1)) ≥ 0 := by
      linarith [hdisc]
    nlinarith
  have hbin1 : (d.choose (i - 1) : ℝ) * ((d - i + 1 : ℕ) : ℝ) = (d.choose i : ℝ) * (i : ℝ) := by
    have hnat : d.choose (i - 1) * (d - i + 1) = d.choose i * i := by
      have hb : i = (i - 1) + 1 := by omega
      have := Nat.choose_succ_right_eq d (i - 1)
      have hsub : d - (i - 1) = d - i + 1 := by omega
      rw [← hb, hsub] at this
      omega
    exact_mod_cast hnat
  have hbin2 : (d.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) = (d.choose i : ℝ) * ((d - i : ℕ) : ℝ) := by
    have hnat : d.choose (i + 1) * (i + 1) = d.choose i * (d - i) := by
      have := Nat.choose_succ_right_eq d i
      omega
    exact_mod_cast hnat
  have hci : (0 : ℝ) < (d.choose i : ℝ) := hc_pos i (by omega)
  have hcm : (0 : ℝ) < (d.choose (i - 1) : ℝ) := hc_pos (i - 1) (by omega)
  have hcp : (0 : ℝ) < (d.choose (i + 1) : ℝ) := hc_pos (i + 1) (by omega)
  rw [ge_iff_le, div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hcm hcp) (sq_pos_of_pos hci)]
  have hprod_eq : (d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ) *
      (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ)) =
      (d.choose i : ℝ) ^ 2 * ((i : ℝ) * ((d - i : ℕ) : ℝ)) := by
    calc (d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ))
        = ((d.choose (i - 1) : ℝ) * ((d - i + 1 : ℕ) : ℝ)) * ((d.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) := by ring
      _ = ((d.choose i : ℝ) * (i : ℝ)) * ((d.choose i : ℝ) * ((d - i : ℕ) : ℝ)) := by rw [hbin1, hbin2]
      _ = (d.choose i : ℝ) ^ 2 * ((i : ℝ) * ((d - i : ℕ) : ℝ)) := by ring
  have hpos_ip : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ) := by positivity
  nlinarith [hraw, hprod_eq]

/-- Plain log-concavity follows from Newton's inequality. -/
lemma log_concave_of_splits {P : Polynomial ℝ} (hP : P.Splits) (hnn : ∀ j, 0 ≤ P.coeff j)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ P.natDegree) :
    (P.coeff i) ^ 2 ≥ P.coeff (i - 1) * P.coeff (i + 1) := by
  have hN := newton_inequality hP hnn hi1 hi2
  set d := P.natDegree
  have hci : (0 : ℝ) < (d.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcm : (0 : ℝ) < (d.choose (i - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcp : (0 : ℝ) < (d.choose (i + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hbin1 : (d.choose (i - 1) : ℝ) * ((d - i + 1 : ℕ) : ℝ) = (d.choose i : ℝ) * (i : ℝ) := by
    have hnat : d.choose (i - 1) * (d - i + 1) = d.choose i * i := by
      have hb : i = (i - 1) + 1 := by omega
      have := Nat.choose_succ_right_eq d (i - 1)
      have hsub : d - (i - 1) = d - i + 1 := by omega
      rw [← hb, hsub] at this; omega
    exact_mod_cast hnat
  have hbin2 : (d.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) = (d.choose i : ℝ) * ((d - i : ℕ) : ℝ) := by
    have hnat : d.choose (i + 1) * (i + 1) = d.choose i * (d - i) := by
      have := Nat.choose_succ_right_eq d i; omega
    exact_mod_cast hnat
  have hbin_lc : (d.choose i : ℝ) ^ 2 ≥ (d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ) := by
    have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ) := by positivity
    have h1 : (d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ)) =
        (d.choose i : ℝ) ^ 2 * ((i : ℝ) * ((d - i : ℕ) : ℝ)) := by
      calc _ = ((d.choose (i - 1) : ℝ) * ((d - i + 1 : ℕ) : ℝ)) * ((d.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) := by ring
        _ = ((d.choose i : ℝ) * (i : ℝ)) * ((d.choose i : ℝ) * ((d - i : ℕ) : ℝ)) := by rw [hbin1, hbin2]
        _ = _ := by ring
    have h2 : (i : ℝ) * ((d - i : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * ((d - i + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    nlinarith [sq_nonneg (d.choose i : ℝ)]
  rw [ge_iff_le, div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hcm hcp) (sq_pos_of_pos hci)] at hN
  have hprod_nn : 0 ≤ P.coeff (i - 1) * P.coeff (i + 1) := mul_nonneg (hnn _) (hnn _)
  have h1 : P.coeff (i - 1) * P.coeff (i + 1) * ((d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ)) ≤
      P.coeff (i - 1) * P.coeff (i + 1) * (d.choose i : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hbin_lc hprod_nn
  have h2 : P.coeff (i - 1) * P.coeff (i + 1) * ((d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ)) ≤
      P.coeff i ^ 2 * ((d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ)) := le_trans h1 hN
  have hmp : 0 < (d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ) := mul_pos hcm hcp
  nlinarith

/-- Every coefficient `coeff j` for `j ≤ natDegree` of a real-rooted `ℕ[X]` polynomial with
`coeff 0 = 1` is strictly positive. -/
lemma coeff_pos_of_isRealRooted {P : Polynomial ℕ} (hP : IsRealRooted P) (h0 : P.coeff 0 = 1)
    {j : ℕ} (hj : j ≤ P.natDegree) : 0 < P.coeff j := by
  have hPR : (P.map (Nat.castRingHom ℝ)).Splits := hP
  have hdegR : (P.map (Nat.castRingHom ℝ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Nat.cast_injective _
  have hP_ne : P.map (Nat.castRingHom ℝ) ≠ 0 := by
    intro h; have := congrArg (fun q => q.coeff 0) h; simp [h0] at this
  have hprod := Polynomial.Splits.eq_prod_roots hPR
  have hroots_neg : ∀ r ∈ (P.map (Nat.castRingHom ℝ)).roots, r < 0 := by
    intro r hr
    have hev : (P.map (Nat.castRingHom ℝ)).eval r = 0 := (Polynomial.mem_roots hP_ne).mp hr
    by_contra hge
    push Not at hge
    have hge1 : 1 ≤ (P.map (Nat.castRingHom ℝ)).eval r := by
      rw [Polynomial.eval_eq_sum_range]
      have h0mem : 0 ∈ Finset.range ((P.map (Nat.castRingHom ℝ)).natDegree + 1) :=
        Finset.mem_range.mpr (Nat.succ_pos _)
      have hsum := Finset.single_le_sum
        (f := fun k => (P.map (Nat.castRingHom ℝ)).coeff k * r ^ k)
        (fun k _ => mul_nonneg (by simp) (pow_nonneg hge k)) h0mem
      simpa [h0] using hsum
    linarith
  have hlc_pos : 0 < (P.map (Nat.castRingHom ℝ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdegR, Polynomial.coeff_map]
    have hne : P.coeff P.natDegree ≠ 0 := by
      intro h; have := Polynomial.leadingCoeff_eq_zero.mp h; rw [this, Polynomial.coeff_zero] at h0; omega
    simpa using Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hne)
  have hpos_prod : ∀ (s : Multiset ℝ), (∀ r ∈ s, r < 0) →
      ∀ k ≤ s.card, 0 < (s.map (fun r => X - C r)).prod.coeff k := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _ k hk; simp at hk; subst hk; simp
    | cons a s ih_s =>
      intro hall k hk
      have ha : a < 0 := hall a (Multiset.mem_cons_self a s)
      have hs : ∀ r ∈ s, r < 0 := fun r hr => hall r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      set Q := (s.map (fun r => X - C r)).prod
      have hcoeff : ((X - C a) * Q).coeff k = (if k = 0 then 0 else Q.coeff (k - 1)) + (-a) * Q.coeff k := by
        cases k with
        | zero => simp [sub_mul]
        | succ k => simp [sub_mul]; ring
      rw [hcoeff]
      have hQ_nn : ∀ t, 0 ≤ Q.coeff t := by
        intro t
        by_cases ht : t ≤ s.card
        · exact le_of_lt (ih_s hs t ht)
        · have hdegQ : Q.natDegree ≤ s.card := by
            have h1 := Polynomial.natDegree_multiset_prod_le (s.map (fun r => X - C r))
            simp [Q, Multiset.map_map] at h1 ⊢
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      cases k with
      | zero =>
        simp only [ite_true, zero_add]
        exact mul_pos (by linarith) (ih_s hs 0 (Nat.zero_le _))
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have h1 : 0 < Q.coeff k := ih_s hs k (by simp at hk; omega)
        have h2 : 0 ≤ (-a) * Q.coeff (k + 1) := mul_nonneg (by linarith) (hQ_nn _)
        linarith
  have hcard : (P.map (Nat.castRingHom ℝ)).roots.card = P.natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp hPR, hdegR]
  have hpos_j : 0 < (P.map (Nat.castRingHom ℝ)).coeff j := by
    rw [hprod, Polynomial.coeff_C_mul]
    exact mul_pos hlc_pos (hpos_prod _ hroots_neg j (by omega))
  simp only [Polynomial.coeff_map, eq_natCast, Nat.cast_pos] at hpos_j
  exact hpos_j

/-- Real-rooted nonnegative polynomials with `coeff 0 = 1` are unimodal: once coefficients
stop strictly increasing, they remain non-increasing. -/
lemma unimodal_of_splits_nat {P : Polynomial ℕ} (hP : IsRealRooted P) (h0 : P.coeff 0 = 1) :
    ∀ m, P.coeff (m + 1) ≤ P.coeff m → ∀ j ≥ m, P.coeff (j + 1) ≤ P.coeff j := by
  intro m hm j hj
  induction j, hj using Nat.le_induction with
  | base => exact hm
  | succ j hmj ih =>
    by_cases hdeg : j + 1 + 1 ≤ P.natDegree
    · have hPR : (P.map (Nat.castRingHom ℝ)).Splits := hP
      have hdegR : (P.map (Nat.castRingHom ℝ)).natDegree = P.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Nat.cast_injective _
      have hlc := log_concave_of_splits hPR (fun t => by simp) (i := j + 1) (by omega) (by omega)
      simp only [Polynomial.coeff_map, eq_natCast, Nat.add_sub_cancel] at hlc
      have hlcN : P.coeff (j + 1) * P.coeff (j + 1) ≥ P.coeff j * P.coeff (j + 1 + 1) := by
        have hcast : ((P.coeff (j + 1) * P.coeff (j + 1) : ℕ) : ℝ) ≥
            ((P.coeff j * P.coeff (j + 1 + 1) : ℕ) : ℝ) := by
          push_cast; nlinarith [hlc]
        exact_mod_cast hcast
      have hpos : 0 < P.coeff (j + 1) := coeff_pos_of_isRealRooted hP h0 (by omega)
      by_contra hlt
      push Not at hlt
      have hmul : P.coeff (j + 1) * P.coeff (j + 1) < P.coeff j * P.coeff (j + 1 + 1) := by
        calc P.coeff (j + 1) * P.coeff (j + 1)
            ≤ P.coeff j * P.coeff (j + 1) := Nat.mul_le_mul_right _ ih
          _ < P.coeff j * P.coeff (j + 1 + 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    · have hzero : P.coeff (j + 1 + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      omega

/-! ## Section 3: Factor Peeling via Simplicial Joins -/

/-- `HasRealizablePrefix P k` asserts that the first-difference vector
`(h_0, h_1 - h_0, ..., h_k - h_{k-1})` is the `f`-vector of a finite simplicial complex
with no faces of cardinality `> k`. -/
def HasRealizablePrefix (P : Polynomial ℕ) (k : ℕ) : Prop :=
  ∃ Δ : Finset (Finset ℕ), IsSimplicialComplex Δ ∧
    (∀ i ≤ k, faceCount Δ i = if i = 0 then P.coeff 0 else P.coeff i - P.coeff (i - 1)) ∧
    (∀ i, k < i → faceCount Δ i = 0)

lemma faceCount_zero_iff {Δ : Finset (Finset ℕ)} {i : ℕ} :
    faceCount Δ i = 0 ↔ ∀ s ∈ Δ, s.card ≠ i := by
  unfold faceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- A fresh vertex strictly larger than every vertex appearing in `Δ`. -/
def freshVertex (Δ : Finset (Finset ℕ)) : ℕ :=
  1 + (Δ.biUnion id).sup id

lemma freshVertex_add_notMem {Δ : Finset (Finset ℕ)} {s : Finset ℕ} (hs : s ∈ Δ) (j : ℕ) :
    freshVertex Δ + j ∉ s := by
  intro hmem
  have h1 : freshVertex Δ + j ∈ Δ.biUnion id :=
    Finset.mem_biUnion.mpr ⟨s, hs, hmem⟩
  have h2 : freshVertex Δ + j ≤ (Δ.biUnion id).sup id :=
    Finset.le_sup (f := id) h1
  unfold freshVertex at h2
  omega

/-- Taking the `k`-skeleton preserves being a simplicial complex and keeps face counts `≤ k`. -/
lemma skeleton_simplicial {Δ : Finset (Finset ℕ)} (hΔ : IsSimplicialComplex Δ) (k : ℕ) :
    IsSimplicialComplex (Δ.filter (fun s => s.card ≤ k)) ∧
      (∀ i ≤ k, faceCount (Δ.filter (fun s => s.card ≤ k)) i = faceCount Δ i) ∧
      (∀ i, k < i → faceCount (Δ.filter (fun s => s.card ≤ k)) i = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mem_filter]; exact ⟨hΔ.1, by simp⟩
  · intro s hs t hts
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hΔ.2 s hs.1 t hts, le_trans (Finset.card_le_card hts) hs.2⟩
  · intro i hik
    unfold faceCount
    congr 1
    ext s
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hs, _⟩, hc⟩; exact ⟨hs, hc⟩
    · rintro ⟨hs, hc⟩; exact ⟨⟨hs, by omega⟩, hc⟩
  · intro i hki
    rw [faceCount_zero_iff]
    intro s hs
    rw [Finset.mem_filter] at hs
    omega

/-- Deleting arbitrary faces of the top dimension `m ≥ 1` preserves being a simplicial complex. -/
lemma trim_top_faces {Δ : Finset (Finset ℕ)} (hΔ : IsSimplicialComplex Δ) {m n : ℕ}
    (hm : 1 ≤ m) (_htop : ∀ i, m < i → faceCount Δ i = 0) (hn : n ≤ faceCount Δ m) :
    ∃ Δ' : Finset (Finset ℕ), IsSimplicialComplex Δ' ∧
      (∀ i < m, faceCount Δ' i = faceCount Δ i) ∧
      faceCount Δ' m = n ∧
      (∀ i, m < i → faceCount Δ' i = 0) := by
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hn
  let Δ' := Δ.filter (fun s => s.card < m) ∪ A
  refine ⟨Δ', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Finset.mem_union_left
    rw [Finset.mem_filter]
    exact ⟨hΔ.1, by simp; omega⟩
  · intro s hs t hts
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · rw [Finset.mem_filter] at hs1
      apply Finset.mem_union_left
      rw [Finset.mem_filter]
      exact ⟨hΔ.2 s hs1.1 t hts, lt_of_le_of_lt (Finset.card_le_card hts) hs1.2⟩
    · have hs_in : s ∈ Δ ∧ s.card = m := Finset.mem_filter.mp (hA_sub hs2)
      rcases eq_or_lt_of_le (Finset.card_le_card hts) with hcard_eq | hcard_lt
      · have hteq : t = s := Finset.eq_of_subset_of_card_le hts (by omega)
        rw [hteq]
        exact Finset.mem_union_right _ hs2
      · apply Finset.mem_union_left
        rw [Finset.mem_filter]
        exact ⟨hΔ.2 s hs_in.1 t hts, by omega⟩
  · intro i him
    unfold faceCount
    have hfilt : Δ'.filter (fun s => s.card = i) = Δ.filter (fun s => s.card = i) := by
      ext s
      simp only [Δ', Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨⟨hs, _⟩ | hsA, hcard⟩
        · exact ⟨hs, hcard⟩
        · have := (Finset.mem_filter.mp (hA_sub hsA)).2; omega
      · rintro ⟨hs, hcard⟩
        exact ⟨Or.inl ⟨hs, by omega⟩, hcard⟩
    rw [hfilt]
  · unfold faceCount
    have hfilt : Δ'.filter (fun s => s.card = m) = A := by
      ext s
      simp only [Δ', Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨⟨_, hlt⟩ | hsA, hcard⟩
        · omega
        · exact hsA
      · intro hsA
        exact ⟨Or.inr hsA, (Finset.mem_filter.mp (hA_sub hsA)).2⟩
    rw [hfilt, hA_card]
  · intro i hmi
    rw [faceCount_zero_iff]
    intro s hs
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · rw [Finset.mem_filter] at hs1; omega
    · have := (Finset.mem_filter.mp (hA_sub hs2)).2; omega

/-- Helper: image by `insert v` of a family not containing `v` shifts face counts by 1. -/
private lemma card_filter_image_insert {Δ : Finset (Finset ℕ)} {v : ℕ}
    (hv : ∀ s ∈ Δ, v ∉ s) (i : ℕ) :
    ((Δ.image (insert v)).filter (fun s => s.card = i)).card =
      if i = 0 then 0 else faceCount Δ (i - 1) := by
  cases i with
  | zero =>
    simp only [ite_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    rw [Finset.mem_image] at hs
    rcases hs with ⟨t, _, rfl⟩
    simp
  | succ i =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, faceCount]
    have hfilt : (Δ.image (insert v)).filter (fun s => s.card = i + 1) =
        (Δ.filter (fun t => t.card = i)).image (insert v) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hcard⟩
        rw [Finset.card_insert_of_notMem (hv t ht)] at hcard
        exact ⟨t, ⟨ht, by omega⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hcard⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, by rw [Finset.card_insert_of_notMem (hv t ht), hcard]⟩
    rw [hfilt]
    apply Finset.card_image_of_injOn
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hv t₁ (Finset.mem_filter.mp ht₁).1
    have h2 := hv t₂ (Finset.mem_filter.mp ht₂).1
    have := congrArg (fun s => s.erase v) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

/-- Given a real-rooted `R : ℕ[X]` with `R.coeff 0 = 1` and `k : ℕ`, let `m` be the largest
index `≤ k` such that `R` is strictly increasing on `0, ..., m`. -/
private lemma exists_max_strict_prefix (R : Polynomial ℕ) (k : ℕ) :
    ∃ m ≤ k, (∀ i < m, R.coeff i < R.coeff (i + 1)) ∧ (m < k → R.coeff (m + 1) ≤ R.coeff m) := by
  induction k with
  | zero => exact ⟨0, le_refl 0, fun _ h => by omega, fun h => by omega⟩
  | succ k ih =>
    rcases ih with ⟨m, hmk, hinc, hstop⟩
    by_cases heq : m = k
    · subst heq
      by_cases hlt : R.coeff m < R.coeff (m + 1)
      · refine ⟨m + 1, le_refl _, ?_, fun h => by omega⟩
        intro i hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h1 | rfl
        · exact hinc i h1
        · exact hlt
      · push Not at hlt
        exact ⟨m, by omega, hinc, fun _ => hlt⟩
    · refine ⟨m, by omega, hinc, fun _ => hstop (by omega)⟩

/-- **Cone Peeling Lemma (`1 + X`)**: If `P = (1 + X) * R` with `R` real-rooted and `R.coeff 0 = 1`,
and `R` realizes every strictly increasing initial prefix, then `P` realizes its prefix `k`. -/
lemma peel_one_add_X {P R : Polynomial ℕ} (hP : P = (1 + X) * R)
    (hR : IsRealRooted R) (hR0 : R.coeff 0 = 1)
    (hIH : ∀ m, (∀ i < m, R.coeff i < R.coeff (i + 1)) → HasRealizablePrefix R m)
    {k : ℕ} (hincP : ∀ i < k, P.coeff i < P.coeff (i + 1)) :
    HasRealizablePrefix P k := by
  have hPcoeff : ∀ n, P.coeff n = R.coeff n + if n = 0 then 0 else R.coeff (n - 1) := by
    intro n
    rw [hP, add_mul, one_mul, Polynomial.coeff_add]
    cases n with
    | zero => simp
    | succ n => simp [Polynomial.coeff_X_mul]
  have hPcoeff_succ : ∀ n, P.coeff (n + 1) = R.coeff (n + 1) + R.coeff n := by
    intro n; simpa using hPcoeff (n + 1)
  have hP0 : P.coeff 0 = 1 := by simp [hPcoeff 0, hR0]
  obtain ⟨m, hmk, hincR, hstopR⟩ := exists_max_strict_prefix R k
  obtain ⟨Δ, hΔ_sc, hΔ_fc, hΔ_gt⟩ := hIH m hincR
  let v := freshVertex Δ
  have hv : ∀ s ∈ Δ, v ∉ s := fun s hs => by simpa [v] using freshVertex_add_notMem hs 0
  let cone := Δ ∪ Δ.image (insert v)
  have hcone_disj : Disjoint Δ (Δ.image (insert v)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_image] at hs2
    rcases hs2 with ⟨t, _, rfl⟩
    exact hv _ hs1 (Finset.mem_insert_self v t)
  have hcone_sc : IsSimplicialComplex cone := by
    refine ⟨Finset.mem_union_left _ hΔ_sc.1, ?_⟩
    intro s hs t hts
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · exact Finset.mem_union_left _ (hΔ_sc.2 s hs1 t hts)
    · rw [Finset.mem_image] at hs2
      rcases hs2 with ⟨u, hu, rfl⟩
      by_cases hvt : v ∈ t
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨t.erase v, hΔ_sc.2 u hu (t.erase v) ?_, Finset.insert_erase hvt⟩
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hxu := Finset.mem_insert.mp (hts hx'.2)
        rcases hxu with rfl | hxu
        · exact absurd rfl hx'.1
        · exact hxu
      · apply Finset.mem_union_left
        apply hΔ_sc.2 u hu t
        intro x hx
        have hxu := Finset.mem_insert.mp (hts hx)
        rcases hxu with rfl | hxu
        · exact absurd hx hvt
        · exact hxu
  have hcone_fc : ∀ i, faceCount cone i =
      faceCount Δ i + if i = 0 then 0 else faceCount Δ (i - 1) := by
    intro i
    unfold faceCount
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcone_disj)]
    rw [card_filter_image_insert hv i]
    rfl
  have hcone_match : ∀ i ≤ m, faceCount cone i =
      if i = 0 then P.coeff 0 else P.coeff i - P.coeff (i - 1) := by
    intro i him
    rw [hcone_fc i]
    cases i with
    | zero => simp [hΔ_fc 0 (Nat.zero_le m), hR0, hP0]
    | succ i =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hΔ_fc (i + 1) him, hΔ_fc i (by omega)]
      have h1 := hPcoeff_succ i
      cases i with
      | zero =>
        have hlt := hincR 0 (by omega)
        simp only [Nat.succ_ne_zero, ite_false, ite_true, zero_add, Nat.reduceSub] at h1 hlt ⊢
        omega
      | succ i =>
        have h2 := hPcoeff_succ i
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1 h2 ⊢
        have hlt1 := hincR i (by omega)
        have hlt2 := hincR (i + 1) (by omega)
        omega
  rcases eq_or_lt_of_le hmk with rfl | hmlt
  · -- k = m: take k-skeleton of cone
    have ⟨hsc, hfc, hgt⟩ := skeleton_simplicial hcone_sc m
    refine ⟨cone.filter (fun s => s.card ≤ m), hsc, ?_, hgt⟩
    intro i him
    rw [hfc i him, hcone_match i him]
  · -- m < k: by unimodality of R, k = m + 1
    have hstop : R.coeff (m + 1) ≤ R.coeff m := hstopR hmlt
    have huni : ∀ j ≥ m, R.coeff (j + 1) ≤ R.coeff j := unimodal_of_splits_nat hR hR0 m hstop
    have hk_eq : k = m + 1 := by
      by_contra hne
      have hge : m + 2 ≤ k := by omega
      have hinc2 := hincP (m + 1) (by omega)
      have h1 := hPcoeff_succ m
      have h2 := hPcoeff_succ (m + 1)
      have hu1 := huni m (le_refl m)
      have hu2 := huni (m + 1) (by omega)
      omega
    subst hk_eq
    have hcone_top : ∀ i, m + 1 < i → faceCount cone i = 0 := by
      intro i hi
      rw [hcone_fc i]
      simp only [show i ≠ 0 by omega, ite_false]
      rw [hΔ_gt i (by omega), hΔ_gt (i - 1) (by omega)]
    have htarget_le : P.coeff (m + 1) - P.coeff m ≤ faceCount cone (m + 1) := by
      rw [hcone_fc (m + 1)]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hΔ_gt (m + 1) (by omega), zero_add, hΔ_fc m (le_refl m)]
      have h1 := hPcoeff_succ m
      cases m with
      | zero =>
        simp only [ite_true, zero_add] at h1 hstop ⊢
        omega
      | succ m =>
        have h2 := hPcoeff_succ m
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1 h2 ⊢
        have := hincR m (by omega)
        omega
    obtain ⟨Δ', hΔ'_sc, hΔ'_lt, hΔ'_eq, hΔ'_gt⟩ :=
      trim_top_faces hcone_sc (by omega) hcone_top htarget_le
    refine ⟨Δ', hΔ'_sc, ?_, hΔ'_gt⟩
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · rw [hΔ'_lt i hlt, hcone_match i (by omega)]
    · simpa using hΔ'_eq

/-- **Double-Vertex Join Peeling Lemma (`1 + 2 * X`)**: If `P = (1 + 2 * X) * R` with `R`
real-rooted and `R.coeff 0 = 1`, and `R` realizes every strictly increasing initial prefix,
then `P` realizes its prefix `k`. -/
lemma peel_one_add_two_X {P R : Polynomial ℕ} (hP : P = (1 + C 2 * X) * R)
    (hR : IsRealRooted R) (hR0 : R.coeff 0 = 1)
    (hIH : ∀ m, (∀ i < m, R.coeff i < R.coeff (i + 1)) → HasRealizablePrefix R m)
    {k : ℕ} (hincP : ∀ i < k, P.coeff i < P.coeff (i + 1)) :
    HasRealizablePrefix P k := by
  have hPcoeff : ∀ n, P.coeff n = R.coeff n + 2 * (if n = 0 then 0 else R.coeff (n - 1)) := by
    intro n
    rw [hP, add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases n with
    | zero => simp
    | succ n => simp [Polynomial.coeff_X_mul]
  have hPcoeff_succ : ∀ n, P.coeff (n + 1) = R.coeff (n + 1) + 2 * R.coeff n := by
    intro n; simpa using hPcoeff (n + 1)
  have hP0 : P.coeff 0 = 1 := by simp [hPcoeff 0, hR0]
  obtain ⟨m, hmk, hincR, hstopR⟩ := exists_max_strict_prefix R k
  obtain ⟨Δ, hΔ_sc, hΔ_fc, hΔ_gt⟩ := hIH m hincR
  let v₀ := freshVertex Δ
  let v₁ := freshVertex Δ + 1
  have hv₀ : ∀ s ∈ Δ, v₀ ∉ s := fun s hs => by simpa [v₀] using freshVertex_add_notMem hs 0
  have hv₁ : ∀ s ∈ Δ, v₁ ∉ s := fun s hs => freshVertex_add_notMem hs 1
  let join2 := Δ ∪ Δ.image (insert v₀) ∪ Δ.image (insert v₁)
  have hd01 : Disjoint Δ (Δ.image (insert v₀)) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
    exact hv₀ _ hs1 (Finset.mem_insert_self v₀ t)
  have hd_2 : Disjoint (Δ ∪ Δ.image (insert v₀)) (Δ.image (insert v₁)) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
    rcases Finset.mem_union.mp hs1 with hs | hs
    · exact hv₁ _ hs (Finset.mem_insert_self v₁ t)
    · rcases Finset.mem_image.mp hs with ⟨u, hu, heq⟩
      have hmem : v₁ ∈ insert v₀ u := heq ▸ Finset.mem_insert_self v₁ t
      rcases Finset.mem_insert.mp hmem with heqv | hmemu
      · dsimp [v₀, v₁] at heqv; omega
      · exact hv₁ u hu hmemu
  have hjoin_sc : IsSimplicialComplex join2 := by
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hΔ_sc.1), ?_⟩
    intro s hs t hts
    have hstep_cone : ∀ {v : ℕ} {u : Finset ℕ}, (∀ w ∈ Δ, v ∉ w) → u ∈ Δ → t ⊆ insert v u →
        t ∈ Δ ∨ t ∈ Δ.image (insert v) := by
      intro v u hv hu hsub
      by_cases hvt : v ∈ t
      · right
        rw [Finset.mem_image]
        refine ⟨t.erase v, hΔ_sc.2 u hu (t.erase v) ?_, Finset.insert_erase hvt⟩
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hsub hx'.2) with rfl | hxu
        · exact absurd rfl hx'.1
        · exact hxu
      · left
        apply hΔ_sc.2 u hu t
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxu
        · exact absurd hx hvt
        · exact hxu
    rcases Finset.mem_union.mp hs with hs12 | hs3
    · rcases Finset.mem_union.mp hs12 with hs1 | hs2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hΔ_sc.2 s hs1 t hts))
      · rcases Finset.mem_image.mp hs2 with ⟨u, hu, rfl⟩
        rcases hstep_cone hv₀ hu hts with ht1 | ht2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht1)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ht2)
    · rcases Finset.mem_image.mp hs3 with ⟨u, hu, rfl⟩
      rcases hstep_cone hv₁ hu hts with ht1 | ht2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht1)
      · exact Finset.mem_union_right _ ht2
  have hjoin_fc : ∀ i, faceCount join2 i =
      faceCount Δ i + 2 * (if i = 0 then 0 else faceCount Δ (i - 1)) := by
    intro i
    unfold faceCount
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd_2)]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd01)]
    rw [card_filter_image_insert hv₀ i, card_filter_image_insert hv₁ i]
    have : ∀ a b : ℕ, a + b + b = a + 2 * b := fun a b => by omega
    exact this _ _
  have hjoin_match : ∀ i ≤ m, faceCount join2 i =
      if i = 0 then P.coeff 0 else P.coeff i - P.coeff (i - 1) := by
    intro i him
    rw [hjoin_fc i]
    cases i with
    | zero => simp [hΔ_fc 0 (Nat.zero_le m), hR0, hP0]
    | succ i =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hΔ_fc (i + 1) him, hΔ_fc i (by omega)]
      have h1 := hPcoeff_succ i
      cases i with
      | zero =>
        have hlt := hincR 0 (by omega)
        simp only [Nat.succ_ne_zero, ite_false, ite_true, zero_add, Nat.reduceSub] at h1 hlt ⊢
        omega
      | succ i =>
        have h2 := hPcoeff_succ i
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1 h2 ⊢
        have hlt1 := hincR i (by omega)
        have hlt2 := hincR (i + 1) (by omega)
        omega
  rcases eq_or_lt_of_le hmk with rfl | hmlt
  · have ⟨hsc, hfc, hgt⟩ := skeleton_simplicial hjoin_sc m
    refine ⟨join2.filter (fun s => s.card ≤ m), hsc, ?_, hgt⟩
    intro i him; rw [hfc i him, hjoin_match i him]
  · have hstop : R.coeff (m + 1) ≤ R.coeff m := hstopR hmlt
    have huni : ∀ j ≥ m, R.coeff (j + 1) ≤ R.coeff j := unimodal_of_splits_nat hR hR0 m hstop
    have hk_eq : k = m + 1 := by
      by_contra hne
      have hge : m + 2 ≤ k := by omega
      have hinc2 := hincP (m + 1) (by omega)
      have h1 := hPcoeff_succ m
      have h2 := hPcoeff_succ (m + 1)
      have hu1 := huni m (le_refl m)
      have hu2 := huni (m + 1) (by omega)
      omega
    subst hk_eq
    have hjoin_top : ∀ i, m + 1 < i → faceCount join2 i = 0 := by
      intro i hi
      rw [hjoin_fc i]
      simp only [show i ≠ 0 by omega, ite_false]
      rw [hΔ_gt i (by omega), hΔ_gt (i - 1) (by omega)]
    have htarget_le : P.coeff (m + 1) - P.coeff m ≤ faceCount join2 (m + 1) := by
      rw [hjoin_fc (m + 1)]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hΔ_gt (m + 1) (by omega), zero_add, hΔ_fc m (le_refl m)]
      have h1 := hPcoeff_succ m
      cases m with
      | zero => simp only [ite_true, zero_add] at h1 hstop ⊢; omega
      | succ m =>
        have h2 := hPcoeff_succ m
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1 h2 ⊢
        have := hincR m (by omega); omega
    obtain ⟨Δ', hΔ'_sc, hΔ'_lt, hΔ'_eq, hΔ'_gt⟩ :=
      trim_top_faces hjoin_sc (by omega) hjoin_top htarget_le
    refine ⟨Δ', hΔ'_sc, ?_, hΔ'_gt⟩
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · rw [hΔ'_lt i hlt, hjoin_match i (by omega)]
    · simpa using hΔ'_eq

/-- **Quadratic Factor Peeling Lemma (`1 + 3 * X + X ^ 2`)**: Join with the 3-vertex, 1-edge
complex `Σ₀ = {∅, {v₀}, {v₁}, {v₂}, {v₀, v₁}}` whose `f`-polynomial is `1 + 3*t + t^2`. -/
lemma peel_quadratic_31 {P R : Polynomial ℕ} (hP : P = (1 + C 3 * X + X ^ 2) * R)
    (hR : IsRealRooted R) (hR0 : R.coeff 0 = 1)
    (hIH : ∀ m, (∀ i < m, R.coeff i < R.coeff (i + 1)) → HasRealizablePrefix R m)
    {k : ℕ} (hincP : ∀ i < k, P.coeff i < P.coeff (i + 1)) :
    HasRealizablePrefix P k := by
  have hPcoeff : ∀ n, P.coeff n = R.coeff n +
      3 * (if n = 0 then 0 else R.coeff (n - 1)) +
      (if n < 2 then 0 else R.coeff (n - 2)) := by
    intro n
    have hsplit : P = R + C 3 * (X * R) + X ^ 2 * R := by rw [hP]; ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    match n with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
    | n + 2 => simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
  have hPcoeff_1 : P.coeff 1 = R.coeff 1 + 3 * R.coeff 0 := by simpa using hPcoeff 1
  have hPcoeff_add2 : ∀ n, P.coeff (n + 2) = R.coeff (n + 2) + 3 * R.coeff (n + 1) + R.coeff n := by
    intro n
    have h := hPcoeff (n + 2)
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, show ¬(n + 2 < 2) by omega] at h
    have heq1 : n + 2 - 1 = n + 1 := by omega
    rw [heq1] at h
    exact h
  have hP0 : P.coeff 0 = 1 := by simp [hPcoeff 0, hR0]
  obtain ⟨m, hmk, hincR, hstopR⟩ := exists_max_strict_prefix R k
  obtain ⟨Δ, hΔ_sc, hΔ_fc, hΔ_gt⟩ := hIH m hincR
  let v₀ := freshVertex Δ
  let v₁ := freshVertex Δ + 1
  let v₂ := freshVertex Δ + 2
  have hv₀ : ∀ s ∈ Δ, v₀ ∉ s := fun s hs => by simpa [v₀] using freshVertex_add_notMem hs 0
  have hv₁ : ∀ s ∈ Δ, v₁ ∉ s := fun s hs => freshVertex_add_notMem hs 1
  have hv₂ : ∀ s ∈ Δ, v₂ ∉ s := fun s hs => freshVertex_add_notMem hs 2
  have hv01 : v₀ ≠ v₁ := by dsimp [v₀, v₁]; omega
  have hv02 : v₀ ≠ v₂ := by dsimp [v₀, v₂]; omega
  have hv12 : v₁ ≠ v₂ := by dsimp [v₁, v₂]; omega
  -- Helper: define the 5 disjoint layers of the join Δ * Σ₀
  let L0 := Δ
  let L1 := Δ.image (insert v₀)
  let L2 := Δ.image (insert v₁)
  let L3 := Δ.image (insert v₂)
  let L4 := Δ.image (fun s => insert v₀ (insert v₁ s))
  -- Disjointness via membership of {v₀, v₁, v₂}
  have hL0_no : ∀ s ∈ L0, v₀ ∉ s ∧ v₁ ∉ s ∧ v₂ ∉ s := fun s hs => ⟨hv₀ s hs, hv₁ s hs, hv₂ s hs⟩
  have hL1_sig : ∀ s ∈ L1, v₀ ∈ s ∧ v₁ ∉ s ∧ v₂ ∉ s := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    exact ⟨Finset.mem_insert_self _ _, fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv01 h.symm; exact hv₁ t ht h,
      fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv02 h.symm; exact hv₂ t ht h⟩
  have hL2_sig : ∀ s ∈ L2, v₀ ∉ s ∧ v₁ ∈ s ∧ v₂ ∉ s := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    exact ⟨fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv01 h; exact hv₀ t ht h,
      Finset.mem_insert_self _ _,
      fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv12 h.symm; exact hv₂ t ht h⟩
  have hL3_sig : ∀ s ∈ L3, v₀ ∉ s ∧ v₁ ∉ s ∧ v₂ ∈ s := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    exact ⟨fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv02 h; exact hv₀ t ht h,
      fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv12 h; exact hv₁ t ht h,
      Finset.mem_insert_self _ _⟩
  have hL4_sig : ∀ s ∈ L4, v₀ ∈ s ∧ v₁ ∈ s ∧ v₂ ∉ s := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hv02 h.symm
    · rcases Finset.mem_insert.mp h with h | h
      · exact hv12 h.symm
      · exact hv₂ t ht h
  have hcard_L4 : ∀ i, (L4.filter (fun s => s.card = i)).card =
      if i < 2 then 0 else faceCount Δ (i - 2) := by
    intro i
    match i with
    | 0 =>
      simp only [Nat.zero_lt_two, ite_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs; rcases Finset.mem_image.mp hs with ⟨t, _, rfl⟩; simp
    | 1 =>
      simp only [Nat.one_lt_two, ite_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs; rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      have h1 : v₀ ∉ insert v₁ t := fun h => by
        rcases Finset.mem_insert.mp h with h | h; exact hv01 h; exact hv₀ t ht h
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (hv₁ t ht)]
      omega
    | i + 2 =>
      simp only [show ¬(i + 2 < 2) by omega, ite_false, Nat.add_sub_cancel, faceCount]
      have hfilt : L4.filter (fun s => s.card = i + 2) =
          (Δ.filter (fun t => t.card = i)).image (fun t => insert v₀ (insert v₁ t)) := by
        ext s
        simp only [L4, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hcard⟩
          have h1 : v₀ ∉ insert v₁ t := fun h => by
            rcases Finset.mem_insert.mp h with h | h; exact hv01 h; exact hv₀ t ht h
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (hv₁ t ht)] at hcard
          exact ⟨t, ⟨ht, by omega⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hcard⟩, rfl⟩
          have h1 : v₀ ∉ insert v₁ t := fun h => by
            rcases Finset.mem_insert.mp h with h | h; exact hv01 h; exact hv₀ t ht h
          exact ⟨⟨t, ht, rfl⟩, by rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem (hv₁ t ht), hcard]⟩
      rw [hfilt]
      apply Finset.card_image_of_injOn
      intro t₁ ht₁ t₂ ht₂ heq
      have h10 := hv₀ t₁ (Finset.mem_filter.mp ht₁).1
      have h11 := hv₁ t₁ (Finset.mem_filter.mp ht₁).1
      have h20 := hv₀ t₂ (Finset.mem_filter.mp ht₂).1
      have h21 := hv₁ t₂ (Finset.mem_filter.mp ht₂).1
      have h1 : v₀ ∉ insert v₁ t₁ := fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv01 h; exact h10 h
      have h2 : v₀ ∉ insert v₁ t₂ := fun h => by rcases Finset.mem_insert.mp h with h | h; exact hv01 h; exact h20 h
      have heq1 := congrArg (fun s => (s.erase v₀).erase v₁) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2, Finset.erase_insert h11, Finset.erase_insert h21] using heq1
  let join3 := L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4
  -- Pairwise disjointness of the 5 layers
  have hd01 : Disjoint L0 L1 := Finset.disjoint_left.mpr (fun s h0 h1 => (hL0_no s h0).1 (hL1_sig s h1).1)
  have hd01_2 : Disjoint (L0 ∪ L1) L2 := Finset.disjoint_left.mpr (fun s h01 h2 => by
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact (hL0_no s h0).2.1 (hL2_sig s h2).2.1
    · exact (hL1_sig s h1).2.1 (hL2_sig s h2).2.1)
  have hd012_3 : Disjoint (L0 ∪ L1 ∪ L2) L3 := Finset.disjoint_left.mpr (fun s h012 h3 => by
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact (hL0_no s h0).2.2 (hL3_sig s h3).2.2
      · exact (hL1_sig s h1).2.2 (hL3_sig s h3).2.2
    · exact (hL2_sig s h2).2.2 (hL3_sig s h3).2.2)
  have hd0123_4 : Disjoint (L0 ∪ L1 ∪ L2 ∪ L3) L4 := Finset.disjoint_left.mpr (fun s h0123 h4 => by
    rcases Finset.mem_union.mp h0123 with h012 | h3
    · rcases Finset.mem_union.mp h012 with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact (hL0_no s h0).1 (hL4_sig s h4).1
        · exact (hL1_sig s h1).2.1 (hL4_sig s h4).2.1
      · exact (hL2_sig s h2).1 (hL4_sig s h4).1
    · exact (hL3_sig s h3).1 (hL4_sig s h4).1)
  have hjoin3_sc : IsSimplicialComplex join3 := by
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hΔ_sc.1))), ?_⟩
    intro s hs t hts
    -- For any s ∈ join3, split t into (t \ {v₀, v₁, v₂}) ⊆ some u ∈ Δ and its intersection with {v₀, v₁, v₂}
    have hcore : ∀ u ∈ Δ, ∀ S : Finset ℕ, S ⊆ {v₀, v₁, v₂} →
        (v₂ ∈ S → v₀ ∉ S ∧ v₁ ∉ S) → t ⊆ S ∪ u → t ∈ join3 := by
      intro u hu S hS hv2_excl hsub
      let t_base := (t.erase v₀).erase v₁ |>.erase v₂
      have ht_base_sub : t_base ⊆ u := by
        intro x hx
        have h1 := Finset.mem_erase.mp hx
        have h2 := Finset.mem_erase.mp h1.2
        have h3 := Finset.mem_erase.mp h2.2
        rcases Finset.mem_union.mp (hsub h3.2) with hxS | hxu
        · have hx3 := hS hxS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
          rcases hx3 with rfl | rfl | rfl
          · exact absurd rfl h3.1
          · exact absurd rfl h2.1
          · exact absurd rfl h1.1
        · exact hxu
      have ht_base_in : t_base ∈ Δ := hΔ_sc.2 u hu t_base ht_base_sub
      by_cases h2 : v₂ ∈ t
      · have h2S : v₂ ∈ S := by
          rcases Finset.mem_union.mp (hsub h2) with h | h
          · exact h
          · exact absurd h (hv₂ u hu)
        have h0_not : v₀ ∉ t := fun h0t => by
          rcases Finset.mem_union.mp (hsub h0t) with h | h
          · exact (hv2_excl h2S).1 h
          · exact hv₀ u hu h
        have h1_not : v₁ ∉ t := fun h1t => by
          rcases Finset.mem_union.mp (hsub h1t) with h | h
          · exact (hv2_excl h2S).2 h
          · exact hv₁ u hu h
        have hteq : t = insert v₂ t_base := by
          ext x; simp only [t_base, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hx
            by_cases hx2 : x = v₂
            · exact Or.inl hx2
            · right; refine ⟨hx2, ?_, ?_, hx⟩
              · intro h; subst h; exact h1_not hx
              · intro h; subst h; exact h0_not hx
          · rintro (rfl | ⟨_, _, _, hx⟩)
            · exact h2
            · exact hx
        rw [hteq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht_base_in))
      · by_cases h0 : v₀ ∈ t
        · by_cases h1 : v₁ ∈ t
          · have hteq : t = insert v₀ (insert v₁ t_base) := by
              ext x; simp only [t_base, Finset.mem_insert, Finset.mem_erase]
              constructor
              · intro hx
                by_cases hx0 : x = v₀
                · exact Or.inl hx0
                · right; by_cases hx1 : x = v₁
                  · exact Or.inl hx1
                  · right; refine ⟨?_, hx1, hx0, hx⟩
                    intro h; subst h; exact h2 hx
              · rintro (rfl | rfl | ⟨_, _, _, hx⟩)
                · exact h0
                · exact h1
                · exact hx
            rw [hteq]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht_base_in)
          · have hteq : t = insert v₀ t_base := by
              ext x; simp only [t_base, Finset.mem_insert, Finset.mem_erase]
              constructor
              · intro hx
                by_cases hx0 : x = v₀
                · exact Or.inl hx0
                · right; refine ⟨?_, ?_, hx0, hx⟩
                  · intro h; subst h; exact h2 hx
                  · intro h; subst h; exact h1 hx
              · rintro (rfl | ⟨_, _, _, hx⟩)
                · exact h0
                · exact hx
            rw [hteq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht_base_in))))
        · by_cases h1 : v₁ ∈ t
          · have hteq : t = insert v₁ t_base := by
              ext x; simp only [t_base, Finset.mem_insert, Finset.mem_erase]
              constructor
              · intro hx
                by_cases hx1 : x = v₁
                · exact Or.inl hx1
                · right; refine ⟨?_, hx1, ?_, hx⟩
                  · intro h; subst h; exact h2 hx
                  · intro h; subst h; exact h0 hx
              · rintro (rfl | ⟨_, _, _, hx⟩)
                · exact h1
                · exact hx
            rw [hteq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ ht_base_in)))
          · have hteq : t = t_base := by
              ext x; simp only [t_base, Finset.mem_erase]
              constructor
              · intro hx; refine ⟨?_, ?_, ?_, hx⟩
                · intro h; subst h; exact h2 hx
                · intro h; subst h; exact h1 hx
                · intro h; subst h; exact h0 hx
              · rintro ⟨_, _, _, hx⟩; exact hx
            rw [hteq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ ht_base_in)))
    rcases Finset.mem_union.mp hs with h0123 | h4
    · rcases Finset.mem_union.mp h0123 with h012 | h3
      · rcases Finset.mem_union.mp h012 with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact hcore s h0 ∅ (Finset.empty_subset _) (by simp) (by simpa using hts)
          · rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
            exact hcore u hu {v₀} (by intro x hx; simp at hx; subst hx; simp)
              (by intro h; simp at h; exact False.elim (hv02 h.symm))
              (by intro x hx; rw [Finset.mem_union, Finset.mem_singleton]; exact Finset.mem_insert.mp (hts hx))
        · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
          exact hcore u hu {v₁} (by intro x hx; simp at hx; subst hx; simp)
            (by intro h; simp at h; exact False.elim (hv12 h.symm))
            (by intro x hx; rw [Finset.mem_union, Finset.mem_singleton]; exact Finset.mem_insert.mp (hts hx))
      · rcases Finset.mem_image.mp h3 with ⟨u, hu, rfl⟩
        exact hcore u hu {v₂} (by intro x hx; simp at hx; subst hx; simp)
          (by intro _; exact ⟨by simp [hv02], by simp [hv12]⟩)
          (by intro x hx; rw [Finset.mem_union, Finset.mem_singleton]; exact Finset.mem_insert.mp (hts hx))
    · rcases Finset.mem_image.mp h4 with ⟨u, hu, rfl⟩
      exact hcore u hu {v₀, v₁} (by intro x hx; simp at hx ⊢; tauto)
        (by intro h; simp at h; rcases h with h | h; exact False.elim (hv02 h.symm); exact False.elim (hv12 h.symm))
        (by intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            rcases Finset.mem_insert.mp (hts hx) with rfl | h'
            · exact Or.inl (Or.inl rfl)
            · rcases Finset.mem_insert.mp h' with rfl | h''
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr h'')
  have hjoin3_fc : ∀ i, faceCount join3 i =
      faceCount Δ i + 3 * (if i = 0 then 0 else faceCount Δ (i - 1)) +
        (if i < 2 then 0 else faceCount Δ (i - 2)) := by
    intro i
    unfold faceCount
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd0123_4)]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd012_3)]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd01_2)]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd01)]
    rw [card_filter_image_insert hv₀ i, card_filter_image_insert hv₁ i,
      card_filter_image_insert hv₂ i, hcard_L4 i]
    have : ∀ a b c : ℕ, a + b + b + b + c = a + 3 * b + c := fun a b c => by omega
    exact this _ _ _
  have hjoin3_match : ∀ i ≤ m, faceCount join3 i =
      if i = 0 then P.coeff 0 else P.coeff i - P.coeff (i - 1) := by
    intro i him
    rw [hjoin3_fc i]
    match i with
    | 0 => simp [hΔ_fc 0 (Nat.zero_le m), hR0, hP0]
    | 1 =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.one_lt_two, ite_true, add_zero]
      rw [hΔ_fc 1 him, hΔ_fc 0 (Nat.zero_le m)]
      have hlt := hincR 0 (by omega)
      simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.reduceSub, zero_add] at hPcoeff_1 hlt ⊢
      omega
    | i + 2 =>
      have hsub1 : i + 2 - 1 = i + 1 := by omega
      simp only [Nat.succ_ne_zero, ite_false, show ¬(i + 2 < 2) by omega, Nat.add_sub_cancel, hsub1]
      rw [hΔ_fc (i + 2) him, hΔ_fc (i + 1) (by omega), hΔ_fc i (by omega)]
      have h2 := hPcoeff_add2 i
      have hlt1 := hincR (i + 1) (by omega)
      have hlt0 := hincR i (by omega)
      cases i with
      | zero =>
        simp only [Nat.succ_ne_zero, ite_false, ite_true, zero_add, Nat.reduceSub, Nat.reduceAdd] at h2 hPcoeff_1 hlt1 hlt0 ⊢
        omega
      | succ i =>
        have h1 := hPcoeff_add2 i
        have hltm := hincR i (by omega)
        have hsub2 : i + 1 + 2 - 1 = i + 2 := by omega
        have hsub3 : i + 1 + 1 - 1 = i + 1 := by omega
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hsub2, hsub3,
          Nat.add_assoc, Nat.reduceAdd] at h2 h1 hlt1 hlt0 hltm ⊢
        omega
  -- Now split on k ≤ m, k = m + 1, k = m + 2!
  rcases eq_or_lt_of_le hmk with rfl | hmlt
  · have ⟨hsc, hfc, hgt⟩ := skeleton_simplicial hjoin3_sc m
    refine ⟨join3.filter (fun s => s.card ≤ m), hsc, ?_, hgt⟩
    intro i him; rw [hfc i him, hjoin3_match i him]
  · have hstop : R.coeff (m + 1) ≤ R.coeff m := hstopR hmlt
    have huni : ∀ j ≥ m, R.coeff (j + 1) ≤ R.coeff j := unimodal_of_splits_nat hR hR0 m hstop
    have hk_le : k ≤ m + 2 := by
      by_contra hgt
      push Not at hgt
      have hinc3 := hincP (m + 2) (by omega)
      have h3 := hPcoeff_add2 (m + 1)
      have h2 := hPcoeff_add2 m
      have hu1 := huni m (le_refl m)
      have hu2 := huni (m + 1) (by omega)
      have hu3 := huni (m + 2) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at hinc3 h3 h2 hu1 hu2 hu3
      omega
    have hjoin3_top2 : ∀ i, m + 2 < i → faceCount join3 i = 0 := by
      intro i hi
      rw [hjoin3_fc i]
      simp only [show i ≠ 0 by omega, ite_false, show ¬(i < 2) by omega]
      rw [hΔ_gt i (by omega), hΔ_gt (i - 1) (by omega), hΔ_gt (i - 2) (by omega)]
    rcases eq_or_lt_of_le (show m + 1 ≤ k by omega) with rfl | hkm2
    · -- Case k = m + 1: take (m+1)-skeleton and trim top faces of size m + 1
      have ⟨hsk_sc, hsk_fc, hsk_gt⟩ := skeleton_simplicial hjoin3_sc (m + 1)
      have htarget_le : P.coeff (m + 1) - P.coeff m ≤ faceCount (join3.filter (fun s => s.card ≤ m + 1)) (m + 1) := by
        rw [hsk_fc (m + 1) (le_refl _), hjoin3_fc (m + 1)]
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [hΔ_gt (m + 1) (by omega), zero_add, hΔ_fc m (le_refl m)]
        cases m with
        | zero =>
          simp only [zero_add, Nat.one_lt_two, ite_true, add_zero] at hstop ⊢
          omega
        | succ m =>
          have hsub : m + 1 + 1 - 2 = m := by omega
          simp only [show ¬(m + 1 + 1 < 2) by omega, ite_false, hsub]
          have hltm := hincR m (by omega)
          rw [hΔ_fc m (by omega)]
          have h1 := hPcoeff_add2 m
          cases m with
          | zero =>
            simp only [ite_true, zero_add, Nat.succ_ne_zero, ite_false, Nat.reduceSub, Nat.reduceAdd] at h1 hstop hltm ⊢
            omega
          | succ m =>
            have h0' := hPcoeff_add2 m
            have hltm' := hincR m (by omega)
            have hsub2 : m + 2 - 1 = m + 1 := by omega
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
              Nat.add_assoc, Nat.reduceAdd, hsub2] at h1 h0' hstop hltm hltm' ⊢
            omega
      obtain ⟨Δ', hΔ'_sc, hΔ'_lt, hΔ'_eq, hΔ'_gt⟩ :=
        trim_top_faces hsk_sc (by omega) hsk_gt htarget_le
      refine ⟨Δ', hΔ'_sc, ?_, hΔ'_gt⟩
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [hΔ'_lt i hlt, hsk_fc i (by omega), hjoin3_match i (by omega)]
      · simpa using hΔ'_eq
    · -- Case k = m + 2: remove (R.coeff m - R.coeff (m+1)) maximal faces from L3 of size m+1,
      -- AND trim top faces of size m + 2!
      have hk2 : k = m + 2 := by omega
      subst hk2
      let topL3 := L3.filter (fun s => s.card = m + 1)
      have htopL3_card : topL3.card = faceCount Δ m := by
        dsimp [topL3, L3]
        rw [card_filter_image_insert hv₂ (m + 1)]
        simp
      have hdrop_le : R.coeff m - R.coeff (m + 1) ≤ topL3.card := by
        rw [htopL3_card, hΔ_fc m (le_refl m)]
        have hinc2 := hincP (m + 1) (by omega)
        have h2 := hPcoeff_add2 m
        have hu1 := huni m (le_refl m)
        have hu2 := huni (m + 1) (by omega)
        cases m with
        | zero =>
          simp only [ite_true, zero_add, Nat.reduceAdd] at hinc2 h2 hu1 hu2 ⊢
          omega
        | succ m =>
          have h1 := hPcoeff_add2 m
          have hltm := hincR m (by omega)
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
            Nat.add_assoc, Nat.reduceAdd] at hinc2 h2 h1 hu1 hu2 hltm ⊢
          omega
      obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hdrop_le
      -- Every face in D is maximal in join3 (since v₂ ∈ s and no face of size > m+1 contains v₂!)
      have hD_max : ∀ s ∈ join3, ∀ t ∈ D, t ⊆ s → t = s := by
        intro s hs t ht hts
        have htL3 := Finset.mem_filter.mp (hD_sub ht)
        have hv2_in : v₂ ∈ t := (hL3_sig t htL3.1).2.2
        have hv2_s : v₂ ∈ s := hts hv2_in
        -- Any s ∈ join3 with v₂ ∈ s must lie in L3!
        have hsL3 : s ∈ L3 := by
          rcases Finset.mem_union.mp hs with h0123 | h4
          · rcases Finset.mem_union.mp h0123 with h012 | h3
            · rcases Finset.mem_union.mp h012 with h01 | h2
              · rcases Finset.mem_union.mp h01 with h0 | h1
                · exact absurd hv2_s (hL0_no s h0).2.2
                · exact absurd hv2_s (hL1_sig s h1).2.2
              · exact absurd hv2_s (hL2_sig s h2).2.2
            · exact h3
          · exact absurd hv2_s (hL4_sig s h4).2.2
        rcases Finset.mem_image.mp hsL3 with ⟨u, hu, rfl⟩
        have hu_le : u.card ≤ m := by
          by_contra hgt; push Not at hgt
          exact (faceCount_zero_iff.mp (hΔ_gt u.card hgt)) u hu rfl
        have hs_card_le : (insert v₂ u).card ≤ m + 1 := by
          rw [Finset.card_insert_of_notMem (hv₂ u hu)]; omega
        exact Finset.eq_of_subset_of_card_le hts (by omega)
      -- So join3 \ D is still a simplicial complex!
      let mid := join3 \ D
      have hD_in_join3 : D ⊆ join3 := fun t ht =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp (hD_sub ht)).1)
      have hmid_sc : IsSimplicialComplex mid := by
        refine ⟨Finset.mem_sdiff.mpr ⟨hjoin3_sc.1, fun h => by
          have := (Finset.mem_filter.mp (hD_sub h)).2; simp at this⟩, ?_⟩
        intro s hs t hts
        rw [Finset.mem_sdiff] at hs ⊢
        refine ⟨hjoin3_sc.2 s hs.1 t hts, fun htD => hs.2 ?_⟩
        rw [← hD_max s hs.1 t htD hts]; exact htD
      have hmid_fc : ∀ i, faceCount mid i =
          faceCount join3 i - if i = m + 1 then (R.coeff m - R.coeff (m + 1)) else 0 := by
        intro i
        unfold faceCount
        have hfilt : mid.filter (fun s => s.card = i) =
            join3.filter (fun s => s.card = i) \ D.filter (fun s => s.card = i) := by
          ext s; simp only [mid, Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [hfilt, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ hD_in_join3)]
        by_cases hi : i = m + 1
        · subst hi
          have hDf : D.filter (fun s => s.card = m + 1) = D :=
            Finset.filter_true_of_mem (fun s hs => (Finset.mem_filter.mp (hD_sub hs)).2)
          rw [hDf, hD_card]; simp
        · have hDf : D.filter (fun s => s.card = i) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro s hs; have := (Finset.mem_filter.mp (hD_sub hs)).2; omega
          rw [hDf, Finset.card_empty]; simp [hi]
      have hmid_top : ∀ i, m + 2 < i → faceCount mid i = 0 := by
        intro i hi; rw [hmid_fc i, hjoin3_top2 i hi]; simp
      have htarget2_le : P.coeff (m + 2) - P.coeff (m + 1) ≤ faceCount mid (m + 2) := by
        rw [hmid_fc (m + 2)]
        simp only [show m + 2 ≠ m + 1 by omega, ite_false, Nat.sub_zero]
        rw [hjoin3_fc (m + 2)]
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, show ¬(m + 2 < 2) by omega, hsub1]
        rw [hΔ_gt (m + 2) (by omega), hΔ_gt (m + 1) (by omega), hΔ_fc m (le_refl m)]
        have h2 := hPcoeff_add2 m
        have hu1 := huni m (le_refl m); have hu2 := huni (m + 1) (by omega)
        cases m with
        | zero =>
          simp only [ite_true, zero_add, Nat.reduceAdd] at h2 hu1 hu2 ⊢
          omega
        | succ m =>
          have h1 := hPcoeff_add2 m
          have hltm := hincR m (by omega)
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
            Nat.add_assoc, Nat.reduceAdd] at h2 h1 hu1 hu2 hltm ⊢
          omega
      obtain ⟨Δ', hΔ'_sc, hΔ'_lt, hΔ'_eq, hΔ'_gt⟩ :=
        trim_top_faces hmid_sc (by omega) hmid_top htarget2_le
      refine ⟨Δ', hΔ'_sc, ?_, hΔ'_gt⟩
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [hΔ'_lt i hlt, hmid_fc i]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
        · simp only [show i ≠ m + 1 by omega, ite_false, Nat.sub_zero]
          exact hjoin3_match i (by omega)
        · simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [hjoin3_fc (m + 1)]
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [hΔ_gt (m + 1) (by omega), zero_add, hΔ_fc m (le_refl m)]
          cases m with
          | zero =>
            simp only [zero_add, Nat.one_lt_two, ite_true, add_zero] at hstop ⊢
            omega
          | succ m =>
            have hsub : m + 1 + 1 - 2 = m := by omega
            simp only [show ¬(m + 1 + 1 < 2) by omega, ite_false, hsub]
            have hltm := hincR m (by omega)
            rw [hΔ_fc m (by omega)]
            have h1 := hPcoeff_add2 m
            cases m with
            | zero =>
              simp only [ite_true, zero_add, Nat.succ_ne_zero, ite_false, Nat.reduceSub, Nat.reduceAdd] at h1 hstop hltm ⊢
              omega
            | succ m =>
              have h0' := hPcoeff_add2 m
              have hltm' := hincR m (by omega)
              have hsub2 : m + 2 - 1 = m + 1 := by omega
              simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
                Nat.add_assoc, Nat.reduceAdd, hsub2] at h1 h0' hstop hltm hltm' ⊢
              omega
      · simpa using hΔ'_eq

/-- Lifting an integer quotient `P_ℤ = Q_ℤ * R_ℤ` of a real-rooted `P : ℕ[X]` back into `ℕ[X]`. -/
lemma lift_quotient_nat {P Q : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (hQ0 : Q.coeff 0 = 1) {Rz : Polynomial ℤ}
    (hdvd : P.map (Nat.castRingHom ℤ) = Q.map (Nat.castRingHom ℤ) * Rz) :
    ∃ R : Polynomial ℕ, P = Q * R ∧ IsRealRooted R ∧ R.coeff 0 = 1 ∧
      R.natDegree + Q.natDegree = P.natDegree := by
  have hRz0 : Rz.coeff 0 = 1 := by
    have h0 := congrArg (fun p => p.coeff 0) hdvd
    simp only [Polynomial.coeff_map, Polynomial.mul_coeff_zero, hP0, hQ0] at h0
    simpa using h0.symm
  let PR := P.map (Nat.castRingHom ℝ)
  let QR := Q.map (Nat.castRingHom ℝ)
  let RR := Rz.map (Int.castRingHom ℝ)
  have hprodR : PR = QR * RR := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) hdvd
    simp only [Polynomial.map_mul, Polynomial.map_map] at hmap
    have hcomp : (Int.castRingHom ℝ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℝ := by
      ext; simp
    rw [hcomp] at hmap
    exact hmap
  have hPR_ne : PR ≠ 0 := by
    intro h; have := congrArg (fun p => p.coeff 0) h; simp [PR, hP0] at this
  have hRR_ne : RR ≠ 0 := by
    intro h; rw [h, mul_zero] at hprodR; exact hPR_ne hprodR
  have hRR_splits : RR.Splits :=
    Polynomial.Splits.of_dvd hP hPR_ne ⟨QR, by rw [mul_comm]; exact hprodR⟩
  have hRR_roots_neg : ∀ r ∈ RR.roots, r < 0 := by
    intro r hr
    have hevR : RR.eval r = 0 := (Polynomial.mem_roots hRR_ne).mp hr
    have hevP : PR.eval r = 0 := by rw [hprodR, Polynomial.eval_mul, hevR, mul_zero]
    by_contra hge
    push Not at hge
    have hge1 : 1 ≤ PR.eval r := by
      rw [Polynomial.eval_eq_sum_range]
      have h0mem : 0 ∈ Finset.range (PR.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hsum := Finset.single_le_sum (f := fun k => PR.coeff k * r ^ k)
        (fun k _ => mul_nonneg (by simp [PR]) (pow_nonneg hge k)) h0mem
      simpa [PR, hP0] using hsum
    linarith
  -- Show all coefficients of RR are ≥ 0 (so all coefficients of Rz are ≥ 0)
  have hRR_c0 : RR.coeff 0 = 1 := by simp [RR, hRz0]
  have hRR_prod := Polynomial.Splits.eq_prod_roots hRR_splits
  have hprod_pos : ∀ (s : Multiset ℝ), (∀ r ∈ s, r < 0) →
      ∀ k, 0 ≤ (s.map (fun r => X - C r)).prod.coeff k ∧
        0 < (s.map (fun r => X - C r)).prod.coeff 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _ k
      constructor
      · rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs <;> norm_num
      · simp
    | cons a s ih =>
      intro hall k
      have ha : a < 0 := hall a (Multiset.mem_cons_self a s)
      have hs : ∀ r ∈ s, r < 0 := fun r hr => hall r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      set T := (s.map (fun r => X - C r)).prod
      have h0pos : 0 < ((X - C a) * T).coeff 0 := by
        simp only [sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, Polynomial.coeff_C_zero, zero_sub]
        have hT0 := (ih hs 0).2
        nlinarith
      refine ⟨?_, h0pos⟩
      cases k with
      | zero => exact le_of_lt h0pos
      | succ k =>
        have hcoeff : ((X - C a) * T).coeff (k + 1) = T.coeff k + (-a) * T.coeff (k + 1) := by
          simp [sub_mul]; ring
        rw [hcoeff]
        have h1 := (ih hs k).1
        have h2 := (ih hs (k + 1)).1
        nlinarith
  have hlc_pos : 0 < RR.leadingCoeff := by
    have h0 := congrArg (fun p => p.coeff 0) hRR_prod
    rw [hRR_c0, Polynomial.coeff_C_mul] at h0
    have hp0 := (hprod_pos RR.roots hRR_roots_neg 0).2
    nlinarith
  have hRz_nn : ∀ k, 0 ≤ Rz.coeff k := by
    intro k
    have hnnR : 0 ≤ RR.coeff k := by
      rw [hRR_prod, Polynomial.coeff_C_mul]
      exact mul_nonneg (le_of_lt hlc_pos) (hprod_pos RR.roots hRR_roots_neg k).1
    have : ((Rz.coeff k : ℤ) : ℝ) ≥ 0 := by simpa [RR] using hnnR
    exact_mod_cast this
  -- Lift Rz to R : Polynomial ℕ
  let R : Polynomial ℕ := ∑ k ∈ Finset.range (Rz.natDegree + 1), C (Rz.coeff k).toNat * X ^ k
  have hR_map : R.map (Nat.castRingHom ℤ) = Rz := by
    ext k
    rw [Polynomial.coeff_map]
    dsimp only [R]
    have hsum : (∑ i ∈ Finset.range (Rz.natDegree + 1), C (Rz.coeff i).toNat * X ^ i).coeff k =
        ∑ i ∈ Finset.range (Rz.natDegree + 1), (C (Rz.coeff i).toNat * X ^ i).coeff k :=
      map_sum (Polynomial.lcoeff ℕ k) _ _
    rw [hsum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, eq_natCast]
    split_ifs with hk
    · exact Int.toNat_of_nonneg (hRz_nn k)
    · have : Rz.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  have hPQ : P = Q * R := by
    have hinj : Function.Injective (Polynomial.map (Nat.castRingHom ℤ)) :=
      Polynomial.map_injective _ Nat.cast_injective
    apply hinj
    rw [Polynomial.map_mul, hR_map, hdvd]
  have hR_splits : IsRealRooted R := by
    unfold IsRealRooted
    have heq : R.map (Nat.castRingHom ℝ) = RR := by
      have h1 := congrArg (Polynomial.map (Int.castRingHom ℝ)) hR_map
      rw [Polynomial.map_map] at h1
      have hcomp : (Int.castRingHom ℝ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℝ := by
        ext; simp
      rw [hcomp] at h1
      exact h1
    rw [heq]; exact hRR_splits
  have hR0 : R.coeff 0 = 1 := by
    have := congrArg (fun p => p.coeff 0) hR_map
    rw [hRz0, Polynomial.coeff_map] at this
    simp only [eq_natCast] at this
    exact_mod_cast this
  have hQ_ne : Q ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hQ0; omega
  have hR_ne : R ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hR0; omega
  have hdeg : R.natDegree + Q.natDegree = P.natDegree := by
    rw [hPQ, Polynomial.natDegree_mul hQ_ne hR_ne, add_comm]
  exact ⟨R, hPQ, hR_splits, hR0, hdeg⟩

/-- If `P_ℤ(-1) = 0`, then `1 + X` divides `P` in `ℕ[X]` with real-rooted quotient. -/
lemma dvd_one_add_X_of_eval_neg_one {P : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (heval : (P.map (Nat.castRingHom ℤ)).eval (-1) = 0) :
    ∃ R : Polynomial ℕ, P = (1 + X) * R ∧ IsRealRooted R ∧ R.coeff 0 = 1 ∧
      R.natDegree + 1 = P.natDegree := by
  have hdvd : (X - C (-1 : ℤ)) ∣ P.map (Nat.castRingHom ℤ) :=
    Polynomial.dvd_iff_isRoot.mpr heval
  rcases hdvd with ⟨Rz, hRz⟩
  have hQmap : (1 + X : Polynomial ℕ).map (Nat.castRingHom ℤ) = X - C (-1 : ℤ) := by
    simp [sub_neg_eq_add, add_comm]
  have hQ0 : (1 + X : Polynomial ℕ).coeff 0 = 1 := by simp
  obtain ⟨R, hPQ, hR, hR0, hdeg⟩ := lift_quotient_nat hP hP0 hQ0 (hQmap.symm ▸ hRz)
  have hdegQ : (1 + X : Polynomial ℕ).natDegree = 1 := by
    rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
  rw [hdegQ] at hdeg
  exact ⟨R, hPQ, hR, hR0, hdeg⟩

private lemma natDegree_reverse_int {p : Polynomial ℤ} (h0 : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hn]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self]
    exact h0

private lemma reverse_reverse_int {p : Polynomial ℤ} (h0 : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have hdeg := natDegree_reverse_int h0
  ext k
  rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg]
  by_cases hk : k ≤ p.natDegree
  · rw [Polynomial.revAt_le hk, Polynomial.revAt_le (by omega)]
    congr 1; omega
  · have hlt : p.natDegree < k := by omega
    rw [Polynomial.revAt_eq_self_of_lt hlt]
    rw [Polynomial.revAt_eq_self_of_lt hlt]

/-- If `P_ℤ.reverse(-2) = 0`, then `1 + 2 * X` divides `P` in `ℕ[X]` with real-rooted quotient. -/
lemma dvd_one_add_two_X_of_reverse_eval_neg_two {P : Polynomial ℕ} (hP : IsRealRooted P)
    (hP0 : P.coeff 0 = 1) (heval : (P.map (Nat.castRingHom ℤ)).reverse.eval (-2) = 0) :
    ∃ R : Polynomial ℕ, P = (1 + C 2 * X) * R ∧ IsRealRooted R ∧ R.coeff 0 = 1 ∧
      R.natDegree + 1 = P.natDegree := by
  set Pz := P.map (Nat.castRingHom ℤ)
  have hPz0 : Pz.coeff 0 ≠ 0 := by simp [Pz, hP0]
  have hdvd : (X - C (-2 : ℤ)) ∣ Pz.reverse := Polynomial.dvd_iff_isRoot.mpr heval
  rcases hdvd with ⟨Sz, hSz⟩
  have hX2_eq : X - C (-2 : ℤ) = X + C 2 := by simp [sub_neg_eq_add]
  rw [hX2_eq] at hSz
  have hPz_ne : Pz ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hPz0; exact hPz0 rfl
  have hPzrev_ne : Pz.reverse ≠ 0 := by
    intro h
    have h1 := congrArg Polynomial.reverse h
    rw [Polynomial.reverse_zero, reverse_reverse_int hPz0] at h1
    exact hPz_ne h1
  have hSz_ne : Sz ≠ 0 := by
    intro h; rw [h, mul_zero] at hSz; exact hPzrev_ne hSz
  have hX2_lc : (X + C (2 : ℤ)).leadingCoeff = 1 := Polynomial.leadingCoeff_X_add_C 2
  have hlc : (X + C (2 : ℤ)).leadingCoeff * Sz.leadingCoeff ≠ 0 := by
    rw [hX2_lc, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr hSz_ne
  have hrev_prod : Pz = (X + C (2 : ℤ)).reverse * Sz.reverse := by
    have h1 : Pz.reverse.reverse = ((X + C (2 : ℤ)) * Sz).reverse := congrArg Polynomial.reverse hSz
    rw [reverse_reverse_int hPz0] at h1
    rw [h1]
    exact Polynomial.reverse_mul (f := X + C (2 : ℤ)) (g := Sz) hlc
  have hX2_rev : (X + C (2 : ℤ)).reverse = (1 + C 2 * X : Polynomial ℕ).map (Nat.castRingHom ℤ) := by
    have hdeg1 : (X + C (2 : ℤ)).natDegree = 1 := Polynomial.natDegree_X_add_C 2
    ext k
    rw [Polynomial.coeff_reverse, Polynomial.coeff_map, hdeg1]
    match k with
    | 0 => simp [Polynomial.revAt_le (show 0 ≤ 1 by omega)]
    | 1 => simp [Polynomial.revAt_le (show 1 ≤ 1 by omega), Polynomial.coeff_one]
    | k + 2 =>
      rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
  rw [hX2_rev] at hrev_prod
  have hQ0 : (1 + C 2 * X : Polynomial ℕ).coeff 0 = 1 := by simp
  obtain ⟨R, hPQ, hR, hR0, hdeg⟩ := lift_quotient_nat hP hP0 hQ0 hrev_prod
  have hdegQ : (1 + C 2 * X : Polynomial ℕ).natDegree = 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
      split_ifs <;> omega
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [Polynomial.coeff_one]
  rw [hdegQ] at hdeg
  exact ⟨R, hPQ, hR, hR0, hdeg⟩

/-- If `P_ℤ %ₘ (1 + 3*X + X^2) = 0`, then `1 + 3*X + X^2` divides `P` in `ℕ[X]`. -/
lemma dvd_quadratic_31_of_mod_zero {P : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (hmod : (P.map (Nat.castRingHom ℤ)) %ₘ (1 + C 3 * X + X ^ 2) = 0) :
    ∃ R : Polynomial ℕ, P = (1 + C 3 * X + X ^ 2) * R ∧ IsRealRooted R ∧ R.coeff 0 = 1 ∧
      R.natDegree + 2 = P.natDegree := by
  set Mz : Polynomial ℤ := 1 + C 3 * X + X ^ 2
  have hMz_monic : Mz.Monic := by
    have : Mz = X ^ 2 + (C 3 * X + 1) := by dsimp [Mz]; ring
    rw [this]
    apply Polynomial.monic_X_pow_add
    have hdeg1 : (C (3 : ℤ) * X + 1).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
      split_ifs <;> omega
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg1))
      (by decide : (1 : WithBot ℕ) < 2)
  have hdiv := Polynomial.modByMonic_add_div (P.map (Nat.castRingHom ℤ)) Mz
  rw [hmod, zero_add] at hdiv
  have hQmap : (1 + C 3 * X + X ^ 2 : Polynomial ℕ).map (Nat.castRingHom ℤ) = Mz := by
    simp [Mz]
  have hQ0 : (1 + C 3 * X + X ^ 2 : Polynomial ℕ).coeff 0 = 1 := by simp
  obtain ⟨R, hPQ, hR, hR0, hdeg⟩ := lift_quotient_nat hP hP0 hQ0 (hQmap.symm ▸ hdiv.symm)
  have hdegQ : (1 + C 3 * X + X ^ 2 : Polynomial ℕ).natDegree = 2 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_X_pow]
      split_ifs <;> omega
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  rw [hdegQ] at hdeg
  exact ⟨R, hPQ, hR, hR0, hdeg⟩

/-! ## Section 4: Elementary Smyth Trace Bound (`h_1 ≥ 1.64 * d`) -/

/-- Elementary rational lower bound `2z / (2 + z) ≤ log(1 + z)` for `z ≥ 0`. -/
lemma log_one_add_ge {z : ℝ} (hz : 0 ≤ z) : 2 * z / (2 + z) ≤ Real.log (1 + z) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 2 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa using this
    have hd2 : HasDerivAt (fun x => 2 * x / (2 + x)) ((2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t := by
      have h := ((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_id t).const_add 2) h2
      simpa [Pi.div_def] using h
    have hsub := hd1.sub hd2
    convert hsub using 1
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : (0 : ℝ) ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have hge := hmono (Set.mem_Ici.mpr (le_refl 0)) hz hz
  simp only [g, add_zero, Real.log_one, mul_zero, zero_div, sub_self] at hge
  linarith

/-- Elementary rational upper bound `log(1 + z) ≤ z * (6 + z) / (6 + 4 * z)` for `z ≥ 0`. -/
lemma log_one_add_le {z : ℝ} (hz : 0 ≤ z) : Real.log (1 + z) ≤ z * (6 + z) / (6 + 4 * z) := by
  let g : ℝ → ℝ := fun t => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (4 * t ^ 3 / ((6 + 4 * t) ^ 2 * (1 + t))) t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 6 + 4 * t ≠ 0 := by linarith
    have hd_num : HasDerivAt (fun x => x * (6 + x)) (1 * (6 + t) + t * 1) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 6)
    have hd_den : HasDerivAt (fun x => 6 + 4 * x) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).const_add 6
    have hd1 : HasDerivAt (fun x => x * (6 + x) / (6 + 4 * x))
        (((1 * (6 + t) + t * 1) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2) t :=
      hd_num.div hd_den h2
    have hd2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa using this
    have hsub := hd1.sub hd2
    convert hsub using 1
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : (0 : ℝ) ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have hge := hmono (Set.mem_Ici.mpr (le_refl 0)) hz hz
  simp only [g, add_zero, Real.log_one, zero_mul, zero_div, sub_self] at hge
  linarith

private lemma log_5_4_ge : (2 : ℝ) / 9 ≤ Real.log (5 / 4) := by
  have h := log_one_add_ge (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  norm_num at h
  exact h

private lemma log_5_4_le : Real.log (5 / 4) ≤ (25 : ℝ) / 112 := by
  have h := log_one_add_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  norm_num at h
  exact h

private lemma log_2_ge : (69 : ℝ) / 100 ≤ Real.log 2 := by
  have hdecomp : (2 : ℝ) = (5 / 4) ^ 3 * (128 / 125) := by norm_num
  have hlog : Real.log 2 = 3 * Real.log (5 / 4) + Real.log (128 / 125) := by
    rw [hdecomp, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h1 := log_5_4_ge
  have h2 := log_one_add_ge (show (0 : ℝ) ≤ 3 / 125 by norm_num)
  norm_num at h2
  linarith

private lemma log_2_le : Real.log 2 ≤ (694 : ℝ) / 1000 := by
  have hdecomp : (2 : ℝ) = (5 / 4) ^ 3 * (128 / 125) := by norm_num
  have hlog : Real.log 2 = 3 * Real.log (5 / 4) + Real.log (128 / 125) := by
    rw [hdecomp, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h1 := log_5_4_le
  have h2 := log_one_add_le (show (0 : ℝ) ≤ 3 / 125 by norm_num)
  norm_num at h2
  linarith

/-- Helper to upper-bound `Real.log r` for `r = 2^k * (5/4)^m * (1 + z)` with `z ≥ 0`. -/
private lemma log_le_of_decomp {r z B : ℝ} {k m : ℕ}
    (hr : r = 2 ^ k * (5 / 4) ^ m * (1 + z)) (hz : 0 ≤ z)
    (hB : (k : ℝ) * (694 / 1000) + (m : ℝ) * (25 / 112) + z * (6 + z) / (6 + 4 * z) ≤ B) :
    Real.log r ≤ B := by
  have h1z : 0 < 1 + z := by linarith
  have hlog : Real.log r = (k : ℝ) * Real.log 2 + (m : ℝ) * Real.log (5 / 4) + Real.log (1 + z) := by
    rw [hr, Real.log_mul (by positivity) (ne_of_gt h1z),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 := log_2_le
  have h54 := log_5_4_le
  have hrem := log_one_add_le hz
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- Helper to lower-bound `-Real.log r = Real.log (1 / r)` when `1 / r = 2^k * (5/4)^m * (1 + z)`. -/
private lemma neg_log_ge_of_inv_decomp {r z B : ℝ} {k m : ℕ} (hr_pos : 0 < r)
    (hinv : 1 / r = 2 ^ k * (5 / 4) ^ m * (1 + z)) (hz : 0 ≤ z)
    (hB : B ≤ (k : ℝ) * (69 / 100) + (m : ℝ) * (2 / 9) + 2 * z / (2 + z)) :
    B ≤ -Real.log r := by
  have h1z : 0 < 1 + z := by linarith
  have hlog : -Real.log r = (k : ℝ) * Real.log 2 + (m : ℝ) * Real.log (5 / 4) + Real.log (1 + z) := by
    have : -Real.log r = Real.log (1 / r) := by rw [Real.log_div one_ne_zero (ne_of_gt hr_pos), Real.log_one, zero_sub]
    rw [this, hinv, Real.log_mul (by positivity) (ne_of_gt h1z),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h2 := log_2_ge
  have h54 := log_5_4_ge
  have hrem := log_one_add_ge hz
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- The Smyth auxiliary potential `f(x)` with rational weights `(3/4, 13/20, 3/20, 1/4)`. -/
noncomputable def smythFn (x : ℝ) : ℝ :=
  x - (3 / 4) * Real.log x - (13 / 20) * Real.log |x - 1|
    - (3 / 20) * Real.log |x - 2| - (1 / 4) * Real.log |x ^ 2 - 3 * x + 1|

/-- Rational derivative of `smythFn` away from `{0, 1, 2, (3±√5)/2}`. -/
noncomputable def smythDeriv (a : ℝ) : ℝ :=
  1 - (3 / 4) / a - (13 / 20) / (a - 1) - (3 / 20) / (a - 2)
    - (1 / 4) * ((2 * a - 3) / (a ^ 2 - 3 * a + 1))

/-- Exact tangent lower bound on `smythFn` using ONLY `Real.log_le_sub_one_of_pos` (no calculus!).
Whenever `x` and `a` lie on the same side of each pole `0, 1, 2, α, β`,
`smythFn x ≥ smythFn a + smythDeriv a * (x - a)`. -/
private lemma smyth_tangent_lb {x a : ℝ}
    (hx0 : 0 < x) (ha0 : 0 < a)
    (h1 : 0 < (x - 1) / (a - 1))
    (h2 : 0 < (x - 2) / (a - 2))
    (hα : 0 < (x - (3 - Real.sqrt 5) / 2) / (a - (3 - Real.sqrt 5) / 2))
    (hβ : 0 < (x - (3 + Real.sqrt 5) / 2) / (a - (3 + Real.sqrt 5) / 2)) :
    smythFn a + smythDeriv a * (x - a) ≤ smythFn x := by
  set α := (3 - Real.sqrt 5) / 2
  set β := (3 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : ∀ t : ℝ, t ^ 2 - 3 * t + 1 = (t - α) * (t - β) := by
    intro t; dsimp [α, β]; nlinarith [h5]
  have ha1 : a - 1 ≠ 0 := by intro h; rw [h, div_zero] at h1; linarith
  have ha2 : a - 2 ≠ 0 := by intro h; rw [h, div_zero] at h2; linarith
  have haα : a - α ≠ 0 := by intro h; rw [h, div_zero] at hα; linarith
  have haβ : a - β ≠ 0 := by intro h; rw [h, div_zero] at hβ; linarith
  have hx1 : x - 1 ≠ 0 := by intro h; rw [h, zero_div] at h1; linarith
  have hx2 : x - 2 ≠ 0 := by intro h; rw [h, zero_div] at h2; linarith
  have hxα : x - α ≠ 0 := by intro h; rw [h, zero_div] at hα; linarith
  have hxβ : x - β ≠ 0 := by intro h; rw [h, zero_div] at hβ; linarith
  have haq : a ^ 2 - 3 * a + 1 ≠ 0 := by rw [hquad]; exact mul_ne_zero haα haβ
  -- Term 0: log x - log a = log(x/a) ≤ x/a - 1 = (x - a) / a
  have ht0 : Real.log x - Real.log a ≤ (x - a) / a := by
    rw [← Real.log_div (ne_of_gt hx0) (ne_of_gt ha0)]
    have := Real.log_le_sub_one_of_pos (div_pos hx0 ha0)
    have heq : x / a - 1 = (x - a) / a := by field_simp
    linarith
  -- Term 1: log |x-1| - log |a-1| = log ((x-1)/(a-1)) ≤ (x - a) / (a - 1)
  have ht1 : Real.log |x - 1| - Real.log |a - 1| ≤ (x - a) / (a - 1) := by
    rw [← Real.log_div (abs_ne_zero.mpr hx1) (abs_ne_zero.mpr ha1), ← abs_div, abs_of_pos h1]
    have := Real.log_le_sub_one_of_pos h1
    have heq : (x - 1) / (a - 1) - 1 = (x - a) / (a - 1) := by field_simp; ring
    linarith
  -- Term 2: log |x-2| - log |a-2| ≤ (x - a) / (a - 2)
  have ht2 : Real.log |x - 2| - Real.log |a - 2| ≤ (x - a) / (a - 2) := by
    rw [← Real.log_div (abs_ne_zero.mpr hx2) (abs_ne_zero.mpr ha2), ← abs_div, abs_of_pos h2]
    have := Real.log_le_sub_one_of_pos h2
    have heq : (x - 2) / (a - 2) - 1 = (x - a) / (a - 2) := by field_simp; ring
    linarith
  -- Term 3: log |x^2-3x+1| - log |a^2-3a+1| ≤ (2a - 3) / (a^2 - 3a + 1) * (x - a)
  have ht3 : Real.log |x ^ 2 - 3 * x + 1| - Real.log |a ^ 2 - 3 * a + 1| ≤
      (2 * a - 3) / (a ^ 2 - 3 * a + 1) * (x - a) := by
    have hdiv : |x ^ 2 - 3 * x + 1| / |a ^ 2 - 3 * a + 1| =
        ((x - α) / (a - α)) * ((x - β) / (a - β)) := by
      rw [hquad x, hquad a, abs_mul, abs_mul, mul_div_mul_comm, ← abs_div, ← abs_div,
        abs_of_pos hα, abs_of_pos hβ]
    rw [← Real.log_div (abs_ne_zero.mpr (by rw [hquad]; exact mul_ne_zero hxα hxβ))
      (abs_ne_zero.mpr haq), hdiv, Real.log_mul (ne_of_gt hα) (ne_of_gt hβ)]
    have hα_le := Real.log_le_sub_one_of_pos hα
    have hβ_le := Real.log_le_sub_one_of_pos hβ
    have halg : ((x - α) / (a - α) - 1) + ((x - β) / (a - β) - 1) =
        (2 * a - 3) / (a ^ 2 - 3 * a + 1) * (x - a) := by
      rw [hquad a]
      have hsum : α + β = 3 := by dsimp [α, β]; ring
      field_simp
      nlinarith [hsum]
    linarith
  unfold smythFn smythDeriv
  have halg : (x - a) - (3 / 4) * ((x - a) / a) - (13 / 20) * ((x - a) / (a - 1)) -
      (3 / 20) * ((x - a) / (a - 2)) - (1 / 4) * ((2 * a - 3) / (a ^ 2 - 3 * a + 1) * (x - a)) =
      (1 - (3 / 4) / a - (13 / 20) / (a - 1) - (3 / 20) / (a - 2) -
        (1 / 4) * ((2 * a - 3) / (a ^ 2 - 3 * a + 1))) * (x - a) := by ring
  linarith

private lemma smyth_I1_anchors :
    (164 : ℝ) / 100 ≤ smythFn (21 / 100) + smythDeriv (21 / 100) * (11 / 50 - 21 / 100) ∧
      (164 : ℝ) / 100 ≤ smythFn (11 / 50) := by
  constructor
  · unfold smythFn smythDeriv
    have h0 : (155 : ℝ) / 100 ≤ -Real.log (21 / 100) :=
      neg_log_ge_of_inv_decomp (by norm_num) (k := 2) (m := 0) (z := 4 / 21) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (234 : ℝ) / 1000 ≤ -Real.log |(21 : ℝ) / 100 - 1| := by
      rw [show |(21 : ℝ) / 100 - 1| = 79 / 100 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 1) (z := 1 / 79) (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log |(21 : ℝ) / 100 - 2| ≤ (584 : ℝ) / 1000 := by
      rw [show |(21 : ℝ) / 100 - 2| = 179 / 100 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 2) (z := 91 / 625) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (877 : ℝ) / 1000 ≤ -Real.log |((21 : ℝ) / 100) ^ 2 - 3 * (21 / 100) + 1| := by
      rw [show |((21 : ℝ) / 100) ^ 2 - 3 * (21 / 100) + 1| = 4141 / 10000 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 0) (z := 859 / 4141) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith
  · unfold smythFn
    have h0 : (150 : ℝ) / 100 ≤ -Real.log (11 / 50) :=
      neg_log_ge_of_inv_decomp (by norm_num) (k := 2) (m := 0) (z := 3 / 22) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (247 : ℝ) / 1000 ≤ -Real.log |(11 : ℝ) / 50 - 1| := by
      rw [show |(11 : ℝ) / 50 - 1| = 39 / 50 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 1) (z := 1 / 39) (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log |(11 : ℝ) / 50 - 2| ≤ (578 : ℝ) / 1000 := by
      rw [show |(11 : ℝ) / 50 - 2| = 89 / 50 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 2) (z := 87 / 625) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (941 : ℝ) / 1000 ≤ -Real.log |((11 : ℝ) / 50) ^ 2 - 3 * (11 / 50) + 1| := by
      rw [show |((11 : ℝ) / 50) ^ 2 - 3 * (11 / 50) + 1| = 971 / 2500 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 1) (z := 29 / 971) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith

private lemma smyth_I2_anchors :
    (164 : ℝ) / 100 ≤ smythFn (14 / 25) + smythDeriv (14 / 25) * (57 / 100 - 14 / 25) ∧
      (164 : ℝ) / 100 ≤ smythFn (57 / 100) := by
  constructor
  · unfold smythFn smythDeriv
    have h0 : (577 : ℝ) / 1000 ≤ -Real.log (14 / 25) :=
      neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 2) (z := 1 / 7) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (817 : ℝ) / 1000 ≤ -Real.log |(14 : ℝ) / 25 - 1| := by
      rw [show |(14 : ℝ) / 25 - 1| = 11 / 25 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 0) (z := 3 / 22) (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log |(14 : ℝ) / 25 - 2| ≤ (366 : ℝ) / 1000 := by
      rw [show |(14 : ℝ) / 25 - 2| = 36 / 25 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 1) (z := 19 / 125) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (999 : ℝ) / 1000 ≤ -Real.log |((14 : ℝ) / 25) ^ 2 - 3 * (14 / 25) + 1| := by
      rw [show |((14 : ℝ) / 25) ^ 2 - 3 * (14 / 25) + 1| = 229 / 625 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 1) (z := 21 / 229) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith
  · unfold smythFn
    have h0 : (560 : ℝ) / 1000 ≤ -Real.log (57 / 100) :=
      neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 2) (z := 7 / 57) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (840 : ℝ) / 1000 ≤ -Real.log |(57 : ℝ) / 100 - 1| := by
      rw [show |(57 : ℝ) / 100 - 1| = 43 / 100 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 0) (z := 7 / 43) (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log |(57 : ℝ) / 100 - 2| ≤ (359 : ℝ) / 1000 := by
      rw [show |(57 : ℝ) / 100 - 2| = 143 / 100 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 1) (z := 18 / 125) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (950 : ℝ) / 1000 ≤ -Real.log |((57 : ℝ) / 100) ^ 2 - 3 * (57 / 100) + 1| := by
      rw [show |((57 : ℝ) / 100) ^ 2 - 3 * (57 / 100) + 1| = 3851 / 10000 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 1) (z := 149 / 3851) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith

private lemma smyth_I3_anchors :
    (164 : ℝ) / 100 ≤ smythFn (163 / 100) + smythDeriv (163 / 100) * (41 / 25 - 163 / 100) ∧
      (164 : ℝ) / 100 ≤ smythFn (41 / 25) := by
  constructor
  · unfold smythFn smythDeriv
    have h0 : Real.log (163 / 100) ≤ (490 : ℝ) / 1000 :=
      log_le_of_decomp (k := 0) (m := 2) (z := 27 / 625) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (460 : ℝ) / 1000 ≤ -Real.log |(163 : ℝ) / 100 - 1| := by
      rw [show |(163 : ℝ) / 100 - 1| = 63 / 100 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 2) (z := 1 / 63) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (990 : ℝ) / 1000 ≤ -Real.log |(163 : ℝ) / 100 - 2| := by
      rw [show |(163 : ℝ) / 100 - 2| = 37 / 100 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 1) (z := 3 / 37) (by norm_num) (by norm_num) (by norm_num)
    have h3 : Real.log |((163 : ℝ) / 100) ^ 2 - 3 * (163 / 100) + 1| ≤ (210 : ℝ) / 1000 := by
      rw [show |((163 : ℝ) / 100) ^ 2 - 3 * (163 / 100) + 1| = 12331 / 10000 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 0) (z := 2331 / 10000) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith
  · unfold smythFn
    have h0 : Real.log (41 / 25) ≤ (496 : ℝ) / 1000 :=
      log_le_of_decomp (k := 0) (m := 2) (z := 31 / 625) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (444 : ℝ) / 1000 ≤ -Real.log |(41 : ℝ) / 25 - 1| := by
      rw [show |(41 : ℝ) / 25 - 1| = 16 / 25 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 2) (z := 0) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (1017 : ℝ) / 1000 ≤ -Real.log |(41 : ℝ) / 25 - 2| := by
      rw [show |(41 : ℝ) / 25 - 2| = 9 / 25 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 1) (m := 1) (z := 1 / 9) (by norm_num) (by norm_num) (by norm_num)
    have h3 : Real.log |((41 : ℝ) / 25) ^ 2 - 3 * (41 / 25) + 1| ≤ (208 : ℝ) / 1000 := by
      rw [show |((41 : ℝ) / 25) ^ 2 - 3 * (41 / 25) + 1| = 769 / 625 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 0) (z := 144 / 625) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith

private lemma smyth_I4_anchors :
    (164 : ℝ) / 100 ≤ smythFn (223 / 100) + smythDeriv (223 / 100) * (56 / 25 - 223 / 100) ∧
      (164 : ℝ) / 100 ≤ smythFn (56 / 25) := by
  constructor
  · unfold smythFn smythDeriv
    have h0 : Real.log (223 / 100) ≤ (804 : ℝ) / 1000 :=
      log_le_of_decomp (k := 1) (m := 0) (z := 23 / 200) (by norm_num) (by norm_num) (by norm_num)
    have h1 : Real.log |(223 : ℝ) / 100 - 1| ≤ (208 : ℝ) / 1000 := by
      rw [show |(223 : ℝ) / 100 - 1| = 123 / 100 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 0) (z := 23 / 100) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (146 : ℝ) / 100 ≤ -Real.log |(223 : ℝ) / 100 - 2| := by
      rw [show |(223 : ℝ) / 100 - 2| = 23 / 100 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 2) (m := 0) (z := 2 / 23) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (331 : ℝ) / 1000 ≤ -Real.log |((223 : ℝ) / 100) ^ 2 - 3 * (223 / 100) + 1| := by
      rw [show |((223 : ℝ) / 100) ^ 2 - 3 * (223 / 100) + 1| = 7171 / 10000 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 1) (z := 829 / 7171) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith
  · unfold smythFn
    have h0 : Real.log (56 / 25) ≤ (808 : ℝ) / 1000 :=
      log_le_of_decomp (k := 1) (m := 0) (z := 3 / 25) (by norm_num) (by norm_num) (by norm_num)
    have h1 : Real.log |(56 : ℝ) / 25 - 1| ≤ (216 : ℝ) / 1000 := by
      rw [show |(56 : ℝ) / 25 - 1| = 31 / 25 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 0) (z := 6 / 25) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (142 : ℝ) / 100 ≤ -Real.log |(56 : ℝ) / 25 - 2| := by
      rw [show |(56 : ℝ) / 25 - 2| = 6 / 25 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 2) (m := 0) (z := 1 / 24) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (352 : ℝ) / 1000 ≤ -Real.log |((56 : ℝ) / 25) ^ 2 - 3 * (56 / 25) + 1| := by
      rw [show |((56 : ℝ) / 25) ^ 2 - 3 * (56 / 25) + 1| = 439 / 625 by norm_num]
      exact neg_log_ge_of_inv_decomp (by norm_num) (k := 0) (m := 1) (z := 61 / 439) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith

private lemma smyth_I5_anchors :
    (164 : ℝ) / 100 ≤ smythFn (17 / 5) + smythDeriv (17 / 5) * (341 / 100 - 17 / 5) ∧
      (164 : ℝ) / 100 ≤ smythFn (341 / 100) := by
  constructor
  · unfold smythFn smythDeriv
    have h0 : Real.log (17 / 5) ≤ (1225 : ℝ) / 1000 :=
      log_le_of_decomp (k := 1) (m := 2) (z := 11 / 125) (by norm_num) (by norm_num) (by norm_num)
    have h1 : Real.log |(17 : ℝ) / 5 - 1| ≤ (877 : ℝ) / 1000 := by
      rw [show |(17 : ℝ) / 5 - 1| = 12 / 5 by norm_num]
      exact log_le_of_decomp (k := 1) (m := 0) (z := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log |(17 : ℝ) / 5 - 2| ≤ (337 : ℝ) / 1000 := by
      rw [show |(17 : ℝ) / 5 - 2| = 7 / 5 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 1) (z := 3 / 25) (by norm_num) (by norm_num) (by norm_num)
    have h3 : Real.log |((17 : ℝ) / 5) ^ 2 - 3 * (17 / 5) + 1| ≤ (860 : ℝ) / 1000 := by
      rw [show |((17 : ℝ) / 5) ^ 2 - 3 * (17 / 5) + 1| = 59 / 25 by norm_num]
      exact log_le_of_decomp (k := 1) (m := 0) (z := 9 / 50) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith
  · unfold smythFn
    have h0 : Real.log (341 / 100) ≤ (1228 : ℝ) / 1000 :=
      log_le_of_decomp (k := 1) (m := 2) (z := 57 / 625) (by norm_num) (by norm_num) (by norm_num)
    have h1 : Real.log |(341 : ℝ) / 100 - 1| ≤ (881 : ℝ) / 1000 := by
      rw [show |(341 : ℝ) / 100 - 1| = 241 / 100 by norm_num]
      exact log_le_of_decomp (k := 1) (m := 0) (z := 41 / 200) (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.log |(341 : ℝ) / 100 - 2| ≤ (344 : ℝ) / 1000 := by
      rw [show |(341 : ℝ) / 100 - 2| = 141 / 100 by norm_num]
      exact log_le_of_decomp (k := 0) (m := 1) (z := 16 / 125) (by norm_num) (by norm_num) (by norm_num)
    have h3 : Real.log |((341 : ℝ) / 100) ^ 2 - 3 * (341 / 100) + 1| ≤ (876 : ℝ) / 1000 := by
      rw [show |((341 : ℝ) / 100) ^ 2 - 3 * (341 / 100) + 1| = 23981 / 10000 by norm_num]
      exact log_le_of_decomp (k := 1) (m := 0) (z := 3981 / 20000) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h0 h1 h2 h3 ⊢; linarith

/-- Pointwise Smyth lower bound: `smythFn x ≥ 164 / 100` for every `x > 0` avoiding the 4 poles. -/
lemma smyth_pointwise {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) (hx2 : x ≠ 2)
    (hxq : x ^ 2 - 3 * x + 1 ≠ 0) : (164 : ℝ) / 100 ≤ smythFn x := by
  set α := (3 - Real.sqrt 5) / 2
  set β := (3 + Real.sqrt 5) / 2
  have hsq5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : Real.sqrt 5 < (2237 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα_lo : (38 : ℝ) / 100 < α := by dsimp [α]; linarith
  have hα_hi : α < (39 : ℝ) / 100 := by dsimp [α]; linarith
  have hβ_lo : (261 : ℝ) / 100 < β := by dsimp [β]; linarith
  have hβ_hi : β < (262 : ℝ) / 100 := by dsimp [β]; linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : x ^ 2 - 3 * x + 1 = (x - α) * (x - β) := by dsimp [α, β]; nlinarith [h5]
  have hxα : x ≠ α := by intro h; apply hxq; rw [hquad, h, sub_self, zero_mul]
  have hxβ : x ≠ β := by intro h; apply hxq; rw [hquad, h, sub_self, mul_zero]
  have hinterval : ∀ (a₁ a₂ : ℝ), a₁ < a₂ → 0 < a₁ → 0 < a₂ →
      (0 < (x - 1) / (a₁ - 1) ∧ 0 < (x - 1) / (a₂ - 1)) →
      (0 < (x - 2) / (a₁ - 2) ∧ 0 < (x - 2) / (a₂ - 2)) →
      (0 < (x - α) / (a₁ - α) ∧ 0 < (x - α) / (a₂ - α)) →
      (0 < (x - β) / (a₁ - β) ∧ 0 < (x - β) / (a₂ - β)) →
      smythDeriv a₁ ≤ 0 → 0 ≤ smythDeriv a₂ →
      (164 : ℝ) / 100 ≤ smythFn a₁ + smythDeriv a₁ * (a₂ - a₁) →
      (164 : ℝ) / 100 ≤ smythFn a₂ →
      (164 : ℝ) / 100 ≤ smythFn x := by
    intro a₁ a₂ hlt ha1 ha2 h1 h2 hα' hβ' hd1 hd2 hlb1 hlb2
    by_cases hxa2 : x ≤ a₂
    · have ht := smyth_tangent_lb hx0 ha1 h1.1 h2.1 hα'.1 hβ'.1
      nlinarith
    · have ht := smyth_tangent_lb hx0 ha2 h1.2 h2.2 hα'.2 hβ'.2
      nlinarith
  rcases lt_or_gt_of_ne hxα with hltα | hgtα
  · exact hinterval (21 / 100) (11 / 50) (by norm_num) (by norm_num) (by norm_num)
      ⟨div_pos_of_neg_of_neg (by linarith) (by norm_num), div_pos_of_neg_of_neg (by linarith) (by norm_num)⟩
      ⟨div_pos_of_neg_of_neg (by linarith) (by norm_num), div_pos_of_neg_of_neg (by linarith) (by norm_num)⟩
      ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
      ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
      (by unfold smythDeriv; norm_num) (by unfold smythDeriv; norm_num)
      smyth_I1_anchors.1 smyth_I1_anchors.2
  · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
    · exact hinterval (14 / 25) (57 / 100) (by norm_num) (by norm_num) (by norm_num)
        ⟨div_pos_of_neg_of_neg (by linarith) (by norm_num), div_pos_of_neg_of_neg (by linarith) (by norm_num)⟩
        ⟨div_pos_of_neg_of_neg (by linarith) (by norm_num), div_pos_of_neg_of_neg (by linarith) (by norm_num)⟩
        ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
        ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
        (by unfold smythDeriv; norm_num) (by unfold smythDeriv; norm_num)
        smyth_I2_anchors.1 smyth_I2_anchors.2
    · rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
      · exact hinterval (163 / 100) (41 / 25) (by norm_num) (by norm_num) (by norm_num)
          ⟨div_pos (by linarith) (by norm_num), div_pos (by linarith) (by norm_num)⟩
          ⟨div_pos_of_neg_of_neg (by linarith) (by norm_num), div_pos_of_neg_of_neg (by linarith) (by norm_num)⟩
          ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
          ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
          (by unfold smythDeriv; norm_num) (by unfold smythDeriv; norm_num)
          smyth_I3_anchors.1 smyth_I3_anchors.2
      · rcases lt_or_gt_of_ne hxβ with hltβ | hgtβ
        · exact hinterval (223 / 100) (56 / 25) (by norm_num) (by norm_num) (by norm_num)
            ⟨div_pos (by linarith) (by norm_num), div_pos (by linarith) (by norm_num)⟩
            ⟨div_pos (by linarith) (by norm_num), div_pos (by linarith) (by norm_num)⟩
            ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
            ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
            (by unfold smythDeriv; norm_num) (by unfold smythDeriv; norm_num)
            smyth_I4_anchors.1 smyth_I4_anchors.2
        · exact hinterval (17 / 5) (341 / 100) (by norm_num) (by norm_num) (by norm_num)
            ⟨div_pos (by linarith) (by norm_num), div_pos (by linarith) (by norm_num)⟩
            ⟨div_pos (by linarith) (by norm_num), div_pos (by linarith) (by norm_num)⟩
            ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
            ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
            (by unfold smythDeriv; norm_num) (by unfold smythDeriv; norm_num)
            smyth_I5_anchors.1 smyth_I5_anchors.2

/-- Elementary infinite descent: `a ^ 2 = 5 * b ^ 2` in `ℕ` implies `b = 0`. -/
private lemma sq_eq_five_mul_sq_zero : ∀ b a : ℕ, a ^ 2 = 5 * b ^ 2 → b = 0 := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a h
    by_cases hb : b = 0
    · exact hb
    · have h5a2 : 5 ∣ a ^ 2 := ⟨b ^ 2, h⟩
      have h5a : 5 ∣ a := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5a2)
      rcases h5a with ⟨k, rfl⟩
      have hb2 : b ^ 2 = 5 * k ^ 2 := by nlinarith
      have h5b : 5 ∣ b := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) ⟨k ^ 2, hb2⟩)
      rcases h5b with ⟨m, rfl⟩
      have hk2 : k ^ 2 = 5 * m ^ 2 := by nlinarith
      have hm0 : m = 0 := ih m (by omega) k hk2
      omega

/-- Elementary helper: for integers `a, b` not both zero, `a^2 - 3*a*b + b^2 ≠ 0`. -/
private lemma norm_quad31_ne_zero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - 3 * a * b + b ^ 2 ≠ 0 := by
  intro h0
  have h5 : (2 * a - 3 * b) ^ 2 = 5 * b ^ 2 := by linarith
  have hb0 : b = 0 := by
    have hnat : (2 * a - 3 * b).natAbs ^ 2 = 5 * b.natAbs ^ 2 := by
      have : ((2 * a - 3 * b).natAbs ^ 2 : ℤ) = (5 * b.natAbs ^ 2 : ℤ) := by
        push_cast; simp only [sq_abs]; exact h5
      exact_mod_cast this
    exact Int.natAbs_eq_zero.mp (sq_eq_five_mul_sq_zero b.natAbs (2 * a - 3 * b).natAbs hnat)
  subst hb0
  simp at h0 h
  exact h h0

/-- **Smyth Trace Bound (`h_1 ≥ 1.64 * d`)**: If `P : ℕ[X]` is real-rooted with `P.coeff 0 = 1`
and none of `1 + X`, `1 + 2 * X`, `1 + 3 * X + X^2` divides `P_ℤ`, then `h_1 ≥ 1.64 * d`. -/
theorem trace_bound_164 {P : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (h1 : (P.map (Nat.castRingHom ℤ)).eval (-1) ≠ 0)
    (h2 : (P.map (Nat.castRingHom ℤ)).reverse.eval (-2) ≠ 0)
    (h3 : (P.map (Nat.castRingHom ℤ)) %ₘ (1 + C 3 * X + X ^ 2) ≠ 0) :
    ((164 : ℝ) / 100) * (P.natDegree : ℝ) ≤ (P.coeff 1 : ℝ) := by
  set PR := P.map (Nat.castRingHom ℝ)
  set Pz := P.map (Nat.castRingHom ℤ)
  have hPR_ne : PR ≠ 0 := by
    intro h; have := congrArg (fun p => p.coeff 0) h; simp [PR, hP0] at this
  have hdegPR : PR.natDegree = P.natDegree := by
    apply Polynomial.natDegree_map_eq_of_injective Nat.cast_injective
  have hdegPz : Pz.natDegree = P.natDegree := by
    apply Polynomial.natDegree_map_eq_of_injective Nat.cast_injective
  -- Let s be the multiset of positive reciprocal roots `r_j = -1 / ρ_j > 0`, so `PR(t) = ∏ (1 + r_j t)`.
  have hroots_neg : ∀ ρ ∈ PR.roots, ρ < 0 := by
    intro ρ hρ
    have hev : PR.eval ρ = 0 := (Polynomial.mem_roots hPR_ne).mp hρ
    by_contra hge; push Not at hge
    have hge1 : 1 ≤ PR.eval ρ := by
      rw [Polynomial.eval_eq_sum_range]
      have h0mem : 0 ∈ Finset.range (PR.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hsum := Finset.single_le_sum (f := fun k => PR.coeff k * ρ ^ k)
        (fun k _ => mul_nonneg (by simp [PR]) (pow_nonneg hge k)) h0mem
      simpa [PR, hP0] using hsum
    linarith
  have hPR_prod := Polynomial.Splits.eq_prod_roots hP
  have hcard_roots : PR.roots.card = P.natDegree := by
    rw [← hdegPR]; exact Polynomial.Splits.natDegree_eq_card_roots hP |>.symm
  let s : Multiset ℝ := PR.roots.map (fun ρ => -ρ⁻¹)
  have hs_card : s.card = P.natDegree := by simp [s, hcard_roots]
  have hs_pos : ∀ r ∈ s, 0 < r := by
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨ρ, hρ, rfl⟩
    have := hroots_neg ρ hρ
    rw [neg_pos, inv_lt_zero]
    exact this
  -- Key identity: `PR = (s.map (fun r => 1 + C r * X)).prod`
  have hPR_fact : PR = (s.map (fun r => 1 + C r * X)).prod := by
    have hprod_eval0 : ∀ (m : Multiset ℝ), (∀ ρ ∈ m, ρ ≠ 0) →
        C (m.map (fun ρ => (-ρ)⁻¹)).prod * (m.map (fun ρ => X - C ρ)).prod =
          (m.map (fun ρ => 1 + C (-ρ⁻¹) * X)).prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons a m ih =>
        intro hall
        have ha : a ≠ 0 := hall a (Multiset.mem_cons_self a m)
        have hm : ∀ ρ ∈ m, ρ ≠ 0 := fun ρ hρ => hall ρ (Multiset.mem_cons_of_mem hρ)
        simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
        have hlin : C (-a)⁻¹ * (X - C a) = 1 + C (-a⁻¹) * X := by
          ext k
          match k with
          | 0 => simp [Polynomial.coeff_X, Polynomial.coeff_C]; field_simp
          | 1 => simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one, inv_neg]
          | k + 2 => simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
        calc C (-a)⁻¹ * C (m.map (fun ρ => (-ρ)⁻¹)).prod * ((X - C a) * (m.map (fun ρ => X - C ρ)).prod)
            = (C (-a)⁻¹ * (X - C a)) * (C (m.map (fun ρ => (-ρ)⁻¹)).prod * (m.map (fun ρ => X - C ρ)).prod) := by ring
          _ = (1 + C (-a⁻¹) * X) * (m.map (fun ρ => 1 + C (-ρ⁻¹) * X)).prod := by rw [hlin, ih hm]
    have hne0 : ∀ ρ ∈ PR.roots, ρ ≠ 0 := fun ρ hρ => ne_of_lt (hroots_neg ρ hρ)
    have h1 := hprod_eval0 PR.roots hne0
    have hPR_c0 : PR.coeff 0 = 1 := by simp [PR, hP0]
    have hconst : PR.leadingCoeff = (PR.roots.map (fun ρ => (-ρ)⁻¹)).prod := by
      have hc0_1 := congrArg (fun p => p.coeff 0) hPR_prod
      have hc0_2 := congrArg (fun p => p.coeff 0) h1
      have hprod_c0 : ∀ (m : Multiset ℝ), ((m.map (fun r => 1 + C r * X)).prod).coeff 0 = 1 := by
        intro m; induction m using Multiset.induction_on with
        | empty => simp
        | cons a m ih => simp [ih]
      have hprod_c0' : ((PR.roots.map (fun ρ => 1 + C (-ρ⁻¹) * X)).prod).coeff 0 = 1 := by
        simpa [Multiset.map_map] using hprod_c0 (PR.roots.map (fun ρ => -ρ⁻¹))
      rw [hPR_c0, Polynomial.coeff_C_mul] at hc0_1
      rw [hprod_c0', Polynomial.coeff_C_mul] at hc0_2
      have hne_p : (PR.roots.map (fun ρ => X - C ρ)).prod.coeff 0 ≠ 0 := by
        intro h; rw [h, mul_zero] at hc0_1; linarith
      exact mul_right_cancel₀ hne_p (by linarith)
    dsimp only [PR]
    rw [hPR_prod, hconst, h1]
    simp [s, Multiset.map_map]
  -- Helper lemmas for Multiset sum monotonicity and abs of prod
  have hms_sum_le : ∀ (m : Multiset ℝ) (f g : ℝ → ℝ), (∀ x ∈ m, f x ≤ g x) →
      (m.map f).sum ≤ (m.map g).sum := by
    intro m f g
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons a m ih =>
      intro hall
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact add_le_add (hall a (Multiset.mem_cons_self a m))
        (ih (fun x hx => hall x (Multiset.mem_cons_of_mem hx)))
  have hms_sum_le_nat : ∀ (m : Multiset ℝ) (f g : ℝ → ℕ), (∀ x ∈ m, f x ≤ g x) →
      (m.map f).sum ≤ (m.map g).sum := by
    intro m f g
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons a m ih =>
      intro hall
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact Nat.add_le_add (hall a (Multiset.mem_cons_self a m))
        (ih (fun x hx => hall x (Multiset.mem_cons_of_mem hx)))
  have hms_abs_prod : ∀ (m : Multiset ℝ), |m.prod| = (m.map abs).prod := by
    intro m; induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [abs_mul, ih]
  -- Extract coeff 1 = s.sum and leadingCoeff = s.prod
  have hsum_s : (P.coeff 1 : ℝ) = s.sum := by
    have hgen : ∀ (m : Multiset ℝ), ((m.map (fun r => 1 + C r * X)).prod).coeff 1 = m.sum ∧
        ((m.map (fun r => 1 + C r * X)).prod).coeff 0 = 1 := by
      intro m; induction m using Multiset.induction_on with
      | empty => simp [Polynomial.coeff_one]
      | cons a m ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        constructor
        · have hc : ((1 + C a * X) * (m.map (fun r => 1 + C r * X)).prod).coeff 1 =
              (m.map (fun r => 1 + C r * X)).prod.coeff 1 + a * (m.map (fun r => 1 + C r * X)).prod.coeff 0 := by
            simp [add_mul, mul_assoc, Polynomial.coeff_X_mul]
          rw [hc, ih.1, ih.2]; ring
        · simp [ih.2]
    have h1' := congrArg (fun p => p.coeff 1) hPR_fact
    rw [(hgen s).1] at h1'
    simpa [PR] using h1'
  -- Product 0: `1 ≤ s.prod` (since `s.prod = P.leadingCoeff ≥ 1`)
  have hprod0 : (1 : ℝ) ≤ s.prod := by
    have hgen : ∀ (m : Multiset ℝ), ((m.map (fun r => 1 + C r * X)).prod).coeff m.card = m.prod := by
      intro m; induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        set T := (m.map (fun r => 1 + C r * X)).prod
        have hdegT : T.natDegree ≤ m.card := by
          have := Polynomial.natDegree_multiset_prod_le (m.map (fun r => 1 + C r * X))
          refine le_trans this ?_
          rw [Multiset.map_map]
          have h1' := hms_sum_le_nat m (fun r => (1 + C r * X).natDegree) (fun _ => 1) (fun r _ => by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
              Polynomial.coeff_X]
            split_ifs <;> first | omega | simp)
          simpa [Function.comp] using h1'
        have hT0 : T.coeff (m.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hc : ((1 + C a * X) * T).coeff (m.card + 1) = T.coeff (m.card + 1) + a * T.coeff m.card := by
          simp [add_mul, mul_assoc, Polynomial.coeff_X_mul]
        rw [hc, hT0, zero_add, ih]
    have hlc := congrArg (fun p => p.coeff s.card) hPR_fact
    rw [hgen s, hs_card] at hlc
    have hpos_nat : 1 ≤ P.coeff P.natDegree := by
      have : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h; rw [h, Polynomial.coeff_zero] at hP0; omega)
      rw [Polynomial.leadingCoeff] at this; omega
    have h1r : (1 : ℝ) ≤ (P.coeff P.natDegree : ℝ) := by exact_mod_cast hpos_nat
    have hlc' : (P.coeff P.natDegree : ℝ) = s.prod := by simpa [PR] using hlc
    linarith
  -- Evaluation helper: `PR.eval t = (s.map (fun r => 1 + r * t)).prod`
  have heval_PR : ∀ t : ℝ, PR.eval t = (s.map (fun r => 1 + r * t)).prod := by
    intro t
    rw [hPR_fact, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1; ext r; simp [Function.comp]
  -- Helper: `(Pz.eval z : ℝ) = PR.eval (z : ℝ)`
  have heval_Pz : ∀ z : ℤ, ((Pz.eval z : ℤ) : ℝ) = PR.eval (z : ℝ) := by
    intro z
    have hcomp : (Int.castRingHom ℝ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℝ := by ext; simp
    have h1' : Pz.map (Int.castRingHom ℝ) = PR := by
      simp only [Pz, PR, Polynomial.map_map, hcomp]
    rw [← h1', ← eq_intCast (Int.castRingHom ℝ) z, ← eq_intCast (Int.castRingHom ℝ) (Pz.eval z)]
    exact (Polynomial.eval_map_apply (Int.castRingHom ℝ) z).symm
  -- Product 1: `1 ≤ (s.map (fun r => |r - 1|)).prod` and `∀ r ∈ s, r ≠ 1`
  have hprod1 : (1 : ℝ) ≤ (s.map (fun r => |r - 1|)).prod := by
    have hge1 : (1 : ℝ) ≤ |((Pz.eval (-1 : ℤ) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |Pz.eval (-1)| := Int.one_le_abs h1
      exact_mod_cast this
    rw [heval_Pz (-1), Int.cast_neg, Int.cast_one, heval_PR (-1)] at hge1
    have habs : |(s.map (fun r => 1 + r * (-1))).prod| = (s.map (fun r => |r - 1|)).prod := by
      rw [hms_abs_prod, Multiset.map_map]
      congr 1; apply Multiset.map_congr rfl; intro r _
      simp only [Function.comp]
      rw [show 1 + r * (-1) = -(r - 1) by ring, abs_neg]
    linarith
  have hs_ne1 : ∀ r ∈ s, r ≠ 1 := by
    intro r hr heq
    have h0 : (s.map (fun r => |r - 1|)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, by simp [heq]⟩)
    linarith
  -- Product 2: `1 ≤ (s.map (fun r => |r - 2|)).prod` and `∀ r ∈ s, r ≠ 2`
  have hprod2 : (1 : ℝ) ≤ (s.map (fun r => |r - 2|)).prod := by
    have hge1 : (1 : ℝ) ≤ |((Pz.reverse.eval (-2 : ℤ) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |Pz.reverse.eval (-2)| := Int.one_le_abs h2
      exact_mod_cast this
    have hrev_eval : ((Pz.reverse.eval (-2 : ℤ) : ℤ) : ℝ) = (-2 : ℝ) ^ P.natDegree * PR.eval (-(1 / 2)) := by
      have hPz0 : Pz.coeff 0 ≠ 0 := by simp [Pz, hP0]
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hdegPR,
        natDegree_reverse_int hPz0, hdegPz, Finset.mul_sum]
      push_cast
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Nat.add_sub_cancel]
      rw [Polynomial.coeff_reverse, hdegPz, Polynomial.revAt_le (by omega)]
      have hsub : P.natDegree - (P.natDegree - k) = k := by omega
      rw [hsub]
      simp only [Pz, PR, Polynomial.coeff_map, eq_natCast, Int.cast_natCast]
      have hpow : (-2 : ℝ) ^ (P.natDegree - k) = (-2 : ℝ) ^ P.natDegree * (-(1 / 2 : ℝ)) ^ k := by
        have hd_split : P.natDegree = (P.natDegree - k) + k := by omega
        conv_rhs => rw [hd_split, pow_add]
        rw [mul_assoc, ← mul_pow]
        norm_num
      rw [hpow]; ring
    rw [hrev_eval, heval_PR (-(1 / 2)), abs_mul, abs_pow, show |(-2 : ℝ)| = 2 by norm_num,
      ← hs_card] at hge1
    have h2prod : (2 : ℝ) ^ s.card * |(s.map (fun r => 1 + r * -(1 / 2))).prod| =
        (s.map (fun r => |r - 2|)).prod := by
      have hgen : ∀ m : Multiset ℝ, (2 : ℝ) ^ m.card * |(m.map (fun r => 1 + r * -(1 / 2))).prod| =
          (m.map (fun r => |r - 2|)).prod := by
        intro m; induction m using Multiset.induction_on with
        | empty => simp
        | cons a m ih =>
          simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, abs_mul]
          calc (2 : ℝ) ^ m.card * 2 * (|1 + a * -(1 / 2)| * |(m.map (fun r => 1 + r * -(1 / 2))).prod|)
              = (2 * |1 + a * -(1 / 2)|) * ((2 : ℝ) ^ m.card * |(m.map (fun r => 1 + r * -(1 / 2))).prod|) := by ring
            _ = |a - 2| * (m.map (fun r => |r - 2|)).prod := by
                rw [ih, show (2 : ℝ) * |1 + a * -(1 / 2)| = |2 * (1 + a * -(1 / 2))| by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
                  show 2 * (1 + a * -(1 / 2)) = -(a - 2) by ring, abs_neg]
      exact hgen s
    linarith
  have hs_ne2 : ∀ r ∈ s, r ≠ 2 := by
    intro r hr heq
    have h0 : (s.map (fun r => |r - 2|)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, by simp [heq]⟩)
    linarith
  -- Product 3: `1 ≤ (s.map (fun r => |r^2 - 3*r + 1|)).prod` and `∀ r ∈ s, r^2 - 3*r + 1 ≠ 0`
  have hprod3 : (1 : ℝ) ≤ (s.map (fun r => |r ^ 2 - 3 * r + 1|)).prod := by
    set Mz : Polynomial ℤ := 1 + C 3 * X + X ^ 2
    have hMz_monic : Mz.Monic := by
      have : Mz = X ^ 2 + (C 3 * X + 1) := by dsimp [Mz]; ring
      rw [this]
      apply Polynomial.monic_X_pow_add
      have hdeg1 : (C (3 : ℤ) * X + 1).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        split_ifs <;> omega
      exact lt_of_le_of_lt (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg1))
        (by decide : (1 : WithBot ℕ) < 2)
    have hMz_deg : Mz.natDegree = 2 := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        simp only [Mz, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_X_pow]
        split_ifs <;> omega
      · apply Polynomial.le_natDegree_of_ne_zero
        simp [Mz, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    set rem := Pz %ₘ Mz
    have hrem_ne : rem ≠ 0 := h3
    have hrem_deg : rem.natDegree < 2 := by
      have hlt := Polynomial.degree_modByMonic_lt Pz hMz_monic
      rw [Polynomial.degree_eq_natDegree hrem_ne, Polynomial.degree_eq_natDegree hMz_monic.ne_zero,
        hMz_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    set a := rem.coeff 1
    set b := rem.coeff 0
    have hrem_eq : rem = C a * X + C b := by
      ext k
      match k with
      | 0 => simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C_zero, zero_add, b]
      | 1 => simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, add_zero, a]
      | k + 2 =>
        have hk : rem.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [hk, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, add_zero]
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hrem_ne
      rw [hrem_eq, hboth.1, hboth.2]; simp
    have hnorm_ge : (1 : ℝ) ≤ |((a : ℝ) ^ 2 - 3 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2)| := by
      have hne := norm_quad31_ne_zero hab_ne
      have : (1 : ℤ) ≤ |a ^ 2 - 3 * a * b + b ^ 2| := Int.one_le_abs hne
      exact_mod_cast this
    -- Evaluate Pz = rem + Mz * (Pz /ₘ Mz) in ℝ at -α and -β
    set α := (3 - Real.sqrt 5) / 2
    set β := (3 + Real.sqrt 5) / 2
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hα_root : 1 + 3 * (-α) + (-α) ^ 2 = 0 := by dsimp [α]; nlinarith [h5]
    have hβ_root : 1 + 3 * (-β) + (-β) ^ 2 = 0 := by dsimp [β]; nlinarith [h5]
    have hPR_eq_map : Pz.map (Int.castRingHom ℝ) = PR := by
      have hcomp : (Int.castRingHom ℝ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℝ := by ext; simp
      simp only [Pz, PR, Polynomial.map_map, hcomp]
    have hdiv := Polynomial.modByMonic_add_div Pz Mz
    have hev_rem : ∀ t : ℝ, 1 + 3 * t + t ^ 2 = 0 → PR.eval t = (a : ℝ) * t + (b : ℝ) := by
      intro t ht
      have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) hdiv
      rw [hPR_eq_map, Polynomial.map_add, Polynomial.map_mul] at hmap
      have hev := congrArg (Polynomial.eval t) hmap
      have hMz_ev : (Mz.map (Int.castRingHom ℝ)).eval t = 0 := by
        simp [Mz, ht]
      rw [Polynomial.eval_add, Polynomial.eval_mul, hMz_ev, zero_mul, add_zero] at hev
      rw [← hev, show Pz %ₘ Mz = rem from rfl, hrem_eq]
      simp [a, b]
    have hev_prod : PR.eval (-α) * PR.eval (-β) = (a : ℝ) ^ 2 - 3 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
      rw [hev_rem (-α) hα_root, hev_rem (-β) hβ_root]
      have hsum : α + β = 3 := by dsimp [α, β]; ring
      have hmul : α * β = 1 := by dsimp [α, β]; nlinarith [h5]
      linear_combination (a : ℝ) ^ 2 * hmul - (a : ℝ) * (b : ℝ) * hsum
    have hprod_id : PR.eval (-α) * PR.eval (-β) = (s.map (fun r => r ^ 2 - 3 * r + 1)).prod := by
      rw [heval_PR (-α), heval_PR (-β)]
      have hgen : ∀ m : Multiset ℝ, (m.map (fun r => 1 + r * (-α))).prod *
          (m.map (fun r => 1 + r * (-β))).prod = (m.map (fun r => r ^ 2 - 3 * r + 1)).prod := by
        intro m; induction m using Multiset.induction_on with
        | empty => simp
        | cons x m ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          have hpair : (1 + x * (-α)) * (1 + x * (-β)) = x ^ 2 - 3 * x + 1 := by
            have hsum : α + β = 3 := by dsimp [α, β]; ring
            have hmul : α * β = 1 := by dsimp [α, β]; nlinarith [h5]
            linear_combination x ^ 2 * hmul - x * hsum
          calc (1 + x * -α) * (m.map (fun r => 1 + r * -α)).prod *
                ((1 + x * -β) * (m.map (fun r => 1 + r * -β)).prod)
              = ((1 + x * -α) * (1 + x * -β)) *
                ((m.map (fun r => 1 + r * -α)).prod * (m.map (fun r => 1 + r * -β)).prod) := by ring
            _ = (x ^ 2 - 3 * x + 1) * (m.map (fun r => r ^ 2 - 3 * r + 1)).prod := by rw [hpair, ih]
      exact hgen s
    rw [← hev_prod, hprod_id, hms_abs_prod, Multiset.map_map] at hnorm_ge
    simpa [Function.comp] using hnorm_ge
  have hs_neq : ∀ r ∈ s, r ^ 2 - 3 * r + 1 ≠ 0 := by
    intro r hr heq
    have h0 : (s.map (fun r => |r ^ 2 - 3 * r + 1|)).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, by simp [heq]⟩)
    linarith
  -- Sum smyth_pointwise over s and combine the 4 nonneg log-products!
  have hlog_sum : ∀ (m : Multiset ℝ), (∀ x ∈ m, 0 < x) →
      (m.map Real.log).sum = Real.log m.prod := by
    intro m; induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons a m ih =>
      intro hall
      have ha : 0 < a := hall a (Multiset.mem_cons_self a m)
      have hm : ∀ x ∈ m, 0 < x := fun x hx => hall x (Multiset.mem_cons_of_mem hx)
      have hmp : 0 < m.prod := Multiset.prod_pos hm
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
        Real.log_mul (ne_of_gt ha) (ne_of_gt hmp), ih hm]
  have hsum_ge : ((164 : ℝ) / 100) * (s.card : ℝ) ≤ (s.map smythFn).sum := by
    have h1' := hms_sum_le s (fun _ => ((164 : ℝ) / 100)) smythFn
      (fun r hr => smyth_pointwise (hs_pos r hr) (hs_ne1 r hr) (hs_ne2 r hr) (hs_neq r hr))
    simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_comm] using h1'
  have hsum_smyth : (s.map smythFn).sum =
      s.sum - (3 / 4) * Real.log s.prod
        - (13 / 20) * Real.log (s.map (fun r => |r - 1|)).prod
        - (3 / 20) * Real.log (s.map (fun r => |r - 2|)).prod
        - (1 / 4) * Real.log (s.map (fun r => |r ^ 2 - 3 * r + 1|)).prod := by
    have hlin : ∀ (m : Multiset ℝ) (f g : ℝ → ℝ),
        (m.map (fun x => f x - g x)).sum = (m.map f).sum - (m.map g).sum := by
      intro m f g; induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih => simp [ih]; ring
    have hsmul : ∀ (m : Multiset ℝ) (c : ℝ) (f : ℝ → ℝ),
        (m.map (fun x => c * f x)).sum = c * (m.map f).sum := by
      intro m c f; induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih => simp [ih]; ring
    have hlog_comp : ∀ (f : ℝ → ℝ), (∀ r ∈ s, 0 < f r) →
        (s.map (fun r => Real.log (f r))).sum = Real.log (s.map f).prod := by
      intro f hf
      have h1' := hlog_sum (s.map f) (fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩; exact hf r hr)
      rw [Multiset.map_map] at h1'
      exact h1'
    unfold smythFn
    rw [hlin, hlin, hlin, hlin, hsmul, hsmul, hsmul, hsmul, Multiset.map_id']
    rw [hlog_sum s hs_pos]
    rw [hlog_comp (fun r => |r - 1|) (fun r hr => abs_pos.mpr (sub_ne_zero.mpr (hs_ne1 r hr)))]
    rw [hlog_comp (fun r => |r - 2|) (fun r hr => abs_pos.mpr (sub_ne_zero.mpr (hs_ne2 r hr)))]
    rw [hlog_comp (fun r => |r ^ 2 - 3 * r + 1|) (fun r hr => abs_pos.mpr (hs_neq r hr))]
  have hl0 : 0 ≤ Real.log s.prod := Real.log_nonneg hprod0
  have hl1 : 0 ≤ Real.log (s.map (fun r => |r - 1|)).prod := Real.log_nonneg hprod1
  have hl2 : 0 ≤ Real.log (s.map (fun r => |r - 2|)).prod := Real.log_nonneg hprod2
  have hl3 : 0 ≤ Real.log (s.map (fun r => |r ^ 2 - 3 * r + 1|)).prod := Real.log_nonneg hprod3
  rw [hs_card] at hsum_ge
  linarith


/-! ## Section 5: Quantitative Kruskal–Katona (`kruskal_katona_quant`, Theorem A) -/

section PolyReflection

abbrev Monom4 := ℕ × ℕ × ℕ × ℕ

def monomEval (x₀ x₁ x₂ x₃ : ℝ) (m : Monom4) : ℝ :=
  x₀ ^ m.1 * x₁ ^ m.2.1 * x₂ ^ m.2.2.1 * x₃ ^ m.2.2.2

def monomMul (m₁ m₂ : Monom4) : Monom4 :=
  (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2.1 + m₂.2.2.1, m₁.2.2.2 + m₂.2.2.2)

@[inline] def cmpNatFast (a b : ℕ) : Ordering :=
  if Nat.beq a b then .eq else if Nat.ble a b then .lt else .gt

lemma cmpNatFast_eq_iff {a b : ℕ} (h : cmpNatFast a b = .eq) : a = b := by
  unfold cmpNatFast at h
  by_cases h1 : Nat.beq a b = true
  · exact Nat.eq_of_beq_eq_true h1
  · simp [h1] at h

def monomCmp (m₁ m₂ : Monom4) : Ordering :=
  match cmpNatFast m₁.1 m₂.1 with
  | .eq => match cmpNatFast m₁.2.1 m₂.2.1 with
    | .eq => match cmpNatFast m₁.2.2.1 m₂.2.2.1 with
      | .eq => cmpNatFast m₁.2.2.2 m₂.2.2.2
      | o => o
    | o => o
  | o => o

lemma monomCmp_eq_iff {m₁ m₂ : Monom4} (h : monomCmp m₁ m₂ = .eq) : m₁ = m₂ := by
  rcases m₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂, d₂⟩
  unfold monomCmp at h
  cases ha : cmpNatFast a₁ a₂ <;> rw [ha] at h
  · simp at h
  · have ha' := cmpNatFast_eq_iff ha
    cases hb : cmpNatFast b₁ b₂ <;> rw [hb] at h
    · simp at h
    · have hb' := cmpNatFast_eq_iff hb
      cases hc : cmpNatFast c₁ c₂ <;> rw [hc] at h
      · simp at h
      · have hc' := cmpNatFast_eq_iff hc
        have hd' := cmpNatFast_eq_iff h
        subst ha'; subst hb'; subst hc'; subst hd'; rfl
      · simp at h
    · simp at h
  · simp at h

lemma monomEval_mul (x₀ x₁ x₂ x₃ : ℝ) (m₁ m₂ : Monom4) :
    monomEval x₀ x₁ x₂ x₃ (monomMul m₁ m₂) =
      monomEval x₀ x₁ x₂ x₃ m₁ * monomEval x₀ x₁ x₂ x₃ m₂ := by
  simp only [monomEval, monomMul, pow_add]
  ring

lemma monomEval_nonneg {x₀ x₁ x₂ x₃ : ℝ} (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (m : Monom4) : 0 ≤ monomEval x₀ x₁ x₂ x₃ m := by
  unfold monomEval
  positivity

abbrev IntPoly4 := List (Monom4 × ℤ)

def IntPoly4.eval (x₀ x₁ x₂ x₃ : ℝ) (p : IntPoly4) : ℝ :=
  (p.map (fun t => (t.2 : ℝ) * monomEval x₀ x₁ x₂ x₃ t.1)).sum

lemma IntPoly4.eval_nil (x₀ x₁ x₂ x₃ : ℝ) : IntPoly4.eval x₀ x₁ x₂ x₃ [] = 0 := rfl

lemma IntPoly4.eval_cons (x₀ x₁ x₂ x₃ : ℝ) (t : Monom4 × ℤ) (p : IntPoly4) :
    IntPoly4.eval x₀ x₁ x₂ x₃ (t :: p) =
      (t.2 : ℝ) * monomEval x₀ x₁ x₂ x₃ t.1 + IntPoly4.eval x₀ x₁ x₂ x₃ p := by
  simp [IntPoly4.eval]

lemma IntPoly4.eval_append (x₀ x₁ x₂ x₃ : ℝ) (p q : IntPoly4) :
    IntPoly4.eval x₀ x₁ x₂ x₃ (p ++ q) =
      IntPoly4.eval x₀ x₁ x₂ x₃ p + IntPoly4.eval x₀ x₁ x₂ x₃ q := by
  simp [IntPoly4.eval, List.map_append, List.sum_append]

def mergeAddFuel : ℕ → IntPoly4 → IntPoly4 → IntPoly4
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, (m₁, c₁) :: r₁, (m₂, c₂) :: r₂ =>
    match monomCmp m₁ m₂ with
    | .lt => (m₁, c₁) :: mergeAddFuel n r₁ ((m₂, c₂) :: r₂)
    | .gt => (m₂, c₂) :: mergeAddFuel n ((m₁, c₁) :: r₁) r₂
    | .eq =>
      let c := c₁ + c₂
      if c = 0 then mergeAddFuel n r₁ r₂
      else (m₁, c) :: mergeAddFuel n r₁ r₂

lemma mergeAddFuel_eval (x₀ x₁ x₂ x₃ : ℝ) (n : ℕ) : ∀ (p q : IntPoly4),
    (mergeAddFuel n p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ + q.eval x₀ x₁ x₂ x₃ := by
  induction n with
  | zero => intro p q; exact IntPoly4.eval_append x₀ x₁ x₂ x₃ p q
  | succ n ih =>
    intro p q
    match p, q with
    | [], q => simp [mergeAddFuel, IntPoly4.eval_nil]
    | p, [] => cases p <;> simp [mergeAddFuel, IntPoly4.eval_nil]
    | (m₁, c₁) :: r₁, (m₂, c₂) :: r₂ =>
      simp only [mergeAddFuel]
      cases hcmp : monomCmp m₁ m₂
      · simp only [IntPoly4.eval_cons, ih]
        ring
      · have hm : m₁ = m₂ := monomCmp_eq_iff hcmp
        subst hm
        simp only [IntPoly4.eval_cons]
        split_ifs with hc
        · rw [ih]
          have hc' : (c₁ : ℝ) + (c₂ : ℝ) = 0 := by exact_mod_cast hc
          calc IntPoly4.eval x₀ x₁ x₂ x₃ r₁ + IntPoly4.eval x₀ x₁ x₂ x₃ r₂
              = ((c₁ : ℝ) + (c₂ : ℝ)) * monomEval x₀ x₁ x₂ x₃ m₁ +
                  IntPoly4.eval x₀ x₁ x₂ x₃ r₁ + IntPoly4.eval x₀ x₁ x₂ x₃ r₂ := by
                    rw [hc', zero_mul, zero_add]
            _ = _ := by ring
        · simp only [IntPoly4.eval_cons, ih, Int.cast_add]
          ring
      · simp only [IntPoly4.eval_cons, ih]
        ring

def IntPoly4.add (p q : IntPoly4) : IntPoly4 := mergeAddFuel 5000 p q

lemma IntPoly4.eval_add (x₀ x₁ x₂ x₃ : ℝ) (p q : IntPoly4) :
    (IntPoly4.add p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ + q.eval x₀ x₁ x₂ x₃ :=
  mergeAddFuel_eval x₀ x₁ x₂ x₃ 5000 p q

def IntPoly4.neg (p : IntPoly4) : IntPoly4 := p.map (fun t => (t.1, -t.2))

lemma IntPoly4.eval_neg (x₀ x₁ x₂ x₃ : ℝ) (p : IntPoly4) :
    (IntPoly4.neg p).eval x₀ x₁ x₂ x₃ = -p.eval x₀ x₁ x₂ x₃ := by
  induction p with
  | nil => simp [IntPoly4.neg, IntPoly4.eval_nil]
  | cons t p ih =>
    simp only [IntPoly4.neg, List.map_cons, IntPoly4.eval_cons] at ih ⊢
    rw [ih, Int.cast_neg]
    ring

def IntPoly4.sub (p q : IntPoly4) : IntPoly4 := IntPoly4.add p (IntPoly4.neg q)

lemma IntPoly4.eval_sub (x₀ x₁ x₂ x₃ : ℝ) (p q : IntPoly4) :
    (IntPoly4.sub p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ - q.eval x₀ x₁ x₂ x₃ := by
  rw [IntPoly4.sub, IntPoly4.eval_add, IntPoly4.eval_neg, sub_eq_add_neg]

def IntPoly4.mulTerm (m : Monom4) (c : ℤ) (p : IntPoly4) : IntPoly4 :=
  if c = 0 then [] else p.map (fun t => (monomMul m t.1, c * t.2))

lemma IntPoly4.eval_mulTerm (x₀ x₁ x₂ x₃ : ℝ) (m : Monom4) (c : ℤ) (p : IntPoly4) :
    (IntPoly4.mulTerm m c p).eval x₀ x₁ x₂ x₃ =
      (c : ℝ) * monomEval x₀ x₁ x₂ x₃ m * p.eval x₀ x₁ x₂ x₃ := by
  unfold IntPoly4.mulTerm
  split_ifs with hc
  · simp [hc, IntPoly4.eval_nil]
  · induction p with
    | nil => simp [IntPoly4.eval_nil]
    | cons t p ih =>
      simp only [List.map_cons, IntPoly4.eval_cons] at ih ⊢
      rw [ih, monomEval_mul, Int.cast_mul]
      ring

def IntPoly4.pairAdd : List IntPoly4 → List IntPoly4
  | [] => []
  | [p] => [p]
  | p :: q :: rest => IntPoly4.add p q :: IntPoly4.pairAdd rest

lemma IntPoly4.eval_pairAdd (x₀ x₁ x₂ x₃ : ℝ) : ∀ (ps : List IntPoly4),
    ((IntPoly4.pairAdd ps).map (IntPoly4.eval x₀ x₁ x₂ x₃)).sum =
      (ps.map (IntPoly4.eval x₀ x₁ x₂ x₃)).sum
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    simp only [IntPoly4.pairAdd, List.map_cons, List.sum_cons, IntPoly4.eval_add,
      IntPoly4.eval_pairAdd x₀ x₁ x₂ x₃ rest]
    ring

def IntPoly4.sumTreeFuel : ℕ → List IntPoly4 → IntPoly4
  | 0, ps => ps.foldr IntPoly4.add []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, ps => IntPoly4.sumTreeFuel n (IntPoly4.pairAdd ps)

lemma IntPoly4.eval_foldr_add (x₀ x₁ x₂ x₃ : ℝ) (ps : List IntPoly4) :
    (ps.foldr IntPoly4.add []).eval x₀ x₁ x₂ x₃ = (ps.map (IntPoly4.eval x₀ x₁ x₂ x₃)).sum := by
  induction ps with
  | nil => simp [IntPoly4.eval_nil]
  | cons p ps ih => simp [IntPoly4.eval_add, ih]

lemma IntPoly4.eval_sumTreeFuel (x₀ x₁ x₂ x₃ : ℝ) (n : ℕ) : ∀ (ps : List IntPoly4),
    (IntPoly4.sumTreeFuel n ps).eval x₀ x₁ x₂ x₃ = (ps.map (IntPoly4.eval x₀ x₁ x₂ x₃)).sum := by
  induction n with
  | zero => intro ps; exact IntPoly4.eval_foldr_add x₀ x₁ x₂ x₃ ps
  | succ n ih =>
    intro ps
    match ps with
    | [] => simp [IntPoly4.sumTreeFuel, IntPoly4.eval_nil]
    | [p] => simp [IntPoly4.sumTreeFuel]
    | p :: q :: rest =>
      simp only [IntPoly4.sumTreeFuel, ih, IntPoly4.eval_pairAdd]

def IntPoly4.mul (p q : IntPoly4) : IntPoly4 :=
  IntPoly4.sumTreeFuel 15 (p.map (fun t => IntPoly4.mulTerm t.1 t.2 q))

lemma IntPoly4.eval_mul (x₀ x₁ x₂ x₃ : ℝ) (p q : IntPoly4) :
    (IntPoly4.mul p q).eval x₀ x₁ x₂ x₃ =
      p.eval x₀ x₁ x₂ x₃ * q.eval x₀ x₁ x₂ x₃ := by
  rw [IntPoly4.mul, IntPoly4.eval_sumTreeFuel]
  induction p with
  | nil => simp [IntPoly4.eval_nil]
  | cons t p ih =>
    simp only [List.map_cons, List.sum_cons, IntPoly4.eval_cons, IntPoly4.eval_mulTerm] at ih ⊢
    rw [ih]
    ring

@[inline] def intNonneg : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

lemma intNonneg_eq_true {c : ℤ} (h : intNonneg c = true) : (0 : ℝ) ≤ (c : ℝ) := by
  cases c with
  | ofNat n => simp
  | negSucc n => simp [intNonneg] at h

def IntPoly4.allNonneg (p : IntPoly4) : Bool := p.all (fun t => intNonneg t.2)

lemma IntPoly4.eval_nonneg_of_allNonneg {x₀ x₁ x₂ x₃ : ℝ}
    (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (p : IntPoly4) (hp : p.allNonneg = true) :
    0 ≤ p.eval x₀ x₁ x₂ x₃ := by
  induction p with
  | nil => simp [IntPoly4.eval_nil]
  | cons t p ih =>
    simp only [IntPoly4.allNonneg, List.all_cons, Bool.and_eq_true] at hp
    rw [IntPoly4.eval_cons]
    have ht : 0 ≤ (t.2 : ℝ) * monomEval x₀ x₁ x₂ x₃ t.1 :=
      mul_nonneg (intNonneg_eq_true hp.1) (monomEval_nonneg h₀ h₁ h₂ h₃ t.1)
    exact add_nonneg ht (ih hp.2)

def pConst (c : ℤ) : IntPoly4 := if c = 0 then [] else [((0, 0, 0, 0), c)]
def pV0 : IntPoly4 := [((1, 0, 0, 0), 1)]
def pV1 : IntPoly4 := [((0, 1, 0, 0), 1)]
def pV2 : IntPoly4 := [((0, 0, 1, 0), 1)]
def pV3 : IntPoly4 := [((0, 0, 0, 1), 1)]

@[simp] lemma eval_pConst (x₀ x₁ x₂ x₃ : ℝ) (c : ℤ) :
    (pConst c).eval x₀ x₁ x₂ x₃ = (c : ℝ) := by
  unfold pConst
  split_ifs with hc
  · simp [hc, IntPoly4.eval_nil]
  · simp [IntPoly4.eval_cons, IntPoly4.eval_nil, monomEval]

@[simp] lemma eval_pV0 (x₀ x₁ x₂ x₃ : ℝ) : (pV0).eval x₀ x₁ x₂ x₃ = x₀ := by
  simp [pV0, IntPoly4.eval_cons, IntPoly4.eval_nil, monomEval]
@[simp] lemma eval_pV1 (x₀ x₁ x₂ x₃ : ℝ) : (pV1).eval x₀ x₁ x₂ x₃ = x₁ := by
  simp [pV1, IntPoly4.eval_cons, IntPoly4.eval_nil, monomEval]
@[simp] lemma eval_pV2 (x₀ x₁ x₂ x₃ : ℝ) : (pV2).eval x₀ x₁ x₂ x₃ = x₂ := by
  simp [pV2, IntPoly4.eval_cons, IntPoly4.eval_nil, monomEval]
@[simp] lemma eval_pV3 (x₀ x₁ x₂ x₃ : ℝ) : (pV3).eval x₀ x₁ x₂ x₃ = x₃ := by
  simp [pV3, IntPoly4.eval_cons, IntPoly4.eval_nil, monomEval]

/-- 1D Horner polynomials `List ℤ` for fast finite `(r, m)` verification. -/
abbrev Poly1 := List ℤ

def Poly1.eval (x : ℝ) : Poly1 → ℝ
  | [] => 0
  | c :: rest => (c : ℝ) + x * Poly1.eval x rest

def Poly1.addPad : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: Poly1.addPad p q

lemma Poly1.eval_addPad (x : ℝ) : ∀ p q : Poly1,
    Poly1.eval x (Poly1.addPad p q) = Poly1.eval x p + Poly1.eval x q
  | [], q => by simp [Poly1.addPad, Poly1.eval]
  | p, [] => by cases p <;> simp [Poly1.addPad, Poly1.eval]
  | a :: p, b :: q => by
    simp only [Poly1.addPad, Poly1.eval, Int.cast_add, Poly1.eval_addPad x p q]
    ring

def Poly1.mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | c :: p, q => Poly1.addPad (q.map (c * ·)) (0 :: Poly1.mul p q)

lemma Poly1.eval_map_mul (x : ℝ) (c : ℤ) : ∀ q : Poly1,
    Poly1.eval x (q.map (c * ·)) = (c : ℝ) * Poly1.eval x q
  | [] => by simp [Poly1.eval]
  | a :: q => by
    simp only [List.map_cons, Poly1.eval, Int.cast_mul, Poly1.eval_map_mul x c q]
    ring

lemma Poly1.eval_mul (x : ℝ) : ∀ p q : Poly1,
    Poly1.eval x (Poly1.mul p q) = Poly1.eval x p * Poly1.eval x q
  | [], _ => by simp [Poly1.mul, Poly1.eval]
  | c :: p, q => by
    simp only [Poly1.mul, Poly1.eval_addPad, Poly1.eval_map_mul, Poly1.eval,
      Poly1.eval_mul x p q, Int.cast_zero, zero_add]
    ring

def Poly1.allNonneg (p : Poly1) : Bool := p.all intNonneg

lemma Poly1.eval_nonneg_of_allNonneg {x : ℝ} (hx : 0 ≤ x) : ∀ p : Poly1,
    p.allNonneg = true → 0 ≤ Poly1.eval x p
  | [], _ => by simp [Poly1.eval]
  | c :: p, hp => by
    simp only [Poly1.allNonneg, List.all_cons, Bool.and_eq_true] at hp
    rw [Poly1.eval]
    exact add_nonneg (intNonneg_eq_true hp.1) (mul_nonneg hx (Poly1.eval_nonneg_of_allNonneg hx p hp.2))

end PolyReflection

/-! ### Generalized Binomial Coefficients and Quantitative Shadow Envelope `g_r` -/

/-- Exact piecewise rational coefficients `K(r)` for Brenti's Theorem A and Theorem B. -/
noncomputable def kkK : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 62 / 100
  | 4 => 85 / 100
  | 5 => 115 / 100
  | 6 => 145 / 100
  | 7 => 175 / 100
  | 8 => 190 / 100
  | 9 => 197 / 100
  | _ => 2

lemma kkK_nonneg (r : ℕ) : 0 ≤ kkK r := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [kkK] <;> norm_num

lemma kkK_le_two (r : ℕ) : kkK r ≤ 2 := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [kkK] <;> norm_num

lemma kkK_pos_of_two_le {r : ℕ} (hr : 2 ≤ r) : 0 < kkK r := by
  match r with
  | 0 | 1 => omega
  | 2 => simp [kkK]
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [kkK]
  | _ + 10 => simp [kkK]

/-- Generalized real binomial coefficient `(x choose r) = ∏_{j<r} (x - j) / r!`. -/
noncomputable def genBinom (r : ℕ) (x : ℝ) : ℝ :=
  (∏ j ∈ Finset.range r, (x - (j : ℝ))) / (Nat.factorial r : ℝ)

lemma genBinom_zero (x : ℝ) : genBinom 0 x = 1 := by
  simp [genBinom]

lemma genBinom_one (x : ℝ) : genBinom 1 x = x := by
  simp [genBinom]

lemma genBinom_succ (r : ℕ) (x : ℝ) :
    genBinom (r + 1) x = genBinom r x * (x - (r : ℝ)) / ((r : ℝ) + 1) := by
  simp only [genBinom, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hrf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  field_simp

lemma genBinom_nat_cast (n r : ℕ) : genBinom r (n : ℝ) = ((n.choose r : ℕ) : ℝ) := by
  induction r generalizing n with
  | zero => simp [genBinom]
  | succ r ih =>
    have hmul : ((r + 1 : ℕ) : ℝ) * ((n.choose (r + 1) : ℕ) : ℝ) =
        ((n.choose r : ℕ) : ℝ) * ((n : ℝ) - (r : ℝ)) := by
      rcases lt_or_ge n r with hlt | hle
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · have hnat := Nat.choose_succ_right_eq n r
        have hcast : ((n.choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
            ((n.choose r : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hle] at hcast
        linarith
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [genBinom_succ, ih n]
    have hmul' : ((r : ℝ) + 1) * ((n.choose (r + 1) : ℕ) : ℝ) =
        ((n.choose r : ℕ) : ℝ) * ((n : ℝ) - (r : ℝ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hmul
    field_simp
    linarith

lemma genBinom_pos_of_gt {r : ℕ} {x : ℝ} (hx : (r : ℝ) - 1 < x) : 0 < genBinom r x := by
  unfold genBinom
  apply div_pos
  · apply Finset.prod_pos
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : (j : ℝ) ≤ (r : ℝ) - 1 := by
      have : j + 1 ≤ r := hj
      have : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    linarith
  · positivity

lemma genBinom_nonneg_of_ge {r : ℕ} {x : ℝ} (hx : (r : ℝ) - 1 ≤ x) : 0 ≤ genBinom r x := by
  unfold genBinom
  apply div_nonneg
  · apply Finset.prod_nonneg
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : (j : ℝ) ≤ (r : ℝ) - 1 := by
      have : j + 1 ≤ r := hj
      have : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    linarith
  · positivity

lemma prod_range_le_prod_range (n : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ j < n, 0 ≤ f j) (hfg : ∀ j < n, f j ≤ g j) :
    ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
    have hfn : 0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hgn : f n ≤ g n := hfg n (Nat.lt_succ_self n)
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, f j :=
      Finset.prod_nonneg (fun j hj => hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    exact mul_le_mul h1 hgn hfn (le_trans hprod_nn h1)

lemma prod_range_lt_prod_range {n : ℕ} (hn : 1 ≤ n) (f g : ℕ → ℝ)
    (hf : ∀ j < n, 0 < f j) (hfg : ∀ j < n, f j < g j) :
    ∏ j ∈ Finset.range n, f j < ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hfn : 0 < f n := hf n (Nat.lt_succ_self n)
    have hgn : f n < g n := hfg n (Nat.lt_succ_self n)
    rcases n with _ | n
    · simp; exact hgn
    · have h1 := ih (by omega) (fun j hj => hf j (Nat.lt_succ_of_lt hj))
        (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
      have hprod_pos : 0 < ∏ j ∈ Finset.range (n + 1), f j :=
        Finset.prod_pos (fun j hj => hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
      exact mul_lt_mul' (le_of_lt h1) hgn (le_of_lt hfn) (lt_trans hprod_pos h1)

lemma genBinom_mono {r : ℕ} {x y : ℝ} (hx : (r : ℝ) - 1 ≤ x) (hxy : x ≤ y) :
    genBinom r x ≤ genBinom r y := by
  unfold genBinom
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply prod_range_le_prod_range
  · intro j hj
    have hj' : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj
    linarith
  · intro j _; linarith

lemma genBinom_strictMono {r : ℕ} (hr : 1 ≤ r) {x y : ℝ} (hx : (r : ℝ) - 1 < x) (hxy : x < y) :
    genBinom r x < genBinom r y := by
  unfold genBinom
  apply div_lt_div_of_pos_right _ (by positivity)
  apply prod_range_lt_prod_range hr
  · intro j hj
    have hj' : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hj
    linarith
  · intro j _; linarith

/-- Envelope function `g_r(x) = genBinom (r - 1) x * (1 + K(r) / (x - r + 1))`. -/
noncomputable def gFn (r : ℕ) (x : ℝ) : ℝ :=
  genBinom (r - 1) x * (1 + kkK r / (x - (r : ℝ) + 1))

lemma gFn_strictMono {r : ℕ} (hr : 3 ≤ r) {x₁ x₂ : ℝ} (hx₁ : (r : ℝ) ≤ x₁) (h12 : x₁ < x₂) :
    gFn r x₁ < gFn r x₂ := by
  set w₁ : ℝ := x₁ - (r : ℝ) + 1
  set w₂ : ℝ := x₂ - (r : ℝ) + 1
  have hw₁ : 1 ≤ w₁ := by dsimp [w₁]; linarith
  have hw₁₂ : w₁ < w₂ := by dsimp [w₁, w₂]; linarith
  have hw₂ : 1 < w₂ := lt_of_le_of_lt hw₁ hw₁₂
  -- Factor `genBinom (r - 1) x` as `genBinom (r - 3) x * ((w + 2)*(w + 1)/((r-2)*(r-1)))`
  have hr3 : r = (r - 3) + 3 := by omega
  have hr_sub3 : (r - 3 : ℕ) + 1 = r - 2 := by omega
  have hr_sub2 : (r - 2 : ℕ) + 1 = r - 1 := by omega
  have hfac : ∀ x : ℝ, genBinom (r - 1) x =
      genBinom (r - 3) x * ((x - ((r - 3 : ℕ) : ℝ)) * (x - ((r - 2 : ℕ) : ℝ))) /
        (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
    intro x
    have h1 := genBinom_succ (r - 2) x
    have h2 := genBinom_succ (r - 3) x
    rw [hr_sub2] at h1
    rw [hr_sub3] at h2
    rw [h1, h2]
    have hne1 : ((r - 3 : ℕ) : ℝ) + 1 = ((r - 2 : ℕ) : ℝ) := by exact_mod_cast hr_sub3
    have hne2 : ((r - 2 : ℕ) : ℝ) + 1 = ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hr_sub2
    rw [hne1, hne2]
    ring
  have hxw : ∀ x : ℝ, (x - ((r - 3 : ℕ) : ℝ)) = (x - (r : ℝ) + 1) + 2 ∧
      (x - ((r - 2 : ℕ) : ℝ)) = (x - (r : ℝ) + 1) + 1 := by
    intro x
    have hr2 : 2 ≤ r := by omega
    have hc1 : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by rw [Nat.cast_sub hr]; norm_num
    have hc2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub hr2]; norm_num
    rw [hc1, hc2]; constructor <;> ring
  have hb3_1 : 0 < genBinom (r - 3) x₁ := by
    apply genBinom_pos_of_gt
    have hc3 : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by rw [Nat.cast_sub hr]; norm_num
    rw [hc3]; linarith
  have hb3_mono : genBinom (r - 3) x₁ ≤ genBinom (r - 3) x₂ := by
    apply genBinom_mono _ (le_of_lt h12)
    have hc3 : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by rw [Nat.cast_sub hr]; norm_num
    rw [hc3]; linarith
  have hK0 : 0 ≤ kkK r := kkK_nonneg r
  have hK2 : kkK r ≤ 2 := kkK_le_two r
  have hpsi : (w₁ + 2) * (w₁ + 1) * (1 + kkK r / w₁) < (w₂ + 2) * (w₂ + 1) * (1 + kkK r / w₂) := by
    have h1 : (w₁ + 2) * (w₁ + 1) * (1 + kkK r / w₁) =
        (w₁ + 2) * (w₁ + 1) * (w₁ + kkK r) / w₁ := by
      field_simp [show w₁ ≠ 0 by linarith]
    have h2 : (w₂ + 2) * (w₂ + 1) * (1 + kkK r / w₂) =
        (w₂ + 2) * (w₂ + 1) * (w₂ + kkK r) / w₂ := by
      field_simp [show w₂ ≠ 0 by linarith]
    rw [h1, h2, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hpoly : (w₂ + 2) * (w₂ + 1) * (w₂ + kkK r) * w₁ -
        (w₁ + 2) * (w₁ + 1) * (w₁ + kkK r) * w₂ =
        (w₂ - w₁) * ((w₂ + w₁ + 3 + kkK r) * (w₁ * w₂) - 2 * kkK r) := by ring
    have hpos1 : 0 < w₂ - w₁ := by linarith
    have hw12_ge : 1 < w₁ * w₂ := by nlinarith
    have hpos2 : 0 < (w₂ + w₁ + 3 + kkK r) * (w₁ * w₂) - 2 * kkK r := by
      nlinarith
    nlinarith
  have hden_pos : 0 < ((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
    have : 1 ≤ r - 2 := by omega
    have : 2 ≤ r - 1 := by omega
    positivity
  have hpos_left : 0 < 1 + kkK r / w₁ := by
    have : 0 ≤ kkK r / w₁ := div_nonneg hK0 (by linarith)
    linarith
  unfold gFn
  rw [hfac x₁, hfac x₂, (hxw x₁).1, (hxw x₁).2, (hxw x₂).1, (hxw x₂).2]
  change genBinom (r - 3) x₁ * ((w₁ + 2) * (w₁ + 1)) / (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) *
      (1 + kkK r / w₁) <
    genBinom (r - 3) x₂ * ((w₂ + 2) * (w₂ + 1)) / (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) *
      (1 + kkK r / w₂)
  have hrw1 : genBinom (r - 3) x₁ * ((w₁ + 2) * (w₁ + 1)) / (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) *
      (1 + kkK r / w₁) =
      genBinom (r - 3) x₁ * ((w₁ + 2) * (w₁ + 1) * (1 + kkK r / w₁)) /
        (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by ring
  have hrw2 : genBinom (r - 3) x₂ * ((w₂ + 2) * (w₂ + 1)) / (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) *
      (1 + kkK r / w₂) =
      genBinom (r - 3) x₂ * ((w₂ + 2) * (w₂ + 1) * (1 + kkK r / w₂)) /
        (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by ring
  rw [hrw1, hrw2]
  apply div_lt_div_of_pos_right _ hden_pos
  have hstep1 : genBinom (r - 3) x₁ * ((w₁ + 2) * (w₁ + 1) * (1 + kkK r / w₁)) <
      genBinom (r - 3) x₁ * ((w₂ + 2) * (w₂ + 1) * (1 + kkK r / w₂)) :=
    mul_lt_mul_of_pos_left hpsi hb3_1
  have hpos_rhs : 0 ≤ (w₂ + 2) * (w₂ + 1) * (1 + kkK r / w₂) := by
    have : 0 ≤ kkK r / w₂ := div_nonneg hK0 (by linarith)
    positivity
  exact lt_of_lt_of_le hstep1 (mul_le_mul_of_nonneg_right hb3_mono hpos_rhs)

lemma gFn_mono_two {x₁ x₂ : ℝ} (hx₁ : 2 ≤ x₁) (h12 : x₁ ≤ x₂) : gFn 2 x₁ ≤ gFn 2 x₂ := by
  unfold gFn kkK
  simp only [Nat.reduceSub, genBinom_one]
  norm_num
  have h1 : x₁ - 2 + 1 = x₁ - 1 := by ring
  have h2 : x₂ - 2 + 1 = x₂ - 1 := by ring
  rw [h1, h2]
  have hx1_gt : 0 < x₁ - 1 := by linarith
  have hx2_gt : 0 < x₂ - 1 := by linarith
  have hlhs : x₁ * (1 + (x₁ - 1)⁻¹) = x₁ ^ 2 / (x₁ - 1) := by field_simp; ring
  have hrhs : x₂ * (1 + (x₂ - 1)⁻¹) = x₂ ^ 2 / (x₂ - 1) := by field_simp; ring
  rw [hlhs, hrhs, div_le_div_iff₀ hx1_gt hx2_gt]
  have hdiff : x₂ ^ 2 * (x₁ - 1) - x₁ ^ 2 * (x₂ - 1) = (x₂ - x₁) * (x₁ * x₂ - (x₁ + x₂)) := by ring
  have hprod : x₁ * x₂ - (x₁ + x₂) = (x₁ - 1) * (x₂ - 1) - 1 := by ring
  have hxy : 1 ≤ (x₁ - 1) * (x₂ - 1) := by nlinarith
  nlinarith

lemma gFn_mono {r : ℕ} (hr : 2 ≤ r) {x₁ x₂ : ℝ} (hx₁ : (r : ℝ) ≤ x₁) (h12 : x₁ ≤ x₂) :
    gFn r x₁ ≤ gFn r x₂ := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · exact gFn_mono_two hx₁ h12
  · rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (gFn_strictMono hr3 hx₁ hlt)

/-- Rational 2-factor quadratic upper bound: if `A₂ θ² + A₁ θ ≤ C₀`, then
`θ ≤ C₀ * (A₁² + A₂ * C₀) / (A₁ * (A₁² + 2 * A₂ * C₀))` (zero square roots). -/
lemma th_2f_rat {A₁ A₂ C₀ θ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 ≤ A₂) (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hineq : A₂ * θ ^ 2 + A₁ * θ ≤ C₀) :
    θ ≤ C₀ * (A₁ ^ 2 + A₂ * C₀) / (A₁ * (A₁ ^ 2 + 2 * A₂ * C₀)) := by
  rcases eq_or_lt_of_le hC₀ with rfl | hC₀_pos
  · have hA1θ : A₁ * θ ≤ 0 := by nlinarith [mul_nonneg hA₂ (sq_nonneg θ)]
    have hθ0 : θ = 0 := by nlinarith
    simp [hθ0]
  set Y := A₂ * C₀
  have hY : 0 ≤ Y := mul_nonneg hA₂ hC₀_pos.le
  have hden : 0 < A₁ * (A₁ ^ 2 + 2 * Y) := by positivity
  rw [show A₁ ^ 2 + A₂ * C₀ = A₁ ^ 2 + Y from rfl,
    show A₁ ^ 2 + 2 * A₂ * C₀ = A₁ ^ 2 + 2 * Y from by dsimp [Y]; ring]
  rw [le_div_iff₀ hden]
  by_contra hlt
  push Not at hlt
  have hid : (A₂ * (C₀ * (A₁ ^ 2 + Y)) ^ 2 + A₁ * (C₀ * (A₁ ^ 2 + Y)) * (A₁ * (A₁ ^ 2 + 2 * Y))) -
      C₀ * (A₁ * (A₁ ^ 2 + 2 * Y)) ^ 2 = C₀ * Y ^ 3 := by
    dsimp [Y]; ring
  have hgt_ub : C₀ * (A₁ * (A₁ ^ 2 + 2 * Y)) ^ 2 <
      A₂ * (C₀ * (A₁ ^ 2 + Y)) ^ 2 + A₁ * (C₀ * (A₁ ^ 2 + Y)) * (A₁ * (A₁ ^ 2 + 2 * Y)) := by
    rcases eq_or_lt_of_le hA₂ with rfl | hA₂_pos
    · have hY0 : Y = 0 := by simp [Y]
      rw [hY0] at hlt
      have : C₀ * A₁ ^ 2 < A₁ * θ * A₁ ^ 2 := by linarith
      nlinarith [sq_pos_of_pos hA₁]
    · have hY_pos : 0 < Y := mul_pos hA₂_pos hC₀_pos
      have hY3 : 0 < C₀ * Y ^ 3 := by positivity
      linarith
  have hmono : A₂ * (C₀ * (A₁ ^ 2 + Y)) ^ 2 + A₁ * (C₀ * (A₁ ^ 2 + Y)) * (A₁ * (A₁ ^ 2 + 2 * Y)) <
      A₂ * (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) ^ 2 +
        A₁ * (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) * (A₁ * (A₁ ^ 2 + 2 * Y)) := by
    have h0 : 0 ≤ C₀ * (A₁ ^ 2 + Y) := by positivity
    have hsq : (C₀ * (A₁ ^ 2 + Y)) ^ 2 ≤ (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) ^ 2 :=
      sq_le_sq' (by linarith) hlt.le
    have hlin : A₁ * (C₀ * (A₁ ^ 2 + Y)) * (A₁ * (A₁ ^ 2 + 2 * Y)) <
        A₁ * (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) * (A₁ * (A₁ ^ 2 + 2 * Y)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hA₁) hden
    nlinarith [mul_nonneg hA₂ (sq_nonneg (C₀ * (A₁ ^ 2 + Y)))]
  have hupper : A₂ * (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) ^ 2 +
      A₁ * (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) * (A₁ * (A₁ ^ 2 + 2 * Y)) ≤
      C₀ * (A₁ * (A₁ ^ 2 + 2 * Y)) ^ 2 := by
    have : A₂ * (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) ^ 2 +
        A₁ * (θ * (A₁ * (A₁ ^ 2 + 2 * Y))) * (A₁ * (A₁ ^ 2 + 2 * Y)) =
        (A₂ * θ ^ 2 + A₁ * θ) * (A₁ * (A₁ ^ 2 + 2 * Y)) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hineq (sq_nonneg _)
  linarith

/-- AM-HM inequality for reciprocals `∑_{j<n} 1/(w + j) ≥ n / (w + (n - 1)/2)`. -/
lemma sum_inv_ge_am_hm (n : ℕ) (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    (n : ℝ) / (w + ((n : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range n, (1 / (w + (j : ℝ))) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun j => Real.sqrt (w + (j : ℝ))) (fun j => 1 / Real.sqrt (w + (j : ℝ)))
  have hpos : ∀ j ∈ Finset.range n, 0 < w + (j : ℝ) := fun j _ => by positivity
  have hleft : (∑ j ∈ Finset.range n, Real.sqrt (w + (j : ℝ)) * (1 / Real.sqrt (w + (j : ℝ)))) ^ 2 =
      (n : ℝ) ^ 2 := by
    have h1 : ∀ j ∈ Finset.range n,
        Real.sqrt (w + (j : ℝ)) * (1 / Real.sqrt (w + (j : ℝ))) = 1 := by
      intro j hj
      have hs : Real.sqrt (w + (j : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos j hj))
      field_simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsum_lin : ∑ j ∈ Finset.range n, (Real.sqrt (w + (j : ℝ))) ^ 2 =
      (n : ℝ) * (w + ((n : ℝ) - 1) / 2) := by
    have hsq : ∀ j ∈ Finset.range n, (Real.sqrt (w + (j : ℝ))) ^ 2 = w + (j : ℝ) :=
      fun j hj => Real.sq_sqrt (le_of_lt (hpos j hj))
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have harith : (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hnat : 2 * (∑ j ∈ Finset.range n, j) = n * (n - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two n
      have hreal : (2 : ℝ) * (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
        have : ((2 * (∑ j ∈ Finset.range n, j) : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast [Nat.cast_sub hn] at this
        exact this
      linarith
    rw [harith]
    ring
  have hsum_inv : ∑ j ∈ Finset.range n, (1 / Real.sqrt (w + (j : ℝ))) ^ 2 =
      ∑ j ∈ Finset.range n, (1 / (w + (j : ℝ))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hpos j hj))]
  rw [hleft, hsum_lin, hsum_inv] at hcs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_pos : 0 < w + ((n : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-- Product expansion lower bound: `∏_{j<n} (1 + a j) ≥ 1 + ∑_{j<n} a j` when `0 ≤ a j`. -/
lemma prod_one_add_ge_one_add_sum (n : ℕ) (a : ℕ → ℝ) (ha : ∀ j < n, 0 ≤ a j) :
    1 + ∑ j ∈ Finset.range n, a j ≤ ∏ j ∈ Finset.range n, (1 + a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha_n : ∀ j < n, 0 ≤ a j := fun j hj => ha j (Nat.lt_succ_of_lt hj)
    have ih' := ih ha_n
    have han : 0 ≤ a n := ha n (Nat.lt_succ_self n)
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, a j :=
      Finset.sum_nonneg (fun j hj => ha_n j (Finset.mem_range.mp hj))
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    nlinarith

/-- Two-factor product expansion lower bound:
`∏_{j<n} (1 + a j) ≥ 1 + ∑ a j + ∑_{i < j < n} a i * a j` (written via `(∑ a)^2 - ∑ a^2` or direct). -/
lemma prod_one_add_ge_quad_sum (n : ℕ) (a : ℕ → ℝ) (ha : ∀ j < n, 0 ≤ a j)
    {c : ℝ} (hc : 0 ≤ c) (hlow : ∀ j < n, c ≤ a j) :
    1 + ∑ j ∈ Finset.range n, a j + ((n : ℝ) * ((n : ℝ) - 1) / 2) * c ^ 2 ≤
      ∏ j ∈ Finset.range n, (1 + a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha_n : ∀ j < n, 0 ≤ a j := fun j hj => ha j (Nat.lt_succ_of_lt hj)
    have hlow_n : ∀ j < n, c ≤ a j := fun j hj => hlow j (Nat.lt_succ_of_lt hj)
    have ih' := ih ha_n hlow_n
    have han : 0 ≤ a n := ha n (Nat.lt_succ_self n)
    have hcn : c ≤ a n := hlow n (Nat.lt_succ_self n)
    have hsum_ge : (n : ℝ) * c ≤ ∑ j ∈ Finset.range n, a j := by
      have : (n : ℝ) * c = ∑ _j ∈ Finset.range n, c := by simp
      rw [this]
      exact Finset.sum_le_sum (fun j hj => hlow_n j (Finset.mem_range.mp hj))
    have hprod_ge : 1 + ∑ j ∈ Finset.range n, a j ≤ ∏ j ∈ Finset.range n, (1 + a j) :=
      prod_one_add_ge_one_add_sum n a ha_n
    have hnn : 0 ≤ (n : ℝ) := by positivity
    have hid : (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) =
        (n : ℝ) * ((n : ℝ) - 1) / 2 + (n : ℝ) := by
      push_cast; ring
    rw [Finset.sum_range_succ, Finset.prod_range_succ, hid]
    have hmul : (1 + ∑ j ∈ Finset.range n, a j) * a n ≥ (1 + (n : ℝ) * c) * c := by
      have : 0 ≤ 1 + (n : ℝ) * c := by positivity
      nlinarith
    have hc2 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * c ^ 2 := by
      have htri : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        rcases n with _ | n
        · norm_num
        · push_cast; ring_nf; positivity
      exact mul_nonneg htri (sq_nonneg c)
    have h2 : (1 + ∑ j ∈ Finset.range n, a j + ((n : ℝ) * ((n : ℝ) - 1) / 2) * c ^ 2) * (1 + a n) ≥
        1 + (∑ j ∈ Finset.range n, a j + a n) + ((n : ℝ) * ((n : ℝ) - 1) / 2 + (n : ℝ)) * c ^ 2 := by
      have hprod_part : (∑ j ∈ Finset.range n, a j) * a n ≥ (n : ℝ) * c ^ 2 := by
        calc (∑ j ∈ Finset.range n, a j) * a n ≥ ((n : ℝ) * c) * a n :=
              mul_le_mul_of_nonneg_right hsum_ge han
          _ ≥ ((n : ℝ) * c) * c := mul_le_mul_of_nonneg_left hcn (mul_nonneg hnn hc)
          _ = (n : ℝ) * c ^ 2 := by ring
      nlinarith
    exact le_trans h2 (mul_le_mul_of_nonneg_right ih' (by linarith))

/-- Linear lower bound on `R = ∏_{j<n} (u + 1 + j)/(v + j)` for `1 ≤ v ≤ u`. -/
lemma prod_div_ge_lin (n : ℕ) (hn : 1 ≤ n) {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    ((u + (n : ℝ)) / v) * (1 + ((n : ℝ) - 1) * (u - v) / (v + (n : ℝ) / 2)) ≤
      ∏ j ∈ Finset.range n, ((u + 1 + (j : ℝ)) / (v + (j : ℝ))) := by
  rcases n with _ | n
  · omega
  have hshift : ∏ j ∈ Finset.range (n + 1), ((u + 1 + (j : ℝ)) / (v + (j : ℝ))) =
      ((u + ((n + 1 : ℕ) : ℝ)) / v) *
        ∏ j ∈ Finset.range n, (1 + (u - v) / (v + 1 + (j : ℝ))) := by
    clear hn
    induction n with
    | zero => simp
    | succ m ihn =>
      rw [Finset.prod_range_succ (fun j => (u + 1 + (j : ℝ)) / (v + (j : ℝ))) (m + 1), ihn,
        Finset.prod_range_succ (fun j => 1 + (u - v) / (v + 1 + (j : ℝ))) m]
      have hne1 : v + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : u + ((m + 1 : ℕ) : ℝ) ≠ 0 := by linarith
      push_cast
      field_simp
      ring
  rw [hshift]
  rcases n with _ | n
  · simp
  · have hu0 : 0 ≤ u := by linarith
    have hpos_pref : 0 ≤ (u + ((n + 1 + 1 : ℕ) : ℝ)) / v := by positivity
    apply mul_le_mul_of_nonneg_left _ hpos_pref
    have hprod := prod_one_add_ge_one_add_sum (n + 1) (fun j => (u - v) / (v + 1 + (j : ℝ)))
      (fun j _ => div_nonneg (sub_nonneg.mpr hvu) (by positivity))
    have hsum := sum_inv_ge_am_hm (n + 1) (by omega) (w := v + 1) (by positivity)
    have hfact : ∑ j ∈ Finset.range (n + 1), (u - v) / (v + 1 + (j : ℝ)) =
        (u - v) * ∑ j ∈ Finset.range (n + 1), (1 / (v + 1 + (j : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    have hrw2 : (v + 1 + (((n + 1 : ℕ) : ℝ) - 1) / 2) = v + ((n + 1 + 1 : ℕ) : ℝ) / 2 := by
      push_cast; ring
    have hrw3 : (((n + 1 + 1 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hrw3, ← hrw2]
    have hbound : ((n + 1 : ℕ) : ℝ) * (u - v) / (v + 1 + (((n + 1 : ℕ) : ℝ) - 1) / 2) ≤
        ∑ j ∈ Finset.range (n + 1), (u - v) / (v + 1 + (j : ℝ)) := by
      rw [hfact, mul_comm ((n + 1 : ℕ) : ℝ) (u - v), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hvu)
    linarith

/-- Quadratic lower bound on `R = ∏_{j<n} (u + 1 + j)/(v + j)` for `1 ≤ v ≤ u`. -/
lemma prod_div_ge_quad (n : ℕ) (hn : 2 ≤ n) {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    ((u + (n : ℝ)) / v) * (1 + ((n : ℝ) - 1) * (u - v) / (v + (n : ℝ) / 2) +
        (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) * ((u - v) / (v + (n : ℝ) - 1)) ^ 2) ≤
      ∏ j ∈ Finset.range n, ((u + 1 + (j : ℝ)) / (v + (j : ℝ))) := by
  rcases n with _ | _ | n
  · omega
  · omega
  have hshift : ∏ j ∈ Finset.range (n + 2), ((u + 1 + (j : ℝ)) / (v + (j : ℝ))) =
      ((u + ((n + 2 : ℕ) : ℝ)) / v) *
        ∏ j ∈ Finset.range (n + 1), (1 + (u - v) / (v + 1 + (j : ℝ))) := by
    clear hn
    induction n with
    | zero =>
      rw [Finset.prod_range_succ, Finset.prod_range_one, Finset.prod_range_one]
      have hne1 : v + 1 ≠ 0 := by positivity
      have hne2 : u + 2 ≠ 0 := by linarith
      push_cast; field_simp; ring
    | succ m ihn =>
      rw [Finset.prod_range_succ (fun j => (u + 1 + (j : ℝ)) / (v + (j : ℝ))) (m + 2), ihn,
        Finset.prod_range_succ (fun j => 1 + (u - v) / (v + 1 + (j : ℝ))) (m + 1)]
      have hne1 : v + ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : u + ((m + 2 : ℕ) : ℝ) ≠ 0 := by linarith
      push_cast; field_simp; ring
  rw [hshift]
  have hu0 : 0 ≤ u := by linarith
  have hpos_pref : 0 ≤ (u + ((n + 2 : ℕ) : ℝ)) / v := by positivity
  apply mul_le_mul_of_nonneg_left _ hpos_pref
  set c : ℝ := (u - v) / (v + ((n + 2 : ℕ) : ℝ) - 1)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hvu) (by push_cast; linarith)
  have hlow : ∀ j < n + 1, c ≤ (u - v) / (v + 1 + (j : ℝ)) := by
    intro j hj
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) (by positivity)
    have hj' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hj
    push_cast; linarith
  have hprod := prod_one_add_ge_quad_sum (n + 1) (fun j => (u - v) / (v + 1 + (j : ℝ)))
    (fun j _ => div_nonneg (sub_nonneg.mpr hvu) (by positivity)) hc hlow
  have hsum := sum_inv_ge_am_hm (n + 1) (by omega) (w := v + 1) (by positivity)
  have hfact : ∑ j ∈ Finset.range (n + 1), (u - v) / (v + 1 + (j : ℝ)) =
      (u - v) * ∑ j ∈ Finset.range (n + 1), (1 / (v + 1 + (j : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hbound : ((n + 1 : ℕ) : ℝ) * (u - v) / (v + 1 + (((n + 1 : ℕ) : ℝ) - 1) / 2) ≤
      ∑ j ∈ Finset.range (n + 1), (u - v) / (v + 1 + (j : ℝ)) := by
    rw [hfact, mul_comm ((n + 1 : ℕ) : ℝ) (u - v), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hvu)
  have hrw1 : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hrw2 : (((n + 2 : ℕ) : ℝ) - 2) = (((n + 1 : ℕ) : ℝ) - 1) := by push_cast; ring
  have hrw3 : v + 1 + (((n + 1 : ℕ) : ℝ) - 1) / 2 = v + ((n + 2 : ℕ) : ℝ) / 2 := by
    push_cast; ring
  rw [hrw1, hrw2, ← hrw3]
  linarith

/-- Convexity upper bound: `u * (R - 1) ≤ (1 - η) * n` where `R = ∏_{j<n} (u + 1 + j)/(u + η + j)`. -/
lemma prod_div_le_conv (n : ℕ) {u η : ℝ} (hu : 0 < u) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    u * (∏ j ∈ Finset.range n, ((u + 1 + (j : ℝ)) / (u + η + (j : ℝ))) - 1) ≤ (1 - η) * (n : ℝ) := by
  suffices h : ∏ j ∈ Finset.range n, ((u + 1 + (j : ℝ)) / (u + η + (j : ℝ))) ≤
      1 + (1 - η) * (n : ℝ) / u by
    have : u * (∏ j ∈ Finset.range n, ((u + 1 + (j : ℝ)) / (u + η + (j : ℝ))) - 1) ≤
        u * ((1 + (1 - η) * (n : ℝ) / u) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (le_of_lt hu)
    have hrhs : u * ((1 + (1 - η) * (n : ℝ) / u) - 1) = (1 - η) * (n : ℝ) := by
      field_simp [ne_of_gt hu]; ring
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hfac_pos : 0 ≤ (u + 1 + (n : ℝ)) / (u + η + (n : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right ih hfac_pos
    refine le_trans h1 ?_
    have hden1 : 0 < u := hu
    have hden2 : 0 < u + η + (n : ℝ) := by positivity
    have hrew1 : (1 + (1 - η) * (n : ℝ) / u) * ((u + 1 + (n : ℝ)) / (u + η + (n : ℝ))) =
        (u + (1 - η) * (n : ℝ)) * (u + 1 + (n : ℝ)) / (u * (u + η + (n : ℝ))) := by
      field_simp [ne_of_gt hden1, ne_of_gt hden2]
    have hrew2 : 1 + (1 - η) * ((n + 1 : ℕ) : ℝ) / u =
        (u + (1 - η) * ((n + 1 : ℕ) : ℝ)) * (u + η + (n : ℝ)) / (u * (u + η + (n : ℝ))) := by
      field_simp [ne_of_gt hden1, ne_of_gt hden2]
    rw [hrew1, hrew2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hdiff : (u + (1 - η) * ((n + 1 : ℕ) : ℝ)) * (u + η + (n : ℝ)) -
        (u + (1 - η) * (n : ℝ)) * (u + 1 + (n : ℝ)) =
        (1 - η) * ((n : ℝ) + 1) * η := by push_cast; ring
    have hnonneg : 0 ≤ (1 - η) * ((n : ℝ) + 1) * η := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    linarith

/-- Log concavity inequality `log(1 + δ / y) ≥ (δ / q) * log(1 + q / y)` for `0 ≤ δ ≤ q`, `0 < y`. -/
lemma log_one_add_div_ge_ratio {δ q y : ℝ} (hδ : 0 ≤ δ) (hq : 0 < q) (hδq : δ ≤ q) (hy : 0 < y) :
    (δ / q) * Real.log (1 + q / y) ≤ Real.log (1 + δ / y) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t / y) - (t / q) * Real.log (1 + q / y)
  have hg0 : g 0 = 0 := by simp [g]
  have hgq : g q = 0 := by simp [g, div_self (ne_of_gt hq)]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) q,
      HasDerivAt g (1 / (y + t) - Real.log (1 + q / y) / q) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hpos1 : 1 + t / y ≠ 0 := ne_of_gt (by positivity)
    have hd1 : HasDerivAt (fun x => Real.log (1 + x / y)) ((1 / y) / (1 + t / y)) t := by
      have hlin : HasDerivAt (fun x => 1 + x / y) (1 / y) t := by
        simpa using ((hasDerivAt_id t).div_const y).const_add 1
      exact hlin.log hpos1
    have hd1' : HasDerivAt (fun x => Real.log (1 + x / y)) (1 / (y + t)) t := by
      convert hd1 using 1
      field_simp [ne_of_gt hy, show y + t ≠ 0 by linarith]
    have hd2 : HasDerivAt (fun x => (x / q) * Real.log (1 + q / y)) (Real.log (1 + q / y) / q) t := by
      have hd := (hasDerivAt_id t).const_mul (1 / q * Real.log (1 + q / y))
      convert hd using 1
      · ext x; simp [id]; ring
      · simp; ring
    exact hd1'.sub hd2
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  rcases eq_or_lt_of_le hδq with rfl | hδ_lt
  · simp [div_self (ne_of_gt hq)]
  by_contra hlt
  push Not at hlt
  have hgδ : g δ < 0 := sub_neg.mpr hlt
  have hcont1 : ContinuousOn g (Set.Icc 0 δ) := fun t ht =>
    (hderiv t ⟨ht.1, le_trans ht.2 hδq⟩).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn g (Set.Icc δ q) := fun t ht =>
    (hderiv t ⟨le_trans hδ ht.1, ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hc₁_deriv⟩ := exists_hasDerivAt_eq_slope g (fun t => 1 / (y + t) - Real.log (1 + q / y) / q)
    hδ_pos hcont1 (fun t ht => hderiv t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hδq⟩)
  obtain ⟨c₂, hc₂, hc₂_deriv⟩ := exists_hasDerivAt_eq_slope g (fun t => 1 / (y + t) - Real.log (1 + q / y) / q)
    hδ_lt hcont2 (fun t ht => hderiv t ⟨le_trans hδ (le_of_lt ht.1), le_of_lt ht.2⟩)
  have hc1_neg : 1 / (y + c₁) - Real.log (1 + q / y) / q < 0 := by
    rw [hc₁_deriv, hg0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hgδ hδ_pos
  have hc2_pos : 0 < 1 / (y + c₂) - Real.log (1 + q / y) / q := by
    rw [hc₂_deriv, hgq, zero_sub]
    exact div_pos (neg_pos.mpr hgδ) (sub_pos.mpr hδ_lt)
  have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hinv : 1 / (y + c₂) < 1 / (y + c₁) := by
    apply one_div_lt_one_div_of_lt
    · have : 0 < c₁ := hc₁.1; linarith
    · linarith
  linarith

/-! ### Section 5B: Quantitative Kruskal–Katona (`kruskal_katona_quant`, Theorem A) -/

section PolyHelpers

@[inline] def pAdd (p q : IntPoly4) : IntPoly4 := IntPoly4.add p q
@[inline] def pSub (p q : IntPoly4) : IntPoly4 := IntPoly4.sub p q
@[inline] def pMul (p q : IntPoly4) : IntPoly4 := IntPoly4.mul p q
@[inline] def pScale (c : ℤ) (p : IntPoly4) : IntPoly4 := IntPoly4.mulTerm (0, 0, 0, 0) c p

@[simp] lemma eval_pAdd (x₀ x₁ x₂ x₃ : ℝ) (p q : IntPoly4) :
    (pAdd p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ + q.eval x₀ x₁ x₂ x₃ :=
  IntPoly4.eval_add x₀ x₁ x₂ x₃ p q

@[simp] lemma eval_pSub (x₀ x₁ x₂ x₃ : ℝ) (p q : IntPoly4) :
    (pSub p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ - q.eval x₀ x₁ x₂ x₃ :=
  IntPoly4.eval_sub x₀ x₁ x₂ x₃ p q

@[simp] lemma eval_pMul (x₀ x₁ x₂ x₃ : ℝ) (p q : IntPoly4) :
    (pMul p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ * q.eval x₀ x₁ x₂ x₃ :=
  IntPoly4.eval_mul x₀ x₁ x₂ x₃ p q

@[simp] lemma eval_pScale (x₀ x₁ x₂ x₃ : ℝ) (c : ℤ) (p : IntPoly4) :
    (pScale c p).eval x₀ x₁ x₂ x₃ = (c : ℝ) * p.eval x₀ x₁ x₂ x₃ := by
  rw [pScale, IntPoly4.eval_mulTerm]
  simp [monomEval]

def p1Sub (p q : Poly1) : Poly1 := Poly1.addPad p (q.map (-·))
def p1Scale (c : ℤ) (p : Poly1) : Poly1 := if c = 0 then [] else p.map (c * ·)
def p1Const (c : ℤ) : Poly1 := if c = 0 then [] else [c]
def p1Var : Poly1 := [0, 1]

@[simp] lemma eval_p1Add (x : ℝ) (p q : Poly1) :
    Poly1.eval x (Poly1.addPad p q) = Poly1.eval x p + Poly1.eval x q :=
  Poly1.eval_addPad x p q

@[simp] lemma eval_p1Mul (x : ℝ) (p q : Poly1) :
    Poly1.eval x (Poly1.mul p q) = Poly1.eval x p * Poly1.eval x q :=
  Poly1.eval_mul x p q

@[simp] lemma eval_p1Sub (x : ℝ) (p q : Poly1) :
    Poly1.eval x (p1Sub p q) = Poly1.eval x p - Poly1.eval x q := by
  rw [p1Sub, Poly1.eval_addPad]
  have hneg : Poly1.eval x (q.map (-·)) = -Poly1.eval x q := by
    induction q with
    | nil => simp [Poly1.eval]
    | cons a q ih =>
      simp only [List.map_cons, Poly1.eval, Int.cast_neg, ih]
      ring
  linarith

@[simp] lemma eval_p1Scale (x : ℝ) (c : ℤ) (p : Poly1) :
    Poly1.eval x (p1Scale c p) = (c : ℝ) * Poly1.eval x p := by
  unfold p1Scale
  split_ifs with hc
  · simp [hc, Poly1.eval]
  · exact Poly1.eval_map_mul x c p

@[simp] lemma eval_p1Const (x : ℝ) (c : ℤ) :
    Poly1.eval x (p1Const c) = (c : ℝ) := by
  unfold p1Const
  split_ifs with hc
  · simp [hc, Poly1.eval]
  · simp [Poly1.eval]

@[simp] lemma eval_p1Var (x : ℝ) : Poly1.eval x p1Var = x := by
  simp [p1Var, Poly1.eval]

end PolyHelpers

lemma continuous_genBinom (r : ℕ) : Continuous (genBinom r) := by
  unfold genBinom
  fun_prop

lemma genBinom_self (r : ℕ) : genBinom r (r : ℝ) = 1 := by
  rw [genBinom_nat_cast, Nat.choose_self, Nat.cast_one]

lemma genBinom_ivt {r a m' : ℕ} (_hr : 1 ≤ r) (ha : r ≤ a) (hm1 : 1 ≤ m')
    (hm2 : m' < a.choose r) :
    ∃ y : ℝ, (r : ℝ) ≤ y ∧ y < (a : ℝ) ∧ genBinom r y = (m' : ℝ) := by
  have hle : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h1 : genBinom r (r : ℝ) ≤ (m' : ℝ) := by
    rw [genBinom_self]
    exact_mod_cast hm1
  have h2 : (m' : ℝ) ≤ genBinom r (a : ℝ) := by
    rw [genBinom_nat_cast]
    exact_mod_cast hm2.le
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hle (continuous_genBinom r).continuousOn ⟨h1, h2⟩
  refine ⟨y, hy_mem.1, ?_, hy_eq⟩
  rcases eq_or_lt_of_le hy_mem.2 with rfl | hlt
  · exfalso
    rw [genBinom_nat_cast] at hy_eq
    have : m' = a.choose r := by exact_mod_cast hy_eq.symm
    omega
  · exact hlt

/-! #### Base Cases `r = 2` and `r = 3` -/

lemma kkShadow_two_sq {m : ℕ} (hm : 1 ≤ m) :
    (kkShadow 2 m : ℝ) ^ 2 - 3 * (kkShadow 2 m : ℝ) + 4 ≤ 2 * (m : ℝ) := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hspec := kkMaxA_spec (r := 2) (m := m₀ + 1) (by omega) (by omega)
  set a := kkMaxA 2 (m₀ + 1)
  rcases hspec with ⟨ha_ge, ha_le, _⟩
  have hsh : kkShadow 2 (m₀ + 1) = a.choose 1 + kkShadow 1 (m₀ + 1 - a.choose 2) := by
    simp [kkShadow, a]
  rw [hsh, Nat.choose_one_right]
  have hch2 : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
  have hch2r : 2 * (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
    have h1 : (2 * a.choose 2 : ℝ) = (a * (a - 1) : ℕ) := by exact_mod_cast hch2
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h1
    linarith
  by_cases hrem : m₀ + 1 - a.choose 2 = 0
  · rw [hrem, kkShadow_zero_right, add_zero]
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
    have hle : (a.choose 2 : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast ha_le
    nlinarith
  · have hrem_pos : 1 ≤ m₀ + 1 - a.choose 2 := Nat.pos_of_ne_zero hrem
    rw [kkShadow_one _ hrem_pos]
    have hm_ge : (a.choose 2 : ℝ) + 1 ≤ (m₀ : ℝ) + 1 := by
      exact_mod_cast (by omega : a.choose 2 + 1 ≤ m₀ + 1)
    push_cast
    nlinarith

lemma kruskal_katona_quant_two {x : ℝ} (hx : (2 : ℝ) ≤ x) {m : ℕ}
    (hm : (m : ℝ) ≤ genBinom 2 x) : (kkShadow 2 m : ℝ) ≤ gFn 2 x := by
  have hx1 : 0 < x - 1 := by linarith
  have hg2 : gFn 2 x = x ^ 2 / (x - 1) := by
    unfold gFn kkK
    simp only [Nat.reduceSub, genBinom_one]
    have hsub : x - ((2 : ℕ) : ℝ) + 1 = x - 1 := by push_cast; ring
    rw [hsub]
    field_simp
    ring
  rw [hg2, le_div_iff₀ hx1]
  by_cases hm0 : m = 0
  · subst hm0
    simp [kkShadow_zero_right]
    positivity
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hsq := kkShadow_two_sq hm1
    have hgb : genBinom 2 x = x * (x - 1) / 2 := by
      simp only [genBinom, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
        one_mul, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.factorial]
      norm_num
    rw [hgb] at hm
    set s : ℝ := (kkShadow 2 m : ℝ)
    have hs_ge : 2 ≤ s := by
      obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hspec := kkMaxA_spec (r := 2) (m := m₀ + 1) (by omega) (by omega)
      have hsh : kkShadow 2 (m₀ + 1) = (kkMaxA 2 (m₀ + 1)).choose 1 +
          kkShadow 1 (m₀ + 1 - (kkMaxA 2 (m₀ + 1)).choose 2) := by
        simp [kkShadow]
      have : 2 ≤ kkShadow 2 (m₀ + 1) := by
        rw [hsh, Nat.choose_one_right]
        omega
      dsimp [s]
      exact_mod_cast this
    have hquad : (2 * s - 3) ^ 2 < (2 * x - 1) ^ 2 := by nlinarith
    have h2s : 2 * s - 3 < 2 * x - 1 := by nlinarith
    have hs_lt : s < x + 1 := by linarith
    nlinarith

/-! ##### `r = 3` via `kkShadow_two_sq` and 5-slice polynomial check -/

private def r3_D_half (scaleDth : ℤ) (thEx : IntPoly4) : IntPoly4 :=
  let u := pAdd pV0 (pConst 1)
  let pq := pAdd pV2 pV3
  let uS_P := pAdd (pScale scaleDth (pMul u pq)) thEx
  let t1 := pAdd (pScale scaleDth (pMul (pAdd u (pConst 2)) pq)) thEx
  let t2 := pAdd (pScale scaleDth (pMul (pAdd u (pConst 1)) pq)) thEx
  let t3 := pAdd (pScale scaleDth (pMul (pAdd (pScale 50 u) (pConst 31)) pq)) (pScale 50 thEx)
  let c_sub := pAdd (pMul (pAdd u (pConst 2)) (pAdd u (pConst 1))) (pConst 3)
  let pq2 := pMul pq pq
  let pq3 := pMul pq2 pq
  let pq4 := pMul pq2 pq2
  let N := pSub (pMul (pMul t1 t2) t3)
    (pScale (50 * scaleDth * scaleDth) (pMul (pMul c_sub uS_P) pq2))
  let six_mp := pSub (pMul (pMul t1 t2) uS_P)
    (pScale (scaleDth ^ 3) (pMul (pMul (pMul (pAdd u (pConst 2)) (pAdd u (pConst 1))) u) pq3))
  let uS_P2 := pMul uS_P uS_P
  pSub (pScale 3 (pMul N N))
    (pSub (pScale (4 * 2500 * scaleDth) (pMul (pMul six_mp uS_P2) pq))
          (pScale (21 * 2500 * scaleDth ^ 4) (pMul uS_P2 pq4)))

private def r3_N_raw : IntPoly4 :=
  let u := pAdd pV0 (pConst 1)
  let pq := pAdd pV2 pV3
  let uS_P := pAdd (pMul u pq) pV2
  let t1 := pAdd (pMul (pAdd u (pConst 2)) pq) pV2
  let t2 := pAdd (pMul (pAdd u (pConst 1)) pq) pV2
  let t3 := pAdd (pMul (pAdd (pScale 50 u) (pConst 31)) pq) (pScale 50 pV2)
  let c_sub := pAdd (pMul (pAdd u (pConst 2)) (pAdd u (pConst 1))) (pConst 3)
  pSub (pMul (pMul t1 t2) t3) (pScale 50 (pMul (pMul c_sub uS_P) (pMul pq pq)))

private lemma r3_N_raw_nonneg_bool : r3_N_raw.allNonneg = true := by decide

private def poly4SliceU (j : ℕ) (p : IntPoly4) : IntPoly4 :=
  (p.filter (fun t => Nat.beq t.1.1 j)).map (fun t => ((0, t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2))

private lemma eval_eq_sum_slicesU (u x₁ x₂ x₃ : ℝ) (p : IntPoly4)
    (hdeg : p.all (fun t => Nat.ble t.1.1 4) = true) :
    p.eval u x₁ x₂ x₃ =
      ∑ j ∈ Finset.range 5, u ^ j * (poly4SliceU j p).eval u x₁ x₂ x₃ := by
  induction p with
  | nil => simp [IntPoly4.eval_nil, poly4SliceU]
  | cons t p ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdeg
    have hlt : t.1.1 < 5 := by
      have : t.1.1 ≤ 4 := Nat.le_of_ble_eq_true hdeg.1
      omega
    rw [IntPoly4.eval_cons, ih hdeg.2]
    have hsl : ∀ j, poly4SliceU j (t :: p) =
        if Nat.beq t.1.1 j then ((0, t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2) :: poly4SliceU j p
        else poly4SliceU j p := by
      intro j
      unfold poly4SliceU
      rw [List.filter_cons]
      by_cases hbeq : Nat.beq t.1.1 j = true
      · simp [hbeq]
      · simp [hbeq]
    have hev : ∀ j, u ^ j * (poly4SliceU j (t :: p)).eval u x₁ x₂ x₃ =
        u ^ j * (poly4SliceU j p).eval u x₁ x₂ x₃ +
          (if j = t.1.1 then (t.2 : ℝ) * monomEval u x₁ x₂ x₃ t.1 else 0) := by
      intro j
      rw [hsl j]
      by_cases hj : j = t.1.1
      · subst hj
        simp only [Nat.beq_refl, ite_true, IntPoly4.eval_cons, monomEval, pow_zero, one_mul]
        ring
      · have hne : Nat.beq t.1.1 j = false := beq_false_of_ne (Ne.symm hj)
        simp [hne, hj]
    simp_rw [hev, Finset.sum_add_distrib]
    simp [hlt]
    ring

private def pqPow (k : ℕ) : IntPoly4 :=
  match k with
  | 0 => pConst 1
  | k + 1 => pMul (pAdd pV2 pV3) (pqPow k)

@[simp] private lemma eval_pqPow (x₀ x₁ x₂ x₃ : ℝ) (k : ℕ) :
    (pqPow k).eval x₀ x₁ x₂ x₃ = (x₂ + x₃) ^ k := by
  induction k with
  | zero => simp [pqPow]
  | succ k ih => simp [pqPow, ih, pow_succ']

private def r3_D_q1 := r3_D_half 4 pV3
private def r3_D_q2 := r3_D_half 4 (pAdd pV2 (pScale 2 pV3))
private def r3_D_q3 := r3_D_half 2 (pAdd pV2 (pScale 2 pV3))

private lemma r3_D_q1_deg : r3_D_q1.all (fun t => Nat.ble t.1.1 4) = true := by decide
private lemma r3_D_q2_deg : r3_D_q2.all (fun t => Nat.ble t.1.1 4) = true := by decide
private lemma r3_D_q3_deg : r3_D_q3.all (fun t => Nat.ble t.1.1 4) = true := by decide

private lemma r3_q1_s4 : (pMul (pSub (pScale 10 (poly4SliceU 4 r3_D_q1)) (pScale (7 * 2500 * 4096) (pqPow 6))) (pqPow 3)).allNonneg = true := by decide
private lemma r3_q1_s3 : (pMul (pAdd (pScale 10 (poly4SliceU 3 r3_D_q1)) (pScale (46 * 2500 * 4096) (pqPow 6))) (pqPow 2)).allNonneg = true := by decide
private lemma r3_q1_s2 : (pSub (poly4SliceU 2 r3_D_q1) (pScale (4 * 2500 * 4096) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q1_s1 : (pSub (poly4SliceU 1 r3_D_q1) (pScale (12 * 2500 * 4096) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q1_s0 : (pSub (poly4SliceU 0 r3_D_q1) (pScale (5 * 2500 * 4096) (pqPow 6))).allNonneg = true := by decide

private lemma r3_q2_s4 : (pSub (pScale 10 (poly4SliceU 4 r3_D_q2)) (pScale (7 * 2500 * 4096) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q2_s3 : (pAdd (pScale 10 (poly4SliceU 3 r3_D_q2)) (pScale (46 * 2500 * 4096) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q2_s2 : (pMul (pSub (poly4SliceU 2 r3_D_q2) (pScale (4 * 2500 * 4096) (pqPow 6))) (pqPow 1)).allNonneg = true := by decide
private lemma r3_q2_s1 : (pSub (poly4SliceU 1 r3_D_q2) (pScale (12 * 2500 * 4096) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q2_s0 : (pSub (poly4SliceU 0 r3_D_q2) (pScale (5 * 2500 * 4096) (pqPow 6))).allNonneg = true := by decide

private lemma r3_q3_s4 : (pSub (pScale 10 (poly4SliceU 4 r3_D_q3)) (pScale (7 * 2500 * 64) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q3_s3 : (pAdd (pScale 10 (poly4SliceU 3 r3_D_q3)) (pScale (46 * 2500 * 64) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q3_s2 : (pSub (poly4SliceU 2 r3_D_q3) (pScale (4 * 2500 * 64) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q3_s1 : (pSub (poly4SliceU 1 r3_D_q3) (pScale (12 * 2500 * 64) (pqPow 6))).allNonneg = true := by decide
private lemma r3_q3_s0 : (pSub (poly4SliceU 0 r3_D_q3) (pScale (5 * 2500 * 64) (pqPow 6))).allNonneg = true := by decide

private lemma r3_D_half_eval (scaleDth : ℤ) (hs : (scaleDth : ℝ) ≠ 0) (thEx : IntPoly4)
    (U p q : ℝ) (hpq : 0 < p + q) :
    let u : ℝ := U + 1
    let θ : ℝ := thEx.eval U 0 p q / ((scaleDth : ℝ) * (p + q))
    let m'_ub : ℝ := ((u + 2 + θ) * (u + 1 + θ) * (u + θ) - (u + 2) * (u + 1) * u) / 6
    let N_val : ℝ := (u + 2 + θ) * (u + 1 + θ) * (u + θ + 62 / 100) - ((u + 2) * (u + 1) + 3) * (u + θ)
    (r3_D_half scaleDth thEx).eval U 0 p q =
      2500 * ((scaleDth : ℝ) * (p + q)) ^ 6 * (3 * N_val ^ 2 - 4 * (6 * m'_ub) * (u + θ) ^ 2 + 21 * (u + θ) ^ 2) := by
  intro u θ m'_ub N_val
  have hpq0 : p + q ≠ 0 := ne_of_gt hpq
  have hth_mul : thEx.eval U 0 p q = (scaleDth : ℝ) * (p + q) * θ := by
    dsimp [θ]; field_simp
  set sR : ℝ := (scaleDth : ℝ)
  set pq_v : ℝ := p + q
  have he_u : (pAdd pV0 (pConst 1)).eval U 0 p q = u := by simp [u]
  have he_pq : (pAdd pV2 pV3).eval U 0 p q = pq_v := by simp [pq_v]
  have he_uSP : (pAdd (pScale scaleDth (pMul (pAdd pV0 (pConst 1)) (pAdd pV2 pV3))) thEx).eval U 0 p q =
      sR * pq_v * (u + θ) := by
    simp only [eval_pAdd, eval_pScale, eval_pMul, he_u, he_pq, hth_mul]; ring
  have he_t1 : (pAdd (pScale scaleDth (pMul (pAdd (pAdd pV0 (pConst 1)) (pConst 2)) (pAdd pV2 pV3))) thEx).eval U 0 p q =
      sR * pq_v * (u + 2 + θ) := by
    simp only [eval_pAdd, eval_pScale, eval_pMul, eval_pConst, he_u, he_pq, hth_mul]; ring
  have he_t2 : (pAdd (pScale scaleDth (pMul (pAdd (pAdd pV0 (pConst 1)) (pConst 1)) (pAdd pV2 pV3))) thEx).eval U 0 p q =
      sR * pq_v * (u + 1 + θ) := by
    simp only [eval_pAdd, eval_pScale, eval_pMul, eval_pConst, he_u, he_pq, hth_mul]; ring
  have he_t3 : (pAdd (pScale scaleDth (pMul (pAdd (pScale 50 (pAdd pV0 (pConst 1))) (pConst 31)) (pAdd pV2 pV3))) (pScale 50 thEx)).eval U 0 p q =
      50 * sR * pq_v * (u + θ + 62 / 100) := by
    simp only [eval_pAdd, eval_pScale, eval_pMul, eval_pConst, he_u, he_pq, hth_mul, Int.cast_ofNat]; ring
  have he_csub : (pAdd (pMul (pAdd (pAdd pV0 (pConst 1)) (pConst 2)) (pAdd (pAdd pV0 (pConst 1)) (pConst 1))) (pConst 3)).eval U 0 p q =
      (u + 2) * (u + 1) + 3 := by
    simp only [eval_pAdd, eval_pMul, eval_pConst, he_u, Int.cast_ofNat]; ring
  set u_p := pAdd pV0 (pConst 1)
  set pq_p := pAdd pV2 pV3
  set uSP_p := pAdd (pScale scaleDth (pMul u_p pq_p)) thEx
  set t1_p := pAdd (pScale scaleDth (pMul (pAdd u_p (pConst 2)) pq_p)) thEx
  set t2_p := pAdd (pScale scaleDth (pMul (pAdd u_p (pConst 1)) pq_p)) thEx
  set t3_p := pAdd (pScale scaleDth (pMul (pAdd (pScale 50 u_p) (pConst 31)) pq_p)) (pScale 50 thEx)
  set csub_p := pAdd (pMul (pAdd u_p (pConst 2)) (pAdd u_p (pConst 1))) (pConst 3)
  set pq2_p := pMul pq_p pq_p
  set pq3_p := pMul pq2_p pq_p
  set pq4_p := pMul pq2_p pq2_p
  set N_p := pSub (pMul (pMul t1_p t2_p) t3_p) (pScale (50 * scaleDth * scaleDth) (pMul (pMul csub_p uSP_p) pq2_p))
  set six_p := pSub (pMul (pMul t1_p t2_p) uSP_p)
    (pScale (scaleDth ^ 3) (pMul (pMul (pMul (pAdd u_p (pConst 2)) (pAdd u_p (pConst 1))) u_p) pq3_p))
  set uSP2_p := pMul uSP_p uSP_p
  have he_pq2 : pq2_p.eval U 0 p q = pq_v ^ 2 := by simp only [pq2_p, eval_pMul, he_pq]; ring
  have he_pq3 : pq3_p.eval U 0 p q = pq_v ^ 3 := by simp only [pq3_p, eval_pMul, he_pq2, he_pq]; ring
  have he_pq4 : pq4_p.eval U 0 p q = pq_v ^ 4 := by simp only [pq4_p, eval_pMul, he_pq2]; ring
  have he_N : N_p.eval U 0 p q = 50 * (sR * pq_v) ^ 3 * N_val := by
    simp only [N_p, eval_pSub, eval_pScale, eval_pMul, Int.cast_mul, Int.cast_ofNat,
      he_t1, he_t2, he_t3, he_csub, he_uSP, he_pq2]
    dsimp [N_val, sR]; ring
  have he_six : six_p.eval U 0 p q = (sR * pq_v) ^ 3 * (6 * m'_ub) := by
    have he_u2 : (pAdd u_p (pConst 2)).eval U 0 p q = u + 2 := by simp [u_p, he_u]
    have he_u1 : (pAdd u_p (pConst 1)).eval U 0 p q = u + 1 := by simp [u_p, he_u]
    simp only [six_p, eval_pSub, eval_pScale, eval_pMul, Int.cast_pow, he_t1, he_t2, he_uSP,
      he_u2, he_u1, he_u, he_pq3]
    dsimp [m'_ub, sR]; ring
  have he_uSP2 : uSP2_p.eval U 0 p q = (sR * pq_v) ^ 2 * (u + θ) ^ 2 := by
    simp only [uSP2_p, eval_pMul, he_uSP]; ring
  change (pSub (pScale 3 (pMul N_p N_p))
    (pSub (pScale (4 * 2500 * scaleDth) (pMul (pMul six_p uSP2_p) pq_p))
          (pScale (21 * 2500 * scaleDth ^ 4) (pMul uSP2_p pq4_p)))).eval U 0 p q = _
  simp only [eval_pSub, eval_pScale, eval_pMul, Int.cast_ofNat, Int.cast_mul, Int.cast_pow,
    he_N, he_six, he_uSP2, he_pq, he_pq4]
  dsimp [sR]; ring

private lemma r3_D_poly_nonneg {U p q : ℝ} (hU : 0 ≤ U) (_hp : 0 ≤ p) (_hq : 0 ≤ q) (hpq : 0 < p + q)
    (scaleDth : ℤ) (D : IntPoly4)
    (hdeg : D.all (fun t => Nat.ble t.1.1 4) = true)
    (hs4 : ∃ k, 0 ≤ (pMul (pSub (pScale 10 (poly4SliceU 4 D))
      (pScale (7 * 2500 * scaleDth ^ 6) (pqPow 6))) (pqPow k)).eval U 0 p q)
    (hs3 : ∃ k, 0 ≤ (pMul (pAdd (pScale 10 (poly4SliceU 3 D))
      (pScale (46 * 2500 * scaleDth ^ 6) (pqPow 6))) (pqPow k)).eval U 0 p q)
    (hs2 : ∃ k, 0 ≤ (pMul (pSub (poly4SliceU 2 D)
      (pScale (4 * 2500 * scaleDth ^ 6) (pqPow 6))) (pqPow k)).eval U 0 p q)
    (hs1 : 0 ≤ (pSub (poly4SliceU 1 D) (pScale (12 * 2500 * scaleDth ^ 6) (pqPow 6))).eval U 0 p q)
    (hs0 : 0 ≤ (pSub (poly4SliceU 0 D) (pScale (5 * 2500 * scaleDth ^ 6) (pqPow 6))).eval U 0 p q) :
    0 ≤ D.eval U 0 p q := by
  have hpq_pos : ∀ k, 0 < (p + q) ^ k := fun k => pow_pos hpq k
  have hc4 : (7 : ℝ) / 10 * 2500 * ((scaleDth : ℝ) * (p + q)) ^ 6 ≤
      (poly4SliceU 4 D).eval U 0 p q := by
    obtain ⟨k, hk⟩ := hs4
    simp only [eval_pMul, eval_pSub, eval_pScale, eval_pqPow] at hk
    push_cast at hk
    have h1 := nonneg_of_mul_nonneg_left hk (hpq_pos k)
    linarith
  have hc3 : -((46 : ℝ) / 10) * 2500 * ((scaleDth : ℝ) * (p + q)) ^ 6 ≤
      (poly4SliceU 3 D).eval U 0 p q := by
    obtain ⟨k, hk⟩ := hs3
    simp only [eval_pMul, eval_pAdd, eval_pScale, eval_pqPow] at hk
    push_cast at hk
    have h1 := nonneg_of_mul_nonneg_left hk (hpq_pos k)
    linarith
  have hc2 : 4 * 2500 * ((scaleDth : ℝ) * (p + q)) ^ 6 ≤
      (poly4SliceU 2 D).eval U 0 p q := by
    obtain ⟨k, hk⟩ := hs2
    simp only [eval_pMul, eval_pSub, eval_pScale, eval_pqPow] at hk
    push_cast at hk
    have h1 := nonneg_of_mul_nonneg_left hk (hpq_pos k)
    linarith
  have hc1 : 12 * 2500 * ((scaleDth : ℝ) * (p + q)) ^ 6 ≤ (poly4SliceU 1 D).eval U 0 p q := by
    simp only [eval_pSub, eval_pScale, eval_pqPow] at hs1
    push_cast at hs1; linarith
  have hc0 : 5 * 2500 * ((scaleDth : ℝ) * (p + q)) ^ 6 ≤ (poly4SliceU 0 D).eval U 0 p q := by
    simp only [eval_pSub, eval_pScale, eval_pqPow] at hs0
    push_cast at hs0; linarith
  rw [eval_eq_sum_slicesU U 0 p q _ hdeg]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  set S6 : ℝ := 2500 * ((scaleDth : ℝ) * (p + q)) ^ 6
  have hS6 : 0 ≤ S6 := by positivity
  have hU4 : 0 ≤ U ^ 4 := pow_nonneg hU 4
  have hU3 : 0 ≤ U ^ 3 := pow_nonneg hU 3
  have hU2 : 0 ≤ U ^ 2 := pow_nonneg hU 2
  have hU1 : 0 ≤ U ^ 1 := pow_nonneg hU 1
  have h4' := mul_le_mul_of_nonneg_left hc4 hU4
  have h3' := mul_le_mul_of_nonneg_left hc3 hU3
  have h2' := mul_le_mul_of_nonneg_left hc2 hU2
  have h1' := mul_le_mul_of_nonneg_left hc1 hU1
  have h0' : 5 * S6 ≤ U ^ 0 * (poly4SliceU 0 D).eval U 0 p q := by
    simp only [pow_zero, one_mul]; dsimp [S6]; linarith [hc0]
  have hid : U ^ 4 * (7 / 10 * S6) + U ^ 3 * (-(46 / 10) * S6) + U ^ 2 * (4 * S6) +
      U ^ 1 * (12 * S6) + 5 * S6 =
      S6 * (((7 * U ^ 2 - 23 * U - 18) ^ 2 + 3 * U ^ 2 + 12 * U + 26) / 70) := by
    ring
  have hnn : 0 ≤ S6 * (((7 * U ^ 2 - 23 * U - 18) ^ 2 + 3 * U ^ 2 + 12 * U + 26) / 70) := by
    positivity
  linarith

lemma kruskal_katona_quant_three {x : ℝ} (hx : (3 : ℝ) ≤ x) {m : ℕ}
    (hm : (m : ℝ) ≤ genBinom 3 x) : (kkShadow 3 m : ℝ) ≤ gFn 3 x := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [kkShadow_zero_right, Nat.cast_zero]
    unfold gFn
    have hK := kkK_nonneg 3
    have hgb := genBinom_nonneg_of_ge (r := 2) (x := x) (by push_cast; linarith)
    have hx2 : 0 < x - (3 : ℝ) + 1 := by linarith
    have : 0 ≤ 1 + kkK 3 / (x - (3 : ℝ) + 1) := by positivity
    exact mul_nonneg hgb this
  · obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hspec := kkMaxA_spec (r := 3) (m := m₀ + 1) (by omega) (by omega)
    set a := kkMaxA 3 (m₀ + 1)
    rcases hspec with ⟨ha_ge, ha_le, ha_lt⟩
    have ha_le_x : (a : ℝ) ≤ x := by
      by_contra hlt
      push Not at hlt
      have : genBinom 3 x < genBinom 3 (a : ℝ) :=
        genBinom_strictMono (by omega) (by push_cast; linarith) hlt
      rw [genBinom_nat_cast] at this
      have : (a.choose 3 : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast ha_le
      linarith
    -- WLOG x ≤ a + 1 by gFn_mono
    suffices hred : ∀ x' : ℝ, (a : ℝ) ≤ x' → x' ≤ (a : ℝ) + 1 →
        ((m₀ + 1 : ℕ) : ℝ) ≤ genBinom 3 x' → (kkShadow 3 (m₀ + 1) : ℝ) ≤ gFn 3 x' by
      rcases le_or_gt x ((a : ℝ) + 1) with hle1 | hgt1
      · exact hred x ha_le_x hle1 hm
      · have hm_lt' : ((m₀ + 1 : ℕ) : ℝ) ≤ genBinom 3 ((a : ℝ) + 1) := by
          rw [← Nat.cast_add_one, genBinom_nat_cast]
          exact_mod_cast ha_lt.le
        have h3 : ((3 : ℕ) : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ a + 1)
        exact le_trans (hred ((a : ℝ) + 1) (by linarith) le_rfl hm_lt')
          (gFn_mono (by omega) h3 hgt1.le)
    intro x' hx_ge hx_le hm'
    have hsh : kkShadow 3 (m₀ + 1) = a.choose 2 + kkShadow 2 (m₀ + 1 - a.choose 3) := by
      simp [kkShadow, a]
    by_cases hrem : m₀ + 1 - a.choose 3 = 0
    · rw [hsh, hrem, kkShadow_zero_right, add_zero, ← genBinom_nat_cast]
      have ha2' : ((2 : ℕ) : ℝ) - 1 ≤ (a : ℝ) := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
        push_cast; linarith
      have hgb_mono : genBinom 2 (a : ℝ) ≤ genBinom 2 x' :=
        genBinom_mono ha2' hx_ge
      have hg_ge : genBinom 2 x' ≤ gFn 3 x' := by
        unfold gFn
        have hK := kkK_nonneg 3
        have hgb_nn := genBinom_nonneg_of_ge (r := 2) (x := x') (le_trans ha2' hx_ge)
        have hx2 : 0 < x' - (3 : ℝ) + 1 := by
          have : (3 : ℝ) ≤ a := by exact_mod_cast ha_ge
          linarith
        exact le_mul_of_one_le_right hgb_nn (by linarith [div_nonneg hK hx2.le])
      exact le_trans hgb_mono hg_ge
    · have hrem_pos : 1 ≤ m₀ + 1 - a.choose 3 := Nat.pos_of_ne_zero hrem
      set m' : ℕ := m₀ + 1 - a.choose 3
      set u : ℝ := (a : ℝ) - 2
      set U : ℝ := u - 1
      set θ : ℝ := x' - (a : ℝ)
      have hU : 0 ≤ U := by
        have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
        dsimp [U, u]; linarith
      have hu_ge1 : 1 ≤ u := by dsimp [U] at hU; linarith
      have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
      have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
      have huth : 0 < u + θ := by linarith
      have hx'_eq : x' = u + 2 + θ := by dsimp [u, θ]; ring
      have ha_eq : (a : ℝ) = u + 2 := by dsimp [u]; ring
      have hgb3 : genBinom 3 x' = (u + 2 + θ) * (u + 1 + θ) * (u + θ) / 6 := by
        rw [hx'_eq]
        unfold genBinom
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.range_zero,
          Finset.prod_empty, one_mul]
        have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        rw [hf3]; push_cast; ring
      have hch3 : (a.choose 3 : ℝ) = (u + 2) * (u + 1) * u / 6 := by
        rw [← genBinom_nat_cast, ha_eq]
        unfold genBinom
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.range_zero,
          Finset.prod_empty, one_mul]
        have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        rw [hf3]; push_cast; ring
      have hch2 : (a.choose 2 : ℝ) = (u + 2) * (u + 1) / 2 := by
        rw [← genBinom_nat_cast, ha_eq]
        unfold genBinom
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.range_zero,
          Finset.prod_empty, one_mul]
        have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        rw [hf2]; push_cast; ring
      have hm'_ub : (m' : ℝ) ≤ ((u + 2 + θ) * (u + 1 + θ) * (u + θ) - (u + 2) * (u + 1) * u) / 6 := by
        have hsub : (m' : ℝ) = ((m₀ + 1 : ℕ) : ℝ) - (a.choose 3 : ℝ) := by
          have hadd : m' + a.choose 3 = m₀ + 1 := Nat.sub_add_cancel ha_le
          have hadd_r : (m' : ℝ) + (a.choose 3 : ℝ) = ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hadd
          linarith
        linarith
      have hg3 : gFn 3 x' = (u + 2 + θ) * (u + 1 + θ) * (u + θ + 62 / 100) / (2 * (u + θ)) := by
        unfold gFn kkK
        rw [hx'_eq]
        have hgb2 : genBinom 2 (u + 2 + θ) = (u + 2 + θ) * (u + 1 + θ) / 2 := by
          unfold genBinom
          rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.range_zero,
            Finset.prod_empty, one_mul]
          have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
          rw [hf2]; push_cast; ring
        rw [hgb2]
        have huθ : u + 2 + θ - ((3 : ℕ) : ℝ) + 1 = u + θ := by norm_num; ring
        rw [huθ]
        field_simp
        ring
      set T : ℝ := gFn 3 x' - (a.choose 2 : ℝ)
      set N_val : ℝ := (u + 2 + θ) * (u + 1 + θ) * (u + θ + 62 / 100) - ((u + 2) * (u + 1) + 3) * (u + θ)
      have h2T3 : 2 * T - 3 = N_val / (u + θ) := by
        dsimp [T, N_val]
        rw [hg3, hch2]
        field_simp
        ring
      have hN_nonneg : 0 ≤ N_val := by
        have h0 := IntPoly4.eval_nonneg_of_allNonneg hU le_rfl hθ0 (sub_nonneg.mpr hθ1)
          r3_N_raw r3_N_raw_nonneg_bool
        have hrew : r3_N_raw.eval U 0 θ (1 - θ) = 50 * N_val := by
          simp only [r3_N_raw, eval_pSub, eval_pMul, eval_pAdd, eval_pScale, eval_pConst,
            eval_pV0, eval_pV2, eval_pV3, Int.cast_ofNat]
          have h1 : θ + (1 - θ) = 1 := by ring
          have hu : U + (1 : ℝ) = u := by dsimp [U]; ring
          rw [h1]
          dsimp [N_val]
          rw [← hu]
          ring
        linarith
      have h2T3_nn : 0 ≤ 2 * T - 3 := by
        rw [h2T3]
        exact div_nonneg hN_nonneg huth.le
      have hsq_m' : (2 * (kkShadow 2 m' : ℝ) - 3) ^ 2 ≤ 8 * (m' : ℝ) - 7 := by
        have h2 := kkShadow_two_sq hrem_pos
        linarith
      have hD_nn : 0 ≤ 3 * N_val ^ 2 - 4 * ((u + 2 + θ) * (u + 1 + θ) * (u + θ) - (u + 2) * (u + 1) * u) *
          (u + θ) ^ 2 + 21 * (u + θ) ^ 2 := by
        rcases le_or_gt θ (1 / 4) with hq1 | hq1_gt
        · have hv := r3_D_poly_nonneg hU (sub_nonneg.mpr hq1) hθ0 (by linarith) 4 r3_D_q1 r3_D_q1_deg
            ⟨3, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl (sub_nonneg.mpr hq1) hθ0 _ r3_q1_s4⟩
            ⟨2, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl (sub_nonneg.mpr hq1) hθ0 _ r3_q1_s3⟩
            ⟨0, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl (sub_nonneg.mpr hq1) hθ0 _ r3_q1_s2⟩
            (IntPoly4.eval_nonneg_of_allNonneg hU le_rfl (sub_nonneg.mpr hq1) hθ0 _ r3_q1_s1)
            (IntPoly4.eval_nonneg_of_allNonneg hU le_rfl (sub_nonneg.mpr hq1) hθ0 _ r3_q1_s0)
          rw [show r3_D_q1 = r3_D_half 4 pV3 from rfl,
              r3_D_half_eval 4 (by norm_num) pV3 U (1 / 4 - θ) θ (by linarith)] at hv
          have hth_eq : pV3.eval U 0 (1 / 4 - θ) θ / ((4 : ℝ) * (1 / 4 - θ + θ)) = θ := by
            simp only [eval_pV3]; field_simp; ring
          have hu_eq : U + 1 = u := by dsimp [U]; ring
          change 0 ≤ 2500 * ((4 : ℝ) * (1 / 4 - θ + θ)) ^ 6 * _ at hv
          push_cast at hv
          rw [hth_eq, hu_eq] at hv
          have hpos : 0 < 2500 * ((4 : ℝ) * (1 / 4 - θ + θ)) ^ 6 := by ring_nf; norm_num
          have hres := nonneg_of_mul_nonneg_right hv hpos; dsimp only [N_val]; linarith
        · rcases le_or_gt θ (1 / 2) with hq2 | hq2_gt
          · have h20 : 0 ≤ θ - 1 / 4 := by linarith
            have h21 : 0 ≤ 1 / 2 - θ := by linarith
            have hv := r3_D_poly_nonneg hU h21 h20 (by linarith) 4 r3_D_q2 r3_D_q2_deg
              ⟨0, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h21 h20 _ r3_q2_s4⟩
              ⟨0, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h21 h20 _ r3_q2_s3⟩
              ⟨1, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h21 h20 _ r3_q2_s2⟩
              (IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h21 h20 _ r3_q2_s1)
              (IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h21 h20 _ r3_q2_s0)
            rw [show r3_D_q2 = r3_D_half 4 (pAdd pV2 (pScale 2 pV3)) from rfl,
                r3_D_half_eval 4 (by norm_num) (pAdd pV2 (pScale 2 pV3)) U (1 / 2 - θ) (θ - 1 / 4) (by linarith)] at hv
            have hth_eq : (pAdd pV2 (pScale 2 pV3)).eval U 0 (1 / 2 - θ) (θ - 1 / 4) /
                ((4 : ℝ) * (1 / 2 - θ + (θ - 1 / 4))) = θ := by
              simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; field_simp; ring
            have hu_eq : U + 1 = u := by dsimp [U]; ring
            change 0 ≤ 2500 * ((4 : ℝ) * (1 / 2 - θ + (θ - 1 / 4))) ^ 6 * _ at hv
            push_cast at hv
            rw [hth_eq, hu_eq] at hv
            have hpos : 0 < 2500 * ((4 : ℝ) * (1 / 2 - θ + (θ - 1 / 4))) ^ 6 := by ring_nf; norm_num
            have hres := nonneg_of_mul_nonneg_right hv hpos; dsimp only [N_val]; linarith
          · have h30 : 0 ≤ θ - 1 / 2 := by linarith
            have h31 : 0 ≤ 1 - θ := by linarith
            have hv := r3_D_poly_nonneg hU h31 h30 (by linarith) 2 r3_D_q3 r3_D_q3_deg
              ⟨0, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h31 h30 _ r3_q3_s4⟩
              ⟨0, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h31 h30 _ r3_q3_s3⟩
              ⟨0, IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h31 h30 _ r3_q3_s2⟩
              (IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h31 h30 _ r3_q3_s1)
              (IntPoly4.eval_nonneg_of_allNonneg hU le_rfl h31 h30 _ r3_q3_s0)
            rw [show r3_D_q3 = r3_D_half 2 (pAdd pV2 (pScale 2 pV3)) from rfl,
                r3_D_half_eval 2 (by norm_num) (pAdd pV2 (pScale 2 pV3)) U (1 - θ) (θ - 1 / 2) (by linarith)] at hv
            have hth_eq : (pAdd pV2 (pScale 2 pV3)).eval U 0 (1 - θ) (θ - 1 / 2) /
                ((2 : ℝ) * (1 - θ + (θ - 1 / 2))) = θ := by
              simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; field_simp; ring
            have hu_eq : U + 1 = u := by dsimp [U]; ring
            change 0 ≤ 2500 * ((2 : ℝ) * (1 - θ + (θ - 1 / 2))) ^ 6 * _ at hv
            push_cast at hv
            rw [hth_eq, hu_eq] at hv
            have hpos : 0 < 2500 * ((2 : ℝ) * (1 - θ + (θ - 1 / 2))) ^ 6 := by ring_nf; norm_num
            have hres := nonneg_of_mul_nonneg_right hv hpos; dsimp only [N_val]; linarith
      have hm'_sq : 8 * (m' : ℝ) - 7 ≤ (2 * T - 3) ^ 2 := by
        have hmul : 8 * (m' : ℝ) - 7 ≤ (4 / 3) * ((u + 2 + θ) * (u + 1 + θ) * (u + θ) - (u + 2) * (u + 1) * u) - 7 := by
          linarith
        have hge : (4 / 3) * ((u + 2 + θ) * (u + 1 + θ) * (u + θ) - (u + 2) * (u + 1) * u) - 7 ≤ N_val ^ 2 / (u + θ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos huth)]
          linarith
        rw [h2T3, div_pow]
        exact le_trans hmul hge
      have hsq_cmp : (2 * (kkShadow 2 m' : ℝ) - 3) ^ 2 ≤ (2 * T - 3) ^ 2 := le_trans hsq_m' hm'_sq
      have h2s_le : 2 * (kkShadow 2 m' : ℝ) - 3 ≤ 2 * T - 3 := by
        nlinarith only [hsq_cmp, h2T3_nn]
      rw [hsh, Nat.cast_add]
      linarith

/-! #### `u = 1` Case for `r ≥ 4` -/

lemma kkShadow_u1 {r m' : ℕ} (hr : 1 ≤ r) (hm : m' < r) :
    2 * kkShadow r (1 + m') + m' * (m' + 1) = 2 * ((m' + 1) * r) := by
  induction m' generalizing r with
  | zero =>
    simp only [add_zero, zero_mul]
    have hk : kkShadow r 1 = r := by
      have h1 := kkShadow_choose r r hr le_rfl
      rw [Nat.choose_self] at h1
      rw [h1]
      cases r with
      | zero => omega
      | succ r' => simp
    rw [hk]
    ring
  | succ m' ih =>
    have hr2 : 2 ≤ r := by omega
    have hmax : kkMaxA r (1 + (m' + 1)) = r := by
      apply kkMaxA_unique hr (by omega)
      · rw [Nat.choose_self]; omega
      · rw [← Nat.choose_symm (by omega : r ≤ r + 1)]
        have hsub : r + 1 - r = 1 := by omega
        rw [hsub, Nat.choose_one_right]
        omega
    have hsh : kkShadow r (1 + (m' + 1)) = r.choose (r - 1) + kkShadow (r - 1) (1 + m') := by
      have hm_eq : 1 + (m' + 1) = (m' + 1) + 1 := by ring
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, hr_eq, kkShadow]
      have hmax' : kkMaxA ((r - 1) + 1) (m' + 1 + 1) = r := by
        rw [← hr_eq, ← hm_eq]; exact hmax
      rw [hmax', ← hr_eq, Nat.choose_self]
      have hsub : m' + 1 + 1 - 1 = 1 + m' := by omega
      rw [hsub]
    have hch : r.choose (r - 1) = r := by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r)]
      have hsub : r - (r - 1) = 1 := by omega
      rw [hsub, Nat.choose_one_right]
    have ih' := ih (r := r - 1) (by omega) (by omega)
    rw [hsh, hch]
    have : r = (r - 1) + 1 := by omega
    zify [hr, show 1 ≤ r - 1 by omega] at ih' ⊢
    linear_combination ih'

lemma harmonic_ge_two_four {r : ℕ} (hr : 6 ≤ r) :
    (12 / 5 : ℝ) ≤ ∑ j ∈ Finset.range r, (1 / ((j : ℝ) + 1)) := by
  have hsub : Finset.range 6 ⊆ Finset.range r := Finset.range_mono hr
  have h6 : (12 / 5 : ℝ) ≤ ∑ j ∈ Finset.range 6, (1 / ((j : ℝ) + 1)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  refine le_trans h6 (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  intro j _ _
  positivity

private lemma prod_one_add_u1_lower (r : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    1 + θ * ∑ j ∈ Finset.range r, (1 / ((j : ℝ) + 1)) ≤
      ∏ j ∈ Finset.range r, (1 + θ / ((j : ℝ) + 1)) := by
  have h := prod_one_add_ge_one_add_sum r (fun j => θ / ((j : ℝ) + 1)) (fun j _ => by positivity)
  have hsum : ∑ j ∈ Finset.range r, θ / ((j : ℝ) + 1) =
      θ * ∑ j ∈ Finset.range r, (1 / ((j : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  linarith

private lemma u1_concavity_check {r m' : ℕ} (_hr : 4 ≤ r) (_hm1 : 1 ≤ m') (hm_r : m' ≤ 2 * r)
    {K θ θ_ub : ℝ} (hθ0 : 0 ≤ θ) (hθu : θ ≤ θ_ub)
    (h_end : 0 ≤ (r : ℝ) * ((m' : ℝ) + 1) * (1 + θ_ub + K) -
      (((m' : ℝ) + 1) * (r : ℝ) - (m' : ℝ) * ((m' : ℝ) + 1) / 2) * (1 + θ_ub) ^ 2)
    (h_zero : 0 ≤ (r : ℝ) * ((m' : ℝ) + 1) * (1 + K) -
      (((m' : ℝ) + 1) * (r : ℝ) - (m' : ℝ) * ((m' : ℝ) + 1) / 2)) :
    0 ≤ (r : ℝ) * ((m' : ℝ) + 1) * (1 + θ + K) -
      (((m' : ℝ) + 1) * (r : ℝ) - (m' : ℝ) * ((m' : ℝ) + 1) / 2) * (1 + θ) ^ 2 := by
  have hm_r' : (m' : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hm_r
  rcases eq_or_lt_of_le hθu with rfl | hlt
  · exact h_end
  · have hpos_u : 0 < θ_ub := lt_of_le_of_lt hθ0 hlt
    set t : ℝ := θ / θ_ub
    have ht0 : 0 ≤ t := div_nonneg hθ0 hpos_u.le
    have ht1 : t ≤ 1 := (div_le_one hpos_u).mpr hθu
    have hθ_eq : θ = t * θ_ub := by dsimp [t]; field_simp
    have hcoeff_nn : 0 ≤ ((m' : ℝ) + 1) * (r : ℝ) - (m' : ℝ) * ((m' : ℝ) + 1) / 2 := by
      nlinarith
    have hquad_conc : (1 + θ) ^ 2 ≤ (1 - t) * 1 ^ 2 + t * (1 + θ_ub) ^ 2 := by
      rw [hθ_eq]
      have hdiff : (1 - t) * 1 ^ 2 + t * (1 + θ_ub) ^ 2 - (1 + t * θ_ub) ^ 2 =
          t * (1 - t) * θ_ub ^ 2 := by ring
      have hnn : 0 ≤ t * (1 - t) * θ_ub ^ 2 := by
        have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        positivity
      linarith
    have hlin_comb : (r : ℝ) * ((m' : ℝ) + 1) * (1 + θ + K) =
        (1 - t) * ((r : ℝ) * ((m' : ℝ) + 1) * (1 + K)) +
          t * ((r : ℝ) * ((m' : ℝ) + 1) * (1 + θ_ub + K)) := by
      rw [hθ_eq]; ring
    have hneg1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith [mul_le_mul_of_nonneg_left hquad_conc hcoeff_nn]

private lemma prod_u1_eq (r : ℕ) (θ : ℝ) :
    genBinom r ((r : ℝ) + θ) = ∏ j ∈ Finset.range r, (1 + θ / ((j : ℝ) + 1)) := by
  unfold genBinom
  have hfac : (Nat.factorial r : ℝ) = ∏ j ∈ Finset.range r, ((j : ℝ) + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      push_cast; ring
  have hrew : ∏ j ∈ Finset.range r, ((r : ℝ) + θ - (j : ℝ)) =
      ∏ j ∈ Finset.range r, ((j : ℝ) + 1 + θ) := by
    have h := Finset.prod_range_reflect (fun j => (j : ℝ) + 1 + θ) r
    rw [← h]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : ((r - 1 - j : ℕ) : ℝ) = (r : ℝ) - 1 - (j : ℝ) := by
      have : j ≤ r - 1 := by omega
      rw [Nat.cast_sub this, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hj']; ring
  rw [hrew, hfac, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma prod_u1_two_fac {r : ℕ} (hr : 2 ≤ r) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 + θ * (∑ j ∈ Finset.range r, (1 / ((j : ℝ) + 1))) +
        θ ^ 2 * ((∑ j ∈ Finset.range r, (1 / ((j : ℝ) + 1))) - 1) ≤
      ∏ j ∈ Finset.range r, (1 + θ / ((j : ℝ) + 1)) := by
  cases r with
  | zero => omega
  | succ r =>
    have hr1 : 1 ≤ r := by omega
    have hsplit : ∏ j ∈ Finset.range (r + 1), (1 + θ / ((j : ℝ) + 1)) =
        (1 + θ) * ∏ j ∈ Finset.range r, (1 + θ / (((j : ℝ) + 1) + 1)) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
    have hsum_split : ∑ j ∈ Finset.range (r + 1), (1 / ((j : ℝ) + 1)) =
        1 + ∑ j ∈ Finset.range r, (1 / (((j : ℝ) + 1) + 1)) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
    have hprod_tail := prod_one_add_ge_one_add_sum r (fun j => θ / (((j : ℝ) + 1) + 1))
      (fun j _ => by positivity)
    have hsum_tail : ∑ j ∈ Finset.range r, θ / (((j : ℝ) + 1) + 1) =
        θ * ∑ j ∈ Finset.range r, (1 / (((j : ℝ) + 1) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum_tail] at hprod_tail
    have h1 := mul_le_mul_of_nonneg_left hprod_tail (by linarith : 0 ≤ 1 + θ)
    rw [← hsplit] at h1
    have hsum_tail' : ∑ j ∈ Finset.range r, (1 / (((j : ℝ) + 1) + 1)) =
        (∑ j ∈ Finset.range (r + 1), (1 / ((j : ℝ) + 1))) - 1 := by linarith
    rw [hsum_tail'] at h1
    linarith [h1]

lemma kruskal_katona_u1 {r m' : ℕ} (hr : 4 ≤ r) (hm1 : 1 ≤ m') (hm_lt : m' < r)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hm_ub : (1 + (m' : ℝ)) ≤ genBinom r ((r : ℝ) + θ))
    (hm_le : genBinom r ((r : ℝ) + θ) ≤ 1 + (m' : ℝ)) :
    (kkShadow r (1 + m') : ℝ) ≤ gFn r ((r : ℝ) + θ) := by
  have hsh := kkShadow_u1 (r := r) (m' := m') (by omega) hm_lt
  have hshr : (kkShadow r (1 + m') : ℝ) = ((m' : ℝ) + 1) * (r : ℝ) - (m' : ℝ) * ((m' : ℝ) + 1) / 2 := by
    have h1 : (2 * kkShadow r (1 + m') + m' * (m' + 1) : ℝ) = (2 * ((m' + 1) * r) : ℕ) := by
      exact_mod_cast hsh
    push_cast at h1
    linarith
  have hg : gFn r ((r : ℝ) + θ) = genBinom (r - 1) ((r : ℝ) + θ) * (1 + kkK r / (θ + 1)) := by
    unfold gFn
    have : (r : ℝ) + θ - (r : ℝ) + 1 = θ + 1 := by ring
    rw [this]
  have hgb_rel : genBinom r ((r : ℝ) + θ) = genBinom (r - 1) ((r : ℝ) + θ) * (θ + 1) / (r : ℝ) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    have hgs := genBinom_succ (r - 1) ((r : ℝ) + θ)
    rw [← hr_eq] at hgs
    have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr_eq.symm
    have hcast2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hgs, hcast, hcast2]
    ring
  have hθp1_pos : 0 < θ + 1 := by linarith
  have hr_pos : (0 : ℝ) < r := by positivity
  have hg_lb : (r : ℝ) * (1 + (m' : ℝ)) * (1 + θ + kkK r) / (1 + θ) ^ 2 ≤ gFn r ((r : ℝ) + θ) := by
    have hgb_le : (r : ℝ) * (1 + (m' : ℝ)) / (θ + 1) ≤ genBinom (r - 1) ((r : ℝ) + θ) := by
      rw [div_le_iff₀ hθp1_pos]
      rw [hgb_rel, div_eq_mul_inv, mul_assoc, mul_comm (θ + 1) _, ← mul_assoc] at hm_ub
      have := mul_le_mul_of_nonneg_left hm_ub hr_pos.le
      have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
      linarith [show (r : ℝ) * (genBinom (r - 1) ((r : ℝ) + θ) * (r : ℝ)⁻¹ * (θ + 1)) =
        genBinom (r - 1) ((r : ℝ) + θ) * (θ + 1) by field_simp]
    have hk_nn : 0 ≤ 1 + kkK r / (θ + 1) := by
      have := kkK_nonneg r; positivity
    have h1 := mul_le_mul_of_nonneg_right hgb_le hk_nn
    rw [← hg] at h1
    refine le_trans ?_ h1
    have : (r : ℝ) * (1 + (m' : ℝ)) / (θ + 1) * (1 + kkK r / (θ + 1)) =
        (r : ℝ) * (1 + (m' : ℝ)) * (1 + θ + kkK r) / (1 + θ) ^ 2 := by
      field_simp; ring
    linarith [this]
  refine le_trans ?_ hg_lb
  rw [hshr, le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + θ))]
  -- Goal: ((m' + 1)*r - m'*(m'+1)/2) * (1 + θ)^2 ≤ r * (1 + m') * (1 + θ + kkK r)
  by_cases hr10 : 10 ≤ r
  · have hK2 : kkK r = 2 := by
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r'
      all_goals try omega
      simp [kkK]
    rw [hK2]
    have h1 : (r : ℝ) * (1 + (m' : ℝ)) * (1 + θ + 2) -
        (((m' : ℝ) + 1) * (r : ℝ) - (m' : ℝ) * ((m' : ℝ) + 1) / 2) * (1 + θ) ^ 2 =
        (1 + (m' : ℝ)) * ((r : ℝ) * (1 - θ) * (2 + θ) + (m' : ℝ) * (1 + θ) ^ 2 / 2) := by
      ring
    have h_nn : 0 ≤ (1 + (m' : ℝ)) * ((r : ℝ) * (1 - θ) * (2 + θ) + (m' : ℝ) * (1 + θ) ^ 2 / 2) := by
      have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      positivity
    linarith
  · -- r ∈ {4, 5, 6, 7, 8, 9}
    have hprod_lb := prod_u1_two_fac (r := r) (by omega) hθ0
    rw [prod_u1_eq] at hm_le
    set Hr := ∑ j ∈ Finset.range r, (1 / ((j : ℝ) + 1))
    have hineq : (Hr - 1) * θ ^ 2 + Hr * θ ≤ (m' : ℝ) := by linarith
    have hHr1 : 1 < Hr := by
      have hsub : Finset.range 2 ⊆ Finset.range r := Finset.range_mono (by omega)
      have h2 : (3 / 2 : ℝ) ≤ ∑ j ∈ Finset.range 2, (1 / ((j : ℝ) + 1)) := by
        simp [Finset.sum_range_succ]; norm_num
      have hle : ∑ j ∈ Finset.range 2, (1 / ((j : ℝ) + 1)) ≤ Hr :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
      linarith
    have hθ_ub := th_2f_rat (A₁ := Hr) (A₂ := Hr - 1) (C₀ := (m' : ℝ))
      (by linarith : 0 < Hr) (by linarith : 0 ≤ Hr - 1) (Nat.cast_nonneg m') hθ0 hineq
    have hm_le_8 : m' ≤ 8 := by omega
    dsimp [Hr] at hθ_ub hineq hHr1
    rw [add_comm 1 (m' : ℝ)]
    interval_cases r
    · -- r = 4, Hr = 25/12, kkK 4 = 85/100
      have hHr4 : ∑ j ∈ Finset.range 4, (1 / ((j : ℝ) + 1)) = 25 / 12 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num
      have hK4 : kkK 4 = 85 / 100 := by unfold kkK; norm_num
      rw [hHr4] at hθ_ub; rw [hK4]
      interval_cases m'
      · apply sub_nonneg.mp; apply u1_concavity_check (r := 4) (m' := 1) (by omega) (by omega) (by omega) hθ0 hθ_ub <;> norm_num
      · apply sub_nonneg.mp; apply u1_concavity_check (r := 4) (m' := 2) (by omega) (by omega) (by omega) hθ0 hθ_ub <;> norm_num
      · apply sub_nonneg.mp; apply u1_concavity_check (r := 4) (m' := 3) (by omega) (by omega) (by omega) hθ0 hθ_ub <;> norm_num
    · -- r = 5, Hr = 137/60, kkK 5 = 115/100
      have hHr5 : ∑ j ∈ Finset.range 5, (1 / ((j : ℝ) + 1)) = 137 / 60 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num
      have hK5 : kkK 5 = 115 / 100 := by unfold kkK; norm_num
      rw [hHr5] at hθ_ub; rw [hK5]
      interval_cases m'
      · apply sub_nonneg.mp; apply u1_concavity_check (r := 5) (m' := 1) (by omega) (by omega) (by omega) hθ0 hθ_ub <;> norm_num
      · apply sub_nonneg.mp; apply u1_concavity_check (r := 5) (m' := 2) (by omega) (by omega) (by omega) hθ0 hθ_ub <;> norm_num
      · apply sub_nonneg.mp; apply u1_concavity_check (r := 5) (m' := 3) (by omega) (by omega) (by omega) hθ0 hθ_ub <;> norm_num
      · apply sub_nonneg.mp; apply u1_concavity_check (r := 5) (m' := 4) (by omega) (by omega) (by omega) hθ0 hθ_ub <;> norm_num
    · -- r = 6: Hr ≥ 12/5
      have hHr6 : (12 / 5 : ℝ) ≤ ∑ j ∈ Finset.range 6, (1 / ((j : ℝ) + 1)) :=
        harmonic_ge_two_four (r := 6) (by decide)
      have hθb : θ ≤ (m' : ℝ) * (5 / 12) := by
        have h1 : (∑ j ∈ Finset.range 6, (1 / ((j : ℝ) + 1))) * θ ≤ (m' : ℝ) := by
          nlinarith only [hineq, hHr1, hθ0]
        nlinarith only [hHr6, h1, hθ0]
      have hK6 : kkK 6 = 145 / 100 := by unfold kkK; norm_num
      rw [hK6]
      rcases le_or_gt m' 2 with hm2 | hm3
      · interval_cases m'
        · have h5 : θ ≤ 5 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 6) (m' := 1) (by omega) (by omega) (by omega) hθ0 h5 <;> norm_num
        · have h10 : θ ≤ 10 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 6) (m' := 2) (by omega) (by omega) (by omega) hθ0 h10 <;> norm_num
      · apply sub_nonneg.mp; refine u1_concavity_check (r := 6) (m' := m') (by omega) hm1 (by omega) hθ0 hθ1 ?_ ?_
        · have hm3r : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm3
          push_cast; nlinarith only [hm3r]
        · push_cast; nlinarith only [show (0 : ℝ) ≤ (m' : ℝ) by positivity]
    · have hHr7 : (12 / 5 : ℝ) ≤ ∑ j ∈ Finset.range 7, (1 / ((j : ℝ) + 1)) :=
        harmonic_ge_two_four (r := 7) (by decide)
      have hθb : θ ≤ (m' : ℝ) * (5 / 12) := by
        have h1 : (∑ j ∈ Finset.range 7, (1 / ((j : ℝ) + 1))) * θ ≤ (m' : ℝ) := by
          nlinarith only [hineq, hHr1, hθ0]
        nlinarith only [hHr7, h1, hθ0]
      have hK7 : kkK 7 = 175 / 100 := by unfold kkK; norm_num
      rw [hK7]
      rcases le_or_gt m' 2 with hm2 | hm3
      · interval_cases m'
        · have h5 : θ ≤ 5 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 7) (m' := 1) (by omega) (by omega) (by omega) hθ0 h5 <;> norm_num
        · have h10 : θ ≤ 10 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 7) (m' := 2) (by omega) (by omega) (by omega) hθ0 h10 <;> norm_num
      · apply sub_nonneg.mp; refine u1_concavity_check (r := 7) (m' := m') (by omega) hm1 (by omega) hθ0 hθ1 ?_ ?_
        · have hm3r : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm3
          push_cast; nlinarith only [hm3r]
        · push_cast; nlinarith only [show (0 : ℝ) ≤ (m' : ℝ) by positivity]
    · have hHr8 : (12 / 5 : ℝ) ≤ ∑ j ∈ Finset.range 8, (1 / ((j : ℝ) + 1)) :=
        harmonic_ge_two_four (r := 8) (by decide)
      have hθb : θ ≤ (m' : ℝ) * (5 / 12) := by
        have h1 : (∑ j ∈ Finset.range 8, (1 / ((j : ℝ) + 1))) * θ ≤ (m' : ℝ) := by
          nlinarith only [hineq, hHr1, hθ0]
        nlinarith only [hHr8, h1, hθ0]
      have hK8 : kkK 8 = 190 / 100 := by unfold kkK; norm_num
      rw [hK8]
      rcases le_or_gt m' 2 with hm2 | hm3
      · interval_cases m'
        · have h5 : θ ≤ 5 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 8) (m' := 1) (by omega) (by omega) (by omega) hθ0 h5 <;> norm_num
        · have h10 : θ ≤ 10 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 8) (m' := 2) (by omega) (by omega) (by omega) hθ0 h10 <;> norm_num
      · apply sub_nonneg.mp; refine u1_concavity_check (r := 8) (m' := m') (by omega) hm1 (by omega) hθ0 hθ1 ?_ ?_
        · have hm3r : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm3
          push_cast; nlinarith only [hm3r]
        · push_cast; nlinarith only [show (0 : ℝ) ≤ (m' : ℝ) by positivity]
    · have hHr9 : (12 / 5 : ℝ) ≤ ∑ j ∈ Finset.range 9, (1 / ((j : ℝ) + 1)) :=
        harmonic_ge_two_four (r := 9) (by decide)
      have hθb : θ ≤ (m' : ℝ) * (5 / 12) := by
        have h1 : (∑ j ∈ Finset.range 9, (1 / ((j : ℝ) + 1))) * θ ≤ (m' : ℝ) := by
          nlinarith only [hineq, hHr1, hθ0]
        nlinarith only [hHr9, h1, hθ0]
      have hK9 : kkK 9 = 197 / 100 := by unfold kkK; norm_num
      rw [hK9]
      rcases le_or_gt m' 2 with hm2 | hm3
      · interval_cases m'
        · have h5 : θ ≤ 5 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 9) (m' := 1) (by omega) (by omega) (by omega) hθ0 h5 <;> norm_num
        · have h10 : θ ≤ 10 / 12 := by linarith
          apply sub_nonneg.mp; apply u1_concavity_check (r := 9) (m' := 2) (by omega) (by omega) (by omega) hθ0 h10 <;> norm_num
      · apply sub_nonneg.mp; refine u1_concavity_check (r := 9) (m' := m') (by omega) hm1 (by omega) hθ0 hθ1 ?_ ?_
        · have hm3r : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm3
          push_cast; nlinarith only [hm3r]
        · push_cast; nlinarith only [show (0 : ℝ) ≤ (m' : ℝ) by positivity]

/-! #### Algebraic Reduction for `u ≥ 2, r ≥ 4` -/

lemma th_2f_split0 {r : ℕ} (hr : 2 ≤ r) {u θ R : ℝ} (hu : 0 < u) (hθ : 0 ≤ θ) (hR : 0 < R)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) ≤ 1 + (r : ℝ) / (u * R)) :
    θ ≤ (2 * u + (r : ℝ)) * ((r : ℝ) * (2 * u + 1) ^ 2 * R + 2 * ((r : ℝ) - 1) * (2 * u + (r : ℝ))) /
        ((2 * u + 1) * R * ((r : ℝ) * (2 * u + 1) ^ 2 * R + 4 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)))) := by
  cases r with
  | zero => omega
  | succ r =>
    have hr1 : 1 ≤ r := by omega
    have hsplit : ∏ j ∈ Finset.range (r + 1), (1 + θ / (u + (j : ℝ))) =
        (1 + θ / u) * ∏ j ∈ Finset.range r, (1 + θ / (u + 1 + (j : ℝ))) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      congr 1; apply Finset.prod_congr rfl; intro j _; ring_nf
    have htail := prod_one_add_ge_one_add_sum r (fun j => θ / (u + 1 + (j : ℝ))) (fun j _ => by positivity)
    have hsum := sum_inv_ge_am_hm r hr1 (w := u + 1) (by positivity)
    have hfact : ∑ j ∈ Finset.range r, θ / (u + 1 + (j : ℝ)) =
        θ * ∑ j ∈ Finset.range r, (1 / (u + 1 + (j : ℝ))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hden_rw : u + 1 + ((r : ℝ) - 1) / 2 = u + ((r + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    have htail2 : 1 + θ * (r : ℝ) / (u + ((r + 1 : ℕ) : ℝ) / 2) ≤
        ∏ j ∈ Finset.range r, (1 + θ / (u + 1 + (j : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hsum hθ
      rw [← hfact, ← mul_div_assoc, hden_rw] at hm
      linarith
    have hprod2 : (1 + θ / u) * (1 + θ * (r : ℝ) / (u + ((r + 1 : ℕ) : ℝ) / 2)) ≤
        1 + ((r + 1 : ℕ) : ℝ) / (u * R) := by
      refine le_trans ?_ hprod
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left htail2 (by positivity)
    set r' : ℝ := ((r + 1 : ℕ) : ℝ)
    set A₁ : ℝ := (r' * (2 * u + 1)) / (u * (2 * u + r'))
    set A₂ : ℝ := 2 * (r' - 1) / (u * (2 * u + r'))
    set C₀ : ℝ := r' / (u * R)
    have hA1 : 0 < A₁ := by
      have : 0 < r' := by positivity
      positivity
    have hA2 : 0 ≤ A₂ := by
      have : 1 ≤ r' := by dsimp [r']; exact_mod_cast (by omega : 1 ≤ r + 1)
      positivity
    have hC0 : 0 ≤ C₀ := by positivity
    have hineq : A₂ * θ ^ 2 + A₁ * θ ≤ C₀ := by
      have h1 : (1 + θ / u) * (1 + θ * (r : ℝ) / (u + r' / 2)) =
          1 + (A₁ * θ + A₂ * θ ^ 2) := by
        have hr_cast : (r : ℝ) = r' - 1 := by dsimp [r']; push_cast; ring
        have hu2r' : u * 2 + r' ≠ 0 := by linarith
        have hur2 : u + r' / 2 = (u * 2 + r') / 2 := by ring
        rw [hr_cast, hur2]
        dsimp [A₁, A₂]
        have hu2e : 2 * u + r' = u * 2 + r' := by ring
        rw [hu2e]
        field_simp
        ring
      linarith [hprod2]
    have hres := th_2f_rat hA1 hA2 hC0 hθ hineq
    refine le_trans hres (le_of_eq ?_)
    have hr'_ne : r' ≠ 0 := by positivity
    have hu2r : 2 * u + r' ≠ 0 := by positivity
    have hu21 : 2 * u + 1 ≠ 0 := by positivity
    have hden_ne : r' * (2 * u + 1) ^ 2 * R + 4 * (r' - 1) * (2 * u + r') ≠ 0 := by
      have : 1 ≤ r' := by dsimp [r']; exact_mod_cast (by omega : 1 ≤ r + 1)
      positivity
    dsimp [A₁, A₂, C₀]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have h1 : (r' - 1) = (r : ℝ) := by dsimp [r']; push_cast; ring
    have hden_ne' : r' * (2 * u + 1) ^ 2 * R + 4 * (r : ℝ) * (2 * u + r') ≠ 0 := by
      rw [← h1]; exact hden_ne
    field_simp
    ring

lemma th_2f_split01 {r : ℕ} (hr : 3 ≤ r) {θ R : ℝ} (hθ : 0 ≤ θ) (hR : 0 < R)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) ≤ 1 + (r : ℝ) / (2 * R)) :
    θ ≤ (r : ℝ) * (6 * ((r : ℝ) + 5)) *
          ((17 * (r : ℝ) + 1) ^ 2 * (2 * R) + 6 * ((r : ℝ) + 5) * (11 * (r : ℝ) - 15) * (r : ℝ)) /
        (2 * (17 * (r : ℝ) + 1) * R *
          ((17 * (r : ℝ) + 1) ^ 2 * (2 * R) + 12 * ((r : ℝ) + 5) * (11 * (r : ℝ) - 15) * (r : ℝ))) := by
  have hr2 : r = (r - 2) + 2 := by omega
  have hsplit : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) =
      (1 + θ / 2) * (1 + θ / 3) * ∏ j ∈ Finset.range (r - 2), (1 + θ / (4 + (j : ℝ))) := by
    conv_lhs => rw [hr2, Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have : ∀ j, (2 : ℝ) + ((j : ℝ) + 1 + 1) = 4 + (j : ℝ) := fun j => by ring
    simp_rw [this]
    ring
  have htail := prod_one_add_ge_one_add_sum (r - 2) (fun j => θ / (4 + (j : ℝ))) (fun j _ => by positivity)
  have hsum := sum_inv_ge_am_hm (r - 2) (by omega) (w := 4) (by norm_num)
  have hfact : ∑ j ∈ Finset.range (r - 2), θ / (4 + (j : ℝ)) =
      θ * ∑ j ∈ Finset.range (r - 2), (1 / (4 + (j : ℝ))) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have hr_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hden_rw : (4 : ℝ) + (((r - 2 : ℕ) : ℝ) - 1) / 2 = ((r : ℝ) + 5) / 2 := by rw [hr_cast]; ring
  have htail2 : 1 + θ * (2 * ((r : ℝ) - 2) / ((r : ℝ) + 5)) ≤
      ∏ j ∈ Finset.range (r - 2), (1 + θ / (4 + (j : ℝ))) := by
    have hm := mul_le_mul_of_nonneg_left hsum hθ
    rw [← hfact, hden_rw, hr_cast] at hm
    have hrew : θ * (((r : ℝ) - 2) / (((r : ℝ) + 5) / 2)) = θ * (2 * ((r : ℝ) - 2) / ((r : ℝ) + 5)) := by
      have : (r : ℝ) + 5 ≠ 0 := by positivity
      field_simp
    linarith
  have hprod2 : (1 + θ / 2) * (1 + θ / 3) * (1 + θ * (2 * ((r : ℝ) - 2) / ((r : ℝ) + 5))) ≤
      1 + (r : ℝ) / (2 * R) := by
    refine le_trans ?_ hprod
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left htail2 (by positivity)
  set A₁ : ℝ := (17 * (r : ℝ) + 1) / (6 * ((r : ℝ) + 5))
  set A₂ : ℝ := (11 * (r : ℝ) - 15) / (6 * ((r : ℝ) + 5))
  set C₀ : ℝ := (r : ℝ) / (2 * R)
  have hr3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h11 : 0 ≤ 11 * (r : ℝ) - 15 := by linarith
  have hA1 : 0 < A₁ := by positivity
  have hA2 : 0 ≤ A₂ := by positivity
  have hC0 : 0 ≤ C₀ := by positivity
  have hineq : A₂ * θ ^ 2 + A₁ * θ ≤ C₀ := by
    have h_exp : (1 + θ / 2) * (1 + θ / 3) * (1 + θ * (2 * ((r : ℝ) - 2) / ((r : ℝ) + 5))) =
        1 + A₁ * θ + A₂ * θ ^ 2 + θ ^ 3 * (2 * ((r : ℝ) - 2) / (6 * ((r : ℝ) + 5))) := by
      dsimp [A₁, A₂]
      have : (r : ℝ) + 5 ≠ 0 := by positivity
      field_simp; ring
    have h_cub : 0 ≤ θ ^ 3 * (2 * ((r : ℝ) - 2) / (6 * ((r : ℝ) + 5))) := by
      have : 0 ≤ (r : ℝ) - 2 := by linarith
      positivity
    linarith
  have hres := th_2f_rat hA1 hA2 hC0 hθ hineq
  refine le_trans hres (le_of_eq ?_)
  dsimp [A₁, A₂, C₀]
  have hr5 : (r : ℝ) + 5 ≠ 0 := by positivity
  have hr17 : 17 * (r : ℝ) + 1 ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hden2 : (17 * (r : ℝ) + 1) ^ 2 * (2 * R) + 12 * ((r : ℝ) + 5) * (11 * (r : ℝ) - 15) * (r : ℝ) ≠ 0 := by
    positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

lemma kk_f_concave_theta {u R r K Kp v : ℝ} (hR : 0 ≤ R) (hr1 : 1 ≤ r)
    (hv : 0 < v) (hKp : 0 ≤ v + Kp)
    {θ₀ θ₁ θ : ℝ} (h0 : θ₀ ≤ θ) (h1 : θ ≤ θ₁) (h01 : θ₀ < θ₁)
    (hf0 : 0 ≤ ((K - θ₀) * u - θ₀ ^ 2) * R + r * (u + θ₀ + K) - (r - 1) * (v + Kp) * ((u + θ₀) / v) ^ 2)
    (hf1 : 0 ≤ ((K - θ₁) * u - θ₁ ^ 2) * R + r * (u + θ₁ + K) - (r - 1) * (v + Kp) * ((u + θ₁) / v) ^ 2) :
    0 ≤ ((K - θ) * u - θ ^ 2) * R + r * (u + θ + K) - (r - 1) * (v + Kp) * ((u + θ) / v) ^ 2 := by
  set t : ℝ := (θ - θ₀) / (θ₁ - θ₀)
  have hden : 0 < θ₁ - θ₀ := sub_pos.mpr h01
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h0) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hθ_eq : θ = (1 - t) * θ₀ + t * θ₁ := by dsimp [t]; field_simp; ring
  have hsq1 : θ ^ 2 ≤ (1 - t) * θ₀ ^ 2 + t * θ₁ ^ 2 := by
    rw [hθ_eq]
    have hdiff : (1 - t) * θ₀ ^ 2 + t * θ₁ ^ 2 - ((1 - t) * θ₀ + t * θ₁) ^ 2 =
        t * (1 - t) * (θ₁ - θ₀) ^ 2 := by ring
    have : 0 ≤ t * (1 - t) * (θ₁ - θ₀) ^ 2 := by positivity
    linarith
  have hsq2 : ((u + θ) / v) ^ 2 ≤ (1 - t) * ((u + θ₀) / v) ^ 2 + t * ((u + θ₁) / v) ^ 2 := by
    rw [hθ_eq]
    have hv0 : v ≠ 0 := hv.ne'
    have hdiff : (1 - t) * ((u + θ₀) / v) ^ 2 + t * ((u + θ₁) / v) ^ 2 -
        ((u + ((1 - t) * θ₀ + t * θ₁)) / v) ^ 2 =
        t * (1 - t) * ((θ₁ - θ₀) / v) ^ 2 := by field_simp; ring
    have : 0 ≤ t * (1 - t) * ((θ₁ - θ₀) / v) ^ 2 := by positivity
    linarith
  have hr_sub : 0 ≤ (r - 1) * (v + Kp) := mul_nonneg (sub_nonneg.mpr hr1) hKp
  have hcomb : (1 - t) * (((K - θ₀) * u - θ₀ ^ 2) * R + r * (u + θ₀ + K) - (r - 1) * (v + Kp) * ((u + θ₀) / v) ^ 2) +
      t * (((K - θ₁) * u - θ₁ ^ 2) * R + r * (u + θ₁ + K) - (r - 1) * (v + Kp) * ((u + θ₁) / v) ^ 2) ≤
      ((K - θ) * u - θ ^ 2) * R + r * (u + θ + K) - (r - 1) * (v + Kp) * ((u + θ) / v) ^ 2 := by
    have hlin : (1 - t) * ((K - θ₀) * u * R + r * (u + θ₀ + K)) +
        t * ((K - θ₁) * u * R + r * (u + θ₁ + K)) =
        (K - θ) * u * R + r * (u + θ + K) := by rw [hθ_eq]; ring
    nlinarith [mul_le_mul_of_nonneg_left hsq1 hR, mul_le_mul_of_nonneg_left hsq2 hr_sub]
  nlinarith

/-! #### Case A (`1 ≤ v ≤ u`, `2 ≤ u`, `4 ≤ r`) -/

private lemma kk_caseA_exact {u R r K Kp v θ th_ub : ℝ}
    (hr1 : 1 ≤ r) (hR : 0 ≤ R) (hv : 0 < v) (hKp : 0 ≤ v + Kp)
    (hθ0 : 0 ≤ θ) (hθu : θ ≤ th_ub) (hth_pos : 0 < th_ub)
    (hf0 : 0 ≤ K * u * R + r * (u + K) - (r - 1) * (v + Kp) * (u / v) ^ 2)
    (hf1 : 0 ≤ ((K - th_ub) * u - th_ub ^ 2) * R + r * (u + th_ub + K) -
      (r - 1) * (v + Kp) * ((u + th_ub) / v) ^ 2) :
    0 ≤ ((K - θ) * u - θ ^ 2) * R + r * (u + θ + K) -
      (r - 1) * (v + Kp) * ((u + θ) / v) ^ 2 := by
  have hf0' : 0 ≤ ((K - 0) * u - (0 : ℝ) ^ 2) * R + r * (u + 0 + K) -
      (r - 1) * (v + Kp) * ((u + 0) / v) ^ 2 := by
    simpa using hf0
  exact kk_f_concave_theta hR hr1 hv hKp hθ0 hθu hth_pos hf0' hf1

private lemma kk_caseA_from_rat {u R r K Kp v θ th_ub R_lb : ℝ}
    (hr1 : 1 ≤ r) (hu : 0 ≤ u) (hv : 0 < v) (hKp : 0 ≤ v + Kp)
    (hθ0 : 0 ≤ θ) (hθu : θ ≤ th_ub) (hth_pos : 0 < th_ub)
    (hR0 : 0 ≤ R_lb) (hRle : R_lb ≤ R)
    (hcR : 0 ≤ (K - th_ub) * u - th_ub ^ 2)
    (hf0 : 0 ≤ K * u * R_lb + r * (u + K) - (r - 1) * (v + Kp) * (u / v) ^ 2)
    (hf1 : 0 ≤ ((K - th_ub) * u - th_ub ^ 2) * R_lb + r * (u + th_ub + K) -
      (r - 1) * (v + Kp) * ((u + th_ub) / v) ^ 2) :
    0 ≤ ((K - θ) * u - θ ^ 2) * R + r * (u + θ + K) -
      (r - 1) * (v + Kp) * ((u + θ) / v) ^ 2 := by
  have hconc := kk_caseA_exact hr1 hR0 hv hKp hθ0 hθu hth_pos hf0 hf1
  have hcR_θ : 0 ≤ (K - θ) * u - θ ^ 2 := by
    have hdiff : ((K - θ) * u - θ ^ 2) - ((K - th_ub) * u - th_ub ^ 2) =
        (th_ub - θ) * (u + th_ub + θ) := by ring
    have : 0 ≤ (th_ub - θ) * (u + th_ub + θ) := by
      have h1 : 0 ≤ th_ub - θ := sub_nonneg.mpr hθu
      have h2 : 0 ≤ u + th_ub + θ := by linarith
      exact mul_nonneg h1 h2
    linarith
  have hR_mul : ((K - θ) * u - θ ^ 2) * R_lb ≤ ((K - θ) * u - θ ^ 2) * R :=
    mul_le_mul_of_nonneg_left hRle hcR_θ
  linarith

private lemma kk_th_split0_of_lb {r : ℕ} (hr : 2 ≤ r) {u θ R N_R D_R : ℝ}
    (hu : 0 < u) (hθ : 0 ≤ θ) (hN : 0 < N_R) (hD : 0 < D_R)
    (hRle : N_R / D_R ≤ R)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) = 1 + (r : ℝ) / (u * R)) :
    let T1 := (r : ℝ) * (2 * u + 1) ^ 2 * N_R
    let T2 := 2 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)) * D_R
    θ ≤ (2 * u + (r : ℝ)) * D_R * (T1 + T2) / ((2 * u + 1) * N_R * (T1 + 2 * T2)) := by
  intro T1 T2
  have hRlb_pos : 0 < N_R / D_R := div_pos hN hD
  have hRpos : 0 < R := lt_of_lt_of_le hRlb_pos hRle
  have hprod_le : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) ≤ 1 + (r : ℝ) / (u * (N_R / D_R)) := by
    rw [hprod]
    have : (r : ℝ) / (u * R) ≤ (r : ℝ) / (u * (N_R / D_R)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hu hRlb_pos)
        (mul_le_mul_of_nonneg_left hRle hu.le)
    linarith
  have hth := th_2f_split0 hr hu hθ hRlb_pos hprod_le
  refine le_trans hth (le_of_eq ?_)
  have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden_pos : 0 < (r : ℝ) * (2 * u + 1) ^ 2 * (N_R / D_R) + 4 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)) := by
    have : 0 ≤ (r : ℝ) - 1 := by linarith
    positivity
  have hT_pos : 0 < T1 + 2 * T2 := by
    dsimp [T1, T2]
    have : 0 ≤ (r : ℝ) - 1 := by linarith
    positivity
  dsimp [T1, T2]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp [hD.ne', hN.ne', (by positivity : 2 * u + 1 ≠ 0)]
  ring

private lemma kk_th_simple_of_lb {r : ℕ} (hr : 1 ≤ r) {u v θ R : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hθ : 0 ≤ θ)
    (hRle : (u + (r : ℝ) - 1) / v ≤ R)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) = 1 + (r : ℝ) / (u * R)) :
    θ ≤ v * (2 * u + (r : ℝ) - 1) / (2 * u * (u + (r : ℝ) - 1)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdenR : 0 < u + (r : ℝ) - 1 := by linarith
  have hRpos : 0 < R := lt_of_lt_of_le (div_pos hdenR hv) hRle
  have h1 := prod_one_add_ge_one_add_sum r (fun j => θ / (u + (j : ℝ))) (fun j _ => by positivity)
  have hsum := sum_inv_ge_am_hm r hr (w := u) hu
  have hfact : ∑ j ∈ Finset.range r, θ / (u + (j : ℝ)) =
      θ * ∑ j ∈ Finset.range r, (1 / (u + (j : ℝ))) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have hlb : 1 + θ * (r : ℝ) / (u + ((r : ℝ) - 1) / 2) ≤ 1 + (r : ℝ) / (u * R) := by
    have hm := mul_le_mul_of_nonneg_left hsum hθ
    rw [← hfact, ← mul_div_assoc] at hm
    linarith [h1, hprod]
  have hlin : θ * (r : ℝ) / (u + ((r : ℝ) - 1) / 2) ≤ (r : ℝ) / (u * ((u + (r : ℝ) - 1) / v)) := by
    have : (r : ℝ) / (u * R) ≤ (r : ℝ) / (u * ((u + (r : ℝ) - 1) / v)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hu (div_pos hdenR hv))
        (mul_le_mul_of_nonneg_left hRle hu.le)
    linarith
  have hpos1 : (0 : ℝ) < (r : ℝ) := by positivity
  have hpos2 : 0 < u + ((r : ℝ) - 1) / 2 := by linarith
  have hcancel : θ / (u + ((r : ℝ) - 1) / 2) ≤ 1 / (u * ((u + (r : ℝ) - 1) / v)) := by
    have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hpos1.le)
    have hr0 : (r : ℝ) ≠ 0 := hpos1.ne'
    have h1' : (r : ℝ)⁻¹ * (θ * (r : ℝ) / (u + ((r : ℝ) - 1) / 2)) = θ / (u + ((r : ℝ) - 1) / 2) := by
      field_simp
    have h2' : (r : ℝ)⁻¹ * ((r : ℝ) / (u * ((u + (r : ℝ) - 1) / v))) = 1 / (u * ((u + (r : ℝ) - 1) / v)) := by
      field_simp
    linarith [hmul]
  rw [div_le_div_iff₀ hpos2 (mul_pos hu (div_pos hdenR hv))] at hcancel
  rw [le_div_iff₀ (by positivity)]
  have hrew : θ * (2 * u * (u + (r : ℝ) - 1)) = 2 * v * (θ * (u * ((u + (r : ℝ) - 1) / v))) := by
    field_simp [hv.ne']
  have hrew2 : 1 * (u + ((r : ℝ) - 1) / 2) * (2 * v) = v * (2 * u + (r : ℝ) - 1) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℝ) ≤ 2 * v)]

private lemma kk_caseA_R_exact4 {u v : ℝ} (_hu : 0 < u) (hv : 0 < v) :
    ∏ j ∈ Finset.range 3, ((u + 1 + (j : ℝ)) / (v + (j : ℝ))) =
      (u + 1) * (u + 2) * (u + 3) / (v * (v + 1) * (v + 2)) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  push_cast
  field_simp [hv.ne', (by linarith : v + 1 ≠ 0), (by linarith : v + 2 ≠ 0)]
  ring

private lemma kk_caseA_R_lin {r : ℕ} (hr : 4 ≤ r) {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    (u + (r : ℝ) - 1) * (2 * v + ((r : ℝ) - 1) + 2 * ((r : ℝ) - 2) * (u - v)) /
        (v * (2 * v + ((r : ℝ) - 1))) ≤
      ∏ j ∈ Finset.range (r - 1), ((u + 1 + (j : ℝ)) / (v + (j : ℝ))) := by
  have hr1 : 1 ≤ r - 1 := by omega
  have hlin := prod_div_ge_lin (r - 1) hr1 hv hvu
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hlin
  refine le_trans (le_of_eq ?_) hlin
  have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hne1 : 2 * v + ((r : ℝ) - 1) ≠ 0 := by linarith
  have hne2 : v + ((r : ℝ) - 1) / 2 ≠ 0 := by linarith
  field_simp [hv.ne', hne1, hne2]
  ring

private lemma kk_caseA_R_quad {r : ℕ} (hr : 4 ≤ r) {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    (u + (r : ℝ) - 1) * (2 * (2 * v + ((r : ℝ) - 1)) * (v + (r : ℝ) - 2) ^ 2 +
        4 * ((r : ℝ) - 2) * (u - v) * (v + (r : ℝ) - 2) ^ 2 +
        ((r : ℝ) - 2) * ((r : ℝ) - 3) * (2 * v + ((r : ℝ) - 1)) * (u - v) ^ 2) /
        (v * (2 * (2 * v + ((r : ℝ) - 1)) * (v + (r : ℝ) - 2) ^ 2)) ≤
      ∏ j ∈ Finset.range (r - 1), ((u + 1 + (j : ℝ)) / (v + (j : ℝ))) := by
  have hr2 : 2 ≤ r - 1 := by omega
  have hquad := prod_div_ge_quad (r - 1) hr2 hv hvu
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hquad
  refine le_trans (le_of_eq ?_) hquad
  have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hne1 : 2 * v + ((r : ℝ) - 1) ≠ 0 := by linarith
  have hne2 : v + ((r : ℝ) - 1) / 2 ≠ 0 := by linarith
  have hne3 : v + (r : ℝ) - 2 ≠ 0 := by linarith
  have hsub : v + ((r : ℝ) - 1) - 1 = v + (r : ℝ) - 2 := by ring
  have hsub2 : ((r : ℝ) - 1) - 1 = (r : ℝ) - 2 := by ring
  have hsub3 : ((r : ℝ) - 1) - 2 = (r : ℝ) - 3 := by ring
  rw [hsub, hsub2, hsub3]
  field_simp [hv.ne', hne1, hne2, hne3]
  ring

/-! ##### Subcase A1: `u = 2, r ∈ {4..9}` -/

private def caseA_u2_NR (r : ℤ) : IntPoly4 :=
  let v := pAdd pV2 (pScale 2 pV3)
  let pq := pAdd pV2 pV3
  let D := pSub (pScale 2 pq) v
  let denB := pAdd (pScale 2 v) (pScale (r - 1) pq)
  let vr2 := pAdd v (pScale (r - 2) pq)
  let vr2_2 := pMul vr2 vr2
  let D2 := pMul D D
  pScale (r + 1) (pMul pq (pAdd (pScale 2 (pMul denB vr2_2))
    (pAdd (pScale (4 * (r - 2)) (pMul D vr2_2))
          (pScale ((r - 2) * (r - 3)) (pMul denB D2)))))

private def caseA_u2_MR (r : ℤ) : IntPoly4 :=
  let v := pAdd pV2 (pScale 2 pV3)
  let pq := pAdd pV2 pV3
  let denB := pAdd (pScale 2 v) (pScale (r - 1) pq)
  let vr2 := pAdd v (pScale (r - 2) pq)
  pScale 2 (pMul denB (pMul vr2 vr2))

private def caseA_u2_DR (r : ℤ) : IntPoly4 :=
  pMul (pAdd pV2 (pScale 2 pV3)) (caseA_u2_MR r)

private def caseA_u2_thn (r : ℤ) : IntPoly4 :=
  let T1 := pScale (25 * r) (caseA_u2_NR r)
  let T2 := pScale (2 * (r + 4) * (r - 1)) (caseA_u2_DR r)
  pScale (r + 4) (pMul (caseA_u2_DR r) (pAdd T1 T2))

private def caseA_u2_thd (r : ℤ) : IntPoly4 :=
  let T1 := pScale (25 * r) (caseA_u2_NR r)
  let T2 := pScale (2 * (r + 4) * (r - 1)) (caseA_u2_DR r)
  pScale 5 (pMul (caseA_u2_NR r) (pAdd T1 (pScale 2 T2)))

private def caseA_u2_cR (r K_num : ℤ) : IntPoly4 :=
  let thn := caseA_u2_thn r
  let thd := caseA_u2_thd r
  pSub (pScale 2 (pMul (pSub (pScale K_num thd) (pScale 100 thn)) thd))
       (pScale 100 (pMul thn thn))

private def caseA_u2_f0 (r K_num Kp_num : ℤ) : IntPoly4 :=
  let v := pAdd pV2 (pScale 2 pV3)
  let pq := pAdd pV2 pV3
  let NR := caseA_u2_NR r
  let MR := caseA_u2_MR r
  pSub (pAdd (pScale (2 * K_num) (pMul NR v))
             (pScale (r * (200 + K_num)) (pMul MR (pMul v v))))
       (pScale (4 * (r - 1)) (pMul MR (pMul (pAdd (pScale 100 v) (pScale Kp_num pq)) pq)))

private def caseA_u2_f1 (r K_num Kp_num : ℤ) : IntPoly4 :=
  let v := pAdd pV2 (pScale 2 pV3)
  let pq := pAdd pV2 pV3
  let NR := caseA_u2_NR r
  let MR := caseA_u2_MR r
  let thn := caseA_u2_thn r
  let thd := caseA_u2_thd r
  let uth := pAdd (pScale 2 thd) thn
  let cR := caseA_u2_cR r K_num
  pSub (pAdd (pMul (pMul cR NR) v)
             (pScale r (pMul (pAdd (pScale 100 uth) (pScale K_num thd)) (pMul thd (pMul (pMul v v) MR)))))
       (pScale (r - 1) (pMul (pAdd (pScale 100 v) (pScale Kp_num pq)) (pMul pq (pMul MR (pMul uth uth)))))

private lemma caseA_u2_f1_alg {r v M_R N_R thn thd Kn Kpn : ℝ}
    (hv : v ≠ 0) (hMR : M_R ≠ 0) (hthd : thd ≠ 0) :
    (2 * (Kn * thd - 100 * thn) * thd - 100 * thn ^ 2) * N_R * v +
      r * (100 * (2 * thd + thn) + Kn * thd) * thd * (v ^ 2 * M_R) -
      (r - 1) * (100 * v + Kpn) * M_R * (2 * thd + thn) ^ 2 =
    100 * v * (v * M_R) * thd ^ 2 *
      (((Kn / 100 - thn / thd) * 2 - (thn / thd) ^ 2) * (N_R / (v * M_R)) +
        r * (2 + thn / thd + Kn / 100) -
        (r - 1) * (v + Kpn / 100) * ((2 + thn / thd) / v) ^ 2) := by
  field_simp

private lemma caseA_u2_f1_eval (r_k Kn Kpn : ℤ) {p q r_v v_v pq_v NR_v MR_v thn_v thd_v : ℝ}
    (he_r : (r_k : ℝ) = r_v)
    (he_v : (pAdd pV2 (pScale 2 pV3)).eval 0 0 p q = v_v)
    (he_pq : (pAdd pV2 pV3).eval 0 0 p q = pq_v)
    (he_NR : (caseA_u2_NR r_k).eval 0 0 p q = NR_v)
    (he_MR : (caseA_u2_MR r_k).eval 0 0 p q = MR_v)
    (he_thn : (caseA_u2_thn r_k).eval 0 0 p q = thn_v)
    (he_thd : (caseA_u2_thd r_k).eval 0 0 p q = thd_v)
    (he_cR : (caseA_u2_cR r_k Kn).eval 0 0 p q = 2 * ((Kn : ℝ) * thd_v - 100 * thn_v) * thd_v - 100 * thn_v ^ 2) :
    (caseA_u2_f1 r_k Kn Kpn).eval 0 0 p q =
      (2 * ((Kn : ℝ) * thd_v - 100 * thn_v) * thd_v - 100 * thn_v ^ 2) * NR_v * v_v +
      r_v * (100 * (2 * thd_v + thn_v) + (Kn : ℝ) * thd_v) * thd_v * (v_v ^ 2 * MR_v) -
      (r_v - 1) * (100 * v_v + (Kpn : ℝ) * pq_v) * pq_v * MR_v * (2 * thd_v + thn_v) ^ 2 := by
  unfold caseA_u2_f1
  simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, Int.cast_sub, Int.cast_ofNat,
    he_cR, he_v, he_pq, he_NR, he_MR, he_thn, he_thd, he_r]
  ring

private lemma caseA_u2_f0_alg {r v M_R N_R Kn Kpn : ℝ}
    (hv : v ≠ 0) (hMR : M_R ≠ 0) :
    2 * Kn * N_R * v + r * (200 + Kn) * M_R * v ^ 2 -
      4 * (r - 1) * M_R * (100 * v + Kpn) =
    100 * v * (v * M_R) * (Kn / 100 * 2 * (N_R / (v * M_R)) +
      r * (2 + Kn / 100) - (r - 1) * (v + Kpn / 100) * (2 / v) ^ 2) := by
  field_simp; ring

private lemma caseA_u2_small_of_certs {r : ℕ} (hr4 : 4 ≤ r) (_hr9 : r ≤ 9)
    (K_num Kp_num : ℤ) (hK : kkK r = (K_num : ℝ) / 100) (hKp : kkK (r - 1) = (Kp_num : ℝ) / 100)
    (hcR : (caseA_u2_cR (r : ℤ) K_num).allNonneg = true)
    (hf0 : (caseA_u2_f0 (r : ℤ) K_num Kp_num).allNonneg = true)
    (hf1 : (caseA_u2_f1 (r : ℤ) K_num Kp_num).allNonneg = true)
    {v θ R : ℝ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) = 1 + (r : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((2 + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + θ) / v) ^ 2 := by
  have hv_pos : 0 < v := by linarith
  have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
  have hr2_nn : 0 ≤ (r : ℝ) - 2 := by linarith
  have hr3_nn : 0 ≤ (r : ℝ) - 3 := by linarith
  have hv2_nn : 0 ≤ 2 - v := by linarith
  have h2vr1_pos : 0 < 2 * v + ((r : ℝ) - 1) := by linarith
  have hvr2_pos : 0 < v + (r : ℝ) - 2 := by linarith
  set p := 2 - v
  set q := v - 1
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hpq1 : p + q = 1 := by dsimp [p, q]; ring
  have hv_eq : v = p + 2 * q := by dsimp [p, q]; ring
  set rz : ℤ := (r : ℤ)
  set N_R : ℝ := (r + 1 : ℝ) * (2 * (2 * v + (r - 1 : ℝ)) * (v + r - 2) ^ 2 +
    4 * (r - 2 : ℝ) * (2 - v) * (v + r - 2) ^ 2 +
    (r - 2 : ℝ) * (r - 3 : ℝ) * (2 * v + (r - 1 : ℝ)) * (2 - v) ^ 2)
  set M_R : ℝ := 2 * (2 * v + (r - 1 : ℝ)) * (v + r - 2) ^ 2
  have hMR_pos : 0 < M_R := by dsimp [M_R]; positivity
  have hNR_pos : 0 < N_R := by dsimp [N_R]; positivity
  have hRle : N_R / (v * M_R) ≤ R := by
    rw [hR]
    have h2r : (2 : ℝ) + (r : ℝ) - 1 = (r : ℝ) + 1 := by ring
    have hq_ := kk_caseA_R_quad hr4 hv_pos hv2
    rw [h2r] at hq_
    exact hq_
  have hth_ub := kk_th_split0_of_lb (by omega : 2 ≤ r) (by norm_num : (0 : ℝ) < 2) hθ0 hNR_pos
    (mul_pos hv_pos hMR_pos) hRle hprod
  set D_R : ℝ := v * M_R
  set T1_val : ℝ := 25 * (r : ℝ) * N_R
  set T2_val : ℝ := 2 * ((r : ℝ) + 4) * ((r : ℝ) - 1) * D_R
  set th_n_val : ℝ := ((r : ℝ) + 4) * D_R * (T1_val + T2_val)
  set th_d_val : ℝ := 5 * N_R * (T1_val + 2 * T2_val)
  have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
  have hDR_pos : 0 < D_R := mul_pos hv_pos hMR_pos
  have hT1_pos : 0 < T1_val := by dsimp [T1_val]; positivity
  have hT2_pos : 0 < T2_val := by dsimp [T2_val]; positivity
  have hthd_pos : 0 < th_d_val := by dsimp [th_d_val]; positivity
  have hthn_pos : 0 < th_n_val := by dsimp [th_n_val]; positivity
  have hth_eq : th_n_val / th_d_val =
      (2 * 2 + (r : ℝ)) * D_R * ((r : ℝ) * (2 * 2 + 1) ^ 2 * N_R + 2 * ((r : ℝ) - 1) * (2 * 2 + (r : ℝ)) * D_R) /
        ((2 * 2 + 1) * N_R * ((r : ℝ) * (2 * 2 + 1) ^ 2 * N_R + 2 * (2 * ((r : ℝ) - 1) * (2 * 2 + (r : ℝ)) * D_R))) := by
    dsimp [th_n_val, th_d_val, T1_val, T2_val]
    have h4 : 2 * (2 : ℝ) + (r : ℝ) = (r : ℝ) + 4 := by ring
    have h5 : (2 * (2 : ℝ) + 1) = 5 := by norm_num
    rw [h4, h5, div_eq_div_iff hthd_pos.ne' (by positivity)]
    ring
  have hθ_le : θ ≤ th_n_val / th_d_val := by
    dsimp only at hth_ub
    rw [← hth_eq] at hth_ub
    exact hth_ub
  have hrz : (rz : ℝ) = (r : ℝ) := rfl
  have he_v : (pAdd pV2 (pScale 2 pV3)).eval 0 0 p q = v := by
    simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; linarith [hv_eq]
  have he_pq : (pAdd pV2 pV3).eval 0 0 p q = 1 := by
    simp only [eval_pAdd, eval_pV2, eval_pV3]; exact hpq1
  have he_NR : (caseA_u2_NR rz).eval 0 0 p q = N_R := by
    unfold caseA_u2_NR
    simp only [eval_pScale, eval_pMul, eval_pAdd, eval_pSub, Int.cast_sub, Int.cast_mul,
      Int.cast_add, Int.cast_ofNat, he_v, he_pq, hrz]
    dsimp [N_R]; ring
  have he_MR : (caseA_u2_MR rz).eval 0 0 p q = M_R := by
    unfold caseA_u2_MR
    simp only [eval_pScale, eval_pMul, eval_pAdd, Int.cast_sub, Int.cast_ofNat, he_v, he_pq, hrz]
    dsimp [M_R]; ring
  have he_DR : (caseA_u2_DR rz).eval 0 0 p q = D_R := by
    unfold caseA_u2_DR
    simp only [eval_pMul, he_v, he_MR, D_R]
  have he_thn : (caseA_u2_thn rz).eval 0 0 p q = th_n_val := by
    unfold caseA_u2_thn
    simp only [eval_pScale, eval_pMul, eval_pAdd, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_ofNat, he_NR, he_DR, hrz]
    dsimp [th_n_val, T1_val, T2_val]; ring
  have he_thd : (caseA_u2_thd rz).eval 0 0 p q = th_d_val := by
    unfold caseA_u2_thd
    simp only [eval_pScale, eval_pMul, eval_pAdd, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_ofNat, he_NR, he_DR, hrz]
    dsimp [th_d_val, T1_val, T2_val]; ring
  have hcR_ev := IntPoly4.eval_nonneg_of_allNonneg le_rfl le_rfl hp0 hq0 _ hcR
  have hf0_ev := IntPoly4.eval_nonneg_of_allNonneg le_rfl le_rfl hp0 hq0 _ hf0
  have hf1_ev := IntPoly4.eval_nonneg_of_allNonneg le_rfl le_rfl hp0 hq0 _ hf1
  have hDR_eq : D_R = v * M_R := rfl
  clear_value N_R M_R D_R T1_val T2_val th_n_val th_d_val p q rz
  have he_cR_poly : (caseA_u2_cR rz K_num).eval 0 0 p q =
      2 * ((K_num : ℝ) * th_d_val - 100 * th_n_val) * th_d_val - 100 * th_n_val ^ 2 := by
    unfold caseA_u2_cR
    simp only [eval_pSub, eval_pScale, eval_pMul, Int.cast_ofNat, he_thd, he_thn]
    ring
  have h1_cR : 0 ≤ (kkK r - th_n_val / th_d_val) * 2 - (th_n_val / th_d_val) ^ 2 := by
    have h_eq : (caseA_u2_cR rz K_num).eval 0 0 p q =
        100 * th_d_val ^ 2 * ((kkK r - th_n_val / th_d_val) * 2 - (th_n_val / th_d_val) ^ 2) := by
      rw [he_cR_poly, hK]; field_simp [hthd_pos.ne']
    rw [h_eq] at hcR_ev
    exact nonneg_of_mul_nonneg_right hcR_ev (by positivity)
  have h_f0 : 0 ≤ kkK r * 2 * (N_R / D_R) + (r : ℝ) * (2 + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (2 / v) ^ 2 := by
    have h_ev0 : (caseA_u2_f0 rz K_num Kp_num).eval 0 0 p q =
        2 * (K_num : ℝ) * N_R * v + (r : ℝ) * (200 + (K_num : ℝ)) * M_R * v ^ 2 -
        4 * ((r : ℝ) - 1) * M_R * (100 * v + (Kp_num : ℝ)) := by
      unfold caseA_u2_f0
      simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, Int.cast_add, Int.cast_mul,
        Int.cast_sub, Int.cast_ofNat, he_v, he_pq, he_NR, he_MR, hrz]
      ring
    have h_ev : (caseA_u2_f0 rz K_num Kp_num).eval 0 0 p q =
        100 * v * D_R * (kkK r * 2 * (N_R / D_R) + (r : ℝ) * (2 + kkK r) -
          ((r : ℝ) - 1) * (v + kkK (r - 1)) * (2 / v) ^ 2) := by
      rw [h_ev0, hK, hKp, hDR_eq]
      exact caseA_u2_f0_alg hv_pos.ne' hMR_pos.ne'
    rw [h_ev] at hf0_ev
    exact nonneg_of_mul_nonneg_right hf0_ev (by positivity)
  have h_f1 : 0 ≤ ((kkK r - th_n_val / th_d_val) * 2 - (th_n_val / th_d_val) ^ 2) * (N_R / D_R) +
      (r : ℝ) * (2 + th_n_val / th_d_val + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + th_n_val / th_d_val) / v) ^ 2 := by
    have h_ev1 : (caseA_u2_f1 rz K_num Kp_num).eval 0 0 p q =
        (2 * ((K_num : ℝ) * th_d_val - 100 * th_n_val) * th_d_val - 100 * th_n_val ^ 2) * N_R * v +
        (r : ℝ) * (100 * (2 * th_d_val + th_n_val) + (K_num : ℝ) * th_d_val) * th_d_val * (v ^ 2 * M_R) -
        ((r : ℝ) - 1) * (100 * v + (Kp_num : ℝ)) * M_R * (2 * th_d_val + th_n_val) ^ 2 := by
      simpa [mul_one, one_mul] using caseA_u2_f1_eval rz K_num Kp_num hrz he_v he_pq he_NR he_MR he_thn he_thd he_cR_poly
    have h_ev : (caseA_u2_f1 rz K_num Kp_num).eval 0 0 p q =
        100 * v * D_R * th_d_val ^ 2 * (((kkK r - th_n_val / th_d_val) * 2 - (th_n_val / th_d_val) ^ 2) * (N_R / D_R) +
          (r : ℝ) * (2 + th_n_val / th_d_val + kkK r) -
          ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + th_n_val / th_d_val) / v) ^ 2) := by
      rw [h_ev1, hK, hKp, hDR_eq]
      exact caseA_u2_f1_alg hv_pos.ne' hMR_pos.ne' hthd_pos.ne'
    rw [h_ev] at hf1_ev
    exact nonneg_of_mul_nonneg_right hf1_ev (by positivity)
  have hKp_nn : 0 ≤ v + kkK (r - 1) := add_nonneg hv_pos.le (kkK_nonneg (r - 1))
  have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  exact kk_caseA_from_rat hr1_real (by norm_num) hv_pos hKp_nn hθ0 hθ_le
    (div_pos hthn_pos hthd_pos) (div_nonneg hNR_pos.le hDR_pos.le) hRle h1_cR h_f0 h_f1

private lemma kruskal_katona_caseA_u2_small {r : ℕ} (hr4 : 4 ≤ r) (hr9 : r ≤ 9)
    {v θ R : ℝ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) = 1 + (r : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((2 + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + θ) / v) ^ 2 := by
  interval_cases r
  · exact caseA_u2_small_of_certs (r := 4) (by omega) (by omega) 85 62
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      (by decide) (by decide) (by decide) hv1 hv2 hθ0 hprod hR
  · exact caseA_u2_small_of_certs (r := 5) (by omega) (by omega) 115 85
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      (by decide) (by decide) (by decide) hv1 hv2 hθ0 hprod hR
  · exact caseA_u2_small_of_certs (r := 6) (by omega) (by omega) 145 115
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      (by decide) (by decide) (by decide) hv1 hv2 hθ0 hprod hR
  · exact caseA_u2_small_of_certs (r := 7) (by omega) (by omega) 175 145
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      (by decide) (by decide) (by decide) hv1 hv2 hθ0 hprod hR
  · exact caseA_u2_small_of_certs (r := 8) (by omega) (by omega) 190 175
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      (by decide) (by decide) (by decide) hv1 hv2 hθ0 hprod hR
  · exact caseA_u2_small_of_certs (r := 9) (by omega) (by omega) 197 190
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      (by decide) (by decide) (by decide) hv1 hv2 hθ0 hprod hR

/-! ##### Subcase A2: `u = 2, r ≥ 10` (`v ∈ [1, 3/2]` and `v ∈ [3/2, 2]`) -/

private def u2r10_cR (thn thd : IntPoly4) : IntPoly4 :=
  pSub (pScale 2 (pMul (pSub (pScale 2 thd) thn) thd)) (pMul thn thn)

private def u2r10_f0 (r v2 pq denB NR : IntPoly4) : IntPoly4 :=
  let rm1 := pSub r (pConst 1)
  pSub (pAdd (pScale 4 (pMul NR v2)) (pScale 4 (pMul r (pMul denB (pMul v2 v2)))))
       (pScale 8 (pMul rm1 (pMul (pAdd v2 (pScale 4 pq)) (pMul denB pq))))

private def u2r10_f1 (r v2 pq denB NR thn thd : IntPoly4) : IntPoly4 :=
  let rm1 := pSub r (pConst 1)
  let uth := pAdd (pScale 2 thd) thn
  let cR := u2r10_cR thn thd
  pSub (pAdd (pMul (pMul cR NR) v2)
             (pMul (pMul r (pAdd uth (pScale 2 thd))) (pMul thd (pMul (pMul v2 v2) denB))))
       (pScale 2 (pMul (pMul rm1 (pAdd v2 (pScale 4 pq))) (pMul (pMul pq denB) (pMul uth uth))))

private def u2r10_r : IntPoly4 := pAdd pV0 (pConst 10)
private def u2r10_pq : IntPoly4 := pAdd pV2 pV3
private def u2r10_lo_v2 : IntPoly4 := pAdd (pScale 2 pV2) (pScale 3 pV3)
private def u2r10_hi_v2 : IntPoly4 := pAdd (pScale 3 pV2) (pScale 4 pV3)

private def u2r10_denB (v2 : IntPoly4) : IntPoly4 :=
  pAdd v2 (pMul (pSub u2r10_r (pConst 1)) u2r10_pq)

private def u2r10_NR (v2 : IntPoly4) : IntPoly4 :=
  let r := u2r10_r
  let pq := u2r10_pq
  let denB := u2r10_denB v2
  pScale 2 (pMul (pAdd r (pConst 1)) (pMul pq (pAdd denB (pMul (pSub r (pConst 2)) (pSub (pScale 4 pq) v2)))))

private def u2r10_DR (v2 : IntPoly4) : IntPoly4 := pMul v2 (u2r10_denB v2)

private def u2r10_lo_thn : IntPoly4 :=
  let r := u2r10_r
  let rp4 := pAdd r (pConst 4)
  let NR := u2r10_NR u2r10_lo_v2
  let DR := u2r10_DR u2r10_lo_v2
  let T1 := pScale 25 (pMul r NR)
  let T2 := pScale 2 (pMul (pMul rp4 (pSub r (pConst 1))) DR)
  pMul (pMul rp4 DR) (pAdd T1 T2)

private def u2r10_lo_thd : IntPoly4 :=
  let r := u2r10_r
  let rp4 := pAdd r (pConst 4)
  let NR := u2r10_NR u2r10_lo_v2
  let DR := u2r10_DR u2r10_lo_v2
  let T1 := pScale 25 (pMul r NR)
  let T2 := pScale 2 (pMul (pMul rp4 (pSub r (pConst 1))) DR)
  pScale 5 (pMul NR (pAdd T1 (pScale 2 T2)))

private def u2r10_hi_thn : IntPoly4 :=
  let r := u2r10_r
  let NR := u2r10_NR u2r10_hi_v2
  let DR := u2r10_DR u2r10_hi_v2
  let A1n := pAdd (pScale 17 r) (pConst 1)
  let A1d := pScale 6 (pAdd r (pConst 5))
  let A2n := pSub (pScale 11 r) (pConst 15)
  let T1 := pScale 2 (pMul (pMul A1n A1n) NR)
  let T2 := pMul (pMul A1d A2n) (pMul r DR)
  pMul (pMul r A1d) (pMul DR (pAdd T1 T2))

private def u2r10_hi_thd : IntPoly4 :=
  let r := u2r10_r
  let NR := u2r10_NR u2r10_hi_v2
  let DR := u2r10_DR u2r10_hi_v2
  let A1n := pAdd (pScale 17 r) (pConst 1)
  let A1d := pScale 6 (pAdd r (pConst 5))
  let A2n := pSub (pScale 11 r) (pConst 15)
  let T1 := pScale 2 (pMul (pMul A1n A1n) NR)
  let T2 := pMul (pMul A1d A2n) (pMul r DR)
  pScale 2 (pMul (pMul A1n NR) (pAdd T1 (pScale 2 T2)))

private lemma caseA_u2_r10_lo_cR : (u2r10_cR u2r10_lo_thn u2r10_lo_thd).allNonneg = true := by decide
private lemma caseA_u2_r10_lo_f0 :
    (u2r10_f0 u2r10_r u2r10_lo_v2 u2r10_pq (u2r10_denB u2r10_lo_v2) (u2r10_NR u2r10_lo_v2)).allNonneg = true := by decide
private lemma caseA_u2_r10_lo_f1 :
    (u2r10_f1 u2r10_r u2r10_lo_v2 u2r10_pq (u2r10_denB u2r10_lo_v2) (u2r10_NR u2r10_lo_v2) u2r10_lo_thn u2r10_lo_thd).allNonneg = true := by decide
private lemma caseA_u2_r10_hi_cR : (u2r10_cR u2r10_hi_thn u2r10_hi_thd).allNonneg = true := by decide
private lemma caseA_u2_r10_hi_f0 :
    (u2r10_f0 u2r10_r u2r10_hi_v2 u2r10_pq (u2r10_denB u2r10_hi_v2) (u2r10_NR u2r10_hi_v2)).allNonneg = true := by decide
private lemma caseA_u2_r10_hi_f1 :
    (u2r10_f1 u2r10_r u2r10_hi_v2 u2r10_pq (u2r10_denB u2r10_hi_v2) (u2r10_NR u2r10_hi_v2) u2r10_hi_thn u2r10_hi_thd).allNonneg = true := by decide

private lemma kkK_eq_two_of_ge10 {r : ℕ} (hr : 10 ≤ r) : kkK r = 2 := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r'
  all_goals try omega
  simp [kkK]

private lemma u2r10_f1_alg {r v denB numR thn thd : ℝ}
    (hv : v ≠ 0) (hdenB : denB ≠ 0) (hthd : thd ≠ 0) :
    (2 * (2 * thd - thn) * thd - thn ^ 2) * (2 * numR) * (2 * v) +
      r * (2 * thd + thn + 2 * thd) * thd * (4 * v ^ 2 * denB) -
      2 * (r - 1) * (2 * v + 4) * denB * (2 * thd + thn) ^ 2 =
    2 * v * (2 * (v * denB)) * thd ^ 2 *
      (((2 - thn / thd) * 2 - (thn / thd) ^ 2) * (numR / (v * denB)) +
        r * (2 + thn / thd + 2) - (r - 1) * (v + 2) * ((2 + thn / thd) / v) ^ 2) := by
  field_simp; ring

private lemma kruskal_katona_caseA_u2_r10_lo {r : ℕ} (hr : 10 ≤ r) {v θ R : ℝ}
    (hv1 : 1 ≤ v) (hv_lo : v ≤ 3 / 2) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) = 1 + (r : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((2 + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((2 - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + 2) -
      ((r : ℝ) - 1) * (v + 2) * ((2 + θ) / v) ^ 2 := by
  have hv_pos : 0 < v := by linarith
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
  have hr2_nn : 0 ≤ (r : ℝ) - 2 := by linarith
  have hv2 : v ≤ 2 := by linarith
  have hv2_nn : 0 ≤ 2 - v := by linarith
  set R_0 : ℝ := (r : ℝ) - 10
  have hR0 : 0 ≤ R_0 := by dsimp [R_0]; linarith
  set denB_v : ℝ := 2 * v + ((r : ℝ) - 1)
  set numR_v : ℝ := ((r : ℝ) + 1) * (denB_v + 2 * ((r : ℝ) - 2) * (2 - v))
  set MR_v : ℝ := denB_v
  set DR_v : ℝ := v * MR_v
  have hdenB_pos : 0 < denB_v := by dsimp [denB_v]; linarith
  have hMR_pos : 0 < MR_v := hdenB_pos
  have hNR_pos : 0 < numR_v := by dsimp [numR_v]; positivity
  have hDR_pos : 0 < DR_v := mul_pos hv_pos hMR_pos
  have hRle : numR_v / DR_v ≤ R := by
    rw [hR]
    have hlin := kk_caseA_R_lin (by omega : 4 ≤ r) hv_pos hv2
    refine le_trans (le_of_eq ?_) hlin
    dsimp [numR_v, DR_v, MR_v, denB_v]
    have : (2 : ℝ) + (r : ℝ) - 1 = (r : ℝ) + 1 := by ring
    rw [this]
  set p := 3 - 2 * v
  set q := 2 * v - 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hpq1 : p + q = 1 := by dsimp [p, q]; ring
  have hv2_eq : 2 * v = 2 * p + 3 * q := by dsimp [p, q]; ring
  have hth_ub := kk_th_split0_of_lb (by omega : 2 ≤ r) (by norm_num : (0 : ℝ) < 2) hθ0 hNR_pos
    hDR_pos hRle hprod
  set N_R2 := 2 * numR_v
  set D_R2 := 2 * DR_v
  set T1_v := 25 * (r : ℝ) * N_R2
  set T2_v := 2 * ((r : ℝ) + 4) * ((r : ℝ) - 1) * D_R2
  set thn_v := ((r : ℝ) + 4) * D_R2 * (T1_v + T2_v)
  set thd_v := 5 * N_R2 * (T1_v + 2 * T2_v)
  have hT1_pos : 0 < T1_v := by dsimp [T1_v, N_R2]; positivity
  have hT2_pos : 0 < T2_v := by
    have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
    dsimp [T2_v, D_R2]; positivity
  have hthd_pos : 0 < thd_v := by dsimp [thd_v, N_R2]; positivity
  have hthn_pos : 0 < thn_v := by dsimp [thn_v, D_R2]; positivity
  have hθ_le : θ ≤ thn_v / thd_v := by
    dsimp only at hth_ub
    refine le_trans hth_ub (le_of_eq ?_)
    dsimp [thn_v, thd_v, T1_v, T2_v, N_R2, D_R2]
    have h4 : 2 * (2 : ℝ) + (r : ℝ) = (r : ℝ) + 4 := by ring
    have h5 : (2 * (2 : ℝ) + 1) = 5 := by norm_num
    rw [h4, h5, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have he_r : u2r10_r.eval R_0 0 p q = (r : ℝ) := by
    unfold u2r10_r; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [R_0]; ring
  have he_pq : u2r10_pq.eval R_0 0 p q = 1 := by
    unfold u2r10_pq; simp only [eval_pAdd, eval_pV2, eval_pV3]; exact hpq1
  have he_v2 : u2r10_lo_v2.eval R_0 0 p q = 2 * v := by
    unfold u2r10_lo_v2; simp only [eval_pAdd, eval_pScale, eval_pV2, eval_pV3, Int.cast_ofNat]; linarith [hv2_eq]
  have he_denB : (u2r10_denB u2r10_lo_v2).eval R_0 0 p q = denB_v := by
    unfold u2r10_denB
    simp only [eval_pAdd, eval_pMul, eval_pSub, eval_pConst, he_v2, he_r, he_pq, Int.cast_one]
    dsimp [denB_v]; ring
  have he_NR : (u2r10_NR u2r10_lo_v2).eval R_0 0 p q = N_R2 := by
    unfold u2r10_NR
    simp only [eval_pScale, eval_pMul, eval_pAdd, eval_pSub, eval_pConst, he_r, he_pq, he_denB, he_v2, Int.cast_ofNat, Int.cast_one]
    dsimp [N_R2, numR_v]; ring
  have he_DR : (u2r10_DR u2r10_lo_v2).eval R_0 0 p q = D_R2 := by
    unfold u2r10_DR
    simp only [eval_pMul, he_v2, he_denB]
    dsimp [D_R2, DR_v, MR_v]; ring
  have he_thn : u2r10_lo_thn.eval R_0 0 p q = thn_v := by
    unfold u2r10_lo_thn
    simp only [eval_pMul, eval_pAdd, eval_pScale, eval_pSub, eval_pConst, he_r, he_DR, he_NR, Int.cast_ofNat, Int.cast_one]
    dsimp [thn_v, T1_v, T2_v]; ring
  have he_thd : u2r10_lo_thd.eval R_0 0 p q = thd_v := by
    unfold u2r10_lo_thd
    simp only [eval_pScale, eval_pMul, eval_pAdd, eval_pSub, eval_pConst, he_r, he_DR, he_NR, Int.cast_ofNat, Int.cast_one]
    dsimp [thd_v, T1_v, T2_v]; ring
  have he_cR_poly : (u2r10_cR u2r10_lo_thn u2r10_lo_thd).eval R_0 0 p q =
      2 * (2 * thd_v - thn_v) * thd_v - thn_v ^ 2 := by
    unfold u2r10_cR
    simp only [eval_pSub, eval_pScale, eval_pMul, Int.cast_ofNat, he_thn, he_thd]
    ring
  have he_cR : (u2r10_cR u2r10_lo_thn u2r10_lo_thd).eval R_0 0 p q =
      thd_v ^ 2 * ((2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2) := by
    rw [he_cR_poly]; field_simp [hthd_pos.ne']
  have hcR_ev := IntPoly4.eval_nonneg_of_allNonneg hR0 le_rfl hp0 hq0 _ caseA_u2_r10_lo_cR
  have hf0_ev := IntPoly4.eval_nonneg_of_allNonneg hR0 le_rfl hp0 hq0 _ caseA_u2_r10_lo_f0
  have hf1_ev := IntPoly4.eval_nonneg_of_allNonneg hR0 le_rfl hp0 hq0 _ caseA_u2_r10_lo_f1
  have hcR_res : 0 ≤ (2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2 := by
    rw [he_cR] at hcR_ev
    exact nonneg_of_mul_nonneg_right hcR_ev (sq_pos_of_pos hthd_pos)
  have hf0_res : 0 ≤ 2 * 2 * (numR_v / DR_v) + (r : ℝ) * (2 + 2) -
      ((r : ℝ) - 1) * (v + 2) * (2 / v) ^ 2 := by
    have hev : (u2r10_f0 u2r10_r u2r10_lo_v2 u2r10_pq (u2r10_denB u2r10_lo_v2) (u2r10_NR u2r10_lo_v2)).eval R_0 0 p q =
        2 * v * D_R2 * (2 * 2 * (numR_v / DR_v) + (r : ℝ) * (2 + 2) -
          ((r : ℝ) - 1) * (v + 2) * (2 / v) ^ 2) := by
      unfold u2r10_f0
      simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, eval_pConst,
        he_r, he_pq, he_v2, he_denB, he_NR, Int.cast_ofNat, Int.cast_one]
      dsimp [D_R2, N_R2, DR_v, MR_v]
      field_simp [hv_pos.ne', hMR_pos.ne']; ring
    rw [hev] at hf0_ev
    exact nonneg_of_mul_nonneg_right hf0_ev (by dsimp [D_R2]; positivity)
  have hf1_res : 0 ≤ ((2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2) * (numR_v / DR_v) +
      (r : ℝ) * (2 + thn_v / thd_v + 2) - ((r : ℝ) - 1) * (v + 2) * ((2 + thn_v / thd_v) / v) ^ 2 := by
    have hev1 : (u2r10_f1 u2r10_r u2r10_lo_v2 u2r10_pq (u2r10_denB u2r10_lo_v2) (u2r10_NR u2r10_lo_v2) u2r10_lo_thn u2r10_lo_thd).eval R_0 0 p q =
        (2 * (2 * thd_v - thn_v) * thd_v - thn_v ^ 2) * N_R2 * (2 * v) +
        (r : ℝ) * (2 * thd_v + thn_v + 2 * thd_v) * thd_v * (4 * v ^ 2 * denB_v) -
        2 * ((r : ℝ) - 1) * (2 * v + 4) * denB_v * (2 * thd_v + thn_v) ^ 2 := by
      unfold u2r10_f1
      simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, eval_pConst,
        he_r, he_pq, he_v2, he_denB, he_NR, he_thn, he_thd, he_cR_poly, Int.cast_ofNat, Int.cast_one]
      ring
    have hev : (u2r10_f1 u2r10_r u2r10_lo_v2 u2r10_pq (u2r10_denB u2r10_lo_v2) (u2r10_NR u2r10_lo_v2) u2r10_lo_thn u2r10_lo_thd).eval R_0 0 p q =
        2 * v * D_R2 * thd_v ^ 2 * (((2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2) * (numR_v / DR_v) +
          (r : ℝ) * (2 + thn_v / thd_v + 2) - ((r : ℝ) - 1) * (v + 2) * ((2 + thn_v / thd_v) / v) ^ 2) := by
      rw [hev1]; dsimp [D_R2, N_R2, DR_v, MR_v]
      exact u2r10_f1_alg hv_pos.ne' hdenB_pos.ne' hthd_pos.ne'
    rw [hev] at hf1_ev
    exact nonneg_of_mul_nonneg_right hf1_ev (by dsimp [D_R2]; positivity)
  exact kk_caseA_from_rat (by linarith) (by norm_num) hv_pos (by linarith) hθ0 hθ_le
    (div_pos hthn_pos hthd_pos) (div_nonneg hNR_pos.le hDR_pos.le)
    hRle hcR_res hf0_res hf1_res

private lemma kruskal_katona_caseA_u2_r10_hi {r : ℕ} (hr : 10 ≤ r) {v θ R : ℝ}
    (hv_hi : 3 / 2 ≤ v) (hv2 : v ≤ 2) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) = 1 + (r : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((2 + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((2 - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + 2) -
      ((r : ℝ) - 1) * (v + 2) * ((2 + θ) / v) ^ 2 := by
  have hv_pos : 0 < v := by linarith
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
  have hr2_nn : 0 ≤ (r : ℝ) - 2 := by linarith
  have hv2_nn : 0 ≤ 2 - v := by linarith
  set R_0 : ℝ := (r : ℝ) - 10
  have hR0 : 0 ≤ R_0 := by dsimp [R_0]; linarith
  set denB_v : ℝ := 2 * v + ((r : ℝ) - 1)
  set numR_v : ℝ := ((r : ℝ) + 1) * (denB_v + 2 * ((r : ℝ) - 2) * (2 - v))
  set MR_v : ℝ := denB_v
  set DR_v : ℝ := v * MR_v
  have hdenB_pos : 0 < denB_v := by dsimp [denB_v]; linarith
  have hMR_pos : 0 < MR_v := hdenB_pos
  have hNR_pos : 0 < numR_v := by dsimp [numR_v]; positivity
  have hDR_pos : 0 < DR_v := mul_pos hv_pos hMR_pos
  have hRle : numR_v / DR_v ≤ R := by
    rw [hR]
    have hlin := kk_caseA_R_lin (by omega : 4 ≤ r) hv_pos hv2
    refine le_trans (le_of_eq ?_) hlin
    dsimp [numR_v, DR_v, MR_v, denB_v]
    have : (2 : ℝ) + (r : ℝ) - 1 = (r : ℝ) + 1 := by ring
    rw [this]
  set p := 4 - 2 * v
  set q := 2 * v - 3
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hpq1 : p + q = 1 := by dsimp [p, q]; ring
  have hv2_eq : 2 * v = 3 * p + 4 * q := by dsimp [p, q]; ring
  have hprod_le : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) ≤ 1 + (r : ℝ) / (2 * (numR_v / DR_v)) := by
    rw [hprod]
    have hpos_lb : 0 < numR_v / DR_v := div_pos hNR_pos hDR_pos
    have hdiv : (r : ℝ) / (2 * R) ≤ (r : ℝ) / (2 * (numR_v / DR_v)) :=
      div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (r : ℝ))
        (by positivity : 0 < 2 * (numR_v / DR_v)) (by linarith [hRle])
    linarith
  have hth_ub := th_2f_split01 (by omega : 3 ≤ r) hθ0 (div_pos hNR_pos hDR_pos) hprod_le
  set N_R2 := 2 * numR_v
  set D_R2 := 2 * DR_v
  set A1n_v := 17 * (r : ℝ) + 1
  set A1d_v := 6 * ((r : ℝ) + 5)
  set A2n_v := 11 * (r : ℝ) - 15
  set T1_v := 2 * A1n_v ^ 2 * N_R2
  set T2_v := A1d_v * A2n_v * ((r : ℝ) * D_R2)
  set thn_v := (r : ℝ) * A1d_v * D_R2 * (T1_v + T2_v)
  set thd_v := 2 * (A1n_v * N_R2 * (T1_v + 2 * T2_v))
  have hA2n_pos : 0 < A2n_v := by dsimp [A2n_v]; linarith
  have hA1n_pos : 0 < A1n_v := by dsimp [A1n_v]; positivity
  have hA1d_pos : 0 < A1d_v := by dsimp [A1d_v]; positivity
  have hT1_pos : 0 < T1_v := by dsimp [T1_v, N_R2]; positivity
  have hT2_pos : 0 < T2_v := by dsimp [T2_v, D_R2]; positivity
  have hthd_pos : 0 < thd_v := by dsimp [thd_v, N_R2]; positivity
  have hthn_pos : 0 < thn_v := by dsimp [thn_v, D_R2]; positivity
  have hθ_le : θ ≤ thn_v / thd_v := by
    refine le_trans hth_ub (le_of_eq ?_)
    dsimp [thn_v, thd_v, T1_v, T2_v, A1n_v, A1d_v, A2n_v, N_R2, D_R2]
    have hd1 : 0 < (17 * (r : ℝ) + 1) ^ 2 * (2 * (numR_v / DR_v)) + 12 * ((r : ℝ) + 5) * (11 * (r : ℝ) - 15) * (r : ℝ) := by
      have : 0 < numR_v / DR_v := div_pos hNR_pos hDR_pos
      positivity
    rw [div_eq_div_iff (by positivity) hthd_pos.ne']
    field_simp [hDR_pos.ne', hNR_pos.ne']
    ring
  have he_r : u2r10_r.eval R_0 0 p q = (r : ℝ) := by
    unfold u2r10_r; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [R_0]; ring
  have he_pq : u2r10_pq.eval R_0 0 p q = 1 := by
    unfold u2r10_pq; simp only [eval_pAdd, eval_pV2, eval_pV3]; exact hpq1
  have he_v2 : u2r10_hi_v2.eval R_0 0 p q = 2 * v := by
    unfold u2r10_hi_v2; simp only [eval_pAdd, eval_pScale, eval_pV2, eval_pV3, Int.cast_ofNat]; linarith [hv2_eq]
  have he_denB : (u2r10_denB u2r10_hi_v2).eval R_0 0 p q = denB_v := by
    unfold u2r10_denB
    simp only [eval_pAdd, eval_pMul, eval_pSub, eval_pConst, he_v2, he_r, he_pq, Int.cast_one]
    dsimp [denB_v]; ring
  have he_NR : (u2r10_NR u2r10_hi_v2).eval R_0 0 p q = N_R2 := by
    unfold u2r10_NR
    simp only [eval_pScale, eval_pMul, eval_pAdd, eval_pSub, eval_pConst, he_r, he_pq, he_denB, he_v2, Int.cast_ofNat, Int.cast_one]
    dsimp [N_R2, numR_v]; ring
  have he_DR : (u2r10_DR u2r10_hi_v2).eval R_0 0 p q = D_R2 := by
    unfold u2r10_DR
    simp only [eval_pMul, he_v2, he_denB]
    dsimp [D_R2, DR_v, MR_v]; ring
  have he_thn : u2r10_hi_thn.eval R_0 0 p q = thn_v := by
    unfold u2r10_hi_thn
    simp only [eval_pMul, eval_pAdd, eval_pScale, eval_pSub, eval_pConst, he_r, he_DR, he_NR, Int.cast_ofNat, Int.cast_one]
    dsimp [thn_v, T1_v, T2_v, A1n_v, A1d_v, A2n_v]; ring
  have he_thd : u2r10_hi_thd.eval R_0 0 p q = thd_v := by
    unfold u2r10_hi_thd
    simp only [eval_pScale, eval_pMul, eval_pAdd, eval_pSub, eval_pConst, he_r, he_DR, he_NR, Int.cast_ofNat, Int.cast_one]
    dsimp [thd_v, T1_v, T2_v, A1n_v, A1d_v, A2n_v]; ring
  have he_cR_poly : (u2r10_cR u2r10_hi_thn u2r10_hi_thd).eval R_0 0 p q =
      2 * (2 * thd_v - thn_v) * thd_v - thn_v ^ 2 := by
    unfold u2r10_cR
    simp only [eval_pSub, eval_pScale, eval_pMul, Int.cast_ofNat, he_thn, he_thd]
    ring
  have he_cR : (u2r10_cR u2r10_hi_thn u2r10_hi_thd).eval R_0 0 p q =
      thd_v ^ 2 * ((2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2) := by
    rw [he_cR_poly]; field_simp [hthd_pos.ne']
  have hcR_ev := IntPoly4.eval_nonneg_of_allNonneg hR0 le_rfl hp0 hq0 _ caseA_u2_r10_hi_cR
  have hf0_ev := IntPoly4.eval_nonneg_of_allNonneg hR0 le_rfl hp0 hq0 _ caseA_u2_r10_hi_f0
  have hf1_ev := IntPoly4.eval_nonneg_of_allNonneg hR0 le_rfl hp0 hq0 _ caseA_u2_r10_hi_f1
  have hcR_res : 0 ≤ (2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2 := by
    rw [he_cR] at hcR_ev
    exact nonneg_of_mul_nonneg_right hcR_ev (sq_pos_of_pos hthd_pos)
  have hf0_res : 0 ≤ 2 * 2 * (numR_v / DR_v) + (r : ℝ) * (2 + 2) -
      ((r : ℝ) - 1) * (v + 2) * (2 / v) ^ 2 := by
    have hev : (u2r10_f0 u2r10_r u2r10_hi_v2 u2r10_pq (u2r10_denB u2r10_hi_v2) (u2r10_NR u2r10_hi_v2)).eval R_0 0 p q =
        2 * v * D_R2 * (2 * 2 * (numR_v / DR_v) + (r : ℝ) * (2 + 2) -
          ((r : ℝ) - 1) * (v + 2) * (2 / v) ^ 2) := by
      unfold u2r10_f0
      simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, eval_pConst,
        he_r, he_pq, he_v2, he_denB, he_NR, Int.cast_ofNat, Int.cast_one]
      dsimp [D_R2, N_R2, DR_v, MR_v]
      field_simp [hv_pos.ne', hMR_pos.ne']; ring
    rw [hev] at hf0_ev
    exact nonneg_of_mul_nonneg_right hf0_ev (by dsimp [D_R2]; positivity)
  have hf1_res : 0 ≤ ((2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2) * (numR_v / DR_v) +
      (r : ℝ) * (2 + thn_v / thd_v + 2) - ((r : ℝ) - 1) * (v + 2) * ((2 + thn_v / thd_v) / v) ^ 2 := by
    have hev1 : (u2r10_f1 u2r10_r u2r10_hi_v2 u2r10_pq (u2r10_denB u2r10_hi_v2) (u2r10_NR u2r10_hi_v2) u2r10_hi_thn u2r10_hi_thd).eval R_0 0 p q =
        (2 * (2 * thd_v - thn_v) * thd_v - thn_v ^ 2) * N_R2 * (2 * v) +
        (r : ℝ) * (2 * thd_v + thn_v + 2 * thd_v) * thd_v * (4 * v ^ 2 * denB_v) -
        2 * ((r : ℝ) - 1) * (2 * v + 4) * denB_v * (2 * thd_v + thn_v) ^ 2 := by
      unfold u2r10_f1
      simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, eval_pConst,
        he_r, he_pq, he_v2, he_denB, he_NR, he_thn, he_thd, he_cR_poly, Int.cast_ofNat, Int.cast_one]
      ring
    have hev : (u2r10_f1 u2r10_r u2r10_hi_v2 u2r10_pq (u2r10_denB u2r10_hi_v2) (u2r10_NR u2r10_hi_v2) u2r10_hi_thn u2r10_hi_thd).eval R_0 0 p q =
        2 * v * D_R2 * thd_v ^ 2 * (((2 - thn_v / thd_v) * 2 - (thn_v / thd_v) ^ 2) * (numR_v / DR_v) +
          (r : ℝ) * (2 + thn_v / thd_v + 2) - ((r : ℝ) - 1) * (v + 2) * ((2 + thn_v / thd_v) / v) ^ 2) := by
      rw [hev1]; dsimp [D_R2, N_R2, DR_v, MR_v]
      exact u2r10_f1_alg hv_pos.ne' hdenB_pos.ne' hthd_pos.ne'
    rw [hev] at hf1_ev
    exact nonneg_of_mul_nonneg_right hf1_ev (by dsimp [D_R2]; positivity)
  exact kk_caseA_from_rat (by linarith) (by norm_num) hv_pos (by linarith) hθ0 hθ_le
    (div_pos hthn_pos hthd_pos) (div_nonneg hNR_pos.le hDR_pos.le)
    hRle hcR_res hf0_res hf1_res

private lemma kruskal_katona_caseA_u2_r10 {r : ℕ} (hr : 10 ≤ r) {v θ R : ℝ}
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) = 1 + (r : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((2 + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + θ) / v) ^ 2 := by
  have hK : kkK r = 2 := kkK_eq_two_of_ge10 hr
  have hKp : kkK (r - 1) ≤ 2 := kkK_le_two (r - 1)
  have hv_pos : 0 < v := by linarith
  have hsuff : 0 ≤ ((2 - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + 2) -
      ((r : ℝ) - 1) * (v + 2) * ((2 + θ) / v) ^ 2 := by
    rcases le_or_gt v (3 / 2) with hv_lo | hv_hi
    · exact kruskal_katona_caseA_u2_r10_lo hr hv1 hv_lo hθ0 hprod hR
    · exact kruskal_katona_caseA_u2_r10_hi hr hv_hi.le hv2 hθ0 hprod hR
  rw [hK]
  have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have h1 : ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + θ) / v) ^ 2 ≤ ((r : ℝ) - 1) * (v + 2) * ((2 + θ) / v) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) hr1_nn
  linarith

/-! ##### Subcases A3–A6: `u ≥ 3` (`r = 4`, `r = 5`, `r = 6..9`, `r ≥ 10`) -/

private def u3_hi_v : IntPoly4 := pAdd pV0 (pConst 3)
private def u3_hi_D : IntPoly4 := pV1
private def u3_hi_u : IntPoly4 := pAdd u3_hi_v u3_hi_D

private def u3_lo_u : IntPoly4 := pAdd pV0 (pConst 3)
private def u3_lo_v : IntPoly4 := pAdd pV2 (pScale 3 pV3)
private def u3_lo_pq : IntPoly4 := pAdd pV2 pV3
private def u3_lo_D : IntPoly4 := pSub (pMul u3_lo_u u3_lo_pq) u3_lo_v

private def u3_r4_NR (u pq : IntPoly4) : IntPoly4 :=
  pMul (pAdd u (pConst 1)) (pMul (pAdd u (pConst 2)) (pMul (pAdd u (pConst 3)) (pMul pq (pMul pq pq))))

private def u3_r4_MR (v pq : IntPoly4) : IntPoly4 :=
  pMul (pAdd v pq) (pAdd v (pScale 2 pq))

private def u3_r5_NR (u v D pq : IntPoly4) : IntPoly4 :=
  let denB := pAdd v (pScale 2 pq)
  let vp3 := pAdd v (pScale 3 pq)
  let vp3_sq := pMul vp3 vp3
  pMul (pMul (pAdd u (pConst 4)) pq)
       (pAdd (pMul denB vp3_sq) (pAdd (pScale 3 (pMul D vp3_sq)) (pScale 3 (pMul denB (pMul D D)))))

private def u3_r5_MR (v pq : IntPoly4) : IntPoly4 :=
  let denB := pAdd v (pScale 2 pq)
  let vp3 := pAdd v (pScale 3 pq)
  pMul denB (pMul vp3 vp3)

private def u3_lin_NR (r u v D pq : IntPoly4) : IntPoly4 :=
  let denB := pAdd (pAdd v v) (pMul (pSub r (pConst 1)) pq)
  pMul (pMul (pSub (pAdd u r) (pConst 1)) pq)
       (pAdd denB (pScale 2 (pMul (pSub r (pConst 2)) D)))

private def u3_lin_MR (r v pq : IntPoly4) : IntPoly4 :=
  pAdd (pAdd v v) (pMul (pSub r (pConst 1)) pq)

private def u3_thn (r u NR DR : IntPoly4) : IntPoly4 :=
  let twoup1 := pAdd (pScale 2 u) (pConst 1)
  let twoupr := pAdd (pScale 2 u) r
  let T1 := pMul r (pMul (pMul twoup1 twoup1) NR)
  let T2 := pScale 2 (pMul (pSub r (pConst 1)) (pMul twoupr DR))
  pMul twoupr (pMul DR (pAdd T1 T2))

private def u3_thd (r u NR DR : IntPoly4) : IntPoly4 :=
  let twoup1 := pAdd (pScale 2 u) (pConst 1)
  let twoupr := pAdd (pScale 2 u) r
  let T1 := pMul r (pMul (pMul twoup1 twoup1) NR)
  let T2 := pScale 2 (pMul (pSub r (pConst 1)) (pMul twoupr DR))
  pMul twoup1 (pMul NR (pAdd T1 (pScale 2 T2)))

private def u3_cR (u thn thd : IntPoly4) (Kn : ℤ) : IntPoly4 :=
  pSub (pMul (pSub (pScale Kn thd) (pScale 100 thn)) (pMul u thd)) (pScale 100 (pMul thn thn))

private def u3_f0 (r u v pq NR MR : IntPoly4) (Kn Kpn : ℤ) : IntPoly4 :=
  pSub (pAdd (pScale Kn (pMul (pMul u NR) v))
             (pMul r (pMul (pAdd (pScale 100 u) (pConst Kn)) (pMul MR (pMul v v)))))
       (pMul (pSub r (pConst 1)) (pMul (pAdd (pScale 100 v) (pScale Kpn pq)) (pMul MR (pMul (pMul u u) pq))))

private def u3_f1 (r u v pq NR MR thn thd : IntPoly4) (Kn Kpn : ℤ) : IntPoly4 :=
  let uth := pAdd (pMul u thd) thn
  let cR := u3_cR u thn thd Kn
  pSub (pAdd (pMul (pMul cR NR) v)
             (pMul r (pMul (pAdd (pScale 100 uth) (pScale Kn thd)) (pMul thd (pMul MR (pMul v v))))))
       (pMul (pSub r (pConst 1)) (pMul (pAdd (pScale 100 v) (pScale Kpn pq)) (pMul MR (pMul (pMul uth uth) pq))))

private lemma u3_cR_alg {u thn thd Kn : ℝ} (hthd : thd ≠ 0) :
    ((Kn * thd - 100 * thn) * (u * thd) - 100 * thn ^ 2) =
      100 * thd ^ 2 * ((Kn / 100 - thn / thd) * u - (thn / thd) ^ 2) := by
  field_simp

private lemma u3_f0_alg {r u v NR MR Kn Kpn : ℝ} (hv : v ≠ 0) (hMR : MR ≠ 0) :
    Kn * (u * NR * v) + r * (100 * u + Kn) * (MR * v ^ 2) -
      (r - 1) * (100 * v + Kpn) * (MR * u ^ 2) =
    100 * v * (v * MR) * (Kn / 100 * u * (NR / (v * MR)) + r * (u + Kn / 100) -
      (r - 1) * (v + Kpn / 100) * (u / v) ^ 2) := by
  field_simp

private lemma u3_f1_alg {r u v NR MR thn thd Kn Kpn : ℝ}
    (hv : v ≠ 0) (hMR : MR ≠ 0) (hthd : thd ≠ 0) :
    ((Kn * thd - 100 * thn) * (u * thd) - 100 * thn ^ 2) * NR * v +
      r * (100 * (u * thd + thn) + Kn * thd) * thd * (MR * v ^ 2) -
      (r - 1) * (100 * v + Kpn) * (MR * (u * thd + thn) ^ 2) =
    100 * v * (v * MR) * thd ^ 2 *
      (((Kn / 100 - thn / thd) * u - (thn / thd) ^ 2) * (NR / (v * MR)) +
        r * (u + thn / thd + Kn / 100) -
        (r - 1) * (v + Kpn / 100) * ((u + thn / thd) / v) ^ 2) := by
  field_simp

private lemma kk_th_1f_of_lb {r : ℕ} (hr : 1 ≤ r) {u θ R N_R D_R : ℝ}
    (hu : 0 < u) (hθ : 0 ≤ θ) (hN : 0 < N_R) (hD : 0 < D_R)
    (hRle : N_R / D_R ≤ R)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) = 1 + (r : ℝ) / (u * R)) :
    θ ≤ (2 * u + (r : ℝ) - 1) * D_R / (2 * u * N_R) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 := prod_one_add_ge_one_add_sum r (fun j => θ / (u + (j : ℝ))) (fun j _ => by positivity)
  have hsum := sum_inv_ge_am_hm r hr (w := u) hu
  have hfact : ∑ j ∈ Finset.range r, θ / (u + (j : ℝ)) =
      θ * ∑ j ∈ Finset.range r, (1 / (u + (j : ℝ))) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have hRlb : 0 < N_R / D_R := div_pos hN hD
  have hlb : 1 + θ * (r : ℝ) / (u + ((r : ℝ) - 1) / 2) ≤ 1 + (r : ℝ) / (u * (N_R / D_R)) := by
    have hm := mul_le_mul_of_nonneg_left hsum hθ
    rw [← hfact, ← mul_div_assoc] at hm
    have hdiv : (r : ℝ) / (u * R) ≤ (r : ℝ) / (u * (N_R / D_R)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hu hRlb)
        (mul_le_mul_of_nonneg_left hRle hu.le)
    linarith [h1, hprod]
  have hpos1 : (0 : ℝ) < (r : ℝ) := by positivity
  have hpos2 : 0 < u + ((r : ℝ) - 1) / 2 := by linarith
  have hcancel : θ / (u + ((r : ℝ) - 1) / 2) ≤ 1 / (u * (N_R / D_R)) := by
    have hlin : θ * (r : ℝ) / (u + ((r : ℝ) - 1) / 2) ≤ (r : ℝ) / (u * (N_R / D_R)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hpos1.le)
    have hr0 : (r : ℝ) ≠ 0 := hpos1.ne'
    have h1' : (r : ℝ)⁻¹ * (θ * (r : ℝ) / (u + ((r : ℝ) - 1) / 2)) = θ / (u + ((r : ℝ) - 1) / 2) := by
      field_simp
    have h2' : (r : ℝ)⁻¹ * ((r : ℝ) / (u * (N_R / D_R))) = 1 / (u * (N_R / D_R)) := by
      field_simp
    linarith [hmul]
  rw [div_le_div_iff₀ hpos2 (mul_pos hu hRlb)] at hcancel
  rw [le_div_iff₀ (by positivity)]
  have h1' : θ * (2 * u * N_R) = 2 * D_R * (θ * (u * (N_R / D_R))) := by field_simp [hD.ne']
  have h2' : 1 * (u + ((r : ℝ) - 1) / 2) * (2 * D_R) = (2 * u + (r : ℝ) - 1) * D_R := by ring
  nlinarith [mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℝ) ≤ 2 * D_R)]

private lemma u3_thn_eval {r_p u_p NR_p DR_p : IntPoly4} {a0 a1 a2 a3 r_v u_v NR_v DR_v : ℝ}
    (hr : r_p.eval a0 a1 a2 a3 = r_v) (hu : u_p.eval a0 a1 a2 a3 = u_v)
    (hNR : NR_p.eval a0 a1 a2 a3 = NR_v) (hDR : DR_p.eval a0 a1 a2 a3 = DR_v) :
    (u3_thn r_p u_p NR_p DR_p).eval a0 a1 a2 a3 =
      (2 * u_v + r_v) * DR_v * (r_v * (2 * u_v + 1) ^ 2 * NR_v + 2 * (r_v - 1) * (2 * u_v + r_v) * DR_v) := by
  unfold u3_thn
  simp only [eval_pAdd, eval_pSub, eval_pScale, eval_pMul, eval_pConst, Int.cast_ofNat, Int.cast_one,
    hr, hu, hNR, hDR]
  ring

private lemma u3_thd_eval {r_p u_p NR_p DR_p : IntPoly4} {a0 a1 a2 a3 r_v u_v NR_v DR_v : ℝ}
    (hr : r_p.eval a0 a1 a2 a3 = r_v) (hu : u_p.eval a0 a1 a2 a3 = u_v)
    (hNR : NR_p.eval a0 a1 a2 a3 = NR_v) (hDR : DR_p.eval a0 a1 a2 a3 = DR_v) :
    (u3_thd r_p u_p NR_p DR_p).eval a0 a1 a2 a3 =
      (2 * u_v + 1) * NR_v * (r_v * (2 * u_v + 1) ^ 2 * NR_v + 2 * (2 * (r_v - 1) * (2 * u_v + r_v) * DR_v)) := by
  unfold u3_thd
  simp only [eval_pAdd, eval_pSub, eval_pScale, eval_pMul, eval_pConst, Int.cast_ofNat, Int.cast_one,
    hr, hu, hNR, hDR]
  ring

private lemma u3_cR_eval {u_p thn_p thd_p : IntPoly4} (Kn : ℤ) {a0 a1 a2 a3 u_v thn_v thd_v : ℝ}
    (hu : u_p.eval a0 a1 a2 a3 = u_v) (hn : thn_p.eval a0 a1 a2 a3 = thn_v)
    (hd : thd_p.eval a0 a1 a2 a3 = thd_v) :
    (u3_cR u_p thn_p thd_p Kn).eval a0 a1 a2 a3 =
      ((Kn : ℝ) * thd_v - 100 * thn_v) * (u_v * thd_v) - 100 * thn_v ^ 2 := by
  unfold u3_cR
  simp only [eval_pSub, eval_pMul, eval_pScale, Int.cast_ofNat, hu, hn, hd]
  ring

private lemma u3_f0_eval {r_p u_p v_p pq_p NR_p MR_p : IntPoly4} (Kn Kpn : ℤ)
    {a0 a1 a2 a3 r_v u_v v_v NR_v MR_v : ℝ}
    (hr : r_p.eval a0 a1 a2 a3 = r_v) (hu : u_p.eval a0 a1 a2 a3 = u_v)
    (hv : v_p.eval a0 a1 a2 a3 = v_v) (hpq : pq_p.eval a0 a1 a2 a3 = 1)
    (hNR : NR_p.eval a0 a1 a2 a3 = NR_v) (hMR : MR_p.eval a0 a1 a2 a3 = MR_v) :
    (u3_f0 r_p u_p v_p pq_p NR_p MR_p Kn Kpn).eval a0 a1 a2 a3 =
      (Kn : ℝ) * (u_v * NR_v * v_v) + r_v * (100 * u_v + (Kn : ℝ)) * (MR_v * v_v ^ 2) -
        (r_v - 1) * (100 * v_v + (Kpn : ℝ)) * (MR_v * u_v ^ 2) := by
  unfold u3_f0
  simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, eval_pConst, Int.cast_ofNat, Int.cast_one,
    hr, hu, hv, hpq, hNR, hMR]
  ring

private lemma u3_f1_eval {r_p u_p v_p pq_p NR_p MR_p thn_p thd_p : IntPoly4} (Kn Kpn : ℤ)
    {a0 a1 a2 a3 r_v u_v v_v NR_v MR_v thn_v thd_v : ℝ}
    (hr : r_p.eval a0 a1 a2 a3 = r_v) (hu : u_p.eval a0 a1 a2 a3 = u_v)
    (hv : v_p.eval a0 a1 a2 a3 = v_v) (hpq : pq_p.eval a0 a1 a2 a3 = 1)
    (hNR : NR_p.eval a0 a1 a2 a3 = NR_v) (hMR : MR_p.eval a0 a1 a2 a3 = MR_v)
    (hn : thn_p.eval a0 a1 a2 a3 = thn_v) (hd : thd_p.eval a0 a1 a2 a3 = thd_v) :
    (u3_f1 r_p u_p v_p pq_p NR_p MR_p thn_p thd_p Kn Kpn).eval a0 a1 a2 a3 =
      (((Kn : ℝ) * thd_v - 100 * thn_v) * (u_v * thd_v) - 100 * thn_v ^ 2) * NR_v * v_v +
        r_v * (100 * (u_v * thd_v + thn_v) + (Kn : ℝ) * thd_v) * thd_v * (MR_v * v_v ^ 2) -
        (r_v - 1) * (100 * v_v + (Kpn : ℝ)) * (MR_v * (u_v * thd_v + thn_v) ^ 2) := by
  have hcR := u3_cR_eval (u_p := u_p) (thn_p := thn_p) (thd_p := thd_p) Kn hu hn hd
  unfold u3_f1
  simp only [eval_pSub, eval_pAdd, eval_pScale, eval_pMul, eval_pConst, Int.cast_ofNat, Int.cast_one,
    hr, hu, hv, hpq, hNR, hMR, hn, hd, hcR]
  ring

/- Check certificates for r=4, r=5, r=6..9, r>=10 -/
private def u3_1f_thn (r u DR : IntPoly4) : IntPoly4 :=
  pMul (pSub (pAdd (pScale 2 u) r) (pConst 1)) DR

private def u3_1f_thd (u NR : IntPoly4) : IntPoly4 :=
  pScale 2 (pMul u NR)

private def u3_s_thd (r u pq : IntPoly4) : IntPoly4 :=
  pScale 2 (pMul u (pMul (pSub (pAdd u r) (pConst 1)) pq))

private lemma u3_1f_thn_eval {r_p u_p DR_p : IntPoly4} {a0 a1 a2 a3 r_v u_v DR_v : ℝ}
    (hr : r_p.eval a0 a1 a2 a3 = r_v) (hu : u_p.eval a0 a1 a2 a3 = u_v)
    (hDR : DR_p.eval a0 a1 a2 a3 = DR_v) :
    (u3_1f_thn r_p u_p DR_p).eval a0 a1 a2 a3 = (2 * u_v + r_v - 1) * DR_v := by
  unfold u3_1f_thn
  simp only [eval_pMul, eval_pSub, eval_pAdd, eval_pScale, eval_pConst, Int.cast_ofNat, Int.cast_one,
    hr, hu, hDR]

private lemma u3_1f_thd_eval {u_p NR_p : IntPoly4} {a0 a1 a2 a3 u_v NR_v : ℝ}
    (hu : u_p.eval a0 a1 a2 a3 = u_v) (hNR : NR_p.eval a0 a1 a2 a3 = NR_v) :
    (u3_1f_thd u_p NR_p).eval a0 a1 a2 a3 = 2 * u_v * NR_v := by
  unfold u3_1f_thd
  simp only [eval_pScale, eval_pMul, Int.cast_ofNat, hu, hNR]; ring

private lemma u3_s_thn_eval {r_p u_p v_p : IntPoly4} {a0 a1 a2 a3 r_v u_v v_v : ℝ}
    (hr : r_p.eval a0 a1 a2 a3 = r_v) (hu : u_p.eval a0 a1 a2 a3 = u_v) (hv : v_p.eval a0 a1 a2 a3 = v_v) :
    (u3_1f_thn r_p u_p v_p).eval a0 a1 a2 a3 = v_v * (2 * u_v + r_v - 1) := by
  unfold u3_1f_thn
  simp only [eval_pMul, eval_pSub, eval_pAdd, eval_pScale, eval_pConst, Int.cast_ofNat, Int.cast_one,
    hr, hu, hv]; ring

private lemma u3_s_thd_eval {r_p u_p pq_p : IntPoly4} {a0 a1 a2 a3 r_v u_v : ℝ}
    (hr : r_p.eval a0 a1 a2 a3 = r_v) (hu : u_p.eval a0 a1 a2 a3 = u_v) (hpq : pq_p.eval a0 a1 a2 a3 = 1) :
    (u3_s_thd r_p u_p pq_p).eval a0 a1 a2 a3 = 2 * u_v * (u_v + r_v - 1) := by
  unfold u3_s_thd
  simp only [eval_pScale, eval_pMul, eval_pSub, eval_pAdd, eval_pConst, Int.cast_ofNat, Int.cast_one,
    hr, hu, hpq]; ring

private lemma u3_r4_hi_f0_cert : (u3_f0 (pConst 4) u3_hi_u u3_hi_v (pConst 1)
    (u3_r4_NR u3_hi_u (pConst 1)) (u3_r4_MR u3_hi_v (pConst 1)) 85 62).allNonneg = true := by decide
private lemma u3_r4_hi_f1_cert : (let NR := u3_r4_NR u3_hi_u (pConst 1)
    let MR := u3_r4_MR u3_hi_v (pConst 1)
    let DR := pMul u3_hi_v MR
    u3_f1 (pConst 4) u3_hi_u u3_hi_v (pConst 1) NR MR
      (u3_1f_thn (pConst 4) u3_hi_u DR) (u3_1f_thd u3_hi_u NR) 85 62).allNonneg = true := by decide
private lemma u3_r4_lo_f0_cert : (u3_f0 (pConst 4) u3_lo_u u3_lo_v u3_lo_pq
    (u3_r4_NR u3_lo_u u3_lo_pq) (u3_r4_MR u3_lo_v u3_lo_pq) 85 62).allNonneg = true := by decide
private lemma u3_r4_lo_f1_cert : (let NR := u3_r4_NR u3_lo_u u3_lo_pq
    let MR := u3_r4_MR u3_lo_v u3_lo_pq
    let DR := pMul u3_lo_v MR
    u3_f1 (pConst 4) u3_lo_u u3_lo_v u3_lo_pq NR MR
      (u3_1f_thn (pConst 4) u3_lo_u DR) (u3_1f_thd u3_lo_u NR) 85 62).allNonneg = true := by decide

private lemma u3_r5_hi_cR_cert : (let NR := u3_r5_NR u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let DR := pMul u3_hi_v (u3_r5_MR u3_hi_v (pConst 1))
    u3_cR u3_hi_u (u3_1f_thn (pConst 5) u3_hi_u DR) (u3_1f_thd u3_hi_u NR) 115).allNonneg = true := by decide
private lemma u3_r5_hi_f0_cert : (u3_f0 (pConst 5) u3_hi_u u3_hi_v (pConst 1)
    (u3_r5_NR u3_hi_u u3_hi_v u3_hi_D (pConst 1)) (u3_r5_MR u3_hi_v (pConst 1)) 115 85).allNonneg = true := by decide
private lemma u3_r5_hi_f1_cert : (let NR := u3_r5_NR u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let MR := u3_r5_MR u3_hi_v (pConst 1)
    let DR := pMul u3_hi_v MR
    u3_f1 (pConst 5) u3_hi_u u3_hi_v (pConst 1) NR MR
      (u3_1f_thn (pConst 5) u3_hi_u DR) (u3_1f_thd u3_hi_u NR) 115 85).allNonneg = true := by decide
private lemma u3_r5_lo_cR_cert : (let NR := u3_r5_NR u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let DR := pMul u3_lo_v (u3_r5_MR u3_lo_v u3_lo_pq)
    u3_cR u3_lo_u (u3_1f_thn (pConst 5) u3_lo_u DR) (u3_1f_thd u3_lo_u NR) 115).allNonneg = true := by decide
private lemma u3_r5_lo_f0_cert : (u3_f0 (pConst 5) u3_lo_u u3_lo_v u3_lo_pq
    (u3_r5_NR u3_lo_u u3_lo_v u3_lo_D u3_lo_pq) (u3_r5_MR u3_lo_v u3_lo_pq) 115 85).allNonneg = true := by decide
private lemma u3_r5_lo_f1_cert : (let NR := u3_r5_NR u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let MR := u3_r5_MR u3_lo_v u3_lo_pq
    let DR := pMul u3_lo_v MR
    u3_f1 (pConst 5) u3_lo_u u3_lo_v u3_lo_pq NR MR
      (u3_1f_thn (pConst 5) u3_lo_u DR) (u3_1f_thd u3_lo_u NR) 115 85).allNonneg = true := by decide

private def u3_r10_u3_r : IntPoly4 := pAdd pV0 (pConst 10)
private def u3_r10_u3_u : IntPoly4 := pConst 3
private def u3_r10_u3_v : IntPoly4 := pAdd pV2 (pScale 3 pV3)
private def u3_r10_u3_pq : IntPoly4 := pAdd pV2 pV3
private def u3_r10_u3_D : IntPoly4 := pSub (pScale 3 u3_r10_u3_pq) u3_r10_u3_v

private lemma u3_r10_u3_cR_cert :
    (u3_cR u3_r10_u3_u (u3_1f_thn u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v)
      (u3_s_thd u3_r10_u3_r u3_r10_u3_u u3_r10_u3_pq) 200).allNonneg = true := by decide
private lemma u3_r10_u3_f0_cert : (u3_f0 u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v u3_r10_u3_pq
    (u3_lin_NR u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v u3_r10_u3_D u3_r10_u3_pq)
    (u3_lin_MR u3_r10_u3_r u3_r10_u3_v u3_r10_u3_pq) 200 200).allNonneg = true := by decide
private lemma u3_r10_u3_f1_cert : (let NR := u3_lin_NR u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v u3_r10_u3_D u3_r10_u3_pq
    let MR := u3_lin_MR u3_r10_u3_r u3_r10_u3_v u3_r10_u3_pq
    u3_f1 u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v u3_r10_u3_pq NR MR
      (u3_1f_thn u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v)
      (u3_s_thd u3_r10_u3_r u3_r10_u3_u u3_r10_u3_pq) 200 200).allNonneg = true := by decide

private def u4_r10_hi_r : IntPoly4 := pAdd pV0 (pConst 10)
private def u4_r10_hi_v : IntPoly4 := pAdd pV1 (pConst 4)
private def u4_r10_hi_D : IntPoly4 := pV2
private def u4_r10_hi_u : IntPoly4 := pAdd u4_r10_hi_v u4_r10_hi_D

private def u4_r10_lo_u : IntPoly4 := pAdd pV0 (pConst 4)
private def u4_r10_lo_r : IntPoly4 := pAdd pV1 (pConst 10)
private def u4_r10_lo_v : IntPoly4 := pAdd pV2 (pScale 4 pV3)
private def u4_r10_lo_pq : IntPoly4 := pAdd pV2 pV3
private def u4_r10_lo_D : IntPoly4 := pSub (pMul u4_r10_lo_u u4_r10_lo_pq) u4_r10_lo_v

private lemma u4_r10_hi_cR_cert :
    (u3_cR u4_r10_hi_u (u3_1f_thn u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v)
      (u3_s_thd u4_r10_hi_r u4_r10_hi_u (pConst 1)) 200).allNonneg = true := by decide
private lemma u4_r10_hi_f0_cert : (u3_f0 u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v (pConst 1)
    (u3_lin_NR u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v u4_r10_hi_D (pConst 1))
    (u3_lin_MR u4_r10_hi_r u4_r10_hi_v (pConst 1)) 200 200).allNonneg = true := by decide
private lemma u4_r10_hi_f1_cert : (let NR := u3_lin_NR u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v u4_r10_hi_D (pConst 1)
    let MR := u3_lin_MR u4_r10_hi_r u4_r10_hi_v (pConst 1)
    u3_f1 u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v (pConst 1) NR MR
      (u3_1f_thn u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v)
      (u3_s_thd u4_r10_hi_r u4_r10_hi_u (pConst 1)) 200 200).allNonneg = true := by decide
private lemma u4_r10_lo_cR_cert :
    (u3_cR u4_r10_lo_u (u3_1f_thn u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v)
      (u3_s_thd u4_r10_lo_r u4_r10_lo_u u4_r10_lo_pq) 200).allNonneg = true := by decide
private lemma u4_r10_lo_f0_cert : (u3_f0 u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v u4_r10_lo_pq
    (u3_lin_NR u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v u4_r10_lo_D u4_r10_lo_pq)
    (u3_lin_MR u4_r10_lo_r u4_r10_lo_v u4_r10_lo_pq) 200 200).allNonneg = true := by decide
private lemma u4_r10_lo_f1_cert : (let NR := u3_lin_NR u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v u4_r10_lo_D u4_r10_lo_pq
    let MR := u3_lin_MR u4_r10_lo_r u4_r10_lo_v u4_r10_lo_pq
    u3_f1 u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v u4_r10_lo_pq NR MR
      (u3_1f_thn u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v)
      (u3_s_thd u4_r10_lo_r u4_r10_lo_u u4_r10_lo_pq) 200 200).allNonneg = true := by decide

private lemma u3_finish_exact_gen {r : ℕ} (hr4 : 4 ≤ r) (Kn Kpn : ℤ)
    (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100)
    {u v θ R NR MR thn thd : ℝ} (_hu : 0 < u) (hv : 0 < v) (hθ0 : 0 ≤ θ)
    (hNR : 0 < NR) (hMR : 0 < MR) (hthn : 0 < thn) (hthd : 0 < thd)
    (hR : R = NR / (v * MR)) (hθ_le : θ ≤ thn / thd)
    (hf0_nn : 0 ≤ (Kn : ℝ) * (u * NR * v) + (r : ℝ) * (100 * u + (Kn : ℝ)) * (MR * v ^ 2) -
      ((r : ℝ) - 1) * (100 * v + (Kpn : ℝ)) * (MR * u ^ 2))
    (hf1_nn : 0 ≤ (((Kn : ℝ) * thd - 100 * thn) * (u * thd) - 100 * thn ^ 2) * NR * v +
      (r : ℝ) * (100 * (u * thd + thn) + (Kn : ℝ) * thd) * thd * (MR * v ^ 2) -
      ((r : ℝ) - 1) * (100 * v + (Kpn : ℝ)) * (MR * (u * thd + thn) ^ 2)) :
    0 ≤ ((kkK r - θ) * u - θ ^ 2) * R + (r : ℝ) * (u + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u + θ) / v) ^ 2 := by
  have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hDR : 0 < v * MR := mul_pos hv hMR
  have hR_pos : 0 < R := hR ▸ div_pos hNR hDR
  have h_f0 : 0 ≤ (Kn : ℝ) / 100 * u * R + (r : ℝ) * (u + (Kn : ℝ) / 100) -
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (u / v) ^ 2 := by
    rw [u3_f0_alg hv.ne' hMR.ne', ← hR] at hf0_nn
    exact nonneg_of_mul_nonneg_right hf0_nn (by positivity)
  have h_f1 : 0 ≤ (((Kn : ℝ) / 100 - thn / thd) * u - (thn / thd) ^ 2) * R +
      (r : ℝ) * (u + thn / thd + (Kn : ℝ) / 100) -
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * ((u + thn / thd) / v) ^ 2 := by
    rw [u3_f1_alg hv.ne' hMR.ne' hthd.ne', ← hR] at hf1_nn
    exact nonneg_of_mul_nonneg_right hf1_nn (by positivity)
  have hKp_nn : 0 ≤ v + (Kpn : ℝ) / 100 := by have := kkK_nonneg (r - 1); linarith
  have hmain := kk_caseA_exact hr1_real hR_pos.le hv hKp_nn hθ0 hθ_le (div_pos hthn hthd) h_f0 h_f1
  rw [hK]
  have h1 : ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u + θ) / v) ^ 2 ≤
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * ((u + θ) / v) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
  linarith

private lemma u3_finish_rat_gen {r : ℕ} (hr4 : 4 ≤ r) (Kn Kpn : ℤ)
    (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100)
    {u v θ R NR MR thn thd : ℝ} (hu : 0 < u) (hv : 0 < v) (hθ0 : 0 ≤ θ)
    (hNR : 0 < NR) (hMR : 0 < MR) (hthn : 0 < thn) (hthd : 0 < thd)
    (hR : NR / (v * MR) ≤ R) (hθ_le : θ ≤ thn / thd)
    (hcR_nn : 0 ≤ ((Kn : ℝ) * thd - 100 * thn) * (u * thd) - 100 * thn ^ 2)
    (hf0_nn : 0 ≤ (Kn : ℝ) * (u * NR * v) + (r : ℝ) * (100 * u + (Kn : ℝ)) * (MR * v ^ 2) -
      ((r : ℝ) - 1) * (100 * v + (Kpn : ℝ)) * (MR * u ^ 2))
    (hf1_nn : 0 ≤ (((Kn : ℝ) * thd - 100 * thn) * (u * thd) - 100 * thn ^ 2) * NR * v +
      (r : ℝ) * (100 * (u * thd + thn) + (Kn : ℝ) * thd) * thd * (MR * v ^ 2) -
      ((r : ℝ) - 1) * (100 * v + (Kpn : ℝ)) * (MR * (u * thd + thn) ^ 2)) :
    0 ≤ ((kkK r - θ) * u - θ ^ 2) * R + (r : ℝ) * (u + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u + θ) / v) ^ 2 := by
  have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hDR : 0 < v * MR := mul_pos hv hMR
  have h_cR : 0 ≤ ((Kn : ℝ) / 100 - thn / thd) * u - (thn / thd) ^ 2 := by
    rw [u3_cR_alg hthd.ne'] at hcR_nn
    exact nonneg_of_mul_nonneg_right hcR_nn (by positivity)
  have h_f0 : 0 ≤ (Kn : ℝ) / 100 * u * (NR / (v * MR)) + (r : ℝ) * (u + (Kn : ℝ) / 100) -
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (u / v) ^ 2 := by
    rw [u3_f0_alg hv.ne' hMR.ne'] at hf0_nn
    exact nonneg_of_mul_nonneg_right hf0_nn (by positivity)
  have h_f1 : 0 ≤ (((Kn : ℝ) / 100 - thn / thd) * u - (thn / thd) ^ 2) * (NR / (v * MR)) +
      (r : ℝ) * (u + thn / thd + (Kn : ℝ) / 100) -
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * ((u + thn / thd) / v) ^ 2 := by
    rw [u3_f1_alg hv.ne' hMR.ne' hthd.ne'] at hf1_nn
    exact nonneg_of_mul_nonneg_right hf1_nn (by positivity)
  have hKp_nn : 0 ≤ v + (Kpn : ℝ) / 100 := by have := kkK_nonneg (r - 1); linarith
  have hmain := kk_caseA_from_rat hr1_real hu.le hv hKp_nn hθ0 hθ_le (div_pos hthn hthd)
    (div_nonneg hNR.le hDR.le) hR h_cR h_f0 h_f1
  rw [hK]
  have h1 : ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u + θ) / v) ^ 2 ≤
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * ((u + θ) / v) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
  linarith

private lemma u3_finish_from_rat {r : ℕ} (hr4 : 4 ≤ r) (Kn Kpn : ℤ)
    (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100)
    {u v θ R NR MR : ℝ} (hu : 0 < u) (hv : 0 < v) (hθ0 : 0 ≤ θ)
    (hNR : 0 < NR) (hMR : 0 < MR)
    (hR : NR / (v * MR) ≤ R)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) = 1 + (r : ℝ) / (u * R))
    (hcR_nn : ∀ thn thd : ℝ,
      thn = (2 * u + (r : ℝ)) * (v * MR) * ((r : ℝ) * (2 * u + 1) ^ 2 * NR + 2 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)) * (v * MR)) →
      thd = (2 * u + 1) * NR * ((r : ℝ) * (2 * u + 1) ^ 2 * NR + 2 * (2 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)) * (v * MR))) →
      0 ≤ ((Kn : ℝ) * thd - 100 * thn) * (u * thd) - 100 * thn ^ 2)
    (hf0_nn : 0 ≤ (Kn : ℝ) * (u * NR * v) + (r : ℝ) * (100 * u + (Kn : ℝ)) * (MR * v ^ 2) -
      ((r : ℝ) - 1) * (100 * v + (Kpn : ℝ)) * (MR * u ^ 2))
    (hf1_nn : ∀ thn thd : ℝ,
      thn = (2 * u + (r : ℝ)) * (v * MR) * ((r : ℝ) * (2 * u + 1) ^ 2 * NR + 2 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)) * (v * MR)) →
      thd = (2 * u + 1) * NR * ((r : ℝ) * (2 * u + 1) ^ 2 * NR + 2 * (2 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)) * (v * MR))) →
      0 ≤ (((Kn : ℝ) * thd - 100 * thn) * (u * thd) - 100 * thn ^ 2) * NR * v +
        (r : ℝ) * (100 * (u * thd + thn) + (Kn : ℝ) * thd) * thd * (MR * v ^ 2) -
        ((r : ℝ) - 1) * (100 * v + (Kpn : ℝ)) * (MR * (u * thd + thn) ^ 2)) :
    0 ≤ ((kkK r - θ) * u - θ ^ 2) * R + (r : ℝ) * (u + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u + θ) / v) ^ 2 := by
  have hDR : 0 < v * MR := mul_pos hv hMR
  have hth_ub := kk_th_split0_of_lb (by omega : 2 ≤ r) hu hθ0 hNR hDR hR hprod
  set T1 := (r : ℝ) * (2 * u + 1) ^ 2 * NR
  set T2 := 2 * ((r : ℝ) - 1) * (2 * u + (r : ℝ)) * (v * MR)
  set thn := (2 * u + (r : ℝ)) * (v * MR) * (T1 + T2)
  set thd := (2 * u + 1) * NR * (T1 + 2 * T2)
  change θ ≤ thn / thd at hth_ub
  have hr1_pos : 0 < (r : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    linarith
  have hT1_pos : 0 < T1 := by dsimp [T1]; positivity
  have hT2_pos : 0 < T2 := by dsimp [T2]; positivity
  have hthd_pos : 0 < thd := by dsimp [thd]; positivity
  have hthn_pos : 0 < thn := by dsimp [thn]; positivity
  have hcR_ev := hcR_nn thn thd rfl rfl
  have hf1_ev := hf1_nn thn thd rfl rfl
  clear_value T1 T2 thn thd
  exact u3_finish_rat_gen hr4 Kn Kpn hK hKp hu hv hθ0 hNR hMR hthn_pos hthd_pos hR hth_ub hcR_ev hf0_nn hf1_ev

private lemma kruskal_katona_caseA_u3_r4 {u v θ R : ℝ} (hu : 3 ≤ u) (hv1 : 1 ≤ v) (hvu : v ≤ u)
    (hθ0 : 0 ≤ θ) (hprod : ∏ j ∈ Finset.range 4, (1 + θ / (u + (j : ℝ))) = 1 + 4 / (u * R))
    (hR : R = ∏ j ∈ Finset.range 3, ((u + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK 4 - θ) * u - θ ^ 2) * R + 4 * (u + θ + kkK 4) -
      3 * (v + kkK 3) * ((u + θ) / v) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hK : kkK 4 = 85 / 100 := by unfold kkK; norm_num
  have hKp : kkK 3 ≤ 62 / 100 := by unfold kkK; norm_num
  set NR := (u + 1) * (u + 2) * (u + 3)
  set MR := (v + 1) * (v + 2)
  have hNR_pos : 0 < NR := by dsimp [NR]; positivity
  have hMR_pos : 0 < MR := by dsimp [MR]; positivity
  have hR_eq : R = NR / (v * MR) := by
    rw [hR, kk_caseA_R_exact4 hu_pos hv_pos]; dsimp [NR, MR]; ring
  set thn := (2 * u + 4 - 1) * (v * MR)
  set thd := 2 * u * NR
  have hthn_pos : 0 < thn := by
    have : 0 < 2 * u + 4 - 1 := by linarith
    dsimp [thn]; positivity
  have hthd_pos : 0 < thd := by dsimp [thd]; positivity
  have hth_ub : θ ≤ thn / thd := by
    have h := kk_th_1f_of_lb (r := 4) (by omega) hu_pos hθ0 hNR_pos (mul_pos hv_pos hMR_pos) (le_of_eq hR_eq.symm) hprod
    simpa [thn, thd] using h
  have hnorm : (4 : ℝ) - 1 = 3 := by norm_num
  rcases le_or_gt v 3 with hv_lo | hv_hi
  · set a0 := u - 3; set p := (3 - v) / 2; set q := (v - 1) / 2
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hpq : u3_lo_pq.eval a0 0 p q = 1 := by
      unfold u3_lo_pq; simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
    have he_r : (pConst 4).eval a0 0 p q = (4 : ℕ) := by simp
    have he_u : u3_lo_u.eval a0 0 p q = u := by
      unfold u3_lo_u; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
    have he_v : u3_lo_v.eval a0 0 p q = v := by
      unfold u3_lo_v; simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; dsimp [p, q]; ring
    have he_NR : (u3_r4_NR u3_lo_u u3_lo_pq).eval a0 0 p q = NR := by
      unfold u3_r4_NR; simp only [eval_pMul, eval_pAdd, eval_pConst, Int.cast_ofNat, he_u, hpq]; dsimp [NR]; ring
    have he_MR : (u3_r4_MR u3_lo_v u3_lo_pq).eval a0 0 p q = MR := by
      unfold u3_r4_MR; simp only [eval_pMul, eval_pAdd, eval_pScale, Int.cast_ofNat, he_v, hpq]; dsimp [MR]; ring
    have he_DR : (pMul u3_lo_v (u3_r4_MR u3_lo_v u3_lo_pq)).eval a0 0 p q = v * MR := by
      simp only [eval_pMul, he_v, he_MR]
    have he_thn : (u3_1f_thn (pConst 4) u3_lo_u (pMul u3_lo_v (u3_r4_MR u3_lo_v u3_lo_pq))).eval a0 0 p q = thn :=
      u3_1f_thn_eval he_r he_u he_DR
    have he_thd : (u3_1f_thd u3_lo_u (u3_r4_NR u3_lo_u u3_lo_pq)).eval a0 0 p q = thd :=
      u3_1f_thd_eval he_u he_NR
    have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r4_lo_f0_cert
    have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r4_lo_f1_cert
    clear_value a0 p q
    rw [u3_f0_eval 85 62 he_r he_u he_v hpq he_NR he_MR] at hf0
    dsimp only at hf1
    rw [u3_f1_eval 85 62 he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at hf1
    simpa [hnorm] using u3_finish_exact_gen (r := 4) (by omega) 85 62 hK hKp hu_pos hv_pos hθ0
      hNR_pos hMR_pos hthn_pos hthd_pos hR_eq hth_ub hf0 (by simpa using hf1)
  · set a0 := v - 3; set a1 := u - v
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
    have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
    have hpq : (pConst 1).eval a0 a1 0 0 = 1 := by simp
    have he_r : (pConst 4).eval a0 a1 0 0 = (4 : ℕ) := by simp
    have he_v : u3_hi_v.eval a0 a1 0 0 = v := by
      unfold u3_hi_v; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
    have he_u : u3_hi_u.eval a0 a1 0 0 = u := by
      unfold u3_hi_u u3_hi_D; simp only [eval_pAdd, eval_pV1, he_v]; dsimp [a1]; ring
    have he_NR : (u3_r4_NR u3_hi_u (pConst 1)).eval a0 a1 0 0 = NR := by
      unfold u3_r4_NR; simp only [eval_pMul, eval_pAdd, eval_pConst, Int.cast_ofNat, he_u, hpq]; dsimp [NR]; ring
    have he_MR : (u3_r4_MR u3_hi_v (pConst 1)).eval a0 a1 0 0 = MR := by
      unfold u3_r4_MR; simp only [eval_pMul, eval_pAdd, eval_pScale, Int.cast_ofNat, he_v, hpq]; dsimp [MR]; ring
    have he_DR : (pMul u3_hi_v (u3_r4_MR u3_hi_v (pConst 1))).eval a0 a1 0 0 = v * MR := by
      simp only [eval_pMul, he_v, he_MR]
    have he_thn : (u3_1f_thn (pConst 4) u3_hi_u (pMul u3_hi_v (u3_r4_MR u3_hi_v (pConst 1)))).eval a0 a1 0 0 = thn :=
      u3_1f_thn_eval he_r he_u he_DR
    have he_thd : (u3_1f_thd u3_hi_u (u3_r4_NR u3_hi_u (pConst 1))).eval a0 a1 0 0 = thd :=
      u3_1f_thd_eval he_u he_NR
    have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ u3_r4_hi_f0_cert
    have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ u3_r4_hi_f1_cert
    clear_value a0 a1
    rw [u3_f0_eval 85 62 he_r he_u he_v hpq he_NR he_MR] at hf0
    dsimp only at hf1
    rw [u3_f1_eval 85 62 he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at hf1
    simpa [hnorm] using u3_finish_exact_gen (r := 4) (by omega) 85 62 hK hKp hu_pos hv_pos hθ0
      hNR_pos hMR_pos hthn_pos hthd_pos hR_eq hth_ub hf0 (by simpa using hf1)

private lemma kruskal_katona_caseA_u3_r5 {u v θ R : ℝ} (hu : 3 ≤ u) (hv1 : 1 ≤ v) (hvu : v ≤ u)
    (hθ0 : 0 ≤ θ) (hprod : ∏ j ∈ Finset.range 5, (1 + θ / (u + (j : ℝ))) = 1 + 5 / (u * R))
    (hR : R = ∏ j ∈ Finset.range 4, ((u + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK 5 - θ) * u - θ ^ 2) * R + 5 * (u + θ + kkK 5) -
      4 * (v + kkK 4) * ((u + θ) / v) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hK : kkK 5 = 115 / 100 := by unfold kkK; norm_num
  have hKp : kkK 4 ≤ 85 / 100 := by unfold kkK; norm_num
  set D := u - v
  set denB := v + 2
  set NR := (u + 4) * (denB * (v + 3) ^ 2 + 3 * D * (v + 3) ^ 2 + 3 * denB * D ^ 2)
  set MR := denB * (v + 3) ^ 2
  have hD_nn : 0 ≤ D := by dsimp [D]; linarith
  have hNR_pos : 0 < NR := by dsimp [NR, denB]; positivity
  have hMR_pos : 0 < MR := by dsimp [MR, denB]; positivity
  have hR_le : NR / (v * MR) ≤ R := by
    rw [hR]
    have hq := kk_caseA_R_quad (r := 5) (by omega) hv_pos hvu
    refine le_trans (le_of_eq ?_) hq
    dsimp [NR, MR, denB, D]
    have h51 : (5 : ℝ) - 1 = 4 := by norm_num
    have h52 : (5 : ℝ) - 2 = 3 := by norm_num
    have h53 : (5 : ℝ) - 3 = 2 := by norm_num
    have h52' : v + (5 : ℝ) - 2 = v + 3 := by ring
    simp only [h51, h52, h53, h52']
    have h1 : v * ((v + 2) * (v + 3) ^ 2) ≠ 0 := by positivity
    have h2 : v * (2 * (2 * v + 4) * (v + 3) ^ 2) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2]
    ring
  set thn := (2 * u + 5 - 1) * (v * MR)
  set thd := 2 * u * NR
  have hthn_pos : 0 < thn := by
    have : 0 < 2 * u + 5 - 1 := by linarith
    dsimp [thn]; positivity
  have hthd_pos : 0 < thd := by dsimp [thd]; positivity
  have hth_ub : θ ≤ thn / thd := by
    have h := kk_th_1f_of_lb (r := 5) (by omega) hu_pos hθ0 hNR_pos (mul_pos hv_pos hMR_pos) hR_le hprod
    simpa [thn, thd] using h
  have hnorm : (5 : ℝ) - 1 = 4 := by norm_num
  rcases le_or_gt v 3 with hv_lo | hv_hi
  · set a0 := u - 3; set p := (3 - v) / 2; set q := (v - 1) / 2
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hpq : u3_lo_pq.eval a0 0 p q = 1 := by
      unfold u3_lo_pq; simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
    have he_r : (pConst 5).eval a0 0 p q = (5 : ℕ) := by simp
    have he_u : u3_lo_u.eval a0 0 p q = u := by
      unfold u3_lo_u; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
    have he_v : u3_lo_v.eval a0 0 p q = v := by
      unfold u3_lo_v; simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; dsimp [p, q]; ring
    have he_D : u3_lo_D.eval a0 0 p q = D := by
      unfold u3_lo_D; simp only [eval_pSub, eval_pMul, he_u, hpq, he_v]; dsimp [D]; ring
    have he_NR : (u3_r5_NR u3_lo_u u3_lo_v u3_lo_D u3_lo_pq).eval a0 0 p q = NR := by
      unfold u3_r5_NR
      simp only [eval_pMul, eval_pAdd, eval_pScale, eval_pConst, Int.cast_ofNat, he_u, he_v, he_D, hpq]
      dsimp [NR, denB]; ring
    have he_MR : (u3_r5_MR u3_lo_v u3_lo_pq).eval a0 0 p q = MR := by
      unfold u3_r5_MR; simp only [eval_pMul, eval_pAdd, eval_pScale, Int.cast_ofNat, he_v, hpq]; dsimp [MR, denB]; ring
    have he_DR : (pMul u3_lo_v (u3_r5_MR u3_lo_v u3_lo_pq)).eval a0 0 p q = v * MR := by
      simp only [eval_pMul, he_v, he_MR]
    have he_thn : (u3_1f_thn (pConst 5) u3_lo_u (pMul u3_lo_v (u3_r5_MR u3_lo_v u3_lo_pq))).eval a0 0 p q = thn :=
      u3_1f_thn_eval he_r he_u he_DR
    have he_thd : (u3_1f_thd u3_lo_u (u3_r5_NR u3_lo_u u3_lo_v u3_lo_D u3_lo_pq)).eval a0 0 p q = thd :=
      u3_1f_thd_eval he_u he_NR
    have hcR := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r5_lo_cR_cert
    have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r5_lo_f0_cert
    have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r5_lo_f1_cert
    clear_value D a0 p q
    dsimp only at hcR hf1
    rw [u3_cR_eval 115 he_u he_thn he_thd] at hcR
    rw [u3_f0_eval 115 85 he_r he_u he_v hpq he_NR he_MR] at hf0
    rw [u3_f1_eval 115 85 he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at hf1
    simpa [hnorm] using u3_finish_rat_gen (r := 5) (by omega) 115 85 hK hKp hu_pos hv_pos hθ0
      hNR_pos hMR_pos hthn_pos hthd_pos hR_le hth_ub hcR hf0 (by simpa using hf1)
  · set a0 := v - 3; set a1 := u - v
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
    have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
    have hpq : (pConst 1).eval a0 a1 0 0 = 1 := by simp
    have he_r : (pConst 5).eval a0 a1 0 0 = (5 : ℕ) := by simp
    have he_v : u3_hi_v.eval a0 a1 0 0 = v := by
      unfold u3_hi_v; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
    have he_D : u3_hi_D.eval a0 a1 0 0 = D := by
      unfold u3_hi_D; simp only [eval_pV1]; rfl
    have he_u : u3_hi_u.eval a0 a1 0 0 = u := by
      unfold u3_hi_u; simp only [eval_pAdd, he_v, he_D]; dsimp [D]; ring
    have he_NR : (u3_r5_NR u3_hi_u u3_hi_v u3_hi_D (pConst 1)).eval a0 a1 0 0 = NR := by
      unfold u3_r5_NR
      simp only [eval_pMul, eval_pAdd, eval_pScale, eval_pConst, Int.cast_ofNat, he_u, he_v, he_D, hpq]
      dsimp [NR, denB]; ring
    have he_MR : (u3_r5_MR u3_hi_v (pConst 1)).eval a0 a1 0 0 = MR := by
      unfold u3_r5_MR; simp only [eval_pMul, eval_pAdd, eval_pScale, Int.cast_ofNat, he_v, hpq]; dsimp [MR, denB]; ring
    have he_DR : (pMul u3_hi_v (u3_r5_MR u3_hi_v (pConst 1))).eval a0 a1 0 0 = v * MR := by
      simp only [eval_pMul, he_v, he_MR]
    have he_thn : (u3_1f_thn (pConst 5) u3_hi_u (pMul u3_hi_v (u3_r5_MR u3_hi_v (pConst 1)))).eval a0 a1 0 0 = thn :=
      u3_1f_thn_eval he_r he_u he_DR
    have he_thd : (u3_1f_thd u3_hi_u (u3_r5_NR u3_hi_u u3_hi_v u3_hi_D (pConst 1))).eval a0 a1 0 0 = thd :=
      u3_1f_thd_eval he_u he_NR
    have hcR := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ u3_r5_hi_cR_cert
    have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ u3_r5_hi_f0_cert
    have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ u3_r5_hi_f1_cert
    clear_value D a0 a1
    dsimp only at hcR hf1
    rw [u3_cR_eval 115 he_u he_thn he_thd] at hcR
    rw [u3_f0_eval 115 85 he_r he_u he_v hpq he_NR he_MR] at hf0
    rw [u3_f1_eval 115 85 he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at hf1
    simpa [hnorm] using u3_finish_rat_gen (r := 5) (by omega) 115 85 hK hKp hu_pos hv_pos hθ0
      hNR_pos hMR_pos hthn_pos hthd_pos hR_le hth_ub hcR hf0 (by simpa using hf1)

private lemma u3_mid_of_certs {r : ℕ} (hr6 : 6 ≤ r) (_hr9 : r ≤ 9) (Kn Kpn : ℤ)
    (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100)
    (hcR_hi : (let NR := u3_lin_NR (pConst r) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
      let DR := pMul u3_hi_v (u3_lin_MR (pConst r) u3_hi_v (pConst 1))
      u3_cR u3_hi_u (u3_thn (pConst r) u3_hi_u NR DR) (u3_thd (pConst r) u3_hi_u NR DR) Kn).allNonneg = true)
    (hf0_hi : (u3_f0 (pConst r) u3_hi_u u3_hi_v (pConst 1)
      (u3_lin_NR (pConst r) u3_hi_u u3_hi_v u3_hi_D (pConst 1))
      (u3_lin_MR (pConst r) u3_hi_v (pConst 1)) Kn Kpn).allNonneg = true)
    (hf1_hi : (let NR := u3_lin_NR (pConst r) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
      let MR := u3_lin_MR (pConst r) u3_hi_v (pConst 1)
      let DR := pMul u3_hi_v MR
      u3_f1 (pConst r) u3_hi_u u3_hi_v (pConst 1) NR MR
        (u3_thn (pConst r) u3_hi_u NR DR) (u3_thd (pConst r) u3_hi_u NR DR) Kn Kpn).allNonneg = true)
    (hcR_lo : (let NR := u3_lin_NR (pConst r) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
      let DR := pMul u3_lo_v (u3_lin_MR (pConst r) u3_lo_v u3_lo_pq)
      u3_cR u3_lo_u (u3_thn (pConst r) u3_lo_u NR DR) (u3_thd (pConst r) u3_lo_u NR DR) Kn).allNonneg = true)
    (hf0_lo : (u3_f0 (pConst r) u3_lo_u u3_lo_v u3_lo_pq
      (u3_lin_NR (pConst r) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq)
      (u3_lin_MR (pConst r) u3_lo_v u3_lo_pq) Kn Kpn).allNonneg = true)
    (hf1_lo : (let NR := u3_lin_NR (pConst r) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
      let MR := u3_lin_MR (pConst r) u3_lo_v u3_lo_pq
      let DR := pMul u3_lo_v MR
      u3_f1 (pConst r) u3_lo_u u3_lo_v u3_lo_pq NR MR
        (u3_thn (pConst r) u3_lo_u NR DR) (u3_thd (pConst r) u3_lo_u NR DR) Kn Kpn).allNonneg = true)
    {u v θ R : ℝ} (hu : 3 ≤ u) (hv1 : 1 ≤ v) (hvu : v ≤ u) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) = 1 + (r : ℝ) / (u * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((u + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * u - θ ^ 2) * R + (r : ℝ) * (u + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u + θ) / v) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hr6' : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
  set D := u - v
  set MR := 2 * v + ((r : ℝ) - 1)
  set NR := (u + (r : ℝ) - 1) * (MR + 2 * ((r : ℝ) - 2) * D)
  have hD_nn : 0 ≤ D := by dsimp [D]; linarith
  have hMR_pos : 0 < MR := by dsimp [MR]; linarith
  have hNR_pos : 0 < NR := by
    have : 0 < u + (r : ℝ) - 1 := by linarith
    have : 0 ≤ (r : ℝ) - 2 := by linarith
    dsimp [NR]; positivity
  have hR_le : NR / (v * MR) ≤ R := by
    rw [hR]
    exact kk_caseA_R_lin (by omega : 4 ≤ r) hv_pos hvu
  rcases le_or_gt v 3 with hv_lo | hv_hi
  · set a0 := u - 3; set p := (3 - v) / 2; set q := (v - 1) / 2
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hpq : u3_lo_pq.eval a0 0 p q = 1 := by
      unfold u3_lo_pq; simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
    have he_r : (pConst (r : ℤ)).eval a0 0 p q = (r : ℝ) := by simp
    have he_u : u3_lo_u.eval a0 0 p q = u := by
      unfold u3_lo_u; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
    have he_v : u3_lo_v.eval a0 0 p q = v := by
      unfold u3_lo_v; simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; dsimp [p, q]; ring
    have he_D : u3_lo_D.eval a0 0 p q = D := by
      unfold u3_lo_D; simp only [eval_pSub, eval_pMul, he_u, hpq, he_v]; dsimp [D]; ring
    have he_NR : (u3_lin_NR (pConst r) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq).eval a0 0 p q = NR := by
      unfold u3_lin_NR
      simp only [eval_pMul, eval_pAdd, eval_pSub, eval_pScale, eval_pConst, Int.cast_ofNat, Int.cast_one,
        he_r, he_u, he_v, he_D, hpq]
      dsimp [NR, MR]; ring
    have he_MR : (u3_lin_MR (pConst r) u3_lo_v u3_lo_pq).eval a0 0 p q = MR := by
      unfold u3_lin_MR
      simp only [eval_pAdd, eval_pSub, eval_pMul, eval_pConst, Int.cast_one, he_r, he_v, hpq]
      dsimp [MR]; ring
    have he_DR : (pMul u3_lo_v (u3_lin_MR (pConst r) u3_lo_v u3_lo_pq)).eval a0 0 p q = v * MR := by
      simp only [eval_pMul, he_v, he_MR]
    have hcR := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ hcR_lo
    have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ hf0_lo
    have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ hf1_lo
    clear_value D a0 p q
    rw [u3_f0_eval Kn Kpn he_r he_u he_v hpq he_NR he_MR] at hf0
    exact u3_finish_from_rat (by omega) Kn Kpn hK hKp hu_pos hv_pos hθ0 hNR_pos hMR_pos hR_le hprod
      (fun thn thd hthn hthd => by
        have he_thn := (u3_thn_eval he_r he_u he_NR he_DR).trans hthn.symm
        have he_thd := (u3_thd_eval he_r he_u he_NR he_DR).trans hthd.symm
        have hc := hcR; dsimp only at hc
        rw [u3_cR_eval Kn he_u he_thn he_thd] at hc; exact hc)
      hf0
      (fun thn thd hthn hthd => by
        have he_thn := (u3_thn_eval he_r he_u he_NR he_DR).trans hthn.symm
        have he_thd := (u3_thd_eval he_r he_u he_NR he_DR).trans hthd.symm
        have h1 := hf1; dsimp only at h1
        rw [u3_f1_eval Kn Kpn he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at h1; exact h1)
  · set a0 := v - 3; set a1 := u - v
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
    have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
    have hpq : (pConst 1).eval a0 a1 0 0 = 1 := by simp
    have he_r : (pConst (r : ℤ)).eval a0 a1 0 0 = (r : ℝ) := by simp
    have he_v : u3_hi_v.eval a0 a1 0 0 = v := by
      unfold u3_hi_v; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
    have he_D : u3_hi_D.eval a0 a1 0 0 = D := by
      unfold u3_hi_D; simp only [eval_pV1]; rfl
    have he_u : u3_hi_u.eval a0 a1 0 0 = u := by
      unfold u3_hi_u; simp only [eval_pAdd, he_v, he_D]; dsimp [D]; ring
    have he_NR : (u3_lin_NR (pConst r) u3_hi_u u3_hi_v u3_hi_D (pConst 1)).eval a0 a1 0 0 = NR := by
      unfold u3_lin_NR
      simp only [eval_pMul, eval_pAdd, eval_pSub, eval_pScale, eval_pConst, Int.cast_ofNat,
        he_r, he_u, he_v, he_D, hpq]
      dsimp [NR, MR]; ring
    have he_MR : (u3_lin_MR (pConst r) u3_hi_v (pConst 1)).eval a0 a1 0 0 = MR := by
      unfold u3_lin_MR
      simp only [eval_pAdd, eval_pSub, eval_pMul, he_r, he_v, hpq]
      dsimp [MR]; ring
    have he_DR : (pMul u3_hi_v (u3_lin_MR (pConst r) u3_hi_v (pConst 1))).eval a0 a1 0 0 = v * MR := by
      simp only [eval_pMul, he_v, he_MR]
    have hcR := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ hcR_hi
    have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ hf0_hi
    have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 le_rfl le_rfl _ hf1_hi
    clear_value D a0 a1
    rw [u3_f0_eval Kn Kpn he_r he_u he_v hpq he_NR he_MR] at hf0
    exact u3_finish_from_rat (by omega) Kn Kpn hK hKp hu_pos hv_pos hθ0 hNR_pos hMR_pos hR_le hprod
      (fun thn thd hthn hthd => by
        have he_thn := (u3_thn_eval he_r he_u he_NR he_DR).trans hthn.symm
        have he_thd := (u3_thd_eval he_r he_u he_NR he_DR).trans hthd.symm
        have hc := hcR; dsimp only at hc
        rw [u3_cR_eval Kn he_u he_thn he_thd] at hc; exact hc)
      hf0
      (fun thn thd hthn hthd => by
        have he_thn := (u3_thn_eval he_r he_u he_NR he_DR).trans hthn.symm
        have he_thd := (u3_thd_eval he_r he_u he_NR he_DR).trans hthd.symm
        have h1 := hf1; dsimp only at h1
        rw [u3_f1_eval Kn Kpn he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at h1; exact h1)

private lemma u3_r6_hi_cR_cert : (let NR := u3_lin_NR (pConst 6) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let DR := pMul u3_hi_v (u3_lin_MR (pConst 6) u3_hi_v (pConst 1))
    u3_cR u3_hi_u (u3_thn (pConst 6) u3_hi_u NR DR) (u3_thd (pConst 6) u3_hi_u NR DR) 145).allNonneg = true := by decide
private lemma u3_r6_hi_f0_cert : (u3_f0 (pConst 6) u3_hi_u u3_hi_v (pConst 1)
    (u3_lin_NR (pConst 6) u3_hi_u u3_hi_v u3_hi_D (pConst 1))
    (u3_lin_MR (pConst 6) u3_hi_v (pConst 1)) 145 115).allNonneg = true := by decide
private lemma u3_r6_hi_f1_cert : (let NR := u3_lin_NR (pConst 6) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let MR := u3_lin_MR (pConst 6) u3_hi_v (pConst 1)
    let DR := pMul u3_hi_v MR
    u3_f1 (pConst 6) u3_hi_u u3_hi_v (pConst 1) NR MR
      (u3_thn (pConst 6) u3_hi_u NR DR) (u3_thd (pConst 6) u3_hi_u NR DR) 145 115).allNonneg = true := by decide
private lemma u3_r6_lo_cR_cert : (let NR := u3_lin_NR (pConst 6) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let DR := pMul u3_lo_v (u3_lin_MR (pConst 6) u3_lo_v u3_lo_pq)
    u3_cR u3_lo_u (u3_thn (pConst 6) u3_lo_u NR DR) (u3_thd (pConst 6) u3_lo_u NR DR) 145).allNonneg = true := by decide
private lemma u3_r6_lo_f0_cert : (u3_f0 (pConst 6) u3_lo_u u3_lo_v u3_lo_pq
    (u3_lin_NR (pConst 6) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq)
    (u3_lin_MR (pConst 6) u3_lo_v u3_lo_pq) 145 115).allNonneg = true := by decide
private lemma u3_r6_lo_f1_cert : (let NR := u3_lin_NR (pConst 6) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let MR := u3_lin_MR (pConst 6) u3_lo_v u3_lo_pq
    let DR := pMul u3_lo_v MR
    u3_f1 (pConst 6) u3_lo_u u3_lo_v u3_lo_pq NR MR
      (u3_thn (pConst 6) u3_lo_u NR DR) (u3_thd (pConst 6) u3_lo_u NR DR) 145 115).allNonneg = true := by decide

private lemma u3_r7_hi_cR_cert : (let NR := u3_lin_NR (pConst 7) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let DR := pMul u3_hi_v (u3_lin_MR (pConst 7) u3_hi_v (pConst 1))
    u3_cR u3_hi_u (u3_thn (pConst 7) u3_hi_u NR DR) (u3_thd (pConst 7) u3_hi_u NR DR) 175).allNonneg = true := by decide
private lemma u3_r7_hi_f0_cert : (u3_f0 (pConst 7) u3_hi_u u3_hi_v (pConst 1)
    (u3_lin_NR (pConst 7) u3_hi_u u3_hi_v u3_hi_D (pConst 1))
    (u3_lin_MR (pConst 7) u3_hi_v (pConst 1)) 175 145).allNonneg = true := by decide
private lemma u3_r7_hi_f1_cert : (let NR := u3_lin_NR (pConst 7) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let MR := u3_lin_MR (pConst 7) u3_hi_v (pConst 1)
    let DR := pMul u3_hi_v MR
    u3_f1 (pConst 7) u3_hi_u u3_hi_v (pConst 1) NR MR
      (u3_thn (pConst 7) u3_hi_u NR DR) (u3_thd (pConst 7) u3_hi_u NR DR) 175 145).allNonneg = true := by decide
private lemma u3_r7_lo_cR_cert : (let NR := u3_lin_NR (pConst 7) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let DR := pMul u3_lo_v (u3_lin_MR (pConst 7) u3_lo_v u3_lo_pq)
    u3_cR u3_lo_u (u3_thn (pConst 7) u3_lo_u NR DR) (u3_thd (pConst 7) u3_lo_u NR DR) 175).allNonneg = true := by decide
private lemma u3_r7_lo_f0_cert : (u3_f0 (pConst 7) u3_lo_u u3_lo_v u3_lo_pq
    (u3_lin_NR (pConst 7) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq)
    (u3_lin_MR (pConst 7) u3_lo_v u3_lo_pq) 175 145).allNonneg = true := by decide
private lemma u3_r7_lo_f1_cert : (let NR := u3_lin_NR (pConst 7) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let MR := u3_lin_MR (pConst 7) u3_lo_v u3_lo_pq
    let DR := pMul u3_lo_v MR
    u3_f1 (pConst 7) u3_lo_u u3_lo_v u3_lo_pq NR MR
      (u3_thn (pConst 7) u3_lo_u NR DR) (u3_thd (pConst 7) u3_lo_u NR DR) 175 145).allNonneg = true := by decide

private lemma u3_r8_hi_cR_cert : (let NR := u3_lin_NR (pConst 8) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let DR := pMul u3_hi_v (u3_lin_MR (pConst 8) u3_hi_v (pConst 1))
    u3_cR u3_hi_u (u3_thn (pConst 8) u3_hi_u NR DR) (u3_thd (pConst 8) u3_hi_u NR DR) 190).allNonneg = true := by decide
private lemma u3_r8_hi_f0_cert : (u3_f0 (pConst 8) u3_hi_u u3_hi_v (pConst 1)
    (u3_lin_NR (pConst 8) u3_hi_u u3_hi_v u3_hi_D (pConst 1))
    (u3_lin_MR (pConst 8) u3_hi_v (pConst 1)) 190 175).allNonneg = true := by decide
private lemma u3_r8_hi_f1_cert : (let NR := u3_lin_NR (pConst 8) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let MR := u3_lin_MR (pConst 8) u3_hi_v (pConst 1)
    let DR := pMul u3_hi_v MR
    u3_f1 (pConst 8) u3_hi_u u3_hi_v (pConst 1) NR MR
      (u3_thn (pConst 8) u3_hi_u NR DR) (u3_thd (pConst 8) u3_hi_u NR DR) 190 175).allNonneg = true := by decide
private lemma u3_r8_lo_cR_cert : (let NR := u3_lin_NR (pConst 8) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let DR := pMul u3_lo_v (u3_lin_MR (pConst 8) u3_lo_v u3_lo_pq)
    u3_cR u3_lo_u (u3_thn (pConst 8) u3_lo_u NR DR) (u3_thd (pConst 8) u3_lo_u NR DR) 190).allNonneg = true := by decide
private lemma u3_r8_lo_f0_cert : (u3_f0 (pConst 8) u3_lo_u u3_lo_v u3_lo_pq
    (u3_lin_NR (pConst 8) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq)
    (u3_lin_MR (pConst 8) u3_lo_v u3_lo_pq) 190 175).allNonneg = true := by decide
private lemma u3_r8_lo_f1_cert : (let NR := u3_lin_NR (pConst 8) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let MR := u3_lin_MR (pConst 8) u3_lo_v u3_lo_pq
    let DR := pMul u3_lo_v MR
    u3_f1 (pConst 8) u3_lo_u u3_lo_v u3_lo_pq NR MR
      (u3_thn (pConst 8) u3_lo_u NR DR) (u3_thd (pConst 8) u3_lo_u NR DR) 190 175).allNonneg = true := by decide

private lemma u3_r9_hi_cR_cert : (let NR := u3_lin_NR (pConst 9) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let DR := pMul u3_hi_v (u3_lin_MR (pConst 9) u3_hi_v (pConst 1))
    u3_cR u3_hi_u (u3_thn (pConst 9) u3_hi_u NR DR) (u3_thd (pConst 9) u3_hi_u NR DR) 197).allNonneg = true := by decide
private lemma u3_r9_hi_f0_cert : (u3_f0 (pConst 9) u3_hi_u u3_hi_v (pConst 1)
    (u3_lin_NR (pConst 9) u3_hi_u u3_hi_v u3_hi_D (pConst 1))
    (u3_lin_MR (pConst 9) u3_hi_v (pConst 1)) 197 190).allNonneg = true := by decide
private lemma u3_r9_hi_f1_cert : (let NR := u3_lin_NR (pConst 9) u3_hi_u u3_hi_v u3_hi_D (pConst 1)
    let MR := u3_lin_MR (pConst 9) u3_hi_v (pConst 1)
    let DR := pMul u3_hi_v MR
    u3_f1 (pConst 9) u3_hi_u u3_hi_v (pConst 1) NR MR
      (u3_thn (pConst 9) u3_hi_u NR DR) (u3_thd (pConst 9) u3_hi_u NR DR) 197 190).allNonneg = true := by decide
private lemma u3_r9_lo_cR_cert : (let NR := u3_lin_NR (pConst 9) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let DR := pMul u3_lo_v (u3_lin_MR (pConst 9) u3_lo_v u3_lo_pq)
    u3_cR u3_lo_u (u3_thn (pConst 9) u3_lo_u NR DR) (u3_thd (pConst 9) u3_lo_u NR DR) 197).allNonneg = true := by decide
private lemma u3_r9_lo_f0_cert : (u3_f0 (pConst 9) u3_lo_u u3_lo_v u3_lo_pq
    (u3_lin_NR (pConst 9) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq)
    (u3_lin_MR (pConst 9) u3_lo_v u3_lo_pq) 197 190).allNonneg = true := by decide
private lemma u3_r9_lo_f1_cert : (let NR := u3_lin_NR (pConst 9) u3_lo_u u3_lo_v u3_lo_D u3_lo_pq
    let MR := u3_lin_MR (pConst 9) u3_lo_v u3_lo_pq
    let DR := pMul u3_lo_v MR
    u3_f1 (pConst 9) u3_lo_u u3_lo_v u3_lo_pq NR MR
      (u3_thn (pConst 9) u3_lo_u NR DR) (u3_thd (pConst 9) u3_lo_u NR DR) 197 190).allNonneg = true := by decide

private lemma kruskal_katona_caseA_u3_mid {r : ℕ} (hr6 : 6 ≤ r) (hr9 : r ≤ 9)
    {u v θ R : ℝ} (hu : 3 ≤ u) (hv1 : 1 ≤ v) (hvu : v ≤ u) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (u + (j : ℝ))) = 1 + (r : ℝ) / (u * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((u + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * u - θ ^ 2) * R + (r : ℝ) * (u + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u + θ) / v) ^ 2 := by
  interval_cases r
  · exact u3_mid_of_certs (r := 6) (by omega) (by omega) 145 115
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      u3_r6_hi_cR_cert u3_r6_hi_f0_cert u3_r6_hi_f1_cert
      u3_r6_lo_cR_cert u3_r6_lo_f0_cert u3_r6_lo_f1_cert hu hv1 hvu hθ0 hprod hR
  · exact u3_mid_of_certs (r := 7) (by omega) (by omega) 175 145
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      u3_r7_hi_cR_cert u3_r7_hi_f0_cert u3_r7_hi_f1_cert
      u3_r7_lo_cR_cert u3_r7_lo_f0_cert u3_r7_lo_f1_cert hu hv1 hvu hθ0 hprod hR
  · exact u3_mid_of_certs (r := 8) (by omega) (by omega) 190 175
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      u3_r8_hi_cR_cert u3_r8_hi_f0_cert u3_r8_hi_f1_cert
      u3_r8_lo_cR_cert u3_r8_lo_f0_cert u3_r8_lo_f1_cert hu hv1 hvu hθ0 hprod hR
  · exact u3_mid_of_certs (r := 9) (by omega) (by omega) 197 190
      (by unfold kkK; norm_num) (by unfold kkK; norm_num)
      u3_r9_hi_cR_cert u3_r9_hi_f0_cert u3_r9_hi_f1_cert
      u3_r9_lo_cR_cert u3_r9_lo_f0_cert u3_r9_lo_f1_cert hu hv1 hvu hθ0 hprod hR

private lemma kruskal_katona_caseA_u3_r10 {r u : ℕ} (hr10 : 10 ≤ r) (hu : 3 ≤ u)
    {v θ R : ℝ} (hv1 : 1 ≤ v) (hvu : v ≤ (u : ℝ)) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hu3' : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : 0 < (u : ℝ) := by linarith
  have hv_pos : 0 < v := by linarith
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hK : kkK r = 200 / 100 := by rw [kkK_eq_two_of_ge10 hr10]; norm_num
  have hKp : kkK (r - 1) ≤ 200 / 100 := by have := kkK_le_two (r - 1); linarith
  set D := (u : ℝ) - v
  set MR := 2 * v + ((r : ℝ) - 1)
  set NR := ((u : ℝ) + (r : ℝ) - 1) * (MR + 2 * ((r : ℝ) - 2) * D)
  have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
  have hr2_nn : 0 ≤ (r : ℝ) - 2 := by linarith
  have hur1_pos : 0 < (u : ℝ) + (r : ℝ) - 1 := by linarith
  have h2ur1_pos : 0 < 2 * (u : ℝ) + (r : ℝ) - 1 := by linarith
  have hD_nn : 0 ≤ D := by dsimp [D]; linarith
  have hMR_pos : 0 < MR := by dsimp [MR]; linarith
  have hNR_pos : 0 < NR := by dsimp [NR]; positivity
  have hR_le : NR / (v * MR) ≤ R := by
    rw [hR]
    exact kk_caseA_R_lin (by omega : 4 ≤ r) hv_pos hvu
  have hR_sim : ((u : ℝ) + (r : ℝ) - 1) / v ≤ R := by
    refine le_trans ?_ hR_le
    rw [div_le_div_iff₀ hv_pos (mul_pos hv_pos hMR_pos)]
    calc ((u : ℝ) + (r : ℝ) - 1) * (v * MR)
        ≤ ((u : ℝ) + (r : ℝ) - 1) * (v * (MR + 2 * ((r : ℝ) - 2) * D)) := by
          gcongr; linarith [mul_nonneg hr2_nn hD_nn]
      _ = NR * v := by dsimp [NR]; ring
  set thn := v * (2 * (u : ℝ) + (r : ℝ) - 1)
  set thd := 2 * (u : ℝ) * ((u : ℝ) + (r : ℝ) - 1)
  have hthn_pos : 0 < thn := by dsimp [thn]; positivity
  have hthd_pos : 0 < thd := by dsimp [thd]; positivity
  have hth_ub : θ ≤ thn / thd := by
    have h := kk_th_simple_of_lb (by omega : 1 ≤ r) hu_pos hv_pos hθ0 hR_sim hprod
    simpa [thn, thd] using h
  rcases lt_or_ge u 4 with hu4 | hu4
  · have hu3_eq : u = 3 := by omega
    subst hu3_eq
    have hvu3 : v ≤ 3 := by push_cast at hvu; exact hvu
    set a0 := (r : ℝ) - 10; set p := (3 - v) / 2; set q := (v - 1) / 2
    have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hpq : u3_r10_u3_pq.eval a0 0 p q = 1 := by
      unfold u3_r10_u3_pq; simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
    have he_r : u3_r10_u3_r.eval a0 0 p q = (r : ℝ) := by
      unfold u3_r10_u3_r; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
    have he_u : u3_r10_u3_u.eval a0 0 p q = ((3 : ℕ) : ℝ) := by
      unfold u3_r10_u3_u; simp only [eval_pConst]; norm_num
    have he_v : u3_r10_u3_v.eval a0 0 p q = v := by
      unfold u3_r10_u3_v; simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; dsimp [p, q]; ring
    have he_D : u3_r10_u3_D.eval a0 0 p q = D := by
      unfold u3_r10_u3_D; simp only [eval_pSub, eval_pScale, hpq, he_v]; dsimp [D]; ring
    have he_NR : (u3_lin_NR u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v u3_r10_u3_D u3_r10_u3_pq).eval a0 0 p q = NR := by
      unfold u3_lin_NR
      simp only [eval_pMul, eval_pAdd, eval_pSub, eval_pScale, eval_pConst, Int.cast_ofNat, Int.cast_one,
        he_r, he_u, he_v, he_D, hpq]
      dsimp [NR, MR]; ring
    have he_MR : (u3_lin_MR u3_r10_u3_r u3_r10_u3_v u3_r10_u3_pq).eval a0 0 p q = MR := by
      unfold u3_lin_MR
      simp only [eval_pAdd, eval_pSub, eval_pMul, eval_pConst, Int.cast_one, he_r, he_v, hpq]
      dsimp [MR]; ring
    have he_thn : (u3_1f_thn u3_r10_u3_r u3_r10_u3_u u3_r10_u3_v).eval a0 0 p q = thn :=
      u3_s_thn_eval he_r he_u he_v
    have he_thd : (u3_s_thd u3_r10_u3_r u3_r10_u3_u u3_r10_u3_pq).eval a0 0 p q = thd :=
      u3_s_thd_eval he_r he_u hpq
    have hcR := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r10_u3_cR_cert
    have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r10_u3_f0_cert
    have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ u3_r10_u3_f1_cert
    clear_value D a0 p q
    dsimp only at hcR hf1
    rw [u3_cR_eval 200 he_u he_thn he_thd] at hcR
    rw [u3_f0_eval 200 200 he_r he_u he_v hpq he_NR he_MR] at hf0
    rw [u3_f1_eval 200 200 he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at hf1
    exact u3_finish_rat_gen (by omega : 4 ≤ r) 200 200 hK hKp hu_pos hv_pos hθ0 hNR_pos hMR_pos hthn_pos hthd_pos
      hR_le hth_ub hcR hf0 (by simpa using hf1)
  · have hu4' : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu4
    rcases le_or_gt v 4 with hv_lo | hv_hi
    · set a0 := (u : ℝ) - 4; set a1 := (r : ℝ) - 10; set p := (4 - v) / 3; set q := (v - 1) / 3
      have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
      have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
      have hp0 : 0 ≤ p := by dsimp [p]; linarith
      have hq0 : 0 ≤ q := by dsimp [q]; linarith
      have hpq : u4_r10_lo_pq.eval a0 a1 p q = 1 := by
        unfold u4_r10_lo_pq; simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
      have he_u : u4_r10_lo_u.eval a0 a1 p q = (u : ℝ) := by
        unfold u4_r10_lo_u; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
      have he_r : u4_r10_lo_r.eval a0 a1 p q = (r : ℝ) := by
        unfold u4_r10_lo_r; simp only [eval_pAdd, eval_pV1, eval_pConst, Int.cast_ofNat]; dsimp [a1]; ring
      have he_v : u4_r10_lo_v.eval a0 a1 p q = v := by
        unfold u4_r10_lo_v; simp only [eval_pAdd, eval_pV2, eval_pScale, eval_pV3, Int.cast_ofNat]; dsimp [p, q]; ring
      have he_D : u4_r10_lo_D.eval a0 a1 p q = D := by
        unfold u4_r10_lo_D; simp only [eval_pSub, eval_pMul, he_u, hpq, he_v]; dsimp [D]; ring
      have he_NR : (u3_lin_NR u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v u4_r10_lo_D u4_r10_lo_pq).eval a0 a1 p q = NR := by
        unfold u3_lin_NR
        simp only [eval_pMul, eval_pAdd, eval_pSub, eval_pScale, eval_pConst, Int.cast_ofNat, Int.cast_one,
          he_r, he_u, he_v, he_D, hpq]
        dsimp [NR, MR]; ring
      have he_MR : (u3_lin_MR u4_r10_lo_r u4_r10_lo_v u4_r10_lo_pq).eval a0 a1 p q = MR := by
        unfold u3_lin_MR
        simp only [eval_pAdd, eval_pSub, eval_pMul, eval_pConst, Int.cast_one, he_r, he_v, hpq]
        dsimp [MR]; ring
      have he_thn : (u3_1f_thn u4_r10_lo_r u4_r10_lo_u u4_r10_lo_v).eval a0 a1 p q = thn :=
        u3_s_thn_eval he_r he_u he_v
      have he_thd : (u3_s_thd u4_r10_lo_r u4_r10_lo_u u4_r10_lo_pq).eval a0 a1 p q = thd :=
        u3_s_thd_eval he_r he_u hpq
      have hcR := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hp0 hq0 _ u4_r10_lo_cR_cert
      have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hp0 hq0 _ u4_r10_lo_f0_cert
      have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hp0 hq0 _ u4_r10_lo_f1_cert
      clear_value D a0 a1 p q
      dsimp only at hcR hf1
      rw [u3_cR_eval 200 he_u he_thn he_thd] at hcR
      rw [u3_f0_eval 200 200 he_r he_u he_v hpq he_NR he_MR] at hf0
      rw [u3_f1_eval 200 200 he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at hf1
      exact u3_finish_rat_gen (by omega : 4 ≤ r) 200 200 hK hKp hu_pos hv_pos hθ0 hNR_pos hMR_pos hthn_pos hthd_pos
        hR_le hth_ub hcR hf0 (by simpa using hf1)
    · set a0 := (r : ℝ) - 10; set a1 := v - 4; set p := (u : ℝ) - v
      have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
      have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
      have hp0 : 0 ≤ p := by dsimp [p]; linarith
      have hpq : (pConst 1).eval a0 a1 p 0 = 1 := by simp
      have he_r : u4_r10_hi_r.eval a0 a1 p 0 = (r : ℝ) := by
        unfold u4_r10_hi_r; simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
      have he_v : u4_r10_hi_v.eval a0 a1 p 0 = v := by
        unfold u4_r10_hi_v; simp only [eval_pAdd, eval_pV1, eval_pConst, Int.cast_ofNat]; dsimp [a1]; ring
      have he_D : u4_r10_hi_D.eval a0 a1 p 0 = D := by
        unfold u4_r10_hi_D; simp only [eval_pV2]; rfl
      have he_u : u4_r10_hi_u.eval a0 a1 p 0 = (u : ℝ) := by
        unfold u4_r10_hi_u; simp only [eval_pAdd, he_v, he_D]; dsimp [D]; ring
      have he_NR : (u3_lin_NR u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v u4_r10_hi_D (pConst 1)).eval a0 a1 p 0 = NR := by
        unfold u3_lin_NR
        simp only [eval_pMul, eval_pAdd, eval_pSub, eval_pScale, eval_pConst, Int.cast_ofNat,
          he_r, he_u, he_v, he_D, hpq]
        dsimp [NR, MR]; ring
      have he_MR : (u3_lin_MR u4_r10_hi_r u4_r10_hi_v (pConst 1)).eval a0 a1 p 0 = MR := by
        unfold u3_lin_MR
        simp only [eval_pAdd, eval_pSub, eval_pMul, he_r, he_v, hpq]
        dsimp [MR]; ring
      have he_thn : (u3_1f_thn u4_r10_hi_r u4_r10_hi_u u4_r10_hi_v).eval a0 a1 p 0 = thn :=
        u3_s_thn_eval he_r he_u he_v
      have he_thd : (u3_s_thd u4_r10_hi_r u4_r10_hi_u (pConst 1)).eval a0 a1 p 0 = thd :=
        u3_s_thd_eval he_r he_u hpq
      have hcR := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hp0 le_rfl _ u4_r10_hi_cR_cert
      have hf0 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hp0 le_rfl _ u4_r10_hi_f0_cert
      have hf1 := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hp0 le_rfl _ u4_r10_hi_f1_cert
      clear_value D a0 a1 p
      dsimp only at hcR hf1
      rw [u3_cR_eval 200 he_u he_thn he_thd] at hcR
      rw [u3_f0_eval 200 200 he_r he_u he_v hpq he_NR he_MR] at hf0
      rw [u3_f1_eval 200 200 he_r he_u he_v hpq he_NR he_MR he_thn he_thd] at hf1
      exact u3_finish_rat_gen (by omega : 4 ≤ r) 200 200 hK hKp hu_pos hv_pos hθ0 hNR_pos hMR_pos hthn_pos hthd_pos
        hR_le hth_ub hcR hf0 (by simpa using hf1)

lemma kruskal_katona_caseA {r u : ℕ} (hr : 4 ≤ r) (hu : 2 ≤ u) {v θ R : ℝ}
    (hv1 : 1 ≤ v) (hvu : v ≤ (u : ℝ)) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  by_cases hu2 : u = 2
  · subst hu2
    rcases le_or_gt r 9 with hr9 | hr10
    · exact kruskal_katona_caseA_u2_small hr hr9 hv1 (by simpa using hvu) hθ0 (by simpa using hprod) (by simpa using hR)
    · exact kruskal_katona_caseA_u2_r10 hr10 hv1 (by simpa using hvu) hθ0 (by simpa using hprod) (by simpa using hR)
  · have hu3_nat : 3 ≤ u := by omega
    have hu3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3_nat
    rcases Nat.lt_trichotomy r 5 with hr4 | rfl | hr6
    · have hr_eq : r = 4 := by omega
      subst hr_eq
      have h1 : (4 - 1 : ℕ) = 3 := rfl
      have h2 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      have h3 : (4 : ℝ) - 1 = 3 := by norm_num
      rw [h2] at hprod
      rw [h1] at hR
      rw [h1, h2, h3]
      exact kruskal_katona_caseA_u3_r4 hu3 hv1 hvu hθ0 hprod hR
    · have h1 : (5 - 1 : ℕ) = 4 := rfl
      have h2 : ((5 : ℕ) : ℝ) = 5 := by norm_num
      have h3 : (5 : ℝ) - 1 = 4 := by norm_num
      rw [h2] at hprod
      rw [h1] at hR
      rw [h1, h2, h3]
      exact kruskal_katona_caseA_u3_r5 hu3 hv1 hvu hθ0 hprod hR
    · rcases le_or_gt r 9 with hr9 | hr10
      · exact kruskal_katona_caseA_u3_mid hr6 hr9 hu3 hv1 hvu hθ0 hprod hR
      · exact kruskal_katona_caseA_u3_r10 hr10 hu3_nat hv1 hvu hθ0 hprod hR

/-! ##### Case B: `u ≤ v ≤ u + 1` (`4 ≤ r`, `2 ≤ u`) -/

private lemma prod_one_add_ge_quad_exact (n : ℕ) (a : ℕ → ℝ) (ha : ∀ j < n, 0 ≤ a j) :
    1 + (∑ j ∈ Finset.range n, a j) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, a j * a i) ≤
      ∏ j ∈ Finset.range n, (1 + a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have ha' : ∀ j < n, 0 ≤ a j := fun j hj => ha j (Nat.lt_succ_of_lt hj)
    have han : 0 ≤ a n := ha n (Nat.lt_succ_self n)
    have h1 := mul_le_mul_of_nonneg_right (ih ha') (by linarith : 0 ≤ 1 + a n)
    have hS2 : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, a j * a i :=
      Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
        mul_nonneg (ha' j (lt_trans (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)))
          (ha' i (Finset.mem_range.mp hi))))
    have hS1 : (∑ j ∈ Finset.range n, a j) * a n = ∑ j ∈ Finset.range n, a j * a n :=
      Finset.sum_mul _ _ _
    nlinarith [mul_nonneg hS2 han]

private lemma kk_caseB_R_ge_one {r u : ℕ} {v R : ℝ} (hv : 0 < v) (hvu1 : v ≤ (u : ℝ) + 1)
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    1 ≤ R := by
  rw [hR]
  refine Finset.prod_induction _ (fun x => 1 ≤ x)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun j _ => ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma kk_caseB_th_le_one {r u : ℕ} (hr : 1 ≤ r) (hu : 1 ≤ u) {θ R : ℝ}
    (hR1 : 1 ≤ R) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R)) :
    θ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hlt_prod : ∏ j ∈ Finset.range r, (1 + (1 : ℝ) / ((u : ℝ) + (j : ℝ))) <
      ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) := by
    apply prod_range_lt_prod_range hr
    · intro j _; positivity
    · intro j _
      linarith [div_lt_div_of_pos_right hlt (by positivity : 0 < (u : ℝ) + (j : ℝ))]
  have htel : ∏ j ∈ Finset.range r, (1 + (1 : ℝ) / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / (u : ℝ) := by
    have hrew : ∀ j ∈ Finset.range r, (1 + (1 : ℝ) / ((u : ℝ) + (j : ℝ))) =
        ((u : ℝ) + (j : ℝ) + 1) / ((u : ℝ) + (j : ℝ)) := fun j _ => by
      have : (u : ℝ) + (j : ℝ) ≠ 0 := by positivity
      field_simp
    rw [Finset.prod_congr rfl hrew]
    clear hrew hlt_prod hprod hR1 hlt
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
      · subst h0; simp; field_simp
      · rw [Finset.prod_range_succ, ih hr1]
        have h1 : (u : ℝ) + (r : ℝ) ≠ 0 := by positivity
        field_simp; push_cast; ring
  have hle : 1 + (r : ℝ) / ((u : ℝ) * R) ≤ 1 + (r : ℝ) / (u : ℝ) := by
    have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (r : ℝ)) hu_pos (le_mul_of_one_le_right hu_pos.le hR1)
    linarith
  linarith

private lemma kk_caseB_R_lin {r u : ℕ} (hr : 2 ≤ r) {v R : ℝ} (hv : 0 < v) (hvu1 : v ≤ (u : ℝ) + 1)
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    1 + 2 * ((r : ℝ) - 1) * ((u : ℝ) + 1 - v) / (2 * v + (r : ℝ) - 2) ≤ R := by
  set q : ℝ := (u : ℝ) + 1 - v
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hrew : R = ∏ j ∈ Finset.range (r - 1), (1 + q / (v + (j : ℝ))) := by
    rw [hR]
    apply Finset.prod_congr rfl
    intro j _
    have : v + (j : ℝ) ≠ 0 := by positivity
    dsimp [q]; field_simp; ring
  rw [hrew]
  have hp := prod_one_add_ge_one_add_sum (r - 1) (fun j => q / (v + (j : ℝ))) (fun j _ => by positivity)
  have hsum := sum_inv_ge_am_hm (r - 1) (by omega) (w := v) hv
  have hfact : ∑ j ∈ Finset.range (r - 1), q / (v + (j : ℝ)) =
      q * ∑ j ∈ Finset.range (r - 1), (1 / (v + (j : ℝ))) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have hden : v + (((r - 1 : ℕ) : ℝ) - 1) / 2 = (2 * v + (r : ℝ) - 2) / 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum hq0
  rw [← hfact, hden, Nat.cast_sub (by omega), Nat.cast_one] at hmul
  have hrew2 : q * (((r : ℝ) - 1) / ((2 * v + (r : ℝ) - 2) / 2)) =
      2 * ((r : ℝ) - 1) * q / (2 * v + (r : ℝ) - 2) := by
    have : 0 < 2 * v + (r : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    field_simp
  linarith

private lemma kk_caseB_R_ub {r u : ℕ} (hr : 1 ≤ r) (hu : 1 ≤ u) {v R : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1)
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    R ≤ 1 + ((r : ℝ) - 1) * ((u : ℝ) + 1 - v) / (u : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  set η : ℝ := v - (u : ℝ)
  have hη0 : 0 ≤ η := sub_nonneg.mpr huv
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  have hc := prod_div_le_conv (r - 1) hu_pos hη0 hη1
  have hrew : ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / ((u : ℝ) + η + (j : ℝ))) = R := by
    rw [hR]
    apply Finset.prod_congr rfl
    intro j _
    dsimp [η]; ring_nf
  rw [hrew, Nat.cast_sub hr, Nat.cast_one] at hc
  have h1m : 1 - η = (u : ℝ) + 1 - v := by dsimp [η]; ring
  rw [h1m] at hc
  have hdiv : R - 1 ≤ ((r : ℝ) - 1) * ((u : ℝ) + 1 - v) / (u : ℝ) := by
    rw [le_div_iff₀ hu_pos]; linarith
  linarith

private lemma kk_caseB_f0_le9 {r u : ℕ} (hr4 : 4 ≤ r) (hr9 : r ≤ 9) (hu : 2 ≤ u) {v R : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hR1 : 1 ≤ R) :
    0 ≤ kkK r * (u : ℝ) * R + (r : ℝ) * ((u : ℝ) + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u : ℝ) / v) ^ 2 := by
  have hK := kkK_nonneg r
  have hKp := kkK_nonneg (r - 1)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hv_pos : 0 < v := by linarith
  have hR_term : kkK r * (u : ℝ) ≤ kkK r * (u : ℝ) * R :=
    le_mul_of_one_le_right (by positivity) hR1
  have huv_le : ((u : ℝ) / v) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity), div_le_one hv_pos]
    exact huv
  have hsub_le : ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u : ℝ) / v) ^ 2 ≤
      ((r : ℝ) - 1) * ((u : ℝ) + 1 + kkK (r - 1)) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hr1' : 0 ≤ (r : ℝ) - 1 := by linarith
    calc ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u : ℝ) / v) ^ 2
        ≤ ((r : ℝ) - 1) * (v + kkK (r - 1)) * 1 := by
          apply mul_le_mul_of_nonneg_left huv_le (by positivity)
      _ ≤ ((r : ℝ) - 1) * ((u : ℝ) + 1 + kkK (r - 1)) := by
          rw [mul_one]; gcongr
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hmain : 0 ≤ (kkK r + 1) * (u : ℝ) + (r : ℝ) * kkK r - ((r : ℝ) - 1) * (1 + kkK (r - 1)) := by
    have h2 : (kkK r + 1) * (2 : ℝ) + (r : ℝ) * kkK r - ((r : ℝ) - 1) * (1 + kkK (r - 1)) ≤
        (kkK r + 1) * (u : ℝ) + (r : ℝ) * kkK r - ((r : ℝ) - 1) * (1 + kkK (r - 1)) := by
      gcongr
    refine le_trans ?_ h2
    interval_cases r <;> unfold kkK <;> norm_num
  linarith

private lemma kk_caseB_from_rat_two {r u : ℕ} (hr : 1 ≤ r) (hu : 1 ≤ u) {v θ R th_ub R_lb R_ub : ℝ}
    (hv : 0 < v) (hR_nn : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ_le : θ ≤ th_ub) (hth_pos : 0 < th_ub)
    (hR_lb : R_lb ≤ R) (hR_ub : R ≤ R_ub)
    (hf0 : 0 ≤ kkK r * (u : ℝ) * R + (r : ℝ) * ((u : ℝ) + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u : ℝ) / v) ^ 2)
    (hf1_lb : 0 ≤ ((kkK r - th_ub) * (u : ℝ) - th_ub ^ 2) * R_lb + (r : ℝ) * ((u : ℝ) + th_ub + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + th_ub) / v) ^ 2)
    (hf1_ub : 0 ≤ ((kkK r - th_ub) * (u : ℝ) - th_ub ^ 2) * R_ub + (r : ℝ) * ((u : ℝ) + th_ub + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + th_ub) / v) ^ 2) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hKp : 0 ≤ v + kkK (r - 1) := by have := kkK_nonneg (r - 1); linarith
  have hf1 : 0 ≤ ((kkK r - th_ub) * (u : ℝ) - th_ub ^ 2) * R + (r : ℝ) * ((u : ℝ) + th_ub + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + th_ub) / v) ^ 2 := by
    by_cases hc : 0 ≤ (kkK r - th_ub) * (u : ℝ) - th_ub ^ 2
    · have : ((kkK r - th_ub) * (u : ℝ) - th_ub ^ 2) * R_lb ≤ ((kkK r - th_ub) * (u : ℝ) - th_ub ^ 2) * R :=
        mul_le_mul_of_nonneg_left hR_lb hc
      linarith
    · push Not at hc
      have : ((kkK r - th_ub) * (u : ℝ) - th_ub ^ 2) * R_ub ≤ ((kkK r - th_ub) * (u : ℝ) - th_ub ^ 2) * R :=
        mul_le_mul_of_nonpos_left hR_ub hc.le
      linarith
  exact kk_caseA_exact hr1 hR_nn hv hKp hθ0 hθ_le hth_pos (by simpa using hf0) hf1

/-! ##### Exact `R` + Exact `2`-Factor Small Cases (`4 ≤ r ≤ 9`) -/

private def cb_ex_NR_rec (u0 : ℕ) (pq : IntPoly4) : ℕ → IntPoly4
  | 0 => pConst 1
  | k + 1 => pMul (cb_ex_NR_rec u0 pq k) (pScale ((u0 + 1 + k : ℕ) : ℤ) pq)

private def cb_ex_DR_rec (v pq : IntPoly4) : ℕ → IntPoly4
  | 0 => pConst 1
  | k + 1 => pMul (cb_ex_DR_rec v pq k) (pAdd v (pScale (k : ℤ) pq))

private lemma cb_ex_NR_rec_eval (u0 : ℕ) (pq : IntPoly4) {a0 a1 a2 a3 : ℝ}
    (hpq : pq.eval a0 a1 a2 a3 = 1) (n : ℕ) :
    (cb_ex_NR_rec u0 pq n).eval a0 a1 a2 a3 = ∏ j ∈ Finset.range n, ((u0 : ℝ) + 1 + (j : ℝ)) := by
  induction n with
  | zero => simp [cb_ex_NR_rec]
  | succ n ih =>
    rw [cb_ex_NR_rec, eval_pMul, eval_pScale, hpq, mul_one, ih, Finset.prod_range_succ]
    push_cast; ring

private lemma cb_ex_DR_rec_eval (v pq : IntPoly4) {a0 a1 a2 a3 v_v pq_v : ℝ}
    (hv : v.eval a0 a1 a2 a3 = v_v) (hpq : pq.eval a0 a1 a2 a3 = pq_v) (n : ℕ) :
    (cb_ex_DR_rec v pq n).eval a0 a1 a2 a3 = ∏ j ∈ Finset.range n, (v_v + (j : ℝ) * pq_v) := by
  induction n with
  | zero => simp [cb_ex_DR_rec]
  | succ n ih =>
    rw [cb_ex_DR_rec, eval_pMul, eval_pAdd, eval_pScale, hv, hpq, ih, Finset.prod_range_succ]
    push_cast; ring

private lemma cb_ex_NR_rec_mul_eval (u0 M : ℕ) (pq : IntPoly4) {a0 a1 a2 a3 : ℝ}
    (hpq : pq.eval a0 a1 a2 a3 = 1) (n : ℕ) :
    (cb_ex_NR_rec u0 (pScale (M : ℤ) pq) n).eval a0 a1 a2 a3 =
      (M : ℝ) ^ n * ∏ j ∈ Finset.range n, ((u0 : ℝ) + 1 + (j : ℝ)) := by
  induction n with
  | zero => simp [cb_ex_NR_rec]
  | succ n ih =>
    rw [cb_ex_NR_rec, eval_pMul, eval_pScale, eval_pScale, hpq, mul_one, ih, Finset.prod_range_succ, pow_succ]
    push_cast; ring

private lemma cb_ex_DR_rec_mul_eval (v_M pq : IntPoly4) (M : ℕ) {a0 a1 a2 a3 v_v : ℝ}
    (hv : v_M.eval a0 a1 a2 a3 = (M : ℝ) * v_v) (hpq : pq.eval a0 a1 a2 a3 = 1) (n : ℕ) :
    (cb_ex_DR_rec v_M (pScale (M : ℤ) pq) n).eval a0 a1 a2 a3 =
      (M : ℝ) ^ n * ∏ j ∈ Finset.range n, (v_v + (j : ℝ)) := by
  induction n with
  | zero => simp [cb_ex_DR_rec]
  | succ n ih =>
    rw [cb_ex_DR_rec, eval_pMul, eval_pAdd, eval_pScale, eval_pScale, hv, hpq, mul_one, ih, Finset.prod_range_succ, pow_succ]
    push_cast; ring

private def cb_ex_f1 (r u0 : ℕ) (Kn Kpn n1 d1 n2 d2 : ℤ) : IntPoly4 :=
  let pq := pAdd pV2 pV3
  let v := pAdd (pScale (u0 : ℤ) pq) pV2
  let NR := cb_ex_NR_rec u0 pq (r - 1)
  let DR := cb_ex_DR_rec v pq (r - 1)
  let T1 := pScale (n1 * n1 * d2 * (u0 : ℤ)) NR
  let T2 := pScale (n2 * d1 * d1 * (r : ℤ)) DR
  let thn := pScale ((r : ℤ) * d1) (pMul DR (pAdd T1 T2))
  let thd := pScale ((u0 : ℤ) * n1) (pMul NR (pAdd T1 (pScale 2 T2)))
  let uth := pAdd (pScale (u0 : ℤ) thd) thn
  let cR := pSub (pScale (u0 : ℤ) (pMul (pSub (pScale Kn thd) (pScale 100 thn)) thd)) (pScale 100 (pMul thn thn))
  pSub (pAdd (pMul (pMul cR NR) (pMul v v))
             (pScale (r : ℤ) (pMul (pAdd (pScale 100 uth) (pScale Kn thd)) (pMul thd (pMul (pMul v v) DR)))))
       (pScale ((r : ℤ) - 1) (pMul (pAdd (pScale 100 v) (pScale Kpn pq)) (pMul (pMul pq DR) (pMul uth uth))))

private lemma cb_ex_finish {r u0 : ℕ} (hr4 : 4 ≤ r) (hr9 : r ≤ 9) (hu2 : 2 ≤ u0)
    (Kn Kpn n1 d1 n2 d2 : ℤ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hn1 : 0 < n1) (hn2 : 0 ≤ n2)
    (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100)
    (hS1 : ∑ j ∈ Finset.range r, (1 / ((u0 : ℝ) + (j : ℝ))) = (n1 : ℝ) / (d1 : ℝ))
    (hS2 : ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range i, (1 / (((u0 : ℝ) + (j : ℝ)) * ((u0 : ℝ) + (i : ℝ)))) = (n2 : ℝ) / (d2 : ℝ))
    (hcert : (cb_ex_f1 r u0 Kn Kpn n1 d1 n2 d2).allNonneg = true)
    {v θ R : ℝ} (huv : (u0 : ℝ) ≤ v) (hvu1 : v ≤ (u0 : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u0 : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u0 : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u0 : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u0 : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u0 : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u0 : ℝ) + θ) / v) ^ 2 := by
  have hu_pos : (0 : ℝ) < (u0 : ℝ) := by exact_mod_cast (by omega : 0 < u0)
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have hR_pos : 0 < R := by linarith
  have hp_quad := prod_one_add_ge_quad_exact r (fun j => θ / ((u0 : ℝ) + (j : ℝ))) (fun j _ => by positivity)
  have hS1' : ∑ j ∈ Finset.range r, θ / ((u0 : ℝ) + (j : ℝ)) = ((n1 : ℝ) / (d1 : ℝ)) * θ := by
    have : ∑ j ∈ Finset.range r, θ / ((u0 : ℝ) + (j : ℝ)) =
        θ * ∑ j ∈ Finset.range r, (1 / ((u0 : ℝ) + (j : ℝ))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this, hS1]; ring
  have hS2' : ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range i, (θ / ((u0 : ℝ) + (j : ℝ))) * (θ / ((u0 : ℝ) + (i : ℝ))) =
      ((n2 : ℝ) / (d2 : ℝ)) * θ ^ 2 := by
    have hsum : θ ^ 2 * ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range i, (1 / (((u0 : ℝ) + (j : ℝ)) * ((u0 : ℝ) + (i : ℝ)))) =
        ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range i, (θ / ((u0 : ℝ) + (j : ℝ))) * (θ / ((u0 : ℝ) + (i : ℝ))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      have h1 : (0 : ℝ) < (u0 : ℝ) + (j : ℝ) := by positivity
      have h2 : (0 : ℝ) < (u0 : ℝ) + (i : ℝ) := by positivity
      field_simp
    rw [← hsum, hS2]; ring
  rw [hS1', hS2', hprod] at hp_quad
  have hA1 : (0 : ℝ) < (n1 : ℝ) / (d1 : ℝ) := div_pos (Int.cast_pos.mpr hn1) (Int.cast_pos.mpr hd1)
  have hA2 : (0 : ℝ) ≤ (n2 : ℝ) / (d2 : ℝ) := div_nonneg ((by exact_mod_cast hn2 : (0 : ℝ) ≤ (n2 : ℝ))) (Int.cast_pos.mpr hd2).le
  have hC0 : (0 : ℝ) ≤ (r : ℝ) / ((u0 : ℝ) * R) := by positivity
  have hθ_ub := th_2f_rat hA1 hA2 hC0 hθ0 (by linarith : ((n2 : ℝ) / (d2 : ℝ)) * θ ^ 2 + ((n1 : ℝ) / (d1 : ℝ)) * θ ≤ (r : ℝ) / ((u0 : ℝ) * R))
  set NR_v := ∏ j ∈ Finset.range (r - 1), ((u0 : ℝ) + 1 + (j : ℝ))
  set DR_v := ∏ j ∈ Finset.range (r - 1), (v + (j : ℝ))
  have hNR_pos : 0 < NR_v := Finset.prod_pos (fun j _ => by positivity)
  have hDR_pos : 0 < DR_v := Finset.prod_pos (fun j _ => by positivity)
  have hR_eq : R = NR_v / DR_v := by rw [hR, Finset.prod_div_distrib]
  set T1_v := (n1 : ℝ) * (n1 : ℝ) * (d2 : ℝ) * (u0 : ℝ) * NR_v
  set T2_v := (n2 : ℝ) * (d1 : ℝ) * (d1 : ℝ) * (r : ℝ) * DR_v
  set thn_v := (r : ℝ) * (d1 : ℝ) * (DR_v * (T1_v + T2_v))
  set thd_v := (u0 : ℝ) * (n1 : ℝ) * (NR_v * (T1_v + 2 * T2_v))
  have hT1_pos : 0 < T1_v := by
    have : (0 : ℝ) < n1 := Int.cast_pos.mpr hn1
    have : (0 : ℝ) < d2 := Int.cast_pos.mpr hd2
    dsimp [T1_v]; positivity
  have hT2_nn : 0 ≤ T2_v := by
    have : (0 : ℝ) ≤ n2 := (by exact_mod_cast hn2 : (0 : ℝ) ≤ (n2 : ℝ))
    have : (0 : ℝ) < d1 := Int.cast_pos.mpr hd1
    dsimp [T2_v]; positivity
  have hthn_pos : 0 < thn_v := by
    have : (0 : ℝ) < d1 := Int.cast_pos.mpr hd1
    dsimp [thn_v]; positivity
  have hthd_pos : 0 < thd_v := by
    have : (0 : ℝ) < n1 := Int.cast_pos.mpr hn1
    dsimp [thd_v]; positivity
  have hθ_le : θ ≤ thn_v / thd_v := by
    refine le_trans hθ_ub (le_of_eq ?_)
    have hn1_ne : (n1 : ℝ) ≠ 0 := (Int.cast_pos.mpr hn1).ne'
    have hd1_ne : (d1 : ℝ) ≠ 0 := (Int.cast_pos.mpr hd1).ne'
    have hd2_ne : (d2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hd2).ne'
    rw [hR_eq]
    dsimp [thn_v, thd_v, T1_v, T2_v]
    field_simp
  set p := v - (u0 : ℝ)
  set q := (u0 : ℝ) + 1 - v
  have hp0 : 0 ≤ p := sub_nonneg.mpr huv
  have hq0 : 0 ≤ q := sub_nonneg.mpr hvu1
  have hf1_ev := IntPoly4.eval_nonneg_of_allNonneg le_rfl le_rfl hp0 hq0 _ hcert
  have he_pq : (pAdd pV2 pV3).eval 0 0 p q = 1 := by
    simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
  have he_v : (pAdd (pScale (u0 : ℤ) (pAdd pV2 pV3)) pV2).eval 0 0 p q = v := by
    simp only [eval_pAdd, eval_pScale, eval_pV2, he_pq, Int.cast_natCast]; dsimp [p]; ring
  have he_NR := cb_ex_NR_rec_eval u0 (pAdd pV2 pV3) he_pq (r - 1)
  have he_DR : (cb_ex_DR_rec (pAdd (pScale (u0 : ℤ) (pAdd pV2 pV3)) pV2) (pAdd pV2 pV3) (r - 1)).eval 0 0 p q = DR_v := by
    simpa [mul_one] using cb_ex_DR_rec_eval _ _ he_v he_pq (r - 1)
  clear_value p q
  have h_eval : (cb_ex_f1 r u0 Kn Kpn n1 d1 n2 d2).eval 0 0 p q =
      100 * DR_v * v ^ 2 * thd_v ^ 2 *
        ((((Kn : ℝ) / 100 - thn_v / thd_v) * (u0 : ℝ) - (thn_v / thd_v) ^ 2) * R +
          (r : ℝ) * ((u0 : ℝ) + thn_v / thd_v + (Kn : ℝ) / 100) -
          ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u0 : ℝ) + thn_v / thd_v) / v) ^ 2) := by
    unfold cb_ex_f1
    dsimp only
    simp only [eval_pSub, eval_pAdd, eval_pMul, eval_pScale, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_one, Int.cast_ofNat, he_pq, he_v, he_NR, he_DR]
    have hT1e : (n1 : ℝ) * (n1 : ℝ) * (d2 : ℝ) * (u0 : ℝ) * NR_v = T1_v := rfl
    have hT2e : (n2 : ℝ) * (d1 : ℝ) * (d1 : ℝ) * (r : ℝ) * DR_v = T2_v := rfl
    have hthne : (r : ℝ) * (d1 : ℝ) * (DR_v * (T1_v + T2_v)) = thn_v := rfl
    have hthde : (u0 : ℝ) * (n1 : ℝ) * (NR_v * (T1_v + 2 * T2_v)) = thd_v := rfl
    rw [hT1e, hT2e, hthne, hthde, hR_eq]
    field_simp
    ring
  have hf1_real : 0 ≤ (((Kn : ℝ) / 100 - thn_v / thd_v) * (u0 : ℝ) - (thn_v / thd_v) ^ 2) * R +
      (r : ℝ) * ((u0 : ℝ) + thn_v / thd_v + (Kn : ℝ) / 100) -
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u0 : ℝ) + thn_v / thd_v) / v) ^ 2 := by
    rw [h_eval] at hf1_ev
    exact nonneg_of_mul_nonneg_right hf1_ev (by positivity)
  have hf0 := kk_caseB_f0_le9 hr4 hr9 hu2 huv hvu1 hR1
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hKp_nn : 0 ≤ v + kkK (r - 1) := by have := kkK_nonneg (r - 1); linarith
  have hf1_k : 0 ≤ ((kkK r - thn_v / thd_v) * (u0 : ℝ) - (thn_v / thd_v) ^ 2) * R +
      (r : ℝ) * ((u0 : ℝ) + thn_v / thd_v + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u0 : ℝ) + thn_v / thd_v) / v) ^ 2 := by
    rw [hK]
    have h1 : ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u0 : ℝ) + thn_v / thd_v) / v) ^ 2 ≤
        ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u0 : ℝ) + thn_v / thd_v) / v) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
    linarith
  exact kk_caseA_exact hr1 hR_pos.le hv_pos hKp_nn hθ0 hθ_le (div_pos hthn_pos hthd_pos) (by simpa using hf0) hf1_k

private def cb_pw_f1 (r u0 : ℕ) (Kn Kpn b M thn thd : ℤ) : IntPoly4 :=
  let pq := pAdd pV2 pV3
  let vM := pAdd (pScale (M * (u0 : ℤ)) pq) (pAdd (pScale b pV2) (pScale (b + 1) pV3))
  let NR := cb_ex_NR_rec u0 (pScale M pq) (r - 1)
  let DR := cb_ex_DR_rec vM (pScale M pq) (r - 1)
  let uth := ((u0 : ℤ) * thd + thn)
  let cR_val := ((Kn * thd - 100 * thn) * ((u0 : ℤ) * thd) - 100 * thn * thn)
  pSub (pAdd (pScale cR_val (pMul NR (pMul vM vM)))
             (pScale ((r : ℤ) * (100 * uth + Kn * thd) * thd) (pMul DR (pMul vM vM))))
       (pScale (((r : ℤ) - 1) * M * uth * uth) (pMul (pAdd (pScale 100 vM) (pScale (Kpn * M) pq)) (pMul pq DR)))

private lemma cb_pw_finish {r u0 : ℕ} (hr4 : 4 ≤ r) (hr9 : r ≤ 9) (hu2 : 2 ≤ u0)
    (Kn Kpn b M thn thd : ℤ) (hM : 0 < M) (hb0 : 0 ≤ b) (hbM : b + 1 ≤ M)
    (hthn : 0 < thn) (hthd : 0 < thd)
    (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100)
    (hprod_num : 1 + (r : ℝ) / ((u0 : ℝ) * ∏ j ∈ Finset.range (r - 1),
        (((u0 : ℝ) + 1 + (j : ℝ)) / ((u0 : ℝ) + ((b + 1 : ℝ) / (M : ℝ)) + (j : ℝ)))) ≤
      ∏ j ∈ Finset.range r, (1 + ((thn : ℝ) / (thd : ℝ)) / ((u0 : ℝ) + (j : ℝ))))
    (hcert : (cb_pw_f1 r u0 Kn Kpn b M thn thd).allNonneg = true)
    {v θ R : ℝ} (hlo : (u0 : ℝ) + (b : ℝ) / (M : ℝ) ≤ v) (hhi : v ≤ (u0 : ℝ) + ((b + 1 : ℝ) / (M : ℝ)))
    (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u0 : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u0 : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u0 : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u0 : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u0 : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u0 : ℝ) + θ) / v) ^ 2 := by
  have hMr : (0 : ℝ) < (M : ℝ) := Int.cast_pos.mpr hM
  have hbr : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
  have hbMr : (b : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hbM
  have huv : (u0 : ℝ) ≤ v := by
    have : (0 : ℝ) ≤ (b : ℝ) / (M : ℝ) := div_nonneg hbr hMr.le
    linarith
  have hvu1 : v ≤ (u0 : ℝ) + 1 := by
    have : (b + 1 : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMr).mpr hbMr
    linarith
  have hu_pos : (0 : ℝ) < (u0 : ℝ) := by exact_mod_cast (by omega : 0 < u0)
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have hR_pos : 0 < R := by linarith
  set v1 : ℝ := (u0 : ℝ) + (b + 1 : ℝ) / (M : ℝ)
  have hv1_pos : 0 < v1 := by dsimp [v1]; positivity
  set R1 := ∏ j ∈ Finset.range (r - 1), (((u0 : ℝ) + 1 + (j : ℝ)) / (v1 + (j : ℝ)))
  have hR1_pos : 0 < R1 := Finset.prod_pos (fun j _ => by dsimp [v1]; positivity)
  have hR1_le : R1 ≤ R := by
    rw [hR]
    refine prod_range_le_prod_range (r - 1) _ _ (fun j _ => by dsimp [v1]; positivity) (fun j _ => ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by dsimp [v1]; linarith)
  have hθ_le : θ ≤ (thn : ℝ) / (thd : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlt_prod : ∏ j ∈ Finset.range r, (1 + ((thn : ℝ) / (thd : ℝ)) / ((u0 : ℝ) + (j : ℝ))) <
        ∏ j ∈ Finset.range r, (1 + θ / ((u0 : ℝ) + (j : ℝ))) := by
      apply prod_range_lt_prod_range (by omega : 1 ≤ r)
      · intro j _; positivity
      · intro j _; linarith [div_lt_div_of_pos_right hlt (by positivity : 0 < (u0 : ℝ) + (j : ℝ))]
    have hle_rhs : 1 + (r : ℝ) / ((u0 : ℝ) * R) ≤ 1 + (r : ℝ) / ((u0 : ℝ) * R1) := by
      have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (r : ℝ)) (mul_pos hu_pos hR1_pos)
        (mul_le_mul_of_nonneg_left hR1_le hu_pos.le)
      linarith
    linarith
  set p : ℝ := (b : ℝ) + 1 - ((M : ℝ) * v - (M : ℝ) * (u0 : ℝ))
  set q : ℝ := (M : ℝ) * v - (M : ℝ) * (u0 : ℝ) - (b : ℝ)
  have hmv_lo : (M : ℝ) * (u0 : ℝ) + (b : ℝ) ≤ (M : ℝ) * v := by
    have := mul_le_mul_of_nonneg_left hlo hMr.le
    rw [mul_add, mul_div_cancel₀ _ hMr.ne'] at this; exact this
  have hmv_hi : (M : ℝ) * v ≤ (M : ℝ) * (u0 : ℝ) + ((b : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hhi hMr.le
    rw [mul_add, mul_div_cancel₀ _ hMr.ne'] at this; exact this
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hf1_ev := IntPoly4.eval_nonneg_of_allNonneg le_rfl le_rfl hp0 hq0 _ hcert
  have he_pq : (pAdd pV2 pV3).eval 0 0 p q = 1 := by
    simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
  have he_vM : (pAdd (pScale (M * (u0 : ℤ)) (pAdd pV2 pV3)) (pAdd (pScale b pV2) (pScale (b + 1) pV3))).eval 0 0 p q =
      (M : ℝ) * v := by
    simp only [eval_pAdd, eval_pScale, eval_pV2, eval_pV3, he_pq]
    push_cast
    dsimp [p, q]; ring
  have he_NR := cb_ex_NR_rec_mul_eval u0 M.toNat (pAdd pV2 pV3) he_pq (r - 1)
  have hMn : ((M.toNat : ℕ) : ℝ) = (M : ℝ) := by
    have : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM.le
    exact_mod_cast this
  have hMzi : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg hM.le
  rw [hMzi, hMn] at he_NR
  have he_DR := cb_ex_DR_rec_mul_eval _ (pAdd pV2 pV3) M.toNat (by rw [hMn]; exact he_vM) he_pq (r - 1)
  rw [hMzi, hMn] at he_DR
  set NR_v := ∏ j ∈ Finset.range (r - 1), ((u0 : ℝ) + 1 + (j : ℝ))
  set DR_v := ∏ j ∈ Finset.range (r - 1), (v + (j : ℝ))
  have hNR_pos : 0 < NR_v := Finset.prod_pos (fun j _ => by positivity)
  have hDR_pos : 0 < DR_v := Finset.prod_pos (fun j _ => by positivity)
  have hR_eq : R = NR_v / DR_v := by rw [hR, Finset.prod_div_distrib]
  clear_value p q
  have h_eval : (cb_pw_f1 r u0 Kn Kpn b M thn thd).eval 0 0 p q =
      100 * (M : ℝ) ^ (r + 1) * DR_v * v ^ 2 * (thd : ℝ) ^ 2 *
        ((((Kn : ℝ) / 100 - (thn : ℝ) / (thd : ℝ)) * (u0 : ℝ) - ((thn : ℝ) / (thd : ℝ)) ^ 2) * R +
          (r : ℝ) * ((u0 : ℝ) + (thn : ℝ) / (thd : ℝ) + (Kn : ℝ) / 100) -
          ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u0 : ℝ) + (thn : ℝ) / (thd : ℝ)) / v) ^ 2) := by
    unfold cb_pw_f1
    dsimp only
    simp only [eval_pSub, eval_pAdd, eval_pMul, eval_pScale, he_pq, he_vM, he_NR, he_DR,
      Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    have hpow : (M : ℝ) ^ (r + 1) = (M : ℝ) ^ (r - 1) * (M : ℝ) ^ 2 := by
      rw [← pow_add, show r - 1 + 2 = r + 1 from by omega]
    rw [hpow, hR_eq]
    have hthd_ne : (thd : ℝ) ≠ 0 := (Int.cast_pos.mpr hthd).ne'
    field_simp
  have hf1_real : 0 ≤ (((Kn : ℝ) / 100 - (thn : ℝ) / (thd : ℝ)) * (u0 : ℝ) - ((thn : ℝ) / (thd : ℝ)) ^ 2) * R +
      (r : ℝ) * ((u0 : ℝ) + (thn : ℝ) / (thd : ℝ) + (Kn : ℝ) / 100) -
      ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u0 : ℝ) + (thn : ℝ) / (thd : ℝ)) / v) ^ 2 := by
    rw [h_eval] at hf1_ev
    exact nonneg_of_mul_nonneg_right hf1_ev (by positivity)
  have hf0 := kk_caseB_f0_le9 hr4 hr9 hu2 huv hvu1 hR1
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hKp_nn : 0 ≤ v + kkK (r - 1) := by have := kkK_nonneg (r - 1); linarith
  have hf1_k : 0 ≤ ((kkK r - (thn : ℝ) / (thd : ℝ)) * (u0 : ℝ) - ((thn : ℝ) / (thd : ℝ)) ^ 2) * R +
      (r : ℝ) * ((u0 : ℝ) + (thn : ℝ) / (thd : ℝ) + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u0 : ℝ) + (thn : ℝ) / (thd : ℝ)) / v) ^ 2 := by
    rw [hK]
    have h1 : ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u0 : ℝ) + (thn : ℝ) / (thd : ℝ)) / v) ^ 2 ≤
        ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u0 : ℝ) + (thn : ℝ) / (thd : ℝ)) / v) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
    linarith
  have hth_pos : (0 : ℝ) < (thn : ℝ) / (thd : ℝ) :=
    div_pos (Int.cast_pos.mpr hthn) (Int.cast_pos.mpr hthd)
  exact kk_caseA_exact hr1 hR_pos.le hv_pos hKp_nn hθ0 hθ_le hth_pos (by simpa using hf0) hf1_k

private lemma cb_ex_4_2_cert : (cb_ex_f1 4 2 85 62 77 60 71 120).allNonneg = true := by decide
private lemma cb_ex_4_3_cert : (cb_ex_f1 4 3 85 62 19 20 119 360).allNonneg = true := by decide
private lemma cb_ex_5_2_cert : (cb_ex_f1 5 2 115 85 29 20 29 36).allNonneg = true := by decide
private lemma cb_ex_5_3_cert : (cb_ex_f1 5 3 115 85 153 140 235 504).allNonneg = true := by decide
private lemma cb_ex_6_2_cert : (cb_ex_f1 6 2 145 115 223 140 319 315).allNonneg = true := by decide
private lemma cb_ex_6_3_cert : (cb_ex_f1 6 3 145 115 341 280 6077 10080).allNonneg = true := by decide
private lemma cb_ex_7_3_cert : (cb_ex_f1 7 3 175 145 3349 2520 1063 1440).allNonneg = true := by decide
private lemma cb_ex_8_3_cert : (cb_ex_f1 8 3 190 175 3601 2520 43903 50400).allNonneg = true := by decide
private lemma cb_ex_8_4_cert : (cb_ex_f1 8 4 190 175 32891 27720 91549 151200).allNonneg = true := by decide
private lemma cb_ex_9_4_cert : (cb_ex_f1 9 4 197 190 35201 27720 65083 92400).allNonneg = true := by decide
private lemma cb_ex_9_5_cert : (cb_ex_f1 9 5 197 190 395243 360360 1268093 2402400).allNonneg = true := by decide

private lemma cb_pw_7_2_0_cert : (cb_pw_f1 7 2 175 145 0 2 67 100).allNonneg = true := by decide
private lemma cb_pw_7_2_1_cert : (cb_pw_f1 7 2 175 145 1 2 1 1).allNonneg = true := by decide
private lemma cb_pw_8_2_0_cert : (cb_pw_f1 8 2 190 175 0 3 11 20).allNonneg = true := by decide
private lemma cb_pw_8_2_1_cert : (cb_pw_f1 8 2 190 175 1 3 77 100).allNonneg = true := by decide
private lemma cb_pw_8_2_2_cert : (cb_pw_f1 8 2 190 175 2 3 1 1).allNonneg = true := by decide
private lemma cb_pw_9_2_0_cert : (cb_pw_f1 9 2 197 190 0 3 27 50).allNonneg = true := by decide
private lemma cb_pw_9_2_1_cert : (cb_pw_f1 9 2 197 190 1 3 19 25).allNonneg = true := by decide
private lemma cb_pw_9_2_2_cert : (cb_pw_f1 9 2 197 190 2 3 1 1).allNonneg = true := by decide
private lemma cb_pw_9_3_0_cert : (cb_pw_f1 9 3 197 190 0 2 17 25).allNonneg = true := by decide
private lemma cb_pw_9_3_1_cert : (cb_pw_f1 9 3 197 190 1 2 1 1).allNonneg = true := by decide

private def cb_u4_DR (r : ℤ) (v pq : IntPoly4) : IntPoly4 :=
  pAdd (pScale 2 v) (pScale (r - 2) pq)

private def cb_u4_NR (r : ℤ) (v pq : IntPoly4) : IntPoly4 :=
  pAdd (cb_u4_DR r v pq) (pScale (2 * (r - 1)) pV3)

private def cb_u4_th1_f1 (r umin Kn Kpn : ℤ) (useUb : Bool) : IntPoly4 :=
  let pq := pAdd pV2 pV3
  let u := pAdd pV0 (pConst umin)
  let v := pAdd (pMul u pq) pV2
  let DR_b := cb_u4_DR r v pq
  let NR_b := cb_u4_NR r v pq
  let thn := pMul (pMul (pAdd (pScale 2 u) (pConst (r - 1))) pq) DR_b
  let thd := pScale 2 (pMul (pMul u pq) NR_b)
  let NR_e := if useUb then pAdd (pMul u pq) (pScale (r - 1) pV3) else NR_b
  let DR_e := if useUb then pMul u pq else DR_b
  let uth := pAdd (pMul u thd) thn
  let cR := pSub (pMul (pSub (pScale Kn thd) (pScale 100 thn)) (pMul u thd)) (pScale 100 (pMul thn thn))
  pSub (pAdd (pMul (pMul cR NR_e) (pMul v v))
             (pScale r (pMul (pAdd (pScale 100 uth) (pScale Kn thd)) (pMul thd (pMul (pMul v v) DR_e)))))
       (pScale (r - 1) (pMul (pAdd (pScale 100 v) (pScale Kpn pq)) (pMul (pMul pq DR_e) (pMul uth uth))))

private def cb_u4_th1_f0 (r umin Kn Kpn : ℤ) : IntPoly4 :=
  let pq := pAdd pV2 pV3
  let u := pAdd pV0 (pConst umin)
  let v := pAdd (pMul u pq) pV2
  let DR_b := cb_u4_DR r v pq
  let NR_b := cb_u4_NR r v pq
  pSub (pAdd (pScale Kn (pMul (pMul u NR_b) (pMul v v)))
             (pScale r (pMul (pAdd (pScale 100 u) (pConst Kn)) (pMul (pMul v v) DR_b))))
       (pScale (r - 1) (pMul (pAdd (pScale 100 v) (pScale Kpn pq)) (pMul (pMul pq DR_b) (pMul u u))))

private def cb_u4_at1_f1 (r umin Kn Kpn : ℤ) : IntPoly4 :=
  let pq := pAdd pV2 pV3
  let u := pAdd pV0 (pConst umin)
  let uh := pMul u pq
  let v := pAdd uh pV2
  let DR_b := cb_u4_DR r v pq
  let NR_b := cb_u4_NR r v pq
  let up1 := pAdd uh pq
  let cR := pSub (pScale (Kn - 100) uh) (pScale 100 pq)
  pSub (pAdd (pMul (pMul cR NR_b) (pMul v v))
             (pScale r (pMul (pAdd (pScale 100 up1) (pScale Kn pq)) (pMul (pMul v v) DR_b))))
       (pScale (r - 1) (pMul (pAdd (pScale 100 v) (pScale Kpn pq)) (pMul DR_b (pMul up1 up1))))

private lemma cb_r4_u4_f0_cert : (cb_u4_th1_f0 4 4 85 62).allNonneg = true := by decide
private lemma cb_r4_u4_lb_cert : (cb_u4_th1_f1 4 4 85 62 false).allNonneg = true := by decide
private lemma cb_r4_u4_ub_cert : (cb_u4_th1_f1 4 4 85 62 true).allNonneg = true := by decide
private lemma cb_r5_u4_f0_cert : (cb_u4_th1_f0 5 4 115 85).allNonneg = true := by decide
private lemma cb_r5_u4_lb_cert : (cb_u4_th1_f1 5 4 115 85 false).allNonneg = true := by decide
private lemma cb_r5_u4_ub_cert : (cb_u4_th1_f1 5 4 115 85 true).allNonneg = true := by decide
private lemma cb_r6_u4_f0_cert : (cb_u4_th1_f0 6 4 145 115).allNonneg = true := by decide
private lemma cb_r6_u4_lb_cert : (cb_u4_th1_f1 6 4 145 115 false).allNonneg = true := by decide
private lemma cb_r6_u4_ub_cert : (cb_u4_th1_f1 6 4 145 115 true).allNonneg = true := by decide
private lemma cb_r7_u4_at1_cert : (cb_u4_at1_f1 7 4 175 145).allNonneg = true := by decide
private lemma cb_r8_u5_at1_cert : (cb_u4_at1_f1 8 5 190 175).allNonneg = true := by decide
private lemma cb_r9_u6_at1_cert : (cb_u4_at1_f1 9 6 197 190).allNonneg = true := by decide

private lemma cb_u4_th1_finish {r u : ℕ} (hr4 : 4 ≤ r) (hr9 : r ≤ 9) (hu4 : 4 ≤ u) (Kn Kpn : ℤ)
    (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100)
    (hlb : (cb_u4_th1_f1 r 4 Kn Kpn false).allNonneg = true)
    (hub : (cb_u4_th1_f1 r 4 Kn Kpn true).allNonneg = true)
    {v θ R : ℝ} (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have hR_pos : 0 < R := by linarith
  set q : ℝ := (u : ℝ) + 1 - v
  set p : ℝ := v - (u : ℝ)
  set DR_b : ℝ := 2 * v + (r : ℝ) - 2
  set NR_b : ℝ := DR_b + 2 * ((r : ℝ) - 1) * q
  have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hDRb_pos : 0 < DR_b := by dsimp [DR_b]; linarith
  have hNRb_pos : 0 < NR_b := by dsimp [NR_b]; nlinarith
  have hR_lb : NR_b / DR_b ≤ R := by
    have hlin := kk_caseB_R_lin (by omega : 2 ≤ r) hv_pos hvu1 hR
    refine le_trans (le_of_eq ?_) hlin
    have hne : 2 * v + (r : ℝ) - 2 ≠ 0 := by linarith
    dsimp [NR_b, DR_b, q]; field_simp [hne]
  have hR_ub : R ≤ ((u : ℝ) + ((r : ℝ) - 1) * q) / (u : ℝ) := by
    have hub0 := kk_caseB_R_ub (by omega : 1 ≤ r) (by omega : 1 ≤ u) huv hvu1 hR
    refine le_trans hub0 (le_of_eq ?_)
    dsimp [q]; field_simp [hu_pos.ne']
  have hθ_le : θ ≤ (2 * (u : ℝ) + (r : ℝ) - 1) * DR_b / (2 * (u : ℝ) * NR_b) :=
    kk_th_1f_of_lb (by omega : 1 ≤ r) hu_pos hθ0 hNRb_pos hDRb_pos hR_lb hprod
  set thn : ℝ := (2 * (u : ℝ) + (r : ℝ) - 1) * DR_b
  set thd : ℝ := 2 * (u : ℝ) * NR_b
  have hthn_pos : 0 < thn := by dsimp [thn]; nlinarith
  have hthd_pos : 0 < thd := by dsimp [thd]; positivity
  have hth_pos : 0 < thn / thd := div_pos hthn_pos hthd_pos
  set a0 : ℝ := (u : ℝ) - 4
  have ha0 : 0 ≤ a0 := by dsimp [a0]; exact sub_nonneg.mpr (by exact_mod_cast hu4)
  have he_pq : (pAdd pV2 pV3).eval a0 0 p q = 1 := by
    simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
  have he_u : (pAdd pV0 (pConst 4)).eval a0 0 p q = (u : ℝ) := by
    simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
  have he_v : (pAdd (pMul (pAdd pV0 (pConst 4)) (pAdd pV2 pV3)) pV2).eval a0 0 p q = v := by
    simp only [eval_pAdd, eval_pMul, he_u, he_pq, eval_pV2, mul_one]; dsimp [p]; ring
  have he_DRb : (cb_u4_DR r (pAdd (pMul (pAdd pV0 (pConst 4)) (pAdd pV2 pV3)) pV2) (pAdd pV2 pV3)).eval a0 0 p q = DR_b := by
    unfold cb_u4_DR; simp only [eval_pAdd, eval_pScale, he_v, he_pq, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    dsimp [DR_b]; ring
  have he_NRb : (cb_u4_NR r (pAdd (pMul (pAdd pV0 (pConst 4)) (pAdd pV2 pV3)) pV2) (pAdd pV2 pV3)).eval a0 0 p q = NR_b := by
    unfold cb_u4_NR; simp only [eval_pAdd, eval_pScale, he_DRb, eval_pV3, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    dsimp [NR_b, q]
  have hf1_lb_ev := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ hlb
  have hf1_ub_ev := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ hub
  have hev_lb : (cb_u4_th1_f1 r 4 Kn Kpn false).eval a0 0 p q =
      100 * DR_b * v ^ 2 * thd ^ 2 *
        ((((Kn : ℝ) / 100 - thn / thd) * (u : ℝ) - (thn / thd) ^ 2) * (NR_b / DR_b) +
          (r : ℝ) * ((u : ℝ) + thn / thd + (Kn : ℝ) / 100) -
          ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u : ℝ) + thn / thd) / v) ^ 2) := by
    unfold cb_u4_th1_f1; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, eval_pSub, eval_pAdd, eval_pMul, eval_pScale, eval_pConst,
      he_pq, he_u, he_v, he_DRb, he_NRb, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    have h1 : (2 * (u : ℝ) + ((r : ℝ) - 1)) * 1 * DR_b = thn := by dsimp [thn]; ring
    have h2 : 2 * ((u : ℝ) * 1 * NR_b) = thd := by dsimp [thd]; ring
    rw [h1, h2]
    clear_value a0 p q thn thd NR_b DR_b
    field_simp
  have hev_ub : (cb_u4_th1_f1 r 4 Kn Kpn true).eval a0 0 p q =
      100 * (u : ℝ) * v ^ 2 * thd ^ 2 *
        ((((Kn : ℝ) / 100 - thn / thd) * (u : ℝ) - (thn / thd) ^ 2) * (((u : ℝ) + ((r : ℝ) - 1) * q) / (u : ℝ)) +
          (r : ℝ) * ((u : ℝ) + thn / thd + (Kn : ℝ) / 100) -
          ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u : ℝ) + thn / thd) / v) ^ 2) := by
    unfold cb_u4_th1_f1; dsimp only
    simp only [↓reduceIte, eval_pSub, eval_pAdd, eval_pMul, eval_pScale, eval_pConst, eval_pV3,
      he_pq, he_u, he_v, he_DRb, he_NRb, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    have h1 : (2 * (u : ℝ) + ((r : ℝ) - 1)) * 1 * DR_b = thn := by dsimp [thn]; ring
    have h2 : 2 * ((u : ℝ) * 1 * NR_b) = thd := by dsimp [thd]; ring
    rw [h1, h2]
    clear_value a0 p q thn thd NR_b DR_b
    field_simp
  have h1 : 0 ≤ ((kkK r - thn / thd) * (u : ℝ) - (thn / thd) ^ 2) * (NR_b / DR_b) +
      (r : ℝ) * ((u : ℝ) + thn / thd + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + thn / thd) / v) ^ 2 := by
    rw [hev_lb] at hf1_lb_ev
    have hnn := nonneg_of_mul_nonneg_right hf1_lb_ev (by positivity)
    rw [hK]
    have hsub : ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + thn / thd) / v) ^ 2 ≤
        ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u : ℝ) + thn / thd) / v) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
    linarith
  have h2 : 0 ≤ ((kkK r - thn / thd) * (u : ℝ) - (thn / thd) ^ 2) * (((u : ℝ) + ((r : ℝ) - 1) * q) / (u : ℝ)) +
      (r : ℝ) * ((u : ℝ) + thn / thd + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + thn / thd) / v) ^ 2 := by
    rw [hev_ub] at hf1_ub_ev
    have hnn := nonneg_of_mul_nonneg_right hf1_ub_ev (by positivity)
    rw [hK]
    have hsub : ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + thn / thd) / v) ^ 2 ≤
        ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u : ℝ) + thn / thd) / v) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
    linarith
  have hf0 := kk_caseB_f0_le9 hr4 hr9 (by omega : 2 ≤ u) huv hvu1 hR1
  exact kk_caseB_from_rat_two (by omega) (by omega) hv_pos hR_pos.le hθ0 hθ_le hth_pos hR_lb hR_ub hf0 h1 h2

private lemma cb_u4_at1_finish {r u umin : ℕ} (hr4 : 4 ≤ r) (hr9 : r ≤ 9) (hu : umin ≤ u) (humin : 4 ≤ umin)
    (Kn Kpn : ℤ) (hK : kkK r = (Kn : ℝ) / 100) (hKp : kkK (r - 1) ≤ (Kpn : ℝ) / 100) (hK1 : 175 ≤ Kn)
    (hcert : (cb_u4_at1_f1 r umin Kn Kpn).allNonneg = true)
    {v θ R : ℝ} (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have hR_pos : 0 < R := by linarith
  have hθ1 : θ ≤ 1 := kk_caseB_th_le_one (by omega) (by omega) hR1 hθ0 hprod
  set q : ℝ := (u : ℝ) + 1 - v
  set p : ℝ := v - (u : ℝ)
  set DR_b : ℝ := 2 * v + (r : ℝ) - 2
  set NR_b : ℝ := DR_b + 2 * ((r : ℝ) - 1) * q
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have hDRb_pos : 0 < DR_b := by dsimp [DR_b]; linarith
  have hR_lb : NR_b / DR_b ≤ R := by
    have hlin := kk_caseB_R_lin (by omega : 2 ≤ r) hv_pos hvu1 hR
    refine le_trans (le_of_eq ?_) hlin
    have hne : 2 * v + (r : ℝ) - 2 ≠ 0 := by linarith
    dsimp [NR_b, DR_b, q]; field_simp
  set a0 : ℝ := (u : ℝ) - (umin : ℝ)
  have ha0 : 0 ≤ a0 := by dsimp [a0]; exact sub_nonneg.mpr (by exact_mod_cast hu)
  have hf1_ev := IntPoly4.eval_nonneg_of_allNonneg ha0 le_rfl hp0 hq0 _ hcert
  have he_pq : (pAdd pV2 pV3).eval a0 0 p q = 1 := by
    simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [p, q]; ring
  have he_u : (pAdd pV0 (pConst (umin : ℤ))).eval a0 0 p q = (u : ℝ) := by
    simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_natCast]; dsimp [a0]; ring
  have he_v : (pAdd (pMul (pAdd pV0 (pConst (umin : ℤ))) (pAdd pV2 pV3)) pV2).eval a0 0 p q = v := by
    simp only [eval_pAdd, eval_pMul, he_u, he_pq, eval_pV2, mul_one]; dsimp [p]; ring
  have he_DRb : (cb_u4_DR r (pAdd (pMul (pAdd pV0 (pConst (umin : ℤ))) (pAdd pV2 pV3)) pV2) (pAdd pV2 pV3)).eval a0 0 p q = DR_b := by
    unfold cb_u4_DR; simp only [eval_pAdd, eval_pScale, he_v, he_pq, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    dsimp [DR_b]; ring
  have he_NRb : (cb_u4_NR r (pAdd (pMul (pAdd pV0 (pConst (umin : ℤ))) (pAdd pV2 pV3)) pV2) (pAdd pV2 pV3)).eval a0 0 p q = NR_b := by
    unfold cb_u4_NR; simp only [eval_pAdd, eval_pScale, he_DRb, eval_pV3, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    dsimp [NR_b, q]
  have heval : (cb_u4_at1_f1 r umin Kn Kpn).eval a0 0 p q =
      100 * DR_b * v ^ 2 *
        ((((Kn : ℝ) / 100 - 1) * (u : ℝ) - 1) * (NR_b / DR_b) +
          (r : ℝ) * ((u : ℝ) + 1 + (Kn : ℝ) / 100) -
          ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u : ℝ) + 1) / v) ^ 2) := by
    unfold cb_u4_at1_f1
    dsimp only
    simp only [eval_pSub, eval_pAdd, eval_pMul, eval_pScale,
      he_pq, he_u, he_v, he_DRb, he_NRb, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    clear_value a0 p q NR_b DR_b
    field_simp
  rw [heval] at hf1_ev
  have h1_lb := nonneg_of_mul_nonneg_right hf1_ev (by positivity)
  have hcR_nn : 0 ≤ ((Kn : ℝ) / 100 - 1) * (u : ℝ) - 1 := by
    have hu4' : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 4 ≤ u)
    have hKn' : (175 : ℝ) ≤ (Kn : ℝ) := by exact_mod_cast hK1
    nlinarith
  have hf1_R : 0 ≤ ((kkK r - 1) * (u : ℝ) - 1 ^ 2) * R + (r : ℝ) * ((u : ℝ) + 1 + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + 1) / v) ^ 2 := by
    have hmul : (((Kn : ℝ) / 100 - 1) * (u : ℝ) - 1) * (NR_b / DR_b) ≤
        (((Kn : ℝ) / 100 - 1) * (u : ℝ) - 1) * R :=
      mul_le_mul_of_nonneg_left hR_lb hcR_nn
    have hsub : ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + 1) / v) ^ 2 ≤
        ((r : ℝ) - 1) * (v + (Kpn : ℝ) / 100) * (((u : ℝ) + 1) / v) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
    rw [hK]; linarith
  have hf0 := kk_caseB_f0_le9 hr4 hr9 (by omega : 2 ≤ u) huv hvu1 hR1
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hKp_nn : 0 ≤ v + kkK (r - 1) := by have := kkK_nonneg (r - 1); linarith
  exact kk_caseA_exact hr1 hR_pos.le hv_pos hKp_nn hθ0 hθ1 zero_lt_one (by simpa using hf0) hf1_R

private lemma kruskal_katona_caseB_le9 {r u : ℕ} (hr4 : 4 ≤ r) (hr9 : r ≤ 9) (hu2 : 2 ≤ u) {v θ R : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hS : ∀ (n1 d1 n2 d2 : ℤ),
      (∀ (h1 : ∑ j ∈ Finset.range r, (1 / ((u : ℝ) + (j : ℝ))) = (n1 : ℝ) / (d1 : ℝ))
         (h2 : ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range i, (1 / (((u : ℝ) + (j : ℝ)) * ((u : ℝ) + (i : ℝ)))) = (n2 : ℝ) / (d2 : ℝ)), True) → True :=
    fun _ _ _ _ _ => trivial
  clear hS
  interval_cases r
  · -- r = 4
    rcases lt_or_ge u 4 with hu4 | hu4
    · interval_cases u
      · exact cb_ex_finish (r := 4) (u0 := 2) (by omega) (by omega) (by omega) 85 62 77 60 71 120
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_4_2_cert huv hvu1 hθ0 hprod hR
      · exact cb_ex_finish (r := 4) (u0 := 3) (by omega) (by omega) (by omega) 85 62 19 20 119 360
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_4_3_cert huv hvu1 hθ0 hprod hR
    · exact cb_u4_th1_finish (by omega) (by omega) hu4 85 62
        (by unfold kkK; norm_num) (by unfold kkK; norm_num)
        cb_r4_u4_lb_cert cb_r4_u4_ub_cert huv hvu1 hθ0 hprod hR
  · -- r = 5
    rcases lt_or_ge u 4 with hu4 | hu4
    · interval_cases u
      · exact cb_ex_finish (r := 5) (u0 := 2) (by omega) (by omega) (by omega) 115 85 29 20 29 36
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_5_2_cert huv hvu1 hθ0 hprod hR
      · exact cb_ex_finish (r := 5) (u0 := 3) (by omega) (by omega) (by omega) 115 85 153 140 235 504
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_5_3_cert huv hvu1 hθ0 hprod hR
    · exact cb_u4_th1_finish (by omega) (by omega) hu4 115 85
        (by unfold kkK; norm_num) (by unfold kkK; norm_num)
        cb_r5_u4_lb_cert cb_r5_u4_ub_cert huv hvu1 hθ0 hprod hR
  · -- r = 6
    rcases lt_or_ge u 4 with hu4 | hu4
    · interval_cases u
      · exact cb_ex_finish (r := 6) (u0 := 2) (by omega) (by omega) (by omega) 145 115 223 140 319 315
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_6_2_cert huv hvu1 hθ0 hprod hR
      · exact cb_ex_finish (r := 6) (u0 := 3) (by omega) (by omega) (by omega) 145 115 341 280 6077 10080
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_6_3_cert huv hvu1 hθ0 hprod hR
    · exact cb_u4_th1_finish (by omega) (by omega) hu4 145 115
        (by unfold kkK; norm_num) (by unfold kkK; norm_num)
        cb_r6_u4_lb_cert cb_r6_u4_ub_cert huv hvu1 hθ0 hprod hR
  · -- r = 7
    rcases lt_or_ge u 4 with hu4 | hu4
    · interval_cases u
      · rcases le_or_gt v (2 + 1 / 2) with hv0 | hv1
        · exact cb_pw_finish (r := 7) (u0 := 2) (by omega) (by omega) (by omega) 175 145 0 2 67 100
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by unfold kkK; norm_num) (by unfold kkK; norm_num)
            (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
            cb_pw_7_2_0_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
        · exact cb_pw_finish (r := 7) (u0 := 2) (by omega) (by omega) (by omega) 175 145 1 2 1 1
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by unfold kkK; norm_num) (by unfold kkK; norm_num)
            (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
            cb_pw_7_2_1_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
      · exact cb_ex_finish (r := 7) (u0 := 3) (by omega) (by omega) (by omega) 175 145 3349 2520 1063 1440
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_7_3_cert huv hvu1 hθ0 hprod hR
    · exact cb_u4_at1_finish (by omega) (by omega) hu4 (by omega) 175 145
        (by unfold kkK; norm_num) (by unfold kkK; norm_num) (by norm_num)
        cb_r7_u4_at1_cert huv hvu1 hθ0 hprod hR
  · -- r = 8
    rcases lt_or_ge u 5 with hu5 | hu5
    · interval_cases u
      · rcases le_or_gt v (2 + 1 / 3) with hv0 | hv0
        · exact cb_pw_finish (r := 8) (u0 := 2) (by omega) (by omega) (by omega) 190 175 0 3 11 20
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by unfold kkK; norm_num) (by unfold kkK; norm_num)
            (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
            cb_pw_8_2_0_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
        · rcases le_or_gt v (2 + 2 / 3) with hv1 | hv1
          · exact cb_pw_finish (r := 8) (u0 := 2) (by omega) (by omega) (by omega) 190 175 1 3 77 100
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by unfold kkK; norm_num) (by unfold kkK; norm_num)
              (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
              cb_pw_8_2_1_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
          · exact cb_pw_finish (r := 8) (u0 := 2) (by omega) (by omega) (by omega) 190 175 2 3 1 1
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by unfold kkK; norm_num) (by unfold kkK; norm_num)
              (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
              cb_pw_8_2_2_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
      · exact cb_ex_finish (r := 8) (u0 := 3) (by omega) (by omega) (by omega) 190 175 3601 2520 43903 50400
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_8_3_cert huv hvu1 hθ0 hprod hR
      · exact cb_ex_finish (r := 8) (u0 := 4) (by omega) (by omega) (by omega) 190 175 32891 27720 91549 151200
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_8_4_cert huv hvu1 hθ0 hprod hR
    · exact cb_u4_at1_finish (by omega) (by omega) hu5 (by omega) 190 175
        (by unfold kkK; norm_num) (by unfold kkK; norm_num) (by norm_num)
        cb_r8_u5_at1_cert huv hvu1 hθ0 hprod hR
  · -- r = 9
    rcases lt_or_ge u 6 with hu6 | hu6
    · interval_cases u
      · rcases le_or_gt v (2 + 1 / 3) with hv0 | hv0
        · exact cb_pw_finish (r := 9) (u0 := 2) (by omega) (by omega) (by omega) 197 190 0 3 27 50
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by unfold kkK; norm_num) (by unfold kkK; norm_num)
            (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
            cb_pw_9_2_0_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
        · rcases le_or_gt v (2 + 2 / 3) with hv1 | hv1
          · exact cb_pw_finish (r := 9) (u0 := 2) (by omega) (by omega) (by omega) 197 190 1 3 19 25
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by unfold kkK; norm_num) (by unfold kkK; norm_num)
              (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
              cb_pw_9_2_1_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
          · exact cb_pw_finish (r := 9) (u0 := 2) (by omega) (by omega) (by omega) 197 190 2 3 1 1
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by unfold kkK; norm_num) (by unfold kkK; norm_num)
              (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
              cb_pw_9_2_2_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
      · rcases le_or_gt v (3 + 1 / 2) with hv0 | hv0
        · exact cb_pw_finish (r := 9) (u0 := 3) (by omega) (by omega) (by omega) 197 190 0 2 17 25
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by unfold kkK; norm_num) (by unfold kkK; norm_num)
            (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
            cb_pw_9_3_0_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
        · exact cb_pw_finish (r := 9) (u0 := 3) (by omega) (by omega) (by omega) 197 190 1 2 1 1
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by unfold kkK; norm_num) (by unfold kkK; norm_num)
            (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num)
            cb_pw_9_3_1_cert (by norm_num at huv hvu1 ⊢; linarith) (by norm_num at huv hvu1 ⊢; linarith) hθ0 hprod hR
      · exact cb_ex_finish (r := 9) (u0 := 4) (by omega) (by omega) (by omega) 197 190 35201 27720 65083 92400
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_9_4_cert huv hvu1 hθ0 hprod hR
      · exact cb_ex_finish (r := 9) (u0 := 5) (by omega) (by omega) (by omega) 197 190 395243 360360 1268093 2402400
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by unfold kkK; norm_num) (by unfold kkK; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          (by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num)
          cb_ex_9_5_cert huv hvu1 hθ0 hprod hR
    · exact cb_u4_at1_finish (by omega) (by omega) hu6 (by omega) 197 190
        (by unfold kkK; norm_num) (by unfold kkK; norm_num) (by norm_num)
        cb_r9_u6_at1_cert huv hvu1 hθ0 hprod hR

/-! ##### Large Case B (`10 ≤ r`) -/

private def cb_r10_le_u_f0 : IntPoly4 :=
  let pq := pAdd pV2 pV3
  let r := pAdd pV0 (pConst 10)
  let u := pAdd pV1 (pConst 2)
  let rm1 := pSub r (pConst 1)
  let S := pMul rm1 pq
  let Sq := pMul u pV3
  let Sv := pSub (pMul S (pAdd u (pConst 1))) Sq
  let DR := pAdd (pScale 2 Sv) (pMul (pSub r (pConst 2)) S)
  let NR := pAdd DR (pScale 2 (pMul rm1 Sq))
  let Su := pMul S u
  pSub (pAdd (pMul (pScale 2 u) (pMul NR (pMul (pMul Sv Sv) S)))
             (pMul r (pMul (pAdd u (pConst 2)) (pMul (pMul Sv Sv) (pMul DR S)))))
       (pMul rm1 (pMul (pAdd Sv (pScale 2 S)) (pMul (pMul Su Su) DR)))

private def cb_r10_le_u_f1 : IntPoly4 :=
  let pq := pAdd pV2 pV3
  let r := pAdd pV0 (pConst 10)
  let u := pAdd pV1 (pConst 2)
  let rm1 := pSub r (pConst 1)
  let S := pMul rm1 pq
  let Sq := pMul u pV3
  let Sv := pSub (pMul S (pAdd u (pConst 1))) Sq
  let DR := pAdd (pScale 2 Sv) (pMul (pSub r (pConst 2)) S)
  let NR := pAdd DR (pScale 2 (pMul rm1 Sq))
  let Su := pMul S u
  pSub (pAdd (pMul (pMul (pSub u (pConst 1)) NR) (pMul (pMul Sv Sv) S))
             (pMul r (pMul (pAdd u (pConst 3)) (pMul (pMul Sv Sv) (pMul DR S)))))
       (pMul rm1 (pMul (pAdd Sv (pScale 2 S)) (pMul (pMul (pAdd Su S) (pAdd Su S)) DR)))

private lemma cb_r10_le_u_f0_cert : cb_r10_le_u_f0.allNonneg = true := by decide
private lemma cb_r10_le_u_f1_cert : cb_r10_le_u_f1.allNonneg = true := by decide

private lemma cb_r10_le_u_finish {r u : ℕ} (hr10 : 10 ≤ r) (hu2 : 2 ≤ u) {v θ R : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (hle : ((r : ℝ) - 1) * ((u : ℝ) + 1 - v) ≤ (u : ℝ))
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have hR_pos : 0 < R := by linarith
  have hθ1 : θ ≤ 1 := kk_caseB_th_le_one (by omega) (by omega) hR1 hθ0 hprod
  have hK : kkK r = 2 := kkK_eq_two_of_ge10 hr10
  have hKp : kkK (r - 1) ≤ 2 := kkK_le_two (r - 1)
  set q : ℝ := (u : ℝ) + 1 - v
  set S_v : ℝ := ((r : ℝ) - 1) * v
  set DR_v : ℝ := 2 * S_v + ((r : ℝ) - 2) * ((r : ℝ) - 1)
  set NR_v : ℝ := DR_v + 2 * ((r : ℝ) - 1) * (((r : ℝ) - 1) * q)
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hDR_pos : 0 < DR_v := by
    have : 0 < (r : ℝ) - 2 := by linarith
    have : 0 < (r : ℝ) - 1 := by linarith
    dsimp [DR_v, S_v]; nlinarith
  have hR_lb : NR_v / DR_v ≤ R := by
    have hlin := kk_caseB_R_lin (by omega : 2 ≤ r) hv_pos hvu1 hR
    refine le_trans (le_of_eq ?_) hlin
    have hne : 2 * v + (r : ℝ) - 2 ≠ 0 := by linarith
    have hDR_ne : DR_v ≠ 0 := hDR_pos.ne'
    rw [div_eq_iff hDR_ne]
    dsimp [NR_v, DR_v, S_v, q]
    field_simp [hne]; ring
  set a0 : ℝ := (r : ℝ) - 10
  set a1 : ℝ := (u : ℝ) - 2
  set qz : ℝ := ((r : ℝ) - 1) * q / (u : ℝ)
  set pz : ℝ := 1 - qz
  have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
  have ha1 : 0 ≤ a1 := by dsimp [a1]; exact sub_nonneg.mpr (by exact_mod_cast hu2)
  have hqz0 : 0 ≤ qz := by
    have : 0 ≤ (r : ℝ) - 1 := by linarith
    dsimp [qz]; positivity
  have hpz0 : 0 ≤ pz := by dsimp [pz, qz]; rw [sub_nonneg, div_le_one hu_pos]; exact hle
  have hf0_ev := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hpz0 hqz0 _ cb_r10_le_u_f0_cert
  have hf1_ev := IntPoly4.eval_nonneg_of_allNonneg ha0 ha1 hpz0 hqz0 _ cb_r10_le_u_f1_cert
  have he_pq : (pAdd pV2 pV3).eval a0 a1 pz qz = 1 := by
    simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [pz, qz]; ring
  have he_r : (pAdd pV0 (pConst 10)).eval a0 a1 pz qz = (r : ℝ) := by
    simp only [eval_pAdd, eval_pV0, eval_pConst, Int.cast_ofNat]; dsimp [a0]; ring
  have he_u : (pAdd pV1 (pConst 2)).eval a0 a1 pz qz = (u : ℝ) := by
    simp only [eval_pAdd, eval_pV1, eval_pConst, Int.cast_ofNat]; dsimp [a1]; ring
  have he_S : (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 1)) (pAdd pV2 pV3)).eval a0 a1 pz qz = (r : ℝ) - 1 := by
    simp only [eval_pMul, eval_pSub, eval_pConst, he_r, he_pq, Int.cast_one, mul_one]
  have he_Sq : (pMul (pAdd pV1 (pConst 2)) pV3).eval a0 a1 pz qz = ((r : ℝ) - 1) * q := by
    simp only [eval_pMul, he_u, eval_pV3]; dsimp [qz]; field_simp
  have he_Sv : (pSub (pMul (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 1)) (pAdd pV2 pV3))
      (pAdd (pAdd pV1 (pConst 2)) (pConst 1))) (pMul (pAdd pV1 (pConst 2)) pV3)).eval a0 a1 pz qz = S_v := by
    simp only [eval_pSub, eval_pMul, eval_pAdd, eval_pConst, he_S, he_u, he_Sq, Int.cast_one]
    dsimp [S_v, q]; ring
  have he_DR : (pAdd (pScale 2 (pSub (pMul (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 1)) (pAdd pV2 pV3))
      (pAdd (pAdd pV1 (pConst 2)) (pConst 1))) (pMul (pAdd pV1 (pConst 2)) pV3)))
      (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 2))
        (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 1)) (pAdd pV2 pV3)))).eval a0 a1 pz qz = DR_v := by
    simp only [eval_pAdd, eval_pScale, eval_pMul, eval_pSub, eval_pConst, he_Sv, he_r, he_S, Int.cast_ofNat]
    rfl
  have he_NR : (pAdd (pAdd (pScale 2 (pSub (pMul (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 1)) (pAdd pV2 pV3))
      (pAdd (pAdd pV1 (pConst 2)) (pConst 1))) (pMul (pAdd pV1 (pConst 2)) pV3)))
      (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 2))
        (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 1)) (pAdd pV2 pV3))))
      (pScale 2 (pMul (pSub (pAdd pV0 (pConst 10)) (pConst 1)) (pMul (pAdd pV1 (pConst 2)) pV3)))).eval a0 a1 pz qz = NR_v := by
    simp only [eval_pAdd, eval_pScale, eval_pMul, eval_pSub, eval_pConst, he_DR, he_r, he_Sq, Int.cast_ofNat, Int.cast_one]
    dsimp [NR_v]; ring
  have hev0 : cb_r10_le_u_f0.eval a0 a1 pz qz =
      ((r : ℝ) - 1) ^ 3 * DR_v * v ^ 2 *
        (2 * (u : ℝ) * (NR_v / DR_v) + (r : ℝ) * ((u : ℝ) + 2) -
          ((r : ℝ) - 1) * (v + 2) * ((u : ℝ) / v) ^ 2) := by
    unfold cb_r10_le_u_f0; dsimp only
    simp only [eval_pSub, eval_pAdd, eval_pMul, eval_pScale, eval_pConst,
      he_r, he_u, he_S, he_Sv, he_DR, he_NR, Int.cast_ofNat, Int.cast_one]
    have hSv' : S_v = ((r : ℝ) - 1) * v := rfl
    have hv_ne : v ≠ 0 := by linarith
    have hDR_ne : DR_v ≠ 0 := hDR_pos.ne'
    clear_value a0 a1 pz qz DR_v NR_v
    rw [hSv']
    field_simp [hDR_ne, hv_ne]
  have hev1 : cb_r10_le_u_f1.eval a0 a1 pz qz =
      ((r : ℝ) - 1) ^ 3 * DR_v * v ^ 2 *
        (((2 - 1) * (u : ℝ) - 1 ^ 2) * (NR_v / DR_v) + (r : ℝ) * ((u : ℝ) + 1 + 2) -
          ((r : ℝ) - 1) * (v + 2) * (((u : ℝ) + 1) / v) ^ 2) := by
    unfold cb_r10_le_u_f1; dsimp only
    simp only [eval_pSub, eval_pAdd, eval_pMul, eval_pScale, eval_pConst,
      he_r, he_u, he_S, he_Sv, he_DR, he_NR, Int.cast_ofNat, Int.cast_one]
    have hv_ne : v ≠ 0 := by linarith
    have hDR_ne : DR_v ≠ 0 := hDR_pos.ne'
    have hSv' : S_v = ((r : ℝ) - 1) * v := rfl
    clear_value a0 a1 pz qz DR_v NR_v
    rw [hSv']
    field_simp [hDR_ne, hv_ne]; ring
  rw [hev0] at hf0_ev
  rw [hev1] at hf1_ev
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have h0_lb := nonneg_of_mul_nonneg_right hf0_ev (by positivity)
  have h1_lb := nonneg_of_mul_nonneg_right hf1_ev (by positivity)
  have hu2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have hf0 : 0 ≤ kkK r * (u : ℝ) * R + (r : ℝ) * ((u : ℝ) + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u : ℝ) / v) ^ 2 := by
    rw [hK]
    have hmul : 2 * (u : ℝ) * (NR_v / DR_v) ≤ 2 * (u : ℝ) * R := mul_le_mul_of_nonneg_left hR_lb (by positivity)
    have hsub : ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((u : ℝ) / v) ^ 2 ≤ ((r : ℝ) - 1) * (v + 2) * ((u : ℝ) / v) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
    linarith
  have hf1 : 0 ≤ ((kkK r - 1) * (u : ℝ) - 1 ^ 2) * R + (r : ℝ) * ((u : ℝ) + 1 + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + 1) / v) ^ 2 := by
    rw [hK]
    have hc : 0 ≤ (2 - 1) * (u : ℝ) - 1 ^ 2 := by linarith
    have hmul : ((2 - 1) * (u : ℝ) - 1 ^ 2) * (NR_v / DR_v) ≤ ((2 - 1) * (u : ℝ) - 1 ^ 2) * R :=
      mul_le_mul_of_nonneg_left hR_lb hc
    have hsub : ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + 1) / v) ^ 2 ≤
        ((r : ℝ) - 1) * (v + 2) * (((u : ℝ) + 1) / v) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by linarith)
    linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
  have hKp_nn : 0 ≤ v + kkK (r - 1) := by have := kkK_nonneg (r - 1); linarith
  exact kk_caseA_exact hr1 hR_pos.le hv_pos hKp_nn hθ0 hθ1 zero_lt_one (by simpa using hf0) hf1

private lemma prod_shift_div_tel (n : ℕ) {w : ℝ} (hw : 0 < w) :
    ∏ j ∈ Finset.range n, ((w + 1 + (j : ℝ)) / (w + (j : ℝ))) = (w + (n : ℝ)) / w := by
  induction n with
  | zero => simp [div_self hw.ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : w + (n : ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring

private lemma kk_caseB_rpow_lb {r u : ℕ} (hr : 2 ≤ r) {v R : ℝ} (hv : 0 < v)
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1)
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    1 + ((u : ℝ) + 1 - v) * Real.log ((v + (r : ℝ) - 1) / v) ≤ R := by
  set q : ℝ := (u : ℝ) + 1 - v
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv hvu1 hR
  have hR_pos : 0 < R := by linarith
  have hrew : R = ∏ j ∈ Finset.range (r - 1), (1 + q / (v + (j : ℝ))) := by
    rw [hR]; apply Finset.prod_congr rfl; intro j _
    have : v + (j : ℝ) ≠ 0 := by positivity
    dsimp [q]; field_simp; ring
  have hlogR : Real.log R = ∑ j ∈ Finset.range (r - 1), Real.log (1 + q / (v + (j : ℝ))) := by
    rw [hrew, Real.log_prod]
    intro j _; positivity
  have hsum_lb : q * ∑ j ∈ Finset.range (r - 1), Real.log (1 + 1 / (v + (j : ℝ))) ≤
      ∑ j ∈ Finset.range (r - 1), Real.log (1 + q / (v + (j : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa [div_one] using log_one_add_div_ge_ratio hq0 zero_lt_one hq1 (by positivity : 0 < v + (j : ℝ))
  have htel : ∑ j ∈ Finset.range (r - 1), Real.log (1 + 1 / (v + (j : ℝ))) =
      Real.log ((v + (r : ℝ) - 1) / v) := by
    have h1 : ∀ j ∈ Finset.range (r - 1), Real.log (1 + 1 / (v + (j : ℝ))) =
        Real.log ((v + 1 + (j : ℝ)) / (v + (j : ℝ))) := fun j _ => by
      have hne : v + (j : ℝ) ≠ 0 := by positivity
      congr 1; field_simp; ring
    have hlogp : ∑ j ∈ Finset.range (r - 1), Real.log ((v + 1 + (j : ℝ)) / (v + (j : ℝ))) =
        Real.log (∏ j ∈ Finset.range (r - 1), ((v + 1 + (j : ℝ)) / (v + (j : ℝ)))) := by
      rw [Real.log_prod]
      intro j _; positivity
    rw [Finset.sum_congr rfl h1, hlogp, prod_shift_div_tel (r - 1) hv, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    ring_nf
  have hlog_le : q * Real.log ((v + (r : ℝ) - 1) / v) ≤ Real.log R := by
    rw [hlogR, ← htel]; exact hsum_lb
  calc 1 + q * Real.log ((v + (r : ℝ) - 1) / v)
      ≤ Real.exp (q * Real.log ((v + (r : ℝ) - 1) / v)) := by linarith [Real.add_one_le_exp (q * Real.log ((v + (r : ℝ) - 1) / v))]
    _ ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr hlog_le
    _ = R := Real.exp_log hR_pos

private lemma kk_caseB_delta_ub {r u : ℕ} (hr : 2 ≤ r) (hu : 1 ≤ u) {v θ R : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    let δ := θ - (v - (u : ℝ))
    let q := (u : ℝ) + 1 - v
    0 ≤ δ ∧ δ ≤ q ∧
      δ * Real.log ((v + (r : ℝ)) / v) ≤ ((u : ℝ) * (R - 1) + q) / (v + (r : ℝ) - 1) ∧
      δ * (2 * (r : ℝ) / (2 * v + (r : ℝ))) ≤ ((u : ℝ) * (R - 1) + q) / (v + (r : ℝ) - 1) := by
  intro δ q
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have hR_pos : 0 < R := by linarith
  have hθ1 : θ ≤ 1 := kk_caseB_th_le_one (by omega) hu hR1 hθ0 hprod
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  set p : ℝ := v - (u : ℝ)
  have hp0 : 0 ≤ p := sub_nonneg.mpr huv
  have hp_tel : ∏ j ∈ Finset.range (r - 1), (1 + p / ((u : ℝ) + (j : ℝ))) =
      ((u : ℝ) + (r : ℝ) - 1) / ((u : ℝ) * R) := by
    have hmul : (∏ j ∈ Finset.range (r - 1), (1 + p / ((u : ℝ) + (j : ℝ)))) * R =
        ((u : ℝ) + (r : ℝ) - 1) / (u : ℝ) := by
      rw [hR, ← Finset.prod_mul_distrib]
      have hrew : ∀ j ∈ Finset.range (r - 1),
          (1 + p / ((u : ℝ) + (j : ℝ))) * (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ))) =
            ((u : ℝ) + 1 + (j : ℝ)) / ((u : ℝ) + (j : ℝ)) := fun j _ => by
        have h1 : (u : ℝ) + (j : ℝ) ≠ 0 := by positivity
        have h2 : v + (j : ℝ) ≠ 0 := by positivity
        dsimp [p]; field_simp; ring
      rw [Finset.prod_congr rfl hrew, prod_shift_div_tel (r - 1) hu_pos, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      ring_nf
    rw [eq_div_iff (by positivity)]
    rw [mul_comm (u : ℝ) R, ← mul_assoc, hmul, div_mul_cancel₀ _ hu_pos.ne']
  have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp_prod : ∏ j ∈ Finset.range r, (1 + p / ((u : ℝ) + (j : ℝ))) =
      ((u : ℝ) + (r : ℝ) - q) / ((u : ℝ) * R) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, Finset.prod_range_succ]
    rw [show (r - 1 : ℕ) = r - 1 from rfl, hp_tel, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have h1 : (u : ℝ) + ((r : ℝ) - 1) ≠ 0 := by linarith
    dsimp [p, q]; field_simp; ring
  have hθ_prod_ge : ∏ j ∈ Finset.range r, (1 + p / ((u : ℝ) + (j : ℝ))) ≤
      ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) := by
    rw [hp_prod, hprod]
    have h1 : 1 + (r : ℝ) / ((u : ℝ) * R) = ((u : ℝ) * R + (r : ℝ)) / ((u : ℝ) * R) := by
      field_simp
    rw [h1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hR1, hq0]
  have hδ0 : 0 ≤ δ := by
    by_contra hlt
    push Not at hlt
    have hθ_lt : θ < p := by dsimp [δ, p] at hlt ⊢; linarith
    have hlt_prod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) <
        ∏ j ∈ Finset.range r, (1 + p / ((u : ℝ) + (j : ℝ))) := by
      apply prod_range_lt_prod_range (by omega : 1 ≤ r)
      · intro j _; positivity
      · intro j _; linarith [div_lt_div_of_pos_right hθ_lt (by positivity : 0 < (u : ℝ) + (j : ℝ))]
    linarith
  have hδq : δ ≤ q := by dsimp [δ, p, q]; linarith
  have hδ_prod : ∏ j ∈ Finset.range r, (1 + δ / (v + (j : ℝ))) =
      1 + ((u : ℝ) * (R - 1) + q) / (v + (r : ℝ) - 1) := by
    have hratio : ∏ j ∈ Finset.range r, (1 + δ / (v + (j : ℝ))) =
        (∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ)))) /
          ∏ j ∈ Finset.range r, (1 + p / ((u : ℝ) + (j : ℝ))) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j _
      have h1 : (u : ℝ) + (j : ℝ) ≠ 0 := by positivity
      have h2 : v + (j : ℝ) ≠ 0 := by positivity
      dsimp [δ, p]; field_simp; ring
    rw [hratio, hprod, hp_prod]
    have h1 : 1 + (r : ℝ) / ((u : ℝ) * R) = ((u : ℝ) * R + (r : ℝ)) / ((u : ℝ) * R) := by field_simp
    have h2 : (u : ℝ) + (r : ℝ) - q ≠ 0 := by dsimp [q]; linarith
    have h3 : (u : ℝ) + (r : ℝ) - q = v + (r : ℝ) - 1 := by dsimp [q]; ring
    rw [h1, div_div_div_cancel_right₀ (by positivity : (u : ℝ) * R ≠ 0), h3]
    have h3' : v + (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hsum_δ := prod_one_add_ge_one_add_sum r (fun j => δ / (v + (j : ℝ))) (fun j _ => by positivity)
  have hfact : ∑ j ∈ Finset.range r, δ / (v + (j : ℝ)) = δ * ∑ j ∈ Finset.range r, (1 / (v + (j : ℝ))) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have hδ_sum_R : δ * ∑ j ∈ Finset.range r, (1 / (v + (j : ℝ))) ≤ ((u : ℝ) * (R - 1) + q) / (v + (r : ℝ) - 1) := by
    linarith [hsum_δ, hδ_prod]
  have hlog_le_sum : Real.log ((v + (r : ℝ)) / v) ≤ ∑ j ∈ Finset.range r, (1 / (v + (j : ℝ))) := by
    have hlogp : Real.log ((v + (r : ℝ)) / v) = ∑ j ∈ Finset.range r, Real.log (1 + 1 / (v + (j : ℝ))) := by
      rw [← prod_shift_div_tel r hv_pos, Real.log_prod (fun j _ => by positivity)]
      apply Finset.sum_congr rfl
      intro j _
      have hne : v + (j : ℝ) ≠ 0 := by positivity
      congr 1; field_simp; ring
    rw [hlogp]
    apply Finset.sum_le_sum
    intro j _
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (v + (j : ℝ)))
    linarith
  have hhm_le_sum : 2 * (r : ℝ) / (2 * v + (r : ℝ)) ≤ ∑ j ∈ Finset.range r, (1 / (v + (j : ℝ))) := by
    have hhm := sum_inv_ge_am_hm r (by omega) hv_pos
    have hden : v + ((r : ℝ) - 1) / 2 ≤ (2 * v + (r : ℝ)) / 2 := by linarith
    have hden_pos : 0 < v + ((r : ℝ) - 1) / 2 := by linarith
    have h1 : (r : ℝ) / ((2 * v + (r : ℝ)) / 2) ≤ (r : ℝ) / (v + ((r : ℝ) - 1) / 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden
    have h2 : (r : ℝ) / ((2 * v + (r : ℝ)) / 2) = 2 * (r : ℝ) / (2 * v + (r : ℝ)) := by
      have : 2 * v + (r : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  refine ⟨hδ0, hδq, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hlog_le_sum hδ0) hδ_sum_R
  · exact le_trans (mul_le_mul_of_nonneg_left hhm_le_sum hδ0) hδ_sum_R

private lemma log_dyadic_lb (k : ℕ) {a b : ℝ} (ha : 0 < a) (hk : (2 : ℝ) ^ k * a ≤ b) :
    (k : ℝ) * (69 / 100) + 2 * (b - (2 : ℝ) ^ k * a) / (b + (2 : ℝ) ^ k * a) ≤ Real.log (b / a) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set z : ℝ := b / ((2 : ℝ) ^ k * a) - 1
  have hz : 0 ≤ z := by
    dsimp [z]; rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have h1pz : 1 + z = b / ((2 : ℝ) ^ k * a) := by dsimp [z]; ring
  have hsplit : b / a = (2 : ℝ) ^ k * (1 + z) := by
    rw [h1pz]; field_simp
  rw [hsplit, Real.log_mul hpow_pos.ne' (by linarith), Real.log_pow]
  have hlog2 : (k : ℝ) * (69 / 100) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_2_ge (Nat.cast_nonneg k)
  have hlogz := log_one_add_ge hz
  have hrew : 2 * z / (2 + z) = 2 * (b - (2 : ℝ) ^ k * a) / (b + (2 : ℝ) ^ k * a) := by
    have hne1 : 2 + z ≠ 0 := by linarith
    have hne2 : b + (2 : ℝ) ^ k * a ≠ 0 := by linarith [mul_pos hpow_pos ha]
    dsimp [z]
    rw [div_eq_div_iff (by linarith) hne2]
    field_simp [hpow_pos.ne', ha.ne']
    ring
  linarith

private lemma kk_caseB_exact_id {r u : ℕ} (hr : 10 ≤ r) (hu : 2 ≤ u) {v θ R : ℝ}
    (hv_pos : 0 < v) :
    let δ := θ - (v - (u : ℝ))
    ((2 - ((v - (u : ℝ)) + δ)) * (u : ℝ) - ((v - (u : ℝ)) + δ) ^ 2) * R +
      (v + 2) + (r : ℝ) * δ - ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) ≤
    ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  intro δ
  have hK : kkK r = 2 := kkK_eq_two_of_ge10 hr
  have hKp : kkK (r - 1) ≤ 2 := kkK_le_two (r - 1)
  have hθ_eq : (u : ℝ) + θ = v + δ := by dsimp [δ]; ring
  have hθ_eq2 : θ = (v - (u : ℝ)) + δ := by dsimp [δ]; ring
  have h_sub : ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 ≤
      ((r : ℝ) - 1) * (v + 2) * (((u : ℝ) + θ) / v) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add_right hKp v) (by
      have : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith)
  have h_alg : (r : ℝ) * ((u : ℝ) + θ + 2) - ((r : ℝ) - 1) * (v + 2) * (((u : ℝ) + θ) / v) ^ 2 =
      (v + 2) + (r : ℝ) * δ - ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) := by
    rw [hθ_eq]
    have hvne : v ≠ 0 := hv_pos.ne'
    field_simp; ring
  rw [hK]
  rw [← hθ_eq2]
  linarith

private lemma cubic_concave_ge_min {A0 A1 A2 A3 d_lo d_hi d : ℝ}
    (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hlo_nn : 0 ≤ d_lo) (hd_lo : d_lo ≤ d) (hd_hi : d ≤ d_hi)
    (hf_lo : 0 ≤ A0 + A1 * d_lo - A2 * d_lo ^ 2 - A3 * d_lo ^ 3)
    (hf_hi : 0 ≤ A0 + A1 * d_hi - A2 * d_hi ^ 2 - A3 * d_hi ^ 3) :
    0 ≤ A0 + A1 * d - A2 * d ^ 2 - A3 * d ^ 3 := by
  rcases eq_or_lt_of_le (le_trans hd_lo hd_hi) with h_eq | h_lt
  · have : d = d_lo := by linarith
    subst this; exact hf_lo
  · set Δ := d_hi - d_lo
    set α := d - d_lo
    set β := d_hi - d
    have hΔ : 0 < Δ := sub_pos.mpr h_lt
    have hα : 0 ≤ α := sub_nonneg.mpr hd_lo
    have hβ : 0 ≤ β := sub_nonneg.mpr hd_hi
    have hd_nn : 0 ≤ d := le_trans hlo_nn hd_lo
    have hhi_nn : 0 ≤ d_hi := le_trans hd_nn hd_hi
    have h_id : Δ * (A0 + A1 * d - A2 * d ^ 2 - A3 * d ^ 3) =
        β * (A0 + A1 * d_lo - A2 * d_lo ^ 2 - A3 * d_lo ^ 3) +
        α * (A0 + A1 * d_hi - A2 * d_hi ^ 2 - A3 * d_hi ^ 3) +
        α * β * Δ * (A2 + A3 * (d_lo + d_hi + d)) := by
      dsimp [Δ, α, β]; ring
    have hpos : 0 ≤ β * (A0 + A1 * d_lo - A2 * d_lo ^ 2 - A3 * d_lo ^ 3) +
        α * (A0 + A1 * d_hi - A2 * d_hi ^ 2 - A3 * d_hi ^ 3) +
        α * β * Δ * (A2 + A3 * (d_lo + d_hi + d)) := by
      have t1 : 0 ≤ β * (A0 + A1 * d_lo - A2 * d_lo ^ 2 - A3 * d_lo ^ 3) := mul_nonneg hβ hf_lo
      have t2 : 0 ≤ α * (A0 + A1 * d_hi - A2 * d_hi ^ 2 - A3 * d_hi ^ 3) := mul_nonneg hα hf_hi
      have t3 : 0 ≤ α * β * Δ * (A2 + A3 * (d_lo + d_hi + d)) := by positivity
      linarith
    rw [← h_id] at hpos
    exact nonneg_of_mul_nonneg_right hpos hΔ

private lemma cb_r10_from_H {r u : ℕ} (hr10 : 10 ≤ r) (hu2 : 2 ≤ u) {v θ R H : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH_pos : 0 < H) (hH_lb : (r : ℝ) ≤ (v + (r : ℝ) - 1) * H)
    (hδ_H : (θ - (v - (u : ℝ))) * H ≤ ((u : ℝ) * (R - 1) + ((u : ℝ) + 1 - v)) / (v + (r : ℝ) - 1))
    (hR1 : 1 ≤ R)
    (h_dlo : ∀ δ : ℝ, 0 ≤ δ → δ ≤ ((u : ℝ) + 1 - v) / ((v + (r : ℝ) - 1) * H) →
      0 ≤ ((2 - ((v - (u : ℝ)) + δ)) * (u : ℝ) - ((v - (u : ℝ)) + δ) ^ 2) * 1 +
        (v + 2) + (r : ℝ) * δ - ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2))
    (h_dhi : 0 ≤
      let d := (r : ℝ) * ((u : ℝ) + 1 - v) / ((v + (r : ℝ) - 1) * H)
      ((2 - ((v - (u : ℝ)) + d)) * (u : ℝ) - ((v - (u : ℝ)) + d) ^ 2) *
          (1 + ((v + (r : ℝ) - 1) * d * H - ((u : ℝ) + 1 - v)) / (u : ℝ)) +
        (v + 2) + (r : ℝ) * d - ((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2))
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hu2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have hv_pos : 0 < v := by linarith
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have ⟨hδ0, hδq, _, _⟩ := kk_caseB_delta_ub (by omega) (by omega) huv hvu1 hθ0 hprod hR
  set p : ℝ := v - (u : ℝ)
  set q : ℝ := (u : ℝ) + 1 - v
  set δ : ℝ := θ - p
  have hp0 : 0 ≤ p := sub_nonneg.mpr huv
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hcR_nn : 0 ≤ (2 - (p + δ)) * (u : ℝ) - (p + δ) ^ 2 := by
    have hθ_eq : p + δ = θ := by dsimp [δ, p]; ring
    rw [hθ_eq]; have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    nlinarith [sq_nonneg (1 - θ)]
  refine le_trans ?_ (kk_caseB_exact_id hr10 hu2 hv_pos)
  set d_lo : ℝ := q / ((v + (r : ℝ) - 1) * H)
  rcases le_or_gt δ d_lo with hle | hgt
  · have h1 := h_dlo δ hδ0 hle
    have h2 : ((2 - (p + δ)) * (u : ℝ) - (p + δ) ^ 2) * 1 ≤
        ((2 - (p + δ)) * (u : ℝ) - (p + δ) ^ 2) * R := mul_le_mul_of_nonneg_left hR1 hcR_nn
    dsimp [p, δ] at *; linarith
  · have hR_fd : 1 + ((v + (r : ℝ) - 1) * δ * H - q) / (u : ℝ) ≤ R := by
      have h1 : δ * H * (v + (r : ℝ) - 1) ≤ (u : ℝ) * (R - 1) + q := by
        have := mul_le_mul_of_nonneg_right hδ_H hvr1_pos.le
        rwa [div_mul_cancel₀ _ hvr1_pos.ne'] at this
      have h2 : (v + (r : ℝ) - 1) * δ * H - q ≤ (u : ℝ) * (R - 1) := by linarith
      have h3 : ((v + (r : ℝ) - 1) * δ * H - q) / (u : ℝ) ≤ R - 1 := by
        rw [div_le_iff₀ hu_pos]; linarith
      linarith
    have hR_ub := kk_caseB_R_ub (by omega : 1 ≤ r) (by omega : 1 ≤ u) huv hvu1 hR
    have huR : (u : ℝ) * (R - 1) + q ≤ (r : ℝ) * q := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hR_ub 1) hu_pos.le
      have hrw : (u : ℝ) * (1 + ((r : ℝ) - 1) * q / (u : ℝ) - 1) = ((r : ℝ) - 1) * q := by
        field_simp [hu_pos.ne']; ring
      linarith
    set d_hi : ℝ := (r : ℝ) * q / ((v + (r : ℝ) - 1) * H)
    have hδ_hi : δ ≤ d_hi := by
      dsimp [d_hi]; rw [le_div_iff₀ (by positivity)]
      have h1 : δ * H * (v + (r : ℝ) - 1) ≤ (u : ℝ) * (R - 1) + q := by
        have := mul_le_mul_of_nonneg_right hδ_H hvr1_pos.le
        rwa [div_mul_cancel₀ _ hvr1_pos.ne'] at this
      linarith
    have hdlo_eq : 1 + ((v + (r : ℝ) - 1) * d_lo * H - q) / (u : ℝ) = 1 := by
      dsimp [d_lo]; field_simp [hvr1_pos.ne', hH_pos.ne']; ring
    have hf_lo : 0 ≤ ((2 - (p + d_lo)) * (u : ℝ) - (p + d_lo) ^ 2) *
          (1 + ((v + (r : ℝ) - 1) * d_lo * H - q) / (u : ℝ)) +
        (v + 2) + (r : ℝ) * d_lo - ((r : ℝ) - 1) * (v + 2) * (2 * d_lo / v + (d_lo / v) ^ 2) := by
      rw [hdlo_eq]; exact h_dlo d_lo (by dsimp [d_lo]; positivity) le_rfl
    have hmul_R : ((2 - (p + δ)) * (u : ℝ) - (p + δ) ^ 2) * (1 + ((v + (r : ℝ) - 1) * δ * H - q) / (u : ℝ)) ≤
        ((2 - (p + δ)) * (u : ℝ) - (p + δ) ^ 2) * R := mul_le_mul_of_nonneg_left hR_fd hcR_nn
    suffices hconc : 0 ≤ ((2 - (p + δ)) * (u : ℝ) - (p + δ) ^ 2) *
          (1 + ((v + (r : ℝ) - 1) * δ * H - q) / (u : ℝ)) +
        (v + 2) + (r : ℝ) * δ - ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) by
      dsimp [p, δ] at *; linarith
    let a1 : ℝ := (v + (r : ℝ) - 1) * H / (u : ℝ)
    let a0 : ℝ := 1 - q / (u : ℝ)
    let c0 : ℝ := (2 - p) * (u : ℝ) - p ^ 2
    let c1 : ℝ := (u : ℝ) + 2 * p
    let k2 : ℝ := ((r : ℝ) - 1) * (v + 2) / v ^ 2
    let k1 : ℝ := 2 * ((r : ℝ) - 1) * (v + 2) / v
    let A0 : ℝ := c0 * a0 + (v + 2)
    let A1 : ℝ := c0 * a1 - c1 * a0 + (r : ℝ) - k1
    let A2 : ℝ := c1 * a1 + a0 + k2
    let A3 : ℝ := a1
    have hcubic_id : ∀ x : ℝ,
        ((2 - (p + x)) * (u : ℝ) - (p + x) ^ 2) * (1 + ((v + (r : ℝ) - 1) * x * H - q) / (u : ℝ)) +
          (v + 2) + (r : ℝ) * x - ((r : ℝ) - 1) * (v + 2) * (2 * x / v + (x / v) ^ 2) =
        A0 + A1 * x - A2 * x ^ 2 - A3 * x ^ 3 := by
      intro x; dsimp [A0, A1, A2, A3, a1, a0, c0, c1, k2, k1]; ring
    have ha1_pos : 0 ≤ a1 := by dsimp [a1]; positivity
    have ha0_pos : 0 ≤ a0 := by
      dsimp [a0]; rw [sub_nonneg, div_le_one hu_pos]; linarith
    have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
    have hc1_pos : 0 ≤ c1 := by dsimp [c1]; positivity
    have hk2_pos : 0 ≤ k2 := by dsimp [k2]; positivity
    have hA2 : 0 ≤ A2 := by dsimp [A2]; positivity
    have hA3 : 0 ≤ A3 := ha1_pos
    rw [hcubic_id]
    apply cubic_concave_ge_min hA2 hA3 (by dsimp [d_lo]; positivity) hgt.le hδ_hi
    · rw [← hcubic_id]; exact hf_lo
    · rw [← hcubic_id]; exact h_dhi

private lemma cb_r10_dlo_u2 {r : ℕ} (hr10 : 10 ≤ r) {v q H δ : ℝ}
    (hv2 : 2 ≤ v) (hv3 : v ≤ 3) (hq1 : q ≤ 1) (hH : 138 / 100 ≤ H)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ q / ((v + (r : ℝ) - 1) * H)) :
    0 ≤ (1 : ℝ) + (v + 2) + (r : ℝ) * δ - ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) := by
  have hv_pos : 0 < v := by linarith
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hvr1_11 : (11 : ℝ) ≤ v + (r : ℝ) - 1 := by linarith
  have hH_pos : 0 < H := by linarith
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hδ_15 : δ ≤ 1 / 15 := by
    have h1 : 11 * (138 / 100) ≤ (v + (r : ℝ) - 1) * H := by nlinarith only [hvr1_11, hH]
    have h2 : δ * ((v + (r : ℝ) - 1) * H) ≤ q := (le_div_iff₀ (mul_pos hvr1_pos hH_pos)).mp hδ_le
    nlinarith only [h1, h2, hδ0, hq1]
  have hr1_δ : ((r : ℝ) - 1) * δ ≤ 100 / 138 := by
    have h1 : δ * ((v + (r : ℝ) - 1) * H) ≤ q := (le_div_iff₀ (mul_pos hvr1_pos hH_pos)).mp hδ_le
    have h2 : ((r : ℝ) - 1) * H ≤ (v + (r : ℝ) - 1) * H := mul_le_mul_of_nonneg_right (by linarith) hH_pos.le
    have h3 : δ * (((r : ℝ) - 1) * H) ≤ q := le_trans (mul_le_mul_of_nonneg_left h2 hδ0) h1
    nlinarith only [h3, hH, hq1, hδ0, hr10']
  have h_td : ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) ≤ 4 := by
    have h1 : (v + 2) / v ≤ 2 := by rw [div_le_iff₀ hv_pos]; linarith
    have h2 : δ / v ≤ 1 / 30 := by rw [div_le_iff₀ hv_pos]; linarith
    have hrew : ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) =
        (((r : ℝ) - 1) * δ) * ((v + 2) / v) * (2 + δ / v) := by
      have hvne : v ≠ 0 := hv_pos.ne'; field_simp
    rw [hrew]
    have hnn : 0 ≤ ((r : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ0
    have h1n : 0 ≤ (v + 2) / v := by positivity
    have h2n : 0 ≤ 2 + δ / v := by positivity
    have hp1 : ((r : ℝ) - 1) * δ * ((v + 2) / v) ≤ (100 / 138) * 2 :=
      mul_le_mul hr1_δ h1 h1n (by norm_num)
    have hp2 : ((r : ℝ) - 1) * δ * ((v + 2) / v) * (2 + δ / v) ≤ (100 / 138) * 2 * (2 + 1 / 30) :=
      mul_le_mul hp1 (by linarith) h2n (by norm_num)
    linarith
  have h1rδ : 0 ≤ (r : ℝ) * δ := mul_nonneg (by linarith) hδ0
  linarith

private lemma cb_r10_dlo_u3 {r u : ℕ} (hr10 : 10 ≤ r) (hu3 : 3 ≤ u) {v q H δ : ℝ}
    (huv : (u : ℝ) ≤ v) (hq1 : q ≤ 1) (hH_pos : 0 < H) (hHr : (r : ℝ) ≤ (v + (r : ℝ) - 1) * H)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ q / ((v + (r : ℝ) - 1) * H)) :
    0 ≤ ((u : ℝ) - 1) + (v + 2) + (r : ℝ) * δ - ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) := by
  have hu3' : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
  have hv3 : 3 ≤ v := by linarith
  have hv_pos : 0 < v := by linarith
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hδ_r : (r : ℝ) * δ ≤ q := by
    have h1 : δ * ((v + (r : ℝ) - 1) * H) ≤ q := (le_div_iff₀ (mul_pos hvr1_pos hH_pos)).mp hδ_le
    nlinarith only [h1, hHr, hδ0]
  have hδ_10 : δ ≤ 1 / 10 := by nlinarith only [hδ_r, hr10', hq1, hδ0]
  have h_td : ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) ≤ 4 := by
    have h1 : (v + 2) / v ≤ 5 / 3 := by rw [div_le_iff₀ hv_pos]; linarith
    have h2 : δ / v ≤ 1 / 30 := by rw [div_le_iff₀ hv_pos]; linarith
    have hrew : ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) =
        (((r : ℝ) - 1) * δ) * ((v + 2) / v) * (2 + δ / v) := by
      have hvne : v ≠ 0 := hv_pos.ne'; field_simp
    rw [hrew]
    have hr1_δ : ((r : ℝ) - 1) * δ ≤ 1 := by nlinarith only [hδ_r, hq1, hδ0]
    have hnn : 0 ≤ ((r : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ0
    have h1n : 0 ≤ (v + 2) / v := by positivity
    have h2n : 0 ≤ 2 + δ / v := by positivity
    have hp1 : ((r : ℝ) - 1) * δ * ((v + 2) / v) ≤ 1 * (5 / 3) :=
      mul_le_mul hr1_δ h1 h1n (by norm_num)
    have hp2 : ((r : ℝ) - 1) * δ * ((v + 2) / v) * (2 + δ / v) ≤ 1 * (5 / 3) * (2 + 1 / 30) :=
      mul_le_mul hp1 (by linarith) h2n (by norm_num)
    linarith
  have hrδ_nn : 0 ≤ (r : ℝ) * δ := mul_nonneg (by linarith) hδ0
  linarith

private lemma cb_r10_dlo_any {r u : ℕ} (hr10 : 10 ≤ r) (hu2 : 2 ≤ u) {v q H δ : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hq_def : q = (u : ℝ) + 1 - v)
    (hH_pos : 0 < H) (hHr : (r : ℝ) ≤ (v + (r : ℝ) - 1) * H)
    (hH138 : u = 2 → 138 / 100 ≤ H)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ q / ((v + (r : ℝ) - 1) * H)) :
    0 ≤ ((2 - ((v - (u : ℝ)) + δ)) * (u : ℝ) - ((v - (u : ℝ)) + δ) ^ 2) * 1 +
      (v + 2) + (r : ℝ) * δ - ((r : ℝ) - 1) * (v + 2) * (2 * δ / v + (δ / v) ^ 2) := by
  have hu2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hv_pos : 0 < v := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hδq : δ ≤ q := by
    have h1 : δ * ((v + (r : ℝ) - 1) * H) ≤ q := (le_div_iff₀ (mul_pos hvr1_pos hH_pos)).mp hδ_le
    nlinarith only [h1, hHr, hr10', hδ0]
  have hθ0 : 0 ≤ (v - (u : ℝ)) + δ := by linarith
  have hθ1 : (v - (u : ℝ)) + δ ≤ 1 := by linarith
  have hcR_ge : (u : ℝ) - 1 ≤ (2 - ((v - (u : ℝ)) + δ)) * (u : ℝ) - ((v - (u : ℝ)) + δ) ^ 2 := by
    have : 0 ≤ 1 - ((v - (u : ℝ)) + δ) := by linarith
    nlinarith [sq_nonneg (1 - ((v - (u : ℝ)) + δ))]
  rcases eq_or_lt_of_le hu2 with rfl | hu3
  · norm_num at huv hvu1 hcR_ge
    have h1 := cb_r10_dlo_u2 hr10 huv hvu1 hq1 (hH138 rfl) hδ0 hδ_le
    linarith
  · have h1 := cb_r10_dlo_u3 hr10 hu3 huv hq1 hH_pos hHr hδ0 hδ_le
    linarith

private def cb_r10_3v_end_poly : IntPoly4 :=
  let pq := pAdd pV0 pV1
  let r := pAdd (pScale 10 pq) pV2
  let rm1 := pSub r pq
  let pq2 := pMul pq pq
  let pq3 := pMul pq2 pq
  let t1 := pScale 32 (pMul (pMul rm1 rm1) pq2)
  let t2 := pScale 6 (pMul pV1 (pMul rm1 (pMul pq (pAdd (pScale 21 pq) (pScale 10 pV1)))))
  let qpart := pSub (pScale 3 (pMul r r)) (pSub (pScale 17 (pMul r pq)) (pScale 2 pq2))
  let cpart := pAdd (pScale (-20) (pMul r pq2)) (pScale (-2) (pMul pq pq2))
  let t3 := pScale 9 (pMul pV1 (pAdd (pMul qpart pV1) cpart))
  pAdd (pSub t1 t2) t3

private lemma cb_r10_3v_end_cert : cb_r10_3v_end_poly.allNonneg = true := by decide

private lemma cb_r10_3v {r u : ℕ} (hr10 : 10 ≤ r) (hu2 : 2 ≤ u) {v θ R : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (h3v : (r : ℝ) - 1 ≤ 3 * v)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  rcases eq_or_lt_of_le hu2 with rfl | hu3
  · norm_num at hvu1
    have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
    have hv_eq3 : v = 3 := by linarith
    refine cb_r10_le_u_finish hr10 hu2 huv (by norm_num; exact hvu1) hθ0 ?_ hprod hR
    rw [hv_eq3]; norm_num
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hu2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have hu3' : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
  have hv3 : 3 ≤ v := by linarith
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have hθ1 : θ ≤ 1 := kk_caseB_th_le_one (by omega) (by omega) hR1 hθ0 hprod
  have ⟨_, _, _, hδ_hm⟩ := kk_caseB_delta_ub (by omega) (by omega) huv hvu1 hθ0 hprod hR
  set H : ℝ := 2 * (r : ℝ) / (2 * v + (r : ℝ))
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hHr : (r : ℝ) ≤ (v + (r : ℝ) - 1) * H := by
    dsimp [H]; rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [hr10']
  set p : ℝ := v - (u : ℝ)
  set q : ℝ := (u : ℝ) + 1 - v
  have hp0 : 0 ≤ p := sub_nonneg.mpr huv
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hH138 : u = 2 → 138 / 100 ≤ H := fun h => absurd h (by omega)
  refine cb_r10_from_H hr10 hu2 huv hvu1 hθ0 hθ1 hH_pos hHr hδ_hm hR1
    (fun δ hδ0 hδ_le => cb_r10_dlo_any hr10 hu2 huv hvu1 rfl hH_pos hHr hH138 hδ0 hδ_le) ?_ hprod hR
  dsimp only
  set d : ℝ := (r : ℝ) * q / ((v + (r : ℝ) - 1) * H)
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hd_eq : 2 * (v + (r : ℝ) - 1) * d = q * (2 * v + (r : ℝ)) := by
    dsimp [d, H]
    have hvr1 : v + (r : ℝ) - 1 ≠ 0 := hvr1_pos.ne'
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have h2vr : 2 * v + (r : ℝ) ≠ 0 := by positivity
    field_simp [hvr1, hr0, h2vr]
  have hd_nn : 0 ≤ d := by dsimp [d]; exact div_nonneg (mul_nonneg (by positivity) hq0) (mul_pos hvr1_pos hH_pos).le
  have hd_q : d ≤ q := by
    have h2vr : 0 < 2 * (v + (r : ℝ) - 1) := by linarith
    have : 2 * (v + (r : ℝ) - 1) * d ≤ 2 * (v + (r : ℝ) - 1) * q := by
      rw [hd_eq]; nlinarith only [hq0, hr10']
    exact le_of_mul_le_mul_left this h2vr
  have hvr1_d : (v + (r : ℝ) - 1) * d * H - q = ((r : ℝ) - 1) * q := by
    dsimp [d]
    have hvr1 : v + (r : ℝ) - 1 ≠ 0 := by linarith
    have hH0 : H ≠ 0 := hH_pos.ne'
    field_simp
  rw [hvr1_d]
  have hcRu_lb : 1 / 2 + 3 / 2 * (q - d) ≤ (2 - (p + d)) - (p + d) ^ 2 / (u : ℝ) := by
    have hsq : (p + d) ^ 2 / (u : ℝ) ≤ (p + d) ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two hu2'
    have hθ1' : p + d ≤ 1 := by dsimp [p, q]; linarith
    have hqd : (p + d) ^ 2 ≤ p + d := by nlinarith only [show 0 ≤ p + d by positivity, hθ1']
    have : 1 - (p + d) = q - d := by dsimp [p, q]; ring
    linarith
  have h_cR_prod : ((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q ≤
      ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) := by
    have h1 : ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) - ((u : ℝ) - 1 + (v + q) * (q - d)) =
        (q - d) * (p + d) := by dsimp [p, q]; ring
    have h2 : 0 ≤ (q - d) * (p + d) := mul_nonneg (sub_nonneg.mpr hd_q) (add_nonneg hp0 hd_nn)
    have hmul : ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) =
        ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) +
          ((2 - (p + d)) - (p + d) ^ 2 / (u : ℝ)) * (((r : ℝ) - 1) * q) := by
      have hune : (u : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hmul]
    have hr1q_nn : 0 ≤ ((r : ℝ) - 1) * q := mul_nonneg (by linarith) hq0
    have h3 := mul_le_mul_of_nonneg_right hcRu_lb hr1q_nn
    linarith
  have hb1 : 4 * ((r : ℝ) - 1) / v ≤ 12 := by rw [div_le_iff₀ hv_pos]; linarith
  have hb2 : ((r : ℝ) - 1) * (v + 2) / v ^ 2 ≤ 5 := by
    rw [div_le_iff₀ (sq_pos_of_pos hv_pos)]; nlinarith only [h3v, hv3]
  have hb_td : ((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d ≤
      ((r : ℝ) + 10 + 5 * q) * d := by
    have h_eq : ((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d =
        ((r : ℝ) - 2 + 4 * ((r : ℝ) - 1) / v) * d + (((r : ℝ) - 1) * (v + 2) / v ^ 2) * d * d := by
      have hvne : v ≠ 0 := hv_pos.ne'; field_simp; ring
    have h_d2 : (((r : ℝ) - 1) * (v + 2) / v ^ 2) * d * d ≤ 5 * q * d := by
      have h5d : (((r : ℝ) - 1) * (v + 2) / v ^ 2) * d ≤ 5 * d := mul_le_mul_of_nonneg_right hb2 hd_nn
      have h5qd : 5 * d * d ≤ 5 * q * d := by nlinarith only [hd_nn, hd_q]
      nlinarith only [h5d, h5qd, hd_nn]
    have h_lin : ((r : ℝ) - 2 + 4 * ((r : ℝ) - 1) / v) * d ≤ ((r : ℝ) + 10) * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd_nn
    linarith
  suffices hquad : 0 ≤ (2 * v + q) + (v + q) * (q - d) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q -
      ((r : ℝ) + 10 + 5 * q) * d by
    have huvq : (u : ℝ) - 1 + (v + 2) = 2 * v + q := by dsimp [q]; ring
    dsimp [p] at h_cR_prod
    linarith
  suffices hmul : 0 ≤ 4 * (v + (r : ℝ) - 1) *
      ((2 * v + q) + (v + q) * (q - d) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q - ((r : ℝ) + 10 + 5 * q) * d) by
    exact nonneg_of_mul_nonneg_right hmul (by linarith)
  have h_qd : 2 * (v + (r : ℝ) - 1) * (q - d) = q * ((r : ℝ) - 2) := by
    have := hd_eq; linarith
  have hpq1 : p + q = 1 := by dsimp [p, q]; ring
  clear_value d p q
  have h_rew : 4 * (v + (r : ℝ) - 1) *
        ((2 * v + q) + (v + q) * (q - d) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q - ((r : ℝ) + 10 + 5 * q) * d) =
      8 * v ^ 2 + (8 * ((r : ℝ) - 1) - 42 * q - 20 * q ^ 2) * v +
        q * (-20 * (r : ℝ) - 2 + (3 * (r : ℝ) ^ 2 - 17 * (r : ℝ) + 2) * q) := by
    calc 4 * (v + (r : ℝ) - 1) *
          ((2 * v + q) + (v + q) * (q - d) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q - ((r : ℝ) + 10 + 5 * q) * d)
        = 4 * (v + (r : ℝ) - 1) * (2 * v + q) + 2 * (v + q) * (2 * (v + (r : ℝ) - 1) * (q - d)) +
          2 * (v + (r : ℝ) - 1) * ((r : ℝ) - 1) * q + 3 * (2 * (v + (r : ℝ) - 1) * (q - d)) * ((r : ℝ) - 1) * q -
          2 * ((r : ℝ) + 10 + 5 * q) * (2 * (v + (r : ℝ) - 1) * d) := by ring
      _ = 4 * (v + (r : ℝ) - 1) * (2 * v + q) + 2 * (v + q) * (q * ((r : ℝ) - 2)) +
          2 * (v + (r : ℝ) - 1) * ((r : ℝ) - 1) * q + 3 * (q * ((r : ℝ) - 2)) * ((r : ℝ) - 1) * q -
          2 * ((r : ℝ) + 10 + 5 * q) * (q * (2 * v + (r : ℝ))) := by rw [h_qd, hd_eq]
      _ = _ := by ring
  rw [h_rew]
  set v0 : ℝ := ((r : ℝ) - 1) / 3
  have hv0_le : v0 ≤ v := by dsimp [v0]; linarith
  have hv0_eq : v0 = ((r : ℝ) - 1) / 3 := rfl
  have hcoef : 0 ≤ 8 * ((r : ℝ) - 1) - 42 * q - 20 * q ^ 2 := by nlinarith only [hq0, hq1, hr10']
  have hv0_nn : 0 ≤ v0 := by dsimp [v0]; linarith
  clear_value v0
  have hmono : 8 * v0 ^ 2 + (8 * ((r : ℝ) - 1) - 42 * q - 20 * q ^ 2) * v0 +
        q * (-20 * (r : ℝ) - 2 + (3 * (r : ℝ) ^ 2 - 17 * (r : ℝ) + 2) * q) ≤
      8 * v ^ 2 + (8 * ((r : ℝ) - 1) - 42 * q - 20 * q ^ 2) * v +
        q * (-20 * (r : ℝ) - 2 + (3 * (r : ℝ) ^ 2 - 17 * (r : ℝ) + 2) * q) := by
    have hsq : v0 ^ 2 ≤ v ^ 2 := sq_le_sq' (by linarith) hv0_le
    nlinarith only [hsq, hcoef, hv0_le]
  refine le_trans ?_ hmono
  have hev := IntPoly4.eval_nonneg_of_allNonneg hp0 hq0 (by linarith : 0 ≤ (r : ℝ) - 10) le_rfl _ cb_r10_3v_end_cert
  have he_pq : (pAdd pV0 pV1).eval p q ((r : ℝ) - 10) 0 = 1 := by
    simp only [eval_pAdd, eval_pV0, eval_pV1]; exact hpq1
  have he_r : (pAdd (pScale 10 (pAdd pV0 pV1)) pV2).eval p q ((r : ℝ) - 10) 0 = (r : ℝ) := by
    simp only [eval_pAdd, eval_pScale, he_pq, eval_pV2, Int.cast_ofNat]; ring
  have h9 : cb_r10_3v_end_poly.eval p q ((r : ℝ) - 10) 0 =
      9 * (8 * v0 ^ 2 + (8 * ((r : ℝ) - 1) - 42 * q - 20 * q ^ 2) * v0 +
        q * (-20 * (r : ℝ) - 2 + (3 * (r : ℝ) ^ 2 - 17 * (r : ℝ) + 2) * q)) := by
    unfold cb_r10_3v_end_poly; dsimp only
    simp only [eval_pAdd, eval_pSub, eval_pMul, eval_pScale, he_pq, he_r, eval_pV1,
      Int.cast_neg, Int.cast_ofNat]
    rw [hv0_eq]; ring
  rw [h9] at hev
  exact nonneg_of_mul_nonneg_right hev (by norm_num)

/-! ###### `3*v ≤ r - 1` (`16*v ≤ v + r` uniformly + `u ≥ 3` `[4v,16v)` + `u = 2` `[4v,16v)`) -/

private lemma cb_constH_A_nn_483 {u : ℕ} (hu2 : 2 ≤ u) {v q H A_val : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hq_def : q = (u : ℝ) + 1 - v)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h483 : 483 / 100 ≤ H)
    (hA_def : A_val = v * H * (1 / 2 + 3 / 2 * (q - q / H)) - (v + 4 + 2 * (q / H))) :
    0 ≤ A_val := by
  have hH_pos : 0 < H := by linarith only [h483]
  have hA_rew : H * (1 / 2 + 3 / 2 * (q - q / H)) = H / 2 + 3 / 2 * q * (H - 1) := by field_simp [hH_pos.ne']
  have h2 : q / H ≤ q / (483 / 100) := div_le_div_of_nonneg_left hq0 (by norm_num) h483
  rw [hA_def, mul_assoc v H, hA_rew]
  rcases eq_or_lt_of_le hu2 with rfl | hu3
  · have hv3' : v = 3 - q := by rw [hq_def]; norm_num
    rw [hv3']
    have h_diff_nn : 0 ≤ (H / 2 + 3 / 2 * q * (H - 1) - 1) - ((483 / 100 : ℝ) / 2 + 3 / 2 * q * ((483 / 100) - 1) - 1) := by
      have h_id : (H / 2 + 3 / 2 * q * (H - 1) - 1) - ((483 / 100 : ℝ) / 2 + 3 / 2 * q * ((483 / 100) - 1) - 1) =
          (H - 483 / 100) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr h483) (by linarith only [hq0])
    have h_mon := mul_le_mul_of_nonneg_left h_diff_nn (show 0 ≤ 3 - q by linarith only [hq1])
    have h_id1 : (3 - q) * (H / 2 + 3 / 2 * q * (H - 1)) - ((3 - q) + 4 + 2 * (q / H)) =
        (3 - q) * (H / 2 + 3 / 2 * q * (H - 1) - 1) - (4 + 2 * (q / H)) := by ring
    have h_sq_u2 : 0 ≤ (3 - q) * ((483 / 100 : ℝ) / 2 + 3 / 2 * q * ((483 / 100) - 1) - 1) - (4 + 2 * (q / (483 / 100))) := by
      have hq_id : (3 - q) * ((483 / 100 : ℝ) / 2 + 3 / 2 * q * ((483 / 100) - 1) - 1) - (4 + 2 * (q / (483 / 100))) =
          (49 / 200 : ℝ) * (1 - q) ^ 2 + (767773 / 48300 : ℝ) * (1 - q) * q + (119614 / 12075 : ℝ) * q ^ 2 := by ring
      rw [hq_id]
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) h1q) hq0)) (mul_nonneg (by norm_num) (sq_nonneg _))
    have h_mon2 : (3 - q) * ((483 / 100 : ℝ) / 2 + 3 / 2 * q * ((483 / 100) - 1) - 1) ≤
        (3 - q) * (H / 2 + 3 / 2 * q * (H - 1) - 1) := by linarith only [h_mon]
    linarith only [h_mon2, h_id1, h_sq_u2, h2]
  · have hv3' : 3 ≤ v := by
      have h3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
      linarith only [h3, huv]
    have h_diff_nn : 0 ≤ (H / 2 + 3 / 2 * q * (H - 1) - 1) - ((483 / 100 : ℝ) / 2 + 3 / 2 * q * ((483 / 100) - 1) - 1) := by
      have h_id : (H / 2 + 3 / 2 * q * (H - 1) - 1) - ((483 / 100 : ℝ) / 2 + 3 / 2 * q * ((483 / 100) - 1) - 1) =
          (H - 483 / 100) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr h483) (by linarith only [hq0])
    have hBc : (483 / 100 : ℝ) / 2 - 1 ≤ H / 2 + 3 / 2 * q * (H - 1) - 1 := by
      have hq_nn : 0 ≤ 3 / 2 * q * ((483 / 100 : ℝ) - 1) := mul_nonneg (mul_nonneg (by norm_num) hq0) (by norm_num)
      linarith only [hq_nn, h_diff_nn]
    have hv_split : (v - 3) * ((483 / 100 : ℝ) / 2 - 1) +
        3 * ((483 / 100 : ℝ) / 2 + 3 / 2 * q * (483 / 100 - 1) - 1) ≤
        v * (H / 2 + 3 / 2 * q * (H - 1)) - v := by
      have h1 := mul_le_mul_of_nonneg_left hBc (sub_nonneg.mpr hv3')
      have h_id : (v - 3) * (H / 2 + 3 / 2 * q * (H - 1) - 1) + 3 * (H / 2 + 3 / 2 * q * (H - 1) - 1) =
          v * (H / 2 + 3 / 2 * q * (H - 1)) - v := by ring
      linarith only [h1, h_diff_nn, h_id]
    have h_v3 : 0 ≤ (v - 3) * ((483 / 100 : ℝ) / 2 - 1) := mul_nonneg (sub_nonneg.mpr hv3') (by norm_num)
    have h_q : 0 ≤ 3 * ((483 / 100 : ℝ) / 2 + 3 / 2 * q * (483 / 100 - 1) - 1) - (4 + 2 * (q / (483 / 100))) := by
      have hq_id : 3 * ((483 / 100 : ℝ) / 2 + 3 / 2 * q * (483 / 100 - 1) - 1) - (4 + 2 * (q / (483 / 100))) =
          (1624901 / 96600 : ℝ) * q + (49 / 200 : ℝ) := by ring
      rw [hq_id]; linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1624901 / 96600) hq0]
    linarith only [h_v3, h_q, h2, hv_split]

private lemma cb_constH_step_aux {r u : ℕ} (hr10 : 10 ≤ r) (hu2 : 2 ≤ u) {v q H A_val M_bd : ℝ}
    (huv : (u : ℝ) ≤ v) (hq_def : q = (u : ℝ) + 1 - v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hv_pos : 0 < v) (hH_pos : 0 < H) (hA : A_val < 0)
    (hA_def : A_val = v * H * (1 / 2 + 3 / 2 * (q - q / H)) - (v + 4 + 2 * (q / H)))
    (hrm1 : (r : ℝ) - 1 ≤ M_bd * v)
    (hM_bd : (M_bd = 32 ∧ 276 / 100 ≤ H) ∨ (M_bd = 64 ∧ 345 / 100 ≤ H) ∨ (M_bd = 128 ∧ 414 / 100 ≤ H)) :
    0 ≤ v * ((2 * v - 1) + q + 3 * (q - q / H)) + v * (q / H) + ((r : ℝ) - 1) * (q / H) * A_val := by
  have hqh : 0 ≤ q / H := div_nonneg hq0 hH_pos.le
  have hM_mul : (M_bd * v) * (q / H) * A_val ≤ ((r : ℝ) - 1) * (q / H) * A_val := by
    have h1 : (M_bd * v) * A_val ≤ ((r : ℝ) - 1) * A_val := mul_le_mul_of_nonpos_right hrm1 hA.le
    have h2 := mul_le_mul_of_nonneg_right h1 hqh
    linarith only [h2]
  suffices h_div_v : 0 ≤ (2 * v - 1) + q + 3 * (q - q / H) + (q / H) + M_bd * (q / H) * A_val by
    have hv_mul := mul_le_mul_of_nonneg_left h_div_v hv_pos.le
    have h_id : v * ((2 * v - 1 + q + 3 * (q - q / H)) + q / H + M_bd * (q / H) * A_val) =
        v * ((2 * v - 1) + q + 3 * (q - q / H)) + v * (q / H) + (M_bd * v) * (q / H) * A_val := by ring
    linarith only [hv_mul, h_id, hM_mul]
  have hA_rew : H * (1 / 2 + 3 / 2 * (q - q / H)) = H / 2 + 3 / 2 * q * (H - 1) := by field_simp [hH_pos.ne']
  rcases hM_bd with ⟨rfl, hH'⟩ | ⟨rfl, hH'⟩ | ⟨rfl, hH'⟩
  · have hqH_le : q / H ≤ q / (276 / 100 : ℝ) := div_le_div_of_nonneg_left hq0 (by norm_num) hH'
    have hA_diff_nn : 0 ≤ (H / 2 + 3 / 2 * q * (H - 1)) - ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) := by
      have h_id : (H / 2 + 3 / 2 * q * (H - 1)) - ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) = (H - (276 / 100 : ℝ)) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr hH') (by linarith only [hq0])
    have hA_ge : v * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (276 / 100 : ℝ))) ≤ A_val := by
      rw [hA_def, mul_assoc v H, hA_rew]
      have h_v := mul_le_mul_of_nonneg_left hA_diff_nn hv_pos.le
      linarith only [h_v, hqH_le]
    have hAqH : (q / (276 / 100 : ℝ)) * (v * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (276 / 100 : ℝ)))) ≤ (q / H) * A_val := by
      have h1 := mul_le_mul_of_nonneg_left hA_ge hqh
      have h_neg : v * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (276 / 100 : ℝ))) ≤ 0 := by linarith only [hA_ge, hA]
      have h2 := mul_le_mul_of_nonpos_right hqH_le h_neg
      linarith only [h1, h2]
    rcases eq_or_lt_of_le hu2 with rfl | hu3
    · have hv3' : v = 3 - q := by rw [hq_def]; norm_num
      rw [hv3'] at hAqH ⊢
      have h_cub : 0 ≤ (2 * (3 - q) - 1) + q + 3 * (q - q / (276 / 100 : ℝ)) + (q / (276 / 100 : ℝ)) +
          32 * ((q / (276 / 100 : ℝ)) * ((3 - q) * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - ((3 - q) + 4 + 2 * (q / (276 / 100 : ℝ))))) := by
        have h_id : (2 * (3 - q) - 1) + q + 3 * (q - q / (276 / 100 : ℝ)) + (q / (276 / 100 : ℝ)) +
            32 * ((q / (276 / 100 : ℝ)) * ((3 - q) * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - ((3 - q) + 4 + 2 * (q / (276 / 100 : ℝ))))) =
            (1 - q) * (5 * ((1 - q) + (-233 / 138 : ℝ) * q) ^ 2 + (101549 / 6348 : ℝ) * q ^ 2) + (102485 / 4761 : ℝ) * (q * q ^ 2) := by ring
        rw [h_id]
        have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
        have hs1 : 0 ≤ 5 * ((1 - q) + (-233 / 138 : ℝ) * q) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have hs2 : 0 ≤ (101549 / 6348 : ℝ) * q ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have hs3 : 0 ≤ (102485 / 4761 : ℝ) * (q * q ^ 2) := mul_nonneg (by norm_num) (mul_nonneg hq0 (sq_nonneg _))
        exact add_nonneg (mul_nonneg h1q (add_nonneg hs1 hs2)) hs3
      have h_m1 : 0 ≤ 2 * (q / (276 / 100 : ℝ)) - 2 * (q / H) := by linarith only [hqH_le]
      linarith only [h_cub, h_m1, hAqH]
    · have hv3' : 3 ≤ v := by
        have h3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
        linarith only [h3, huv]
      have hv3_nn : 0 ≤ v - 3 := sub_nonneg.mpr hv3'
      have h_vcoef : 0 ≤ (v - 3) * (2 + 32 * (q / (276 / 100 : ℝ)) * ((276 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((276 / 100 : ℝ) - 1))) := by
        have h1 : 0 ≤ ((276 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) := by linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2 * ((276 / 100 : ℝ) - 1)) hq0]
        have h2 : 0 ≤ 2 + 32 * (q / (276 / 100 : ℝ)) * ((276 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) := by
          have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (div_nonneg hq0 (by norm_num : (0 : ℝ) ≤ 276 / 100))) h1
          linarith only [this]
        exact mul_nonneg hv3_nn h2
      have h_qpart : 0 ≤ (5 + q + 3 * (q - q / (276 / 100 : ℝ)) + q / (276 / 100 : ℝ)) +
          32 * ((q / (276 / 100 : ℝ)) * (3 * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (276 / 100 : ℝ))))) := by
        have h_id : (5 + q + 3 * (q - q / (276 / 100 : ℝ)) + q / (276 / 100 : ℝ)) +
            32 * ((q / (276 / 100 : ℝ)) * (3 * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (276 / 100 : ℝ))))) =
            (397184 / 4761 : ℝ) * (q - (71139 / 397184 : ℝ)) ^ 2 + (922959 / 397184 : ℝ) := by ring
        rw [h_id]; linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ (397184 / 4761 : ℝ)) (sq_nonneg (q - (71139 / 397184 : ℝ)))]
      have h_sum_id : (2 * v - 1) + q + 3 * (q - q / H) + (q / H) +
          32 * ((q / (276 / 100 : ℝ)) * (v * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (276 / 100 : ℝ))))) =
          (v - 3) * (2 + 32 * (q / (276 / 100 : ℝ)) * ((276 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((276 / 100 : ℝ) - 1))) +
          ((5 + q + 3 * (q - q / (276 / 100 : ℝ)) + q / (276 / 100 : ℝ)) +
          32 * ((q / (276 / 100 : ℝ)) * (3 * ((276 / 100 : ℝ) / 2 + 3 / 2 * q * ((276 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (276 / 100 : ℝ)))))) +
          2 * (q / (276 / 100 : ℝ) - q / H) := by ring
      linarith only [h_vcoef, h_qpart, h_sum_id, hqH_le, hAqH]
  · have hqH_le : q / H ≤ q / (345 / 100 : ℝ) := div_le_div_of_nonneg_left hq0 (by norm_num) hH'
    have hA_diff_nn : 0 ≤ (H / 2 + 3 / 2 * q * (H - 1)) - ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) := by
      have h_id : (H / 2 + 3 / 2 * q * (H - 1)) - ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) = (H - (345 / 100 : ℝ)) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr hH') (by linarith only [hq0])
    have hA_ge : v * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (345 / 100 : ℝ))) ≤ A_val := by
      rw [hA_def, mul_assoc v H, hA_rew]
      have h_v := mul_le_mul_of_nonneg_left hA_diff_nn hv_pos.le
      linarith only [h_v, hqH_le]
    have hAqH : (q / (345 / 100 : ℝ)) * (v * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (345 / 100 : ℝ)))) ≤ (q / H) * A_val := by
      have h1 := mul_le_mul_of_nonneg_left hA_ge hqh
      have h_neg : v * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (345 / 100 : ℝ))) ≤ 0 := by linarith only [hA_ge, hA]
      have h2 := mul_le_mul_of_nonpos_right hqH_le h_neg
      linarith only [h1, h2]
    rcases eq_or_lt_of_le hu2 with rfl | hu3
    · have hv3' : v = 3 - q := by rw [hq_def]; norm_num
      rw [hv3'] at hAqH ⊢
      have h_cub : 0 ≤ (2 * (3 - q) - 1) + q + 3 * (q - q / (345 / 100 : ℝ)) + (q / (345 / 100 : ℝ)) +
          64 * ((q / (345 / 100 : ℝ)) * ((3 - q) * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - ((3 - q) + 4 + 2 * (q / (345 / 100 : ℝ))))) := by
        have h_id : (2 * (3 - q) - 1) + q + 3 * (q - q / (345 / 100 : ℝ)) + (q / (345 / 100 : ℝ)) +
            64 * ((q / (345 / 100 : ℝ)) * ((3 - q) * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - ((3 - q) + 4 + 2 * (q / (345 / 100 : ℝ))))) =
            (1 - q) * (5 * ((1 - q) + (-401 / 230 : ℝ) * q) ^ 2 + (10974131 / 95220 : ℝ) * q ^ 2) + (403303 / 4761 : ℝ) * (q * q ^ 2) := by ring
        rw [h_id]
        have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
        have hs1 : 0 ≤ 5 * ((1 - q) + (-401 / 230 : ℝ) * q) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have hs2 : 0 ≤ (10974131 / 95220 : ℝ) * q ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have hs3 : 0 ≤ (403303 / 4761 : ℝ) * (q * q ^ 2) := mul_nonneg (by norm_num) (mul_nonneg hq0 (sq_nonneg _))
        exact add_nonneg (mul_nonneg h1q (add_nonneg hs1 hs2)) hs3
      have h_m1 : 0 ≤ 2 * (q / (345 / 100 : ℝ)) - 2 * (q / H) := by linarith only [hqH_le]
      linarith only [h_cub, h_m1, hAqH]
    · have hv3' : 3 ≤ v := by
        have h3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
        linarith only [h3, huv]
      have hv3_nn : 0 ≤ v - 3 := sub_nonneg.mpr hv3'
      have h_vcoef : 0 ≤ (v - 3) * (2 + 64 * (q / (345 / 100 : ℝ)) * ((345 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((345 / 100 : ℝ) - 1))) := by
        have h1 : 0 ≤ ((345 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) := by linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2 * ((345 / 100 : ℝ) - 1)) hq0]
        have h2 : 0 ≤ 2 + 64 * (q / (345 / 100 : ℝ)) * ((345 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) := by
          have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (div_nonneg hq0 (by norm_num : (0 : ℝ) ≤ 345 / 100))) h1
          linarith only [this]
        exact mul_nonneg hv3_nn h2
      have h_qpart : 0 ≤ (5 + q + 3 * (q - q / (345 / 100 : ℝ)) + q / (345 / 100 : ℝ)) +
          64 * ((q / (345 / 100 : ℝ)) * (3 * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (345 / 100 : ℝ))))) := by
        have h_id : (5 + q + 3 * (q - q / (345 / 100 : ℝ)) + q / (345 / 100 : ℝ)) +
            64 * ((q / (345 / 100 : ℝ)) * (3 * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (345 / 100 : ℝ))))) =
            (922528 / 4761 : ℝ) * (q - (36225 / 461264 : ℝ)) ^ 2 + (877535 / 230632 : ℝ) := by ring
        rw [h_id]; linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ (922528 / 4761 : ℝ)) (sq_nonneg (q - (36225 / 461264 : ℝ)))]
      have h_sum_id : (2 * v - 1) + q + 3 * (q - q / H) + (q / H) +
          64 * ((q / (345 / 100 : ℝ)) * (v * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (345 / 100 : ℝ))))) =
          (v - 3) * (2 + 64 * (q / (345 / 100 : ℝ)) * ((345 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((345 / 100 : ℝ) - 1))) +
          ((5 + q + 3 * (q - q / (345 / 100 : ℝ)) + q / (345 / 100 : ℝ)) +
          64 * ((q / (345 / 100 : ℝ)) * (3 * ((345 / 100 : ℝ) / 2 + 3 / 2 * q * ((345 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (345 / 100 : ℝ)))))) +
          2 * (q / (345 / 100 : ℝ) - q / H) := by ring
      linarith only [h_vcoef, h_qpart, h_sum_id, hqH_le, hAqH]
  · have hqH_le : q / H ≤ q / (414 / 100 : ℝ) := div_le_div_of_nonneg_left hq0 (by norm_num) hH'
    have hA_diff_nn : 0 ≤ (H / 2 + 3 / 2 * q * (H - 1)) - ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) := by
      have h_id : (H / 2 + 3 / 2 * q * (H - 1)) - ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) = (H - (414 / 100 : ℝ)) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr hH') (by linarith only [hq0])
    have hA_ge : v * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (414 / 100 : ℝ))) ≤ A_val := by
      rw [hA_def, mul_assoc v H, hA_rew]
      have h_v := mul_le_mul_of_nonneg_left hA_diff_nn hv_pos.le
      linarith only [h_v, hqH_le]
    have hAqH : (q / (414 / 100 : ℝ)) * (v * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (414 / 100 : ℝ)))) ≤ (q / H) * A_val := by
      have h1 := mul_le_mul_of_nonneg_left hA_ge hqh
      have h_neg : v * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (414 / 100 : ℝ))) ≤ 0 := by linarith only [hA_ge, hA]
      have h2 := mul_le_mul_of_nonpos_right hqH_le h_neg
      linarith only [h1, h2]
    rcases eq_or_lt_of_le hu2 with rfl | hu3
    · have hv3' : v = 3 - q := by rw [hq_def]; norm_num
      rw [hv3'] at hAqH ⊢
      have h_cub : 0 ≤ (2 * (3 - q) - 1) + q + 3 * (q - q / (414 / 100 : ℝ)) + (q / (414 / 100 : ℝ)) +
          128 * ((q / (414 / 100 : ℝ)) * ((3 - q) * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - ((3 - q) + 4 + 2 * (q / (414 / 100 : ℝ))))) := by
        have h_id : (2 * (3 - q) - 1) + q + 3 * (q - q / (414 / 100 : ℝ)) + (q / (414 / 100 : ℝ)) +
            128 * ((q / (414 / 100 : ℝ)) * ((3 - q) * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - ((3 - q) + 4 + 2 * (q / (414 / 100 : ℝ))))) =
            (1 - q) * (5 * ((1 - q) + (-1637 / 2070 : ℝ) * q) ^ 2 + (101382977 / 285660 : ℝ) * q ^ 2) + (9654731 / 42849 : ℝ) * (q * q ^ 2) := by ring
        rw [h_id]
        have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
        have hs1 : 0 ≤ 5 * ((1 - q) + (-1637 / 2070 : ℝ) * q) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have hs2 : 0 ≤ (101382977 / 285660 : ℝ) * q ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have hs3 : 0 ≤ (9654731 / 42849 : ℝ) * (q * q ^ 2) := mul_nonneg (by norm_num) (mul_nonneg hq0 (sq_nonneg _))
        exact add_nonneg (mul_nonneg h1q (add_nonneg hs1 hs2)) hs3
      have h_m1 : 0 ≤ 2 * (q / (414 / 100 : ℝ)) - 2 * (q / H) := by linarith only [hqH_le]
      linarith only [h_cub, h_m1, hAqH]
    · have hv3' : 3 ≤ v := by
        have h3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
        linarith only [h3, huv]
      have hv3_nn : 0 ≤ v - 3 := sub_nonneg.mpr hv3'
      have h_vcoef : 0 ≤ (v - 3) * (2 + 128 * (q / (414 / 100 : ℝ)) * ((414 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((414 / 100 : ℝ) - 1))) := by
        have h1 : 0 ≤ ((414 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) := by linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2 * ((414 / 100 : ℝ) - 1)) hq0]
        have h2 : 0 ≤ 2 + 128 * (q / (414 / 100 : ℝ)) * ((414 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) := by
          have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) (div_nonneg hq0 (by norm_num : (0 : ℝ) ≤ 414 / 100))) h1
          linarith only [this]
        exact mul_nonneg hv3_nn h2
      have h_qpart : 0 ≤ (5 + q + 3 * (q - q / (414 / 100 : ℝ)) + q / (414 / 100 : ℝ)) +
          128 * ((q / (414 / 100 : ℝ)) * (3 * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (414 / 100 : ℝ))))) := by
        have h_id : (5 + q + 3 * (q - q / (414 / 100 : ℝ)) + q / (414 / 100 : ℝ)) +
            128 * ((q / (414 / 100 : ℝ)) * (3 * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (414 / 100 : ℝ))))) =
            (18079424 / 42849 : ℝ) * (q - (111987 / 4519856 : ℝ)) ^ 2 + (5357139 / 1129964 : ℝ) := by ring
        rw [h_id]; linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ (18079424 / 42849 : ℝ)) (sq_nonneg (q - (111987 / 4519856 : ℝ)))]
      have h_sum_id : (2 * v - 1) + q + 3 * (q - q / H) + (q / H) +
          128 * ((q / (414 / 100 : ℝ)) * (v * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - (v + 4 + 2 * (q / (414 / 100 : ℝ))))) =
          (v - 3) * (2 + 128 * (q / (414 / 100 : ℝ)) * ((414 / 100 : ℝ) / 2 - 1 + 3 / 2 * q * ((414 / 100 : ℝ) - 1))) +
          ((5 + q + 3 * (q - q / (414 / 100 : ℝ)) + q / (414 / 100 : ℝ)) +
          128 * ((q / (414 / 100 : ℝ)) * (3 * ((414 / 100 : ℝ) / 2 + 3 / 2 * q * ((414 / 100 : ℝ) - 1)) - (3 + 4 + 2 * (q / (414 / 100 : ℝ)))))) +
          2 * (q / (414 / 100 : ℝ) - q / H) := by ring
      linarith only [h_vcoef, h_qpart, h_sum_id, hqH_le, hAqH]

private lemma cb_u3_band_step_aux {v q H_eff B_val x_hi : ℝ}
    (hv3 : 3 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hHeff_lb : 168 / 100 ≤ H_eff)
    (hB_def : B_val = v * H_eff * (1 / 2 + 3 / 2 * (q - q / H_eff)) - (v + 4 + (5 / 3) * (q / H_eff)))
    (hx_mem : (x_hi = 5 ∧ 168 / 100 ≤ H_eff) ∨ (x_hi = 7 ∧ 195 / 100 ≤ H_eff) ∨ (x_hi = 15 ∧ 216 / 100 ≤ H_eff)) :
    0 ≤ (2 * v - 1) + q + 3 * (q - q / H_eff) + (q / H_eff) + x_hi * (q / H_eff) * B_val := by
  have hHeff_pos : 0 < H_eff := by linarith only [hHeff_lb]
  have hqH_nn : 0 ≤ q / H_eff := div_nonneg hq0 hHeff_pos.le
  have h1H : q / H_eff ≤ q := by rw [div_le_iff₀ hHeff_pos]; nlinarith only [hq0, hHeff_lb]
  have hqqH : 0 ≤ q - q / H_eff := sub_nonneg.mpr h1H
  have hB_rew : H_eff * (1 / 2 + 3 / 2 * (q - q / H_eff)) = H_eff / 2 + 3 / 2 * q * (H_eff - 1) := by
    field_simp [hHeff_pos.ne']
  rcases hx_mem with ⟨rfl, hH'⟩ | ⟨rfl, hH'⟩ | ⟨rfl, hH'⟩
  · have hqH_le : q / H_eff ≤ q / (168 / 100 : ℝ) := div_le_div_of_nonneg_left hq0 (by norm_num) hH'
    have h_diff_nn : 0 ≤ (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) - ((168 / 100 : ℝ) / 2 + 3 / 2 * q * ((168 / 100 : ℝ) - 1) - 1) := by
      have h_id : (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) - ((168 / 100 : ℝ) / 2 + 3 / 2 * q * ((168 / 100 : ℝ) - 1) - 1) = (H_eff - (168 / 100 : ℝ)) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr hH') (by linarith only [hq0])
    have hBc : (168 / 100 : ℝ) / 2 - 1 ≤ H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1 := by
      have hq_nn : 0 ≤ 3 / 2 * q * ((168 / 100 : ℝ) - 1) := mul_nonneg (mul_nonneg (by norm_num) hq0) (by norm_num)
      linarith only [hq_nn, h_diff_nn]
    have hBcq : (168 / 100 : ℝ) / 2 + 3 / 2 * q * ((168 / 100 : ℝ) - 1) - 1 ≤ H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1 := by linarith only [h_diff_nn]
    set B3 := 3 * ((168 / 100 : ℝ) / 2 + 3 / 2 * q * ((168 / 100 : ℝ) - 1) - 1) - (4 + (5 / 3) * (q / (168 / 100 : ℝ)))
    have hB_ge : (v - 3) * ((168 / 100 : ℝ) / 2 - 1) + B3 ≤ B_val := by
      have h1 := mul_le_mul_of_nonneg_left hBc (sub_nonneg.mpr hv3)
      have h3c : 3 * ((168 / 100 : ℝ) / 2 + 3 / 2 * q * ((168 / 100 : ℝ) - 1) - 1) ≤
          3 * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) := by linarith only [hBcq]
      have h_id : (v - 3) * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) +
          3 * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) = v * (H_eff / 2 + 3 / 2 * q * (H_eff - 1)) - v := by ring
      rw [hB_def, mul_assoc v H_eff, hB_rew]; dsimp [B3]; linarith only [h1, h3c, h_id, hqH_le]
    have hB3_le0 : B3 ≤ 0 := by
      dsimp [B3]
      have h_id : 3 * ((168 / 100 : ℝ) / 2 + 3 / 2 * q * ((168 / 100 : ℝ) - 1) - 1) - (4 + (5 / 3) * (q / (168 / 100 : ℝ))) =
          (3257 / 1575 : ℝ) * q + (-112 / 25 : ℝ) := by ring
      rw [h_id]
      have h1q : (3257 / 1575 : ℝ) * q ≤ (3257 / 1575 : ℝ) * 1 := mul_le_mul_of_nonneg_left hq1 (by norm_num)
      linarith only [h1q]
    have hBqH_1 : (q / (168 / 100 : ℝ)) * ((v - 3) * ((168 / 100 : ℝ) / 2 - 1)) ≤ (q / H_eff) * ((v - 3) * ((168 / 100 : ℝ) / 2 - 1)) := by
      have hneg : (v - 3) * ((168 / 100 : ℝ) / 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv3) (by norm_num)
      exact mul_le_mul_of_nonpos_right hqH_le hneg
    have hBqH_2 : (q / (168 / 100 : ℝ)) * B3 ≤ (q / H_eff) * B3 := mul_le_mul_of_nonpos_right hqH_le hB3_le0
    have hBqH : 5 * ((q / (168 / 100 : ℝ)) * ((v - 3) * ((168 / 100 : ℝ) / 2 - 1))) + 5 * ((q / (168 / 100 : ℝ)) * B3) ≤
        5 * (q / H_eff) * B_val := by
      have h3 := mul_le_mul_of_nonneg_left hB_ge hqH_nn
      have h_tot : (q / (168 / 100 : ℝ)) * ((v - 3) * ((168 / 100 : ℝ) / 2 - 1)) + (q / (168 / 100 : ℝ)) * B3 ≤ (q / H_eff) * B_val := by linarith only [h3, hBqH_1, hBqH_2]
      have hx := mul_le_mul_of_nonneg_left h_tot (by norm_num : (0 : ℝ) ≤ 5)
      linarith only [hx, show (5 : ℝ) * ((q / H_eff) * B_val) = 5 * (q / H_eff) * B_val by ring]
    have h_v3 : 0 ≤ 2 * (v - 3) + 5 * ((q / (168 / 100 : ℝ)) * ((v - 3) * ((168 / 100 : ℝ) / 2 - 1))) := by
      have hv3_nn : 0 ≤ v - 3 := sub_nonneg.mpr hv3
      have h_eq : 2 * (v - 3) + 5 * ((q / (168 / 100 : ℝ)) * ((v - 3) * ((168 / 100 : ℝ) / 2 - 1))) =
          (v - 3) * (2 + 5 * (q / (168 / 100 : ℝ)) * ((168 / 100 : ℝ) / 2 - 1)) := by ring
      have h_fac : 0 ≤ 2 + 5 * (q / (168 / 100 : ℝ)) * ((168 / 100 : ℝ) / 2 - 1) := by
        have h_1q : 5 * (q / (168 / 100 : ℝ)) * (1 - (168 / 100 : ℝ) / 2) ≤ 5 * (1 / (168 / 100 : ℝ)) * (1 - (168 / 100 : ℝ) / 2) := by
          have hqdiv := div_le_div_of_nonneg_right hq1 (by norm_num : (0 : ℝ) ≤ (168 / 100 : ℝ))
          have h_id1 : 5 * (q / (168 / 100 : ℝ)) * (1 - (168 / 100 : ℝ) / 2) = (5 * (1 - (168 / 100 : ℝ) / 2)) * (q / (168 / 100 : ℝ)) := by ring
          have h_id2 : 5 * (1 / (168 / 100 : ℝ)) * (1 - (168 / 100 : ℝ) / 2) = (5 * (1 - (168 / 100 : ℝ) / 2)) * (1 / (168 / 100 : ℝ)) := by ring
          rw [h_id1, h_id2]; exact mul_le_mul_of_nonneg_left hqdiv (by norm_num)
        have h_num : (5 : ℝ) * (1 / (168 / 100 : ℝ)) * (1 - (168 / 100 : ℝ) / 2) ≤ 2 := by norm_num
        linarith only [h_1q, h_num]
      rw [h_eq]; exact mul_nonneg hv3_nn h_fac
    have h_q : 0 ≤ 5 + 4 * q - 2 * (q / (168 / 100 : ℝ)) + 5 * ((q / (168 / 100 : ℝ)) * B3) := by
      dsimp [B3]
      have h_id : 5 + 4 * q - 2 * (q / (168 / 100 : ℝ)) + 5 * ((q / (168 / 100 : ℝ)) * (3 * ((168 / 100 : ℝ) / 2 + 3 / 2 * q * ((168 / 100 : ℝ) - 1) - 1) - (4 + (5 / 3) * (q / (168 / 100 : ℝ))))) =
          (16285 / 2646 : ℝ) * (q - (13923 / 16285 : ℝ)) ^ 2 + (16327 / 32570 : ℝ) := by ring
      rw [h_id]; linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ (16285 / 2646 : ℝ)) (sq_nonneg (q - (13923 / 16285 : ℝ)))]
    linarith only [h_v3, h_q, hqH_le, hBqH]
  · have hqH_le : q / H_eff ≤ q / (195 / 100 : ℝ) := div_le_div_of_nonneg_left hq0 (by norm_num) hH'
    have h_diff_nn : 0 ≤ (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) - ((195 / 100 : ℝ) / 2 + 3 / 2 * q * ((195 / 100 : ℝ) - 1) - 1) := by
      have h_id : (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) - ((195 / 100 : ℝ) / 2 + 3 / 2 * q * ((195 / 100 : ℝ) - 1) - 1) = (H_eff - (195 / 100 : ℝ)) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr hH') (by linarith only [hq0])
    have hBc : (195 / 100 : ℝ) / 2 - 1 ≤ H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1 := by
      have hq_nn : 0 ≤ 3 / 2 * q * ((195 / 100 : ℝ) - 1) := mul_nonneg (mul_nonneg (by norm_num) hq0) (by norm_num)
      linarith only [hq_nn, h_diff_nn]
    have hBcq : (195 / 100 : ℝ) / 2 + 3 / 2 * q * ((195 / 100 : ℝ) - 1) - 1 ≤ H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1 := by linarith only [h_diff_nn]
    set B3 := 3 * ((195 / 100 : ℝ) / 2 + 3 / 2 * q * ((195 / 100 : ℝ) - 1) - 1) - (4 + (5 / 3) * (q / (195 / 100 : ℝ)))
    have hB_ge : (v - 3) * ((195 / 100 : ℝ) / 2 - 1) + B3 ≤ B_val := by
      have h1 := mul_le_mul_of_nonneg_left hBc (sub_nonneg.mpr hv3)
      have h3c : 3 * ((195 / 100 : ℝ) / 2 + 3 / 2 * q * ((195 / 100 : ℝ) - 1) - 1) ≤
          3 * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) := by linarith only [hBcq]
      have h_id : (v - 3) * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) +
          3 * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) = v * (H_eff / 2 + 3 / 2 * q * (H_eff - 1)) - v := by ring
      rw [hB_def, mul_assoc v H_eff, hB_rew]; dsimp [B3]; linarith only [h1, h3c, h_id, hqH_le]
    have hB3_le0 : B3 ≤ 0 := by
      dsimp [B3]
      have h_id : 3 * ((195 / 100 : ℝ) / 2 + 3 / 2 * q * ((195 / 100 : ℝ) - 1) - 1) - (4 + (5 / 3) * (q / (195 / 100 : ℝ))) =
          (16007 / 4680 : ℝ) * q + (-163 / 40 : ℝ) := by ring
      rw [h_id]
      have h1q : (16007 / 4680 : ℝ) * q ≤ (16007 / 4680 : ℝ) * 1 := mul_le_mul_of_nonneg_left hq1 (by norm_num)
      linarith only [h1q]
    have hBqH_1 : (q / (195 / 100 : ℝ)) * ((v - 3) * ((195 / 100 : ℝ) / 2 - 1)) ≤ (q / H_eff) * ((v - 3) * ((195 / 100 : ℝ) / 2 - 1)) := by
      have hneg : (v - 3) * ((195 / 100 : ℝ) / 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv3) (by norm_num)
      exact mul_le_mul_of_nonpos_right hqH_le hneg
    have hBqH_2 : (q / (195 / 100 : ℝ)) * B3 ≤ (q / H_eff) * B3 := mul_le_mul_of_nonpos_right hqH_le hB3_le0
    have hBqH : 7 * ((q / (195 / 100 : ℝ)) * ((v - 3) * ((195 / 100 : ℝ) / 2 - 1))) + 7 * ((q / (195 / 100 : ℝ)) * B3) ≤
        7 * (q / H_eff) * B_val := by
      have h3 := mul_le_mul_of_nonneg_left hB_ge hqH_nn
      have h_tot : (q / (195 / 100 : ℝ)) * ((v - 3) * ((195 / 100 : ℝ) / 2 - 1)) + (q / (195 / 100 : ℝ)) * B3 ≤ (q / H_eff) * B_val := by linarith only [h3, hBqH_1, hBqH_2]
      have hx := mul_le_mul_of_nonneg_left h_tot (by norm_num : (0 : ℝ) ≤ 7)
      linarith only [hx, show (7 : ℝ) * ((q / H_eff) * B_val) = 7 * (q / H_eff) * B_val by ring]
    have h_v3 : 0 ≤ 2 * (v - 3) + 7 * ((q / (195 / 100 : ℝ)) * ((v - 3) * ((195 / 100 : ℝ) / 2 - 1))) := by
      have hv3_nn : 0 ≤ v - 3 := sub_nonneg.mpr hv3
      have h_eq : 2 * (v - 3) + 7 * ((q / (195 / 100 : ℝ)) * ((v - 3) * ((195 / 100 : ℝ) / 2 - 1))) =
          (v - 3) * (2 + 7 * (q / (195 / 100 : ℝ)) * ((195 / 100 : ℝ) / 2 - 1)) := by ring
      have h_fac : 0 ≤ 2 + 7 * (q / (195 / 100 : ℝ)) * ((195 / 100 : ℝ) / 2 - 1) := by
        have h_1q : 7 * (q / (195 / 100 : ℝ)) * (1 - (195 / 100 : ℝ) / 2) ≤ 7 * (1 / (195 / 100 : ℝ)) * (1 - (195 / 100 : ℝ) / 2) := by
          have hqdiv := div_le_div_of_nonneg_right hq1 (by norm_num : (0 : ℝ) ≤ (195 / 100 : ℝ))
          have h_id1 : 7 * (q / (195 / 100 : ℝ)) * (1 - (195 / 100 : ℝ) / 2) = (7 * (1 - (195 / 100 : ℝ) / 2)) * (q / (195 / 100 : ℝ)) := by ring
          have h_id2 : 7 * (1 / (195 / 100 : ℝ)) * (1 - (195 / 100 : ℝ) / 2) = (7 * (1 - (195 / 100 : ℝ) / 2)) * (1 / (195 / 100 : ℝ)) := by ring
          rw [h_id1, h_id2]; exact mul_le_mul_of_nonneg_left hqdiv (by norm_num)
        have h_num : (7 : ℝ) * (1 / (195 / 100 : ℝ)) * (1 - (195 / 100 : ℝ) / 2) ≤ 2 := by norm_num
        linarith only [h_1q, h_num]
      rw [h_eq]; exact mul_nonneg hv3_nn h_fac
    have h_q : 0 ≤ 5 + 4 * q - 2 * (q / (195 / 100 : ℝ)) + 7 * ((q / (195 / 100 : ℝ)) * B3) := by
      dsimp [B3]
      have h_id : 5 + 4 * q - 2 * (q / (195 / 100 : ℝ)) + 7 * ((q / (195 / 100 : ℝ)) * (3 * ((195 / 100 : ℝ) / 2 + 3 / 2 * q * ((195 / 100 : ℝ) - 1) - 1) - (4 + (5 / 3) * (q / (195 / 100 : ℝ))))) =
          (112049 / 9126 : ℝ) * (q - (106353 / 224098 : ℝ)) ^ 2 + (2003117 / 896392 : ℝ) := by ring
      rw [h_id]; linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ (112049 / 9126 : ℝ)) (sq_nonneg (q - (106353 / 224098 : ℝ)))]
    linarith only [h_v3, h_q, hqH_le, hBqH]
  · have hqH_le : q / H_eff ≤ q / (216 / 100 : ℝ) := div_le_div_of_nonneg_left hq0 (by norm_num) hH'
    have h_diff_nn : 0 ≤ (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) - ((216 / 100 : ℝ) / 2 + 3 / 2 * q * ((216 / 100 : ℝ) - 1) - 1) := by
      have h_id : (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) - ((216 / 100 : ℝ) / 2 + 3 / 2 * q * ((216 / 100 : ℝ) - 1) - 1) = (H_eff - (216 / 100 : ℝ)) * (1 / 2 + 3 / 2 * q) := by ring
      rw [h_id]; exact mul_nonneg (sub_nonneg.mpr hH') (by linarith only [hq0])
    have hBc : (216 / 100 : ℝ) / 2 - 1 ≤ H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1 := by
      have hq_nn : 0 ≤ 3 / 2 * q * ((216 / 100 : ℝ) - 1) := mul_nonneg (mul_nonneg (by norm_num) hq0) (by norm_num)
      linarith only [hq_nn, h_diff_nn]
    have hBcq : (216 / 100 : ℝ) / 2 + 3 / 2 * q * ((216 / 100 : ℝ) - 1) - 1 ≤ H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1 := by linarith only [h_diff_nn]
    set B3 := 3 * ((216 / 100 : ℝ) / 2 + 3 / 2 * q * ((216 / 100 : ℝ) - 1) - 1) - (4 + (5 / 3) * (q / (216 / 100 : ℝ)))
    have hB_ge : (v - 3) * ((216 / 100 : ℝ) / 2 - 1) + B3 ≤ B_val := by
      have h1 := mul_le_mul_of_nonneg_left hBc (sub_nonneg.mpr hv3)
      have h3c : 3 * ((216 / 100 : ℝ) / 2 + 3 / 2 * q * ((216 / 100 : ℝ) - 1) - 1) ≤
          3 * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) := by linarith only [hBcq]
      have h_id : (v - 3) * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) +
          3 * (H_eff / 2 + 3 / 2 * q * (H_eff - 1) - 1) = v * (H_eff / 2 + 3 / 2 * q * (H_eff - 1)) - v := by ring
      rw [hB_def, mul_assoc v H_eff, hB_rew]; dsimp [B3]; linarith only [h1, h3c, h_id, hqH_le]
    have h_v3_nn : 0 ≤ (v - 3) * ((216 / 100 : ℝ) / 2 - 1) := mul_nonneg (sub_nonneg.mpr hv3) (by norm_num)
    have hB_ge2 : B3 ≤ B_val := by linarith only [hB_ge, h_v3_nn]
    by_cases hB3 : 0 ≤ B3
    · have hBqH : 0 ≤ 15 * (q / H_eff) * B_val := by
        have h1 := mul_nonneg hqH_nn (le_trans hB3 hB_ge2)
        have h15 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) h1
        linarith only [h15, show (15 : ℝ) * ((q / H_eff) * B_val) = 15 * (q / H_eff) * B_val by ring]
      have h2v1 : 0 ≤ 2 * v - 1 := by linarith only [hv3]
      linarith only [h2v1, hq0, hqqH, hqH_nn, hBqH]
    · push Not at hB3
      have hBqH : 15 * ((q / (216 / 100)) * B3) ≤ 15 * (q / H_eff) * B_val := by
        have h1 := mul_le_mul_of_nonneg_left hB_ge2 hqH_nn
        have h2 : (q / (216 / 100)) * B3 ≤ (q / H_eff) * B3 := mul_le_mul_of_nonpos_right hqH_le hB3.le
        have h15 := mul_le_mul_of_nonneg_left (le_trans h2 h1) (by norm_num : (0 : ℝ) ≤ 15)
        linarith only [h15, show (15 : ℝ) * ((q / H_eff) * B_val) = 15 * (q / H_eff) * B_val by ring]
      have h_q : 0 ≤ 5 + 4 * q - 2 * (q / (216 / 100)) + 15 * ((q / (216 / 100)) * B3) := by
        dsimp [B3]
        have h_id : 5 + 4 * q - 2 * (q / (216 / 100)) + 15 * ((q / (216 / 100)) * (3 * ((216 / 100 : ℝ) / 2 + 3 / 2 * q * ((216 / 100) - 1) - 1) - (4 + (5 / 3) * (q / (216 / 100))))) =
            (22520 / 729 : ℝ) * (q - (8397 / 22520 : ℝ)) ^ 2 + (15879 / 22520 : ℝ) := by ring
        rw [h_id]; linarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ (22520 / 729 : ℝ)) (sq_nonneg (q - (8397 / 22520 : ℝ)))]
      linarith only [hv3, h_q, hqH_le, hBqH]

private lemma cb_r10_constH_finish {r u : ℕ} (hr10 : 10 ≤ r) (hu2 : 2 ≤ u) {v θ R H : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH_lb : 276 / 100 ≤ H)
    (hH_log : H ≤ Real.log ((v + (r : ℝ)) / v))
    (hm_ub : H < 483 / 100 → (r : ℝ) - 1 ≤ 2 * (64 : ℝ) * v ∧ (H < 414 / 100 → (r : ℝ) - 1 ≤ 2 * (32 : ℝ) * v) ∧ (H < 345 / 100 → (r : ℝ) - 1 ≤ 2 * (16 : ℝ) * v))
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hu2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have hv_pos : 0 < v := by linarith
  have hH_pos : 0 < H := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have ⟨_, _, hδ_log, _⟩ := kk_caseB_delta_ub (by omega) (by omega) huv hvu1 hθ0 hprod hR
  have hHr : (r : ℝ) ≤ (v + (r : ℝ) - 1) * H := by nlinarith
  have hδ_H : (θ - (v - (u : ℝ))) * H ≤ ((u : ℝ) * (R - 1) + ((u : ℝ) + 1 - v)) / (v + (r : ℝ) - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hH_log (by
      have := (kk_caseB_delta_ub (by omega) (by omega) huv hvu1 hθ0 hprod hR).1; exact this)) hδ_log
  set p : ℝ := v - (u : ℝ)
  set q : ℝ := (u : ℝ) + 1 - v
  have hp0 : 0 ≤ p := sub_nonneg.mpr huv
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  refine cb_r10_from_H hr10 hu2 huv hvu1 hθ0 hθ1 hH_pos hHr hδ_H hR1
    (fun δ hδ0 hδ_le => cb_r10_dlo_any hr10 hu2 huv hvu1 rfl hH_pos hHr (fun _ => by linarith) hδ0 hδ_le) ?_ hprod hR
  dsimp only
  set d : ℝ := (r : ℝ) * q / ((v + (r : ℝ) - 1) * H)
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hvr1_d : (v + (r : ℝ) - 1) * d * H - q = ((r : ℝ) - 1) * q := by
    dsimp [d]
    field_simp [hvr1_pos.ne', hH_pos.ne']
  rw [hvr1_d]
  have hd_nn : 0 ≤ d := by dsimp [d]; positivity
  have hd_ub : d ≤ q / H := by
    dsimp [d]; rw [div_le_div_iff₀ (mul_pos hvr1_pos hH_pos) hH_pos]
    have h1 : (r : ℝ) ≤ v + (r : ℝ) - 1 := by linarith
    calc (r : ℝ) * q * H = q * ((r : ℝ) * H) := by ring
      _ ≤ q * ((v + (r : ℝ) - 1) * H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hH_pos.le) hq0
  have hd_q : d ≤ q := le_trans hd_ub (div_le_self hq0 (by linarith))
  have hcR_ge : (u : ℝ) - 1 ≤ (2 - (p + d)) * (u : ℝ) - (p + d) ^ 2 := by
    have : 0 ≤ 1 - (p + d) := by dsimp [p, q]; linarith
    nlinarith [sq_nonneg (1 - (p + d))]
  have hcRu_lb : 1 / 2 + 3 / 2 * (q - d) ≤ (2 - (p + d)) - (p + d) ^ 2 / (u : ℝ) := by
    have hsq : (p + d) ^ 2 / (u : ℝ) ≤ (p + d) ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two hu2'
    have hθ1' : p + d ≤ 1 := by dsimp [p, q]; linarith
    have hqd : (p + d) ^ 2 ≤ p + d := by nlinarith [show 0 ≤ p + d by positivity]
    have : 1 - (p + d) = q - d := by dsimp [p, q]; ring
    linarith
  have h_cR_prod : ((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q ≤
      ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) := by
    have h1 : ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) - ((u : ℝ) - 1 + (v + q) * (q - d)) =
        (q - d) * (p + d) := by dsimp [p, q]; ring
    have h2 : 0 ≤ (q - d) * (p + d) := mul_nonneg (sub_nonneg.mpr hd_q) (add_nonneg hp0 hd_nn)
    have hmul : ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) =
        ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) +
          ((2 - (p + d)) - (p + d) ^ 2 / (u : ℝ)) * (((r : ℝ) - 1) * q) := by
      have hune : (u : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hmul]
    have hr1q_nn : 0 ≤ ((r : ℝ) - 1) * q := mul_nonneg (by linarith) hq0
    have h3 := mul_le_mul_of_nonneg_right hcRu_lb hr1q_nn
    linarith
  -- Multiply by v > 0 and clear (q/H) using d <= q/H:
  suffices hv_goal : 0 ≤ v * ((2 * v + q - 1) + 3 * (q - q / H) +
      (1 / 2 + 3 / 2 * (q - q / H)) * ((r : ℝ) - 1) * q) -
      (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + 2 * ((r : ℝ) - 1) * (q / H)) * (q / H) by
    have h_v_mul : v * (((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d) ≤
        (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + 2 * ((r : ℝ) - 1) * (q / H)) * (q / H) := by
      have h_id : v * (((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d) =
          (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + ((r : ℝ) - 1) * ((v + 2) / v) * d) * d := by
        have hvne : v ≠ 0 := hv_pos.ne'; field_simp; ring
      have h12 : (v + 2) / v ≤ 2 := by rw [div_le_iff₀ hv_pos]; linarith
      rw [h_id]
      have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
      have h_inner : (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + ((r : ℝ) - 1) * ((v + 2) / v) * d) ≤
          (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + 2 * ((r : ℝ) - 1) * (q / H)) := by
        have hvv0 : 0 ≤ (v + 2) / v := by positivity
        have h1' : ((v + 2) / v) * d ≤ 2 * (q / H) := by
          have := mul_le_mul h12 hd_ub hd_nn (by norm_num)
          exact this
        have : ((r : ℝ) - 1) * (((v + 2) / v) * d) ≤ ((r : ℝ) - 1) * (2 * (q / H)) :=
          mul_le_mul_of_nonneg_left h1' hr1_nn
        linarith
      have h_nn1 : 0 ≤ ((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + 2 * ((r : ℝ) - 1) * (q / H) := by
        have : 0 ≤ (r : ℝ) - 2 := by linarith
        have : 0 ≤ q / H := by positivity
        nlinarith only [this, hr1_nn, hv_pos, ‹0 ≤ (r : ℝ) - 2›]
      exact mul_le_mul h_inner hd_ub hd_nn h_nn1
    have huvq : (u : ℝ) - 1 + (v + 2) = 2 * v + q := by dsimp [q]; ring
    have h_cmp : v * (((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q + (v + 2) -
          (((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d)) ≥
        v * ((2 * v + q - 1) + 3 * (q - q / H) + (1 / 2 + 3 / 2 * (q - q / H)) * ((r : ℝ) - 1) * q) -
          (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + 2 * ((r : ℝ) - 1) * (q / H)) * (q / H) := by
      have h1H : q / H ≤ q := by rw [div_le_iff₀ hH_pos]; nlinarith only [hq0, hH_lb]
      have h3q : 0 ≤ 3 * (q - q / H) := by linarith
      have h_qd_le : q - q / H ≤ q - d := by linarith
      have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
      have h_mul_v : (1 / 2 + 3 / 2 * (q - q / H)) * ((r : ℝ) - 1) * q ≤ (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h_qd_le]) hr1_nn) hq0
      have hvq3 : (3 : ℝ) ≤ v + q := by dsimp [q]; linarith
      have h3vq : 3 * (q - q / H) ≤ (v + q) * (q - d) := by
        have h1 : 3 * (q - q / H) ≤ 3 * (q - d) := by linarith only [h_qd_le]
        have h2 : 3 * (q - d) ≤ (v + q) * (q - d) := mul_le_mul_of_nonneg_right hvq3 (sub_nonneg.mpr hd_q)
        linarith only [h1, h2]
      have h_in : (2 * v + q - 1) + 3 * (q - q / H) + (1 / 2 + 3 / 2 * (q - q / H)) * ((r : ℝ) - 1) * q ≤
          ((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q + (v + 2) := by
        linarith only [huvq, h3vq, h_mul_v]
      have hv_in := mul_le_mul_of_nonneg_left h_in hv_pos.le
      nlinarith only [hv_in, h_v_mul]
    have h_v_nonneg : 0 ≤ v * (((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) +
        (v + 2) + (r : ℝ) * d - ((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2)) := by
      have h4 : 0 ≤ v * (((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q + (v + 2) -
          (((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d)) := by
        nlinarith only [hv_goal, h_cmp]
      exact le_trans h4 (mul_le_mul_of_nonneg_left (by dsimp [p] at h_cR_prod; linarith only [h_cR_prod]) hv_pos.le)
    exact nonneg_of_mul_nonneg_right h_v_nonneg hv_pos
  -- Now prove hv_goal using the 4 H regimes!
  set A_val : ℝ := v * H * (1 / 2 + 3 / 2 * (q - q / H)) - (v + 4 + 2 * (q / H))
  have hv_rew : v * ((2 * v + q - 1) + 3 * (q - q / H) + (1 / 2 + 3 / 2 * (q - q / H)) * ((r : ℝ) - 1) * q) -
        (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + 2 * ((r : ℝ) - 1) * (q / H)) * (q / H) =
      v * ((2 * v - 1) + q + 3 * (q - q / H)) + v * (q / H) + ((r : ℝ) - 1) * (q / H) * A_val := by
    dsimp [A_val]; field_simp [hH_pos.ne']; ring
  rw [hv_rew]
  have h1H : q / H ≤ q := by rw [div_le_iff₀ hH_pos]; nlinarith only [hq0, hH_lb]
  have hqqH : 0 ≤ q - q / H := by linarith only [h1H]
  by_cases hA : 0 ≤ A_val
  · have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith only [hr10']
    have t1 : 0 ≤ ((r : ℝ) - 1) * (q / H) * A_val := mul_nonneg (mul_nonneg hr1_nn (div_nonneg hq0 hH_pos.le)) hA
    have h2v1 : 0 ≤ 2 * v - 1 := by linarith only [hu2', huv]
    have t2 : 0 ≤ v * ((2 * v - 1) + q + 3 * (q - q / H)) + v * (q / H) := by positivity
    linarith only [t1, t2]
  · push Not at hA
    have hH_lt : H < 483 / 100 := by
      by_contra h483
      push Not at h483
      have := cb_constH_A_nn_483 hu2 huv hvu1 rfl hq0 hq1 h483 rfl
      dsimp [A_val, q] at hA
      linarith only [hA, this]
    obtain ⟨h128, h64, h32⟩ := hm_ub hH_lt
    rcases lt_or_ge H (345 / 100) with hH345 | hH345
    · exact cb_constH_step_aux hr10 hu2 huv rfl hq0 hq1 hv_pos hH_pos hA rfl (by linarith only [h32 hH345]) (Or.inl ⟨rfl, hH_lb⟩)
    · rcases lt_or_ge H (414 / 100) with hH414 | hH414
      · exact cb_constH_step_aux hr10 hu2 huv rfl hq0 hq1 hv_pos hH_pos hA rfl (by linarith only [h64 hH414]) (Or.inr (Or.inl ⟨rfl, hH345⟩))
      · exact cb_constH_step_aux hr10 hu2 huv rfl hq0 hq1 hv_pos hH_pos hA rfl (by linarith only [h128]) (Or.inr (Or.inr ⟨rfl, hH414⟩))

private lemma cb_r10_u3_band {r u : ℕ} (hr10 : 10 ≤ r) (hu3 : 3 ≤ u) {v θ R H H_eff x_hi : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH_pos : 0 < H) (hH_log : H ≤ Real.log ((v + (r : ℝ)) / v))
    (hHeff_lb : 168 / 100 ≤ H_eff) (hHeff_ub : H_eff ≤ 216 / 100)
    (hH_eff : (r : ℝ) * H_eff ≤ (v + (r : ℝ) - 1) * H)
    (hx_hi : (r : ℝ) - 1 ≤ x_hi * v)
    (hx_mem : (x_hi = 5 ∧ 168 / 100 ≤ H_eff) ∨ (x_hi = 7 ∧ 195 / 100 ≤ H_eff) ∨ (x_hi = 15 ∧ 216 / 100 ≤ H_eff))
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hu3' : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
  have hv3 : 3 ≤ v := by linarith
  have hv_pos : 0 < v := by linarith
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
  have ⟨hδ0, _, hδ_log, _⟩ := kk_caseB_delta_ub (by omega) (by omega) huv hvu1 hθ0 hprod hR
  have hHeff_pos : 0 < H_eff := by linarith
  have hHr : (r : ℝ) ≤ (v + (r : ℝ) - 1) * H := by nlinarith
  have hδ_H : (θ - (v - (u : ℝ))) * H ≤ ((u : ℝ) * (R - 1) + ((u : ℝ) + 1 - v)) / (v + (r : ℝ) - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hH_log hδ0) hδ_log
  set p : ℝ := v - (u : ℝ)
  set q : ℝ := (u : ℝ) + 1 - v
  have hp0 : 0 ≤ p := sub_nonneg.mpr huv
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  refine cb_r10_from_H hr10 (by omega) huv hvu1 hθ0 hθ1 hH_pos hHr hδ_H hR1
    (fun δ hδ0' hδ_le => cb_r10_dlo_any hr10 (by omega) huv hvu1 rfl hH_pos hHr (fun h => by omega) hδ0' hδ_le) ?_ hprod hR
  dsimp only
  set d : ℝ := (r : ℝ) * q / ((v + (r : ℝ) - 1) * H)
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hvr1_d : (v + (r : ℝ) - 1) * d * H - q = ((r : ℝ) - 1) * q := by
    dsimp [d]
    field_simp [hvr1_pos.ne', hH_pos.ne']
  rw [hvr1_d]
  have hd_nn : 0 ≤ d := by dsimp [d]; positivity
  have hd_ub : d ≤ q / H_eff := by
    dsimp [d]; rw [div_le_div_iff₀ (mul_pos hvr1_pos hH_pos) hHeff_pos]
    have h1 := mul_le_mul_of_nonneg_left hH_eff hq0
    nlinarith only [h1]
  have hd_q : d ≤ q := le_trans hd_ub (div_le_self hq0 (by linarith))
  have hcRu_lb : 1 / 2 + 3 / 2 * (q - d) ≤ (2 - (p + d)) - (p + d) ^ 2 / (u : ℝ) := by
    have hsq : (p + d) ^ 2 / (u : ℝ) ≤ (p + d) ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith)
    have hθ1' : p + d ≤ 1 := by dsimp [p, q]; linarith
    have hqd : (p + d) ^ 2 ≤ p + d := by nlinarith [show 0 ≤ p + d by positivity]
    have : 1 - (p + d) = q - d := by dsimp [p, q]; ring
    linarith
  have h_cR_prod : ((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q ≤
      ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) := by
    have h1 : ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) - ((u : ℝ) - 1 + (v + q) * (q - d)) =
        (q - d) * (p + d) := by dsimp [p, q]; ring
    have h2 : 0 ≤ (q - d) * (p + d) := mul_nonneg (sub_nonneg.mpr hd_q) (add_nonneg hp0 hd_nn)
    have hmul : ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) =
        ((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) +
          ((2 - (p + d)) - (p + d) ^ 2 / (u : ℝ)) * (((r : ℝ) - 1) * q) := by
      have hune : (u : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hmul]
    have hr1q_nn : 0 ≤ ((r : ℝ) - 1) * q := mul_nonneg (by linarith) hq0
    have h3 := mul_le_mul_of_nonneg_right hcRu_lb hr1q_nn
    linarith
  have h_v_mul : v * (((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d) ≤
      (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + (5 / 3) * ((r : ℝ) - 1) * (q / H_eff)) * (q / H_eff) := by
    have h_id : v * (((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d) =
        (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + ((r : ℝ) - 1) * ((v + 2) / v) * d) * d := by
      have hvne : v ≠ 0 := hv_pos.ne'; field_simp; ring
    have h53 : (v + 2) / v ≤ 5 / 3 := by rw [div_le_iff₀ hv_pos]; linarith
    rw [h_id]
    have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
    have h_inner : (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + ((r : ℝ) - 1) * ((v + 2) / v) * d) ≤
        (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + (5 / 3) * ((r : ℝ) - 1) * (q / H_eff)) := by
      have hvv0 : 0 ≤ (v + 2) / v := by positivity
      have h1' : ((v + 2) / v) * d ≤ (5 / 3) * (q / H_eff) :=
        mul_le_mul h53 hd_ub hd_nn (by norm_num)
      have : ((r : ℝ) - 1) * (((v + 2) / v) * d) ≤ ((r : ℝ) - 1) * ((5 / 3) * (q / H_eff)) :=
        mul_le_mul_of_nonneg_left h1' hr1_nn
      linarith
    have h_nn1 : 0 ≤ ((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + (5 / 3) * ((r : ℝ) - 1) * (q / H_eff) := by
      have : 0 ≤ (r : ℝ) - 2 := by linarith
      have : 0 ≤ q / H_eff := by positivity
      nlinarith only [this, hr1_nn, hv_pos, ‹0 ≤ (r : ℝ) - 2›]
    exact mul_le_mul h_inner hd_ub hd_nn h_nn1
  suffices hv_goal : 0 ≤ v * ((2 * v + q - 1) + 3 * (q - q / H_eff) +
      (1 / 2 + 3 / 2 * (q - q / H_eff)) * ((r : ℝ) - 1) * q) -
      (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + (5 / 3) * ((r : ℝ) - 1) * (q / H_eff)) * (q / H_eff) by
    have huvq : (u : ℝ) - 1 + (v + 2) = 2 * v + q := by dsimp [q]; ring
    have h1H : q / H_eff ≤ q := by rw [div_le_iff₀ hHeff_pos]; nlinarith only [hq0, hHeff_lb]
    have h3q : 0 ≤ 3 * (q - q / H_eff) := by linarith
    have h_qd_le : q - q / H_eff ≤ q - d := by linarith
    have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith
    have h_mul_v : (1 / 2 + 3 / 2 * (q - q / H_eff)) * ((r : ℝ) - 1) * q ≤ (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h_qd_le]) hr1_nn) hq0
    have hvq3 : (3 : ℝ) ≤ v + q := by dsimp [q]; linarith
    have h3vq : 3 * (q - q / H_eff) ≤ (v + q) * (q - d) := by
      have h1 : 3 * (q - q / H_eff) ≤ 3 * (q - d) := by linarith only [h_qd_le]
      have h2 : 3 * (q - d) ≤ (v + q) * (q - d) := mul_le_mul_of_nonneg_right hvq3 (sub_nonneg.mpr hd_q)
      linarith only [h1, h2]
    have h_in : (2 * v + q - 1) + 3 * (q - q / H_eff) + (1 / 2 + 3 / 2 * (q - q / H_eff)) * ((r : ℝ) - 1) * q ≤
        ((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q + (v + 2) := by
      linarith only [huvq, h3vq, h_mul_v]
    have hv_in := mul_le_mul_of_nonneg_left h_in hv_pos.le
    have h_v_nonneg : 0 ≤ v * (((2 - (p + d)) * (u : ℝ) - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / (u : ℝ)) +
        (v + 2) + (r : ℝ) * d - ((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2)) := by
      have h4 : 0 ≤ v * (((u : ℝ) - 1 + (v + q) * (q - d)) + (1 / 2 + 3 / 2 * (q - d)) * ((r : ℝ) - 1) * q + (v + 2) -
          (((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2) - (r : ℝ) * d)) := by
        nlinarith only [hv_goal, h_v_mul, hv_in]
      exact le_trans h4 (mul_le_mul_of_nonneg_left (by dsimp [p] at h_cR_prod; linarith only [h_cR_prod]) hv_pos.le)
    exact nonneg_of_mul_nonneg_right h_v_nonneg hv_pos
  set B_val : ℝ := v * H_eff * (1 / 2 + 3 / 2 * (q - q / H_eff)) - (v + 4 + (5 / 3) * (q / H_eff))
  have hv_rew : v * ((2 * v + q - 1) + 3 * (q - q / H_eff) + (1 / 2 + 3 / 2 * (q - q / H_eff)) * ((r : ℝ) - 1) * q) -
        (((r : ℝ) - 2) * v + 4 * ((r : ℝ) - 1) + (5 / 3) * ((r : ℝ) - 1) * (q / H_eff)) * (q / H_eff) =
      v * ((2 * v - 1) + q + 3 * (q - q / H_eff)) + v * (q / H_eff) + ((r : ℝ) - 1) * (q / H_eff) * B_val := by
    dsimp [B_val]; field_simp [hHeff_pos.ne']; ring
  rw [hv_rew]
  have h1H : q / H_eff ≤ q := by rw [div_le_iff₀ hHeff_pos]; nlinarith only [hq0, hHeff_lb]
  have hqqH : 0 ≤ q - q / H_eff := by linarith only [h1H]
  by_cases hB : 0 ≤ B_val
  · have hr1_nn : 0 ≤ (r : ℝ) - 1 := by linarith only [hr10']
    have ht1 : 0 ≤ ((r : ℝ) - 1) * (q / H_eff) * B_val :=
      mul_nonneg (mul_nonneg hr1_nn (div_nonneg hq0 hHeff_pos.le)) hB
    have h2v1 : 0 ≤ 2 * v - 1 := by linarith only [hv3]
    have ht2 : 0 ≤ v * ((2 * v - 1) + q + 3 * (q - q / H_eff)) + v * (q / H_eff) := by positivity
    linarith only [ht1, ht2]
  · push Not at hB
    have hqH_nn : 0 ≤ q / H_eff := by positivity
    have hrm1_mul : ((r : ℝ) - 1) * (q / H_eff) * B_val ≥ (x_hi * v) * (q / H_eff) * B_val := by
      have h1 : (x_hi * v) * B_val ≤ ((r : ℝ) - 1) * B_val := by nlinarith only [hx_hi, hB]
      nlinarith only [h1, hqH_nn]
    suffices h_div_v : 0 ≤ (2 * v - 1) + q + 3 * (q - q / H_eff) + (q / H_eff) + x_hi * (q / H_eff) * B_val by
      have hv_mul : 0 ≤ v * ((2 * v - 1) + q + 3 * (q - q / H_eff)) + v * (q / H_eff) + (x_hi * v) * (q / H_eff) * B_val := by
        have := mul_le_mul_of_nonneg_left h_div_v hv_pos.le
        linarith only [this]
      linarith only [hv_mul, hrm1_mul]
    have hB_rew : H_eff * (1 / 2 + 3 / 2 * (q - q / H_eff)) = H_eff / 2 + 3 / 2 * q * (H_eff - 1) := by
      field_simp [hHeff_pos.ne']
    exact cb_u3_band_step_aux hv3 hq0 hq1 hHeff_lb rfl hx_mem

private def cb_u2_rfix_poly (r_val p_num p_den : ℤ) : IntPoly4 :=
  let P_ := pV0; let Q_ := pV1; let PQ := pAdd P_ Q_
  let P_n := pAdd (pScale p_num P_) (pScale p_den Q_)
  let Q_n := pScale (p_den - p_num) P_
  let v_n := pAdd (pScale (2 * p_den) PQ) P_n
  let dn := pScale (100 * r_val) Q_n
  let dd := pScale 138 (pAdd v_n (pScale (p_den * (r_val - 1)) PQ))
  let vp2 := pAdd v_n (pScale (2 * p_den) PQ)
  let cR0 := pSub (pScale (4 * p_den * p_den) (pMul PQ PQ))
    (pAdd (pScale (2 * p_den) (pMul P_n PQ)) (pMul P_n P_n))
  let cR1 := pScale p_den (pAdd (pScale (2 * p_den) PQ) (pScale 2 P_n))
  let cR_full := pSub (pMul cR0 (pMul dd dd))
    (pAdd (pMul cR1 (pMul PQ (pMul dn dd))) (pScale (p_den * p_den) (pMul (pMul PQ PQ) (pMul dn dn))))
  let R_fd_num := pAdd (pScale (2 * p_den) PQ) (pScale (r_val - 1) Q_n)
  let t_cR := pMul (pMul v_n v_n) (pMul cR_full R_fd_num)
  let t_pos := pScale (2 * p_den * p_den) (pMul (pMul v_n v_n)
    (pAdd (pMul vp2 (pMul (pMul dd dd) (pMul PQ PQ)))
      (pScale (p_den * r_val) (pMul (pMul dn dd) (pMul PQ (pMul PQ PQ))))))
  let t_neg := pScale (2 * p_den * p_den * p_den * (r_val - 1)) (pMul vp2 (pMul (pMul PQ (pMul PQ PQ))
    (pAdd (pScale 2 (pMul v_n (pMul dn dd))) (pScale p_den (pMul PQ (pMul dn dn))))))
  pSub (pAdd t_cR t_pos) t_neg

private lemma cb_u2_r10_cert : (cb_u2_rfix_poly 10 1 2).allNonneg = true := by decide
private lemma cb_u2_r11_cert : (cb_u2_rfix_poly 11 3 4).allNonneg = true := by decide

private def cb_u2_band_poly (M b r_lo r_hi Hn : ℤ) : IntPoly4 :=
  let P_ := pV0; let Q_ := pV1; let R0 := pV2; let R1 := pV3
  let PQ := pAdd P_ Q_; let R01 := pAdd R0 R1
  let P_n := pAdd (pScale b P_) (pScale (b + 1) Q_)
  let Q_n := pAdd (pScale (M - b) P_) (pScale (M - b - 1) Q_)
  let v_n := pAdd (pScale (2 * M) PQ) P_n
  let r_n := pAdd (pScale r_lo R0) (pScale r_hi R1)
  let dn := pScale 100 (pMul r_n Q_n)
  let dd := pScale Hn (pSub (pAdd (pMul v_n R01) (pScale M (pMul r_n PQ))) (pScale M (pMul PQ R01)))
  let vp2 := pAdd v_n (pScale (2 * M) PQ)
  let rm1 := pSub r_n R01
  let cR0 := pSub (pScale (4 * M * M) (pMul PQ PQ)) (pAdd (pScale (2 * M) (pMul P_n PQ)) (pMul P_n P_n))
  let cR1 := pScale M (pAdd (pScale (2 * M) PQ) (pScale 2 P_n))
  let cR_full := pSub (pMul cR0 (pMul dd dd))
    (pAdd (pMul cR1 (pMul PQ (pMul dn dd))) (pScale (M * M) (pMul (pMul PQ PQ) (pMul dn dn))))
  let R_fd_num := pAdd (pScale (2 * M) (pMul PQ R01)) (pMul rm1 Q_n)
  let t_cR := pMul (pMul v_n v_n) (pMul cR_full R_fd_num)
  let t_pos := pScale (2 * M * M) (pMul (pMul v_n v_n)
    (pAdd (pMul (pMul vp2 (pMul dd dd)) (pMul (pMul PQ PQ) R01))
      (pScale M (pMul (pMul r_n (pMul dn dd)) (pMul PQ (pMul PQ PQ))))))
  let t_neg := pScale (2 * M * M * M) (pMul rm1 (pMul vp2 (pMul (pMul PQ (pMul PQ PQ))
    (pAdd (pScale 2 (pMul v_n (pMul dn dd))) (pScale M (pMul PQ (pMul dn dn)))))))
  pSub (pAdd t_cR t_pos) t_neg

private lemma cb_u2_band_5_0a_cert : (cb_u2_band_poly 4 0 10 11 168).allNonneg = true := by decide
private lemma cb_u2_band_5_0b_cert : (cb_u2_band_poly 4 1 10 12 160).allNonneg = true := by decide
private lemma cb_u2_band_5_1_cert : (cb_u2_band_poly 2 1 10 15 160).allNonneg = true := by decide
private lemma cb_u2_band_6_0a_cert : (cb_u2_band_poly 2 0 10 14 178).allNonneg = true := by decide
private lemma cb_u2_band_6_0b_cert : (cb_u2_band_poly 2 0 14 17 185).allNonneg = true := by decide
private lemma cb_u2_band_6_1_cert : (cb_u2_band_poly 2 1 12 21 178).allNonneg = true := by decide
private lemma cb_u2_band_8_0_cert : (cb_u2_band_poly 1 0 14 33 207).allNonneg = true := by decide
private lemma cb_u2_band_12_0_cert : (cb_u2_band_poly 1 0 22 45 247).allNonneg = true := by decide
private lemma cb_u2_rfix_finish {r_val p_num p_den : ℕ} (hr10 : 10 ≤ r_val) (hp_lt : p_num < p_den)
    {v θ R : ℝ} (huv : (2 : ℝ) ≤ v) (hvu1 : v ≤ 3) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hv_lo : 2 + (p_num : ℝ) / (p_den : ℝ) ≤ v)
    (hcert : (cb_u2_rfix_poly r_val p_num p_den).allNonneg = true)
    (hprod : ∏ j ∈ Finset.range r_val, (1 + θ / (2 + (j : ℝ))) = 1 + (r_val : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r_val - 1), ((3 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r_val - θ) * 2 - θ ^ 2) * R + (r_val : ℝ) * (2 + θ + kkK r_val) -
      ((r_val : ℝ) - 1) * (v + kkK (r_val - 1)) * ((2 + θ) / v) ^ 2 := by
  have hv_pos : 0 < v := by linarith
  have hp_pos : (0 : ℝ) < (p_den : ℝ) := by exact_mod_cast (by omega : 0 < p_den)
  have hdiff_pos : (0 : ℝ) < (p_den : ℝ) - (p_num : ℝ) := by
    have : (p_num : ℝ) < (p_den : ℝ) := by exact_mod_cast hp_lt
    linarith
  have huv' : ((2 : ℕ) : ℝ) ≤ v := by norm_num; linarith
  have hvu1' : v ≤ ((2 : ℕ) : ℝ) + 1 := by norm_num; linarith
  have hprod' : ∏ j ∈ Finset.range r_val, (1 + θ / (((2 : ℕ) : ℝ) + (j : ℝ))) = 1 + (r_val : ℝ) / (((2 : ℕ) : ℝ) * R) := by
    simpa using hprod
  have hR' : R = ∏ j ∈ Finset.range (r_val - 1), ((((2 : ℕ) : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ))) := by
    rw [hR]; apply Finset.prod_congr rfl; intro j _; norm_num
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1' hR'
  have ⟨hδ0, _, hδ_log, _⟩ := kk_caseB_delta_ub (by omega) (by omega) huv' hvu1' hθ0 hprod' hR'
  have h4vr : (2 : ℝ) ^ 2 * v ≤ v + (r_val : ℝ) := by
    have : (10 : ℝ) ≤ (r_val : ℝ) := by exact_mod_cast hr10
    norm_num; linarith
  have hlog_ge : (138 : ℝ) / 100 ≤ Real.log ((v + (r_val : ℝ)) / v) := by
    have hld := log_dyadic_lb 2 hv_pos h4vr
    have : 0 ≤ 2 * (v + (r_val : ℝ) - (2 : ℝ) ^ 2 * v) / (v + (r_val : ℝ) + (2 : ℝ) ^ 2 * v) := by
      apply div_nonneg <;> linarith
    linarith
  have hHr : (r_val : ℝ) ≤ (v + (r_val : ℝ) - 1) * (138 / 100) := by
    have : (10 : ℝ) ≤ (r_val : ℝ) := by exact_mod_cast hr10
    nlinarith
  have hδ_H : (θ - (v - ((2 : ℕ) : ℝ))) * (138 / 100) ≤
      (((2 : ℕ) : ℝ) * (R - 1) + (((2 : ℕ) : ℝ) + 1 - v)) / (v + (r_val : ℝ) - 1) := by
    simpa using le_trans (mul_le_mul_of_nonneg_left hlog_ge hδ0) hδ_log
  suffices hgoal : 0 ≤ ((kkK r_val - θ) * ((2 : ℕ) : ℝ) - θ ^ 2) * R + (r_val : ℝ) * (((2 : ℕ) : ℝ) + θ + kkK r_val) -
      ((r_val : ℝ) - 1) * (v + kkK (r_val - 1)) * ((((2 : ℕ) : ℝ) + θ) / v) ^ 2 by
    simpa using hgoal
  refine cb_r10_from_H hr10 (by omega : 2 ≤ 2) huv' hvu1' hθ0 hθ1 (by norm_num) hHr hδ_H hR1
    (fun δ hδ0' hδ_le => cb_r10_dlo_any hr10 (by omega : 2 ≤ 2) huv' hvu1' rfl (by norm_num) hHr (fun _ => le_rfl) hδ0' hδ_le)
    ?_ hprod' hR'
  dsimp only
  set p : ℝ := v - 2
  set q : ℝ := 3 - v
  set d : ℝ := (r_val : ℝ) * q / ((v + (r_val : ℝ) - 1) * (138 / 100))
  have hvr1_pos : 0 < v + (r_val : ℝ) - 1 := by
    have : (10 : ℝ) ≤ (r_val : ℝ) := by exact_mod_cast hr10
    linarith
  have hvr1_d : (v + (r_val : ℝ) - 1) * d * (138 / 100) - q = ((r_val : ℝ) - 1) * q := by
    dsimp [d]; field_simp [hvr1_pos.ne']
  rw [show (((2 : ℕ) : ℝ) + 1 - v) = q by norm_num; rfl, show v - ((2 : ℕ) : ℝ) = p by norm_num; rfl]
  rw [show (r_val : ℝ) * q / ((v + (r_val : ℝ) - 1) * (138 / 100)) = d from rfl]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
  rw [hvr1_d]
  set Q_ : ℝ := ((p_den : ℝ) * p - (p_num : ℝ)) / ((p_den : ℝ) - (p_num : ℝ))
  set P_ : ℝ := 1 - Q_
  have hQ0 : 0 ≤ Q_ := by
    dsimp [Q_, p]; apply div_nonneg _ hdiff_pos.le
    have := mul_le_mul_of_nonneg_left (show (p_num : ℝ) / (p_den : ℝ) ≤ v - 2 by linarith) hp_pos.le
    rw [mul_div_cancel₀ _ hp_pos.ne'] at this; linarith
  have hP0 : 0 ≤ P_ := by
    dsimp [P_, Q_, p]; rw [sub_nonneg, div_le_one hdiff_pos]
    have : (p_den : ℝ) * (v - 2) ≤ (p_den : ℝ) * 1 := by nlinarith
    linarith
  have hev := IntPoly4.eval_nonneg_of_allNonneg hP0 hQ0 le_rfl le_rfl _ hcert
  have hPQ : (pAdd pV0 pV1).eval P_ Q_ 0 0 = 1 := by
    simp only [eval_pAdd, eval_pV0, eval_pV1]; dsimp [P_, Q_]; ring
  have he_Pn : (pAdd (pScale (p_num : ℤ) pV0) (pScale (p_den : ℤ) pV1)).eval P_ Q_ 0 0 = (p_den : ℝ) * p := by
    simp only [eval_pAdd, eval_pScale, eval_pV0, eval_pV1, Int.cast_natCast]
    dsimp [P_, Q_]; have hne := hdiff_pos.ne'; field_simp; ring
  have he_Qn : (pScale ((p_den : ℤ) - (p_num : ℤ)) pV0).eval P_ Q_ 0 0 = (p_den : ℝ) * q := by
    simp only [eval_pScale, eval_pV0, Int.cast_sub, Int.cast_natCast]
    dsimp [P_, Q_, p, q]; have hne := hdiff_pos.ne'; field_simp; ring
  set dd_v : ℝ := 138 * (p_den : ℝ) * (v + (r_val : ℝ) - 1)
  have hdd_pos : 0 < dd_v := by dsimp [dd_v]; positivity
  have hev_rw : (cb_u2_rfix_poly r_val p_num p_den).eval P_ Q_ 0 0 =
      2 * (p_den : ℝ) ^ 5 * v ^ 2 * dd_v ^ 2 *
        (((2 - (p + d)) * 2 - (p + d) ^ 2) * (1 + ((r_val : ℝ) - 1) * q / 2) +
          (v + 2) + (r_val : ℝ) * d - ((r_val : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2)) := by
    unfold cb_u2_rfix_poly; dsimp only
    simp only [eval_pSub, eval_pAdd, eval_pMul, eval_pScale, hPQ, he_Pn, he_Qn,
      Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    dsimp [d, dd_v, p, q]
    have hne1 : v + (r_val : ℝ) - 1 ≠ 0 := hvr1_pos.ne'
    have hne2 : v ≠ 0 := hv_pos.ne'
    field_simp; ring
  rw [hev_rw] at hev
  exact nonneg_of_mul_nonneg_right hev (by positivity)

private lemma cb_u2_band_finish {r M b r_lo r_hi Hn : ℕ} (hr10 : 10 ≤ r)
    (hM1 : 1 ≤ M) (hb_lt : b < M) (hr_lo_le : r_lo ≤ r) (hr_le_hi : r ≤ r_hi) (hr_diff : r_lo < r_hi)
    {v θ R : ℝ} (huv : 2 ≤ v) (hvu1 : v ≤ 3) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hv_lo : 2 + (b : ℝ) / (M : ℝ) ≤ v) (hv_hi : v ≤ 2 + ((b : ℝ) + 1) / (M : ℝ))
    (hHn138 : 138 ≤ Hn) (hHn_log : (Hn : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v))
    (hcert : (cb_u2_band_poly M b r_lo r_hi Hn).allNonneg = true)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) = 1 + (r : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((3 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + θ) / v) ^ 2 := by
  have hv_pos : 0 < v := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have huv' : ((2 : ℕ) : ℝ) ≤ v := by norm_num; linarith
  have hvu1' : v ≤ ((2 : ℕ) : ℝ) + 1 := by norm_num; linarith
  have hprod' : ∏ j ∈ Finset.range r, (1 + θ / (((2 : ℕ) : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / (((2 : ℕ) : ℝ) * R) := by
    simpa using hprod
  have hR' : R = ∏ j ∈ Finset.range (r - 1), ((((2 : ℕ) : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ))) := by
    rw [hR]; apply Finset.prod_congr rfl; intro j _; norm_num
  have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1' hR'
  have ⟨hδ0, _, hδ_log, _⟩ := kk_caseB_delta_ub (by omega) (by omega) huv' hvu1' hθ0 hprod' hR'
  have hHn138' : 138 / 100 ≤ (Hn : ℝ) / 100 := by
    have : (138 : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hHn138
    linarith
  have hHr : (r : ℝ) ≤ (v + (r : ℝ) - 1) * ((Hn : ℝ) / 100) := by nlinarith
  have hδ_H : (θ - (v - ((2 : ℕ) : ℝ))) * ((Hn : ℝ) / 100) ≤
      (((2 : ℕ) : ℝ) * (R - 1) + (((2 : ℕ) : ℝ) + 1 - v)) / (v + (r : ℝ) - 1) := by
    simpa using le_trans (mul_le_mul_of_nonneg_left hHn_log hδ0) hδ_log
  suffices hgoal : 0 ≤ ((kkK r - θ) * ((2 : ℕ) : ℝ) - θ ^ 2) * R + (r : ℝ) * (((2 : ℕ) : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((((2 : ℕ) : ℝ) + θ) / v) ^ 2 by
    simpa using hgoal
  refine cb_r10_from_H hr10 (by omega : 2 ≤ 2) huv' hvu1' hθ0 hθ1 (by positivity) hHr hδ_H hR1
    (fun δ hδ0' hδ_le => cb_r10_dlo_any hr10 (by omega : 2 ≤ 2) huv' hvu1' rfl (by positivity) hHr (fun _ => hHn138') hδ0' hδ_le)
    ?_ hprod' hR'
  dsimp only
  set p : ℝ := v - 2
  set q : ℝ := 3 - v
  set d : ℝ := (r : ℝ) * q / ((v + (r : ℝ) - 1) * ((Hn : ℝ) / 100))
  have hvr1_d : (v + (r : ℝ) - 1) * d * ((Hn : ℝ) / 100) - q = ((r : ℝ) - 1) * q := by
    dsimp [d]; have hvr1 : v + (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hvr1, (by positivity : (Hn : ℝ) / 100 ≠ 0)]
  rw [show (((2 : ℕ) : ℝ) + 1 - v) = q by norm_num; rfl, show v - ((2 : ℕ) : ℝ) = p by norm_num; rfl]
  rw [show (r : ℝ) * q / ((v + (r : ℝ) - 1) * ((Hn : ℝ) / 100)) = d from rfl]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
  rw [hvr1_d]
  set P_ : ℝ := (b : ℝ) + 1 - (M : ℝ) * p
  set Q_ : ℝ := (M : ℝ) * p - (b : ℝ)
  set R0 : ℝ := ((r_hi : ℝ) - (r : ℝ)) / ((r_hi : ℝ) - (r_lo : ℝ))
  set R1 : ℝ := ((r : ℝ) - (r_lo : ℝ)) / ((r_hi : ℝ) - (r_lo : ℝ))
  have hP0 : 0 ≤ P_ := by
    dsimp [P_, p]
    have := mul_le_mul_of_nonneg_left hv_hi hM_pos.le
    rw [mul_add, mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
  have hQ0 : 0 ≤ Q_ := by
    dsimp [Q_, p]
    have := mul_le_mul_of_nonneg_left hv_lo hM_pos.le
    rw [mul_add, mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
  have hR_den_pos : (0 : ℝ) < (r_hi : ℝ) - (r_lo : ℝ) := by
    have hdiff' : (r_lo : ℝ) < (r_hi : ℝ) := by exact_mod_cast hr_diff
    linarith
  have hR00 : 0 ≤ R0 := by
    dsimp [R0]; apply div_nonneg _ hR_den_pos.le
    have hhi' : (r : ℝ) ≤ (r_hi : ℝ) := by exact_mod_cast hr_le_hi
    linarith
  have hR10 : 0 ≤ R1 := by
    dsimp [R1]; apply div_nonneg _ hR_den_pos.le
    have hlo' : (r_lo : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo_le
    linarith
  have hev := IntPoly4.eval_nonneg_of_allNonneg hP0 hQ0 hR00 hR10 _ hcert
  have hPQ : (pAdd pV0 pV1).eval P_ Q_ R0 R1 = 1 := by
    simp only [eval_pAdd, eval_pV0, eval_pV1]; dsimp [P_, Q_]; ring
  have hR01 : (pAdd pV2 pV3).eval P_ Q_ R0 R1 = 1 := by
    simp only [eval_pAdd, eval_pV2, eval_pV3]; dsimp [R0, R1]
    have hne : (r_hi : ℝ) - (r_lo : ℝ) ≠ 0 := hR_den_pos.ne'; field_simp; ring
  have he_Pn : (pAdd (pScale (b : ℤ) pV0) (pScale ((b : ℤ) + 1) pV1)).eval P_ Q_ R0 R1 = (M : ℝ) * p := by
    simp only [eval_pAdd, eval_pScale, eval_pV0, eval_pV1, Int.cast_add, Int.cast_natCast, Int.cast_one]
    dsimp [P_, Q_]; ring
  have he_Qn : (pAdd (pScale ((M : ℤ) - (b : ℤ)) pV0) (pScale ((M : ℤ) - (b : ℤ) - 1) pV1)).eval P_ Q_ R0 R1 =
      (M : ℝ) * q := by
    simp only [eval_pAdd, eval_pScale, eval_pV0, eval_pV1, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    dsimp [P_, Q_, p, q]; ring
  have he_vn : (pAdd (pScale (2 * (M : ℤ)) (pAdd pV0 pV1))
      (pAdd (pScale (b : ℤ) pV0) (pScale ((b : ℤ) + 1) pV1))).eval P_ Q_ R0 R1 = (M : ℝ) * v := by
    simp only [eval_pAdd, eval_pScale, hPQ, he_Pn, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    dsimp [p]; ring
  have he_rn : (pAdd (pScale (r_lo : ℤ) pV2) (pScale (r_hi : ℤ) pV3)).eval P_ Q_ R0 R1 = (r : ℝ) := by
    simp only [eval_pAdd, eval_pScale, eval_pV2, eval_pV3, Int.cast_natCast]
    dsimp [R0, R1]; have hne : (r_hi : ℝ) - (r_lo : ℝ) ≠ 0 := hR_den_pos.ne'; field_simp; ring
  set dd_v : ℝ := (M : ℝ) * (Hn : ℝ) * (v + (r : ℝ) - 1)
  have hvr1_pos : 0 < v + (r : ℝ) - 1 := by linarith
  have hdd_pos : 0 < dd_v := by dsimp [dd_v]; positivity
  have hev_rw : (cb_u2_band_poly M b r_lo r_hi Hn).eval P_ Q_ R0 R1 =
      2 * (M : ℝ) ^ 5 * v ^ 2 * dd_v ^ 2 *
        (((2 - (p + d)) * 2 - (p + d) ^ 2) * (1 + ((r : ℝ) - 1) * q / 2) +
          (v + 2) + (r : ℝ) * d - ((r : ℝ) - 1) * (v + 2) * (2 * d / v + (d / v) ^ 2)) := by
    unfold cb_u2_band_poly; dsimp only
    simp only [eval_pSub, eval_pAdd, eval_pMul, eval_pScale, hPQ, hR01, he_Pn, he_Qn, he_vn, he_rn,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    have hdd_eq : (Hn : ℝ) * ((M : ℝ) * v * 1 + (M : ℝ) * ((r : ℝ) * 1) - (M : ℝ) * (1 * 1)) = dd_v := by
      dsimp [dd_v]; ring
    rw [hdd_eq]
    dsimp [d, dd_v, p, q]
    have hne1 : v + (r : ℝ) - 1 ≠ 0 := hvr1_pos.ne'
    have hne2 : v ≠ 0 := hv_pos.ne'
    have hne3 : (Hn : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hev_rw] at hev
  exact nonneg_of_mul_nonneg_right hev (by positivity)
private lemma cb_r10_gt3v_u2 {r : ℕ} (hr10 : 10 ≤ r) {v θ R : ℝ}
    (huv : 2 ≤ v) (hvu1 : v ≤ 3) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h3v : 3 * v ≤ (r : ℝ) - 1) (hr16 : v + (r : ℝ) < 16 * v)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / (2 + (j : ℝ))) = 1 + (r : ℝ) / (2 * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), ((3 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * 2 - θ ^ 2) * R + (r : ℝ) * (2 + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * ((2 + θ) / v) ^ 2 := by
  have hv_pos : 0 < v := by linarith
  rcases lt_or_ge (r : ℝ) (4 * v) with hr5 | hr5
  · have hr12 : r < 12 := by
      by_contra hlt
      have : (12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 12 ≤ r)
      linarith
    interval_cases r
    · exact cb_u2_rfix_finish (r_val := 10) (p_num := 1) (p_den := 2) (by omega) (by omega)
        huv hvu1 hθ0 hθ1 (by norm_num at *; linarith) cb_u2_r10_cert hprod hR
    · exact cb_u2_rfix_finish (r_val := 11) (p_num := 3) (p_den := 4) (by omega) (by omega)
        huv hvu1 hθ0 hθ1 (by norm_num at *; linarith) cb_u2_r11_cert hprod hR
  · rcases lt_or_ge (r : ℝ) (5 * v) with hr6 | hr6
    · have hHn_log : (160 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
        have hpow : (2 : ℝ) ^ 2 * v ≤ v + (r : ℝ) := by norm_num; linarith
        have hld := log_dyadic_lb 2 hv_pos hpow
        have hrat : (22 : ℝ) / 100 ≤ 2 * (v + (r : ℝ) - (2 : ℝ) ^ 2 * v) / (v + (r : ℝ) + (2 : ℝ) ^ 2 * v) := by
          rw [le_div_iff₀ (by norm_num; linarith)]; norm_num; nlinarith
        linarith
      rcases le_or_gt v (2 + 1 / 2) with hv0 | hv0
      · rcases le_or_gt v (2 + 1 / 4) with hv00 | hv00
        · have hHn_log168 : (168 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
            have hpow : (2 : ℝ) ^ 2 * v ≤ v + (r : ℝ) := by norm_num; linarith
            have hld := log_dyadic_lb 2 hv_pos hpow
            have hr10r : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
            have hrat : (30 : ℝ) / 100 ≤ 2 * (v + (r : ℝ) - (2 : ℝ) ^ 2 * v) / (v + (r : ℝ) + (2 : ℝ) ^ 2 * v) := by
              rw [le_div_iff₀ (by norm_num; linarith)]; norm_num; nlinarith
            linarith
          have hr_lo : 10 ≤ r := hr10
          have hr_hi : r ≤ 11 := by
            by_contra hlt; have : (12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 12 ≤ r)
            linarith
          exact cb_u2_band_finish (M := 4) (b := 0) (r_lo := 10) (r_hi := 11) (Hn := 168)
            hr10 (by omega) (by omega) hr_lo hr_hi (by omega) huv hvu1 hθ0 hθ1
            (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log168 cb_u2_band_5_0a_cert hprod hR
        · have hr_lo : 10 ≤ r := hr10
          have hr_hi : r ≤ 12 := by
            by_contra hlt; have : (13 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 13 ≤ r)
            linarith
          exact cb_u2_band_finish (M := 4) (b := 1) (r_lo := 10) (r_hi := 12) (Hn := 160)
            hr10 (by omega) (by omega) hr_lo hr_hi (by omega) huv hvu1 hθ0 hθ1
            (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log cb_u2_band_5_0b_cert hprod hR
      · have hr_lo : 10 ≤ r := hr10
        have hr_hi : r ≤ 15 := by
          by_contra hlt; have : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 16 ≤ r)
          linarith
        exact cb_u2_band_finish (M := 2) (b := 1) (r_lo := 10) (r_hi := 15) (Hn := 160)
          hr10 (by omega) (by omega) hr_lo hr_hi (by omega) huv hvu1 hθ0 hθ1
          (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log cb_u2_band_5_1_cert hprod hR
    · rcases lt_or_ge (r : ℝ) (7 * v) with hr8 | hr8
      · have hHn_log : (178 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
          have hpow : (2 : ℝ) ^ 2 * v ≤ v + (r : ℝ) := by norm_num; linarith
          have hld := log_dyadic_lb 2 hv_pos hpow
          have hrat : (40 : ℝ) / 100 ≤ 2 * (v + (r : ℝ) - (2 : ℝ) ^ 2 * v) / (v + (r : ℝ) + (2 : ℝ) ^ 2 * v) := by
            rw [le_div_iff₀ (by norm_num; linarith)]; norm_num; nlinarith
          linarith
        rcases le_or_gt v (2 + 1 / 2) with hv0 | hv0
        · rcases le_or_gt r 14 with hr14 | hr14
          · have hr_lo : 10 ≤ r := hr10
            exact cb_u2_band_finish (M := 2) (b := 0) (r_lo := 10) (r_hi := 14) (Hn := 178)
              hr10 (by omega) (by omega) hr_lo hr14 (by omega) huv hvu1 hθ0 hθ1
              (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log cb_u2_band_6_0a_cert hprod hR
          · have hHn_log185 : (185 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
              have hpow : (2 : ℝ) ^ 2 * v ≤ v + (r : ℝ) := by norm_num; linarith
              have hld := log_dyadic_lb 2 hv_pos hpow
              have hr14r : (14 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 14 ≤ r)
              have hrat : (47 : ℝ) / 100 ≤ 2 * (v + (r : ℝ) - (2 : ℝ) ^ 2 * v) / (v + (r : ℝ) + (2 : ℝ) ^ 2 * v) := by
                rw [le_div_iff₀ (by norm_num; linarith)]; norm_num; nlinarith
              linarith
            have hr_lo : 14 ≤ r := by omega
            have hr_hi : r ≤ 17 := by
              by_contra hlt; have : (18 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 18 ≤ r)
              linarith
            exact cb_u2_band_finish (M := 2) (b := 0) (r_lo := 14) (r_hi := 17) (Hn := 185)
              hr10 (by omega) (by omega) hr_lo hr_hi (by omega) huv hvu1 hθ0 hθ1
              (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log185 cb_u2_band_6_0b_cert hprod hR
        · have hr_lo : 12 ≤ r := by
            by_contra hlt; have : (r : ℝ) ≤ (11 : ℝ) := by exact_mod_cast (by omega : r ≤ 11)
            linarith
          have hr_hi : r ≤ 21 := by
            by_contra hlt; have : (22 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 22 ≤ r)
            linarith
          exact cb_u2_band_finish (M := 2) (b := 1) (r_lo := 12) (r_hi := 21) (Hn := 178)
            hr10 (by omega) (by omega) hr_lo hr_hi (by omega) huv hvu1 hθ0 hθ1
            (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log cb_u2_band_6_1_cert hprod hR
      · rcases lt_or_ge (r : ℝ) (11 * v) with hr12 | hr12
        · have hHn_log : (207 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
            have hpow : (2 : ℝ) ^ 3 * v ≤ v + (r : ℝ) := by norm_num; linarith
            have hld := log_dyadic_lb 3 hv_pos hpow
            have hrat : (0 : ℝ) / 100 ≤ 2 * (v + (r : ℝ) - (2 : ℝ) ^ 3 * v) / (v + (r : ℝ) + (2 : ℝ) ^ 3 * v) := by
              rw [zero_div]; apply div_nonneg <;> linarith
            linarith
          have hr_lo : 14 ≤ r := by
            by_contra hlt; have : (r : ℝ) ≤ (13 : ℝ) := by exact_mod_cast (by omega : r ≤ 13)
            linarith
          have hr_hi : r ≤ 33 := by
            by_contra hlt; have : (34 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 34 ≤ r)
            linarith
          exact cb_u2_band_finish (M := 1) (b := 0) (r_lo := 14) (r_hi := 33) (Hn := 207)
            hr10 (by omega) (by omega) hr_lo hr_hi (by omega) huv hvu1 hθ0 hθ1
            (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log cb_u2_band_8_0_cert hprod hR
        · have hHn_log : (247 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
            have hpow : (2 : ℝ) ^ 3 * v ≤ v + (r : ℝ) := by norm_num; linarith
            have hld := log_dyadic_lb 3 hv_pos hpow
            have hrat : (40 : ℝ) / 100 ≤ 2 * (v + (r : ℝ) - (2 : ℝ) ^ 3 * v) / (v + (r : ℝ) + (2 : ℝ) ^ 3 * v) := by
              rw [le_div_iff₀ (by norm_num; linarith)]; norm_num; nlinarith
            linarith
          have hr_lo : 22 ≤ r := by
            by_contra hlt; have : (r : ℝ) ≤ (21 : ℝ) := by exact_mod_cast (by omega : r ≤ 21)
            linarith
          have hr_hi : r ≤ 45 := by
            by_contra hlt; have : (46 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 46 ≤ r)
            linarith
          exact cb_u2_band_finish (M := 1) (b := 0) (r_lo := 22) (r_hi := 45) (Hn := 247)
            hr10 (by omega) (by omega) hr_lo hr_hi (by omega) huv hvu1 hθ0 hθ1
            (by norm_num; linarith) (by norm_num; linarith) (by omega) hHn_log cb_u2_band_12_0_cert hprod hR
lemma kruskal_katona_caseB {r u : ℕ} (hr : 4 ≤ r) (hu : 2 ≤ u) {v θ R : ℝ}
    (huv : (u : ℝ) ≤ v) (hvu1 : v ≤ (u : ℝ) + 1) (hθ0 : 0 ≤ θ)
    (hprod : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) = 1 + (r : ℝ) / ((u : ℝ) * R))
    (hR : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ)))) :
    0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
  rcases le_or_gt r 9 with hr9 | hr10
  · exact kruskal_katona_caseB_le9 hr hr9 hu huv hvu1 hθ0 hprod hR
  · rcases le_or_gt (((r : ℝ) - 1) * ((u : ℝ) + 1 - v)) (u : ℝ) with hle | hgt
    · exact cb_r10_le_u_finish hr10 hu huv hvu1 hθ0 hle hprod hR
    · rcases le_or_gt ((r : ℝ) - 1) (3 * v) with h3v | hgt3v
      · exact cb_r10_3v hr10 hu huv hvu1 hθ0 h3v hprod hR
      · have hv_pos : 0 < v := by
          have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
          linarith
        have hR1 : 1 ≤ R := kk_caseB_R_ge_one hv_pos hvu1 hR
        have hθ1 : θ ≤ 1 := kk_caseB_th_le_one (by omega) (by omega) hR1 hθ0 hprod
        have h3v' : 3 * v ≤ (r : ℝ) - 1 := hgt3v.le
        rcases le_or_gt (16 * v) (v + (r : ℝ)) with h16v | hlt16v
        · -- 16*v <= v + r: use cb_r10_constH_finish!
          rcases lt_or_ge (v + (r : ℝ)) (32 * v) with h32v | h32v
          · have hlog : (276 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
              have hld := log_dyadic_lb 4 hv_pos (b := v + (r : ℝ)) (by norm_num; linarith)
              norm_num at hld
              have hnn : 0 ≤ 2 * (v + (r : ℝ) - 16 * v) / (v + (r : ℝ) + 16 * v) := by
                apply div_nonneg <;> linarith
              linarith
            exact cb_r10_constH_finish hr10 hu huv hvu1 hθ0 hθ1 le_rfl hlog
              (fun _ => ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩) hprod hR
          · rcases lt_or_ge (v + (r : ℝ)) (64 * v) with h64v | h64v
            · have hlog : (345 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
                have hld := log_dyadic_lb 5 hv_pos (b := v + (r : ℝ)) (by norm_num; linarith)
                norm_num at hld
                have hnn : 0 ≤ 2 * (v + (r : ℝ) - 32 * v) / (v + (r : ℝ) + 32 * v) := by
                  apply div_nonneg <;> linarith
                linarith
              exact cb_r10_constH_finish hr10 hu huv hvu1 hθ0 hθ1 (by norm_num) hlog
                (fun _ => ⟨by linarith, fun _ => by linarith, fun h => by norm_num at h⟩) hprod hR
            · rcases lt_or_ge (v + (r : ℝ)) (128 * v) with h128v | h128v
              · have hlog : (414 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
                  have hld := log_dyadic_lb 6 hv_pos (b := v + (r : ℝ)) (by norm_num; linarith)
                  norm_num at hld
                  have hnn : 0 ≤ 2 * (v + (r : ℝ) - 64 * v) / (v + (r : ℝ) + 64 * v) := by
                    apply div_nonneg <;> linarith
                  linarith
                exact cb_r10_constH_finish hr10 hu huv hvu1 hθ0 hθ1 (by norm_num) hlog
                  (fun _ => ⟨by linarith, fun h => by norm_num at h, fun h => by norm_num at h⟩) hprod hR
              · have hlog : (483 : ℝ) / 100 ≤ Real.log ((v + (r : ℝ)) / v) := by
                  have hld := log_dyadic_lb 7 hv_pos (b := v + (r : ℝ)) (by norm_num; linarith)
                  norm_num at hld
                  have hnn : 0 ≤ 2 * (v + (r : ℝ) - 128 * v) / (v + (r : ℝ) + 128 * v) := by
                    apply div_nonneg <;> linarith
                  linarith
                exact cb_r10_constH_finish hr10 hu huv hvu1 hθ0 hθ1 (by norm_num) hlog
                  (fun h => by exfalso; norm_num at h) hprod hR
        · -- v + r < 16*v
          rcases eq_or_lt_of_le hu with rfl | hu3
          · have huv' : 2 ≤ v := by norm_num at huv; exact huv
            have hvu1' : v ≤ 3 := by norm_num at hvu1; exact hvu1
            exact cb_r10_gt3v_u2 hr10 huv' hvu1' hθ0 hθ1 h3v' hlt16v
              (by simpa using hprod) (by rw [hR]; apply Finset.prod_congr rfl; intro j _; norm_num)
          · have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
            have hvr_ge12 : 12 ≤ v + (r : ℝ) := by
              have h3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
              linarith
            have hvr1_lb : 11 / 12 * (v + (r : ℝ)) ≤ v + (r : ℝ) - 1 := by linarith
            rcases lt_or_ge (v + (r : ℝ)) (6 * v) with h6v | h6v
            · have h4v : 4 * v ≤ v + (r : ℝ) := by linarith
              have hH_log : (138 : ℝ) / 100 + 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v) ≤ Real.log ((v + (r : ℝ)) / v) := by
                have hld := log_dyadic_lb 2 hv_pos (b := v + (r : ℝ)) (by norm_num; linarith)
                norm_num at hld; linarith
              set H := (138 : ℝ) / 100 + 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v)
              have hH_pos : 0 < H := by
                have : 0 ≤ 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v) := by apply div_nonneg <;> linarith
                dsimp [H]; linarith
              have hH_eff : (r : ℝ) * (168 / 100) ≤ (v + (r : ℝ) - 1) * H := by
                have h_rat : (168 : ℝ) / 100 * (r : ℝ) ≤ (11 / 12) * ((v + (r : ℝ)) * H) := by
                  have hden_pos : 0 < v + (r : ℝ) + 4 * v := by linarith
                  dsimp [H]
                  have : (11 / 12) * ((v + (r : ℝ)) * ((138 : ℝ) / 100 + 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v))) - (168 : ℝ) / 100 * (r : ℝ) =
                      (11 * (v + (r : ℝ)) * (138 * (v + (r : ℝ) + 4 * v) + 200 * (v + (r : ℝ) - 4 * v)) - 12 * 168 * (r : ℝ) * (v + (r : ℝ) + 4 * v)) / (1200 * (v + (r : ℝ) + 4 * v)) := by
                    field_simp [hden_pos.ne']; ring
                  rw [← sub_nonneg, this]
                  apply div_nonneg _ (by positivity)
                  have hrv3 : 0 ≤ (r : ℝ) - 3 * v := by linarith
                  nlinarith only [sq_nonneg ((r : ℝ) - 3 * v), mul_nonneg hrv3 hv_pos.le, sq_nonneg v]
                nlinarith only [h_rat, hvr1_lb, hH_pos, hv_pos, hr10']
              exact cb_r10_u3_band hr10 hu3 huv hvu1 hθ0 hθ1 hH_pos hH_log le_rfl (by norm_num) hH_eff
                (by linarith) (Or.inl ⟨rfl, le_rfl⟩) hprod hR
            · rcases lt_or_ge (v + (r : ℝ)) (8 * v) with h8v | h8v
              · have hH_log : (138 : ℝ) / 100 + 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v) ≤ Real.log ((v + (r : ℝ)) / v) := by
                  have hld := log_dyadic_lb 2 hv_pos (b := v + (r : ℝ)) (by norm_num; linarith)
                  norm_num at hld; linarith
                set H := (138 : ℝ) / 100 + 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v)
                have hH_pos : 0 < H := by
                  have : 0 ≤ 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v) := by apply div_nonneg <;> linarith
                  dsimp [H]; linarith
                have hH_eff : (r : ℝ) * (195 / 100) ≤ (v + (r : ℝ) - 1) * H := by
                  have h_rat : (195 : ℝ) / 100 * (r : ℝ) ≤ (11 / 12) * ((v + (r : ℝ)) * H) := by
                    have hden_pos : 0 < v + (r : ℝ) + 4 * v := by linarith
                    dsimp [H]
                    have : (11 / 12) * ((v + (r : ℝ)) * ((138 : ℝ) / 100 + 2 * (v + (r : ℝ) - 4 * v) / (v + (r : ℝ) + 4 * v))) - (195 : ℝ) / 100 * (r : ℝ) =
                        (11 * (v + (r : ℝ)) * (138 * (v + (r : ℝ) + 4 * v) + 200 * (v + (r : ℝ) - 4 * v)) - 12 * 195 * (r : ℝ) * (v + (r : ℝ) + 4 * v)) / (1200 * (v + (r : ℝ) + 4 * v)) := by
                      field_simp [hden_pos.ne']; ring
                    rw [← sub_nonneg, this]
                    apply div_nonneg _ (by positivity)
                    have hrv5 : 0 ≤ (r : ℝ) - 5 * v := by linarith
                    nlinarith only [sq_nonneg ((r : ℝ) - 5 * v), mul_nonneg hrv5 hv_pos.le, sq_nonneg v]
                  nlinarith only [h_rat, hvr1_lb, hH_pos, hv_pos, hr10']
                exact cb_r10_u3_band hr10 hu3 huv hvu1 hθ0 hθ1 hH_pos hH_log (by norm_num) (by norm_num) hH_eff
                  (by linarith) (Or.inr (Or.inl ⟨rfl, le_rfl⟩)) hprod hR
              · have hH_log : (207 : ℝ) / 100 + 2 * (v + (r : ℝ) - 8 * v) / (v + (r : ℝ) + 8 * v) ≤ Real.log ((v + (r : ℝ)) / v) := by
                  have hld := log_dyadic_lb 3 hv_pos (b := v + (r : ℝ)) (by norm_num; linarith)
                  norm_num at hld; exact hld
                set H := (207 : ℝ) / 100 + 2 * (v + (r : ℝ) - 8 * v) / (v + (r : ℝ) + 8 * v)
                have hH_pos : 0 < H := by
                  have : 0 ≤ 2 * (v + (r : ℝ) - 8 * v) / (v + (r : ℝ) + 8 * v) := by apply div_nonneg <;> linarith
                  dsimp [H]; linarith
                have hH_eff : (r : ℝ) * (216 / 100) ≤ (v + (r : ℝ) - 1) * H := by
                  have h_rat : (216 : ℝ) / 100 * (r : ℝ) ≤ (11 / 12) * ((v + (r : ℝ)) * H) := by
                    have hden_pos : 0 < v + (r : ℝ) + 8 * v := by linarith
                    dsimp [H]
                    have : (11 / 12) * ((v + (r : ℝ)) * ((207 : ℝ) / 100 + 2 * (v + (r : ℝ) - 8 * v) / (v + (r : ℝ) + 8 * v))) - (216 : ℝ) / 100 * (r : ℝ) =
                        (11 * (v + (r : ℝ)) * (207 * (v + (r : ℝ) + 8 * v) + 200 * (v + (r : ℝ) - 8 * v)) - 12 * 216 * (r : ℝ) * (v + (r : ℝ) + 8 * v)) / (1200 * (v + (r : ℝ) + 8 * v)) := by
                      field_simp [hden_pos.ne']; ring
                    rw [← sub_nonneg, this]
                    apply div_nonneg _ (by positivity)
                    have hrv7 : 0 ≤ (r : ℝ) - 7 * v := by linarith
                    nlinarith only [sq_nonneg ((r : ℝ) - 7 * v), mul_nonneg hrv7 hv_pos.le, sq_nonneg v]
                  nlinarith only [h_rat, hvr1_lb, hH_pos, hv_pos, hr10']
                exact cb_r10_u3_band hr10 hu3 huv hvu1 hθ0 hθ1 hH_pos hH_log (by norm_num) le_rfl hH_eff
                  (by linarith) (Or.inr (Or.inr ⟨rfl, le_rfl⟩)) hprod hR

/-! #### Theorem A: Full Quantitative Kruskal–Katona Induction (`2 ≤ r`) -/

private lemma genBinom_ratio_prod (r : ℕ) (a : ℕ) (hr : 1 ≤ r) (ha : r ≤ a) (θ : ℝ) :
    genBinom r ((a : ℝ) + θ) = genBinom r (a : ℝ) *
      ∏ j ∈ Finset.range r, (1 + θ / ((a : ℝ) - ((r : ℝ) - 1) + (j : ℝ))) := by
  have h1 : ∀ x : ℝ, genBinom r x = (∏ j ∈ Finset.range r, (x - (j : ℝ))) / (Nat.factorial r : ℝ) := fun x => rfl
  have hfac_ne : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  have hau : ∀ j ∈ Finset.range r, (a : ℝ) - ((r : ℝ) - 1) + (j : ℝ) ≠ 0 := by
    intro j hj
    have hj_lt : j < r := Finset.mem_range.mp hj
    have ha' : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hprod_id : ∏ j ∈ Finset.range r, ((a : ℝ) + θ - (j : ℝ)) =
      (∏ j ∈ Finset.range r, ((a : ℝ) - (j : ℝ))) *
        ∏ j ∈ Finset.range r, (1 + θ / ((a : ℝ) - ((r : ℝ) - 1) + (j : ℝ))) := by
    have href : ∏ j ∈ Finset.range r, ((a : ℝ) + θ - (j : ℝ)) =
        ∏ j ∈ Finset.range r, (((a : ℝ) - ((r : ℝ) - 1) + (j : ℝ)) + θ) := by
      rw [← Finset.prod_range_reflect (fun j => ((a : ℝ) - ((r : ℝ) - 1) + (j : ℝ)) + θ) r]
      apply Finset.prod_congr rfl
      intro j hj
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hj' : ((r - 1 - j : ℕ) : ℝ) = (r : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hj']; ring
    have href0 : ∏ j ∈ Finset.range r, ((a : ℝ) - (j : ℝ)) =
        ∏ j ∈ Finset.range r, ((a : ℝ) - ((r : ℝ) - 1) + (j : ℝ)) := by
      rw [← Finset.prod_range_reflect (fun j => (a : ℝ) - ((r : ℝ) - 1) + (j : ℝ)) r]
      apply Finset.prod_congr rfl
      intro j hj
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hj' : ((r - 1 - j : ℕ) : ℝ) = (r : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hj']; ring
    rw [href, href0, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hne := hau j hj
    field_simp
  rw [h1 ((a : ℝ) + θ), h1 (a : ℝ), hprod_id, div_mul_eq_mul_div]

theorem kruskal_katona_quant (r : ℕ) (hr : 2 ≤ r) :
    ∀ {x : ℝ}, (r : ℝ) ≤ x → ∀ {m : ℕ}, (m : ℝ) ≤ genBinom r x →
      (kkShadow r m : ℝ) ≤ gFn r x := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro x hx m hm
    rcases eq_or_lt_of_le hr with rfl | hr3
    · exact kruskal_katona_quant_two hx hm
    · rcases eq_or_lt_of_le (by omega : 3 ≤ r) with rfl | hr4
      · exact kruskal_katona_quant_three hx hm
      · by_cases hm0 : m = 0
        · subst hm0
          simp only [kkShadow_zero_right, Nat.cast_zero]
          unfold gFn
          have hK := kkK_nonneg r
          have hgb := genBinom_nonneg_of_ge (r := r - 1) (x := x) (by
            have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r - 1 ≤ r)
            linarith)
          have hden : 0 < x - (r : ℝ) + 1 := by linarith
          exact mul_nonneg hgb (by positivity)
        · obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hspec := kkMaxA_spec (r := r) (m := m₀ + 1) (by omega) (by omega)
          set a := kkMaxA r (m₀ + 1)
          rcases hspec with ⟨ha_ge, ha_le, ha_lt⟩
          have ha_le_x : (a : ℝ) ≤ x := by
            by_contra hlt
            push Not at hlt
            have : genBinom r x < genBinom r (a : ℝ) :=
              genBinom_strictMono (by omega) (by push_cast; linarith) hlt
            rw [genBinom_nat_cast] at this
            have : (a.choose r : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast ha_le
            linarith
          suffices hred : ∀ x' : ℝ, (a : ℝ) ≤ x' → x' ≤ (a : ℝ) + 1 →
              ((m₀ + 1 : ℕ) : ℝ) ≤ genBinom r x' → (kkShadow r (m₀ + 1) : ℝ) ≤ gFn r x' by
            rcases le_or_gt x ((a : ℝ) + 1) with hle1 | hgt1
            · exact hred x ha_le_x hle1 hm
            · have hm_lt' : ((m₀ + 1 : ℕ) : ℝ) ≤ genBinom r ((a : ℝ) + 1) := by
                rw [← Nat.cast_add_one, genBinom_nat_cast]
                exact_mod_cast ha_lt.le
              have hr_a1 : (r : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (by omega : r ≤ a + 1)
              exact le_trans (hred ((a : ℝ) + 1) (by linarith) le_rfl hm_lt')
                (gFn_mono (by omega) hr_a1 hgt1.le)
          intro x' hx_ge hx_le hm'
          set m' := m₀ + 1 - a.choose r
          have hm'_def : m₀ + 1 = a.choose r + m' := by omega
          have hm'_lt : m' < a.choose (r - 1) := by
            have hpa : (a + 1).choose r = a.choose (r - 1) + a.choose r := by
              cases r with
              | zero => omega
              | succ r' => simpa [Nat.add_comm] using Nat.choose_succ_succ a r'
            dsimp [m']; omega
          have hsh : kkShadow r (m₀ + 1) = a.choose (r - 1) + kkShadow (r - 1) m' := by
            cases r with
            | zero => omega
            | succ r' => rfl
          by_cases hm'0 : m' = 0
          · have hsh0 : kkShadow r (m₀ + 1) = a.choose (r - 1) := by
              rw [hsh, hm'0, kkShadow_zero_right, add_zero]
            rw [hsh0, ← genBinom_nat_cast a (r - 1)]
            have hgb_mono : genBinom (r - 1) (a : ℝ) ≤ genBinom (r - 1) x' := by
              rcases eq_or_lt_of_le hx_ge with rfl | hlt
              · exact le_rfl
              · exact (genBinom_strictMono (by omega) (by
                  have hrm1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r - 1 ≤ r)
                  have hra : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
                  linarith) hlt).le
            have hK := kkK_nonneg r
            have hgb_nn := genBinom_nonneg_of_ge (r := r - 1) (x := x') (by
              have : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
              have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r - 1 ≤ r)
              linarith)
            have hden : 0 < x' - (r : ℝ) + 1 := by
              have : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
              linarith
            have hfac : 1 ≤ 1 + kkK r / (x' - (r : ℝ) + 1) := by
              rw [le_add_iff_nonneg_right]; positivity
            have hg_ge : genBinom (r - 1) x' ≤ gFn r x' := by
              unfold gFn
              simpa using mul_le_mul_of_nonneg_left hfac hgb_nn
            exact le_trans hgb_mono hg_ge
          · have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero hm'0
            have ha_le_gb : genBinom r (a : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by
              rw [genBinom_nat_cast]; exact_mod_cast ha_le
            have hx_mem := intermediate_value_Icc hx_ge (continuous_genBinom r).continuousOn ⟨ha_le_gb, hm'⟩
            obtain ⟨y, ⟨hy_ge, hy_le⟩, hy_eq⟩ := hx_mem
            have hr_y : (r : ℝ) ≤ y := by
              have : (r : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
              linarith
            suffices h_at_y : (kkShadow r (m₀ + 1) : ℝ) ≤ gFn r y from
              le_trans h_at_y (gFn_mono (by omega) hr_y hy_le)
            set θ : ℝ := y - (a : ℝ)
            have hy_rw : y = (a : ℝ) + θ := by dsimp [θ]; ring
            have hθ0 : 0 ≤ θ := sub_nonneg.mpr hy_ge
            have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
            rw [hy_rw] at hy_eq ⊢
            rcases eq_or_lt_of_le ha_ge with har | har
            · rw [← har] at hm'_lt ha_le hm'_def hy_eq ⊢
              have ha_ch : r.choose r = 1 := Nat.choose_self r
              have hm'_lt' : m' < r := by
                have := hm'_lt
                rw [show r.choose (r - 1) = r by
                  cases r with | zero => omega | succ r' => simp] at this
                exact this
              have hm_eq' : m₀ + 1 = 1 + m' := by omega
              rw [hm_eq'] at hy_eq ⊢
              push_cast at hy_eq
              exact kruskal_katona_u1 hr4 hm'1 hm'_lt' hθ0 hθ1 hy_eq.ge hy_eq.le
            · set u := a - (r - 1)
              have hu2 : 2 ≤ u := by omega
              have hau : (a : ℝ) = ((r : ℝ) - 1) + (u : ℝ) := by
                have : a = (r - 1) + u := by omega
                have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
                have h1 : (a : ℝ) = ((r - 1 : ℕ) : ℝ) + (u : ℝ) := by exact_mod_cast this
                linarith
              have hm'_pos_real : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
              obtain ⟨z, hz_ge, hz_lt, hz_eq⟩ := genBinom_ivt (r := r - 1) (a := a) (m' := m') (by omega) (by omega) hm'1 hm'_lt
              have hih : (kkShadow (r - 1) m' : ℝ) ≤ gFn (r - 1) z :=
                ih (r - 1) (by omega) (by omega) hz_ge hz_eq.ge
              set v : ℝ := z - ((r - 2 : ℕ) : ℝ)
              have hz_rw : z = ((r - 2 : ℕ) : ℝ) + v := by dsimp [v]; ring
              have hv1 : 1 ≤ v := by
                have hcast : ((r - 1 : ℕ) : ℝ) - ((r - 2 : ℕ) : ℝ) = 1 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
                dsimp [v]; linarith
              have hv_lt_u1 : v < (u : ℝ) + 1 := by
                have hcast : (a : ℝ) - ((r - 2 : ℕ) : ℝ) = (u : ℝ) + 1 := by
                  have hrm2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
                  rw [hau, hrm2]; ring
                dsimp [v]; linarith
              have hv_pos : 0 < v := by linarith
              set R : ℝ := genBinom (r - 1) (a : ℝ) / (m' : ℝ)
              have hR_pos : 0 < R := by
                have hgb_pos : 0 < genBinom (r - 1) (a : ℝ) := by
                  rw [genBinom_nat_cast]; exact_mod_cast Nat.choose_pos (by omega)
                dsimp [R]; positivity
              have hR_prod : R = ∏ j ∈ Finset.range (r - 1), (((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ))) := by
                dsimp [R]; rw [← hz_eq]
                have hnum : genBinom (r - 1) (a : ℝ) =
                    (∏ j ∈ Finset.range (r - 1), ((a : ℝ) - (j : ℝ))) / (Nat.factorial (r - 1) : ℝ) := rfl
                have hden : genBinom (r - 1) z =
                    (∏ j ∈ Finset.range (r - 1), (z - (j : ℝ))) / (Nat.factorial (r - 1) : ℝ) := rfl
                rw [hnum, hden, div_div_div_cancel_right₀ (by positivity), ← Finset.prod_div_distrib]
                rw [← Finset.prod_range_reflect (fun j => ((u : ℝ) + 1 + (j : ℝ)) / (v + (j : ℝ))) (r - 1)]
                apply Finset.prod_congr rfl
                intro j hj
                have hj_lt : j < r - 1 := Finset.mem_range.mp hj
                have hj' : ((r - 1 - 1 - j : ℕ) : ℝ) = (r : ℝ) - 2 - (j : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
                  ring
                rw [hj']
                have ha_eq : (a : ℝ) - (j : ℝ) = (u : ℝ) + 1 + ((r : ℝ) - 2 - (j : ℝ)) := by rw [hau]; ring
                have hz_eq' : z - (j : ℝ) = v + ((r : ℝ) - 2 - (j : ℝ)) := by
                  have hrm2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
                  rw [hz_rw, hrm2]; ring
                rw [ha_eq, hz_eq']
              have h_choose_rel : (a.choose r : ℝ) = ((u : ℝ) / (r : ℝ)) * (a.choose (r - 1) : ℝ) := by
                have hr_eq : r = (r - 1) + 1 := by omega
                have hnat : r * a.choose r = (a - (r - 1)) * a.choose (r - 1) := by
                  have h1 := Nat.choose_succ_right_eq a (r - 1)
                  rw [← hr_eq] at h1
                  linarith
                have hreal : (r : ℝ) * (a.choose r : ℝ) = (u : ℝ) * (a.choose (r - 1) : ℝ) := by
                  exact_mod_cast hnat
                have hr_ne : (r : ℝ) ≠ 0 := by positivity
                field_simp; linarith
              have hprod_eq : ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) =
                  1 + (r : ℝ) / ((u : ℝ) * R) := by
                have hgb_rat := genBinom_ratio_prod r a (by omega) ha_ge θ
                have hprod_id' : ∏ j ∈ Finset.range r, (1 + θ / ((a : ℝ) - ((r : ℝ) - 1) + (j : ℝ))) =
                    ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) :=
                  Finset.prod_congr rfl fun j _ => by rw [hau]; ring_nf
                rw [hprod_id'] at hgb_rat
                rw [genBinom_nat_cast] at hgb_rat
                have hm_cast : ((m₀ + 1 : ℕ) : ℝ) = (a.choose r : ℝ) + (m' : ℝ) := by exact_mod_cast hm'_def
                rw [hy_eq, hm_cast] at hgb_rat
                have ha_pos : (0 : ℝ) < (a.choose r : ℝ) := by exact_mod_cast Nat.choose_pos ha_ge
                have hch_ne : (a.choose (r - 1) : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.choose_pos (by omega : r - 1 ≤ a)).ne'
                have hm'_eq_R : (m' : ℝ) = (a.choose (r - 1) : ℝ) / R := by
                  dsimp [R]; rw [genBinom_nat_cast]; field_simp [hch_ne, hm'_pos_real.ne']
                have hr_ne : (r : ℝ) ≠ 0 := by positivity
                have hu_ne : (u : ℝ) ≠ 0 := by positivity
                have hm_div : (m' : ℝ) / (a.choose r : ℝ) = (r : ℝ) / ((u : ℝ) * R) := by
                  rw [hm'_eq_R, h_choose_rel]
                  field_simp [hch_ne]
                have hdiv : ((a.choose r : ℝ) + (m' : ℝ)) / (a.choose r : ℝ) =
                    ∏ j ∈ Finset.range r, (1 + θ / ((u : ℝ) + (j : ℝ))) := by
                  rw [hgb_rat, mul_div_cancel_left₀ _ ha_pos.ne']
                rw [← hdiv, add_div, div_self ha_pos.ne', hm_div]
              have h_core : 0 ≤ ((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
                  ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2 := by
                rcases le_or_gt v (u : ℝ) with hvu | huv
                · exact kruskal_katona_caseA hr4 hu2 hv1 hvu hθ0 hprod_eq hR_prod
                · exact kruskal_katona_caseB hr4 hu2 huv.le hv_lt_u1.le hθ0 hprod_eq hR_prod
              have hg_r_eq : gFn r ((a : ℝ) + θ) =
                  (m' : ℝ) * ((u : ℝ) * R + (r : ℝ)) * ((u : ℝ) + θ + kkK r) / ((u : ℝ) + θ) ^ 2 := by
                unfold gFn
                have hden1 : (a : ℝ) + θ - (r : ℝ) + 1 = (u : ℝ) + θ := by rw [hau]; ring
                have hgs := genBinom_succ (r - 1) ((a : ℝ) + θ)
                have hr_eq : r = (r - 1) + 1 := by omega
                rw [← hr_eq] at hgs
                have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr_eq.symm
                have hcast2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
                rw [hcast, hcast2] at hgs
                have ha_th : (a : ℝ) + θ - ((r : ℝ) - 1) = (u : ℝ) + θ := by rw [hau]; ring
                rw [ha_th] at hgs
                have huθ_pos : 0 < (u : ℝ) + θ := by positivity
                have hgb_prev : genBinom (r - 1) ((a : ℝ) + θ) = (m' : ℝ) * ((u : ℝ) * R + (r : ℝ)) / ((u : ℝ) + θ) := by
                  rw [eq_div_iff huθ_pos.ne']
                  have h1 : genBinom (r - 1) ((a : ℝ) + θ) * ((u : ℝ) + θ) = (r : ℝ) * ((m₀ + 1 : ℕ) : ℝ) := by
                    have hr_ne : (r : ℝ) ≠ 0 := by positivity
                    rw [← hy_eq, hgs]
                    field_simp
                  rw [h1]
                  have hm_cast : ((m₀ + 1 : ℕ) : ℝ) = (a.choose r : ℝ) + (m' : ℝ) := by exact_mod_cast hm'_def
                  have ha_r_eq : (a.choose r : ℝ) = (m' : ℝ) * (u : ℝ) * R / (r : ℝ) := by
                    rw [h_choose_rel]
                    have hR_m : (a.choose (r - 1) : ℝ) = (m' : ℝ) * R := by
                      dsimp [R]; rw [genBinom_nat_cast]; field_simp
                    rw [hR_m]; ring
                  rw [hm_cast, ha_r_eq]
                  have hr_ne : (r : ℝ) ≠ 0 := by positivity
                  field_simp
                rw [hden1, hgb_prev]
                field_simp
              have hg_prev_eq : gFn (r - 1) z =
                  ((r : ℝ) - 1) * (m' : ℝ) * (v + kkK (r - 1)) / v ^ 2 := by
                unfold gFn
                have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                have hr2_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
                  rw [Nat.cast_sub (by omega)]; norm_num
                have hden1 : z - ((r - 1 : ℕ) : ℝ) + 1 = v := by
                  dsimp [v]; rw [hr1_cast, hr2_cast]; ring
                have hgs := genBinom_succ (r - 2) z
                have hr1_eq : r - 1 = (r - 2) + 1 := by omega
                rw [← hr1_eq] at hgs
                have hgb_prev : genBinom (r - 2) z = ((r : ℝ) - 1) * (m' : ℝ) / v := by
                  rw [eq_div_iff hv_pos.ne']
                  have hden2 : z - ((r - 2 : ℕ) : ℝ) = v := rfl
                  have hr2p1 : ((r - 2 : ℕ) : ℝ) + 1 = (r : ℝ) - 1 := by rw [hr2_cast]; ring
                  rw [hden2, hr2p1] at hgs
                  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
                  rw [← hz_eq, hgs]
                  field_simp
                have hsub2 : r - 1 - 1 = r - 2 := by omega
                rw [hsub2, hden1, hgb_prev]
                field_simp
              have hsh_cast : (kkShadow r (m₀ + 1) : ℝ) = (m' : ℝ) * R + (kkShadow (r - 1) m' : ℝ) := by
                have h1 : (kkShadow r (m₀ + 1) : ℝ) = (a.choose (r - 1) : ℝ) + (kkShadow (r - 1) m' : ℝ) := by
                  exact_mod_cast hsh
                have hR_m : (a.choose (r - 1) : ℝ) = (m' : ℝ) * R := by
                  dsimp [R]; rw [genBinom_nat_cast]; field_simp
                linarith
              have hsh_le : (kkShadow r (m₀ + 1) : ℝ) ≤
                  (m' : ℝ) * R + ((r : ℝ) - 1) * (m' : ℝ) * (v + kkK (r - 1)) / v ^ 2 := by
                rw [hsh_cast, ← hg_prev_eq]; linarith
              refine le_trans hsh_le ?_
              rw [hg_r_eq]
              have huθ_pos : 0 < (u : ℝ) + θ := by positivity
              rw [← sub_nonneg]
              have hdiff_id : (m' : ℝ) * ((u : ℝ) * R + (r : ℝ)) * ((u : ℝ) + θ + kkK r) / ((u : ℝ) + θ) ^ 2 -
                  ((m' : ℝ) * R + ((r : ℝ) - 1) * (m' : ℝ) * (v + kkK (r - 1)) / v ^ 2) =
                  ((m' : ℝ) / ((u : ℝ) + θ) ^ 2) *
                    (((kkK r - θ) * (u : ℝ) - θ ^ 2) * R + (r : ℝ) * ((u : ℝ) + θ + kkK r) -
                      ((r : ℝ) - 1) * (v + kkK (r - 1)) * (((u : ℝ) + θ) / v) ^ 2) := by
                have h1 : ((u : ℝ) + θ) ≠ 0 := huθ_pos.ne'
                have h2 : v ≠ 0 := hv_pos.ne'
                field_simp; ring
              rw [hdiff_id]
              exact mul_nonneg (by positivity) h_core


set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-! ## Section 6: Brenti Theorem B (Log-Concavity & Smyth Trace Bridge) -/

section TheoremBHelpers

inductive PolyExpr : Type
  | const (c : ℤ)
  | var0 | var1 | var2 | var3
  | add (a b : PolyExpr)
  | sub (a b : PolyExpr)
  | mul (a b : PolyExpr)
  | scale (c : ℤ) (a : PolyExpr)

@[inline] def kpConst (c : ℤ) : PolyExpr := .const c
@[inline] def kpV0 : PolyExpr := .var0
@[inline] def kpV1 : PolyExpr := .var1
@[inline] def kpV2 : PolyExpr := .var2
@[inline] def kpV3 : PolyExpr := .var3
@[inline] def kpAdd (a b : PolyExpr) : PolyExpr := .add a b
@[inline] def kpSub (a b : PolyExpr) : PolyExpr := .sub a b
@[inline] def kpMul (a b : PolyExpr) : PolyExpr := .mul a b
@[inline] def kpScale (c : ℤ) (a : PolyExpr) : PolyExpr := .scale c a

def PolyExpr.eval (x₀ x₁ x₂ x₃ : ℝ) : PolyExpr → ℝ
  | .const c => (c : ℝ)
  | .var0 => x₀ | .var1 => x₁ | .var2 => x₂ | .var3 => x₃
  | .add a b => a.eval x₀ x₁ x₂ x₃ + b.eval x₀ x₁ x₂ x₃
  | .sub a b => a.eval x₀ x₁ x₂ x₃ - b.eval x₀ x₁ x₂ x₃
  | .mul a b => a.eval x₀ x₁ x₂ x₃ * b.eval x₀ x₁ x₂ x₃
  | .scale c a => (c : ℝ) * a.eval x₀ x₁ x₂ x₃

def PolyExpr.evalK (K0 K1 K2 K3 : ℤ) : PolyExpr → ℤ
  | .const c => c
  | .var0 => K0 | .var1 => K1 | .var2 => K2 | .var3 => K3
  | .add a b => a.evalK K0 K1 K2 K3 + b.evalK K0 K1 K2 K3
  | .sub a b => a.evalK K0 K1 K2 K3 - b.evalK K0 K1 K2 K3
  | .mul a b => a.evalK K0 K1 K2 K3 * b.evalK K0 K1 K2 K3
  | .scale c a => c * a.evalK K0 K1 K2 K3

def PolyExpr.l1 : PolyExpr → ℕ
  | .const c => c.natAbs
  | .var0 | .var1 | .var2 | .var3 => 1
  | .add a b => a.l1 + b.l1
  | .sub a b => a.l1 + b.l1
  | .mul a b => a.l1 * b.l1
  | .scale c a => c.natAbs * a.l1

def PolyExpr.d0 : PolyExpr → ℕ
  | .var0 => 1 | .const _ | .var1 | .var2 | .var3 => 0
  | .add a b | .sub a b => max a.d0 b.d0
  | .mul a b => a.d0 + b.d0 | .scale _ a => a.d0

def PolyExpr.d1 : PolyExpr → ℕ
  | .var1 => 1 | .const _ | .var0 | .var2 | .var3 => 0
  | .add a b | .sub a b => max a.d1 b.d1
  | .mul a b => a.d1 + b.d1 | .scale _ a => a.d1

def PolyExpr.d2 : PolyExpr → ℕ
  | .var2 => 1 | .const _ | .var0 | .var1 | .var3 => 0
  | .add a b | .sub a b => max a.d2 b.d2
  | .mul a b => a.d2 + b.d2 | .scale _ a => a.d2

def PolyExpr.d3 : PolyExpr → ℕ
  | .var3 => 1 | .const _ | .var0 | .var1 | .var2 => 0
  | .add a b | .sub a b => max a.d3 b.d3
  | .mul a b => a.d3 + b.d3 | .scale _ a => a.d3

def checkTree (bits halfK : ℕ) : ℕ → ℕ → Bool
  | 0, n => Nat.blt n halfK
  | d + 1, n =>
    if Nat.blt n halfK then true
    else
      let shift := bits * (2 ^ d)
      let hi := Nat.shiftRight n shift
      let lo := n - Nat.shiftLeft hi shift
      checkTree bits halfK d lo && checkTree bits halfK d hi

def PolyExpr.checkKron (e : PolyExpr) : Bool :=
  let bits := Nat.log2 e.l1 + 2
  let halfK := 2 ^ (bits - 1)
  let D0 := e.d0 + 1
  let D1 := e.d1 + 1
  let D2 := e.d2 + 1
  let D3 := e.d3 + 1
  let N := D0 * D1 * D2 * D3
  let depth := Nat.log2 N + 1
  let K0 : ℤ := (2 : ℤ) ^ bits
  let K1 : ℤ := K0 ^ D0
  let K2 : ℤ := K1 ^ D1
  let K3 : ℤ := K2 ^ D2
  let z := e.evalK K0 K1 K2 K3
  match z with
  | .ofNat n => checkTree bits halfK depth n
  | .negSucc _ => false

abbrev MTerm := ℕ × ℕ × ℕ × ℕ × ℤ
abbrev MList := List MTerm

def PolyExpr.toMList : PolyExpr → MList
  | .const c => [(0, 0, 0, 0, c)]
  | .var0 => [(1, 0, 0, 0, 1)]
  | .var1 => [(0, 1, 0, 0, 1)]
  | .var2 => [(0, 0, 1, 0, 1)]
  | .var3 => [(0, 0, 0, 1, 1)]
  | .add a b => a.toMList ++ b.toMList
  | .sub a b => a.toMList ++ b.toMList.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, -t.2.2.2.2))
  | .scale s a => a.toMList.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, s * t.2.2.2.2))
  | .mul a b => a.toMList.flatMap (fun ta =>
      b.toMList.map (fun tb =>
        (ta.1 + tb.1, ta.2.1 + tb.2.1, ta.2.2.1 + tb.2.2.1, ta.2.2.2.1 + tb.2.2.2.1, ta.2.2.2.2 * tb.2.2.2.2)))

def mTermEval (x₀ x₁ x₂ x₃ : ℝ) (t : MTerm) : ℝ :=
  (t.2.2.2.2 : ℝ) * x₀ ^ t.1 * x₁ ^ t.2.1 * x₂ ^ t.2.2.1 * x₃ ^ t.2.2.2.1

def mListEval (x₀ x₁ x₂ x₃ : ℝ) (L : MList) : ℝ :=
  (L.map (mTermEval x₀ x₁ x₂ x₃)).sum

def mTermEvalK (K0 K1 K2 K3 : ℤ) (t : MTerm) : ℤ :=
  t.2.2.2.2 * K0 ^ t.1 * K1 ^ t.2.1 * K2 ^ t.2.2.1 * K3 ^ t.2.2.2.1

def mListEvalK (K0 K1 K2 K3 : ℤ) (L : MList) : ℤ :=
  (L.map (mTermEvalK K0 K1 K2 K3)).sum

lemma mListEval_append (x₀ x₁ x₂ x₃ : ℝ) (A B : MList) :
    mListEval x₀ x₁ x₂ x₃ (A ++ B) = mListEval x₀ x₁ x₂ x₃ A + mListEval x₀ x₁ x₂ x₃ B := by
  simp [mListEval, List.map_append, List.sum_append]

lemma mListEvalK_append (K0 K1 K2 K3 : ℤ) (A B : MList) :
    mListEvalK K0 K1 K2 K3 (A ++ B) = mListEvalK K0 K1 K2 K3 A + mListEvalK K0 K1 K2 K3 B := by
  simp [mListEvalK, List.map_append, List.sum_append]

lemma eval_toMList (x₀ x₁ x₂ x₃ : ℝ) : ∀ (e : PolyExpr),
    e.eval x₀ x₁ x₂ x₃ = mListEval x₀ x₁ x₂ x₃ e.toMList
  | .const c => by simp [PolyExpr.eval, PolyExpr.toMList, mListEval, mTermEval]
  | .var0 => by simp [PolyExpr.eval, PolyExpr.toMList, mListEval, mTermEval]
  | .var1 => by simp [PolyExpr.eval, PolyExpr.toMList, mListEval, mTermEval]
  | .var2 => by simp [PolyExpr.eval, PolyExpr.toMList, mListEval, mTermEval]
  | .var3 => by simp [PolyExpr.eval, PolyExpr.toMList, mListEval, mTermEval]
  | .add a b => by simp [PolyExpr.eval, PolyExpr.toMList, mListEval_append, eval_toMList]
  | .sub a b => by
    simp only [PolyExpr.eval, PolyExpr.toMList, mListEval_append, eval_toMList x₀ x₁ x₂ x₃ a,
      eval_toMList x₀ x₁ x₂ x₃ b, sub_eq_add_neg]
    congr 1
    induction b.toMList with
    | nil => simp [mListEval]
    | cons t ts ih =>
      simp only [List.map_cons, mListEval, List.sum_cons, mTermEval, Int.cast_neg] at ih ⊢
      linarith
  | .scale s a => by
    simp only [PolyExpr.eval, PolyExpr.toMList, eval_toMList x₀ x₁ x₂ x₃ a]
    induction a.toMList with
    | nil => simp [mListEval]
    | cons t ts ih =>
      simp only [List.map_cons, mListEval, List.sum_cons, mTermEval, Int.cast_mul] at ih ⊢
      rw [← ih]; ring
  | .mul a b => by
    simp only [PolyExpr.eval, PolyExpr.toMList, eval_toMList x₀ x₁ x₂ x₃ a, eval_toMList x₀ x₁ x₂ x₃ b]
    induction a.toMList with
    | nil => simp [mListEval]
    | cons ta tas ih =>
      simp only [List.flatMap_cons, mListEval_append]
      rw [← ih]
      have hterm : mListEval x₀ x₁ x₂ x₃ (b.toMList.map (fun tb =>
          (ta.1 + tb.1, ta.2.1 + tb.2.1, ta.2.2.1 + tb.2.2.1, ta.2.2.2.1 + tb.2.2.2.1, ta.2.2.2.2 * tb.2.2.2.2))) =
          mTermEval x₀ x₁ x₂ x₃ ta * mListEval x₀ x₁ x₂ x₃ b.toMList := by
        induction b.toMList with
        | nil => simp [mListEval]
        | cons tb tbs ihb =>
          simp only [List.map_cons, mListEval, List.sum_cons, mTermEval, pow_add, Int.cast_mul] at ihb ⊢
          rw [ihb]; ring
      rw [hterm]
      simp only [mListEval, List.map_cons, List.sum_cons]
      ring

lemma evalK_toMList (K0 K1 K2 K3 : ℤ) : ∀ (e : PolyExpr),
    e.evalK K0 K1 K2 K3 = mListEvalK K0 K1 K2 K3 e.toMList
  | .const c => by simp [PolyExpr.evalK, PolyExpr.toMList, mListEvalK, mTermEvalK]
  | .var0 => by simp [PolyExpr.evalK, PolyExpr.toMList, mListEvalK, mTermEvalK]
  | .var1 => by simp [PolyExpr.evalK, PolyExpr.toMList, mListEvalK, mTermEvalK]
  | .var2 => by simp [PolyExpr.evalK, PolyExpr.toMList, mListEvalK, mTermEvalK]
  | .var3 => by simp [PolyExpr.evalK, PolyExpr.toMList, mListEvalK, mTermEvalK]
  | .add a b => by simp [PolyExpr.evalK, PolyExpr.toMList, mListEvalK_append, evalK_toMList]
  | .sub a b => by
    simp only [PolyExpr.evalK, PolyExpr.toMList, mListEvalK_append, evalK_toMList K0 K1 K2 K3 a,
      evalK_toMList K0 K1 K2 K3 b, sub_eq_add_neg]
    congr 1
    induction b.toMList with
    | nil => simp [mListEvalK]
    | cons t ts ih =>
      simp only [List.map_cons, mListEvalK, List.sum_cons, mTermEvalK] at ih ⊢
      linarith
  | .scale s a => by
    simp only [PolyExpr.evalK, PolyExpr.toMList, evalK_toMList K0 K1 K2 K3 a]
    induction a.toMList with
    | nil => simp [mListEvalK]
    | cons t ts ih =>
      simp only [List.map_cons, mListEvalK, List.sum_cons, mTermEvalK] at ih ⊢
      rw [← ih]; ring
  | .mul a b => by
    simp only [PolyExpr.evalK, PolyExpr.toMList, evalK_toMList K0 K1 K2 K3 a, evalK_toMList K0 K1 K2 K3 b]
    induction a.toMList with
    | nil => simp [mListEvalK]
    | cons ta tas ih =>
      simp only [List.flatMap_cons, mListEvalK_append]
      rw [← ih]
      have hterm : mListEvalK K0 K1 K2 K3 (b.toMList.map (fun tb =>
          (ta.1 + tb.1, ta.2.1 + tb.2.1, ta.2.2.1 + tb.2.2.1, ta.2.2.2.1 + tb.2.2.2.1, ta.2.2.2.2 * tb.2.2.2.2))) =
          mTermEvalK K0 K1 K2 K3 ta * mListEvalK K0 K1 K2 K3 b.toMList := by
        induction b.toMList with
        | nil => simp [mListEvalK]
        | cons tb tbs ihb =>
          simp only [List.map_cons, mListEvalK, List.sum_cons, mTermEvalK, pow_add] at ihb ⊢
          rw [ihb]; ring
      rw [hterm]
      simp only [mListEvalK, List.map_cons, List.sum_cons]
      ring

def mListL1 (L : MList) : ℕ := (L.map (fun t => t.2.2.2.2.natAbs)).sum

lemma mListL1_le_l1 : ∀ (e : PolyExpr), mListL1 e.toMList ≤ e.l1
  | .const c => by simp [mListL1, PolyExpr.toMList, PolyExpr.l1]
  | .var0 | .var1 | .var2 | .var3 => by simp [mListL1, PolyExpr.toMList, PolyExpr.l1]
  | .add a b => by
    have ha := mListL1_le_l1 a; have hb := mListL1_le_l1 b
    simp [mListL1, PolyExpr.toMList, PolyExpr.l1, List.map_append, List.sum_append] at *; omega
  | .sub a b => by
    have ha := mListL1_le_l1 a; have hb := mListL1_le_l1 b
    have hneg : mListL1 (b.toMList.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, -t.2.2.2.2))) = mListL1 b.toMList := by
      induction b.toMList with
      | nil => simp [mListL1]
      | cons t ts ih => simp [mListL1] at ih ⊢; omega
    simp only [mListL1, PolyExpr.toMList, PolyExpr.l1, List.map_append, List.sum_append] at *
    have hsum : (List.map (fun t => t.2.2.2.2.natAbs) (List.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, -t.2.2.2.2)) b.toMList)).sum =
        (List.map (fun t => t.2.2.2.2.natAbs) b.toMList).sum := hneg
    rw [hsum]; omega
  | .scale s a => by
    have ha := mListL1_le_l1 a
    have hsc : mListL1 (a.toMList.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, s * t.2.2.2.2))) = s.natAbs * mListL1 a.toMList := by
      induction a.toMList with
      | nil => simp [mListL1]
      | cons t ts ih =>
        simp only [List.map_cons, mListL1, List.sum_cons, Int.natAbs_mul] at ih ⊢
        rw [ih]; ring
    simp only [PolyExpr.toMList, PolyExpr.l1, hsc]
    exact Nat.mul_le_mul_left _ ha
  | .mul a b => by
    have ha := mListL1_le_l1 a; have hb := mListL1_le_l1 b
    have hml : mListL1 (PolyExpr.mul a b).toMList = mListL1 a.toMList * mListL1 b.toMList := by
      simp only [PolyExpr.toMList]
      induction a.toMList with
      | nil => simp [mListL1]
      | cons ta tas ih =>
        simp only [List.flatMap_cons, mListL1, List.map_append, List.sum_append] at ih ⊢
        have h1 : (List.map (fun t => t.2.2.2.2.natAbs) (b.toMList.map (fun tb =>
            (ta.1 + tb.1, ta.2.1 + tb.2.1, ta.2.2.1 + tb.2.2.1, ta.2.2.2.1 + tb.2.2.2.1, ta.2.2.2.2 * tb.2.2.2.2)))).sum =
            ta.2.2.2.2.natAbs * mListL1 b.toMList := by
          induction b.toMList with
          | nil => simp [mListL1]
          | cons tb tbs ihb =>
            simp only [List.map_cons, mListL1, List.sum_cons, Int.natAbs_mul] at ihb ⊢
            rw [ihb]; ring
        rw [h1, ih]
        simp only [mListL1, List.map_cons, List.sum_cons]; ring
    rw [hml]; exact Nat.mul_le_mul ha hb

lemma toMList_deg_bounds : ∀ (e : PolyExpr) (t : MTerm), t ∈ e.toMList →
    t.1 ≤ e.d0 ∧ t.2.1 ≤ e.d1 ∧ t.2.2.1 ≤ e.d2 ∧ t.2.2.2.1 ≤ e.d3
  | .const c, t, ht => by simp [PolyExpr.toMList] at ht; subst ht; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]
  | .var0, t, ht => by simp [PolyExpr.toMList] at ht; subst ht; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]
  | .var1, t, ht => by simp [PolyExpr.toMList] at ht; subst ht; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]
  | .var2, t, ht => by simp [PolyExpr.toMList] at ht; subst ht; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]
  | .var3, t, ht => by simp [PolyExpr.toMList] at ht; subst ht; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]
  | .add a b, t, ht => by
    simp only [PolyExpr.toMList, List.mem_append] at ht
    rcases ht with ha | hb
    · have := toMList_deg_bounds a t ha; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]; omega
    · have := toMList_deg_bounds b t hb; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]; omega
  | .sub a b, t, ht => by
    simp only [PolyExpr.toMList, List.mem_append, List.mem_map] at ht
    rcases ht with ha | ⟨tb, htb, rfl⟩
    · have := toMList_deg_bounds a t ha; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]; omega
    · have := toMList_deg_bounds b tb htb; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]; omega
  | .scale s a, t, ht => by
    simp only [PolyExpr.toMList, List.mem_map] at ht
    rcases ht with ⟨ta, hta, rfl⟩
    have := toMList_deg_bounds a ta hta; simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]; omega
  | .mul a b, t, ht => by
    simp only [PolyExpr.toMList, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨ta, hta, tb, htb, rfl⟩
    have ha := toMList_deg_bounds a ta hta
    have hb := toMList_deg_bounds b tb htb
    simp [PolyExpr.d0, PolyExpr.d1, PolyExpr.d2, PolyExpr.d3]; omega

def mIdx (D0 D1 D2 : ℕ) (t : MTerm) : ℕ :=
  t.1 + D0 * (t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1))

def mUnpack (D0 D1 D2 : ℕ) (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (k % D0, (k / D0) % D1, (k / (D0 * D1)) % D2, k / (D0 * D1 * D2))

lemma mUnpack_mIdx {D0 D1 D2 : ℕ} (hD0 : 0 < D0) (hD1 : 0 < D1) (hD2 : 0 < D2) (t : MTerm)
    (h0 : t.1 < D0) (h1 : t.2.1 < D1) (h2 : t.2.2.1 < D2) :
    mUnpack D0 D1 D2 (mIdx D0 D1 D2 t) = (t.1, t.2.1, t.2.2.1, t.2.2.2.1) := by
  unfold mUnpack mIdx
  have hq0 : (t.1 + D0 * (t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1))) % D0 = t.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have hd0 : (t.1 + D0 * (t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1))) / D0 =
      t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1) := by
    rw [Nat.add_mul_div_left _ _ hD0, Nat.div_eq_of_lt h0, zero_add]
  have hq1 : (t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1)) % D1 = t.2.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hd1 : (t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1)) / D1 = t.2.2.1 + D2 * t.2.2.2.1 := by
    rw [Nat.add_mul_div_left _ _ hD1, Nat.div_eq_of_lt h1, zero_add]
  have hq2 : (t.2.2.1 + D2 * t.2.2.2.1) % D2 = t.2.2.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have hd2 : (t.2.2.1 + D2 * t.2.2.2.1) / D2 = t.2.2.2.1 := by
    rw [Nat.add_mul_div_left _ _ hD2, Nat.div_eq_of_lt h2, zero_add]
  have h1 : mIdx D0 D1 D2 t + 0 = mIdx D0 D1 D2 t := rfl
  simp only [hq0, ← Nat.div_div_eq_div_mul, hd0, hq1, hd1, hq2, hd2]

lemma mIdx_lt {D0 D1 D2 D3 : ℕ} (t : MTerm)
    (h0 : t.1 < D0) (h1 : t.2.1 < D1) (h2 : t.2.2.1 < D2) (h3 : t.2.2.2.1 < D3) :
    mIdx D0 D1 D2 t < D0 * D1 * D2 * D3 := by
  unfold mIdx
  have h3' : t.2.2.1 + D2 * t.2.2.2.1 < D2 * D3 := by
    calc t.2.2.1 + D2 * t.2.2.2.1 < D2 + D2 * t.2.2.2.1 := by omega
      _ = D2 * (t.2.2.2.1 + 1) := by ring
      _ ≤ D2 * D3 := Nat.mul_le_mul_left _ h3
  have h2' : t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1) < D1 * (D2 * D3) := by
    calc t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1) < D1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1) := by omega
      _ = D1 * ((t.2.2.1 + D2 * t.2.2.2.1) + 1) := by ring
      _ ≤ D1 * (D2 * D3) := Nat.mul_le_mul_left _ h3'
  calc t.1 + D0 * (t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1))
      < D0 + D0 * (t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1)) := by omega
    _ = D0 * ((t.2.1 + D1 * (t.2.2.1 + D2 * t.2.2.2.1)) + 1) := by ring
    _ ≤ D0 * (D1 * (D2 * D3)) := Nat.mul_le_mul_left _ h2'
    _ = D0 * D1 * D2 * D3 := by ring

def coeffAt (D0 D1 D2 : ℕ) : MList → ℕ → ℤ
  | [], _ => 0
  | t :: ts, k => (if mIdx D0 D1 D2 t = k then t.2.2.2.2 else 0) + coeffAt D0 D1 D2 ts k

lemma coeffAt_natAbs_le (D0 D1 D2 : ℕ) : ∀ (L : MList) (k : ℕ),
    (coeffAt D0 D1 D2 L k).natAbs ≤ mListL1 L
  | [], _ => by simp [coeffAt, mListL1]
  | t :: ts, k => by
    have ih := coeffAt_natAbs_le D0 D1 D2 ts k
    simp only [coeffAt, mListL1, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := Int.natAbs_add_le (if mIdx D0 D1 D2 t = k then t.2.2.2.2 else 0) (coeffAt D0 D1 D2 ts k)
    by_cases hc : mIdx D0 D1 D2 t = k
    · simp only [hc, ↓reduceIte] at h1; omega
    · simp only [hc, ↓reduceIte, Int.natAbs_zero, zero_add] at h1; omega

lemma mListEval_eq_sum (x₀ x₁ x₂ x₃ : ℝ) {D0 D1 D2 N : ℕ}
    (hD0 : 0 < D0) (hD1 : 0 < D1) (hD2 : 0 < D2) : ∀ (L : MList),
    (∀ t ∈ L, t.1 < D0 ∧ t.2.1 < D1 ∧ t.2.2.1 < D2 ∧ mIdx D0 D1 D2 t < N) →
    mListEval x₀ x₁ x₂ x₃ L = ∑ k ∈ Finset.range N,
      (coeffAt D0 D1 D2 L k : ℝ) *
        (x₀ ^ (mUnpack D0 D1 D2 k).1 * x₁ ^ (mUnpack D0 D1 D2 k).2.1 *
         x₂ ^ (mUnpack D0 D1 D2 k).2.2.1 * x₃ ^ (mUnpack D0 D1 D2 k).2.2.2)
  | [], _ => by simp [mListEval, coeffAt]
  | t :: ts, hL => by
    have ht := hL t (by simp)
    have hts := mListEval_eq_sum x₀ x₁ x₂ x₃ hD0 hD1 hD2 ts (fun u hu => hL u (by simp [hu]))
    simp only [mListEval, List.map_cons, List.sum_cons, coeffAt] at hts ⊢
    rw [hts]
    have hu := mUnpack_mIdx hD0 hD1 hD2 t ht.1 ht.2.1 ht.2.2.1
    have hkN : mIdx D0 D1 D2 t ∈ Finset.range N := Finset.mem_range.mpr ht.2.2.2
    have hsplit : ∑ k ∈ Finset.range N,
        (((if mIdx D0 D1 D2 t = k then t.2.2.2.2 else 0) + coeffAt D0 D1 D2 ts k : ℤ) : ℝ) *
          (x₀ ^ (mUnpack D0 D1 D2 k).1 * x₁ ^ (mUnpack D0 D1 D2 k).2.1 *
           x₂ ^ (mUnpack D0 D1 D2 k).2.2.1 * x₃ ^ (mUnpack D0 D1 D2 k).2.2.2) =
        ∑ k ∈ Finset.range N,
          (if mIdx D0 D1 D2 t = k then
            (t.2.2.2.2 : ℝ) * (x₀ ^ (mUnpack D0 D1 D2 k).1 * x₁ ^ (mUnpack D0 D1 D2 k).2.1 *
              x₂ ^ (mUnpack D0 D1 D2 k).2.2.1 * x₃ ^ (mUnpack D0 D1 D2 k).2.2.2)
          else 0) +
        ∑ k ∈ Finset.range N,
          (coeffAt D0 D1 D2 ts k : ℝ) *
            (x₀ ^ (mUnpack D0 D1 D2 k).1 * x₁ ^ (mUnpack D0 D1 D2 k).2.1 *
             x₂ ^ (mUnpack D0 D1 D2 k).2.2.1 * x₃ ^ (mUnpack D0 D1 D2 k).2.2.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · simp; ring
      · simp
    rw [hsplit, Finset.sum_ite_eq _ (mIdx D0 D1 D2 t)]; simp only [hkN, ↓reduceIte]; rw [hu]
    simp [mTermEval]; ring

lemma mListEvalK_eq_sum (K0 : ℤ) {D0 D1 D2 N : ℕ} : ∀ (L : MList),
    (∀ t ∈ L, mIdx D0 D1 D2 t < N) →
    mListEvalK K0 (K0 ^ D0) ((K0 ^ D0) ^ D1) (((K0 ^ D0) ^ D1) ^ D2) L =
      ∑ k ∈ Finset.range N, coeffAt D0 D1 D2 L k * K0 ^ k
  | [], _ => by simp [mListEvalK, coeffAt]
  | t :: ts, hL => by
    have ht := hL t (by simp)
    have hts := mListEvalK_eq_sum K0 ts (fun u hu => hL u (by simp [hu]))
    simp only [mListEvalK, List.map_cons, List.sum_cons, coeffAt] at hts ⊢
    rw [hts]
    have hpow : mTermEvalK K0 (K0 ^ D0) ((K0 ^ D0) ^ D1) (((K0 ^ D0) ^ D1) ^ D2) t =
        t.2.2.2.2 * K0 ^ (mIdx D0 D1 D2 t) := by
      unfold mTermEvalK mIdx
      simp only [← pow_mul, pow_add]
      ring
    have hkN : mIdx D0 D1 D2 t ∈ Finset.range N := Finset.mem_range.mpr ht
    have hsplit : ∑ k ∈ Finset.range N,
        ((if mIdx D0 D1 D2 t = k then t.2.2.2.2 else 0) + coeffAt D0 D1 D2 ts k) * K0 ^ k =
        (∑ k ∈ Finset.range N, if mIdx D0 D1 D2 t = k then t.2.2.2.2 * K0 ^ k else 0) +
        ∑ k ∈ Finset.range N, coeffAt D0 D1 D2 ts k * K0 ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq _ (mIdx D0 D1 D2 t)]; simp only [hkN, ↓reduceIte, hpow]

lemma checkTree_sound (bits halfK : ℕ) (hhalf : 0 < halfK) : ∀ (d n : ℕ), checkTree bits halfK d n = true →
    ∃ f : ℕ → ℕ, (∀ k, f k < halfK) ∧
      (n : ℤ) = ∑ k ∈ Finset.range (2 ^ d), (f k : ℤ) * (((2 : ℤ) ^ bits) ^ k)
  | 0, n, h => by
    unfold checkTree at h
    have hn : n < halfK := by simpa using h
    refine ⟨fun _ => n, fun _ => hn, ?_⟩
    simp
  | d + 1, n, h => by
    unfold checkTree at h
    by_cases hlt : Nat.blt n halfK = true
    · have hn : n < halfK := by simpa using hlt
      refine ⟨fun k => if k = 0 then n else 0, fun k => by dsimp only; split_ifs <;> assumption, ?_⟩
      have hne : 0 < 2 ^ (d + 1) := by positivity
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hne)]
      simp only [ite_true, pow_zero, mul_one]
      have hz : ∑ x ∈ (Finset.range (2 ^ (d + 1))).erase 0, ((if x = 0 then n else 0 : ℕ) : ℤ) * ((2 : ℤ) ^ bits) ^ x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [hx0]
      omega
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      set shift := bits * 2 ^ d
      set hi := Nat.shiftRight n shift
      set lo := n - Nat.shiftLeft hi shift
      rcases checkTree_sound bits halfK hhalf d lo h.1 with ⟨flo, hflo_lt, hflo_eq⟩
      rcases checkTree_sound bits halfK hhalf d hi h.2 with ⟨fhi, hfhi_lt, hfhi_eq⟩
      have hdiv : hi = n / 2 ^ shift := Nat.shiftRight_eq_div_pow n shift
      have hmul : hi <<< shift = hi * 2 ^ shift := Nat.shiftLeft_eq hi shift
      have hn_eq : n = lo + hi * 2 ^ shift := by
        dsimp [lo]; rw [hmul, hdiv]
        exact (Nat.sub_add_cancel (Nat.div_mul_le_self n (2 ^ shift))).symm
      have hpow_shift : ((2 ^ shift : ℕ) : ℤ) = ((2 : ℤ) ^ bits) ^ (2 ^ d) := by
        push_cast [shift]
        rw [← pow_mul]
      refine ⟨fun k => if k < 2 ^ d then flo k else fhi (k - 2 ^ d), ?_, ?_⟩
      · intro k; dsimp only; split_ifs
        · exact hflo_lt k
        · exact hfhi_lt _
      · have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        rw [h2d, Finset.sum_range_add]
        have s1 : ∑ x ∈ Finset.range (2 ^ d),
            ((if x < 2 ^ d then flo x else fhi (x - 2 ^ d) : ℕ) : ℤ) * ((2 : ℤ) ^ bits) ^ x =
            ∑ x ∈ Finset.range (2 ^ d), (flo x : ℤ) * ((2 : ℤ) ^ bits) ^ x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxr : x < 2 ^ d := Finset.mem_range.mp hx
          split_ifs
          rfl
        have s2 : ∑ x ∈ Finset.range (2 ^ d),
            ((if 2 ^ d + x < 2 ^ d then flo (2 ^ d + x) else fhi (2 ^ d + x - 2 ^ d) : ℕ) : ℤ) *
              ((2 : ℤ) ^ bits) ^ (2 ^ d + x) =
            (∑ x ∈ Finset.range (2 ^ d), (fhi x : ℤ) * ((2 : ℤ) ^ bits) ^ x) * ((2 : ℤ) ^ bits) ^ (2 ^ d) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hnot : ¬ (2 ^ d + x < 2 ^ d) := by omega
          split_ifs
          have hsub : 2 ^ d + x - 2 ^ d = x := by omega
          rw [hsub, pow_add]; ring
        rw [s1, s2, ← hflo_eq, ← hfhi_eq, ← hpow_shift]
        exact_mod_cast hn_eq

lemma base_repr_unique (K : ℤ) (hK : 0 < K) : ∀ (M : ℕ) (a : ℕ → ℤ),
    (∀ k < M, |a k| < K) →
    ∑ k ∈ Finset.range M, a k * K ^ k = 0 →
    ∀ k < M, a k = 0
  | 0, _, _, _, k, hk => by omega
  | M + 1, a, ha, hsum, k, hk => by
    have hsplit : ∑ j ∈ Finset.range (M + 1), a j * K ^ j =
        a 0 + K * ∑ j ∈ Finset.range M, a (j + 1) * K ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit] at hsum
    have hdvd : K ∣ a 0 := by
      refine ⟨-∑ j ∈ Finset.range M, a (j + 1) * K ^ j, ?_⟩
      linarith
    have ha0_lt : |a 0| < K := ha 0 (by omega)
    have ha0 : a 0 = 0 := by
      rcases hdvd with ⟨q, hq⟩
      have : |q| * K < 1 * K := by
        have : |a 0| = |q| * K := by rw [hq, abs_mul, abs_of_pos hK]; ring
        linarith
      have hq0 : |q| = 0 := by
        have hlt1 : |q| < 1 := lt_of_mul_lt_mul_right this hK.le
        have hnn : 0 ≤ |q| := abs_nonneg q
        omega
      rw [abs_eq_zero.mp hq0, mul_zero] at hq
      exact hq
    have hsum' : ∑ j ∈ Finset.range M, a (j + 1) * K ^ j = 0 := by
      rw [ha0, zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hK.ne'
    have ih := base_repr_unique K hK M (fun j => a (j + 1)) (fun j hj => ha (j + 1) (by omega)) hsum'
    cases k with
    | zero => exact ha0
    | succ j => exact ih j (by omega)

lemma PolyExpr.eval_nonneg_of_checkKron {x₀ x₁ x₂ x₃ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (e : PolyExpr) (hc : e.checkKron = true) :
    0 ≤ e.eval x₀ x₁ x₂ x₃ := by
  unfold PolyExpr.checkKron at hc
  dsimp only at hc
  set bits := Nat.log2 e.l1 + 2
  set halfK := 2 ^ (bits - 1)
  have hbits_sub : bits - 1 = Nat.log2 e.l1 + 1 := rfl
  have hl1_lt : e.l1 < halfK := by
    dsimp [halfK]; rw [hbits_sub, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) e.l1
  have hhalf_pos : 0 < halfK := by dsimp [halfK]; positivity
  set D0 := e.d0 + 1
  set D1 := e.d1 + 1
  set D2 := e.d2 + 1
  set D3 := e.d3 + 1
  set N := D0 * D1 * D2 * D3
  set depth := Nat.log2 N + 1
  set K0 : ℤ := (2 : ℤ) ^ bits
  set K1 : ℤ := K0 ^ D0
  set K2 : ℤ := K1 ^ D1
  set K3 : ℤ := K2 ^ D2
  have hD0 : 0 < D0 := by positivity
  have hD1 : 0 < D1 := by positivity
  have hD2 : 0 < D2 := by positivity
  have hN_lt : N < 2 ^ depth := by
    dsimp [depth]; rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  cases hz : e.evalK K0 K1 K2 K3 with
  | negSucc m => simp [hz] at hc
  | ofNat n =>
    simp only [hz] at hc
    rcases checkTree_sound bits halfK hhalf_pos depth n hc with ⟨f, hf_lt, hf_eq⟩
    have h_all : ∀ t ∈ e.toMList, t.1 < D0 ∧ t.2.1 < D1 ∧ t.2.2.1 < D2 ∧ mIdx D0 D1 D2 t < N := by
      intro t ht
      have hb := toMList_deg_bounds e t ht
      refine ⟨by omega, by omega, by omega, mIdx_lt t (by omega) (by omega) (by omega) (by omega)⟩
    have heval_sum := mListEval_eq_sum x₀ x₁ x₂ x₃ hD0 hD1 hD2 e.toMList h_all
    have hevalK_sum := mListEvalK_eq_sum K0 e.toMList (fun t ht => (h_all t ht).2.2.2)
    rw [← evalK_toMList, hz] at hevalK_sum
    let c_pad : ℕ → ℤ := fun k => if k < N then coeffAt D0 D1 D2 e.toMList k else 0
    have hpad_sum : ∑ k ∈ Finset.range (2 ^ depth), c_pad k * K0 ^ k =
        ∑ k ∈ Finset.range N, coeffAt D0 D1 D2 e.toMList k * K0 ^ k := by
      rw [← Finset.sum_subset (Finset.range_mono hN_lt.le)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp [c_pad, Finset.mem_range.mp hk]
      · intro k _ hkN
        simp [c_pad, Finset.mem_range.not.mp hkN]
    have hdiff_zero : ∑ k ∈ Finset.range (2 ^ depth), ((f k : ℤ) - c_pad k) * K0 ^ k = 0 := by
      have : ∑ k ∈ Finset.range (2 ^ depth), ((f k : ℤ) - c_pad k) * K0 ^ k =
          (∑ k ∈ Finset.range (2 ^ depth), (f k : ℤ) * K0 ^ k) -
          ∑ k ∈ Finset.range (2 ^ depth), c_pad k * K0 ^ k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, ← hf_eq, hpad_sum, ← hevalK_sum]; simp
    have hK0_eq : K0 = 2 * (halfK : ℤ) := by
      have hb : bits = (bits - 1) + 1 := rfl
      dsimp [K0, halfK]
      rw [hb, pow_succ']; push_cast; ring
    have hbound : ∀ k < 2 ^ depth, |(f k : ℤ) - c_pad k| < K0 := by
      intro k _
      have hfk : (0 : ℤ) ≤ (f k : ℤ) ∧ (f k : ℤ) < (halfK : ℤ) := ⟨by positivity, by exact_mod_cast hf_lt k⟩
      have hck : |c_pad k| < (halfK : ℤ) := by
        dsimp [c_pad]
        split_ifs
        · have hnat := coeffAt_natAbs_le D0 D1 D2 e.toMList k
          have hl := mListL1_le_l1 e
          have hlt_nat : (coeffAt D0 D1 D2 e.toMList k).natAbs < halfK := by omega
          have habs : |coeffAt D0 D1 D2 e.toMList k| = ((coeffAt D0 D1 D2 e.toMList k).natAbs : ℤ) :=
            Int.abs_eq_natAbs _
          rw [habs]
          exact_mod_cast hlt_nat
        · exact_mod_cast hhalf_pos
      rw [abs_lt] at hck ⊢
      omega
    have huniq := base_repr_unique K0 (by positivity) (2 ^ depth)
      (fun k => (f k : ℤ) - c_pad k) hbound hdiff_zero
    rw [eval_toMList, heval_sum]
    refine Finset.sum_nonneg fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hkd : k < 2 ^ depth := lt_trans hkN hN_lt
    have heq0 := huniq k hkd
    have hc_eq : coeffAt D0 D1 D2 e.toMList k = (f k : ℤ) := by
      have : c_pad k = (f k : ℤ) := by linarith
      simpa [c_pad, hkN] using this
    rw [hc_eq]
    positivity

@[simp] lemma eval_kpConst (x₀ x₁ x₂ x₃ : ℝ) (c : ℤ) :
    (kpConst c).eval x₀ x₁ x₂ x₃ = (c : ℝ) := rfl
@[simp] lemma eval_kpV0 (x₀ x₁ x₂ x₃ : ℝ) : (kpV0).eval x₀ x₁ x₂ x₃ = x₀ := rfl
@[simp] lemma eval_kpV1 (x₀ x₁ x₂ x₃ : ℝ) : (kpV1).eval x₀ x₁ x₂ x₃ = x₁ := rfl
@[simp] lemma eval_kpV2 (x₀ x₁ x₂ x₃ : ℝ) : (kpV2).eval x₀ x₁ x₂ x₃ = x₂ := rfl
@[simp] lemma eval_kpV3 (x₀ x₁ x₂ x₃ : ℝ) : (kpV3).eval x₀ x₁ x₂ x₃ = x₃ := rfl
@[simp] lemma eval_kpAdd (x₀ x₁ x₂ x₃ : ℝ) (p q : PolyExpr) :
    (kpAdd p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ + q.eval x₀ x₁ x₂ x₃ := rfl
@[simp] lemma eval_kpSub (x₀ x₁ x₂ x₃ : ℝ) (p q : PolyExpr) :
    (kpSub p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ - q.eval x₀ x₁ x₂ x₃ := rfl
@[simp] lemma eval_kpMul (x₀ x₁ x₂ x₃ : ℝ) (p q : PolyExpr) :
    (kpMul p q).eval x₀ x₁ x₂ x₃ = p.eval x₀ x₁ x₂ x₃ * q.eval x₀ x₁ x₂ x₃ := rfl
@[simp] lemma eval_kpScale (x₀ x₁ x₂ x₃ : ℝ) (c : ℤ) (p : PolyExpr) :
    (kpScale c p).eval x₀ x₁ x₂ x₃ = (c : ℝ) * p.eval x₀ x₁ x₂ x₃ := rfl

lemma kkShadow_le_mul : ∀ (r n : ℕ), kkShadow r n ≤ r * n
  | 0, _ => by simp [kkShadow_zero_left]
  | 1, n => by
    cases n with
    | zero => simp [kkShadow_zero_right]
    | succ m => rw [kkShadow_one _ (by omega)]; omega
  | r + 2, n => by
    cases n with
    | zero => simp [kkShadow_zero_right]
    | succ m =>
      have hspec := kkMaxA_spec (r := r + 2) (m := m + 1) (by omega) (by omega)
      set a := kkMaxA (r + 2) (m + 1)
      rcases hspec with ⟨ha_ge, ha_le, _⟩
      have hsh : kkShadow (r + 2) (m + 1) = a.choose (r + 1) + kkShadow (r + 1) (m + 1 - a.choose (r + 2)) := rfl
      have hch_le : a.choose (r + 1) ≤ (r + 2) * a.choose (r + 2) := by
        have hrel := Nat.choose_succ_right_eq a (r + 1)
        rcases eq_or_lt_of_le ha_ge with ha_eq | hgt
        · rw [← ha_eq]; simp
        · have h2 : 2 ≤ a - (r + 1) := by omega
          calc a.choose (r + 1) ≤ (a - (r + 1)) * a.choose (r + 1) := Nat.le_mul_of_pos_left _ (by omega)
            _ = a.choose (r + 2) * (r + 2) := by rw [Nat.mul_comm, hrel]
            _ = (r + 2) * a.choose (r + 2) := Nat.mul_comm _ _
      have hrem_le : kkShadow (r + 1) (m + 1 - a.choose (r + 2)) ≤ (r + 1) * (m + 1 - a.choose (r + 2)) :=
        kkShadow_le_mul (r + 1) (m + 1 - a.choose (r + 2))
      have hrem_le2 : (r + 1) * (m + 1 - a.choose (r + 2)) ≤ (r + 2) * (m + 1 - a.choose (r + 2)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h_sum : a.choose (r + 2) + (m + 1 - a.choose (r + 2)) = m + 1 := by omega
      calc kkShadow (r + 2) (m + 1)
          = a.choose (r + 1) + kkShadow (r + 1) (m + 1 - a.choose (r + 2)) := hsh
        _ ≤ (r + 2) * a.choose (r + 2) + (r + 2) * (m + 1 - a.choose (r + 2)) := by omega
        _ = (r + 2) * (a.choose (r + 2) + (m + 1 - a.choose (r + 2))) := by ring
        _ = (r + 2) * (m + 1) := by rw [h_sum]

lemma log_164_ge : (494 : ℝ) / 1000 ≤ Real.log ((164 : ℝ) / 100) := by
  have h1 : (164 : ℝ) / 100 = (1 + 1 / 9 : ℝ) ^ 4 * (1 + 19001 / 250000) := by norm_num
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have ha := log_one_add_ge (show (0 : ℝ) ≤ 1 / 9 by norm_num)
  have hb := log_one_add_ge (show (0 : ℝ) ≤ 19001 / 250000 by norm_num)
  norm_num at ha hb
  linarith

end TheoremBHelpers

section TheoremBCore

lemma thmB_inv_mul_prod_eq {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {t w1 : ℝ} (ht : 0 < t) :
    genBinom (r - 1) ((r : ℝ) - 1 + w1) /
        (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) =
      ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) := by
  have h1 : genBinom (r - 1) ((r : ℝ) - 1 + w1) =
      (∏ j ∈ Finset.range (r - 1), (w1 + 1 + (j : ℝ))) / (Nat.factorial (r - 1) : ℝ) := by
    unfold genBinom
    congr 1
    rw [← Finset.prod_range_reflect (fun j => ((r : ℝ) - 1 + w1 - (j : ℝ))) (r - 1)]
    apply Finset.prod_congr rfl
    intro j hj
    have hj_lt : j < r - 1 := Finset.mem_range.mp hj
    have hcast : ((r - 1 - 1 - j : ℕ) : ℝ) = (r : ℝ) - 2 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hcast]; ring
  have h2 : ((m + r - 1).choose (r - 1) : ℝ) =
      (∏ j ∈ Finset.range (r - 1), ((m : ℝ) + 1 + (j : ℝ))) / (Nat.factorial (r - 1) : ℝ) := by
    rw [← genBinom_nat_cast (m + r - 1) (r - 1)]
    unfold genBinom
    congr 1
    rw [← Finset.prod_range_reflect (fun j => (((m + r - 1 : ℕ) : ℝ) - (j : ℝ))) (r - 1)]
    apply Finset.prod_congr rfl
    intro j hj
    have hj_lt : j < r - 1 := Finset.mem_range.mp hj
    have hmr : ((m + r - 1 : ℕ) : ℝ) = (m : ℝ) + (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hcast : ((r - 1 - 1 - j : ℕ) : ℝ) = (r : ℝ) - 2 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hmr, hcast]; ring
  have hfac_ne : (Nat.factorial (r - 1) : ℝ) ≠ 0 := by positivity
  have hprod_den_ne : (∏ j ∈ Finset.range (r - 1), ((m : ℝ) + 1 + (j : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    positivity
  have hpow : t ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), t := by
    rw [Finset.prod_const, Finset.card_range]
  have h1_rw : (∏ j ∈ Finset.range (r - 1), (w1 + 1 + (j : ℝ))) / ((r - 1).factorial : ℝ) /
      (((∏ j ∈ Finset.range (r - 1), ((m : ℝ) + 1 + (j : ℝ))) / ((r - 1).factorial : ℝ)) * t ^ (r - 1)) =
      (∏ j ∈ Finset.range (r - 1), (w1 + 1 + (j : ℝ))) /
        ((∏ j ∈ Finset.range (r - 1), ((m : ℝ) + 1 + (j : ℝ))) * t ^ (r - 1)) := by
    field_simp [hfac_ne, hprod_den_ne, ht.ne']
  rw [h1, h2, h1_rw, hpow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

lemma thmB_sum_recip_ub {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (r - 1), (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) ≤
      ((r : ℝ) - 1) * (2 * (m : ℝ) + (r : ℝ)) /
        (2 * ((m : ℝ) + 1) * ((m : ℝ) + (r : ℝ) - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h_pair : ∀ j ∈ Finset.range (r - 1),
      (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) +
        (1 : ℝ) / ((m : ℝ) + 1 + ((r - 1 - 1 - j : ℕ) : ℝ)) ≤
      (2 * (m : ℝ) + (r : ℝ)) / (((m : ℝ) + 1) * ((m : ℝ) + (r : ℝ) - 1)) := by
    intro j hj
    have hj_lt : j < r - 1 := Finset.mem_range.mp hj
    have hcast : ((r - 1 - 1 - j : ℕ) : ℝ) = (r : ℝ) - 2 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hcast]
    set x : ℝ := (m : ℝ) + 1 + (j : ℝ)
    set y : ℝ := (m : ℝ) + (r : ℝ) - 1 - (j : ℝ)
    have hxy_eq : (m : ℝ) + 1 + ((r : ℝ) - 2 - (j : ℝ)) = y := by dsimp [y]; ring
    rw [hxy_eq]
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hy_pos : 0 < y := by
      have hcast1 : ((j + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ r - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcast1
      push_cast at hcast1
      dsimp [y]; linarith
    have hxy_sum : x + y = 2 * (m : ℝ) + (r : ℝ) := by dsimp [x, y]; ring
    have ha_pos : 0 < (m : ℝ) + 1 := by positivity
    have hb_pos : 0 < (m : ℝ) + (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hxy_ge : ((m : ℝ) + 1) * ((m : ℝ) + (r : ℝ) - 1) ≤ x * y := by
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      have hj2 : (0 : ℝ) ≤ (r : ℝ) - 2 - (j : ℝ) := by
        have hcast2 : ((j + 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ r)
        push_cast at hcast2
        linarith
      have hdiff : x * y - ((m : ℝ) + 1) * ((m : ℝ) + (r : ℝ) - 1) = (j : ℝ) * ((r : ℝ) - 2 - (j : ℝ)) := by
        dsimp [x, y]; ring
      nlinarith
    rw [one_div_add_one_div hx_pos.ne' hy_pos.ne', hxy_sum]
    rw [div_le_div_iff₀ (mul_pos hx_pos hy_pos) (mul_pos ha_pos hb_pos)]
    exact mul_le_mul_of_nonneg_left hxy_ge (by positivity)
  have hsum_eq : 2 * ∑ j ∈ Finset.range (r - 1), (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) =
      ∑ j ∈ Finset.range (r - 1),
        ((1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) +
          (1 : ℝ) / ((m : ℝ) + 1 + ((r - 1 - 1 - j : ℕ) : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ))) (r - 1)]
    ring
  have hsum_le := Finset.sum_le_sum h_pair
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hrm1_cast] at hsum_le
  rw [← hsum_eq] at hsum_le
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmr1_ne : (m : ℝ) + (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmul2 : ((r : ℝ) - 1) * ((2 * (m : ℝ) + (r : ℝ)) / (((m : ℝ) + 1) * ((m : ℝ) + (r : ℝ) - 1))) =
      2 * (((r : ℝ) - 1) * (2 * (m : ℝ) + (r : ℝ)) / (2 * ((m : ℝ) + 1) * ((m : ℝ) + (r : ℝ) - 1))) := by
    field_simp [hm1_ne, hmr1_ne]
  linarith

lemma thmB_sum_recip_lb {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ)) ≤
      ∑ j ∈ Finset.range (r - 1), (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h_pair : ∀ j ∈ Finset.range (r - 1),
      4 / (2 * (m : ℝ) + (r : ℝ)) ≤
        (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) +
          (1 : ℝ) / ((m : ℝ) + 1 + ((r - 1 - 1 - j : ℕ) : ℝ)) := by
    intro j hj
    have hj_lt : j < r - 1 := Finset.mem_range.mp hj
    have hcast : ((r - 1 - 1 - j : ℕ) : ℝ) = (r : ℝ) - 2 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hcast]
    set x : ℝ := (m : ℝ) + 1 + (j : ℝ)
    set y : ℝ := (m : ℝ) + (r : ℝ) - 1 - (j : ℝ)
    have hxy_eq : (m : ℝ) + 1 + ((r : ℝ) - 2 - (j : ℝ)) = y := by dsimp [y]; ring
    rw [hxy_eq]
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hy_pos : 0 < y := by
      have hcast1 : ((j + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ r - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcast1
      push_cast at hcast1
      dsimp [y]; linarith
    have hxy_sum : x + y = 2 * (m : ℝ) + (r : ℝ) := by dsimp [x, y]; ring
    rw [one_div_add_one_div hx_pos.ne' hy_pos.ne', hxy_sum]
    rw [div_le_div_iff₀ (by positivity) (mul_pos hx_pos hy_pos)]
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_eq : 2 * ∑ j ∈ Finset.range (r - 1), (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) =
      ∑ j ∈ Finset.range (r - 1),
        ((1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ)) +
          (1 : ℝ) / ((m : ℝ) + 1 + ((r - 1 - 1 - j : ℕ) : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ))) (r - 1)]
    ring
  have hsum_ge := Finset.sum_le_sum h_pair
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
  have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hrm1_cast, ← hsum_eq] at hsum_ge
  have hmul2 : ((r : ℝ) - 1) * (4 / (2 * (m : ℝ) + (r : ℝ))) =
      2 * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ))) := by ring
  linarith

lemma thmB_log_prod_ub_core {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {t w1 : ℝ}
    (ht : 0 < t) (hw1 : 0 < w1) :
    Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) ≤
      ((w1 - (m : ℝ)) / t) * (∑ j ∈ Finset.range (r - 1), (1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ))) -
        ((r : ℝ) - 1) * (t - 1) / t := by
  have h_pos : ∀ j ∈ Finset.range (r - 1),
      ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≠ 0 := by
    intro j _; positivity
  rw [Real.log_prod (fun j hj => h_pos j hj)]
  have h_pt : ∀ j ∈ Finset.range (r - 1),
      Real.log ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
        ((w1 - (m : ℝ)) / t) * ((1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ))) - (t - 1) / t := by
    intro j _
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 + (j : ℝ) := by positivity
    have hfj_pos : 0 < (w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hfj_pos
    have hid : (w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))) - 1 =
        ((w1 - (m : ℝ)) / t) * ((1 : ℝ) / ((m : ℝ) + 1 + (j : ℝ))) - (t - 1) / t := by
      field_simp; ring
    linarith
  have hsum := Finset.sum_le_sum h_pt
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hrm1_cast] at hsum
  have h_assoc : ((r : ℝ) - 1) * ((t - 1) / t) = ((r : ℝ) - 1) * (t - 1) / t := by ring
  linarith

lemma thmB_log_prod_ub_trap {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {t w1 : ℝ}
    (ht : 0 < t) (hw1 : 0 < w1) (hwm : (m : ℝ) ≤ w1) :
    Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) ≤
      ((w1 - (m : ℝ)) / t) *
          (((r : ℝ) - 1) * (2 * (m : ℝ) + (r : ℝ)) / (2 * ((m : ℝ) + 1) * ((m : ℝ) + (r : ℝ) - 1))) -
        ((r : ℝ) - 1) * (t - 1) / t := by
  have hc := thmB_log_prod_ub_core hr hm ht hw1
  have hub := mul_le_mul_of_nonneg_left (thmB_sum_recip_ub hr hm) (div_nonneg (sub_nonneg.mpr hwm) ht.le)
  linarith

lemma thmB_log_prod_ub_jens {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {t w1 : ℝ}
    (ht : 0 < t) (hw1 : 0 < w1) (hwm : w1 ≤ (m : ℝ)) :
    Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) ≤
      ((w1 - (m : ℝ)) / t) * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ))) -
        ((r : ℝ) - 1) * (t - 1) / t := by
  have hc := thmB_log_prod_ub_core hr hm ht hw1
  have hwm0 : (w1 - (m : ℝ)) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hwm) ht.le
  have hlb := mul_le_mul_of_nonpos_left (thmB_sum_recip_lb hr hm) hwm0
  linarith

lemma thmB_log1p_ub {lf : ℝ} (hlf : 1 ≤ lf) :
    Real.log lf ≤ (lf - 1) * (lf + 5) / (4 * lf + 2) := by
  have h := log_one_add_le (sub_nonneg.mpr hlf)
  have h1 : 1 + (lf - 1) = lf := by ring
  have h2 : (lf - 1) * (6 + (lf - 1)) / (6 + 4 * (lf - 1)) = (lf - 1) * (lf + 5) / (4 * lf + 2) := by ring
  rw [h1, h2] at h
  exact h

lemma thmB_of_log_ineq {P lf B : ℝ} (hP : 0 < P) (hlf : 0 < lf) (hB : 0 < B)
    (hlog : Real.log P + Real.log lf ≤ Real.log B) :
    P * lf ≤ B := by
  rw [← Real.log_mul hP.ne' hlf.ne', Real.log_le_log_iff (mul_pos hP hlf) hB] at hlog
  exact hlog

lemma thmB_of_bern1 {r : ℕ} (hr : 2 ≤ r) {f_b lf t : ℝ}
    (hfb : 0 < f_b) (hlf : 0 < lf) (ht : 0 < t)
    (h_ineq : lf * f_b ≤ ((164 : ℝ) / 100 / t) * (f_b + ((r : ℝ) - 1) * (1 - f_b))) :
    f_b ^ (r - 1) * lf ≤ (164 : ℝ) / 100 / t := by
  have hden_pos : 0 < f_b + ((r : ℝ) - 1) * (1 - f_b) := by
    have hpos : 0 < lf * f_b := mul_pos hlf hfb
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 164 / 100) ht]
  have hx : -2 ≤ (1 - f_b) / f_b := by
    have : 1 + (1 - f_b) / f_b = 1 / f_b := by field_simp; ring
    linarith [one_div_pos.mpr hfb]
  have hbern := one_add_mul_le_pow hx (r - 1)
  have hpow_lhs : 1 + ((r - 1 : ℕ) : ℝ) * ((1 - f_b) / f_b) =
      (f_b + ((r : ℝ) - 1) * (1 - f_b)) / f_b := by
    have hrm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hrm1]; field_simp
  have hpow_rhs : (1 + (1 - f_b) / f_b) ^ (r - 1) = (f_b ^ (r - 1))⁻¹ := by
    have : 1 + (1 - f_b) / f_b = f_b⁻¹ := by field_simp; ring
    rw [this, inv_pow]
  rw [hpow_lhs, hpow_rhs, div_le_iff₀ hfb] at hbern
  have hfb_pow : f_b ^ (r - 1) ≤ f_b / (f_b + ((r : ℝ) - 1) * (1 - f_b)) := by
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hbern (pow_nonneg hfb.le (r - 1))
    have hcancel : f_b ^ (r - 1) * ((f_b ^ (r - 1))⁻¹ * f_b) = f_b := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hfb (r - 1)).ne', one_mul]
    linarith [hcancel]
  have h1 := mul_le_mul_of_nonneg_right hfb_pow hlf.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos] at h1
  nlinarith

lemma thmB_w1_le_m_of_le_tcut {r m : ℕ} (hr : 3 ≤ r) (hm : r + 1 ≤ m) {t K : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t)
    (ht_hi : t ≤ (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1))
    (hK0 : 0 ≤ K) (hK2 : K ≤ 2) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    rR0 + K * (rR0 + K) / (rR0 + 2 * K) ≤ (m : ℝ) := by
  intro p rR0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ht_pos : 0 < t := lt_trans (div_pos (by positivity) hm_pos) ht_lo
  have hmt_gt : (r : ℝ) < (m : ℝ) * t := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo
    linarith
  have hp_lt1 : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    have h1 : (r : ℝ) < (m : ℝ) * t + t := by nlinarith
    linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := div_pos (sub_pos.mpr hmt_gt) h1p_pos
  have hw_lt : K * (rR0 + K) / (rR0 + 2 * K) ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg K]
  suffices hrR0_le : rR0 ≤ (m : ℝ) - 2 by linarith
  dsimp [rR0]
  rw [div_le_iff₀ h1p_pos]
  have hQ_rw : ((m : ℝ) * t - (r : ℝ)) - ((m : ℝ) - 2) * (1 - p) =
      ((m : ℝ) * ((m : ℝ) + 1) * t ^ 2 -
        ((r : ℝ) + (m : ℝ) - 2) * ((m : ℝ) + 1) * t + ((m : ℝ) - 2) * ((r : ℝ) - 1)) /
        (((m : ℝ) + 1) * t) := by
    dsimp [p]; field_simp; ring
  rw [← sub_nonpos, hQ_rw]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  set A : ℝ := (m : ℝ) * ((m : ℝ) + 1)
  set B : ℝ := ((r : ℝ) + (m : ℝ) - 2) * ((m : ℝ) + 1)
  set C : ℝ := ((m : ℝ) - 2) * ((r : ℝ) - 1)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set t1 : ℝ := (r : ℝ) / (m : ℝ)
  set t2 : ℝ := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)
  have hQ_t1 : A * t1 ^ 2 - B * t1 + C ≤ 0 := by
    dsimp [A, B, C, t1]
    have h_eq : (m : ℝ) * ((m : ℝ) + 1) * ((r : ℝ) / (m : ℝ)) ^ 2 -
        ((r : ℝ) + (m : ℝ) - 2) * ((m : ℝ) + 1) * ((r : ℝ) / (m : ℝ)) +
        ((m : ℝ) - 2) * ((r : ℝ) - 1) =
        -((m : ℝ) - 2) * ((m : ℝ) + (r : ℝ)) / (m : ℝ) := by
      field_simp; ring
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    rw [h_eq]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hm_pos.le
  have hQ_t2 : A * t2 ^ 2 - B * t2 + C ≤ 0 := by
    set R : ℝ := (r : ℝ) - 3
    set M : ℝ := (m : ℝ) - ((r : ℝ) + 1)
    have hR0 : 0 ≤ R := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      dsimp [R]; linarith
    have hM0 : 0 ≤ M := by
      have : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast at this
      dsimp [M]; linarith
    have hr_eq : (r : ℝ) = R + 3 := by dsimp [R]; ring
    have hm_eq : (m : ℝ) = R + 4 + M := by dsimp [R, M]; ring
    have h4r1_pos : 0 < 4 * (r : ℝ) + 1 := by positivity
    have h_id : -((A * t2 ^ 2 - B * t2 + C) * (4 * (r : ℝ) + 1) ^ 2) * 8 =
        R * (8 * M - 4 * R - 11) ^ 2 + 240 * R ^ 3 + 1864 * R ^ 2 + 4711 * R +
          176 * M ^ 2 + 24 * M + 3832 := by
      dsimp [A, B, C, t2]; rw [hr_eq, hm_eq]; field_simp [h4r1_pos.ne']; ring
    have hpos_rhs : 0 ≤ R * (8 * M - 4 * R - 11) ^ 2 + 240 * R ^ 3 + 1864 * R ^ 2 + 4711 * R +
        176 * M ^ 2 + 24 * M + 3832 := by positivity
    rw [← h_id] at hpos_rhs
    nlinarith [sq_pos_of_pos h4r1_pos]
  have hconv : (t2 - t1) * (A * t ^ 2 - B * t + C) ≤
      (t2 - t) * (A * t1 ^ 2 - B * t1 + C) + (t - t1) * (A * t2 ^ 2 - B * t2 + C) := by
    have h_diff : ((t2 - t) * (A * t1 ^ 2 - B * t1 + C) + (t - t1) * (A * t2 ^ 2 - B * t2 + C)) -
        (t2 - t1) * (A * t ^ 2 - B * t + C) =
        A * (t2 - t1) * (t2 - t) * (t - t1) := by ring
    have ht1t : 0 ≤ t - t1 := sub_nonneg.mpr ht_lo.le
    have htt2 : 0 ≤ t2 - t := sub_nonneg.mpr ht_hi
    have ht12 : 0 ≤ t2 - t1 := by linarith
    have hrhs : 0 ≤ A * (t2 - t1) * (t2 - t) * (t - t1) := by positivity
    linarith
  have h_le0 : (t2 - t) * (A * t1 ^ 2 - B * t1 + C) + (t - t1) * (A * t2 ^ 2 - B * t2 + C) ≤ 0 := by
    have ht1t : 0 ≤ t - t1 := sub_nonneg.mpr ht_lo.le
    have htt2 : 0 ≤ t2 - t := sub_nonneg.mpr ht_hi
    nlinarith
  have ht12_pos : 0 < t2 - t1 := by
    have h1 : t1 < t := ht_lo
    have h2 : t ≤ t2 := ht_hi
    linarith
  nlinarith

lemma thmB_w1_div_rR0_ub_11_5 {rR0 K : ℝ} (hu : 1 ≤ rR0) (hK0 : 0 ≤ K) (hK2 : K ≤ 2) :
    (rR0 + K * (rR0 + K) / (rR0 + 2 * K)) / rR0 ≤ 11 / 5 := by
  have hu_pos : 0 < rR0 := by linarith
  have hden_pos : 0 < rR0 + 2 * K := by positivity
  have h_eq : (rR0 + K * (rR0 + K) / (rR0 + 2 * K)) / rR0 =
      1 + K * (rR0 + K) / (rR0 * (rR0 + 2 * K)) := by
    field_simp
  rw [h_eq]
  suffices K * (rR0 + K) / (rR0 * (rR0 + 2 * K)) ≤ 6 / 5 by linarith
  rw [div_le_iff₀ (mul_pos hu_pos hden_pos)]
  have h1 : 0 ≤ (2 - K) * (3 + 5 * K) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 6 * (rR0 ^ 2 - 1) := by nlinarith
  have h3 : 0 ≤ 7 * K * (rR0 - 1) := mul_nonneg (by positivity) (by linarith)
  nlinarith

lemma thmB_w1_div_rR0_ub_5_3 {rR0 K : ℝ} (hrR0_pos : 0 < rR0) (hK0 : 0 ≤ K) (hK2 : K ≤ 2)
    (hw5 : 5 < rR0 + K * (rR0 + K) / (rR0 + 2 * K)) :
    3 < rR0 ∧ (rR0 + K * (rR0 + K) / (rR0 + 2 * K)) / rR0 ≤ 5 / 3 := by
  have hden_pos : 0 < rR0 + 2 * K := by positivity
  have hw_lt : K * (rR0 + K) / (rR0 + 2 * K) ≤ K := by
    rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg K]
  have hu3 : 3 < rR0 := by linarith
  refine ⟨hu3, ?_⟩
  have h_eq : (rR0 + K * (rR0 + K) / (rR0 + 2 * K)) / rR0 =
      1 + K * (rR0 + K) / (rR0 * (rR0 + 2 * K)) := by
    field_simp
  rw [h_eq]
  suffices K * (rR0 + K) / (rR0 * (rR0 + 2 * K)) ≤ 2 / 3 by linarith
  rw [div_le_iff₀ (mul_pos hrR0_pos hden_pos)]
  have h1 : 0 ≤ 3 * (2 - K) * (1 + K) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 2 * (rR0 ^ 2 - 9) := by nlinarith
  have h3 : 0 ≤ K * (rR0 - 3) := mul_nonneg hK0 (by linarith)
  nlinarith

lemma thmB_rR0_gt_one_imp_t {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t)
    (hrR0 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) :
    (r : ℝ) / (m : ℝ) + ((r : ℝ) + (m : ℝ)) / ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1)) < t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hmt_r : (r : ℝ) < (m : ℝ) * t := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo
    linarith
  have hp_lt1 : ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h1p_pos : 0 < 1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) := sub_pos.mpr hp_lt1
  have hmt_gt : 1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) < (m : ℝ) * t - (r : ℝ) := by
    have h := (lt_div_iff₀ h1p_pos).mp hrR0
    linarith
  have hp_lt_mr : ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) <
      (m : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((m : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      linarith
    have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hmt_r (mul_pos hrm1_pos hm1_pos)]
  have h_diff : ((r : ℝ) + (m : ℝ)) / ((r : ℝ) * ((m : ℝ) + 1)) =
      1 - (m : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((m : ℝ) + 1)) := by
    field_simp; ring
  have hmt_gt2 : ((r : ℝ) + (m : ℝ)) / ((r : ℝ) * ((m : ℝ) + 1)) < (m : ℝ) * t - (r : ℝ) := by
    linarith
  rw [← sub_pos] at hmt_gt2 ⊢
  have hid : t - ((r : ℝ) / (m : ℝ) + ((r : ℝ) + (m : ℝ)) / ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1))) =
      ((m : ℝ) * t - (r : ℝ) - ((r : ℝ) + (m : ℝ)) / ((r : ℝ) * ((m : ℝ) + 1))) / (m : ℝ) := by
    field_simp; ring
  rw [hid]
  exact div_pos hmt_gt2 hm_pos

lemma thmB_rR0_gt_one_imp_t_eq {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht1 : 1 ≤ t)
    (hrR0 : 1 < ((r : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((r : ℝ) + 1) * t))) :
    1 + 2 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ t := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := by linarith
  have hp_lt1 : ((r : ℝ) - 1) / (((r : ℝ) + 1) * t) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have h1p_pos : 0 < 1 - ((r : ℝ) - 1) / (((r : ℝ) + 1) * t) := sub_pos.mpr hp_lt1
  have hmt_gt : 1 - ((r : ℝ) - 1) / (((r : ℝ) + 1) * t) < (r : ℝ) * t - (r : ℝ) := by
    have h := (lt_div_iff₀ h1p_pos).mp hrR0
    linarith
  have hquad : 0 < (r : ℝ) * ((r : ℝ) + 1) * t ^ 2 - ((r : ℝ) + 1) ^ 2 * t + ((r : ℝ) - 1) := by
    have hmul := mul_lt_mul_of_pos_right hmt_gt (show 0 < ((r : ℝ) + 1) * t by positivity)
    have heq1 : (1 - ((r : ℝ) - 1) / (((r : ℝ) + 1) * t)) * (((r : ℝ) + 1) * t) =
        ((r : ℝ) + 1) * t - ((r : ℝ) - 1) := by field_simp
    have heq2 : ((r : ℝ) * t - (r : ℝ)) * (((r : ℝ) + 1) * t) =
        (r : ℝ) * ((r : ℝ) + 1) * t ^ 2 - (r : ℝ) * ((r : ℝ) + 1) * t := by ring
    linarith
  by_contra hlt
  push Not at hlt
  set d := t - 1
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hdd : d < 2 / ((r : ℝ) * ((r : ℝ) + 1)) := by dsimp [d]; linarith
  have h_sub : (r : ℝ) * ((r : ℝ) + 1) * t ^ 2 - ((r : ℝ) + 1) ^ 2 * t + ((r : ℝ) - 1) =
      -2 + ((r : ℝ) ^ 2 - 1) * d + (r : ℝ) * ((r : ℝ) + 1) * d ^ 2 := by
    dsimp [d]; ring
  have h1 : ((r : ℝ) ^ 2 - 1) * d < ((r : ℝ) ^ 2 - 1) * (2 / ((r : ℝ) * ((r : ℝ) + 1))) := by
    have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    exact mul_lt_mul_of_pos_left hdd hr2
  have h2 : (r : ℝ) * ((r : ℝ) + 1) * d ^ 2 ≤ (r : ℝ) * ((r : ℝ) + 1) * (2 / ((r : ℝ) * ((r : ℝ) + 1))) ^ 2 := by
    have hd_sq : d ^ 2 ≤ (2 / ((r : ℝ) * ((r : ℝ) + 1))) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hd_sq (by positivity)
  have h3 : ((r : ℝ) ^ 2 - 1) * (2 / ((r : ℝ) * ((r : ℝ) + 1))) +
      (r : ℝ) * ((r : ℝ) + 1) * (2 / ((r : ℝ) * ((r : ℝ) + 1))) ^ 2 ≤ 2 := by
    rw [← sub_nonneg]
    have heq : 2 - (((r : ℝ) ^ 2 - 1) * (2 / ((r : ℝ) * ((r : ℝ) + 1))) +
        (r : ℝ) * ((r : ℝ) + 1) * (2 / ((r : ℝ) * ((r : ℝ) + 1))) ^ 2) =
        2 * ((r : ℝ) - 1) / ((r : ℝ) * ((r : ℝ) + 1)) := by
      field_simp; ring
    rw [heq]
    have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
    positivity
  linarith

end TheoremBCore

section TheoremBBridge

lemma thmB_u_setup {P : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (htrace : ((164 : ℝ) / 100) * (P.natDegree : ℝ) ≤ (P.coeff 1 : ℝ))
    {r : ℕ} (hr : 2 ≤ r) (hrd : r ≤ P.natDegree)
    (hinc_r : P.coeff (r - 1) < P.coeff r) :
    let d := P.natDegree
    let m := d - (r - 1)
    let A : ℝ := (P.coeff (r - 1) : ℝ)
    let t : ℝ := (P.coeff r : ℝ) / A * ((r : ℝ) / (m : ℝ))
    let B : ℝ := A / (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1))
    let p : ℝ := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 : ℝ := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    1 ≤ m ∧ 0 < A ∧ (r : ℝ) / (m : ℝ) < t ∧
      1 ≤ B ∧ ((164 : ℝ) / 100) / t ≤ B ∧ (1 / t) ^ (m + r - 1) ≤ B ∧
      0 < p ∧ p < 1 ∧ 0 < 1 - p ∧ 0 < rR0 ∧
      (P.coeff (r - 2) : ℝ) ≤ A * p ∧
      ((P.coeff r - P.coeff (r - 1) : ℕ) : ℝ) = A * (1 - p) * rR0 / (r : ℝ) := by
  intro d m A t B p rR0
  have hm1 : 1 ≤ m := by dsimp [m, d]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hA_pos : 0 < A := by
    dsimp [A]; exact_mod_cast coeff_pos_of_isRealRooted hP hP0 (by omega : r - 1 ≤ P.natDegree)
  have hAr_pos : (0 : ℝ) < (P.coeff r : ℝ) := by
    exact_mod_cast coeff_pos_of_isRealRooted hP hP0 hrd
  have hratio_gt1 : 1 < (P.coeff r : ℝ) / A := by
    rw [one_lt_div hA_pos]; dsimp [A]; exact_mod_cast hinc_r
  have ht_gt : (r : ℝ) / (m : ℝ) < t := by
    dsimp [t]
    have h1 := mul_lt_mul_of_pos_right hratio_gt1 (div_pos hr_pos hm_pos)
    simpa [one_mul] using h1
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_gt
  have hPR_nn : ∀ j, 0 ≤ (P.map (Nat.castRingHom ℝ)).coeff j := by
    intro j; simp
  have hPR_deg : (P.map (Nat.castRingHom ℝ)).natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Nat.cast_injective _
  let u : ℕ → ℝ := fun i => (P.coeff i : ℝ) / (d.choose i : ℝ)
  have hu_pos : ∀ i ≤ d, 0 < u i := by
    intro i hi
    dsimp [u]
    have hci : 0 < P.coeff i := coeff_pos_of_isRealRooted hP hP0 hi
    have hbi : 0 < d.choose i := Nat.choose_pos hi
    positivity
  have hu_lc : ∀ i, 1 ≤ i → i + 1 ≤ d → u i ^ 2 ≥ u (i - 1) * u (i + 1) := by
    intro i hi1 hi2
    have hN := newton_inequality hP hPR_nn hi1 (by rw [hPR_deg]; exact hi2)
    rw [hPR_deg] at hN
    simpa [u, d] using hN
  have hu_ratio_mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ d → u j / u (j - 1) ≤ u i / u (i - 1) := by
    intro i j hi hij hjd
    induction hij with
    | refl => exact le_rfl
    | @step k₀ hik ih =>
      have hk0d : k₀ + 1 ≤ d := hjd
      have hstep : u (k₀ + 1) / u k₀ ≤ u k₀ / u (k₀ - 1) := by
        have hlc := hu_lc k₀ (by dsimp [d] at *; omega) hk0d
        have huk : 0 < u k₀ := hu_pos k₀ (by dsimp [d] at *; omega)
        have hukm : 0 < u (k₀ - 1) := hu_pos (k₀ - 1) (by dsimp [d] at *; omega)
        rw [div_le_div_iff₀ huk hukm]
        nlinarith
      exact le_trans hstep (ih (by dsimp [d] at *; omega))
  have hut : u r / u (r - 1) = t := by
    dsimp [u, t, A]
    have hnat : r * d.choose r = m * d.choose (r - 1) := by
      have h1 := Nat.choose_succ_right_eq d (r - 1)
      have hr_eq : (r - 1) + 1 = r := by omega
      have hsub : d - (r - 1) = m := rfl
      rw [hr_eq, hsub] at h1
      linarith [h1]
    have hreal : (r : ℝ) * (d.choose r : ℝ) = (m : ℝ) * (d.choose (r - 1) : ℝ) := by exact_mod_cast hnat
    have hcr : (d.choose r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hrd)).ne'
    have hcrm : (d.choose (r - 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    have hmr_eq : (d.choose r : ℝ) / (d.choose (r - 1) : ℝ) = (m : ℝ) / (r : ℝ) := by
      rw [div_eq_div_iff hcrm hr_pos.ne']; linarith
    have hA_ne : (P.coeff (r - 1) : ℝ) ≠ 0 := by dsimp [A] at hA_pos; exact hA_pos.ne'
    calc ((P.coeff r : ℝ) / (d.choose r : ℝ)) / ((P.coeff (r - 1) : ℝ) / (d.choose (r - 1) : ℝ))
        = ((P.coeff r : ℝ) / (P.coeff (r - 1) : ℝ)) * ((d.choose (r - 1) : ℝ) / (d.choose r : ℝ)) := by
          field_simp [hcr, hcrm, hA_ne]
      _ = ((P.coeff r : ℝ) / (P.coeff (r - 1) : ℝ)) * ((r : ℝ) / (m : ℝ)) := by
        rw [← inv_div (d.choose r : ℝ) (d.choose (r - 1) : ℝ), hmr_eq, inv_div]
  have hu0 : u 0 = 1 := by simp [u, hP0]
  have hu1_ge_164 : (164 : ℝ) / 100 ≤ u 1 / u 0 := by
    rw [hu0, div_one]
    dsimp [u]
    rw [Nat.choose_one_right, le_div_iff₀ (by
      have : 1 ≤ d := by omega
      exact_mod_cast this)]
    exact htrace
  have htel_rm1 : u (r - 1) = ∏ j ∈ Finset.range (r - 1), (u (j + 1) / u j) := by
    have h_gen : ∀ n, n ≤ d → u n = ∏ j ∈ Finset.range n, (u (j + 1) / u j) := by
      intro n hn
      induction n with
      | zero => simp [hu0]
      | succ n ih =>
        rw [Finset.prod_range_succ, ← ih (by omega)]
        have hun : u n ≠ 0 := (hu_pos n (by omega)).ne'
        field_simp
    exact h_gen (r - 1) (by omega)
  have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
      ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
    intro n f g hf0 hfg
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
        (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
        (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
  have hd_eq : m + r - 1 = d := by dsimp [m, d]; omega
  have hB_eq_u : B = u (r - 1) / t ^ (r - 1) := by
    dsimp [B, u, A]
    rw [hd_eq]
    ring
  have h1B : 1 ≤ B := by
    rw [hB_eq_u, one_le_div (pow_pos ht_pos _), htel_rm1]
    have hpow : t ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), t := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; exact ht_pos.le
    · intro j hj_lt
      have hstep := hu_ratio_mono (j + 1) r (by omega) (by omega) hrd
      simpa [hut] using hstep
  have h164B : (164 : ℝ) / 100 / t ≤ B := by
    rw [hB_eq_u, div_le_div_iff₀ ht_pos (pow_pos ht_pos _)]
    have hr1_eq : r - 1 = (r - 2) + 1 := by omega
    have hpow1 : t ^ (r - 1) = t * t ^ (r - 2) := by
      conv_lhs => rw [hr1_eq, pow_succ']
    have hprod_split : u (r - 1) = (u 1 / u 0) * ∏ j ∈ Finset.range (r - 2), (u (j + 2) / u (j + 1)) := by
      rw [htel_rm1, hr1_eq, Finset.prod_range_succ', mul_comm]
    rw [hpow1, hprod_split]
    have hprod_ge : t ^ (r - 2) ≤ ∏ j ∈ Finset.range (r - 2), (u (j + 2) / u (j + 1)) := by
      have hpow2 : t ^ (r - 2) = ∏ _j ∈ Finset.range (r - 2), t := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow2]
      apply prod_range_le
      · intro j _; exact ht_pos.le
      · intro j hj_lt
        have hstep := hu_ratio_mono (j + 2) r (by omega) (by omega) hrd
        simpa [hut] using hstep
    have h1 : (164 : ℝ) / 100 * t ^ (r - 2) ≤ (u 1 / u 0) * ∏ j ∈ Finset.range (r - 2), (u (j + 2) / u (j + 1)) :=
      mul_le_mul hu1_ge_164 hprod_ge (pow_nonneg ht_pos.le _) (by positivity)
    nlinarith [ht_pos]
  have hud_ge1 : 1 ≤ u d := by
    dsimp [u]
    rw [Nat.choose_self, Nat.cast_one, div_one]
    exact_mod_cast coeff_pos_of_isRealRooted hP hP0 le_rfl
  have htel_d : u d = u (r - 1) * ∏ j ∈ Finset.range m, (u (r + j) / u (r - 1 + j)) := by
    have h_gen : ∀ k, k ≤ m → u (r - 1 + k) = u (r - 1) * ∏ j ∈ Finset.range k, (u (r + j) / u (r - 1 + j)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
        have hrk : r - 1 + (k + 1) = r + k := by omega
        have huk : u (r - 1 + k) ≠ 0 := (hu_pos (r - 1 + k) (by omega)).ne'
        rw [hrk]; field_simp
    have hm_eq := h_gen m le_rfl
    have hrm_d : r - 1 + m = d := by omega
    rwa [hrm_d] at hm_eq
  have hud_le : u d ≤ u (r - 1) * t ^ m := by
    rw [htel_d]
    apply mul_le_mul_of_nonneg_left _ (hu_pos (r - 1) (by omega)).le
    have hpowm : t ^ m = ∏ _j ∈ Finset.range m, t := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpowm]
    apply prod_range_le
    · intro j hj_lt
      exact div_nonneg (hu_pos (r + j) (by omega)).le (hu_pos (r - 1 + j) (by omega)).le
    · intro j hj_lt
      have hstep := hu_ratio_mono r (r + j) (by omega) (by omega) (by omega)
      have hsub : r + j - 1 = r - 1 + j := by omega
      rwa [hsub, hut] at hstep
  have hpowB : (1 / t) ^ (m + r - 1) ≤ B := by
    rw [hB_eq_u, one_div, inv_pow, ← one_div (t ^ (m + r - 1)), div_le_div_iff₀ (pow_pos ht_pos _) (pow_pos ht_pos _)]
    have hsum_exp : t ^ (m + r - 1) = t ^ m * t ^ (r - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [one_mul, hsum_exp]
    have h1 : 1 ≤ u (r - 1) * t ^ m := le_trans hud_ge1 hud_le
    nlinarith [pow_pos ht_pos (r - 1)]
  have hp_pos : 0 < p := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : 0 < (r : ℝ) - 1 := by linarith
    dsimp [p]; positivity
  have hp_lt1 : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    have : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_gt; linarith
    nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hmt_r_pos : 0 < (m : ℝ) * t - (r : ℝ) := by
    have : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_gt; linarith
    linarith
  have hrR0_pos : 0 < rR0 := div_pos hmt_r_pos h1p_pos
  have h_arm2 : (P.coeff (r - 2) : ℝ) ≤ A * p := by
    have hstep := hu_ratio_mono (r - 1) r (by omega) (by omega) hrd
    rw [hut] at hstep
    have hrm1_sub : r - 1 - 1 = r - 2 := by omega
    rw [hrm1_sub] at hstep
    have hnat : (r - 1) * d.choose (r - 1) = (m + 1) * d.choose (r - 2) := by
      have h1 := Nat.choose_succ_right_eq d (r - 2)
      have hr2_eq : (r - 2) + 1 = r - 1 := by omega
      have hsub : d - (r - 2) = m + 1 := by dsimp [m]; omega
      rw [hr2_eq, hsub] at h1
      linarith [h1]
    have hreal : ((r : ℝ) - 1) * (d.choose (r - 1) : ℝ) = ((m : ℝ) + 1) * (d.choose (r - 2) : ℝ) := by
      have hr1' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h0 : ((r - 1 : ℕ) : ℝ) * (d.choose (r - 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (d.choose (r - 2) : ℝ) := by
        exact_mod_cast hnat
      rw [hr1'] at h0
      push_cast at h0
      linarith
    have hc1 : 0 < (d.choose (r - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hc2 : 0 < (d.choose (r - 2) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hac : (P.coeff (r - 2) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (coeff_pos_of_isRealRooted hP hP0 (by omega))).ne'
    have hdiv_eq : ((P.coeff (r - 1) : ℝ) / (d.choose (r - 1) : ℝ)) / ((P.coeff (r - 2) : ℝ) / (d.choose (r - 2) : ℝ)) =
        (A * ((r : ℝ) - 1)) / ((P.coeff (r - 2) : ℝ) * ((m : ℝ) + 1)) := by
      dsimp [A]
      field_simp [hc1.ne', hc2.ne', hac]
      have h1 : (P.coeff (r - 1) : ℝ) * (d.choose (r - 2) : ℝ) * ((m : ℝ) + 1) =
          (P.coeff (r - 1) : ℝ) * (((m : ℝ) + 1) * (d.choose (r - 2) : ℝ)) := by ring
      rw [h1, ← hreal]
      ring
    dsimp [u] at hstep
    rw [hdiv_eq] at hstep
    have hpos_den : 0 < (P.coeff (r - 2) : ℝ) * ((m : ℝ) + 1) := by
      have : 0 < P.coeff (r - 2) := coeff_pos_of_isRealRooted hP hP0 (by omega)
      positivity
    rw [le_div_iff₀ hpos_den] at hstep
    dsimp [p]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [show t * ((P.coeff (r - 2) : ℝ) * ((m : ℝ) + 1)) = (P.coeff (r - 2) : ℝ) * (((m : ℝ) + 1) * t) by ring]
  have hdiff_r : ((P.coeff r - P.coeff (r - 1) : ℕ) : ℝ) = A * (1 - p) * rR0 / (r : ℝ) := by
    rw [Nat.cast_sub hinc_r.le]
    have hpr : (P.coeff r : ℝ) = A * (m : ℝ) * t / (r : ℝ) := by
      dsimp [t]; field_simp
    have h1p : (1 - p) * rR0 = (m : ℝ) * t - (r : ℝ) := by
      dsimp [rR0]; field_simp [h1p_pos.ne']
    rw [hpr]
    calc A * (m : ℝ) * t / (r : ℝ) - A = A * ((m : ℝ) * t - (r : ℝ)) / (r : ℝ) := by field_simp
      _ = A * ((1 - p) * rR0) / (r : ℝ) := by rw [← h1p]
      _ = A * (1 - p) * rR0 / (r : ℝ) := by ring
  refine ⟨hm1, hA_pos, ht_gt, h1B, h164B, hpowB, hp_pos, hp_lt1, h1p_pos, hrR0_pos, h_arm2, hdiff_r⟩

lemma thmB_of_prod_lf_le_B {P : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (htrace : ((164 : ℝ) / 100) * (P.natDegree : ℝ) ≤ (P.coeff 1 : ℝ))
    {r : ℕ} (hr : 3 ≤ r) (hrd : r ≤ P.natDegree)
    (hinc_r : P.coeff (r - 1) < P.coeff r) (hinc_rm1 : P.coeff (r - 2) < P.coeff (r - 1))
    (h_main : let d := P.natDegree
      let m := d - (r - 1)
      let A : ℝ := (P.coeff (r - 1) : ℝ)
      let t : ℝ := (P.coeff r : ℝ) / A * ((r : ℝ) / (m : ℝ))
      let B : ℝ := A / (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1))
      let p : ℝ := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
      let rR0 : ℝ := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
      let w1 : ℝ := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
      let lf : ℝ := (w1 / rR0) / (1 - p)
      1 < rR0 →
      (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B) :
    kkShadow r (P.coeff r - P.coeff (r - 1)) ≤ P.coeff (r - 1) - P.coeff (r - 2) := by
  obtain ⟨hm1, hA_pos, ht_gt, h1B, h164B, hpowB, hp_pos, hp_lt1, h1p_pos, hrR0_pos, h_arm2, hdiff_r⟩ :=
    thmB_u_setup hP hP0 htrace (by omega) hrd hinc_r
  set d := P.natDegree
  set m := d - (r - 1)
  set A : ℝ := (P.coeff (r - 1) : ℝ)
  set t : ℝ := (P.coeff r : ℝ) / A * ((r : ℝ) / (m : ℝ))
  set B : ℝ := A / (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1))
  set p : ℝ := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
  set rR0 : ℝ := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_gt
  have hdiff_rm1 : A * (1 - p) ≤ ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hinc_rm1.le]
    dsimp [A] at h_arm2 ⊢
    linarith
  have hdiff_rm1_pos : (0 : ℝ) < ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hA_pos h1p_pos) hdiff_rm1
  have hDr_le : ((P.coeff r - P.coeff (r - 1) : ℕ) : ℝ) ≤
      ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) * (rR0 / (r : ℝ)) := by
    rw [hdiff_r]
    have hmul : A * (1 - p) * (rR0 / (r : ℝ)) ≤
        ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) * (rR0 / (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hdiff_rm1 (div_nonneg hrR0_pos.le hr_pos.le)
    have h_assoc : A * (1 - p) * rR0 / (r : ℝ) = A * (1 - p) * (rR0 / (r : ℝ)) := by ring
    linarith
  by_cases hrR0_le : rR0 ≤ 1
  · have hmul_r : ((P.coeff r - P.coeff (r - 1) : ℕ) : ℝ) * (r : ℝ) ≤
        ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hDr_le hr_pos.le
      have h2 : rR0 / (r : ℝ) * (r : ℝ) = rR0 := div_mul_cancel₀ _ hr_pos.ne'
      have h3 : ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) * rR0 ≤
          ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hrR0_le hdiff_rm1_pos.le
      nlinarith
    have hnat_mul : ((r * (P.coeff r - P.coeff (r - 1)) : ℕ) : ℝ) ≤
        ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) := by
      push_cast; linarith
    exact le_trans (kkShadow_le_mul r _) (Nat.cast_le.mp hnat_mul)
  · push Not at hrR0_le
    set K := kkK r
    set w1 := rR0 + K * (rR0 + K) / (rR0 + 2 * K)
    set lf := (w1 / rR0) / (1 - p)
    have hK_pos : 0 < K := kkK_pos_of_two_le (by omega)
    have hw1_gt : rR0 < w1 := by
      dsimp [w1]; exact lt_add_of_pos_right _ (by positivity)
    have hw1_gt1 : 1 < w1 := lt_trans hrR0_le hw1_gt
    have hw_sq_id : w1 ^ 2 - rR0 * (w1 + K) = K ^ 4 / (rR0 + 2 * K) ^ 2 := by
      dsimp [w1]; field_simp; ring
    have hw_sq_ge : rR0 * (w1 + K) ≤ w1 ^ 2 := by
      have : 0 ≤ K ^ 4 / (rR0 + 2 * K) ^ 2 := by positivity
      linarith
    have h_prod := h_main hrR0_le
    have hg_le_Ap : gFn r ((r : ℝ) - 1 + w1) ≤ A * (1 - p) := by
      unfold gFn
      have h_sub : (r : ℝ) - 1 + w1 - (r : ℝ) + 1 = w1 := by ring
      rw [h_sub]
      have h_w_cmp : 1 + K / w1 ≤ w1 / rR0 := by
        have hid : 1 + K / w1 = (w1 + K) / w1 := by field_simp [show w1 ≠ 0 by positivity]
        rw [hid, div_le_div_iff₀ (by positivity) hrR0_pos]
        have hsq' : w1 ^ 2 = w1 * w1 := sq w1
        linarith [hw_sq_ge]
      have hgb_nn : 0 ≤ genBinom (r - 1) ((r : ℝ) - 1 + w1) :=
        genBinom_nonneg_of_ge (by
          have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith)
      have h1 := mul_le_mul_of_nonneg_left h_w_cmp hgb_nn
      have hgb_eq : genBinom (r - 1) ((r : ℝ) - 1 + w1) =
          (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) *
            (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) := by
        rw [← thmB_inv_mul_prod_eq (by omega) hm1 ht_pos]
        have hch_ne : ((m + r - 1).choose (r - 1) : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
        field_simp [hch_ne, ht_pos.ne']
      have h2 : genBinom (r - 1) ((r : ℝ) - 1 + w1) * (w1 / rR0) ≤
          (B * (1 - p)) * (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) := by
        rw [hgb_eq]
        have h3 := mul_le_mul_of_nonneg_right h_prod
          (show 0 ≤ (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (1 - p) by positivity)
        have h_lhs : (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) *
              (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (w1 / rR0) =
            (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) *
              lf * ((((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (1 - p)) := by
          dsimp [lf]; field_simp [h1p_pos.ne']
        have h_rhs : B * ((((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (1 - p)) =
            B * (1 - p) * (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) := by ring
        calc (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) *
              (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (w1 / rR0)
            = (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) *
                lf * ((((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (1 - p)) := h_lhs
          _ ≤ B * ((((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (1 - p)) := h3
          _ = B * (1 - p) * (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) := h_rhs
      have hBA : B * (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) = A := by
        dsimp [B]
        have hden_ne : (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) ≠ 0 := by
          have : 0 < (m + r - 1).choose (r - 1) := Nat.choose_pos (by omega)
          positivity
        exact div_mul_cancel₀ A hden_ne
      calc genBinom (r - 1) ((r : ℝ) - 1 + w1) * (1 + K / w1)
          ≤ genBinom (r - 1) ((r : ℝ) - 1 + w1) * (w1 / rR0) := h1
        _ ≤ B * (1 - p) * (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) := h2
        _ = B * (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1)) * (1 - p) := by ring
        _ = A * (1 - p) := by rw [hBA]
    have hg_le_Δ : gFn r ((r : ℝ) - 1 + w1) ≤ ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) :=
      le_trans hg_le_Ap hdiff_rm1
    set y0 : ℝ := (r : ℝ) - 1 + w1
    have hy0_ge : (r : ℝ) ≤ y0 := by dsimp [y0]; linarith
    by_cases hgb : ((P.coeff r - P.coeff (r - 1) : ℕ) : ℝ) ≤ genBinom r y0
    · have hq := kruskal_katona_quant r (by omega) hy0_ge hgb
      exact Nat.cast_le.mp (le_trans hq hg_le_Δ)
    · push Not at hgb
      set Δr := P.coeff r - P.coeff (r - 1)
      have hΔr_pos : 1 ≤ Δr := by dsimp [Δr]; omega
      set N : ℕ := max (Δr + r) (Nat.ceil y0 + 1)
      have hN_ge : r ≤ N := by omega
      have hN_y0 : y0 < (N : ℝ) := by
        have : y0 ≤ (Nat.ceil y0 : ℝ) := Nat.le_ceil y0
        have : (Nat.ceil y0 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (le_max_right (Δr + r) (Nat.ceil y0 + 1))
        linarith
      have hN_gb : (Δr : ℝ) ≤ genBinom r (N : ℝ) := by
        rw [genBinom_nat_cast]
        have hch_gen : ∀ a, r ≤ a → a - r + 1 ≤ a.choose r := by
          intro a ha
          induction a with
          | zero => omega
          | succ a ih =>
            rcases eq_or_lt_of_le ha with h_eq | h_lt
            · rw [← h_eq, Nat.choose_self]; omega
            · have hr1 : r = (r - 1) + 1 := by omega
              have hr1' : (r - 1).succ = r := by omega
              have h_pasc : (a + 1).choose r = a.choose (r - 1) + a.choose r := by
                conv_lhs => rw [hr1, Nat.choose_succ_succ, hr1']
              have h_pos1 : 1 ≤ a.choose (r - 1) := Nat.choose_pos (by omega)
              have ih' := ih (by omega)
              omega
        have hch : Δr ≤ N.choose r := le_trans (by omega : Δr ≤ N - r + 1) (hch_gen N hN_ge)
        exact_mod_cast hch
      obtain ⟨y1, ⟨hy1_ge, _⟩, hy1_eq⟩ :=
        intermediate_value_Icc hN_y0.le (continuous_genBinom r).continuousOn ⟨hgb.le, hN_gb⟩
      set w2 := y1 - (r : ℝ) + 1
      have hw2_ge : w1 ≤ w2 := by dsimp [w2, y0] at hy1_ge ⊢; linarith
      have hw2_pos : 0 < w2 := by linarith
      have hratio_dec : (w2 + K) / w2 ^ 2 ≤ (w1 + K) / w1 ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hw2_pos) (sq_pos_of_pos (by positivity))]
        have hid : (w2 + K) * w1 ^ 2 - (w1 + K) * w2 ^ 2 =
            -(w2 - w1) * (w1 * w2 + K * (w1 + w2)) := by ring
        have h1 : 0 ≤ (w2 - w1) * (w1 * w2 + K * (w1 + w2)) := by
          have : 0 ≤ w2 - w1 := sub_nonneg.mpr hw2_ge
          positivity
        linarith
      have hratio_rR0 : (w1 + K) / w1 ^ 2 ≤ 1 / rR0 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by positivity)) hrR0_pos, one_mul]
        linarith [hw_sq_ge]
      have hg1_eq : gFn r y1 = (Δr : ℝ) * (r : ℝ) * ((w2 + K) / w2 ^ 2) := by
        have hgb_succ := genBinom_succ (r - 1) y1
        have hr1_eq : (r - 1) + 1 = r := by omega
        rw [hr1_eq] at hgb_succ
        have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hrm1_cast, show y1 - ((r : ℝ) - 1) = w2 by dsimp [w2]; ring] at hgb_succ
        have hr1r : (r : ℝ) - 1 + 1 = (r : ℝ) := by ring
        rw [hr1r] at hgb_succ
        have hgb_prev : genBinom (r - 1) y1 = (Δr : ℝ) * (r : ℝ) / w2 := by
          rw [eq_div_iff hw2_pos.ne', ← hy1_eq, hgb_succ]
          field_simp [hr_pos.ne']
        unfold gFn
        have hK_rfl : kkK r = K := rfl
        rw [hgb_prev, show y1 - (r : ℝ) + 1 = w2 by dsimp [w2], hK_rfl]
        field_simp [hw2_pos.ne']
      have hg1_le : gFn r y1 ≤ ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) := by
        rw [hg1_eq]
        have h1 : (Δr : ℝ) * (r : ℝ) * ((w2 + K) / w2 ^ 2) ≤ (Δr : ℝ) * (r : ℝ) * (1 / rR0) :=
          mul_le_mul_of_nonneg_left (le_trans hratio_dec hratio_rR0) (by positivity)
        have h2 : (Δr : ℝ) * (r : ℝ) * (1 / rR0) ≤ ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) := by
          have h3 := mul_le_mul_of_nonneg_right hDr_le (div_nonneg hr_pos.le hrR0_pos.le)
          have h4 : rR0 / (r : ℝ) * ((r : ℝ) / rR0) = 1 := by field_simp [hr_pos.ne', hrR0_pos.ne']
          linarith [show (Δr : ℝ) * (r : ℝ) * (1 / rR0) = (Δr : ℝ) * ((r : ℝ) / rR0) by ring,
            show ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) * (rR0 / (r : ℝ)) * ((r : ℝ) / rR0) =
              ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) by rw [mul_assoc, h4, mul_one]]
        exact le_trans h1 h2
      have hq := kruskal_katona_quant r (by omega) (by linarith : (r : ℝ) ≤ y1) hy1_eq.symm.le
      have h_real : (kkShadow r Δr : ℝ) ≤ ((P.coeff (r - 1) - P.coeff (r - 2) : ℕ) : ℝ) :=
        le_trans hq hg1_le
      exact Nat.cast_le.mp h_real

end TheoremBBridge

section TheoremBR1R2

lemma brenti_theorem_B_r1 {P : Polynomial ℕ} (_hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (_hd : 1 ≤ P.natDegree) (hinc : P.coeff 0 < P.coeff 1) :
    kkShadow 1 (P.coeff 1 - P.coeff 0) ≤ P.coeff 0 := by
  have hpos : 1 ≤ P.coeff 1 - P.coeff 0 := by omega
  rw [kkShadow_one _ hpos, hP0]

lemma brenti_theorem_B_r2 {P : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (htrace : ((164 : ℝ) / 100) * (P.natDegree : ℝ) ≤ (P.coeff 1 : ℝ))
    (hd : 2 ≤ P.natDegree) (hinc1 : P.coeff 0 < P.coeff 1) (hinc2 : P.coeff 1 < P.coeff 2) :
    kkShadow 2 (P.coeff 2 - P.coeff 1) ≤ P.coeff 1 - P.coeff 0 := by
  have hΔ2_pos : 1 ≤ P.coeff 2 - P.coeff 1 := by omega
  have hsq := kkShadow_two_sq hΔ2_pos
  set s := kkShadow 2 (P.coeff 2 - P.coeff 1)
  have hs2 : 2 ≤ s := by
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.coeff 2 - P.coeff 1 ≠ 0)
    have hspec := kkMaxA_spec (r := 2) (m := m₀ + 1) (by omega) (by omega)
    have hsh : kkShadow 2 (m₀ + 1) = (kkMaxA 2 (m₀ + 1)).choose 1 +
        kkShadow 1 (m₀ + 1 - (kkMaxA 2 (m₀ + 1)).choose 2) := rfl
    have hle : 2 ≤ kkShadow 2 (m₀ + 1) := by
      rw [hsh, Nat.choose_one_right]; omega
    dsimp [s]; rwa [hm₀]
  have hPR_nn : ∀ j, 0 ≤ (P.map (Nat.castRingHom ℝ)).coeff j := fun j => by simp
  have hPR_deg : (P.map (Nat.castRingHom ℝ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Nat.cast_injective _
  have hN := newton_inequality hP hPR_nn (i := 1) (by omega) (by rw [hPR_deg]; exact hd)
  simp only [Polynomial.coeff_map, eq_natCast, Nat.choose_one_right,
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one, hP0] at hN
  rw [hPR_deg] at hN
  set d := P.natDegree
  set h1 : ℝ := (P.coeff 1 : ℝ)
  set h2 : ℝ := (P.coeff 2 : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hch2_eq : 2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    have hnat := Nat.choose_two_right d
    have h1' : 2 * d.choose 2 = d * (d - 1) := by
      rw [hnat, Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]
    have h2' : (2 * d.choose 2 : ℝ) = (d * (d - 1) : ℕ) := by exact_mod_cast h1'
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h2'
    linarith
  have hh2_ub : 2 * (d : ℝ) * h2 ≤ ((d : ℝ) - 1) * h1 ^ 2 := by
    have hch_pos : 0 < (d.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
    have h11 : (1 + 1 : ℕ) = 2 := rfl
    rw [ge_iff_le, div_pow, h11, one_mul, div_le_iff₀ hch_pos] at hN
    have hmul := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (d : ℝ) ^ 2 * 2)
    have h1_eq : h2 * ((d : ℝ) ^ 2 * 2) = (d : ℝ) * (2 * (d : ℝ) * h2) := by ring
    have h2_eq : h1 ^ 2 / (d : ℝ) ^ 2 * (d.choose 2 : ℝ) * ((d : ℝ) ^ 2 * 2) =
        (d : ℝ) * (((d : ℝ) - 1) * h1 ^ 2) := by
      have h_ch : 2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := hch2_eq
      field_simp [hd_pos.ne']; nlinarith [h_ch]
    rw [h1_eq, h2_eq] at hmul
    exact le_of_mul_le_mul_left hmul hd_pos
  have hh1_ge : 2 ≤ h1 := by
    have : 2 ≤ P.coeff 1 := by omega
    dsimp [h1]; exact_mod_cast this
  have h_strict : 2 * (h2 - h1) < h1 ^ 2 - 3 * h1 + 4 := by
    have htr : (164 : ℝ) / 100 * (d : ℝ) ≤ h1 := htrace
    have h_d_mul : (d : ℝ) * (2 * (h2 - h1)) ≤ (d : ℝ) * (h1 ^ 2 - 2 * h1) - h1 ^ 2 := by linarith
    have hh1_sq : (164 : ℝ) / 100 * (d : ℝ) * h1 ≤ h1 ^ 2 := by nlinarith
    have h_d_lt : (d : ℝ) * (2 * (h2 - h1)) < (d : ℝ) * (h1 ^ 2 - 3 * h1 + 4) := by
      nlinarith [hh1_sq, hh1_ge, hd_pos]
    exact lt_of_mul_lt_mul_left h_d_lt hd_pos.le
  have hcast_diff : ((P.coeff 2 - P.coeff 1 : ℕ) : ℝ) = h2 - h1 := by
    rw [Nat.cast_sub hinc2.le]
  rw [hcast_diff] at hsq
  have hs_lt : (s : ℝ) < h1 := by
    by_contra hge
    push Not at hge
    have h1_le_s : 2 ≤ (s : ℝ) := by exact_mod_cast hs2
    have h_diff : ((s : ℝ) ^ 2 - 3 * (s : ℝ) + 4) - (h1 ^ 2 - 3 * h1 + 4) =
        ((s : ℝ) - h1) * ((s : ℝ) + h1 - 3) := by ring
    have hpos_fac : 0 ≤ ((s : ℝ) - h1) * ((s : ℝ) + h1 - 3) :=
      mul_nonneg (sub_nonneg.mpr hge) (by linarith)
    linarith
  have hs_nat_lt : s < P.coeff 1 := Nat.cast_lt.mp hs_lt
  rw [hP0]; omega

end TheoremBR1R2

section TheoremBPolyDefs

def thmB_poly (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr)
    (k_num k_den : ℤ) (is_trap is_lin : Bool) : PolyExpr :=
  let mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  let mp1 := kpAdd m_p (kpConst 1)
  let rm1 := kpSub r_p (kpConst 1)
  let mp1t := kpMul mp1 t_n
  let denR0 := kpSub mp1t (kpMul rm1 t_d)
  let N_R := kpMul mt_r mp1t
  let D_R := kpMul t_d denR0
  let N_w_s := kpAdd (kpScale (k_den * k_den) (kpMul N_R N_R))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul N_R D_R))
      (kpScale (k_num * k_num) (kpMul D_R D_R)))
  let C_w_s := kpAdd (kpScale k_den N_R) (kpScale (2 * k_num) D_R)
  let D_w_s := kpScale k_den (kpMul D_R C_w_s)
  let wm_s := kpSub N_w_s (kpMul m_p D_w_s)
  let two_mr := kpAdd (kpScale 2 m_p) r_p
  let mrm1 := kpAdd m_p rm1
  let H_d := if is_trap then kpScale 2 (kpMul mp1 mrm1) else two_mr
  let S_num := if is_trap then
    kpSub (kpMul (kpMul wm_s t_d) (kpMul rm1 two_mr))
      (kpScale 2 (kpMul (kpMul rm1 (kpSub t_n t_d)) (kpMul D_w_s (kpMul mp1 mrm1))))
  else
    kpSub (kpScale 2 (kpMul (kpMul wm_s t_d) rm1))
      (kpMul (kpMul rm1 (kpSub t_n t_d)) (kpMul D_w_s two_mr))
  let S_den_p := kpMul (kpMul t_d t_n) H_d
  let S_den := kpMul D_w_s (kpMul t_n H_d)
  let diff_n := kpSub (kpMul rhs_n S_den) (kpMul rhs_d S_num)
  let L_n := N_w_s
  let L_d := kpScale k_den (kpMul mt_r (kpMul denR0 C_w_s))
  if is_lin then
    kpSub (kpMul diff_n mt_r) (kpMul (kpMul rhs_d S_den_p) (kpSub L_n L_d))
  else
    kpSub (kpMul diff_n (kpMul mt_r (kpAdd (kpScale 4 L_n) (kpScale 2 L_d))))
      (kpMul (kpMul rhs_d S_den_p) (kpMul (kpSub L_n L_d) (kpAdd L_n (kpScale 5 L_d))))

lemma thmB_eval_poly_gen {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (hB_pos : 0 < B)
    (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr)
    (x₀ x₁ x₂ x₃ : ℝ) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (k_num k_den : ℤ) (hk_den : 0 < k_den) (hk_num : 0 ≤ k_num)
    (is_trap is_lin : Bool)
    (hcert : (thmB_poly r_p m_p t_n t_d rhs_n rhs_d k_num k_den is_trap is_lin).checkKron = true)
    (he_r : r_p.eval x₀ x₁ x₂ x₃ = (r : ℝ))
    (he_m : m_p.eval x₀ x₁ x₂ x₃ = (m : ℝ))
    (ht_d_pos : 0 < t_d.eval x₀ x₁ x₂ x₃)
    (he_t : t_n.eval x₀ x₁ x₂ x₃ / t_d.eval x₀ x₁ x₂ x₃ = t)
    (hrhs_d_pos : 0 < rhs_d.eval x₀ x₁ x₂ x₃)
    (h_logB : rhs_n.eval x₀ x₁ x₂ x₃ / rhs_d.eval x₀ x₁ x₂ x₃ ≤ Real.log B)
    (hK_eq : kkK r = (k_num : ℝ) / (k_den : ℝ))
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : if is_trap then (m : ℝ) ≤
        (((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) +
          kkK r * ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + kkK r) /
            ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + 2 * kkK r)
      else
        (((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) +
          kkK r * ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + kkK r) /
            ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + 2 * kkK r) ≤ (m : ℝ)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hmt_r : 0 < (m : ℝ) * t - (r : ℝ) := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo
    linarith
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo
    nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := div_pos hmt_r h1p_pos
  have hK_pos : 0 < kkK r := kkK_pos_of_two_le (by omega)
  have hw1_gt : rR0 < w1 := by dsimp [w1]; exact lt_add_of_pos_right _ (by positivity)
  have hw1_pos : 0 < w1 := lt_trans hrR0_pos hw1_gt
  have hlf_gt1 : 1 < lf := by
    dsimp [lf]
    have h1 : 1 < w1 / rR0 := (one_lt_div hrR0_pos).mpr hw1_gt
    have hp_pos : 0 < p := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have : 0 < (r : ℝ) - 1 := by linarith
      dsimp [p]; positivity
    have h1p_le1 : 1 - p ≤ 1 := by linarith
    rw [lt_div_iff₀ h1p_pos]
    linarith
  have hP_pos : 0 < ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) := by
    apply Finset.prod_pos; intro j _; positivity
  have hev := PolyExpr.eval_nonneg_of_checkKron hx₀ hx₁ hx₂ hx₃ _ hcert
  set td_v := t_d.eval x₀ x₁ x₂ x₃
  set tn_v := t_n.eval x₀ x₁ x₂ x₃
  set rn_v := rhs_n.eval x₀ x₁ x₂ x₃
  set rd_v := rhs_d.eval x₀ x₁ x₂ x₃
  have htn_eq : tn_v = t * td_v := by rw [← he_t, div_mul_cancel₀ _ ht_d_pos.ne']
  have htn_pos : 0 < tn_v := by rw [htn_eq]; exact mul_pos ht_pos ht_d_pos
  have hdenR0_pos : 0 < ((m : ℝ) + 1) * tn_v - ((r : ℝ) - 1) * td_v := by
    rw [htn_eq]
    have h1 : 0 < ((m : ℝ) + 1) * t - ((r : ℝ) - 1) := by
      have : ((r : ℝ) - 1) < ((m : ℝ) + 1) * t := by
        have h := (div_lt_iff₀ hm_pos).mp ht_lo
        nlinarith
      linarith
    have heq : ((m : ℝ) + 1) * (t * td_v) - ((r : ℝ) - 1) * td_v =
        (((m : ℝ) + 1) * t - ((r : ℝ) - 1)) * td_v := by ring
    rw [heq]; exact mul_pos h1 ht_d_pos
  have hmt_v_pos : 0 < (m : ℝ) * tn_v - (r : ℝ) * td_v := by
    rw [htn_eq]
    have heq : (m : ℝ) * (t * td_v) - (r : ℝ) * td_v = ((m : ℝ) * t - (r : ℝ)) * td_v := by ring
    rw [heq]; exact mul_pos hmt_r ht_d_pos
  set mt_r_v := (m : ℝ) * tn_v - (r : ℝ) * td_v
  set mp1t_v := ((m : ℝ) + 1) * tn_v
  set denR0_v := mp1t_v - ((r : ℝ) - 1) * td_v
  set N_R_v := mt_r_v * mp1t_v
  set D_R_v := td_v * denR0_v
  set kd : ℝ := (k_den : ℝ)
  set kn : ℝ := (k_num : ℝ)
  have hkd_pos : 0 < kd := by dsimp [kd]; exact_mod_cast hk_den
  have hkn_nn : 0 ≤ kn := by dsimp [kn]; exact_mod_cast hk_num
  have hmp1t_pos : 0 < mp1t_v := by dsimp [mp1t_v]; positivity
  have hN_R_pos : 0 < N_R_v := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    dsimp [N_R_v, mp1t_v]; positivity
  have hD_R_pos : 0 < D_R_v := by dsimp [D_R_v]; positivity
  have hrR0_eq : rR0 = N_R_v / D_R_v := by
    dsimp [rR0, p, N_R_v, D_R_v, mt_r_v, mp1t_v, denR0_v]
    rw [htn_eq]
    have hne1 : ((m : ℝ) + 1) * t ≠ 0 := by positivity
    have hne2 : ((m : ℝ) + 1) * t - ((r : ℝ) - 1) ≠ 0 := by
      have h := (div_lt_iff₀ hm_pos).mp ht_lo
      linarith
    field_simp [ht_d_pos.ne', hne1, hne2]
  set N_w_v := kd * kd * (N_R_v * N_R_v) + 3 * kn * kd * (N_R_v * D_R_v) + kn * kn * (D_R_v * D_R_v)
  set C_w_v := kd * N_R_v + 2 * kn * D_R_v
  set D_w_v := kd * (D_R_v * C_w_v)
  have hC_w_pos : 0 < C_w_v := by dsimp [C_w_v]; positivity
  have hD_w_pos : 0 < D_w_v := by dsimp [D_w_v]; positivity
  have hw1_eq : w1 = N_w_v / D_w_v := by
    dsimp [w1]; rw [hrR0_eq, hK_eq]
    dsimp [N_w_v, D_w_v, C_w_v]
    have hcw_ne : N_R_v * kd + D_R_v * kn * 2 ≠ 0 := by linarith [hC_w_pos]
    field_simp [hD_R_pos.ne', hkd_pos.ne', hcw_ne]; ring
  have hlf_eq : lf = N_w_v / (kd * (mt_r_v * (denR0_v * C_w_v))) := by
    dsimp [lf]; rw [hw1_eq, hrR0_eq]
    have hp_eq : 1 - p = denR0_v / mp1t_v := by
      dsimp [p, denR0_v, mp1t_v]; rw [htn_eq]; field_simp [ht_d_pos.ne']
    rw [hp_eq]
    dsimp [D_w_v, D_R_v, N_R_v]
    field_simp [hmt_v_pos.ne', hmp1t_pos.ne', hdenR0_pos.ne', hC_w_pos.ne', hkd_pos.ne', ht_d_pos.ne']
  set L_n_v := N_w_v
  set L_d_v := kd * (mt_r_v * (denR0_v * C_w_v))
  have hL_d_pos : 0 < L_d_v := by dsimp [L_d_v]; positivity
  have hL_n_pos : 0 < L_n_v := by
    have : 0 < N_w_v / D_w_v := by rw [← hw1_eq]; exact hw1_pos
    exact (div_pos_iff_of_pos_right hD_w_pos).mp this
  set two_mr_v := 2 * (m : ℝ) + (r : ℝ)
  set mrm1_v := (m : ℝ) + ((r : ℝ) - 1)
  have h2mr_pos : 0 < two_mr_v := by dsimp [two_mr_v]; positivity
  have hmrm1_pos : 0 < mrm1_v := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [mrm1_v]; linarith
  set wm_v := N_w_v - (m : ℝ) * D_w_v
  set H_d_v : ℝ := if is_trap then 2 * (((m : ℝ) + 1) * mrm1_v) else two_mr_v
  set S_num_v : ℝ := if is_trap then
    wm_v * td_v * (((r : ℝ) - 1) * two_mr_v) - 2 * (((r : ℝ) - 1) * (tn_v - td_v) * (D_w_v * (((m : ℝ) + 1) * mrm1_v)))
  else
    2 * (wm_v * td_v * ((r : ℝ) - 1)) - ((r : ℝ) - 1) * (tn_v - td_v) * (D_w_v * two_mr_v)
  set S_den_p_v := td_v * tn_v * H_d_v
  set L_com_v := kd * denR0_v * C_w_v
  have hH_d_pos : 0 < H_d_v := by
    by_cases ht_b : is_trap <;> simp only [H_d_v, ht_b, ↓reduceIte] <;> positivity
  have hS_den_p_pos : 0 < S_den_p_v := by dsimp [S_den_p_v]; positivity
  have hL_com_pos : 0 < L_com_v := by dsimp [L_com_v]; positivity
  have hS_den_eq : D_w_v * (tn_v * H_d_v) = L_com_v * S_den_p_v := by
    dsimp [D_w_v, D_R_v, L_com_v, S_den_p_v]; ring
  have hL_d_eq : L_d_v = mt_r_v * L_com_v := by
    dsimp [L_d_v, L_com_v]; ring
  have h_logP_ub : Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) ≤
      S_num_v / (L_com_v * S_den_p_v) := by
    by_cases ht_b : is_trap
    · simp only [ht_b, ↓reduceIte] at hwm
      have htr := thmB_log_prod_ub_trap (r := r) (m := m) (by omega) hm ht_pos hw1_pos hwm
      refine le_trans htr (le_of_eq ?_)
      have h_dw_eq : D_w_v = td_v * L_com_v := by dsimp [D_w_v, D_R_v, L_com_v]; ring
      have hw1_div : w1 = N_w_v / D_w_v := hw1_eq
      dsimp only [S_num_v, H_d_v, S_den_p_v, wm_v, mrm1_v, two_mr_v]
      simp only [ht_b, ↓reduceIte]
      rw [hw1_div, htn_eq, h_dw_eq]
      have htd_ne : td_v ≠ 0 := ht_d_pos.ne'
      have hLc_ne : L_com_v ≠ 0 := hL_com_pos.ne'
      set amr := (m : ℝ) + (r : ℝ) - 1
      have hamr_eq : (m : ℝ) + ((r : ℝ) - 1) = amr := by dsimp [amr]; ring
      have hamr_ne : amr ≠ 0 := by dsimp [amr]; linarith [hmrm1_pos]
      rw [hamr_eq]
      generalize N_w_v = aNw; generalize L_com_v = aLc at hLc_ne ⊢; generalize td_v = atd at htd_ne ⊢
      generalize amr = aMR at hamr_ne ⊢
      field_simp [ht_pos.ne', htd_ne, hLc_ne, hamr_ne]
    · simp only [ht_b, Bool.false_eq_true, ↓reduceIte] at hwm
      have hj := thmB_log_prod_ub_jens (r := r) (m := m) (by omega) hm ht_pos hw1_pos hwm
      refine le_trans hj (le_of_eq ?_)
      have h_dw_eq : D_w_v = td_v * L_com_v := by dsimp [D_w_v, D_R_v, L_com_v]; ring
      have hw1_div : w1 = N_w_v / D_w_v := hw1_eq
      dsimp only [S_num_v, H_d_v, S_den_p_v, wm_v, two_mr_v]
      simp only [ht_b, Bool.false_eq_true, ↓reduceIte]
      rw [hw1_div, htn_eq, h_dw_eq]
      have htd_ne : td_v ≠ 0 := ht_d_pos.ne'
      have hLc_ne : L_com_v ≠ 0 := hL_com_pos.ne'
      have h2mr_ne : 2 * (m : ℝ) + (r : ℝ) ≠ 0 := h2mr_pos.ne'
      generalize N_w_v = aNw; generalize L_com_v = aLc at hLc_ne ⊢; generalize td_v = atd at htd_ne ⊢
      field_simp [ht_pos.ne', htd_ne, hLc_ne, h2mr_ne]
  set p_mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  set p_mp1 := kpAdd m_p (kpConst 1)
  set p_rm1 := kpSub r_p (kpConst 1)
  set p_mp1t := kpMul p_mp1 t_n
  set p_denR0 := kpSub p_mp1t (kpMul p_rm1 t_d)
  set p_NR := kpMul p_mt_r p_mp1t
  set p_DR := kpMul t_d p_denR0
  set p_Nw := kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))
  set p_Cw := kpAdd (kpScale k_den p_NR) (kpScale (2 * k_num) p_DR)
  set p_Dw := kpScale k_den (kpMul p_DR p_Cw)
  set p_wm := kpSub p_Nw (kpMul m_p p_Dw)
  set p_two_mr := kpAdd (kpScale 2 m_p) r_p
  set p_mrm1 := kpAdd m_p p_rm1
  set p_Hd := if is_trap then kpScale 2 (kpMul p_mp1 p_mrm1) else p_two_mr
  set p_Snum := if is_trap then
    kpSub (kpMul (kpMul p_wm t_d) (kpMul p_rm1 p_two_mr))
      (kpScale 2 (kpMul (kpMul p_rm1 (kpSub t_n t_d)) (kpMul p_Dw (kpMul p_mp1 p_mrm1))))
  else
    kpSub (kpScale 2 (kpMul (kpMul p_wm t_d) p_rm1))
      (kpMul (kpMul p_rm1 (kpSub t_n t_d)) (kpMul p_Dw p_two_mr))
  set p_Sdenp := kpMul (kpMul t_d t_n) p_Hd
  set p_Sden := kpMul p_Dw (kpMul t_n p_Hd)
  set p_diff := kpSub (kpMul rhs_n p_Sden) (kpMul rhs_d p_Snum)
  set p_Ld := kpScale k_den (kpMul p_mt_r (kpMul p_denR0 p_Cw))
  have h_mt_r_e : p_mt_r.eval x₀ x₁ x₂ x₃ = mt_r_v := by simp [p_mt_r, he_r, he_m]; ring
  have h_mp1_e : p_mp1.eval x₀ x₁ x₂ x₃ = (m : ℝ) + 1 := by simp [p_mp1, he_m]
  have h_rm1_e : p_rm1.eval x₀ x₁ x₂ x₃ = (r : ℝ) - 1 := by simp [p_rm1, he_r]
  have h_mp1t_e : p_mp1t.eval x₀ x₁ x₂ x₃ = mp1t_v := by simp [p_mp1t, h_mp1_e]; ring
  have h_denR0_e : p_denR0.eval x₀ x₁ x₂ x₃ = denR0_v := by simp [p_denR0, h_mp1t_e, h_rm1_e]; ring
  have h_NR_e : p_NR.eval x₀ x₁ x₂ x₃ = N_R_v := by simp [p_NR, h_mt_r_e, h_mp1t_e]; ring
  have h_DR_e : p_DR.eval x₀ x₁ x₂ x₃ = D_R_v := by simp [p_DR, h_denR0_e]; ring
  have h_Cw_e : p_Cw.eval x₀ x₁ x₂ x₃ = C_w_v := by
    dsimp only [p_Cw]
    rw [eval_kpAdd, eval_kpScale, eval_kpScale, h_NR_e, h_DR_e]
    push_cast; rfl
  have h_Nw_e : p_Nw.eval x₀ x₁ x₂ x₃ = N_w_v := by
    change (kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
      (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))).eval x₀ x₁ x₂ x₃ = N_w_v
    rw [eval_kpAdd, eval_kpAdd, eval_kpScale, eval_kpScale, eval_kpScale,
      eval_kpMul (p := p_NR) (q := p_NR), eval_kpMul (p := p_NR) (q := p_DR), eval_kpMul (p := p_DR) (q := p_DR),
      h_NR_e, h_DR_e]
    push_cast; dsimp [N_w_v]; ring
  have h_Dw_e : p_Dw.eval x₀ x₁ x₂ x₃ = D_w_v := by
    dsimp only [p_Dw]
    rw [eval_kpScale, eval_kpMul (p := p_DR) (q := p_Cw), h_DR_e, h_Cw_e]
  have h_wm_e : p_wm.eval x₀ x₁ x₂ x₃ = wm_v := by
    dsimp only [p_wm]
    rw [eval_kpSub, eval_kpMul (p := m_p) (q := p_Dw), h_Nw_e, h_Dw_e, he_m]
  have h_2mr_e : p_two_mr.eval x₀ x₁ x₂ x₃ = two_mr_v := by
    dsimp only [p_two_mr]
    rw [eval_kpAdd, eval_kpScale, he_m, he_r]; push_cast; dsimp [two_mr_v]
  have h_mrm1_e : p_mrm1.eval x₀ x₁ x₂ x₃ = mrm1_v := by
    dsimp only [p_mrm1]
    rw [eval_kpAdd, h_rm1_e, he_m]
  have h_Hd_e : p_Hd.eval x₀ x₁ x₂ x₃ = H_d_v := by
    by_cases ht_b : is_trap
    · simp only [p_Hd, H_d_v, ht_b, ↓reduceIte]
      rw [eval_kpScale, eval_kpMul (p := p_mp1) (q := p_mrm1), h_mp1_e, h_mrm1_e]; push_cast; rfl
    · simp only [p_Hd, H_d_v, ht_b, Bool.false_eq_true, ↓reduceIte, h_2mr_e]
  have h_Snum_e : p_Snum.eval x₀ x₁ x₂ x₃ = S_num_v := by
    by_cases ht_b : is_trap
    · simp only [p_Snum, S_num_v, ht_b, ↓reduceIte]
      rw [eval_kpSub,
        eval_kpMul (p := kpMul p_wm t_d) (q := kpMul p_rm1 p_two_mr),
        eval_kpMul (p := p_wm) (q := t_d),
        eval_kpMul (p := p_rm1) (q := p_two_mr),
        eval_kpScale,
        eval_kpMul (p := kpMul p_rm1 (kpSub t_n t_d)) (q := kpMul p_Dw (kpMul p_mp1 p_mrm1)),
        eval_kpMul (p := p_rm1) (q := kpSub t_n t_d),
        eval_kpSub (p := t_n) (q := t_d),
        eval_kpMul (p := p_Dw) (q := kpMul p_mp1 p_mrm1),
        eval_kpMul (p := p_mp1) (q := p_mrm1),
        h_wm_e, h_rm1_e, h_2mr_e, h_Dw_e, h_mp1_e, h_mrm1_e]
      push_cast; rfl
    · simp only [p_Snum, S_num_v, ht_b, Bool.false_eq_true, ↓reduceIte]
      rw [eval_kpSub, eval_kpScale,
        eval_kpMul (p := kpMul p_wm t_d) (q := p_rm1),
        eval_kpMul (p := p_wm) (q := t_d),
        eval_kpMul (p := kpMul p_rm1 (kpSub t_n t_d)) (q := kpMul p_Dw p_two_mr),
        eval_kpMul (p := p_rm1) (q := kpSub t_n t_d),
        eval_kpSub (p := t_n) (q := t_d),
        eval_kpMul (p := p_Dw) (q := p_two_mr),
        h_wm_e, h_rm1_e, h_Dw_e, h_2mr_e]
      push_cast; rfl
  have h_Sdenp_e : p_Sdenp.eval x₀ x₁ x₂ x₃ = S_den_p_v := by
    dsimp only [p_Sdenp]
    rw [eval_kpMul (p := kpMul t_d t_n) (q := p_Hd), eval_kpMul (p := t_d) (q := t_n), h_Hd_e]
  have h_Sden_e : p_Sden.eval x₀ x₁ x₂ x₃ = L_com_v * S_den_p_v := by
    dsimp only [p_Sden]
    rw [eval_kpMul (p := p_Dw) (q := kpMul t_n p_Hd), eval_kpMul (p := t_n) (q := p_Hd),
      h_Dw_e, h_Hd_e, ← hS_den_eq]
  have h_diff_e : p_diff.eval x₀ x₁ x₂ x₃ = rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v := by
    dsimp only [p_diff]
    rw [eval_kpSub, eval_kpMul (p := rhs_n) (q := p_Sden), eval_kpMul (p := rhs_d) (q := p_Snum),
      h_Sden_e, h_Snum_e]
  have h_Ld_e : p_Ld.eval x₀ x₁ x₂ x₃ = L_d_v := by
    dsimp only [p_Ld]
    rw [eval_kpScale, eval_kpMul (p := p_mt_r) (q := kpMul p_denR0 p_Cw),
      eval_kpMul (p := p_denR0) (q := p_Cw), h_mt_r_e, h_denR0_e, h_Cw_e]
  have hev_rw : (thmB_poly r_p m_p t_n t_d rhs_n rhs_d k_num k_den is_trap is_lin).eval x₀ x₁ x₂ x₃ =
      if is_lin then
        (rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v) * mt_r_v - (rd_v * S_den_p_v) * (L_n_v - L_d_v)
      else
        (rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v) * (mt_r_v * (4 * L_n_v + 2 * L_d_v)) -
          (rd_v * S_den_p_v) * ((L_n_v - L_d_v) * (L_n_v + 5 * L_d_v)) := by
    have hpoly_rw : thmB_poly r_p m_p t_n t_d rhs_n rhs_d k_num k_den is_trap is_lin =
        if is_lin then
          kpSub (kpMul p_diff p_mt_r) (kpMul (kpMul rhs_d p_Sdenp) (kpSub p_Nw p_Ld))
        else
          kpSub (kpMul p_diff (kpMul p_mt_r (kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld))))
            (kpMul (kpMul rhs_d p_Sdenp) (kpMul (kpSub p_Nw p_Ld) (kpAdd p_Nw (kpScale 5 p_Ld)))) := rfl
    rw [hpoly_rw]
    by_cases hl : is_lin
    · simp only [hl, ↓reduceIte]
      rw [eval_kpSub, eval_kpMul (p := p_diff) (q := p_mt_r),
        eval_kpMul (p := kpMul rhs_d p_Sdenp) (q := kpSub p_Nw p_Ld),
        eval_kpMul (p := rhs_d) (q := p_Sdenp), eval_kpSub (p := p_Nw) (q := p_Ld),
        h_diff_e, h_mt_r_e, h_Sdenp_e, h_Nw_e, h_Ld_e]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      rw [eval_kpSub,
        eval_kpMul (p := p_diff) (q := kpMul p_mt_r (kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld))),
        eval_kpMul (p := p_mt_r) (q := kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld)),
        eval_kpAdd (p := kpScale 4 p_Nw) (q := kpScale 2 p_Ld),
        eval_kpScale (p := p_Nw), eval_kpScale (p := p_Ld),
        eval_kpMul (p := kpMul rhs_d p_Sdenp) (q := kpMul (kpSub p_Nw p_Ld) (kpAdd p_Nw (kpScale 5 p_Ld))),
        eval_kpMul (p := rhs_d) (q := p_Sdenp),
        eval_kpMul (p := kpSub p_Nw p_Ld) (q := kpAdd p_Nw (kpScale 5 p_Ld)),
        eval_kpSub (p := p_Nw) (q := p_Ld),
        eval_kpAdd (p := p_Nw) (q := kpScale 5 p_Ld),
        eval_kpScale (p := p_Ld),
        h_diff_e, h_mt_r_e, h_Sdenp_e, h_Nw_e, h_Ld_e]
      push_cast; rfl
  -- Wait: let's finish via thmB_of_log_ineq cleanly!
  refine thmB_of_log_ineq hP_pos (lt_trans zero_lt_one hlf_gt1) hB_pos ?_
  have hlog_lf : Real.log lf ≤ (if is_lin then (L_n_v - L_d_v) / L_d_v
      else (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * (4 * L_n_v + 2 * L_d_v))) := by
    by_cases hl : is_lin
    · simp only [hl, ↓reduceIte]
      have h1 := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hlf_gt1)
      have hlf_eq' : lf = L_n_v / L_d_v := hlf_eq
      have h2 : lf - 1 = (L_n_v - L_d_v) / L_d_v := by rw [hlf_eq']; field_simp [hL_d_pos.ne']
      linarith
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      have h1 := thmB_log1p_ub hlf_gt1.le
      have hlf_eq' : lf = L_n_v / L_d_v := hlf_eq
      have h2 : (lf - 1) * (lf + 5) / (4 * lf + 2) =
          (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * (4 * L_n_v + 2 * L_d_v)) := by
        rw [hlf_eq']; field_simp [hL_d_pos.ne']
      linarith
  have h_diff_nonneg : Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) +
      Real.log lf ≤ rn_v / rd_v := by
    rw [hev_rw] at hev
    by_cases hl : is_lin
    · simp only [hl, ↓reduceIte] at hev hlog_lf
      have hden_pos : 0 < rd_v * L_com_v * S_den_p_v * mt_r_v :=
        mul_pos (mul_pos (mul_pos hrhs_d_pos hL_com_pos) hS_den_p_pos) hmt_v_pos
      have hineq : S_num_v / (L_com_v * S_den_p_v) + (L_n_v - L_d_v) / L_d_v ≤ rn_v / rd_v := by
        rw [← sub_nonneg]
        have heq : rn_v / rd_v - (S_num_v / (L_com_v * S_den_p_v) + (L_n_v - L_d_v) / L_d_v) =
            ((rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v) * mt_r_v -
              (rd_v * S_den_p_v) * (L_n_v - L_d_v)) / (rd_v * L_com_v * S_den_p_v * mt_r_v) := by
          rw [hL_d_eq]
          have hrd_ne := hrhs_d_pos.ne'; have hLc_ne := hL_com_pos.ne'
          have hSd_ne := hS_den_p_pos.ne'; have hmt_ne := hmt_v_pos.ne'
          generalize rn_v = arn; generalize rd_v = ard at hrd_ne ⊢
          generalize S_num_v = aSn; generalize L_com_v = aLc at hLc_ne ⊢
          generalize S_den_p_v = aSd at hSd_ne ⊢; generalize mt_r_v = amt at hmt_ne ⊢
          generalize L_n_v = aLn
          field_simp [hrd_ne, hLc_ne, hSd_ne, hmt_ne]; ring
        rw [heq]; exact div_nonneg hev hden_pos.le
      linarith
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hev hlog_lf
      have h42_pos : 0 < 4 * L_n_v + 2 * L_d_v :=
        add_pos (mul_pos (by norm_num) hL_n_pos) (mul_pos (by norm_num) hL_d_pos)
      have hden_pos : 0 < rd_v * L_com_v * S_den_p_v * mt_r_v * (4 * L_n_v + 2 * L_d_v) :=
        mul_pos (mul_pos (mul_pos (mul_pos hrhs_d_pos hL_com_pos) hS_den_p_pos) hmt_v_pos) h42_pos
      have hineq : S_num_v / (L_com_v * S_den_p_v) +
          (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * (4 * L_n_v + 2 * L_d_v)) ≤ rn_v / rd_v := by
        rw [← sub_nonneg]
        set a42 := 4 * L_n_v + 2 * L_d_v
        have ha42_ne : a42 ≠ 0 := h42_pos.ne'
        have heq : rn_v / rd_v - (S_num_v / (L_com_v * S_den_p_v) +
              (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * a42)) =
            ((rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v) * (mt_r_v * a42) -
              (rd_v * S_den_p_v) * ((L_n_v - L_d_v) * (L_n_v + 5 * L_d_v))) /
              (rd_v * L_com_v * S_den_p_v * mt_r_v * a42) := by
          rw [hL_d_eq]
          have hrd_ne := hrhs_d_pos.ne'; have hLc_ne := hL_com_pos.ne'
          have hSd_ne := hS_den_p_pos.ne'; have hmt_ne := hmt_v_pos.ne'
          generalize rn_v = arn; generalize rd_v = ard at hrd_ne ⊢
          generalize S_num_v = aSn; generalize L_com_v = aLc at hLc_ne ⊢
          generalize S_den_p_v = aSd at hSd_ne ⊢; generalize mt_r_v = amt at hmt_ne ⊢
          generalize L_n_v = aLn; generalize a42 = a42v at ha42_ne ⊢
          field_simp [hrd_ne, hLc_ne, hSd_ne, hmt_ne, ha42_ne]; ring
        rw [heq]; exact div_nonneg hev hden_pos.le
      linarith
  exact le_trans h_diff_nonneg h_logB

end TheoremBPolyDefs

section TheoremBPolyDefsExtra

def thmB_poly_s6 (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr) : PolyExpr :=
  let mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  let mp1 := kpAdd m_p (kpConst 6)
  let rm1 := kpSub r_p (kpConst 6)
  let mp1t := kpMul mp1 t_n
  let denR0 := kpSub mp1t (kpMul rm1 t_d)
  let N_R := kpMul mt_r mp1t
  let D_R := kpMul t_d denR0
  let N_w := kpAdd (kpMul N_R N_R) (kpAdd (kpScale 36 (kpMul N_R D_R)) (kpScale 144 (kpMul D_R D_R)))
  let C_w := kpAdd N_R (kpScale 24 D_R)
  let D_w := kpMul D_R C_w
  let wm := kpSub N_w (kpMul m_p D_w)
  let two_mr := kpAdd (kpScale 2 m_p) r_p
  let S_num := kpSub (kpScale 2 (kpMul (kpMul wm t_d) rm1))
    (kpMul (kpMul rm1 (kpSub t_n t_d)) (kpMul D_w two_mr))
  let S_den_p := kpScale 6 (kpMul (kpMul t_d t_n) two_mr)
  let S_den := kpScale 6 (kpMul D_w (kpMul t_n two_mr))
  let diff_n := kpSub (kpMul rhs_n S_den) (kpMul rhs_d S_num)
  let L_n := N_w
  let L_d := kpMul mt_r (kpMul denR0 C_w)
  kpSub (kpMul diff_n (kpMul mt_r (kpAdd (kpScale 4 L_n) (kpScale 2 L_d))))
    (kpMul (kpMul rhs_d S_den_p) (kpMul (kpSub L_n L_d) (kpAdd L_n (kpScale 5 L_d))))

lemma thmB_eval_poly_s6 {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (hB_pos : 0 < B)
    (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr)
    (x₀ x₁ x₂ x₃ : ℝ) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hcert : (thmB_poly_s6 r_p m_p t_n t_d rhs_n rhs_d).checkKron = true)
    (he_r : r_p.eval x₀ x₁ x₂ x₃ = 6 * (r : ℝ))
    (he_m : m_p.eval x₀ x₁ x₂ x₃ = 6 * (m : ℝ))
    (ht_d_pos : 0 < t_d.eval x₀ x₁ x₂ x₃)
    (he_t : t_n.eval x₀ x₁ x₂ x₃ / t_d.eval x₀ x₁ x₂ x₃ = t)
    (hrhs_d_pos : 0 < rhs_d.eval x₀ x₁ x₂ x₃)
    (h_logB : rhs_n.eval x₀ x₁ x₂ x₃ / rhs_d.eval x₀ x₁ x₂ x₃ ≤ Real.log B)
    (hK_eq : kkK r = 2)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))
      rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r) ≤ (m : ℝ)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hmt_r : 0 < (m : ℝ) * t - (r : ℝ) := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo
    linarith
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo
    nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := div_pos hmt_r h1p_pos
  have hw1_gt : rR0 < w1 := by dsimp [w1]; rw [hK_eq]; exact lt_add_of_pos_right _ (by positivity)
  have hw1_pos : 0 < w1 := lt_trans hrR0_pos hw1_gt
  have hlf_gt1 : 1 < lf := by
    dsimp [lf]
    have h1 : 1 < w1 / rR0 := (one_lt_div hrR0_pos).mpr hw1_gt
    have hp_pos : 0 < p := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have : 0 < (r : ℝ) - 1 := by linarith
      dsimp [p]; positivity
    have h1p_le1 : 1 - p ≤ 1 := by linarith
    rw [lt_div_iff₀ h1p_pos]; linarith
  have hP_pos : 0 < ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) :=
    Finset.prod_pos fun _ _ => by positivity
  have hev := PolyExpr.eval_nonneg_of_checkKron hx₀ hx₁ hx₂ hx₃ _ hcert
  set td_v := t_d.eval x₀ x₁ x₂ x₃
  set tn_v := t_n.eval x₀ x₁ x₂ x₃
  set rn_v := rhs_n.eval x₀ x₁ x₂ x₃
  set rd_v := rhs_d.eval x₀ x₁ x₂ x₃
  have htn_eq : tn_v = t * td_v := by rw [← he_t, div_mul_cancel₀ _ ht_d_pos.ne']
  have htn_pos : 0 < tn_v := by rw [htn_eq]; exact mul_pos ht_pos ht_d_pos
  set mt_r_v := 6 * ((m : ℝ) * tn_v - (r : ℝ) * td_v)
  set mp1t_v := 6 * (((m : ℝ) + 1) * tn_v)
  set denR0_v := 6 * (((m : ℝ) + 1) * tn_v - ((r : ℝ) - 1) * td_v)
  set N_R_v := mt_r_v * mp1t_v
  set D_R_v := td_v * denR0_v
  have hmt_v_pos : 0 < mt_r_v := by dsimp [mt_r_v]; rw [htn_eq]; nlinarith
  have hmp1t_pos : 0 < mp1t_v := by dsimp [mp1t_v]; positivity
  have hdenR0_pos : 0 < denR0_v := by
    dsimp [denR0_v]; rw [htn_eq]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo
    nlinarith
  have hD_R_pos : 0 < D_R_v := by dsimp [D_R_v]; positivity
  have hN_R_pos : 0 < N_R_v := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    dsimp [N_R_v, mp1t_v]; positivity
  have hrR0_eq : 6 * rR0 = N_R_v / D_R_v := by
    dsimp [rR0, p, N_R_v, D_R_v, mt_r_v, mp1t_v, denR0_v]
    rw [htn_eq]
    have hne1 : ((m : ℝ) + 1) * t ≠ 0 := by positivity
    have hne2 : ((m : ℝ) + 1) * t - ((r : ℝ) - 1) ≠ 0 := by
      have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    field_simp [ht_d_pos.ne', hne1, hne2]
  set N_w_v := N_R_v * N_R_v + 36 * (N_R_v * D_R_v) + 144 * (D_R_v * D_R_v)
  set C_w_v := N_R_v + 24 * D_R_v
  set D_w_v := D_R_v * C_w_v
  have hC_w_pos : 0 < C_w_v := by dsimp [C_w_v]; positivity
  have hD_w_pos : 0 < D_w_v := by dsimp [D_w_v]; positivity
  have hw1_eq : 6 * w1 = N_w_v / D_w_v := by
    dsimp [w1]; rw [hK_eq]
    have h1 : 6 * (rR0 + 2 * (rR0 + 2) / (rR0 + 2 * 2)) =
        ((6 * rR0) ^ 2 + 36 * (6 * rR0) + 144) / ((6 * rR0) + 24) := by
      have hne : rR0 + 2 * 2 ≠ 0 := by positivity
      have hne2 : 6 * rR0 + 24 ≠ 0 := by positivity
      field_simp; ring
    rw [h1, hrR0_eq]; dsimp [N_w_v, D_w_v, C_w_v]; field_simp [hD_R_pos.ne']
  have hlf_eq : lf = N_w_v / (mt_r_v * (denR0_v * C_w_v)) := by
    dsimp [lf]
    have h1 : w1 / rR0 = (6 * w1) / (6 * rR0) := by ring
    rw [h1, hw1_eq, hrR0_eq]
    have hp_eq : 1 - p = denR0_v / mp1t_v := by
      dsimp [p, denR0_v, mp1t_v]; rw [htn_eq]; field_simp [ht_d_pos.ne']
    rw [hp_eq]; dsimp [D_w_v, D_R_v, N_R_v]
    field_simp [hmt_v_pos.ne', hmp1t_pos.ne', hdenR0_pos.ne', hC_w_pos.ne', ht_d_pos.ne']
  set L_n_v := N_w_v
  set L_d_v := mt_r_v * (denR0_v * C_w_v)
  have hL_d_pos : 0 < L_d_v := by dsimp [L_d_v]; positivity
  set two_mr_v := 6 * (2 * (m : ℝ) + (r : ℝ))
  have h2mr_pos : 0 < two_mr_v := by dsimp [two_mr_v]; positivity
  set wm_v := N_w_v - 6 * (m : ℝ) * D_w_v
  set rm1_v := 6 * ((r : ℝ) - 1)
  set S_num_v := 2 * (wm_v * td_v * rm1_v) - rm1_v * (tn_v - td_v) * (D_w_v * two_mr_v)
  set S_den_p_v := 6 * (td_v * tn_v * two_mr_v)
  set L_com_v := denR0_v * C_w_v
  have hS_den_p_pos : 0 < S_den_p_v := by dsimp [S_den_p_v]; positivity
  have hL_com_pos : 0 < L_com_v := by dsimp [L_com_v]; positivity
  have h_logP_ub : Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) ≤
      S_num_v / (L_com_v * S_den_p_v) := by
    have hj := thmB_log_prod_ub_jens (r := r) (m := m) (by omega) hm ht_pos hw1_pos hwm
    refine le_trans hj (le_of_eq ?_)
    have h_dw_eq : D_w_v = td_v * L_com_v := by dsimp [D_w_v, D_R_v, L_com_v]; ring
    have hw1_div : w1 = N_w_v / (6 * D_w_v) := by
      rw [eq_div_iff (by positivity : (6 : ℝ) * D_w_v ≠ 0), show w1 * (6 * D_w_v) = (6 * w1) * D_w_v by ring,
        hw1_eq, div_mul_cancel₀ _ hD_w_pos.ne']
    dsimp only [S_num_v, S_den_p_v, wm_v, rm1_v, two_mr_v]
    rw [hw1_div, htn_eq, h_dw_eq]
    have htd_ne : td_v ≠ 0 := ht_d_pos.ne'
    have hLc_ne : L_com_v ≠ 0 := hL_com_pos.ne'
    have h2mr_ne : 6 * (2 * (m : ℝ) + (r : ℝ)) ≠ 0 := h2mr_pos.ne'
    generalize N_w_v = aNw; generalize L_com_v = aLc at hLc_ne ⊢; generalize td_v = atd at htd_ne ⊢
    field_simp [ht_pos.ne', htd_ne, hLc_ne, h2mr_ne]
  set p_mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  set p_mp1 := kpAdd m_p (kpConst 6)
  set p_rm1 := kpSub r_p (kpConst 6)
  set p_mp1t := kpMul p_mp1 t_n
  set p_denR0 := kpSub p_mp1t (kpMul p_rm1 t_d)
  set p_NR := kpMul p_mt_r p_mp1t
  set p_DR := kpMul t_d p_denR0
  set p_Nw := kpAdd (kpMul p_NR p_NR) (kpAdd (kpScale 36 (kpMul p_NR p_DR)) (kpScale 144 (kpMul p_DR p_DR)))
  set p_Cw := kpAdd p_NR (kpScale 24 p_DR)
  set p_Dw := kpMul p_DR p_Cw
  set p_wm := kpSub p_Nw (kpMul m_p p_Dw)
  set p_2mr := kpAdd (kpScale 2 m_p) r_p
  set p_Snum := kpSub (kpScale 2 (kpMul (kpMul p_wm t_d) p_rm1)) (kpMul (kpMul p_rm1 (kpSub t_n t_d)) (kpMul p_Dw p_2mr))
  set p_Sdenp := kpScale 6 (kpMul (kpMul t_d t_n) p_2mr)
  set p_Sden := kpScale 6 (kpMul p_Dw (kpMul t_n p_2mr))
  set p_diff := kpSub (kpMul rhs_n p_Sden) (kpMul rhs_d p_Snum)
  set p_Ld := kpMul p_mt_r (kpMul p_denR0 p_Cw)
  have h_mt_r_e : p_mt_r.eval x₀ x₁ x₂ x₃ = mt_r_v := by simp [p_mt_r, he_r, he_m]; ring
  have h_mp1t_e : p_mp1t.eval x₀ x₁ x₂ x₃ = mp1t_v := by simp [p_mp1t, p_mp1, he_m]; ring
  have h_rm1_e : p_rm1.eval x₀ x₁ x₂ x₃ = rm1_v := by simp [p_rm1, he_r]; dsimp [rm1_v]; ring
  have h_denR0_e : p_denR0.eval x₀ x₁ x₂ x₃ = denR0_v := by simp [p_denR0, h_mp1t_e, h_rm1_e]; dsimp [denR0_v, mp1t_v, rm1_v]; ring
  have h_NR_e : p_NR.eval x₀ x₁ x₂ x₃ = N_R_v := by simp [p_NR, h_mt_r_e, h_mp1t_e]; rfl
  have h_DR_e : p_DR.eval x₀ x₁ x₂ x₃ = D_R_v := by simp [p_DR, h_denR0_e]; rfl
  have h_Cw_e : p_Cw.eval x₀ x₁ x₂ x₃ = C_w_v := by simp [p_Cw, h_NR_e, h_DR_e]; rfl
  have h_Nw_e : p_Nw.eval x₀ x₁ x₂ x₃ = N_w_v := by
    change (kpAdd (kpMul p_NR p_NR) (kpAdd (kpScale 36 (kpMul p_NR p_DR)) (kpScale 144 (kpMul p_DR p_DR)))).eval x₀ x₁ x₂ x₃ = N_w_v
    rw [eval_kpAdd, eval_kpAdd, eval_kpScale, eval_kpScale,
      eval_kpMul (p := p_NR) (q := p_NR), eval_kpMul (p := p_NR) (q := p_DR), eval_kpMul (p := p_DR) (q := p_DR),
      h_NR_e, h_DR_e]
    push_cast; dsimp [N_w_v]; ring
  have h_Dw_e : p_Dw.eval x₀ x₁ x₂ x₃ = D_w_v := by
    dsimp only [p_Dw]; rw [eval_kpMul (p := p_DR) (q := p_Cw), h_DR_e, h_Cw_e]
  have h_wm_e : p_wm.eval x₀ x₁ x₂ x₃ = wm_v := by
    dsimp only [p_wm]; rw [eval_kpSub, eval_kpMul (p := m_p) (q := p_Dw), h_Nw_e, h_Dw_e, he_m]
  have h_2mr_e : p_2mr.eval x₀ x₁ x₂ x₃ = two_mr_v := by
    dsimp only [p_2mr]; rw [eval_kpAdd, eval_kpScale, he_m, he_r]; push_cast; dsimp [two_mr_v]; ring
  have h_Snum_e : p_Snum.eval x₀ x₁ x₂ x₃ = S_num_v := by
    dsimp only [p_Snum]
    rw [eval_kpSub, eval_kpScale,
      eval_kpMul (p := kpMul p_wm t_d) (q := p_rm1), eval_kpMul (p := p_wm) (q := t_d),
      eval_kpMul (p := kpMul p_rm1 (kpSub t_n t_d)) (q := kpMul p_Dw p_2mr),
      eval_kpMul (p := p_rm1) (q := kpSub t_n t_d), eval_kpSub (p := t_n) (q := t_d),
      eval_kpMul (p := p_Dw) (q := p_2mr), h_wm_e, h_rm1_e, h_Dw_e, h_2mr_e]
    push_cast; rfl
  have h_Sdenp_e : p_Sdenp.eval x₀ x₁ x₂ x₃ = S_den_p_v := by
    dsimp only [p_Sdenp]
    rw [eval_kpScale, eval_kpMul (p := kpMul t_d t_n) (q := p_2mr), eval_kpMul (p := t_d) (q := t_n), h_2mr_e]
    push_cast; rfl
  have h_Sden_e : p_Sden.eval x₀ x₁ x₂ x₃ = L_com_v * S_den_p_v := by
    dsimp only [p_Sden]
    rw [eval_kpScale, eval_kpMul (p := p_Dw) (q := kpMul t_n p_2mr), eval_kpMul (p := t_n) (q := p_2mr), h_Dw_e, h_2mr_e]
    push_cast; dsimp [D_w_v, D_R_v, L_com_v, S_den_p_v]; ring
  have h_diff_e : p_diff.eval x₀ x₁ x₂ x₃ = rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v := by
    dsimp only [p_diff]; rw [eval_kpSub, eval_kpMul (p := rhs_n) (q := p_Sden), eval_kpMul (p := rhs_d) (q := p_Snum), h_Sden_e, h_Snum_e]
  have h_Ld_e : p_Ld.eval x₀ x₁ x₂ x₃ = L_d_v := by
    dsimp only [p_Ld]; rw [eval_kpMul (p := p_mt_r) (q := kpMul p_denR0 p_Cw), eval_kpMul (p := p_denR0) (q := p_Cw), h_mt_r_e, h_denR0_e, h_Cw_e]
  have hev_rw : (thmB_poly_s6 r_p m_p t_n t_d rhs_n rhs_d).eval x₀ x₁ x₂ x₃ =
      (rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v) * (mt_r_v * (4 * L_n_v + 2 * L_d_v)) -
        (rd_v * S_den_p_v) * ((L_n_v - L_d_v) * (L_n_v + 5 * L_d_v)) := by
    have hpoly_rw : thmB_poly_s6 r_p m_p t_n t_d rhs_n rhs_d =
        kpSub (kpMul p_diff (kpMul p_mt_r (kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld))))
          (kpMul (kpMul rhs_d p_Sdenp) (kpMul (kpSub p_Nw p_Ld) (kpAdd p_Nw (kpScale 5 p_Ld)))) := rfl
    rw [hpoly_rw]
    rw [eval_kpSub,
      eval_kpMul (p := p_diff) (q := kpMul p_mt_r (kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld))),
      eval_kpMul (p := p_mt_r) (q := kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld)),
      eval_kpAdd (p := kpScale 4 p_Nw) (q := kpScale 2 p_Ld),
      eval_kpScale (p := p_Nw), eval_kpScale (p := p_Ld),
      eval_kpMul (p := kpMul rhs_d p_Sdenp) (q := kpMul (kpSub p_Nw p_Ld) (kpAdd p_Nw (kpScale 5 p_Ld))),
      eval_kpMul (p := rhs_d) (q := p_Sdenp),
      eval_kpMul (p := kpSub p_Nw p_Ld) (q := kpAdd p_Nw (kpScale 5 p_Ld)),
      eval_kpSub (p := p_Nw) (q := p_Ld),
      eval_kpAdd (p := p_Nw) (q := kpScale 5 p_Ld),
      eval_kpScale (p := p_Ld),
      h_diff_e, h_mt_r_e, h_Sdenp_e, h_Nw_e, h_Ld_e]
    push_cast; rfl
  refine thmB_of_log_ineq hP_pos (by linarith) hB_pos ?_
  have hlog_lf : Real.log lf ≤ (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * (4 * L_n_v + 2 * L_d_v)) := by
    have h1 := thmB_log1p_ub hlf_gt1.le
    have hlf_eq' : lf = L_n_v / L_d_v := hlf_eq
    have h2 : (lf - 1) * (lf + 5) / (4 * lf + 2) =
        (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * (4 * L_n_v + 2 * L_d_v)) := by
      rw [hlf_eq']; field_simp [hL_d_pos.ne']
    linarith
  rw [hev_rw] at hev
  have hLn_pos : 0 < L_n_v := by dsimp [L_n_v, N_w_v]; positivity
  have h42_pos : 0 < 4 * L_n_v + 2 * L_d_v :=
    add_pos (mul_pos (by norm_num) hLn_pos) (mul_pos (by norm_num) hL_d_pos)
  have hden_pos : 0 < rd_v * L_com_v * S_den_p_v * mt_r_v * (4 * L_n_v + 2 * L_d_v) :=
    mul_pos (mul_pos (mul_pos (mul_pos hrhs_d_pos hL_com_pos) hS_den_p_pos) hmt_v_pos) h42_pos
  have hineq : S_num_v / (L_com_v * S_den_p_v) +
      (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * (4 * L_n_v + 2 * L_d_v)) ≤ rn_v / rd_v := by
    rw [← sub_nonneg]
    have hL_d_eq : L_d_v = mt_r_v * L_com_v := by dsimp [L_d_v, L_com_v]
    set a42 := 4 * L_n_v + 2 * L_d_v
    have ha42_ne : a42 ≠ 0 := h42_pos.ne'
    have heq : rn_v / rd_v - (S_num_v / (L_com_v * S_den_p_v) +
          (L_n_v - L_d_v) * (L_n_v + 5 * L_d_v) / (L_d_v * a42)) =
        ((rn_v * (L_com_v * S_den_p_v) - rd_v * S_num_v) * (mt_r_v * a42) -
          (rd_v * S_den_p_v) * ((L_n_v - L_d_v) * (L_n_v + 5 * L_d_v))) /
          (rd_v * L_com_v * S_den_p_v * mt_r_v * a42) := by
      rw [hL_d_eq]
      have hrd_ne := hrhs_d_pos.ne'; have hLc_ne := hL_com_pos.ne'
      have hSd_ne := hS_den_p_pos.ne'; have hmt_ne := hmt_v_pos.ne'
      generalize rn_v = arn; generalize rd_v = ard at hrd_ne ⊢
      generalize S_num_v = aSn; generalize L_com_v = aLc at hLc_ne ⊢
      generalize S_den_p_v = aSd at hSd_ne ⊢; generalize mt_r_v = amt at hmt_ne ⊢
      generalize L_n_v = aLn; generalize a42 = a42v at ha42_ne ⊢
      field_simp [hrd_ne, hLc_ne, hSd_ne, hmt_ne, ha42_ne]; ring
    rw [heq]; exact div_nonneg hev hden_pos.le
  linarith

def thmB_h1_poly (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr) (w_cap : ℤ) : PolyExpr :=
  let mp1 := kpAdd m_p (kpConst 1)
  let rm1 := kpSub r_p (kpConst 1)
  let mp1t := kpMul mp1 t_n
  let denR0 := kpSub mp1t (kpMul rm1 t_d)
  let two_mr := kpAdd (kpScale 2 m_p) r_p
  let Sd1 := kpMul t_n two_mr
  let Sn1 := kpAdd (kpScale 2 (kpMul (kpMul (kpSub (kpConst w_cap) m_p) t_d) rm1))
    (kpMul (kpMul rm1 (kpSub t_d t_n)) two_mr)
  let diff1 := kpSub (kpMul rhs_n Sd1) (kpMul rhs_d Sn1)
  let Ln1 := kpScale 11 mp1t
  let Ld1 := kpScale 5 denR0
  kpSub (kpMul diff1 (kpMul Ld1 (kpAdd (kpScale 4 Ln1) (kpScale 2 Ld1))))
    (kpMul (kpMul rhs_d Sd1) (kpMul (kpSub Ln1 Ld1) (kpAdd Ln1 (kpScale 5 Ld1))))

def thmB_h2_poly (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr) (k_num k_den : ℤ) : PolyExpr :=
  let mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  let mp1 := kpAdd m_p (kpConst 1)
  let rm1 := kpSub r_p (kpConst 1)
  let mp1t := kpMul mp1 t_n
  let denR0 := kpSub mp1t (kpMul rm1 t_d)
  let N_R := kpMul mt_r mp1t
  let D_R := kpMul t_d denR0
  let N_w_s := kpAdd (kpScale (k_den * k_den) (kpMul N_R N_R))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul N_R D_R))
      (kpScale (k_num * k_num) (kpMul D_R D_R)))
  let C_w_s := kpAdd (kpScale k_den N_R) (kpScale (2 * k_num) D_R)
  let D_w_s := kpScale k_den (kpMul D_R C_w_s)
  let wm_s := kpSub N_w_s (kpMul m_p D_w_s)
  let two_mr := kpAdd (kpScale 2 m_p) r_p
  let S_den := kpMul D_w_s (kpMul t_n two_mr)
  let S_num := kpAdd (kpScale 2 (kpMul (kpMul wm_s t_d) rm1))
    (kpMul (kpMul rm1 (kpSub t_d t_n)) (kpMul D_w_s two_mr))
  let diff := kpSub (kpMul rhs_n S_den) (kpMul rhs_d S_num)
  let Ln := kpScale 5 mp1t
  let Ld := kpScale 3 denR0
  kpSub (kpMul diff (kpMul Ld (kpAdd (kpScale 4 Ln) (kpScale 2 Ld))))
    (kpMul (kpMul rhs_d S_den) (kpMul (kpSub Ln Ld) (kpAdd Ln (kpScale 5 Ld))))

end TheoremBPolyDefsExtra

section TheoremBPolyDefsExtra2

lemma thmB_eval_h1 {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (ht_hi : t < 1) (hB_pos : 0 < B)
    (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr)
    (x₀ x₁ x₂ x₃ : ℝ) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (w_cap : ℤ)
    (hcert : (thmB_h1_poly r_p m_p t_n t_d rhs_n rhs_d w_cap).checkKron = true)
    (he_r : r_p.eval x₀ x₁ x₂ x₃ = (r : ℝ))
    (he_m : m_p.eval x₀ x₁ x₂ x₃ = (m : ℝ))
    (ht_d_pos : 0 < t_d.eval x₀ x₁ x₂ x₃)
    (he_t : t_n.eval x₀ x₁ x₂ x₃ / t_d.eval x₀ x₁ x₂ x₃ = t)
    (hrhs_d_pos : 0 < rhs_d.eval x₀ x₁ x₂ x₃)
    (h_logB : rhs_n.eval x₀ x₁ x₂ x₃ / rhs_d.eval x₀ x₁ x₂ x₃ ≤ Real.log B)
    (hK0 : 0 ≤ kkK r) (hK2 : kkK r ≤ 2)
    (hrR0_ge1 : 1 ≤ ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hw_cap : let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
      let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
      let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
      w1 ≤ (w_cap : ℝ) ∧ (w_cap : ℝ) ≤ (m : ℝ)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hp_pos : 0 < p := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
    have : 0 < (r : ℝ) - 1 := by linarith
    dsimp [p]; positivity
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := by linarith
  have hK_pos : 0 < kkK r := kkK_pos_of_two_le (by omega)
  have hw1_gt : rR0 < w1 := by dsimp [w1]; exact lt_add_of_pos_right _ (by positivity)
  have hw1_pos : 0 < w1 := lt_trans hrR0_pos hw1_gt
  have hP_pos : 0 < ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) :=
    Finset.prod_pos fun _ _ => by positivity
  have hlf_pos : 0 < lf := by dsimp [lf]; positivity
  have hlf_ub : lf ≤ (11 / 5) / (1 - p) := by
    dsimp [lf]
    exact div_le_div_of_nonneg_right (thmB_w1_div_rR0_ub_11_5 hrR0_ge1 hK0 hK2) h1p_pos.le
  have hev := PolyExpr.eval_nonneg_of_checkKron hx₀ hx₁ hx₂ hx₃ _ hcert
  set td_v := t_d.eval x₀ x₁ x₂ x₃
  set tn_v := t_n.eval x₀ x₁ x₂ x₃
  set rn_v := rhs_n.eval x₀ x₁ x₂ x₃
  set rd_v := rhs_d.eval x₀ x₁ x₂ x₃
  have htn_eq : tn_v = t * td_v := by rw [← he_t, div_mul_cancel₀ _ ht_d_pos.ne']
  have htn_pos : 0 < tn_v := by rw [htn_eq]; exact mul_pos ht_pos ht_d_pos
  set mp1t_v := ((m : ℝ) + 1) * tn_v
  set denR0_v := mp1t_v - ((r : ℝ) - 1) * td_v
  have hdenR0_pos : 0 < denR0_v := by
    dsimp [denR0_v, mp1t_v]; rw [htn_eq]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  set two_mr_v := 2 * (m : ℝ) + (r : ℝ)
  have h2mr_pos : 0 < two_mr_v := by dsimp [two_mr_v]; positivity
  set Sd1_v := tn_v * two_mr_v
  set Sn1_v := 2 * (((w_cap : ℝ) - (m : ℝ)) * td_v * ((r : ℝ) - 1)) + ((r : ℝ) - 1) * (td_v - tn_v) * two_mr_v
  set Ln1_v := 11 * mp1t_v
  set Ld1_v := 5 * denR0_v
  have hSd1_pos : 0 < Sd1_v := by dsimp [Sd1_v]; positivity
  have hLd1_pos : 0 < Ld1_v := by dsimp [Ld1_v]; positivity
  have hLn1_ge : Ld1_v ≤ Ln1_v := by
    dsimp [Ln1_v, Ld1_v, denR0_v, mp1t_v]; nlinarith [ht_d_pos, htn_pos, show (3 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  have h11_5_eq : (11 / 5 : ℝ) / (1 - p) = Ln1_v / Ld1_v := by
    dsimp [p, Ln1_v, Ld1_v, denR0_v, mp1t_v]; rw [htn_eq]; field_simp [ht_d_pos.ne', hdenR0_pos.ne']
  have h1_lf : 1 ≤ Ln1_v / Ld1_v := (one_le_div hLd1_pos).mpr hLn1_ge
  have h_loglf : Real.log lf ≤ (Ln1_v - Ld1_v) * (Ln1_v + 5 * Ld1_v) / (Ld1_v * (4 * Ln1_v + 2 * Ld1_v)) := by
    have h1 := Real.log_le_log hlf_pos hlf_ub
    rw [h11_5_eq] at h1
    have h2 := thmB_log1p_ub h1_lf
    refine le_trans (le_trans h1 h2) (le_of_eq ?_)
    field_simp [hLd1_pos.ne']
  have h_logP : Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) ≤
      Sn1_v / Sd1_v := by
    have hj := thmB_log_prod_ub_jens (r := r) (m := m) (by omega) hm ht_pos hw1_pos (le_trans hw_cap.1 hw_cap.2)
    have hwm_ub : (w1 - (m : ℝ)) / t * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ))) ≤
        ((w_cap : ℝ) - (m : ℝ)) / t * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ))) := by
      have hfac : 0 ≤ 2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ)) / t := by
        have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have : 0 ≤ (r : ℝ) - 1 := by linarith
        positivity
      have h1 : (w1 - (m : ℝ)) / t * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ))) =
          (w1 - (m : ℝ)) * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ)) / t) := by ring
      have h2 : ((w_cap : ℝ) - (m : ℝ)) / t * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ))) =
          ((w_cap : ℝ) - (m : ℝ)) * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ)) / t) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by linarith [hw_cap.1]) hfac
    have h_rhs_eq : ((w_cap : ℝ) - (m : ℝ)) / t * (2 * ((r : ℝ) - 1) / (2 * (m : ℝ) + (r : ℝ))) -
        ((r : ℝ) - 1) * (t - 1) / t = Sn1_v / Sd1_v := by
      dsimp [Sn1_v, Sd1_v, two_mr_v]; rw [htn_eq]
      field_simp [ht_pos.ne', ht_d_pos.ne', h2mr_pos.ne']; ring
    linarith [hj, hwm_ub, h_rhs_eq]
  set p_mp1 := kpAdd m_p (kpConst 1)
  set p_rm1 := kpSub r_p (kpConst 1)
  set p_mp1t := kpMul p_mp1 t_n
  set p_denR0 := kpSub p_mp1t (kpMul p_rm1 t_d)
  set p_2mr := kpAdd (kpScale 2 m_p) r_p
  set p_Sd1 := kpMul t_n p_2mr
  set p_Sn1 := kpAdd (kpScale 2 (kpMul (kpMul (kpSub (kpConst w_cap) m_p) t_d) p_rm1))
    (kpMul (kpMul p_rm1 (kpSub t_d t_n)) p_2mr)
  set p_diff1 := kpSub (kpMul rhs_n p_Sd1) (kpMul rhs_d p_Sn1)
  set p_Ln1 := kpScale 11 p_mp1t
  set p_Ld1 := kpScale 5 p_denR0
  have h_mp1_e : p_mp1.eval x₀ x₁ x₂ x₃ = (m : ℝ) + 1 := by simp [p_mp1, he_m]
  have h_rm1_e : p_rm1.eval x₀ x₁ x₂ x₃ = (r : ℝ) - 1 := by simp [p_rm1, he_r]
  have h_mp1t_e : p_mp1t.eval x₀ x₁ x₂ x₃ = mp1t_v := by simp [p_mp1t, h_mp1_e]; rfl
  have h_denR0_e : p_denR0.eval x₀ x₁ x₂ x₃ = denR0_v := by simp [p_denR0, h_mp1t_e, h_rm1_e]; rfl
  have h_2mr_e : p_2mr.eval x₀ x₁ x₂ x₃ = two_mr_v := by simp [p_2mr, he_m, he_r]; dsimp [two_mr_v]
  have h_Sd1_e : p_Sd1.eval x₀ x₁ x₂ x₃ = Sd1_v := by simp [p_Sd1, h_2mr_e]; rfl
  have h_Sn1_e : p_Sn1.eval x₀ x₁ x₂ x₃ = Sn1_v := by
    dsimp only [p_Sn1]
    rw [eval_kpAdd, eval_kpScale,
      eval_kpMul (p := kpMul (kpSub (kpConst w_cap) m_p) t_d) (q := p_rm1),
      eval_kpMul (p := kpSub (kpConst w_cap) m_p) (q := t_d),
      eval_kpSub (p := kpConst w_cap) (q := m_p), eval_kpConst,
      eval_kpMul (p := kpMul p_rm1 (kpSub t_d t_n)) (q := p_2mr),
      eval_kpMul (p := p_rm1) (q := kpSub t_d t_n),
      eval_kpSub (p := t_d) (q := t_n),
      he_m, h_rm1_e, h_2mr_e]
    push_cast; rfl
  have h_diff1_e : p_diff1.eval x₀ x₁ x₂ x₃ = rn_v * Sd1_v - rd_v * Sn1_v := by
    dsimp only [p_diff1]; rw [eval_kpSub, eval_kpMul (p := rhs_n) (q := p_Sd1), eval_kpMul (p := rhs_d) (q := p_Sn1), h_Sd1_e, h_Sn1_e]
  have h_Ln1_e : p_Ln1.eval x₀ x₁ x₂ x₃ = Ln1_v := by
    dsimp only [p_Ln1]; rw [eval_kpScale, h_mp1t_e]; push_cast; rfl
  have h_Ld1_e : p_Ld1.eval x₀ x₁ x₂ x₃ = Ld1_v := by
    dsimp only [p_Ld1]; rw [eval_kpScale, h_denR0_e]; push_cast; rfl
  have hev_rw : (thmB_h1_poly r_p m_p t_n t_d rhs_n rhs_d w_cap).eval x₀ x₁ x₂ x₃ =
      (rn_v * Sd1_v - rd_v * Sn1_v) * (Ld1_v * (4 * Ln1_v + 2 * Ld1_v)) -
        (rd_v * Sd1_v) * ((Ln1_v - Ld1_v) * (Ln1_v + 5 * Ld1_v)) := by
    have hpoly_rw : thmB_h1_poly r_p m_p t_n t_d rhs_n rhs_d w_cap =
        kpSub (kpMul p_diff1 (kpMul p_Ld1 (kpAdd (kpScale 4 p_Ln1) (kpScale 2 p_Ld1))))
          (kpMul (kpMul rhs_d p_Sd1) (kpMul (kpSub p_Ln1 p_Ld1) (kpAdd p_Ln1 (kpScale 5 p_Ld1)))) := rfl
    rw [hpoly_rw]
    rw [eval_kpSub,
      eval_kpMul (p := p_diff1) (q := kpMul p_Ld1 (kpAdd (kpScale 4 p_Ln1) (kpScale 2 p_Ld1))),
      eval_kpMul (p := p_Ld1) (q := kpAdd (kpScale 4 p_Ln1) (kpScale 2 p_Ld1)),
      eval_kpAdd (p := kpScale 4 p_Ln1) (q := kpScale 2 p_Ld1),
      eval_kpScale (p := p_Ln1), eval_kpScale (p := p_Ld1),
      eval_kpMul (p := kpMul rhs_d p_Sd1) (q := kpMul (kpSub p_Ln1 p_Ld1) (kpAdd p_Ln1 (kpScale 5 p_Ld1))),
      eval_kpMul (p := rhs_d) (q := p_Sd1),
      eval_kpMul (p := kpSub p_Ln1 p_Ld1) (q := kpAdd p_Ln1 (kpScale 5 p_Ld1)),
      eval_kpSub (p := p_Ln1) (q := p_Ld1),
      eval_kpAdd (p := p_Ln1) (q := kpScale 5 p_Ld1),
      eval_kpScale (p := p_Ld1),
      h_diff1_e, h_Sd1_e, h_Ln1_e, h_Ld1_e]
    push_cast; rfl
  refine thmB_of_log_ineq hP_pos hlf_pos hB_pos ?_
  rw [hev_rw] at hev
  have hLn1_pos : 0 < Ln1_v := by dsimp [Ln1_v]; positivity
  have hden_pos : 0 < rd_v * Sd1_v * (Ld1_v * (4 * Ln1_v + 2 * Ld1_v)) := by positivity
  have hineq : Sn1_v / Sd1_v +
      (Ln1_v - Ld1_v) * (Ln1_v + 5 * Ld1_v) / (Ld1_v * (4 * Ln1_v + 2 * Ld1_v)) ≤ rn_v / rd_v := by
    rw [← sub_nonneg]
    have h42_ne : 4 * Ln1_v + 2 * Ld1_v ≠ 0 := by positivity
    have heq : rn_v / rd_v - (Sn1_v / Sd1_v +
          (Ln1_v - Ld1_v) * (Ln1_v + 5 * Ld1_v) / (Ld1_v * (4 * Ln1_v + 2 * Ld1_v))) =
        ((rn_v * Sd1_v - rd_v * Sn1_v) * (Ld1_v * (4 * Ln1_v + 2 * Ld1_v)) -
          (rd_v * Sd1_v) * ((Ln1_v - Ld1_v) * (Ln1_v + 5 * Ld1_v))) /
          (rd_v * Sd1_v * (Ld1_v * (4 * Ln1_v + 2 * Ld1_v))) := by
      field_simp [hrhs_d_pos.ne', hSd1_pos.ne', hLd1_pos.ne', h42_ne]; ring
    rw [heq]; exact div_nonneg hev hden_pos.le
  linarith

lemma thmB_eval_h2 {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (hB_pos : 0 < B)
    (r_p m_p t_n t_d rhs_n rhs_d : PolyExpr)
    (x₀ x₁ x₂ x₃ : ℝ) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (k_num k_den : ℤ) (hk_den : 0 < k_den) (hk_num : 0 ≤ k_num)
    (hcert : (thmB_h2_poly r_p m_p t_n t_d rhs_n rhs_d k_num k_den).checkKron = true)
    (he_r : r_p.eval x₀ x₁ x₂ x₃ = (r : ℝ))
    (he_m : m_p.eval x₀ x₁ x₂ x₃ = (m : ℝ))
    (ht_d_pos : 0 < t_d.eval x₀ x₁ x₂ x₃)
    (he_t : t_n.eval x₀ x₁ x₂ x₃ / t_d.eval x₀ x₁ x₂ x₃ = t)
    (hrhs_d_pos : 0 < rhs_d.eval x₀ x₁ x₂ x₃)
    (h_logB : rhs_n.eval x₀ x₁ x₂ x₃ / rhs_d.eval x₀ x₁ x₂ x₃ ≤ Real.log B)
    (hK_eq : kkK r = (k_num : ℝ) / (k_den : ℝ))
    (hK2 : kkK r ≤ 2)
    (hrR0_pos_hyp : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hw5 : let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))
      5 < rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r))
    (hwm : let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))
      rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r) ≤ (m : ℝ)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := by linarith
  have hK0 : 0 ≤ kkK r := kkK_nonneg r
  have hw1_pos : 0 < w1 := by linarith [hw5]
  have hP_pos : 0 < ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) :=
    Finset.prod_pos fun _ _ => by positivity
  have hlf_pos : 0 < lf := by dsimp [lf]; positivity
  have h53 := (thmB_w1_div_rR0_ub_5_3 hrR0_pos hK0 hK2 hw5).2
  have hlf_ub : lf ≤ (5 / 3) / (1 - p) := div_le_div_of_nonneg_right h53 h1p_pos.le
  have hev := PolyExpr.eval_nonneg_of_checkKron hx₀ hx₁ hx₂ hx₃ _ hcert
  set td_v := t_d.eval x₀ x₁ x₂ x₃
  set tn_v := t_n.eval x₀ x₁ x₂ x₃
  set rn_v := rhs_n.eval x₀ x₁ x₂ x₃
  set rd_v := rhs_d.eval x₀ x₁ x₂ x₃
  have htn_eq : tn_v = t * td_v := by rw [← he_t, div_mul_cancel₀ _ ht_d_pos.ne']
  have htn_pos : 0 < tn_v := by rw [htn_eq]; exact mul_pos ht_pos ht_d_pos
  have hmt_r : 0 < (m : ℝ) * t - (r : ℝ) := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
  set mt_r_v := (m : ℝ) * tn_v - (r : ℝ) * td_v
  set mp1t_v := ((m : ℝ) + 1) * tn_v
  set denR0_v := mp1t_v - ((r : ℝ) - 1) * td_v
  have hdenR0_pos : 0 < denR0_v := by
    dsimp [denR0_v, mp1t_v]; rw [htn_eq]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  set N_R_v := mt_r_v * mp1t_v
  set D_R_v := td_v * denR0_v
  have hD_R_pos : 0 < D_R_v := by dsimp [D_R_v]; positivity
  have hrR0_eq : rR0 = N_R_v / D_R_v := by
    dsimp [rR0, p, N_R_v, D_R_v, mt_r_v, mp1t_v, denR0_v]; rw [htn_eq]
    have hne1 : ((m : ℝ) + 1) * t ≠ 0 := by positivity
    have hne2 : ((m : ℝ) + 1) * t - ((r : ℝ) - 1) ≠ 0 := by
      have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    field_simp [ht_d_pos.ne', hne1, hne2]
  set kd : ℝ := (k_den : ℝ)
  set kn : ℝ := (k_num : ℝ)
  have hkd_pos : 0 < kd := by dsimp [kd]; exact_mod_cast hk_den
  have hkn_nn : 0 ≤ kn := by dsimp [kn]; exact_mod_cast hk_num
  set N_w_v := kd * kd * (N_R_v * N_R_v) + 3 * kn * kd * (N_R_v * D_R_v) + kn * kn * (D_R_v * D_R_v)
  set C_w_v := kd * N_R_v + 2 * kn * D_R_v
  set D_w_v := kd * (D_R_v * C_w_v)
  have hmt_v_pos : 0 < mt_r_v := by dsimp [mt_r_v]; rw [htn_eq]; nlinarith
  have hN_R_pos : 0 < N_R_v := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    dsimp [N_R_v, mp1t_v]; positivity
  have hC_w_pos : 0 < C_w_v := by dsimp [C_w_v]; positivity
  have hD_w_pos : 0 < D_w_v := by dsimp [D_w_v]; positivity
  have hw1_eq : w1 = N_w_v / D_w_v := by
    dsimp [w1]; rw [hrR0_eq, hK_eq]; dsimp [N_w_v, D_w_v, C_w_v]
    have hcw_ne : N_R_v * kd + D_R_v * kn * 2 ≠ 0 := by linarith [hC_w_pos]
    field_simp [hD_R_pos.ne', hkd_pos.ne', hcw_ne]; ring
  set wm_v := N_w_v - (m : ℝ) * D_w_v
  set two_mr_v := 2 * (m : ℝ) + (r : ℝ)
  have h2mr_pos : 0 < two_mr_v := by dsimp [two_mr_v]; positivity
  set S_den_v := D_w_v * (tn_v * two_mr_v)
  set S_num_v := 2 * (wm_v * td_v * ((r : ℝ) - 1)) + ((r : ℝ) - 1) * (td_v - tn_v) * (D_w_v * two_mr_v)
  set Ln_v := 5 * mp1t_v
  set Ld_v := 3 * denR0_v
  have hS_den_pos : 0 < S_den_v := by dsimp [S_den_v]; positivity
  have hLd_pos : 0 < Ld_v := by dsimp [Ld_v]; positivity
  have hLn_ge : Ld_v ≤ Ln_v := by
    have hmp_nn : 0 ≤ mp1t_v := by dsimp [mp1t_v]; positivity
    have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [Ln_v, Ld_v, denR0_v]
    generalize mp1t_v = am at hmp_nn; generalize td_v = ad at ht_d_pos
    nlinarith only [ht_d_pos, hmp_nn, hr3']
  have h53_eq : (5 / 3 : ℝ) / (1 - p) = Ln_v / Ld_v := by
    dsimp [p, Ln_v, Ld_v, denR0_v, mp1t_v]; rw [htn_eq]; field_simp [ht_d_pos.ne', hdenR0_pos.ne']
  have h_loglf : Real.log lf ≤ (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by
    have h1 := Real.log_le_log hlf_pos hlf_ub
    rw [h53_eq] at h1
    have h2 := thmB_log1p_ub ((one_le_div hLd_pos).mpr hLn_ge)
    refine le_trans (le_trans h1 h2) (le_of_eq ?_)
    field_simp [hLd_pos.ne']
  have h_logP : Real.log (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) ≤
      S_num_v / S_den_v := by
    have hj := thmB_log_prod_ub_jens (r := r) (m := m) (by omega) hm ht_pos hw1_pos hwm
    refine le_trans hj (le_of_eq ?_)
    dsimp [S_num_v, S_den_v, wm_v, two_mr_v]; rw [hw1_eq, htn_eq]
    have htd_ne := ht_d_pos.ne'; have hDw_ne := hD_w_pos.ne'; have h2mr_ne := h2mr_pos.ne'
    generalize N_w_v = aNw; generalize D_w_v = aDw at hDw_ne ⊢; generalize td_v = atd at htd_ne ⊢
    field_simp [ht_pos.ne', htd_ne, hDw_ne, h2mr_ne]; ring
  set p_mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  set p_mp1 := kpAdd m_p (kpConst 1)
  set p_rm1 := kpSub r_p (kpConst 1)
  set p_mp1t := kpMul p_mp1 t_n
  set p_denR0 := kpSub p_mp1t (kpMul p_rm1 t_d)
  set p_NR := kpMul p_mt_r p_mp1t
  set p_DR := kpMul t_d p_denR0
  set p_Nw := kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))
  set p_Cw := kpAdd (kpScale k_den p_NR) (kpScale (2 * k_num) p_DR)
  set p_Dw := kpScale k_den (kpMul p_DR p_Cw)
  set p_wm := kpSub p_Nw (kpMul m_p p_Dw)
  set p_2mr := kpAdd (kpScale 2 m_p) r_p
  set p_Sden := kpMul p_Dw (kpMul t_n p_2mr)
  set p_Snum := kpAdd (kpScale 2 (kpMul (kpMul p_wm t_d) p_rm1))
    (kpMul (kpMul p_rm1 (kpSub t_d t_n)) (kpMul p_Dw p_2mr))
  set p_diff := kpSub (kpMul rhs_n p_Sden) (kpMul rhs_d p_Snum)
  set p_Ln := kpScale 5 p_mp1t
  set p_Ld := kpScale 3 p_denR0
  have h_mt_r_e : p_mt_r.eval x₀ x₁ x₂ x₃ = mt_r_v := by simp [p_mt_r, he_r, he_m]; ring
  have h_mp1_e : p_mp1.eval x₀ x₁ x₂ x₃ = (m : ℝ) + 1 := by simp [p_mp1, he_m]
  have h_rm1_e : p_rm1.eval x₀ x₁ x₂ x₃ = (r : ℝ) - 1 := by simp [p_rm1, he_r]
  have h_mp1t_e : p_mp1t.eval x₀ x₁ x₂ x₃ = mp1t_v := by simp [p_mp1t, h_mp1_e]; rfl
  have h_denR0_e : p_denR0.eval x₀ x₁ x₂ x₃ = denR0_v := by simp [p_denR0, h_mp1t_e, h_rm1_e]; rfl
  have h_NR_e : p_NR.eval x₀ x₁ x₂ x₃ = N_R_v := by simp [p_NR, h_mt_r_e, h_mp1t_e]; rfl
  have h_DR_e : p_DR.eval x₀ x₁ x₂ x₃ = D_R_v := by simp [p_DR, h_denR0_e]; rfl
  have h_Cw_e : p_Cw.eval x₀ x₁ x₂ x₃ = C_w_v := by
    dsimp only [p_Cw]; rw [eval_kpAdd, eval_kpScale, eval_kpScale, h_NR_e, h_DR_e]; push_cast; rfl
  have h_Nw_e : p_Nw.eval x₀ x₁ x₂ x₃ = N_w_v := by
    change (kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
      (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))).eval x₀ x₁ x₂ x₃ = N_w_v
    rw [eval_kpAdd, eval_kpAdd, eval_kpScale, eval_kpScale, eval_kpScale,
      eval_kpMul (p := p_NR) (q := p_NR), eval_kpMul (p := p_NR) (q := p_DR), eval_kpMul (p := p_DR) (q := p_DR),
      h_NR_e, h_DR_e]
    push_cast; dsimp [N_w_v]; ring
  have h_Dw_e : p_Dw.eval x₀ x₁ x₂ x₃ = D_w_v := by
    dsimp only [p_Dw]; rw [eval_kpScale, eval_kpMul (p := p_DR) (q := p_Cw), h_DR_e, h_Cw_e]
  have h_wm_e : p_wm.eval x₀ x₁ x₂ x₃ = wm_v := by
    dsimp only [p_wm]; rw [eval_kpSub, eval_kpMul (p := m_p) (q := p_Dw), h_Nw_e, h_Dw_e, he_m]
  have h_2mr_e : p_2mr.eval x₀ x₁ x₂ x₃ = two_mr_v := by simp [p_2mr, he_m, he_r]; dsimp [two_mr_v]
  have h_Sden_e : p_Sden.eval x₀ x₁ x₂ x₃ = S_den_v := by
    dsimp only [p_Sden]; rw [eval_kpMul (p := p_Dw) (q := kpMul t_n p_2mr), eval_kpMul (p := t_n) (q := p_2mr), h_Dw_e, h_2mr_e]
  have h_Snum_e : p_Snum.eval x₀ x₁ x₂ x₃ = S_num_v := by
    dsimp only [p_Snum]
    rw [eval_kpAdd, eval_kpScale,
      eval_kpMul (p := kpMul p_wm t_d) (q := p_rm1), eval_kpMul (p := p_wm) (q := t_d),
      eval_kpMul (p := kpMul p_rm1 (kpSub t_d t_n)) (q := kpMul p_Dw p_2mr),
      eval_kpMul (p := p_rm1) (q := kpSub t_d t_n), eval_kpSub (p := t_d) (q := t_n),
      eval_kpMul (p := p_Dw) (q := p_2mr), h_wm_e, h_rm1_e, h_Dw_e, h_2mr_e]
    push_cast; rfl
  have h_diff_e : p_diff.eval x₀ x₁ x₂ x₃ = rn_v * S_den_v - rd_v * S_num_v := by
    dsimp only [p_diff]; rw [eval_kpSub, eval_kpMul (p := rhs_n) (q := p_Sden), eval_kpMul (p := rhs_d) (q := p_Snum), h_Sden_e, h_Snum_e]
  have h_Ln_e : p_Ln.eval x₀ x₁ x₂ x₃ = Ln_v := by
    dsimp only [p_Ln]; rw [eval_kpScale, h_mp1t_e]; push_cast; rfl
  have h_Ld_e : p_Ld.eval x₀ x₁ x₂ x₃ = Ld_v := by
    dsimp only [p_Ld]; rw [eval_kpScale, h_denR0_e]; push_cast; rfl
  have hev_rw : (thmB_h2_poly r_p m_p t_n t_d rhs_n rhs_d k_num k_den).eval x₀ x₁ x₂ x₃ =
      (rn_v * S_den_v - rd_v * S_num_v) * (Ld_v * (4 * Ln_v + 2 * Ld_v)) -
        (rd_v * S_den_v) * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v)) := by
    have hpoly_rw : thmB_h2_poly r_p m_p t_n t_d rhs_n rhs_d k_num k_den =
        kpSub (kpMul p_diff (kpMul p_Ld (kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld))))
          (kpMul (kpMul rhs_d p_Sden) (kpMul (kpSub p_Ln p_Ld) (kpAdd p_Ln (kpScale 5 p_Ld)))) := rfl
    rw [hpoly_rw]
    rw [eval_kpSub,
      eval_kpMul (p := p_diff) (q := kpMul p_Ld (kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld))),
      eval_kpMul (p := p_Ld) (q := kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld)),
      eval_kpAdd (p := kpScale 4 p_Ln) (q := kpScale 2 p_Ld),
      eval_kpScale (p := p_Ln), eval_kpScale (p := p_Ld),
      eval_kpMul (p := kpMul rhs_d p_Sden) (q := kpMul (kpSub p_Ln p_Ld) (kpAdd p_Ln (kpScale 5 p_Ld))),
      eval_kpMul (p := rhs_d) (q := p_Sden),
      eval_kpMul (p := kpSub p_Ln p_Ld) (q := kpAdd p_Ln (kpScale 5 p_Ld)),
      eval_kpSub (p := p_Ln) (q := p_Ld),
      eval_kpAdd (p := p_Ln) (q := kpScale 5 p_Ld),
      eval_kpScale (p := p_Ld),
      h_diff_e, h_Sden_e, h_Ln_e, h_Ld_e]
    push_cast; rfl
  refine thmB_of_log_ineq hP_pos hlf_pos hB_pos ?_
  rw [hev_rw] at hev
  have hLn_pos : 0 < Ln_v := by dsimp [Ln_v]; positivity
  have h42_pos : 0 < 4 * Ln_v + 2 * Ld_v := by linarith [hLn_pos, hLd_pos]
  have hden_pos : 0 < rd_v * S_den_v * (Ld_v * (4 * Ln_v + 2 * Ld_v)) :=
    mul_pos (mul_pos hrhs_d_pos hS_den_pos) (mul_pos hLd_pos h42_pos)
  have hineq : S_num_v / S_den_v +
      (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) ≤ rn_v / rd_v := by
    rw [← sub_nonneg]
    set a42 := 4 * Ln_v + 2 * Ld_v
    have ha42_ne : a42 ≠ 0 := h42_pos.ne'
    have heq : rn_v / rd_v - (S_num_v / S_den_v +
          (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * a42)) =
        ((rn_v * S_den_v - rd_v * S_num_v) * (Ld_v * a42) -
          (rd_v * S_den_v) * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v))) /
          (rd_v * S_den_v * (Ld_v * a42)) := by
      have hrd_ne := hrhs_d_pos.ne'; have hSd_ne := hS_den_pos.ne'; have hLd_ne := hLd_pos.ne'
      generalize rn_v = arn; generalize rd_v = ard at hrd_ne ⊢
      generalize S_num_v = aSn; generalize S_den_v = aSd at hSd_ne ⊢
      generalize Ln_v = aLn; generalize Ld_v = aLd at hLd_ne ⊢
      generalize a42 = a42v at ha42_ne ⊢
      field_simp [hrd_ne, hSd_ne, hLd_ne, ha42_ne]; ring
    rw [heq]; exact div_nonneg hev hden_pos.le
  linarith

end TheoremBPolyDefsExtra2

section TheoremBPolyDefsMLeR

def thmB_bern1_poly (r_p m_p t_n t_d : PolyExpr) (k_num k_den : ℤ) (is_flast : Bool) : PolyExpr :=
  let mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  let mp1 := kpAdd m_p (kpConst 1)
  let rm1 := kpSub r_p (kpConst 1)
  let mp1t := kpMul mp1 t_n
  let denR0 := kpSub mp1t (kpMul rm1 t_d)
  let N_R := kpMul mt_r mp1t
  let D_R := kpMul t_d denR0
  let N_w_s := kpAdd (kpScale (k_den * k_den) (kpMul N_R N_R))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul N_R D_R))
      (kpScale (k_num * k_num) (kpMul D_R D_R)))
  let C_w_s := kpAdd (kpScale k_den N_R) (kpScale (2 * k_num) D_R)
  let D_w_s := kpScale k_den (kpMul D_R C_w_s)
  let fn := if is_flast then kpMul t_d (kpAdd N_w_s (kpMul rm1 D_w_s))
            else kpMul t_d (kpAdd N_w_s D_w_s)
  let fd := if is_flast then kpMul t_n (kpMul (kpAdd m_p rm1) D_w_s)
            else kpMul t_n (kpMul mp1 D_w_s)
  let lhs_num := kpAdd fn (kpMul rm1 (kpSub fd fn))
  let Ln := N_w_s
  let Ld := kpScale k_den (kpMul mt_r (kpMul denR0 C_w_s))
  kpSub (kpScale 164 (kpMul (kpMul t_d lhs_num) Ld)) (kpScale 100 (kpMul (kpMul t_n fn) Ln))

lemma thmB_eval_bern1 {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (hB_lb : (164 : ℝ) / 100 / t ≤ B)
    (r_p m_p t_n t_d : PolyExpr)
    (x₀ x₁ x₂ x₃ : ℝ) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (k_num k_den : ℤ) (hk_den : 0 < k_den) (hk_num : 0 ≤ k_num)
    (is_flast : Bool)
    (hcert : (thmB_bern1_poly r_p m_p t_n t_d k_num k_den is_flast).checkKron = true)
    (he_r : r_p.eval x₀ x₁ x₂ x₃ = (r : ℝ))
    (he_m : m_p.eval x₀ x₁ x₂ x₃ = (m : ℝ))
    (ht_d_pos : 0 < t_d.eval x₀ x₁ x₂ x₃)
    (he_t : t_n.eval x₀ x₁ x₂ x₃ / t_d.eval x₀ x₁ x₂ x₃ = t)
    (hK_eq : kkK r = (k_num : ℝ) / (k_den : ℝ))
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : if is_flast then
        (((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) +
          kkK r * ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + kkK r) /
            ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + 2 * kkK r) ≤ (m : ℝ)
      else (m : ℝ) ≤
        (((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) +
          kkK r * ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + kkK r) /
            ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + 2 * kkK r)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hmt_r : 0 < (m : ℝ) * t - (r : ℝ) := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := div_pos hmt_r h1p_pos
  have hK_pos : 0 < kkK r := kkK_pos_of_two_le (by omega)
  have hw1_pos : 0 < w1 := by dsimp [w1]; positivity
  have hlf_pos : 0 < lf := by dsimp [lf]; positivity
  set f_b : ℝ := if is_flast then (w1 + (r : ℝ) - 1) / (t * ((m : ℝ) + (r : ℝ) - 1))
                 else (w1 + 1) / (t * ((m : ℝ) + 1))
  have hr3_le : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfb_pos : 0 < f_b := by
    by_cases hf : is_flast <;> simp only [f_b, hf, Bool.false_eq_true, ↓reduceIte]
    · exact div_pos (by linarith) (mul_pos ht_pos (by linarith))
    · positivity
  have hprod_le_fb : ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
      f_b ^ (r - 1) := by
    have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
        ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
      intro n f g hf0 hfg
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
          (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hpow : f_b ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), f_b := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; positivity
    · intro j hj_lt
      have hj_le : (j : ℝ) ≤ (r : ℝ) - 2 := by
        have : (j : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ r)
        linarith
      by_cases hf : is_flast
      · simp only [hf, ↓reduceIte] at hwm
        simp only [f_b, hf, ↓reduceIte]
        rw [div_le_div_iff₀ (by positivity) (mul_pos ht_pos (by linarith))]
        have hdiff : ((w1 + (r : ℝ) - 1) * (t * ((m : ℝ) + 1 + (j : ℝ))) -
            (w1 + 1 + (j : ℝ)) * (t * ((m : ℝ) + (r : ℝ) - 1))) =
            t * ((m : ℝ) - w1) * ((r : ℝ) - 2 - (j : ℝ)) := by ring
        have hrhs : 0 ≤ t * ((m : ℝ) - w1) * ((r : ℝ) - 2 - (j : ℝ)) := by
          have : 0 ≤ (m : ℝ) - w1 := sub_nonneg.mpr hwm
          have : 0 ≤ (r : ℝ) - 2 - (j : ℝ) := by linarith
          positivity
        linarith
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hwm
        simp only [f_b, hf, Bool.false_eq_true, ↓reduceIte]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (w1 + 1) * (t * ((m : ℝ) + 1 + (j : ℝ))) -
            (w1 + 1 + (j : ℝ)) * (t * ((m : ℝ) + 1)) =
            t * (w1 - (m : ℝ)) * (j : ℝ) := by ring
        have hrhs : 0 ≤ t * (w1 - (m : ℝ)) * (j : ℝ) := by
          have : 0 ≤ w1 - (m : ℝ) := sub_nonneg.mpr hwm
          positivity
        linarith
  have hev := PolyExpr.eval_nonneg_of_checkKron hx₀ hx₁ hx₂ hx₃ _ hcert
  set td_v := t_d.eval x₀ x₁ x₂ x₃
  set tn_v := t_n.eval x₀ x₁ x₂ x₃
  have htn_eq : tn_v = t * td_v := by rw [← he_t, div_mul_cancel₀ _ ht_d_pos.ne']
  set mt_r_v := (m : ℝ) * tn_v - (r : ℝ) * td_v
  set mp1t_v := ((m : ℝ) + 1) * tn_v
  set denR0_v := mp1t_v - ((r : ℝ) - 1) * td_v
  have hmt_v_pos : 0 < mt_r_v := by dsimp [mt_r_v]; rw [htn_eq]; nlinarith
  have hmp1t_pos : 0 < mp1t_v := by dsimp [mp1t_v]; rw [htn_eq]; positivity
  have hdenR0_pos : 0 < denR0_v := by
    dsimp [denR0_v, mp1t_v]; rw [htn_eq]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  set N_R_v := mt_r_v * mp1t_v
  set D_R_v := td_v * denR0_v
  have hD_R_pos : 0 < D_R_v := by dsimp [D_R_v]; positivity
  have hrR0_eq : rR0 = N_R_v / D_R_v := by
    dsimp [rR0, p, N_R_v, D_R_v, mt_r_v, mp1t_v, denR0_v]; rw [htn_eq]
    have hne1 : ((m : ℝ) + 1) * t ≠ 0 := by positivity
    have hne2 : ((m : ℝ) + 1) * t - ((r : ℝ) - 1) ≠ 0 := by
      have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    field_simp [ht_d_pos.ne', hne1, hne2]
  set kd : ℝ := (k_den : ℝ)
  set kn : ℝ := (k_num : ℝ)
  have hkd_pos : 0 < kd := by dsimp [kd]; exact_mod_cast hk_den
  have hkn_nn : 0 ≤ kn := by dsimp [kn]; exact_mod_cast hk_num
  set N_w_v := kd * kd * (N_R_v * N_R_v) + 3 * kn * kd * (N_R_v * D_R_v) + kn * kn * (D_R_v * D_R_v)
  set C_w_v := kd * N_R_v + 2 * kn * D_R_v
  set D_w_v := kd * (D_R_v * C_w_v)
  have hN_R_pos : 0 < N_R_v := by dsimp [N_R_v]; positivity
  have hC_w_pos : 0 < C_w_v := by dsimp [C_w_v]; positivity
  have hD_w_pos : 0 < D_w_v := by dsimp [D_w_v]; positivity
  have hw1_eq : w1 = N_w_v / D_w_v := by
    dsimp [w1]; rw [hrR0_eq, hK_eq]; dsimp [N_w_v, D_w_v, C_w_v]
    have hcw_ne : N_R_v * kd + D_R_v * kn * 2 ≠ 0 := by linarith [hC_w_pos]
    field_simp [hD_R_pos.ne', hkd_pos.ne', hcw_ne]; ring
  have hlf_eq : lf = N_w_v / (kd * (mt_r_v * (denR0_v * C_w_v))) := by
    dsimp [lf]; rw [hw1_eq, hrR0_eq]
    have hp_eq : 1 - p = denR0_v / mp1t_v := by
      dsimp [p, denR0_v, mp1t_v]; rw [htn_eq]; field_simp [ht_d_pos.ne']
    rw [hp_eq]; dsimp [D_w_v, D_R_v, N_R_v]
    field_simp [hmt_v_pos.ne', hmp1t_pos.ne', hdenR0_pos.ne', hC_w_pos.ne', hkd_pos.ne', ht_d_pos.ne']
  set fn_v : ℝ := if is_flast then td_v * (N_w_v + ((r : ℝ) - 1) * D_w_v) else td_v * (N_w_v + D_w_v)
  set fd_v : ℝ := if is_flast then tn_v * (((m : ℝ) + ((r : ℝ) - 1)) * D_w_v) else tn_v * (((m : ℝ) + 1) * D_w_v)
  have hfd_pos : 0 < fd_v := by
    by_cases hf : is_flast <;> simp only [fd_v, hf, Bool.false_eq_true, ↓reduceIte]
    · rw [htn_eq]; exact mul_pos (mul_pos ht_pos ht_d_pos) (mul_pos (by linarith) hD_w_pos)
    · rw [htn_eq]; positivity
  have hfb_eq : f_b = fn_v / fd_v := by
    by_cases hf : is_flast <;> simp only [f_b, fn_v, fd_v, hf, Bool.false_eq_true, ↓reduceIte]
    · rw [hw1_eq, htn_eq, show (m : ℝ) + (r : ℝ) - 1 = (m : ℝ) + ((r : ℝ) - 1) by ring]
      field_simp [ht_pos.ne', ht_d_pos.ne', hD_w_pos.ne',
        (by linarith : (m : ℝ) + ((r : ℝ) - 1) ≠ 0)]
      ring
    · rw [hw1_eq, htn_eq]; field_simp [ht_pos.ne', ht_d_pos.ne', hD_w_pos.ne']
  set lhs_num_v := fn_v + ((r : ℝ) - 1) * (fd_v - fn_v)
  set Ln_v := N_w_v
  set Ld_v := kd * (mt_r_v * (denR0_v * C_w_v))
  have hLd_pos : 0 < Ld_v := by dsimp [Ld_v]; positivity
  set p_mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  set p_mp1 := kpAdd m_p (kpConst 1)
  set p_rm1 := kpSub r_p (kpConst 1)
  set p_mp1t := kpMul p_mp1 t_n
  set p_denR0 := kpSub p_mp1t (kpMul p_rm1 t_d)
  set p_NR := kpMul p_mt_r p_mp1t
  set p_DR := kpMul t_d p_denR0
  set p_Nw := kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))
  set p_Cw := kpAdd (kpScale k_den p_NR) (kpScale (2 * k_num) p_DR)
  set p_Dw := kpScale k_den (kpMul p_DR p_Cw)
  set p_fn := if is_flast then kpMul t_d (kpAdd p_Nw (kpMul p_rm1 p_Dw)) else kpMul t_d (kpAdd p_Nw p_Dw)
  set p_fd := if is_flast then kpMul t_n (kpMul (kpAdd m_p p_rm1) p_Dw) else kpMul t_n (kpMul p_mp1 p_Dw)
  set p_lhs := kpAdd p_fn (kpMul p_rm1 (kpSub p_fd p_fn))
  set p_Ld := kpScale k_den (kpMul p_mt_r (kpMul p_denR0 p_Cw))
  have h_mt_r_e : p_mt_r.eval x₀ x₁ x₂ x₃ = mt_r_v := by simp [p_mt_r, he_r, he_m]; ring
  have h_mp1_e : p_mp1.eval x₀ x₁ x₂ x₃ = (m : ℝ) + 1 := by simp [p_mp1, he_m]
  have h_rm1_e : p_rm1.eval x₀ x₁ x₂ x₃ = (r : ℝ) - 1 := by simp [p_rm1, he_r]
  have h_mp1t_e : p_mp1t.eval x₀ x₁ x₂ x₃ = mp1t_v := by simp [p_mp1t, h_mp1_e]; rfl
  have h_denR0_e : p_denR0.eval x₀ x₁ x₂ x₃ = denR0_v := by simp [p_denR0, h_mp1t_e, h_rm1_e]; rfl
  have h_NR_e : p_NR.eval x₀ x₁ x₂ x₃ = N_R_v := by simp [p_NR, h_mt_r_e, h_mp1t_e]; rfl
  have h_DR_e : p_DR.eval x₀ x₁ x₂ x₃ = D_R_v := by simp [p_DR, h_denR0_e]; rfl
  have h_Cw_e : p_Cw.eval x₀ x₁ x₂ x₃ = C_w_v := by
    dsimp only [p_Cw]; rw [eval_kpAdd, eval_kpScale, eval_kpScale, h_NR_e, h_DR_e]; push_cast; rfl
  have h_Nw_e : p_Nw.eval x₀ x₁ x₂ x₃ = N_w_v := by
    change (kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
      (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))).eval x₀ x₁ x₂ x₃ = N_w_v
    rw [eval_kpAdd, eval_kpAdd, eval_kpScale, eval_kpScale, eval_kpScale,
      eval_kpMul (p := p_NR) (q := p_NR), eval_kpMul (p := p_NR) (q := p_DR), eval_kpMul (p := p_DR) (q := p_DR),
      h_NR_e, h_DR_e]
    push_cast; dsimp [N_w_v]; ring
  have h_Dw_e : p_Dw.eval x₀ x₁ x₂ x₃ = D_w_v := by
    dsimp only [p_Dw]; rw [eval_kpScale, eval_kpMul (p := p_DR) (q := p_Cw), h_DR_e, h_Cw_e]
  have h_fn_e : p_fn.eval x₀ x₁ x₂ x₃ = fn_v := by
    by_cases hf : is_flast
    · simp only [p_fn, fn_v, hf, ↓reduceIte]
      rw [eval_kpMul (p := t_d) (q := kpAdd p_Nw (kpMul p_rm1 p_Dw)),
        eval_kpAdd (p := p_Nw) (q := kpMul p_rm1 p_Dw),
        eval_kpMul (p := p_rm1) (q := p_Dw), h_Nw_e, h_rm1_e, h_Dw_e]
    · simp only [p_fn, fn_v, hf, Bool.false_eq_true, ↓reduceIte]
      rw [eval_kpMul (p := t_d) (q := kpAdd p_Nw p_Dw), eval_kpAdd (p := p_Nw) (q := p_Dw), h_Nw_e, h_Dw_e]
  have h_fd_e : p_fd.eval x₀ x₁ x₂ x₃ = fd_v := by
    by_cases hf : is_flast
    · simp only [p_fd, fd_v, hf, ↓reduceIte]
      rw [eval_kpMul (p := t_n) (q := kpMul (kpAdd m_p p_rm1) p_Dw),
        eval_kpMul (p := kpAdd m_p p_rm1) (q := p_Dw), eval_kpAdd (p := m_p) (q := p_rm1),
        he_m, h_rm1_e, h_Dw_e]
    · simp only [p_fd, fd_v, hf, Bool.false_eq_true, ↓reduceIte]
      rw [eval_kpMul (p := t_n) (q := kpMul p_mp1 p_Dw),
        eval_kpMul (p := p_mp1) (q := p_Dw), h_mp1_e, h_Dw_e]
  have h_lhs_e : p_lhs.eval x₀ x₁ x₂ x₃ = lhs_num_v := by
    dsimp only [p_lhs]
    rw [eval_kpAdd, eval_kpMul (p := p_rm1) (q := kpSub p_fd p_fn),
      eval_kpSub (p := p_fd) (q := p_fn), h_fn_e, h_rm1_e, h_fd_e]
  have h_Ld_e : p_Ld.eval x₀ x₁ x₂ x₃ = Ld_v := by
    dsimp only [p_Ld]; rw [eval_kpScale, eval_kpMul (p := p_mt_r) (q := kpMul p_denR0 p_Cw),
      eval_kpMul (p := p_denR0) (q := p_Cw), h_mt_r_e, h_denR0_e, h_Cw_e]
  have hev_rw : (thmB_bern1_poly r_p m_p t_n t_d k_num k_den is_flast).eval x₀ x₁ x₂ x₃ =
      164 * (td_v * lhs_num_v * Ld_v) - 100 * (tn_v * fn_v * Ln_v) := by
    have hpoly_rw : thmB_bern1_poly r_p m_p t_n t_d k_num k_den is_flast =
        kpSub (kpScale 164 (kpMul (kpMul t_d p_lhs) p_Ld)) (kpScale 100 (kpMul (kpMul t_n p_fn) p_Nw)) := rfl
    rw [hpoly_rw]
    rw [eval_kpSub, eval_kpScale (c := 164),
      eval_kpMul (p := kpMul t_d p_lhs) (q := p_Ld), eval_kpMul (p := t_d) (q := p_lhs),
      eval_kpScale (c := 100),
      eval_kpMul (p := kpMul t_n p_fn) (q := p_Nw), eval_kpMul (p := t_n) (q := p_fn),
      h_lhs_e, h_Ld_e, h_fn_e, h_Nw_e]
    push_cast; rfl
  have h_ineq : lf * f_b ≤ (164 : ℝ) / 100 / t * (f_b + ((r : ℝ) - 1) * (1 - f_b)) := by
    rw [hev_rw] at hev
    rw [hlf_eq, hfb_eq, ← sub_nonneg]
    change 0 ≤ (164 : ℝ) / 100 / t * (fn_v / fd_v + ((r : ℝ) - 1) * (1 - fn_v / fd_v)) - (Ln_v / Ld_v) * (fn_v / fd_v)
    have h_eq : (164 : ℝ) / 100 / t * (fn_v / fd_v + ((r : ℝ) - 1) * (1 - fn_v / fd_v)) - (Ln_v / Ld_v) * (fn_v / fd_v) =
        (164 * (td_v * lhs_num_v * Ld_v) - 100 * (tn_v * fn_v * Ln_v)) / (100 * tn_v * fd_v * Ld_v) := by
      dsimp [lhs_num_v]; rw [htn_eq]
      field_simp [ht_pos.ne', ht_d_pos.ne', hfd_pos.ne', hLd_pos.ne']
    rw [h_eq]
    have hden_pos : 0 < 100 * tn_v * fd_v * Ld_v := by rw [htn_eq]; positivity
    exact div_nonneg hev hden_pos.le
  have hbern := thmB_of_bern1 (by omega) hfb_pos hlf_pos ht_pos h_ineq
  exact le_trans (mul_le_mul_of_nonneg_right hprod_le_fb hlf_pos.le) (le_trans hbern hB_lb)

end TheoremBPolyDefsMLeR

section TheoremBPolyDefsUzt

def thmB_uzt_gt_reg1_poly : PolyExpr :=
  let R0_ := kpV0; let T_ := kpV1; let A_ := kpV2; let B_ := kpV3; let AB := kpAdd A_ B_
  let rR0 := kpAdd (kpConst 1) R0_
  let tn := kpAdd (kpConst 164) (kpScale 100 T_); let td := kpConst 100
  let zn := kpMul (kpSub (kpScale 10 tn) (kpScale 9 td)) B_
  let zd := kpMul (kpScale 10 tn) AB
  let omz_n := kpAdd (kpMul (kpScale 10 tn) A_) (kpMul (kpScale 9 td) B_)
  let un := kpAdd (kpMul rR0 (kpMul td zn)) (kpMul (kpAdd tn td) zd)
  let ud := kpMul td zn
  let Nw := kpAdd (kpMul rR0 rR0) (kpAdd (kpScale 6 rR0) (kpConst 4))
  let Dw := kpAdd rR0 (kpConst 4)
  let num_diff_u := kpSub (kpMul (kpAdd tn td) (kpMul zd Dw)) (kpMul (kpMul td zn) (kpAdd (kpScale 3 rR0) (kpConst 8)))
  let Sn := kpScale 2 (kpMul (kpMul omz_n num_diff_u) un)
  let Sd := kpMul (kpMul zd (kpMul td zn)) (kpAdd (kpMul Dw un) (kpMul (kpAdd Nw Dw) ud))
  let Ln := kpMul Nw zd; let Ld := kpMul rR0 (kpMul Dw zn)
  kpSub (kpMul Sn (kpMul Ld (kpAdd (kpScale 4 Ln) (kpScale 2 Ld))))
    (kpMul Sd (kpMul (kpSub Ln Ld) (kpAdd Ln (kpScale 5 Ld))))

def thmB_uzt_gt_reg2_poly : PolyExpr :=
  let R0_ := kpV0; let T0_ := kpV1; let T1_ := kpV2; let A_ := kpV3; let T01 := kpAdd T0_ T1_
  let rR0 := kpAdd (kpConst 1) R0_
  let tn := kpAdd (kpScale 100 T0_) (kpScale 164 T1_); let td := kpScale 100 T01
  let zn := kpSub (kpScale 10 tn) (kpScale 9 td)
  let zd := kpMul (kpScale 10 tn) (kpAdd (kpConst 1) A_)
  let omz_n := kpAdd (kpMul (kpScale 10 tn) A_) (kpScale 9 td)
  let un := kpAdd (kpMul rR0 (kpMul td zn)) (kpMul (kpAdd tn td) zd)
  let ud := kpMul td zn
  let Nw := kpAdd (kpMul rR0 rR0) (kpAdd (kpScale 6 rR0) (kpConst 4))
  let Dw := kpAdd rR0 (kpConst 4)
  let fn := kpMul (kpAdd Nw Dw) ud; let fd := kpMul Dw un
  let diff_u := kpSub (kpMul (kpAdd tn td) (kpMul zd Dw)) (kpMul (kpMul td zn) (kpAdd (kpScale 3 rR0) (kpConst 8)))
  let lhs := kpAdd (kpMul fn (kpMul zd ud)) (kpMul omz_n (kpMul un diff_u))
  let Ln := kpMul Nw zd; let Ld := kpMul rR0 (kpMul Dw zn)
  kpSub (kpScale 164 (kpMul (kpMul td lhs) Ld))
    (kpScale 100 (kpMul (kpMul tn (kpMul fn (kpMul zd ud))) Ln))

def thmB_uzt_le_reg2_poly : PolyExpr :=
  let R0_ := kpV0; let T0_ := kpV1; let T1_ := kpV2; let A_ := kpV3; let T01 := kpAdd T0_ T1_
  let rR0 := kpAdd (kpConst 1) R0_
  let tn := kpAdd (kpScale 100 T0_) (kpScale 164 T1_); let td := kpScale 100 T01
  let zn := kpSub (kpScale 10 tn) (kpScale 9 td)
  let zd := kpMul (kpScale 10 tn) (kpAdd (kpConst 1) A_)
  let omz_n := kpAdd (kpMul (kpScale 10 tn) A_) (kpScale 9 td)
  let un := kpAdd (kpMul rR0 (kpMul td zn)) (kpMul (kpAdd tn td) zd)
  let ud := kpMul td zn
  let Nw := kpAdd (kpMul rR0 rR0) (kpAdd (kpScale 6 rR0) (kpConst 4))
  let Dw := kpAdd rR0 (kpConst 4)
  let fn := kpMul td (kpAdd (kpMul Nw (kpMul zd ud)) (kpMul Dw (kpMul omz_n un)))
  let fd := kpMul Dw (kpSub (kpAdd (kpMul td (kpMul un zd)) (kpMul tn (kpMul omz_n un))) (kpMul tn (kpMul zd ud)))
  let rn := kpScale 16 T0_; let rd := kpAdd (kpScale 33 T0_) (kpScale 41 T1_)
  let Sn := kpScale 2 (kpMul (kpMul omz_n un) (kpSub fd fn))
  let Sd := kpMul (kpMul zd ud) (kpAdd fd fn)
  let diff_n := kpAdd (kpMul rn Sd) (kpMul rd Sn)
  let diff_d := kpMul rd Sd
  let Ln := kpMul Nw zd; let Ld := kpMul rR0 (kpMul Dw zn)
  kpSub (kpMul diff_n (kpMul Ld (kpAdd (kpScale 4 Ln) (kpScale 2 Ld))))
    (kpMul diff_d (kpMul (kpSub Ln Ld) (kpAdd Ln (kpScale 5 Ld))))

def thmB_log2_f_poly (r_p m_p t_n t_d : PolyExpr) (k_num k_den : ℤ) (is_flast : Bool) : PolyExpr :=
  let mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  let mp1 := kpAdd m_p (kpConst 1); let rm1 := kpSub r_p (kpConst 1)
  let mp1t := kpMul mp1 t_n; let denR0 := kpSub mp1t (kpMul rm1 t_d)
  let N_R := kpMul mt_r mp1t; let D_R := kpMul t_d denR0
  let N_w_s := kpAdd (kpScale (k_den * k_den) (kpMul N_R N_R))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul N_R D_R))
      (kpScale (k_num * k_num) (kpMul D_R D_R)))
  let C_w_s := kpAdd (kpScale k_den N_R) (kpScale (2 * k_num) D_R)
  let D_w_s := kpScale k_den (kpMul D_R C_w_s)
  let fn := if is_flast then kpMul t_d (kpAdd N_w_s (kpMul rm1 D_w_s))
            else kpMul t_d (kpAdd N_w_s D_w_s)
  let fd := if is_flast then kpMul t_n (kpMul (kpAdd m_p rm1) D_w_s)
            else kpMul t_n (kpMul mp1 D_w_s)
  let Sn := kpScale 2 (kpMul rm1 (kpSub fd fn))
  let Sd := kpAdd fd fn
  let Ln := N_w_s; let Ld := kpScale k_den (kpMul mt_r (kpMul denR0 C_w_s))
  kpSub (kpMul Sn (kpMul Ld (kpAdd (kpScale 4 Ln) (kpScale 2 Ld))))
    (kpMul Sd (kpMul (kpSub Ln Ld) (kpAdd Ln (kpScale 5 Ld))))

end TheoremBPolyDefsUzt

section TheoremBPolyDefsUztProofs

lemma thmB_f1_lt_one_of_mltr {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t K : ℝ}
    (ht164 : (164 : ℝ) / 100 ≤ t) (ht_lo : (r : ℝ) / (m : ℝ) < t) (hK0 : 0 ≤ K) (hK2 : K ≤ 2) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + K * (rR0 + K) / (rR0 + 2 * K)
    w1 + 1 < ((m : ℝ) + 1) * t := by
  intro p rR0 w1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht_pos : 0 < t := by linarith
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hmt_r : 0 < (m : ℝ) * t - (r : ℝ) := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
  have hrR0_pos : 0 < rR0 := div_pos hmt_r h1p_pos
  have hw_le : w1 ≤ rR0 + 2 := by
    dsimp [w1]
    have h1 : K * (rR0 + K) / (rR0 + 2 * K) ≤ K := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg K]
    linarith
  suffices h : rR0 + 3 < ((m : ℝ) + 1) * t by linarith
  have hdiff : ((m : ℝ) + 1) * t - rR0 = (t + 1) / (1 - p) := by
    have hne1 : ((m : ℝ) + 1) * t ≠ 0 := by positivity
    have hz_eq : 1 - p = (1 + (m : ℝ) * t + t - (r : ℝ)) / (((m : ℝ) + 1) * t) := by
      dsimp [p]; field_simp [hne1]; ring
    have hden2 : 1 + (m : ℝ) * t + t - (r : ℝ) ≠ 0 := by linarith
    dsimp [rR0]; rw [hz_eq, div_div_eq_mul_div]; field_simp [hne1, hden2]; ring
  rw [← sub_pos, show ((m : ℝ) + 1) * t - (rR0 + 3) = ((m : ℝ) + 1) * t - rR0 - 3 by ring, hdiff]
  have h1p_eq : 1 - p = (((m : ℝ) + 1) * t - ((r : ℝ) - 1)) / (((m : ℝ) + 1) * t) := by
    dsimp [p]; field_simp [(by positivity : ((m : ℝ) + 1) * t ≠ 0)]
  have hm_le_r : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ r)
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnum_pos : 0 < (t + 1) - 3 * (1 - p) := by
    have h_eq : (t + 1) - 3 * (1 - p) =
        (((m : ℝ) + 1) * t * (t + 1) - 3 * (((m : ℝ) + 1) * t - ((r : ℝ) - 1))) / (((m : ℝ) + 1) * t) := by
      rw [h1p_eq]; field_simp [(by positivity : ((m : ℝ) + 1) * t ≠ 0)]
    rw [h_eq]
    refine div_pos ?_ (by positivity)
    by_cases ht2 : 2 ≤ t
    · have : 0 ≤ ((m : ℝ) + 1) * t * (t - 2) := by positivity
      nlinarith
    · push Not at ht2
      have h1 : ((m : ℝ) + 1) * t * (2 - t) ≤ (r : ℝ) * 2 * (2 - 164 / 100) := by
        have h_a : ((m : ℝ) + 1) * t ≤ (r : ℝ) * 2 := by nlinarith
        have h_b : 0 ≤ 2 - t := by linarith
        have h_c : 2 - t ≤ 2 - 164 / 100 := by linarith
        exact mul_le_mul h_a h_c h_b (by positivity)
      nlinarith
  rw [sub_pos, lt_div_iff₀ h1p_pos]; linarith

lemma thmB_eval_log2_f {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t B : ℝ}
    (ht164 : (164 : ℝ) / 100 ≤ t) (ht_lo : (r : ℝ) / (m : ℝ) < t) (h1B : 1 ≤ B)
    (r_p m_p t_n t_d : PolyExpr)
    (x₀ x₁ x₂ x₃ : ℝ) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (k_num k_den : ℤ) (hk_den : 0 < k_den) (hk_num : 0 ≤ k_num)
    (is_flast : Bool)
    (hcert : (thmB_log2_f_poly r_p m_p t_n t_d k_num k_den is_flast).checkKron = true)
    (he_r : r_p.eval x₀ x₁ x₂ x₃ = (r : ℝ))
    (he_m : m_p.eval x₀ x₁ x₂ x₃ = (m : ℝ))
    (ht_d_pos : 0 < t_d.eval x₀ x₁ x₂ x₃)
    (he_t : t_n.eval x₀ x₁ x₂ x₃ / t_d.eval x₀ x₁ x₂ x₃ = t)
    (hK_eq : kkK r = (k_num : ℝ) / (k_den : ℝ))
    (hK2 : kkK r ≤ 2)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : if is_flast then
        (((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) +
          kkK r * ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + kkK r) /
            ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + 2 * kkK r) ≤ (m : ℝ)
      else (m : ℝ) ≤
        (((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) +
          kkK r * ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + kkK r) /
            ((((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) + 2 * kkK r)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := by linarith
  have hmt_r : 0 < (m : ℝ) * t - (r : ℝ) := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := div_pos hmt_r h1p_pos
  have hK0 : 0 ≤ kkK r := kkK_nonneg r
  have hK_pos : 0 < kkK r := kkK_pos_of_two_le (by omega)
  have hw1_gt : rR0 < w1 := by dsimp [w1]; exact lt_add_of_pos_right _ (by positivity)
  have hw1_pos : 0 < w1 := lt_trans hrR0_pos hw1_gt
  have hlf_gt1 : 1 < lf := by
    dsimp [lf]
    have h1 : 1 < w1 / rR0 := (one_lt_div hrR0_pos).mpr hw1_gt
    have hp_pos : 0 < p := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have : 0 < (r : ℝ) - 1 := by linarith
      dsimp [p]; positivity
    have h1p_le1 : 1 - p ≤ 1 := by linarith
    rw [lt_div_iff₀ h1p_pos]; linarith
  set f_b : ℝ := if is_flast then (w1 + (r : ℝ) - 1) / (t * ((m : ℝ) + (r : ℝ) - 1))
                 else (w1 + 1) / (t * ((m : ℝ) + 1))
  have hr3_le : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfb_pos : 0 < f_b := by
    by_cases hf : is_flast <;> simp only [f_b, hf, Bool.false_eq_true, ↓reduceIte]
    · exact div_pos (by linarith) (mul_pos ht_pos (by linarith))
    · positivity
  have hfb_le1 : f_b ≤ 1 := by
    by_cases hf : is_flast
    · simp only [hf, ↓reduceIte] at hwm; simp only [f_b, hf, ↓reduceIte]
      rw [div_le_one (mul_pos ht_pos (by linarith))]
      nlinarith
    · simp only [f_b, hf, Bool.false_eq_true, ↓reduceIte]
      rw [div_le_one (by positivity)]
      linarith [thmB_f1_lt_one_of_mltr hr hm hmr ht164 ht_lo hK0 hK2]
  have hprod_le_fb : ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
      f_b ^ (r - 1) := by
    have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
        ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
      intro n f g hf0 hfg
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
          (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hpow : f_b ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), f_b := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; positivity
    · intro j hj_lt
      have hj_le : (j : ℝ) ≤ (r : ℝ) - 2 := by
        have : (j : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ r)
        linarith
      by_cases hf : is_flast
      · simp only [hf, ↓reduceIte] at hwm; simp only [f_b, hf, ↓reduceIte]
        rw [div_le_div_iff₀ (by positivity) (mul_pos ht_pos (by linarith))]
        have hdiff : ((w1 + (r : ℝ) - 1) * (t * ((m : ℝ) + 1 + (j : ℝ))) -
            (w1 + 1 + (j : ℝ)) * (t * ((m : ℝ) + (r : ℝ) - 1))) =
            t * ((m : ℝ) - w1) * ((r : ℝ) - 2 - (j : ℝ)) := by ring
        have hrhs : 0 ≤ t * ((m : ℝ) - w1) * ((r : ℝ) - 2 - (j : ℝ)) := by
          have : 0 ≤ (m : ℝ) - w1 := sub_nonneg.mpr hwm
          have : 0 ≤ (r : ℝ) - 2 - (j : ℝ) := by linarith
          positivity
        linarith
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hwm
        simp only [f_b, hf, Bool.false_eq_true, ↓reduceIte]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (w1 + 1) * (t * ((m : ℝ) + 1 + (j : ℝ))) -
            (w1 + 1 + (j : ℝ)) * (t * ((m : ℝ) + 1)) =
            t * (w1 - (m : ℝ)) * (j : ℝ) := by ring
        have hrhs : 0 ≤ t * (w1 - (m : ℝ)) * (j : ℝ) := by
          have : 0 ≤ w1 - (m : ℝ) := sub_nonneg.mpr hwm; positivity
        linarith
  have hev := PolyExpr.eval_nonneg_of_checkKron hx₀ hx₁ hx₂ hx₃ _ hcert
  set td_v := t_d.eval x₀ x₁ x₂ x₃; set tn_v := t_n.eval x₀ x₁ x₂ x₃
  have htn_eq : tn_v = t * td_v := by rw [← he_t, div_mul_cancel₀ _ ht_d_pos.ne']
  set mt_r_v := (m : ℝ) * tn_v - (r : ℝ) * td_v
  set mp1t_v := ((m : ℝ) + 1) * tn_v
  set denR0_v := mp1t_v - ((r : ℝ) - 1) * td_v
  have hmt_v_pos : 0 < mt_r_v := by dsimp [mt_r_v]; rw [htn_eq]; nlinarith
  have hmp1t_pos : 0 < mp1t_v := by dsimp [mp1t_v]; rw [htn_eq]; positivity
  have hdenR0_pos : 0 < denR0_v := by
    dsimp [denR0_v, mp1t_v]; rw [htn_eq]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  set N_R_v := mt_r_v * mp1t_v; set D_R_v := td_v * denR0_v
  have hD_R_pos : 0 < D_R_v := by dsimp [D_R_v]; positivity
  have hrR0_eq : rR0 = N_R_v / D_R_v := by
    dsimp [rR0, p, N_R_v, D_R_v, mt_r_v, mp1t_v, denR0_v]; rw [htn_eq]
    have hne1 : ((m : ℝ) + 1) * t ≠ 0 := by positivity
    have hne2 : ((m : ℝ) + 1) * t - ((r : ℝ) - 1) ≠ 0 := by
      have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    field_simp [ht_d_pos.ne', hne1, hne2]
  set kd : ℝ := (k_den : ℝ); set kn : ℝ := (k_num : ℝ)
  have hkd_pos : 0 < kd := by dsimp [kd]; exact_mod_cast hk_den
  have hkn_nn : 0 ≤ kn := by dsimp [kn]; exact_mod_cast hk_num
  set N_w_v := kd * kd * (N_R_v * N_R_v) + 3 * kn * kd * (N_R_v * D_R_v) + kn * kn * (D_R_v * D_R_v)
  set C_w_v := kd * N_R_v + 2 * kn * D_R_v
  set D_w_v := kd * (D_R_v * C_w_v)
  have hN_R_pos : 0 < N_R_v := by dsimp [N_R_v]; positivity
  have hC_w_pos : 0 < C_w_v := by dsimp [C_w_v]; positivity
  have hD_w_pos : 0 < D_w_v := by dsimp [D_w_v]; positivity
  have hw1_eq : w1 = N_w_v / D_w_v := by
    dsimp [w1]; rw [hrR0_eq, hK_eq]; dsimp [N_w_v, D_w_v, C_w_v]
    have hcw_ne : N_R_v * kd + D_R_v * kn * 2 ≠ 0 := by linarith [hC_w_pos]
    field_simp [hD_R_pos.ne', hkd_pos.ne', hcw_ne]; ring
  have hlf_eq : lf = N_w_v / (kd * (mt_r_v * (denR0_v * C_w_v))) := by
    dsimp [lf]; rw [hw1_eq, hrR0_eq]
    have hp_eq : 1 - p = denR0_v / mp1t_v := by
      dsimp [p, denR0_v, mp1t_v]; rw [htn_eq]; field_simp [ht_d_pos.ne']
    rw [hp_eq]; dsimp [D_w_v, D_R_v, N_R_v]
    field_simp [hmt_v_pos.ne', hmp1t_pos.ne', hdenR0_pos.ne', hC_w_pos.ne', hkd_pos.ne', ht_d_pos.ne']
  set fn_v : ℝ := if is_flast then td_v * (N_w_v + ((r : ℝ) - 1) * D_w_v) else td_v * (N_w_v + D_w_v)
  set fd_v : ℝ := if is_flast then tn_v * (((m : ℝ) + ((r : ℝ) - 1)) * D_w_v) else tn_v * (((m : ℝ) + 1) * D_w_v)
  have hfd_pos : 0 < fd_v := by
    by_cases hf : is_flast <;> simp only [fd_v, hf, Bool.false_eq_true, ↓reduceIte]
    · rw [htn_eq]; exact mul_pos (mul_pos ht_pos ht_d_pos) (mul_pos (by linarith) hD_w_pos)
    · rw [htn_eq]; positivity
  have hfb_eq : f_b = fn_v / fd_v := by
    by_cases hf : is_flast <;> simp only [f_b, fn_v, fd_v, hf, Bool.false_eq_true, ↓reduceIte]
    · rw [hw1_eq, htn_eq, show (m : ℝ) + (r : ℝ) - 1 = (m : ℝ) + ((r : ℝ) - 1) by ring]
      field_simp [ht_pos.ne', ht_d_pos.ne', hD_w_pos.ne',
        (by linarith : (m : ℝ) + ((r : ℝ) - 1) ≠ 0)]; ring
    · rw [hw1_eq, htn_eq]; field_simp [ht_pos.ne', ht_d_pos.ne', hD_w_pos.ne']
  set Sn_v := 2 * (((r : ℝ) - 1) * (fd_v - fn_v))
  set Sd_v := fd_v + fn_v
  set Ln_v := N_w_v; set Ld_v := kd * (mt_r_v * (denR0_v * C_w_v))
  have hLd_pos : 0 < Ld_v := by dsimp [Ld_v]; positivity
  have hSd_pos : 0 < Sd_v := by
    have hfn_pos : 0 < fn_v := (div_pos_iff_of_pos_right hfd_pos).mp (hfb_eq ▸ hfb_pos)
    dsimp [Sd_v]; positivity
  set p_mt_r := kpSub (kpMul m_p t_n) (kpMul r_p t_d)
  set p_mp1 := kpAdd m_p (kpConst 1)
  set p_rm1 := kpSub r_p (kpConst 1)
  set p_mp1t := kpMul p_mp1 t_n
  set p_denR0 := kpSub p_mp1t (kpMul p_rm1 t_d)
  set p_NR := kpMul p_mt_r p_mp1t
  set p_DR := kpMul t_d p_denR0
  set p_Nw := kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
    (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))
  set p_Cw := kpAdd (kpScale k_den p_NR) (kpScale (2 * k_num) p_DR)
  set p_Dw := kpScale k_den (kpMul p_DR p_Cw)
  set p_fn := if is_flast then kpMul t_d (kpAdd p_Nw (kpMul p_rm1 p_Dw)) else kpMul t_d (kpAdd p_Nw p_Dw)
  set p_fd := if is_flast then kpMul t_n (kpMul (kpAdd m_p p_rm1) p_Dw) else kpMul t_n (kpMul p_mp1 p_Dw)
  set p_Sn := kpScale 2 (kpMul p_rm1 (kpSub p_fd p_fn))
  set p_Sd := kpAdd p_fd p_fn
  set p_Ld := kpScale k_den (kpMul p_mt_r (kpMul p_denR0 p_Cw))
  have h_mt_r_e : p_mt_r.eval x₀ x₁ x₂ x₃ = mt_r_v := by simp [p_mt_r, he_r, he_m]; ring
  have h_mp1_e : p_mp1.eval x₀ x₁ x₂ x₃ = (m : ℝ) + 1 := by simp [p_mp1, he_m]
  have h_rm1_e : p_rm1.eval x₀ x₁ x₂ x₃ = (r : ℝ) - 1 := by simp [p_rm1, he_r]
  have h_mp1t_e : p_mp1t.eval x₀ x₁ x₂ x₃ = mp1t_v := by simp [p_mp1t, h_mp1_e]; rfl
  have h_denR0_e : p_denR0.eval x₀ x₁ x₂ x₃ = denR0_v := by simp [p_denR0, h_mp1t_e, h_rm1_e]; rfl
  have h_NR_e : p_NR.eval x₀ x₁ x₂ x₃ = N_R_v := by simp [p_NR, h_mt_r_e, h_mp1t_e]; rfl
  have h_DR_e : p_DR.eval x₀ x₁ x₂ x₃ = D_R_v := by simp [p_DR, h_denR0_e]; rfl
  have h_Cw_e : p_Cw.eval x₀ x₁ x₂ x₃ = C_w_v := by
    dsimp only [p_Cw]; rw [eval_kpAdd, eval_kpScale, eval_kpScale, h_NR_e, h_DR_e]; push_cast; rfl
  have h_Nw_e : p_Nw.eval x₀ x₁ x₂ x₃ = N_w_v := by
    change (kpAdd (kpScale (k_den * k_den) (kpMul p_NR p_NR))
      (kpAdd (kpScale (3 * k_num * k_den) (kpMul p_NR p_DR)) (kpScale (k_num * k_num) (kpMul p_DR p_DR)))).eval x₀ x₁ x₂ x₃ = N_w_v
    rw [eval_kpAdd, eval_kpAdd, eval_kpScale, eval_kpScale, eval_kpScale,
      eval_kpMul (p := p_NR) (q := p_NR), eval_kpMul (p := p_NR) (q := p_DR), eval_kpMul (p := p_DR) (q := p_DR),
      h_NR_e, h_DR_e]
    push_cast; dsimp [N_w_v]; ring
  have h_Dw_e : p_Dw.eval x₀ x₁ x₂ x₃ = D_w_v := by
    dsimp only [p_Dw]; rw [eval_kpScale, eval_kpMul (p := p_DR) (q := p_Cw), h_DR_e, h_Cw_e]
  have h_fn_e : p_fn.eval x₀ x₁ x₂ x₃ = fn_v := by
    by_cases hf : is_flast
    · simp only [p_fn, fn_v, hf, ↓reduceIte]
      rw [eval_kpMul (p := t_d) (q := kpAdd p_Nw (kpMul p_rm1 p_Dw)),
        eval_kpAdd (p := p_Nw) (q := kpMul p_rm1 p_Dw),
        eval_kpMul (p := p_rm1) (q := p_Dw), h_Nw_e, h_rm1_e, h_Dw_e]
    · simp only [p_fn, fn_v, hf, Bool.false_eq_true, ↓reduceIte]
      rw [eval_kpMul (p := t_d) (q := kpAdd p_Nw p_Dw), eval_kpAdd (p := p_Nw) (q := p_Dw), h_Nw_e, h_Dw_e]
  have h_fd_e : p_fd.eval x₀ x₁ x₂ x₃ = fd_v := by
    by_cases hf : is_flast
    · simp only [p_fd, fd_v, hf, ↓reduceIte]
      rw [eval_kpMul (p := t_n) (q := kpMul (kpAdd m_p p_rm1) p_Dw),
        eval_kpMul (p := kpAdd m_p p_rm1) (q := p_Dw), eval_kpAdd (p := m_p) (q := p_rm1),
        he_m, h_rm1_e, h_Dw_e]
    · simp only [p_fd, fd_v, hf, Bool.false_eq_true, ↓reduceIte]
      rw [eval_kpMul (p := t_n) (q := kpMul p_mp1 p_Dw),
        eval_kpMul (p := p_mp1) (q := p_Dw), h_mp1_e, h_Dw_e]
  have h_Sn_e : p_Sn.eval x₀ x₁ x₂ x₃ = Sn_v := by
    dsimp only [p_Sn]; rw [eval_kpScale, eval_kpMul (p := p_rm1) (q := kpSub p_fd p_fn),
      eval_kpSub (p := p_fd) (q := p_fn), h_rm1_e, h_fd_e, h_fn_e]; push_cast; rfl
  have h_Sd_e : p_Sd.eval x₀ x₁ x₂ x₃ = Sd_v := by
    dsimp only [p_Sd]; rw [eval_kpAdd, h_fd_e, h_fn_e]
  have h_Ld_e : p_Ld.eval x₀ x₁ x₂ x₃ = Ld_v := by
    dsimp only [p_Ld]; rw [eval_kpScale, eval_kpMul (p := p_mt_r) (q := kpMul p_denR0 p_Cw),
      eval_kpMul (p := p_denR0) (q := p_Cw), h_mt_r_e, h_denR0_e, h_Cw_e]
  have hev_rw : (thmB_log2_f_poly r_p m_p t_n t_d k_num k_den is_flast).eval x₀ x₁ x₂ x₃ =
      Sn_v * (Ld_v * (4 * Ln_v + 2 * Ld_v)) - Sd_v * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v)) := by
    have hpoly_rw : thmB_log2_f_poly r_p m_p t_n t_d k_num k_den is_flast =
        kpSub (kpMul p_Sn (kpMul p_Ld (kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld))))
          (kpMul p_Sd (kpMul (kpSub p_Nw p_Ld) (kpAdd p_Nw (kpScale 5 p_Ld)))) := rfl
    rw [hpoly_rw]
    rw [eval_kpSub,
      eval_kpMul (p := p_Sn) (q := kpMul p_Ld (kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld))),
      eval_kpMul (p := p_Ld) (q := kpAdd (kpScale 4 p_Nw) (kpScale 2 p_Ld)),
      eval_kpAdd (p := kpScale 4 p_Nw) (q := kpScale 2 p_Ld),
      eval_kpScale (p := p_Nw), eval_kpScale (p := p_Ld),
      eval_kpMul (p := p_Sd) (q := kpMul (kpSub p_Nw p_Ld) (kpAdd p_Nw (kpScale 5 p_Ld))),
      eval_kpMul (p := kpSub p_Nw p_Ld) (q := kpAdd p_Nw (kpScale 5 p_Ld)),
      eval_kpSub (p := p_Nw) (q := p_Ld),
      eval_kpAdd (p := p_Nw) (q := kpScale 5 p_Ld),
      eval_kpScale (p := p_Ld),
      h_Sn_e, h_Ld_e, h_Nw_e, h_Sd_e]
    push_cast; rfl
  have h_log_fb : (r - 1 : ℕ) * Real.log (1 / f_b) ≥ Sn_v / Sd_v := by
    have hz : 0 ≤ 1 / f_b - 1 := sub_nonneg.mpr ((one_le_div hfb_pos).mpr hfb_le1)
    have hlog := log_one_add_ge hz
    have h1 : 1 + (1 / f_b - 1) = 1 / f_b := by ring
    have h2 : 2 * (1 / f_b - 1) / (2 + (1 / f_b - 1)) = 2 * (fd_v - fn_v) / (fd_v + fn_v) := by
      have hfn_pos : 0 < fn_v := (div_pos_iff_of_pos_right hfd_pos).mp (hfb_eq ▸ hfb_pos)
      have hfn_ne : fn_v ≠ 0 := hfn_pos.ne'; have hfd_ne : fd_v ≠ 0 := hfd_pos.ne'
      rw [hfb_eq]
      generalize fn_v = afn at hfn_ne ⊢; generalize fd_v = afd at hfd_ne ⊢
      field_simp [hfn_ne, hfd_ne]; ring
    rw [h1, h2] at hlog
    have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ))
    rw [hrm1_cast] at hmul ⊢
    refine le_trans (le_of_eq ?_) hmul
    dsimp [Sn_v, Sd_v]; ring
  have h_log_lf : Real.log lf ≤ (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by
    have h1 := thmB_log1p_ub hlf_gt1.le
    have hlf_eq' : lf = Ln_v / Ld_v := hlf_eq
    have h2 : (lf - 1) * (lf + 5) / (4 * lf + 2) =
        (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by
      rw [hlf_eq']; field_simp [hLd_pos.ne']
    linarith
  have h_cmp : (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) ≤ Sn_v / Sd_v := by
    rw [hev_rw] at hev; rw [← sub_nonneg]
    have hLn_pos : 0 < Ln_v := by dsimp [Ln_v, N_w_v]; positivity
    have h42_pos : 0 < 4 * Ln_v + 2 * Ld_v := by linarith [hLn_pos, hLd_pos]
    have hden_pos : 0 < Sd_v * (Ld_v * (4 * Ln_v + 2 * Ld_v)) :=
      mul_pos hSd_pos (mul_pos hLd_pos h42_pos)
    set a42 := 4 * Ln_v + 2 * Ld_v
    have ha42_ne : a42 ≠ 0 := h42_pos.ne'
    have heq : Sn_v / Sd_v - (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * a42) =
        (Sn_v * (Ld_v * a42) - Sd_v * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v))) /
          (Sd_v * (Ld_v * a42)) := by
      have hSd_ne := hSd_pos.ne'; have hLd_ne := hLd_pos.ne'
      generalize Sn_v = aSn; generalize Sd_v = aSd at hSd_ne ⊢
      generalize Ln_v = aLn; generalize Ld_v = aLd at hLd_ne ⊢
      generalize a42 = a42v at ha42_ne ⊢
      field_simp [hSd_ne, hLd_ne, ha42_ne]
    rw [heq]; exact div_nonneg hev hden_pos.le
  have h_log_prod : Real.log (f_b ^ (r - 1) * lf) ≤ 0 := by
    rw [Real.log_mul (pow_pos hfb_pos _).ne' (by linarith), Real.log_pow]
    have hinv : Real.log (1 / f_b) = -Real.log f_b := by simp
    rw [hinv] at h_log_fb
    linarith
  have h_pow_lf : f_b ^ (r - 1) * lf ≤ 1 := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos hfb_pos _) (by linarith)) one_pos, Real.log_one]
    exact h_log_prod
  exact le_trans (mul_le_mul_of_nonneg_right hprod_le_fb (by linarith)) (le_trans h_pow_lf h1B)

end TheoremBPolyDefsUztProofs

section TheoremBPolyDefsUztMore

lemma thmB_uzt_identities {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (ht1 : 1 ≤ t) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let z := 1 - p
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / z
    0 < p ∧ p < 1 ∧ 0 < z ∧ z ≤ (10 * t - 9) / (10 * t) ∧
      ((m : ℝ) + 1) * t = rR0 + (t + 1) / z ∧
      (r : ℝ) - 1 = (1 - z) * (rR0 + (t + 1) / z) ∧
      3 < (t + 1) / z := by
  intro p z rR0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht_pos : 0 < t := by linarith
  have hm_le_r : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ r)
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hrm1_pos : 0 < (r : ℝ) - 1 := by linarith
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have hmt : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    linarith
  have hz_pos : 0 < z := sub_pos.mpr hp_lt1
  have hp_lb : 9 / (10 * t) ≤ p := by
    dsimp [p]
    have h1 : 9 / (10 * t) ≤ ((r : ℝ) - 1) / ((r : ℝ) * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : ((r : ℝ) - 1) / ((r : ℝ) * t) ≤ ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) := by
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right hm_le_r ht_pos.le
    exact le_trans h1 h2
  have hz_ub : z ≤ (10 * t - 9) / (10 * t) := by
    dsimp [z]
    have heq : 1 - 9 / (10 * t) = (10 * t - 9) / (10 * t) := by field_simp
    linarith
  have hu1_eq : ((m : ℝ) + 1) * t = rR0 + (t + 1) / z := by
    have hne1 : ((m : ℝ) + 1) * t ≠ 0 := by positivity
    have hz_eq : z = (1 + (m : ℝ) * t + t - (r : ℝ)) / (((m : ℝ) + 1) * t) := by
      dsimp [z, p]; field_simp [hne1]; ring
    have hmt : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    have hden2 : 1 + (m : ℝ) * t + t - (r : ℝ) ≠ 0 := by linarith
    dsimp [rR0]; rw [hz_eq, div_div_eq_mul_div]; field_simp [hne1, hden2]; ring
  have hrm1_eq : (r : ℝ) - 1 = (1 - z) * (rR0 + (t + 1) / z) := by
    rw [← hu1_eq]; dsimp [z, p]; field_simp [(by positivity : ((m : ℝ) + 1) * t ≠ 0)]; ring
  have htz_gt3 : 3 < (t + 1) / z := by
    have h10t9 : 0 < 10 * t - 9 := by linarith
    have h1 : 10 * t * (t + 1) / (10 * t - 9) ≤ (t + 1) / z := by
      rw [div_le_div_iff₀ h10t9 hz_pos]
      have hmul := mul_le_mul_of_nonneg_left hz_ub (by positivity : 0 ≤ 10 * t * (t + 1))
      have heq : 10 * t * (t + 1) * ((10 * t - 9) / (10 * t)) = (t + 1) * (10 * t - 9) := by field_simp
      rw [heq] at hmul; linarith
    have h2 : 3 < 10 * t * (t + 1) / (10 * t - 9) := by
      rw [lt_div_iff₀ h10t9]
      nlinarith [sq_nonneg (t - 1)]
    exact lt_of_lt_of_le h2 h1
  exact ⟨hp_pos, hp_lt1, hz_pos, hz_ub, hu1_eq, hrm1_eq, htz_gt3⟩

lemma thmB_eval_uzt_gt_reg1 {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t B : ℝ}
    (ht164 : (164 : ℝ) / 100 ≤ t) (ht_lo : (r : ℝ) / (m : ℝ) < t) (h1B : 1 ≤ B)
    (hcert : thmB_uzt_gt_reg1_poly.checkKron = true)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
      let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
      (m : ℝ) < rR0 + 2 * (rR0 + 2) / (rR0 + 4)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + 2 * (rR0 + 2) / (rR0 + 4)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  obtain ⟨hp_pos, hp_lt1, hz_pos, hz_ub, hu1_eq, hrm1_eq, htz_gt3⟩ :=
    thmB_uzt_identities hr10 hm hmr ht_lo (by linarith)
  set z := 1 - p
  have ht_pos : 0 < t := by linarith
  have hR0_nn : 0 ≤ rR0 - 1 := sub_nonneg.mpr hrR0_gt1.le
  have hT_nn : 0 ≤ t - 164 / 100 := sub_nonneg.mpr ht164
  set A_v := (10 * t - 9) / (10 * t) - z
  set B_v := z
  have hA_nn : 0 ≤ A_v := sub_nonneg.mpr hz_ub
  have hB_nn : 0 ≤ B_v := hz_pos.le
  have hev := PolyExpr.eval_nonneg_of_checkKron hR0_nn hT_nn hA_nn hB_nn _ hcert
  set u1 := ((m : ℝ) + 1) * t
  have hu1_pos : 0 < u1 := by dsimp [u1]; positivity
  have hw1_pos : 0 < w1 := by dsimp [w1]; positivity
  have hw1_gt : rR0 < w1 := by dsimp [w1]; exact lt_add_of_pos_right _ (by positivity)
  have hlf_gt1 : 1 < lf := by
    dsimp [lf]
    have h1 : 1 < w1 / rR0 := (one_lt_div (by positivity : 0 < rR0)).mpr hw1_gt
    have h2 : z ≤ 1 := by dsimp [z]; linarith
    rw [lt_div_iff₀ hz_pos]; linarith
  have hf1_lt1 : (w1 + 1) / u1 < 1 := by
    rw [div_lt_one hu1_pos]
    dsimp [u1, w1, rR0, p]
    have h := thmB_f1_lt_one_of_mltr (K := 2) (by omega) hm hmr ht164 ht_lo (by norm_num) le_rfl
    dsimp only at h; norm_num at h ⊢; exact h
  have hf1_pos : 0 < (w1 + 1) / u1 := by positivity
  have hprod_le : ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
      ((w1 + 1) / u1) ^ (r - 1) := by
    have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
        ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
      intro n f g hf0 hfg
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
          (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hpow : ((w1 + 1) / u1) ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), ((w1 + 1) / u1) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; positivity
    · intro j _
      dsimp [u1]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (w1 + 1) * (t * ((m : ℝ) + 1 + (j : ℝ))) -
          (w1 + 1 + (j : ℝ)) * (t * ((m : ℝ) + 1)) = t * (w1 - (m : ℝ)) * (j : ℝ) := by ring
      have hrhs : 0 ≤ t * (w1 - (m : ℝ)) * (j : ℝ) := by
        have : 0 ≤ w1 - (m : ℝ) := sub_nonneg.mpr hwm.le; positivity
      linarith
  -- Map polynomial evaluation
  set tn_v : ℝ := 100 * t
  set td_v : ℝ := 100
  set zn_v := (10 * tn_v - 9 * td_v) * B_v
  set zd_v := 10 * tn_v * (A_v + B_v)
  set omz_v := 10 * tn_v * A_v + 9 * td_v * B_v
  set un_v := rR0 * (td_v * zn_v) + (tn_v + td_v) * zd_v
  set ud_v := td_v * zn_v
  set Nw_v := rR0 * rR0 + 6 * rR0 + 4
  set Dw_v := rR0 + 4
  have hAB_eq : A_v + B_v = (10 * t - 9) / (10 * t) := by dsimp [A_v, B_v]; ring
  have hzd_eq : zd_v = 100 * (10 * t - 9) := by
    dsimp [zd_v, tn_v]; rw [hAB_eq]; field_simp [ht_pos.ne']
  have hzd_pos : 0 < zd_v := by rw [hzd_eq]; linarith
  have hzn_eq : zn_v = zd_v * z := by
    dsimp [zn_v, B_v, tn_v, td_v]; rw [hzd_eq]; ring
  have hzn_pos : 0 < zn_v := by rw [hzn_eq]; exact mul_pos hzd_pos hz_pos
  have homz_eq : omz_v = zd_v * (1 - z) := by
    dsimp [omz_v, A_v, B_v, tn_v, td_v]; rw [hzd_eq]; field_simp [ht_pos.ne']; ring
  have hud_eq : ud_v = 100 * zd_v * z := by dsimp [ud_v, td_v]; rw [hzn_eq]; ring
  have hun_eq : un_v = 100 * zd_v * z * u1 := by
    dsimp [un_v, tn_v, td_v]; rw [hzn_eq]
    have h_u1 : u1 = rR0 + (t + 1) / z := hu1_eq
    have hz_ne : z ≠ 0 := hz_pos.ne'
    rw [h_u1]
    generalize zd_v = azd; generalize z = az at hz_ne ⊢
    field_simp [hz_ne]
  have hw1_eq : w1 = Nw_v / Dw_v := by
    dsimp [w1, Nw_v, Dw_v]; field_simp [(by positivity : rR0 + 4 ≠ 0)]; ring
  set num_diff_u_v := (tn_v + td_v) * (zd_v * Dw_v) - (td_v * zn_v) * (3 * rR0 + 8)
  have hndu_pos : 0 < num_diff_u_v := by
    dsimp [num_diff_u_v, tn_v, td_v, Dw_v]; rw [hzn_eq]
    have h1 : (100 * t + 100) * (zd_v * (rR0 + 4)) - 100 * (zd_v * z) * (3 * rR0 + 8) =
        100 * zd_v * z * ((t + 1) / z * (rR0 + 4) - (3 * rR0 + 8)) := by
      have htz : z * ((t + 1) / z) = t + 1 := mul_div_cancel₀ _ hz_pos.ne'
      calc (100 * t + 100) * (zd_v * (rR0 + 4)) - 100 * (zd_v * z) * (3 * rR0 + 8)
          = 100 * zd_v * ((t + 1) * (rR0 + 4) - z * (3 * rR0 + 8)) := by ring
        _ = 100 * zd_v * (z * ((t + 1) / z) * (rR0 + 4) - z * (3 * rR0 + 8)) := by rw [htz]
        _ = 100 * zd_v * z * ((t + 1) / z * (rR0 + 4) - (3 * rR0 + 8)) := by ring
    rw [h1]
    have h2 : 3 * (rR0 + 4) < (t + 1) / z * (rR0 + 4) := mul_lt_mul_of_pos_right htz_gt3 (by positivity)
    have h3 : 0 < (t + 1) / z * (rR0 + 4) - (3 * rR0 + 8) := by linarith
    positivity
  set Sn_v := 2 * (omz_v * num_diff_u_v * un_v)
  set Sd_v := zd_v * (td_v * zn_v) * (Dw_v * un_v + (Nw_v + Dw_v) * ud_v)
  set Ln_v := Nw_v * zd_v
  set Ld_v := rR0 * (Dw_v * zn_v)
  have hSd_pos : 0 < Sd_v := by
    have hun_pos : 0 < un_v := by rw [hun_eq]; positivity
    have hud_pos : 0 < ud_v := by rw [hud_eq]; positivity
    dsimp [Sd_v, td_v]; positivity
  have hLd_pos : 0 < Ld_v := by dsimp [Ld_v, Dw_v]; positivity
  have hLn_pos : 0 < Ln_v := by dsimp [Ln_v, Nw_v]; positivity
  have hlf_eq : lf = Ln_v / Ld_v := by
    dsimp [lf, Ln_v, Ld_v]; rw [hw1_eq, hzn_eq]; change Nw_v / Dw_v / rR0 / z = _
    field_simp [hw1_pos.ne', (by positivity : rR0 ≠ 0), hz_pos.ne', hzd_pos.ne', (by positivity : Dw_v ≠ 0)]
  have hev_rw : thmB_uzt_gt_reg1_poly.eval (rR0 - 1) (t - 164 / 100) A_v B_v =
      Sn_v * (Ld_v * (4 * Ln_v + 2 * Ld_v)) - Sd_v * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v)) := by
    set x0 := rR0 - 1
    set x1 := t - 164 / 100
    set p_rR0 := kpAdd (kpConst 1) kpV0
    set p_tn := kpAdd (kpConst 164) (kpScale 100 kpV1)
    set p_td := kpConst 100
    set p_zn := kpMul (kpSub (kpScale 10 p_tn) (kpScale 9 p_td)) kpV3
    set p_zd := kpMul (kpScale 10 p_tn) (kpAdd kpV2 kpV3)
    set p_omz := kpAdd (kpMul (kpScale 10 p_tn) kpV2) (kpMul (kpScale 9 p_td) kpV3)
    set p_un := kpAdd (kpMul p_rR0 (kpMul p_td p_zn)) (kpMul (kpAdd p_tn p_td) p_zd)
    set p_ud := kpMul p_td p_zn
    set p_Nw := kpAdd (kpMul p_rR0 p_rR0) (kpAdd (kpScale 6 p_rR0) (kpConst 4))
    set p_Dw := kpAdd p_rR0 (kpConst 4)
    set p_ndu := kpSub (kpMul (kpAdd p_tn p_td) (kpMul p_zd p_Dw)) (kpMul (kpMul p_td p_zn) (kpAdd (kpScale 3 p_rR0) (kpConst 8)))
    set p_Sn := kpScale 2 (kpMul (kpMul p_omz p_ndu) p_un)
    set p_Sd := kpMul (kpMul p_zd (kpMul p_td p_zn)) (kpAdd (kpMul p_Dw p_un) (kpMul (kpAdd p_Nw p_Dw) p_ud))
    set p_Ln := kpMul p_Nw p_zd
    set p_Ld := kpMul p_rR0 (kpMul p_Dw p_zn)
    have h1 : p_rR0.eval x0 x1 A_v B_v = rR0 := by simp [p_rR0, x0]
    have h2 : p_tn.eval x0 x1 A_v B_v = tn_v := by simp [p_tn, x1, tn_v]; ring
    have h3 : p_td.eval x0 x1 A_v B_v = td_v := by simp [p_td, td_v]
    have h4 : p_zn.eval x0 x1 A_v B_v = zn_v := by simp [p_zn, h2, h3]; rfl
    have h5 : p_zd.eval x0 x1 A_v B_v = zd_v := by simp [p_zd, h2]; rfl
    have h6 : p_omz.eval x0 x1 A_v B_v = omz_v := by simp [p_omz, h2, h3]; rfl
    have h7 : p_un.eval x0 x1 A_v B_v = un_v := by simp [p_un, h1, h2, h3, h4, h5]; rfl
    have h8 : p_ud.eval x0 x1 A_v B_v = ud_v := by simp [p_ud, h3, h4]; rfl
    have h9 : p_Nw.eval x0 x1 A_v B_v = Nw_v := by
      change (kpAdd (kpMul p_rR0 p_rR0) (kpAdd (kpScale 6 p_rR0) (kpConst 4))).eval x0 x1 A_v B_v = Nw_v
      rw [eval_kpAdd, eval_kpAdd, eval_kpMul (p := p_rR0) (q := p_rR0), eval_kpScale (p := p_rR0), eval_kpConst, h1]
      push_cast; dsimp [Nw_v]; ring
    have h10 : p_Dw.eval x0 x1 A_v B_v = Dw_v := by
      dsimp only [p_Dw]; rw [eval_kpAdd, eval_kpConst, h1]; push_cast; rfl
    have h11 : p_ndu.eval x0 x1 A_v B_v = num_diff_u_v := by
      change (kpSub (kpMul (kpAdd p_tn p_td) (kpMul p_zd p_Dw))
        (kpMul (kpMul p_td p_zn) (kpAdd (kpScale 3 p_rR0) (kpConst 8)))).eval x0 x1 A_v B_v = num_diff_u_v
      rw [eval_kpSub,
        eval_kpMul (p := kpAdd p_tn p_td) (q := kpMul p_zd p_Dw),
        eval_kpAdd (p := p_tn) (q := p_td),
        eval_kpMul (p := p_zd) (q := p_Dw),
        eval_kpMul (p := kpMul p_td p_zn) (q := kpAdd (kpScale 3 p_rR0) (kpConst 8)),
        eval_kpMul (p := p_td) (q := p_zn),
        eval_kpAdd (p := kpScale 3 p_rR0) (q := kpConst 8),
        eval_kpScale (p := p_rR0), eval_kpConst (c := 8),
        h1, h2, h3, h4, h5, h10]
      push_cast; rfl
    have h12 : p_Sn.eval x0 x1 A_v B_v = Sn_v := by
      dsimp only [p_Sn]; rw [eval_kpScale, eval_kpMul (p := kpMul p_omz p_ndu) (q := p_un),
        eval_kpMul (p := p_omz) (q := p_ndu), h6, h11, h7]; push_cast; rfl
    have h13 : p_Sd.eval x0 x1 A_v B_v = Sd_v := by
      change (kpMul (kpMul p_zd (kpMul p_td p_zn))
        (kpAdd (kpMul p_Dw p_un) (kpMul (kpAdd p_Nw p_Dw) p_ud))).eval x0 x1 A_v B_v = Sd_v
      rw [eval_kpMul (p := kpMul p_zd (kpMul p_td p_zn)) (q := kpAdd (kpMul p_Dw p_un) (kpMul (kpAdd p_Nw p_Dw) p_ud)),
        eval_kpMul (p := p_zd) (q := kpMul p_td p_zn),
        eval_kpMul (p := p_td) (q := p_zn),
        eval_kpAdd (p := kpMul p_Dw p_un) (q := kpMul (kpAdd p_Nw p_Dw) p_ud),
        eval_kpMul (p := p_Dw) (q := p_un),
        eval_kpMul (p := kpAdd p_Nw p_Dw) (q := p_ud),
        eval_kpAdd (p := p_Nw) (q := p_Dw),
        h5, h3, h4, h10, h7, h9, h8]
    have h14 : p_Ln.eval x0 x1 A_v B_v = Ln_v := by
      dsimp only [p_Ln]; rw [eval_kpMul (p := p_Nw) (q := p_zd), h9, h5]
    have h15 : p_Ld.eval x0 x1 A_v B_v = Ld_v := by
      dsimp only [p_Ld]; rw [eval_kpMul (p := p_rR0) (q := kpMul p_Dw p_zn), eval_kpMul (p := p_Dw) (q := p_zn), h1, h10, h4]
    have hpoly : thmB_uzt_gt_reg1_poly =
        kpSub (kpMul p_Sn (kpMul p_Ld (kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld))))
          (kpMul p_Sd (kpMul (kpSub p_Ln p_Ld) (kpAdd p_Ln (kpScale 5 p_Ld)))) := rfl
    change thmB_uzt_gt_reg1_poly.eval x0 x1 A_v B_v = _
    rw [hpoly]
    rw [eval_kpSub,
      eval_kpMul (p := p_Sn) (q := kpMul p_Ld (kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld))),
      eval_kpMul (p := p_Ld) (q := kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld)),
      eval_kpAdd (p := kpScale 4 p_Ln) (q := kpScale 2 p_Ld),
      eval_kpScale (p := p_Ln), eval_kpScale (p := p_Ld),
      eval_kpMul (p := p_Sd) (q := kpMul (kpSub p_Ln p_Ld) (kpAdd p_Ln (kpScale 5 p_Ld))),
      eval_kpMul (p := kpSub p_Ln p_Ld) (q := kpAdd p_Ln (kpScale 5 p_Ld)),
      eval_kpSub (p := p_Ln) (q := p_Ld),
      eval_kpAdd (p := p_Ln) (q := kpScale 5 p_Ld),
      eval_kpScale (p := p_Ld),
      h12, h13, h14, h15]
    push_cast; rfl
  have h_log_f1 : (r - 1 : ℕ) * Real.log (1 / ((w1 + 1) / u1)) ≥ Sn_v / Sd_v := by
    have hz0 : 0 ≤ 1 / ((w1 + 1) / u1) - 1 := sub_nonneg.mpr ((one_le_div hf1_pos).mpr hf1_lt1.le)
    have hlog := log_one_add_ge hz0
    have h1 : 1 + (1 / ((w1 + 1) / u1) - 1) = 1 / ((w1 + 1) / u1) := by ring
    rw [h1] at hlog
    have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ))
    have h_u1_def : rR0 + (t + 1) / z = u1 := hu1_eq.symm
    rw [hrm1_cast, hrm1_eq, h_u1_def] at hmul ⊢
    refine le_trans (le_of_eq ?_) hmul
    dsimp [Sn_v, Sd_v, num_diff_u_v]
    rw [homz_eq, hun_eq, hud_eq, hzn_eq, hw1_eq]
    have hz_ne : z ≠ 0 := hz_pos.ne'
    have h_diff_id : (tn_v + td_v) * (zd_v * Dw_v) - td_v * (zd_v * z) * (3 * rR0 + 8) =
        100 * zd_v * z * (u1 * Dw_v - (Nw_v + Dw_v)) := by
      have h_u1 : u1 = rR0 + (t + 1) / z := hu1_eq
      have htz : z * ((t + 1) / z) = t + 1 := mul_div_cancel₀ _ hz_ne
      rw [h_u1]
      dsimp [tn_v, td_v, Nw_v, Dw_v]
      calc (100 * t + 100) * (zd_v * (rR0 + 4)) - 100 * (zd_v * z) * (3 * rR0 + 8)
          = 100 * zd_v * ((t + 1) * (rR0 + 4) - z * (3 * rR0 + 8)) := by ring
        _ = 100 * zd_v * (z * ((t + 1) / z) * (rR0 + 4) - z * (3 * rR0 + 8)) := by rw [htz]
        _ = 100 * zd_v * z * ((rR0 + (t + 1) / z) * (rR0 + 4) - (rR0 * rR0 + 6 * rR0 + 4 + (rR0 + 4))) := by ring
    rw [h_diff_id]
    dsimp [td_v]
    set denF := u1 * Dw_v + (Nw_v + Dw_v)
    have hdenF_ne : denF ≠ 0 := by dsimp [denF]; positivity
    have hsd_rw : Dw_v * (100 * zd_v * z * u1) + (Nw_v + Dw_v) * (100 * zd_v * z) = 100 * zd_v * z * denF := by
      dsimp [denF]; ring
    have hrhs_den : u1 * Dw_v + (Nw_v + Dw_v) = denF := rfl
    have hzd_ne := hzd_pos.ne'; have hu1_ne := hu1_pos.ne'
    have hDw_ne : Dw_v ≠ 0 := by positivity
    have hND_ne : Nw_v + Dw_v ≠ 0 := by positivity
    rw [hsd_rw]
    have h1 : (2 : ℝ) + (1 / ((Nw_v / Dw_v + 1) / u1) - 1) = denF / (Nw_v + Dw_v) := by
      dsimp [denF]; field_simp [hDw_ne, hND_ne, hu1_ne]; ring
    rw [h1]
    generalize denF = aDF at hdenF_ne ⊢
    field_simp [hzd_ne, hz_ne, hu1_ne, hDw_ne, hND_ne, hdenF_ne]
    ring
  have h_log_lf : Real.log lf ≤ (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by
    have h1 := thmB_log1p_ub hlf_gt1.le
    have hlf_eq' : lf = Ln_v / Ld_v := hlf_eq
    have h2 : (lf - 1) * (lf + 5) / (4 * lf + 2) =
        (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by
      rw [hlf_eq']; field_simp [hLd_pos.ne']
    linarith
  have h_cmp : (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) ≤ Sn_v / Sd_v := by
    rw [hev_rw] at hev; rw [← sub_nonneg]
    have hden_pos : 0 < Sd_v * (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by positivity
    have heq : Sn_v / Sd_v - (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) =
        (Sn_v * (Ld_v * (4 * Ln_v + 2 * Ld_v)) - Sd_v * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v))) /
          (Sd_v * (Ld_v * (4 * Ln_v + 2 * Ld_v))) := by
      field_simp [hSd_pos.ne', hLd_pos.ne', (by positivity : 4 * Ln_v + 2 * Ld_v ≠ 0)]
    rw [heq]; exact div_nonneg hev hden_pos.le
  have h_log_prod : Real.log (((w1 + 1) / u1) ^ (r - 1) * lf) ≤ 0 := by
    rw [Real.log_mul (pow_pos hf1_pos _).ne' (by linarith), Real.log_pow]
    have hinv : Real.log (1 / ((w1 + 1) / u1)) = -Real.log ((w1 + 1) / u1) := by
      rw [Real.log_div one_ne_zero hf1_pos.ne', Real.log_one, zero_sub]
    rw [hinv] at h_log_f1
    linarith
  have h_pow_lf : ((w1 + 1) / u1) ^ (r - 1) * lf ≤ 1 := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos hf1_pos _) (by linarith)) one_pos, Real.log_one]
    exact h_log_prod
  exact le_trans (mul_le_mul_of_nonneg_right hprod_le (by linarith)) (le_trans h_pow_lf h1B)

end TheoremBPolyDefsUztMore

section TheoremBPolyDefsUztReg2Proofs

lemma thmB_eval_uzt_gt_reg2 {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t B : ℝ}
    (ht1 : 1 ≤ t) (ht164 : t ≤ 164 / 100) (ht_lo : (r : ℝ) / (m : ℝ) < t) (hB_lb : (164 : ℝ) / 100 / t ≤ B)
    (hcert : thmB_uzt_gt_reg2_poly.checkKron = true)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
      let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
      (m : ℝ) < rR0 + 2 * (rR0 + 2) / (rR0 + 4)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + 2 * (rR0 + 2) / (rR0 + 4)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  obtain ⟨hp_pos, hp_lt1, hz_pos, hz_ub, hu1_eq, hrm1_eq, htz_gt3⟩ :=
    thmB_uzt_identities hr10 hm hmr ht_lo ht1
  set z := 1 - p
  have ht_pos : 0 < t := by linarith
  have hR0_nn : 0 ≤ rR0 - 1 := sub_nonneg.mpr hrR0_gt1.le
  set T0 := 164 / 100 - t
  set T1 := t - 1
  have hT0_nn : 0 ≤ T0 := sub_nonneg.mpr ht164
  have hT1_nn : 0 ≤ T1 := sub_nonneg.mpr ht1
  set A_v := (10 * t - 9) / (10 * t * z) - 1
  have hA_nn : 0 ≤ A_v := by
    dsimp [A_v]
    rw [sub_nonneg, one_le_div (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hz_ub (by positivity : 0 ≤ 10 * t)
    have h2 : 10 * t * ((10 * t - 9) / (10 * t)) = 10 * t - 9 := by field_simp
    linarith
  have hev := PolyExpr.eval_nonneg_of_checkKron hR0_nn hT0_nn hT1_nn hA_nn _ hcert
  set u1 := ((m : ℝ) + 1) * t
  have hu1_pos : 0 < u1 := by dsimp [u1]; positivity
  have hw1_pos : 0 < w1 := by dsimp [w1]; positivity
  have hlf_pos : 0 < lf := by dsimp [lf]; positivity
  have hf1_pos : 0 < (w1 + 1) / u1 := by positivity
  have hprod_le : ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
      ((w1 + 1) / u1) ^ (r - 1) := by
    have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
        ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
      intro n f g hf0 hfg
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
          (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hpow : ((w1 + 1) / u1) ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), ((w1 + 1) / u1) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; positivity
    · intro j _
      dsimp [u1]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (w1 + 1) * (t * ((m : ℝ) + 1 + (j : ℝ))) -
          (w1 + 1 + (j : ℝ)) * (t * ((m : ℝ) + 1)) = t * (w1 - (m : ℝ)) * (j : ℝ) := by ring
      have hrhs : 0 ≤ t * (w1 - (m : ℝ)) * (j : ℝ) := by
        have : 0 ≤ w1 - (m : ℝ) := sub_nonneg.mpr hwm.le; positivity
      linarith
  set tn_v : ℝ := 100 * T0 + 164 * T1
  set td_v : ℝ := 100 * (T0 + T1)
  have htd_eq : td_v = 64 := by dsimp [td_v, T0, T1]; ring
  have htn_eq : tn_v = 64 * t := by dsimp [tn_v, T0, T1]; ring
  set zn_v := 10 * tn_v - 9 * td_v
  set zd_v := 10 * tn_v * (1 + A_v)
  set omz_v := 10 * tn_v * A_v + 9 * td_v
  set un_v := rR0 * (td_v * zn_v) + (tn_v + td_v) * zd_v
  set ud_v := td_v * zn_v
  set Nw_v := rR0 * rR0 + 6 * rR0 + 4
  set Dw_v := rR0 + 4
  have hzn_eq : zn_v = 64 * (10 * t - 9) := by dsimp [zn_v]; rw [htn_eq, htd_eq]; ring
  have hzn_pos : 0 < zn_v := by rw [hzn_eq]; linarith
  have hzd_eq : zd_v = zn_v / z := by
    dsimp [zd_v, A_v]; rw [htn_eq, hzn_eq]; field_simp [ht_pos.ne', hz_pos.ne']; ring
  have hzd_pos : 0 < zd_v := by rw [hzd_eq]; exact div_pos hzn_pos hz_pos
  have homz_eq : omz_v = zd_v * (1 - z) := by
    dsimp [omz_v]; rw [hzd_eq, hzn_eq]; dsimp [A_v]; rw [htn_eq, htd_eq]
    field_simp [ht_pos.ne', hz_pos.ne']; ring
  have hud_eq : ud_v = 64 * zn_v := by dsimp [ud_v]; rw [htd_eq]
  have hun_eq : un_v = 64 * zn_v * u1 := by
    dsimp [un_v]; rw [htd_eq, htn_eq, hzd_eq]
    have h_u1 : u1 = rR0 + (t + 1) / z := hu1_eq
    rw [h_u1]
    generalize rR0 = ar; generalize t = at_v; generalize zn_v = azn; generalize z = az at hz_pos ⊢
    have haz_ne : az ≠ 0 := hz_pos.ne'
    field_simp [haz_ne]
  have hw1_eq : w1 = Nw_v / Dw_v := by dsimp [w1, Nw_v, Dw_v]; field_simp [(by positivity : rR0 + 4 ≠ 0)]; ring
  set fn_v := (Nw_v + Dw_v) * ud_v
  set fd_v := Dw_v * un_v
  have hfd_pos : 0 < fd_v := by dsimp [fd_v]; rw [hun_eq]; positivity
  have hf1_eq : (w1 + 1) / u1 = fn_v / fd_v := by
    dsimp [fn_v, fd_v]; rw [hud_eq, hun_eq, hw1_eq]
    field_simp [hu1_pos.ne', hzn_pos.ne', (by positivity : Dw_v ≠ 0)]
  set diff_u_v := (tn_v + td_v) * (zd_v * Dw_v) - (td_v * zn_v) * (3 * rR0 + 8)
  have hdiff_u_eq : diff_u_v = fd_v - fn_v := by
    dsimp [diff_u_v, fd_v, fn_v, un_v, ud_v, Nw_v, Dw_v]; ring
  set lhs_v := fn_v * (zd_v * ud_v) + omz_v * (un_v * diff_u_v)
  set Ln_v := Nw_v * zd_v
  set Ld_v := rR0 * (Dw_v * zn_v)
  have hLd_pos : 0 < Ld_v := by dsimp [Ld_v, Dw_v]; positivity
  have hlf_eq : lf = Ln_v / Ld_v := by
    dsimp [lf, Ln_v, Ld_v]; rw [hw1_eq, hzd_eq]; change Nw_v / Dw_v / rR0 / z = _
    field_simp [(by positivity : rR0 ≠ 0), hz_pos.ne', hzn_pos.ne', (by positivity : Dw_v ≠ 0)]
  have hev_rw : thmB_uzt_gt_reg2_poly.eval (rR0 - 1) T0 T1 A_v =
      164 * (td_v * lhs_v * Ld_v) - 100 * (tn_v * (fn_v * (zd_v * ud_v)) * Ln_v) := by
    set x0 := rR0 - 1
    set p_rR0 := kpAdd (kpConst 1) kpV0
    set p_tn := kpAdd (kpScale 100 kpV1) (kpScale 164 kpV2)
    set p_td := kpScale 100 (kpAdd kpV1 kpV2)
    set p_zn := kpSub (kpScale 10 p_tn) (kpScale 9 p_td)
    set p_zd := kpMul (kpScale 10 p_tn) (kpAdd (kpConst 1) kpV3)
    set p_omz := kpAdd (kpMul (kpScale 10 p_tn) kpV3) (kpScale 9 p_td)
    set p_un := kpAdd (kpMul p_rR0 (kpMul p_td p_zn)) (kpMul (kpAdd p_tn p_td) p_zd)
    set p_ud := kpMul p_td p_zn
    set p_Nw := kpAdd (kpMul p_rR0 p_rR0) (kpAdd (kpScale 6 p_rR0) (kpConst 4))
    set p_Dw := kpAdd p_rR0 (kpConst 4)
    set p_fn := kpMul (kpAdd p_Nw p_Dw) p_ud
    set p_du := kpSub (kpMul (kpAdd p_tn p_td) (kpMul p_zd p_Dw)) (kpMul (kpMul p_td p_zn) (kpAdd (kpScale 3 p_rR0) (kpConst 8)))
    set p_lhs := kpAdd (kpMul p_fn (kpMul p_zd p_ud)) (kpMul p_omz (kpMul p_un p_du))
    set p_Ln := kpMul p_Nw p_zd
    set p_Ld := kpMul p_rR0 (kpMul p_Dw p_zn)
    have h1 : p_rR0.eval x0 T0 T1 A_v = rR0 := by simp [p_rR0, x0]
    have h2 : p_tn.eval x0 T0 T1 A_v = tn_v := by simp [p_tn]; rfl
    have h3 : p_td.eval x0 T0 T1 A_v = td_v := by simp [p_td]; rfl
    have h4 : p_zn.eval x0 T0 T1 A_v = zn_v := by simp [p_zn, h2, h3]; rfl
    have h5 : p_zd.eval x0 T0 T1 A_v = zd_v := by simp [p_zd, h2]; rfl
    have h6 : p_omz.eval x0 T0 T1 A_v = omz_v := by simp [p_omz, h2, h3]; rfl
    have h7 : p_un.eval x0 T0 T1 A_v = un_v := by simp [p_un, h1, h2, h3, h4, h5]; rfl
    have h8 : p_ud.eval x0 T0 T1 A_v = ud_v := by simp [p_ud, h3, h4]; rfl
    have h9 : p_Nw.eval x0 T0 T1 A_v = Nw_v := by
      change (kpAdd (kpMul p_rR0 p_rR0) (kpAdd (kpScale 6 p_rR0) (kpConst 4))).eval x0 T0 T1 A_v = Nw_v
      rw [eval_kpAdd, eval_kpAdd, eval_kpMul (p := p_rR0) (q := p_rR0), eval_kpScale (p := p_rR0), eval_kpConst, h1]
      push_cast; dsimp [Nw_v]; ring
    have h10 : p_Dw.eval x0 T0 T1 A_v = Dw_v := by
      dsimp only [p_Dw]; rw [eval_kpAdd, eval_kpConst, h1]; push_cast; rfl
    have h11 : p_fn.eval x0 T0 T1 A_v = fn_v := by
      dsimp only [p_fn]; rw [eval_kpMul (p := kpAdd p_Nw p_Dw) (q := p_ud), eval_kpAdd (p := p_Nw) (q := p_Dw), h9, h10, h8]
    have h12 : p_du.eval x0 T0 T1 A_v = diff_u_v := by
      change (kpSub (kpMul (kpAdd p_tn p_td) (kpMul p_zd p_Dw))
        (kpMul (kpMul p_td p_zn) (kpAdd (kpScale 3 p_rR0) (kpConst 8)))).eval x0 T0 T1 A_v = diff_u_v
      rw [eval_kpSub,
        eval_kpMul (p := kpAdd p_tn p_td) (q := kpMul p_zd p_Dw),
        eval_kpAdd (p := p_tn) (q := p_td),
        eval_kpMul (p := p_zd) (q := p_Dw),
        eval_kpMul (p := kpMul p_td p_zn) (q := kpAdd (kpScale 3 p_rR0) (kpConst 8)),
        eval_kpMul (p := p_td) (q := p_zn),
        eval_kpAdd (p := kpScale 3 p_rR0) (q := kpConst 8),
        eval_kpScale (p := p_rR0), eval_kpConst,
        h1, h2, h3, h4, h5, h10]
      push_cast; rfl
    have h13 : p_lhs.eval x0 T0 T1 A_v = lhs_v := by
      dsimp only [p_lhs]
      rw [eval_kpAdd,
        eval_kpMul (p := p_fn) (q := kpMul p_zd p_ud), eval_kpMul (p := p_zd) (q := p_ud),
        eval_kpMul (p := p_omz) (q := kpMul p_un p_du), eval_kpMul (p := p_un) (q := p_du),
        h11, h5, h8, h6, h7, h12]
    have h14 : p_Ln.eval x0 T0 T1 A_v = Ln_v := by
      dsimp only [p_Ln]; rw [eval_kpMul (p := p_Nw) (q := p_zd), h9, h5]
    have h15 : p_Ld.eval x0 T0 T1 A_v = Ld_v := by
      dsimp only [p_Ld]; rw [eval_kpMul (p := p_rR0) (q := kpMul p_Dw p_zn), eval_kpMul (p := p_Dw) (q := p_zn), h1, h10, h4]
    have hpoly : thmB_uzt_gt_reg2_poly =
        kpSub (kpScale 164 (kpMul (kpMul p_td p_lhs) p_Ld))
          (kpScale 100 (kpMul (kpMul p_tn (kpMul p_fn (kpMul p_zd p_ud))) p_Ln)) := rfl
    change thmB_uzt_gt_reg2_poly.eval x0 T0 T1 A_v = _
    rw [hpoly]
    rw [eval_kpSub, eval_kpScale (c := 164),
      eval_kpMul (p := kpMul p_td p_lhs) (q := p_Ld), eval_kpMul (p := p_td) (q := p_lhs),
      eval_kpScale (c := 100) (p := kpMul (kpMul p_tn (kpMul p_fn (kpMul p_zd p_ud))) p_Ln),
      eval_kpMul (p := kpMul p_tn (kpMul p_fn (kpMul p_zd p_ud))) (q := p_Ln),
      eval_kpMul (p := p_tn) (q := kpMul p_fn (kpMul p_zd p_ud)),
      eval_kpMul (p := p_fn) (q := kpMul p_zd p_ud), eval_kpMul (p := p_zd) (q := p_ud),
      h3, h13, h15, h2, h11, h5, h8, h14]
    push_cast; rfl
  have h_ineq : lf * ((w1 + 1) / u1) ≤
      (164 : ℝ) / 100 / t * (((w1 + 1) / u1) + ((r : ℝ) - 1) * (1 - ((w1 + 1) / u1))) := by
    rw [hev_rw] at hev
    rw [hlf_eq, hf1_eq, ← sub_nonneg]
    have hrm1_f : (r : ℝ) - 1 = omz_v * un_v / (zd_v * ud_v) := by
      rw [hrm1_eq, homz_eq, hun_eq, hud_eq, ← hu1_eq, hzd_eq]
      field_simp [hz_pos.ne', hzn_pos.ne']
    rw [hrm1_f]
    have h_eq : (164 : ℝ) / 100 / t * (fn_v / fd_v + omz_v * un_v / (zd_v * ud_v) * (1 - fn_v / fd_v)) -
          (Ln_v / Ld_v) * (fn_v / fd_v) =
        (164 * (td_v * lhs_v * Ld_v) - 100 * (tn_v * (fn_v * (zd_v * ud_v)) * Ln_v)) /
          (100 * tn_v * fd_v * (zd_v * ud_v) * Ld_v) := by
      have hud_pos : 0 < ud_v := by rw [hud_eq]; positivity
      dsimp [lhs_v]; rw [hdiff_u_eq, htn_eq, htd_eq]
      field_simp [ht_pos.ne', hfd_pos.ne', hzd_pos.ne', hud_pos.ne', hLd_pos.ne']
    rw [h_eq]
    have hud_pos : 0 < ud_v := by rw [hud_eq]; positivity
    have hden_pos : 0 < 100 * tn_v * fd_v * (zd_v * ud_v) * Ld_v := by rw [htn_eq]; positivity
    exact div_nonneg hev hden_pos.le
  have hbern := thmB_of_bern1 (by omega) hf1_pos hlf_pos ht_pos h_ineq
  exact le_trans (mul_le_mul_of_nonneg_right hprod_le hlf_pos.le) (le_trans hbern hB_lb)

lemma thmB_eval_uzt_le_reg2 {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t B : ℝ}
    (ht1 : 1 ≤ t) (ht164 : t ≤ 164 / 100) (ht_lo : (r : ℝ) / (m : ℝ) < t) (hB_lb : (164 : ℝ) / 100 / t ≤ B)
    (hcert : thmB_uzt_le_reg2_poly.checkKron = true)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
      let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
      rR0 + 2 * (rR0 + 2) / (rR0 + 4) ≤ (m : ℝ)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + 2 * (rR0 + 2) / (rR0 + 4)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  obtain ⟨hp_pos, hp_lt1, hz_pos, hz_ub, hu1_eq, hrm1_eq, _⟩ :=
    thmB_uzt_identities hr10 hm hmr ht_lo ht1
  set z := 1 - p
  have ht_pos : 0 < t := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB_lb
  have hR0_nn : 0 ≤ rR0 - 1 := sub_nonneg.mpr hrR0_gt1.le
  set T0 := 164 / 100 - t; set T1 := t - 1
  have hT0_nn : 0 ≤ T0 := sub_nonneg.mpr ht164
  have hT1_nn : 0 ≤ T1 := sub_nonneg.mpr ht1
  set A_v := (10 * t - 9) / (10 * t * z) - 1
  have hA_nn : 0 ≤ A_v := by
    dsimp [A_v]; rw [sub_nonneg, one_le_div (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hz_ub (by positivity : 0 ≤ 10 * t)
    have h2 : 10 * t * ((10 * t - 9) / (10 * t)) = 10 * t - 9 := by field_simp
    linarith
  have hev := PolyExpr.eval_nonneg_of_checkKron hR0_nn hT0_nn hT1_nn hA_nn _ hcert
  set u1 := ((m : ℝ) + 1) * t
  have hu1_pos : 0 < u1 := by dsimp [u1]; positivity
  have hw1_pos : 0 < w1 := by dsimp [w1]; positivity
  have hw1_gt : rR0 < w1 := by dsimp [w1]; exact lt_add_of_pos_right _ (by positivity)
  have hlf_gt1 : 1 < lf := by
    dsimp [lf]
    have h1 : 1 < w1 / rR0 := (one_lt_div (by positivity : 0 < rR0)).mpr hw1_gt
    have h2 : z ≤ 1 := by dsimp [z]; linarith
    rw [lt_div_iff₀ hz_pos]; linarith
  have hlf_pos : 0 < lf := by linarith [hlf_gt1]
  have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  set f_last := (w1 + (r : ℝ) - 1) / (t * ((m : ℝ) + (r : ℝ) - 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfl_pos : 0 < f_last := by dsimp [f_last]; exact div_pos (by linarith) (mul_pos ht_pos (by linarith))
  have hfl_le1 : f_last ≤ 1 := by
    dsimp [f_last]; rw [div_le_one (mul_pos ht_pos (by linarith))]
    have h1 : w1 + (r : ℝ) - 1 ≤ (m : ℝ) + (r : ℝ) - 1 := by linarith [hwm]
    have h2 : (m : ℝ) + (r : ℝ) - 1 ≤ t * ((m : ℝ) + (r : ℝ) - 1) :=
      le_mul_of_one_le_left (by linarith) ht1
    linarith
  have hprod_le : ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
      f_last ^ (r - 1) := by
    have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
        ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
      intro n f g hf0 hfg
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
          (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hpow : f_last ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), f_last := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; positivity
    · intro j hj_lt
      have hj_le : (j : ℝ) ≤ (r : ℝ) - 2 := by
        have : (j : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ r)
        linarith
      dsimp [f_last]; rw [div_le_div_iff₀ (mul_pos ht_pos (by linarith)) (mul_pos ht_pos (by linarith))]
      have hdiff : (w1 + (r : ℝ) - 1) * (t * ((m : ℝ) + 1 + (j : ℝ))) -
          (w1 + 1 + (j : ℝ)) * (t * ((m : ℝ) + (r : ℝ) - 1)) =
          t * ((m : ℝ) - w1) * ((r : ℝ) - 2 - (j : ℝ)) := by ring
      have hrhs : 0 ≤ t * ((m : ℝ) - w1) * ((r : ℝ) - 2 - (j : ℝ)) := by
        have : 0 ≤ (m : ℝ) - w1 := sub_nonneg.mpr hwm
        have : 0 ≤ (r : ℝ) - 2 - (j : ℝ) := by linarith
        positivity
      linarith
  set tn_v : ℝ := 100 * T0 + 164 * T1; set td_v : ℝ := 100 * (T0 + T1)
  have htd_eq : td_v = 64 := by dsimp [td_v, T0, T1]; ring
  have htn_eq : tn_v = 64 * t := by dsimp [tn_v, T0, T1]; ring
  set zn_v := 10 * tn_v - 9 * td_v; set zd_v := 10 * tn_v * (1 + A_v)
  set omz_v := 10 * tn_v * A_v + 9 * td_v
  set un_v := rR0 * (td_v * zn_v) + (tn_v + td_v) * zd_v; set ud_v := td_v * zn_v
  set Nw_v := rR0 * rR0 + 6 * rR0 + 4; set Dw_v := rR0 + 4
  have hzn_eq : zn_v = 64 * (10 * t - 9) := by dsimp [zn_v]; rw [htn_eq, htd_eq]; ring
  have hzn_pos : 0 < zn_v := by rw [hzn_eq]; linarith
  have hzd_eq : zd_v = zn_v / z := by
    dsimp [zd_v, A_v]; rw [htn_eq, hzn_eq]; field_simp [ht_pos.ne', hz_pos.ne']; ring
  have hzd_pos : 0 < zd_v := by rw [hzd_eq]; exact div_pos hzn_pos hz_pos
  have homz_eq : omz_v = zd_v * (1 - z) := by
    dsimp [omz_v]; rw [hzd_eq, hzn_eq]; dsimp [A_v]; rw [htn_eq, htd_eq]
    field_simp [ht_pos.ne', hz_pos.ne']; ring
  have hud_eq : ud_v = 64 * zn_v := by dsimp [ud_v]; rw [htd_eq]
  have hun_eq : un_v = 64 * zn_v * u1 := by
    dsimp [un_v]; rw [htd_eq, htn_eq, hzd_eq]
    have h_u1 : u1 = rR0 + (t + 1) / z := hu1_eq
    rw [h_u1]
    generalize rR0 = ar; generalize t = at_v; generalize zn_v = azn; generalize z = az at hz_pos ⊢
    have haz_ne : az ≠ 0 := hz_pos.ne'
    field_simp [haz_ne]
  have hw1_eq : w1 = Nw_v / Dw_v := by dsimp [w1, Nw_v, Dw_v]; field_simp [(by positivity : rR0 + 4 ≠ 0)]; ring
  set fn_v := td_v * (Nw_v * (zd_v * ud_v) + Dw_v * (omz_v * un_v))
  set fd_v := Dw_v * ((td_v * (un_v * zd_v) + tn_v * (omz_v * un_v)) - tn_v * (zd_v * ud_v))
  have hud_pos : 0 < ud_v := by rw [hud_eq]; positivity
  have hun_pos : 0 < un_v := by rw [hun_eq]; positivity
  have hfn_eq : fn_v = 64 * 64 * zd_v * zn_v * Dw_v * (w1 + (r : ℝ) - 1) := by
    dsimp [fn_v]; rw [htd_eq, hud_eq, hun_eq, homz_eq, hw1_eq]
    have hrm1_f : (r : ℝ) - 1 = (1 - z) * u1 := by rw [hrm1_eq, hu1_eq]
    rw [add_sub_assoc, hrm1_f]; field_simp [(by positivity : Dw_v ≠ 0)]
  have hfd_eq : fd_v = 64 * 64 * zd_v * zn_v * Dw_v * (t * ((m : ℝ) + (r : ℝ) - 1)) := by
    dsimp [fd_v]; rw [htd_eq, htn_eq, hud_eq, hun_eq, homz_eq]
    have hrm1_f : (r : ℝ) - 1 = (1 - z) * u1 := by rw [hrm1_eq, hu1_eq]
    have hmt_f : t * (m : ℝ) = u1 - t := by dsimp [u1]; ring
    rw [show t * ((m : ℝ) + (r : ℝ) - 1) = t * (m : ℝ) + t * ((r : ℝ) - 1) by ring, hmt_f, hrm1_f]
    ring
  have hfn_pos : 0 < fn_v := by rw [hfn_eq]; exact mul_pos (by positivity) (by linarith)
  have hfd_pos : 0 < fd_v := by rw [hfd_eq]; exact mul_pos (by positivity) (mul_pos ht_pos (by linarith))
  have hfl_eq : f_last = fn_v / fd_v := by
    rw [hfn_eq, hfd_eq]; dsimp [f_last]
    have hc_ne : 64 * 64 * zd_v * zn_v * Dw_v ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hc_ne]
  set rn_v := 16 * T0; set rd_v := 33 * T0 + 41 * T1
  have hrd_pos : 0 < rd_v := by dsimp [rd_v, T0, T1]; linarith
  have hlog_B_lb : rn_v / rd_v ≤ Real.log B := by
    have h1 : Real.log ((164 / 100) / t) ≤ Real.log B :=
      Real.log_le_log (by positivity) hB_lb
    have hz0 : 0 ≤ (164 / 100) / t - 1 := by
      rw [sub_nonneg, one_le_div ht_pos]; exact ht164
    have h2 := log_one_add_ge hz0
    rw [show 1 + ((164 / 100) / t - 1) = (164 / 100) / t by ring] at h2
    have h3 : 2 * ((164 / 100) / t - 1) / (2 + ((164 / 100) / t - 1)) = rn_v / rd_v := by
      dsimp [rn_v, rd_v, T0, T1]
      have hrd_simp : 33 * (164 / 100 - t) + 41 * (t - 1) = (800 * t + 1312) / 100 := by ring
      have h_eq1 : 2 + ((164 / 100) / t - 1) = (t + 164 / 100) / t := by field_simp [ht_pos.ne']; ring
      have hne3 : t + 164 / 100 ≠ 0 := by linarith
      have hne4 : 800 * t + 1312 ≠ 0 := by positivity
      rw [h_eq1, hrd_simp]
      field_simp [ht_pos.ne', hne3, hne4]; ring
    linarith
  set Sn_v := 2 * (omz_v * un_v * (fd_v - fn_v))
  set Sd_v := zd_v * ud_v * (fd_v + fn_v)
  have hSd_pos : 0 < Sd_v :=
    mul_pos (mul_pos hzd_pos hud_pos) (add_pos hfd_pos hfn_pos)
  have h_log_fl : (r - 1 : ℕ) * Real.log (1 / f_last) ≥ Sn_v / Sd_v := by
    have hz0 : 0 ≤ 1 / f_last - 1 := sub_nonneg.mpr ((one_le_div hfl_pos).mpr hfl_le1)
    have hlog := log_one_add_ge hz0
    rw [show 1 + (1 / f_last - 1) = 1 / f_last by ring] at hlog
    have hrm1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ))
    have h_u1_def : rR0 + (t + 1) / z = u1 := hu1_eq.symm
    rw [hrm1_cast, hrm1_eq, h_u1_def] at hmul ⊢
    refine le_trans (le_of_eq ?_) hmul
    rw [hfl_eq]; dsimp [Sn_v, Sd_v]; rw [homz_eq, hun_eq, hud_eq]
    have hzd_ne := hzd_pos.ne'; have hzn_ne := hzn_pos.ne'
    have hfn_ne := hfn_pos.ne'; have hfd_ne := hfd_pos.ne'; have hu1_ne := hu1_pos.ne'
    generalize fn_v = afn at hfn_ne ⊢; generalize fd_v = afd at hfd_ne ⊢
    generalize u1 = au1 at hu1_ne ⊢
    field_simp [hzd_ne, hzn_ne, hfn_ne, hfd_ne, hu1_ne]; ring
  set Ln_v := Nw_v * zd_v; set Ld_v := rR0 * (Dw_v * zn_v)
  have hLd_pos : 0 < Ld_v := by dsimp [Ld_v, Dw_v]; positivity
  have hlf_eq : lf = Ln_v / Ld_v := by
    dsimp [lf, Ln_v, Ld_v]; rw [hw1_eq, hzd_eq]; change Nw_v / Dw_v / rR0 / z = _
    field_simp [(by positivity : rR0 ≠ 0), hz_pos.ne', hzn_pos.ne', (by positivity : Dw_v ≠ 0)]
  have hev_rw : thmB_uzt_le_reg2_poly.eval (rR0 - 1) T0 T1 A_v =
      (rn_v * Sd_v + rd_v * Sn_v) * (Ld_v * (4 * Ln_v + 2 * Ld_v)) -
        (rd_v * Sd_v) * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v)) := by
    set x0 := rR0 - 1
    set p_rR0 := kpAdd (kpConst 1) kpV0
    set p_tn := kpAdd (kpScale 100 kpV1) (kpScale 164 kpV2)
    set p_td := kpScale 100 (kpAdd kpV1 kpV2)
    set p_zn := kpSub (kpScale 10 p_tn) (kpScale 9 p_td)
    set p_zd := kpMul (kpScale 10 p_tn) (kpAdd (kpConst 1) kpV3)
    set p_omz := kpAdd (kpMul (kpScale 10 p_tn) kpV3) (kpScale 9 p_td)
    set p_un := kpAdd (kpMul p_rR0 (kpMul p_td p_zn)) (kpMul (kpAdd p_tn p_td) p_zd)
    set p_ud := kpMul p_td p_zn
    set p_Nw := kpAdd (kpMul p_rR0 p_rR0) (kpAdd (kpScale 6 p_rR0) (kpConst 4))
    set p_Dw := kpAdd p_rR0 (kpConst 4)
    set p_fn := kpMul p_td (kpAdd (kpMul p_Nw (kpMul p_zd p_ud)) (kpMul p_Dw (kpMul p_omz p_un)))
    set p_fd := kpMul p_Dw (kpSub (kpAdd (kpMul p_td (kpMul p_un p_zd)) (kpMul p_tn (kpMul p_omz p_un))) (kpMul p_tn (kpMul p_zd p_ud)))
    set p_rn := kpScale 16 kpV1
    set p_rd := kpAdd (kpScale 33 kpV1) (kpScale 41 kpV2)
    set p_Sn := kpScale 2 (kpMul (kpMul p_omz p_un) (kpSub p_fd p_fn))
    set p_Sd := kpMul (kpMul p_zd p_ud) (kpAdd p_fd p_fn)
    set p_dn := kpAdd (kpMul p_rn p_Sd) (kpMul p_rd p_Sn)
    set p_dd := kpMul p_rd p_Sd
    set p_Ln := kpMul p_Nw p_zd
    set p_Ld := kpMul p_rR0 (kpMul p_Dw p_zn)
    have h1 : p_rR0.eval x0 T0 T1 A_v = rR0 := by simp [p_rR0, x0]
    have h2 : p_tn.eval x0 T0 T1 A_v = tn_v := by simp [p_tn]; rfl
    have h3 : p_td.eval x0 T0 T1 A_v = td_v := by simp [p_td]; rfl
    have h4 : p_zn.eval x0 T0 T1 A_v = zn_v := by simp [p_zn, h2, h3]; rfl
    have h5 : p_zd.eval x0 T0 T1 A_v = zd_v := by simp [p_zd, h2]; rfl
    have h6 : p_omz.eval x0 T0 T1 A_v = omz_v := by simp [p_omz, h2, h3]; rfl
    have h7 : p_un.eval x0 T0 T1 A_v = un_v := by simp [p_un, h1, h2, h3, h4, h5]; rfl
    have h8 : p_ud.eval x0 T0 T1 A_v = ud_v := by simp [p_ud, h3, h4]; rfl
    have h9 : p_Nw.eval x0 T0 T1 A_v = Nw_v := by
      change (kpAdd (kpMul p_rR0 p_rR0) (kpAdd (kpScale 6 p_rR0) (kpConst 4))).eval x0 T0 T1 A_v = Nw_v
      rw [eval_kpAdd, eval_kpAdd, eval_kpMul (p := p_rR0) (q := p_rR0), eval_kpScale (p := p_rR0), eval_kpConst, h1]
      push_cast; dsimp [Nw_v]; ring
    have h10 : p_Dw.eval x0 T0 T1 A_v = Dw_v := by
      dsimp only [p_Dw]; rw [eval_kpAdd, eval_kpConst, h1]; push_cast; rfl
    have h11 : p_fn.eval x0 T0 T1 A_v = fn_v := by
      change (kpMul p_td (kpAdd (kpMul p_Nw (kpMul p_zd p_ud)) (kpMul p_Dw (kpMul p_omz p_un)))).eval x0 T0 T1 A_v = fn_v
      rw [eval_kpMul (p := p_td) (q := kpAdd (kpMul p_Nw (kpMul p_zd p_ud)) (kpMul p_Dw (kpMul p_omz p_un))),
        eval_kpAdd,
        eval_kpMul (p := p_Nw) (q := kpMul p_zd p_ud), eval_kpMul (p := p_zd) (q := p_ud),
        eval_kpMul (p := p_Dw) (q := kpMul p_omz p_un), eval_kpMul (p := p_omz) (q := p_un),
        h3, h9, h5, h8, h10, h6, h7]
    have h12 : p_fd.eval x0 T0 T1 A_v = fd_v := by
      change (kpMul p_Dw (kpSub (kpAdd (kpMul p_td (kpMul p_un p_zd)) (kpMul p_tn (kpMul p_omz p_un)))
        (kpMul p_tn (kpMul p_zd p_ud)))).eval x0 T0 T1 A_v = fd_v
      rw [eval_kpMul (p := p_Dw) (q := kpSub (kpAdd (kpMul p_td (kpMul p_un p_zd)) (kpMul p_tn (kpMul p_omz p_un))) (kpMul p_tn (kpMul p_zd p_ud))),
        eval_kpSub (p := kpAdd (kpMul p_td (kpMul p_un p_zd)) (kpMul p_tn (kpMul p_omz p_un))) (q := kpMul p_tn (kpMul p_zd p_ud)),
        eval_kpAdd (p := kpMul p_td (kpMul p_un p_zd)) (q := kpMul p_tn (kpMul p_omz p_un)),
        eval_kpMul (p := p_td) (q := kpMul p_un p_zd), eval_kpMul (p := p_un) (q := p_zd),
        eval_kpMul (p := p_tn) (q := kpMul p_omz p_un), eval_kpMul (p := p_omz) (q := p_un),
        eval_kpMul (p := p_tn) (q := kpMul p_zd p_ud), eval_kpMul (p := p_zd) (q := p_ud),
        h10, h3, h7, h5, h2, h6, h8]
    have h13 : p_rn.eval x0 T0 T1 A_v = rn_v := by
      dsimp only [p_rn]; rw [eval_kpScale, eval_kpV1]; push_cast; rfl
    have h14 : p_rd.eval x0 T0 T1 A_v = rd_v := by
      dsimp only [p_rd]; rw [eval_kpAdd, eval_kpScale, eval_kpScale, eval_kpV1, eval_kpV2]; push_cast; rfl
    have h15 : p_Sn.eval x0 T0 T1 A_v = Sn_v := by
      dsimp only [p_Sn]; rw [eval_kpScale, eval_kpMul (p := kpMul p_omz p_un) (q := kpSub p_fd p_fn),
        eval_kpMul (p := p_omz) (q := p_un), eval_kpSub (p := p_fd) (q := p_fn), h6, h7, h12, h11]; push_cast; rfl
    have h16 : p_Sd.eval x0 T0 T1 A_v = Sd_v := by
      dsimp only [p_Sd]; rw [eval_kpMul (p := kpMul p_zd p_ud) (q := kpAdd p_fd p_fn),
        eval_kpMul (p := p_zd) (q := p_ud), eval_kpAdd (p := p_fd) (q := p_fn), h5, h8, h12, h11]
    have h17 : p_dn.eval x0 T0 T1 A_v = rn_v * Sd_v + rd_v * Sn_v := by
      dsimp only [p_dn]; rw [eval_kpAdd, eval_kpMul (p := p_rn) (q := p_Sd),
        eval_kpMul (p := p_rd) (q := p_Sn), h13, h16, h14, h15]
    have h18 : p_dd.eval x0 T0 T1 A_v = rd_v * Sd_v := by
      dsimp only [p_dd]; rw [eval_kpMul (p := p_rd) (q := p_Sd), h14, h16]
    have h19 : p_Ln.eval x0 T0 T1 A_v = Ln_v := by
      dsimp only [p_Ln]; rw [eval_kpMul (p := p_Nw) (q := p_zd), h9, h5]
    have h20 : p_Ld.eval x0 T0 T1 A_v = Ld_v := by
      dsimp only [p_Ld]; rw [eval_kpMul (p := p_rR0) (q := kpMul p_Dw p_zn), eval_kpMul (p := p_Dw) (q := p_zn), h1, h10, h4]
    have hpoly : thmB_uzt_le_reg2_poly =
        kpSub (kpMul p_dn (kpMul p_Ld (kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld))))
          (kpMul p_dd (kpMul (kpSub p_Ln p_Ld) (kpAdd p_Ln (kpScale 5 p_Ld)))) := rfl
    change thmB_uzt_le_reg2_poly.eval x0 T0 T1 A_v = _
    rw [hpoly]
    rw [eval_kpSub,
      eval_kpMul (p := p_dn) (q := kpMul p_Ld (kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld))),
      eval_kpMul (p := p_Ld) (q := kpAdd (kpScale 4 p_Ln) (kpScale 2 p_Ld)),
      eval_kpAdd (p := kpScale 4 p_Ln) (q := kpScale 2 p_Ld),
      eval_kpScale (p := p_Ln), eval_kpScale (p := p_Ld),
      eval_kpMul (p := p_dd) (q := kpMul (kpSub p_Ln p_Ld) (kpAdd p_Ln (kpScale 5 p_Ld))),
      eval_kpMul (p := kpSub p_Ln p_Ld) (q := kpAdd p_Ln (kpScale 5 p_Ld)),
      eval_kpSub (p := p_Ln) (q := p_Ld),
      eval_kpAdd (p := p_Ln) (q := kpScale 5 p_Ld),
      eval_kpScale (p := p_Ld),
      h17, h18, h19, h20]
    push_cast; rfl
  refine le_trans (mul_le_mul_of_nonneg_right hprod_le hlf_pos.le) ?_
  refine thmB_of_log_ineq (pow_pos hfl_pos _) (by linarith) hB_pos ?_
  have h_log_fl' : Real.log (f_last ^ (r - 1)) ≤ -(Sn_v / Sd_v) := by
    rw [Real.log_pow]
    have hinv : Real.log (1 / f_last) = -Real.log f_last := by simp
    rw [hinv] at h_log_fl; linarith
  have h_log_lf : Real.log lf ≤ (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by
    have h1 := thmB_log1p_ub hlf_gt1.le
    have hlf_eq' : lf = Ln_v / Ld_v := hlf_eq
    have h2 : (lf - 1) * (lf + 5) / (4 * lf + 2) =
        (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by
      rw [hlf_eq']; field_simp [hLd_pos.ne']
    linarith
  have h_cmp : (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) ≤
      rn_v / rd_v + Sn_v / Sd_v := by
    rw [hev_rw] at hev; rw [← sub_nonneg]
    have hLn_pos : 0 < Ln_v := by dsimp [Ln_v, Nw_v]; positivity
    have h42_pos : 0 < 4 * Ln_v + 2 * Ld_v := by linarith [hLn_pos, hLd_pos]
    have hden_pos : 0 < rd_v * Sd_v * (Ld_v * (4 * Ln_v + 2 * Ld_v)) :=
      mul_pos (mul_pos hrd_pos hSd_pos) (mul_pos hLd_pos h42_pos)
    set a42 := 4 * Ln_v + 2 * Ld_v
    have ha42_ne : a42 ≠ 0 := h42_pos.ne'
    have heq : (rn_v / rd_v + Sn_v / Sd_v) -
          (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * a42) =
        ((rn_v * Sd_v + rd_v * Sn_v) * (Ld_v * a42) -
          (rd_v * Sd_v) * ((Ln_v - Ld_v) * (Ln_v + 5 * Ld_v))) /
          (rd_v * Sd_v * (Ld_v * a42)) := by
      have hrd_ne := hrd_pos.ne'; have hSd_ne := hSd_pos.ne'; have hLd_ne := hLd_pos.ne'
      generalize rn_v = arn; generalize rd_v = ard at hrd_ne ⊢
      generalize Sn_v = aSn; generalize Sd_v = aSd at hSd_ne ⊢
      generalize Ln_v = aLn; generalize Ld_v = aLd at hLd_ne ⊢
      generalize a42 = a42v at ha42_ne ⊢
      field_simp [hrd_ne, hSd_ne, hLd_ne, ha42_ne]
    rw [heq]; exact div_nonneg hev hden_pos.le
  calc Real.log (f_last ^ (r - 1)) + Real.log lf
      ≤ -(Sn_v / Sd_v) + (Ln_v - Ld_v) * (Ln_v + 5 * Ld_v) / (Ld_v * (4 * Ln_v + 2 * Ld_v)) := by linarith
    _ ≤ rn_v / rd_v := by linarith
    _ ≤ Real.log B := hlog_B_lb

end TheoremBPolyDefsUztReg2Proofs

section TheoremBCertificates

-- Common polynomial building blocks (V0=P/R, V1=Q/M, V2=A, V3=B)
private def tb_P0 := kpV0
private def tb_Q0 := kpV1
private def tb_A := kpV2
private def tb_B := kpV3
private def tb_AB := kpAdd tb_A tb_B
private def tb_r10 := kpAdd tb_P0 (kpConst 10)
private def tb_P5 := kpAdd tb_P0 (kpConst 5)
private def tb_Q5 := kpAdd tb_Q0 (kpConst 5)
private def tb_Q4 := kpAdd tb_Q0 (kpConst 4)

-- 1. r >= 10, Reg 1 (t >= 164/100)
private def tb_tn1 := kpAdd (kpConst 164) (kpScale 100 tb_A)
private def tb_td1 := kpConst 100
private lemma r10_reg1_mger_trap_cert : (thmB_poly tb_r10 (kpAdd tb_r10 tb_Q0) tb_tn1 tb_td1 (kpConst 0) (kpConst 1) 2 1 true true).checkKron = true := by decide
private lemma r10_reg1_mger_jens_cert : (thmB_poly tb_r10 (kpAdd tb_r10 tb_Q0) tb_tn1 tb_td1 (kpConst 0) (kpConst 1) 2 1 false true).checkKron = true := by decide
private lemma r10_reg1_mltr_uzt_cert : thmB_uzt_gt_reg1_poly.checkKron = true := by decide

-- 2. r >= 10, Reg 2 (1 <= t < 164/100)
private lemma r10_reg2_mltr_gt_cert : thmB_uzt_gt_reg2_poly.checkKron = true := by decide
private lemma r10_reg2_mltr_le_cert : thmB_uzt_le_reg2_poly.checkKron = true := by decide
private def tb_rr1 := kpMul tb_r10 (kpAdd tb_r10 (kpConst 1))
private def tb_tn_meq := kpAdd (kpMul (kpScale 100 (kpAdd tb_rr1 (kpConst 2))) tb_A) (kpMul (kpScale 164 tb_rr1) tb_B)
private def tb_td_meq := kpMul (kpScale 100 tb_rr1) tb_AB
private lemma r10_reg2_meq_flast_cert : (thmB_bern1_poly tb_r10 tb_r10 tb_tn_meq tb_td_meq 2 1 true).checkKron = true := by decide
private lemma r10_reg2_meq_ffirst_cert : (thmB_bern1_poly tb_r10 tb_r10 tb_tn_meq tb_td_meq 2 1 false).checkKron = true := by decide

private def tb_tn2 := kpAdd (kpScale 100 tb_A) (kpScale 164 tb_B)
private def tb_td2 := kpScale 100 tb_AB
private def tb_rn2 := kpScale 16 tb_A
private def tb_rd2 := kpAdd (kpScale 33 tb_A) (kpScale 41 tb_B)
private lemma r10_reg2_m3r_trap_cert : (thmB_poly tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 true false).checkKron = true := by decide
private lemma r10_reg2_m3r_jens_cert : (thmB_poly tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 false false).checkKron = true := by decide
private def tb_r_23 := kpAdd tb_P5 tb_Q5
private def tb_m_23 := kpAdd (kpScale 2 tb_P5) (kpScale 3 tb_Q5)
private def tb_r_12 := kpAdd (kpAdd tb_P5 tb_Q4) (kpConst 1)
private def tb_m_12 := kpAdd tb_P5 (kpAdd (kpScale 2 tb_Q4) (kpConst 2))
private lemma r10_reg2_2r3r_trap_cert : (thmB_poly tb_r_23 tb_m_23 tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 true false).checkKron = true := by decide
private lemma r10_reg2_2r3r_jens_cert : (thmB_poly tb_r_23 tb_m_23 tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 false false).checkKron = true := by decide
private lemma r10_reg2_r12r_trap_cert : (thmB_poly tb_r_12 tb_m_12 tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 true false).checkKron = true := by decide
private lemma r10_reg2_r12r_jens_cert : (thmB_poly tb_r_12 tb_m_12 tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 false false).checkKron = true := by decide

-- Batched Reg 2 r>=10 offsets (2r+0..4, r+1..4, 3r-1..4, 2r-1..4; trap & jens)
private def r10_offset_m (idx : ℕ) : PolyExpr :=
  if idx < 5 then kpAdd (kpScale 2 tb_r10) (kpConst idx)
  else if idx < 9 then kpAdd tb_r10 (kpConst (idx - 4))
  else if idx < 13 then kpSub (kpScale 3 tb_r10) (kpConst (idx - 8))
  else kpSub (kpScale 2 tb_r10) (kpConst (idx - 12))

private def r10_reg2_offsets_list : List PolyExpr :=
  ((List.range 17).map (fun i => thmB_poly tb_r10 (r10_offset_m i) tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 true false)) ++
  ((List.range 17).map (fun i => thmB_poly tb_r10 (r10_offset_m i) tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 false false))
private lemma r10_reg2_offsets_ok : r10_reg2_offsets_list.all PolyExpr.checkKron = true := by decide
private lemma r10_reg2_offset_cert {i : ℕ} (hi : i < 17) (is_trap : Bool) :
    (thmB_poly tb_r10 (r10_offset_m i) tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 is_trap false).checkKron = true := by
  have h := List.all_eq_true.mp r10_reg2_offsets_ok
  cases is_trap
  · exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  · exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

-- 3. r >= 10, Reg 3 [t_cut_r, 1)
private def tb_tn_tc (r_p : PolyExpr) := kpAdd (kpMul (kpSub (kpScale 4 r_p) (kpConst 1)) tb_A) (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_B)
private def tb_td_tc (r_p : PolyExpr) := kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_AB
private def tb_dlt_tc (r_p : PolyExpr) := kpAdd (kpScale 4 (kpMul r_p tb_A)) (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_B)
private def tb_rn_tc (r_p : PolyExpr) := kpAdd (kpScale 494 (tb_dlt_tc r_p)) (kpScale 2000 tb_A)
private def tb_rd_tc (r_p : PolyExpr) := kpScale 1000 (tb_dlt_tc r_p)

private lemma r10_reg3tc_m3r_trap_cert : (thmB_poly tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) (tb_tn_tc tb_r10) (tb_td_tc tb_r10) (tb_rn_tc tb_r10) (tb_rd_tc tb_r10) 2 1 true false).checkKron = true := by decide
private lemma r10_reg3tc_m3r_jens_cert : (thmB_poly tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) (tb_tn_tc tb_r10) (tb_td_tc tb_r10) (tb_rn_tc tb_r10) (tb_rd_tc tb_r10) 2 1 false false).checkKron = true := by decide
private lemma r10_reg3tc_2r3r_trap_cert : (thmB_poly tb_r_23 tb_m_23 (tb_tn_tc tb_r_23) (tb_td_tc tb_r_23) (tb_rn_tc tb_r_23) (tb_rd_tc tb_r_23) 2 1 true false).checkKron = true := by decide
private lemma r10_reg3tc_2r3r_jens_cert : (thmB_poly tb_r_23 tb_m_23 (tb_tn_tc tb_r_23) (tb_td_tc tb_r_23) (tb_rn_tc tb_r_23) (tb_rd_tc tb_r_23) 2 1 false false).checkKron = true := by decide
private lemma r10_reg3tc_r12r_trap_cert : (thmB_poly tb_r_12 tb_m_12 (tb_tn_tc tb_r_12) (tb_td_tc tb_r_12) (tb_rn_tc tb_r_12) (tb_rd_tc tb_r_12) 2 1 true false).checkKron = true := by decide
private lemma r10_reg3tc_r12r_jens_cert : (thmB_poly tb_r_12 tb_m_12 (tb_tn_tc tb_r_12) (tb_td_tc tb_r_12) (tb_rn_tc tb_r_12) (tb_rd_tc tb_r_12) 2 1 false false).checkKron = true := by decide

private def r10_reg3tc_offsets_list : List PolyExpr :=
  ((List.range 17).map (fun i => thmB_poly tb_r10 (r10_offset_m i) (tb_tn_tc tb_r10) (tb_td_tc tb_r10) (tb_rn_tc tb_r10) (tb_rd_tc tb_r10) 2 1 true false)) ++
  ((List.range 17).map (fun i => thmB_poly tb_r10 (r10_offset_m i) (tb_tn_tc tb_r10) (tb_td_tc tb_r10) (tb_rn_tc tb_r10) (tb_rd_tc tb_r10) 2 1 false false))
private lemma r10_reg3tc_offsets_ok : r10_reg3tc_offsets_list.all PolyExpr.checkKron = true := by decide
private lemma r10_reg3tc_offset_cert {i : ℕ} (hi : i < 17) (is_trap : Bool) :
    (thmB_poly tb_r10 (r10_offset_m i) (tb_tn_tc tb_r10) (tb_td_tc tb_r10) (tb_rn_tc tb_r10) (tb_rd_tc tb_r10) 2 1 is_trap false).checkKron = true := by
  have h := List.all_eq_true.mp r10_reg3tc_offsets_ok
  cases is_trap
  · exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  · exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

-- 4. r >= 10, Reg 3 [3/4, t_cut_r] (4*r < 3*m)
private def tb_tn_34 (r_p : PolyExpr) := kpAdd (kpScale 3 (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_A)) (kpScale 4 (kpMul (kpSub (kpScale 4 r_p) (kpConst 1)) tb_B))
private def tb_td_34 (r_p : PolyExpr) := kpScale 4 (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_AB)
private def tb_rn_34 (r_p m_p : PolyExpr) := kpScale 2 (kpMul (kpAdd m_p (kpSub r_p (kpConst 1))) (kpAdd (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_A) (kpScale 8 tb_B)))
private def tb_rd_34 (r_p : PolyExpr) := kpAdd (kpScale 7 (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_A)) (kpScale 32 (kpMul r_p tb_B))

private lemma r10_reg3_34_m3r_cert : (thmB_poly tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) (tb_tn_34 tb_r10) (tb_td_34 tb_r10) (tb_rn_34 tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0)) (tb_rd_34 tb_r10) 2 1 false false).checkKron = true := by decide
private lemma r10_reg3_34_2r3r_cert : (thmB_poly tb_r_23 tb_m_23 (tb_tn_34 tb_r_23) (tb_td_34 tb_r_23) (tb_rn_34 tb_r_23 tb_m_23) (tb_rd_34 tb_r_23) 2 1 false false).checkKron = true := by decide
private def r10_reg3_34_offsets_list : List PolyExpr :=
  ((List.range 5).map (fun k => let mp := kpAdd (kpScale 2 tb_r10) (kpConst (k : ℤ)); thmB_poly tb_r10 mp (tb_tn_34 tb_r10) (tb_td_34 tb_r10) (tb_rn_34 tb_r10 mp) (tb_rd_34 tb_r10) 2 1 false false)) ++
  ((List.range 4).map (fun k => let mp := kpSub (kpScale 3 tb_r10) (kpConst ((k + 1 : ℕ) : ℤ)); thmB_poly tb_r10 mp (tb_tn_34 tb_r10) (tb_td_34 tb_r10) (tb_rn_34 tb_r10 mp) (tb_rd_34 tb_r10) 2 1 false false))
private lemma r10_reg3_34_offsets_ok : r10_reg3_34_offsets_list.all PolyExpr.checkKron = true := by decide

-- 4b. 4r+1 <= 3m <= 6r: (P>=6,Q>=2 s=6), (Q=1), (P=0..5)
private def tb_P6 := kpAdd tb_P0 (kpConst 6)
private def tb_Q2 := kpAdd tb_Q0 (kpConst 2)
private def tb_r_s6 := kpAdd (kpScale 9 tb_P6) (kpScale 3 tb_Q2)
private def tb_m_s6 := kpAdd (kpScale 12 tb_P6) (kpScale 6 tb_Q2)
private def tb_frp1_s6 := kpAdd (kpScale 4 tb_r_s6) (kpConst 6)
private def tb_frm1_s6 := kpSub (kpScale 4 tb_r_s6) (kpConst 6)
private def tb_tn_s6 := kpAdd (kpScale 3 (kpMul tb_frp1_s6 tb_A)) (kpScale 4 (kpMul tb_frm1_s6 tb_B))
private def tb_td_s6 := kpScale 4 (kpMul tb_frp1_s6 tb_AB)
private def tb_rn_s6 := kpScale 2 (kpMul (kpAdd tb_m_s6 (kpSub tb_r_s6 (kpConst 6))) (kpAdd (kpMul tb_frp1_s6 tb_A) (kpScale 48 tb_B)))
private def tb_rd_s6 := kpScale 6 (kpAdd (kpScale 7 (kpMul tb_frp1_s6 tb_A)) (kpScale 32 (kpMul tb_r_s6 tb_B)))
private lemma r10_reg3_34_4r6r_s6_cert : (thmB_poly_s6 tb_r_s6 tb_m_s6 tb_tn_s6 tb_td_s6 tb_rn_s6 tb_rd_s6).checkKron = true := by decide

private def tb_r_q1 := kpAdd (kpScale 3 tb_P0) (kpConst 11)
private def tb_m_q1 := kpAdd (kpScale 4 tb_P0) (kpConst 15)
private lemma r10_reg3_34_q1_cert : (thmB_poly tb_r_q1 tb_m_q1 (tb_tn_34 tb_r_q1) (tb_td_34 tb_r_q1) (tb_rn_34 tb_r_q1 tb_m_q1) (tb_rd_34 tb_r_q1) 2 1 false false).checkKron = true := by decide

private def tb_r_pfix (k : ℕ) := kpAdd tb_P0 (kpConst (max 10 ((3 * k + 2) / 2)))
private def r10_reg3_34_pfix_list : List PolyExpr :=
  (List.range 6).map (fun k => let rp := tb_r_pfix k; let mp := kpSub (kpScale 2 rp) (kpConst k); thmB_poly rp mp (tb_tn_34 rp) (tb_td_34 rp) (tb_rn_34 rp mp) (tb_rd_34 rp) 2 1 false false)
private lemma r10_reg3_34_pfix_ok : r10_reg3_34_pfix_list.all PolyExpr.checkKron = true := by decide

-- 5. r >= 10, Reg 3 (r/m, t_cut_r] (3m <= 4r)
private def tb_tn_rm (r_p m_p : PolyExpr) := kpAdd (kpMul (kpMul r_p (kpAdd (kpScale 4 r_p) (kpConst 1))) tb_A) (kpMul (kpMul m_p (kpSub (kpScale 4 r_p) (kpConst 1))) tb_B)
private def tb_td_rm (r_p m_p : PolyExpr) := kpMul (kpMul m_p (kpAdd (kpScale 4 r_p) (kpConst 1))) tb_AB
private def tb_rn_rm (r_p m_p : PolyExpr) := kpScale 2 (kpMul (kpAdd m_p (kpSub r_p (kpConst 1))) (kpAdd (kpMul (kpSub m_p r_p) (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_A)) (kpScale 2 (kpMul m_p tb_B))))
private def tb_rd_rm (r_p m_p : PolyExpr) := kpAdd (kpMul (kpAdd m_p r_p) (kpMul (kpAdd (kpScale 4 r_p) (kpConst 1)) tb_A)) (kpScale 8 (kpMul (kpMul m_p r_p) tb_B))

private def tb_r_34PQ := kpAdd (kpAdd tb_P0 (kpConst 4)) (kpAdd (kpScale 3 (kpAdd tb_Q0 (kpConst 1))) (kpConst 3))
private def tb_m_34PQ := kpAdd (kpAdd tb_P0 (kpConst 4)) (kpAdd (kpScale 4 (kpAdd tb_Q0 (kpConst 1))) (kpConst 4))
private lemma r10_reg3_rm_PQ_h1_cert : (thmB_h1_poly tb_r_34PQ tb_m_34PQ (tb_tn_rm tb_r_34PQ tb_m_34PQ) (tb_td_rm tb_r_34PQ tb_m_34PQ) (tb_rn_rm tb_r_34PQ tb_m_34PQ) (tb_rd_rm tb_r_34PQ tb_m_34PQ) 5).checkKron = true := by decide
private lemma r10_reg3_rm_PQ_h2_cert : (thmB_h2_poly tb_r_34PQ tb_m_34PQ (tb_tn_rm tb_r_34PQ tb_m_34PQ) (tb_td_rm tb_r_34PQ tb_m_34PQ) (tb_rn_rm tb_r_34PQ tb_m_34PQ) (tb_rd_rm tb_r_34PQ tb_m_34PQ) 2 1).checkKron = true := by decide

private def tb_r_q0 := tb_r10
private def tb_m_q0 := kpAdd tb_r10 (kpConst 1)
private lemma r10_reg3_rm_q0_h1_cert : (thmB_h1_poly tb_r_q0 tb_m_q0 (tb_tn_rm tb_r_q0 tb_m_q0) (tb_td_rm tb_r_q0 tb_m_q0) (tb_rn_rm tb_r_q0 tb_m_q0) (tb_rd_rm tb_r_q0 tb_m_q0) 5).checkKron = true := by decide
private lemma r10_reg3_rm_q0_h2_cert : (thmB_h2_poly tb_r_q0 tb_m_q0 (tb_tn_rm tb_r_q0 tb_m_q0) (tb_td_rm tb_r_q0 tb_m_q0) (tb_rn_rm tb_r_q0 tb_m_q0) (tb_rd_rm tb_r_q0 tb_m_q0) 2 1).checkKron = true := by decide

private def r10_rm_P_pairs : List (ℤ × ℤ) := [(0, 3), (1, 2), (2, 2), (3, 2)]
private def r10_reg3_rm_P_list : List PolyExpr :=
  (r10_rm_P_pairs.map (fun pq => let rp := kpAdd (kpConst (pq.1 + 3)) (kpScale 3 (kpAdd tb_Q0 (kpConst pq.2))); let mp := kpAdd (kpConst (pq.1 + 4)) (kpScale 4 (kpAdd tb_Q0 (kpConst pq.2))); thmB_h1_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) 5)) ++
  (r10_rm_P_pairs.map (fun pq => let rp := kpAdd (kpConst (pq.1 + 3)) (kpScale 3 (kpAdd tb_Q0 (kpConst pq.2))); let mp := kpAdd (kpConst (pq.1 + 4)) (kpScale 4 (kpAdd tb_Q0 (kpConst pq.2))); thmB_h2_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) 2 1))
private lemma r10_reg3_rm_P_ok : r10_reg3_rm_P_list.all PolyExpr.checkKron = true := by decide

-- 6. r = 3..9 batched lists
private def r39_knum (r : ℕ) : ℤ := match r with | 3 => 31 | 4 => 17 | 5 => 23 | 6 => 29 | 7 => 7 | 8 => 19 | 9 => 197 | _ => 2
private def r39_kden (r : ℕ) : ℤ := match r with | 3 => 50 | 4 => 20 | 5 => 20 | 6 => 20 | 7 => 4 | 8 => 10 | 9 => 100 | _ => 1

private def r39_reg1_mger_list : List PolyExpr :=
  [true, false].flatMap fun is_t =>
    (List.range 7).map fun k =>
      let r : ℕ := k + 3; let rp := kpConst (r : ℤ); let mp := kpAdd rp tb_Q0
      thmB_poly rp mp tb_tn1 tb_td1 (kpConst 0) (kpConst 1) (r39_knum r) (r39_kden r) is_t (decide (r ≠ 3))
private lemma r39_reg1_mger_ok : r39_reg1_mger_list.all PolyExpr.checkKron = true := by decide

private def r39_mltr_tlo_num (r m : ℕ) : ℤ := max (164 * (m * r * (m + 1))) (100 * (r * r * (m + 1) + r + m))
private def r39_mltr_tlo_den (r m : ℕ) : ℤ := 100 * (m * r * (m + 1))
private def r39_reg1_mltr_list : List PolyExpr :=
  [true, false].flatMap fun is_fl =>
    (List.range 7).flatMap fun k =>
      let r : ℕ := k + 3
      (List.range (r - 1)).map fun j =>
        let m : ℕ := j + 1
        let tn := kpAdd (kpConst (r39_mltr_tlo_num r m)) (kpScale (r39_mltr_tlo_den r m) tb_P0)
        let td := kpConst (r39_mltr_tlo_den r m)
        thmB_log2_f_poly (kpConst (r : ℤ)) (kpConst (m : ℤ)) tn td (r39_knum r) (r39_kden r) is_fl
private lemma r39_reg1_mltr_ok : r39_reg1_mltr_list.all PolyExpr.checkKron = true := by decide

private def r39_reg2_mltr_pairs : List (ℕ × ℕ) := [(4,3),(5,4),(6,4),(6,5),(7,5),(7,6),(8,6),(8,7),(9,6),(9,7),(9,8)]
private def r39_reg2_mltr_list : List PolyExpr :=
  [true, false].flatMap fun is_fl =>
    r39_reg2_mltr_pairs.map fun rm =>
      let r : ℕ := rm.1; let m : ℕ := rm.2
      let num := (r * r * (m + 1) + r + m : ℤ); let den := (m * r * (m + 1) : ℤ)
      let tn := kpAdd (kpScale (100 * num) tb_A) (kpScale (164 * den) tb_B)
      let td := kpScale (100 * den) tb_AB
      thmB_bern1_poly (kpConst (r : ℤ)) (kpConst (m : ℤ)) tn td (r39_knum r) (r39_kden r) is_fl
private lemma r39_reg2_mltr_ok : r39_reg2_mltr_list.all PolyExpr.checkKron = true := by decide

private def r39_meq_tlo (r : ℕ) : ℤ := match r with | 3 => 1190 | 4 => 1110 | 5 => 1070 | 6 => 1050 | 7 => 1039 | 8 => 1030 | 9 => 1020 | _ => 1000
private def r39_reg2_meq_list : List PolyExpr :=
  [true, false].flatMap fun is_fl =>
    (List.range 7).map fun k =>
      let r : ℕ := k + 3
      let tn := kpAdd (kpScale (r39_meq_tlo r) tb_A) (kpScale 1640 tb_B)
      let td := kpScale 1000 tb_AB
      thmB_bern1_poly (kpConst (r : ℤ)) (kpConst (r : ℤ)) tn td (r39_knum r) (r39_kden r) is_fl
private lemma r39_reg2_meq_ok : r39_reg2_meq_list.all PolyExpr.checkKron = true := by decide

private def r39_reg2_m3r_list : List PolyExpr :=
  [true, false].flatMap fun is_t =>
    (List.range 7).map fun k =>
      let r : ℕ := k + 3; let rp := kpConst (r : ℤ); let mp := kpAdd (kpConst (3 * (r : ℤ))) tb_Q0
      thmB_poly rp mp tb_tn2 tb_td2 tb_rn2 tb_rd2 (r39_knum r) (r39_kden r) is_t false
private lemma r39_reg2_m3r_ok : r39_reg2_m3r_list.all PolyExpr.checkKron = true := by decide

private def r39_band_pairs : List (ℕ × ℕ) :=
  (List.range 7).flatMap fun k => let r := k + 3; (List.range (2 * r - 1)).map fun j => (r, r + 1 + j)
private def r39_reg2_band_list : List PolyExpr :=
  [true, false].flatMap fun is_t =>
    r39_band_pairs.map fun rm =>
      thmB_poly (kpConst (rm.1 : ℤ)) (kpConst (rm.2 : ℤ)) tb_tn2 tb_td2 tb_rn2 tb_rd2 (r39_knum rm.1) (r39_kden rm.1) is_t false
private lemma r39_reg2_band_ok : r39_reg2_band_list.all PolyExpr.checkKron = true := by decide

private def r39_reg3tc_m3r_list : List PolyExpr :=
  [true, false].flatMap fun is_t =>
    (List.range 7).map fun k =>
      let r : ℕ := k + 3; let rp := kpConst (r : ℤ); let mp := kpAdd (kpConst (3 * (r : ℤ))) tb_Q0
      thmB_poly rp mp (tb_tn_tc rp) (tb_td_tc rp) (tb_rn_tc rp) (tb_rd_tc rp) (r39_knum r) (r39_kden r) is_t false
private lemma r39_reg3tc_m3r_ok : r39_reg3tc_m3r_list.all PolyExpr.checkKron = true := by decide

private def r39_reg3tc_band_list : List PolyExpr :=
  [true, false].flatMap fun is_t =>
    r39_band_pairs.map fun rm =>
      let rp := kpConst (rm.1 : ℤ); let mp := kpConst (rm.2 : ℤ)
      thmB_poly rp mp (tb_tn_tc rp) (tb_td_tc rp) (tb_rn_tc rp) (tb_rd_tc rp) (r39_knum rm.1) (r39_kden rm.1) is_t false
private lemma r39_reg3tc_band_ok : r39_reg3tc_band_list.all PolyExpr.checkKron = true := by decide

private def r39_reg3_34_m3r_list : List PolyExpr :=
  (List.range 7).map fun k =>
    let r : ℕ := k + 3; let rp := kpConst (r : ℤ); let mp := kpAdd (kpConst (3 * (r : ℤ))) tb_Q0
    thmB_poly rp mp (tb_tn_34 rp) (tb_td_34 rp) (tb_rn_34 rp mp) (tb_rd_34 rp) (r39_knum r) (r39_kden r) false false
private lemma r39_reg3_34_m3r_ok : r39_reg3_34_m3r_list.all PolyExpr.checkKron = true := by decide

private def r39_4r3m_pairs : List (ℕ × ℕ) := r39_band_pairs.filter fun rm => decide (4 * rm.1 < 3 * rm.2)
private def r39_reg3_34_band_list : List PolyExpr :=
  r39_4r3m_pairs.map fun rm =>
    let rp := kpConst (rm.1 : ℤ); let mp := kpConst (rm.2 : ℤ)
    thmB_poly rp mp (tb_tn_34 rp) (tb_td_34 rp) (tb_rn_34 rp mp) (tb_rd_34 rp) (r39_knum rm.1) (r39_kden rm.1) false false
private lemma r39_reg3_34_band_ok : r39_reg3_34_band_list.all PolyExpr.checkKron = true := by decide

private def r39_wcap_list_spec : List (ℕ × ℕ × ℤ) := [(5, 6, 3), (6, 7, 3), (7, 8, 4), (8, 9, 4)]
private def r39_reg3_rm_wcap_list : List PolyExpr :=
  r39_wcap_list_spec.map fun x =>
    let rp := kpConst (x.1 : ℤ); let mp := kpConst (x.2.1 : ℤ)
    thmB_h1_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) x.2.2
private lemma r39_reg3_rm_wcap_ok : r39_reg3_rm_wcap_list.all PolyExpr.checkKron = true := by decide

private def r39_rm_full_pairs : List (ℕ × ℕ) := [(6, 8), (7, 9), (8, 10), (9, 10), (9, 11), (9, 12)]
private def r39_reg3_rm_full_list : List PolyExpr :=
  (r39_rm_full_pairs.map fun rm => let rp := kpConst (rm.1 : ℤ); let mp := kpConst (rm.2 : ℤ); thmB_h1_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) 5) ++
  (r39_rm_full_pairs.map fun rm => let rp := kpConst (rm.1 : ℤ); let mp := kpConst (rm.2 : ℤ); thmB_h2_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) (r39_knum rm.1) (r39_kden rm.1))
private lemma r39_reg3_rm_full_ok : r39_reg3_rm_full_list.all PolyExpr.checkKron = true := by decide

end TheoremBCertificates

section TheoremBAssembly

lemma thmB_reg1_mltr_analytic {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {t B : ℝ}
    (ht164 : (164 : ℝ) / 100 ≤ t) (ht_lo : (r : ℝ) / (m : ℝ) < t) (h1B : 1 ≤ B)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
      let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
      rR0 + 2 * (rR0 + 2) / (rR0 + 4) ≤ (m : ℝ)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + 2 * (rR0 + 2) / (rR0 + 4)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := by linarith
  have hmt_r : 0 < (m : ℝ) * t - (r : ℝ) := by
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hrR0_pos : 0 < rR0 := div_pos hmt_r h1p_pos
  have hw1_pos : 0 < w1 := by dsimp [w1]; positivity
  have hprod_le : ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
      ((100 : ℝ) / 164) ^ (r - 1) := by
    have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
        ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
      intro n f g hf0 hfg
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
          (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hpow : ((100 : ℝ) / 164) ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), ((100 : ℝ) / 164) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; positivity
    · intro j _
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hwm, ht164]
  have h1p_gt : 1 / (r : ℝ) < 1 - p := by
    dsimp [p]
    have hmt : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    have h1 : (r : ℝ) < ((m : ℝ) + 1) * t := by nlinarith
    have h2 : ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) < ((r : ℝ) - 1) / (r : ℝ) := by
      have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
      exact div_lt_div_of_pos_left (by linarith) hr_pos h1
    have h3 : 1 - ((r : ℝ) - 1) / (r : ℝ) = 1 / (r : ℝ) := by field_simp; ring
    linarith
  have hw_rat : w1 / rR0 ≤ 11 / 5 := by
    simpa [w1, show (2 : ℝ) * 2 = 4 by norm_num] using
      thmB_w1_div_rR0_ub_11_5 (K := 2) hrR0_gt1.le (by norm_num) le_rfl
  have hlf_ub : lf ≤ (11 / 5) * (r : ℝ) := by
    dsimp [lf]
    have hinv : 1 / (1 - p) ≤ (r : ℝ) := by
      rw [div_le_iff₀ h1p_pos]
      have := mul_lt_mul_of_pos_right h1p_gt hr_pos
      rw [one_div_mul_cancel hr_pos.ne'] at this; linarith
    calc (w1 / rR0) / (1 - p) = (w1 / rR0) * (1 / (1 - p)) := by ring
      _ ≤ (11 / 5) * (r : ℝ) := mul_le_mul hw_rat hinv (by positivity) (by norm_num)
  have hpow_ge : (11 / 5 : ℝ) * (r : ℝ) ≤ ((164 : ℝ) / 100) ^ (r - 1) := by
    have hind : ∀ d : ℕ, (11 / 5 : ℝ) * ((10 + d : ℕ) : ℝ) ≤ ((164 : ℝ) / 100) ^ (10 + d - 1) := by
      intro d
      induction d with
      | zero => norm_num
      | succ d ih =>
        have hsub : 10 + (d + 1) - 1 = (10 + d - 1) + 1 := by omega
        rw [hsub, pow_succ']
        push_cast at ih ⊢
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
        nlinarith
    have hr10d : 10 + (r - 10) = r := by omega
    simpa [hr10d] using hind (r - 10)
  have hlf_nn : 0 ≤ lf := by dsimp [lf]; positivity
  have h1 : (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤
      ((100 : ℝ) / 164) ^ (r - 1) * ((11 / 5 : ℝ) * (r : ℝ)) :=
    mul_le_mul hprod_le hlf_ub hlf_nn (by positivity)
  have h2 : ((100 : ℝ) / 164) ^ (r - 1) * ((11 / 5 : ℝ) * (r : ℝ)) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_left hpow_ge (by positivity : 0 ≤ ((100 : ℝ) / 164) ^ (r - 1))
    have h4 : ((100 : ℝ) / 164 : ℝ) ^ (r - 1) * ((164 : ℝ) / 100) ^ (r - 1) = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  exact le_trans (le_trans h1 h2) h1B

lemma thmB_w1_div_rR0_ub_exact {rR0 K : ℝ} (hu : 1 ≤ rR0) (hK0 : 0 ≤ K) :
    (rR0 + K * (rR0 + K) / (rR0 + 2 * K)) / rR0 ≤ 1 + K * (1 + K) / (1 + 2 * K) := by
  have hu_pos : 0 < rR0 := by linarith
  have h1 : (rR0 + K * (rR0 + K) / (rR0 + 2 * K)) / rR0 = 1 + K * (rR0 + K) / (rR0 * (rR0 + 2 * K)) := by
    field_simp
  rw [h1, add_le_add_iff_left]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h_diff : K * (1 + K) * (rR0 * (rR0 + 2 * K)) - K * (rR0 + K) * (1 + 2 * K) =
      K * (rR0 - 1) * ((1 + K) * rR0 + K * (1 + 2 * K)) := by ring
  have hrhs : 0 ≤ K * (rR0 - 1) * ((1 + K) * rR0 + K * (1 + 2 * K)) := by
    have : 0 ≤ rR0 - 1 := sub_nonneg.mpr hu
    positivity
  linarith

lemma thmB_reg3_lt34_analytic {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) (h43 : 4 * r < 3 * m)
    {t B : ℝ} (ht_lo : (r : ℝ) / (m : ℝ) < t) (ht34 : t ≤ 3 / 4)
    (hpowB : (1 / t) ^ (m + r - 1) ≤ B)
    (hK0 : 0 ≤ kkK r) (hK2 : kkK r ≤ 2)
    (hK_ge : r ≤ 9 → kkK r ≤ match r with | 3 => 62/100 | 4 => 85/100 | 5 => 115/100 | 6 => 145/100 | 7 => 175/100 | 8 => 190/100 | 9 => 197/100 | _ => 2)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)))
    (hwm : let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
      let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
      rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r) ≤ (m : ℝ)) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hp_lt1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    have h := (div_lt_iff₀ hm_pos).mp ht_lo; nlinarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hprod_le : ∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ)))) ≤
      (1 / t) ^ (r - 1) := by
    have prod_range_le : ∀ (n : ℕ) (f g : ℕ → ℝ), (∀ j < n, 0 ≤ f j) → (∀ j < n, f j ≤ g j) →
        ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
      intro n f g hf0 hfg
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf0 j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n))
          (Finset.prod_nonneg (fun j hj => le_trans (hf0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))))
    have hpow : (1 / t) ^ (r - 1) = ∏ _j ∈ Finset.range (r - 1), (1 / t) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    apply prod_range_le
    · intro j _; positivity
    · intro j _
      rw [div_le_div_iff₀ (by positivity) ht_pos]
      nlinarith [hwm, ht_pos]
  have h1p_lb : ((r : ℝ) + (m : ℝ)) / ((r : ℝ) * ((m : ℝ) + 1)) ≤ 1 - p := by
    dsimp [p]
    have hmt : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    have h1 : ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) ≤ (m : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((m : ℝ) + 1)) := by
      have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp1 : 0 ≤ ((r : ℝ) - 1) * ((m : ℝ) + 1) := by positivity
      nlinarith [mul_nonneg hp1 (sub_pos.mpr hmt).le]
    have h2 : 1 - (m : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((m : ℝ) + 1)) =
        ((r : ℝ) + (m : ℝ)) / ((r : ℝ) * ((m : ℝ) + 1)) := by field_simp; ring
    linarith
  have h1p_inv_ub : 1 / (1 - p) ≤ (r : ℝ) * ((m : ℝ) + 1) / ((r : ℝ) + (m : ℝ)) := by
    rw [div_le_div_iff₀ h1p_pos (by positivity), one_mul]
    have h := mul_le_mul_of_nonneg_right h1p_lb (by positivity : 0 ≤ (r : ℝ) * ((m : ℝ) + 1))
    rw [div_mul_cancel₀ _ (by positivity : (r : ℝ) * ((m : ℝ) + 1) ≠ 0)] at h
    linarith
  have hK_ub_fn : ∀ K : ℝ, 0 ≤ K → K ≤ 2 → 1 + K * (1 + K) / (1 + 2 * K) ≤ 11 / 5 := by
    intro K hK0' hK2'
    rw [← sub_nonneg]
    have heq : (11 / 5 : ℝ) - (1 + K * (1 + K) / (1 + 2 * K)) = (2 - K) * (3 + 5 * K) / (5 * (1 + 2 * K)) := by
      field_simp [(by positivity : 1 + 2 * K ≠ 0)]; ring
    rw [heq]; positivity
  have hw_ex := thmB_w1_div_rR0_ub_exact hrR0_gt1.le hK0
  have hlf_ub_gen : lf ≤ (1 + kkK r * (1 + kkK r) / (1 + 2 * kkK r)) *
      ((r : ℝ) * ((m : ℝ) + 1) / ((r : ℝ) + (m : ℝ))) := by
    dsimp [lf]
    rw [div_eq_mul_one_div]
    exact mul_le_mul hw_ex h1p_inv_ub (by positivity) (by positivity)
  have h_43m : (1 + kkK r * (1 + kkK r) / (1 + 2 * kkK r)) *
      ((r : ℝ) * ((m : ℝ) + 1) / ((r : ℝ) + (m : ℝ))) ≤ ((4 : ℝ) / 3) ^ m := by
    have hrm_lt1 : ((m : ℝ) + 1) / ((r : ℝ) + (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : m + 1 ≤ r + m)
    by_cases hr10 : 10 ≤ r
    · have hm14 : 14 ≤ m := by omega
      have h1 : (1 + kkK r * (1 + kkK r) / (1 + 2 * kkK r)) *
          ((r : ℝ) * ((m : ℝ) + 1) / ((r : ℝ) + (m : ℝ))) ≤ (11 / 5 : ℝ) * (r : ℝ) := by
        have h_a : 1 + kkK r * (1 + kkK r) / (1 + 2 * kkK r) ≤ 11 / 5 := hK_ub_fn _ hK0 hK2
        have h_b : (r : ℝ) * ((m : ℝ) + 1) / ((r : ℝ) + (m : ℝ)) ≤ (r : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_of_le_one_right hr_pos.le hrm_lt1
        exact mul_le_mul h_a h_b (by positivity) (by norm_num)
      have h2 : (11 / 5 : ℝ) * (r : ℝ) ≤ (33 / 20 : ℝ) * (m : ℝ) := by
        have : 4 * (r : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 4 * r ≤ 3 * m)
        linarith
      have h3 : ∀ d : ℕ, (33 / 20 : ℝ) * ((14 + d : ℕ) : ℝ) ≤ ((4 : ℝ) / 3) ^ (14 + d) := by
        intro d
        induction d with
        | zero => norm_num
        | succ d ih =>
          rw [show 14 + (d + 1) = (14 + d) + 1 by omega, pow_succ']
          push_cast at ih ⊢
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
          nlinarith
      have h3m : (33 / 20 : ℝ) * (m : ℝ) ≤ ((4 : ℝ) / 3) ^ m := by
        have hm14d : 14 + (m - 14) = m := by omega
        simpa [hm14d] using h3 (m - 14)
      exact le_trans h1 (le_trans h2 h3m)
    · push Not at hr10
      have hw_mono : ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → K₁ ≤ K₂ →
          1 + K₁ * (1 + K₁) / (1 + 2 * K₁) ≤ 1 + K₂ * (1 + K₂) / (1 + 2 * K₂) := by
        intro K₁ K₂ h1 h12
        have hK₂ : 0 ≤ K₂ := le_trans h1 h12
        rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
        have h_diff : K₂ * (1 + K₂) * (1 + 2 * K₁) - K₁ * (1 + K₁) * (1 + 2 * K₂) =
            (K₂ - K₁) * (1 + K₁ + K₂ + 2 * K₁ * K₂) := by ring
        have : 0 ≤ (K₂ - K₁) * (1 + K₁ + K₂ + 2 * K₁ * K₂) := by
          have : 0 ≤ K₂ - K₁ := sub_nonneg.mpr h12; positivity
        linarith
      have h_step_pow : ∀ (r0 m0 : ℕ), 3 ≤ r0 → 5 ≤ m0 → (11 / 5 : ℝ) * (r0 : ℝ) ≤ ((4 : ℝ) / 3) ^ m0 →
          ∀ n, m0 ≤ n → (11 / 5 : ℝ) * (r0 : ℝ) ≤ ((4 : ℝ) / 3) ^ n := by
        intro r0 m0 _ _ hbase n hn
        exact le_trans hbase (pow_le_pow_right₀ (by norm_num) hn)
      interval_cases r
      all_goals (have hK_b := hw_mono _ _ hK0 (hK_ge (by omega)); dsimp at hK_b)
      · -- r = 3, m >= 5
        rcases eq_or_lt_of_le (show 5 ≤ m by omega) with rfl | hm6
        · have h1 := mul_le_mul_of_nonneg_right hK_b (by norm_num : (0 : ℝ) ≤ 3 * (5 + 1) / (3 + 5))
          norm_num at h1 ⊢; linarith
        · have h1 := mul_le_mul hK_b (show (3 : ℝ) * ((m : ℝ) + 1) / (3 + (m : ℝ)) ≤ 3 by
            rw [mul_div_assoc]; exact mul_le_of_le_one_right (by norm_num) hrm_lt1) (by positivity) (by norm_num)
          have h2 : ((4 : ℝ) / 3) ^ 6 ≤ ((4 : ℝ) / 3) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at h1 h2; linarith
      · -- r = 4, m >= 6
        rcases eq_or_lt_of_le (show 6 ≤ m by omega) with rfl | hm7
        · have h1 := mul_le_mul_of_nonneg_right hK_b (by norm_num : (0 : ℝ) ≤ 4 * (6 + 1) / (4 + 6))
          norm_num at h1 ⊢; linarith
        · have h1 := mul_le_mul hK_b (show (4 : ℝ) * ((m : ℝ) + 1) / (4 + (m : ℝ)) ≤ 4 by
            rw [mul_div_assoc]; exact mul_le_of_le_one_right (by norm_num) hrm_lt1) (by positivity) (by norm_num)
          have h2 : ((4 : ℝ) / 3) ^ 7 ≤ ((4 : ℝ) / 3) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at h1 h2; linarith
      · -- r = 5, m >= 7
        rcases eq_or_lt_of_le (show 7 ≤ m by omega) with rfl | hm8
        · have h1 := mul_le_mul_of_nonneg_right hK_b (by norm_num : (0 : ℝ) ≤ 5 * (7 + 1) / (5 + 7))
          norm_num at h1 ⊢; linarith
        · have h1 := mul_le_mul hK_b (show (5 : ℝ) * ((m : ℝ) + 1) / (5 + (m : ℝ)) ≤ 5 by
            rw [mul_div_assoc]; exact mul_le_of_le_one_right (by norm_num) hrm_lt1) (by positivity) (by norm_num)
          have h2 : ((4 : ℝ) / 3) ^ 8 ≤ ((4 : ℝ) / 3) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at h1 h2; linarith
      · -- r = 6, m >= 9
        have h1 := mul_le_mul hK_b (show (6 : ℝ) * ((m : ℝ) + 1) / (6 + (m : ℝ)) ≤ 6 by
          rw [mul_div_assoc]; exact mul_le_of_le_one_right (by norm_num) hrm_lt1) (by positivity) (by norm_num)
        have h2 : ((4 : ℝ) / 3) ^ 9 ≤ ((4 : ℝ) / 3) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1 h2; linarith
      · -- r = 7, m >= 10
        have h1 := mul_le_mul hK_b (show (7 : ℝ) * ((m : ℝ) + 1) / (7 + (m : ℝ)) ≤ 7 by
          rw [mul_div_assoc]; exact mul_le_of_le_one_right (by norm_num) hrm_lt1) (by positivity) (by norm_num)
        have h2 : ((4 : ℝ) / 3) ^ 10 ≤ ((4 : ℝ) / 3) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1 h2; linarith
      · -- r = 8, m >= 11
        have h1 := mul_le_mul hK_b (show (8 : ℝ) * ((m : ℝ) + 1) / (8 + (m : ℝ)) ≤ 8 by
          rw [mul_div_assoc]; exact mul_le_of_le_one_right (by norm_num) hrm_lt1) (by positivity) (by norm_num)
        have h2 : ((4 : ℝ) / 3) ^ 11 ≤ ((4 : ℝ) / 3) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1 h2; linarith
      · -- r = 9, m >= 13
        have h1 := mul_le_mul hK_b (show (9 : ℝ) * ((m : ℝ) + 1) / (9 + (m : ℝ)) ≤ 9 by
          rw [mul_div_assoc]; exact mul_le_of_le_one_right (by norm_num) hrm_lt1) (by positivity) (by norm_num)
        have h2 : ((4 : ℝ) / 3) ^ 13 ≤ ((4 : ℝ) / 3) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1 h2; linarith
  have hlf_le_pow : lf ≤ (1 / t) ^ m := by
    have h43_le : ((4 : ℝ) / 3) ≤ 1 / t := by
      rw [le_div_iff₀ ht_pos]; linarith
    exact le_trans (le_trans hlf_ub_gen h_43m) (pow_le_pow_left₀ (by norm_num) h43_le m)
  have h1 := mul_le_mul hprod_le hlf_le_pow (by dsimp [lf]; positivity) (by positivity)
  have hpow_sum : (1 / t) ^ (r - 1) * (1 / t) ^ m = (1 / t) ^ (m + r - 1) := by
    rw [← pow_add]; congr 1; omega
  linarith

end TheoremBAssembly

section TheoremBMain

private lemma thmB_reg2_logB {t B : ℝ} (ht1 : 1 ≤ t) (ht164 : t ≤ 164 / 100) (h164B : (164 : ℝ) / 100 / t ≤ B) :
    (16 * ((164 / 100 - t) / (64 / 100))) / (33 * ((164 / 100 - t) / (64 / 100)) + 41 * ((t - 1) / (64 / 100))) ≤ Real.log B := by
  have ht_pos : 0 < t := by linarith
  have h1 : Real.log ((164 / 100) / t) ≤ Real.log B := Real.log_le_log (by positivity) h164B
  have hz0 : 0 ≤ (164 / 100) / t - 1 := by rw [sub_nonneg, one_le_div ht_pos]; exact ht164
  have h2 := log_one_add_ge hz0
  rw [show 1 + ((164 / 100) / t - 1) = (164 / 100) / t by ring] at h2
  refine le_trans (le_of_eq ?_) (le_trans h2 h1)
  have hnum : 16 * ((164 / 100 - t) / (64 / 100)) = (164 - 100 * t) / 4 := by ring
  have hden : 33 * ((164 / 100 - t) / (64 / 100)) + 41 * ((t - 1) / (64 / 100)) = (164 + 100 * t) / 8 := by ring
  have h2eq : 2 + ((164 / 100) / t - 1) = (164 + 100 * t) / (100 * t) := by field_simp [ht_pos.ne']; ring
  rw [hnum, hden, h2eq]
  have hne1 : 164 + 100 * t ≠ 0 := by positivity
  field_simp [ht_pos.ne', hne1]; ring

private lemma thmB_reg3tc_logB {r : ℕ} (hr : 3 ≤ r) {t B : ℝ}
    (ht_tc : (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) ≤ t) (ht1 : t < 1)
    (h164B : (164 : ℝ) / 100 / t ≤ B) :
    let dlt := 4 * (r : ℝ) * ((1 - t) / (2 / (4 * (r : ℝ) + 1))) +
        (4 * (r : ℝ) + 1) * ((t - (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)) / (2 / (4 * (r : ℝ) + 1)))
    (494 * dlt + 2000 * ((1 - t) / (2 / (4 * (r : ℝ) + 1)))) / (1000 * dlt) ≤ Real.log B := by
  intro dlt
  have h4r1_pos : (0 : ℝ) < 4 * (r : ℝ) + 1 := by positivity
  have ht_pos : 0 < t := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : 0 < (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) := div_pos (by linarith) h4r1_pos
    linarith
  have h1 : Real.log ((164 / 100) / t) ≤ Real.log B := Real.log_le_log (by positivity) h164B
  rw [Real.log_div (by positivity) ht_pos.ne'] at h1
  have hz0 : 0 ≤ 1 / t - 1 := by rw [sub_nonneg, one_le_div ht_pos]; exact ht1.le
  have h2 := log_one_add_ge hz0
  rw [show 1 + (1 / t - 1) = 1 / t by ring, Real.log_div one_ne_zero ht_pos.ne', Real.log_one, zero_sub] at h2
  have h3 := log_164_ge
  have h_eq : (494 * dlt + 2000 * ((1 - t) / (2 / (4 * (r : ℝ) + 1)))) / (1000 * dlt) =
      494 / 1000 + 2 * (1 / t - 1) / (2 + (1 / t - 1)) := by
    dsimp [dlt]
    have hdlt_eq : 4 * (r : ℝ) * ((1 - t) / (2 / (4 * (r : ℝ) + 1))) +
        (4 * (r : ℝ) + 1) * ((t - (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)) / (2 / (4 * (r : ℝ) + 1))) =
        (4 * (r : ℝ) + 1) * (1 + t) / 2 := by
      field_simp [h4r1_pos.ne']; ring
    rw [hdlt_eq]
    have hne1 : 2 + (1 / t - 1) ≠ 0 := by linarith [hz0]
    have hne2 : 1 + t ≠ 0 := by linarith [ht_pos]
    field_simp [h4r1_pos.ne', ht_pos.ne', hne1, hne2]; ring
  rw [h_eq]; linarith

private lemma thmB_reg3_34_logB {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht34 : 3 / 4 ≤ t) (ht_tc : t ≤ (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1))
    (hpowB : (1 / t) ^ (m + r - 1) ≤ B) :
    let Av := ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4)
    let Bv := (t - 3 / 4) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4)
    (2 * ((m : ℝ) + (r : ℝ) - 1) * ((4 * (r : ℝ) + 1) * Av + 8 * Bv)) /
        (7 * (4 * (r : ℝ) + 1) * Av + 32 * (r : ℝ) * Bv) ≤ Real.log B := by
  intro Av Bv
  have ht_pos : 0 < t := by linarith
  have h4r1_pos : (0 : ℝ) < 4 * (r : ℝ) + 1 := by positivity
  have h1 : Real.log ((1 / t) ^ (m + r - 1)) ≤ Real.log B := Real.log_le_log (by positivity) hpowB
  rw [Real.log_pow] at h1
  have hz0 : 0 ≤ 1 / t - 1 := by
    rw [sub_nonneg, one_le_div ht_pos]
    have : (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) ≤ 1 := by rw [div_le_one h4r1_pos]; linarith
    linarith
  have h2 := log_one_add_ge hz0
  rw [show 1 + (1 / t - 1) = 1 / t by ring] at h2
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((m + r - 1 : ℕ) : ℝ))
  have hmrc : ((m + r - 1 : ℕ) : ℝ) = (m : ℝ) + (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hmrc] at hmul h1
  have h_diff_pos : 0 < (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4 := by
    have hsub : (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4 = ((r : ℝ) - 7 / 4) / (4 * (r : ℝ) + 1) := by
      field_simp [h4r1_pos.ne']; ring
    rw [hsub]
    have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact div_pos (by linarith) h4r1_pos
  refine le_trans (le_of_eq ?_) (le_trans hmul h1)
  have h4r7_pos : (0 : ℝ) < 4 * (r : ℝ) - 7 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  set D := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4
  have hA_mul : Av * D = (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t := div_mul_cancel₀ _ h_diff_pos.ne'
  have hB_mul : Bv * D = t - 3 / 4 := div_mul_cancel₀ _ h_diff_pos.ne'
  have hnum_D : ((4 * (r : ℝ) + 1) * Av + 8 * Bv) * D = (4 * (r : ℝ) - 7) * (1 - t) := by
    calc ((4 * (r : ℝ) + 1) * Av + 8 * Bv) * D
        = (4 * (r : ℝ) + 1) * (Av * D) + 8 * (Bv * D) := by ring
      _ = (4 * (r : ℝ) + 1) * ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) + 8 * (t - 3 / 4) := by rw [hA_mul, hB_mul]
      _ = (4 * (r : ℝ) - 7) * (1 - t) := by field_simp [h4r1_pos.ne']; ring
  have hden_D : (7 * (4 * (r : ℝ) + 1) * Av + 32 * (r : ℝ) * Bv) * D = (4 * (r : ℝ) - 7) * (1 + t) := by
    calc (7 * (4 * (r : ℝ) + 1) * Av + 32 * (r : ℝ) * Bv) * D
        = 7 * (4 * (r : ℝ) + 1) * (Av * D) + 32 * (r : ℝ) * (Bv * D) := by ring
      _ = 7 * (4 * (r : ℝ) + 1) * ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) + 32 * (r : ℝ) * (t - 3 / 4) := by rw [hA_mul, hB_mul]
      _ = (4 * (r : ℝ) - 7) * (1 + t) := by field_simp [h4r1_pos.ne']; ring
  have hden_ne : 7 * (4 * (r : ℝ) + 1) * Av + 32 * (r : ℝ) * Bv ≠ 0 := by
    intro hz
    have h0 : (4 * (r : ℝ) - 7) * (1 + t) = 0 := by rw [← hden_D, hz, zero_mul]
    linarith [mul_pos h4r7_pos (by linarith : 0 < 1 + t)]
  have h1t_num : 1 / t - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
  have h1t_den : 2 + (1 / t - 1) = (1 + t) / t := by field_simp [ht_pos.ne']; ring
  have h2_eq : 2 * (1 / t - 1) / (2 + (1 / t - 1)) = 2 * (1 - t) / (1 + t) := by
    rw [h1t_den, h1t_num, mul_div_assoc', div_div_div_cancel_right₀ ht_pos.ne']
  have h1t_ne : 1 + t ≠ 0 := by positivity
  have hR : ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t) / (1 + t)) =
      (((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t))) / (1 + t) := by ring
  rw [h2_eq, hR, div_eq_div_iff hden_ne h1t_ne]
  apply mul_right_cancel₀ h_diff_pos.ne'
  calc 2 * ((m : ℝ) + (r : ℝ) - 1) * ((4 * (r : ℝ) + 1) * Av + 8 * Bv) * (1 + t) * D
      = 2 * ((m : ℝ) + (r : ℝ) - 1) * (((4 * (r : ℝ) + 1) * Av + 8 * Bv) * D) * (1 + t) := by ring
    _ = 2 * ((m : ℝ) + (r : ℝ) - 1) * ((4 * (r : ℝ) - 7) * (1 - t)) * (1 + t) := by rw [hnum_D]
    _ = ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t)) * ((4 * (r : ℝ) - 7) * (1 + t)) := by ring
    _ = ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t)) * ((7 * (4 * (r : ℝ) + 1) * Av + 32 * (r : ℝ) * Bv) * D) := by rw [hden_D]
    _ = ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t)) * (7 * (4 * (r : ℝ) + 1) * Av + 32 * (r : ℝ) * Bv) * D := by ring

private lemma thmB_reg3_rm_logB {r m : ℕ} (hr : 3 ≤ r) (hm : r + 1 ≤ m) {t B : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (ht_tc : t ≤ (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1))
    (hpowB : (1 / t) ^ (m + r - 1) ≤ B) :
    let Av := ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - (r : ℝ) / (m : ℝ))
    let Bv := (t - (r : ℝ) / (m : ℝ)) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - (r : ℝ) / (m : ℝ))
    (2 * ((m : ℝ) + (r : ℝ) - 1) * (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 2 * (m : ℝ) * Bv)) /
        (((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 8 * (m : ℝ) * (r : ℝ) * Bv) ≤ Real.log B := by
  intro Av Bv
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ht_pos : 0 < t := lt_trans (div_pos (by positivity) hm_pos) ht_lo
  have h4r1_pos : (0 : ℝ) < 4 * (r : ℝ) + 1 := by positivity
  have h1 : Real.log ((1 / t) ^ (m + r - 1)) ≤ Real.log B := Real.log_le_log (by positivity) hpowB
  rw [Real.log_pow] at h1
  have hz0 : 0 ≤ 1 / t - 1 := by
    rw [sub_nonneg, one_le_div ht_pos]
    have : (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) ≤ 1 := by rw [div_le_one h4r1_pos]; linarith
    linarith
  have h2 := log_one_add_ge hz0
  rw [show 1 + (1 / t - 1) = 1 / t by ring] at h2
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((m + r - 1 : ℕ) : ℝ))
  have hmrc : ((m + r - 1 : ℕ) : ℝ) = (m : ℝ) + (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hmrc] at hmul h1
  have h_diff_pos : 0 < (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - (r : ℝ) / (m : ℝ) := by linarith
  refine le_trans (le_of_eq ?_) (le_trans hmul h1)
  set D := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - (r : ℝ) / (m : ℝ)
  set C := (4 * (r : ℝ) - 1) * (m : ℝ) - (r : ℝ) * (4 * (r : ℝ) + 1)
  have hD_eq : D = C / ((m : ℝ) * (4 * (r : ℝ) + 1)) := by
    dsimp [D, C]; field_simp [hm_pos.ne', h4r1_pos.ne']
  have hC_pos : 0 < C := by
    have h := mul_pos h_diff_pos (mul_pos hm_pos h4r1_pos)
    rwa [hD_eq, div_mul_cancel₀ _ (mul_ne_zero hm_pos.ne' h4r1_pos.ne')] at h
  have hA_mul : Av * D = (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t := div_mul_cancel₀ _ h_diff_pos.ne'
  have hB_mul : Bv * D = t - (r : ℝ) / (m : ℝ) := div_mul_cancel₀ _ h_diff_pos.ne'
  have hnum_D : (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 2 * (m : ℝ) * Bv) * D = C * (1 - t) := by
    calc (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 2 * (m : ℝ) * Bv) * D
        = ((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * (Av * D) + 2 * (m : ℝ) * (Bv * D) := by ring
      _ = ((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) +
            2 * (m : ℝ) * (t - (r : ℝ) / (m : ℝ)) := by rw [hA_mul, hB_mul]
      _ = C * (1 - t) := by dsimp [C]; field_simp [hm_pos.ne', h4r1_pos.ne']; ring
  have hden_D : (((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 8 * (m : ℝ) * (r : ℝ) * Bv) * D = C * (1 + t) := by
    calc (((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 8 * (m : ℝ) * (r : ℝ) * Bv) * D
        = ((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * (Av * D) + 8 * (m : ℝ) * (r : ℝ) * (Bv * D) := by ring
      _ = ((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) +
            8 * (m : ℝ) * (r : ℝ) * (t - (r : ℝ) / (m : ℝ)) := by rw [hA_mul, hB_mul]
      _ = C * (1 + t) := by dsimp [C]; field_simp [hm_pos.ne', h4r1_pos.ne']; ring
  have hden_ne : ((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 8 * (m : ℝ) * (r : ℝ) * Bv ≠ 0 := by
    intro hz
    have h0 : C * (1 + t) = 0 := by rw [← hden_D, hz, zero_mul]
    linarith [mul_pos hC_pos (by linarith : 0 < 1 + t)]
  have h1t_num : 1 / t - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
  have h1t_den : 2 + (1 / t - 1) = (1 + t) / t := by field_simp [ht_pos.ne']; ring
  have h2_eq : 2 * (1 / t - 1) / (2 + (1 / t - 1)) = 2 * (1 - t) / (1 + t) := by
    rw [h1t_den, h1t_num, mul_div_assoc', div_div_div_cancel_right₀ ht_pos.ne']
  have h1t_ne : 1 + t ≠ 0 := by positivity
  have hR : ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t) / (1 + t)) =
      (((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t))) / (1 + t) := by ring
  rw [h2_eq, hR, div_eq_div_iff hden_ne h1t_ne]
  apply mul_right_cancel₀ h_diff_pos.ne'
  calc 2 * ((m : ℝ) + (r : ℝ) - 1) * (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 2 * (m : ℝ) * Bv) * (1 + t) * D
      = 2 * ((m : ℝ) + (r : ℝ) - 1) * ((((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 2 * (m : ℝ) * Bv) * D) * (1 + t) := by ring
    _ = 2 * ((m : ℝ) + (r : ℝ) - 1) * (C * (1 - t)) * (1 + t) := by rw [hnum_D]
    _ = ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t)) * (C * (1 + t)) := by ring
    _ = ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t)) * ((((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 8 * (m : ℝ) * (r : ℝ) * Bv) * D) := by rw [hden_D]
    _ = ((m : ℝ) + (r : ℝ) - 1) * (2 * (1 - t)) * (((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * Av + 8 * (m : ℝ) * (r : ℝ) * Bv) * D := by ring

end TheoremBMain

section TheoremBCertHelpers

private lemma r39_reg1_mger_cert {r : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (is_t : Bool) :
    (thmB_poly (kpConst r) (kpAdd (kpConst r) tb_Q0) tb_tn1 tb_td1 (kpConst 0) (kpConst 1)
      (r39_knum r) (r39_kden r) is_t (decide (r ≠ 3))).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg1_mger_ok
  have hk : r - 3 < 7 := by omega
  have hr_eq : r - 3 + 3 = r := by omega
  cases is_t
  · refine h _ (List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]
  · refine h _ (List.mem_flatMap.mpr ⟨true, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]

private lemma r39_reg1_mltr_cert {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (hm1 : 1 ≤ m) (hmr : m < r)
    (is_fl : Bool) :
    (thmB_log2_f_poly (kpConst r) (kpConst m)
      (kpAdd (kpConst (r39_mltr_tlo_num r m)) (kpScale (r39_mltr_tlo_den r m) tb_P0))
      (kpConst (r39_mltr_tlo_den r m)) (r39_knum r) (r39_kden r) is_fl).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg1_mltr_ok
  have hk : r - 3 < 7 := by omega
  have hj : m - 1 < r - 1 := by omega
  have hr_eq : r - 3 + 3 = r := by omega
  have hm_eq : m - 1 + 1 = m := by omega
  cases is_fl
  · refine h _ (List.mem_flatMap.mpr ⟨false, by simp,
      List.mem_flatMap.mpr ⟨r - 3, List.mem_range.mpr hk,
        List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by rw [hr_eq]; exact hj), ?_⟩⟩⟩)
    dsimp only; rw [hr_eq, hm_eq]
  · refine h _ (List.mem_flatMap.mpr ⟨true, by simp,
      List.mem_flatMap.mpr ⟨r - 3, List.mem_range.mpr hk,
        List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by rw [hr_eq]; exact hj), ?_⟩⟩⟩)
    dsimp only; rw [hr_eq, hm_eq]

private lemma r39_reg2_mltr_cert {r m : ℕ} (hmem : (r, m) ∈ r39_reg2_mltr_pairs) (is_fl : Bool) :
    (thmB_bern1_poly (kpConst r) (kpConst m)
      (kpAdd (kpScale (100 * (r * r * (m + 1) + r + m : ℤ)) tb_A)
        (kpScale (164 * (m * r * (m + 1) : ℤ)) tb_B))
      (kpScale (100 * (m * r * (m + 1) : ℤ)) tb_AB)
      (r39_knum r) (r39_kden r) is_fl).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg2_mltr_ok
  cases is_fl
  · exact h _ (List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨(r, m), hmem, rfl⟩⟩)
  · exact h _ (List.mem_flatMap.mpr ⟨true, by simp, List.mem_map.mpr ⟨(r, m), hmem, rfl⟩⟩)

private lemma r39_reg2_meq_cert {r : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (is_fl : Bool) :
    (thmB_bern1_poly (kpConst r) (kpConst r)
      (kpAdd (kpScale (r39_meq_tlo r) tb_A) (kpScale 1640 tb_B))
      (kpScale 1000 tb_AB) (r39_knum r) (r39_kden r) is_fl).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg2_meq_ok
  have hk : r - 3 < 7 := by omega
  have hr_eq : r - 3 + 3 = r := by omega
  cases is_fl
  · refine h _ (List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]
  · refine h _ (List.mem_flatMap.mpr ⟨true, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]

private lemma r39_reg2_m3r_cert {r : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (is_t : Bool) :
    (thmB_poly (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0) tb_tn2 tb_td2 tb_rn2 tb_rd2
      (r39_knum r) (r39_kden r) is_t false).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg2_m3r_ok
  have hk : r - 3 < 7 := by omega
  have hr_eq : r - 3 + 3 = r := by omega
  cases is_t
  · refine h _ (List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]
  · refine h _ (List.mem_flatMap.mpr ⟨true, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]

private lemma mem_r39_band_pairs {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (hm1 : r + 1 ≤ m) (hm2 : m < 3 * r) :
    (r, m) ∈ r39_band_pairs := by
  refine List.mem_flatMap.mpr ⟨r - 3, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨m - (r + 1), List.mem_range.mpr (by omega), ?_⟩⟩
  ext <;> dsimp <;> omega

private lemma r39_reg2_band_cert {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (hm1 : r + 1 ≤ m) (hm2 : m < 3 * r)
    (is_t : Bool) :
    (thmB_poly (kpConst r) (kpConst m) tb_tn2 tb_td2 tb_rn2 tb_rd2
      (r39_knum r) (r39_kden r) is_t false).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg2_band_ok
  have hm := mem_r39_band_pairs hr3 hr9 hm1 hm2
  cases is_t
  · exact h _ (List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨(r, m), hm, rfl⟩⟩)
  · exact h _ (List.mem_flatMap.mpr ⟨true, by simp, List.mem_map.mpr ⟨(r, m), hm, rfl⟩⟩)

private lemma r39_reg3tc_m3r_cert {r : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (is_t : Bool) :
    (thmB_poly (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)
      (tb_tn_tc (kpConst r)) (tb_td_tc (kpConst r)) (tb_rn_tc (kpConst r)) (tb_rd_tc (kpConst r))
      (r39_knum r) (r39_kden r) is_t false).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg3tc_m3r_ok
  have hk : r - 3 < 7 := by omega
  have hr_eq : r - 3 + 3 = r := by omega
  cases is_t
  · refine h _ (List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]
  · refine h _ (List.mem_flatMap.mpr ⟨true, by simp, List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩⟩)
    dsimp only; rw [hr_eq]

private lemma r39_reg3tc_band_cert {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (hm1 : r + 1 ≤ m) (hm2 : m < 3 * r)
    (is_t : Bool) :
    (thmB_poly (kpConst r) (kpConst m)
      (tb_tn_tc (kpConst r)) (tb_td_tc (kpConst r)) (tb_rn_tc (kpConst r)) (tb_rd_tc (kpConst r))
      (r39_knum r) (r39_kden r) is_t false).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg3tc_band_ok
  have hm := mem_r39_band_pairs hr3 hr9 hm1 hm2
  cases is_t
  · exact h _ (List.mem_flatMap.mpr ⟨false, by simp, List.mem_map.mpr ⟨(r, m), hm, rfl⟩⟩)
  · exact h _ (List.mem_flatMap.mpr ⟨true, by simp, List.mem_map.mpr ⟨(r, m), hm, rfl⟩⟩)

private lemma r39_reg3_34_m3r_cert {r : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) :
    (thmB_poly (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)
      (tb_tn_34 (kpConst r)) (tb_td_34 (kpConst r)) (tb_rn_34 (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)) (tb_rd_34 (kpConst r))
      (r39_knum r) (r39_kden r) false false).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg3_34_m3r_ok
  have hk : r - 3 < 7 := by omega
  have hr_eq : r - 3 + 3 = r := by omega
  refine h _ (List.mem_map.mpr ⟨r - 3, List.mem_range.mpr hk, ?_⟩)
  dsimp only; rw [hr_eq]

private lemma r39_reg3_34_band_cert {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9)
    (hm1 : r + 1 ≤ m) (hm2 : m < 3 * r) (h43 : 4 * r < 3 * m) :
    (thmB_poly (kpConst r) (kpConst m)
      (tb_tn_34 (kpConst r)) (tb_td_34 (kpConst r)) (tb_rn_34 (kpConst r) (kpConst m)) (tb_rd_34 (kpConst r))
      (r39_knum r) (r39_kden r) false false).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg3_34_band_ok
  have hmem : (r, m) ∈ r39_4r3m_pairs :=
    List.mem_filter.mpr ⟨mem_r39_band_pairs hr3 hr9 hm1 hm2, by simp [h43]⟩
  exact h _ (List.mem_map.mpr ⟨(r, m), hmem, rfl⟩)

private lemma r39_reg3_rm_wcap_cert {r m : ℕ} {wcap : ℤ} (hmem : (r, m, wcap) ∈ r39_wcap_list_spec) :
    (thmB_h1_poly (kpConst r) (kpConst m)
      (tb_tn_rm (kpConst r) (kpConst m)) (tb_td_rm (kpConst r) (kpConst m))
      (tb_rn_rm (kpConst r) (kpConst m)) (tb_rd_rm (kpConst r) (kpConst m)) wcap).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg3_rm_wcap_ok
  exact h _ (List.mem_map.mpr ⟨(r, m, wcap), hmem, rfl⟩)

private lemma r39_reg3_rm_full_h1_cert {r m : ℕ} (hmem : (r, m) ∈ r39_rm_full_pairs) :
    (thmB_h1_poly (kpConst r) (kpConst m)
      (tb_tn_rm (kpConst r) (kpConst m)) (tb_td_rm (kpConst r) (kpConst m))
      (tb_rn_rm (kpConst r) (kpConst m)) (tb_rd_rm (kpConst r) (kpConst m)) 5).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg3_rm_full_ok
  exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨(r, m), hmem, rfl⟩))

private lemma r39_reg3_rm_full_h2_cert {r m : ℕ} (hmem : (r, m) ∈ r39_rm_full_pairs) :
    (thmB_h2_poly (kpConst r) (kpConst m)
      (tb_tn_rm (kpConst r) (kpConst m)) (tb_td_rm (kpConst r) (kpConst m))
      (tb_rn_rm (kpConst r) (kpConst m)) (tb_rd_rm (kpConst r) (kpConst m)) (r39_knum r) (r39_kden r)).checkKron = true := by
  have h := List.all_eq_true.mp r39_reg3_rm_full_ok
  exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨(r, m), hmem, rfl⟩))

private lemma r10_reg3_34_offset_cert {k : ℕ} (hk : k < 9) :
    let mp := if k < 5 then kpAdd (kpScale 2 tb_r10) (kpConst (k : ℤ)) else kpSub (kpScale 3 tb_r10) (kpConst ((k - 4 : ℕ) : ℤ))
    (thmB_poly tb_r10 mp (tb_tn_34 tb_r10) (tb_td_34 tb_r10) (tb_rn_34 tb_r10 mp) (tb_rd_34 tb_r10) 2 1 false false).checkKron = true := by
  have h := List.all_eq_true.mp r10_reg3_34_offsets_ok
  by_cases hk5 : k < 5
  · dsimp only; simp only [hk5, ↓reduceIte]
    have hk5' : (k : ℤ) ∈ List.map (fun a : ℕ => (a : ℤ)) (List.range 5) :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk5, rfl⟩
    exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨(k : ℤ), hk5', rfl⟩))
  · dsimp only; simp only [hk5, ↓reduceIte]
    have hmem := h _ (List.mem_append_right _ (List.mem_map.mpr ⟨k - 5, List.mem_range.mpr (by omega), rfl⟩))
    have heq : k - 5 + 1 = k - 4 := by omega
    simpa [heq] using hmem

private lemma r10_reg3_34_pfix_cert {k : ℕ} (hk : k < 6) :
    let rp := tb_r_pfix k; let mp := kpSub (kpScale 2 rp) (kpConst k)
    (thmB_poly rp mp (tb_tn_34 rp) (tb_td_34 rp) (tb_rn_34 rp mp) (tb_rd_34 rp) 2 1 false false).checkKron = true := by
  have h := List.all_eq_true.mp r10_reg3_34_pfix_ok
  exact h _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

private lemma r10_reg3_rm_P_h1_cert {pq : ℤ × ℤ} (hmem : pq ∈ r10_rm_P_pairs) :
    let rp := kpAdd (kpConst (pq.1 + 3)) (kpScale 3 (kpAdd tb_Q0 (kpConst pq.2)))
    let mp := kpAdd (kpConst (pq.1 + 4)) (kpScale 4 (kpAdd tb_Q0 (kpConst pq.2)))
    (thmB_h1_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) 5).checkKron = true := by
  have h := List.all_eq_true.mp r10_reg3_rm_P_ok
  exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨pq, hmem, rfl⟩))

private lemma r10_reg3_rm_P_h2_cert {pq : ℤ × ℤ} (hmem : pq ∈ r10_rm_P_pairs) :
    let rp := kpAdd (kpConst (pq.1 + 3)) (kpScale 3 (kpAdd tb_Q0 (kpConst pq.2)))
    let mp := kpAdd (kpConst (pq.1 + 4)) (kpScale 4 (kpAdd tb_Q0 (kpConst pq.2)))
    (thmB_h2_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) 2 1).checkKron = true := by
  have h := List.all_eq_true.mp r10_reg3_rm_P_ok
  exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨pq, hmem, rfl⟩))

private lemma r39_kkK_eq {r : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) :
    kkK r = (r39_knum r : ℝ) / (r39_kden r : ℝ) := by
  interval_cases r <;> simp [kkK, r39_knum, r39_kden] <;> norm_num

private lemma thmB_rR0_gt_one_imp_t_eq_r39 {r : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) {t : ℝ} (ht1 : 1 ≤ t)
    (hrR0 : 1 < ((r : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((r : ℝ) + 1) * t))) :
    (r39_meq_tlo r : ℝ) / 1000 ≤ t := by
  have ht_pos : 0 < t := by linarith
  have hp_lt1 : ((r : ℝ) - 1) / (((r : ℝ) + 1) * t) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    nlinarith
  have h1p_pos : 0 < 1 - ((r : ℝ) - 1) / (((r : ℝ) + 1) * t) := sub_pos.mpr hp_lt1
  have hmt_gt := (lt_div_iff₀ h1p_pos).mp hrR0
  have hquad : 0 < (r : ℝ) * ((r : ℝ) + 1) * t ^ 2 - ((r : ℝ) + 1) ^ 2 * t + ((r : ℝ) - 1) := by
    have hmul := mul_lt_mul_of_pos_right hmt_gt (show 0 < ((r : ℝ) + 1) * t by positivity)
    have heq1 : (1 - ((r : ℝ) - 1) / (((r : ℝ) + 1) * t)) * (((r : ℝ) + 1) * t) =
        ((r : ℝ) + 1) * t - ((r : ℝ) - 1) := by field_simp
    have heq2 : ((r : ℝ) * t - (r : ℝ)) * (((r : ℝ) + 1) * t) =
        (r : ℝ) * ((r : ℝ) + 1) * t ^ 2 - (r : ℝ) * ((r : ℝ) + 1) * t := by ring
    linarith
  by_contra hlt
  push Not at hlt
  interval_cases r <;> simp [r39_meq_tlo] at hlt ⊢ <;> norm_num at hquad hlt <;> nlinarith

private lemma thmB_rR0_ub_of_t_le {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) {t c : ℝ}
    (ht_lo : (r : ℝ) / (m : ℝ) < t) (ht_tc : t ≤ (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)) (hc0 : 0 < c)
    (h_at_tc : (m : ℝ) * ((m : ℝ) + 1) * ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)) ^ 2 -
        ((r : ℝ) + c) * ((m : ℝ) + 1) * ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)) + c * ((r : ℝ) - 1) ≤ 0) :
    ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)) ≤ c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (div_pos hr_pos hm_pos) ht_lo
  have hp_lt1 : ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    nlinarith
  have h1p_pos : 0 < 1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t) := sub_pos.mpr hp_lt1
  rw [div_le_iff₀ h1p_pos, ← sub_nonpos]
  have h_rw : ((m : ℝ) * t - (r : ℝ)) - c * (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)) =
      ((m : ℝ) * ((m : ℝ) + 1) * t ^ 2 - ((r : ℝ) + c) * ((m : ℝ) + 1) * t + c * ((r : ℝ) - 1)) /
        (((m : ℝ) + 1) * t) := by
    field_simp; ring
  rw [h_rw]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  set A : ℝ := (m : ℝ) * ((m : ℝ) + 1)
  set B : ℝ := ((r : ℝ) + c) * ((m : ℝ) + 1)
  set C : ℝ := c * ((r : ℝ) - 1)
  set t1 : ℝ := (r : ℝ) / (m : ℝ)
  set t2 : ℝ := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have h_at_t1 : A * t1 ^ 2 - B * t1 + C ≤ 0 := by
    dsimp [A, B, C, t1]
    have h_eq : (m : ℝ) * ((m : ℝ) + 1) * ((r : ℝ) / (m : ℝ)) ^ 2 -
        ((r : ℝ) + c) * ((m : ℝ) + 1) * ((r : ℝ) / (m : ℝ)) + c * ((r : ℝ) - 1) =
        -c * ((m : ℝ) + (r : ℝ)) / (m : ℝ) := by
      field_simp; ring
    rw [h_eq]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hm_pos.le
  have hconv : (t2 - t1) * (A * t ^ 2 - B * t + C) ≤
      (t2 - t) * (A * t1 ^ 2 - B * t1 + C) + (t - t1) * (A * t2 ^ 2 - B * t2 + C) := by
    have h_diff : ((t2 - t) * (A * t1 ^ 2 - B * t1 + C) + (t - t1) * (A * t2 ^ 2 - B * t2 + C)) -
        (t2 - t1) * (A * t ^ 2 - B * t + C) = A * (t2 - t1) * (t2 - t) * (t - t1) := by ring
    have htt1 : 0 ≤ t - t1 := sub_nonneg.mpr ht_lo.le
    have htt2 : 0 ≤ t2 - t := sub_nonneg.mpr ht_tc
    have ht12 : 0 ≤ t2 - t1 := by linarith
    have hrhs : 0 ≤ A * (t2 - t1) * (t2 - t) * (t - t1) := by positivity
    linarith
  have htt1 : 0 ≤ t - t1 := sub_nonneg.mpr ht_lo.le
  have htt2 : 0 ≤ t2 - t := sub_nonneg.mpr ht_tc
  have ht12_pos : 0 < t2 - t1 := by dsimp [t1, t2]; linarith
  have h_le0 : (t2 - t) * (A * t1 ^ 2 - B * t1 + C) + (t - t1) * (A * t2 ^ 2 - B * t2 + C) ≤ 0 := by
    nlinarith [h_at_t1, h_at_tc]
  nlinarith

private lemma thmB_reg1_r10_prod {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht164 : (164 : ℝ) / 100 ≤ t) (ht_lo : (r : ℝ) / (m : ℝ) < t) (h1B : 1 ≤ B)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hB_pos : 0 < B := by linarith
  have hK_eq : kkK r = (2 : ℤ) / (1 : ℤ) := by
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp [kkK]
  have h0B : 0 ≤ Real.log B := Real.log_nonneg h1B
  by_cases hmr : r ≤ m
  · have hP0 : (0 : ℝ) ≤ (r : ℝ) - 10 := sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))
    have hQ0 : (0 : ℝ) ≤ (m : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : r ≤ m))
    have hA0 : (0 : ℝ) ≤ t - 164 / 100 := sub_nonneg.mpr ht164
    rcases le_total (m : ℝ) w1 with hwm | hwm
    · refine thmB_eval_poly_gen (by omega) hm ht_lo hB_pos
        tb_r10 (kpAdd tb_r10 tb_Q0) tb_tn1 tb_td1 (kpConst 0) (kpConst 1)
        ((r : ℝ) - 10) ((m : ℝ) - (r : ℝ)) (t - 164 / 100) 0 hP0 hQ0 hA0 le_rfl
        2 1 (by norm_num) (by norm_num) true true r10_reg1_mger_trap_cert
        (by simp [tb_r10, tb_P0]) (by simp [tb_r10, tb_P0, tb_Q0]) (by simp [tb_td1])
        (by simp [tb_tn1, tb_td1, tb_A]; ring) (by simp) (by simp; exact h0B)
        hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
    · refine thmB_eval_poly_gen (by omega) hm ht_lo hB_pos
        tb_r10 (kpAdd tb_r10 tb_Q0) tb_tn1 tb_td1 (kpConst 0) (kpConst 1)
        ((r : ℝ) - 10) ((m : ℝ) - (r : ℝ)) (t - 164 / 100) 0 hP0 hQ0 hA0 le_rfl
        2 1 (by norm_num) (by norm_num) false true r10_reg1_mger_jens_cert
        (by simp [tb_r10, tb_P0]) (by simp [tb_r10, tb_P0, tb_Q0]) (by simp [tb_td1])
        (by simp [tb_tn1, tb_td1, tb_A]; ring) (by simp) (by simp; exact h0B)
        hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
  · push Not at hmr
    have hw1_eq : w1 = rR0 + 2 * (rR0 + 2) / (rR0 + 4) := by
      dsimp [w1]; rw [hK_eq]; norm_num
    dsimp [lf]
    rw [hw1_eq]
    rcases lt_or_ge (m : ℝ) (rR0 + 2 * (rR0 + 2) / (rR0 + 4)) with hwm | hwm
    · exact thmB_eval_uzt_gt_reg1 hr10 hm hmr ht164 ht_lo h1B r10_reg1_mltr_uzt_cert hrR0_gt1 hwm
    · exact thmB_reg1_mltr_analytic hr10 hm hmr ht164 ht_lo h1B hrR0_gt1 hwm

end TheoremBCertHelpers

section TheoremBFinalAssembly

private lemma eval_r10_offset_0 {r m : ℕ} (h1 : 2 * r ≤ m) (h2 : m ≤ 2 * r + 4) (x1 x2 x3 : ℝ) :
    (r10_offset_m (m - 2 * r)).eval ((r : ℝ) - 10) x1 x2 x3 = (m : ℝ) := by
  have hk : m - 2 * r < 5 := by omega
  simp only [r10_offset_m, hk, ↓reduceIte, eval_kpAdd, eval_kpScale, eval_kpConst, tb_r10, tb_P0, eval_kpV0,
    Int.cast_ofNat, Int.cast_natCast]
  have hsub : ((m - 2 * r : ℕ) : ℝ) = (m : ℝ) - 2 * (r : ℝ) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hsub]; ring

private lemma eval_r10_offset_1 {r m : ℕ} (h1 : r + 1 ≤ m) (h2 : m ≤ r + 4) (x1 x2 x3 : ℝ) :
    (r10_offset_m (m - r + 4)).eval ((r : ℝ) - 10) x1 x2 x3 = (m : ℝ) := by
  have hk1 : ¬(m - r + 4 < 5) := by omega
  have hk2 : m - r + 4 < 9 := by omega
  simp only [r10_offset_m, hk1, hk2, ↓reduceIte, eval_kpAdd, eval_kpConst, tb_r10, tb_P0, eval_kpV0,
    Int.cast_ofNat]
  have heq : ((m - r + 4 : ℕ) : ℤ) - 4 = ((m - r : ℕ) : ℤ) := by omega
  rw [heq]
  have hsub : (((m - r : ℕ) : ℤ) : ℝ) = (m : ℝ) - (r : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega)]
  rw [hsub]; ring

private lemma eval_r10_offset_2 {r m : ℕ} (h1 : 3 * r - 4 ≤ m) (h2 : m ≤ 3 * r - 1) (hr10 : 10 ≤ r) (x1 x2 x3 : ℝ) :
    (r10_offset_m (3 * r - m + 8)).eval ((r : ℝ) - 10) x1 x2 x3 = (m : ℝ) := by
  have hk1 : ¬(3 * r - m + 8 < 5) := by omega
  have hk2 : ¬(3 * r - m + 8 < 9) := by omega
  have hk3 : 3 * r - m + 8 < 13 := by omega
  simp only [r10_offset_m, hk1, hk2, hk3, ↓reduceIte, eval_kpSub, eval_kpAdd, eval_kpScale, eval_kpConst,
    tb_r10, tb_P0, eval_kpV0, Int.cast_ofNat]
  have heq : ((3 * r - m + 8 : ℕ) : ℤ) - 8 = ((3 * r - m : ℕ) : ℤ) := by omega
  rw [heq]
  have hsub : (((3 * r - m : ℕ) : ℤ) : ℝ) = 3 * (r : ℝ) - (m : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hsub]; ring

private lemma eval_r10_offset_3 {r m : ℕ} (h1 : 2 * r - 4 ≤ m) (h2 : m ≤ 2 * r - 1) (hr10 : 10 ≤ r) (x1 x2 x3 : ℝ) :
    (r10_offset_m (2 * r - m + 12)).eval ((r : ℝ) - 10) x1 x2 x3 = (m : ℝ) := by
  have hk1 : ¬(2 * r - m + 12 < 5) := by omega
  have hk2 : ¬(2 * r - m + 12 < 9) := by omega
  have hk3 : ¬(2 * r - m + 12 < 13) := by omega
  simp only [r10_offset_m, hk1, hk2, hk3, ↓reduceIte, eval_kpSub, eval_kpAdd, eval_kpScale, eval_kpConst,
    tb_r10, tb_P0, eval_kpV0, Int.cast_ofNat]
  have heq : ((2 * r - m + 12 : ℕ) : ℤ) - 12 = ((2 * r - m : ℕ) : ℤ) := by omega
  rw [heq]
  have hsub : (((2 * r - m : ℕ) : ℤ) : ℝ) = 2 * (r : ℝ) - (m : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hsub]; ring

private lemma eval_tb_r12_m12 {r m : ℕ} (h1 : r + 5 ≤ m) (h2 : m ≤ 2 * r - 5) (x2 x3 : ℝ) :
    tb_r_12.eval ((2 * (r : ℝ) - (m : ℝ) - 5)) ((m : ℝ) - (r : ℝ) - 5) x2 x3 = (r : ℝ) ∧
    tb_m_12.eval ((2 * (r : ℝ) - (m : ℝ) - 5)) ((m : ℝ) - (r : ℝ) - 5) x2 x3 = (m : ℝ) := by
  simp only [tb_r_12, tb_m_12, tb_P5, tb_Q4, tb_P0, tb_Q0, eval_kpAdd, eval_kpScale, eval_kpConst,
    eval_kpV0, eval_kpV1, Int.cast_ofNat]
  constructor <;> ring

private lemma eval_tb_r23_m23 {r m : ℕ} (h1 : 2 * r + 5 ≤ m) (h2 : m ≤ 3 * r - 5) (x2 x3 : ℝ) :
    tb_r_23.eval ((3 * (r : ℝ) - (m : ℝ) - 5)) ((m : ℝ) - 2 * (r : ℝ) - 5) x2 x3 = (r : ℝ) ∧
    tb_m_23.eval ((3 * (r : ℝ) - (m : ℝ) - 5)) ((m : ℝ) - 2 * (r : ℝ) - 5) x2 x3 = (m : ℝ) := by
  simp only [tb_r_23, tb_m_23, tb_P5, tb_Q5, tb_P0, tb_Q0, eval_kpAdd, eval_kpScale, eval_kpConst,
    eval_kpV0, eval_kpV1, Int.cast_ofNat]
  constructor <;> ring

private lemma thmB_reg2_r10_prod {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht1 : 1 ≤ t) (ht164 : t < 164 / 100) (ht_lo : (r : ℝ) / (m : ℝ) < t)
    (h164B : (164 : ℝ) / 100 / t ≤ B)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have ht_pos : 0 < t := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) h164B
  have hK_eq : kkK r = (2 : ℤ) / (1 : ℤ) := by
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp [kkK]
  have ht164le : t ≤ 164 / 100 := ht164.le
  set T0 := (164 : ℝ) / 100 - t; set T1 := t - 1
  have hT0 : 0 ≤ T0 := sub_nonneg.mpr ht164le
  have hT1 : 0 ≤ T1 := sub_nonneg.mpr ht1
  rcases lt_trichotomy m r with hmr | hmr_eq | hrm
  · have hw1_eq : w1 = rR0 + 2 * (rR0 + 2) / (rR0 + 4) := by
      dsimp [w1]; rw [hK_eq]; norm_num
    dsimp [lf]
    rw [hw1_eq]
    rcases lt_or_ge (m : ℝ) (rR0 + 2 * (rR0 + 2) / (rR0 + 4)) with hwm | hwm
    · exact thmB_eval_uzt_gt_reg2 hr10 hm hmr ht1 ht164le ht_lo h164B r10_reg2_mltr_gt_cert hrR0_gt1 hwm
    · exact thmB_eval_uzt_le_reg2 hr10 hm hmr ht1 ht164le ht_lo h164B r10_reg2_mltr_le_cert hrR0_gt1 hwm
  · subst m
    have ht_lo_eq := thmB_rR0_gt_one_imp_t_eq (by omega) ht1 hrR0_gt1
    set tlo := 1 + 2 / ((r : ℝ) * ((r : ℝ) + 1))
    have hP0 : (0 : ℝ) ≤ (r : ℝ) - 10 := sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))
    have hA0 : 0 ≤ 164 / 100 - t := hT0
    have hB0 : 0 ≤ t - tlo := sub_nonneg.mpr ht_lo_eq
    have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
    have hgap : 0 < 64 / 100 - 2 / ((r : ℝ) * ((r : ℝ) + 1)) := by
      have h1 : 2 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ 2 / 110 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
      linarith
    have htd_pos : 0 < tb_td_meq.eval ((r : ℝ) - 10) 0 (164 / 100 - t) (t - tlo) := by
      simp only [tb_td_meq, tb_AB, tb_rr1, tb_r10, tb_P0, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale,
        eval_kpConst, eval_kpV0, eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_one]
      have h_id : 100 * (((r : ℝ) - 10 + 10) * ((r : ℝ) - 10 + 10 + 1)) * (164 / 100 - t + (t - tlo)) =
          100 * ((r : ℝ) * ((r : ℝ) + 1)) * (64 / 100 - 2 / ((r : ℝ) * ((r : ℝ) + 1))) := by
        dsimp [tlo]; ring
      rw [h_id]; positivity
    have hteq : tb_tn_meq.eval ((r : ℝ) - 10) 0 (164 / 100 - t) (t - tlo) /
        tb_td_meq.eval ((r : ℝ) - 10) 0 (164 / 100 - t) (t - tlo) = t := by
      simp only [tb_tn_meq, tb_td_meq, tb_AB, tb_rr1, tb_r10, tb_P0, tb_A, tb_B, eval_kpMul, eval_kpAdd,
        eval_kpScale, eval_kpConst, eval_kpV0, eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_one]
      have hne1 : (r : ℝ) * ((r : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : 64 / 100 - 2 / ((r : ℝ) * ((r : ℝ) + 1)) ≠ 0 := hgap.ne'
      have hrr : ((r : ℝ) - 10 + 10) * ((r : ℝ) - 10 + 10 + 1) = (r : ℝ) * ((r : ℝ) + 1) := by ring
      have hsum : 164 / 100 - t + (t - tlo) = 64 / 100 - 2 / ((r : ℝ) * ((r : ℝ) + 1)) := by
        dsimp [tlo]; ring
      rw [hrr, hsum]
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hne1) hne2)]
      dsimp [tlo]; field_simp [hne1]; ring
    rcases le_total w1 (r : ℝ) with hwm | hwm
    · exact thmB_eval_bern1 (by omega) hm ht_lo h164B tb_r10 tb_r10 tb_tn_meq tb_td_meq
        ((r : ℝ) - 10) 0 (164 / 100 - t) (t - tlo) hP0 le_rfl hA0 hB0 2 1 (by norm_num) (by norm_num) true
        r10_reg2_meq_flast_cert (by simp [tb_r10, tb_P0]) (by simp [tb_r10, tb_P0]) htd_pos hteq hK_eq hrR0_gt1
        (by simpa [p, rR0, w1] using hwm)
    · exact thmB_eval_bern1 (by omega) hm ht_lo h164B tb_r10 tb_r10 tb_tn_meq tb_td_meq
        ((r : ℝ) - 10) 0 (164 / 100 - t) (t - tlo) hP0 le_rfl hA0 hB0 2 1 (by norm_num) (by norm_num) false
        r10_reg2_meq_ffirst_cert (by simp [tb_r10, tb_P0]) (by simp [tb_r10, tb_P0]) htd_pos hteq hK_eq hrR0_gt1
        (by simpa [p, rR0, w1] using hwm)
  · have h_eval_gen : ∀ (rp mp : PolyExpr) (x0 x1 : ℝ), 0 ≤ x0 → 0 ≤ x1 →
        rp.eval x0 x1 T0 T1 = (r : ℝ) → mp.eval x0 x1 T0 T1 = (m : ℝ) →
        (∀ is_t, (thmB_poly rp mp tb_tn2 tb_td2 tb_rn2 tb_rd2 2 1 is_t false).checkKron = true) →
        (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
      intro rp mp x0 x1 hx0 hx1 her hem hcerts
      have htd_p : 0 < tb_td2.eval x0 x1 T0 T1 := by
        simp [tb_td2, tb_AB, tb_A, tb_B]; dsimp [T0, T1]; norm_num
      have hteq_p : tb_tn2.eval x0 x1 T0 T1 / tb_td2.eval x0 x1 T0 T1 = t := by
        simp only [tb_tn2, tb_td2, tb_AB, tb_A, tb_B, eval_kpAdd, eval_kpScale, eval_kpV2, eval_kpV3, Int.cast_ofNat]
        dsimp only [T0, T1]
        rw [show (100 : ℝ) * (164 / 100 - t) + 164 * (t - 1) = 64 * t by ring,
            show (100 : ℝ) * (164 / 100 - t + (t - 1)) = 64 by ring]
        field_simp
      have hrd_p : 0 < tb_rd2.eval x0 x1 T0 T1 := by
        simp [tb_rd2, tb_A, tb_B]; dsimp [T0, T1]; linarith
      have hlog_p : tb_rn2.eval x0 x1 T0 T1 / tb_rd2.eval x0 x1 T0 T1 ≤ Real.log B := by
        have h := thmB_reg2_logB ht1 ht164le h164B
        refine le_trans (le_of_eq ?_) h
        simp only [tb_rn2, tb_rd2, tb_A, tb_B, eval_kpAdd, eval_kpScale, eval_kpV2, eval_kpV3, Int.cast_ofNat]
        dsimp only [T0, T1]
        have hnum : (16 : ℝ) * (164 / 100 - t) = 16 * ((164 / 100 - t) / (64 / 100)) * (64 / 100) := by ring
        have hden : (33 : ℝ) * (164 / 100 - t) + 41 * (t - 1) =
            (33 * ((164 / 100 - t) / (64 / 100)) + 41 * ((t - 1) / (64 / 100))) * (64 / 100) := by ring
        rw [hnum, hden, mul_div_mul_right _ _ (by norm_num : (64 : ℝ) / 100 ≠ 0)]
      rcases le_total (m : ℝ) w1 with hwm | hwm
      · exact thmB_eval_poly_gen (by omega) hm ht_lo hB_pos rp mp tb_tn2 tb_td2 tb_rn2 tb_rd2
          x0 x1 T0 T1 hx0 hx1 hT0 hT1 2 1 (by norm_num) (by norm_num) true false (hcerts true)
          her hem htd_p hteq_p hrd_p hlog_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
      · exact thmB_eval_poly_gen (by omega) hm ht_lo hB_pos rp mp tb_tn2 tb_td2 tb_rn2 tb_rd2
          x0 x1 T0 T1 hx0 hx1 hT0 hT1 2 1 (by norm_num) (by norm_num) false false (hcerts false)
          her hem htd_p hteq_p hrd_p hlog_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
    by_cases hm3r : 3 * r ≤ m
    · refine h_eval_gen tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) ((r : ℝ) - 10) ((m : ℝ) - 3 * (r : ℝ))
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r)))
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 3 * r ≤ m)))
        (by simp [tb_r10, tb_P0]) (by simp [tb_r10, tb_P0, tb_Q0]) ?_
      intro is_t; cases is_t <;> [exact r10_reg2_m3r_jens_cert; exact r10_reg2_m3r_trap_cert]
    · by_cases hm2r : m < 2 * r
      · by_cases hm4 : m ≤ r + 4
        · exact h_eval_gen tb_r10 (r10_offset_m (m - r + 4)) ((r : ℝ) - 10) 0
            (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
            (eval_r10_offset_1 (by omega) hm4 0 T0 T1)
            (fun b => r10_reg2_offset_cert (by omega) b)
        · by_cases hm5 : m ≤ 2 * r - 5
          · exact h_eval_gen tb_r_12 tb_m_12 (2 * (r : ℝ) - (m : ℝ) - 5) ((m : ℝ) - (r : ℝ) - 5)
              (by linarith [show (m : ℝ) + 5 ≤ 2 * (r : ℝ) by exact_mod_cast (by omega : m + 5 ≤ 2 * r)])
              (by linarith [show (r : ℝ) + 5 ≤ (m : ℝ) by exact_mod_cast (by omega : r + 5 ≤ m)])
              (eval_tb_r12_m12 (by omega) hm5 T0 T1).1 (eval_tb_r12_m12 (by omega) hm5 T0 T1).2
              (fun is_t => by cases is_t <;> [exact r10_reg2_r12r_jens_cert; exact r10_reg2_r12r_trap_cert])
          · exact h_eval_gen tb_r10 (r10_offset_m (2 * r - m + 12)) ((r : ℝ) - 10) 0
              (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
              (eval_r10_offset_3 (by omega) (by omega) hr10 0 T0 T1)
              (fun b => r10_reg2_offset_cert (by omega) b)
      · by_cases hm24 : m ≤ 2 * r + 4
        · exact h_eval_gen tb_r10 (r10_offset_m (m - 2 * r)) ((r : ℝ) - 10) 0
            (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
            (eval_r10_offset_0 (by omega) hm24 0 T0 T1)
            (fun b => r10_reg2_offset_cert (by omega) b)
        · by_cases hm35 : m ≤ 3 * r - 5
          · exact h_eval_gen tb_r_23 tb_m_23 (3 * (r : ℝ) - (m : ℝ) - 5) ((m : ℝ) - 2 * (r : ℝ) - 5)
              (by linarith [show (m : ℝ) + 5 ≤ 3 * (r : ℝ) by exact_mod_cast (by omega : m + 5 ≤ 3 * r)])
              (by linarith [show 2 * (r : ℝ) + 5 ≤ (m : ℝ) by exact_mod_cast (by omega : 2 * r + 5 ≤ m)])
              (eval_tb_r23_m23 (by omega) hm35 T0 T1).1 (eval_tb_r23_m23 (by omega) hm35 T0 T1).2
              (fun is_t => by cases is_t <;> [exact r10_reg2_2r3r_jens_cert; exact r10_reg2_2r3r_trap_cert])
          · exact h_eval_gen tb_r10 (r10_offset_m (3 * r - m + 8)) ((r : ℝ) - 10) 0
              (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
              (eval_r10_offset_2 (by omega) (by omega) hr10 0 T0 T1)
              (fun b => r10_reg2_offset_cert (by omega) b)

private lemma thmB_reg3_r10_prod {r m : ℕ} (hr10 : 10 ≤ r) (hm : 1 ≤ m) {t B : ℝ}
    (ht1 : t < 1) (ht_lo : (r : ℝ) / (m : ℝ) < t)
    (h164B : (164 : ℝ) / 100 / t ≤ B) (hpowB : (1 / t) ^ (m + r - 1) ≤ B)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrm : r < m := by
    have h1 : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    have : (r : ℝ) < (m : ℝ) := by nlinarith
    exact_mod_cast this
  have ht_pos : 0 < t := lt_trans (div_pos (by positivity) hm_pos) ht_lo
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) h164B
  have hK_eq : kkK r = (2 : ℤ) / (1 : ℤ) := by
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | simp [kkK]
  set tc : ℝ := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)
  have h4r1_pos : (0 : ℝ) < 4 * (r : ℝ) + 1 := by positivity
  rcases le_or_gt tc t with htc | htc
  · -- Reg 3 [t_cut_r, 1)
    set A0 : ℝ := 1 - t; set B0 : ℝ := t - tc
    have hA0 : 0 ≤ A0 := sub_nonneg.mpr ht1.le
    have hB0 : 0 ≤ B0 := sub_nonneg.mpr htc
    have h_eval_tc : ∀ (rp mp : PolyExpr) (x0 x1 : ℝ), 0 ≤ x0 → 0 ≤ x1 →
        rp.eval x0 x1 A0 B0 = (r : ℝ) → mp.eval x0 x1 A0 B0 = (m : ℝ) →
        (∀ is_t, (thmB_poly rp mp (tb_tn_tc rp) (tb_td_tc rp) (tb_rn_tc rp) (tb_rd_tc rp) 2 1 is_t false).checkKron = true) →
        (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
      intro rp mp x0 x1 hx0 hx1 her hem hcerts
      have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
      have hsum : A0 + B0 = 2 / (4 * (r : ℝ) + 1) := by dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
      have htd_p : 0 < (tb_td_tc rp).eval x0 x1 A0 B0 := by
        simp only [tb_td_tc, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst, eval_kpV2, eval_kpV3,
          her, Int.cast_ofNat]
        rw [hsum]; positivity
      have hteq_p : (tb_tn_tc rp).eval x0 x1 A0 B0 / (tb_td_tc rp).eval x0 x1 A0 B0 = t := by
        simp only [tb_tn_tc, tb_td_tc, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpSub, eval_kpScale,
          eval_kpConst, eval_kpV2, eval_kpV3, her, Int.cast_ofNat]
        rw [hsum]; dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
      have hrd_p : 0 < (tb_rd_tc rp).eval x0 x1 A0 B0 := by
        simp only [tb_rd_tc, tb_dlt_tc, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst, eval_kpV2, eval_kpV3,
          her, Int.cast_ofNat, Int.cast_one]
        have hlt : 0 < 4 * (r : ℝ) * A0 + (4 * (r : ℝ) + 1) * B0 := by
          have hpos : 0 < A0 + B0 := by rw [hsum]; positivity
          nlinarith [hpos, hA0, hB0, h4r1_pos, hr10']
        linarith
      have hlog_p : (tb_rn_tc rp).eval x0 x1 A0 B0 / (tb_rd_tc rp).eval x0 x1 A0 B0 ≤ Real.log B := by
        have h := thmB_reg3tc_logB (by omega) htc ht1 h164B
        refine le_trans (le_of_eq ?_) h
        simp only [tb_rn_tc, tb_rd_tc, tb_dlt_tc, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst,
          eval_kpV2, eval_kpV3, her, Int.cast_ofNat, Int.cast_one]
        have hdlt_eq : 4 * ((r : ℝ) * A0) + (4 * (r : ℝ) + 1) * B0 = 1 + t := by
          dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
        have hdlt_eq2 : 4 * (r : ℝ) * ((1 - t) / (2 / (4 * (r : ℝ) + 1))) +
            (4 * (r : ℝ) + 1) * ((t - (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)) / (2 / (4 * (r : ℝ) + 1))) =
            (4 * (r : ℝ) + 1) * (1 + t) / 2 := by
          field_simp [h4r1_pos.ne']; ring
        rw [hdlt_eq, hdlt_eq2]
        have hA0_eq : A0 = 1 - t := rfl
        rw [hA0_eq]
        field_simp [h4r1_pos.ne', (by positivity : 1 + t ≠ 0)]
      rcases le_total (m : ℝ) w1 with hwm | hwm
      · exact thmB_eval_poly_gen (by omega) hm ht_lo hB_pos rp mp (tb_tn_tc rp) (tb_td_tc rp)
          (tb_rn_tc rp) (tb_rd_tc rp) x0 x1 A0 B0 hx0 hx1 hA0 hB0 2 1 (by norm_num) (by norm_num)
          true false (hcerts true) her hem htd_p hteq_p hrd_p hlog_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
      · exact thmB_eval_poly_gen (by omega) hm ht_lo hB_pos rp mp (tb_tn_tc rp) (tb_td_tc rp)
          (tb_rn_tc rp) (tb_rd_tc rp) x0 x1 A0 B0 hx0 hx1 hA0 hB0 2 1 (by norm_num) (by norm_num)
          false false (hcerts false) her hem htd_p hteq_p hrd_p hlog_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
    by_cases hm3r : 3 * r ≤ m
    · refine h_eval_tc tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) ((r : ℝ) - 10) ((m : ℝ) - 3 * (r : ℝ))
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r)))
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 3 * r ≤ m)))
        (by simp [tb_r10, tb_P0]) (by simp [tb_r10, tb_P0, tb_Q0])
        (fun is_t => by cases is_t <;> [exact r10_reg3tc_m3r_jens_cert; exact r10_reg3tc_m3r_trap_cert])
    · by_cases hm2r : m < 2 * r
      · by_cases hm4 : m ≤ r + 4
        · exact h_eval_tc tb_r10 (r10_offset_m (m - r + 4)) ((r : ℝ) - 10) 0
            (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
            (eval_r10_offset_1 (by omega) hm4 0 A0 B0)
            (fun b => r10_reg3tc_offset_cert (by omega) b)
        · by_cases hm5 : m ≤ 2 * r - 5
          · exact h_eval_tc tb_r_12 tb_m_12 (2 * (r : ℝ) - (m : ℝ) - 5) ((m : ℝ) - (r : ℝ) - 5)
              (by linarith [show (m : ℝ) + 5 ≤ 2 * (r : ℝ) by exact_mod_cast (by omega : m + 5 ≤ 2 * r)])
              (by linarith [show (r : ℝ) + 5 ≤ (m : ℝ) by exact_mod_cast (by omega : r + 5 ≤ m)])
              (eval_tb_r12_m12 (by omega) hm5 A0 B0).1 (eval_tb_r12_m12 (by omega) hm5 A0 B0).2
              (fun is_t => by cases is_t <;> [exact r10_reg3tc_r12r_jens_cert; exact r10_reg3tc_r12r_trap_cert])
          · exact h_eval_tc tb_r10 (r10_offset_m (2 * r - m + 12)) ((r : ℝ) - 10) 0
              (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
              (eval_r10_offset_3 (by omega) (by omega) hr10 0 A0 B0)
              (fun b => r10_reg3tc_offset_cert (by omega) b)
      · by_cases hm24 : m ≤ 2 * r + 4
        · exact h_eval_tc tb_r10 (r10_offset_m (m - 2 * r)) ((r : ℝ) - 10) 0
            (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
            (eval_r10_offset_0 (by omega) hm24 0 A0 B0)
            (fun b => r10_reg3tc_offset_cert (by omega) b)
        · by_cases hm35 : m ≤ 3 * r - 5
          · exact h_eval_tc tb_r_23 tb_m_23 (3 * (r : ℝ) - (m : ℝ) - 5) ((m : ℝ) - 2 * (r : ℝ) - 5)
              (by linarith [show (m : ℝ) + 5 ≤ 3 * (r : ℝ) by exact_mod_cast (by omega : m + 5 ≤ 3 * r)])
              (by linarith [show 2 * (r : ℝ) + 5 ≤ (m : ℝ) by exact_mod_cast (by omega : 2 * r + 5 ≤ m)])
              (eval_tb_r23_m23 (by omega) hm35 A0 B0).1 (eval_tb_r23_m23 (by omega) hm35 A0 B0).2
              (fun is_t => by cases is_t <;> [exact r10_reg3tc_2r3r_jens_cert; exact r10_reg3tc_2r3r_trap_cert])
          · exact h_eval_tc tb_r10 (r10_offset_m (3 * r - m + 8)) ((r : ℝ) - 10) 0
              (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0])
              (eval_r10_offset_2 (by omega) (by omega) hr10 0 A0 B0)
              (fun b => r10_reg3tc_offset_cert (by omega) b)
  · -- t < tc
    have hw_le_m : w1 ≤ (m : ℝ) := by
      have := thmB_w1_le_m_of_le_tcut (by omega) hrm ht_lo htc.le (kkK_nonneg r) (kkK_le_two r)
      simpa [p, rR0, w1] using this
    by_cases h43 : 4 * r < 3 * m
    · by_cases h34 : t ≤ 3 / 4
      · exact thmB_reg3_lt34_analytic (by omega) hm h43 ht_lo h34 hpowB (kkK_nonneg r) (kkK_le_two r)
          (fun hr9 => by omega) hrR0_gt1 (by simpa [p, rR0] using hw_le_m)
      · push Not at h34
        set A0 : ℝ := tc - t; set B0 : ℝ := t - 3 / 4
        have hA0 : 0 ≤ A0 := sub_nonneg.mpr htc.le
        have hB0 : 0 ≤ B0 := sub_nonneg.mpr h34.le
        have hr10' : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
        have h4r7_pos : 0 < 4 * (r : ℝ) - 7 := by linarith
        have hsum : A0 + B0 = (4 * (r : ℝ) - 7) / (4 * (4 * (r : ℝ) + 1)) := by
          dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
        have h_eval_34 : ∀ (rp mp : PolyExpr) (x0 x1 : ℝ), 0 ≤ x0 → 0 ≤ x1 →
            rp.eval x0 x1 A0 B0 = (r : ℝ) → mp.eval x0 x1 A0 B0 = (m : ℝ) →
            (thmB_poly rp mp (tb_tn_34 rp) (tb_td_34 rp) (tb_rn_34 rp mp) (tb_rd_34 rp) 2 1 false false).checkKron = true →
            (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
          intro rp mp x0 x1 hx0 hx1 her hem hcert
          have htd_p : 0 < (tb_td_34 rp).eval x0 x1 A0 B0 := by
            simp only [tb_td_34, tb_AB, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd, eval_kpConst, eval_kpV2, eval_kpV3,
              her, Int.cast_ofNat]
            rw [hsum]; positivity
          have hteq_p : (tb_tn_34 rp).eval x0 x1 A0 B0 / (tb_td_34 rp).eval x0 x1 A0 B0 = t := by
            simp only [tb_tn_34, tb_td_34, tb_AB, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd, eval_kpSub,
              eval_kpConst, eval_kpV2, eval_kpV3, her, Int.cast_ofNat]
            rw [hsum]; dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne', h4r7_pos.ne']; ring
          have hrd_p : 0 < (tb_rd_34 rp).eval x0 x1 A0 B0 := by
            simp only [tb_rd_34, tb_A, tb_B, eval_kpAdd, eval_kpScale, eval_kpMul, eval_kpConst, eval_kpV2, eval_kpV3,
              her, Int.cast_ofNat, Int.cast_one]
            have hpos : 0 < A0 + B0 := by rw [hsum]; positivity
            nlinarith [hpos, hA0, hB0, h4r1_pos, hr10']
          have hlog_p : (tb_rn_34 rp mp).eval x0 x1 A0 B0 / (tb_rd_34 rp).eval x0 x1 A0 B0 ≤ Real.log B := by
            have h := thmB_reg3_34_logB (by omega) hm h34.le htc.le hpowB
            refine le_trans (le_of_eq ?_) h
            simp only [tb_rn_34, tb_rd_34, tb_A, tb_B, eval_kpAdd, eval_kpSub, eval_kpScale, eval_kpMul,
              eval_kpConst, eval_kpV2, eval_kpV3, her, hem, Int.cast_ofNat, Int.cast_one]
            set D := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4
            have hD_pos : 0 < D := by
              dsimp [D]
              have heq : (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4 =
                  (4 * (r : ℝ) - 7) / (4 * (4 * (r : ℝ) + 1)) := by
                field_simp [h4r1_pos.ne']; ring
              rw [heq]; positivity
            have hAv : ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4) = A0 / D := rfl
            have hBv : (t - 3 / 4) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4) = B0 / D := rfl
            rw [hAv, hBv]
            have hnum_D : 2 * ((m : ℝ) + (r : ℝ) - 1) * ((4 * (r : ℝ) + 1) * (A0 / D) + 8 * (B0 / D)) =
                (2 * ((m : ℝ) + (r : ℝ) - 1) * ((4 * (r : ℝ) + 1) * A0 + 8 * B0)) / D := by ring
            have hden_D : 7 * (4 * (r : ℝ) + 1) * (A0 / D) + 32 * (r : ℝ) * (B0 / D) =
                (7 * (4 * (r : ℝ) + 1) * A0 + 32 * (r : ℝ) * B0) / D := by ring
            rw [hnum_D, hden_D, div_div_div_cancel_right₀ hD_pos.ne']
            ring_nf
          exact thmB_eval_poly_gen (by omega) hm ht_lo hB_pos rp mp (tb_tn_34 rp) (tb_td_34 rp)
            (tb_rn_34 rp mp) (tb_rd_34 rp) x0 x1 A0 B0 hx0 hx1 hA0 hB0 2 1 (by norm_num) (by norm_num)
            false false hcert her hem htd_p hteq_p hrd_p hlog_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hw_le_m)
        by_cases hm3r : 3 * r ≤ m
        · exact h_eval_34 tb_r10 (kpAdd (kpScale 3 tb_r10) tb_Q0) ((r : ℝ) - 10) ((m : ℝ) - 3 * (r : ℝ))
            (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r)))
            (sub_nonneg.mpr (by exact_mod_cast (by omega : 3 * r ≤ m)))
            (by simp [tb_r10, tb_P0]) (by simp [tb_r10, tb_P0, tb_Q0]) r10_reg3_34_m3r_cert
        · by_cases hm2r : m < 2 * r
          · by_cases hm25 : 2 * r - 5 ≤ m
            · set k := 2 * r - m
              have hk6 : k < 6 := by dsimp [k]; omega
              have hr_ge_max : max 10 ((3 * k + 2) / 2) ≤ r := by dsimp [k]; omega
              have hmax_z : max (10 : ℤ) ((3 * (k : ℤ) + 2) / 2) = ((max 10 ((3 * k + 2) / 2) : ℕ) : ℤ) := by omega
              have hmax_cast : ((max (10 : ℤ) ((3 * (k : ℤ) + 2) / 2) : ℤ) : ℝ) = ((max 10 ((3 * k + 2) / 2) : ℕ) : ℝ) := by
                rw [hmax_z, Int.cast_natCast]
              refine h_eval_34 (tb_r_pfix k) (kpSub (kpScale 2 (tb_r_pfix k)) (kpConst k))
                ((r : ℝ) - (max 10 ((3 * k + 2) / 2) : ℕ)) 0
                (sub_nonneg.mpr (by exact_mod_cast hr_ge_max)) le_rfl ?_ ?_
                (r10_reg3_34_pfix_cert hk6)
              · simp only [tb_r_pfix, tb_P0, eval_kpAdd, eval_kpConst, eval_kpV0]
                rw [hmax_cast]; ring
              · simp only [tb_r_pfix, tb_P0, eval_kpSub, eval_kpScale, eval_kpAdd, eval_kpConst, eval_kpV0,
                  Int.cast_natCast]
                rw [hmax_cast]
                dsimp [k]
                have hsub : ((2 * r - m : ℕ) : ℝ) = 2 * (r : ℝ) - (m : ℝ) := by
                  rw [Nat.cast_sub (by omega)]; push_cast; rfl
                rw [hsub]; ring
            · by_cases hq1 : 3 * m - 4 * r = 1
              · refine h_eval_34 tb_r_q1 tb_m_q1 (((r - 11) / 3 : ℕ) : ℝ) 0 (by positivity) le_rfl ?_ ?_
                  r10_reg3_34_q1_cert
                · simp only [tb_r_q1, tb_P0, eval_kpAdd, eval_kpScale, eval_kpConst, eval_kpV0, Int.cast_ofNat]
                  have hdiv : 3 * ((r - 11) / 3) = r - 11 := by omega
                  have hcast : 3 * (((r - 11) / 3 : ℕ) : ℝ) = (r : ℝ) - 11 := by
                    have h1 : ((3 * ((r - 11) / 3) : ℕ) : ℝ) = ((r - 11 : ℕ) : ℝ) := by exact_mod_cast hdiv
                    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h1; push_cast at h1 ⊢; linarith
                  linarith
                · simp only [tb_m_q1, tb_P0, eval_kpAdd, eval_kpScale, eval_kpConst, eval_kpV0, Int.cast_ofNat]
                  have hdiv : 3 * ((r - 11) / 3) = r - 11 := by omega
                  have hcast : 3 * (((r - 11) / 3 : ℕ) : ℝ) = (r : ℝ) - 11 := by
                    have h1 : ((3 * ((r - 11) / 3) : ℕ) : ℝ) = ((r - 11 : ℕ) : ℝ) := by exact_mod_cast hdiv
                    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h1; push_cast at h1 ⊢; linarith
                  have hm_eq : 3 * (m : ℝ) = 4 * (r : ℝ) + 1 := by exact_mod_cast (by omega : 3 * m = 4 * r + 1)
                  linarith
              · -- s = 6 scale lemma
                have hs6 : 6 ≤ 2 * r - m := by omega
                have hq2 : 2 ≤ 3 * m - 4 * r := by omega
                set x0 : ℝ := ((2 * r - m - 6 : ℕ) : ℝ)
                set x1 : ℝ := ((3 * m - 4 * r - 2 : ℕ) : ℝ)
                have hx0_eq : x0 = 2 * (r : ℝ) - (m : ℝ) - 6 := by
                  dsimp [x0]; rw [Nat.cast_sub hs6, Nat.cast_sub (by omega : m ≤ 2 * r)]; push_cast; ring
                have hx1_eq : x1 = 3 * (m : ℝ) - 4 * (r : ℝ) - 2 := by
                  dsimp [x1]; rw [Nat.cast_sub hq2, Nat.cast_sub (by omega : 4 * r ≤ 3 * m)]; push_cast; ring
                have her6 : tb_r_s6.eval x0 x1 A0 B0 = 6 * (r : ℝ) := by
                  simp [tb_r_s6, tb_P6, tb_Q2, tb_P0, tb_Q0]; rw [hx0_eq, hx1_eq]; ring
                have hem6 : tb_m_s6.eval x0 x1 A0 B0 = 6 * (m : ℝ) := by
                  simp [tb_m_s6, tb_P6, tb_Q2, tb_P0, tb_Q0]; rw [hx0_eq, hx1_eq]; ring
                have htd6 : 0 < tb_td_s6.eval x0 x1 A0 B0 := by
                  simp only [tb_td_s6, tb_frp1_s6, tb_AB, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd,
                    eval_kpConst, eval_kpV2, eval_kpV3, her6, Int.cast_ofNat]
                  rw [hsum]; positivity
                have hteq6 : tb_tn_s6.eval x0 x1 A0 B0 / tb_td_s6.eval x0 x1 A0 B0 = t := by
                  simp only [tb_tn_s6, tb_td_s6, tb_frp1_s6, tb_frm1_s6, tb_AB, tb_A, tb_B, eval_kpScale,
                    eval_kpMul, eval_kpAdd, eval_kpSub, eval_kpConst, eval_kpV2, eval_kpV3, her6, Int.cast_ofNat]
                  rw [hsum]; dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne', h4r7_pos.ne']; ring
                have hrd6 : 0 < tb_rd_s6.eval x0 x1 A0 B0 := by
                  simp only [tb_rd_s6, tb_frp1_s6, tb_A, tb_B, eval_kpScale, eval_kpAdd, eval_kpMul,
                    eval_kpConst, eval_kpV2, eval_kpV3, her6, Int.cast_ofNat]
                  have hpos : 0 < A0 + B0 := by rw [hsum]; positivity
                  nlinarith [hpos, hA0, hB0, h4r1_pos, hr10']
                have hlog6 : tb_rn_s6.eval x0 x1 A0 B0 / tb_rd_s6.eval x0 x1 A0 B0 ≤ Real.log B := by
                  have h := thmB_reg3_34_logB (by omega) hm h34.le htc.le hpowB
                  refine le_trans (le_of_eq ?_) h
                  simp only [tb_rn_s6, tb_rd_s6, tb_frp1_s6, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd,
                    eval_kpSub, eval_kpConst, eval_kpV2, eval_kpV3, her6, hem6, Int.cast_ofNat]
                  set D := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4
                  have hD_eq : D = (4 * (r : ℝ) - 7) / (4 * (4 * (r : ℝ) + 1)) := by
                    dsimp [D]; field_simp [h4r1_pos.ne']; ring
                  have hD_pos : 0 < D := by rw [hD_eq]; positivity
                  rw [(div_mul_cancel₀ A0 hD_pos.ne').symm, (div_mul_cancel₀ B0 hD_pos.ne').symm]
                  have hden_ne : 7 * (4 * (r : ℝ) + 1) * (A0 / D) + 32 * (r : ℝ) * (B0 / D) ≠ 0 := by
                    have h1 : 0 < A0 / D + B0 / D := by rw [← add_div, div_pos_iff_of_pos_right hD_pos, hsum]; positivity
                    nlinarith [div_nonneg hA0 hD_pos.le, div_nonneg hB0 hD_pos.le]
                  dsimp [D, A0, B0, tc] at hden_ne ⊢
                  field_simp [h4r1_pos.ne', hden_ne]; ring
                exact thmB_eval_poly_s6 (by omega) hm ht_lo hB_pos tb_r_s6 tb_m_s6 tb_tn_s6 tb_td_s6
                  tb_rn_s6 tb_rd_s6 x0 x1 A0 B0 (by positivity) (by positivity) hA0 hB0
                  r10_reg3_34_4r6r_s6_cert her6 hem6 htd6 hteq6 hrd6 hlog6
                  (by simpa using hK_eq) hrR0_gt1 (by simpa [p, rR0] using hw_le_m)
          · by_cases hm24 : m ≤ 2 * r + 4
            · have hk5 : m - 2 * r < 5 := by omega
              refine h_eval_34 tb_r10 (kpAdd (kpScale 2 tb_r10) (kpConst ((m - 2 * r : ℕ) : ℤ))) ((r : ℝ) - 10) 0
                (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0]) ?_ ?_
              · simp only [eval_kpAdd, eval_kpScale, eval_kpConst, tb_r10, tb_P0, eval_kpV0, Int.cast_ofNat, Int.cast_natCast]
                have hsub : ((m - 2 * r : ℕ) : ℝ) = (m : ℝ) - 2 * (r : ℝ) := by
                  rw [Nat.cast_sub (by omega)]; push_cast; ring
                rw [hsub]; ring
              · simpa [r10_offset_m, hk5] using r10_reg3_34_offset_cert (k := m - 2 * r) (by omega)
            · by_cases hm35 : m ≤ 3 * r - 5
              · exact h_eval_34 tb_r_23 tb_m_23 (3 * (r : ℝ) - (m : ℝ) - 5) ((m : ℝ) - 2 * (r : ℝ) - 5)
                  (by linarith [show (m : ℝ) + 5 ≤ 3 * (r : ℝ) by exact_mod_cast (by omega : m + 5 ≤ 3 * r)])
                  (by linarith [show 2 * (r : ℝ) + 5 ≤ (m : ℝ) by exact_mod_cast (by omega : 2 * r + 5 ≤ m)])
                  (eval_tb_r23_m23 (by omega) hm35 A0 B0).1 (eval_tb_r23_m23 (by omega) hm35 A0 B0).2
                  r10_reg3_34_2r3r_cert
              · have hk9 : 3 * r - m + 4 < 9 := by omega
                have hnk5 : ¬(3 * r - m + 4 < 5) := by omega
                refine h_eval_34 tb_r10 (kpSub (kpScale 3 tb_r10) (kpConst ((3 * r - m : ℕ) : ℤ))) ((r : ℝ) - 10) 0
                  (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl (by simp [tb_r10, tb_P0]) ?_ ?_
                · simp only [eval_kpSub, eval_kpAdd, eval_kpScale, eval_kpConst, tb_r10, tb_P0, eval_kpV0,
                    Int.cast_ofNat, Int.cast_natCast]
                  have hsub : ((3 * r - m : ℕ) : ℝ) = 3 * (r : ℝ) - (m : ℝ) := by
                    rw [Nat.cast_sub (by omega)]; push_cast; ring
                  rw [hsub]; ring
                · have hc := r10_reg3_34_offset_cert (k := 3 * r - m + 4) hk9
                  simp only [hnk5, ↓reduceIte, Nat.add_sub_cancel] at hc
                  exact hc
    · -- 3 * m <= 4 * r, t in (r/m, tc)
      push Not at h43
      set A0 : ℝ := tc - t; set B0 : ℝ := t - (r : ℝ) / (m : ℝ)
      have hA0 : 0 ≤ A0 := sub_nonneg.mpr htc.le
      have hB0 : 0 ≤ B0 := sub_nonneg.mpr ht_lo.le
      have h_eval_rm : ∀ (rp mp : PolyExpr) (x0 x1 : ℝ), 0 ≤ x0 → 0 ≤ x1 →
          rp.eval x0 x1 A0 B0 = (r : ℝ) → mp.eval x0 x1 A0 B0 = (m : ℝ) →
          (thmB_h1_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) 5).checkKron = true →
          (thmB_h2_poly rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp) (tb_rn_rm rp mp) (tb_rd_rm rp mp) 2 1).checkKron = true →
          (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
        intro rp mp x0 x1 hx0 hx1 her hem hcert1 hcert2
        have hdiff_rm : (0 : ℝ) < tc - (r : ℝ) / (m : ℝ) := by dsimp [tc]; linarith
        have hsum : A0 + B0 = ((4 * (r : ℝ) - 1) * (m : ℝ) - 4 * (r : ℝ) ^ 2 - (r : ℝ)) / ((m : ℝ) * (4 * (r : ℝ) + 1)) := by
          dsimp [A0, B0, tc]; field_simp [hm_pos.ne', h4r1_pos.ne']; ring
        have hsum_pos : 0 < A0 + B0 := by dsimp [A0, B0]; linarith
        have htd_p : 0 < (tb_td_rm rp mp).eval x0 x1 A0 B0 := by
          simp only [tb_td_rm, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst, eval_kpV2, eval_kpV3,
            her, hem, Int.cast_ofNat, Int.cast_one]
          exact mul_pos (mul_pos hm_pos h4r1_pos) hsum_pos
        have hteq_p : (tb_tn_rm rp mp).eval x0 x1 A0 B0 / (tb_td_rm rp mp).eval x0 x1 A0 B0 = t := by
          simp only [tb_tn_rm, tb_td_rm, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpSub, eval_kpScale,
            eval_kpConst, eval_kpV2, eval_kpV3, her, hem, Int.cast_ofNat, Int.cast_one]
          rw [div_eq_iff (mul_ne_zero (mul_ne_zero hm_pos.ne' h4r1_pos.ne') hsum_pos.ne')]
          dsimp [A0, B0, tc]; field_simp [hm_pos.ne', h4r1_pos.ne']; ring
        have hrd_p : 0 < (tb_rd_rm rp mp).eval x0 x1 A0 B0 := by
          simp only [tb_rd_rm, tb_A, tb_B, eval_kpAdd, eval_kpMul, eval_kpScale, eval_kpConst, eval_kpV2, eval_kpV3,
            her, hem, Int.cast_ofNat, Int.cast_one]
          rcases lt_or_ge 0 A0 with hA | hA
          · positivity
          · have hB : 0 < B0 := by linarith
            positivity
        have hlog_p : (tb_rn_rm rp mp).eval x0 x1 A0 B0 / (tb_rd_rm rp mp).eval x0 x1 A0 B0 ≤ Real.log B := by
          have h := thmB_reg3_rm_logB (by omega) hrm ht_lo htc.le hpowB
          refine le_trans (le_of_eq ?_) h
          simp only [tb_rn_rm, tb_rd_rm, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd, eval_kpSub,
            eval_kpConst, eval_kpV2, eval_kpV3, her, hem, Int.cast_ofNat, Int.cast_one]
          set D := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - (r : ℝ) / (m : ℝ)
          have hAv : ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) / D = A0 / D := rfl
          have hBv : (t - (r : ℝ) / (m : ℝ)) / D = B0 / D := rfl
          rw [hAv, hBv]
          have hnum_D : 2 * ((m : ℝ) + (r : ℝ) - 1) * (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * (A0 / D) + 2 * (m : ℝ) * (B0 / D)) =
              (2 * ((m : ℝ) + (r : ℝ) - 1) * (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * A0 + 2 * (m : ℝ) * B0)) / D := by ring
          have hden_D : ((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * (A0 / D) + 8 * (m : ℝ) * (r : ℝ) * (B0 / D) =
              (((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * A0 + 8 * (m : ℝ) * (r : ℝ) * B0) / D := by ring
          rw [hnum_D, hden_D, div_div_div_cancel_right₀ hdiff_rm.ne']
          ring_nf
        rcases le_or_gt w1 5 with hw5 | hw5
        · have h5m : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 5 ≤ m)
          exact thmB_eval_h1 (by omega) hm ht_lo ht1 hB_pos rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp)
            (tb_rn_rm rp mp) (tb_rd_rm rp mp) x0 x1 A0 B0 hx0 hx1 hA0 hB0 5 hcert1 her hem htd_p hteq_p
            hrd_p hlog_p (kkK_nonneg r) (kkK_le_two r) hrR0_gt1.le ⟨by simpa [p, rR0, w1] using hw5, h5m⟩
        · exact thmB_eval_h2 (by omega) hm ht_lo hB_pos rp mp (tb_tn_rm rp mp) (tb_td_rm rp mp)
            (tb_rn_rm rp mp) (tb_rd_rm rp mp) x0 x1 A0 B0 hx0 hx1 hA0 hB0 2 1 (by norm_num) (by norm_num)
            hcert2 her hem htd_p hteq_p hrd_p hlog_p hK_eq (kkK_le_two r) hrR0_gt1
            (by simpa [p, rR0, w1] using hw5) (by simpa [p, rR0, w1] using hw_le_m)
      by_cases hm_q0 : m = r + 1
      · subst hm_q0
        exact h_eval_rm tb_r_q0 tb_m_q0 ((r : ℝ) - 10) 0 (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ r))) le_rfl
          (by simp [tb_r_q0, tb_r10, tb_P0]) (by simp [tb_m_q0, tb_r10, tb_P0])
          r10_reg3_rm_q0_h1_cert r10_reg3_rm_q0_h2_cert
      · by_cases hp4 : 4 ≤ 4 * r - 3 * m
        · exact h_eval_rm tb_r_34PQ tb_m_34PQ ((4 * r - 3 * m - 4 : ℕ) : ℝ) ((m - r - 2 : ℕ) : ℝ)
            (by positivity) (by positivity)
            (by simp [tb_r_34PQ, tb_P0, tb_Q0]
                have hx0 : ((4 * r - 3 * m - 4 : ℕ) : ℝ) = 4 * (r : ℝ) - 3 * (m : ℝ) - 4 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
                have hx1 : ((m - r - 2 : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) - 2 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
                rw [hx0, hx1]; ring)
            (by simp [tb_m_34PQ, tb_P0, tb_Q0]
                have hx0 : ((4 * r - 3 * m - 4 : ℕ) : ℝ) = 4 * (r : ℝ) - 3 * (m : ℝ) - 4 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
                have hx1 : ((m - r - 2 : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) - 2 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
                rw [hx0, hx1]; ring)
            r10_reg3_rm_PQ_h1_cert r10_reg3_rm_PQ_h2_cert
        · have hp_cases : (4 * r - 3 * m = 0 ∧ 4 ≤ m - r) ∨ (4 * r - 3 * m = 1 ∧ 3 ≤ m - r) ∨
              (4 * r - 3 * m = 2 ∧ 3 ≤ m - r) ∨ (4 * r - 3 * m = 3 ∧ 3 ≤ m - r) := by omega
          rcases hp_cases with ⟨hp0, hq3⟩ | ⟨hp1, hq2⟩ | ⟨hp2, hq2⟩ | ⟨hp3, hq2⟩
          · refine h_eval_rm _ _ 0 ((m - r - 4 : ℕ) : ℝ) le_rfl (by positivity) ?_ ?_
              (r10_reg3_rm_P_h1_cert (pq := (0, 3)) (by simp [r10_rm_P_pairs]))
              (r10_reg3_rm_P_h2_cert (pq := (0, 3)) (by simp [r10_rm_P_pairs]))
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) := by exact_mod_cast (by omega : 4 * r = 3 * m)
              linarith
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) := by exact_mod_cast (by omega : 4 * r = 3 * m)
              linarith
          · refine h_eval_rm _ _ 0 ((m - r - 3 : ℕ) : ℝ) le_rfl (by positivity) ?_ ?_
              (r10_reg3_rm_P_h1_cert (pq := (1, 2)) (by simp [r10_rm_P_pairs]))
              (r10_reg3_rm_P_h2_cert (pq := (1, 2)) (by simp [r10_rm_P_pairs]))
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 * r = 3 * m + 1)
              linarith
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 * r = 3 * m + 1)
              linarith
          · refine h_eval_rm _ _ 0 ((m - r - 3 : ℕ) : ℝ) le_rfl (by positivity) ?_ ?_
              (r10_reg3_rm_P_h1_cert (pq := (2, 2)) (by simp [r10_rm_P_pairs]))
              (r10_reg3_rm_P_h2_cert (pq := (2, 2)) (by simp [r10_rm_P_pairs]))
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) + 2 := by exact_mod_cast (by omega : 4 * r = 3 * m + 2)
              linarith
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) + 2 := by exact_mod_cast (by omega : 4 * r = 3 * m + 2)
              linarith
          · refine h_eval_rm _ _ 0 ((m - r - 3 : ℕ) : ℝ) le_rfl (by positivity) ?_ ?_
              (r10_reg3_rm_P_h1_cert (pq := (3, 2)) (by simp [r10_rm_P_pairs]))
              (r10_reg3_rm_P_h2_cert (pq := (3, 2)) (by simp [r10_rm_P_pairs]))
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) + 3 := by exact_mod_cast (by omega : 4 * r = 3 * m + 3)
              linarith
            · simp [tb_Q0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
              have : 4 * (r : ℝ) = 3 * (m : ℝ) + 3 := by exact_mod_cast (by omega : 4 * r = 3 * m + 3)
              linarith

private lemma thmB_r39_reg1_prod {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (hm : 1 ≤ m) {t B : ℝ}
    (ht164 : (164 : ℝ) / 100 ≤ t) (ht_lo : (r : ℝ) / (m : ℝ) < t) (h1B : 1 ≤ B)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hB_pos : 0 < B := by linarith
  have hK_eq := r39_kkK_eq hr3 hr9
  have hk_num : 0 ≤ r39_knum r := by interval_cases r <;> simp [r39_knum]
  have hk_den : 0 < r39_kden r := by interval_cases r <;> simp [r39_kden]
  have h0B : 0 ≤ Real.log B := Real.log_nonneg h1B
  by_cases hmr : r ≤ m
  · have hQ0 : (0 : ℝ) ≤ (m : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : r ≤ m))
    have hA0 : 0 ≤ t - 164 / 100 := sub_nonneg.mpr ht164
    rcases le_total (m : ℝ) w1 with hwm | hwm
    · refine thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpAdd (kpConst r) tb_Q0) tb_tn1 tb_td1
        (kpConst 0) (kpConst 1) 0 ((m : ℝ) - (r : ℝ)) (t - 164 / 100) 0 le_rfl hQ0 hA0 le_rfl
        (r39_knum r) (r39_kden r) hk_den hk_num true (decide (r ≠ 3)) (r39_reg1_mger_cert hr3 hr9 true)
        (by simp) (by simp [tb_Q0]) (by simp [tb_td1]) (by simp [tb_tn1, tb_td1, tb_A]; ring)
        (by simp) (by simp; exact h0B) hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
    · refine thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpAdd (kpConst r) tb_Q0) tb_tn1 tb_td1
        (kpConst 0) (kpConst 1) 0 ((m : ℝ) - (r : ℝ)) (t - 164 / 100) 0 le_rfl hQ0 hA0 le_rfl
        (r39_knum r) (r39_kden r) hk_den hk_num false (decide (r ≠ 3)) (r39_reg1_mger_cert hr3 hr9 false)
        (by simp) (by simp [tb_Q0]) (by simp [tb_td1]) (by simp [tb_tn1, tb_td1, tb_A]; ring)
        (by simp) (by simp; exact h0B) hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
  · push Not at hmr
    have ht_lo_mr := thmB_rR0_gt_one_imp_t (by omega) hm hmr ht_lo hrR0_gt1
    set num := r39_mltr_tlo_num r m
    set den := r39_mltr_tlo_den r m
    have hden_pos : (0 : ℝ) < (den : ℝ) := by
      dsimp [den, r39_mltr_tlo_den]; positivity
    have hnum_le : (num : ℝ) / (den : ℝ) ≤ t := by
      rw [div_le_iff₀ hden_pos]
      have h1 : (164 * ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1))) ≤ 100 * ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1)) * t := by
        nlinarith [ht164, show (0 : ℝ) < (m : ℝ) * (r : ℝ) * ((m : ℝ) + 1) by positivity]
      have h2 : (100 * ((r : ℝ) * (r : ℝ) * ((m : ℝ) + 1) + (r : ℝ) + (m : ℝ))) ≤
          100 * ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1)) * t := by
        have hmul := mul_le_mul_of_nonneg_left ht_lo_mr.le (by positivity : 0 ≤ 100 * ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1)))
        have h_lhs : 100 * ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1)) *
            ((r : ℝ) / (m : ℝ) + ((r : ℝ) + (m : ℝ)) / ((m : ℝ) * (r : ℝ) * ((m : ℝ) + 1))) =
            100 * ((r : ℝ) * (r : ℝ) * ((m : ℝ) + 1) + (r : ℝ) + (m : ℝ)) := by
          field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (r : ℝ) ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
        linarith
      dsimp [num, den, r39_mltr_tlo_num, r39_mltr_tlo_den]
      push_cast
      exact max_le (by linarith) (by linarith)
    set P0 := t - (num : ℝ) / (den : ℝ)
    have hP0 : 0 ≤ P0 := sub_nonneg.mpr hnum_le
    have hteq : (kpAdd (kpConst num) (kpScale den tb_P0)).eval P0 0 0 0 / (kpConst den).eval P0 0 0 0 = t := by
      simp [tb_P0, P0]; field_simp [hden_pos.ne']; ring
    rcases le_or_gt w1 (m : ℝ) with hwm | hwm
    · exact thmB_eval_log2_f hr3 hm hmr ht164 ht_lo h1B (kpConst r) (kpConst m)
        (kpAdd (kpConst num) (kpScale den tb_P0)) (kpConst den) P0 0 0 0 hP0 le_rfl le_rfl le_rfl
        (r39_knum r) (r39_kden r) hk_den hk_num true (r39_reg1_mltr_cert hr3 hr9 hm hmr true)
        (by simp) (by simp) (by simp; exact_mod_cast hden_pos) hteq hK_eq (kkK_le_two r) hrR0_gt1
        (by simpa [p, rR0, w1] using hwm)
    · exact thmB_eval_log2_f hr3 hm hmr ht164 ht_lo h1B (kpConst r) (kpConst m)
        (kpAdd (kpConst num) (kpScale den tb_P0)) (kpConst den) P0 0 0 0 hP0 le_rfl le_rfl le_rfl
        (r39_knum r) (r39_kden r) hk_den hk_num false (r39_reg1_mltr_cert hr3 hr9 hm hmr false)
        (by simp) (by simp) (by simp; exact_mod_cast hden_pos) hteq hK_eq (kkK_le_two r) hrR0_gt1
        (by simpa [p, rR0, w1] using hwm.le)

private lemma thmB_r39_reg2_prod {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (hm : 1 ≤ m) {t B : ℝ}
    (ht1 : 1 ≤ t) (ht164 : t < 164 / 100) (ht_lo : (r : ℝ) / (m : ℝ) < t)
    (h164B : (164 : ℝ) / 100 / t ≤ B)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have ht_pos : 0 < t := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) h164B
  have hK_eq := r39_kkK_eq hr3 hr9
  have hk_num : 0 ≤ r39_knum r := by interval_cases r <;> simp [r39_knum]
  have hk_den : 0 < r39_kden r := by interval_cases r <;> simp [r39_kden]
  have ht164le : t ≤ 164 / 100 := ht164.le
  set T0 := (164 : ℝ) / 100 - t; set T1 := t - 1
  have hT0 : 0 ≤ T0 := sub_nonneg.mpr ht164le
  have hT1 : 0 ≤ T1 := sub_nonneg.mpr ht1
  rcases lt_trichotomy m r with hmr | hmr_eq | hrm
  · have ht_lo_mr := thmB_rR0_gt_one_imp_t (by omega) hm hmr ht_lo hrR0_gt1
    have hmem : (r, m) ∈ r39_reg2_mltr_pairs := by
      have hm_lt : m < r := hmr
      interval_cases r <;> interval_cases m <;>
        first
        | (simp [r39_reg2_mltr_pairs]; done)
        | (exfalso; norm_num at ht_lo_mr; linarith)
    set num : ℤ := (r * r * (m + 1) + r + m : ℤ)
    set den : ℤ := (m * r * (m + 1) : ℤ)
    have hden_pos : (0 : ℝ) < (den : ℝ) := by dsimp [den]; positivity
    have ht_lo_eq : (num : ℝ) / (den : ℝ) < t := by
      refine lt_of_eq_of_lt ?_ ht_lo_mr
      dsimp [num, den]; push_cast
      field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (r : ℝ) ≠ 0), (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    have hA0 : 0 ≤ 164 / 100 - t := hT0
    have hB0 : 0 ≤ t - (num : ℝ) / (den : ℝ) := sub_nonneg.mpr ht_lo_eq.le
    have hgap : (num : ℝ) / (den : ℝ) < 164 / 100 := lt_trans ht_lo_eq ht164
    set tn := kpAdd (kpScale (100 * num) tb_A) (kpScale (164 * den) tb_B)
    set td := kpScale (100 * den) tb_AB
    have htd_p : 0 < td.eval 0 0 (164 / 100 - t) (t - (num : ℝ) / (den : ℝ)) := by
      dsimp [td]; simp [tb_AB, tb_A, tb_B]
      have h1 : 0 < 164 / 100 - (num : ℝ) / (den : ℝ) := sub_pos.mpr hgap
      positivity
    have hteq_p : tn.eval 0 0 (164 / 100 - t) (t - (num : ℝ) / (den : ℝ)) /
        td.eval 0 0 (164 / 100 - t) (t - (num : ℝ) / (den : ℝ)) = t := by
      dsimp [tn, td]; simp [tb_AB, tb_A, tb_B]
      have hne : 164 / 100 - (num : ℝ) / (den : ℝ) ≠ 0 := (sub_pos.mpr hgap).ne'
      rw [div_eq_iff (mul_ne_zero (by positivity) hne)]
      field_simp [hden_pos.ne']; ring
    rcases le_total w1 (m : ℝ) with hwm | hwm
    · exact thmB_eval_bern1 hr3 hm ht_lo h164B (kpConst r) (kpConst m) tn td
        0 0 (164 / 100 - t) (t - (num : ℝ) / (den : ℝ)) le_rfl le_rfl hA0 hB0
        (r39_knum r) (r39_kden r) hk_den hk_num true (r39_reg2_mltr_cert hmem true)
        (by simp) (by simp) htd_p hteq_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
    · exact thmB_eval_bern1 hr3 hm ht_lo h164B (kpConst r) (kpConst m) tn td
        0 0 (164 / 100 - t) (t - (num : ℝ) / (den : ℝ)) le_rfl le_rfl hA0 hB0
        (r39_knum r) (r39_kden r) hk_den hk_num false (r39_reg2_mltr_cert hmem false)
        (by simp) (by simp) htd_p hteq_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
  · subst m
    have ht_lo_eq := thmB_rR0_gt_one_imp_t_eq_r39 hr3 hr9 ht1 hrR0_gt1
    set tlo : ℝ := (r39_meq_tlo r : ℝ) / 1000
    have hgap : tlo < 164 / 100 := by
      dsimp [tlo]; interval_cases r <;> simp [r39_meq_tlo] <;> norm_num
    have hA0 : 0 ≤ 164 / 100 - t := hT0
    have hB0 : 0 ≤ t - tlo := sub_nonneg.mpr ht_lo_eq
    set tn := kpAdd (kpScale (r39_meq_tlo r) tb_A) (kpScale 1640 tb_B)
    set td := kpScale 1000 tb_AB
    have htd_p : 0 < td.eval 0 0 (164 / 100 - t) (t - tlo) := by
      dsimp [td]; simp [tb_AB, tb_A, tb_B]; linarith
    have hteq_p : tn.eval 0 0 (164 / 100 - t) (t - tlo) / td.eval 0 0 (164 / 100 - t) (t - tlo) = t := by
      dsimp [tn, td]; simp [tb_AB, tb_A, tb_B]
      have hne : 164 / 100 - tlo ≠ 0 := (sub_pos.mpr hgap).ne'
      rw [div_eq_iff (mul_ne_zero (by norm_num) hne)]
      dsimp [tlo]; ring
    rcases le_total w1 (r : ℝ) with hwm | hwm
    · exact thmB_eval_bern1 hr3 hm ht_lo h164B (kpConst r) (kpConst r) tn td
        0 0 (164 / 100 - t) (t - tlo) le_rfl le_rfl hA0 hB0
        (r39_knum r) (r39_kden r) hk_den hk_num true (r39_reg2_meq_cert hr3 hr9 true)
        (by simp) (by simp) htd_p hteq_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
    · exact thmB_eval_bern1 hr3 hm ht_lo h164B (kpConst r) (kpConst r) tn td
        0 0 (164 / 100 - t) (t - tlo) le_rfl le_rfl hA0 hB0
        (r39_knum r) (r39_kden r) hk_den hk_num false (r39_reg2_meq_cert hr3 hr9 false)
        (by simp) (by simp) htd_p hteq_p hK_eq hrR0_gt1 (by simpa [p, rR0, w1] using hwm)
  · have htd2_p : 0 < tb_td2.eval 0 0 T0 T1 := by
      simp [tb_td2, tb_AB, tb_A, tb_B]; dsimp [T0, T1]; norm_num
    have hteq2_p : tb_tn2.eval 0 0 T0 T1 / tb_td2.eval 0 0 T0 T1 = t := by
      simp [tb_tn2, tb_td2, tb_AB, tb_A, tb_B]
      have hsum : T0 + T1 = 64 / 100 := by dsimp [T0, T1]; ring
      rw [hsum]; dsimp [T0, T1]; field_simp; ring
    have hrd2_p : 0 < tb_rd2.eval 0 0 T0 T1 := by
      simp [tb_rd2, tb_A, tb_B]; dsimp [T0, T1]; linarith
    have hlog2_p : tb_rn2.eval 0 0 T0 T1 / tb_rd2.eval 0 0 T0 T1 ≤ Real.log B := by
      have h := thmB_reg2_logB ht1 ht164le h164B
      refine le_trans (le_of_eq ?_) h
      simp [tb_rn2, tb_rd2, tb_A, tb_B]; dsimp [T0, T1]; field_simp
    by_cases hm3r : 3 * r ≤ m
    · have hQ0 : (0 : ℝ) ≤ (m : ℝ) - 3 * (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : 3 * r ≤ m))
      have htd2_p' : 0 < tb_td2.eval 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 := by simpa [tb_td2, tb_AB, tb_A, tb_B] using htd2_p
      have hteq2_p' : tb_tn2.eval 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 / tb_td2.eval 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 = t := by
        simpa [tb_tn2, tb_td2, tb_AB, tb_A, tb_B] using hteq2_p
      have hrd2_p' : 0 < tb_rd2.eval 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 := by simpa [tb_rd2, tb_A, tb_B] using hrd2_p
      have hlog2_p' : tb_rn2.eval 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 / tb_rd2.eval 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 ≤ Real.log B := by
        simpa [tb_rn2, tb_rd2, tb_A, tb_B] using hlog2_p
      rcases le_total (m : ℝ) w1 with hwm | hwm
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)
          tb_tn2 tb_td2 tb_rn2 tb_rd2 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 le_rfl hQ0 hT0 hT1
          (r39_knum r) (r39_kden r) hk_den hk_num true false (r39_reg2_m3r_cert hr3 hr9 true)
          (by simp) (by simp [tb_Q0]) htd2_p' hteq2_p' hrd2_p' hlog2_p' hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)
          tb_tn2 tb_td2 tb_rn2 tb_rd2 0 ((m : ℝ) - 3 * (r : ℝ)) T0 T1 le_rfl hQ0 hT0 hT1
          (r39_knum r) (r39_kden r) hk_den hk_num false false (r39_reg2_m3r_cert hr3 hr9 false)
          (by simp) (by simp [tb_Q0]) htd2_p' hteq2_p' hrd2_p' hlog2_p' hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)
    · rcases le_total (m : ℝ) w1 with hwm | hwm
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpConst m)
          tb_tn2 tb_td2 tb_rn2 tb_rd2 0 0 T0 T1 le_rfl le_rfl hT0 hT1
          (r39_knum r) (r39_kden r) hk_den hk_num true false (r39_reg2_band_cert hr3 hr9 hrm (by omega) true)
          (by simp) (by simp) htd2_p hteq2_p hrd2_p hlog2_p hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpConst m)
          tb_tn2 tb_td2 tb_rn2 tb_rd2 0 0 T0 T1 le_rfl le_rfl hT0 hT1
          (r39_knum r) (r39_kden r) hk_den hk_num false false (r39_reg2_band_cert hr3 hr9 hrm (by omega) false)
          (by simp) (by simp) htd2_p hteq2_p hrd2_p hlog2_p hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)

private lemma thmB_r39_reg3_prod {r m : ℕ} (hr3 : 3 ≤ r) (hr9 : r ≤ 9) (hm : 1 ≤ m) {t B : ℝ}
    (ht1 : t < 1) (ht_lo : (r : ℝ) / (m : ℝ) < t)
    (h164B : (164 : ℝ) / 100 / t ≤ B) (hpowB : (1 / t) ^ (m + r - 1) ≤ B)
    (hrR0_gt1 : 1 < ((m : ℝ) * t - (r : ℝ)) / (1 - ((r : ℝ) - 1) / (((m : ℝ) + 1) * t))) :
    let p := ((r : ℝ) - 1) / (((m : ℝ) + 1) * t)
    let rR0 := ((m : ℝ) * t - (r : ℝ)) / (1 - p)
    let w1 := rR0 + kkK r * (rR0 + kkK r) / (rR0 + 2 * kkK r)
    let lf := (w1 / rR0) / (1 - p)
    (∏ j ∈ Finset.range (r - 1), ((w1 + 1 + (j : ℝ)) / (t * ((m : ℝ) + 1 + (j : ℝ))))) * lf ≤ B := by
  intro p rR0 w1 lf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrm : r < m := by
    have h1 : (r : ℝ) < (m : ℝ) * t := by have h := (div_lt_iff₀ hm_pos).mp ht_lo; linarith
    exact_mod_cast (by nlinarith : (r : ℝ) < (m : ℝ))
  have ht_pos : 0 < t := lt_trans (div_pos (by positivity) hm_pos) ht_lo
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) h164B
  have hK_eq := r39_kkK_eq hr3 hr9
  have hk_num : 0 ≤ r39_knum r := by interval_cases r <;> simp [r39_knum]
  have hk_den : 0 < r39_kden r := by interval_cases r <;> simp [r39_kden]
  set tc : ℝ := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)
  have h4r1_pos : (0 : ℝ) < 4 * (r : ℝ) + 1 := by positivity
  rcases le_or_gt tc t with htc | htc
  · set A0 : ℝ := 1 - t; set B0 : ℝ := t - tc
    have hA0 : 0 ≤ A0 := sub_nonneg.mpr ht1.le
    have hB0 : 0 ≤ B0 := sub_nonneg.mpr htc
    have hsum : A0 + B0 = 2 / (4 * (r : ℝ) + 1) := by dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
    have htd_p : ∀ x1 : ℝ, 0 < (tb_td_tc (kpConst r)).eval 0 x1 A0 B0 := by
      intro x1; simp only [tb_td_tc, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst,
        eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast]
      rw [hsum]; positivity
    have hteq_p : ∀ x1 : ℝ, (tb_tn_tc (kpConst r)).eval 0 x1 A0 B0 / (tb_td_tc (kpConst r)).eval 0 x1 A0 B0 = t := by
      intro x1; simp only [tb_tn_tc, tb_td_tc, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpSub, eval_kpScale,
        eval_kpConst, eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast]
      rw [hsum]; dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
    have hrd_p : ∀ x1 : ℝ, 0 < (tb_rd_tc (kpConst r)).eval 0 x1 A0 B0 := by
      intro x1; simp only [tb_rd_tc, tb_dlt_tc, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst,
        eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      have hpos : 0 < A0 + B0 := by rw [hsum]; positivity
      nlinarith [hpos, hA0, hB0, h4r1_pos, show (0 : ℝ) < (r : ℝ) by positivity]
    have hlog_p : ∀ x1 : ℝ, (tb_rn_tc (kpConst r)).eval 0 x1 A0 B0 / (tb_rd_tc (kpConst r)).eval 0 x1 A0 B0 ≤ Real.log B := by
      intro x1
      have h := thmB_reg3tc_logB hr3 htc ht1 h164B
      refine le_trans (le_of_eq ?_) h
      simp only [tb_rn_tc, tb_rd_tc, tb_dlt_tc, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst,
        eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      have hdlt_eq : 4 * ((r : ℝ) * A0) + (4 * (r : ℝ) + 1) * B0 = 1 + t := by
        dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
      have hdlt_eq2 : 4 * (r : ℝ) * ((1 - t) / (2 / (4 * (r : ℝ) + 1))) +
          (4 * (r : ℝ) + 1) * ((t - (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1)) / (2 / (4 * (r : ℝ) + 1))) =
          (4 * (r : ℝ) + 1) * (1 + t) / 2 := by
        field_simp [h4r1_pos.ne']; ring
      rw [hdlt_eq, hdlt_eq2]
      have hA0_eq : A0 = 1 - t := rfl
      rw [hA0_eq]
      field_simp [h4r1_pos.ne', (by positivity : 1 + t ≠ 0)]
    by_cases hm3r : 3 * r ≤ m
    · have hQ0 : (0 : ℝ) ≤ (m : ℝ) - 3 * (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : 3 * r ≤ m))
      rcases le_total (m : ℝ) w1 with hwm | hwm
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)
          (tb_tn_tc (kpConst r)) (tb_td_tc (kpConst r)) (tb_rn_tc (kpConst r)) (tb_rd_tc (kpConst r))
          0 ((m : ℝ) - 3 * (r : ℝ)) A0 B0 le_rfl hQ0 hA0 hB0
          (r39_knum r) (r39_kden r) hk_den hk_num true false (r39_reg3tc_m3r_cert hr3 hr9 true)
          (by simp) (by simp [tb_Q0]) (htd_p _) (hteq_p _) (hrd_p _) (hlog_p _) hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)
          (tb_tn_tc (kpConst r)) (tb_td_tc (kpConst r)) (tb_rn_tc (kpConst r)) (tb_rd_tc (kpConst r))
          0 ((m : ℝ) - 3 * (r : ℝ)) A0 B0 le_rfl hQ0 hA0 hB0
          (r39_knum r) (r39_kden r) hk_den hk_num false false (r39_reg3tc_m3r_cert hr3 hr9 false)
          (by simp) (by simp [tb_Q0]) (htd_p _) (hteq_p _) (hrd_p _) (hlog_p _) hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)
    · rcases le_total (m : ℝ) w1 with hwm | hwm
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpConst m)
          (tb_tn_tc (kpConst r)) (tb_td_tc (kpConst r)) (tb_rn_tc (kpConst r)) (tb_rd_tc (kpConst r))
          0 0 A0 B0 le_rfl le_rfl hA0 hB0
          (r39_knum r) (r39_kden r) hk_den hk_num true false (r39_reg3tc_band_cert hr3 hr9 hrm (by omega) true)
          (by simp) (by simp) (htd_p 0) (hteq_p 0) (hrd_p 0) (hlog_p 0) hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)
      · exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpConst m)
          (tb_tn_tc (kpConst r)) (tb_td_tc (kpConst r)) (tb_rn_tc (kpConst r)) (tb_rd_tc (kpConst r))
          0 0 A0 B0 le_rfl le_rfl hA0 hB0
          (r39_knum r) (r39_kden r) hk_den hk_num false false (r39_reg3tc_band_cert hr3 hr9 hrm (by omega) false)
          (by simp) (by simp) (htd_p 0) (hteq_p 0) (hrd_p 0) (hlog_p 0) hK_eq hrR0_gt1
          (by simpa [p, rR0, w1] using hwm)
  · have hw_le_m : w1 ≤ (m : ℝ) := by
      have := thmB_w1_le_m_of_le_tcut hr3 hrm ht_lo htc.le (kkK_nonneg r) (kkK_le_two r)
      simpa [p, rR0, w1] using this
    by_cases h43 : 4 * r < 3 * m
    · by_cases h34 : t ≤ 3 / 4
      · refine thmB_reg3_lt34_analytic hr3 hm h43 ht_lo h34 hpowB (kkK_nonneg r) (kkK_le_two r) ?_
          hrR0_gt1 (by simpa [p, rR0] using hw_le_m)
        intro _; interval_cases r <;> simp [kkK] <;> norm_num
      · push Not at h34
        set A0 : ℝ := tc - t; set B0 : ℝ := t - 3 / 4
        have hA0 : 0 ≤ A0 := sub_nonneg.mpr htc.le
        have hB0 : 0 ≤ B0 := sub_nonneg.mpr h34.le
        have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
        have h4r7_pos : 0 < 4 * (r : ℝ) - 7 := by linarith
        have hsum : A0 + B0 = (4 * (r : ℝ) - 7) / (4 * (4 * (r : ℝ) + 1)) := by
          dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne']; ring
        have htd_p : ∀ x1 : ℝ, 0 < (tb_td_34 (kpConst r)).eval 0 x1 A0 B0 := by
          intro x1; simp only [tb_td_34, tb_AB, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd,
            eval_kpConst, eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast]
          rw [hsum]; positivity
        have hteq_p : ∀ x1 : ℝ, (tb_tn_34 (kpConst r)).eval 0 x1 A0 B0 / (tb_td_34 (kpConst r)).eval 0 x1 A0 B0 = t := by
          intro x1; simp only [tb_tn_34, tb_td_34, tb_AB, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd,
            eval_kpSub, eval_kpConst, eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast]
          rw [hsum]; dsimp [A0, B0, tc]; field_simp [h4r1_pos.ne', h4r7_pos.ne']; ring
        have hrd_p : ∀ x1 : ℝ, 0 < (tb_rd_34 (kpConst r)).eval 0 x1 A0 B0 := by
          intro x1; simp only [tb_rd_34, tb_A, tb_B, eval_kpAdd, eval_kpScale, eval_kpMul, eval_kpConst,
            eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
          have hpos : 0 < A0 + B0 := by rw [hsum]; positivity
          nlinarith [hpos, hA0, hB0, h4r1_pos, hr3']
        have hlog_p : ∀ (mp : PolyExpr) (x1 : ℝ), mp.eval 0 x1 A0 B0 = (m : ℝ) →
            (tb_rn_34 (kpConst r) mp).eval 0 x1 A0 B0 / (tb_rd_34 (kpConst r)).eval 0 x1 A0 B0 ≤ Real.log B := by
          intro mp x1 hem
          have h := thmB_reg3_34_logB hr3 hm h34.le htc.le hpowB
          refine le_trans (le_of_eq ?_) h
          simp only [tb_rn_34, tb_rd_34, tb_A, tb_B, eval_kpAdd, eval_kpSub, eval_kpScale, eval_kpMul,
            eval_kpConst, eval_kpV2, eval_kpV3, hem, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
          set D := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4
          have hD_pos : 0 < D := by
            dsimp [D]
            have heq : (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4 =
                (4 * (r : ℝ) - 7) / (4 * (4 * (r : ℝ) + 1)) := by
              field_simp [h4r1_pos.ne']; ring
            rw [heq]; exact div_pos h4r7_pos (by positivity)
          have hAv : ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4) = A0 / D := rfl
          have hBv : (t - 3 / 4) / ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - 3 / 4) = B0 / D := rfl
          rw [hAv, hBv]
          have hnum_D : 2 * ((m : ℝ) + (r : ℝ) - 1) * ((4 * (r : ℝ) + 1) * (A0 / D) + 8 * (B0 / D)) =
              (2 * ((m : ℝ) + (r : ℝ) - 1) * ((4 * (r : ℝ) + 1) * A0 + 8 * B0)) / D := by ring
          have hden_D : 7 * (4 * (r : ℝ) + 1) * (A0 / D) + 32 * (r : ℝ) * (B0 / D) =
              (7 * (4 * (r : ℝ) + 1) * A0 + 32 * (r : ℝ) * B0) / D := by ring
          rw [hnum_D, hden_D, div_div_div_cancel_right₀ hD_pos.ne']
          ring_nf
        by_cases hm3r : 3 * r ≤ m
        · have hQ0 : (0 : ℝ) ≤ (m : ℝ) - 3 * (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : 3 * r ≤ m))
          have hem : (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0).eval 0 ((m : ℝ) - 3 * (r : ℝ)) A0 B0 = (m : ℝ) := by
            simp [tb_Q0]
          exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0)
            (tb_tn_34 (kpConst r)) (tb_td_34 (kpConst r)) (tb_rn_34 (kpConst r) (kpAdd (kpConst (3 * (r : ℤ))) tb_Q0))
            (tb_rd_34 (kpConst r)) 0 ((m : ℝ) - 3 * (r : ℝ)) A0 B0 le_rfl hQ0 hA0 hB0
            (r39_knum r) (r39_kden r) hk_den hk_num false false (r39_reg3_34_m3r_cert hr3 hr9)
            (by simp) hem (htd_p _) (hteq_p _) (hrd_p _) (hlog_p _ _ hem) hK_eq hrR0_gt1
            (by simpa [p, rR0, w1] using hw_le_m)
        · have hem : (kpConst m).eval 0 0 A0 B0 = (m : ℝ) := by simp
          exact thmB_eval_poly_gen hr3 hm ht_lo hB_pos (kpConst r) (kpConst m)
            (tb_tn_34 (kpConst r)) (tb_td_34 (kpConst r)) (tb_rn_34 (kpConst r) (kpConst m))
            (tb_rd_34 (kpConst r)) 0 0 A0 B0 le_rfl le_rfl hA0 hB0
            (r39_knum r) (r39_kden r) hk_den hk_num false false (r39_reg3_34_band_cert hr3 hr9 hrm (by omega) h43)
            (by simp) hem (htd_p 0) (hteq_p 0) (hrd_p 0) (hlog_p _ 0 hem) hK_eq hrR0_gt1
            (by simpa [p, rR0, w1] using hw_le_m)
    · push Not at h43
      set A0 : ℝ := tc - t; set B0 : ℝ := t - (r : ℝ) / (m : ℝ)
      have hA0 : 0 ≤ A0 := sub_nonneg.mpr htc.le
      have hB0 : 0 ≤ B0 := sub_nonneg.mpr ht_lo.le
      have hdiff_rm : 0 < tc - (r : ℝ) / (m : ℝ) := by dsimp [tc]; linarith
      have hsum : A0 + B0 = ((4 * (r : ℝ) - 1) * (m : ℝ) - 4 * (r : ℝ) ^ 2 - (r : ℝ)) / ((m : ℝ) * (4 * (r : ℝ) + 1)) := by
        dsimp [A0, B0, tc]; field_simp [hm_pos.ne', h4r1_pos.ne']; ring
      have hsum_pos : 0 < A0 + B0 := by dsimp [A0, B0]; linarith
      have htd_p : 0 < (tb_td_rm (kpConst r) (kpConst m)).eval 0 0 A0 B0 := by
        simp only [tb_td_rm, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpScale, eval_kpConst,
          eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast]
        exact mul_pos (mul_pos hm_pos h4r1_pos) hsum_pos
      have hteq_p : (tb_tn_rm (kpConst r) (kpConst m)).eval 0 0 A0 B0 /
          (tb_td_rm (kpConst r) (kpConst m)).eval 0 0 A0 B0 = t := by
        simp only [tb_tn_rm, tb_td_rm, tb_AB, tb_A, tb_B, eval_kpMul, eval_kpAdd, eval_kpSub, eval_kpScale,
          eval_kpConst, eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        rw [div_eq_iff (mul_ne_zero (mul_ne_zero hm_pos.ne' h4r1_pos.ne') hsum_pos.ne')]
        dsimp [A0, B0, tc]; field_simp [hm_pos.ne', h4r1_pos.ne']; ring
      have hrd_p : 0 < (tb_rd_rm (kpConst r) (kpConst m)).eval 0 0 A0 B0 := by
        simp only [tb_rd_rm, tb_A, tb_B, eval_kpAdd, eval_kpMul, eval_kpScale, eval_kpConst,
          eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        rcases lt_or_ge 0 A0 with hA | hA
        · positivity
        · have hB : 0 < B0 := by linarith
          positivity
      have hlog_p : (tb_rn_rm (kpConst r) (kpConst m)).eval 0 0 A0 B0 /
          (tb_rd_rm (kpConst r) (kpConst m)).eval 0 0 A0 B0 ≤ Real.log B := by
        have h := thmB_reg3_rm_logB hr3 hrm ht_lo htc.le hpowB
        refine le_trans (le_of_eq ?_) h
        simp only [tb_rn_rm, tb_rd_rm, tb_A, tb_B, eval_kpScale, eval_kpMul, eval_kpAdd, eval_kpSub,
          eval_kpConst, eval_kpV2, eval_kpV3, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        set D := (4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - (r : ℝ) / (m : ℝ)
        have hAv : ((4 * (r : ℝ) - 1) / (4 * (r : ℝ) + 1) - t) / D = A0 / D := rfl
        have hBv : (t - (r : ℝ) / (m : ℝ)) / D = B0 / D := rfl
        rw [hAv, hBv]
        have hnum_D : 2 * ((m : ℝ) + (r : ℝ) - 1) * (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * (A0 / D) + 2 * (m : ℝ) * (B0 / D)) =
            (2 * ((m : ℝ) + (r : ℝ) - 1) * (((m : ℝ) - (r : ℝ)) * (4 * (r : ℝ) + 1) * A0 + 2 * (m : ℝ) * B0)) / D := by ring
        have hden_D : ((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * (A0 / D) + 8 * (m : ℝ) * (r : ℝ) * (B0 / D) =
            (((m : ℝ) + (r : ℝ)) * (4 * (r : ℝ) + 1) * A0 + 8 * (m : ℝ) * (r : ℝ) * B0) / D := by ring
        rw [hnum_D, hden_D, div_div_div_cancel_right₀ hdiff_rm.ne']
        ring_nf
      have h_cases : (r = 3 ∧ m = 4) ∨ (r = 4 ∧ m = 5) ∨
          (r = 5 ∧ m = 6) ∨ (r = 6 ∧ m = 7) ∨ (r = 7 ∧ m = 8) ∨ (r = 8 ∧ m = 9) ∨
          (r, m) ∈ r39_rm_full_pairs := by
        have hm12 : m ≤ 12 := by omega
        interval_cases r <;> interval_cases m <;> simp [r39_rm_full_pairs] at * <;> omega
      rcases h_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hfull
      · exfalso
        have hle1 : rR0 ≤ 1 := by simpa [p, rR0] using thmB_rR0_ub_of_t_le hr3 hm ht_lo htc.le (by norm_num) (by dsimp; norm_num)
        dsimp [p, rR0] at hle1; linarith
      · exfalso
        have hle1 : rR0 ≤ 1 := by simpa [p, rR0] using thmB_rR0_ub_of_t_le hr3 hm ht_lo htc.le (by norm_num) (by dsimp; norm_num)
        dsimp [p, rR0] at hle1; linarith
      · have hrR0_ub : rR0 ≤ 18 / 10 := by simpa [p, rR0] using thmB_rR0_ub_of_t_le hr3 hm ht_lo htc.le (by norm_num) (by dsimp; norm_num)
        have hw_le3 : w1 ≤ (3 : ℤ) := by
          have hk : kkK 5 = 115 / 100 := by simp [kkK]
          have h1 : kkK 5 * (rR0 + kkK 5) / (rR0 + 2 * kkK 5) ≤ kkK 5 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (kkK 5), hrR0_gt1]
          dsimp [w1]; rw [hk] at h1 ⊢; linarith
        exact thmB_eval_h1 hr3 hm ht_lo ht1 hB_pos (kpConst 5) (kpConst 6)
          (tb_tn_rm (kpConst 5) (kpConst 6)) (tb_td_rm (kpConst 5) (kpConst 6))
          (tb_rn_rm (kpConst 5) (kpConst 6)) (tb_rd_rm (kpConst 5) (kpConst 6))
          0 0 A0 B0 le_rfl le_rfl hA0 hB0 3
          (r39_reg3_rm_wcap_cert (by simp [r39_wcap_list_spec]))
          (by simp) (by simp) htd_p hteq_p hrd_p hlog_p (kkK_nonneg 5) (kkK_le_two 5) hrR0_gt1.le
          ⟨by simpa [p, rR0, w1] using hw_le3, by norm_num⟩
      · have hrR0_ub : rR0 ≤ 15 / 10 := by simpa [p, rR0] using thmB_rR0_ub_of_t_le hr3 hm ht_lo htc.le (by norm_num) (by dsimp; norm_num)
        have hw_le3 : w1 ≤ (3 : ℤ) := by
          have hk : kkK 6 = 145 / 100 := by simp [kkK]
          have h1 : kkK 6 * (rR0 + kkK 6) / (rR0 + 2 * kkK 6) ≤ kkK 6 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (kkK 6), hrR0_gt1]
          dsimp [w1]; rw [hk] at h1 ⊢; linarith
        exact thmB_eval_h1 hr3 hm ht_lo ht1 hB_pos (kpConst 6) (kpConst 7)
          (tb_tn_rm (kpConst 6) (kpConst 7)) (tb_td_rm (kpConst 6) (kpConst 7))
          (tb_rn_rm (kpConst 6) (kpConst 7)) (tb_rd_rm (kpConst 6) (kpConst 7))
          0 0 A0 B0 le_rfl le_rfl hA0 hB0 3
          (r39_reg3_rm_wcap_cert (by simp [r39_wcap_list_spec]))
          (by simp) (by simp) htd_p hteq_p hrd_p hlog_p (kkK_nonneg 6) (kkK_le_two 6) hrR0_gt1.le
          ⟨by simpa [p, rR0, w1] using hw_le3, by norm_num⟩
      · have hrR0_ub : rR0 ≤ 2 := by simpa [p, rR0] using thmB_rR0_ub_of_t_le hr3 hm ht_lo htc.le (by norm_num) (by dsimp; norm_num)
        have hw_le4 : w1 ≤ (4 : ℤ) := by
          have hk : kkK 7 = 175 / 100 := by simp [kkK]
          have h1 : kkK 7 * (rR0 + kkK 7) / (rR0 + 2 * kkK 7) ≤ kkK 7 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (kkK 7), hrR0_gt1]
          dsimp [w1]; rw [hk] at h1 ⊢; linarith
        exact thmB_eval_h1 hr3 hm ht_lo ht1 hB_pos (kpConst 7) (kpConst 8)
          (tb_tn_rm (kpConst 7) (kpConst 8)) (tb_td_rm (kpConst 7) (kpConst 8))
          (tb_rn_rm (kpConst 7) (kpConst 8)) (tb_rd_rm (kpConst 7) (kpConst 8))
          0 0 A0 B0 le_rfl le_rfl hA0 hB0 4
          (r39_reg3_rm_wcap_cert (by simp [r39_wcap_list_spec]))
          (by simp) (by simp) htd_p hteq_p hrd_p hlog_p (kkK_nonneg 7) (kkK_le_two 7) hrR0_gt1.le
          ⟨by simpa [p, rR0, w1] using hw_le4, by norm_num⟩
      · have hrR0_ub : rR0 ≤ 2 := by simpa [p, rR0] using thmB_rR0_ub_of_t_le hr3 hm ht_lo htc.le (by norm_num) (by dsimp; norm_num)
        have hw_le4 : w1 ≤ (4 : ℤ) := by
          have hk : kkK 8 = 190 / 100 := by simp [kkK]
          have h1 : kkK 8 * (rR0 + kkK 8) / (rR0 + 2 * kkK 8) ≤ kkK 8 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (kkK 8), hrR0_gt1]
          dsimp [w1]; rw [hk] at h1 ⊢; linarith
        exact thmB_eval_h1 hr3 hm ht_lo ht1 hB_pos (kpConst 8) (kpConst 9)
          (tb_tn_rm (kpConst 8) (kpConst 9)) (tb_td_rm (kpConst 8) (kpConst 9))
          (tb_rn_rm (kpConst 8) (kpConst 9)) (tb_rd_rm (kpConst 8) (kpConst 9))
          0 0 A0 B0 le_rfl le_rfl hA0 hB0 4
          (r39_reg3_rm_wcap_cert (by simp [r39_wcap_list_spec]))
          (by simp) (by simp) htd_p hteq_p hrd_p hlog_p (kkK_nonneg 8) (kkK_le_two 8) hrR0_gt1.le
          ⟨by simpa [p, rR0, w1] using hw_le4, by norm_num⟩
      · have h5m : (5 : ℝ) ≤ (m : ℝ) := by
          simp [r39_rm_full_pairs] at hfull
          rcases hfull with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
        rcases le_or_gt w1 5 with hw5 | hw5
        · exact thmB_eval_h1 hr3 hm ht_lo ht1 hB_pos (kpConst r) (kpConst m)
            (tb_tn_rm (kpConst r) (kpConst m)) (tb_td_rm (kpConst r) (kpConst m))
            (tb_rn_rm (kpConst r) (kpConst m)) (tb_rd_rm (kpConst r) (kpConst m))
            0 0 A0 B0 le_rfl le_rfl hA0 hB0 5 (r39_reg3_rm_full_h1_cert hfull)
            (by simp) (by simp) htd_p hteq_p hrd_p hlog_p (kkK_nonneg r) (kkK_le_two r) hrR0_gt1.le
            ⟨by simpa [p, rR0, w1] using hw5, h5m⟩
        · exact thmB_eval_h2 hr3 hm ht_lo hB_pos (kpConst r) (kpConst m)
            (tb_tn_rm (kpConst r) (kpConst m)) (tb_td_rm (kpConst r) (kpConst m))
            (tb_rn_rm (kpConst r) (kpConst m)) (tb_rd_rm (kpConst r) (kpConst m))
            0 0 A0 B0 le_rfl le_rfl hA0 hB0 (r39_knum r) (r39_kden r) hk_den hk_num
            (r39_reg3_rm_full_h2_cert hfull) (by simp) (by simp) htd_p hteq_p hrd_p hlog_p hK_eq
            (kkK_le_two r) hrR0_gt1 (by simpa [p, rR0, w1] using hw5)
            (by simpa [p, rR0, w1] using hw_le_m)

theorem brenti_theorem_B {P : Polynomial ℕ} (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (htrace : ((164 : ℝ) / 100) * (P.natDegree : ℝ) ≤ (P.coeff 1 : ℝ))
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ P.natDegree)
    (hinc : ∀ i < r, P.coeff i < P.coeff (i + 1)) :
    kkShadow r (P.coeff r - P.coeff (r - 1)) ≤
      (if r - 1 = 0 then P.coeff 0 else P.coeff (r - 1) - P.coeff (r - 2)) := by
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    simpa using brenti_theorem_B_r1 hP hP0 hrd (hinc 0 (by omega))
  · have hr2 : 2 ≤ r := by omega
    have hrm1_ne : r - 1 ≠ 0 := by omega
    simp only [hrm1_ne, ↓reduceIte]
    by_cases hr_eq2 : r = 2
    · subst hr_eq2
      exact brenti_theorem_B_r2 hP hP0 htrace hrd (hinc 0 (by omega)) (hinc 1 (by omega))
    · have hr3 : 3 ≤ r := by omega
      have hinc_r : P.coeff (r - 1) < P.coeff r := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hinc (r - 1) (by omega)
      have hinc_rm1 : P.coeff (r - 2) < P.coeff (r - 1) := by
        simpa [show r - 2 + 1 = r - 1 by omega] using hinc (r - 2) (by omega)
      refine thmB_of_prod_lf_le_B hP hP0 htrace hr3 hrd hinc_r hinc_rm1 ?_
      intro _ _ _ _ _ _ _ _ _ hrR0_gt1
      obtain ⟨hm1, _, ht_lo, h1B, h164B, hpowB, _, _, _, _, _, _⟩ :=
        thmB_u_setup hP hP0 htrace hr2 hrd hinc_r
      set d := P.natDegree
      set m := d - (r - 1)
      set A : ℝ := (P.coeff (r - 1) : ℝ)
      set t : ℝ := (P.coeff r : ℝ) / A * ((r : ℝ) / (m : ℝ))
      set B : ℝ := A / (((m + r - 1).choose (r - 1) : ℝ) * t ^ (r - 1))
      by_cases hr10 : 10 ≤ r
      · rcases le_or_gt (164 / 100 : ℝ) t with ht164 | ht164
        · exact thmB_reg1_r10_prod hr10 hm1 ht164 ht_lo h1B hrR0_gt1
        · rcases le_or_gt 1 t with ht1 | ht1
          · exact thmB_reg2_r10_prod hr10 hm1 ht1 ht164 ht_lo h164B hrR0_gt1
          · exact thmB_reg3_r10_prod hr10 hm1 ht1 ht_lo h164B hpowB hrR0_gt1
      · have hr9 : r ≤ 9 := by omega
        rcases le_or_gt (164 / 100 : ℝ) t with ht164 | ht164
        · exact thmB_r39_reg1_prod hr3 hr9 hm1 ht164 ht_lo h1B hrR0_gt1
        · rcases le_or_gt 1 t with ht1 | ht1
          · exact thmB_r39_reg2_prod hr3 hr9 hm1 ht1 ht164 ht_lo h164B hrR0_gt1
          · exact thmB_r39_reg3_prod hr3 hr9 hm1 ht1 ht_lo h164B hpowB hrR0_gt1

end TheoremBFinalAssembly

/-! ## Section 7: Final Main Theorem — Brenti Problem 2.10 (Kubitzke–Welker Question 4.4) -/

/-- **Brenti Problem 2.10 (Kubitzke–Welker Question 4.4)**:
Let `P : Polynomial ℕ` be a real-rooted polynomial with nonnegative integer coefficients and
constant term `P.coeff 0 = 1`. If the first `k + 1` coefficients satisfy
`P.coeff 0 < P.coeff 1 < ⋯ < P.coeff k`, then the sequence of first differences
`(P.coeff 0, P.coeff 1 - P.coeff 0, …, P.coeff k - P.coeff (k - 1))`
is the `f`-vector of a `k`-dimensional simplicial complex (`HasRealizablePrefix P k`). -/
theorem brenti_problem_2_10 (P : Polynomial ℕ) (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (k : ℕ) (hinc : ∀ i < k, P.coeff i < P.coeff (i + 1)) :
    HasRealizablePrefix P k := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P k with
  | ind d ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hres := kruskal_katona_sufficiency (fun _ => 1) 0 rfl (fun r hr1 hr0 => by omega)
      refine ⟨colexComplex (fun _ => 1) 0, hres.1, ?_, hres.2.2⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [hres.2.1 0 le_rfl]; simp [hP0]
    · have hk1 : 1 ≤ k := by omega
      have hkd : k ≤ P.natDegree := by
        by_contra hlt
        push Not at hlt
        have h1 := hinc P.natDegree hlt
        have hzero : P.coeff (P.natDegree + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        omega
      by_cases h1 : (P.map (Nat.castRingHom ℤ)).eval (-1) = 0
      · obtain ⟨R, hPR, hR, hR0, hdeg⟩ := dvd_one_add_X_of_eval_neg_one hP hP0 h1
        have hIH : ∀ m, (∀ i < m, R.coeff i < R.coeff (i + 1)) → HasRealizablePrefix R m :=
          fun m hm => ih R.natDegree (by omega) R hR hR0 m hm rfl
        exact peel_one_add_X hPR hR hR0 hIH hinc
      · by_cases h2 : (P.map (Nat.castRingHom ℤ)).reverse.eval (-2) = 0
        · obtain ⟨R, hPR, hR, hR0, hdeg⟩ := dvd_one_add_two_X_of_reverse_eval_neg_two hP hP0 h2
          have hIH : ∀ m, (∀ i < m, R.coeff i < R.coeff (i + 1)) → HasRealizablePrefix R m :=
            fun m hm => ih R.natDegree (by omega) R hR hR0 m hm rfl
          exact peel_one_add_two_X hPR hR hR0 hIH hinc
        · by_cases h3 : (P.map (Nat.castRingHom ℤ)) %ₘ (1 + C 3 * X + X ^ 2) = 0
          · obtain ⟨R, hPR, hR, hR0, hdeg⟩ := dvd_quadratic_31_of_mod_zero hP hP0 h3
            have hIH : ∀ m, (∀ i < m, R.coeff i < R.coeff (i + 1)) → HasRealizablePrefix R m :=
              fun m hm => ih R.natDegree (by omega) R hR hR0 m hm rfl
            exact peel_quadratic_31 hPR hR hR0 hIH hinc
          · have htrace := trace_bound_164 hP hP0 h1 h2 h3
            let f : ℕ → ℕ := fun i => if i = 0 then P.coeff 0 else P.coeff i - P.coeff (i - 1)
            have hf0 : f 0 = 1 := by simp [f, hP0]
            have hkk : ∀ r, 1 ≤ r → r ≤ k → kkShadow r (f r) ≤ f (r - 1) := by
              intro r hr1 hrk
              have hr_ne0 : r ≠ 0 := by omega
              have hfr : f r = P.coeff r - P.coeff (r - 1) := by simp [f, hr_ne0]
              have hfrm1 : f (r - 1) = if r - 1 = 0 then P.coeff 0 else P.coeff (r - 1) - P.coeff (r - 2) := by
                dsimp [f]
                rw [show r - 1 - 1 = r - 2 by omega]
              rw [hfr, hfrm1]
              exact brenti_theorem_B hP hP0 htrace hr1 (le_trans hrk hkd)
                (fun i hi => hinc i (lt_of_lt_of_le hi hrk))
            have hres := kruskal_katona_sufficiency f k hf0 hkk
            exact ⟨colexComplex f k, hres.1, hres.2.1, hres.2.2⟩


end BrentiProblem210
