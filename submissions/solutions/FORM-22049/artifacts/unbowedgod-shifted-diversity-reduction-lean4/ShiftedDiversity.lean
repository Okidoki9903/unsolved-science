import Mathlib

/-!
# The `s`-diversity problem of Frankl and Kupavskii for shifted families

Source: P. Frankl, A. Kupavskii, "The Erdős Matching Conjecture and concentration inequalities",
arXiv:1806.08855v3, Problem 1 (Concluding remarks). For `F ⊆ C([n],k)` with `ν(F) ≤ s` put
`γ_s(F) = min_{|T| = s} #{A ∈ F : A ∩ T = ∅}`. The problem asks, for `n ≥ k(s+1)`, for the maximum of `γ_s`
over (shifted) families and when it is `max_{2 ≤ i ≤ k} γ_s(𝒜_i)`,
`𝒜_i = {A : |A ∩ [i(s+1)-1]| ≥ i}`.

Proved here:

* `reduction`: for shifted families the problem is equivalent to a union problem on `n - s` points: some
  shifted `F` with `ν(F) ≤ s` has `γ_s(F) ≥ N` iff some shifted `k`-uniform `G` on the last `n - s` points,
  any `s+1` members of which cover at most `(s+1)(k-1)` points, has `#G ≥ N`.
* `endpoint`: for `n = k(s+1)` the maximum over shifted families is `C(n-s-1,k) = γ_s(𝒜_k)`, for all
  `k, s ≥ 1`; so the inequality of the problem holds there.
* `general_fails`: shiftedness cannot be dropped there: for `(n,k,s) = (6,3,1)` a (non-shifted) family has
  diversity `5 > 4` (this failure for `s = 1` is stated in the source).
-/

namespace ShiftedDiversity

open Finset

variable {n k s : ℕ}

/-- A `k`-uniform family. -/
def Uniform {α : Type*} (k : ℕ) (F : Finset (Finset α)) : Prop := ∀ A ∈ F, #A = k

/-- Shifted: replacing an element by a smaller one outside the set stays in the family. -/
def Shifted (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ j ∈ A, ∀ i, i < j → i ∉ A → insert i (A.erase j) ∈ F

/-- `ν(F) ≤ s`. -/
def NuLe (s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ g : Fin (s + 1) → Finset (Fin n), (∀ i, g i ∈ F) → ∃ i j, i ≠ j ∧ ¬ Disjoint (g i) (g j)

/-- The members that avoid `T`. -/
def avoid (F : Finset (Finset (Fin n))) (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  {A ∈ F | Disjoint A T}

/-- `γ_s(F) ≥ N`. -/
def GammaGe (s : ℕ) (F : Finset (Finset (Fin n))) (N : ℕ) : Prop :=
  ∀ T : Finset (Fin n), #T = s → N ≤ #(avoid F T)

/-- `γ_s(F) = x`. -/
def IsGamma (s : ℕ) (F : Finset (Finset (Fin n))) (x : ℕ) : Prop :=
  IsLeast {y | ∃ T : Finset (Fin n), #T = s ∧ #(avoid F T) = y} x

/-- The first `s` points. -/
def I (n s : ℕ) : Finset (Fin n) := {x | (x : ℕ) < s}

lemma mem_I {x : Fin n} : x ∈ I n s ↔ (x : ℕ) < s := by simp [I]

lemma card_I (h : s ≤ n) : #(I n s) = s := by
  have : (I n s).map Fin.valEmbedding = range s := by
    ext y
    simp only [mem_map, mem_I, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
  rw [← card_map Fin.valEmbedding, this, card_range]

/-- Any `s+1` members (repetitions allowed) cover at most `(s+1)(k-1)` points. -/
def UnionProp (k s : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ g : Fin (s + 1) → Finset (Fin n), (∀ i, g i ∈ G) → #(univ.biUnion g) ≤ (s + 1) * (k - 1)

/-- Shifted families on the last `n - s` points. -/
def ShiftedAbove (s : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ G, Disjoint A (I n s)) ∧
    ∀ A ∈ G, ∀ j ∈ A, ∀ i, i < j → s ≤ (i : ℕ) → i ∉ A → insert i (A.erase j) ∈ G

/-! ### From shifted families to the union problem -/

/-- Simultaneous shifts of a block of elements. -/
lemma shift_block {F : Finset (Finset (Fin n))} (hF : Shifted F) {A D R : Finset (Fin n)} (hA : A ∈ F)
    (hD : D ⊆ A) (hc : #R = #D) (hlt : ∀ r ∈ R, ∀ d ∈ D, r < d) (hR : Disjoint R A) :
    (A \ D) ∪ R ∈ F := by
  induction hm : #D generalizing A D R with
  | zero =>
    have hD0 : D = ∅ := card_eq_zero.mp hm
    have hR0 : R = ∅ := card_eq_zero.mp (hc.trans hm)
    simpa [hD0, hR0] using hA
  | succ m ih =>
    obtain ⟨d, hd⟩ : D.Nonempty := card_pos.mp (by omega)
    obtain ⟨r, hr⟩ : R.Nonempty := card_pos.mp (by omega)
    have hrA : r ∉ A := disjoint_left.mp hR hr
    have hA' : insert r (A.erase d) ∈ F := hF A hA d (hD hd) r (hlt r hr d hd) hrA
    have key := ih (A := insert r (A.erase d)) (D := D.erase d) (R := R.erase r) hA'
      (fun x hx => mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1, hD (mem_erase.mp hx).2⟩))
      (by rw [card_erase_of_mem hr, card_erase_of_mem hd, hc])
      (fun x hx y hy => hlt x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
      (by
        rw [disjoint_left]
        intro x hx hx'
        rcases mem_insert.mp hx' with h | h
        · exact (mem_erase.mp hx).1 h
        · exact disjoint_left.mp hR (mem_erase.mp hx).2 (mem_erase.mp h).2)
      (by rw [card_erase_of_mem hd, hm]; rfl)
    have heq : (insert r (A.erase d) \ D.erase d) ∪ R.erase r = (A \ D) ∪ R := by
      ext x
      simp only [mem_union, mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro (⟨h1 | ⟨h1, h2⟩, h3⟩ | ⟨_, h⟩)
        · subst h1; exact Or.inr hr
        · exact Or.inl ⟨h2, fun hxD => h3 ⟨h1, hxD⟩⟩
        · exact Or.inr h
      · rintro (⟨h1, h2⟩ | h)
        · exact Or.inl ⟨Or.inr ⟨fun hx => h2 (hx ▸ hd), h1⟩, fun hx => h2 hx.2⟩
        · by_cases hx : x = r
          · subst hx
            refine Or.inl ⟨Or.inl rfl, fun hx => hrA (hD hx.2)⟩
          · exact Or.inr ⟨hx, h⟩
    rwa [heq] at key

/-- The members of a shifted family with `ν ≤ s` that avoid `[s]` have the union property. (For `s = 1` this
is a case of Lemma 13 in Frankl and Kupavskii, "Diversity", arXiv:1811.01111.) -/
theorem unionProp_avoid (hk : 1 ≤ k) (hsn : s ≤ n) {F : Finset (Finset (Fin n))} (hu : Uniform k F)
    (hF : Shifted F) (hν : NuLe s F) : UnionProp k s (avoid F (I n s)) := by
  intro g hg
  by_contra hcon
  push Not at hcon
  have hgF : ∀ i, g i ∈ F := fun i => (mem_filter.mp (hg i)).1
  have hgI : ∀ i, Disjoint (g i) (I n s) := fun i => (mem_filter.mp (hg i)).2
  -- the union of the first `m` sets
  let G : ℕ → Finset (Fin n) := fun m => if h : m < s + 1 then g ⟨m, h⟩ else ∅
  let U : ℕ → Finset (Fin n) := fun m => (range m).biUnion G
  have hUs : ∀ m, U (m + 1) = U m ∪ G m := by
    intro m; simp only [U, range_add_one, biUnion_insert, union_comm]
  have hUI : ∀ m, Disjoint (U m) (I n s) := by
    intro m
    rw [disjoint_biUnion_left]
    intro i _
    by_cases h : i < s + 1
    · simp only [G, h, dif_pos]; exact hgI _
    · simp only [G, h, dif_neg, not_false_iff]; exact disjoint_empty_left _
  have hUtop : U (s + 1) = univ.biUnion g := by
    ext x
    simp only [U, mem_biUnion, mem_range, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hx⟩
      simp only [G, hi, dif_pos] at hx
      exact ⟨_, hx⟩
    · rintro ⟨i, hx⟩
      refine ⟨i, i.2, ?_⟩
      simpa only [G, i.2, dif_pos] using hx
  -- for every `m ≤ s + 1` the first `m` sets can be made disjoint with the help of `m k - #U_m` points
  have main : ∀ m, m ≤ s + 1 → ∃ f : ℕ → Finset (Fin n), (∀ i < m, f i ∈ F) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (f i) (f j)) ∧
      (∀ i < m, f i ⊆ U m ∪ I n (m * k - #(U m))) ∧ #(U m) ≤ m * k := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp [U]⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, hfF, hfd, hfs, hUm⟩ := ih (by omega)
      have hGm : G m = g ⟨m, by omega⟩ := by simp only [G, show m < s + 1 by omega, dif_pos]
      have hGF : G m ∈ F := hGm ▸ hgF _
      have hGI : Disjoint (G m) (I n s) := hGm ▸ hgI _
      have hGc : #(G m) = k := hu _ hGF
      have hcard : #(U (m + 1)) + #(G m ∩ U m) = #(U m) + k := by
        rw [hUs, ← hGc, inter_comm]
        exact card_union_add_card_inter (U m) (G m)
      have hDle : #(G m ∩ U m) ≤ k := hGc ▸ card_le_card inter_subset_left
      have hmk : (m + 1) * k = m * k + k := by ring
      -- the final excess is at most `s`
      have hexc : (m + 1) * k - #(U (m + 1)) ≤ s := by
        have hmono : ∀ t, #(U (t + 1)) ≤ #(U t) + k := by
          intro t
          rw [hUs]
          refine (card_union_le _ _).trans ?_
          have : #(G t) ≤ k := by
            by_cases h : t < s + 1
            · simp only [G, h, dif_pos]; exact (hu _ (hgF _)).le
            · simp only [G, h, dif_neg, not_false_iff, card_empty]; omega
          omega
        have hmono' : ∀ t, #(U (m + 1 + t)) ≤ #(U (m + 1)) + t * k := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            have := hmono (m + 1 + t)
            rw [show m + 1 + (t + 1) = m + 1 + t + 1 by ring, show (t + 1) * k = t * k + k by ring]
            omega
        have h1 := hmono' (s + 1 - (m + 1))
        rw [show m + 1 + (s + 1 - (m + 1)) = s + 1 by omega, hUtop] at h1
        have h2 : (s + 1 - (m + 1)) * k = (s + 1) * k - (m + 1) * k := Nat.sub_mul _ _ _
        have h3 : (s + 1) * (k - 1) = (s + 1) * k - (s + 1) := by rw [Nat.mul_sub, mul_one]
        have h4 : (m + 1) * k ≤ (s + 1) * k := Nat.mul_le_mul_right _ hm
        have h5 : s + 1 ≤ (s + 1) * k := Nat.le_mul_of_pos_right _ hk
        omega
      let e := m * k - #(U m)
      let e' := (m + 1) * k - #(U (m + 1))
      have hee' : e' = e + #(G m ∩ U m) := by simp only [e, e']; omega
      let R : Finset (Fin n) := I n e' \ I n e
      have hRc : #R = #(G m ∩ U m) := by
        have hsub : I n e ⊆ I n e' := by
          intro x hx; rw [mem_I] at hx ⊢; omega
        rw [card_sdiff_of_subset hsub, card_I (by omega), card_I (by omega)]
        omega
      have hRI : R ⊆ I n s := by
        intro x hx
        have := mem_I.mp (mem_sdiff.mp hx).1
        rw [mem_I]
        omega
      have hnew : (G m \ (G m ∩ U m)) ∪ R ∈ F := by
        refine shift_block hF hGF inter_subset_left hRc ?_ ?_
        · intro r hr d hd
          have h1 := mem_I.mp (hRI hr)
          have h2 : ¬ ((d : ℕ) < s) := fun h =>
            disjoint_left.mp hGI (mem_inter.mp hd).1 (mem_I.mpr h)
          exact Fin.lt_def.mpr (by omega)
        · rw [disjoint_left]
          intro x hx hx'
          exact disjoint_left.mp hGI hx' (hRI hx)
      have hIe : I n e ⊆ I n s := by
        intro x hx; rw [mem_I] at hx ⊢; omega
      have hdis : ∀ i < m, Disjoint (f i) ((G m \ (G m ∩ U m)) ∪ R) := by
        intro i hi
        rw [disjoint_left]
        intro x hx hx'
        have h1 := hfs i hi hx
        rcases mem_union.mp h1 with h | h <;> rcases mem_union.mp hx' with h' | h'
        · exact (mem_sdiff.mp h').2 (mem_inter.mpr ⟨(mem_sdiff.mp h').1, h⟩)
        · exact disjoint_left.mp (hUI m) h (hRI h')
        · exact disjoint_left.mp hGI (mem_sdiff.mp h').1 (hIe h)
        · exact (mem_sdiff.mp h').2 h
      refine ⟨fun i => if i = m then (G m \ (G m ∩ U m)) ∪ R else f i, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h : i = m
        · simp only [h, if_true]; exact hnew
        · simp only [h, if_false]; exact hfF i (by omega)
      · intro i hi j hj hij
        by_cases h : i = m
        · have hj' : j ≠ m := by omega
          simp only [h, hj', if_true, if_false]
          exact (hdis j (by omega)).symm
        · by_cases h' : j = m
          · simp only [h, h', if_true, if_false]
            exact hdis i (by omega)
          · simp only [h, h', if_false]
            exact hfd i (by omega) j (by omega) hij
      · intro i hi
        have hIe' : I n e ⊆ I n e' := by
          intro x hx; rw [mem_I] at hx ⊢; omega
        by_cases h : i = m
        · simp only [h, if_true]
          intro x hx
          rcases mem_union.mp hx with h' | h'
          · rw [hUs]
            exact mem_union_left _ (mem_union_right _ (mem_sdiff.mp h').1)
          · exact mem_union_right _ (mem_sdiff.mp h').1
        · simp only [h, if_false]
          intro x hx
          rcases mem_union.mp (hfs i (by omega) hx) with h' | h'
          · rw [hUs]
            exact mem_union_left _ (mem_union_left _ h')
          · exact mem_union_right _ (hIe' h')
      · omega
  obtain ⟨f, hfF, hfd, -, -⟩ := main (s + 1) le_rfl
  obtain ⟨i, j, hij, hnd⟩ := hν (fun i => f i) (fun i => hfF i i.2)
  exact hnd (hfd i i.2 j j.2 (fun h => hij (Fin.ext h)))

/-! ### From the union problem to shifted families -/

/-- The shifted family with `ν ≤ s` made from a family on the last `n - s` points. -/
def lift (k s : ℕ) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  {A ∈ univ.powersetCard k | ∃ B ∈ G, A \ I n s ⊆ B}

lemma lift_uniform (G : Finset (Finset (Fin n))) : Uniform k (lift k s G) := fun _ hA =>
  (mem_powersetCard.mp (mem_filter.mp hA).1).2

lemma lift_shifted {G : Finset (Finset (Fin n))} (hG : ShiftedAbove s G) : Shifted (lift k s G) := by
  intro A hA j hj i hij hi
  obtain ⟨hA1, B, hB, hAB⟩ := mem_filter.mp hA
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [card_insert_of_notMem (fun h => hi (mem_erase.mp h).2), card_erase_of_mem hj,
      (mem_powersetCard.mp hA1).2]
    have : 0 < #A := card_pos.mpr ⟨j, hj⟩
    rw [(mem_powersetCard.mp hA1).2] at this
    omega
  · by_cases his : (i : ℕ) < s
    · refine ⟨B, hB, ?_⟩
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hx1 with rfl | h
      · exact absurd (mem_I.mpr his) hx2
      · exact hAB (mem_sdiff.mpr ⟨(mem_erase.mp h).2, hx2⟩)
    · have hjs : j ∉ I n s := by
        rw [mem_I]
        have := Fin.lt_def.mp hij
        omega
      have hjB : j ∈ B := hAB (mem_sdiff.mpr ⟨hj, hjs⟩)
      by_cases hiB : i ∈ B
      · refine ⟨B, hB, ?_⟩
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
        rcases mem_insert.mp hx1 with rfl | h
        · exact hiB
        · exact hAB (mem_sdiff.mpr ⟨(mem_erase.mp h).2, hx2⟩)
      · refine ⟨_, hG.2 B hB j hjB i hij (by omega) hiB, ?_⟩
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
        rcases mem_insert.mp hx1 with rfl | h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp h).1,
            hAB (mem_sdiff.mpr ⟨(mem_erase.mp h).2, hx2⟩)⟩)

lemma lift_nuLe (hk : 1 ≤ k) (hsn : s ≤ n) {G : Finset (Finset (Fin n))} (hU : UnionProp k s G) :
    NuLe s (lift k s G) := by
  intro g hg
  by_contra hcon
  push Not at hcon
  choose B hB hgB using fun i => (mem_filter.mp (hg i)).2
  have hcard : ∀ i, #(g i) = k := fun i => lift_uniform G _ (hg i)
  have h1 : (univ.biUnion g) \ I n s ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx1
    exact mem_biUnion.mpr ⟨i, mem_univ _, hgB i (mem_sdiff.mpr ⟨hi, hx2⟩)⟩
  have h2 : #(univ.biUnion g) = (s + 1) * k := by
    rw [card_biUnion (fun i _ j _ hij => hcon i j hij)]; simp [hcard]
  have h3 : #(univ.biUnion g) ≤ #((univ.biUnion g) \ I n s) + s := by
    have := le_card_sdiff (I n s) (univ.biUnion g)
    rw [card_I hsn] at this
    omega
  have h4 := (card_le_card h1).trans (hU B hB)
  have h5 : (s + 1) * (k - 1) = (s + 1) * k - (s + 1) := by rw [Nat.mul_sub, mul_one]
  have h6 : s + 1 ≤ (s + 1) * k := Nat.le_mul_of_pos_right _ hk
  omega

lemma lift_avoid {G : Finset (Finset (Fin n))} (hu : Uniform k G) (hG : ShiftedAbove s G) :
    avoid (lift k s G) (I n s) = G := by
  ext A
  simp only [avoid, lift, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨-, hA⟩, B, hB, hAB⟩, hd⟩
    rw [sdiff_eq_self_of_disjoint hd] at hAB
    rw [eq_of_subset_of_card_le hAB (by rw [hu B hB, hA])]
    exact hB
  · intro hA
    refine ⟨⟨⟨subset_univ _, hu A hA⟩, A, hA, sdiff_subset⟩, hG.1 A hA⟩

/-- For a shifted family the minimum in `γ_s` is attained for `T = [s]`. -/
lemma avoid_I_le {F : Finset (Finset (Fin n))} (hF : Shifted F) (T : Finset (Fin n)) (hT : #T = s)
    (hsn : s ≤ n) : #(avoid F (I n s)) ≤ #(avoid F T) := by
  induction hm : #(T \ I n s) generalizing T with
  | zero =>
    have hsub : T ⊆ I n s := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hm)
    rw [eq_of_subset_of_card_le hsub (by rw [card_I hsn, hT])]
  | succ m ih =>
    obtain ⟨j, hj⟩ : (T \ I n s).Nonempty := card_pos.mp (by omega)
    obtain ⟨hjT, hjI⟩ := mem_sdiff.mp hj
    have hc : #(I n s \ T) = #(T \ I n s) := by
      have h1 := card_sdiff_add_card_inter (I n s) T
      have h2 := card_sdiff_add_card_inter T (I n s)
      rw [card_I hsn] at h1
      rw [inter_comm] at h2
      omega
    obtain ⟨i, hi⟩ : (I n s \ T).Nonempty := card_pos.mp (by omega)
    obtain ⟨hiI, hiT⟩ := mem_sdiff.mp hi
    have hij : i < j := by
      rw [mem_I] at hiI hjI
      exact Fin.lt_def.mpr (by omega)
    let T' := insert i (T.erase j)
    have hT' : #T' = s := by
      rw [card_insert_of_notMem (fun h => hiT (mem_erase.mp h).2), card_erase_of_mem hjT, hT]
      have : 0 < #T := card_pos.mpr ⟨j, hjT⟩
      omega
    have hm' : #(T' \ I n s) = m := by
      have : T' \ I n s = (T \ I n s).erase j := by
        ext x
        simp only [T', mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
          · exact absurd hiI h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      rw [this, card_erase_of_mem hj, hm]; rfl
    refine (ih T' hT' hm').trans ?_
    -- replace `j` by `i` in the members that contain `j`
    refine card_le_card_of_injOn (fun A => if j ∈ A then insert i (A.erase j) else A) ?_ ?_
    · intro A hA
      obtain ⟨hAF, hAd⟩ := mem_filter.mp hA
      have hiA : i ∉ A := fun h => disjoint_left.mp hAd h (mem_insert_self _ _)
      have hAT : ∀ x ∈ A, x ≠ j → x ∉ T := fun x hx hxj hxT =>
        disjoint_left.mp hAd hx (mem_insert_of_mem (mem_erase.mpr ⟨hxj, hxT⟩))
      by_cases hjA : j ∈ A
      · simp only [hjA, if_true]
        refine mem_filter.mpr ⟨hF A hAF j hjA i hij hiA, ?_⟩
        rw [disjoint_left]
        intro x hx hxT
        rcases mem_insert.mp hx with rfl | h
        · exact hiT hxT
        · exact hAT x (mem_erase.mp h).2 (mem_erase.mp h).1 hxT
      · simp only [hjA, if_false]
        refine mem_filter.mpr ⟨hAF, ?_⟩
        rw [disjoint_left]
        intro x hx hxT
        exact hAT x hx (fun h => hjA (h ▸ hx)) hxT
    · intro A hA B hB hAB
      have hiA : i ∉ A := fun h =>
        disjoint_left.mp (mem_filter.mp hA).2 h (mem_insert_self _ _)
      have hiB : i ∉ B := fun h =>
        disjoint_left.mp (mem_filter.mp hB).2 h (mem_insert_self _ _)
      have rec_ : ∀ C : Finset (Fin n), i ∉ C → j ∈ C →
          insert j ((insert i (C.erase j)).erase i) = C := by
        intro C hC hj
        rw [erase_insert (fun h => hC (mem_erase.mp h).2), insert_erase hj]
      by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B
      · simp only [hjA, hjB, if_true] at hAB
        rw [← rec_ A hiA hjA, ← rec_ B hiB hjB, hAB]
      · simp only [hjA, hjB, if_true, if_false] at hAB
        exact absurd (hAB ▸ mem_insert_self i _) hiB
      · simp only [hjA, hjB, if_true, if_false] at hAB
        exact absurd (hAB ▸ mem_insert_self i _) hiA
      · simpa only [hjA, hjB, if_false] using hAB

/-- **Reduction.** For all `n ≥ s` and `k ≥ 1`: there is a shifted `k`-uniform family `F` on `[n]` with
`ν(F) ≤ s` and `γ_s(F) ≥ N` if and only if there is a shifted `k`-uniform family `G` on the last `n - s`
points, any `s+1` members of which cover at most `(s+1)(k-1)` points, with `#G ≥ N`. -/
theorem reduction (hk : 1 ≤ k) (hsn : s ≤ n) (N : ℕ) :
    (∃ F : Finset (Finset (Fin n)), Uniform k F ∧ Shifted F ∧ NuLe s F ∧ GammaGe s F N) ↔
      ∃ G : Finset (Finset (Fin n)), Uniform k G ∧ ShiftedAbove s G ∧ UnionProp k s G ∧ N ≤ #G := by
  constructor
  · rintro ⟨F, hu, hF, hν, hγ⟩
    refine ⟨avoid F (I n s), fun A hA => hu A (mem_filter.mp hA).1, ⟨fun A hA => (mem_filter.mp hA).2, ?_⟩,
      unionProp_avoid hk hsn hu hF hν, hγ _ (card_I hsn)⟩
    intro A hA j hj i hij his hi
    obtain ⟨hAF, hAd⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hF A hAF j hj i hij hi, ?_⟩
    rw [disjoint_left]
    intro x hx hxI
    rcases mem_insert.mp hx with rfl | h
    · rw [mem_I] at hxI; omega
    · exact disjoint_left.mp hAd (mem_erase.mp h).2 hxI
  · rintro ⟨G, hu, hG, hU, hN⟩
    refine ⟨lift k s G, lift_uniform G, lift_shifted hG, lift_nuLe hk hsn hU, ?_⟩
    intro T hT
    refine le_trans ?_ (avoid_I_le (lift_shifted hG) T hT hsn)
    rw [lift_avoid hu hG]
    exact hN

/-! ### The endpoint `n = k(s+1)` -/

section Cover

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma exists_perm {A B : Finset α} (h : #A = #B) : ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = B := by
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact e.extendSubtype_mem x hx

/-- The number of permutations that move `A` out of `G` depends only on the size of `A`. -/
lemma perm_count (G : Finset (Finset α)) {A B : Finset α} (h : #A = #B) :
    #{e : Equiv.Perm α | A.map e.toEmbedding ∉ G} = #{e : Equiv.Perm α | B.map e.toEmbedding ∉ G} := by
  obtain ⟨σ, rfl⟩ := exists_perm h
  refine (card_bij (fun e _ => e * σ) ?_ ?_ ?_).symm
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    rw [map_map] at he
    exact he
  · intro e _ e' _ hee
    exact mul_right_cancel hee
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨e * σ⁻¹, ?_, by group⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [map_map]
    have : σ.toEmbedding.trans (e * σ⁻¹).toEmbedding = e.toEmbedding := by
      ext x; simp
    rwa [this]

lemma perm_members {k : ℕ} {G : Finset (Finset α)} (hG : Uniform k G) (e : Equiv.Perm α) :
    #{A ∈ univ.powersetCard k | A.map e.toEmbedding ∉ G} = (Fintype.card α).choose k - #G := by
  have h1 : #{A ∈ (univ : Finset α).powersetCard k | A.map e.toEmbedding ∈ G} = #G := by
    refine card_bij (fun A _ => A.map e.toEmbedding) ?_ ?_ ?_
    · intro A hA; exact (mem_filter.mp hA).2
    · intro A _ B _ h; exact map_injective _ h
    · intro B hB
      refine ⟨B.map e.symm.toEmbedding, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, hG B hB]⟩, ?_⟩
        rw [map_map]
        have : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl α := by ext x; simp
        rwa [this, map_refl]
      · rw [map_map]
        have : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl α := by ext x; simp
        rw [this, map_refl]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset α).powersetCard k)
    (fun A => A.map e.toEmbedding ∈ G)
  rw [h1, card_powersetCard, card_univ] at h2
  omega

end Cover

/-- An arc of length `k` on the cycle `ℤ/m`. -/
def arc (m k : ℕ) (x : ZMod m) : Finset (ZMod m) := (range k).image fun i : ℕ => x + (i : ZMod m)

lemma card_arc {m k : ℕ} (h : k ≤ m) (x : ZMod m) : #(arc m k x) = k := by
  rw [arc, card_image_of_injOn, card_range]
  intro i hi j hj hij
  have hi' := mem_range.mp (mem_coe.mp hi)
  have hj' := mem_range.mp (mem_coe.mp hj)
  have h1 : ((i : ℕ) : ZMod m) = (j : ℕ) := add_left_cancel hij
  rw [ZMod.natCast_eq_natCast_iff] at h1
  exact Nat.ModEq.eq_of_lt_of_lt h1 (by omega) (by omega)

/-- Frankl's theorem for `s+1` sets, in the dual form: on `m = (s+1)(k-1)+1` points a family of `k`-sets
without `s+1` members that cover everything has at most `C(m-1,k)` members. (Proof with cyclic orders.) -/
theorem cover_bound {m k s : ℕ} (hk : 1 ≤ k) (hm : m = (s + 1) * (k - 1) + 1) [NeZero m]
    {G : Finset (Finset (ZMod m))} (hG : Uniform k G)
    (hcov : ∀ g : Fin (s + 1) → Finset (ZMod m), (∀ i, g i ∈ G) → univ.biUnion g ≠ univ) :
    #G ≤ (m - 1).choose k := by
  have hkm : k ≤ m := by
    have : k - 1 ≤ (s + 1) * (k - 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  -- in each cyclic order at least `k` arcs are missing
  have hB : ∀ e : Equiv.Perm (ZMod m),
      k ≤ #{x : ZMod m | (arc m k x).map e.toEmbedding ∉ G} := by
    intro e
    set B : Finset (ZMod m) := {x : ZMod m | (arc m k x).map e.toEmbedding ∉ G} with hBdef
    have hex : ∀ x : ZMod m, ∃ j : Fin (s + 1), x + (((j : ℕ) * (k - 1) : ℕ) : ZMod m) ∈ B := by
      intro x
      by_contra hcon
      push Not at hcon
      have hin : ∀ j : Fin (s + 1),
          (arc m k (x + (((j : ℕ) * (k - 1) : ℕ) : ZMod m))).map e.toEmbedding ∈ G := by
        intro j
        have := hcon j
        rw [hBdef, mem_filter] at this
        by_contra h
        exact this ⟨mem_univ _, h⟩
      refine hcov _ hin (eq_univ_iff_forall.mpr fun y => ?_)
      set t := (e.symm y - x).val with ht
      have htm : t < m := ZMod.val_lt _
      have hty : e.symm y = x + (t : ZMod m) := by
        rw [ht, ZMod.natCast_zmod_val]; ring
      obtain ⟨j, i, hj, hi, hji⟩ : ∃ j i : ℕ, j ≤ s ∧ i < k ∧ t = j * (k - 1) + i := by
        by_cases h : t < (s + 1) * (k - 1)
        · have hpos : 0 < k - 1 := by
            rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
            · rw [h0, mul_zero] at h; omega
            · exact h0
          refine ⟨t / (k - 1), t % (k - 1), ?_, ?_, ?_⟩
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr h)
          · have := Nat.mod_lt t hpos; omega
          · rw [mul_comm]; exact (Nat.div_add_mod t (k - 1)).symm
        · refine ⟨s, k - 1, le_rfl, by omega, ?_⟩
          have : (s + 1) * (k - 1) = s * (k - 1) + (k - 1) := by ring
          omega
      rw [mem_biUnion]
      refine ⟨⟨j, by omega⟩, mem_univ _, mem_map.mpr ⟨e.symm y, ?_, by simp⟩⟩
      rw [arc, mem_image]
      refine ⟨i, mem_range.mpr hi, ?_⟩
      rw [hty, hji]
      push_cast
      ring
    choose J hJ using hex
    have h1 : (univ : Finset (ZMod m)) ⊆ (univ : Finset (Fin (s + 1))).biUnion fun j =>
        B.image fun b => b - (((j : ℕ) * (k - 1) : ℕ) : ZMod m) := by
      intro x _
      rw [mem_biUnion]
      exact ⟨J x, mem_univ _, mem_image.mpr ⟨_, hJ x, by ring⟩⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    have h3 : ∑ j : Fin (s + 1), #(B.image fun b => b - (((j : ℕ) * (k - 1) : ℕ) : ZMod m)) ≤
        (s + 1) * #B := by
      refine (sum_le_sum fun j _ => card_image_le).trans ?_
      simp
    have h4 : m ≤ (s + 1) * #B := by
      have := h2.trans h3
      rwa [card_univ, ZMod.card] at this
    have h5 : (s + 1) * (k - 1) < (s + 1) * #B := by omega
    have h6 := lt_of_mul_lt_mul_left h5 (Nat.zero_le _)
    omega
  -- double counting
  set P := Fintype.card (Equiv.Perm (ZMod m)) with hP
  set N := #{e : Equiv.Perm (ZMod m) | (arc m k 0).map e.toEmbedding ∉ G} with hN
  have hPpos : 0 < P := Fintype.card_pos
  have c1 : k * P ≤ m * N := by
    calc k * P = ∑ _e : Equiv.Perm (ZMod m), k := by simp [hP, mul_comm]
      _ ≤ ∑ e : Equiv.Perm (ZMod m), #{x : ZMod m | (arc m k x).map e.toEmbedding ∉ G} :=
          sum_le_sum fun e _ => hB e
      _ = ∑ x : ZMod m, #{e : Equiv.Perm (ZMod m) | (arc m k x).map e.toEmbedding ∉ G} := by
          simp only [card_filter]; exact sum_comm
      _ = ∑ _x : ZMod m, N := sum_congr rfl fun x _ =>
          perm_count G (by rw [card_arc hkm, card_arc hkm])
      _ = m * N := by simp [ZMod.card]
  have c2 : m.choose k * N = P * (m.choose k - #G) := by
    calc m.choose k * N = ∑ _A ∈ (univ : Finset (ZMod m)).powersetCard k, N := by
          simp [card_powersetCard, ZMod.card]
      _ = ∑ A ∈ (univ : Finset (ZMod m)).powersetCard k,
            #{e : Equiv.Perm (ZMod m) | A.map e.toEmbedding ∉ G} := sum_congr rfl fun A hA =>
          perm_count G (by rw [card_arc hkm, (mem_powersetCard.mp hA).2])
      _ = ∑ e : Equiv.Perm (ZMod m),
            #{A ∈ (univ : Finset (ZMod m)).powersetCard k | A.map e.toEmbedding ∉ G} := by
          simp only [card_filter]; exact sum_comm
      _ = ∑ _e : Equiv.Perm (ZMod m), (m.choose k - #G) := sum_congr rfl fun e _ => by
          rw [perm_members hG e, ZMod.card]
      _ = P * (m.choose k - #G) := by simp [hP]
  have c3 : k * m.choose k ≤ m * (m.choose k - #G) := by
    have h : P * (k * m.choose k) ≤ P * (m * (m.choose k - #G)) := by
      calc P * (k * m.choose k) = (k * P) * m.choose k := by ring
        _ ≤ (m * N) * m.choose k := Nat.mul_le_mul_right _ c1
        _ = m * (m.choose k * N) := by ring
        _ = P * (m * (m.choose k - #G)) := by rw [c2]; ring
    exact le_of_mul_le_mul_left h hPpos
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have c4 : (l + 1) * l.choose j = (l + 1).choose (j + 1) * (j + 1) := Nat.add_one_mul_choose_eq l j
  have c5 : l.choose j ≤ (l + 1).choose (j + 1) - #G := by
    refine le_of_mul_le_mul_left ?_ (Nat.succ_pos l)
    rw [c4, mul_comm]
    exact c3
  have c6 : (l + 1).choose (j + 1) = l.choose j + l.choose (j + 1) := Nat.choose_succ_succ' l j
  have c7 : #G ≤ (l + 1).choose (j + 1) := by
    have hsub : G ⊆ univ.powersetCard (j + 1) := fun A hA =>
      mem_powersetCard.mpr ⟨subset_univ _, hG A hA⟩
    have := card_le_card hsub
    rwa [card_powersetCard, card_univ, ZMod.card] at this
  rw [Nat.add_sub_cancel]
  omega

/-- The families `𝒜_i(n,k,s)` of the source. -/
def Afam (n k s i : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun A : Finset (Fin n) =>
    i ≤ #(A.filter fun x : Fin n => (x : ℕ) < i * (s + 1) - 1)

lemma mem_Afam_top {A : Finset (Fin n)} :
    A ∈ Afam n k s k ↔ #A = k ∧ ∀ x ∈ A, (x : ℕ) < k * (s + 1) - 1 := by
  simp only [Afam, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    have := eq_of_subset_of_card_le (filter_subset (fun x : Fin n => (x : ℕ) < k * (s + 1) - 1) A)
      (by rw [h1]; exact h2)
    rw [← this] at hx
    exact (mem_filter.mp hx).2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [filter_true_of_mem h2, h1]

lemma Afam_top_uniform : Uniform k (Afam n k s k) := fun _ hA => (mem_Afam_top.mp hA).1

lemma Afam_top_shifted : Shifted (Afam n k s k) := by
  intro A hA j hj i hij hi
  obtain ⟨h1, h2⟩ := mem_Afam_top.mp hA
  refine mem_Afam_top.mpr ⟨?_, ?_⟩
  · rw [card_insert_of_notMem (fun h => hi (mem_erase.mp h).2), card_erase_of_mem hj, h1]
    have : 0 < #A := card_pos.mpr ⟨j, hj⟩
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · have := h2 j hj
      have := Fin.lt_def.mp hij
      omega
    · exact h2 x (mem_erase.mp h).2

lemma Afam_top_nu (hk : 1 ≤ k) : NuLe s (Afam n k s k) := by
  intro g hg
  by_contra hcon
  push Not at hcon
  have hcard : ∀ i, #(g i) = k := fun i => (mem_Afam_top.mp (hg i)).1
  have h1 : #(univ.biUnion g) = (s + 1) * k := by
    rw [card_biUnion (fun i _ j _ hij => hcon i j hij)]; simp [hcard]
  have h2 : #(univ.biUnion g) ≤ k * (s + 1) - 1 := by
    have hsub : (univ.biUnion g).map Fin.valEmbedding ⊆ range (k * (s + 1) - 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact mem_range.mpr ((mem_Afam_top.mp (hg i)).2 x hi)
    have := card_le_card hsub
    rwa [card_map, card_range] at this
  rw [h1, mul_comm] at h2
  have : 0 < k * (s + 1) := Nat.mul_pos hk (Nat.succ_pos s)
  omega

/-- `γ_s(𝒜_k) = C(n-s-1,k)` for `n = k(s+1)`. -/
lemma Afam_top_gamma (hk : 1 ≤ k) (hn : n = k * (s + 1)) :
    IsGamma s (Afam n k s k) ((n - s - 1).choose k) := by
  have hsn : s + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ hk
  have hav : ∀ T : Finset (Fin n), avoid (Afam n k s k) T = (I n (n - 1) \ T).powersetCard k := by
    intro T
    ext A
    rw [avoid, mem_filter, mem_Afam_top, mem_powersetCard, ← hn]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨mem_I.mpr (h2 x hx), disjoint_left.mp h3 hx⟩, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, fun x hx => mem_I.mp (mem_sdiff.mp (h1 hx)).1⟩,
        disjoint_left.mpr fun x hx => (mem_sdiff.mp (h1 hx)).2⟩
  constructor
  · refine ⟨I n s, card_I (by omega), ?_⟩
    have hsub : I n s ⊆ I n (n - 1) := by
      intro x hx; rw [mem_I] at hx ⊢; omega
    rw [hav, card_powersetCard, card_sdiff_of_subset hsub, card_I (by omega), card_I (by omega)]
    congr 1
    omega
  · rintro y ⟨T, hT, rfl⟩
    rw [hav, card_powersetCard]
    refine Nat.choose_le_choose k ?_
    have := le_card_sdiff T (I n (n - 1))
    rw [card_I (by omega), hT] at this
    omega

/-- The upper bound at the endpoint. -/
lemma endpoint_upper (hk : 1 ≤ k) (hn : n = k * (s + 1)) {F : Finset (Finset (Fin n))}
    (hu : Uniform k F) (hF : Shifted F) (hν : NuLe s F) {x : ℕ} (hx : IsGamma s F x) :
    x ≤ (n - s - 1).choose k := by
  have hsn : s + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ hk
  set m := (s + 1) * (k - 1) + 1 with hm
  haveI : NeZero m := ⟨by omega⟩
  have hnm : n - s = m := by
    have h1 : (s + 1) * (k - 1) = (s + 1) * k - (s + 1) := by rw [Nat.mul_sub, mul_one]
    have h2 : n = (s + 1) * k := by rw [hn, mul_comm]
    have h3 : s + 1 ≤ (s + 1) * k := Nat.le_mul_of_pos_right _ hk
    omega
  have hU := unionProp_avoid hk (by omega) hu hF hν
  -- identify the last `n - s` points with `ℤ/m`
  let W : Finset (Fin n) := (I n s)ᶜ
  have hW : Fintype.card {x // x ∈ W} = Fintype.card (ZMod m) := by
    rw [Fintype.card_coe, ZMod.card, card_compl, Fintype.card_fin, card_I (by omega), hnm]
  let φ : ZMod m ≃ {x // x ∈ W} := (Fintype.equivOfCardEq hW).symm
  let ψ : ZMod m ↪ Fin n := φ.toEmbedding.trans (Function.Embedding.subtype _)
  let G' : Finset (Finset (ZMod m)) := {B ∈ univ.powersetCard k | B.map ψ ∈ avoid F (I n s)}
  have hcard : #(avoid F (I n s)) = #G' := by
    refine (card_bij (fun B _ => B.map ψ) ?_ ?_ ?_).symm
    · intro B hB; exact (mem_filter.mp hB).2
    · intro B _ C _ h; exact map_injective _ h
    · intro A hA
      have hAW : ∀ y ∈ A, y ∈ W := fun y hy =>
        mem_compl.mpr (disjoint_left.mp (mem_filter.mp hA).2 hy)
      have hmap : (univ.filter fun z => ψ z ∈ A).map ψ = A := by
        ext y
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hy
          refine ⟨φ.symm ⟨y, hAW y hy⟩, ?_, ?_⟩ <;> simp [ψ, hy]
      refine ⟨univ.filter fun z => ψ z ∈ A, ?_, hmap⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by rw [hmap]; exact hA⟩
      rw [← card_map ψ, hmap]
      exact hu A (mem_filter.mp hA).1
  have hG' : Uniform k G' := fun B hB => (mem_powersetCard.mp (mem_filter.mp hB).1).2
  have hb := cover_bound hk hm hG' (by
    intro g hg hall
    have h1 := hU (fun i => (g i).map ψ) (fun i => (mem_filter.mp (hg i)).2)
    have h2 : univ.biUnion (fun i => (g i).map ψ) = (univ.biUnion g).map ψ := by
      ext y
      simp only [mem_biUnion, mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i, z, hz, rfl⟩; exact ⟨z, ⟨i, hz⟩, rfl⟩
      · rintro ⟨z, ⟨i, hz⟩, rfl⟩; exact ⟨i, z, hz, rfl⟩
    rw [h2, card_map, hall, card_univ, ZMod.card] at h1
    omega)
  have h3 : x ≤ #(avoid F (I n s)) := hx.2 ⟨I n s, card_I (by omega), rfl⟩
  rw [hcard] at h3
  have h4 : n - s - 1 = m - 1 := by omega
  rw [h4]
  exact h3.trans hb

/-- **The problem at the endpoint `n = k(s+1)`**, for all `k, s ≥ 1`: the maximum of `γ_s` over shifted
families with `ν ≤ s` is `C(n-s-1,k)`, attained by `𝒜_k`. -/
theorem endpoint (hk : 1 ≤ k) (hn : n = k * (s + 1)) :
    IsGreatest {x | ∃ F : Finset (Finset (Fin n)), Uniform k F ∧ Shifted F ∧ NuLe s F ∧ IsGamma s F x}
      ((n - s - 1).choose k) :=
  ⟨⟨Afam n k s k, Afam_top_uniform, Afam_top_shifted, Afam_top_nu hk, Afam_top_gamma hk hn⟩,
    fun _ ⟨_, hu, hF, hν, hx⟩ => endpoint_upper hk hn hu hF hν hx⟩

/-- So the inequality `γ_s(F) ≤ max_{2 ≤ i ≤ k} γ_s(𝒜_i)` of the problem holds there (with `i = k`). -/
theorem endpoint_inequality (hk : 2 ≤ k) (hn : n = k * (s + 1)) {F : Finset (Finset (Fin n))}
    (hu : Uniform k F) (hF : Shifted F) (hν : NuLe s F) {x : ℕ} (hx : IsGamma s F x) :
    ∃ i y, 2 ≤ i ∧ i ≤ k ∧ IsGamma s (Afam n k s i) y ∧ x ≤ y :=
  ⟨k, _, hk, le_rfl, Afam_top_gamma (by omega) hn, endpoint_upper (by omega) hn hu hF hν hx⟩

/-! ### Shiftedness cannot be dropped -/

/-- A family of ten triples on six points (the `2-(6,3,2)` design). -/
def design : Finset (Finset (Fin 6)) :=
  {{0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 5}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 5}, {2, 4, 5},
    {3, 4, 5}}

/-- For `(n,k,s) = (6,3,1)`, where `n = k(s+1)`, the inequality fails for a non-shifted family: `γ_1 = 5`,
but `γ_1(𝒜_2) ≤ 4` and `γ_1(𝒜_3) ≤ 4`. -/
theorem general_fails :
    Uniform 3 design ∧ NuLe 1 design ∧ GammaGe 1 design 5 ∧
      ∀ i ∈ ({2, 3} : Finset ℕ), ∀ x, IsGamma 1 (Afam 6 3 1 i) x → x ≤ 4 := by
  refine ⟨fun A hA => by revert A; decide +kernel, ?_, ?_, ?_⟩
  · intro g hg
    have h : ∀ A ∈ design, ∀ B ∈ design, ¬ Disjoint A B := by decide +kernel
    exact ⟨0, 1, by decide, h _ (hg 0) _ (hg 1)⟩
  · intro T hT
    obtain ⟨a, rfl⟩ := card_eq_one.mp hT
    revert a
    decide +kernel
  · intro i hi x hx
    have h : ∀ i ∈ ({2, 3} : Finset ℕ), #(avoid (Afam 6 3 1 i) {0}) ≤ 4 := by decide +kernel
    exact (hx.2 ⟨{0}, rfl, rfl⟩).trans (h i hi)

end ShiftedDiversity
