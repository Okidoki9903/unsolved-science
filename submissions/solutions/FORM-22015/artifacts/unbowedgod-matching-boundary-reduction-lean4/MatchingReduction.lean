import Mathlib

/-!
# Erdős' Matching Conjecture: the large-`n` range reduces to its left end point (FORM-22015)

Let `F` be a family of `k`-subsets of an `n`-set without `s + 1` pairwise disjoint members. Frankl
(JCTA 120 (2013)) proves `|F| ≤ C(n, k) - C(n - s, k)` for all `n ≥ (2s+1)k - s`; Erdős conjectured
that this bound holds whenever `n` is at least the point where `C(n, k) - C(n - s, k)` overtakes
`C((s+1)k - 1, k)`. `Star n k s` is this inequality, written as `|F| + C(n - s, k) ≤ C(n, k)`.

* `star_succ`: `Star n (k+1) s` and `Star n k s` imply `Star (n+1) (k+1) s` as soon as
  `(s+1)(k+1) ≤ n + 1`.
* `star_of_boundary`: for any nondecreasing threshold `N(k)` with `(s+1)k ≤ N(k) + 1` it is enough to
  prove `Star` at the single value `n = N(k)` for each `k`; it then holds for all `n ≥ N(k)`.
* `frankl_iff_boundary`: Frankl's theorem is equivalent to its case `n = (2s+1)k - s`.

The proof is the classical one: shift towards the smaller elements and split by the last element.
-/

namespace MatchingReduction

open Finset

/-- `F` contains no `s + 1` pairwise disjoint members. -/
def MatchLE (s : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ G ⊆ F, (G : Set (Finset ℕ)).PairwiseDisjoint id → G.card ≤ s

/-- Every family of `k`-subsets of `{0, …, n-1}` without `s + 1` pairwise disjoint members has at
most `C(n, k) - C(n - s, k)` members. -/
def Star (n k s : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), F ⊆ (range n).powersetCard k → MatchLE s F →
    F.card + (n - s).choose k ≤ n.choose k

/-- Replace `n` by `i` in `A` if `n ∈ A` and `i ∉ A`. -/
def sh (i n : ℕ) (A : Finset ℕ) : Finset ℕ := UV.compress {i} {n} A

theorem sh_of {i n : ℕ} {A : Finset ℕ} (hi : i ∉ A) (hn : n ∈ A) :
    sh i n A = (insert i A).erase n := by
  rw [sh, UV.compress, ite_eq_left]
  · ext x
    simp only [mem_sdiff, mem_union, mem_singleton, mem_erase, mem_insert]
    tauto
  · simp [hi, hn]

theorem sh_not {i n : ℕ} {A : Finset ℕ} (h : ¬ (i ∉ A ∧ n ∈ A)) : sh i n A = A := by
  rw [sh, UV.compress, ite_eq_right]
  simpa using h

/-- The shifted family. -/
def Sh (i n : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := UV.compression {i} {n} F

theorem mem_Sh {i n : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ Sh i n F ↔ A ∈ F ∧ sh i n A ∈ F ∨ A ∉ F ∧ ∃ B ∈ F, sh i n B = A :=
  UV.mem_compression

theorem card_Sh (i n : ℕ) (F : Finset (Finset ℕ)) : (Sh i n F).card = F.card :=
  UV.card_compression _ _ _

/-- A member of the shifted family that is not in `F` is an actual shift. -/
theorem new_mem {i n : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ} (h : A ∈ Sh i n F) (hA : A ∉ F) :
    i ∈ A ∧ n ∉ A ∧ (insert n A).erase i ∈ F := by
  rcases mem_Sh.1 h with h | ⟨-, B, hB, rfl⟩
  · exact absurd h.1 hA
  · by_cases hc : i ∉ B ∧ n ∈ B
    · rw [sh_of hc.1 hc.2] at hA ⊢
      have hin : i ≠ n := by rintro rfl; exact hc.1 hc.2
      refine ⟨by simp [hin], by simp, ?_⟩
      convert hB using 1
      ext x
      simp only [mem_erase, mem_insert]
      constructor
      · rintro ⟨h1, rfl | ⟨h2, rfl | h3⟩⟩
        · exact hc.2
        · exact absurd rfl h1
        · exact h3
      · intro hx
        refine ⟨by rintro rfl; exact hc.1 hx, ?_⟩
        by_cases hxn : x = n
        · exact Or.inl hxn
        · exact Or.inr ⟨hxn, Or.inr hx⟩
    · rw [sh_not hc] at hA
      exact absurd hB hA

theorem Sh_sub {i n k : ℕ} (hi : i < n) {F : Finset (Finset ℕ)}
    (hF : F ⊆ (range (n + 1)).powersetCard k) : Sh i n F ⊆ (range (n + 1)).powersetCard k := by
  intro A hA
  by_cases h : A ∈ F
  · exact hF h
  · obtain ⟨h1, h2, h3⟩ := new_mem hA h
    have h4 := mem_powersetCard.1 (hF h3)
    have hin : n ≠ i := by omega
    refine mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
    · by_cases hxi : x = i
      · rw [hxi, mem_range]; omega
      · exact h4.1 (mem_erase.2 ⟨hxi, mem_insert_of_mem hx⟩)
    · rw [← h4.2, card_erase_of_mem (mem_insert_of_mem h1), card_insert_of_notMem h2]
      omega

/-- Shifting does not create larger matchings. -/
theorem MatchLE.shift {s i n : ℕ} (hin : i ≠ n) {F : Finset (Finset ℕ)} (hF : MatchLE s F) :
    MatchLE s (Sh i n F) := by
  intro G hG hd
  by_cases hnew : ∃ A ∈ G, A ∉ F
  · obtain ⟨A, hAG, hAF⟩ := hnew
    obtain ⟨hiA, hnA, hA'⟩ := new_mem (hG hAG) hAF
    have hdis : ∀ B ∈ G, B ≠ A → Disjoint B A := fun B hB hBA => hd hB hAG hBA
    have hold : ∀ B ∈ G, B ≠ A → B ∈ F := by
      intro B hB hBA
      by_contra hBF
      exact disjoint_left.1 (hdis B hB hBA) (new_mem (hG hB) hBF).1 hiA
    -- replace `A` by `A - i + n` and a member `B ∋ n` by `B - n + i`
    let f : Finset ℕ → Finset ℕ := fun B => if B = A then (insert n A).erase i else sh i n B
    have hfA : f A = (insert n A).erase i := by simp [f]
    have hfB : ∀ B, B ≠ A → f B = sh i n B := fun B hB => by simp [f, hB]
    have hi : ∀ B ∈ G, B ≠ A → i ∉ B := fun B hB hBA h => disjoint_left.1 (hdis B hB hBA) h hiA
    have hfF : ∀ B ∈ G, f B ∈ F := by
      intro B hB
      by_cases hBA : B = A
      · rw [hBA, hfA]; exact hA'
      · rw [hfB B hBA]
        rcases mem_Sh.1 (hG hB) with h | h
        · exact h.2
        · exact absurd (hold B hB hBA) h.1
    have hmemB : ∀ B ∈ G, B ≠ A → ∀ x ∈ f B, (x = i ∧ n ∈ B) ∨ (x ∈ B ∧ x ≠ n) := by
      intro B hB hBA x hx
      rw [hfB B hBA] at hx
      by_cases hnB : n ∈ B
      · rw [sh_of (hi B hB hBA) hnB, mem_erase, mem_insert] at hx
        rcases hx.2 with h | h
        · exact Or.inl ⟨h, hnB⟩
        · exact Or.inr ⟨h, hx.1⟩
      · rw [sh_not (fun h => hnB h.2)] at hx
        exact Or.inr ⟨hx, fun h => hnB (h ▸ hx)⟩
    have hmemA : ∀ x ∈ f A, x = n ∨ (x ∈ A ∧ x ≠ i) := by
      intro x hx
      rw [hfA, mem_erase, mem_insert] at hx
      rcases hx.2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx.1⟩
    have hAB : ∀ B ∈ G, B ≠ A → Disjoint (f A) (f B) := by
      intro B hB hBA
      rw [disjoint_left]
      intro x hxA hxB
      rcases hmemA x hxA with rfl | ⟨h1, h2⟩
      · rcases hmemB B hB hBA _ hxB with ⟨h, -⟩ | ⟨-, h⟩
        · exact hin h.symm
        · exact h rfl
      · rcases hmemB B hB hBA _ hxB with ⟨h, -⟩ | ⟨h, -⟩
        · exact h2 h
        · exact disjoint_left.1 (hdis B hB hBA) h h1
    have hdf : ∀ B ∈ G, ∀ C ∈ G, B ≠ C → Disjoint (f B) (f C) := by
      intro B hB C hC hBC
      by_cases hBA : B = A
      · subst hBA; exact hAB C hC (Ne.symm hBC)
      by_cases hCA : C = A
      · subst hCA; exact (hAB B hB hBA).symm
      rw [disjoint_left]
      intro x hxB hxC
      have hd' := hd hB hC hBC
      rcases hmemB B hB hBA x hxB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hmemB C hC hCA x hxC with ⟨-, h4⟩ | ⟨h3, -⟩
        · exact disjoint_left.1 hd' h2 h4
        · exact hi C hC hCA (h1 ▸ h3)
      · rcases hmemB C hC hCA x hxC with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact hi B hB hBA (h3 ▸ h1)
        · exact disjoint_left.1 hd' h1 h3
    have hinj : Set.InjOn f G := by
      intro B hB C hC hBC
      by_contra hne
      have h0 := hdf B hB C hC hne
      rw [hBC, disjoint_self, bot_eq_empty] at h0
      have hne' : ∀ D ∈ G, f D = ∅ → D = ∅ := by
        intro D hD hDe
        by_cases hDA : D = A
        · rw [hDA, hfA] at hDe
          have : n ∈ (insert n A).erase i := by simp [hin.symm]
          rw [hDe] at this; simp at this
        · rw [hfB D hDA] at hDe
          by_cases hc : i ∉ D ∧ n ∈ D
          · rw [sh_of hc.1 hc.2] at hDe
            have : i ∈ (insert i D).erase n := by simp [hin]
            rw [hDe] at this; simp at this
          · rwa [sh_not hc] at hDe
      exact hne ((hne' B hB (hBC.trans h0)).trans (hne' C hC h0).symm)
    calc G.card = (G.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ s := hF _ (fun x hx => by
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hx
          exact hfF B hB) (by
          intro x hx y hy hxy
          obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hx)
          obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_coe.1 hy)
          exact hdf B hB C hC fun h => hxy (by rw [h]))
  · push Not at hnew
    exact hF G hnew hd

/-- Every family can be replaced by one of the same size that is stable under all shifts of the last
element. -/
theorem exists_stable {n k s : ℕ} (m : ℕ) : ∀ F : Finset (Finset ℕ),
    (F.filter (n ∈ ·)).card ≤ m → F ⊆ (range (n + 1)).powersetCard k → MatchLE s F →
    ∃ F' : Finset (Finset ℕ), F' ⊆ (range (n + 1)).powersetCard k ∧ MatchLE s F' ∧
      F'.card = F.card ∧ ∀ A ∈ F', ∀ i, i < n → n ∈ A → i ∉ A → (insert i A).erase n ∈ F' := by
  induction m with
  | zero =>
    intro F hm hF hs
    refine ⟨F, hF, hs, rfl, fun A hA i _ hn _ => ?_⟩
    have : A ∈ F.filter (n ∈ ·) := mem_filter.2 ⟨hA, hn⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 hm)] at this
    simp at this
  | succ m ih =>
    intro F hm hF hs
    by_cases hst : ∀ A ∈ F, ∀ i, i < n → n ∈ A → i ∉ A → (insert i A).erase n ∈ F
    · exact ⟨F, hF, hs, rfl, hst⟩
    · push Not at hst
      obtain ⟨A, hA, i, hi, hn, hiA, hnot⟩ := hst
      have hlt : ((Sh i n F).filter (n ∈ ·)).card < (F.filter (n ∈ ·)).card := by
        refine card_lt_card ⟨fun B hB => ?_, fun hsub => ?_⟩
        · obtain ⟨hB, hnB⟩ := mem_filter.1 hB
          refine mem_filter.2 ⟨?_, hnB⟩
          by_contra hBF
          exact (new_mem hB hBF).2.1 hnB
        · have := (mem_filter.1 (hsub (mem_filter.2 ⟨hA, hn⟩))).1
          rcases mem_Sh.1 this with h | h
          · rw [sh_of hiA hn] at h; exact hnot h.2
          · exact h.1 hA
      obtain ⟨F', h1, h2, h3, h4⟩ := ih (Sh i n F) (by omega) (Sh_sub hi hF)
        (hs.shift (by omega))
      exact ⟨F', h1, h2, h3.trans (card_Sh i n F), h4⟩

/-- The induction step in `n`. -/
theorem star_succ {n k s : ℕ} (hn : (s + 1) * (k + 1) ≤ n + 1) (h1 : Star n (k + 1) s)
    (h0 : Star n k s) : Star (n + 1) (k + 1) s := by
  intro F hF hs
  obtain ⟨F', hF', hs', hcard, hst⟩ := exists_stable (n := n) _ F le_rfl hF hs
  rw [← hcard]
  set A0 := F'.filter (n ∉ ·) with hA0
  set A1 := F'.filter (n ∈ ·) with hA1
  set L := A1.image (fun A => A.erase n) with hL
  have hsplit : F'.card = A0.card + A1.card := by
    rw [hA0, hA1, add_comm]; exact (card_filter_add_card_filter_not _).symm
  have hinj : Set.InjOn (fun A : Finset ℕ => A.erase n) (A1 : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    rw [← insert_erase (mem_filter.1 (mem_coe.1 hA)).2, ← insert_erase (mem_filter.1 (mem_coe.1 hB)).2]
    exact congrArg (insert n) hAB
  have hLcard : L.card = A1.card := card_image_of_injOn hinj
  have hLmem : ∀ B ∈ L, n ∉ B ∧ insert n B ∈ F' := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact ⟨by simp, by rw [insert_erase (mem_filter.1 hA).2]; exact (mem_filter.1 hA).1⟩
  have hLsub : L ⊆ (range n).powersetCard k := by
    intro B hB
    obtain ⟨hnB, hBF⟩ := hLmem B hB
    obtain ⟨h2, h3⟩ := mem_powersetCard.1 (hF' hBF)
    rw [card_insert_of_notMem hnB] at h3
    refine mem_powersetCard.2 ⟨fun x hx => ?_, by omega⟩
    have h4 := mem_range.1 (h2 (mem_insert_of_mem hx))
    have h5 : x ≠ n := fun h => hnB (h ▸ hx)
    exact mem_range.2 (by omega)
  have hA0sub : A0 ⊆ (range n).powersetCard (k + 1) := by
    intro A hA
    obtain ⟨hAF, hnA⟩ := mem_filter.1 hA
    obtain ⟨h2, h3⟩ := mem_powersetCard.1 (hF' hAF)
    refine mem_powersetCard.2 ⟨fun x hx => ?_, h3⟩
    have h4 := mem_range.1 (h2 hx)
    have h5 : x ≠ n := fun h => hnA (h ▸ hx)
    exact mem_range.2 (by omega)
  -- the link of the last element has no `s + 1` pairwise disjoint members
  have hLs : MatchLE s L := by
    intro G hG hd
    by_contra hcon
    obtain ⟨G', hG'G, hG'c⟩ := exists_subset_card_eq (show s + 1 ≤ G.card by omega)
    have hd' : ∀ B ∈ G', ∀ C ∈ G', B ≠ C → Disjoint B C := fun B hB C hC hBC =>
      hd (hG'G hB) (hG'G hC) hBC
    have hG'L : G' ⊆ L := hG'G.trans hG
    set X := G'.biUnion id with hX
    have hXc : X.card = (s + 1) * k := by
      have hsum : (G'.biUnion id).card = ∑ B ∈ G', B.card := card_biUnion hd'
      rw [hX, hsum, sum_congr rfl (fun B hB => (mem_powersetCard.1 (hLsub (hG'L hB))).2), sum_const,
        hG'c, smul_eq_mul]
    have hXn : X ⊆ range n := by
      intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.1 hx
      exact (mem_powersetCard.1 (hLsub (hG'L hB))).1 hxB
    have hYc : s ≤ (range n \ X).card := by
      rw [card_sdiff_of_subset hXn, card_range, hXc]
      have : (s + 1) * (k + 1) = (s + 1) * k + s + 1 := by ring
      omega
    obtain ⟨Y, hYs, hYc⟩ := exists_subset_card_eq hYc
    have hZc : (insert n Y).card = G'.card := by
      rw [card_insert_of_notMem, hYc, hG'c]
      intro h
      have := (mem_sdiff.1 (hYs h)).1
      simp at this
    obtain ⟨e⟩ : Nonempty (G' ≃ (insert n Y : Finset ℕ)) := ⟨equivOfCardEq hZc.symm⟩
    have hy : ∀ B : G', (e B : ℕ) = n ∨ ((e B : ℕ) ∈ Y) := fun B => mem_insert.1 (e B).2
    have hyX : ∀ B : G', (e B : ℕ) ∉ X := by
      intro B hBX
      rcases hy B with h | h
      · rw [h] at hBX
        have := hXn hBX
        simp at this
      · exact (mem_sdiff.1 (hYs h)).2 hBX
    let g : G' → Finset ℕ := fun B => insert (e B : ℕ) B.1
    have hsubX : ∀ B : G', B.1 ⊆ X := fun B x hx => mem_biUnion.2 ⟨B.1, B.2, hx⟩
    have hgF : ∀ B, g B ∈ F' := by
      intro B
      obtain ⟨hnB, hBF⟩ := hLmem B.1 (hG'L B.2)
      rcases hy B with h | h
      · simp only [g, h]; exact hBF
      · have h2 := mem_range.1 (mem_sdiff.1 (hYs h)).1
        have h3 : (e B : ℕ) ∉ insert n B.1 := by
          rw [mem_insert, not_or]
          exact ⟨by omega, fun hm => hyX B (hsubX B hm)⟩
        have := hst _ hBF (e B) h2 (mem_insert_self _ _) h3
        convert this using 1
        ext x
        simp only [g, mem_insert, mem_erase]
        constructor
        · rintro (hx | hx)
          · exact ⟨by omega, Or.inl hx⟩
          · exact ⟨fun hxn => hnB (hxn ▸ hx), Or.inr (Or.inr hx)⟩
        · rintro ⟨hxn, hx | hx | hx⟩
          · exact Or.inl hx
          · exact absurd hx hxn
          · exact Or.inr hx
    have hgd : ∀ B C : G', B ≠ C → Disjoint (g B) (g C) := by
      intro B C hBC
      have hBC' : B.1 ≠ C.1 := fun h => hBC (Subtype.ext h)
      have hdBC := hd' B.1 B.2 C.1 C.2 hBC'
      have hee : (e B : ℕ) ≠ (e C : ℕ) := fun h => hBC (e.injective (Subtype.ext h))
      rw [disjoint_left]
      intro x hxB hxC
      rcases mem_insert.1 hxB with h1 | h1 <;> rcases mem_insert.1 hxC with h2 | h2
      · exact hee (h1.symm.trans h2)
      · exact hyX B (h1 ▸ hsubX C h2)
      · exact hyX C (h2 ▸ hsubX B h1)
      · exact disjoint_left.1 hdBC h1 h2
    have hgi : Function.Injective g := by
      intro B C hBC
      by_contra hne
      have := hgd B C hne
      rw [hBC, disjoint_self, bot_eq_empty] at this
      exact absurd this (insert_nonempty _ _).ne_empty
    have hfin := hs' (univ.image g) (fun x hx => by
      obtain ⟨B, -, rfl⟩ := mem_image.1 hx
      exact hgF B) (by
      intro x hx y hy hxy
      obtain ⟨B, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨C, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      exact hgd B C fun h => hxy (by rw [h]))
    rw [card_image_of_injective _ hgi, card_univ, Fintype.card_coe, hG'c] at hfin
    omega
  have e0 := h1 A0 hA0sub (fun G hG hd => hs' G (hG.trans (filter_subset _ _)) hd)
  have e1 := h0 L hLsub hLs
  have hsn : n + 1 - s = (n - s) + 1 := by
    have : s + 1 ≤ (s + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hsn, Nat.choose_succ_succ' (n - s) k, Nat.choose_succ_succ' n k, hsplit]
  omega

theorem star_one {n s : ℕ} (hn : s ≤ n) : Star n 1 s := by
  intro F hF hs
  rw [Nat.choose_one_right, Nat.choose_one_right]
  have := hs F subset_rfl (by
    intro A hA B hB hAB
    obtain ⟨a, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 (hF (mem_coe.1 hA))).2
    obtain ⟨b, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 (hF (mem_coe.1 hB))).2
    simpa [Function.onFun, eq_comm] using fun h => hAB (by rw [h]))
  omega

/-- **Reduction to the boundary.** If the threshold `N` is nondecreasing and `(s+1)k ≤ N k + 1`, the
bound for all `n ≥ N k` follows from the bound at `n = N k`. -/
theorem star_of_boundary {s : ℕ} (N : ℕ → ℕ) (hmono : ∀ k, 1 ≤ k → N k ≤ N (k + 1))
    (hN : ∀ k, 1 ≤ k → (s + 1) * k ≤ N k + 1) (hb : ∀ k, 2 ≤ k → Star (N k) k s) :
    ∀ k, 1 ≤ k → ∀ n, N k ≤ n → Star n k s := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn
    have := hN 1 le_rfl
    exact star_one (by omega)
  | succ k hk ih =>
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hb (k + 1) (by omega)
    | succ n hn ihn =>
      have h1 := hN (k + 1) (by omega)
      have h2 := hmono k hk
      exact star_succ (by omega) ihn (ih n (h2.trans hn))

/-- Frankl's theorem (the bound for all `n ≥ (2s+1)k - s`) is equivalent to its boundary case
`n = (2s+1)k - s`. -/
theorem frankl_iff_boundary (s : ℕ) :
    (∀ k, 1 ≤ k → ∀ n, (2 * s + 1) * k - s ≤ n → Star n k s) ↔
      ∀ k, 2 ≤ k → Star ((2 * s + 1) * k - s) k s := by
  refine ⟨fun h k hk => h k (by omega) _ le_rfl, fun h => ?_⟩
  refine star_of_boundary (fun k => (2 * s + 1) * k - s) (fun k _ => ?_) (fun k hk => ?_) h
  · exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _
  · have h1 : (2 * s + 1) * k = (s + 1) * k + s * k := by ring
    have h2 : s ≤ s * k := Nat.le_mul_of_pos_right _ hk
    omega

end MatchingReduction
