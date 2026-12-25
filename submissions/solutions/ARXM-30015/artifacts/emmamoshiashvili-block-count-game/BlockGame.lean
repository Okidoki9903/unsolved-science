import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# The even-number game `G_k` is a block-count game

Game (Barmpalias–Zhang–Zhan, arXiv:2304.03030; Problem 14.3 of arXiv:2608.26628v2). The definitions
`LegalP1Move`, `LegalP2Move`, `P1Wins` are copied verbatim from the merged ARXM-30015 reduction
(`k-sandhu-even-number-game-reduction/ARXM30015.lean`).

Call an even number *open* if Player 2 has not played it. The open evens cut `ℕ` into blocks. Tokens
alternate: block `0`, open even, block, open even, ...; blocks have even index, open evens odd index.
Only the number `c j` of numbers in token `j` that Player 1 has not played matters:

* Player 1 removes `k` units (a multiset `M` of token indices with `count j M ≤ c j`);
* Player 2 picks an open even (odd index `t`) between the least and greatest index of `M` and merges it
  with the two neighbouring blocks (`fuse t`).

`p1Wins_iff_bWins` proves the two games equivalent from every position and for every `k`;
`p1Wins_start_iff` is the initial position. Nothing is claimed about who wins for `k ≥ 4`.
-/

namespace ARXM30015

def LegalP1Move (k : ℕ) (p1 A : Finset ℕ) : Prop :=
  A.card = k ∧ Disjoint A p1

def LegalP2Move (p2 A : Finset ℕ) (e : ℕ) : Prop :=
  Even e ∧ e ∉ p2 ∧ (∃ a ∈ A, a ≤ e) ∧ (∃ b ∈ A, e ≤ b)

inductive P1Wins (k : ℕ) : Finset ℕ → Finset ℕ → Prop
  | step {p1 p2 A : Finset ℕ}
      (hA : LegalP1Move k p1 A)
      (hresp : ∀ e : ℕ, LegalP2Move p2 A e → P1Wins k (p1 ∪ A) (p2 ∪ {e})) :
      P1Wins k p1 p2

/-! ### The block-count game -/

/-- Merge token `t` with its two neighbours into token `t - 1`. -/
def fuse (t : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j + 1 < t then c j
  else if j + 1 = t then c j + c (j + 1) + c (j + 2)
  else c (j + 2)

/-- Player 1 wins the block-count game from the counts `c`. -/
inductive BWins (k : ℕ) : (ℕ → ℕ) → Prop
  | step {c : ℕ → ℕ} (M : Multiset ℕ) (hcard : M.card = k) (hle : ∀ j, M.count j ≤ c j)
      (hresp : ∀ t : ℕ, Odd t → (∃ i ∈ M, i ≤ t) → (∃ j ∈ M, t ≤ j) →
        BWins k (fuse t (fun j => c j - M.count j))) :
      BWins k c

/-! ### From numbers to tokens -/

/-- Number of open evens below `m`. -/
def cnt (p2 : Finset ℕ) (m : ℕ) : ℕ := ((Finset.range m).filter (fun e => Even e ∧ e ∉ p2)).card

/-- Token containing `n`. -/
def tok (p2 : Finset ℕ) (n : ℕ) : ℕ := cnt p2 n + cnt p2 (n + 1)

theorem cnt_succ (p2 : Finset ℕ) (m : ℕ) :
    cnt p2 (m + 1) = cnt p2 m + if Even m ∧ m ∉ p2 then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem cnt_mono (p2 : Finset ℕ) {a b : ℕ} (h : a ≤ b) : cnt p2 a ≤ cnt p2 b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cnt_succ]; omega

theorem tok_mono (p2 : Finset ℕ) {a b : ℕ} (h : a ≤ b) : tok p2 a ≤ tok p2 b :=
  Nat.add_le_add (cnt_mono p2 h) (cnt_mono p2 (Nat.succ_le_succ h))

theorem tok_open {p2 : Finset ℕ} {e : ℕ} (he : Even e) (hn : e ∉ p2) :
    tok p2 e = 2 * cnt p2 e + 1 := by
  have := cnt_succ p2 e
  rw [if_pos ⟨he, hn⟩] at this
  unfold tok; omega

theorem tok_not_open {p2 : Finset ℕ} {e : ℕ} (h : ¬ (Even e ∧ e ∉ p2)) :
    tok p2 e = 2 * cnt p2 e := by
  have := cnt_succ p2 e
  rw [if_neg h] at this
  unfold tok; omega

theorem open_of_odd {p2 : Finset ℕ} {e : ℕ} (h : Odd (tok p2 e)) : Even e ∧ e ∉ p2 := by
  by_contra hc
  rw [tok_not_open hc] at h
  exact (Nat.not_odd_iff_even.mpr ⟨cnt p2 e, by omega⟩) h

theorem lt_tok_of_open {p2 : Finset ℕ} {e n : ℕ} (he : Even e) (hn : e ∉ p2) (h : e < n) :
    tok p2 e < tok p2 n := by
  have h1 := cnt_succ p2 e
  rw [if_pos ⟨he, hn⟩] at h1
  have h2 := cnt_mono p2 (Nat.succ_le_of_lt h)
  have h3 := cnt_mono p2 (Nat.le_succ n)
  rw [tok_open he hn]
  unfold tok
  simp only [Nat.succ_eq_add_one] at h2 h3
  omega

theorem tok_lt_of_open {p2 : Finset ℕ} {e n : ℕ} (he : Even e) (hn : e ∉ p2) (h : n < e) :
    tok p2 n < tok p2 e := by
  have h2 := cnt_mono p2 (Nat.succ_le_of_lt h)
  have h3 := cnt_mono p2 (Nat.le_succ n)
  rw [tok_open he hn]
  unfold tok
  simp only [Nat.succ_eq_add_one] at h2 h3
  omega

theorem half_le_cnt (p2 : Finset ℕ) (m : ℕ) : m / 2 ≤ cnt p2 m + p2.card := by
  have hsub : (Finset.range (m / 2)).image (fun i => 2 * i) ⊆
      ((Finset.range m).filter (fun e => Even e ∧ e ∉ p2)) ∪ p2 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    by_cases hp : 2 * i ∈ p2
    · exact Finset.mem_union_right _ hp
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, hp⟩)
      exact even_two_mul i
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b (h : 2 * a = 2 * b) => by omega),
    Finset.card_range] at h1
  exact h1.trans (Finset.card_union_le _ _)

theorem fiber_bound {p2 : Finset ℕ} {n j : ℕ} (h : tok p2 n = j) : n < 2 * (j + p2.card) + 2 := by
  have := half_le_cnt p2 n
  unfold tok at h
  omega

/-- Every odd index is the token of some open even. -/
theorem exists_open (p2 : Finset ℕ) {t : ℕ} (ht : Odd t) :
    ∃ e, Even e ∧ e ∉ p2 ∧ tok p2 e = t := by
  obtain ⟨i, rfl⟩ := ht
  have hex : ∃ m, i < cnt p2 m := by
    refine ⟨2 * (i + p2.card + 1), ?_⟩
    have := half_le_cnt p2 (2 * (i + p2.card + 1))
    omega
  classical
  have hspec := Nat.find_spec hex
  set m := Nat.find hex with hm
  cases hmm : m with
  | zero => rw [hmm] at hspec; simp [cnt] at hspec
  | succ e =>
    have hmin : ¬ i < cnt p2 e := Nat.find_min hex (by omega)
    rw [hmm, cnt_succ] at hspec
    have ho : Even e ∧ e ∉ p2 := by
      by_contra hc
      rw [if_neg hc] at hspec
      omega
    rw [if_pos ho] at hspec
    exact ⟨e, ho.1, ho.2, by rw [tok_open ho.1 ho.2]; omega⟩

/-- Free numbers (not played by Player 1) in token `j`. -/
def free (p1 p2 : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range (2 * (j + p2.card) + 2)).filter (fun n => n ∉ p1 ∧ tok p2 n = j)

theorem mem_free {p1 p2 : Finset ℕ} {j n : ℕ} : n ∈ free p1 p2 j ↔ n ∉ p1 ∧ tok p2 n = j := by
  unfold free
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨fiber_bound h.2, h⟩⟩

/-- Block counts of a position of `G_k`. -/
def enc (p1 p2 : Finset ℕ) (j : ℕ) : ℕ := (free p1 p2 j).card

/-! ### Player 2's move merges three tokens -/

theorem cnt_play {p2 : Finset ℕ} {e : ℕ} (he : Even e) (hn : e ∉ p2) (m : ℕ) :
    cnt p2 m = cnt (p2 ∪ {e}) m + if e < m then 1 else 0 := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, cnt_succ, ih]
    by_cases hme : m = e
    · subst hme
      simp [he, hn]
    · have h1 : (Even m ∧ m ∉ p2 ∪ {e}) ↔ (Even m ∧ m ∉ p2) := by simp [hme]
      have h2 : (e < m + 1) ↔ e < m := by omega
      simp only [h1, h2]
      omega

theorem tok_play {p2 : Finset ℕ} {e : ℕ} (he : Even e) (hn : e ∉ p2) (n : ℕ) :
    tok (p2 ∪ {e}) n =
      if tok p2 n < tok p2 e then tok p2 n
      else if tok p2 n = tok p2 e then tok p2 e - 1 else tok p2 n - 2 := by
  have h1 := cnt_play he hn n
  have h2 := cnt_play he hn (n + 1)
  rcases lt_trichotomy n e with h | h | h
  · rw [if_pos (tok_lt_of_open he hn h)]
    rw [if_neg (by omega)] at h1 h2
    unfold tok; omega
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl]
    rw [if_neg (by omega)] at h1
    rw [if_pos (by omega)] at h2
    unfold tok; omega
  · have h3 := lt_tok_of_open he hn h
    rw [if_neg (by omega), if_neg (by omega)]
    rw [if_pos h] at h1
    rw [if_pos (by omega)] at h2
    unfold tok; omega

theorem enc_play {p1 p2 : Finset ℕ} {e : ℕ} (he : Even e) (hn : e ∉ p2) :
    enc p1 (p2 ∪ {e}) = fuse (tok p2 e) (enc p1 p2) := by
  have hpos : 1 ≤ tok p2 e := by rw [tok_open he hn]; omega
  funext j
  unfold fuse
  split_ifs with h1 h2
  · unfold enc
    congr 1
    ext n
    rw [mem_free, mem_free, tok_play he hn n]
    refine and_congr_right fun _ => ?_
    split_ifs <;> omega
  · unfold enc
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      rw [Finset.mem_union, Finset.mem_union, mem_free, mem_free, mem_free, mem_free,
        tok_play he hn n, ← and_or_left, ← and_or_left]
      refine and_congr_right fun _ => ?_
      split_ifs <;> omega
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_union, mem_free, mem_free] at hn1
      rw [mem_free] at hn2
      omega
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [mem_free] at hn1 hn2
      omega
  · unfold enc
    congr 1
    ext n
    rw [mem_free, mem_free, tok_play he hn n]
    refine and_congr_right fun _ => ?_
    split_ifs <;> omega

/-! ### Player 1's move removes units -/

theorem count_tok (p2 A : Finset ℕ) (j : ℕ) :
    (A.val.map (tok p2)).count j = (A.filter (fun n => tok p2 n = j)).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  refine Multiset.filter_congr fun x _ => eq_comm

theorem count_le_enc {p1 p2 A : Finset ℕ} (hd : Disjoint A p1) (j : ℕ) :
    (A.val.map (tok p2)).count j ≤ enc p1 p2 j := by
  rw [count_tok]
  refine Finset.card_le_card fun n hn => ?_
  rw [Finset.mem_filter] at hn
  exact mem_free.mpr ⟨Finset.disjoint_left.mp hd hn.1, hn.2⟩

theorem enc_remove {p1 p2 A : Finset ℕ} (hd : Disjoint A p1) :
    enc (p1 ∪ A) p2 = fun j => enc p1 p2 j - (A.val.map (tok p2)).count j := by
  funext j
  rw [count_tok]
  unfold enc
  rw [← Finset.card_sdiff_of_subset]
  · congr 1
    ext n
    rw [mem_free, Finset.mem_sdiff, mem_free, Finset.mem_filter, Finset.mem_union]
    tauto
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact mem_free.mpr ⟨Finset.disjoint_left.mp hd hn.1, hn.2⟩

/-- Every removal of units comes from a set of numbers. -/
theorem exists_set {p1 p2 : Finset ℕ} (M : Multiset ℕ) (hle : ∀ j, M.count j ≤ enc p1 p2 j) :
    ∃ A : Finset ℕ, Disjoint A p1 ∧ A.val.map (tok p2) = M := by
  classical
  choose f hf hfc using fun j => Finset.exists_subset_card_eq (hle j)
  have hft : ∀ j n, n ∈ f j → n ∉ p1 ∧ tok p2 n = j := fun j n hn => mem_free.mp (hf j hn)
  refine ⟨M.toFinset.biUnion f, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro n hn
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
    exact (hft j n hj).1
  · ext j
    rw [count_tok, ← hfc j]
    congr 1
    ext n
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨i, _, hi⟩, hj⟩
      have := (hft i n hi).2
      rw [this] at hj
      exact hj ▸ hi
    · intro hn
      refine ⟨⟨j, ?_, hn⟩, (hft j n hn).2⟩
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, ← hfc j]
      exact Finset.card_pos.mpr ⟨n, hn⟩

/-! ### The equivalence -/

theorem bWins_of_p1Wins {k : ℕ} {p1 p2 : Finset ℕ} (h : P1Wins k p1 p2) : BWins k (enc p1 p2) := by
  induction h with
  | @step p1 p2 A hA _ ih =>
    refine BWins.step (A.val.map (tok p2)) (by rw [Multiset.card_map]; exact hA.1)
      (count_le_enc hA.2) ?_
    rintro t ht ⟨i, hi, hit⟩ ⟨j, hj, htj⟩
    obtain ⟨e, he, hn, rfl⟩ := exists_open p2 ht
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hj
    have hae : a ≤ e := by
      by_contra hc
      have := lt_tok_of_open he hn (not_le.mp hc)
      omega
    have heb : e ≤ b := by
      by_contra hc
      have := tok_lt_of_open he hn (not_le.mp hc)
      omega
    have := ih e ⟨he, hn, ⟨a, ha, hae⟩, ⟨b, hb, heb⟩⟩
    rwa [enc_play he hn, enc_remove hA.2] at this

theorem p1Wins_of_bWins {k : ℕ} {c : ℕ → ℕ} (h : BWins k c) :
    ∀ p1 p2 : Finset ℕ, enc p1 p2 = c → P1Wins k p1 p2 := by
  induction h with
  | step M hcard hle _ ih =>
    rintro p1 p2 rfl
    obtain ⟨A, hd, rfl⟩ := exists_set M hle
    refine P1Wins.step (A := A) ⟨by rw [Multiset.card_map] at hcard; exact hcard, hd⟩ ?_
    rintro e ⟨he, hn, ⟨a, ha, hae⟩, ⟨b, hb, heb⟩⟩
    refine ih (tok p2 e) (by rw [tok_open he hn]; exact ⟨_, rfl⟩)
      ⟨_, Multiset.mem_map_of_mem _ ha, tok_mono p2 hae⟩
      ⟨_, Multiset.mem_map_of_mem _ hb, tok_mono p2 heb⟩ _ _ ?_
    rw [enc_play he hn, enc_remove hd]

/-- **Reduction.** `G_k` from any position is equivalent to the block-count game on its counts. -/
theorem p1Wins_iff_bWins (k : ℕ) (p1 p2 : Finset ℕ) : P1Wins k p1 p2 ↔ BWins k (enc p1 p2) :=
  ⟨bWins_of_p1Wins, fun h => p1Wins_of_bWins h p1 p2 rfl⟩

/-- Start: an empty block (nothing lies below `0`), then one unit everywhere. -/
def start (j : ℕ) : ℕ := if j = 0 then 0 else 1

theorem cnt_empty (m : ℕ) : cnt ∅ m = (m + 1) / 2 := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, ih]
    by_cases h : Even m
    · rw [if_pos ⟨h, by simp⟩]; obtain ⟨r, rfl⟩ := h; omega
    · rw [if_neg (fun hc => h hc.1)]
      obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp h
      omega

theorem tok_empty (n : ℕ) : tok ∅ n = n + 1 := by
  unfold tok; rw [cnt_empty, cnt_empty]; omega

theorem enc_empty : enc ∅ ∅ = start := by
  funext j
  unfold enc start
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    rw [mem_free, tok_empty] at hn
    omega
  · rw [Finset.card_eq_one]
    refine ⟨j - 1, ?_⟩
    ext n
    rw [mem_free, tok_empty, Finset.mem_singleton]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
    omega

/-- `G_k` itself is the block-count game from `start`. -/
theorem p1Wins_start_iff (k : ℕ) : P1Wins k ∅ ∅ ↔ BWins k start := by
  rw [p1Wins_iff_bWins, enc_empty]

/-! ### Two tools for the block-count game -/

theorem fuse_mono (t : ℕ) {c d : ℕ → ℕ} (h : ∀ j, c j ≤ d j) (j : ℕ) : fuse t c j ≤ fuse t d j := by
  have h0 := h j
  have h1 := h (j + 1)
  have h2 := h (j + 2)
  unfold fuse
  split_ifs <;> omega

/-- More units never hurt Player 1. -/
theorem BWins.mono {k : ℕ} {c : ℕ → ℕ} (h : BWins k c) :
    ∀ d : ℕ → ℕ, (∀ j, c j ≤ d j) → BWins k d := by
  induction h with
  | step M hcard hle _ ih =>
    intro d hd
    refine BWins.step M hcard (fun j => (hle j).trans (hd j)) fun t ht hi hj => ?_
    exact ih t ht hi hj _ (fuse_mono t fun j => Nat.sub_le_sub_right (hd j) _)

/-- A block with at least `k` units wins at once for Player 1. -/
theorem bWins_of_block {k i : ℕ} {c : ℕ → ℕ} (h : k ≤ c (2 * i)) : BWins k c := by
  refine BWins.step (Multiset.replicate k (2 * i)) (Multiset.card_replicate _ _) (fun j => ?_) ?_
  · rw [Multiset.count_replicate]
    split_ifs with hj
    · subst hj; exact h
    · exact Nat.zero_le _
  · rintro t ht ⟨a, ha, hat⟩ ⟨b, hb, htb⟩
    have h1 := Multiset.eq_of_mem_replicate ha
    have h2 := Multiset.eq_of_mem_replicate hb
    obtain ⟨r, rfl⟩ := ht
    omega

/-- Player 2 survives from `S` if he can answer every move and stay in `S`. -/
theorem not_bWins_of_invariant {k : ℕ} (S : (ℕ → ℕ) → Prop)
    (hS : ∀ c, S c → ∀ M : Multiset ℕ, M.card = k → (∀ j, M.count j ≤ c j) →
      ∃ t, Odd t ∧ (∃ i ∈ M, i ≤ t) ∧ (∃ j ∈ M, t ≤ j) ∧ S (fuse t (fun j => c j - M.count j)))
    {c : ℕ → ℕ} (hc : S c) : ¬ BWins k c := by
  intro h
  induction h with
  | step M hcard hle _ ih =>
    obtain ⟨t, ht, hi, hj, hs⟩ := hS _ hc M hcard hle
    exact ih t ht hi hj hs

/-- Consequently: an invariant containing `start` refutes a Player 1 win in `G_k`. -/
theorem not_p1Wins_of_invariant {k : ℕ} (S : (ℕ → ℕ) → Prop)
    (hS : ∀ c, S c → ∀ M : Multiset ℕ, M.card = k → (∀ j, M.count j ≤ c j) →
      ∃ t, Odd t ∧ (∃ i ∈ M, i ≤ t) ∧ (∃ j ∈ M, t ≤ j) ∧ S (fuse t (fun j => c j - M.count j)))
    (h0 : S start) : ¬ P1Wins k ∅ ∅ :=
  fun h => not_bWins_of_invariant S hS h0 ((p1Wins_start_iff k).mp h)

end ARXM30015
