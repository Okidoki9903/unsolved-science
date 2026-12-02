/-
Conjecture 1.1.03.8 of "Ten Conferences WORDS: Open Problems and Conjectures"
(Jean Néraud, arXiv:1705.04055; stated by James Currie at WORDS 2003):

    If a pattern `p` is k-avoidable, then a k-letter circular word of length |p|
    avoiding `p` exists.

Scope.  A *pattern* is a word over a set of variables (no constant letters).  A word `w`
*encounters* `p` if some non-erasing image of `p` is a factor of `w`; it *avoids* `p`
otherwise.  A circular word is an equivalence class of words under conjugation
(`uv ~ vu`, Currie–Johnson [2005.06235], §2); it avoids `p` if every conjugate avoids `p`.
Here a circular word of length `n` is represented by a function `v : Fin n → A`, and its
conjugates are the words `fun t => v (r + t)` for `r : Fin n` (indices modulo `n`).

Main result.  The conjecture holds over every alphabet with at least three letters:

  * `conjecture_k_avoidable`: if `k ≥ 3` and `p` is k-avoidable (some infinite word over `k`
    letters has no factor encountering `p`), then some cyclic word `v` of length `|p|` over
    `k` letters has no conjugate that encounters `p`.
  * `exists_good_of_repeat`: in fact such a `v` exists for *every* pattern in which some
    variable occurs twice; avoidability is only needed to rule out patterns whose variables
    are pairwise distinct, which are unavoidable (`encounters_of_injective`).

Proof idea.  A conjugate of a word `v` with `|v| = |p|` encounters `p` only if it *is* an
image of `p` under a letter-to-letter map (`not_good_iff`): an image that is a factor of a
word of the same length must use that whole word, so every variable maps to a single letter.
Choose two positions `a ≠ b` with `p a = p b`.  Greedily 3-colour the positions so that `t`
and `t + (b - a)` never share a colour (always possible: each position has at most two
neighbours, `col_ne`).  In such a word the letters at `r + a` and `r + b` differ for every
rotation `r`, so no conjugate is an image of `p`.

Not proved here: the binary case (`k = 2`), where the conjecture appears to be genuinely
difficult (a 2-colouring of the "step `δ`" graph need not exist).
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! ## Patterns, images, encounters -/

namespace WordsCircular

variable {σ : Type*} {A : Type*}

/-- The image of the pattern `p` (a list of variables) under the morphism `x ↦ h x`. -/
def image (h : σ → List A) (p : List σ) : List A := p.flatMap h

/-- `h` is non-erasing: no variable is sent to the empty word. -/
def NonErasing (h : σ → List A) : Prop := ∀ x, h x ≠ []

/-- The finite word `w` encounters the pattern `p`: some non-erasing image of `p` is a factor of `w`. -/
def Encounters (p : List σ) (w : List A) : Prop := ∃ h, NonErasing h ∧ image h p <:+: w

/-- The finite word `w` avoids the pattern `p`. -/
def Avoids (p : List σ) (w : List A) : Prop := ¬ Encounters p w

lemma flatMap_singleton (l : List α) (f : α → β) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma singleton_of_length_one {l : List A} (h : l.length = 1) : ∃ a, l = [a] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => exact ⟨a, rfl⟩
    | cons b l => simp at h

lemma sum_lengths_ge (l : List σ) (h : σ → List A) (hne : ∀ x, 0 < (h x).length) :
    l.length ≤ (l.map (fun x => (h x).length)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hne a
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma lengths_one_of_sum_eq (l : List σ) (h : σ → List A) (hne : ∀ x, 0 < (h x).length)
    (hl : (l.map (fun x => (h x).length)).sum = l.length) : ∀ x ∈ l, (h x).length = 1 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    have ha := hne a
    have hge := sum_lengths_ge l h hne
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hl
    intro x hx
    obtain rfl | hx' := List.mem_cons.mp hx
    · omega
    · exact ih (by omega) x hx'

lemma flatMap_ext {l : List σ} {f g : σ → List A} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-! ## A greedy 3-colouring of the "step `δ`" graph on `{0, …, n - 1}` -/

/-- The colours, among those recorded in `L` (the colours of the positions `< t`), of the
earlier neighbours of `t` in the "step `δ`" graph: any neighbour of `t` that was coloured
before `t` is among `(t + δ) % n` and `(t + n - δ) % n`. -/
def forb (L : List (Fin 3)) (n δ t : ℕ) : List (Fin 3) :=
  List.filterMap (fun s => if s < t then L[s]? else none) [(t + δ) % n, (t + n - δ) % n]

/-- The least colour not used by an earlier neighbour; colour `2` is always free because
there are at most two earlier neighbours. -/
def pick (L : List (Fin 3)) (n δ t : ℕ) : Fin 3 :=
  if (0 : Fin 3) ∉ forb L n δ t then 0 else if (1 : Fin 3) ∉ forb L n δ t then 1 else 2

/-- `build n δ t` is the list of colours of the positions `0, …, t -1`. -/
def build (n δ : ℕ) : ℕ → List (Fin 3)
  | 0 => []
  | t + 1 => build n δ t ++ [pick (build n δ t) n δ t]

/-- The colour of position `t`. -/
def col (n δ t : ℕ) : Fin 3 := pick (build n δ t) n δ t

lemma build_length (n δ : ℕ) : ∀ t, (build n δ t).length = t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [build, ih]

lemma getElem_concat_self (l : List α) (a : α) : (l ++ [a])[l.length] = a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

lemma col_of_build (n δ : ℕ) : ∀ t s : ℕ, s < t → (build n δ t)[s]? = some (col n δ s) := by
  intro t
  induction t with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero s)
  | succ t ih =>
      intro s h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
      · rw [build, List.getElem?_append_left (by rw [build_length]; omega)]
        exact ih s h'
      · subst s
        have hcc := getElem_concat_self (build n δ t) (pick (build n δ t) n δ t)
        simp only [build_length] at hcc
        rw [build, List.getElem?_eq_getElem (by simp [build_length])]
        simp only [col]
        exact congrArg some hcc

lemma mem_forb {L : List (Fin 3)} {n δ t : ℕ} {c : Fin 3} (h : c ∈ forb L n δ t) :
    ∃ s, s < t ∧ (s = (t + δ) % n ∨ s = (t + n - δ) % n) ∧ L[s]? = some c := by
  simp only [forb, List.mem_filterMap, List.mem_cons] at h
  obtain ⟨s, hs, hif⟩ := h
  have hs' : s = (t + δ) % n ∨ s = (t + n - δ) % n := by
    rcases hs with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd h1 (by simp)
  by_cases hst : s < t
  · simp only [hst, ite_true] at hif
    exact ⟨s, hst, hs', hif⟩
  · simp only [hst, ite_false] at hif
    exact absurd hif (by simp)

lemma pick_not_mem (L : List (Fin 3)) (n δ t : ℕ) : pick L n δ t ∉ forb L n δ t := by
  unfold pick
  by_cases h0 : (0 : Fin 3) ∉ forb L n δ t
  · simp only [h0]
    exact h0
  · simp only [h0, ite_false]
    by_cases h1 : (1 : Fin 3) ∉ forb L n δ t
    · simp only [h1]
      exact h1
    · simp only [h1, ite_false]
      intro hmem
      have h0' : (0 : Fin 3) ∈ forb L n δ t := not_not.mp h0
      have h1' : (1 : Fin 3) ∈ forb L n δ t := not_not.mp h1
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ (forb L n δ t).toFinset := by
        intro x _
        fin_cases x <;> simp [h0', h1', hmem]
      have hcard : (3 : ℕ) ≤ ((forb L n δ t).toFinset).card := by
        calc (3 : ℕ) = (Finset.univ : Finset (Fin 3)).card := by simp
          _ ≤ _ := Finset.card_le_card hsub
      have hle := List.toFinset_card_le (forb L n δ t)
      have hlen : (forb L n δ t).length ≤ 2 := by
        unfold forb
        exact List.length_filterMap_le _ _
      omega

/-- Auxiliary modular identity: stepping back by `δ` from the forward neighbour of `t`. -/
lemma key_mod {n δ t : ℕ} (ht : t < n) (hδ : δ < n) : ((t + δ) % n + n - δ) % n = t := by
  rcases Nat.lt_or_ge (t + δ) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    have hstep : t + δ + n - δ = t + n := by omega
    rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have h2 : t + δ - n < n := by omega
    have e : (t + δ) % n = t + δ - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
    rw [e]
    have hstep : t + δ - n + n - δ = t := by omega
    rw [hstep, Nat.mod_eq_of_lt ht]

/-- The greedy colouring is proper: `t` and `t + δ` never share a colour. -/
theorem col_ne (n δ : ℕ) (h0 : 0 < δ) (h1 : δ < n) : ∀ t < n, col n δ t ≠ col n δ ((t + δ) % n) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le δ) h1
  intro t ht
  have ht'n : (t + δ) % n < n := Nat.mod_lt _ hn
  have mem : ∀ s T : ℕ, s < T → (s = (T + δ) % n ∨ s = (T + n - δ) % n) →
      col n δ s ∈ forb (build n δ T) n δ T := by
    intro s T hs hsc
    have hget := col_of_build n δ T s hs
    exact List.mem_filterMap.mpr ⟨s, by simp [hsc], by simp [hs, hget]⟩
  rcases lt_trichotomy t ((t + δ) % n) with h | h | h
  · have hm : col n δ t ∈ forb (build n δ ((t + δ) % n)) n δ ((t + δ) % n) :=
      mem t ((t + δ) % n) h (Or.inr (by rw [key_mod ht h1]))
    intro heq
    rw [heq] at hm
    exact pick_not_mem _ _ _ _ hm
  · have ht' : t = (t + δ) % n := h
    rcases Nat.lt_or_ge (t + δ) n with hh | hh
    · rw [Nat.mod_eq_of_lt hh] at ht'
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ht'
      omega
  · have hm : col n δ ((t + δ) % n) ∈ forb (build n δ t) n δ t :=
      mem ((t + δ) % n) t h (Or.inl rfl)
    intro heq
    rw [← heq] at hm
    exact pick_not_mem _ _ _ _ hm



/-! ## Cyclic words avoiding a pattern -/

section Cyclic

/-- `Good p v`: no conjugate (cyclic shift) of the cyclic word `v` encounters the pattern `p`.
Here `v : Fin n → A` is a word of length `n = |p|` and `fun t => v (r + t)` is the conjugate
of `v` starting at position `r` (indices modulo `n`). -/
def Good {n : ℕ} (p : Fin n → σ) (v : Fin n → A) : Prop :=
  ∀ r : Fin n, Avoids (List.ofFn p) (List.ofFn (fun t => v (r + t)))

/-- The image of a pattern under a letter-to-letter map, as a word. -/
lemma image_letter {n : ℕ} (g : σ → A) (p : Fin n → σ) :
    image (fun x => [g x]) (List.ofFn p) = List.ofFn (fun t => g (p t)) := by
  rw [image, flatMap_ext (fun x _ => rfl), flatMap_singleton]
  simp only [List.ofFn_eq_map, List.map_map]
  rfl

variable [Nonempty A]

/-- A conjugate of `v` encounters `p` exactly when it is the image of `p` under a
letter-to-letter map: an image that is a factor of a word of the same length `|p|` must use
the whole word, which forces every variable to be mapped to a single letter. -/
theorem not_good_iff {n : ℕ} (p : Fin n → σ) (v : Fin n → A) :
    ¬ Good p v ↔ ∃ (r : Fin n) (g : σ → A), ∀ t, v (r + t) = g (p t) := by
  constructor
  · intro h
    simp only [Good, Avoids, Encounters, not_forall, not_not] at h
    obtain ⟨r, ⟨hmap, hne, hfac⟩⟩ := h
    have hle' := List.IsInfix.length_le hfac
    rw [List.length_ofFn] at hle'
    have hpos : ∀ x, 0 < (hmap x).length := by
      intro x
      by_contra h0
      exact hne x (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
    have hge := sum_lengths_ge (List.ofFn p) hmap hpos
    rw [← List.length_flatMap, List.length_ofFn] at hge
    have hle'' : (List.flatMap hmap (List.ofFn p)).length ≤ n := hle'
    have hlen : (image hmap (List.ofFn p)).length = n := by
      unfold image
      omega
    have hsingle := lengths_one_of_sum_eq (List.ofFn p) hmap hpos (by
      rw [← List.length_flatMap, List.length_ofFn]
      exact hlen)
    have gdef : ∀ x : σ, ∃ a, x ∈ List.ofFn p → hmap x = [a] := by
      intro x
      by_cases hx : x ∈ List.ofFn p
      · exact ⟨Classical.choose (singleton_of_length_one (hsingle x hx)),
          fun _ => Classical.choose_spec (singleton_of_length_one (hsingle x hx))⟩
      · exact ⟨Classical.choice (inferInstance : Nonempty A), fun h' => absurd h' hx⟩
    choose g hg using gdef
    refine ⟨r, g, ?_⟩
    have himg : image hmap (List.ofFn p) = List.ofFn (fun t => g (p t)) := by
      rw [image, flatMap_ext (fun x hx => hg x hx), ← image, image_letter]
    have heq : image hmap (List.ofFn p) = List.ofFn (fun t => v (r + t)) :=
      List.Sublist.eq_of_length_le (List.IsInfix.sublist hfac) (by rw [List.length_ofFn]; omega)
    rw [himg] at heq
    exact fun t => (congrFun (List.ofFn_inj.mp heq) t).symm
  · intro ⟨r, g, hg⟩ hgood
    have henc : Encounters (List.ofFn p) (List.ofFn (fun t => v (r + t))) := by
      refine ⟨fun x => [g x], fun x => List.cons_ne_nil _ _, ?_⟩
      rw [image_letter, List.ofFn_inj.mpr (funext fun t => (hg t).symm)]
    exact hgood r henc

/-- Every pattern in which some variable occurs twice has a conjugate-avoiding cyclic word
over any alphabet with at least three letters (regardless of avoidability). -/
theorem exists_good_of_repeat {n k : ℕ} (p : Fin n → σ) (hp : ∃ a b : Fin n, a ≠ b ∧ p a = p b)
    (hk : 3 ≤ k) : ∃ v : Fin n → Fin k, Good p v := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, hab, hpab⟩ := hp
  have hn : 0 < n := Fin.pos b
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  set δ := (b.val + n - a.val) % n with hδdef
  have hδn : δ < n := Nat.mod_lt _ hn
  have hδ0 : 0 < δ := by
    rcases le_total b.val a.val with hle | hle
    · rw [hδdef, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hsub : b.val + n - a.val - n = b.val - a.val := by omega
      rw [hδdef, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), hsub]
      omega
  -- stepping by `δ` is congruent to stepping by `b.val + n - a.val`, i.e. from `a` to `b`
  have hδ : δ ≡ b.val + n - a.val [MOD n] := by
    rw [hδdef]
    exact Nat.mod_modEq _ n
  have hrot : ∀ x : ℕ, (x % n + δ) % n = (x + (b.val + n - a.val)) % n := by
    intro x
    rw [Nat.mod_add_mod]
    exact Nat.ModEq.add_left x hδ
  refine ⟨fun t => Fin.castLE hk (col n δ t.val), ?_⟩
  by_contra hng
  obtain ⟨r, g, hg⟩ := (not_good_iff p _).mp hng
  have hval : ∀ t : Fin n, (col n δ (r + t).val : Fin 3).val = (g (p t)).val := by
    intro t
    have h := congrArg Fin.val (hg t)
    simpa using h
  have hcol : col n δ (r + a).val = col n δ (((r + a).val + δ) % n) := by
    have h1 : (g (p a)).val = (g (p b)).val := by rw [← hpab]
    have h2 : (col n δ (r + a).val : Fin 3).val = (col n δ (r + b).val : Fin 3).val :=
      (hval a).trans (h1.trans (hval b).symm)
    have h3 : (r + b : Fin n).val = ((r + a).val + δ) % n := by
      rw [Fin.val_add r a, Fin.val_add r b, hrot (r.val + a.val)]
      have hsum : r.val + a.val + (b.val + n - a.val) = r.val + b.val + n := by omega
      rw [hsum, Nat.add_mod_right]
    rw [h3] at h2
    exact Fin.ext h2
  exact col_ne n δ hδ0 hδn _ (Fin.isLt _) hcol

/-- An infinite word `w` avoids `p` if none of its finite factors encounters `p`. -/
def AvoidsInf {n : ℕ} (p : Fin n → σ) (w : ℕ → A) : Prop :=
  ∀ i N : ℕ, Avoids (List.ofFn p) (List.ofFn (fun t : Fin N => w (i + t)))

/-- A pattern whose variables are pairwise distinct is unavoidable. -/
theorem encounters_of_injective {n : ℕ} (p : Fin n → σ) (hp : Function.Injective p)
    (v : Fin n → A) : Encounters (List.ofFn p) (List.ofFn v) := by
  obtain ⟨d⟩ : Nonempty A := inferInstance
  refine ⟨fun x => [Function.extend p v (fun _ => d) x], fun x => List.cons_ne_nil _ _, ?_⟩
  rw [image_letter, List.ofFn_inj.mpr (funext fun t => Function.Injective.extend_apply hp _ _ t)]

/-- **Conjecture 1.1.03.8 holds over every alphabet with at least three letters.**
For `k ≥ 3`: if `p` is k-avoidable, i.e. some infinite word `w` over `k` letters has no factor
encountering `p`, then there is a cyclic word `v` of length `|p|` over `k` letters none of
whose conjugates encounters `p`. -/
theorem conjecture_k_avoidable {n k : ℕ} (hk : 3 ≤ k) (p : Fin n → σ)
    (hav : ∃ w : ℕ → Fin k, AvoidsInf p w) : ∃ v : Fin n → Fin k, Good p v := by
  obtain ⟨w, hw⟩ := hav
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  by_cases hp : Function.Injective p
  · exact (hw 0 n (encounters_of_injective p hp (fun t => w (0 + t)))).elim
  · obtain ⟨a, b, heq, hne⟩ := Function.not_injective_iff.mp hp
    exact exists_good_of_repeat p ⟨a, b, hne, heq⟩ hk

end Cyclic

end WordsCircular
