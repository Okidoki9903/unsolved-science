/-!
# FORM-21578: a counterexample to the uniqueness clause of Simpson's conjecture on
# distinct abelian squares in circular binary words

Source: J. Simpson, *Solved and unsolved problems about abelian squares*, arXiv:1802.04481 (2018).
The survey states the following conjecture ("suggested by computer experiments"):

> The minimum number of distinct abelian squares in a circular word of length `n` is
> (a) `(n-1)/2` if `n` is odd, attained only by `a^n`, `a^(n-1) b` and their complements and conjugates;
> (b) `(n-2)/2` if `n` is even, attained **only** by `a^k b^(n-k)` and its complement and their
>     conjugates, where `k ∈ {1, 3, 5, …, n-1}`.

Conventions (from the survey): a circular word of length `n` is read cyclically; its factors have
length at most `n` (an abelian square may not overlap itself); a factor `uv` with `|u| = |v| ≥ 1` is
an *abelian square* when `u` and `v` have the same number of each letter; abelian squares are
counted as *distinct words*.

This file proves, in Lean core only (no Mathlib), that clause (b) is false:

* `minimum_n6`, `minimum_n10`: for `n = 6` and `n = 10` the minimum is exactly `(n-2)/2`, and the
  alternating word `(ab)^(n/2)` attains it;
* `alt_not_block_n6`, `alt_not_block_n10`: `(ab)^(n/2)` is not a conjugate of `a^k b^(n-k)` or of its
  complement, for any `k`;
* `conjecture_b_uniqueness_false_n6`, `conjecture_b_uniqueness_false_n10`: hence the "attained only by"
  part of (b) fails for `n = 6` and `n = 10`.

(The accompanying payload explains why the same happens for every `n ≡ 2 (mod 4)`, `n ≥ 6`, and
reports an exhaustive computer check of the bound itself.)

Letters: `true` = `a`, `false` = `b`.
-/

namespace CircularAbelianSquares

/-- A binary word: `true` is the letter `a`, `false` is the letter `b`. -/
abbrev Word := List Bool

/-- Number of occurrences of the letter `a`. -/
def countA (u : Word) : Nat := u.count true

/-- The factor of length `L` of the circular word `w` that starts at position `i`
(positions are read modulo `|w|`). -/
def cfactor (w : Word) (i L : Nat) : Word :=
  (List.range L).map fun k => w.getD ((i + k) % w.length) false

/-- `u` is an abelian square: even length and both halves have the same number of `a`'s
(hence also of `b`'s, since the halves have equal length). -/
def isAbelianSquare (u : Word) : Bool :=
  0 < u.length && u.length % 2 == 0 &&
    countA (u.take (u.length / 2)) == countA (u.drop (u.length / 2))

/-- Every factor of the circular word `w` of even length `2j` with `1 ≤ j` and `2j ≤ |w|`
(all starting positions), keeping those that are abelian squares. Repetitions are allowed here. -/
def abelianSquareOccurrences (w : Word) : List Word :=
  ((List.range (w.length / 2)).flatMap fun j =>
      (List.range w.length).map fun i => cfactor w i (2 * (j + 1))).filter isAbelianSquare

/-- The number of **distinct** abelian squares occurring in the circular word `w`. -/
def numDistinct (w : Word) : Nat := (abelianSquareOccurrences w).eraseDups.length

/-- The alternating word `(ab)^m`, of length `2m`. -/
def alt (m : Nat) : Word := (List.replicate m [true, false]).flatten

/-- The word `a^k b^(n-k)`. -/
def block (k n : Nat) : Word := List.replicate k true ++ List.replicate (n - k) false

/-- All binary words of length `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap fun w => [true :: w, false :: w]

theorem mem_allWords : ∀ (w : Word), w ∈ allWords w.length
  | [] => by simp [allWords]
  | b :: w => by
    have ih := mem_allWords w
    cases b <;> simp only [List.length_cons, allWords, List.mem_flatMap] <;> exact ⟨w, ih, by simp⟩

/-- Sanity check of the definitions against the survey: the circular word `a^6` contains exactly the
abelian squares `aa`, `aaaa`, `aaaaaa`. -/
theorem numDistinct_const6 : numDistinct (List.replicate 6 true) = 3 := by decide +kernel

/-- Sanity check: `abab` and `baba` are the only abelian squares of the circular word `(ab)^3`. -/
theorem abelianSquares_alt3 :
    (abelianSquareOccurrences (alt 3)).eraseDups =
      [[true, false, true, false], [false, true, false, true]] := by decide +kernel

/-- `(ab)^3` has exactly `2 = (6-2)/2` distinct abelian squares. -/
theorem numDistinct_alt3 : numDistinct (alt 3) = 2 := by decide +kernel

/-- `(ab)^5` has exactly `4 = (10-2)/2` distinct abelian squares. -/
theorem numDistinct_alt5 : numDistinct (alt 5) = 4 := by decide +kernel

theorem lower_bound_check_n6 : (allWords 6).all (fun w => decide (2 ≤ numDistinct w)) = true := by
  decide +kernel

/-- The words `p ++ q` with `q` of length 7 all have at least 4 distinct abelian squares.
(The length-10 check is split by the first three letters to keep each kernel computation small.) -/
def check10 (p : Word) : Bool := ((allWords 7).map (p ++ ·)).all fun w => decide (4 ≤ numDistinct w)

theorem check10_ttt : check10 [true, true, true] = true := by decide +kernel
theorem check10_ttf : check10 [true, true, false] = true := by decide +kernel
theorem check10_tft : check10 [true, false, true] = true := by decide +kernel
theorem check10_tff : check10 [true, false, false] = true := by decide +kernel
theorem check10_ftt : check10 [false, true, true] = true := by decide +kernel
theorem check10_ftf : check10 [false, true, false] = true := by decide +kernel
theorem check10_fft : check10 [false, false, true] = true := by decide +kernel
theorem check10_fff : check10 [false, false, false] = true := by decide +kernel

theorem lower_bound_n10 (w : Word) (hw : w.length = 10) : 4 ≤ numDistinct w := by
  have hp : (w.take 3).length = 3 := by simp [hw]
  have hq : (w.drop 3).length = 7 := by simp [hw]
  have hpm := mem_allWords (w.take 3)
  have hqm := mem_allWords (w.drop 3)
  rw [hp] at hpm
  rw [hq] at hqm
  have hc : check10 (w.take 3) = true := by
    have h8 : ∀ p ∈ allWords 3,
        p = [true, true, true] ∨ p = [true, true, false] ∨ p = [true, false, true] ∨
        p = [true, false, false] ∨ p = [false, true, true] ∨ p = [false, true, false] ∨
        p = [false, false, true] ∨ p = [false, false, false] := by decide
    rcases h8 _ hpm with h | h | h | h | h | h | h | h
    · rw [h]; exact check10_ttt
    · rw [h]; exact check10_ttf
    · rw [h]; exact check10_tft
    · rw [h]; exact check10_tff
    · rw [h]; exact check10_ftt
    · rw [h]; exact check10_ftf
    · rw [h]; exact check10_fft
    · rw [h]; exact check10_fff
  have := List.all_eq_true.mp hc (w.take 3 ++ w.drop 3) (List.mem_map.mpr ⟨_, hqm, rfl⟩)
  rw [List.take_append_drop] at this
  simpa using this

/-- For `n = 6` the minimum number of distinct abelian squares in a circular binary word is
exactly `(6-2)/2 = 2`, and `(ab)^3` attains it. -/
theorem minimum_n6 :
    (∀ w : Word, w.length = 6 → 2 ≤ numDistinct w) ∧ (alt 3).length = 6 ∧ numDistinct (alt 3) = 2 := by
  refine ⟨fun w hw => ?_, by decide, numDistinct_alt3⟩
  have h := List.all_eq_true.mp lower_bound_check_n6 w (hw ▸ mem_allWords w)
  simpa using h

/-- For `n = 10` the minimum number of distinct abelian squares in a circular binary word is
exactly `(10-2)/2 = 4`, and `(ab)^5` attains it. -/
theorem minimum_n10 :
    (∀ w : Word, w.length = 10 → 4 ≤ numDistinct w) ∧ (alt 5).length = 10 ∧
      numDistinct (alt 5) = 4 := by
  exact ⟨lower_bound_n10, by decide, numDistinct_alt5⟩

/-- `(ab)^3` is not a conjugate (rotation) of `a^k b^(6-k)` nor of its complement, for any `k`. -/
theorem alt_not_block_n6 :
    ∀ k, k ≤ 6 → ∀ r, r < 6 →
      alt 3 ≠ (block k 6).rotateLeft r ∧ alt 3 ≠ ((block k 6).map not).rotateLeft r := by
  decide +kernel

/-- `(ab)^5` is not a conjugate (rotation) of `a^k b^(10-k)` nor of its complement, for any `k`. -/
theorem alt_not_block_n10 :
    ∀ k, k ≤ 10 → ∀ r, r < 10 →
      alt 5 ≠ (block k 10).rotateLeft r ∧ alt 5 ≠ ((block k 10).map not).rotateLeft r := by
  decide +kernel

/-- Rotations by `r ≥ |w|` give nothing new, so restricting to `r < |w|` above loses nothing. -/
theorem rotateLeft_mod (w : Word) (r : Nat) : w.rotateLeft r = w.rotateLeft (r % w.length) := by
  unfold List.rotateLeft
  simp

/-- **Clause (b) of the conjecture is false for `n = 6`.** It asserts that every circular binary word
of length 6 with the minimum number `(6-2)/2 = 2` of distinct abelian squares is a conjugate of
`a^k b^(6-k)` (`k` odd) or of its complement. The word `(ab)^3` is a counterexample. -/
theorem conjecture_b_uniqueness_false_n6 :
    ¬ ∀ w : Word, w.length = 6 → numDistinct w = 2 →
        ∃ k r, k % 2 = 1 ∧ k < 6 ∧
          (w = (block k 6).rotateLeft r ∨ w = ((block k 6).map not).rotateLeft r) := by
  intro h
  obtain ⟨k, r, -, hk, hw⟩ := h (alt 3) (by decide) numDistinct_alt3
  have hr : ∀ v : Word, v.length = 6 → v.rotateLeft r = v.rotateLeft (r % 6) := by
    intro v hv; rw [rotateLeft_mod v r, hv]
  have h6 := alt_not_block_n6 k (by omega) (r % 6) (Nat.mod_lt _ (by decide))
  rcases hw with hw | hw
  · exact h6.1 (by rw [hw, hr _ (by simp [block]; omega)])
  · exact h6.2 (by rw [hw, hr _ (by simp [block]; omega)])

/-- **Clause (b) of the conjecture is false for `n = 10`**, with counterexample `(ab)^5`. -/
theorem conjecture_b_uniqueness_false_n10 :
    ¬ ∀ w : Word, w.length = 10 → numDistinct w = 4 →
        ∃ k r, k % 2 = 1 ∧ k < 10 ∧
          (w = (block k 10).rotateLeft r ∨ w = ((block k 10).map not).rotateLeft r) := by
  intro h
  obtain ⟨k, r, -, hk, hw⟩ := h (alt 5) (by decide) numDistinct_alt5
  have hr : ∀ v : Word, v.length = 10 → v.rotateLeft r = v.rotateLeft (r % 10) := by
    intro v hv; rw [rotateLeft_mod v r, hv]
  have h10 := alt_not_block_n10 k (by omega) (r % 10) (Nat.mod_lt _ (by decide))
  rcases hw with hw | hw
  · exact h10.1 (by rw [hw, hr _ (by simp [block]; omega)])
  · exact h10.2 (by rw [hw, hr _ (by simp [block]; omega)])

end CircularAbelianSquares
