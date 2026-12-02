/-
Binary case (part 2) of Conjecture 1.1.03.8 of "Ten Conferences WORDS: Open Problems and
Conjectures" (Jean Néraud, arXiv:1705.04055; stated by James Currie at WORDS 2003):

    If a pattern `p` is k-avoidable, then a k-letter circular word of length |p| avoiding `p`
    exists.

A companion submission (pull request #2086) proves the conjecture for every alphabet with at
least three letters.  This file settles the binary alphabet for patterns with at most three
variables:

  `conjecture_binary_three_vars`: if `p` is a pattern over at most three variables and some
  infinite binary word avoids `p`, then some cyclic word `v` of length `|p|` over `{0, 1}` has
  no conjugate that encounters `p`.

Method.
* `exists_good_of_count` (any alphabet size, any number of variables): if
  `|p| * k^m < k^|p|` where `m` is the number of variables, a good cyclic word exists with no
  assumption on `p`.  A conjugate of a word of length `|p|` encounters `p` only if it is a
  letter-to-letter image of `p` (`not_good_iff`); there are at most `k^m` such images and at
  least `k^|p| / |p|` cyclic words, because the `k^|p|` words split into orbits of size at most
  `|p|` under rotation.  For `k = 2`, `m ≤ 3` this covers `|p| ≥ 6`.
* For `|p| ≤ 5` the remaining cases are settled by exhaustive computation inside Lean
  (`decide`): the binary patterns of length ≤ 5 with no good cyclic word of length `|p|` are
  all unavoidable, i.e. every binary word of a small bounded length encounters them.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! ## Patterns, images, encounters -/

namespace WordsCircularBinary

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

/-! ## Counting cyclic words -/

section Counting

variable (n k : ℕ)

/-- The conjugate of `v` starting at position `r`. -/
def rot (r : Fin n) (v : Fin n → Fin k) : Fin n → Fin k := fun t => v (r + t)

lemma rot_rot (r s : Fin n) (v : Fin n → Fin k) : rot n k s (rot n k r v) = rot n k (s + r) v := by
  funext t
  simp only [rot]
  simp [add_comm, add_left_comm]

lemma rot_inv_val {n : ℕ} (h : 0 < n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a + n - b) % n + b) % n = a := by
  by_cases hle : b ≤ a
  · have e : a + n - b = (a - b) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_add_mod, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt ha]
  · have hlt : a < b := Nat.lt_of_not_le hle
    have hlt' : a + n - b < n := by omega
    have e : a + n - b + b = a + n := by omega
    rw [Nat.mod_eq_of_lt hlt', e, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Every rotation has an inverse rotation: the conjugate starting at `x` of the conjugate
starting at `r` of `v` is the conjugate starting at `x + r`. -/
lemma exists_rot_inv (h : 0 < n) (r s : Fin n) : ∃ x : Fin n, x + r = s := by
  refine ⟨⟨(s.val + n - r.val) % n, Nat.mod_lt _ h⟩, Fin.ext ?_⟩
  rw [Fin.val_add]
  exact rot_inv_val h s.isLt r.isLt

/-- The orbit of `v` under rotation: the set of its conjugates. -/
def orbit (v : Fin n → Fin k) : Finset (Fin n → Fin k) :=
  Finset.univ.image (fun r => rot n k r v)

lemma mem_orbit (v w : Fin n → Fin k) : w ∈ orbit n k v ↔ ∃ r, rot n k r v = w := by
  simp [orbit]

lemma orbit_nonempty (h : 0 < n) (v : Fin n → Fin k) : (orbit n k v).Nonempty :=
  ⟨rot n k ⟨0, h⟩ v, (mem_orbit n k v _).mpr ⟨⟨0, h⟩, rfl⟩⟩

lemma orbit_rot (h : 0 < n) (r : Fin n) (v : Fin n → Fin k) :
    orbit n k (rot n k r v) = orbit n k v := by
  apply Finset.ext
  intro w
  simp only [mem_orbit]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s + r, (rot_rot n k r s v).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨x, hx⟩ := exists_rot_inv n h r s
    exact ⟨x, by rw [rot_rot, hx]⟩

lemma orbit_card_le (v : Fin n → Fin k) : (orbit n k v).card ≤ n := by
  unfold orbit
  exact le_trans Finset.card_image_le (by simp)

/-- A canonical representative of an orbit: the conjugate whose word is least (as a list). -/
noncomputable def rep (h : 0 < n) (v : Fin n → Fin k) : Fin n → Fin k :=
  Classical.choose (Finset.exists_min_image (orbit n k v) (fun u => List.ofFn u)
    (orbit_nonempty n k h v))

lemma rep_spec (h : 0 < n) (v : Fin n → Fin k) :
    rep n k h v ∈ orbit n k v ∧ ∀ w ∈ orbit n k v, List.ofFn (rep n k h v) ≤ List.ofFn w :=
  Classical.choose_spec (Finset.exists_min_image (orbit n k v) (fun u => List.ofFn u)
    (orbit_nonempty n k h v))

/-- The representative does not change along an orbit. -/
lemma rep_rot (h : 0 < n) (r : Fin n) (v : Fin n → Fin k) :
    rep n k h (rot n k r v) = rep n k h v := by
  have e := orbit_rot n k h r v
  have h1 : rep n k h (rot n k r v) ∈ orbit n k v := by
    rw [← e]
    exact (rep_spec n k h _).1
  have h2 : rep n k h v ∈ orbit n k (rot n k r v) := by
    rw [e]
    exact (rep_spec n k h _).1
  exact List.ofFn_inj.mp
    (le_antisymm ((rep_spec n k h _).2 _ h2) ((rep_spec n k h _).2 _ h1))

/-- **Counting lemma.**  If `|p| * k ^ m < k ^ |p|`, where `m` is the number of variables, then
some cyclic word of length `|p|` over `k` letters has no conjugate that encounters `p`
— with no assumption on `p`. -/
theorem exists_good_of_count {m : ℕ} (p : Fin n → Fin m) (hn : 0 < n)
    (hcard : n * k ^ m < k ^ n) : ∃ v : Fin n → Fin k, Good p v := by
  -- `k = 0` is impossible under the hypothesis
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      exfalso
      have hz : (0 : ℕ) ^ n = 0 := Nat.zero_pow hn
      rw [hz] at hcard
      simp at hcard
    · exact hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- every orbit has at most `n` elements, and the orbits of representatives cover all words
  have hunion : (Finset.univ : Finset (Fin n → Fin k)) =
      (Finset.univ.image (rep n k hn)).biUnion (orbit n k) := by
    ext w
    simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion]
    refine ⟨rep n k hn w, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    obtain ⟨r, hr⟩ := (mem_orbit n k w _).mp ((rep_spec n k hn w).1)
    obtain ⟨x, hx⟩ := exists_rot_inv n hn r ⟨0, hn⟩
    refine (mem_orbit _ _ _ _).mpr ⟨x, ?_⟩
    rw [← hr, rot_rot, hx]
    funext t
    have h0 : (⟨0, hn⟩ : Fin n) + t = t := by
      apply Fin.ext
      rw [Fin.val_add, Nat.zero_add, Nat.mod_eq_of_lt t.isLt]
    simp only [rot, h0]
  have hle : k ^ n ≤ n * (Finset.univ.image (rep n k hn)).card := by
    have h1 := Finset.card_biUnion_le (s := Finset.univ.image (rep n k hn)) (t := orbit n k)
    rw [← hunion, Finset.card_univ] at h1
    have h2 : k ^ n ≤ Fintype.card (Fin n → Fin k) := by simp
    have h3 : ∑ v ∈ Finset.univ.image (rep n k hn), (orbit n k v).card ≤
        ∑ _v ∈ Finset.univ.image (rep n k hn), n :=
      Finset.sum_le_sum (fun v _ => orbit_card_le n k v)
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] at h3
    exact le_trans (le_trans h2 h1) h3
  -- so there are more cyclic words than letter-images of `p`
  have hB : (Finset.univ.image (fun g : Fin m → Fin k => rep n k hn (fun t => g (p t)))).card ≤
      k ^ m := by
    refine le_trans Finset.card_image_le ?_
    simp
  have hlt : k ^ m < (Finset.univ.image (rep n k hn)).card :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hcard hle)
  obtain ⟨v, hvS, hvB⟩ :
      ∃ v ∈ Finset.univ.image (rep n k hn),
        v ∉ Finset.univ.image (fun g : Fin m → Fin k => rep n k hn (fun t => g (p t))) := by
    by_contra hcon
    -- under `hcon` every representative is (up to rotation) an image of `p`: `S ⊆ B`
    have hsub : (Finset.univ.image (rep n k hn)) ⊆
        Finset.univ.image (fun g : Fin m → Fin k => rep n k hn (fun t => g (p t))) := by
      intro v hv
      by_contra hmem
      exact hcon ⟨v, hv, hmem⟩
    -- so `card S ≤ card B`, contradicting `card B ≤ k ^ m < card S`
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hvS
  refine ⟨rep n k hn w, ?_⟩
  by_contra hng
  obtain ⟨r, g, hg⟩ := (not_good_iff p _).mp hng
  apply hvB
  have hfun : rot n k r (rep n k hn w) = fun t => g (p t) := by
    funext t
    exact hg t
  obtain ⟨r₀, hr₀⟩ := (mem_orbit n k w _).mp ((rep_spec n k hn w).1)
  have hshift : rot n k r (rep n k hn w) = rot n k (r + r₀) w := by
    rw [← hr₀, rot_rot]
  exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, by rw [← hfun, hshift, rep_rot]⟩

end Counting

/-! ## A decidable search for encounters: definitions -/

section SearchDefs

variable {A : Type*} [DecidableEq A]

/-- All words of length `n` over `{false, true}`. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap fun w => [false :: w, true :: w]

/-- If `s` is a prefix of `u`, the rest of `u`. -/
def dropPrefix? : List A → List A → Option (List A)
  | [], u => some u
  | _ :: _, [] => none
  | x :: s', y :: u' => if x = y then dropPrefix? s' u' else none

/-- Update an environment: `x` gets image `s`, everything else is unchanged. -/
def upd (env : A → Option (List Bool)) (x : A) (s : List Bool) : A → Option (List Bool) :=
  fun y => if y = x then some s else env y

/-- All non-empty prefixes of `u`, each paired with the rest of the word. -/
def prefixesAt : List Bool → List (List Bool × List Bool)
  | [] => []
  | y :: rest => ([y], rest) :: (prefixesAt rest).map (fun q => (y :: q.1, q.2))

/-- All ways to split `u` into a non-empty prefix `s` and a rest `r` with `r.length ≥ k`. -/
def candidates (u : List Bool) (k : ℕ) : List (List Bool × List Bool) :=
  (prefixesAt u).filter (fun q => k ≤ q.2.length)

/-- A budget of steps for searching a task `(p, u, env)`: always more than the search uses. -/
def nodes (p : List A) (u : List Bool) : ℕ := (u.length + 2) ^ p.length

/-- Depth-first search for a non-erasing morphism image among a worklist of tasks
`(pattern, word, images already assigned)`, with a budget of `fuel` steps. -/
def search? : ℕ → List (List A × List Bool × (A → Option (List Bool))) → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | fuel + 1, (p, u, env) :: rest =>
    match p with
    | [] => u.isEmpty || search? fuel rest
    | x :: p' =>
      match env x with
      | some s =>
        match dropPrefix? s u with
        | some r =>
          match s with
          | [] => search? fuel rest
          | _ :: _ => search? fuel ((p', r, env) :: rest)
        | none => search? fuel rest
      | none =>
        search? fuel ((candidates u p'.length).map (fun q => (p', q.2, upd env x q.1)) ++ rest)

/-- All factors of `w` (the empty word included). -/
def factorsOf : List Bool → List (List Bool)
  | [] => [[]]
  | x :: t => [] :: (prefixesAt (x :: t)).map Prod.fst ++ factorsOf t

/-- All suffixes of `w` (the whole word first), i.e. all factors ending at the last letter. -/
def suffixes : List Bool → List (List Bool)
  | [] => [[]]
  | x :: t => (x :: t) :: suffixes t

/-- Is some word in `us` a non-erasing image of `p`? -/
def anyImage? (p : List A) (us : List (List Bool)) : Bool :=
  us.any fun u => search? (nodes p u) [(p, u, fun _ => none)]

/-- Does `w` contain a factor that is a non-erasing image of `p`? -/
def enc? (p : List A) (w : List Bool) : Bool := anyImage? p (factorsOf w)

/-- The binary words of length `n` that avoid `p`: extend the avoiding words of length `n - 1`
by one letter and keep those extensions that still avoid `p`. -/
def avoidSet (p : List A) : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      ((avoidSet p n).flatMap fun w => [w ++ [false], w ++ [true]]).filter fun v => !enc? p v

/-- Boolean version of "no conjugate encounters `p`". -/
def goodB? {n : ℕ} (p : Fin n → Fin 3) (v : Fin n → Bool) : Bool :=
  (List.finRange n).all fun r => !enc? (List.ofFn p) (List.ofFn (fun t => v (r + t)))

end SearchDefs

section Search

variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
lemma isinfix_iff (u w : List A) : u <:+: w ↔ ∃ l r, l ++ u ++ r = w := by
  constructor
  · intro h
    exact Exists₂.imp (fun a b a_1 => a_1) h
  · rintro ⟨l, r, rfl⟩
    exact List.infix_append l u r

omit [DecidableEq A] in
lemma length_pos_of_ne_nil {l : List A} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

omit [DecidableEq A] in
lemma sum_lengths_ge' {σ : Type*} (l : List σ) (h : σ → List A) :
    (∀ x ∈ l, 0 < (h x).length) → l.length ≤ (l.map (fun x => (h x).length)).sum := by
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
      intro hne
      have ha := hne a (by simp)
      have hge := ih (fun x hx => hne x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

omit [DecidableEq A] in
lemma pow_pos (a k : ℕ) (h : 0 < a) : 0 < a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih h

omit [DecidableEq A] in
lemma le_mul_left (a x : ℕ) (h : 1 ≤ a) : x ≤ a * x := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_mul]
  omega

omit [DecidableEq A] in
lemma pow_aux1 (a k : ℕ) : a * (a + 1) ^ k + 1 ≤ (a + 1) ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have h1 : 1 ≤ (a + 1) ^ k := pow_pos (a + 1) k (by omega)
  have h2 : (a + 1) ^ k ≤ a * (a + 1) ^ k := le_mul_left _ _ (by omega)
  have h3 : (a + 1) ^ (k + 1) = a * (a + 1) ^ k + (a + 1) ^ k := by
    rw [Nat.pow_succ]
    ring
  omega

omit [DecidableEq A] in
lemma pow_aux2 (a b k : ℕ) (h : b + 1 ≤ a) : (b + 2) ^ k + 1 ≤ (a + 2) ^ (k + 1) := by
  have hb : (b + 2) ^ k ≤ (a + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h1 : 1 ≤ (a + 1) ^ k := pow_pos (a + 1) k (by omega)
  have h2 : (a + 1) ^ k ≤ a * (a + 1) ^ k := le_mul_left _ _ (by omega)
  calc (b + 2) ^ k + 1 ≤ (a + 1) ^ k + 1 := by omega
    _ ≤ a * (a + 1) ^ k + 1 := Nat.add_le_add_right h2 1
    _ ≤ (a + 1) ^ (k + 1) := pow_aux1 a k
    _ ≤ (a + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)

omit [DecidableEq A] in
lemma single_le_sum' {α : Type*} {f : α → ℕ} {a : ℕ} : ∀ {l : List α},
    (∃ t ∈ l, f t = a) → a ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil => rintro ⟨t, ht, _⟩; exact absurd ht (by simp)
  | cons t l ih =>
      rintro ⟨t0, ht0, ht0f⟩
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ht0 with rfl | hm
      · exact le_trans (le_of_eq ht0f.symm) (Nat.le_add_right _ _)
      · exact le_trans (ih ⟨t0, hm, ht0f⟩) (Nat.le_add_left _ _)

lemma upd_self (env : A → Option (List Bool)) (x : A) (s : List Bool) :
    upd env x s x = some s := by
  simp [upd]

lemma upd_other (env : A → Option (List Bool)) (x : A) (s : List Bool) {y : A} (h : y ≠ x) :
    upd env x s y = env y := by
  simp [upd, h]

/-- Update a morphism: `x` gets image `s`, everything else is unchanged. -/
def updH (h : A → List Bool) (x : A) (s : List Bool) : A → List Bool :=
  fun y => if y = x then s else h y

lemma updH_self (h : A → List Bool) (x : A) (s : List Bool) : updH h x s x = s := by
  simp [updH]

lemma updH_other (h : A → List Bool) (x : A) (s : List Bool) {y : A} (hy : y ≠ x) :
    updH h x s y = h y := by
  simp [updH, hy]

lemma dropPrefix?_some_iff : ∀ (s u r : List A), dropPrefix? s u = some r ↔ u = s ++ r := by
  intro s
  induction s with
  | nil => intro u r; simp only [dropPrefix?, List.nil_append, Option.some.injEq]
  | cons x s ih =>
      intro u r
      cases u with
      | nil => simp [dropPrefix?]
      | cons y u =>
          rw [dropPrefix?]
          split
          · next h => subst h; rw [ih]; simp
          · next h =>
              constructor
              · intro hc
                simp at hc
              · intro hc
                exact absurd (List.cons.inj hc).1.symm h

/-- `h` agrees with the images already recorded in `env`. -/
def Agrees (h : A → List Bool) (env : A → Option (List Bool)) : Prop :=
  ∀ y, (env y).isSome = true → some (h y) = env y

/-- What a successful search witnesses for a task `(p, u, env)`. -/
def Witness (h : A → List Bool) (p : List A) (u : List Bool) (env : A → Option (List Bool)) : Prop :=
  Agrees h env ∧ (∀ y ∈ p, 0 < (h y).length) ∧ p.flatMap h = u

omit [DecidableEq A] in
lemma mem_prefixesAt_iff : ∀ (u : List Bool) (q : List Bool × List Bool),
    q ∈ prefixesAt u ↔ (q.1 ≠ [] ∧ q.1 ++ q.2 = u) := by
  intro u
  induction u with
  | nil =>
      intro q
      obtain ⟨s, r⟩ := q
      constructor
      · intro h
        exact absurd h (by simp [prefixesAt])
      · rintro ⟨h1, h2⟩
        cases s with
        | nil => exact absurd rfl h1
        | cons a t => simp at h2
  | cons y rest ih =>
      intro q
      obtain ⟨s, r⟩ := q
      rw [prefixesAt]
      simp only [List.mem_cons, List.mem_map]
      constructor
      · rintro (heq | ⟨a, ha, heq⟩)
        · injection heq with h1 h2
          subst h1
          subst h2
          exact ⟨by simp, rfl⟩
        · injection heq with h1 h2
          subst h1
          subst h2
          exact ⟨by simp, by simp [(ih a).mp ha |>.2]⟩
      · rintro ⟨h1, h2⟩
        cases s with
        | nil => exact absurd rfl h1
        | cons a s' =>
            have hc := List.cons.inj (by simpa using h2)
            have ha : a = y := hc.1
            subst ha
            cases s' with
            | nil =>
                have hr : r = rest := by simpa using hc.2
                exact Or.inl (by rw [hr])
            | cons b s'' =>
                exact Or.inr ⟨(b :: s'', r), (ih _).mpr ⟨by simp, by simp [hc.2]⟩, rfl⟩

omit [DecidableEq A] in
lemma mem_candidates_iff (u : List Bool) (k : ℕ) (q : List Bool × List Bool) :
    q ∈ candidates u k ↔ (q.1 ≠ [] ∧ q.1 ++ q.2 = u ∧ k ≤ q.2.length) := by
  rw [candidates, List.mem_filter, decide_eq_true_eq, mem_prefixesAt_iff]
  exact and_assoc

omit [DecidableEq A] in
lemma length_prefixesAt_le : ∀ (u : List Bool), (prefixesAt u).length ≤ u.length := by
  intro u
  induction u with
  | nil => simp [prefixesAt]
  | cons y rest ih => simp only [prefixesAt, List.length_cons, List.length_map]; omega

omit [DecidableEq A] in
lemma sum_candidates_le : ∀ (u : List Bool) (k : ℕ),
    ((candidates u k).map (fun q => (q.2.length + 2) ^ k)).sum + 1 ≤ (u.length + 2) ^ (k + 1) := by
  intro u
  induction u with
  | nil =>
      intro k
      have hc : candidates ([] : List Bool) k = [] := by simp [candidates, prefixesAt]
      rw [hc]
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add]
      exact pow_pos _ _ (by omega)
  | cons y rest ih =>
      intro k
      have hcard : (candidates (y :: rest) k).length ≤ (y :: rest).length := by
        unfold candidates
        exact le_trans (List.length_filter_le _ _) (length_prefixesAt_le _)
      have hterm : ∀ q ∈ candidates (y :: rest) k,
          (q.2.length + 2) ^ k ≤ ((y :: rest).length + 1) ^ k := by
        intro q hq
        obtain ⟨h1, h2, h3⟩ := (mem_candidates_iff _ _ _).mp hq
        have hlen : q.1.length + q.2.length = rest.length + 1 := by
          rw [← List.length_append, h2]
          rfl
        have hl : (y :: rest).length = rest.length + 1 := rfl
        have hpos : 0 < q.1.length := length_pos_of_ne_nil h1
        exact Nat.pow_le_pow_left (by omega) k
      have hle : ((candidates (y :: rest) k).map (fun q => (q.2.length + 2) ^ k)).sum
          ≤ (candidates (y :: rest) k).length * ((y :: rest).length + 1) ^ k := by
        calc ((candidates (y :: rest) k).map (fun q => (q.2.length + 2) ^ k)).sum
            ≤ ((candidates (y :: rest) k).map (fun _ => ((y :: rest).length + 1) ^ k)).sum :=
              by simpa using List.sum_le_sum hterm
          _ = (candidates (y :: rest) k).length * ((y :: rest).length + 1) ^ k := by simp
      calc ((candidates (y :: rest) k).map (fun q => (q.2.length + 2) ^ k)).sum + 1
          ≤ (candidates (y :: rest) k).length * ((y :: rest).length + 1) ^ k + 1 := by omega
        _ ≤ (y :: rest).length * ((y :: rest).length + 1) ^ k + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _
        _ ≤ ((y :: rest).length + 1) ^ (k + 1) := pow_aux1 _ k
        _ ≤ ((y :: rest).length + 2) ^ (k + 1) :=
            Nat.pow_le_pow_left (by simp) (k + 1)

/-- Equation lemmas for `search?`, one per branch. -/
lemma search?_nil_nil (fuel : ℕ) (u : List Bool) (env : A → Option (List Bool))
    (rest : List (List A × List Bool × (A → Option (List Bool)))) :
    search? (fuel + 1) (([], u, env) :: rest) = (u.isEmpty || search? fuel rest) := by
  simp only [search?]

lemma search?_cons_none (fuel : ℕ) (x : A) (p' : List A) (u : List Bool)
    (env : A → Option (List Bool)) (rest : List (List A × List Bool × (A → Option (List Bool))))
    (hx : env x = none) :
    search? (fuel + 1) ((x :: p', u, env) :: rest)
      = search? fuel ((candidates u p'.length).map (fun q => (p', q.2, upd env x q.1)) ++ rest) := by
  simp only [search?, hx]

lemma search?_cons_some_none (fuel : ℕ) (x : A) (p' : List A) (u : List Bool) (s : List Bool)
    (env : A → Option (List Bool)) (rest : List (List A × List Bool × (A → Option (List Bool))))
    (hx : env x = some s) (hd : dropPrefix? s u = none) :
    search? (fuel + 1) ((x :: p', u, env) :: rest) = search? fuel rest := by
  simp only [search?, hx, hd]

lemma search?_cons_ss_nil (fuel : ℕ) (x : A) (p' : List A) (u : List Bool) (r : List Bool)
    (env : A → Option (List Bool)) (rest : List (List A × List Bool × (A → Option (List Bool))))
    (hx : env x = some []) (hd : dropPrefix? [] u = some r) :
    search? (fuel + 1) ((x :: p', u, env) :: rest) = search? fuel rest := by
  simp only [search?, hx, hd]

lemma search?_cons_ss_cons (fuel : ℕ) (x : A) (p' : List A) (u : List Bool) (a : Bool) (t : List Bool)
    (r : List Bool) (env : A → Option (List Bool)) (rest : List (List A × List Bool × (A → Option (List Bool))))
    (hx : env x = some (a :: t)) (hd : dropPrefix? (a :: t) u = some r) :
    search? (fuel + 1) ((x :: p', u, env) :: rest) = search? fuel ((p', r, env) :: rest) := by
  simp only [search?, hx, hd]

/-- A successful search yields a genuine non-erasing image of one of the tasks. -/
lemma search?_sound : ∀ (fuel : ℕ) (tasks : List (List A × List Bool × (A → Option (List Bool)))),
    search? fuel tasks = true →
    ∃ p u env, (p, u, env) ∈ tasks ∧ ∃ h, Witness h p u env := by
  intro fuel
  induction fuel with
  | zero => intro tasks h; simp [search?] at h
  | succ fuel ih =>
      intro tasks h
      cases tasks with
      | nil => simp [search?] at h
      | cons tas_k rest =>
        obtain ⟨p, u, env⟩ := tas_k
        cases p with
        | nil =>
            rw [search?_nil_nil fuel u env rest] at h
            simp only [Bool.or_eq_true] at h
            rcases h with h | h
            · refine ⟨[], u, env, (by simp), fun y => (env y).getD [false],
                fun y hy => ?_, fun y hy => absurd hy (by simp), ?_⟩
              · cases e : env y with
                | none => rw [e] at hy; exact absurd hy (by simp)
                | some s =>
                    show some ((env y).getD [false]) = some s
                    rw [e]
                    rfl
              · have hu : u = [] := by
                  rw [List.isEmpty_iff] at h
                  exact h
                rw [List.flatMap_nil]
                exact hu.symm
            · obtain ⟨p2, u2, env2, hm, h', hw⟩ := ih rest h
              exact ⟨p2, u2, env2, List.mem_cons_of_mem _ hm, h', hw⟩
        | cons x p' =>
            cases hx : env x with
            | none =>
                rw [search?_cons_none fuel x p' u env rest hx] at h
                obtain ⟨p2, u2, env2, hm, h', hw⟩ := ih _ h
                rcases List.mem_append.mp hm with hm | hm
                · obtain ⟨q, hq, heq2⟩ := List.mem_map.mp hm
                  obtain ⟨rfl, rfl, rfl⟩ := heq2
                  obtain ⟨h1, h2, h3⟩ := (mem_candidates_iff _ _ _).mp hq
                  have hx' : h' x = q.1 := by
                    have h3 := hw.1 x (by rw [upd_self]; rfl)
                    rw [upd_self] at h3
                    exact Option.some.inj h3
                  refine ⟨x :: p', u, env, (by simp), h', ?_, ?_, ?_⟩
                  · intro y hy
                    by_cases hyx : y = x
                    · subst hyx
                      rw [hx] at hy
                      exact absurd hy (by simp)
                    · calc some (h' y) = upd env x q.1 y :=
                          hw.1 y (by rw [upd_other _ _ _ hyx]; exact hy)
                        _ = env y := upd_other _ _ _ hyx
                  · intro y hy
                    rcases List.mem_cons.mp hy with rfl | hy'
                    · rw [hx']
                      exact length_pos_of_ne_nil h1
                    · exact hw.2.1 y hy'
                  · rw [List.flatMap_cons, hx', hw.2.2]
                    exact h2
                · exact ⟨p2, u2, env2, List.mem_cons_of_mem _ hm, h', hw⟩
            | some s =>
                cases hd : dropPrefix? s u with
                | none =>
                    rw [search?_cons_some_none fuel x p' u s env rest hx hd] at h
                    obtain ⟨p2, u2, env2, hm, h', hw⟩ := ih rest h
                    exact ⟨p2, u2, env2, List.mem_cons_of_mem _ hm, h', hw⟩
                | some r =>
                    cases s with
                    | nil =>
                        rw [search?_cons_ss_nil fuel x p' u r env rest hx hd] at h
                        obtain ⟨p2, u2, env2, hm, h', hw⟩ := ih rest h
                        exact ⟨p2, u2, env2, List.mem_cons_of_mem _ hm, h', hw⟩
                    | cons a t =>
                        rw [search?_cons_ss_cons fuel x p' u a t r env rest hx hd] at h
                        obtain ⟨p2, u2, env2, hm, h', hw⟩ := ih _ h
                        rcases List.mem_cons.mp hm with heq2 | hm'
                        · obtain ⟨rfl, rfl, rfl⟩ := heq2
                          have hxs : h' x = a :: t := by
                            have h3 := hw.1 x (by rw [hx]; rfl)
                            rw [hx] at h3
                            exact Option.some.inj h3
                          refine ⟨x :: p', u, env, (by simp), updH h' x (a :: t), ?_, ?_, ?_⟩
                          · intro y hy
                            by_cases hyx : y = x
                            · subst hyx
                              rw [updH_self, hx]
                            · rw [updH_other _ _ _ hyx]
                              exact hw.1 y hy
                          · intro y hy
                            by_cases hyx : y = x
                            · subst hyx
                              rw [updH_self]
                              simp
                            · rw [updH_other _ _ _ hyx]
                              refine hw.2.1 y ?_
                              rcases List.mem_cons.mp hy with hyx' | hy'
                              · exact absurd hyx' hyx
                              · exact hy'
                          · have hfm : p'.flatMap (updH h' x (a :: t)) = p'.flatMap h' := by
                              apply flatMap_ext
                              intro z hz
                              by_cases hzx : z = x
                              · subst hzx
                                rw [updH_self, hxs]
                              · rw [updH_other _ _ _ hzx]
                            rw [List.flatMap_cons, updH_self, hfm, hw.2.2]
                            exact (dropPrefix?_some_iff (a :: t) u r).mp hd |>.symm
                        · exact ⟨p2, u2, env2, List.mem_cons_of_mem _ hm', h', hw⟩

/-- If some task has a witness and the budget is at least the sum of the bounds, the search
succeeds. -/
theorem search?_complete : ∀ (fuel : ℕ) (tasks : List (List A × List Bool × (A → Option (List Bool)))),
    ((tasks.map (fun t => nodes t.1 t.2.1)).sum) ≤ fuel →
    (∃ p u env, (p, u, env) ∈ tasks ∧ ∃ h, Witness h p u env) →
    search? fuel tasks = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro tasks hsum hw
      obtain ⟨p, u, env, hm, h, hw'⟩ := hw
      have hb : 0 < nodes p u := pow_pos _ _ (by omega)
      have hle : nodes p u ≤ (tasks.map (fun t => nodes t.1 t.2.1)).sum :=
        single_le_sum' ⟨(p, u, env), hm, rfl⟩
      omega
  | succ fuel ih =>
      intro tasks hsum hw
      cases tasks with
      | nil => obtain ⟨p, u, env, hm, _, _⟩ := hw; exact absurd hm (by simp)
      | cons tas_k rest =>
        obtain ⟨p, u, env⟩ := tas_k
        simp only [List.map_cons, List.sum_cons] at hsum
        rcases hw with ⟨p0, u0, env0, hm0, h0, hw0⟩
        rcases List.mem_cons.mp hm0 with heq0 | hm0
        · -- the head task has a witness
          obtain ⟨rfl, rfl, rfl⟩ := heq0
          cases p with
          | nil =>
              have hu : u = [] := hw0.2.2.symm.trans List.flatMap_nil
              subst hu
              rw [search?_nil_nil]
              rfl
          | cons x p' =>
              have hxne : h0 x ≠ [] := by
                intro e
                have hpos := hw0.2.1 x ((by simp))
                rw [e] at hpos
                simp at hpos
              have hlen := sum_lengths_ge' p' h0 (fun y hy => hw0.2.1 y (List.mem_cons_of_mem _ hy))
              rw [← List.length_flatMap] at hlen
              cases hx : env x with
              | none =>
                  have hcand : (h0 x, p'.flatMap h0) ∈ candidates u p'.length := by
                    rw [mem_candidates_iff]
                    exact ⟨hxne, by rw [← hw0.2.2, List.flatMap_cons], hlen⟩
                  rw [search?_cons_none fuel x p' u env rest hx]
                  refine ih _ ?_ ⟨p', p'.flatMap h0, upd env x (h0 x), ?_, h0, ?_, ?_, ?_⟩
                  · rw [List.map_append, List.sum_append]
                    have hc := sum_candidates_le u p'.length
                    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, nodes, List.length_cons] at hsum hc ⊢
                    omega
                  · have hmem : (p', p'.flatMap h0, upd env x (h0 x))
                        ∈ (candidates u p'.length).map (fun q => (p', q.2, upd env x q.1)) :=
                      List.mem_map.mpr ⟨(h0 x, p'.flatMap h0), hcand, rfl⟩
                    exact List.mem_append_left rest hmem
                  · intro y hy
                    by_cases hyx : y = x
                    · subst hyx
                      simp only [upd_self]
                    · rw [upd_other _ _ _ hyx]
                      exact hw0.1 y (by rw [← upd_other env x (h0 x) hyx]; exact hy)
                  · intro y hy
                    exact hw0.2.1 y (List.mem_cons_of_mem _ hy)
                  · rfl
              | some s =>
                  have hxs : h0 x = s := by
                    have h3 := hw0.1 x (by rw [hx]; rfl)
                    rw [hx] at h3
                    exact Option.some.inj h3
                  cases s with
                  | nil => exact absurd hxs hxne
                  | cons a t =>
                      have hu : u = (a :: t) ++ p'.flatMap h0 := by
                        rw [← hw0.2.2, List.flatMap_cons, hxs]
                      have hd : dropPrefix? (a :: t) u = some (p'.flatMap h0) :=
                        (dropPrefix?_some_iff _ _ _).mpr hu
                      have hr : (p'.flatMap h0).length + 1 ≤ u.length := by
                        rw [hu, List.length_append]
                        simp
                      have hpow := pow_aux2 u.length (p'.flatMap h0).length p'.length hr
                      simp only [nodes, List.length_cons] at hpow hsum
                      rw [search?_cons_ss_cons fuel x p' u a t (p'.flatMap h0) env rest hx hd]
                      refine ih _ ?_ ⟨p', p'.flatMap h0, env, (by simp), h0, hw0.1,
                        fun y hy => hw0.2.1 y (List.mem_cons_of_mem _ hy), rfl⟩
                      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, nodes, List.length_cons] at hsum ⊢
                      omega
        · -- the witness lies in `rest`
          have key : ∀ L, (∀ t ∈ rest, t ∈ L) →
              ((L.map (fun t => nodes t.1 t.2.1)).sum) ≤ fuel → search? fuel L = true := by
            intro L hsub hL
            exact ih L hL ⟨p0, u0, env0, hsub _ hm0, h0, hw0⟩
          cases p with
          | nil =>
              have h1 : nodes ([] : List A) u = 1 := by simp [nodes]
              rw [h1] at hsum
              cases hb : u.isEmpty with
              | true =>
                  simp only [search?_nil_nil, hb, Bool.true_or]
              | false =>
                  rw [search?_nil_nil, hb, Bool.false_or]
                  exact key rest (fun _ hh => hh) (by omega)
          | cons x p' =>
              cases hx : env x with
              | none =>
                  rw [search?_cons_none fuel x p' u env rest hx]
                  refine key _ (fun t ht => List.mem_append_right _ ht) ?_
                  rw [List.map_append, List.sum_append]
                  have hc := sum_candidates_le u p'.length
                  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, nodes, List.length_cons] at hsum hc ⊢
                  omega
              | some s =>
                  cases hd : dropPrefix? s u with
                  | none =>
                      rw [search?_cons_some_none fuel x p' u s env rest hx hd]
                      refine key rest (fun _ hh => hh) ?_
                      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, nodes, List.length_cons] at hsum ⊢
                      have hp1 : 1 ≤ (u.length + 2) ^ (p'.length + 1) := pow_pos _ _ (by omega)
                      omega
                  | some r =>
                      cases s with
                      | nil =>
                          rw [search?_cons_ss_nil fuel x p' u r env rest hx hd]
                          refine key rest (fun _ hh => hh) ?_
                          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, nodes, List.length_cons] at hsum ⊢
                          have hp1 : 1 ≤ (u.length + 2) ^ (p'.length + 1) := pow_pos _ _ (by omega)
                          omega
                      | cons a t =>
                          have hr : r.length + 1 ≤ u.length := by
                            have hu := (dropPrefix?_some_iff (a :: t) u r).mp hd
                            rw [hu, List.length_append]
                            simp
                          have hpow := pow_aux2 u.length r.length p'.length hr
                          simp only [nodes, List.length_cons] at hpow hsum
                          rw [search?_cons_ss_cons fuel x p' u a t r env rest hx hd]
                          refine key _ (fun t ht => List.mem_cons_of_mem _ ht) ?_
                          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, nodes, List.length_cons] at hsum ⊢
                          omega

/-! ### Specification of the boolean search -/

lemma mem_factorsOf_iff : ∀ (w u : List Bool),
    u ∈ factorsOf w ↔ ∃ l r, l ++ u ++ r = w := by
  intro w
  induction w with
  | nil =>
      intro u
      rw [factorsOf]
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨[], [], rfl⟩
        · exact absurd h (by simp)
      · rintro ⟨l, r, hr⟩
        cases l with
        | nil =>
            cases u with
            | nil => simp
            | cons a u => simp at hr
        | cons a l => simp at hr
  | cons x t ih =>
      intro u
      rw [factorsOf]
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨[], x :: t, rfl⟩
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
            obtain ⟨h1, h2⟩ := (mem_prefixesAt_iff _ _).mp hq
            exact ⟨[], q.2, by simp [h2]⟩
          · obtain ⟨l, r, hr⟩ := (ih u).mp h
            exact ⟨x :: l, r, by simp [hr]⟩
      · rintro ⟨l, r, hr⟩
        cases l with
        | nil =>
            cases u with
            | nil => exact List.mem_cons.mpr (Or.inl rfl)
            | cons a u' =>
                refine List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_)))
                exact List.mem_map.mpr ⟨(a :: u', r),
                  (mem_prefixesAt_iff _ _).mpr ⟨by simp, by simpa using hr⟩, rfl⟩
        | cons y l =>
            have hc := List.cons.inj (by simpa using hr)
            have hy : y = x := hc.1
            subst hy
            exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr
              (Or.inr ((ih u).mpr ⟨l, r, by simpa using hc.2⟩))))

lemma exists_append_last : ∀ {w : List Bool}, w ≠ [] → ∃ w' b, w = w' ++ [b] := by
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
      intro h
      by_cases ht : t = []
      · subst ht
        exact ⟨[], x, rfl⟩
      · obtain ⟨w', b, rfl⟩ := ih ht
        exact ⟨x :: w', b, by simp⟩

/-- A factor of a prefix is a factor of the whole word. -/
lemma factor_of_prefix {w w' rest u : List Bool} (hw : w = w' ++ rest) (hm : u ∈ factorsOf w') :
    u ∈ factorsOf w := by
  obtain ⟨l, r, hr⟩ := (mem_factorsOf_iff _ _).mp hm
  rw [mem_factorsOf_iff]
  refine ⟨l, r ++ rest, ?_⟩
  calc l ++ u ++ (r ++ rest) = (l ++ u ++ r) ++ rest := by simp [List.append_assoc]
    _ = (w' ++ rest) := by rw [hr]
    _ = w := hw.symm

/-- `anyImage? p us` holds iff some `u ∈ us` is a non-erasing image of `p`. -/
lemma anyImage?_iff (p : List A) (us : List (List Bool)) :
    anyImage? p us = true ↔ ∃ u ∈ us, ∃ h, (∀ y ∈ p, 0 < (h y).length) ∧ p.flatMap h = u := by
  simp only [anyImage?, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hs⟩
    obtain ⟨p2, u2, env2, hm, h, hw⟩ := search?_sound _ _ hs
    rcases List.mem_cons.mp hm with heq | hm'
    · obtain ⟨rfl, rfl, rfl⟩ := heq.symm
      exact ⟨u, hu, h, fun y hy => hw.2.1 y hy, hw.2.2⟩
    · exact absurd hm' (by simp)
  · rintro ⟨u, hu, h, hne, hu'⟩
    exact ⟨u, hu, search?_complete _ _ (by simp [nodes]) ⟨p, u, fun _ => none, (by simp), h,
      fun y hy => absurd hy (by simp), hne, hu'⟩⟩

/-- A non-erasing image, as a list of letters. -/
def nonEmpty (s : List Bool) : List Bool := if s = [] then [false] else s

/-- `nonEmpty s` is never the empty word. -/
lemma nonEmpty_ne_nil (s : List Bool) : nonEmpty s ≠ [] := by
  cases hs : s with
  | nil => simp [nonEmpty, hs]
  | cons a t => simp [nonEmpty, hs]

lemma Encounters_iff_split (p : List A) (w : List Bool) : Encounters p w ↔
    ∃ l u r, l ++ u ++ r = w ∧ ∃ h, (∀ y ∈ p, 0 < (h y).length) ∧ p.flatMap h = u := by
  constructor
  · rintro ⟨h, hne, hin⟩
    obtain ⟨l, r, hr⟩ := (isinfix_iff _ _).mp hin
    refine ⟨l, image h p, r, ?_⟩
    refine And.intro hr ⟨h, ⟨?_, ?_⟩⟩
    · intro y _
      exact length_pos_of_ne_nil (hne y)
    · rfl
  · rintro ⟨l, u, r, hr, h, hne, hu⟩
    refine ⟨fun y => nonEmpty (h y), ?_, ?_⟩
    · intro y e
      exact (nonEmpty_ne_nil (h y)) e
    · have hfm : p.flatMap (fun y => nonEmpty (h y)) = p.flatMap h := by
        apply flatMap_ext
        intro y hy
        have hpos := hne y hy
        have hne' : h y ≠ [] := by
          intro e
          rw [e] at hpos
          simp at hpos
        simp [nonEmpty, hne']
      rw [image, hfm, hu]
      exact (isinfix_iff _ _).mpr ⟨l, r, hr⟩

lemma enc?_iff (p : List A) (w : List Bool) : enc? p w = true ↔ Encounters p w := by
  rw [enc?, anyImage?_iff]
  constructor
  · rintro ⟨u, hu, h, hne, hu'⟩
    obtain ⟨l, r, hr⟩ := (mem_factorsOf_iff _ _).mp hu
    refine ⟨fun y => nonEmpty (h y), ?_, ?_⟩
    · intro y e
      exact (nonEmpty_ne_nil (h y)) e
    · have hfm : p.flatMap (fun y => nonEmpty (h y)) = p.flatMap h := by
        apply flatMap_ext
        intro y hy
        have hpos := hne y hy
        have hne' : h y ≠ [] := by
          intro e
          rw [e] at hpos
          simp at hpos
        simp [nonEmpty, hne']
      rw [image, hfm, hu']
      exact (isinfix_iff _ _).mpr ⟨l, r, hr⟩
  · rintro ⟨h, hne, hin⟩
    obtain ⟨l, r, hr⟩ := (isinfix_iff _ _).mp hin
    refine ⟨image h p, ?_, h, ?_, ?_⟩
    · exact (mem_factorsOf_iff _ _).mpr ⟨l, r, hr⟩
    · intro y _
      exact length_pos_of_ne_nil (hne y)
    · rfl

/-- The empty word avoids a nonempty pattern. -/
lemma enc?_nil (p : List A) (hp : p ≠ []) : enc? p [] = false := by
  have hnot : enc? p [] ≠ true := by
    intro h
    obtain ⟨u, hu, h, hne, hu'⟩ := (anyImage?_iff p (factorsOf ([] : List Bool))).mp h
    have hu'' : u = [] := by
      have hmem : u ∈ factorsOf ([] : List Bool) := hu
      rw [factorsOf] at hmem
      simp at hmem
      exact hmem
    subst hu''
    have hlen := sum_lengths_ge' p h (fun y hy => length_pos_of_ne_nil (fun e => by
      have hpos := hne y hy
      rw [e] at hpos
      simp at hpos))
    rw [← List.length_flatMap, hu'] at hlen
    simp only [List.length_nil] at hlen
    have hpos : 0 < p.length := by
      cases p with
      | nil => exact absurd rfl hp
      | cons a t => simp
    omega
  cases h : enc? p [] with
  | true => exact absurd h hnot
  | false => rfl

/-- If `w'` is a prefix of `w` and `w` avoids `p`, then `w'` avoids `p`. -/
lemma enc?_false_of_prefix {p : List A} {w w' rest : List Bool} (hw : w = w' ++ rest)
    (he : enc? p w = false) : enc? p w' = false := by
  by_contra hne
  have hne' : enc? p w' = true := by
    cases h : enc? p w' with
    | true => rfl
    | false => exact absurd h hne
  obtain ⟨h, hne2, hin⟩ := (enc?_iff p w').mp hne'
  obtain ⟨l, r, hr⟩ := (isinfix_iff _ _).mp hin
  have hfac : image h p <:+: w := by
    refine (isinfix_iff _ _).mpr ⟨l, r ++ rest, ?_⟩
    calc l ++ image h p ++ (r ++ rest) = (l ++ image h p ++ r) ++ rest := by simp [List.append_assoc]
      _ = (w' ++ rest) := by rw [hr]
      _ = w := hw.symm
  have hw' : enc? p w = true := (enc?_iff p w).mpr ⟨h, hne2, hfac⟩
  rw [hw'] at he
  exact Bool.noConfusion he

/-- Words of `avoidSet p n` have length `n` and avoid `p`. -/
lemma mem_avoidSet (p : List A) (hp : p ≠ []) : ∀ (n : ℕ) (w : List Bool),
    w ∈ avoidSet p n → w.length = n ∧ enc? p w = false := by
  intro n
  induction n with
  | zero =>
      intro w hw
      rw [avoidSet] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨rfl, enc?_nil p hp⟩
      · exact absurd hw (by simp)
  | succ n ih =>
      intro w hw
      rw [avoidSet] at hw
      obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
      have hw3 : enc? p w = false := by simpa using hw2
      obtain ⟨w', hw', hb⟩ := List.mem_flatMap.mp hw1
      obtain ⟨hl, he⟩ := ih w' hw'
      rcases List.mem_cons.mp hb with hb | hb
      · have hweq : w = w' ++ [false] := hb
        rw [hweq] at hw3 ⊢
        exact ⟨by simp [hl], hw3⟩
      · rcases List.mem_cons.mp hb with hb | hb
        · have hweq : w = w' ++ [true] := hb
          rw [hweq] at hw3 ⊢
          exact ⟨by simp [hl], hw3⟩
        · exact absurd hb (by simp)

/-- Conversely every word of length `n` avoiding `p` is in `avoidSet p n`. -/
lemma mem_avoidSet_of (p : List A) : ∀ (n : ℕ) (w : List Bool),
    w.length = n → enc? p w = false → w ∈ avoidSet p n := by
  intro n
  induction n with
  | zero =>
      intro w hl he
      have hw : w = [] := List.eq_nil_of_length_eq_zero hl
      subst hw
      rw [avoidSet]
      simp
  | succ n ih =>
      intro w hl he
      have hne : w ≠ [] := by
        intro e
        subst e
        simp at hl
      obtain ⟨w', b, rfl⟩ := exists_append_last hne
      have hl' : w'.length = n := by
        simp only [List.length_append, List.length_singleton] at hl
        omega
      have he' : enc? p w' = false := by
        refine enc?_false_of_prefix (w := w' ++ [b]) (w' := w') (rest := [b]) (by rfl) ?_
        exact he
      rw [avoidSet]
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨w', ih w' hl' he', ?_⟩, ?_⟩
      · cases b with
        | false => simp
        | true => simp
      · simp [he]

/-! ### The counting bound -/

/-- For `n ≥ 6` and `m ≤ 3`: `n * 2 ^ m < 2 ^ n`. -/
lemma count_bound : ∀ (n m : ℕ), 6 ≤ n → m ≤ 3 → n * 2 ^ m < 2 ^ n := by
  intro n
  induction n with
  | zero => intro m h; omega
  | succ n ih =>
      intro m hn hm
      by_cases h6 : 6 ≤ n
      · have hstep : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
        have hih := ih m h6 hm
        rw [hstep]
        have hle : n + 1 ≤ 2 * n := by omega
        calc (n + 1) * 2 ^ m ≤ (2 * n) * 2 ^ m := Nat.mul_le_mul_right _ hle
          _ = 2 * (n * 2 ^ m) := by ring
          _ < 2 * 2 ^ n := (Nat.mul_lt_mul_left (by omega)).mpr hih
          _ = 2 ^ n * 2 := by ring
      · have hn5 : n = 5 := by omega
        subst hn5
        interval_cases m <;> norm_num [Nat.pow_succ] <;> omega

/-! ### Corollaries of the counting lemma -/

/-- **Binary corollary of the counting lemma.**  Every pattern `p` over three variables of
length `n ≥ 6` has a binary cyclic word of length `n` that no rotation of it meets.
(No avoidability assumption is needed.) -/
theorem binary_large {n : ℕ} (p : Fin n → Fin 3) (hn : 6 ≤ n) :
    ∃ v : Fin n → Fin 2, Good p v := by
  have hc := count_bound n 3 hn (by omega)
  exact exists_good_of_count n 2 p (by omega) hc

/-- **Counting corollary.**  If `n * k ^ m < k ^ n`, then every pattern over `m` variables of
length `n` has a `k`-letter cyclic word of length `n` that no rotation of it meets. -/
theorem counting_corollary {n k m : ℕ} (p : Fin n → Fin m) (hn : 0 < n)
    (hcard : n * k ^ m < k ^ n) : ∃ v : Fin n → Fin k, Good p v :=
  exists_good_of_count n k p hn hcard

end Search

section Search

variable {A : Type*} [DecidableEq A]

/-! ## Renaming the variables of a pattern -/


/-- The permutation of the variables given by the triple `(a, b, c)`. -/
def perm3 (a b c : Fin 3) : Fin 3 → Fin 3 :=
  fun x => match x with | 0 => a | 1 => b | 2 => c

/-- The inverse of `perm3 a b c`. -/
def inv3 (a b c : Fin 3) : Fin 3 → Fin 3 :=
  fun x => if x = a then 0 else if x = b then 1 else 2

lemma perm3_inv3 (a b c : Fin 3) (h : a ≠ b ∧ b ≠ c ∧ a ≠ c) (x : Fin 3) :
    perm3 a b c (inv3 a b c x) = x := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all [inv3, perm3]

lemma inv3_perm3 (a b c : Fin 3) (h : a ≠ b ∧ b ≠ c ∧ a ≠ c) (x : Fin 3) :
    inv3 a b c (perm3 a b c x) = x := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all [inv3, perm3]

/-- Renaming the variables of a pattern does not change which words meet it. -/
lemma encounters_map_equiv {a b c : Fin 3} (hd : a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (p : List (Fin 3)) (w : List Bool) :
    Encounters p w ↔ Encounters (p.map (perm3 a b c)) w := by
  constructor
  · rintro ⟨h, hne, hin⟩
    refine ⟨fun x => h (inv3 a b c x), ?_, ?_⟩
    · intro x ex
      exact absurd ex (hne (inv3 a b c x))
    · have himg : image (fun x => h (inv3 a b c x)) (p.map (perm3 a b c)) = image h p := by
        unfold image
        rw [List.flatMap_map]
        calc p.flatMap (fun x => h (inv3 a b c (perm3 a b c x))) = p.flatMap h := by
              apply flatMap_ext
              intro x _
              have hx : inv3 a b c (perm3 a b c x) = x := inv3_perm3 a b c hd x
              rw [hx]
            _ = image h p := rfl
      rw [himg]
      exact hin
  · rintro ⟨h, hne, hin⟩
    refine ⟨fun x => h (perm3 a b c x), ?_, ?_⟩
    · intro x ex
      exact absurd ex (hne (perm3 a b c x))
    · have himg : image (fun x => h (perm3 a b c x)) p = image h (p.map (perm3 a b c)) := by
        unfold image
        rw [List.flatMap_map]
      rw [himg]
      exact hin

lemma bool_eq_iff_true {a b : Bool} : a = b ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> simp

lemma enc?_rename {a b c : Fin 3} (hd : a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (p : List (Fin 3)) (w : List Bool) :
    enc? p w = enc? (p.map (perm3 a b c)) w := by
  rw [bool_eq_iff_true, enc?_iff, enc?_iff]
  exact encounters_map_equiv hd p w

lemma filter_congr' {α : Type*} (P Q : α → Bool) (l : List α) (h : ∀ x ∈ l, P x = Q x) :
    l.filter P = l.filter Q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons]
      rw [h a (by simp)]
      by_cases hQ : Q a = true
      · simp [hQ]
        exact ih (fun x hx => h x (by simp [hx]))
      · simp [hQ]
        exact ih (fun x hx => h x (by simp [hx]))

lemma avoidSet_rename {a b c : Fin 3} (hd : a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (p : List (Fin 3)) :
    ∀ n, avoidSet p n = avoidSet (p.map (perm3 a b c)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [avoidSet, ih]
      congr 1
      funext v
      rw [enc?_rename hd p v]

/-- If `q` is a renaming of `p`, then the avoiding words of `p` and of `q` agree. -/
lemma avoidSet_rename_of {a b c : Fin 3} (hd : a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (p q : List (Fin 3)) (h : p.map (perm3 a b c) = q) :
    ∀ n, avoidSet p n = avoidSet q n := by
  intro n
  rw [avoidSet_rename hd p n, h]

/-! ## Cyclic words at the list level -/

/-- All rotations of the word `v`. -/
def rotations : List Bool → List (List Bool)
  | [] => [[]]
  | v => (List.finRange v.length).map (fun r => v.drop r ++ v.take r)

/-- The cyclic word `v` avoids the pattern `p` if no rotation of `v` meets `p`. -/
def goodL (p : List (Fin 3)) (v : List Bool) : Prop :=
  ∀ w ∈ rotations v, ¬ Encounters p w

/-- The decidable version of `goodL`. -/
def goodL? (p : List (Fin 3)) (v : List Bool) : Bool :=
  (rotations v).all fun w => !enc? p w

lemma goodL?_iff (p : List (Fin 3)) (v : List Bool) : goodL? p v = true ↔ goodL p v := by
  simp only [goodL?, goodL, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro h w hw henc
    have h2 := h w hw
    have h3 : ¬ (enc? p w = true) := by simp [h2]
    rw [enc?_iff] at h3
    exact h3 henc
  · rintro h w hw
    have h2 : enc? p w = false := by
      cases he : enc? p w with
      | true =>
        have henc : Encounters p w := (enc?_iff p w).mp he
        have hfalse : False := (h w hw) henc
        exact hfalse.elim
      | false => rfl
    simp [h2]

/-- Is there a binary cyclic word of length `|p|` avoiding `p`? -/
def existsGoodL? (p : List (Fin 3)) : Bool :=
  (allWords p.length).any (goodL? p)

lemma mem_allWords_iff : ∀ (n : ℕ) (w : List Bool), w ∈ allWords n ↔ w.length = n := by
  intro n
  induction n with
  | zero =>
      intro w
      cases w with
      | nil => simp [allWords]
      | cons b w => simp [allWords]
  | succ n ih =>
      intro w
      rw [allWords, List.mem_flatMap]
      constructor
      · rintro ⟨u, hu, hmem⟩
        rcases List.mem_cons.mp hmem with h | h
        · subst h
          have := (ih u).mp hu
          simp [this]
        · rcases List.mem_cons.mp h with h | h
          · subst h
            have := (ih u).mp hu
            simp [this]
          · exact absurd h (by simp)
      · intro h
        cases w with
        | nil => simp at h
        | cons b w =>
            have hw : w.length = n := by simp at h; omega
            refine ⟨w, (ih w).mpr hw, ?_⟩
            cases b with
            | false => simp
            | true => simp

/-- All patterns of length at most `n` over three variables. -/
def allPatterns : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (allPatterns n).flatMap (fun p => (List.finRange 3).map (fun a => p ++ [a]))

/-! ## The finite check for the small binary patterns -/

/-- A covering pattern: the pattern, its canonical form, and the triple of the bijection of the variables taking the pattern to the canonical form. -/
structure CoveringEntry where
  /-- the pattern -/
  pat : List (Fin 3)
  /-- its canonical form -/
  canon : List (Fin 3)
  /-- the bijection sends 0 to `a`, 1 to `b`, 2 to `c` -/
  a : Fin 3
  b : Fin 3
  c : Fin 3
  deriving DecidableEq

/-- The canonical covering patterns: patterns of length at most five with no good binary cyclic word, up to renaming of the variables. -/
def canonicalCovering : List (List (Fin 3)) :=
  [[0], [0, 0, 1], [0, 0, 1, 2, 1], [0, 1], [0, 1, 0], [0, 1, 0, 2, 2], [0, 1, 1], [0, 1, 1, 0, 2], [0, 1, 2], [0, 1, 2, 1, 0], [0, 1, 2, 2, 1]]

/-- Every covering pattern of length at most five, with its canonical form and the triple of the bijection taking the pattern to it. -/
def coveringData : List CoveringEntry :=
  [
    { pat := [0], canon := [0], a := 0, b := 1, c := 2 },
    { pat := [0, 0, 1], canon := [0, 0, 1], a := 0, b := 1, c := 2 },
    { pat := [0, 0, 1, 2, 1], canon := [0, 0, 1, 2, 1], a := 0, b := 1, c := 2 },
    { pat := [0, 0, 2], canon := [0, 0, 1], a := 0, b := 2, c := 1 },
    { pat := [0, 0, 2, 1, 2], canon := [0, 0, 1, 2, 1], a := 0, b := 2, c := 1 },
    { pat := [0, 1], canon := [0, 1], a := 0, b := 1, c := 2 },
    { pat := [0, 1, 0], canon := [0, 1, 0], a := 0, b := 1, c := 2 },
    { pat := [0, 1, 0, 2, 2], canon := [0, 1, 0, 2, 2], a := 0, b := 1, c := 2 },
    { pat := [0, 1, 1], canon := [0, 1, 1], a := 0, b := 1, c := 2 },
    { pat := [0, 1, 1, 0, 2], canon := [0, 1, 1, 0, 2], a := 0, b := 1, c := 2 },
    { pat := [0, 1, 2], canon := [0, 1, 2], a := 0, b := 1, c := 2 },
    { pat := [0, 1, 2, 1, 0], canon := [0, 1, 2, 1, 0], a := 0, b := 1, c := 2 },
    { pat := [0, 1, 2, 2, 1], canon := [0, 1, 2, 2, 1], a := 0, b := 1, c := 2 },
    { pat := [0, 2], canon := [0, 1], a := 0, b := 2, c := 1 },
    { pat := [0, 2, 0], canon := [0, 1, 0], a := 0, b := 2, c := 1 },
    { pat := [0, 2, 0, 1, 1], canon := [0, 1, 0, 2, 2], a := 0, b := 2, c := 1 },
    { pat := [0, 2, 1], canon := [0, 1, 2], a := 0, b := 2, c := 1 },
    { pat := [0, 2, 1, 1, 2], canon := [0, 1, 2, 2, 1], a := 0, b := 2, c := 1 },
    { pat := [0, 2, 1, 2, 0], canon := [0, 1, 2, 1, 0], a := 0, b := 2, c := 1 },
    { pat := [0, 2, 2], canon := [0, 1, 1], a := 0, b := 2, c := 1 },
    { pat := [0, 2, 2, 0, 1], canon := [0, 1, 1, 0, 2], a := 0, b := 2, c := 1 },
    { pat := [1], canon := [0], a := 1, b := 0, c := 2 },
    { pat := [1, 0], canon := [0, 1], a := 1, b := 0, c := 2 },
    { pat := [1, 0, 0], canon := [0, 1, 1], a := 1, b := 0, c := 2 },
    { pat := [1, 0, 0, 1, 2], canon := [0, 1, 1, 0, 2], a := 1, b := 0, c := 2 },
    { pat := [1, 0, 1], canon := [0, 1, 0], a := 1, b := 0, c := 2 },
    { pat := [1, 0, 1, 2, 2], canon := [0, 1, 0, 2, 2], a := 1, b := 0, c := 2 },
    { pat := [1, 0, 2], canon := [0, 1, 2], a := 1, b := 0, c := 2 },
    { pat := [1, 0, 2, 0, 1], canon := [0, 1, 2, 1, 0], a := 1, b := 0, c := 2 },
    { pat := [1, 0, 2, 2, 0], canon := [0, 1, 2, 2, 1], a := 1, b := 0, c := 2 },
    { pat := [1, 1, 0], canon := [0, 0, 1], a := 1, b := 0, c := 2 },
    { pat := [1, 1, 0, 2, 0], canon := [0, 0, 1, 2, 1], a := 1, b := 0, c := 2 },
    { pat := [1, 1, 2], canon := [0, 0, 1], a := 2, b := 0, c := 1 },
    { pat := [1, 1, 2, 0, 2], canon := [0, 0, 1, 2, 1], a := 2, b := 0, c := 1 },
    { pat := [1, 2], canon := [0, 1], a := 2, b := 0, c := 1 },
    { pat := [1, 2, 0], canon := [0, 1, 2], a := 2, b := 0, c := 1 },
    { pat := [1, 2, 0, 0, 2], canon := [0, 1, 2, 2, 1], a := 2, b := 0, c := 1 },
    { pat := [1, 2, 0, 2, 1], canon := [0, 1, 2, 1, 0], a := 2, b := 0, c := 1 },
    { pat := [1, 2, 1], canon := [0, 1, 0], a := 2, b := 0, c := 1 },
    { pat := [1, 2, 1, 0, 0], canon := [0, 1, 0, 2, 2], a := 2, b := 0, c := 1 },
    { pat := [1, 2, 2], canon := [0, 1, 1], a := 2, b := 0, c := 1 },
    { pat := [1, 2, 2, 1, 0], canon := [0, 1, 1, 0, 2], a := 2, b := 0, c := 1 },
    { pat := [2], canon := [0], a := 1, b := 2, c := 0 },
    { pat := [2, 0], canon := [0, 1], a := 1, b := 2, c := 0 },
    { pat := [2, 0, 0], canon := [0, 1, 1], a := 1, b := 2, c := 0 },
    { pat := [2, 0, 0, 2, 1], canon := [0, 1, 1, 0, 2], a := 1, b := 2, c := 0 },
    { pat := [2, 0, 1], canon := [0, 1, 2], a := 1, b := 2, c := 0 },
    { pat := [2, 0, 1, 0, 2], canon := [0, 1, 2, 1, 0], a := 1, b := 2, c := 0 },
    { pat := [2, 0, 1, 1, 0], canon := [0, 1, 2, 2, 1], a := 1, b := 2, c := 0 },
    { pat := [2, 0, 2], canon := [0, 1, 0], a := 1, b := 2, c := 0 },
    { pat := [2, 0, 2, 1, 1], canon := [0, 1, 0, 2, 2], a := 1, b := 2, c := 0 },
    { pat := [2, 1], canon := [0, 1], a := 2, b := 1, c := 0 },
    { pat := [2, 1, 0], canon := [0, 1, 2], a := 2, b := 1, c := 0 },
    { pat := [2, 1, 0, 0, 1], canon := [0, 1, 2, 2, 1], a := 2, b := 1, c := 0 },
    { pat := [2, 1, 0, 1, 2], canon := [0, 1, 2, 1, 0], a := 2, b := 1, c := 0 },
    { pat := [2, 1, 1], canon := [0, 1, 1], a := 2, b := 1, c := 0 },
    { pat := [2, 1, 1, 2, 0], canon := [0, 1, 1, 0, 2], a := 2, b := 1, c := 0 },
    { pat := [2, 1, 2], canon := [0, 1, 0], a := 2, b := 1, c := 0 },
    { pat := [2, 1, 2, 0, 0], canon := [0, 1, 0, 2, 2], a := 2, b := 1, c := 0 },
    { pat := [2, 2, 0], canon := [0, 0, 1], a := 1, b := 2, c := 0 },
    { pat := [2, 2, 0, 1, 0], canon := [0, 0, 1, 2, 1], a := 1, b := 2, c := 0 },
    { pat := [2, 2, 1], canon := [0, 0, 1], a := 2, b := 1, c := 0 },
    { pat := [2, 2, 1, 0, 1], canon := [0, 0, 1, 2, 1], a := 2, b := 1, c := 0 },
  ]

/-- For each canonical covering pattern, a length `N` such that every binary word of length `N` meets the pattern (the smallest such `N`). -/
def canonicalBounds : List (List (Fin 3) × ℕ) :=
  [
  ([0], 1), ([0, 0, 1], 5), ([0, 0, 1, 2, 1], 9), ([0, 1], 2), ([0, 1, 0], 5), ([0, 1, 0, 2, 2], 9), ([0, 1, 1], 5), ([0, 1, 1, 0, 2], 12), ([0, 1, 2], 3), ([0, 1, 2, 1, 0], 11), ([0, 1, 2, 2, 1], 12)
  ]
/-! ## The binary case for short patterns -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Finite check.**  Every pattern of length at most five either has a good binary cyclic word
of that length, or is one of the covering patterns (which have no such word). -/
theorem check_small : ∀ p ∈ allPatterns 5,
    existsGoodL? p = true ∨ (∃ e ∈ coveringData, e.pat = p) := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Renaming check.**  Each covering pattern is carried to its canonical form by the
bijection stored with it. -/
theorem check_renaming_distinct : ∀ e ∈ coveringData,
    e.a ≠ e.b ∧ e.b ≠ e.c ∧ e.a ≠ e.c := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem check_renaming_map : ∀ e ∈ coveringData,
    e.pat.map (perm3 e.a e.b e.c) = e.canon := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem check_canon_in : ∀ e ∈ coveringData, e.canon ∈ canonicalCovering := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Every canonical covering pattern has a recorded bound. -/
theorem every_canonical_has_bound : ∀ q ∈ canonicalCovering,
    ∃ N ∈ List.range 32, (q, N) ∈ canonicalBounds := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Unavoidability check.**  Every canonical covering pattern is met by every binary word of
the length recorded for it, i.e. it is unavoidable over the binary alphabet. -/
theorem check_canonical_unavoidable : ∀ x : List (Fin 3) × ℕ,
    x ∈ canonicalBounds → avoidSet x.1 x.2 = [] := by
  decide

/-- **Conjecture 1.1.03.8 for the binary alphabet and short patterns.**
Let `p` be a pattern over three variables of length at most five. If `p` can be avoided (no
avoiding word runs out, i.e. `avoidSet p N` is non-empty for every `N`), then there is a binary
cyclic word of length `|p|` that avoids `p`. -/
theorem binary_small (p : List (Fin 3)) (hp : p ∈ allPatterns 5)
    (hav : ∀ N, avoidSet p N ≠ []) :
    ∃ v : List Bool, v.length = p.length ∧ goodL p v := by
  rcases check_small p hp with h | h
  · have hex : ∃ v ∈ allWords p.length, goodL? p v = true := by
      simpa [existsGoodL?] using h
    obtain ⟨v, hv, hgood⟩ := hex
    exact ⟨v, (mem_allWords_iff p.length v).mp hv, (goodL?_iff p v).mp hgood⟩
  · obtain ⟨e, he, hpe⟩ := h
    have habc : e.a ≠ e.b ∧ e.b ≠ e.c ∧ e.a ≠ e.c := check_renaming_distinct e he
    have hmap := check_renaming_map e he
    have hq := check_canon_in e he
    obtain ⟨N, hNr, hN⟩ : ∃ N ∈ List.range 32, (e.canon, N) ∈ canonicalBounds :=
      every_canonical_has_bound e.canon hq
    have hren : avoidSet e.pat N = avoidSet e.canon N :=
      avoidSet_rename_of (a := e.a) (b := e.b) (c := e.c) habc e.pat e.canon hmap N
    have hqN : avoidSet e.canon N = [] := check_canonical_unavoidable (e.canon, N) hN
    have h1 : avoidSet e.pat N = [] := by rw [hren, hqN]
    have h2 : avoidSet p N = [] := by rw [← hpe, h1]
    exact (hav N h2).elim

end Search

end WordsCircularBinary
