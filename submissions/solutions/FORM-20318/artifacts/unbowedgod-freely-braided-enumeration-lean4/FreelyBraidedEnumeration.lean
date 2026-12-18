import Mathlib

/-!
# Exact enumeration of freely braided permutations, and Mathar's recurrence

Green and Losonczy (Ann. Comb. 6 (2002) 337-348) ask for the number `f n` of freely braided
permutations of `n` letters, that is, of the permutations avoiding `3421, 4231, 4312` and `4321`.
Mansour (DMTCS 6 (2004) 461-470) found the generating function. OEIS A108600 records in addition
a recurrence for these numbers as a conjecture of R. J. Mathar (24 August 2013).

Main results, all for the permutations themselves and for every `n`.

* `FreelyBraided.mathar` : Mathar's conjectured recurrence is true for all `n ≥ 6`.
* `FreelyBraided.recurrence_catalan` : `(n + 3) (f (n+4) - 4 f (n+3) - f n) = -5 (5n + 3) cₙ` with
  `cₙ` the Catalan numbers.
* `FreelyBraided.green_losonczy`, `FreelyBraided.enumeration` : Mansour's generating function, proved
  from the definition for permutations of `Fin n`.
* `FreelyBraided.closed_form` : the closed form `(1-3x-x²+x³-x²(1+x)²C) / (1-4x-x⁴)`.
* `FreelyBraided.printed_false'`, `FreelyBraided.printed_coefficient` : the second closed form printed
  in Theorem 1.3 of Mansour's paper, with denominator `1-4x-x²`, is false.

The proof is different from Mansour's. Writing permutations backwards and inserting the maximum gives
a generating tree whose nodes have two labels `(k, r)` : the active sites are `0, …, k` and the
longest decreasing prefix has length `r`. The children are `(k+1, r+1)`, then `(k+1, 1)` (or `(2, 1)`
if `r = 1`), and `(min j r, min j r)` for `j = 2, …, k`. The kernel method then gives the generating
function.
-/

namespace FreelyBraided

/-! ### Freely braided permutations

A permutation of `0, …, n - 1` is written as a list `l` with `l.Perm (List.range n)`. -/

/-- `l` avoids the four patterns `4321, 4231, 4312, 3421`: `l` is freely braided (Green and
Losonczy). -/
def FB (l : List ℕ) : Prop := ∀ a b c d, [a, b, c, d].Sublist l →
  ¬ (d < c ∧ c < b ∧ b < a) ∧ ¬ (d < b ∧ b < c ∧ c < a) ∧
  ¬ (c < d ∧ d < b ∧ b < a) ∧ ¬ (d < c ∧ c < a ∧ a < b)

/-- The freely braided permutations of `0, …, n - 1`. -/
def FBSet (n : ℕ) : Set (List ℕ) := {l | l.Perm (List.range n) ∧ FB l}

/-- The reversed condition: `l` avoids `1234, 1324, 2134, 1243`. -/
def Av (l : List ℕ) : Prop := ∀ a b c d, [a, b, c, d].Sublist l →
  ¬ (a < b ∧ b < c ∧ c < d) ∧ ¬ (a < c ∧ c < b ∧ b < d) ∧
  ¬ (b < a ∧ a < c ∧ c < d) ∧ ¬ (a < b ∧ b < d ∧ d < c)

lemma av_reverse {l : List ℕ} : Av l.reverse ↔ FB l := by
  constructor
  · intro h a b c d hs
    have hs' : [d, c, b, a].Sublist l.reverse := by simpa using hs.reverse
    obtain ⟨h1, h2, h3, h4⟩ := h d c b a hs'
    exact ⟨h1, h2, h3, fun h => h4 h⟩
  · intro h a b c d hs
    have hs' : [d, c, b, a].Sublist l := by simpa using hs.reverse
    obtain ⟨h1, h2, h3, h4⟩ := h d c b a hs'
    exact ⟨h1, h2, h3, fun h => h4 h⟩

/-! ### Inserting a new maximum -/

/-- `p ++ M :: s` avoids the patterns when `p ++ s` does and `M` is a new maximum. -/
def Act (p s : List ℕ) : Prop :=
  (∀ a b c, [a, b, c].Sublist p →
    ¬ (a < b ∧ b < c) ∧ ¬ (a < c ∧ c < b) ∧ ¬ (b < a ∧ a < c)) ∧
  (∀ a b, [a, b].Sublist p → a < b → ∀ c ∈ s, ¬ b < c)

lemma sublist_insert {p s : List ℕ} {M : ℕ} {t : List ℕ} (h : t.Sublist (p ++ M :: s)) :
    t.Sublist (p ++ s) ∨ ∃ t₁ t₂, t = t₁ ++ M :: t₂ ∧ t₁.Sublist p ∧ t₂.Sublist s := by
  rw [List.sublist_append_iff] at h
  obtain ⟨t₁, t₂, rfl, h1, h2⟩ := h
  rw [List.sublist_cons_iff] at h2
  rcases h2 with h2 | ⟨r, rfl, hr⟩
  · exact Or.inl (h1.append h2)
  · exact Or.inr ⟨t₁, r, rfl, h1, hr⟩

theorem av_insert {p s : List ℕ} {M : ℕ} (hM : ∀ x ∈ p ++ s, x < M) :
    Av (p ++ M :: s) ↔ Av (p ++ s) ∧ Act p s := by
  constructor
  · intro h
    refine ⟨fun a b c d hs => h a b c d (hs.trans ((List.Sublist.refl p).append
      (List.sublist_cons_self M s))), fun a b c hs => ?_, fun a b hs hab c hc hbc => ?_⟩
    · have hsub : [a, b, c, M].Sublist (p ++ M :: s) := by
        have : [a, b, c, M] = [a, b, c] ++ [M] := rfl
        rw [this]
        exact hs.append (by simp)
      have hmem : ∀ x ∈ [a, b, c], x < M := fun x hx =>
        hM x (List.mem_append_left _ (hs.subset hx))
      have ha := hmem a (by simp)
      have hb := hmem b (by simp)
      have hc := hmem c (by simp)
      obtain ⟨h1, h2, h3, -⟩ := h a b c M hsub
      exact ⟨fun e => h1 ⟨e.1, e.2, hc⟩, fun e => h2 ⟨e.1, e.2, hb⟩, fun e => h3 ⟨e.1, e.2, hc⟩⟩
    · have hsub : [a, b, M, c].Sublist (p ++ M :: s) := by
        have : [a, b, M, c] = [a, b] ++ M :: [c] := rfl
        rw [this]
        exact hs.append (List.Sublist.cons_cons M (List.singleton_sublist.2 hc))
      have hcM : c < M := hM c (List.mem_append_right _ hc)
      exact (h a b M c hsub).2.2.2 ⟨hab, hbc, hcM⟩
  · rintro ⟨h, hA, hB⟩ a b c d hs
    rcases sublist_insert hs with hs | ⟨t₁, t₂, ht, h1, h2⟩
    · exact h a b c d hs
    · have m1 : ∀ x ∈ t₁, x < M := fun x hx => hM x (List.mem_append_left _ (h1.subset hx))
      have m2 : ∀ x ∈ t₂, x < M := fun x hx => hM x (List.mem_append_right _ (h2.subset hx))
      match t₁, ht, h1, m1 with
      | [], ht, h1, m1 =>
        simp only [List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        have hb := m2 b (by simp)
        have hc := m2 c (by simp)
        have hd := m2 d (by simp)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      | [x], ht, h1, m1 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        have hc := m2 c (by simp)
        have hd := m2 d (by simp)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      | [x, y], ht, h1, m1 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
        have hd := m2 d (by simp)
        have := hB a b h1
        refine ⟨by omega, by omega, by omega, ?_⟩
        rintro ⟨e1, e2, -⟩
        exact this e1 d (h2.subset (by simp)) e2
      | [x, y, z], ht, h1, m1 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
        obtain ⟨e1, e2, e3⟩ := hA a b c h1
        refine ⟨fun e => e1 ⟨e.1, e.2.1⟩, fun e => e2 ⟨e.1, e.2.1⟩, fun e => e3 ⟨e.1, e.2.1⟩, ?_⟩
        have hc := m1 c (by simp)
        omega
      | x :: y :: z :: w :: t, ht, h1, m1 =>
        simp only [List.cons_append, List.cons.injEq] at ht
        have := ht.2.2.2.2
        simp at this

/-- `p` is decreasing: it contains no ascent. -/
def Desc (p : List ℕ) : Prop := ∀ a b, [a, b].Sublist p → ¬ a < b

lemma Desc.act {p : List ℕ} (h : Desc p) (s : List ℕ) : Act p s := by
  refine ⟨fun a b c hs => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, fun a b hs hab => absurd hab (h a b hs)⟩
  · exact h a b ((show [a, b].Sublist [a, b, c] by simp).trans hs) e.1
  · exact h a c ((show [a, c].Sublist [a, b, c] from
      List.Sublist.cons_cons a (List.sublist_cons_self b [c])).trans hs) e.1
  · exact h a c ((show [a, c].Sublist [a, b, c] from
      List.Sublist.cons_cons a (List.sublist_cons_self b [c])).trans hs) e.2

/-- The label of a permutation `l` (written backwards): the active sites are `0, …, k` and the
longest decreasing prefix has length `r`. -/
structure Lab (l : List ℕ) (k r : ℕ) : Prop where
  act : ∀ p s, l = p ++ s → (Act p s ↔ p.length ≤ k)
  desc : ∀ p s, l = p ++ s → (Desc p ↔ p.length ≤ r)

/-- Labels of the children of a permutation with label `(k, r)`. -/
def step (k r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (k + 1, r + 1)
  | 1 => (if 2 ≤ r then k + 1 else 2, 1)
  | j + 2 => (min (j + 2) r, min (j + 2) r)

lemma act_nil (s : List ℕ) : Act [] s := by
  refine ⟨fun a b c h => ?_, fun a b h => ?_⟩ <;> simp at h

lemma act_single (x : ℕ) (s : List ℕ) : Act [x] s := by
  refine ⟨fun a b c h => ?_, fun a b h => ?_⟩
  · have := h.length_le; simp at this
  · have := h.length_le; simp at this

lemma desc_nil : Desc [] := fun a b h => by simp at h

lemma desc_single (x : ℕ) : Desc [x] := fun a b h => by
  have := h.length_le; simp at this

lemma act_cons_max {M : ℕ} {p s : List ℕ} (hM : ∀ x ∈ p ++ s, x < M) :
    Act (M :: p) s ↔ Act p s := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c hs => h1 a b c (hs.cons M), fun a b hs => h2 a b (hs.cons M)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b c hs => ?_, fun a b hs hab => ?_⟩
    · rw [List.sublist_cons_iff] at hs
      rcases hs with hs | ⟨r, hr, hs⟩
      · exact h1 a b c hs
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hb : b < a := hM b (List.mem_append_left _ (hs.subset (by simp)))
        have hc : c < a := hM c (List.mem_append_left _ (hs.subset (by simp)))
        refine ⟨?_, ?_, ?_⟩ <;> omega
    · rw [List.sublist_cons_iff] at hs
      rcases hs with hs | ⟨r, hr, hs⟩
      · exact h2 a b hs hab
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hb : b < a := hM b (List.mem_append_left _ (hs.subset (by simp)))
        omega

lemma desc_cons_max {M : ℕ} {p : List ℕ} (hM : ∀ x ∈ p, x < M) : Desc (M :: p) ↔ Desc p := by
  constructor
  · intro h a b hs; exact h a b (hs.cons M)
  · intro h a b hs
    rw [List.sublist_cons_iff] at hs
    rcases hs with hs | ⟨r, hr, hs⟩
    · exact h a b hs
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hb : b < a := hM b (hs.subset (by simp))
      omega

/-- Site `0`: the new maximum comes first. -/
lemma Lab.zero {l : List ℕ} {k r M : ℕ} (h : Lab l k r) (hM : ∀ x ∈ l, x < M) :
    Lab (M :: l) (k + 1) (r + 1) := by
  constructor
  · rintro (_ | ⟨y, p⟩) s hl
    · simp [act_nil]
    · simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      rw [act_cons_max hM, h.act p s rfl]
      simp
  · rintro (_ | ⟨y, p⟩) s hl
    · simp [desc_nil]
    · simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      rw [desc_cons_max fun x hx => hM x (List.mem_append_left _ hx), h.desc p s rfl]
      simp

/-- Insertion after at least two entries. -/
lemma Lab.large {p s : List ℕ} {k r M : ℕ} (h : Lab (p ++ s) k r) (hM : ∀ x ∈ p ++ s, x < M)
    (h2 : 2 ≤ p.length) (hnd : (p ++ s).Nodup) :
    Lab (p ++ M :: s) (min p.length r) (min p.length r) := by
  have hdes : ∀ q t, p ++ M :: s = q ++ t → (Desc q ↔ q.length ≤ min p.length r) := by
    intro q t hqt
    rw [List.append_eq_append_iff] at hqt
    rcases hqt with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · -- `q = p ++ w`
      rcases w with _ | ⟨y, w⟩
      · have := h.desc p s rfl
        simp only [List.append_nil]
        rw [this]; omega
      · simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, -⟩ := hw
        constructor
        · intro hd
          exfalso
          obtain ⟨x, hx⟩ : ∃ x, x ∈ p := by
            rcases p with _ | ⟨x, p⟩
            · simp at h2
            · exact ⟨x, by simp⟩
          refine hd x M ?_ (hM x (List.mem_append_left _ hx))
          have : [x, M] = [x] ++ [M] := rfl
          rw [this]
          exact (List.singleton_sublist.2 hx).append (by simp)
        · intro hl
          rw [List.length_append, List.length_cons] at hl
          omega
    · have := h.desc q (w ++ s) (by simp)
      rw [this]
      simp only [List.length_append]
      omega
  refine ⟨?_, hdes⟩
  · intro q t hqt
    rw [← hdes q t hqt]
    have hqt' := hqt
    rw [List.append_eq_append_iff] at hqt
    rcases hqt with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · rcases w with _ | ⟨y, w⟩
      · simp only [List.append_nil, List.nil_append] at hw ⊢
        subst hw
        refine ⟨fun hA a b hs hab => ?_, fun hd => hd.act _⟩
        exact hA.2 a b hs hab M (by simp)
          (hM b (List.mem_append_left _ (hs.subset (by simp))))
      · simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, -⟩ := hw
        refine ⟨fun hA => ?_, fun hd => hd.act _⟩
        exfalso
        obtain ⟨x, y, p', rfl⟩ : ∃ x y p', p = x :: y :: p' := by
          rcases p with _ | ⟨x, _ | ⟨y, p'⟩⟩
          · simp at h2
          · simp at h2
          · exact ⟨x, y, p', rfl⟩
        have hsub : [x, y, M].Sublist ((x :: y :: p') ++ M :: w) := by
          have : [x, y, M] = [x, y] ++ [M] := rfl
          rw [this]
          refine List.Sublist.append ?_ (by simp)
          exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
        obtain ⟨e1, e2, e3⟩ := hA.1 x y M hsub
        have hx : x < M := hM x (by simp)
        have hy : y < M := hM y (by simp)
        have hxy : x ≠ y := by
          rintro rfl
          simp at hnd
        rcases Nat.lt_or_gt_of_ne hxy with e | e
        · exact e1 ⟨e, hy⟩
        · exact e3 ⟨e, hx⟩
    · refine ⟨fun hA a b hs hab => ?_, fun hd => hd.act _⟩
      have hmem : b < M := hM b (by
        have : b ∈ q := hs.subset (by simp)
        simp [this])
      exact hA.2 a b hs hab M (by rw [hw]; simp) hmem

/-- Site `1`: the new maximum comes second. -/
lemma Lab.one {b : ℕ} {l : List ℕ} {k r M : ℕ} (h : Lab (b :: l) k r)
    (hM : ∀ x ∈ b :: l, x < M) (hnd : (b :: l).Nodup) (hk : 1 ≤ k) (hr : 1 ≤ r) (_hrk : r ≤ k) :
    Lab (b :: M :: l) (if 2 ≤ r then k + 1 else 2) 1 := by
  have hbM : b < M := hM b (by simp)
  constructor
  · rintro (_ | ⟨y, _ | ⟨z, p⟩⟩) s hl
    · simp [act_nil]
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have : [b].length ≤ (if 2 ≤ r then k + 1 else 2) := by
        split_ifs <;> simp
      exact ⟨fun _ => this, fun _ => act_single b _⟩
    · simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      -- the prefix is `b :: M :: p`
      have hMp : ∀ x ∈ p, x < M := fun x hx => hM x (by simp [hx])
      have key : Act (b :: M :: p) s ↔ Act (b :: p) s ∧ ∀ z ∈ p, z < b := by
        constructor
        · intro hA
          refine ⟨⟨fun x y z hs => hA.1 x y z ?_, fun x y hs => hA.2 x y ?_⟩, fun z hz => ?_⟩
          · exact hs.trans (List.Sublist.cons_cons _ (List.sublist_cons_self _ _))
          · exact hs.trans (List.Sublist.cons_cons _ (List.sublist_cons_self _ _))
          · have hsub : [b, M, z].Sublist (b :: M :: p) :=
              List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.singleton_sublist.2 hz))
            obtain ⟨-, e2, -⟩ := hA.1 b M z hsub
            have hne : z ≠ b := by
              rintro rfl
              simp [hz] at hnd
            by_contra hcon
            exact e2 ⟨by omega, hMp z hz⟩
        · rintro ⟨hA, hz⟩
          have hMs : ∀ x ∈ p ++ s, x < M := fun x hx => hM x (by
            rw [List.mem_append] at hx
            rcases hx with hx | hx <;> simp [hx])
          have hp : Act p s := ⟨fun x y z hs => hA.1 x y z (hs.cons b),
            fun x y hs => hA.2 x y (hs.cons b)⟩
          have hMp' := (act_cons_max hMs).2 hp
          refine ⟨fun x y z' hs => ?_, fun x y hs hxy => ?_⟩
          · rw [List.sublist_cons_iff] at hs
            rcases hs with hs | ⟨t, ht, hs⟩
            · exact hMp'.1 x y z' hs
            · simp only [List.cons.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              rw [List.sublist_cons_iff] at hs
              rcases hs with hs | ⟨t, ht, hs⟩
              · exact hA.1 x y z' (List.Sublist.cons_cons _ hs)
              · simp only [List.cons.injEq] at ht
                obtain ⟨rfl, rfl⟩ := ht
                have h1 := hz z' (hs.subset (by simp))
                refine ⟨?_, ?_, ?_⟩ <;> omega
          · rw [List.sublist_cons_iff] at hs
            rcases hs with hs | ⟨t, ht, hs⟩
            · exact hMp'.2 x y hs hxy
            · simp only [List.cons.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              rw [List.sublist_cons_iff] at hs
              rcases hs with hs | ⟨t, ht, hs⟩
              · exact hA.2 x y (List.Sublist.cons_cons _ hs) hxy
              · simp only [List.cons.injEq] at ht
                obtain ⟨rfl, rfl⟩ := ht
                intro c hc hbc
                have := hMs c (List.mem_append_right _ hc)
                omega
      rw [key, h.act (b :: p) s rfl]
      simp only [List.length_cons]
      rcases p with _ | ⟨z, p⟩
      · simp only [List.length_nil, List.not_mem_nil, false_implies, implies_true, and_true]
        split_ifs <;> omega
      · by_cases h2 : 2 ≤ r
        · rw [ite_eq_left h2]
          constructor
          · rintro ⟨h1, -⟩; simp only [List.length_cons] at h1 ⊢; omega
          · intro h1
            simp only [List.length_cons] at h1 ⊢
            refine ⟨by omega, ?_⟩
            have hA : Act (b :: z :: p) s := (h.act (b :: z :: p) s rfl).2 (by
              simp only [List.length_cons]; omega)
            have hd : Desc [b, z] := (h.desc [b, z] (p ++ s) rfl).2 h2
            have hzb : z < b := by
              have h1 := hd b z (List.Sublist.refl _)
              have hne : z ≠ b := by
                rintro rfl
                simp at hnd
              omega
            intro w hw
            rw [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hzb
            · have hsub : [b, z, w].Sublist (b :: z :: p) :=
                List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.singleton_sublist.2 hw))
              have e := (hA.1 b z w hsub).2.2
              have hne : w ≠ b := by
                rintro rfl
                simp [hw] at hnd
              by_contra hcon
              exact e ⟨hzb, by omega⟩
        · rw [ite_eq_right h2]
          constructor
          · rintro ⟨-, h1⟩
            exfalso
            have hzb := h1 z (by simp)
            have hd : Desc [b, z] := by
              intro x y hs hxy
              have := List.Sublist.eq_of_length hs (by simp)
              simp only [List.cons.injEq, and_true] at this
              omega
            have := (h.desc [b, z] (p ++ s) rfl).1 hd
            simp at this
            omega
          · intro h1
            simp only [List.length_cons] at h1
            omega
  · rintro (_ | ⟨y, _ | ⟨z, p⟩⟩) s hl
    · simp [desc_nil]
    · simp [desc_single]
    · simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      constructor
      · intro hd
        exact absurd hbM (hd b M (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
          (List.nil_sublist _))))
      · intro h1; simp at h1

/-- The three cases together. -/
lemma Lab.insert {p s : List ℕ} {k r M : ℕ} (h : Lab (p ++ s) k r) (hM : ∀ x ∈ p ++ s, x < M)
    (hnd : (p ++ s).Nodup) (hk : 1 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k) :
    Lab (p ++ M :: s) (step k r p.length).1 (step k r p.length).2 := by
  rcases p with _ | ⟨b, _ | ⟨c, p⟩⟩
  · exact h.zero hM
  · exact h.one hM hnd hk hr hrk
  · exact h.large hM (by simp) hnd

lemma step_bounds {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (j : ℕ) :
    1 ≤ (step k r j).2 ∧ (step k r j).2 ≤ (step k r j).1 := by
  match j with
  | 0 => simp [step]; omega
  | 1 =>
    simp only [step]
    split_ifs <;> omega
  | j + 2 =>
    simp only [step]
    omega

/-! ### The generating tree -/

/-- The freely braided permutations (written backwards) with their labels, level by level; level `n`
contains the permutations of `0, …, n`. -/
def tree : ℕ → List (List ℕ × ℕ × ℕ)
  | 0 => [([0], 1, 1)]
  | n + 1 => (tree n).flatMap fun x =>
      (List.range (x.2.1 + 1)).map fun j => (x.1.insertIdx j (n + 1), step x.2.1 x.2.2 j)

/-- Invariant of the tree. -/
structure Inv (n : ℕ) (x : List ℕ × ℕ × ℕ) : Prop where
  perm : x.1.Perm (List.range (n + 1))
  av : Av x.1
  lab : Lab x.1 x.2.1 x.2.2
  r1 : 1 ≤ x.2.2
  rk : x.2.2 ≤ x.2.1
  kn : x.2.1 ≤ n + 1

lemma insertIdx_eq (l : List ℕ) (j M : ℕ) (hj : j ≤ l.length) :
    l.insertIdx j M = l.take j ++ M :: l.drop j := by
  induction l generalizing j with
  | nil =>
    have : j = 0 := by simpa using hj
    subst this
    simp
  | cons x l ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.length_cons] at hj
      simp [ih j (by omega)]

lemma inv_base : Inv 0 ([0], 1, 1) := by
  refine ⟨by simp, ?_, ⟨?_, ?_⟩, le_rfl, le_rfl, le_rfl⟩
  · intro a b c d hs
    have := hs.length_le
    simp at this
  · intro p s hl
    have hlen := congrArg List.length hl
    simp only [List.length_singleton, List.length_append] at hlen
    refine ⟨fun _ => by simp only; omega, fun _ => ?_⟩
    rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩
    · exact act_nil _
    · exact act_single _ _
    · simp at hlen; omega
  · intro p s hl
    have hlen := congrArg List.length hl
    simp only [List.length_singleton, List.length_append] at hlen
    refine ⟨fun _ => by simp only; omega, fun _ => ?_⟩
    rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩
    · exact desc_nil
    · exact desc_single _
    · simp at hlen; omega

lemma inv_step {n : ℕ} {x : List ℕ × ℕ × ℕ} (h : Inv n x) {j : ℕ} (hj : j ≤ x.2.1) :
    Inv (n + 1) (x.1.insertIdx j (n + 1), step x.2.1 x.2.2 j) := by
  have hlen : x.1.length = n + 1 := by rw [h.perm.length_eq, List.length_range]
  have hjl : j ≤ x.1.length := by rw [hlen]; exact hj.trans h.kn
  have hlt : ∀ y ∈ x.1, y < n + 1 := fun y hy => List.mem_range.1 (h.perm.subset hy)
  have hnd : x.1.Nodup := h.perm.nodup_iff.2 List.nodup_range
  have hsplit : x.1 = x.1.take j ++ x.1.drop j := (List.take_append_drop j x.1).symm
  have htl : (x.1.take j).length = j := by rw [List.length_take]; omega
  have hb := step_bounds h.r1 h.rk j
  refine ⟨?_, ?_, ?_, hb.1, hb.2, ?_⟩
  · refine (List.perm_insertIdx (n + 1) x.1 hjl).trans ?_
    rw [List.range_succ]
    exact (h.perm.cons _).trans (List.perm_append_singleton _ _).symm
  · show Av (x.1.insertIdx j (n + 1))
    rw [insertIdx_eq _ _ _ hjl, av_insert (by rw [← hsplit]; exact hlt), ← hsplit]
    exact ⟨h.av, (h.lab.act _ _ hsplit).2 (by rw [htl]; exact hj)⟩
  · show Lab (x.1.insertIdx j (n + 1)) _ _
    rw [insertIdx_eq _ _ _ hjl]
    have h' : Lab (x.1.take j ++ x.1.drop j) x.2.1 x.2.2 := by rw [← hsplit]; exact h.lab
    have := h'.insert (M := n + 1) (by rw [← hsplit]; exact hlt) (by rw [← hsplit]; exact hnd)
      (h.r1.trans h.rk) h.r1 h.rk
    rw [htl] at this
    exact this
  · show (step x.2.1 x.2.2 j).1 ≤ n + 1 + 1
    have h1 := h.kn
    have h2 := h.rk
    match j with
    | 0 => simp only [step]; omega
    | 1 => simp only [step]; split_ifs <;> omega
    | j + 2 => simp only [step]; omega

lemma tree_inv (n : ℕ) : ∀ x ∈ tree n, Inv n x := by
  induction n with
  | zero =>
    intro x hx
    simp only [tree, List.mem_singleton] at hx
    subst hx
    exact inv_base
  | succ n ih =>
    intro x hx
    simp only [tree, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨y, hy, j, hj, rfl⟩ := hx
    exact inv_step (ih y hy) (by omega)

/-- Every freely braided permutation (written backwards) occurs in the tree. -/
lemma tree_complete (n : ℕ) : ∀ l : List ℕ, l.Perm (List.range (n + 1)) → Av l →
    ∃ x ∈ tree n, x.1 = l := by
  induction n with
  | zero =>
    intro l hl _
    rw [List.range_one, List.perm_singleton] at hl
    exact ⟨([0], 1, 1), by simp [tree], hl.symm⟩
  | succ n ih =>
    intro l hl hA
    have hmem : n + 1 ∈ l := hl.symm.subset (List.mem_range.2 (by omega))
    obtain ⟨p, s, rfl⟩ := List.append_of_mem hmem
    have hperm : (p ++ s).Perm (List.range (n + 1)) := by
      have h1 : (p ++ (n + 1) :: s).Perm ((n + 1) :: (p ++ s)) := List.perm_middle
      rw [List.range_succ] at hl
      have h2 := h1.symm.trans (hl.trans (List.perm_append_singleton _ _))
      exact List.Perm.cons_inv h2
    have hlt : ∀ y ∈ p ++ s, y < n + 1 := fun y hy => List.mem_range.1 (hperm.subset hy)
    obtain ⟨hA', hact⟩ := (av_insert hlt).1 hA
    obtain ⟨x, hx, hxl⟩ := ih _ hperm hA'
    have hinv := tree_inv n x hx
    have hk : p.length ≤ x.2.1 := (hinv.lab.act p s hxl).1 hact
    refine ⟨(x.1.insertIdx p.length (n + 1), step x.2.1 x.2.2 p.length), ?_, ?_⟩
    · simp only [tree, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨x, hx, p.length, by omega, rfl⟩
    · show x.1.insertIdx p.length (n + 1) = _
      rw [hxl, insertIdx_eq _ _ _ (by simp)]
      simp

lemma insertIdx_inj {l l' : List ℕ} {i j M : ℕ} (hi : i ≤ l.length) (hj : j ≤ l'.length)
    (hM : M ∉ l) (hM' : M ∉ l') (h : l.insertIdx i M = l'.insertIdx j M) : l = l' ∧ i = j := by
  rw [insertIdx_eq _ _ _ hi, insertIdx_eq _ _ _ hj] at h
  have key : ∀ (p p' s s' : List ℕ), M ∉ p → M ∉ p' → p ++ M :: s = p' ++ M :: s' →
      p = p' ∧ s = s' := by
    intro p
    induction p with
    | nil =>
      intro p' s s' _ hp' h
      rcases p' with _ | ⟨y, p'⟩
      · simpa using h
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) hp'
    | cons x p ih =>
      intro p' s s' hp hp' h
      rcases p' with _ | ⟨y, p'⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) hp
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [List.mem_cons, not_or] at hp hp'
        obtain ⟨rfl, rfl⟩ := ih p' s s' hp.2 hp'.2 h
        exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := key _ _ _ _ (fun hm => hM (List.mem_of_mem_take hm))
    (fun hm => hM' (List.mem_of_mem_take hm)) h
  constructor
  · rw [← List.take_append_drop i l, ← List.take_append_drop j l', h1, h2]
  · have := congrArg List.length h1
    rw [List.length_take, List.length_take] at this
    omega

lemma tree_nodup (n : ℕ) : ((tree n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [tree]
  | succ n ih =>
    have hnot : ∀ x ∈ tree n, n + 1 ∉ x.1 := by
      intro x hx hmem
      have := List.mem_range.1 ((tree_inv n x hx).perm.subset hmem)
      omega
    have hlen : ∀ x ∈ tree n, x.1.length = n + 1 := fun x hx => by
      rw [(tree_inv n x hx).perm.length_eq, List.length_range]
    simp only [tree, List.map_flatMap, List.map_map]
    rw [List.nodup_flatMap]
    constructor
    · intro x hx
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      have hk := (tree_inv n x hx).kn
      exact (insertIdx_inj (by rw [hlen x hx]; omega) (by rw [hlen x hx]; omega) (hnot x hx)
        (hnot x hx) hij).2
    · have hpw : (tree n).Pairwise fun x y => x.1 ≠ y.1 := by
        rw [List.Nodup, List.pairwise_map] at ih
        exact ih
      refine hpw.imp_of_mem ?_
      intro x y hx hy hxy
      rw [Function.onFun, List.disjoint_left]
      intro l hl hl'
      rw [List.mem_map] at hl hl'
      obtain ⟨i, hi, rfl⟩ := hl
      obtain ⟨j, hj, hij⟩ := hl'
      rw [List.mem_range] at hi hj
      have hk := (tree_inv n x hx).kn
      have hk' := (tree_inv n y hy).kn
      exact hxy (insertIdx_inj (by rw [hlen y hy]; omega) (by rw [hlen x hx]; omega) (hnot y hy)
        (hnot x hx) hij).1.symm

/-- The number of freely braided permutations of `n + 1` letters is the size of level `n`. -/
theorem ncard_eq (n : ℕ) : (FBSet (n + 1)).ncard = (tree n).length := by
  have e : FBSet (n + 1) = List.reverse '' {l | l ∈ (tree n).map Prod.fst} := by
    ext l
    simp only [FBSet, Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
    constructor
    · rintro ⟨hp, hF⟩
      obtain ⟨x, hx, hxl⟩ := tree_complete n l.reverse ((List.reverse_perm l).trans hp)
        (av_reverse.2 hF)
      exact ⟨x.1, ⟨x, hx, rfl⟩, by rw [hxl, List.reverse_reverse]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h := tree_inv n x hx
      exact ⟨(List.reverse_perm _).trans h.perm, av_reverse.1 (by rw [List.reverse_reverse]; exact h.av)⟩
  rw [e, Set.ncard_image_of_injective _ List.reverse_injective]
  have : {l | l ∈ (tree n).map Prod.fst} = (((tree n).map Prod.fst).toFinset : Set (List ℕ)) := by
    ext l; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (tree_nodup n), List.length_map]

theorem ncard_zero : (FBSet 0).ncard = 1 := by
  have : FBSet 0 = {[]} := by
    ext l
    simp only [FBSet, Set.mem_ofPred_eq, List.range_zero, List.perm_nil, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, fun a b c d hs => ?_⟩
      simp at hs
  rw [this, Set.ncard_singleton]

section series

open PowerSeries

/-! ### The generating functions -/

/-- `√(1 - 4x) = 1 - 2 x C(x)`, for a power series `C` with `C = 1 + x C²`. -/
noncomputable def sqrtSeries (C : ℚ⟦X⟧) : ℚ⟦X⟧ := 1 - 2 * X * C

lemma sqrt_sq {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) : sqrtSeries C ^ 2 = 1 - 4 * X := by
  unfold sqrtSeries
  have h : X * C ^ 2 = C - 1 := by
    rw [eq_sub_iff_add_eq, add_comm]; exact hC.symm
  calc (1 - 2 * X * C) ^ 2 = 1 - 4 * X * C + 4 * X * (X * C ^ 2) := by ring
    _ = 1 - 4 * X := by rw [h]; ring

/-- `F` is the first expression of Theorem 1.3. -/
def IsFirst (C F : ℚ⟦X⟧) : Prop :=
  F * (1 - 4 * X - X ^ 2 + (1 - X ^ 2) * sqrtSeries C)
    = 1 - 3 * X - 2 * X ^ 2 + (1 + X) * sqrtSeries C

lemma two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℚ)) h
  simp [← map_ofNat (C (R := ℚ))] at this

lemma ne_zero_of_const {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 := by
  rintro rfl
  simp at h

/-- The first expression in closed form: the denominator is `1 - 4x - x⁴`. -/
theorem corrected {C F : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (hF : IsFirst C F) :
    F * (1 - 4 * X - X ^ 4) = 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C := by
  have hs := sqrt_sq hC
  unfold IsFirst at hF
  set s := sqrtSeries C with hsdef
  have hCs : 2 * X * C = 1 - s := by rw [hsdef]; unfold sqrtSeries; ring
  -- multiply by the conjugate of the denominator
  have key : (4 * X) * (F * (1 - 4 * X - X ^ 4)) =
      (4 * X) * (1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C) := by
    have h1 : F * ((1 - 4 * X - X ^ 2) ^ 2 - (1 - X ^ 2) ^ 2 * s ^ 2)
        = (1 - 3 * X - 2 * X ^ 2 + (1 + X) * s) * (1 - 4 * X - X ^ 2 - (1 - X ^ 2) * s) := by
      rw [← hF]; ring
    rw [hs] at h1
    have h2 : (1 - 3 * X - 2 * X ^ 2 + (1 + X) * s) * (1 - 4 * X - X ^ 2 - (1 - X ^ 2) * s)
        = (1 - 3 * X - 2 * X ^ 2) * (1 - 4 * X - X ^ 2)
          + s * ((1 + X) * (1 - 4 * X - X ^ 2) - (1 - 3 * X - 2 * X ^ 2) * (1 - X ^ 2))
          - (1 + X) * (1 - X ^ 2) * s ^ 2 := by ring
    rw [h2, hs] at h1
    have h3 : F * ((1 - 4 * X - X ^ 2) ^ 2 - (1 - X ^ 2) ^ 2 * (1 - 4 * X))
        = -((4 * X) * (F * (1 - 4 * X - X ^ 4))) := by ring
    rw [h3] at h1
    have h4 : (4 * X : ℚ⟦X⟧) * (X ^ 2 * (1 + X) ^ 2 * C) = 2 * X ^ 2 * (1 + X) ^ 2 * (2 * X * C) := by
      ring
    rw [mul_sub (4 * X), h4, hCs]
    linear_combination -h1
  have h4X : (4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff (R := ℚ) 1) h
    rw [show (4 * X : ℚ⟦X⟧) = PowerSeries.C (R := ℚ) 4 * X by simp [map_ofNat], coeff_C_mul,
      coeff_one_X] at this
    simp at this
  exact mul_left_cancel₀ h4X key

lemma coeff_zero_C {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) : constantCoeff C = 1 := by
  conv_lhs => rw [hC]
  simp

/-- **The second expression printed in Theorem 1.3 is false**: no power series satisfies both. -/
theorem printed_false {C F : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (hF : IsFirst C F) :
    F * (1 - 4 * X - X ^ 2) ≠ 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C := by
  intro h
  rw [← corrected hC hF] at h
  have h1 : F * (X ^ 2 * (X ^ 2 - 1)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [h2] at hF
    unfold IsFirst at hF
    have := congrArg (constantCoeff (R := ℚ)) hF
    simp [sqrtSeries] at this
    norm_num at this
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact pow_ne_zero 2 X_ne_zero h3
    · have := congrArg (constantCoeff (R := ℚ)) h3
      simp at this

/-- The first expression does define a power series. -/
theorem exists_first (C : ℚ⟦X⟧) : ∃ F, IsFirst C F := by
  have hu : constantCoeff (1 - 4 * X - X ^ 2 + (1 - X ^ 2) * sqrtSeries C) ≠ 0 := by
    simp [sqrtSeries]
  refine ⟨(1 - 3 * X - 2 * X ^ 2 + (1 + X) * sqrtSeries C) *
    (1 - 4 * X - X ^ 2 + (1 - X ^ 2) * sqrtSeries C)⁻¹, ?_⟩
  unfold IsFirst
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ hu, mul_one]

/-- The recurrence that follows from the corrected formula. -/
theorem recurrence {C F : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (hF : IsFirst C F) (n : ℕ) :
    coeff (n + 4) F = 4 * coeff (n + 3) F + coeff n F
      - coeff (n + 2) C - 2 * coeff (n + 1) C - coeff n C := by
  have h := congrArg (coeff (R := ℚ) (n + 4)) (corrected hC hF)
  have e1 : F * (1 - 4 * X - X ^ 4) = F - PowerSeries.C (R := ℚ) 4 * (F * X) - F * X ^ 4 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C : ℚ⟦X⟧)
      = 1 - PowerSeries.C (R := ℚ) 3 * X - X ^ 2 + X ^ 3 - C * X ^ 2
        - PowerSeries.C (R := ℚ) 2 * (C * X ^ 3) - C * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [e1, e2] at h
  simp only [map_sub, map_add, coeff_C_mul] at h
  rw [show n + 4 = (n + 3) + 1 from rfl, coeff_succ_mul_X, show n + 3 + 1 = n + 4 from rfl,
    coeff_mul_X_pow, show n + 4 = (n + 2) + 2 from rfl, coeff_mul_X_pow,
    show n + 2 + 2 = (n + 1) + 3 from rfl, coeff_mul_X_pow,
    show n + 1 + 3 = n + 4 from rfl] at h
  have z1 : coeff (R := ℚ) (n + 4) (1 : ℚ⟦X⟧) = 0 := by
    rw [coeff_one]; simp
  have z2 : coeff (R := ℚ) (n + 4) (X : ℚ⟦X⟧) = 0 := by
    rw [coeff_X]; simp
  have z3 : coeff (R := ℚ) (n + 4) (X ^ 2 : ℚ⟦X⟧) = 0 := by
    rw [coeff_X_pow]; simp
  have z4 : coeff (R := ℚ) (n + 4) (X ^ 3 : ℚ⟦X⟧) = 0 := by
    rw [coeff_X_pow]; simp
  have z5 : coeff (R := ℚ) (n + 4) (C * X ^ 4) = coeff n C := coeff_mul_X_pow C 4 n
  rw [z1, z2, z3, z4, z5] at h
  linarith

/-- The Catalan generating function over `ℚ`. -/
noncomputable def cat : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

lemma coeff_cat (n : ℕ) : coeff n cat = (catalan n : ℚ) := by
  simp [cat]

lemma cat_eq : cat = 1 + X * cat ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  change cat ^ 2 * X + 1 = cat at h
  conv_lhs => rw [← h]
  ring

/-! ### Counting the tree -/

/-- Size of level `n`. -/
def tN (n : ℕ) : ℕ := (tree n).length

/-- Weight of one node in `eN`. -/
def ew (x : List ℕ × ℕ × ℕ) : ℕ := if x.2.2 = 1 then x.2.1 - 1 else 0

def eN (n : ℕ) : ℕ := ((tree n).map ew).sum

section weights

variable (C : ℚ⟦X⟧)

noncomputable def TW (n : ℕ) : ℚ⟦X⟧ := ((tree n).map fun x => C ^ x.2.2).sum

noncomputable def UW (n : ℕ) : ℚ⟦X⟧ :=
  ((tree n).map fun x => ((x.2.1 - x.2.2 : ℕ) : ℚ⟦X⟧) * C ^ x.2.2).sum

end weights

/-- The children of a node with label `(k, r)`: first two sites, then the sites `2, …, k`. -/
lemma sum_children {A : Type*} [AddCommMonoid A] (g : ℕ × ℕ → A) (k r : ℕ) (hk : 1 ≤ k) :
    ((List.range (k + 1)).map fun j => g (step k r j)).sum =
      g (step k r 0) + g (step k r 1) +
        ((List.range (k - 1)).map fun j => g (min (j + 2) r, min (j + 2) r)).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.range_succ_eq_map, List.map_cons,
    List.map_cons, List.sum_cons, ← add_assoc]
  congr 1
  simp only [List.map_map, Nat.add_sub_cancel]
  rfl

lemma map_tree_succ {A : Type*} [AddCommMonoid A] (g : ℕ × ℕ → A) (n : ℕ) :
    ((tree (n + 1)).map fun x => g x.2).sum =
      ((tree n).map fun x =>
        ((List.range (x.2.1 + 1)).map fun j => g (step x.2.1 x.2.2 j)).sum).sum := by
  show (((tree n).flatMap _).map fun x : List ℕ × ℕ × ℕ => g x.2).sum = _
  induction tree n with
  | nil => rfl
  | cons y L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      List.map_map]
    rfl

lemma tN_succ (n : ℕ) : tN (n + 1) = ((tree n).map fun x => x.2.1 + 1).sum := by
  unfold tN
  simp only [tree, List.length_flatMap, List.length_map, List.length_range]

/-- `e` at the next level. -/
lemma eN_succ (n : ℕ) :
    eN (n + 1) = ((tree n).map fun x => if 2 ≤ x.2.2 then x.2.1 else 1).sum := by
  have h := map_tree_succ (fun p : ℕ × ℕ => if p.2 = 1 then p.1 - 1 else 0) n
  have e : eN (n + 1) = ((tree (n + 1)).map fun x =>
      (fun p : ℕ × ℕ => if p.2 = 1 then p.1 - 1 else 0) x.2).sum := rfl
  rw [e, h]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hi := tree_inv n x hx
  have h1 := hi.r1
  have h2 := hi.rk
  refine (sum_children (fun p : ℕ × ℕ => if p.2 = 1 then p.1 - 1 else 0) _ _
    (h1.trans h2)).trans ?_
  have hz : ((List.range (x.2.1 - 1)).map fun j => (fun p : ℕ × ℕ => if p.2 = 1 then p.1 - 1 else 0)
      (min (j + 2) x.2.2, min (j + 2) x.2.2)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨j, -, rfl⟩ := hy
    simp only
    split_ifs <;> omega
  rw [hz]
  have h3 : x.2.2 ≠ 0 := by omega
  by_cases h4 : 2 ≤ x.2.2
  · simp [step, h4, h3]
  · simp [step, h4, h3]

lemma e_relation (n : ℕ) : eN (n + 1) + eN n + tN n = tN (n + 1) := by
  rw [eN_succ, tN_succ]
  have h1 : tN n = ((tree n).map fun _ => 1).sum := by simp [tN]
  rw [h1]
  unfold eN
  rw [← List.sum_map_add, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hi := tree_inv n x hx
  have h1 := hi.r1
  have h2 := hi.rk
  unfold ew
  split_ifs <;> omega

lemma geom {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (r : ℕ) :
    X * C * ((List.range r).map fun j => C ^ (j + 2)).sum = C ^ (r + 1) - C := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h : X * C ^ 2 = C - 1 := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hC.symm
    calc C ^ (r + 1) - C + X * C * C ^ (r + 2) = C ^ (r + 1) - C + C ^ (r + 1) * (X * C ^ 2) := by
          ring
      _ = C ^ (r + 1 + 1) - C := by rw [h]; ring

/-- The sites `2, …, k` of a node with label `(k, r)`. -/
lemma tail_sum (C : ℚ⟦X⟧) {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    ((List.range (k - 1)).map fun j => C ^ (min (j + 2) r)).sum =
      ((List.range (r - 1)).map fun j => C ^ (j + 2)).sum + ((k - r : ℕ) : ℚ⟦X⟧) * C ^ r := by
  obtain ⟨d, rfl⟩ : ∃ d, k = r + d := ⟨k - r, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [min_eq_left (by omega)]
  | succ d ih =>
    have e : r + (d + 1) - 1 = (r + d - 1) + 1 := by omega
    rw [e, List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [min_eq_right (by omega), show r + (d + 1) - r = d + 1 by omega,
      show r + d - r = d by omega]
    push_cast
    ring

lemma T_relation {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (n : ℕ) :
    X * C * TW C (n + 1) = C * TW C n - (tN n : ℚ⟦X⟧) + X * C * UW C n := by
  have e : TW C (n + 1) = ((tree n).map fun x => C ^ (x.2.2 + 1) + C +
      (((List.range (x.2.2 - 1)).map fun j => C ^ (j + 2)).sum +
        ((x.2.1 - x.2.2 : ℕ) : ℚ⟦X⟧) * C ^ x.2.2)).sum := by
    have h := map_tree_succ (fun p : ℕ × ℕ => C ^ p.2) n
    have e : TW C (n + 1) = ((tree (n + 1)).map fun x => (fun p : ℕ × ℕ => C ^ p.2) x.2).sum := rfl
    rw [e, h]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hi := tree_inv n x hx
    refine (sum_children (fun p : ℕ × ℕ => C ^ p.2) _ _ (hi.r1.trans hi.rk)).trans ?_
    simp only [step, pow_one]
    rw [tail_sum C hi.r1 hi.rk]
  have key : X * C * TW C (n + 1) = ((tree n).map fun x => C * C ^ x.2.2 + (-1) +
      X * C * (((x.2.1 - x.2.2 : ℕ) : ℚ⟦X⟧) * C ^ x.2.2)).sum := by
    rw [e, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hi := tree_inv n x hx
    have hg := geom hC (x.2.2 - 1)
    rw [Nat.sub_add_cancel hi.r1] at hg
    have h : X * C ^ 2 = C - 1 := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hC.symm
    calc X * C * (C ^ (x.2.2 + 1) + C + (((List.range (x.2.2 - 1)).map fun j => C ^ (j + 2)).sum +
            ((x.2.1 - x.2.2 : ℕ) : ℚ⟦X⟧) * C ^ x.2.2))
        = C ^ x.2.2 * (X * C ^ 2) + X * C ^ 2
          + X * C * ((List.range (x.2.2 - 1)).map fun j => C ^ (j + 2)).sum
          + X * C * (((x.2.1 - x.2.2 : ℕ) : ℚ⟦X⟧) * C ^ x.2.2) := by ring
      _ = C * C ^ x.2.2 + (-1) + X * C * (((x.2.1 - x.2.2 : ℕ) : ℚ⟦X⟧) * C ^ x.2.2) := by
          rw [h, hg]; ring
  rw [key, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  have h1 : ((tree n).map fun _ => (-1 : ℚ⟦X⟧)).sum = -(tN n : ℚ⟦X⟧) := by
    rw [List.map_const', List.sum_replicate, tN, nsmul_eq_mul, mul_neg, mul_one]
  rw [h1]
  unfold TW UW
  ring

lemma U_relation (C : ℚ⟦X⟧) (n : ℕ) :
    UW C (n + 1) = C * UW C n + C * (eN (n + 1) : ℚ⟦X⟧) := by
  have h := map_tree_succ (fun p : ℕ × ℕ => ((p.1 - p.2 : ℕ) : ℚ⟦X⟧) * C ^ p.2) n
  have e : UW C (n + 1) = ((tree (n + 1)).map fun x =>
      (fun p : ℕ × ℕ => ((p.1 - p.2 : ℕ) : ℚ⟦X⟧) * C ^ p.2) x.2).sum := rfl
  rw [e, h, eN_succ]
  have e2 : ((((tree n).map fun x => if 2 ≤ x.2.2 then x.2.1 else 1).sum : ℕ) : ℚ⟦X⟧)
      = ((tree n).map fun x => ((if 2 ≤ x.2.2 then x.2.1 else 1 : ℕ) : ℚ⟦X⟧)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [e2]
  unfold UW
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hi := tree_inv n x hx
  have h1 := hi.r1
  have h2 := hi.rk
  refine (sum_children (fun p : ℕ × ℕ => ((p.1 - p.2 : ℕ) : ℚ⟦X⟧) * C ^ p.2) _ _
    (h1.trans h2)).trans ?_
  have hz : ((List.range (x.2.1 - 1)).map fun j =>
      (fun p : ℕ × ℕ => ((p.1 - p.2 : ℕ) : ℚ⟦X⟧) * C ^ p.2)
      (min (j + 2) x.2.2, min (j + 2) x.2.2)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨j, -, rfl⟩ := hy
    simp
  rw [hz]
  simp only [step, pow_one, add_zero]
  rw [show x.2.1 + 1 - (x.2.2 + 1) = x.2.1 - x.2.2 by omega]
  have : ((if 2 ≤ x.2.2 then x.2.1 + 1 else 2) - 1 : ℕ) = if 2 ≤ x.2.2 then x.2.1 else 1 := by
    split_ifs <;> omega
  rw [this]
  ring

lemma tN_zero : tN 0 = 1 := rfl
lemma eN_zero : eN 0 = 0 := rfl
lemma TW_zero (C : ℚ⟦X⟧) : TW C 0 = C := by simp [TW, tree]
lemma UW_zero (C : ℚ⟦X⟧) : UW C 0 = 0 := by simp [UW, tree]

/-- Generating functions of the two counting sequences. -/
noncomputable def tS : ℚ⟦X⟧ := PowerSeries.mk fun n => (tN n : ℚ)
noncomputable def eS : ℚ⟦X⟧ := PowerSeries.mk fun n => (eN n : ℚ)

lemma eS_relation : (1 + X) * eS = (1 - X) * tS - 1 := by
  ext n
  rw [add_mul, sub_mul, one_mul, one_mul, map_add, map_sub, map_sub, coeff_one]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_zero_X_mul]
    simp [eS, tS, tN_zero, eN_zero]
  · rw [coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [eS, tS, coeff_mk]
    have h := e_relation n
    have h' : ((eN (n + 1) : ℚ) + eN n + tN n) = tN (n + 1) := by exact_mod_cast h
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    linarith

/-- Partial sums. -/
noncomputable def pT (N : ℕ) : ℚ⟦X⟧ := ∑ n ∈ Finset.range N, X ^ n * (tN n : ℚ⟦X⟧)
noncomputable def pE (N : ℕ) : ℚ⟦X⟧ := ∑ n ∈ Finset.range N, X ^ n * (eN n : ℚ⟦X⟧)
noncomputable def pU (C : ℚ⟦X⟧) (N : ℕ) : ℚ⟦X⟧ := ∑ n ∈ Finset.range N, X ^ n * UW C n

lemma coeff_X_pow_natCast (n m a : ℕ) :
    coeff (R := ℚ) m (X ^ n * (a : ℚ⟦X⟧)) = if m = n then (a : ℚ) else 0 := by
  have : (a : ℚ⟦X⟧) = PowerSeries.C (R := ℚ) (a : ℚ) := by simp
  rw [this, mul_comm, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

lemma dvd_tS (N : ℕ) : X ^ N ∣ tS - pT N := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, pT, map_sum]
  simp only [coeff_X_pow_natCast, tS, coeff_mk]
  rw [Finset.sum_ite_eq]
  simp [hm]

lemma dvd_eS (N : ℕ) : X ^ N ∣ eS - pE N := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, pE, map_sum]
  simp only [coeff_X_pow_natCast, eS, coeff_mk]
  rw [Finset.sum_ite_eq]
  simp [hm]

lemma pU_relation {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (N : ℕ) :
    pU C N = C ^ 2 * pE (N + 1) - X ^ N * C * UW C N := by
  induction N with
  | zero => simp [pU, pE, UW_zero, eN_zero]
  | succ N ih =>
    have h1 : pU C (N + 1) = pU C N + X ^ N * UW C N := by
      rw [pU, Finset.sum_range_succ]; rfl
    have h2 : pE (N + 1 + 1) = pE (N + 1) + X ^ (N + 1) * (eN (N + 1) : ℚ⟦X⟧) := by
      rw [pE, Finset.sum_range_succ]; rfl
    have h3 := U_relation C N
    rw [h1, ih, h2, h3]
    linear_combination (-(X ^ N * UW C N)) * hC

lemma pT_relation {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (N : ℕ) :
    C ^ 2 = pT N - X * C * pU C N + X ^ N * C * TW C N := by
  induction N with
  | zero => simp [pU, pT, TW_zero]; ring
  | succ N ih =>
    have h1 : pU C (N + 1) = pU C N + X ^ N * UW C N := by
      rw [pU, Finset.sum_range_succ]; rfl
    have h2 : pT (N + 1) = pT N + X ^ N * (tN N : ℚ⟦X⟧) := by
      rw [pT, Finset.sum_range_succ]; rfl
    have h3 := T_relation hC N
    rw [h1, h2, ih]
    linear_combination (-(X ^ N)) * h3

/-- The kernel-method equation. -/
theorem tS_eq {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) : tS = C ^ 2 + X * C ^ 3 * eS := by
  have hdvd : ∀ N, X ^ N ∣ tS - (C ^ 2 + X * C ^ 3 * eS) := by
    intro N
    have h1 := dvd_tS N
    have h2 := (pow_dvd_pow X (Nat.le_succ N)).trans (dvd_eS (N + 1))
    have e : tS - (C ^ 2 + X * C ^ 3 * eS) = (tS - pT N) - X * C ^ 3 * (eS - pE (N + 1))
        + X ^ N * (-(X * C ^ 2 * UW C N) - C * TW C N) := by
      have a1 := pT_relation hC N
      have a2 := pU_relation hC N
      rw [a2] at a1
      linear_combination -a1
    rw [e]
    exact dvd_add (dvd_sub h1 (Dvd.dvd.mul_left h2 _)) (Dvd.intro _ rfl)
  have hz : tS - (C ^ 2 + X * C ^ 3 * eS) = 0 := by
    ext m
    rw [map_zero]
    exact X_pow_dvd_iff.1 (hdvd (m + 1)) m (Nat.lt_succ_self m)
  exact sub_eq_zero.1 hz

/-! ### The theorems -/

/-- The number of freely braided permutations of `n` letters. -/
noncomputable def f (n : ℕ) : ℕ := (FBSet n).ncard

/-- The generating function of the freely braided permutations. -/
noncomputable def F : ℚ⟦X⟧ := PowerSeries.mk fun n => (f n : ℚ)

lemma F_eq : F = 1 + X * tS := by
  ext n
  rw [map_add, coeff_one]
  rcases n with _ | n
  · rw [coeff_zero_X_mul]
    simp [F, f, ncard_zero]
  · rw [coeff_succ_X_mul]
    simp only [F, tS, coeff_mk, f, ncard_eq, tN]
    simp

/-- **Corrected closed form** of Mansour's generating function, for the permutations themselves. -/
theorem closed_form :
    F * (1 - 4 * X - X ^ 4) = 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat := by
  have hC := cat_eq
  have ht := tS_eq hC
  have he := eS_relation
  set C := cat with hCdef
  have hK : (1 + X - X * C ^ 3 * (1 - X)) * tS = (1 + X) * C ^ 2 - X * C ^ 3 := by
    linear_combination (1 + X) * ht + X * C ^ 3 * he
  have hK0 : (1 + X - X * C ^ 3 * (1 - X)) ≠ 0 := by
    apply ne_zero_of_const
    simp
  apply mul_left_cancel₀ hK0
  rw [F_eq]
  linear_combination (X * (1 - 4 * X - X ^ 4)) * hK +
    (-(C ^ 2 * X ^ 5 + C ^ 2 * X ^ 4 - C ^ 2 * X ^ 3 - C ^ 2 * X ^ 2 + C * X ^ 4 + 3 * C * X ^ 3
      + C * X ^ 2 - C * X - X ^ 5 - 2 * X ^ 4 - X)) * hC

/-- **Mansour's theorem** (the answer to the question of Green and Losonczy): the generating function
of the freely braided permutations is
`(1 - 3x - 2x² + (1 + x) √(1 - 4x)) / (1 - 4x - x² + (1 - x²) √(1 - 4x))`. -/
theorem enumeration : IsFirst cat F := by
  obtain ⟨F', hF'⟩ := exists_first cat
  have h := corrected cat_eq hF'
  have : F = F' := by
    have hne : (1 - 4 * X - X ^ 4 : ℚ⟦X⟧) ≠ 0 := by
      apply ne_zero_of_const
      simp
    apply mul_right_cancel₀ hne
    rw [closed_form, h]
  rw [this]; exact hF'

/-- The second expression printed in Theorem 1.3 of the paper is not the generating function. -/
theorem printed_false' :
    F * (1 - 4 * X - X ^ 2) ≠ 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat :=
  printed_false cat_eq enumeration

lemma cat_ratio (n : ℕ) : ((n : ℚ) + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h3 := Nat.succ_mul_centralBinom_succ n
  have h1' : ((n : ℚ) + 1) * catalan n = n.centralBinom := by exact_mod_cast h1
  have h2' : ((n : ℚ) + 1 + 1) * catalan (n + 1) = (n + 1).centralBinom := by exact_mod_cast h2
  have h3' : ((n : ℚ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast h3
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination ((n : ℚ) + 1) * h2' + h3' - 2 * (2 * (n : ℚ) + 1) * h1'

/-- The recurrence with one Catalan number. -/
theorem recurrence_catalan (n : ℕ) : ((n : ℚ) + 3) * (f (n + 4) - 4 * f (n + 3) - f n)
    = -(5 * (5 * n + 3) * catalan n) := by
  have h := recurrence cat_eq enumeration n
  simp only [F, coeff_mk, coeff_cat] at h
  have r1 := cat_ratio n
  have r2 := cat_ratio (n + 1)
  push_cast at r2
  have hn : ((n : ℚ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [h]
  linear_combination (-((n : ℚ) + 2)) * r2 - (2 * (2 * (n : ℚ) + 3) + 2 * ((n : ℚ) + 3)) * r1

/-- **Mathar's conjecture** (OEIS A108600, 24 August 2013): for `n ≥ 6`
`(1-n) a(n) + (7n-10) a(n-1) + 2(1-4n) a(n-2) + 8(11-2n) a(n-3) + (n-1) a(n-4) + 3(2-n) a(n-5)
+ 2(11-2n) a(n-6) = 0`. -/
theorem mathar (n : ℕ) (hn : 6 ≤ n) :
    (1 - (n : ℤ)) * f n + (7 * n - 10) * f (n - 1) + 2 * (1 - 4 * n) * f (n - 2)
      + 8 * (11 - 2 * n) * f (n - 3) + (n - 1) * f (n - 4) + 3 * (2 - n) * f (n - 5)
      + 2 * (11 - 2 * n) * f (n - 6) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
  have h0 := recurrence_catalan m
  have h1 := recurrence_catalan (m + 1)
  have h2 := recurrence_catalan (m + 2)
  have r0 := cat_ratio m
  have r1 := cat_ratio (m + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 r1
  push_cast at h1 h2 r1
  have p2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have p3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  have p4 : ((m : ℚ) + 4) ≠ 0 := by positivity
  have p5 : ((m : ℚ) + 5) ≠ 0 := by positivity
  have c1 : (catalan (m + 1) : ℚ) = 2 * (2 * m + 1) * catalan m / (m + 2) := by
    rw [eq_div_iff p2]; linear_combination r0
  have c2 : (catalan (m + 2) : ℚ) = 2 * (2 * m + 3) * catalan (m + 1) / (m + 3) := by
    rw [eq_div_iff p3]; linear_combination r1
  have g0 : (f (m + 4) : ℚ) - 4 * f (m + 3) - f m = -(5 * (5 * m + 3) * catalan m) / (m + 3) := by
    rw [eq_div_iff p3]; linear_combination h0
  have g1 : (f (m + 5) : ℚ) - 4 * f (m + 4) - f (m + 1)
      = -(5 * (5 * m + 8) * catalan (m + 1)) / (m + 4) := by
    rw [eq_div_iff p4]; linear_combination h1
  have g2 : (f (m + 6) : ℚ) - 4 * f (m + 5) - f (m + 2)
      = -(5 * (5 * m + 13) * catalan (m + 2)) / (m + 5) := by
    rw [eq_div_iff p5]; linear_combination h2
  have key : (-((m : ℚ) + 5)) * (f (m + 6) - 4 * f (m + 5) - f (m + 2))
      + (3 * m + 12) * (f (m + 5) - 4 * f (m + 4) - f (m + 1))
      + (4 * m + 2) * (f (m + 4) - 4 * f (m + 3) - f m) = 0 := by
    rw [g0, g1, g2, c2, c1]
    field_simp
    ring
  have goal : ((1 - ((m : ℚ) + 6)) * f (m + 6) + (7 * ((m : ℚ) + 6) - 10) * f (m + 5)
      + 2 * (1 - 4 * ((m : ℚ) + 6)) * f (m + 4) + 8 * (11 - 2 * ((m : ℚ) + 6)) * f (m + 3)
      + (((m : ℚ) + 6) - 1) * f (m + 2) + 3 * (2 - ((m : ℚ) + 6)) * f (m + 1)
      + 2 * (11 - 2 * ((m : ℚ) + 6)) * f m) = 0 := by
    linear_combination key
  push_cast
  exact_mod_cast goal

/-- The first values. -/
theorem values : f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 6 ∧ f 4 = 20 ∧ f 5 = 71 ∧ f 6 = 260 := by
  have l : ∀ n m, (tree n).length = m → f (n + 1) = m := fun n m h => by rw [f, ncard_eq, h]
  exact ⟨ncard_zero, l 0 1 rfl, l 1 2 (by decide +kernel), l 2 6 (by decide +kernel),
    l 3 20 (by decide +kernel), l 4 71 (by decide +kernel), l 5 260 (by decide +kernel)⟩

/-- The second printed expression has coefficient `3` at `x²`, while `|S₂| = 2`. -/
theorem printed_coefficient {P : ℚ⟦X⟧}
    (hP : P * (1 - 4 * X - X ^ 2) = 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat) :
    coeff 2 P = 3 := by
  have e1 : P * (1 - 4 * X - X ^ 2) = P - PowerSeries.C (R := ℚ) 4 * (P * X) - P * X ^ 2 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat : ℚ⟦X⟧)
      = 1 - PowerSeries.C (R := ℚ) 3 * X - X ^ 2 + X ^ 3 - cat * X ^ 2
        - PowerSeries.C (R := ℚ) 2 * (cat * X ^ 3) - cat * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [e1, e2] at hP
  have h0 := congrArg (coeff (R := ℚ) 0) hP
  have h1 := congrArg (coeff (R := ℚ) 1) hP
  have h2 := congrArg (coeff (R := ℚ) 2) hP
  have c0 : coeff 0 cat = 1 := by rw [coeff_cat, catalan_zero, Nat.cast_one]
  have k1 : coeff (R := ℚ) 1 (P * X) = coeff 0 P := coeff_succ_mul_X 0 P
  have k2 : coeff (R := ℚ) 2 (P * X) = coeff 1 P := coeff_succ_mul_X 1 P
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow,
    coeff_zero_mul_X] at h0 h1 h2
  rw [k1] at h1
  rw [k2] at h2
  norm_num [c0] at h0 h1 h2
  simp_all
  linarith

/-! ### The same count for permutations of `Fin n` -/

/-- A permutation of `Fin n` avoiding the patterns `4321, 4231, 4312, 3421`. -/
def PermFB {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop := ∀ i j k l : Fin n, i < j → j < k → k < l →
  ¬ (σ l < σ k ∧ σ k < σ j ∧ σ j < σ i) ∧ ¬ (σ l < σ j ∧ σ j < σ k ∧ σ k < σ i) ∧
  ¬ (σ k < σ l ∧ σ l < σ j ∧ σ j < σ i) ∧ ¬ (σ l < σ k ∧ σ k < σ i ∧ σ i < σ j)

/-- The one-line notation of a permutation. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

lemma word_sublist {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c d : ℕ) :
    [a, b, c, d].Sublist (word σ) ↔ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧
      a = σ i ∧ b = σ j ∧ c = σ k ∧ d = σ l := by
  have hlen : (word σ).length = n := by simp [word]
  have hget : ∀ t : Fin (word σ).length, (word σ).get t = (σ (Fin.cast hlen t) : ℕ) := by
    intro t
    rw [List.get_eq_getElem]
    unfold word
    exact List.getElem_ofFn ..
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨g, hg⟩
    have h : ∀ t : Fin 4, [a, b, c, d].get t = (σ (Fin.cast hlen (g t)) : ℕ) := fun t => by
      rw [← hget]; exact hg t
    have mono : ∀ s t : Fin 4, s < t → Fin.cast hlen (g s) < Fin.cast hlen (g t) :=
      fun s t hst => g.strictMono hst
    exact ⟨_, _, _, _, mono 0 1 (by decide), mono 1 2 (by decide), mono 2 3 (by decide),
      h 0, h 1, h 2, h 3⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, rfl, rfl, rfl, rfl⟩
    have hmono : StrictMono fun t : Fin 4 => Fin.cast hlen.symm (![i, j, k, l] t) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro t
      fin_cases t
      · exact hij
      · exact hjk
      · exact hkl
    refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun t => ?_⟩
    rw [hget]
    fin_cases t <;> rfl

lemma word_fb {n : ℕ} (σ : Equiv.Perm (Fin n)) : FB (word σ) ↔ PermFB σ := by
  constructor
  · intro h i j k l hij hjk hkl
    exact h _ _ _ _ ((word_sublist σ _ _ _ _).2 ⟨i, j, k, l, hij, hjk, hkl, rfl, rfl, rfl, rfl⟩)
  · intro h a b c d hs
    obtain ⟨i, j, k, l, hij, hjk, hkl, rfl, rfl, rfl, rfl⟩ := (word_sublist σ _ _ _ _).1 hs
    exact h i j k l hij hjk hkl

lemma word_injective {n : ℕ} : Function.Injective (word (n := n)) := by
  intro σ τ h
  have h' := List.ofFn_injective h
  ext i
  exact congrFun h' i

lemma word_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Perm (List.range n) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    rw [word, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact (σ i).2
    · intro hx
      exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  · rw [word, List.nodup_ofFn]
    intro i j hij
    exact σ.injective (Fin.ext hij)
  · exact List.nodup_range

/-- `f n` counts the permutations of `Fin n` that avoid `4321, 4231, 4312, 3421`. -/
theorem f_eq_card (n : ℕ) : f n = Nat.card {σ : Equiv.Perm (Fin n) // PermFB σ} := by
  have e : FBSet n = word '' {σ : Equiv.Perm (Fin n) | PermFB σ} := by
    ext l
    simp only [FBSet, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hp, hF⟩
      have hlen : l.length = n := by rw [hp.length_eq, List.length_range]
      subst hlen
      have hlt : ∀ i : Fin l.length, l.get i < l.length := fun i =>
        List.mem_range.1 (hp.subset (List.get_mem l i))
      have hnd : l.Nodup := hp.nodup_iff.2 List.nodup_range
      let φ : Fin l.length → Fin l.length := fun i => ⟨l.get i, hlt i⟩
      have hφ : Function.Injective φ := by
        intro i j hij
        have : l.get i = l.get j := congrArg Fin.val hij
        exact List.nodup_iff_injective_get.1 hnd this
      let σ : Equiv.Perm (Fin l.length) := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ)
      have hw : word σ = l := List.ofFn_get l
      exact ⟨σ, (word_fb σ).1 (by rw [hw]; exact hF), hw⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨word_perm σ, (word_fb σ).2 hσ⟩
  rw [f, e, Set.ncard_image_of_injective _ word_injective]
  rfl

/-- **The whole statement for permutations of `Fin n`**: the generating function of the freely braided
permutations, in Mansour's form and in the corrected closed form. -/
theorem green_losonczy :
    (PowerSeries.mk fun n => (Nat.card {σ : Equiv.Perm (Fin n) // PermFB σ} : ℚ))
        * (1 - 4 * X - X ^ 2 + (1 - X ^ 2) * sqrtSeries cat)
      = 1 - 3 * X - 2 * X ^ 2 + (1 + X) * sqrtSeries cat ∧
    sqrtSeries cat ^ 2 = 1 - 4 * X ∧
    (PowerSeries.mk fun n => (Nat.card {σ : Equiv.Perm (Fin n) // PermFB σ} : ℚ))
        * (1 - 4 * X - X ^ 4)
      = 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat := by
  have e : (PowerSeries.mk fun n => (Nat.card {σ : Equiv.Perm (Fin n) // PermFB σ} : ℚ)) = F := by
    ext n
    simp only [F, coeff_mk, f_eq_card]
  rw [e]
  exact ⟨enumeration, sqrt_sq cat_eq, closed_form⟩

end series

end FreelyBraided
