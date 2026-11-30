import Mathlib

/-!
# FORM-20738: T-norms with strong negations, solution of two open problems

Lean 4 formalization of a published result (no novelty is claimed):

* R. Ghiselli Ricci, *T-norms with strong negations: Solution of two open problems*,
  Fuzzy Sets and Systems 332 (2018) 74-77, doi:10.1016/j.fss.2017.04.004.

It answers Problems 1 and 2 of

* B. Jayaram, *T-subnorms with strong associated negation: Some properties*,
  Fuzzy Sets and Systems 323 (2017) 94-102, doi:10.1016/j.fss.2017.01.012.

Both answers are YES: an Archimedean t-subnorm whose associated negation is involutive is
left-continuous (`problem1_answer`) and conditionally cancellative (`problem2_answer`).
The paper's own statements, for t-norms, are `theorem_3_2` and `theorem_4_1`;
`proposition_3_1` is its Proposition 3.1 and `theorem_2_1` is its Theorem 2.1 (Jayaram:
such a t-subnorm is a t-norm). `hypotheses_satisfiable` shows, with the Lukasiewicz t-norm,
that the hypotheses can all be met.

Encoding: a binary operation is a function `T : ℝ → ℝ → ℝ`; every condition is imposed on
`I = [0,1]` only, so the values of `T` outside `I × I` play no role.
The powers are `tpow T x k = x^[k+1]_T`, so `x^[1]_T = x` literally.
-/

namespace FORM20738

open Set

-- The unit interval `I = [0,1]`.
local notation "𝕀" => Set.Icc (0:ℝ) 1

/-! ## Definitions (Section 2 of the paper) -/

/-- Definition 2.1: a fuzzy negation is a decreasing map `n : I → I` with `n 0 = 1`, `n 1 = 0`
(monotonicity is meant in the weak sense). -/
structure IsFuzzyNegation (n : ℝ → ℝ) : Prop where
  mem : ∀ x ∈ 𝕀, n x ∈ 𝕀
  anti : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, x ≤ y → n y ≤ n x
  map_zero : n 0 = 1
  map_one : n 1 = 0

/-- Definition 2.1: a strong (involutive) fuzzy negation, `n ∘ n = id` on `I`. -/
structure IsStrongNegation (n : ℝ → ℝ) : Prop where
  fuzzy : IsFuzzyNegation n
  invol : ∀ x ∈ 𝕀, n (n x) = x

/-- Definition 2.2: a t-subnorm is an increasing, associative and commutative `T : I² → I`
with `T x y ≤ min x y`. -/
structure IsTSubnorm (T : ℝ → ℝ → ℝ) : Prop where
  mem : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, T x y ∈ 𝕀
  mono : ∀ x₁ ∈ 𝕀, ∀ x₂ ∈ 𝕀, ∀ y₁ ∈ 𝕀, ∀ y₂ ∈ 𝕀, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂
  assoc : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, ∀ z ∈ 𝕀, T x (T y z) = T (T x y) z
  comm : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, T x y = T y x
  le_min : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, T x y ≤ min x y

/-- A t-norm is a t-subnorm with `T x 1 = x` for all `x ∈ I`. -/
structure IsTNorm (T : ℝ → ℝ → ℝ) : Prop where
  toIsTSubnorm : IsTSubnorm T
  one : ∀ x ∈ 𝕀, T x 1 = x

/-- Powers: `tpow T x k` is `x^[k+1]_T`, i.e. `x^[1]_T = x` and `x^[n]_T = T(x, x^[n-1]_T)`. -/
def tpow (T : ℝ → ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => T x (tpow T x k)

/-- Definition 2.3 (1): `T` is Archimedean if for all `x, y ∈ ]0,1[` some power `x^[n]_T < y`. -/
def IsArchimedean (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, ∃ k : ℕ, tpow T x k < y

/-- Definition 2.3 (2): `T` is conditionally cancellative if `T x y = T x z > 0` implies `y = z`. -/
def IsCondCancellative (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, ∀ z ∈ 𝕀, T x y = T x z → 0 < T x z → y = z

/-- Definition 2.5: the associated negation `n_T x = sup {t ∈ I | T x t = 0}`. -/
noncomputable def assocNeg (T : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ 𝕀 ∧ T x t = 0}

/-- Left-continuity of `T` as a function of two variables on `I × I`: at every point `(x, y)` of
`I × I`, `T` is continuous within the box `[0,x] × [0,y]`. -/
def IsLeftContinuous (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ 𝕀, ∀ y ∈ 𝕀,
    ContinuousWithinAt (fun p : ℝ × ℝ => T p.1 p.2) (Icc 0 x ×ˢ Icc 0 y) (x, y)

/-- Left-continuity in the first variable: every section `fun s => T s y` (`y ∈ I`) is
left-continuous at every point of `I`. -/
def IsLeftContinuousFst (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ y ∈ 𝕀, ∀ x ∈ 𝕀, ContinuousWithinAt (fun s => T s y) (Icc 0 x) x

/-! ## Basic facts about t-subnorms -/

section Basic

variable {T : ℝ → ℝ → ℝ}

theorem zero_mem_I : (0:ℝ) ∈ 𝕀 := ⟨le_refl 0, zero_le_one⟩

theorem one_mem_I : (1:ℝ) ∈ 𝕀 := ⟨zero_le_one, le_refl 1⟩

theorem IsTSubnorm.nonneg (hT : IsTSubnorm T) {x y : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀) :
    0 ≤ T x y :=
  (hT.mem x hx y hy).1

theorem IsTSubnorm.le_left (hT : IsTSubnorm T) {x y : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀) :
    T x y ≤ x :=
  (hT.le_min x hx y hy).trans (min_le_left x y)

theorem IsTSubnorm.le_right (hT : IsTSubnorm T) {x y : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀) :
    T x y ≤ y :=
  (hT.le_min x hx y hy).trans (min_le_right x y)

theorem IsTSubnorm.mono_right (hT : IsTSubnorm T) {x y z : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀)
    (hz : z ∈ 𝕀) (h : y ≤ z) : T x y ≤ T x z :=
  hT.mono x hx x hx y hy z hz le_rfl h

theorem IsTSubnorm.mono_left (hT : IsTSubnorm T) {x y z : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀)
    (hz : z ∈ 𝕀) (h : x ≤ y) : T x z ≤ T y z :=
  hT.mono x hx y hy z hz z hz h le_rfl

theorem IsTSubnorm.zero_right (hT : IsTSubnorm T) {x : ℝ} (hx : x ∈ 𝕀) : T x 0 = 0 :=
  le_antisymm (hT.le_right hx zero_mem_I) (hT.nonneg hx zero_mem_I)

theorem IsTSubnorm.zero_left (hT : IsTSubnorm T) {y : ℝ} (hy : y ∈ 𝕀) : T 0 y = 0 :=
  le_antisymm (hT.le_left zero_mem_I hy) (hT.nonneg zero_mem_I hy)

/-! ## The associated negation (Proposition 2.2 (i), (ii); Jayaram's Proposition 2.5) -/

theorem negSet_zero (hT : IsTSubnorm T) {x : ℝ} (hx : x ∈ 𝕀) :
    (0:ℝ) ∈ {t : ℝ | t ∈ 𝕀 ∧ T x t = 0} :=
  ⟨zero_mem_I, hT.zero_right hx⟩

theorem negSet_bdd (x : ℝ) : BddAbove {t : ℝ | t ∈ 𝕀 ∧ T x t = 0} := by
  refine ⟨1, ?_⟩
  intro t ht
  exact ht.1.2

theorem assocNeg_mem (hT : IsTSubnorm T) {x : ℝ} (hx : x ∈ 𝕀) : assocNeg T x ∈ 𝕀 :=
  ⟨le_csSup (negSet_bdd x) (negSet_zero hT hx),
    csSup_le ⟨0, negSet_zero hT hx⟩ (fun _ ht => ht.1.2)⟩

/-- Proposition 2.2 (i): `T x t = 0` implies `t ≤ n_T x`. -/
theorem le_assocNeg_of_eq_zero {x t : ℝ} (ht : t ∈ 𝕀) (h : T x t = 0) : t ≤ assocNeg T x :=
  le_csSup (negSet_bdd x) ⟨ht, h⟩

/-- Proposition 2.2 (ii): `t < n_T x` implies `T x t = 0`. -/
theorem eq_zero_of_lt_assocNeg (hT : IsTSubnorm T) {x t : ℝ} (hx : x ∈ 𝕀) (ht : t ∈ 𝕀)
    (h : t < assocNeg T x) : T x t = 0 := by
  have h' : t < sSup {s : ℝ | s ∈ 𝕀 ∧ T x s = 0} := h
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨0, negSet_zero hT hx⟩ h'
  have h1 : T x t ≤ T x s := hT.mono_right hx ht hs.1 hts.le
  rw [hs.2] at h1
  exact le_antisymm h1 (hT.nonneg hx ht)

/-- Contrapositive of Proposition 2.2 (i): `n_T x < t` implies `0 < T x t`. -/
theorem pos_of_assocNeg_lt (hT : IsTSubnorm T) {x t : ℝ} (hx : x ∈ 𝕀) (ht : t ∈ 𝕀)
    (h : assocNeg T x < t) : 0 < T x t := by
  rcases (hT.nonneg hx ht).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (le_assocNeg_of_eq_zero ht h1.symm) (not_le.mpr h)

theorem assocNeg_anti (hT : IsTSubnorm T) {x y : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀) (hxy : x ≤ y) :
    assocNeg T y ≤ assocNeg T x := by
  show sSup {t : ℝ | t ∈ 𝕀 ∧ T y t = 0} ≤ assocNeg T x
  refine csSup_le ⟨0, negSet_zero hT hy⟩ (fun t ht => le_assocNeg_of_eq_zero ht.1 ?_)
  have h1 : T x t ≤ T y t := hT.mono_left hx hy ht.1 hxy
  rw [ht.2] at h1
  exact le_antisymm h1 (hT.nonneg hx ht.1)

theorem assocNeg_zero (hT : IsTSubnorm T) : assocNeg T 0 = 1 :=
  le_antisymm (assocNeg_mem hT zero_mem_I).2
    (le_assocNeg_of_eq_zero one_mem_I (hT.zero_left one_mem_I))

/-! ## Consequences of involutivity (part of Lemma 2.3) -/

theorem assocNeg_one (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x) :
    assocNeg T 1 = 0 := by
  have h := hN 0 zero_mem_I
  rw [assocNeg_zero hT] at h
  exact h

/-- `n_T` is strictly decreasing. -/
theorem assocNeg_lt (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    {x y : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀) (hxy : x < y) : assocNeg T y < assocNeg T x := by
  refine lt_of_le_of_ne (assocNeg_anti hT hx hy hxy.le) (fun h => ?_)
  have h1 := hN x hx
  have h2 := hN y hy
  rw [← h] at h1
  rw [h1] at h2
  linarith

theorem lt_of_assocNeg_lt (hT : IsTSubnorm T) {x y : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀)
    (h : assocNeg T x < assocNeg T y) : y < x := by
  by_contra hc
  exact absurd h (not_lt.mpr (assocNeg_anti hT hx hy (not_lt.mp hc)))

theorem assocNeg_lt_one (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    {c : ℝ} (hc : c ∈ 𝕀) (hc0 : 0 < c) : assocNeg T c < 1 := by
  rcases (assocNeg_mem hT hc).2.lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 := hN c hc
    rw [h, assocNeg_one hT hN] at h1
    linarith

theorem assocNeg_pos (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    {a : ℝ} (ha : a ∈ 𝕀) (ha1 : a < 1) : 0 < assocNeg T a := by
  rcases (assocNeg_mem hT ha).1.lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 := hN a ha
    rw [← h, assocNeg_zero hT] at h1
    linarith

/-- For a t-subnorm, "`n_T` is strong" is the same as "`n_T` is involutive on `I`". -/
theorem isStrong_assocNeg_iff (hT : IsTSubnorm T) :
    IsStrongNegation (assocNeg T) ↔ ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x := by
  constructor
  · exact fun h => h.invol
  · intro hN
    exact ⟨⟨fun x hx => assocNeg_mem hT hx, fun x hx y hy hxy => assocNeg_anti hT hx hy hxy,
      assocNeg_zero hT, assocNeg_one hT hN⟩, hN⟩

end Basic

/-! ## Theorem 2.1 (Jayaram): a t-subnorm with strong associated negation is a t-norm -/

section Jayaram

variable {T : ℝ → ℝ → ℝ}

/-- **Theorem 2.1** (Theorem 3.1 of Jayaram's published paper, Theorem 3.3 of its post-print),
following Jayaram's proof. -/
theorem theorem_2_1 (hT : IsTSubnorm T) (hN : IsStrongNegation (assocNeg T)) : IsTNorm T := by
  refine ⟨hT, fun x hx => ?_⟩
  have hinv := hN.invol
  by_contra hne
  have hx'I : T x 1 ∈ 𝕀 := hT.mem x hx 1 one_mem_I
  have hlt : T x 1 < x := lt_of_le_of_ne (hT.le_left hx one_mem_I) hne
  obtain ⟨y, hy1, hy2⟩ := exists_between (assocNeg_lt hT hinv hx'I hx hlt)
  have hyI : y ∈ 𝕀 :=
    ⟨le_trans (assocNeg_mem hT hx).1 hy1.le, le_trans hy2.le (assocNeg_mem hT hx'I).2⟩
  have hq : 0 < T x y := pos_of_assocNeg_lt hT hx hyI hy1
  have hz : T (T x 1) y = 0 := eq_zero_of_lt_assocNeg hT hx'I hyI hy2
  have hqI := hT.mem x hx y hyI
  have key : T 1 (T x y) = 0 := by
    rw [hT.comm 1 one_mem_I _ hqI, ← hT.assoc x hx y hyI 1 one_mem_I, hT.comm y hyI 1 one_mem_I,
      hT.assoc x hx 1 one_mem_I y hyI]
    exact hz
  have h1 := le_assocNeg_of_eq_zero hqI key
  rw [assocNeg_one hT hinv] at h1
  linarith

end Jayaram

/-! ## The main argument -/

section Main

variable {T : ℝ → ℝ → ℝ}

theorem tpow_mem (hT : IsTSubnorm T) {x : ℝ} (hx : x ∈ 𝕀) (k : ℕ) : tpow T x k ∈ 𝕀 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    show T x (tpow T x k) ∈ 𝕀
    exact hT.mem x hx _ ih

theorem tpow_absorb (hT : IsTSubnorm T) {a b : ℝ} (ha : a ∈ 𝕀) (hb : b ∈ 𝕀) (h : T a b = a)
    (k : ℕ) : T a (tpow T b k) = a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    show T a (T b (tpow T b k)) = a
    rw [hT.assoc a ha b hb _ (tpow_mem hT hb k), h, ih]

/-- If `T a b = a` with `a > 0`, then `b = 1`. This is the last step of the paper's proof of
Theorem 3.2 (`T(z^[n]_T, x0) = x0` for all `n`, while `z^[n]_T < n_T(x0)` for large `n`). -/
theorem no_absorb (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    (hA : IsArchimedean T) {a b : ℝ} (ha : a ∈ 𝕀) (hb : b ∈ 𝕀) (ha0 : 0 < a) (hb1 : b < 1)
    (h : T a b = a) : False := by
  have hb0 : 0 < b := by
    rcases hb.1.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      rw [← h0, hT.zero_right ha] at h
      linarith
  have ha1 : a < 1 := by
    have h2 := hT.le_right ha hb
    rw [h] at h2
    linarith
  have hna0 : 0 < assocNeg T a := assocNeg_pos hT hN ha ha1
  have hna1 : assocNeg T a < 1 := assocNeg_lt_one hT hN ha ha0
  obtain ⟨k, hk⟩ := hA b ⟨hb0, hb1⟩ (assocNeg T a) ⟨hna0, hna1⟩
  have h0 : T a (tpow T b k) = 0 := eq_zero_of_lt_assocNeg hT ha (tpow_mem hT hb k) hk
  rw [tpow_absorb hT ha hb h k] at h0
  linarith

/-- Equation (1) of the paper, `T x (n_T x) = 0`, for an Archimedean t-subnorm with involutive
`n_T`. This is the paper's proof of Theorem 3.2, slightly shortened: of the paper's Eq. (3) only
`n_T (T x (n_T x)) < 1` is needed, not the bound `x < n_T (T x (n_T x))`. -/
theorem eqn1_of_archimedean (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    (hA : IsArchimedean T) {x : ℝ} (hx : x ∈ 𝕀) : T x (assocNeg T x) = 0 := by
  have hm := assocNeg_mem hT hx
  by_contra hne
  have hc : 0 < T x (assocNeg T x) := lt_of_le_of_ne (hT.nonneg hx hm) (Ne.symm hne)
  have hcI := hT.mem x hx _ hm
  have hx0 : 0 < x := lt_of_lt_of_le hc (hT.le_left hx hm)
  obtain ⟨z, hz1, hz2⟩ := exists_between (assocNeg_lt_one hT hN hcI hc)
  have hzI : z ∈ 𝕀 := ⟨le_trans (assocNeg_mem hT hcI).1 hz1.le, hz2.le⟩
  have hxzI := hT.mem x hx z hzI
  have hxz : T x z = x := by
    refine le_antisymm (hT.le_left hx hzI) ?_
    by_contra hlt
    have hlt' : T x z < assocNeg T (assocNeg T x) := by
      rw [hN x hx]
      exact not_le.mp hlt
    have h0 : T (assocNeg T x) (T x z) = 0 := eq_zero_of_lt_assocNeg hT hm hxzI hlt'
    have h0' : T (T x (assocNeg T x)) z = 0 := by
      rw [← hT.assoc x hx _ hm z hzI, hT.comm _ hm z hzI, hT.assoc x hx z hzI _ hm,
        hT.comm _ hxzI _ hm]
      exact h0
    have h3 := le_assocNeg_of_eq_zero hzI h0'
    linarith
  exact no_absorb hT hN hA hx hzI hx0 hz2 hxz

/-- With equation (1): `T u v = 0 ↔ v ≤ n_T u` (Proposition 2.2 (i) and (iii)). -/
theorem eq_zero_iff_le_assocNeg (hT : IsTSubnorm T) (h1 : ∀ x ∈ 𝕀, T x (assocNeg T x) = 0)
    {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : T u v = 0 ↔ v ≤ assocNeg T u := by
  constructor
  · exact le_assocNeg_of_eq_zero hv
  · intro hle
    have h2 := hT.mono_right hu hv (assocNeg_mem hT hu) hle
    rw [h1 u hu] at h2
    exact le_antisymm h2 (hT.nonneg hu hv)

/-- The case `y < z` of conditional cancellativity. This is NOT the paper's route to Theorem 4.1
(the paper cites Kolesarova's theorem and the representation of nilpotent t-norms): from
`T x y = T x z = w > 0` we find `b < 1` with `T w b = w`, which `no_absorb` forbids. -/
theorem cc_aux (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    (hA : IsArchimedean T) {x y z : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀) (hz : z ∈ 𝕀) (hyz : y < z)
    (h : T x y = T x z) (hpos : 0 < T x z) : False := by
  have h1 : ∀ w ∈ 𝕀, T w (assocNeg T w) = 0 := fun w hw => eqn1_of_archimedean hT hN hA hw
  have hny := assocNeg_mem hT hy
  -- `p = T z (n_T y)` is positive since `n_T z < n_T y`
  have hp : 0 < T z (assocNeg T y) := pos_of_assocNeg_lt hT hz hny (assocNeg_lt hT hN hy hz hyz)
  have hpI := hT.mem z hz _ hny
  -- pick `b` with `n_T p < b < 1`
  obtain ⟨b, hb1, hb2⟩ := exists_between (assocNeg_lt_one hT hN hpI hp)
  have hbI : b ∈ 𝕀 := ⟨le_trans (assocNeg_mem hT hpI).1 hb1.le, hb2.le⟩
  have hpb : 0 < T (T z (assocNeg T y)) b := pos_of_assocNeg_lt hT hpI hbI hb1
  have hzbI := hT.mem z hz b hbI
  have e : T (T z (assocNeg T y)) b = T (T z b) (assocNeg T y) := by
    rw [← hT.assoc z hz _ hny b hbI, hT.comm _ hny b hbI, hT.assoc z hz b hbI _ hny]
  rw [e] at hpb
  -- hence `n_T (T z b) < n_T y`, i.e. `y < T z b`
  have hlt : assocNeg T (T z b) < assocNeg T y := by
    by_contra hc
    have h0 := (eq_zero_iff_le_assocNeg hT h1 hzbI hny).mpr (not_lt.mp hc)
    linarith
  have hyu : y < T z b := lt_of_assocNeg_lt hT hzbI hy hlt
  -- so `T x (T z b) = T x z`, i.e. `T (T x z) b = T x z` with `b < 1`
  have e1 : T x (T z b) = T x z := by
    refine le_antisymm (hT.mono_right hx hzbI hz (hT.le_left hz hbI)) ?_
    rw [← h]
    exact hT.mono_right hx hy hzbI hyu.le
  have e2 : T (T x z) b = T x z := by
    rw [← hT.assoc x hx z hz b hbI]
    exact e1
  exact no_absorb hT hN hA (hT.mem x hx z hz) hbI hpos hb2 e2

theorem condCancellative_of_archimedean (hT : IsTSubnorm T)
    (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x) (hA : IsArchimedean T) :
    IsCondCancellative T := by
  intro x hx y hy z hz h hpos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact cc_aux hT hN hA hx hy hz hlt h hpos
  · refine cc_aux hT hN hA hx hz hy hlt h.symm ?_
    rw [h]
    exact hpos

/-- The core of Proposition 3.1 (⇐), following the paper's argument (with a uniform bound over all
`s < x` in place of its increasing sequence): if `T` satisfies equation (1), then `T (·) y` has no
jump from the left at `x > 0`. -/
theorem leftlim_aux (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    (h1 : ∀ x ∈ 𝕀, T x (assocNeg T x) = 0) {x y ε : ℝ} (hx : x ∈ 𝕀) (hy : y ∈ 𝕀)
    (hx0 : 0 < x) (hε : 0 < ε) : ∃ s ∈ Ico (0:ℝ) x, T x y - ε < T s y := by
  by_contra hcon
  have H : ∀ s ∈ Ico (0:ℝ) x, T s y ≤ T x y - ε :=
    fun s hs => not_lt.mp (fun hlt => hcon ⟨s, hs, hlt⟩)
  have hxyI := hT.mem x hx y hy
  have hge : ε ≤ T x y := by
    have h2 := H 0 ⟨le_refl 0, hx0⟩
    rw [hT.zero_left hy] at h2
    linarith
  -- a level `w` strictly between the left limit and `T x y`, and `z = n_T w`
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = T x y - ε / 2 := ⟨_, rfl⟩
  have hwI : w ∈ 𝕀 := ⟨by linarith, by linarith [hxyI.2]⟩
  have hz := assocNeg_mem hT hwI
  have hnz : assocNeg T (assocNeg T w) = w := hN w hwI
  have haI := hT.mem _ hz y hy
  -- every `s < x` is below `n_T (T z y)`
  have hsle : ∀ s ∈ Ico (0:ℝ) x, s ≤ assocNeg T (T (assocNeg T w) y) := by
    intro s hs
    have hsI : s ∈ 𝕀 := ⟨hs.1, le_trans hs.2.le hx.2⟩
    have hsyI := hT.mem s hsI y hy
    have hlt : T s y < assocNeg T (assocNeg T w) := by
      rw [hnz]
      linarith [H s hs]
    have h0 : T (assocNeg T w) (T s y) = 0 := eq_zero_of_lt_assocNeg hT hz hsyI hlt
    apply le_assocNeg_of_eq_zero hsI
    rw [← hT.assoc _ hz y hy s hsI, hT.comm y hy s hsI]
    exact h0
  have hna := assocNeg_mem hT haI
  have hxle : x ≤ assocNeg T (T (assocNeg T w) y) := by
    by_contra hc
    have hlt : assocNeg T (T (assocNeg T w) y) < x := not_le.mp hc
    have h2 := hsle ((assocNeg T (T (assocNeg T w) y) + x) / 2) ⟨by linarith [hna.1], by linarith⟩
    linarith
  have hzero : T (T (assocNeg T w) y) x = 0 := (eq_zero_iff_le_assocNeg hT h1 haI hx).mpr hxle
  have hpos : 0 < T (assocNeg T w) (T x y) := by
    refine pos_of_assocNeg_lt hT hz hxyI ?_
    rw [hnz]
    linarith
  rw [← hT.assoc _ hz y hy x hx, hT.comm y hy x hx] at hzero
  linarith

/-- Proposition 3.1 (⇐), in the first variable. -/
theorem leftContFst_of_eqn1 (hT : IsTSubnorm T) (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x)
    (h1 : ∀ x ∈ 𝕀, T x (assocNeg T x) = 0) : IsLeftContinuousFst T := by
  intro y hy x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases hx.1.lt_or_eq with hx0 | hx0
  · obtain ⟨s0, hs0, hlt⟩ := leftlim_aux hT hN h1 hx hy hx0 hε
    refine ⟨x - s0, by linarith [hs0.2], ?_⟩
    intro s hs hds
    have hsI : s ∈ 𝕀 := ⟨hs.1, le_trans hs.2 hx.2⟩
    have hs0I : s0 ∈ 𝕀 := ⟨hs0.1, le_trans hs0.2.le hx.2⟩
    rw [Real.dist_eq, abs_sub_lt_iff] at hds
    have hs0s : s0 ≤ s := by linarith [hds.2]
    have e1 : T s0 y ≤ T s y := hT.mono_left hs0I hsI hy hs0s
    have e2 : T s y ≤ T x y := hT.mono_left hsI hx hy hs.2
    show dist (T s y) (T x y) < ε
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  · refine ⟨1, one_pos, ?_⟩
    intro s hs _
    have hsx : s = x := by
      refine le_antisymm hs.2 ?_
      rw [← hx0]
      exact hs.1
    show dist (T s y) (T x y) < ε
    rw [hsx, dist_self]
    exact hε

/-- Left-continuity in the first variable gives left-continuity in both variables. -/
theorem leftCont_of_fst (hT : IsTSubnorm T) (h : IsLeftContinuousFst T) : IsLeftContinuous T := by
  intro x hx y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousWithinAt_iff.mp (h y hy x hx) (ε / 2) (by linarith)
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = max 0 (x - δ₁ / 2) := ⟨_, rfl⟩
  have hs0a : 0 ≤ s0 := by
    rw [hs0]
    exact le_max_left _ _
  have hs0b : x - δ₁ / 2 ≤ s0 := by
    rw [hs0]
    exact le_max_right _ _
  have hs0c : s0 ≤ x := by
    rw [hs0]
    exact max_le hx.1 (by linarith)
  have hs0I : s0 ∈ 𝕀 := ⟨hs0a, le_trans hs0c hx.2⟩
  have hs0mem : s0 ∈ Icc (0:ℝ) x := ⟨hs0a, hs0c⟩
  have hs0d : dist s0 x < δ₁ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have e1 : dist (T s0 y) (T x y) < ε / 2 := H₁ hs0mem hs0d
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousWithinAt_iff.mp (h s0 hs0I y hy) (ε / 2) (by linarith)
  refine ⟨min (δ₁ / 2) δ₂, lt_min (by linarith) hδ₂, ?_⟩
  intro p hp hpd
  obtain ⟨s, t⟩ := p
  have hs : s ∈ Icc (0:ℝ) x := hp.1
  have ht : t ∈ Icc (0:ℝ) y := hp.2
  have hsI : s ∈ 𝕀 := ⟨hs.1, le_trans hs.2 hx.2⟩
  have htI : t ∈ 𝕀 := ⟨ht.1, le_trans ht.2 hy.2⟩
  have hpd' : max (dist s x) (dist t y) < min (δ₁ / 2) δ₂ := by
    rw [Prod.dist_eq] at hpd
    exact hpd
  have hsx : dist s x < δ₁ / 2 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hpd' (min_le_left _ _))
  have hty : dist t y < δ₂ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hpd' (min_le_right _ _))
  have e2 : dist (T t s0) (T y s0) < ε / 2 := H₂ ht hty
  rw [Real.dist_eq, abs_sub_lt_iff] at e1 e2 hsx
  have hs0s : s0 ≤ s := by
    rw [hs0]
    exact max_le hs.1 (by linarith [hsx.2])
  have m1 : T s0 t ≤ T s t := hT.mono_left hs0I hsI htI hs0s
  have m2 : T s t ≤ T x y := hT.mono s hsI x hx t htI y hy hs.2 ht.2
  have c1 : T t s0 = T s0 t := hT.comm t htI s0 hs0I
  have c2 : T y s0 = T s0 y := hT.comm y hy s0 hs0I
  show dist (T s t) (T x y) < ε
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- Left-continuity in both variables gives left-continuity in the first variable. -/
theorem fst_of_leftCont (h : IsLeftContinuous T) : IsLeftContinuousFst T := by
  intro y hy x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.mp (h x hx y hy) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hds
  have hmem : (s, y) ∈ Icc (0:ℝ) x ×ˢ Icc (0:ℝ) y := ⟨hs, ⟨hy.1, le_refl y⟩⟩
  have hd : dist (s, y) (x, y) < δ := by
    rw [Prod.dist_eq]
    show max (dist s x) (dist y y) < δ
    rw [dist_self]
    exact max_lt hds hδ
  exact H hmem hd

/-- Proposition 2.2 (iii) / Proposition 3.1 (⇒): left-continuity (already in the first variable)
gives equation (1). -/
theorem eqn1_of_leftContFst (hT : IsTSubnorm T) (h : IsLeftContinuousFst T) {x : ℝ}
    (hx : x ∈ 𝕀) : T x (assocNeg T x) = 0 := by
  have hm := assocNeg_mem hT hx
  by_contra hne
  have hpos : 0 < T x (assocNeg T x) := lt_of_le_of_ne (hT.nonneg hx hm) (Ne.symm hne)
  rcases hm.1.lt_or_eq with hm0 | hm0
  · obtain ⟨δ, hδ, H⟩ :=
      Metric.continuousWithinAt_iff.mp (h x hx (assocNeg T x) hm) (T x (assocNeg T x)) hpos
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max 0 (assocNeg T x - δ / 2) := ⟨_, rfl⟩
    have hsa : 0 ≤ s := by
      rw [hs]
      exact le_max_left _ _
    have hsb : assocNeg T x - δ / 2 ≤ s := by
      rw [hs]
      exact le_max_right _ _
    have hslt : s < assocNeg T x := by
      rw [hs]
      exact max_lt hm0 (by linarith)
    have hsI : s ∈ 𝕀 := ⟨hsa, le_trans hslt.le hm.2⟩
    have hsmem : s ∈ Icc (0:ℝ) (assocNeg T x) := ⟨hsa, hslt.le⟩
    have hsd : dist s (assocNeg T x) < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have e : dist (T s x) (T (assocNeg T x) x) < T x (assocNeg T x) := H hsmem hsd
    have hz : T x s = 0 := eq_zero_of_lt_assocNeg hT hx hsI hslt
    rw [hT.comm s hsI x hx, hz, hT.comm _ hm x hx, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos hpos] at e
    exact lt_irrefl _ e
  · rw [← hm0, hT.zero_right hx] at hpos
    exact lt_irrefl _ hpos

end Main

/-! ## The answers -/

section Answers

variable {T : ℝ → ℝ → ℝ}

/-- **Jayaram's Problem 1, answered YES** ("is an Archimedean t-subnorm M whose n_M is involutive
necessarily left-continuous?"). -/
theorem problem1_answer (hT : IsTSubnorm T) (hA : IsArchimedean T)
    (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x) : IsLeftContinuous T :=
  leftCont_of_fst hT (leftContFst_of_eqn1 hT hN (fun _ hx => eqn1_of_archimedean hT hN hA hx))

/-- **Jayaram's Problem 2, answered YES** ("is an Archimedean t-subnorm M whose n_M is involutive
necessarily conditionally cancellative?"). -/
theorem problem2_answer (hT : IsTSubnorm T) (hA : IsArchimedean T)
    (hN : ∀ x ∈ 𝕀, assocNeg T (assocNeg T x) = x) : IsCondCancellative T :=
  condCancellative_of_archimedean hT hN hA

/-- **Proposition 3.1.** Let `T` be a t-norm whose associated `n_T` is strong. Then `T` is
left-continuous iff `T x (n_T x) = 0` for all `x ∈ I`. -/
theorem proposition_3_1 (hT : IsTNorm T) (hN : IsStrongNegation (assocNeg T)) :
    IsLeftContinuous T ↔ ∀ x ∈ 𝕀, T x (assocNeg T x) = 0 := by
  constructor
  · intro h x hx
    exact eqn1_of_leftContFst hT.toIsTSubnorm (fst_of_leftCont h) hx
  · intro h
    exact leftCont_of_fst hT.toIsTSubnorm (leftContFst_of_eqn1 hT.toIsTSubnorm hN.invol h)

/-- **Theorem 3.2.** Let `T` be any t-norm whose associated `n_T` is strong. If `T` is Archimedean
then it is left-continuous. -/
theorem theorem_3_2 (hT : IsTNorm T) (hN : IsStrongNegation (assocNeg T))
    (hA : IsArchimedean T) : IsLeftContinuous T :=
  problem1_answer hT.toIsTSubnorm hA hN.invol

/-- **Theorem 4.1.** Let `T` be any t-norm whose associated `n_T` is strong. If `T` is Archimedean
then it is conditionally cancellative. -/
theorem theorem_4_1 (hT : IsTNorm T) (hN : IsStrongNegation (assocNeg T))
    (hA : IsArchimedean T) : IsCondCancellative T :=
  problem2_answer hT.toIsTSubnorm hA hN.invol

/-- Both answers together for t-subnorms with a strong associated negation, plus Theorem 2.1:
such a t-subnorm is a left-continuous, conditionally cancellative t-norm. -/
theorem archimedean_strong_tsubnorm (hT : IsTSubnorm T) (hA : IsArchimedean T)
    (hN : IsStrongNegation (assocNeg T)) :
    IsTNorm T ∧ IsLeftContinuous T ∧ IsCondCancellative T :=
  ⟨theorem_2_1 hT hN, problem1_answer hT hA hN.invol, problem2_answer hT hA hN.invol⟩

end Answers

/-! ## The hypotheses can be met: the Lukasiewicz t-norm -/

section Lukasiewicz

/-- The Lukasiewicz t-norm `T_L x y = max (x + y - 1) 0`. -/
noncomputable def lukasiewicz (x y : ℝ) : ℝ := max (x + y - 1) 0

theorem luk_aux {x y z : ℝ} (hx : x ≤ 1) :
    max (x + max (y + z - 1) 0 - 1) 0 = max (x + y + z - 2) 0 := by
  rcases le_total (y + z - 1) 0 with h | h
  · rw [max_eq_right h, max_eq_right (show x + 0 - 1 ≤ 0 by linarith),
      max_eq_right (show x + y + z - 2 ≤ 0 by linarith)]
  · rw [max_eq_left h]
    congr 1
    ring

theorem lukasiewicz_isTNorm : IsTNorm lukasiewicz := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy
    show max (x + y - 1) 0 ∈ 𝕀
    exact ⟨le_max_right _ _, max_le (by linarith [hx.2, hy.2]) zero_le_one⟩
  · intro x₁ _ x₂ _ y₁ _ y₂ _ hx hy
    show max (x₁ + y₁ - 1) 0 ≤ max (x₂ + y₂ - 1) 0
    exact max_le_max (by linarith) le_rfl
  · intro x hx y _ z hz
    show max (x + max (y + z - 1) 0 - 1) 0 = max (max (x + y - 1) 0 + z - 1) 0
    rw [luk_aux hx.2, show max (x + y - 1) 0 + z - 1 = z + max (x + y - 1) 0 - 1 by ring,
      luk_aux hz.2]
    congr 1
    ring
  · intro x _ y _
    show max (x + y - 1) 0 = max (y + x - 1) 0
    rw [add_comm x y]
  · intro x hx y hy
    show max (x + y - 1) 0 ≤ min x y
    exact le_min (max_le (by linarith [hy.2]) hx.1) (max_le (by linarith [hx.2]) hy.1)
  · intro x hx
    show max (x + 1 - 1) 0 = x
    rw [show x + 1 - 1 = x by ring]
    exact max_eq_left hx.1

theorem lukasiewicz_assocNeg {x : ℝ} (hx : x ∈ 𝕀) : assocNeg lukasiewicz x = 1 - x := by
  show sSup {t : ℝ | t ∈ 𝕀 ∧ lukasiewicz x t = 0} = 1 - x
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩, ?_⟩
  · show max (x + (1 - x) - 1) 0 = 0
    rw [show x + (1 - x) - 1 = 0 by ring, max_self]
  · intro t ht
    have h : max (x + t - 1) 0 = 0 := ht.2
    have h2 := le_max_left (x + t - 1) 0
    linarith

theorem lukasiewicz_strong : IsStrongNegation (assocNeg lukasiewicz) := by
  refine (isStrong_assocNeg_iff lukasiewicz_isTNorm.toIsTSubnorm).2 ?_
  intro x hx
  have h1 : 1 - x ∈ 𝕀 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [lukasiewicz_assocNeg hx, lukasiewicz_assocNeg h1]
  ring

theorem lukasiewicz_tpow_le {x : ℝ} (hx : x ∈ 𝕀) (k : ℕ) :
    tpow lukasiewicz x k ≤ max (x - (k:ℝ) * (1 - x)) 0 := by
  induction k with
  | zero =>
    show x ≤ max (x - ((0:ℕ):ℝ) * (1 - x)) 0
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact le_max_left x 0
  | succ k ih =>
    show max (x + tpow lukasiewicz x k - 1) 0 ≤ max (x - ((k + 1 : ℕ):ℝ) * (1 - x)) 0
    push_cast
    refine max_le ?_ (le_max_right _ _)
    have e : x - ((k:ℝ) + 1) * (1 - x) = x + (x - (k:ℝ) * (1 - x)) - 1 := by ring
    have hM := le_max_left (x - ((k:ℝ) + 1) * (1 - x)) 0
    have hM0 := le_max_right (x - ((k:ℝ) + 1) * (1 - x)) 0
    rcases le_total (x - (k:ℝ) * (1 - x)) 0 with h | h
    · rw [max_eq_right h] at ih
      linarith [hx.2]
    · rw [max_eq_left h] at ih
      linarith

theorem lukasiewicz_archimedean : IsArchimedean lukasiewicz := by
  intro x hx y hy
  have hxI : x ∈ 𝕀 := ⟨hx.1.le, hx.2.le⟩
  obtain ⟨k, hk⟩ := Archimedean.arch (1:ℝ) (show (0:ℝ) < 1 - x by linarith [hx.2])
  rw [nsmul_eq_mul] at hk
  exact ⟨k, lt_of_le_of_lt (lukasiewicz_tpow_le hxI k) (max_lt (by linarith [hx.2, hy.1]) hy.1)⟩

/-- The hypotheses of `theorem_3_2` and `theorem_4_1` are satisfiable. -/
theorem hypotheses_satisfiable :
    ∃ T : ℝ → ℝ → ℝ, IsTNorm T ∧ IsArchimedean T ∧ IsStrongNegation (assocNeg T) :=
  ⟨lukasiewicz, lukasiewicz_isTNorm, lukasiewicz_archimedean, lukasiewicz_strong⟩

end Lukasiewicz

end FORM20738
