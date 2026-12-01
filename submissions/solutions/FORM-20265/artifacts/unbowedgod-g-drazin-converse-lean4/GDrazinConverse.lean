import Mathlib

/-!
# The converse question for the G-Drazin partial order

Wang and Liu (Linear Algebra Appl. 488 (2016) 235-248) proved that `A ≤GD B` implies
`B{GD} ⊆ A{GD}` and asked whether the converse holds. Ferreyra, Lattanzi, Levis and Thome (Electron.
J. Linear Algebra 36 (2020) 55-66) answered this for complex matrices: the converse is false in
general, and it holds exactly when `A` lies below `B` in the space pre-order.

This file checks the answer and shows how it depends on the size and on the ring.

* `GDrazin.le_iff` : in every ring, `a ≤GD b` iff `b{GD} ⊆ a{GD}` and `a ∈ bR ∩ Rb`.
* `GDrazin.one_sided` : in a prime ring, `b{GD} ⊆ a{GD}` alone already gives `a ∈ bR` or `a ∈ Rb`.
* `GDrazin.converse_false` : over every field and for every size `n ≥ 3` the converse fails, with the
  index defined by ranks as in the papers.
* `GDrazin.converse_true_of_isUnit`, `GDrazin.converse_one` : it holds for invertible `B`, hence for
  every nonzero `1 × 1` matrix `B`.
-/

namespace GDrazin

section ring

variable {R : Type*} [Ring R]

/-- `x` is a G-Drazin inverse of `a`, where `a` has index `k`. -/
structure IsGD (a : R) (k : ℕ) (x : R) : Prop where
  inner : a * x * a = a
  left : x * a ^ (k + 1) = a ^ k
  right : a ^ (k + 1) * x = a ^ k

/-- The G-Drazin order (Wang and Liu, Definition 3.1). -/
def Le (a : R) (k : ℕ) (b : R) : Prop :=
  ∃ x y, IsGD a k x ∧ IsGD a k y ∧ x * a = x * b ∧ a * y = b * y

lemma IsGD.pow_mul_pow {a x : R} {k : ℕ} (h : IsGD a k x) (l : ℕ) :
    a ^ (k + l) * x ^ l = a ^ k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : k + (l + 1) = l + (k + 1) := by omega
    rw [e, pow_add, pow_succ' x, mul_assoc, ← mul_assoc (a ^ (k + 1)), h.right, ← mul_assoc,
      ← pow_add, add_comm l k, ih]

lemma IsGD.pow_mul_pow' {a x : R} {k : ℕ} (h : IsGD a k x) (l : ℕ) :
    x ^ l * a ^ (k + l) = a ^ k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : a ^ (k + (l + 1)) = a ^ (k + 1) * a ^ l := by
      rw [← pow_add]; congr 1; omega
    rw [e, pow_succ, mul_assoc, ← mul_assoc x, h.left, ← pow_add, ih]

/-- Wang and Liu, Theorem 3.2, in an arbitrary ring. -/
theorem Le.subset {a b : R} {k l : ℕ} (h : Le a k b) {z : R} (hz : IsGD b l z) : IsGD a k z := by
  obtain ⟨x, y, hx, hy, hxb, hyb⟩ := h
  have hL : ∀ j, b ^ j * a ^ k = a ^ (k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e1 : b * a ^ k = a ^ (k + 1) := by
        have : b * (y * a ^ (k + 1)) = a * (y * a ^ (k + 1)) := by
          rw [← mul_assoc, ← hyb, mul_assoc]
        rw [hy.left] at this
        rw [this, pow_succ']
      rw [pow_succ, mul_assoc, e1, pow_succ, ← mul_assoc, ih, ← pow_succ, add_assoc]
  have hRt : ∀ j, a ^ k * b ^ j = a ^ (k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e1 : a ^ k * b = a ^ (k + 1) := by
        have : a ^ (k + 1) * x * b = a ^ (k + 1) * x * a := by
          rw [mul_assoc, ← hxb, mul_assoc]
        rw [hx.right] at this
        rw [this, pow_succ]
      rw [pow_succ', ← mul_assoc, e1, pow_succ', mul_assoc, ih, ← pow_succ']
      congr 1
  refine ⟨?_, ?_, ?_⟩
  · have e1 : a = a * x * b := by rw [mul_assoc, ← hxb, ← mul_assoc, hx.inner]
    have e2 : a = b * (y * a) := by rw [← mul_assoc, ← hyb, hy.inner]
    calc a * z * a = (a * x * b) * z * (b * (y * a)) := by rw [← e1, ← e2]
      _ = a * x * (b * z * b) * (y * a) := by noncomm_ring
      _ = a * x * b * (y * a) := by rw [hz.inner]
      _ = a * (y * a) := by rw [← e1]
      _ = a := by rw [← mul_assoc, hy.inner]
  · have e : a ^ (k + 1) = b ^ (l + 1) * (a ^ k * y ^ l) := by
      rw [← mul_assoc, hL]
      have : k + (l + 1) = 1 + (k + l) := by omega
      rw [this, pow_add a 1, mul_assoc, hy.pow_mul_pow l, pow_one, pow_succ']
    rw [e, ← mul_assoc, hz.left, ← mul_assoc, hL, hy.pow_mul_pow]
  · have e : a ^ (k + 1) = (x ^ l * a ^ k) * b ^ (l + 1) := by
      rw [mul_assoc, hRt]
      have : k + (l + 1) = (k + l) + 1 := by omega
      rw [this, pow_succ a (k + l), ← mul_assoc, hx.pow_mul_pow' l, pow_succ]
    rw [e, mul_assoc, hz.right, mul_assoc, hRt, hx.pow_mul_pow']

/-- Ferreyra, Lattanzi, Levis and Thome, Theorem 2.4, in an arbitrary ring: the missing condition is
exactly the space pre-order `a ∈ bR ∩ Rb`. -/
theorem le_iff {a b : R} {k l : ℕ} (ha : ∃ x, IsGD a k x) (hb : ∃ z, IsGD b l z) :
    Le a k b ↔ (∀ z, IsGD b l z → IsGD a k z) ∧ (∃ u, a = b * u) ∧ ∃ w, a = w * b := by
  constructor
  · intro h
    refine ⟨fun z hz => h.subset hz, ?_, ?_⟩
    · obtain ⟨x, y, hx, hy, hxb, hyb⟩ := h
      exact ⟨y * a, by rw [← mul_assoc, ← hyb, hy.inner]⟩
    · obtain ⟨x, y, hx, hy, hxb, hyb⟩ := h
      exact ⟨a * x, by rw [mul_assoc, ← hxb, ← mul_assoc, hx.inner]⟩
  · rintro ⟨hsub, ⟨u, hu⟩, ⟨w, hw⟩⟩
    obtain ⟨x, hx⟩ := ha
    obtain ⟨z, hz⟩ := hb
    have hza := hsub z hz
    have hbz1 : a * z * b = a := by
      conv_lhs => rw [hw]
      rw [show w * b * z * b = w * (b * z * b) by noncomm_ring, hz.inner, ← hw]
    have hbz2 : b * z * a = a := by
      conv_lhs => rw [hu]
      rw [← mul_assoc, hz.inner, ← hu]
    refine ⟨x * a * z, z * a * x, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [show a * (x * a * z) * a = a * x * (a * z * a) by noncomm_ring, hza.inner, hx.inner]
    · rw [show x * a * z * a ^ (k + 1) = x * a * (z * a ^ (k + 1)) by noncomm_ring, hza.left,
        mul_assoc, ← pow_succ', hx.left]
    · rw [show a ^ (k + 1) * (x * a * z) = a ^ (k + 1) * x * a * z by noncomm_ring, hx.right,
        ← pow_succ, hza.right]
    · rw [show a * (z * a * x) * a = a * z * a * (x * a) by noncomm_ring, hza.inner, ← mul_assoc,
        hx.inner]
    · rw [show z * a * x * a ^ (k + 1) = z * a * (x * a ^ (k + 1)) by noncomm_ring, hx.left,
        mul_assoc, ← pow_succ', hza.left]
    · rw [show a ^ (k + 1) * (z * a * x) = a ^ (k + 1) * z * a * x by noncomm_ring, hza.right,
        ← pow_succ, hx.right]
    · rw [show x * a * z * a = x * (a * z * a) by noncomm_ring, hza.inner,
        show x * a * z * b = x * (a * z * b) by noncomm_ring, hbz1]
    · rw [show a * (z * a * x) = a * z * a * x by noncomm_ring, hza.inner,
        show b * (z * a * x) = b * z * a * x by noncomm_ring, hbz2]

/-- In a prime ring the inclusion of the sets of G-Drazin inverses alone already gives one half of
the space pre-order (for complex matrices: Ferreyra et al., Theorem 2.2 (i)). -/
theorem one_sided (prime : ∀ p q : R, (∀ t, p * t * q = 0) → p = 0 ∨ q = 0) {a b : R} {k l : ℕ}
    (hb : ∃ z, IsGD b l z) (hsub : ∀ z, IsGD b l z → IsGD a k z) :
    (∃ u, a = b * u) ∨ ∃ w, a = w * b := by
  obtain ⟨z, hz⟩ := hb
  -- perturb `z` by `(1 - z b) t (1 - p)` with `p = b^l z^l`, the projection onto the core of `b`
  have hl : b ^ l * z = z * b ^ l := by
    have h1 : z * b ^ (l + 1) * z = z * b ^ l := by rw [mul_assoc, hz.right]
    rw [hz.left] at h1
    exact h1
  have hcomm : ∀ j, b ^ l * z ^ j = z ^ j * b ^ l := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hl, ← mul_assoc]
  set p := b ^ l * z ^ l with hp
  have hbp : b * (1 - z * b) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hz.inner, sub_self]
  have hblp : b ^ (l + 1) * (1 - z * b) = 0 := by rw [pow_succ, mul_assoc, hbp, mul_zero]
  have hpb : (1 - p) * b ^ (l + 1) = 0 := by
    have e : p * b ^ (l + 1) = b ^ (l + 1) := by
      have h1 : z ^ l * b ^ (l + l) = b ^ l := hz.pow_mul_pow' l
      rw [hp, hcomm l, mul_assoc, ← pow_add, show l + (l + 1) = (l + l) + 1 by omega, pow_succ,
        ← mul_assoc, h1, pow_succ]
    rw [sub_mul, one_mul, e, sub_self]
  have hmem : ∀ t, IsGD b l (z + (1 - z * b) * t * (1 - p)) := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_add, add_mul, hz.inner, show b * ((1 - z * b) * t * (1 - p)) * b
        = b * (1 - z * b) * t * (1 - p) * b by noncomm_ring, hbp]
      simp
    · rw [add_mul, hz.left, mul_assoc, hpb, mul_zero, add_zero]
    · rw [mul_add, hz.right, show b ^ (l + 1) * ((1 - z * b) * t * (1 - p))
        = b ^ (l + 1) * (1 - z * b) * t * (1 - p) by noncomm_ring, hblp]
      simp
  have hza := (hsub z hz).inner
  rcases prime (a * (1 - z * b)) ((1 - p) * a) (fun t => by
    have h1 := (hsub _ (hmem t)).inner
    rw [mul_add, add_mul, hza] at h1
    have h2 : a * ((1 - z * b) * t * (1 - p)) * a = 0 := by
      have := congrArg (fun s => s - a) h1
      simpa using this
    rw [← h2]; noncomm_ring) with h0 | h0
  · right
    refine ⟨a * z, ?_⟩
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    rw [mul_assoc]; exact h0
  · left
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · refine ⟨z * a, ?_⟩
      have h1 : b * z = 1 := by simpa using hz.right
      rw [← mul_assoc, h1, one_mul]
    · refine ⟨b ^ (l - 1) * z ^ l * a, ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hl0]
      exact h0

end ring

section matrices

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The index of a square matrix: the least `k` with `rank A ^ k = rank A ^ (k + 1)`. -/
noncomputable def ind (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sInf {k | (A ^ k).rank = (A ^ (k + 1)).rank}

/-- `X ∈ A{GD}`. -/
def MemGD (A X : Matrix (Fin n) (Fin n) K) : Prop := IsGD A (ind A) X

/-- `A ≤GD B`. -/
def LeGD (A B : Matrix (Fin n) (Fin n) K) : Prop := Le A (ind A) B

/-- `B{GD} ⊆ A{GD}`. -/
def SubGD (A B : Matrix (Fin n) (Fin n) K) : Prop := ∀ X, MemGD B X → MemGD A X

theorem LeGD.subGD {A B : Matrix (Fin n) (Fin n) K} (h : LeGD A B) : SubGD A B :=
  fun _ hX => Le.subset h hX

/-- `A = e₀ (e₁ + e₂)ᵀ`. -/
def Aex (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) : Matrix (Fin n) (Fin n) K :=
  vecMulVec (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1 + Pi.single ⟨2, by omega⟩ 1)

/-- `B = e₀ e₁ᵀ + e₁ e₀ᵀ`. -/
def Bex (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) : Matrix (Fin n) (Fin n) K :=
  vecMulVec (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1) +
    vecMulVec (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1)

variable (hn : 3 ≤ n)

lemma Aex_sq : Aex K n hn * Aex K n hn = 0 := by
  unfold Aex
  rw [vecMulVec_mul_vecMulVec]
  have : (Pi.single (⟨1, by omega⟩ : Fin n) (1 : K) + Pi.single ⟨2, by omega⟩ 1) ⬝ᵥ
      Pi.single (⟨0, by omega⟩ : Fin n) (1 : K) = 0 := by
    rw [dotProduct_single]
    simp [Pi.single_apply]
  rw [this]; simp

lemma Aex_ne : Aex K n hn ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by omega⟩) ⟨2, by omega⟩
  simp [Aex, vecMulVec_apply, Pi.single_apply] at this

lemma rank_pos {M : Matrix (Fin n) (Fin n) K} (hM : M ≠ 0) : 0 < M.rank := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  apply hM
  ext i j
  have := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa using this

/-- The index of `A` is two. -/
lemma ind_Aex : ind (Aex K n hn) = 2 := by
  have hpos : 0 < (Aex K n hn).rank := rank_pos (Aex_ne hn)
  have hle : (Aex K n hn).rank ≤ 1 := rank_vecMulVec_le _ _
  have h2 : (Aex K n hn) ^ 2 = 0 := by rw [pow_two, Aex_sq]
  have h3 : (Aex K n hn) ^ 3 = 0 := by rw [pow_succ, h2, zero_mul]
  unfold ind
  apply le_antisymm
  · apply Nat.sInf_le
    show ((Aex K n hn) ^ 2).rank = ((Aex K n hn) ^ 3).rank
    rw [h2, h3]
  · apply le_csInf ⟨2, by show ((Aex K n hn) ^ 2).rank = ((Aex K n hn) ^ 3).rank; rw [h2, h3]⟩
    intro k hk
    have hk' : ((Aex K n hn) ^ k).rank = ((Aex K n hn) ^ (k + 1)).rank := hk
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [pow_zero, zero_add, pow_one, rank_one, Fintype.card_fin] at hk'
      omega
    · rw [pow_one, show 1 + 1 = 2 from rfl, h2, rank_zero] at hk'
      omega

/-- `B² = e₀ e₀ᵀ + e₁ e₁ᵀ`. -/
lemma Bex_sq : Bex K n hn * Bex K n hn =
    vecMulVec (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1) +
    vecMulVec (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1) := by
  unfold Bex
  rw [add_mul, mul_add, mul_add]
  simp only [vecMulVec_mul_vecMulVec, dotProduct_single, Pi.single_apply]
  simp

lemma Bex_cube : Bex K n hn * Bex K n hn * Bex K n hn = Bex K n hn := by
  rw [Bex_sq]
  unfold Bex
  rw [add_mul, mul_add, mul_add]
  simp only [vecMulVec_mul_vecMulVec, dotProduct_single, Pi.single_apply]
  simp

/-- The index of `B` is one. -/
lemma ind_Bex : ind (Bex K n hn) = 1 := by
  have h1 : (Bex K n hn).rank = (Bex K n hn ^ 2).rank := by
    apply le_antisymm
    · conv_lhs => rw [← Bex_cube hn, ← pow_two]
      exact rank_mul_le_left _ _
    · rw [pow_two]; exact rank_mul_le_left _ _
  have hlt : (Bex K n hn).rank < n := by
    have hm : Bex K n hn * vecMulVec (Pi.single ⟨2, by omega⟩ 1) (Pi.single ⟨2, by omega⟩ 1)
        = 0 := by
      unfold Bex
      rw [add_mul]
      simp only [vecMulVec_mul_vecMulVec, dotProduct_single, Pi.single_apply]
      simp
    have hr := rank_add_rank_le_card_of_mul_eq_zero hm
    have hp : 0 < (vecMulVec (Pi.single (⟨2, by omega⟩ : Fin n) (1 : K))
        (Pi.single (⟨2, by omega⟩ : Fin n) (1 : K))).rank := by
      apply rank_pos
      intro h
      have := congrFun (congrFun h ⟨2, by omega⟩) ⟨2, by omega⟩
      simp [vecMulVec_apply] at this
    rw [Fintype.card_fin] at hr
    omega
  unfold ind
  apply le_antisymm
  · apply Nat.sInf_le
    show (Bex K n hn ^ 1).rank = (Bex K n hn ^ 2).rank
    rw [pow_one, h1]
  · apply le_csInf ⟨1, by show (Bex K n hn ^ 1).rank = (Bex K n hn ^ 2).rank; rw [pow_one, h1]⟩
    intro k hk
    have hk' : (Bex K n hn ^ k).rank = (Bex K n hn ^ (k + 1)).rank := hk
    by_contra hlt'
    have : k = 0 := by omega
    subst this
    rw [pow_zero, zero_add, pow_one, rank_one, Fintype.card_fin] at hk'
    omega

/-- The inclusion `B{GD} ⊆ A{GD}` holds. -/
lemma subGD_ex : SubGD (Aex K n hn) (Bex K n hn) := by
  intro X hX
  have hA2 : Aex K n hn ^ 2 = 0 := by rw [pow_two, Aex_sq]
  have hA3 : Aex K n hn ^ (2 + 1) = 0 := by rw [pow_succ, hA2, zero_mul]
  -- the first column of `X` is the first column of `B`
  have hcol : X.mulVec (Pi.single ⟨0, by omega⟩ 1) = Pi.single ⟨1, by omega⟩ 1 := by
    have h := hX.left
    rw [ind_Bex, show 1 + 1 = 2 from rfl, pow_one, pow_two, Bex_sq] at h
    have h' := congrArg (fun M => M.mulVec (Pi.single (⟨0, by omega⟩ : Fin n) (1 : K))) h
    simp only [← mulVec_mulVec] at h'
    have e1 : (vecMulVec (Pi.single (⟨0, by omega⟩ : Fin n) (1 : K))
        (Pi.single (⟨0, by omega⟩ : Fin n) 1) + vecMulVec (Pi.single (⟨1, by omega⟩ : Fin n) 1)
        (Pi.single (⟨1, by omega⟩ : Fin n) 1)).mulVec (Pi.single (⟨0, by omega⟩ : Fin n) 1)
        = Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
      ext i
      simp [vecMulVec_apply, Pi.single_apply]
    have e2 : (Bex K n hn).mulVec (Pi.single (⟨0, by omega⟩ : Fin n) (1 : K))
        = Pi.single (⟨1, by omega⟩ : Fin n) 1 := by
      ext i
      simp [Bex, vecMulVec_apply, Pi.single_apply]
    rw [e1, e2] at h'
    exact h'
  unfold MemGD
  rw [ind_Aex]
  refine ⟨?_, by rw [hA2, hA3, mul_zero], by rw [hA2, hA3, zero_mul]⟩
  unfold Aex
  rw [mul_assoc, mul_vecMulVec, hcol, vecMulVec_mul_vecMulVec]
  have : (Pi.single (⟨1, by omega⟩ : Fin n) (1 : K) + Pi.single ⟨2, by omega⟩ 1) ⬝ᵥ
      Pi.single (⟨1, by omega⟩ : Fin n) (1 : K) = 1 := by
    rw [dotProduct_single]
    simp [Pi.single_apply]
  rw [this]; simp

/-- `A ≤GD B` fails. -/
lemma not_leGD_ex : ¬ LeGD (Aex K n hn) (Bex K n hn) := by
  rintro ⟨X, -, hX, -, hXB, -⟩
  have h : Aex K n hn = Aex K n hn * X * Bex K n hn := by
    rw [mul_assoc, ← hXB, ← mul_assoc, hX.inner]
  have h' := congrArg (fun M => M.mulVec (Pi.single (⟨2, by omega⟩ : Fin n) (1 : K))) h
  simp only [← mulVec_mulVec] at h'
  have e1 : (Bex K n hn).mulVec (Pi.single (⟨2, by omega⟩ : Fin n) (1 : K)) = 0 := by
    ext i
    simp [Bex, vecMulVec_apply, Pi.single_apply]
  rw [e1, mulVec_zero, mulVec_zero] at h'
  have := congrFun h' ⟨0, by omega⟩
  simp [Aex, vecMulVec_apply, Pi.single_apply] at this

/-- The set `B{GD}` is not empty, so the inclusion is not vacuous. -/
lemma nonempty_ex : MemGD (Bex K n hn) (Bex K n hn) := by
  unfold MemGD
  rw [ind_Bex]
  refine ⟨Bex_cube hn, ?_, ?_⟩
  · rw [show 1 + 1 = 2 from rfl, pow_two, pow_one, ← mul_assoc, Bex_cube]
  · rw [show 1 + 1 = 2 from rfl, pow_two, pow_one, Bex_cube]

/-- **Answer to the question of Wang and Liu.** Over every field and in every size `n ≥ 3`, the
inclusion `B{GD} ⊆ A{GD}`, with `B{GD}` nonempty, does not imply `A ≤GD B`. -/
theorem converse_false (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) K, (∃ X, MemGD B X) ∧ SubGD A B ∧ ¬ LeGD A B :=
  ⟨Aex K n hn, Bex K n hn, ⟨_, nonempty_ex hn⟩, subGD_ex hn, not_leGD_ex hn⟩

/-- For matrices, the missing condition is the space pre-order. -/
theorem leGD_iff {A B : Matrix (Fin n) (Fin n) K} (hA : ∃ X, MemGD A X) (hB : ∃ X, MemGD B X) :
    LeGD A B ↔ SubGD A B ∧ (∃ U, A = B * U) ∧ ∃ W, A = W * B :=
  le_iff hA hB

/-- The converse holds whenever `B` is invertible. -/
theorem converse_true_of_isUnit {A B : Matrix (Fin n) (Fin n) K} (hA : ∃ X, MemGD A X)
    (hB : IsUnit B) (h : SubGD A B) : LeGD A B := by
  obtain ⟨C, hBC, hCB⟩ := isUnit_iff_exists.1 hB
  have hi : ind B = 0 := by
    unfold ind
    apply Nat.sInf_eq_zero.2
    left
    show (B ^ 0).rank = (B ^ (0 + 1)).rank
    rw [pow_zero, zero_add, pow_one, rank_of_isUnit B hB, rank_one]
  have hm : MemGD B C := by
    unfold MemGD
    rw [hi]
    exact ⟨by rw [hBC, one_mul], by simpa using hCB, by simpa using hBC⟩
  exact (leGD_iff hA ⟨C, hm⟩).2 ⟨h, ⟨C * A, by rw [← mul_assoc, hBC, one_mul]⟩,
    ⟨A * C, by rw [mul_assoc, hCB, mul_one]⟩⟩

/-- In size one the converse holds for every nonzero `B`. -/
theorem converse_one {A B : Matrix (Fin 1) (Fin 1) K} (hA : ∃ X, MemGD A X) (hB : B ≠ 0)
    (h : SubGD A B) : LeGD A B := by
  refine converse_true_of_isUnit hA ?_ h
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
  intro h0
  apply hB
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h0, Matrix.zero_apply]

end matrices

end GDrazin
