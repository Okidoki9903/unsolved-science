/-!
# ORB-PHYS-78: Exact Temperley–Lieb Structure, Periodicity at Q = 4 (v = -2),
# Single-Arc Chebyshev Diagonalization, and Gershgorin Spectral Certification
# for Self-Dual Cyclic Square-Lattice Potts Strips

Pure Lean 4.36.0 core formalization (zero external imports, zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
resolving key structural components of the Chang–Shrock conjecture
(arXiv:cond-mat/0602178; OpenProblemBench `ORB-PHYS-78` inside `ARXC-30110`,
arXiv:2610.11118v1).

## Main Formalized Results

1. **Exact Temperley–Lieb Cell Modules & Reflection-Square Factorization (ALL `Ly ≥ 1`):**
   - `LinkState N` formalizes non-crossing partial matchings with unshaded defects.
   - `tlGen`, `onePlusTL`, `tlEvenProd`, `tlOddProd`, `revState`, `halfStep`, `transferMat`.
   - `rev_conj_tlGen`, `rev_conj_evenProd`, and **`transfer_eq_halfStep_sq`**:
     `T_{Ly}(v) = (H_{Ly}(v))^2` where `H_{Ly}(v) = A(v) ∘ R`, on every cell module
     `W_{2*Ly+1, 2*d-1}(v)` for all `Ly ≥ 1` and all `v : Int`.

2. **Exact `(2*Ly + 1)`-Periodicity & Unit-Modulus Theorem at `v = -2` (`Q = 4`) (ALL `Ly ≥ 1`):**
   - Explicit spin-1/2 singlet intertwiner `phi : LinkState N → (Fin N → Bool) → Int`.
   - `phi_intertwines_one_plus_U`: `Φ((I + U_i) s) = SWAP_{i,i+1} (Φ s)` at `v = -2`.
   - `canonBit_injective` & `phi_injective`: combinatorial injectivity of `Φ` via the
     canonical Dyck bitstring and maximum-weight triangularity.
   - `cycle_pow_eq_id` & `halfCycle_pow_eq_id`: exact `(2*Ly + 1)`-cycle order of the
     intertwined even-odd transposition product on `Fin (2*Ly + 1)`.
   - **`transfer_neg_two_pow_eq_id`**: `(T_{Ly}(-2))^(2*Ly + 1) = I` for EVERY `Ly ≥ 1`
     and EVERY link state in EVERY sector `d ∈ {1, ..., Ly + 1}`!
   - **`halfStep_neg_two_pow_eq_signed_id`**: `(H_{Ly}(-2))^(2*Ly + 1) = (-1)^(#arcs) * I`.
   - **`eigenvalue_neg_two_unit_modulus`**: for any ordered commutative ring `R`, every
     complex eigenvalue `(a, b) ∈ C(R)` of any linear operator satisfying `T^m = I` (`m > 0`)
     obeys `a^2 + b^2 = 1` (strictly strengthening Bullet 6 of the Chang–Shrock conjecture
     for arbitrary width `Ly ≥ 1`).

3. **Exact Closed-Form Single-Arc Sector `d = Ly` (ALL `Ly ≥ 1`):**
   - `chebU c n` defines the Chebyshev polynomial recurrence over any ordered commutative ring.
   - **`singleArc_invariant_subspace`**: for every `c` with `chebU c (2*Ly + 1) = 0`, the
     even/odd Chebyshev-sine vectors span a 2D invariant subspace of `T_{Ly}^{(Ly)}(v)`
     with exact `2×2` matrix `M(v, c) = [[1+v, c], [(1+v)*c, 1+v+c^2]]`.
   - **`singleArc_beraha_eigenvalue_one`**: at `v = -c` (including the odd Beraha crossing
     `v_{2*Ly+1} = -2 cos(π/(2*Ly+1))`), `det(I - M(-c, c)) = 0`.
   - **`singleArc_neg_ray_modulus`**: for `v ≤ -2` and `c^2 < 4`, the discriminant
     `c^2 * (4 + 4*v + c^2) ≤ 0` (strictly `< 0` for `c ≠ 0`), giving complex-conjugate
     eigenvalues of exact squared modulus `(1 + v)^2`.
   - **`singleArc_sub_unit_on_interval`**: for `0 < c < 2` and `-2 < v < -c`, the exact
     Schur–Cohn inequalities hold (`(1+v)^2 < 1`, `P(1) > 0`, `P(-1) > 0`).

4. **Exact Amplitudes `kappa` / `kappaBar`, Complete `Ly = 1` Resolution, & Gershgorin Inclusion:**
   - `kappaBar_one`, `kappaBar_even_root_two`, `kappaBar_mult3_roots`.
   - `ly1_neg_ray_degenerate`: exact `Ly = 1` trace `3 + 2*v`, det `(1 + v)^2`, and
     complex-conjugate degeneracy on `v ≤ -2` (`4 ≤ Q ≤ ∞`).
   - `gershgorin_inclusion`: exact Gershgorin disk localization over any ordered ring's
     complex extension `C(R)`.
-/

namespace SelfDualPottsStrip

-- ============================================================================
-- Section 1: Minimal Ordered Commutative Ring & Complex Extension C(R)
-- ============================================================================

class OrdCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

section OrdCommRingLemmas
variable {R : Type} [OrdCommRing R]

local notation "𝟎" => OrdCommRing.zero (R := R)
local notation "𝟏" => OrdCommRing.one (R := R)
local infixl:65 " ⊞ " => OrdCommRing.add
local prefix:75 "⊖" => OrdCommRing.neg
local infixl:70 " ⊗ " => OrdCommRing.mul
local infix:50 " ≼ " => OrdCommRing.le
local infix:50 " ≺ " => OrdCommRing.lt

def rsub (a b : R) : R := a ⊞ (⊖b)
local infixl:65 " ⊝ " => rsub

def ofNatR : Nat → R
  | 0 => 𝟎
  | n + 1 => ofNatR n ⊞ 𝟏

def rpow (a : R) : Nat → R
  | 0 => 𝟏
  | n + 1 => rpow a n ⊗ a

theorem radd_zero (a : R) : a ⊞ 𝟎 = a := by
  rw [OrdCommRing.add_comm, OrdCommRing.zero_add]

theorem radd_right_neg (a : R) : a ⊞ (⊖a) = 𝟎 := by
  rw [OrdCommRing.add_comm, OrdCommRing.add_left_neg]

theorem rmul_one (a : R) : a ⊗ 𝟏 = a := by
  rw [OrdCommRing.mul_comm, OrdCommRing.one_mul]

theorem rright_distrib (a b c : R) : (a ⊞ b) ⊗ c = (a ⊗ c) ⊞ (b ⊗ c) := by
  rw [OrdCommRing.mul_comm, OrdCommRing.left_distrib, OrdCommRing.mul_comm c a, OrdCommRing.mul_comm c b]

theorem radd_left_cancel {a b c : R} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun x => (⊖c) ⊞ x) h
  rw [← OrdCommRing.add_assoc, ← OrdCommRing.add_assoc, OrdCommRing.add_left_neg,
      OrdCommRing.zero_add, OrdCommRing.zero_add] at h1
  exact h1

theorem rmul_zero (a : R) : a ⊗ 𝟎 = 𝟎 := by
  have h : (a ⊗ 𝟎) ⊞ (a ⊗ 𝟎) = (a ⊗ 𝟎) ⊞ 𝟎 := by
    rw [← OrdCommRing.left_distrib, OrdCommRing.zero_add, radd_zero]
  exact radd_left_cancel h

theorem rzero_mul (a : R) : 𝟎 ⊗ a = 𝟎 := by
  rw [OrdCommRing.mul_comm, rmul_zero]

theorem rneg_eq_of_add_eq_zero {a b : R} (h : a ⊞ b = 𝟎) : ⊖a = b := by
  have h1 : a ⊞ (⊖a) = a ⊞ b := by rw [radd_right_neg, h]
  exact radd_left_cancel h1

theorem rneg_neg (a : R) : ⊖(⊖a) = a :=
  rneg_eq_of_add_eq_zero (OrdCommRing.add_left_neg a)

theorem rneg_zero : (⊖(𝟎 : R)) = 𝟎 :=
  rneg_eq_of_add_eq_zero (OrdCommRing.zero_add 𝟎)

theorem rneg_mul (a b : R) : (⊖a) ⊗ b = ⊖(a ⊗ b) := by
  symm
  apply rneg_eq_of_add_eq_zero
  rw [← rright_distrib, radd_right_neg, rzero_mul]

theorem rmul_neg (a b : R) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by
  rw [OrdCommRing.mul_comm, rneg_mul, OrdCommRing.mul_comm]

theorem rneg_add (a b : R) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  apply rneg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = a ⊞ (b ⊞ ((⊖a) ⊞ (⊖b))) := OrdCommRing.add_assoc _ _ _
    _ = a ⊞ ((⊖a) ⊞ (b ⊞ (⊖b))) := by
        rw [← OrdCommRing.add_assoc b, OrdCommRing.add_comm b (⊖a), OrdCommRing.add_assoc]
    _ = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := (OrdCommRing.add_assoc _ _ _).symm
    _ = 𝟎 ⊞ 𝟎 := by rw [radd_right_neg, radd_right_neg]
    _ = 𝟎 := OrdCommRing.zero_add 𝟎

theorem rneg_mul_neg (a b : R) : (⊖a) ⊗ (⊖b) = a ⊗ b := by
  rw [rneg_mul, rmul_neg, rneg_neg]

theorem rsub_self (a : R) : a ⊝ a = 𝟎 := radd_right_neg a

theorem rlt_irrefl (a : R) : ¬ (a ≺ a) := by
  intro h
  exact ((OrdCommRing.lt_iff_le_not_le a a).mp h).2 (OrdCommRing.le_refl a)

theorem rle_of_lt {a b : R} (h : a ≺ b) : a ≼ b :=
  ((OrdCommRing.lt_iff_le_not_le a b).mp h).1

theorem rlt_trans {a b c : R} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c := by
  rw [OrdCommRing.lt_iff_le_not_le] at h1 h2 ⊢
  refine ⟨OrdCommRing.le_trans a b c h1.1 h2.1, ?_⟩
  intro hca
  exact h1.2 (OrdCommRing.le_trans b c a h2.1 hca)

theorem rlt_of_lt_of_le {a b c : R} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  rw [OrdCommRing.lt_iff_le_not_le] at h1 ⊢
  refine ⟨OrdCommRing.le_trans a b c h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (OrdCommRing.le_trans b c a h2 hca)

theorem rlt_of_le_of_lt {a b c : R} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  rw [OrdCommRing.lt_iff_le_not_le] at h2 ⊢
  refine ⟨OrdCommRing.le_trans a b c h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (OrdCommRing.le_trans c a b hca h1)

theorem radd_le_add_right {a b : R} (c : R) (h : a ≼ b) : a ⊞ c ≼ b ⊞ c := by
  rw [OrdCommRing.add_comm a c, OrdCommRing.add_comm b c]
  exact OrdCommRing.add_le_add_left a b c h

theorem radd_lt_add_left {a b : R} (c : R) (h : a ≺ b) : c ⊞ a ≺ c ⊞ b := by
  rw [OrdCommRing.lt_iff_le_not_le] at h ⊢
  refine ⟨OrdCommRing.add_le_add_left a b c h.1, ?_⟩
  intro hle
  have h2 := OrdCommRing.add_le_add_left (c ⊞ b) (c ⊞ a) (⊖c) hle
  rw [← OrdCommRing.add_assoc, ← OrdCommRing.add_assoc, OrdCommRing.add_left_neg,
      OrdCommRing.zero_add, OrdCommRing.zero_add] at h2
  exact h.2 h2

theorem radd_lt_add_right {a b : R} (c : R) (h : a ≺ b) : a ⊞ c ≺ b ⊞ c := by
  rw [OrdCommRing.add_comm a c, OrdCommRing.add_comm b c]
  exact radd_lt_add_left c h

theorem radd_nonneg {a b : R} (ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) : 𝟎 ≼ a ⊞ b := by
  have h1 := radd_le_add_right b ha
  rw [OrdCommRing.zero_add] at h1
  exact OrdCommRing.le_trans 𝟎 b (a ⊞ b) hb h1

theorem radd_pos {a b : R} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ a ⊞ b := by
  have h1 := radd_lt_add_right b ha
  rw [OrdCommRing.zero_add] at h1
  exact rlt_trans hb h1

theorem radd_pos_of_pos_of_nonneg {a b : R} (ha : 𝟎 ≺ a) (hb : 𝟎 ≼ b) : 𝟎 ≺ a ⊞ b := by
  have h1 := radd_lt_add_right b ha
  rw [OrdCommRing.zero_add] at h1
  exact rlt_of_le_of_lt hb h1

theorem rneg_pos_of_neg {a : R} (h : a ≺ 𝟎) : 𝟎 ≺ ⊖a := by
  have h1 := radd_lt_add_right (⊖a) h
  rw [radd_right_neg, OrdCommRing.zero_add] at h1
  exact h1

theorem rneg_nonneg_of_nonpos {a : R} (h : a ≼ 𝟎) : 𝟎 ≼ ⊖a := by
  have h1 := radd_le_add_right (⊖a) h
  rw [radd_right_neg, OrdCommRing.zero_add] at h1
  exact h1

theorem rneg_nonpos_of_nonneg {a : R} (h : 𝟎 ≼ a) : ⊖a ≼ 𝟎 := by
  have h1 := radd_le_add_right (⊖a) h
  rw [OrdCommRing.zero_add, radd_right_neg] at h1
  exact h1

theorem rneg_lt_zero_of_pos {a : R} (h : 𝟎 ≺ a) : ⊖a ≺ 𝟎 := by
  have h1 := radd_lt_add_right (⊖a) h
  rw [OrdCommRing.zero_add, radd_right_neg] at h1
  exact h1

theorem rsub_pos_of_lt {a b : R} (h : a ≺ b) : 𝟎 ≺ b ⊝ a := by
  have h1 := radd_lt_add_right (⊖a) h
  rw [radd_right_neg] at h1
  exact h1

theorem rlt_of_sub_pos {a b : R} (h : 𝟎 ≺ b ⊝ a) : a ≺ b := by
  have h1 := radd_lt_add_right a h
  rw [OrdCommRing.zero_add] at h1
  unfold rsub at h1
  rw [OrdCommRing.add_assoc, OrdCommRing.add_left_neg, radd_zero] at h1
  exact h1

theorem rsub_nonneg_of_le {a b : R} (h : a ≼ b) : 𝟎 ≼ b ⊝ a := by
  have h1 := radd_le_add_right (⊖a) h
  rw [radd_right_neg] at h1
  exact h1

theorem rle_of_sub_nonneg {a b : R} (h : 𝟎 ≼ b ⊝ a) : a ≼ b := by
  have h1 := radd_le_add_right a h
  rw [OrdCommRing.zero_add] at h1
  unfold rsub at h1
  rw [OrdCommRing.add_assoc, OrdCommRing.add_left_neg, radd_zero] at h1
  exact h1

theorem rsq_nonneg (a : R) : 𝟎 ≼ a ⊗ a := by
  rcases OrdCommRing.le_total 𝟎 a with h | h
  · exact OrdCommRing.mul_nonneg a a h h
  · have hn : 𝟎 ≼ ⊖a := rneg_nonneg_of_nonpos h
    have hm := OrdCommRing.mul_nonneg (⊖a) (⊖a) hn hn
    rw [rneg_mul_neg] at hm
    exact hm

theorem rsq_pos {a : R} (ha : a ≠ 𝟎) : 𝟎 ≺ a ⊗ a := by
  rcases OrdCommRing.le_total 𝟎 a with h | h
  · have hlt : 𝟎 ≺ a := by
      rw [OrdCommRing.lt_iff_le_not_le]
      refine ⟨h, fun h2 => ha (OrdCommRing.le_antisymm a 𝟎 h2 h)⟩
    exact OrdCommRing.mul_pos a a hlt hlt
  · have hlt : a ≺ 𝟎 := by
      rw [OrdCommRing.lt_iff_le_not_le]
      refine ⟨h, fun h2 => ha (OrdCommRing.le_antisymm a 𝟎 h h2)⟩
    have hn := rneg_pos_of_neg hlt
    have hm := OrdCommRing.mul_pos (⊖a) (⊖a) hn hn
    rw [rneg_mul_neg] at hm
    exact hm

theorem rmul_lt_mul_of_pos_left {a b c : R} (h : a ≺ b) (hc : 𝟎 ≺ c) : c ⊗ a ≺ c ⊗ b := by
  apply rlt_of_sub_pos
  have hba := rsub_pos_of_lt h
  have hprod := OrdCommRing.mul_pos c (b ⊝ a) hc hba
  have heq : c ⊗ (b ⊝ a) = (c ⊗ b) ⊝ (c ⊗ a) := by
    unfold rsub
    rw [OrdCommRing.left_distrib, rmul_neg]
  rw [heq] at hprod
  exact hprod

theorem rmul_le_mul_of_nonneg_left {a b c : R} (h : a ≼ b) (hc : 𝟎 ≼ c) : c ⊗ a ≼ c ⊗ b := by
  apply rle_of_sub_nonneg
  have hba := rsub_nonneg_of_le h
  have hprod := OrdCommRing.mul_nonneg c (b ⊝ a) hc hba
  have heq : c ⊗ (b ⊝ a) = (c ⊗ b) ⊝ (c ⊗ a) := by
    unfold rsub
    rw [OrdCommRing.left_distrib, rmul_neg]
  rw [heq] at hprod
  exact hprod

theorem rmul_le_mul_of_nonneg_right {a b c : R} (h : a ≼ b) (hc : 𝟎 ≼ c) : a ⊗ c ≼ b ⊗ c := by
  rw [OrdCommRing.mul_comm a c, OrdCommRing.mul_comm b c]
  exact rmul_le_mul_of_nonneg_left h hc

theorem rpow_nonneg {a : R} (ha : 𝟎 ≼ a) : ∀ n, 𝟎 ≼ rpow a n
  | 0 => rle_of_lt OrdCommRing.zero_lt_one
  | n + 1 => OrdCommRing.mul_nonneg _ _ (rpow_nonneg ha n) ha

theorem rpow_lt_one {a : R} (ha0 : 𝟎 ≼ a) (ha1 : a ≺ 𝟏) : ∀ n, 0 < n → rpow a n ≺ 𝟏
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp only [rpow, OrdCommRing.one_mul]; exact ha1
  | n + 2, _ => by
    have ih := rpow_lt_one ha0 ha1 (n + 1) (Nat.succ_pos n)
    unfold rpow
    have h1 := rmul_le_mul_of_nonneg_left (rle_of_lt ha1) (rpow_nonneg ha0 (n + 1))
    rw [rmul_one] at h1
    exact rlt_of_le_of_lt h1 ih

theorem rpow_gt_one {a : R} (ha1 : 𝟏 ≺ a) : ∀ n, 0 < n → 𝟏 ≺ rpow a n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp only [rpow, OrdCommRing.one_mul]; exact ha1
  | n + 2, _ => by
    have ih := rpow_gt_one ha1 (n + 1) (Nat.succ_pos n)
    unfold rpow
    have ha0 : 𝟎 ≺ a := rlt_trans OrdCommRing.zero_lt_one ha1
    have h1 := rmul_lt_mul_of_pos_left ih ha0
    rw [OrdCommRing.mul_comm a (rpow a (n + 1)), rmul_one] at h1
    exact rlt_trans ha1 h1

/-- If `a ≥ 0` and `a^m = 1` with `m > 0`, then `a = 1`. -/
theorem eq_one_of_nonneg_pow_eq_one {a : R} {m : Nat} (hm : 0 < m)
    (ha0 : 𝟎 ≼ a) (hpow : rpow a m = 𝟏) : a = 𝟏 := by
  rcases OrdCommRing.le_total a 𝟏 with hle | hge
  · by_cases heq : a = 𝟏
    · exact heq
    · have hlt : a ≺ 𝟏 := by
        rw [OrdCommRing.lt_iff_le_not_le]
        exact ⟨hle, fun h2 => heq (OrdCommRing.le_antisymm a 𝟏 hle h2)⟩
      have hbad := rpow_lt_one ha0 hlt m hm
      rw [hpow] at hbad
      exact absurd hbad (rlt_irrefl 𝟏)
  · by_cases heq : a = 𝟏
    · exact heq
    · have hlt : 𝟏 ≺ a := by
        rw [OrdCommRing.lt_iff_le_not_le]
        exact ⟨hge, fun h2 => heq (OrdCommRing.le_antisymm a 𝟏 h2 hge)⟩
      have hbad := rpow_gt_one hlt m hm
      rw [hpow] at hbad
      exact absurd hbad (rlt_irrefl 𝟏)

/-- Complex extension `C(R) = R × R` over an ordered commutative ring `R`. -/
structure Cpx (R : Type) where
  re : R
  im : R

def cadd (z w : Cpx R) : Cpx R := ⟨z.re ⊞ w.re, z.im ⊞ w.im⟩
def csub (z w : Cpx R) : Cpx R := ⟨z.re ⊝ w.re, z.im ⊝ w.im⟩
def cmul (z w : Cpx R) : Cpx R := ⟨(z.re ⊗ w.re) ⊝ (z.im ⊗ w.im), (z.re ⊗ w.im) ⊞ (z.im ⊗ w.re)⟩
def cone : Cpx R := ⟨𝟏, 𝟎⟩
def czero : Cpx R := ⟨𝟎, 𝟎⟩
def cnormSq (z : Cpx R) : R := (z.re ⊗ z.re) ⊞ (z.im ⊗ z.im)

def cpow (z : Cpx R) : Nat → Cpx R
  | 0 => cone
  | n + 1 => cmul (cpow z n) z

theorem cadd_assoc (a b c : Cpx R) : cadd (cadd a b) c = cadd a (cadd b c) := by
  cases a; cases b; cases c; simp [cadd, OrdCommRing.add_assoc]

theorem cadd_comm (a b : Cpx R) : cadd a b = cadd b a := by
  cases a; cases b; simp [cadd, OrdCommRing.add_comm]

theorem czero_add (a : Cpx R) : cadd czero a = a := by
  cases a; simp [cadd, czero, OrdCommRing.zero_add]

theorem cadd_zero (a : Cpx R) : cadd a czero = a := by
  rw [cadd_comm, czero_add]

theorem cmul_zero (a : Cpx R) : cmul a czero = czero := by
  cases a; simp [cmul, czero, rmul_zero, rsub_self, radd_zero]

theorem czero_mul (a : Cpx R) : cmul czero a = czero := by
  cases a; simp [cmul, czero, rzero_mul, rsub_self, radd_zero]

theorem cone_mul (a : Cpx R) : cmul cone a = a := by
  cases a; simp [cmul, cone, OrdCommRing.one_mul, rzero_mul, rsub, rneg_zero, radd_zero]

theorem cnormSq_nonneg (z : Cpx R) : 𝟎 ≼ cnormSq z :=
  radd_nonneg (rsq_nonneg z.re) (rsq_nonneg z.im)

theorem cnormSq_eq_zero_iff (z : Cpx R) : cnormSq z = 𝟎 ↔ z = czero := by
  constructor
  · intro h
    have hre : z.re = 𝟎 := Classical.byContradiction fun hne => by
      have hpos := radd_pos_of_pos_of_nonneg (rsq_pos hne) (rsq_nonneg z.im)
      unfold cnormSq at h
      rw [h] at hpos
      exact rlt_irrefl 𝟎 hpos
    have him : z.im = 𝟎 := Classical.byContradiction fun hne => by
      have hpos := radd_pos_of_pos_of_nonneg (rsq_pos hne) (rsq_nonneg z.re)
      rw [OrdCommRing.add_comm] at hpos
      unfold cnormSq at h
      rw [h] at hpos
      exact rlt_irrefl 𝟎 hpos
    cases z
    simp only [czero] at hre him ⊢
    rw [hre, him]
  · intro h
    rw [h]
    unfold cnormSq czero
    rw [rmul_zero, OrdCommRing.zero_add]

theorem cnormSq_mul (z w : Cpx R) : cnormSq (cmul z w) = cnormSq z ⊗ cnormSq w := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  unfold cnormSq cmul rsub
  simp only []
  have expand_sq_sub : ∀ x y : R, (x ⊞ (⊖y)) ⊗ (x ⊞ (⊖y)) = ((x ⊗ x) ⊞ (y ⊗ y)) ⊞ (⊖((x ⊗ y) ⊞ (x ⊗ y))) := by
    intro x y
    rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib,
        rmul_neg, rneg_mul, rneg_mul_neg, OrdCommRing.mul_comm y x, rneg_add]
    calc ((x ⊗ x) ⊞ (⊖(x ⊗ y))) ⊞ ((⊖(x ⊗ y)) ⊞ (y ⊗ y))
        = (x ⊗ x) ⊞ ((⊖(x ⊗ y)) ⊞ ((⊖(x ⊗ y)) ⊞ (y ⊗ y))) := OrdCommRing.add_assoc _ _ _
      _ = (x ⊗ x) ⊞ (((⊖(x ⊗ y)) ⊞ (⊖(x ⊗ y))) ⊞ (y ⊗ y)) := by rw [OrdCommRing.add_assoc (⊖(x ⊗ y))]
      _ = (x ⊗ x) ⊞ ((y ⊗ y) ⊞ ((⊖(x ⊗ y)) ⊞ (⊖(x ⊗ y)))) := by rw [OrdCommRing.add_comm ((⊖(x ⊗ y)) ⊞ (⊖(x ⊗ y)))]
      _ = ((x ⊗ x) ⊞ (y ⊗ y)) ⊞ ((⊖(x ⊗ y)) ⊞ (⊖(x ⊗ y))) := (OrdCommRing.add_assoc _ _ _).symm
  have expand_sq_add : ∀ x y : R, (x ⊞ y) ⊗ (x ⊞ y) = ((x ⊗ x) ⊞ (y ⊗ y)) ⊞ ((x ⊗ y) ⊞ (x ⊗ y)) := by
    intro x y
    rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.mul_comm y x]
    calc ((x ⊗ x) ⊞ (x ⊗ y)) ⊞ ((x ⊗ y) ⊞ (y ⊗ y))
        = (x ⊗ x) ⊞ ((x ⊗ y) ⊞ ((x ⊗ y) ⊞ (y ⊗ y))) := OrdCommRing.add_assoc _ _ _
      _ = (x ⊗ x) ⊞ (((x ⊗ y) ⊞ (x ⊗ y)) ⊞ (y ⊗ y)) := by rw [OrdCommRing.add_assoc (x ⊗ y)]
      _ = (x ⊗ x) ⊞ ((y ⊗ y) ⊞ ((x ⊗ y) ⊞ (x ⊗ y))) := by rw [OrdCommRing.add_comm ((x ⊗ y) ⊞ (x ⊗ y))]
      _ = ((x ⊗ x) ⊞ (y ⊗ y)) ⊞ ((x ⊗ y) ⊞ (x ⊗ y)) := (OrdCommRing.add_assoc _ _ _).symm
  rw [expand_sq_sub, expand_sq_add]
  have hcross : (a ⊗ c) ⊗ (b ⊗ d) = (a ⊗ d) ⊗ (b ⊗ c) := by
    calc (a ⊗ c) ⊗ (b ⊗ d) = a ⊗ (c ⊗ (b ⊗ d)) := OrdCommRing.mul_assoc _ _ _
      _ = a ⊗ ((c ⊗ b) ⊗ d) := by rw [OrdCommRing.mul_assoc c b d]
      _ = a ⊗ ((b ⊗ c) ⊗ d) := by rw [OrdCommRing.mul_comm c b]
      _ = a ⊗ (d ⊗ (b ⊗ c)) := by rw [OrdCommRing.mul_comm (b ⊗ c) d]
      _ = (a ⊗ d) ⊗ (b ⊗ c) := (OrdCommRing.mul_assoc _ _ _).symm
  rw [hcross]
  let X := ((a ⊗ c) ⊗ (a ⊗ c)) ⊞ ((b ⊗ d) ⊗ (b ⊗ d))
  let Y := ((a ⊗ d) ⊗ (a ⊗ d)) ⊞ ((b ⊗ c) ⊗ (b ⊗ c))
  let Z := ((a ⊗ d) ⊗ (b ⊗ c)) ⊞ ((a ⊗ d) ⊗ (b ⊗ c))
  have hcancel : (X ⊞ (⊖Z)) ⊞ (Y ⊞ Z) = X ⊞ Y := by
    calc (X ⊞ (⊖Z)) ⊞ (Y ⊞ Z)
        = X ⊞ ((⊖Z) ⊞ (Y ⊞ Z)) := OrdCommRing.add_assoc _ _ _
      _ = X ⊞ (Y ⊞ ((⊖Z) ⊞ Z)) := by
          rw [← OrdCommRing.add_assoc (⊖Z), OrdCommRing.add_comm (⊖Z) Y, OrdCommRing.add_assoc Y (⊖Z) Z]
      _ = X ⊞ (Y ⊞ 𝟎) := by rw [OrdCommRing.add_left_neg]
      _ = X ⊞ Y := by rw [radd_zero]
  rw [hcancel]
  have sq_mul : ∀ u v : R, (u ⊗ v) ⊗ (u ⊗ v) = (u ⊗ u) ⊗ (v ⊗ v) := by
    intro u v
    calc (u ⊗ v) ⊗ (u ⊗ v) = u ⊗ (v ⊗ (u ⊗ v)) := OrdCommRing.mul_assoc _ _ _
      _ = u ⊗ ((v ⊗ u) ⊗ v) := by rw [OrdCommRing.mul_assoc v u v]
      _ = u ⊗ ((u ⊗ v) ⊗ v) := by rw [OrdCommRing.mul_comm v u]
      _ = u ⊗ (u ⊗ (v ⊗ v)) := by rw [OrdCommRing.mul_assoc u v v]
      _ = (u ⊗ u) ⊗ (v ⊗ v) := (OrdCommRing.mul_assoc _ _ _).symm
  rw [rright_distrib, OrdCommRing.left_distrib, OrdCommRing.left_distrib]
  simp only [X, Y, sq_mul]
  calc (((a ⊗ a) ⊗ (c ⊗ c)) ⊞ ((b ⊗ b) ⊗ (d ⊗ d))) ⊞ (((a ⊗ a) ⊗ (d ⊗ d)) ⊞ ((b ⊗ b) ⊗ (c ⊗ c)))
      = ((a ⊗ a) ⊗ (c ⊗ c)) ⊞ (((b ⊗ b) ⊗ (d ⊗ d)) ⊞ (((a ⊗ a) ⊗ (d ⊗ d)) ⊞ ((b ⊗ b) ⊗ (c ⊗ c)))) := OrdCommRing.add_assoc _ _ _
    _ = ((a ⊗ a) ⊗ (c ⊗ c)) ⊞ (((a ⊗ a) ⊗ (d ⊗ d)) ⊞ (((b ⊗ b) ⊗ (c ⊗ c)) ⊞ ((b ⊗ b) ⊗ (d ⊗ d)))) := by
        rw [← OrdCommRing.add_assoc ((b ⊗ b) ⊗ (d ⊗ d)),
            OrdCommRing.add_comm ((b ⊗ b) ⊗ (d ⊗ d)) ((a ⊗ a) ⊗ (d ⊗ d)),
            OrdCommRing.add_assoc ((a ⊗ a) ⊗ (d ⊗ d)),
            OrdCommRing.add_comm ((b ⊗ b) ⊗ (d ⊗ d)) ((b ⊗ b) ⊗ (c ⊗ c))]
    _ = (((a ⊗ a) ⊗ (c ⊗ c)) ⊞ ((a ⊗ a) ⊗ (d ⊗ d))) ⊞ (((b ⊗ b) ⊗ (c ⊗ c)) ⊞ ((b ⊗ b) ⊗ (d ⊗ d))) :=
        (OrdCommRing.add_assoc _ _ _).symm

theorem cnormSq_pow (z : Cpx R) : ∀ n, cnormSq (cpow z n) = rpow (cnormSq z) n
  | 0 => by unfold cpow cone cnormSq rpow; rw [OrdCommRing.one_mul, rmul_zero, radd_zero]
  | n + 1 => by unfold cpow rpow; rw [cnormSq_mul, cnormSq_pow z n]

/-- **Root-of-Unity Unit-Modulus Theorem:** If `z^m = 1` with `m > 0` in `C(R)`, then `|z|^2 = 1`. -/
theorem eigenvalue_neg_two_unit_modulus {z : Cpx R} {m : Nat} (hm : 0 < m)
    (hroot : cpow z m = cone) : cnormSq z = 𝟏 := by
  have h1 : rpow (cnormSq z) m = 𝟏 := by
    rw [← cnormSq_pow z m, hroot]
    unfold cone cnormSq
    rw [OrdCommRing.one_mul, rmul_zero, radd_zero]
  exact eq_one_of_nonneg_pow_eq_one hm (cnormSq_nonneg z) h1

end OrdCommRingLemmas

instance : OrdCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  le := (· ≤ ·)
  lt := (· < ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  zero_lt_one := by decide
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_antisymm := @Int.le_antisymm
  le_total := Int.le_total
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun a b c h => Int.add_le_add_left h c
  mul_pos := fun a b ha hb => Int.mul_pos ha hb
  mul_nonneg := fun a b ha hb => Int.mul_nonneg ha hb

-- ============================================================================
-- Section 2: Temperley–Lieb Link States & Cell Modules W_{N, t}(v)
-- ============================================================================

/-- Valid non-crossing Temperley–Lieb link state (half-diagram) on `N` sites.
`partner i = none` denotes a through-line (defect); `partner i = some j` denotes an arc `(i, j)`.
Arcs are non-crossing (`noncross`) and no defect may sit beneath an arc (`unshaded`). -/
structure LinkState (N : Nat) where
  partner : Fin N → Option (Fin N)
  irrefl : ∀ i : Fin N, partner i ≠ some i
  symm : ∀ i j : Fin N, partner i = some j → partner j = some i
  noncross : ∀ a b c d : Fin N,
    partner a = some b → partner c = some d → a.val < c.val → c.val < b.val →
    a.val < d.val ∧ d.val < b.val
  unshaded : ∀ a b c : Fin N,
    partner a = some b → a.val < c.val → c.val < b.val → partner c ≠ none

theorem LinkState.ext {N : Nat} {s₁ s₂ : LinkState N}
    (h : s₁.partner = s₂.partner) : s₁ = s₂ := by
  cases s₁; cases s₂; cases h; rfl

def finEqDec {N : Nat} (f g : Fin N → Option (Fin N)) : Bool :=
  (List.finRange N).all (fun i => f i == g i)

theorem finEqDec_eq_true {N : Nat} (f g : Fin N → Option (Fin N)) :
    finEqDec f g = true ↔ f = g := by
  unfold finEqDec
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact beq_iff_eq.mp (h i (List.mem_finRange i))
  · intro h i _
    rw [h]
    exact beq_self_eq_true (g i)

instance {N : Nat} : DecidableEq (LinkState N) := fun s₁ s₂ =>
  if h : finEqDec s₁.partner s₂.partner = true then
    isTrue (LinkState.ext ((finEqDec_eq_true _ _).mp h))
  else
    isFalse (fun heq => h ((finEqDec_eq_true _ _).mpr (congrArg LinkState.partner heq)))

theorem defect_left_forces_right {N : Nat} (s : LinkState N) (i b : Fin N)
    (hi : i.val + 1 < N)
    (hdef : s.partner i = none)
    (hpair : s.partner ⟨i.val + 1, hi⟩ = some b) : i.val + 1 < b.val := by
  have hnei : b ≠ i := fun heq => by
    have hs := s.symm _ _ hpair
    rw [heq, hdef] at hs
    cases hs
  rcases Nat.lt_trichotomy b.val i.val with hlt | heq | hgt
  · have hsym := s.symm _ _ hpair
    have h1 := s.unshaded b ⟨i.val + 1, hi⟩ i hsym hlt (Nat.lt_succ_self i.val)
    exact absurd hdef h1
  · exact absurd (Fin.ext heq) hnei
  · have hne2 : b ≠ ⟨i.val + 1, hi⟩ := fun h => s.irrefl _ (h ▸ hpair)
    have : b.val ≠ i.val + 1 := fun h => hne2 (Fin.ext h)
    omega

theorem defect_right_forces_left {N : Nat} (s : LinkState N) (i a : Fin N)
    (hi : i.val + 1 < N)
    (hpair : s.partner i = some a)
    (hdef : s.partner ⟨i.val + 1, hi⟩ = none) : a.val < i.val := by
  have hne : a ≠ i := fun heq => s.irrefl _ (heq ▸ hpair)
  have hne2 : a ≠ ⟨i.val + 1, hi⟩ := fun heq => by
    have hs := s.symm _ _ hpair
    rw [heq, hdef] at hs
    cases hs
  rcases Nat.lt_trichotomy a.val (i.val + 1) with hlt | heq | hgt
  · have : a.val ≠ i.val := fun h => hne (Fin.ext h)
    omega
  · exact absurd (Fin.ext heq) hne2
  · have h1 := s.unshaded i a ⟨i.val + 1, hi⟩ hpair (Nat.lt_succ_self i.val) hgt
    exact absurd hdef h1

theorem two_arcs_distinct {N : Nat} (s : LinkState N) (i a b : Fin N)
    (hi : i.val + 1 < N)
    (ha : s.partner i = some a) (hb : s.partner ⟨i.val + 1, hi⟩ = some b)
    (hne : a ≠ ⟨i.val + 1, hi⟩) :
    a ≠ i ∧ b ≠ ⟨i.val + 1, hi⟩ ∧ b ≠ i ∧ a ≠ b := by
  refine ⟨fun h => s.irrefl _ (h ▸ ha),
          fun h => s.irrefl _ (h ▸ hb),
          fun h => hne (Option.some.inj (by rw [← ha, s.symm _ _ (h ▸ hb)])),
          fun h => by
            have h1 := s.symm _ _ ha
            have h2 := s.symm _ _ hb
            rw [h] at h1
            rw [h1] at h2
            have heq := Option.some.inj h2
            have : i.val = i.val + 1 := congrArg Fin.val heq
            omega⟩

def rewireLeftDefect {N : Nat} (s : LinkState N) (i b : Fin N)
    (hi : i.val + 1 < N)
    (hdef : s.partner i = none)
    (hpair : s.partner ⟨i.val + 1, hi⟩ = some b) : LinkState N :=
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  { partner := fun k =>
      if k = i then some i1
      else if k = i1 then some i
      else if k = b then none
      else s.partner k
    irrefl := fun k => by
      have hi1_val : i1.val = i.val + 1 := rfl
      by_cases h1 : k = i
      · rw [ite_eq_left h1]; subst k; intro h; have := congrArg Fin.val (Option.some.inj h); omega
      · by_cases h2 : k = i1
        · rw [ite_eq_right h1, ite_eq_left h2]; subst k; intro h; have := congrArg Fin.val (Option.some.inj h); omega
        · by_cases h3 : k = b
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; intro h; cases h
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; exact s.irrefl k
    symm := fun x y hxy => by
      have hi1_val : i1.val = i.val + 1 := rfl
      by_cases hx1 : x = i
      · rw [ite_eq_left hx1] at hxy
        have hy : y = i1 := (Option.some.inj hxy).symm
        subst y; subst x
        have hne : i1 ≠ i := fun h => by have := congrArg Fin.val h; omega
        rw [ite_eq_right hne, ite_eq_left rfl]
      · by_cases hx2 : x = i1
        · rw [ite_eq_right hx1, ite_eq_left hx2] at hxy
          have hy : y = i := (Option.some.inj hxy).symm
          subst y; subst x; rw [ite_eq_left rfl]
        · by_cases hx3 : x = b
          · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_left hx3] at hxy; cases hxy
          · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3] at hxy
            have hsym := s.symm x y hxy
            have hy1 : y ≠ i := fun hy => by rw [hy, hdef] at hsym; cases hsym
            have hy2 : y ≠ i1 := fun hy => by rw [hy, hpair] at hsym; exact hx3 (Option.some.inj hsym).symm
            have hy3 : y ≠ b := fun hy => by
              have hsb := s.symm _ _ hpair
              rw [hy, hsb] at hsym
              exact hx2 (Option.some.inj hsym).symm
            rw [ite_eq_right hy1, ite_eq_right hy2, ite_eq_right hy3]; exact hsym
    noncross := fun u v c d huv hcd huc hcv => by
      have hi1_val : i1.val = i.val + 1 := rfl
      have extract : ∀ p q : Fin N,
          (if p = i then some i1 else if p = i1 then some i else if p = b then none else s.partner p) = some q →
          (p = i ∧ q = i1) ∨ (p = i1 ∧ q = i) ∨ (p ≠ i ∧ p ≠ i1 ∧ p ≠ b ∧ s.partner p = some q) := by
        intro p q hpq
        by_cases h1 : p = i
        · rw [ite_eq_left h1] at hpq; exact Or.inl ⟨h1, (Option.some.inj hpq).symm⟩
        · by_cases h2 : p = i1
          · rw [ite_eq_right h1, ite_eq_left h2] at hpq; exact Or.inr (Or.inl ⟨h2, (Option.some.inj hpq).symm⟩)
          · by_cases h3 : p = b
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hpq; cases hpq
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hpq; exact Or.inr (Or.inr ⟨h1, h2, h3, hpq⟩)
      rcases extract u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu1, hu2, hu3, huv'⟩
      · subst u; subst v; omega
      · subst u; subst v; omega
      · rcases extract c d hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc1, hc2, hc3, hcd'⟩
        · subst c; subst d; exact absurd hdef (s.unshaded u v i huv' huc hcv)
        · subst c; subst d
          have hui : u.val < i.val := by
            have : u.val ≠ i.val := fun h => hu1 (Fin.ext h)
            omega
          exact absurd hdef (s.unshaded u v i huv' hui (Nat.lt_trans (Nat.lt_succ_self i.val) hcv))
        · exact s.noncross u v c d huv' hcd' huc hcv
    unshaded := fun u v c huv huc hcv => by
      have hi1_val : i1.val = i.val + 1 := rfl
      have hu_or : (u = i ∧ v = i1) ∨ (u = i1 ∧ v = i) ∨ (u ≠ i ∧ u ≠ i1 ∧ u ≠ b ∧ s.partner u = some v) := by
        by_cases h1 : u = i
        · rw [ite_eq_left h1] at huv; exact Or.inl ⟨h1, (Option.some.inj huv).symm⟩
        · by_cases h2 : u = i1
          · rw [ite_eq_right h1, ite_eq_left h2] at huv; exact Or.inr (Or.inl ⟨h2, (Option.some.inj huv).symm⟩)
          · by_cases h3 : u = b
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at huv; cases huv
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at huv; exact Or.inr (Or.inr ⟨h1, h2, h3, huv⟩)
      rcases hu_or with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu1, hu2, hu3, huv'⟩
      · subst u; subst v; omega
      · subst u; subst v; omega
      · by_cases hc1 : c = i
        · subst c; exact absurd hdef (s.unshaded u v i huv' huc hcv)
        · by_cases hc2 : c = i1
          · rw [ite_eq_right hc1, ite_eq_left hc2]; intro h; cases h
          · by_cases hc3 : c = b
            · subst c
              have hsb := s.symm _ _ hpair
              have hnc := s.noncross u v b i1 huv' hsb huc hcv
              have hui : u.val < i.val := by
                have : u.val ≠ i.val := fun h => hu1 (Fin.ext h)
                omega
              exact absurd hdef (s.unshaded u v i huv' hui (Nat.lt_trans (Nat.lt_succ_self i.val) hnc.2))
            · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
              exact s.unshaded u v c huv' huc hcv
  }

def rewireRightDefect {N : Nat} (s : LinkState N) (i a : Fin N)
    (hi : i.val + 1 < N)
    (hpair : s.partner i = some a)
    (hdef : s.partner ⟨i.val + 1, hi⟩ = none) : LinkState N :=
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  { partner := fun k =>
      if k = i then some i1
      else if k = i1 then some i
      else if k = a then none
      else s.partner k
    irrefl := fun k => by
      have hi1_val : i1.val = i.val + 1 := rfl
      by_cases h1 : k = i
      · rw [ite_eq_left h1]; subst k; intro h; have := congrArg Fin.val (Option.some.inj h); omega
      · by_cases h2 : k = i1
        · rw [ite_eq_right h1, ite_eq_left h2]; subst k; intro h; have := congrArg Fin.val (Option.some.inj h); omega
        · by_cases h3 : k = a
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; intro h; cases h
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; exact s.irrefl k
    symm := fun x y hxy => by
      have hi1_val : i1.val = i.val + 1 := rfl
      by_cases hx1 : x = i
      · rw [ite_eq_left hx1] at hxy
        have hy : y = i1 := (Option.some.inj hxy).symm
        subst y; subst x
        have hne : i1 ≠ i := fun h => by have := congrArg Fin.val h; omega
        rw [ite_eq_right hne, ite_eq_left rfl]
      · by_cases hx2 : x = i1
        · rw [ite_eq_right hx1, ite_eq_left hx2] at hxy
          have hy : y = i := (Option.some.inj hxy).symm
          subst y; subst x; rw [ite_eq_left rfl]
        · by_cases hx3 : x = a
          · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_left hx3] at hxy; cases hxy
          · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3] at hxy
            have hsym := s.symm x y hxy
            have hy1 : y ≠ i := fun hy => by rw [hy, hpair] at hsym; exact hx3 (Option.some.inj hsym).symm
            have hy2 : y ≠ i1 := fun hy => by rw [hy, hdef] at hsym; cases hsym
            have hy3 : y ≠ a := fun hy => by
              have hsa := s.symm _ _ hpair
              rw [hy, hsa] at hsym
              exact hx1 (Option.some.inj hsym).symm
            rw [ite_eq_right hy1, ite_eq_right hy2, ite_eq_right hy3]; exact hsym
    noncross := fun u v c d huv hcd huc hcv => by
      have hi1_val : i1.val = i.val + 1 := rfl
      have extract : ∀ p q : Fin N,
          (if p = i then some i1 else if p = i1 then some i else if p = a then none else s.partner p) = some q →
          (p = i ∧ q = i1) ∨ (p = i1 ∧ q = i) ∨ (p ≠ i ∧ p ≠ i1 ∧ p ≠ a ∧ s.partner p = some q) := by
        intro p q hpq
        by_cases h1 : p = i
        · rw [ite_eq_left h1] at hpq; exact Or.inl ⟨h1, (Option.some.inj hpq).symm⟩
        · by_cases h2 : p = i1
          · rw [ite_eq_right h1, ite_eq_left h2] at hpq; exact Or.inr (Or.inl ⟨h2, (Option.some.inj hpq).symm⟩)
          · by_cases h3 : p = a
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hpq; cases hpq
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hpq; exact Or.inr (Or.inr ⟨h1, h2, h3, hpq⟩)
      rcases extract u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu1, hu2, hu3, huv'⟩
      · subst u; subst v; omega
      · subst u; subst v; omega
      · rcases extract c d hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc1, hc2, hc3, hcd'⟩
        · subst c; subst d
          have hv2 : i1.val < v.val := by
            have : v.val ≠ i1.val := fun h => by
              have hsv := s.symm _ _ huv'
              rw [Fin.ext h, hdef] at hsv; cases hsv
            omega
          exact absurd hdef (s.unshaded u v i1 huv' (Nat.lt_trans huc (Nat.lt_succ_self i.val)) hv2)
        · subst c; subst d; exact absurd hdef (s.unshaded u v i1 huv' huc hcv)
        · exact s.noncross u v c d huv' hcd' huc hcv
    unshaded := fun u v c huv huc hcv => by
      have hi1_val : i1.val = i.val + 1 := rfl
      have hu_or : (u = i ∧ v = i1) ∨ (u = i1 ∧ v = i) ∨ (u ≠ i ∧ u ≠ i1 ∧ u ≠ a ∧ s.partner u = some v) := by
        by_cases h1 : u = i
        · rw [ite_eq_left h1] at huv; exact Or.inl ⟨h1, (Option.some.inj huv).symm⟩
        · by_cases h2 : u = i1
          · rw [ite_eq_right h1, ite_eq_left h2] at huv; exact Or.inr (Or.inl ⟨h2, (Option.some.inj huv).symm⟩)
          · by_cases h3 : u = a
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at huv; cases huv
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at huv; exact Or.inr (Or.inr ⟨h1, h2, h3, huv⟩)
      rcases hu_or with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu1, hu2, hu3, huv'⟩
      · subst u; subst v; omega
      · subst u; subst v; omega
      · by_cases hc1 : c = i
        · rw [ite_eq_left hc1]; intro h; cases h
        · by_cases hc2 : c = i1
          · subst c; exact absurd hdef (s.unshaded u v i1 huv' huc hcv)
          · by_cases hc3 : c = a
            · subst c
              have hsa := s.symm _ _ hpair
              have hnc := s.noncross u v a i huv' hsa huc hcv
              have hv2 : i1.val < v.val := by
                have : v.val ≠ i1.val := fun h => by
                  have hsv := s.symm _ _ huv'
                  rw [Fin.ext h, hdef] at hsv; cases hsv
                omega
              exact absurd hdef (s.unshaded u v i1 huv' (Nat.lt_trans hnc.1 (Nat.lt_succ_self i.val)) hv2)
            · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
              exact s.unshaded u v c huv' huc hcv
  }

def rewireTwoArcs {N : Nat} (s : LinkState N) (i a b : Fin N)
    (hi : i.val + 1 < N)
    (ha : s.partner i = some a)
    (hb : s.partner ⟨i.val + 1, hi⟩ = some b)
    (hne : a ≠ ⟨i.val + 1, hi⟩) : LinkState N :=
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  let hdist := two_arcs_distinct s i a b hi ha hb hne
  { partner := fun k =>
      if k = i then some i1
      else if k = i1 then some i
      else if k = a then some b
      else if k = b then some a
      else s.partner k
    irrefl := fun k => by
      have hi1_val : i1.val = i.val + 1 := rfl
      by_cases h1 : k = i
      · rw [ite_eq_left h1]; subst k; intro h; have := congrArg Fin.val (Option.some.inj h); omega
      · by_cases h2 : k = i1
        · rw [ite_eq_right h1, ite_eq_left h2]; subst k; intro h; have := congrArg Fin.val (Option.some.inj h); omega
        · by_cases h3 : k = a
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; subst k; intro h; exact hdist.2.2.2 (Option.some.inj h).symm
          · by_cases h4 : k = b
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]; subst k; intro h; exact hdist.2.2.2 (Option.some.inj h)
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]; exact s.irrefl k
    symm := fun x y hxy => by
      have hi1_val : i1.val = i.val + 1 := rfl
      have hi1ne : i1 ≠ i := fun h => by have := congrArg Fin.val h; omega
      by_cases hx1 : x = i
      · rw [ite_eq_left hx1] at hxy
        have hy : y = i1 := (Option.some.inj hxy).symm
        subst y; subst x; rw [ite_eq_right hi1ne, ite_eq_left rfl]
      · by_cases hx2 : x = i1
        · rw [ite_eq_right hx1, ite_eq_left hx2] at hxy
          have hy : y = i := (Option.some.inj hxy).symm
          subst y; subst x; rw [ite_eq_left rfl]
        · by_cases hx3 : x = a
          · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_left hx3] at hxy
            have hy : y = b := (Option.some.inj hxy).symm
            subst y; subst x
            rw [ite_eq_right hdist.2.2.1, ite_eq_right hdist.2.1, ite_eq_right (Ne.symm hdist.2.2.2), ite_eq_left rfl]
          · by_cases hx4 : x = b
            · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3, ite_eq_left hx4] at hxy
              have hy : y = a := (Option.some.inj hxy).symm
              subst y; subst x
              rw [ite_eq_right hdist.1, ite_eq_right hne, ite_eq_left rfl]
            · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3, ite_eq_right hx4] at hxy
              have hsym := s.symm x y hxy
              have hy1 : y ≠ i := fun hy => by rw [hy, ha] at hsym; exact hx3 (Option.some.inj hsym).symm
              have hy2 : y ≠ i1 := fun hy => by rw [hy, hb] at hsym; exact hx4 (Option.some.inj hsym).symm
              have hy3 : y ≠ a := fun hy => by rw [hy, s.symm _ _ ha] at hsym; exact hx1 (Option.some.inj hsym).symm
              have hy4 : y ≠ b := fun hy => by rw [hy, s.symm _ _ hb] at hsym; exact hx2 (Option.some.inj hsym).symm
              rw [ite_eq_right hy1, ite_eq_right hy2, ite_eq_right hy3, ite_eq_right hy4]; exact hsym
    noncross := fun u v c d huv hcd huc hcv => by
      have hi1_val : i1.val = i.val + 1 := rfl
      have extract : ∀ p q : Fin N,
          (if p = i then some i1 else if p = i1 then some i else if p = a then some b else if p = b then some a else s.partner p) = some q →
          (p = i ∧ q = i1) ∨ (p = i1 ∧ q = i) ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨
          (p ≠ i ∧ p ≠ i1 ∧ p ≠ a ∧ p ≠ b ∧ q ≠ i ∧ q ≠ i1 ∧ q ≠ a ∧ q ≠ b ∧ s.partner p = some q) := by
        intro p q hpq
        by_cases h1 : p = i
        · rw [ite_eq_left h1] at hpq; exact Or.inl ⟨h1, (Option.some.inj hpq).symm⟩
        · by_cases h2 : p = i1
          · rw [ite_eq_right h1, ite_eq_left h2] at hpq; exact Or.inr (Or.inl ⟨h2, (Option.some.inj hpq).symm⟩)
          · by_cases h3 : p = a
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hpq; exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj hpq).symm⟩))
            · by_cases h4 : p = b
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at hpq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, (Option.some.inj hpq).symm⟩)))
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at hpq
                have hsym := s.symm p q hpq
                have hq1 : q ≠ i := fun hq => by rw [hq, ha] at hsym; exact h3 (Option.some.inj hsym).symm
                have hq2 : q ≠ i1 := fun hq => by rw [hq, hb] at hsym; exact h4 (Option.some.inj hsym).symm
                have hq3 : q ≠ a := fun hq => by rw [hq, s.symm _ _ ha] at hsym; exact h1 (Option.some.inj hsym).symm
                have hq4 : q ≠ b := fun hq => by rw [hq, s.symm _ _ hb] at hsym; exact h2 (Option.some.inj hsym).symm
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, hq1, hq2, hq3, hq4, hpq⟩)))
      rcases extract u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4, huv'⟩
      · subst u; subst v; omega
      · subst u; subst v; omega
      · subst u; subst v
        rcases extract c d hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, hcd'⟩
        · subst c; subst d; have hne_b : i1.val ≠ b.val := fun h => hdist.2.1 (Fin.ext h).symm; omega
        · subst c; subst d; have hne_a : i.val ≠ a.val := fun h => hdist.1 (Fin.ext h).symm; omega
        · subst c; subst d; omega
        · subst c; subst d; omega
        · have hia_ne : i.val ≠ a.val := fun h => hdist.1 (Fin.ext h).symm
          have hia_sym := s.symm _ _ ha
          have hi1b_sym := s.symm _ _ hb
          rcases Nat.lt_trichotomy i.val a.val with hia | hia | hai
          · have hi1a : i1.val < a.val := by have : i1.val ≠ a.val := fun h => hne (Fin.ext h).symm; omega
            have hnc := s.noncross i a i1 b ha hb (Nat.lt_succ_self i.val) hi1a; omega
          · exact absurd hia hia_ne
          · rcases Nat.lt_trichotomy i.val b.val with hib | hib | hbi
            · rcases Nat.lt_trichotomy c.val i.val with hci | hci | hic
              · have hnc := s.noncross a i c d hia_sym hcd' huc hci
                exact ⟨hnc.1, Nat.lt_trans hnc.2 hib⟩
              · exact absurd (Fin.ext hci) hc1
              · have hi1c : i1.val < c.val := by have : c.val ≠ i1.val := fun h => hc2 (Fin.ext h); omega
                have hnc := s.noncross i1 b c d hb hcd' hi1c hcv
                exact ⟨Nat.lt_trans (Nat.lt_trans hai (Nat.lt_succ_self i.val)) hnc.1, hnc.2⟩
            · exact absurd (Fin.ext hib).symm hdist.2.2.1
            · have hnc := s.noncross a i b i1 hia_sym hi1b_sym (Nat.lt_trans huc hcv) hbi; omega
      · subst u; subst v
        rcases extract c d hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, hcd'⟩
        · subst c; subst d; have : i1.val ≠ a.val := fun h => hne (Fin.ext h).symm; omega
        · subst c; subst d; have : i.val ≠ b.val := fun h => hdist.2.2.1 (Fin.ext h).symm; omega
        · subst c; subst d; omega
        · subst c; subst d; omega
        · have hia_sym := s.symm _ _ ha
          have hi1b_sym := s.symm _ _ hb
          rcases Nat.lt_trichotomy i.val b.val with hib | hib | hbi
          · have hnc1 := s.noncross i a c d ha hcd' (Nat.lt_trans hib huc) hcv
            rcases Nat.lt_trichotomy d.val b.val with hdb | hdb | hbd
            · have hi1d : i1.val < d.val := by have : d.val ≠ i1.val := fun h => hd2 (Fin.ext h); omega
              have hnc2 := s.noncross i1 b d c hb (s.symm _ _ hcd') hi1d hdb; omega
            · exact absurd (Fin.ext hdb) hd4
            · exact ⟨hbd, hnc1.2⟩
          · exact absurd (Fin.ext hib).symm hdist.2.2.1
          · rcases Nat.lt_trichotomy i.val a.val with hia | hia | hai
            · have hnc := s.noncross b i1 i a hi1b_sym ha hbi (Nat.lt_succ_self i.val); omega
            · exact absurd (Fin.ext hia).symm hdist.1
            · have hnc1 := s.noncross b i1 c d hi1b_sym hcd' huc (Nat.lt_trans hcv (Nat.lt_trans hai (Nat.lt_succ_self i.val)))
              rcases Nat.lt_trichotomy d.val a.val with hda | hda | had
              · exact ⟨hnc1.1, hda⟩
              · exact absurd (Fin.ext hda) hd3
              · have hdi : d.val < i.val := by have : d.val ≠ i.val := fun h => hd1 (Fin.ext h); omega
                have hnc2 := s.noncross a i d c hia_sym (s.symm _ _ hcd') had hdi; omega
      · rcases extract c d hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, hcd'⟩
        · subst c; subst d; have : i1.val ≠ v.val := fun h => hv2 (Fin.ext h).symm; omega
        · subst c; subst d; have : u.val ≠ i.val := fun h => hu1 (Fin.ext h); omega
        · subst c; subst d
          have h1 := s.noncross u v a i huv' (s.symm _ _ ha) huc hcv
          have hi1v : i1.val < v.val := by have : i1.val ≠ v.val := fun h => hv2 (Fin.ext h).symm; omega
          exact s.noncross u v i1 b huv' hb (Nat.lt_trans h1.1 (Nat.lt_succ_self i.val)) hi1v
        · subst c; subst d
          have h1 := s.noncross u v b i1 huv' (s.symm _ _ hb) huc hcv
          have hui : u.val < i.val := by have : u.val ≠ i.val := fun h => hu1 (Fin.ext h); omega
          exact s.noncross u v i a huv' ha hui (Nat.lt_trans (Nat.lt_succ_self i.val) h1.2)
        · exact s.noncross u v c d huv' hcd' huc hcv
    unshaded := fun u v c huv huc hcv => by
      have hi1_val : i1.val = i.val + 1 := rfl
      have extract_uv : (u = i ∧ v = i1) ∨ (u = i1 ∧ v = i) ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨
          (u ≠ i ∧ u ≠ i1 ∧ u ≠ a ∧ u ≠ b ∧ s.partner u = some v) := by
        by_cases h1 : u = i
        · rw [ite_eq_left h1] at huv; exact Or.inl ⟨h1, (Option.some.inj huv).symm⟩
        · by_cases h2 : u = i1
          · rw [ite_eq_right h1, ite_eq_left h2] at huv; exact Or.inr (Or.inl ⟨h2, (Option.some.inj huv).symm⟩)
          · by_cases h3 : u = a
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at huv; exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj huv).symm⟩))
            · by_cases h4 : u = b
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at huv; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, (Option.some.inj huv).symm⟩)))
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at huv; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, huv⟩)))
      by_cases hc1 : c = i
      · rw [ite_eq_left hc1]; intro h; cases h
      · by_cases hc2 : c = i1
        · rw [ite_eq_right hc1, ite_eq_left hc2]; intro h; cases h
        · by_cases hc3 : c = a
          · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3]; intro h; cases h
          · by_cases hc4 : c = b
            · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4]; intro h; cases h
            · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4]
              rcases extract_uv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨_, _, _, _, huv'⟩
              · subst u; subst v; omega
              · subst u; subst v; omega
              · subst u; subst v
                have hia_sym := s.symm _ _ ha
                have hi1b_sym := s.symm _ _ hb
                rcases Nat.lt_trichotomy i.val a.val with hia | hia | hai
                · have hi1a : i1.val < a.val := by have : i1.val ≠ a.val := fun h => hne (Fin.ext h).symm; omega
                  have hnc := s.noncross i a i1 b ha hb (Nat.lt_succ_self i.val) hi1a; omega
                · exact absurd (Fin.ext hia).symm hdist.1
                · rcases Nat.lt_trichotomy i.val b.val with hib | hib | hbi
                  · rcases Nat.lt_trichotomy c.val i.val with hci | hci | hic
                    · exact s.unshaded a i c hia_sym huc hci
                    · exact absurd (Fin.ext hci) hc1
                    · have hi1c : i1.val < c.val := by have : c.val ≠ i1.val := fun h => hc2 (Fin.ext h); omega
                      exact s.unshaded i1 b c hb hi1c hcv
                  · exact absurd (Fin.ext hib).symm hdist.2.2.1
                  · have hnc := s.noncross a i b i1 hia_sym hi1b_sym (Nat.lt_trans huc hcv) hbi; omega
              · subst u; subst v
                have hi1b_sym := s.symm _ _ hb
                rcases Nat.lt_trichotomy i.val b.val with hib | hib | hbi
                · exact s.unshaded i a c ha (Nat.lt_trans hib huc) hcv
                · exact absurd (Fin.ext hib).symm hdist.2.2.1
                · rcases Nat.lt_trichotomy i.val a.val with hia | hia | hai
                  · have hnc := s.noncross b i1 i a hi1b_sym ha hbi (Nat.lt_succ_self i.val); omega
                  · exact absurd (Fin.ext hia).symm hdist.1
                  · exact s.unshaded b i1 c hi1b_sym huc (Nat.lt_trans hcv (Nat.lt_trans hai (Nat.lt_succ_self i.val)))
              · exact s.unshaded u v c huv' huc hcv
  }

abbrev LC (N : Nat) := List (Int × LinkState N)

def evalLC {N : Nat} (L : LinkState N → Int) : LC N → Int
  | [] => 0
  | (c, s) :: rest => c * L s + evalLC L rest

def scaleLC {N : Nat} (k : Int) : LC N → LC N
  | [] => []
  | (c, s) :: rest => (k * c, s) :: scaleLC k rest

def bindLC {N : Nat} (op : LinkState N → LC N) : LC N → LC N
  | [] => []
  | (c, s) :: rest => scaleLC c (op s) ++ bindLC op rest

theorem evalLC_append {N : Nat} (L : LinkState N → Int) (u v : LC N) :
    evalLC L (u ++ v) = evalLC L u + evalLC L v := by
  induction u with
  | nil => simp [evalLC]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [List.cons_append, evalLC, ih]
    omega

theorem evalLC_scaleLC {N : Nat} (L : LinkState N → Int) (k : Int) (u : LC N) :
    evalLC L (scaleLC k u) = k * evalLC L u := by
  induction u with
  | nil => simp [scaleLC, evalLC]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [scaleLC, evalLC, ih]
    rw [Int.mul_add, Int.mul_assoc]

theorem evalLC_bindLC {N : Nat} (L : LinkState N → Int) (op : LinkState N → LC N) (u : LC N) :
    evalLC L (bindLC op u) = evalLC (fun s => evalLC L (op s)) u := by
  induction u with
  | nil => simp [bindLC, evalLC]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [bindLC, evalLC_append, evalLC_scaleLC, evalLC, ih]

def coeffLC {N : Nat} (u : LC N) (t : LinkState N) : Int :=
  evalLC (fun s => if s = t then 1 else 0) u

def EqLC {N : Nat} (u v : LC N) : Prop :=
  ∀ t : LinkState N, coeffLC u t = coeffLC v t

theorem EqLC.refl {N : Nat} (u : LC N) : EqLC u u := fun _ => rfl
theorem EqLC.symm {N : Nat} {u v : LC N} (h : EqLC u v) : EqLC v u := fun t => (h t).symm
theorem EqLC.trans {N : Nat} {u v w : LC N} (h1 : EqLC u v) (h2 : EqLC v w) : EqLC u w :=
  fun t => (h1 t).trans (h2 t)

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedupList xs then dedupList xs else x :: dedupList xs

theorem mem_dedupList {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x : α}, x ∈ dedupList l ↔ x ∈ l
  | [], _ => by simp [dedupList]
  | a :: tl, x => by
    dsimp only [dedupList]
    by_cases h : a ∈ dedupList tl
    · simp only [h, ite_true, mem_dedupList (l := tl), List.mem_cons]
      exact ⟨fun hx => Or.inr hx, fun hx => hx.elim (fun he => he ▸ (mem_dedupList (l := tl) (x := a)).mp h) id⟩
    · simp only [h, ite_false, List.mem_cons, mem_dedupList (l := tl)]

theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    dsimp only [dedupList]
    by_cases h : a ∈ dedupList tl
    · simp only [h, ite_true]; exact ih
    · simp only [h, ite_false]; exact (List.nodup_cons).mpr ⟨h, ih⟩

theorem evalLC_eq_of_EqLC {N : Nat} (L : LinkState N → Int) {u v : LC N} (h : EqLC u v) :
    evalLC L u = evalLC L v := by
  -- Express `evalLC L w` over unique keys `(u.map Prod.snd ++ v.map Prod.snd).eraseDups`!
  have hcollect : ∀ (keys : List (LinkState N)) (w : LC N),
      keys.Nodup → (∀ p ∈ w, p.2 ∈ keys) →
      evalLC L w = keys.foldl (fun acc s => acc + coeffLC w s * L s) 0 := by
    intro keys w hnd hcov
    induction keys generalizing w with
    | nil =>
      cases w with
      | nil => rfl
      | cons hd _ => exact absurd (hcov hd List.mem_cons_self) (by simp)
    | cons k ks ihk =>
      rw [List.nodup_cons] at hnd
      let w_eq := w.filter (fun p => decide (p.2 = k))
      let w_ne := w.filter (fun p => !decide (p.2 = k))
      have hsplit_eval : ∀ (F : LinkState N → Int) (z : LC N),
          evalLC F z = evalLC F (z.filter (fun p => decide (p.2 = k))) +
                       evalLC F (z.filter (fun p => !decide (p.2 = k))) := by
        intro F z
        induction z with
        | nil => simp [evalLC]
        | cons p rest ihz =>
          rcases p with ⟨c, s⟩
          by_cases hsk : s = k <;> simp [hsk, evalLC, ihz] <;> omega
      have heq_part : evalLC L w_eq = coeffLC w k * L k := by
        have h1 : ∀ (z : LC N), evalLC L (z.filter (fun p => decide (p.2 = k))) =
            coeffLC z k * L k := by
          intro z
          induction z with
          | nil => simp [evalLC, coeffLC]
          | cons p rest ihz =>
            rcases p with ⟨c, s⟩
            by_cases hsk : s = k
            · subst hsk; simp only [List.filter_cons, decide_true, evalLC, coeffLC, ite_true, ihz]
              rw [Int.mul_one, Int.add_mul]
            · simp [hsk, evalLC, coeffLC, ihz]
        exact h1 w
      have hcov_ne : ∀ p ∈ w_ne, p.2 ∈ ks := by
        intro p hp
        rw [List.mem_filter] at hp
        cases hcov p hp.1 with
        | head => simp at hp
        | tail _ hks => exact hks
      have hcoeff_ne : ∀ s ∈ ks, coeffLC w_ne s = coeffLC w s := by
        intro s hs
        have hsk : s ≠ k := fun heq => hnd.1 (heq ▸ hs)
        have h2 : ∀ (z : LC N), coeffLC (z.filter (fun p => !decide (p.2 = k))) s = coeffLC z s := by
          intro z
          induction z with
          | nil => rfl
          | cons p rest ihz =>
            rcases p with ⟨c, r⟩
            by_cases hrk : r = k
            · have hf : (!decide (r = k)) = false := by simp [hrk]
              simp only [List.filter_cons, hf, Bool.false_eq_true, ite_false, ihz]
              subst r
              simp only [coeffLC, evalLC, ite_eq_right (Ne.symm hsk), Int.mul_zero, Int.zero_add]
            · have hf : (!decide (r = k)) = true := by simp [hrk]
              rw [List.filter_cons, ite_eq_left hf]
              change c * (if r = s then 1 else 0) + coeffLC (rest.filter (fun p => !decide (p.2 = k))) s =
                c * (if r = s then 1 else 0) + coeffLC rest s
              rw [ihz]
        exact h2 w
      have hfold_shift : ∀ (f : LinkState N → Int) (l : List (LinkState N)) (init : Int),
          l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
        intro f l
        induction l with
        | nil => intro init; simp
        | cons a tl ihl =>
          intro init; simp only [List.foldl_cons, Int.zero_add]
          rw [ihl (init + f a), ihl (f a), Int.add_assoc]
      have hfold_congr : ∀ (f g : LinkState N → Int) (l : List (LinkState N)),
          (∀ x ∈ l, f x = g x) →
          l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
        intro f g l hfg
        induction l with
        | nil => rfl
        | cons a tl ihl =>
          simp only [List.foldl_cons, Int.zero_add]
          rw [hfold_shift f tl (f a), hfold_shift g tl (g a), hfg a List.mem_cons_self,
              ihl (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
      simp only [List.foldl_cons, Int.zero_add]
      rw [hfold_shift _ ks (coeffLC w k * L k), hsplit_eval L w, heq_part, ihk w_ne hnd.2 hcov_ne]
      congr 1
      exact hfold_congr _ _ ks (fun s hs => by rw [hcoeff_ne s hs])
  let keys := dedupList (u.map Prod.snd ++ v.map Prod.snd)
  have hnd : keys.Nodup := nodup_dedupList _
  have hcovu : ∀ p ∈ u, p.2 ∈ keys := fun p hp => by
    rw [mem_dedupList, List.mem_append]; exact Or.inl (List.mem_map_of_mem hp)
  have hcovv : ∀ p ∈ v, p.2 ∈ keys := fun p hp => by
    rw [mem_dedupList, List.mem_append]; exact Or.inr (List.mem_map_of_mem hp)
  rw [hcollect keys u hnd hcovu, hcollect keys v hnd hcovv]
  have hfold_shift : ∀ (f : LinkState N → Int) (l : List (LinkState N)) (init : Int),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
    intro f l
    induction l with
    | nil => intro init; simp
    | cons a tl ihl =>
      intro init; simp only [List.foldl_cons, Int.zero_add]
      rw [ihl (init + f a), ihl (f a), Int.add_assoc]
  have hfold_congr : ∀ (f g : LinkState N → Int) (l : List (LinkState N)),
      (∀ x ∈ l, f x = g x) →
      l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
    intro f g l hfg
    induction l with
    | nil => rfl
    | cons a tl ihl =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [hfold_shift f tl (f a), hfold_shift g tl (g a), hfg a List.mem_cons_self,
          ihl (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
  exact hfold_congr _ _ keys (fun s _ => by rw [h s])

theorem bindLC_congr_arg {N : Nat} (op : LinkState N → LC N) {u v : LC N} (h : EqLC u v) :
    EqLC (bindLC op u) (bindLC op v) := by
  intro t
  unfold coeffLC
  rw [evalLC_bindLC, evalLC_bindLC]
  exact evalLC_eq_of_EqLC _ h

theorem bindLC_congr_op {N : Nat} {op₁ op₂ : LinkState N → LC N}
    (h : ∀ s, EqLC (op₁ s) (op₂ s)) (u : LC N) :
    EqLC (bindLC op₁ u) (bindLC op₂ u) := by
  intro t
  unfold coeffLC
  rw [evalLC_bindLC, evalLC_bindLC]
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLC]
    have hs : evalLC (fun r => if r = t then 1 else 0) (op₁ s) =
        evalLC (fun r => if r = t then 1 else 0) (op₂ s) := h s t
    rw [hs, ih]

def tlGen {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) : LC N :=
  let fi : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin N := ⟨i + 1, hi⟩
  match h1 : s.partner fi, h2 : s.partner fi1 with
  | none, none => []
  | none, some b => [(1, rewireLeftDefect s fi b hi h1 h2)]
  | some a, none => [(1, rewireRightDefect s fi a hi h1 h2)]
  | some a, some b =>
    if hne : a = fi1 then [(v, s)]
    else [(1, rewireTwoArcs s fi a b hi h1 h2 hne)]

def onePlusTL {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) : LC N :=
  (1, s) :: tlGen i hi v s

/-- `A(v) = ∏_{m=0}^{Ly-1} (I + U_{2m+1}(v))` (0-indexed `1, 3, ..., 2*Ly-1`). -/
def tlEvenProdAux (Ly : Nat) (v : Int) : (m : Nat) → (hm : m ≤ Ly) → LC (2 * Ly + 1) → LC (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hi : (2 * m + 1) + 1 < 2 * Ly + 1 := by omega
    bindLC (onePlusTL (2 * m + 1) hi v) (tlEvenProdAux Ly v m (Nat.le_of_succ_le hm) u)

def tlEvenProd (Ly : Nat) (v : Int) (u : LC (2 * Ly + 1)) : LC (2 * Ly + 1) :=
  tlEvenProdAux Ly v Ly (Nat.le_refl Ly) u

/-- `B(v) = ∏_{m=0}^{Ly-1} (I + U_{2*(Ly-1-m)}(v))` (same commuting product over even `0, 2, ..., 2*Ly-2`). -/
def tlOddProdAux (Ly : Nat) (v : Int) : (m : Nat) → (hm : m ≤ Ly) → LC (2 * Ly + 1) → LC (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hi : (2 * (Ly - 1 - m)) + 1 < 2 * Ly + 1 := by omega
    bindLC (onePlusTL (2 * (Ly - 1 - m)) hi v) (tlOddProdAux Ly v m (Nat.le_of_succ_le hm) u)

def tlOddProd (Ly : Nat) (v : Int) (u : LC (2 * Ly + 1)) : LC (2 * Ly + 1) :=
  tlOddProdAux Ly v Ly (Nat.le_refl Ly) u

/-- Normalized CDBC transfer matrix `T_{Ly}(v) = A(v) B(v)` on `W_{2*Ly+1}(v)`. -/
def transferMat (Ly : Nat) (v : Int) (u : LC (2 * Ly + 1)) : LC (2 * Ly + 1) :=
  tlEvenProd Ly v (tlOddProd Ly v u)

theorem tlGen_none_none {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none)
    (h2 : s.partner ⟨i + 1, hi⟩ = none) :
    tlGen i hi v s = [] := by
  unfold tlGen; dsimp only
  split
  · rfl
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1

theorem tlGen_none_some {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) (b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none)
    (h2 : s.partner ⟨i + 1, hi⟩ = some b) :
    tlGen i hi v s = [(1, rewireLeftDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ b hi h1 h2)] := by
  unfold tlGen; dsimp only
  split
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i _ heq2; cases Option.some.inj (heq2.symm.trans h2); rfl
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1

theorem tlGen_some_none {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) (a : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a)
    (h2 : s.partner ⟨i + 1, hi⟩ = none) :
    tlGen i hi v s = [(1, rewireRightDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ a hi h1 h2)] := by
  unfold tlGen; dsimp only
  split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; cases Option.some.inj (heq1.symm.trans h1); rfl
  · rename_i _ heq2; rw [h2] at heq2; cases heq2

theorem tlGen_some_some_eq {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) (a b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a)
    (h2 : s.partner ⟨i + 1, hi⟩ = some b)
    (heq : a = ⟨i + 1, hi⟩) :
    tlGen i hi v s = [(v, s)] := by
  unfold tlGen; dsimp only
  split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 _
    have ha : _ = a := Option.some.inj (heq1.symm.trans h1)
    rw [dite_eq_left (ha.trans heq)]

theorem tlGen_some_some_ne {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) (a b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a)
    (h2 : s.partner ⟨i + 1, hi⟩ = some b)
    (hne : a ≠ ⟨i + 1, hi⟩) :
    tlGen i hi v s = [(1, rewireTwoArcs s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi h1 h2 hne)] := by
  unfold tlGen; dsimp only
  split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 heq2
    cases Option.some.inj (heq1.symm.trans h1)
    cases Option.some.inj (heq2.symm.trans h2)
    rw [dite_eq_right hne]

-- ============================================================================
-- Section 3: Strand-Reversal Involution R & Half-Step Factorization T = H^2
-- ============================================================================

def revFin {N : Nat} (k : Fin N) : Fin N := ⟨N - 1 - k.val, by omega⟩

theorem revFin_revFin {N : Nat} (k : Fin N) : revFin (revFin k) = k := by
  apply Fin.ext; simp only [revFin]; omega

theorem revFin_inj {N : Nat} {a b : Fin N} (h : revFin a = revFin b) : a = b := by
  have := congrArg revFin h
  rw [revFin_revFin, revFin_revFin] at this
  exact this

def revState {N : Nat} (s : LinkState N) : LinkState N where
  partner := fun k => (s.partner (revFin k)).map revFin
  irrefl := fun k h => by
    cases hp : s.partner (revFin k) with
    | none => rw [hp] at h; cases h
    | some j =>
      rw [hp] at h; simp only [Option.map_some] at h
      have hj : revFin j = k := Option.some.inj h
      have : j = revFin k := by rw [← hj, revFin_revFin]
      exact s.irrefl (revFin k) (this ▸ hp)
  symm := fun x y hxy => by
    cases hp : s.partner (revFin x) with
    | none => rw [hp] at hxy; cases hxy
    | some j =>
      rw [hp] at hxy; simp only [Option.map_some] at hxy
      have hy : y = revFin j := (Option.some.inj hxy).symm
      rw [hy, revFin_revFin, s.symm _ _ hp]
      simp only [Option.map_some, revFin_revFin]
  noncross := fun a b c d hab hcd hac hcb => by
    cases hp1 : s.partner (revFin a) with
    | none => rw [hp1] at hab; cases hab
    | some b' =>
      cases hp2 : s.partner (revFin c) with
      | none => rw [hp2] at hcd; cases hcd
      | some d' =>
        rw [hp1] at hab; simp only [Option.map_some] at hab
        rw [hp2] at hcd; simp only [Option.map_some] at hcd
        have hb : b = revFin b' := (Option.some.inj hab).symm
        have hd : d = revFin d' := (Option.some.inj hcd).symm
        have hbv := congrArg Fin.val hb
        have hdv := congrArg Fin.val hd
        simp only [revFin] at hbv hdv
        have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
        have hb'_lt := b'.isLt; have hd'_lt := d'.isLt
        have h1 : b'.val < (revFin c).val := by simp only [revFin]; omega
        have h2 : (revFin c).val < (revFin a).val := by simp only [revFin]; omega
        have hnc := s.noncross b' (revFin a) (revFin c) d' (s.symm _ _ hp1) hp2 h1 h2
        simp only [revFin] at hnc
        omega
  unshaded := fun a b c hab hac hcb => by
    cases hp1 : s.partner (revFin a) with
    | none => rw [hp1] at hab; cases hab
    | some b' =>
      rw [hp1] at hab; simp only [Option.map_some] at hab
      have hb : b = revFin b' := (Option.some.inj hab).symm
      have hbv := congrArg Fin.val hb
      simp only [revFin] at hbv
      have h1 : b'.val < (revFin c).val := by simp only [revFin]; omega
      have h2 : (revFin c).val < (revFin a).val := by simp only [revFin]; omega
      have hne := s.unshaded b' (revFin a) (revFin c) (s.symm _ _ hp1) h1 h2
      intro hnone
      cases hp2 : s.partner (revFin c) with
      | none => exact hne hp2
      | some w => rw [hp2] at hnone; cases hnone

theorem revState_revState {N : Nat} (s : LinkState N) : revState (revState s) = s := by
  apply LinkState.ext; funext k
  simp only [revState, revFin_revFin]
  cases s.partner k with
  | none => rfl
  | some j => simp only [Option.map_some, revFin_revFin]

def revLC {N : Nat} (u : LC N) : LC N :=
  bindLC (fun s => [(1, revState s)]) u

/-- Half-step transfer operator `H_{Ly}(v) = A(v) ∘ R`. -/
def halfStep (Ly : Nat) (v : Int) (u : LC (2 * Ly + 1)) : LC (2 * Ly + 1) :=
  tlEvenProd Ly v (revLC u)

theorem evalLC_revLC {N : Nat} (L : LinkState N → Int) (u : LC N) :
    evalLC L (revLC u) = evalLC (fun s => L (revState s)) u := by
  unfold revLC
  rw [evalLC_bindLC]
  congr 1
  funext s
  simp [evalLC]

theorem revLC_revLC {N : Nat} (u : LC N) : EqLC (revLC (revLC u)) u := by
  intro t
  unfold coeffLC
  rw [evalLC_revLC, evalLC_revLC]
  simp only [revState_revState]

theorem revLC_bindLC {N : Nat} (op : LinkState N → LC N) (u : LC N) :
    EqLC (revLC (bindLC op u)) (bindLC (fun s => revLC (op s)) u) := by
  intro t
  unfold coeffLC
  rw [evalLC_revLC, evalLC_bindLC, evalLC_bindLC]
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLC]
    rw [evalLC_revLC, ih]

theorem rev_conj_tlGen {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) :
    let j := N - 2 - i
    have hj : j + 1 < N := by omega
    EqLC (revLC (tlGen i hi v s)) (tlGen j hj v (revState s)) := by
  intro j hj t
  have hj_def : j = N - 2 - i := rfl
  unfold coeffLC
  rw [evalLC_revLC]
  have hrev_i : revFin (⟨j + 1, hj⟩ : Fin N) = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    apply Fin.ext; simp only [revFin, hj_def]; omega
  have hrev_i1 : revFin (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin N) = ⟨i + 1, hi⟩ := by
    apply Fin.ext; simp only [revFin, hj_def]; omega
  have hp_j : (revState s).partner ⟨j, Nat.lt_of_succ_lt hj⟩ =
      (s.partner ⟨i + 1, hi⟩).map revFin := by simp only [revState, hrev_i1]
  have hp_j1 : (revState s).partner ⟨j + 1, hj⟩ =
      (s.partner ⟨i, Nat.lt_of_succ_lt hi⟩).map revFin := by simp only [revState, hrev_i]
  cases hpi : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ with
  | none =>
    cases hpi1 : s.partner ⟨i + 1, hi⟩ with
    | none =>
      rw [tlGen_none_none i hi v s hpi hpi1]
      rw [tlGen_none_none j hj v (revState s) (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl)]
      rfl
    | some b =>
      rw [tlGen_none_some i hi v s b hpi hpi1]
      rw [tlGen_some_none j hj v (revState s) (revFin b) (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl)]
      simp only [evalLC, Int.one_mul, Int.add_zero]
      have heq : revState (rewireLeftDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ b hi hpi hpi1) =
          rewireRightDefect (revState s) ⟨j, Nat.lt_of_succ_lt hj⟩ (revFin b) hj
            (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl) := by
        apply LinkState.ext; funext k
        simp only [revState, rewireLeftDefect, rewireRightDefect]
        by_cases hk1 : k = ⟨j, Nat.lt_of_succ_lt hj⟩
        · subst hk1; rw [hrev_i1]
          have hne : (⟨i + 1, hi⟩ : Fin N) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl, Option.map_some]
          apply congrArg some; apply Fin.ext; simp only [revFin, hj_def]; omega
        · by_cases hk2 : k = ⟨j + 1, hj⟩
          · subst hk2; rw [hrev_i]
            rw [ite_eq_left rfl, ite_eq_right hk1, ite_eq_left rfl, Option.map_some]
            apply congrArg some; apply Fin.ext; simp only [revFin, hj_def]; omega
          · by_cases hk3 : k = revFin b
            · subst hk3; rw [revFin_revFin]
              have hb1 : b ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => hk2 (by rw [h, ← hrev_i, revFin_revFin])
              have hb2 : b ≠ ⟨i + 1, hi⟩ := fun h => s.irrefl _ (h ▸ hpi1)
              rw [ite_eq_right hb1, ite_eq_right hb2, ite_eq_left rfl, ite_eq_right hk1, ite_eq_right hk2, ite_eq_left rfl, Option.map_none]
            · have hr1 : revFin k ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => hk2 (revFin_inj (h.trans hrev_i.symm))
              have hr2 : revFin k ≠ ⟨i + 1, hi⟩ := fun h => hk1 (revFin_inj (h.trans hrev_i1.symm))
              have hr3 : revFin k ≠ b := fun h => hk3 (revFin_inj (h.trans (revFin_revFin b).symm))
              rw [ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
      rw [heq]
  | some a =>
    cases hpi1 : s.partner ⟨i + 1, hi⟩ with
    | none =>
      rw [tlGen_some_none i hi v s a hpi hpi1]
      rw [tlGen_none_some j hj v (revState s) (revFin a) (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl)]
      simp only [evalLC, Int.one_mul, Int.add_zero]
      have heq : revState (rewireRightDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ a hi hpi hpi1) =
          rewireLeftDefect (revState s) ⟨j, Nat.lt_of_succ_lt hj⟩ (revFin a) hj
            (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl) := by
        apply LinkState.ext; funext k
        simp only [revState, rewireRightDefect, rewireLeftDefect]
        by_cases hk1 : k = ⟨j, Nat.lt_of_succ_lt hj⟩
        · subst hk1; rw [hrev_i1]
          have hne : (⟨i + 1, hi⟩ : Fin N) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl, Option.map_some]
          apply congrArg some; apply Fin.ext; simp only [revFin, hj_def]; omega
        · by_cases hk2 : k = ⟨j + 1, hj⟩
          · subst hk2; rw [hrev_i]
            rw [ite_eq_left rfl, ite_eq_right hk1, ite_eq_left rfl, Option.map_some]
            apply congrArg some; apply Fin.ext; simp only [revFin, hj_def]; omega
          · by_cases hk3 : k = revFin a
            · subst hk3; rw [revFin_revFin]
              have ha1 : a ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => s.irrefl _ (h ▸ hpi)
              have ha2 : a ≠ ⟨i + 1, hi⟩ := fun h => hk1 (revFin_inj (by rw [revFin_revFin, h, hrev_i1]))
              rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_left rfl, ite_eq_right hk1, ite_eq_right hk2, ite_eq_left rfl, Option.map_none]
            · have hr1 : revFin k ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => hk2 (revFin_inj (h.trans hrev_i.symm))
              have hr2 : revFin k ≠ ⟨i + 1, hi⟩ := fun h => hk1 (revFin_inj (h.trans hrev_i1.symm))
              have hr3 : revFin k ≠ a := fun h => hk3 (revFin_inj (h.trans (revFin_revFin a).symm))
              rw [ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
      rw [heq]
    | some b =>
      by_cases hab : a = ⟨i + 1, hi⟩
      · have hbi : b = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
          have hs := s.symm _ _ (hab ▸ hpi)
          rw [hpi1] at hs; exact Option.some.inj hs
        have hrb : revFin b = ⟨j + 1, hj⟩ := by rw [hbi, ← hrev_i, revFin_revFin]
        rw [tlGen_some_some_eq i hi v s a b hpi hpi1 hab]
        rw [tlGen_some_some_eq j hj v (revState s) (revFin b) (revFin a)
          (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl) hrb]
        simp only [evalLC]
      · have hrb : revFin b ≠ ⟨j + 1, hj⟩ := fun h => by
          have hb' : b = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
            have := congrArg revFin h; rw [revFin_revFin, hrev_i] at this; exact this
          have hs := s.symm _ _ (hb' ▸ hpi1)
          rw [hpi] at hs
          exact hab (Option.some.inj hs)
        rw [tlGen_some_some_ne i hi v s a b hpi hpi1 hab]
        rw [tlGen_some_some_ne j hj v (revState s) (revFin b) (revFin a)
          (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl) hrb]
        simp only [evalLC, Int.one_mul, Int.add_zero]
        have heq : revState (rewireTwoArcs s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi hpi hpi1 hab) =
            rewireTwoArcs (revState s) ⟨j, Nat.lt_of_succ_lt hj⟩ (revFin b) (revFin a) hj
              (by rw [hp_j, hpi1]; rfl) (by rw [hp_j1, hpi]; rfl) hrb := by
          apply LinkState.ext; funext k
          simp only [revState, rewireTwoArcs]
          by_cases hk1 : k = ⟨j, Nat.lt_of_succ_lt hj⟩
          · subst hk1; rw [hrev_i1]
            have hne : (⟨i + 1, hi⟩ : Fin N) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp only at hv; omega
            rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl, Option.map_some]
            apply congrArg some; apply Fin.ext; simp only [revFin, hj_def]; omega
          · by_cases hk2 : k = ⟨j + 1, hj⟩
            · subst hk2; rw [hrev_i]
              rw [ite_eq_left rfl, ite_eq_right hk1, ite_eq_left rfl, Option.map_some]
              apply congrArg some; apply Fin.ext; simp only [revFin, hj_def]; omega
            · by_cases hk3 : k = revFin b
              · subst hk3; rw [revFin_revFin]
                have hd := two_arcs_distinct s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi hpi hpi1 hab
                rw [ite_eq_right hd.2.2.1, ite_eq_right hd.2.1, ite_eq_right (Ne.symm hd.2.2.2), ite_eq_left rfl,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_left rfl, Option.map_some]
              · by_cases hk4 : k = revFin a
                · subst hk4; rw [revFin_revFin]
                  have hd := two_arcs_distinct s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi hpi hpi1 hab
                  rw [ite_eq_right hd.1, ite_eq_right hab, ite_eq_left rfl,
                      ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left rfl, Option.map_some]
                · have hr1 : revFin k ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => hk2 (revFin_inj (h.trans hrev_i.symm))
                  have hr2 : revFin k ≠ ⟨i + 1, hi⟩ := fun h => hk1 (revFin_inj (h.trans hrev_i1.symm))
                  have hr3 : revFin k ≠ a := fun h => hk4 (revFin_inj (h.trans (revFin_revFin a).symm))
                  have hr4 : revFin k ≠ b := fun h => hk3 (revFin_inj (h.trans (revFin_revFin b).symm))
                  rw [ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4,
                      ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right hk4]
        rw [heq]

theorem rev_conj_onePlusTL {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) :
    let j := N - 2 - i
    have hj : j + 1 < N := by omega
    EqLC (revLC (onePlusTL i hi v s)) (onePlusTL j hj v (revState s)) := by
  intro j hj t
  unfold onePlusTL
  have h1 := rev_conj_tlGen i hi v s t
  unfold coeffLC at h1 ⊢
  rw [evalLC_revLC] at h1 ⊢
  simp only [evalLC, Int.one_mul] at h1 ⊢
  rw [h1]

theorem rev_conj_evenProd (Ly : Nat) (v : Int) (u : LC (2 * Ly + 1)) :
    EqLC (revLC (tlEvenProd Ly v (revLC u))) (tlOddProd Ly v u) := by
  unfold tlEvenProd tlOddProd
  have hgen : ∀ m (hm : m ≤ Ly),
      EqLC (revLC (tlEvenProdAux Ly v m hm (revLC u))) (tlOddProdAux Ly v m hm u) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact revLC_revLC u
    | succ m ih =>
      intro hm
      simp only [tlEvenProdAux, tlOddProdAux]
      have hidx : (2 * Ly + 1) - 2 - (2 * m + 1) = 2 * (Ly - 1 - m) := by omega
      have h1 := revLC_bindLC (onePlusTL (2 * m + 1) (by omega) v)
        (tlEvenProdAux Ly v m (Nat.le_of_succ_le hm) (revLC u))
      have h2 := bindLC_congr_op (fun s => rev_conj_onePlusTL (2 * m + 1) (by omega) v s)
        (tlEvenProdAux Ly v m (Nat.le_of_succ_le hm) (revLC u))
      have h3 : ∀ (w : LC (2 * Ly + 1)),
          EqLC (bindLC (fun s => onePlusTL (2 * Ly + 1 - 2 - (2 * m + 1)) (by omega) v (revState s)) w)
               (bindLC (onePlusTL (2 * (Ly - 1 - m)) (by omega) v) (revLC w)) := by
        intro w t
        unfold coeffLC
        rw [evalLC_bindLC, evalLC_bindLC, evalLC_revLC]
        congr 1
        funext s
        have h1p_eq : ∀ {a b : Nat} (ha : a + 1 < 2 * Ly + 1) (hb : b + 1 < 2 * Ly + 1),
            a = b → onePlusTL a ha v (revState s) = onePlusTL b hb v (revState s) := by
          intro a b ha hb hab; subst hab; rfl
        exact congrArg (evalLC (fun r => if r = t then 1 else 0)) (h1p_eq _ _ hidx)
      have h4 := bindLC_congr_arg (onePlusTL (2 * (Ly - 1 - m)) (by omega) v) (ih (Nat.le_of_succ_le hm))
      exact (h1.trans h2).trans ((h3 _).trans h4)
  exact hgen Ly (Nat.le_refl Ly)

theorem tlEvenProd_congr (Ly : Nat) (v : Int) {u w : LC (2 * Ly + 1)} (h : EqLC u w) :
    EqLC (tlEvenProd Ly v u) (tlEvenProd Ly v w) := by
  unfold tlEvenProd
  have hgen : ∀ m (hm : m ≤ Ly), EqLC (tlEvenProdAux Ly v m hm u) (tlEvenProdAux Ly v m hm w) := by
    intro m
    induction m with
    | zero => intro _; exact h
    | succ m ih =>
      intro hm
      exact bindLC_congr_arg _ (ih (Nat.le_of_succ_le hm))
  exact hgen Ly (Nat.le_refl Ly)

/-- **Half-Step Reflection-Square Factorization (`T(v) = H(v)^2`)** for ALL `Ly ≥ 1` and `v : Int`. -/
theorem transfer_eq_halfStep_sq (Ly : Nat) (v : Int) (u : LC (2 * Ly + 1)) :
    EqLC (transferMat Ly v u) (halfStep Ly v (halfStep Ly v u)) := by
  unfold transferMat halfStep
  exact (tlEvenProd_congr Ly v (rev_conj_evenProd Ly v u)).symm

-- ============================================================================
-- Section 4: Spin-1/2 Singlet Intertwiner Φ, Injectivity, and Periodicity at v = -2
-- ============================================================================

def invArcCount {N : Nat} (s : LinkState N) (x : Fin N → Bool) : Nat :=
  (List.finRange N).countP (fun a =>
    match s.partner a with
    | some b => decide (a.val < b.val) && x a
    | none => false)

def validSpin {N : Nat} (s : LinkState N) (x : Fin N → Bool) : Bool :=
  (List.finRange N).all (fun k =>
    match s.partner k with
    | none => !x k
    | some j => x k != x j)

def phi {N : Nat} (s : LinkState N) (x : Fin N → Bool) : Int :=
  if validSpin s x then
    if invArcCount s x % 2 = 0 then 1 else -1
  else 0

def phiLC {N : Nat} (u : LC N) (x : Fin N → Bool) : Int :=
  evalLC (fun s => phi s x) u

def canonBit {N : Nat} (s : LinkState N) (k : Fin N) : Bool :=
  match s.partner k with
  | some a => decide (a.val < k.val)
  | none => false

def foldlSum {α : Type} (f : α → Nat) (l : List α) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

def spinWeight {N : Nat} (x : Fin N → Bool) : Nat :=
  foldlSum (fun k => if x k then k.val else 0) (List.finRange N)

theorem validSpin_iff {N : Nat} (s : LinkState N) (x : Fin N → Bool) :
    validSpin s x = true ↔
      (∀ k, s.partner k = none → x k = false) ∧
      (∀ a b, s.partner a = some b → x a ≠ x b) := by
  unfold validSpin
  rw [List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun a b hab => ?_⟩
    · have hk' := h k (List.mem_finRange k)
      rw [hk] at hk'; cases hx : x k <;> simp_all
    · have ha' := h a (List.mem_finRange a)
      rw [hab] at ha'; cases hxa : x a <;> cases hxb : x b <;> simp_all
  · rintro ⟨hdef, harc⟩ k _
    cases hk : s.partner k with
    | none => rw [hdef k hk]; rfl
    | some j =>
      have hne := harc k j hk
      cases hxk : x k <;> cases hxj : x j <;> simp_all

theorem phi_canonBit {N : Nat} (s : LinkState N) : phi s (canonBit s) = 1 := by
  have hval : validSpin s (canonBit s) = true := by
    rw [validSpin_iff]
    refine ⟨fun k hk => by simp [canonBit, hk], fun a b hab => ?_⟩
    have hsym := s.symm a b hab
    have hne : a.val ≠ b.val := fun h => s.irrefl a (Fin.ext h ▸ hab)
    simp only [canonBit, hab, hsym]
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · have h1 : ¬ (b.val < a.val) := by omega
      simp [hlt, h1]
    · exact absurd heq hne
    · have h1 : ¬ (a.val < b.val) := by omega
      simp [hgt, h1]
  have hcnt : invArcCount s (canonBit s) = 0 := by
    unfold invArcCount
    rw [List.countP_eq_zero]
    intro a _
    cases ha : s.partner a with
    | none => simp
    | some b =>
      simp only [canonBit, ha]
      by_cases hlt : a.val < b.val
      · have hnot : ¬ (b.val < a.val) := by omega
        simp [hlt, hnot]
      · simp [hlt]
  simp [phi, hval, hcnt]

theorem canonBit_injective {N : Nat} {s₁ s₂ : LinkState N}
    (h : canonBit s₁ = canonBit s₂) : s₁ = s₂ := by
  have hspan : ∀ span : Nat, ∀ a b : Fin N, a.val < b.val → b.val - a.val = span →
      (s₁.partner a = some b ↔ s₂.partner a = some b) := by
    intro span
    induction span using Nat.strongRecOn with
    | ind span ih =>
      intro a b hab hdiff
      have half : ∀ (p q : LinkState N), canonBit p = canonBit q →
          (∀ u v : Fin N, u.val < v.val → v.val - u.val < span →
            (p.partner u = some v ↔ q.partner u = some v)) →
          p.partner a = some b → q.partner a = some b := by
        intro p q hpq hih hpab
        have hcb_p : canonBit p b = true := by simp [canonBit, p.symm a b hpab, hab]
        have hcb_q : canonBit q b = true := by rw [← hpq]; exact hcb_p
        cases hqb : q.partner b with
        | none => simp [canonBit, hqb] at hcb_q
        | some a' =>
          simp only [canonBit, hqb, decide_eq_true_eq] at hcb_q
          have hqa' : q.partner a' = some b := q.symm b a' hqb
          rcases Nat.lt_trichotomy a'.val a.val with hlt | heq | hgt
          · have hne := q.unshaded a' b a hqa' hlt hab
            cases hqa : q.partner a with
            | none => exact absurd hqa hne
            | some c =>
              have hnc := q.noncross a' b a c hqa' hqa hlt hab
              have hca_p : canonBit p a = false := by
                have hnot : ¬ (b.val < a.val) := by omega
                simp [canonBit, hpab, hnot]
              have hca_q : canonBit q a = false := by rw [← hpq]; exact hca_p
              simp only [canonBit, hqa, decide_eq_false_iff_not] at hca_q
              have hne_ac : a ≠ c := fun h => q.irrefl a (h ▸ hqa)
              have hac : a.val < c.val := by
                have : c.val ≠ a.val := fun h => hne_ac (Fin.ext h).symm; omega
              have hpac := (hih a c hac (by omega)).mpr hqa
              rw [hpab] at hpac
              have : b.val = c.val := congrArg Fin.val (Option.some.inj hpac)
              omega
          · have : a' = a := Fin.ext heq; rw [← this]; exact hqa'
          · have hne := p.unshaded a b a' hpab hgt hcb_q
            cases hpa' : p.partner a' with
            | none => exact absurd hpa' hne
            | some c =>
              have hnc := p.noncross a b a' c hpab hpa' hgt hcb_q
              have hca'_q : canonBit q a' = false := by
                have hnot : ¬ (b.val < a'.val) := by omega
                simp [canonBit, hqa', hnot]
              have hca'_p : canonBit p a' = false := by rw [hpq]; exact hca'_q
              simp only [canonBit, hpa', decide_eq_false_iff_not] at hca'_p
              have hne_a'c : a' ≠ c := fun h => p.irrefl a' (h ▸ hpa')
              have ha'c : a'.val < c.val := by
                have : c.val ≠ a'.val := fun h => hne_a'c (Fin.ext h).symm; omega
              have hqa'c := (hih a' c ha'c (by omega)).mp hpa'
              rw [hqa'] at hqa'c
              have : b.val = c.val := congrArg Fin.val (Option.some.inj hqa'c)
              omega
      constructor
      · exact half s₁ s₂ h (fun u v huv hlt => ih (v.val - u.val) hlt u v huv rfl)
      · exact half s₂ s₁ h.symm (fun u v huv hlt => (ih (v.val - u.val) hlt u v huv rfl).symm)
  apply LinkState.ext; funext i
  cases h1 : s₁.partner i with
  | none =>
    cases h2 : s₂.partner i with
    | none => rfl
    | some j =>
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · have := (hspan (j.val - i.val) i j hlt rfl).mpr h2; rw [h1] at this; cases this
      · exact absurd (Fin.ext heq ▸ h2) (s₂.irrefl i)
      · have := (hspan (i.val - j.val) j i hgt rfl).mpr (s₂.symm i j h2)
        have h1' := s₁.symm j i this; rw [h1] at h1'; cases h1'
  | some j =>
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact ((hspan (j.val - i.val) i j hlt rfl).mp h1).symm
    · exact absurd (Fin.ext heq ▸ h1) (s₁.irrefl i)
    · have := (hspan (i.val - j.val) j i hgt rfl).mp (s₁.symm i j h1)
      exact (s₂.symm j i this).symm

theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + foldlSum f l := by
  induction l generalizing init with
  | nil => simp [foldlSum]
  | cons a tl ih =>
    simp only [List.foldl_cons, foldlSum]
    rw [ih (init + f a), ih (0 + f a)]
    omega

theorem foldlSum_cons {α : Type} (f : α → Nat) (a : α) (tl : List α) :
    foldlSum f (a :: tl) = f a + foldlSum f tl := by
  unfold foldlSum
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift f tl (f a)

theorem foldlSum_le {α : Type} (f g : α → Nat) (l : List α) (hle : ∀ x ∈ l, f x ≤ g x) :
    foldlSum f l ≤ foldlSum g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    rw [foldlSum_cons, foldlSum_cons]
    exact Nat.add_le_add (hle a List.mem_cons_self) (ih fun x hx => hle x (List.mem_cons_of_mem a hx))

theorem foldlSum_lt_of_exists {α : Type} (f g : α → Nat) (l : List α)
    (hle : ∀ x ∈ l, f x ≤ g x) (hlt : ∃ x ∈ l, f x < g x) :
    foldlSum f l < foldlSum g l := by
  induction l with
  | nil => rcases hlt with ⟨_, h, _⟩; cases h
  | cons a tl ih =>
    rw [foldlSum_cons, foldlSum_cons]
    rcases hlt with ⟨x, hx, hfx⟩
    cases hx with
    | head =>
      exact Nat.add_lt_add_of_lt_of_le hfx (foldlSum_le f g tl fun y hy => hle y (List.mem_cons_of_mem a hy))
    | tail _ hxtl =>
      exact Nat.add_lt_add_of_le_of_lt (hle a List.mem_cons_self)
        (ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) ⟨x, hxtl, hfx⟩)

theorem foldlSum_involution_eq {N : Nat} (g : Fin N → Nat) (τ : Fin N → Fin N)
    (hτ : ∀ k, τ (τ k) = k) :
    foldlSum (fun k => g (τ k)) (List.finRange N) = foldlSum g (List.finRange N) := by
  have hperm : ∀ (l₁ l₂ : List (Fin N)), l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → foldlSum g l₁ = foldlSum g l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hiff
      cases l₂ with
      | nil => rfl
      | cons a _ => exact absurd ((hiff a).mpr List.mem_cons_self) (by simp)
    | cons a tl ih =>
      intro l₂ hnd1 hnd2 hiff
      rw [List.nodup_cons] at hnd1
      have ha_mem : a ∈ l₂ := (hiff a).mp List.mem_cons_self
      have hrem : ∀ (l : List (Fin N)), l.Nodup → a ∈ l →
          foldlSum g l = g a + foldlSum g (l.erase a) := by
        intro l hndl hal
        induction l with
        | nil => cases hal
        | cons b rest ihr =>
          rw [List.nodup_cons] at hndl
          by_cases hba : b = a
          · subst hba; simp [List.erase_cons_head, foldlSum_cons]
          · have hne : (b == a) = false := beq_false_of_ne hba
            have hmem_rest : a ∈ rest := by cases hal with | head => exact absurd rfl hba | tail _ hr => exact hr
            simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, foldlSum_cons]
            rw [ihr hndl.2 hmem_rest]; omega
      rw [foldlSum_cons, hrem l₂ hnd2 ha_mem]
      congr 1
      apply ih (l₂.erase a) hnd1.2 (hnd2.erase a)
      intro x
      rw [List.Nodup.mem_erase_iff hnd2]
      constructor
      · intro hxtl; exact ⟨fun hxa => hnd1.1 (hxa ▸ hxtl), (hiff x).mp (List.mem_cons_of_mem a hxtl)⟩
      · rintro ⟨hne, hx2⟩
        cases (hiff x).mpr hx2 with
        | head => exact absurd rfl hne
        | tail _ hxtl => exact hxtl
  have hmap : foldlSum (fun k => g (τ k)) (List.finRange N) =
      foldlSum g ((List.finRange N).map τ) := by
    generalize List.finRange N = l
    induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.map_cons, foldlSum_cons, ih]
  rw [hmap]
  refine hperm _ _ ?_ (List.nodup_finRange N) ?_
  · have hmap_nodup : ∀ (l : List (Fin N)), l.Nodup → (l.map τ).Nodup := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ih hnd.2⟩
        rintro ⟨b, hb, hab⟩
        have hba : b = a := by have := congrArg τ hab; rw [hτ b, hτ a] at this; exact this
        exact hnd.1 (hba ▸ hb)
    exact hmap_nodup (List.finRange N) (List.nodup_finRange N)
  · intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨τ x, hτ x⟩

theorem foldlSum_eq_twice_aux {N : Nat} (s : LinkState N) (f : Fin N → Nat)
    (hf_def : ∀ k, s.partner k = none → f k = 0) :
    2 * foldlSum f (List.finRange N) =
      foldlSum (fun k => match s.partner k with | some j => f k + f j | none => 0) (List.finRange N) := by
  have hsum_add : ∀ (p q : Fin N → Nat) (l : List (Fin N)),
      foldlSum (fun k => p k + q k) l = foldlSum p l + foldlSum q l := by
    intro p q l
    induction l with
    | nil => simp [foldlSum]
    | cons a tl ih => rw [foldlSum_cons, foldlSum_cons, foldlSum_cons, ih]; omega
  let τ : Fin N → Fin N := fun k => match s.partner k with | some j => j | none => k
  have hτ : ∀ k, τ (τ k) = k := fun k => by
    dsimp [τ]
    cases hp : s.partner k with
    | none => rw [hp]
    | some j => rw [s.symm k j hp]
  have hsplit : (fun k => match s.partner k with | some j => f k + f j | none => 0) =
      (fun k => f k + f (τ k)) := by
    funext k
    dsimp [τ]
    cases hp : s.partner k with
    | none => rw [hf_def k hp]
    | some j => rfl
  rw [hsplit, hsum_add, foldlSum_involution_eq f τ hτ]
  omega

theorem spinWeight_le_of_phi_ne_zero {N : Nat} (s : LinkState N) (x : Fin N → Bool)
    (h : phi s x ≠ 0) :
    spinWeight x ≤ spinWeight (canonBit s) ∧ (spinWeight x = spinWeight (canonBit s) → x = canonBit s) := by
  have hval : validSpin s x = true := Classical.byContradiction fun hv => by
    have hvf : validSpin s x = false := Bool.eq_false_iff.mpr hv
    simp [phi, hvf] at h
  rw [validSpin_iff] at hval
  rcases hval with ⟨hdef, harc⟩
  let fx : Fin N → Nat := fun k => if x k then k.val else 0
  let fc : Fin N → Nat := fun k => if canonBit s k then k.val else 0
  have hfx_def : ∀ k, s.partner k = none → fx k = 0 := fun k hk => by simp [fx, hdef k hk]
  have hfc_def : ∀ k, s.partner k = none → fc k = 0 := fun k hk => by simp [fc, canonBit, hk]
  let gx : Fin N → Nat := fun k => match s.partner k with | some j => fx k + fx j | none => 0
  let gc : Fin N → Nat := fun k => match s.partner k with | some j => fc k + fc j | none => 0
  have hpair_le : ∀ k : Fin N, gx k ≤ gc k := by
    intro k
    dsimp [gx, gc, fx, fc]
    cases hp : s.partner k with
    | none => exact Nat.le_refl 0
    | some j =>
      have hsym := s.symm k j hp
      have hne := harc k j hp
      have hne_idx : k.val ≠ j.val := fun heq => s.irrefl k (Fin.ext heq ▸ hp)
      simp only [canonBit, hp, hsym]
      rcases Nat.lt_trichotomy k.val j.val with hlt | heq | hgt
      · have hnot : ¬ (j.val < k.val) := by omega
        simp only [hlt, hnot, decide_true, decide_false, ite_true]
        cases hxk : x k <;> cases hxj : x j <;> simp_all <;> omega
      · exact absurd heq hne_idx
      · have hnot : ¬ (k.val < j.val) := by omega
        simp only [hgt, hnot, decide_true, decide_false, ite_true]
        cases hxk : x k <;> cases hxj : x j <;> simp_all <;> omega
  have h2x := foldlSum_eq_twice_aux s fx hfx_def
  have h2c := foldlSum_eq_twice_aux s fc hfc_def
  change 2 * foldlSum fx (List.finRange N) = foldlSum gx (List.finRange N) at h2x
  change 2 * foldlSum fc (List.finRange N) = foldlSum gc (List.finRange N) at h2c
  have hle_sum : foldlSum gx (List.finRange N) ≤ foldlSum gc (List.finRange N) :=
    foldlSum_le gx gc (List.finRange N) (fun k _ => hpair_le k)
  unfold spinWeight
  change foldlSum fx (List.finRange N) ≤ foldlSum fc (List.finRange N) ∧
    (foldlSum fx (List.finRange N) = foldlSum fc (List.finRange N) → x = canonBit s)
  refine ⟨by omega, fun heq_w => ?_⟩
  funext k
  refine Classical.byContradiction fun hne_k => ?_
  have hlt_k : gx k < gc k := by
    dsimp [gx, gc, fx, fc]
    cases hp : s.partner k with
    | none =>
      have hx0 := hdef k hp
      simp [canonBit, hp, hx0] at hne_k
    | some j =>
      have hsym := s.symm k j hp
      have hne := harc k j hp
      have hne_idx : k.val ≠ j.val := fun heq => s.irrefl k (Fin.ext heq ▸ hp)
      simp only [canonBit, hp, hsym] at hne_k ⊢
      rcases Nat.lt_trichotomy k.val j.val with hlt | heq | hgt
      · have hnot : ¬ (j.val < k.val) := by omega
        simp only [hlt, hnot, decide_true, decide_false, ite_true] at hne_k ⊢
        cases hxk : x k <;> cases hxj : x j <;> simp_all <;> omega
      · exact absurd heq hne_idx
      · have hnot : ¬ (k.val < j.val) := by omega
        simp only [hgt, hnot, decide_true, decide_false, ite_true] at hne_k ⊢
        cases hxk : x k <;> cases hxj : x j <;> simp_all <;> omega
  have hlt_sum := foldlSum_lt_of_exists gx gc (List.finRange N) (fun m _ => hpair_le m) ⟨k, List.mem_finRange k, hlt_k⟩
  omega

/-- **Injectivity of `Φ`:** If `Φ(u)(x) = 0` for all `x`, then `u = 0` in `W_N`. -/
theorem phi_injective {N : Nat} (u : LC N) (h : ∀ x, phiLC u x = 0) : ∀ t, coeffLC u t = 0 := by
  have hbound : ∀ t : LinkState N, spinWeight (canonBit t) ≤ N * N := by
    intro t
    unfold spinWeight
    have hle : foldlSum (fun k : Fin N => if canonBit t k then k.val else 0) (List.finRange N) ≤
        foldlSum (fun _ : Fin N => N) (List.finRange N) :=
      foldlSum_le _ _ (List.finRange N) (fun k _ => by split <;> omega)
    have hconst : ∀ (l : List (Fin N)), foldlSum (fun _ => N) l = l.length * N := by
      intro l
      induction l with
      | nil => simp [foldlSum]
      | cons _ tl ih => rw [foldlSum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [hconst, List.length_finRange] at hle
    exact hle
  have hmain : ∀ d : Nat, ∀ t : LinkState N, N * N - spinWeight (canonBit t) ≤ d → coeffLC u t = 0 := by
    intro d
    induction d with
    | zero =>
      intro t hd
      have ht_max : spinWeight (canonBit t) = N * N := by have := hbound t; omega
      have h0 := h (canonBit t)
      unfold phiLC at h0
      have hcollapse : ∀ v : LC N,
          (∀ s : LinkState N, spinWeight (canonBit s) ≤ N * N) →
          evalLC (fun s => phi s (canonBit t)) v = coeffLC v t := by
        intro v hbv
        induction v with
        | nil => rfl
        | cons item rest ihv =>
          rcases item with ⟨c, s⟩
          simp only [evalLC, coeffLC] at ihv ⊢
          rw [ihv]
          by_cases hst : s = t
          · subst hst; simp [phi_canonBit]
          · have hzero : phi s (canonBit t) = 0 := Classical.byContradiction fun hne => by
              have hw := spinWeight_le_of_phi_ne_zero s (canonBit t) hne
              have hle_s := hbv s
              have heq_w : spinWeight (canonBit t) = spinWeight (canonBit s) := by omega
              exact hst (canonBit_injective (hw.2 heq_w).symm)
            simp [hst, hzero]
      rw [hcollapse u hbound] at h0
      exact h0
    | succ d ih =>
      intro t hd
      have hcollect : ∀ (L : LinkState N → Int) (keys : List (LinkState N)) (v : LC N),
          keys.Nodup → (∀ p ∈ v, p.2 ∈ keys) →
          evalLC L v = keys.foldl (fun acc s => acc + coeffLC v s * L s) 0 := by
        intro L keys v hnd hcov
        induction keys generalizing v with
        | nil =>
          cases v with
          | nil => rfl
          | cons hd _ => exact absurd (hcov hd List.mem_cons_self) (by simp)
        | cons k ks ihk =>
          rw [List.nodup_cons] at hnd
          let v_eq := v.filter (fun p => decide (p.2 = k))
          let v_ne := v.filter (fun p => !decide (p.2 = k))
          have hsplit_eval : ∀ (F : LinkState N → Int) (w : LC N),
              evalLC F w = evalLC F (w.filter (fun p => decide (p.2 = k))) +
                           evalLC F (w.filter (fun p => !decide (p.2 = k))) := by
            intro F w
            induction w with
            | nil => simp [evalLC]
            | cons p rest ihw =>
              rcases p with ⟨c, s⟩
              by_cases hsk : s = k <;> simp [hsk, evalLC, ihw] <;> omega
          have heq_part : evalLC L v_eq = coeffLC v k * L k := by
            have h1 : ∀ (w : LC N), evalLC L (w.filter (fun p => decide (p.2 = k))) =
                coeffLC w k * L k := by
              intro w
              induction w with
              | nil => simp [evalLC, coeffLC]
              | cons p rest ihw =>
                rcases p with ⟨c, s⟩
                by_cases hsk : s = k
                · subst hsk; simp only [List.filter_cons, decide_true, evalLC, coeffLC, ite_true, ihw]
                  rw [Int.mul_one, Int.add_mul]
                · simp [hsk, evalLC, coeffLC, ihw]
            exact h1 v
          have hcov_ne : ∀ p ∈ v_ne, p.2 ∈ ks := by
            intro p hp
            rw [List.mem_filter] at hp
            cases hcov p hp.1 with
            | head => simp at hp
            | tail _ hks => exact hks
          have hcoeff_ne : ∀ s ∈ ks, coeffLC v_ne s = coeffLC v s := by
            intro s hs
            have hsk : s ≠ k := fun h => hnd.1 (h ▸ hs)
            have h2 : ∀ (w : LC N), coeffLC (w.filter (fun p => !decide (p.2 = k))) s = coeffLC w s := by
              intro w
              induction w with
              | nil => rfl
              | cons p rest ihw =>
                rcases p with ⟨c, r⟩
                by_cases hrk : r = k
                · have hf : (!decide (r = k)) = false := by simp [hrk]
                  rw [List.filter_cons, ite_eq_right (by simp [hf])]
                  subst r
                  simp only [coeffLC, evalLC] at ihw ⊢
                  rw [ite_eq_right (Ne.symm hsk), Int.mul_zero, Int.zero_add, ihw]
                · have hf : (!decide (r = k)) = true := by simp [hrk]
                  rw [List.filter_cons, ite_eq_left hf]
                  change c * (if r = s then 1 else 0) + coeffLC (rest.filter (fun p => !decide (p.2 = k))) s =
                    c * (if r = s then 1 else 0) + coeffLC rest s
                  rw [ihw]
            exact h2 v
          have hfold_shift : ∀ (f : LinkState N → Int) (l : List (LinkState N)) (init : Int),
              l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
            intro f l
            induction l with
            | nil => intro init; simp
            | cons a tl ihl =>
              intro init; simp only [List.foldl_cons, Int.zero_add]
              rw [ihl (init + f a), ihl (f a), Int.add_assoc]
          have hfold_congr : ∀ (f g : LinkState N → Int) (l : List (LinkState N)),
              (∀ x ∈ l, f x = g x) →
              l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
            intro f g l hfg
            induction l with
            | nil => rfl
            | cons a tl ihl =>
              simp only [List.foldl_cons, Int.zero_add]
              rw [hfold_shift f tl (f a), hfold_shift g tl (g a), hfg a List.mem_cons_self,
                  ihl (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
          simp only [List.foldl_cons, Int.zero_add]
          rw [hfold_shift _ ks (coeffLC v k * L k), hsplit_eval L v, heq_part, ihk v_ne hnd.2 hcov_ne]
          congr 1
          exact hfold_congr _ _ ks (fun s hs => by rw [hcoeff_ne s hs])
      let keys := dedupList (t :: u.map Prod.snd)
      have hnd : keys.Nodup := nodup_dedupList _
      have hcov : ∀ p ∈ u, p.2 ∈ keys := fun p hp => by
        rw [mem_dedupList]; exact List.mem_cons_of_mem t (List.mem_map_of_mem hp)
      have ht_mem : t ∈ keys := by rw [mem_dedupList]; exact List.mem_cons_self
      have h0 := h (canonBit t)
      unfold phiLC at h0
      rw [hcollect (fun s => phi s (canonBit t)) keys u hnd hcov] at h0
      have hterm_zero : ∀ s ∈ keys, s ≠ t → coeffLC u s * phi s (canonBit t) = 0 := by
        intro s _ hst
        by_cases hphi : phi s (canonBit t) = 0
        · rw [hphi, Int.mul_zero]
        · have hw := spinWeight_le_of_phi_ne_zero s (canonBit t) hphi
          have hlt_w : spinWeight (canonBit t) < spinWeight (canonBit s) := Classical.byContradiction fun hnot => by
            have heq_w : spinWeight (canonBit t) = spinWeight (canonBit s) := by omega
            exact hst (canonBit_injective (hw.2 heq_w).symm)
          have hbound_s := hbound s
          rw [ih s (by omega), Int.zero_mul]
      have hsum_single : ∀ (l : List (LinkState N)) (f : LinkState N → Int),
          l.Nodup → t ∈ l → (∀ s ∈ l, s ≠ t → f s = 0) →
          l.foldl (fun acc x => acc + f x) 0 = f t := by
        intro l f hndl htl hfz
        have hshift : ∀ (ll : List (LinkState N)) (init : Int),
            ll.foldl (fun acc x => acc + f x) init = init + ll.foldl (fun acc x => acc + f x) 0 := by
          intro ll
          induction ll with
          | nil => intro init; simp
          | cons a rest ihr =>
            intro init; simp only [List.foldl_cons, Int.zero_add]
            rw [ihr (init + f a), ihr (f a), Int.add_assoc]
        have hzero_list : ∀ (ll : List (LinkState N)), (∀ s ∈ ll, f s = 0) →
            ll.foldl (fun acc x => acc + f x) 0 = 0 := by
          intro ll hz
          induction ll with
          | nil => rfl
          | cons a rest ihr =>
            simp only [List.foldl_cons, Int.zero_add]
            rw [hz a List.mem_cons_self, hshift rest 0, ihr (fun s hs => hz s (List.mem_cons_of_mem a hs))]
            rfl
        induction l with
        | nil => cases htl
        | cons a rest ihr =>
          rw [List.nodup_cons] at hndl
          simp only [List.foldl_cons, Int.zero_add]
          rw [hshift rest (f a)]
          by_cases hat : a = t
          · subst hat
            rw [hzero_list rest (fun s hs => hfz s (List.mem_cons_of_mem a hs) (fun h => hndl.1 (h ▸ hs))), Int.add_zero]
          · have htr : t ∈ rest := by cases htl with | head => exact absurd rfl hat | tail _ hr => exact hr
            rw [hfz a List.mem_cons_self hat, Int.zero_add,
                ihr hndl.2 htr (fun s hs => hfz s (List.mem_cons_of_mem a hs))]
      rw [hsum_single keys (fun s => coeffLC u s * phi s (canonBit t)) hnd ht_mem hterm_zero,
          phi_canonBit, Int.mul_one] at h0
      exact h0
  intro t
  exact hmain (N * N) t (Nat.sub_le _ _)

def swapFin {N : Nat} (i : Nat) (hi : i + 1 < N) (k : Fin N) : Fin N :=
  if k.val = i then ⟨i + 1, hi⟩
  else if k.val = i + 1 then ⟨i, Nat.lt_of_succ_lt hi⟩
  else k

theorem countP_congr_mod2 {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem countP_toggle_one {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (p q : α → Bool)
    (hdiff : p a = !(q a)) (hsame : ∀ x ∈ l, x ≠ a → p x = q x) :
    (l.countP p % 2 == 0) = !(l.countP q % 2 == 0) := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases hba : b = a
    · subst hba
      have htl := countP_congr_mod2 tl p q (fun x hx => hsame x (List.mem_cons_of_mem b hx) (fun h => hnd.1 (h ▸ hx)))
      simp only [List.countP_cons, htl, hdiff]
      rcases Nat.mod_two_eq_zero_or_one (tl.countP p) with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one (tl.countP q) with hq | hq <;>
        cases hqb : q b <;> simp [hq] at htl ⊢ <;> simp [Nat.add_mod, hq]
    · have hatl : a ∈ tl := by cases ha with | head => exact absurd rfl hba | tail _ hr => exact hr
      have htl := ih hnd.2 hatl (fun x hx hne => hsame x (List.mem_cons_of_mem b hx) hne)
      simp only [List.countP_cons, hsame b List.mem_cons_self hba]
      rcases Nat.mod_two_eq_zero_or_one (tl.countP p) with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one (tl.countP q) with hq | hq <;>
        cases hqb : q b <;> simp [hp, hq] at htl ⊢ <;> simp [Nat.add_mod, hp, hq]

theorem countP_toggle_two {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a b : α) (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (p q : α → Bool)
    (h1 : p a = !(q a)) (h2 : p b = !(q b)) (hsame : ∀ x ∈ l, x ≠ a → x ≠ b → p x = q x) :
    (l.countP p % 2 == 0) = (l.countP q % 2 == 0) := by
  let r : α → Bool := fun x => if x = a then p a else q x
  have hr1 : (l.countP p % 2 == 0) = !(l.countP r % 2 == 0) := by
    apply countP_toggle_one l hnd b hb p r
    · simp [r, Ne.symm hab, h2]
    · intro x hx hxb
      by_cases hxa : x = a
      · subst hxa; simp [r]
      · simp [r, hxa, hsame x hx hxa hxb]
  have hr2 : (l.countP r % 2 == 0) = !(l.countP q % 2 == 0) := by
    apply countP_toggle_one l hnd a ha r q
    · simp [r, h1]
    · intro x _ hxa; simp [r, hxa]
  rw [hr1, hr2, Bool.not_not]

/-- **Core Intertwining Theorem at `v = -2`:**
`Φ((I + U_i(-2)) s)(x) = Φ(s)(x ∘ swap(i, i+1))`. -/
theorem phi_intertwines_one_plus_U {N : Nat} (i : Nat) (hi : i + 1 < N)
    (s : LinkState N) (x : Fin N → Bool) :
    phiLC (onePlusTL i hi (-2) s) x = phi s (fun k => x (swapFin i hi k)) := by
  let fi : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin N := ⟨i + 1, hi⟩
  let x' : Fin N → Bool := fun k => x (swapFin i hi k)
  change phiLC (onePlusTL i hi (-2) s) x = phi s x'
  have hfi1_def : (⟨fi.val + 1, hi⟩ : Fin N) = fi1 := rfl
  have hfi_lt : fi.val < fi1.val := Nat.lt_succ_self i
  have hfi_nlt : ¬ (fi1.val < fi.val) := by dsimp only [fi, fi1]; omega
  have hne_i : fi ≠ fi1 := fun h => by have := congrArg Fin.val h; dsimp only [fi, fi1] at this; omega
  have hx'_i : x' fi = x fi1 := by simp [x', swapFin, fi, fi1]
  have hx'_i1 : x' fi1 = x fi := by
    have : ¬ (i + 1 = i) := by omega
    simp [x', swapFin, fi, fi1]
  have hx'_other : ∀ k : Fin N, k ≠ fi → k ≠ fi1 → x' k = x k := fun k hk1 hk2 => by
    have h1 : k.val ≠ i := fun h => hk1 (Fin.ext h)
    have h2 : k.val ≠ i + 1 := fun h => hk2 (Fin.ext h)
    simp [x', swapFin, h1, h2]
  unfold phiLC onePlusTL
  simp only [evalLC, Int.one_mul]
  cases hpi : s.partner fi with
  | none =>
    cases hpi1 : s.partner fi1 with
    | none =>
      rw [tlGen_none_none i hi (-2) s hpi hpi1]
      simp only [evalLC, Int.add_zero]
      by_cases hxi : x fi = false
      · by_cases hxi1 : x fi1 = false
        · have hx_eq : x' = x := by
            funext k
            by_cases hk1 : k = fi
            · subst hk1; rw [hx'_i, hxi, hxi1]
            · by_cases hk2 : k = fi1
              · subst hk2; rw [hx'_i1, hxi, hxi1]
              · exact hx'_other k hk1 hk2
          dsimp only [x'] at hx_eq ⊢
          rw [hx_eq]
        · have h1 : validSpin s x = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩; exact hxi1 (hd fi1 hpi1)
          have h2 : validSpin s x' = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩
            have := hd fi hpi; rw [hx'_i] at this; exact hxi1 this
          simp [phi, h1, h2]
      · have h1 : validSpin s x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩; exact hxi (hd fi hpi)
        have h2 : validSpin s x' = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩
          have := hd fi1 hpi1; rw [hx'_i1] at this; exact hxi this
        simp [phi, h1, h2]
    | some b =>
      rw [tlGen_none_some i hi (-2) s b hpi hpi1]
      simp only [evalLC, Int.one_mul, Int.add_zero]
      let s' := rewireLeftDefect s fi b hi hpi hpi1
      change phi s x + phi s' x = phi s x'
      have hbgt : fi1.val < b.val := defect_left_forces_right s fi b hi hpi hpi1
      have hbi : b ≠ fi := fun h => by have hv := congrArg Fin.val h; dsimp only [fi, fi1] at hv hbgt; omega
      have hbi1 : b ≠ fi1 := fun h => by have hv := congrArg Fin.val h; dsimp only [fi1] at hv hbgt; omega
      have hxb' : x' b = x b := hx'_other b hbi hbi1
      cases hxi : x fi <;> cases hxi1 : x fi1
      · have hx_eq : x' = x := by
          funext k
          by_cases hk1 : k = fi
          · subst hk1; rw [hx'_i, hxi, hxi1]
          · by_cases hk2 : k = fi1
            · subst hk2; rw [hx'_i1, hxi, hxi1]
            · exact hx'_other k hk1 hk2
        have hvs' : validSpin s' x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
          exact ha fi fi1 (by simp [s', rewireLeftDefect, hfi1_def]) (by rw [hxi, hxi1])
        rw [hx_eq]; simp [phi, hvs']
      · have hvsx' : validSpin s x' = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩
          have := hd fi hpi; rw [hx'_i, hxi1] at this; cases this
        have hval_iff : validSpin s x = true ↔ validSpin s' x = true := by
          rw [validSpin_iff, validSpin_iff]
          constructor
          · rintro ⟨hd, ha⟩
            have hxb : x b = false := by
              have := ha fi1 b hpi1; rw [hxi1] at this; cases hxb' : x b <;> simp_all
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · simp only [s', rewireLeftDefect, hfi1_def] at hk
              by_cases h1 : k = fi
              · subst h1; simp at hk
              · by_cases h2 : k = fi1
                · subst h2; simp [h1] at hk
                · by_cases h3 : k = b
                  · subst h3; exact hxb
                  · simp [h1, h2, h3] at hk; exact hd k hk
            · simp only [s', rewireLeftDefect, hfi1_def] at huv
              by_cases h1 : u = fi
              · subst h1; simp at huv; subst huv; rw [hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; simp [h1] at huv; subst huv; rw [hxi, hxi1]; decide
                · by_cases h3 : u = b
                  · subst h3; simp [h1, h2] at huv
                  · simp [h1, h2, h3] at huv; exact ha u v huv
          · rintro ⟨hd, ha⟩
            have hxb : x b = false := hd b (by simp [s', rewireLeftDefect, hfi1_def, hbi, hbi1])
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · by_cases h1 : k = fi
              · subst h1; exact hxi
              · have h2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
                have h3 : k ≠ b := fun h => by rw [h, s.symm _ _ hpi1] at hk; cases hk
                exact hd k (by simp [s', rewireLeftDefect, hfi1_def, h1, h2, h3, hk])
            · by_cases h1 : u = fi
              · subst h1; rw [hpi] at huv; cases huv
              · by_cases h2 : u = fi1
                · subst h2; rw [hpi1] at huv; cases Option.some.inj huv; rw [hxi1, hxb]; decide
                · by_cases h3 : u = b
                  · subst h3; rw [s.symm _ _ hpi1] at huv; cases Option.some.inj huv; rw [hxb, hxi1]; decide
                  · exact ha u v (by simp [s', rewireLeftDefect, hfi1_def, h1, h2, h3, huv])
        by_cases hv : validSpin s x = true
        · have hv' : validSpin s' x = true := hval_iff.mp hv
          have hpar : (invArcCount s x % 2 == 0) = !(invArcCount s' x % 2 == 0) := by
            apply countP_toggle_one (List.finRange N) (List.nodup_finRange N) fi1 (List.mem_finRange fi1)
            · simp [hpi1, hbgt, hxi1, s', rewireLeftDefect, hfi1_def, hne_i.symm, hfi_nlt]
            · intro k _ hkne
              by_cases hk1 : k = fi
              · subst hk1; simp [hpi, hxi, s', rewireLeftDefect, hfi1_def]
              · by_cases hk3 : k = b
                · have hnot : ¬ (b.val < fi1.val) := by omega
                  have hpb := s.symm _ _ hpi1
                  have hs'b : s'.partner b = none := by
                    dsimp only [s', rewireLeftDefect]; rw [hfi1_def, ite_eq_right hbi, ite_eq_right hbi1, ite_eq_left rfl]
                  simp only [hk3, hpb, hs'b, decide_eq_false hnot, Bool.false_and]
                · simp [s', rewireLeftDefect, hfi1_def, hk1, hkne, hk3]
          simp only [phi, hv, hv', hvsx', ite_true]
          rcases Nat.mod_two_eq_zero_or_one (invArcCount s x) with hm1 | hm1 <;>
            rcases Nat.mod_two_eq_zero_or_one (invArcCount s' x) with hm2 | hm2 <;>
            simp [hm1, hm2] at hpar ⊢ <;> omega
        · have hvf : validSpin s x = false := Bool.eq_false_iff.mpr hv
          have hv'f : validSpin s' x = false := Bool.eq_false_iff.mpr (fun h => hv (hval_iff.mpr h))
          simp [phi, hvf, hv'f, hvsx']
      · have hvsx : validSpin s x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩; have h := hd fi hpi; rw [hxi] at h; cases h
        have hval_iff : validSpin s' x = true ↔ validSpin s x' = true := by
          rw [validSpin_iff, validSpin_iff]
          constructor
          · rintro ⟨hd, ha⟩
            have hxb : x b = false := hd b (by simp [s', rewireLeftDefect, hfi1_def, hbi, hbi1])
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · by_cases h1 : k = fi
              · subst h1; rw [hx'_i, hxi1]
              · have h2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
                have h3 : k ≠ b := fun h => by rw [h, s.symm _ _ hpi1] at hk; cases hk
                rw [hx'_other k h1 h2]; exact hd k (by simp [s', rewireLeftDefect, hfi1_def, h1, h2, h3, hk])
            · by_cases h1 : u = fi
              · subst h1; rw [hpi] at huv; cases huv
              · by_cases h2 : u = fi1
                · subst h2; rw [hpi1] at huv; cases Option.some.inj huv
                  rw [hx'_i1, hxb', hxi, hxb]; decide
                · by_cases h3 : u = b
                  · subst h3; rw [s.symm _ _ hpi1] at huv; cases Option.some.inj huv
                    rw [hxb', hx'_i1, hxb, hxi]; decide
                  · have hv1 : v ≠ fi := fun hv => by have h := s.symm _ _ huv; rw [hv, hpi] at h; cases h
                    have hv2 : v ≠ fi1 := fun hv => by
                      have := s.symm _ _ huv; rw [hv, hpi1] at this; exact h3 (Option.some.inj this).symm
                    rw [hx'_other u h1 h2, hx'_other v hv1 hv2]
                    exact ha u v (by simp [s', rewireLeftDefect, hfi1_def, h1, h2, h3, huv])
          · rintro ⟨hd, ha⟩
            have hxb : x b = false := by
              have := ha fi1 b hpi1; rw [hx'_i1, hxb', hxi] at this; cases hxb0 : x b <;> simp_all
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · simp only [s', rewireLeftDefect, hfi1_def] at hk
              by_cases h1 : k = fi
              · subst h1; simp at hk
              · by_cases h2 : k = fi1
                · subst h2; simp [h1] at hk
                · by_cases h3 : k = b
                  · subst h3; exact hxb
                  · simp [h1, h2, h3] at hk; have := hd k hk; rw [hx'_other k h1 h2] at this; exact this
            · simp only [s', rewireLeftDefect, hfi1_def] at huv
              by_cases h1 : u = fi
              · subst h1; simp at huv; subst huv; rw [hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; simp [h1] at huv; subst huv; rw [hxi, hxi1]; decide
                · by_cases h3 : u = b
                  · subst h3; simp [h1, h2] at huv
                  · simp [h1, h2, h3] at huv
                    have hv1 : v ≠ fi := fun hv => by have := s.symm _ _ huv; rw [hv, hpi] at this; cases this
                    have hv2 : v ≠ fi1 := fun hv => by
                      have := s.symm _ _ huv; rw [hv, hpi1] at this; exact h3 (Option.some.inj this).symm
                    have := ha u v huv
                    rw [hx'_other u h1 h2, hx'_other v hv1 hv2] at this; exact this
        by_cases hv' : validSpin s' x = true
        · have hvx' : validSpin s x' = true := hval_iff.mp hv'
          have hpar : (invArcCount s' x % 2 == 0) = (invArcCount s x' % 2 == 0) := by
            apply countP_toggle_two (List.finRange N) (List.nodup_finRange N) fi fi1 hne_i
              (List.mem_finRange fi) (List.mem_finRange fi1)
            · simp [s', rewireLeftDefect, hfi1_def, hxi, hpi, hfi_lt]
            · simp [s', rewireLeftDefect, hfi1_def, hne_i.symm, hpi1, hbgt, hx'_i1, hxi, hfi_nlt]
            · intro k _ hk1 hk2
              by_cases hk3 : k = b
              · have hnot : ¬ (b.val < fi1.val) := by omega
                have hpb := s.symm _ _ hpi1
                have hs'b : s'.partner b = none := by
                  dsimp only [s', rewireLeftDefect]; rw [hfi1_def, ite_eq_right hbi, ite_eq_right hbi1, ite_eq_left rfl]
                simp only [hk3, hpb, hs'b, decide_eq_false hnot, Bool.false_and]
              · simp [s', rewireLeftDefect, hfi1_def, hk1, hk2, hk3, hx'_other k hk1 hk2]
          simp only [phi, hvsx, hv', hvx', ite_true]
          rcases Nat.mod_two_eq_zero_or_one (invArcCount s' x) with hm1 | hm1 <;>
            rcases Nat.mod_two_eq_zero_or_one (invArcCount s x') with hm2 | hm2 <;>
            simp [hm1, hm2] at hpar ⊢ <;> omega
        · have hv'f : validSpin s' x = false := Bool.eq_false_iff.mpr hv'
          have hvx'f : validSpin s x' = false := Bool.eq_false_iff.mpr (fun h => hv' (hval_iff.mpr h))
          simp [phi, hvsx, hv'f, hvx'f]
      · have h1 : validSpin s x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩; have h := hd fi hpi; rw [hxi] at h; cases h
        have h2 : validSpin s' x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
          exact ha fi fi1 (by simp [s', rewireLeftDefect, hfi1_def]) (by rw [hxi, hxi1])
        have h3 : validSpin s x' = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩
          have := hd fi hpi; rw [hx'_i, hxi1] at this; cases this
        simp [phi, h1, h2, h3]
  | some a =>
    cases hpi1 : s.partner fi1 with
    | none =>
      rw [tlGen_some_none i hi (-2) s a hpi hpi1]
      simp only [evalLC, Int.one_mul, Int.add_zero]
      let s' := rewireRightDefect s fi a hi hpi hpi1
      change phi s x + phi s' x = phi s x'
      have halt : a.val < fi.val := defect_right_forces_left s fi a hi hpi hpi1
      have hai : a ≠ fi := fun h => by have hv := congrArg Fin.val h; dsimp only [fi] at hv halt; omega
      have hai1 : a ≠ fi1 := fun h => by have hv := congrArg Fin.val h; dsimp only [fi, fi1] at hv halt; omega
      have hxa' : x' a = x a := hx'_other a hai hai1
      cases hxi : x fi <;> cases hxi1 : x fi1
      · have hx_eq : x' = x := by
          funext k
          by_cases hk1 : k = fi
          · subst hk1; rw [hx'_i, hxi, hxi1]
          · by_cases hk2 : k = fi1
            · subst hk2; rw [hx'_i1, hxi, hxi1]
            · exact hx'_other k hk1 hk2
        have hvs' : validSpin s' x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
          exact ha fi fi1 (by simp [s', rewireRightDefect, hfi1_def]) (by rw [hxi, hxi1])
        rw [hx_eq]; simp [phi, hvs']
      · have hvsx : validSpin s x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩; have h := hd fi1 hpi1; rw [hxi1] at h; cases h
        have hval_iff : validSpin s' x = true ↔ validSpin s x' = true := by
          rw [validSpin_iff, validSpin_iff]
          constructor
          · rintro ⟨hd, ha⟩
            have hxa : x a = false := hd a (by simp [s', rewireRightDefect, hfi1_def, hai, hai1])
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · by_cases h2 : k = fi1
              · subst h2; rw [hx'_i1, hxi]
              · have h1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
                have h3 : k ≠ a := fun h => by rw [h, s.symm _ _ hpi] at hk; cases hk
                rw [hx'_other k h1 h2]; exact hd k (by simp [s', rewireRightDefect, hfi1_def, h1, h2, h3, hk])
            · by_cases h2 : u = fi1
              · subst h2; rw [hpi1] at huv; cases huv
              · by_cases h1 : u = fi
                · subst h1; rw [hpi] at huv; cases Option.some.inj huv
                  rw [hx'_i, hxa', hxi1, hxa]; decide
                · by_cases h3 : u = a
                  · subst h3; rw [s.symm _ _ hpi] at huv; cases Option.some.inj huv
                    rw [hxa', hx'_i, hxa, hxi1]; decide
                  · have hv1 : v ≠ fi := fun hv => by
                      have := s.symm _ _ huv; rw [hv, hpi] at this; exact h3 (Option.some.inj this).symm
                    have hv2 : v ≠ fi1 := fun hv => by have := s.symm _ _ huv; rw [hv, hpi1] at this; cases this
                    rw [hx'_other u h1 h2, hx'_other v hv1 hv2]
                    exact ha u v (by simp [s', rewireRightDefect, hfi1_def, h1, h2, h3, huv])
          · rintro ⟨hd, ha⟩
            have hxa : x a = false := by
              have := ha fi a hpi; rw [hx'_i, hxa', hxi1] at this; cases hxa0 : x a <;> simp_all
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · simp only [s', rewireRightDefect, hfi1_def] at hk
              by_cases h1 : k = fi
              · subst h1; simp at hk
              · by_cases h2 : k = fi1
                · subst h2; simp [h1] at hk
                · by_cases h3 : k = a
                  · subst h3; exact hxa
                  · simp [h1, h2, h3] at hk; have := hd k hk; rw [hx'_other k h1 h2] at this; exact this
            · simp only [s', rewireRightDefect, hfi1_def] at huv
              by_cases h1 : u = fi
              · subst h1; simp at huv; subst huv; rw [hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; simp [h1] at huv; subst huv; rw [hxi, hxi1]; decide
                · by_cases h3 : u = a
                  · subst h3; simp [h1, h2] at huv
                  · simp [h1, h2, h3] at huv
                    have hv1 : v ≠ fi := fun hv => by
                      have := s.symm _ _ huv; rw [hv, hpi] at this; exact h3 (Option.some.inj this).symm
                    have hv2 : v ≠ fi1 := fun hv => by have := s.symm _ _ huv; rw [hv, hpi1] at this; cases this
                    have := ha u v huv
                    rw [hx'_other u h1 h2, hx'_other v hv1 hv2] at this; exact this
        by_cases hv' : validSpin s' x = true
        · have hvx' : validSpin s x' = true := hval_iff.mp hv'
          have hxa : x a = false := by
            rw [validSpin_iff] at hv'; exact hv'.1 a (by simp [s', rewireRightDefect, hfi1_def, hai, hai1])
          have hpar : invArcCount s' x = invArcCount s x' := by
            unfold invArcCount
            apply countP_congr_mod2 (List.finRange N)
            intro k _
            by_cases hk1 : k = fi
            · subst hk1
              have hnot : ¬ (fi.val < a.val) := by omega
              simp [s', rewireRightDefect, hfi1_def, hxi, hpi, hnot, hfi_lt]
            · by_cases hk2 : k = fi1
              · subst hk2; simp [s', rewireRightDefect, hfi1_def, hk1, hpi1, hfi_nlt]
              · by_cases hk3 : k = a
                · subst hk3
                  have hpa := s.symm _ _ hpi
                  simp [s', rewireRightDefect, hfi1_def, hai, hai1, hpa, hxa', hxa]
                · simp [s', rewireRightDefect, hfi1_def, hk1, hk2, hk3, hx'_other k hk1 hk2]
          simp [phi, hvsx, hv', hvx', hpar]
        · have hv'f : validSpin s' x = false := Bool.eq_false_iff.mpr hv'
          have hvx'f : validSpin s x' = false := Bool.eq_false_iff.mpr (fun h => hv' (hval_iff.mpr h))
          simp [phi, hvsx, hv'f, hvx'f]
      · have hvsx' : validSpin s x' = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩
          have := hd fi1 hpi1; rw [hx'_i1, hxi] at this; cases this
        have hval_iff : validSpin s x = true ↔ validSpin s' x = true := by
          rw [validSpin_iff, validSpin_iff]
          constructor
          · rintro ⟨hd, ha⟩
            have hxa : x a = false := by
              have := ha fi a hpi; rw [hxi] at this; cases hxa0 : x a <;> simp_all
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · simp only [s', rewireRightDefect, hfi1_def] at hk
              by_cases h1 : k = fi
              · subst h1; simp at hk
              · by_cases h2 : k = fi1
                · subst h2; simp [h1] at hk
                · by_cases h3 : k = a
                  · subst h3; exact hxa
                  · simp [h1, h2, h3] at hk; exact hd k hk
            · simp only [s', rewireRightDefect, hfi1_def] at huv
              by_cases h1 : u = fi
              · subst h1; simp at huv; subst huv; rw [hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; simp [h1] at huv; subst huv; rw [hxi, hxi1]; decide
                · by_cases h3 : u = a
                  · subst h3; simp [h1, h2] at huv
                  · simp [h1, h2, h3] at huv; exact ha u v huv
          · rintro ⟨hd, ha⟩
            have hxa : x a = false := hd a (by simp [s', rewireRightDefect, hfi1_def, hai, hai1])
            refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · by_cases h2 : k = fi1
              · subst h2; exact hxi1
              · have h1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
                have h3 : k ≠ a := fun h => by rw [h, s.symm _ _ hpi] at hk; cases hk
                exact hd k (by simp [s', rewireRightDefect, hfi1_def, h1, h2, h3, hk])
            · by_cases h2 : u = fi1
              · subst h2; rw [hpi1] at huv; cases huv
              · by_cases h1 : u = fi
                · subst h1; rw [hpi] at huv; cases Option.some.inj huv; rw [hxi, hxa]; decide
                · by_cases h3 : u = a
                  · subst h3; rw [s.symm _ _ hpi] at huv; cases Option.some.inj huv; rw [hxa, hxi]; decide
                  · exact ha u v (by simp [s', rewireRightDefect, hfi1_def, h1, h2, h3, huv])
        by_cases hv : validSpin s x = true
        · have hv' : validSpin s' x = true := hval_iff.mp hv
          have hxa : x a = false := by
            rw [validSpin_iff] at hv'; exact hv'.1 a (by simp [s', rewireRightDefect, hfi1_def, hai, hai1])
          have hpar : (invArcCount s x % 2 == 0) = !(invArcCount s' x % 2 == 0) := by
            apply countP_toggle_one (List.finRange N) (List.nodup_finRange N) fi (List.mem_finRange fi)
            · have hnot : ¬ (fi.val < a.val) := by omega
              simp [hpi, hnot, s', rewireRightDefect, hfi1_def, hxi, hfi_lt]
            · intro k _ hkne
              by_cases hk2 : k = fi1
              · subst hk2; simp [hpi1, s', rewireRightDefect, hfi1_def, hne_i.symm, hfi_nlt]
              · by_cases hk3 : k = a
                · subst hk3
                  have hpa := s.symm _ _ hpi
                  simp [hpa, hxa, s', rewireRightDefect, hfi1_def, hai, hai1]
                · simp [s', rewireRightDefect, hfi1_def, hkne, hk2, hk3]
          simp only [phi, hv, hv', hvsx', ite_true]
          rcases Nat.mod_two_eq_zero_or_one (invArcCount s x) with hm1 | hm1 <;>
            rcases Nat.mod_two_eq_zero_or_one (invArcCount s' x) with hm2 | hm2 <;>
            simp [hm1, hm2] at hpar ⊢ <;> omega
        · have hvf : validSpin s x = false := Bool.eq_false_iff.mpr hv
          have hv'f : validSpin s' x = false := Bool.eq_false_iff.mpr (fun h => hv (hval_iff.mpr h))
          simp [phi, hvf, hv'f, hvsx']
      · have h1 : validSpin s x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩; have h := hd fi1 hpi1; rw [hxi1] at h; cases h
        have h2 : validSpin s' x = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
          exact ha fi fi1 (by simp [s', rewireRightDefect, hfi1_def]) (by rw [hxi, hxi1])
        have h3 : validSpin s x' = false := by
          rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨hd, _⟩
          have := hd fi1 hpi1; rw [hx'_i1, hxi] at this; cases this
        simp [phi, h1, h2, h3]
    | some b =>
      by_cases hab : a = fi1
      · rw [tlGen_some_some_eq i hi (-2) s a b hpi hpi1 hab]
        simp only [evalLC, Int.add_zero]
        have hbi : b = fi := by
          have := s.symm _ _ (hab ▸ hpi); rw [hpi1] at this; exact Option.some.inj this
        have hpi' : s.partner fi = some fi1 := hab ▸ hpi
        have hpi1' : s.partner fi1 = some fi := hbi ▸ hpi1
        cases hxi : x fi <;> cases hxi1 : x fi1
        · have h1 : validSpin s x = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
            exact ha fi fi1 hpi' (by rw [hxi, hxi1])
          have h2 : validSpin s x' = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
            exact ha fi fi1 hpi' (by rw [hx'_i, hx'_i1, hxi, hxi1])
          simp [phi, h1, h2]
        · have hval_iff : validSpin s x = true ↔ validSpin s x' = true := by
            rw [validSpin_iff, validSpin_iff]
            constructor <;> rintro ⟨hd, ha⟩ <;> refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · have hk1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
              have hk2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
              rw [hx'_other k hk1 hk2]; exact hd k hk
            · by_cases h1 : u = fi
              · subst h1; rw [hpi'] at huv; cases Option.some.inj huv; rw [hx'_i, hx'_i1, hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; rw [hpi1'] at huv; cases Option.some.inj huv; rw [hx'_i, hx'_i1, hxi, hxi1]; decide
                · have hv1 : v ≠ fi := fun h => by have := s.symm _ _ huv; rw [h, hpi'] at this; exact h2 (Option.some.inj this).symm
                  have hv2 : v ≠ fi1 := fun h => by have := s.symm _ _ huv; rw [h, hpi1'] at this; exact h1 (Option.some.inj this).symm
                  rw [hx'_other u h1 h2, hx'_other v hv1 hv2]; exact ha u v huv
            · have hk1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
              have hk2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
              have := hd k hk; rw [hx'_other k hk1 hk2] at this; exact this
            · by_cases h1 : u = fi
              · subst h1; rw [hpi'] at huv; cases Option.some.inj huv; rw [hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; rw [hpi1'] at huv; cases Option.some.inj huv; rw [hxi, hxi1]; decide
                · have hv1 : v ≠ fi := fun h => by have := s.symm _ _ huv; rw [h, hpi'] at this; exact h2 (Option.some.inj this).symm
                  have hv2 : v ≠ fi1 := fun h => by have := s.symm _ _ huv; rw [h, hpi1'] at this; exact h1 (Option.some.inj this).symm
                  have := ha u v huv; rw [hx'_other u h1 h2, hx'_other v hv1 hv2] at this; exact this
          by_cases hv : validSpin s x = true
          · have hv' : validSpin s x' = true := hval_iff.mp hv
            have hpar : (invArcCount s x % 2 == 0) = !(invArcCount s x' % 2 == 0) := by
              apply countP_toggle_one (List.finRange N) (List.nodup_finRange N) fi (List.mem_finRange fi)
              · simp [hpi', hxi, hx'_i, hxi1, hfi_lt]
              · intro k _ hk1
                by_cases hk2 : k = fi1
                · subst hk2; simp [hpi1', hfi_nlt]
                · simp [hx'_other k hk1 hk2]
            simp only [phi, hv, hv', ite_true]
            rcases Nat.mod_two_eq_zero_or_one (invArcCount s x) with hm1 | hm1 <;>
              rcases Nat.mod_two_eq_zero_or_one (invArcCount s x') with hm2 | hm2 <;>
              simp [hm1, hm2] at hpar ⊢ <;> omega
          · have hvf : validSpin s x = false := Bool.eq_false_iff.mpr hv
            have hv'f : validSpin s x' = false := Bool.eq_false_iff.mpr (fun h => hv (hval_iff.mpr h))
            simp [phi, hvf, hv'f]
        · have hval_iff : validSpin s x = true ↔ validSpin s x' = true := by
            rw [validSpin_iff, validSpin_iff]
            constructor <;> rintro ⟨hd, ha⟩ <;> refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
            · have hk1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
              have hk2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
              rw [hx'_other k hk1 hk2]; exact hd k hk
            · by_cases h1 : u = fi
              · subst h1; rw [hpi'] at huv; cases Option.some.inj huv; rw [hx'_i, hx'_i1, hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; rw [hpi1'] at huv; cases Option.some.inj huv; rw [hx'_i, hx'_i1, hxi, hxi1]; decide
                · have hv1 : v ≠ fi := fun h => by have := s.symm _ _ huv; rw [h, hpi'] at this; exact h2 (Option.some.inj this).symm
                  have hv2 : v ≠ fi1 := fun h => by have := s.symm _ _ huv; rw [h, hpi1'] at this; exact h1 (Option.some.inj this).symm
                  rw [hx'_other u h1 h2, hx'_other v hv1 hv2]; exact ha u v huv
            · have hk1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
              have hk2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
              have := hd k hk; rw [hx'_other k hk1 hk2] at this; exact this
            · by_cases h1 : u = fi
              · subst h1; rw [hpi'] at huv; cases Option.some.inj huv; rw [hxi, hxi1]; decide
              · by_cases h2 : u = fi1
                · subst h2; rw [hpi1'] at huv; cases Option.some.inj huv; rw [hxi, hxi1]; decide
                · have hv1 : v ≠ fi := fun h => by have := s.symm _ _ huv; rw [h, hpi'] at this; exact h2 (Option.some.inj this).symm
                  have hv2 : v ≠ fi1 := fun h => by have := s.symm _ _ huv; rw [h, hpi1'] at this; exact h1 (Option.some.inj this).symm
                  have := ha u v huv; rw [hx'_other u h1 h2, hx'_other v hv1 hv2] at this; exact this
          by_cases hv : validSpin s x = true
          · have hv' : validSpin s x' = true := hval_iff.mp hv
            have hpar : (invArcCount s x % 2 == 0) = !(invArcCount s x' % 2 == 0) := by
              apply countP_toggle_one (List.finRange N) (List.nodup_finRange N) fi (List.mem_finRange fi)
              · simp [hpi', hxi, hx'_i, hxi1, hfi_lt]
              · intro k _ hk1
                by_cases hk2 : k = fi1
                · subst hk2; simp [hpi1', hfi_nlt]
                · simp [hx'_other k hk1 hk2]
            simp only [phi, hv, hv', ite_true]
            rcases Nat.mod_two_eq_zero_or_one (invArcCount s x) with hm1 | hm1 <;>
              rcases Nat.mod_two_eq_zero_or_one (invArcCount s x') with hm2 | hm2 <;>
              simp [hm1, hm2] at hpar ⊢ <;> omega
          · have hvf : validSpin s x = false := Bool.eq_false_iff.mpr hv
            have hv'f : validSpin s x' = false := Bool.eq_false_iff.mpr (fun h => hv (hval_iff.mpr h))
            simp [phi, hvf, hv'f]
        · have h1 : validSpin s x = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
            exact ha fi fi1 hpi' (by rw [hxi, hxi1])
          have h2 : validSpin s x' = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
            exact ha fi fi1 hpi' (by rw [hx'_i, hx'_i1, hxi, hxi1])
          simp [phi, h1, h2]
      · rw [tlGen_some_some_ne i hi (-2) s a b hpi hpi1 hab]
        simp only [evalLC, Int.one_mul, Int.add_zero]
        let s' := rewireTwoArcs s fi a b hi hpi hpi1 hab
        change phi s x + phi s' x = phi s x'
        have hdist := two_arcs_distinct s fi a b hi hpi hpi1 hab
        have hxa' : x' a = x a := hx'_other a hdist.1 hab
        have hxb' : x' b = x b := hx'_other b hdist.2.2.1 hdist.2.1
        by_cases hsame_x : x fi = x fi1
        · have hx_eq : x' = x := by
            funext k
            by_cases hk1 : k = fi
            · subst hk1; rw [hx'_i, hsame_x]
            · by_cases hk2 : k = fi1
              · subst hk2; rw [hx'_i1, hsame_x]
              · exact hx'_other k hk1 hk2
          have hvs' : validSpin s' x = false := by
            rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
            exact ha fi fi1 (by simp [s', rewireTwoArcs, hfi1_def]) hsame_x
          rw [hx_eq]; simp [phi, hvs']
        · have hval_rest : ∀ (u v : Fin N),
              u ≠ fi → u ≠ fi1 → u ≠ a → u ≠ b → s.partner u = some v →
              v ≠ fi ∧ v ≠ fi1 ∧ v ≠ a ∧ v ≠ b := by
            intro u v hu1 hu2 hu3 hu4 huv
            have hsym := s.symm u v huv
            refine ⟨fun h => by rw [h, hpi] at hsym; exact hu3 (Option.some.inj hsym).symm,
                    fun h => by rw [h, hpi1] at hsym; exact hu4 (Option.some.inj hsym).symm,
                    fun h => by rw [h, s.symm _ _ hpi] at hsym; exact hu1 (Option.some.inj hsym).symm,
                    fun h => by rw [h, s.symm _ _ hpi1] at hsym; exact hu2 (Option.some.inj hsym).symm⟩
          have hord : (a.val < fi.val ∧ fi1.val < b.val) ∨
                      (b.val < a.val ∧ a.val < fi.val) ∨
                      (fi1.val < b.val ∧ b.val < a.val) := by
            have hfi1_v : fi1.val = fi.val + 1 := rfl
            have ha_ne_i : a.val ≠ fi.val := fun h => hdist.1 (Fin.ext h)
            have ha_ne_i1 : a.val ≠ fi1.val := fun h => hab (Fin.ext h)
            have hb_ne_i : b.val ≠ fi.val := fun h => hdist.2.2.1 (Fin.ext h)
            have hb_ne_i1 : b.val ≠ fi1.val := fun h => hdist.2.1 (Fin.ext h)
            rcases Nat.lt_trichotomy a.val fi.val with hai | hai | hia
            · rcases Nat.lt_trichotomy b.val fi.val with hbi | hbi | hib
              · have hnc := s.noncross b fi1 fi a (s.symm _ _ hpi1) hpi hbi (Nat.lt_succ_self i)
                exact Or.inr (Or.inl ⟨hnc.1, hai⟩)
              · exact absurd hbi hb_ne_i
              · exact Or.inl ⟨hai, by omega⟩
            · exact absurd hai ha_ne_i
            · have hia1 : fi1.val < a.val := by omega
              have hnc := s.noncross fi a fi1 b hpi hpi1 (Nat.lt_succ_self i) hia1
              exact Or.inr (Or.inr ⟨by omega, hnc.2⟩)
          let cnt4 (st : LinkState N) (y : Fin N → Bool) : Nat :=
            ([fi, fi1, a, b]).countP (fun k =>
              match st.partner k with
              | some j => decide (k.val < j.val) && y k
              | none => false)
          have hcount_split : ∀ (st₁ st₂ : LinkState N) (y₁ y₂ : Fin N → Bool),
              (∀ k, k ≠ fi → k ≠ fi1 → k ≠ a → k ≠ b → st₁.partner k = st₂.partner k ∧ y₁ k = y₂ k) →
              (invArcCount st₁ y₁ + cnt4 st₂ y₂) % 2 = (invArcCount st₂ y₂ + cnt4 st₁ y₁) % 2 := by
            intro st₁ st₂ y₁ y₂ hagree
            have hnodup4 : ([fi, fi1, a, b] : List (Fin N)).Nodup := by
              have hbi1 : b ≠ fi1 := hfi1_def ▸ hdist.2.1
              rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              refine ⟨?_, ?_, by simp [hdist.2.2.2], List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil⟩
              · rintro (h | h | h)
                · exact hne_i h
                · exact hdist.1 h.symm
                · exact hdist.2.2.1 h.symm
              · rintro (h | h)
                · exact hab h.symm
                · exact hbi1 h.symm
            have hpart : ∀ (p : Fin N → Bool),
                (List.finRange N).countP p =
                  ([fi, fi1, a, b]).countP p +
                  ((List.finRange N).filter (fun k => k != fi && k != fi1 && k != a && k != b)).countP p := by
              intro p
              have hsum : ∀ (l : List (Fin N)),
                  l.countP p =
                    (l.filter (fun k => !(k != fi && k != fi1 && k != a && k != b))).countP p +
                    (l.filter (fun k => k != fi && k != fi1 && k != a && k != b)).countP p := by
                intro l
                induction l with
                | nil => rfl
                | cons z rest ihr =>
                  by_cases hz : (z != fi && z != fi1 && z != a && z != b) = true
                  · simp only [List.filter_cons, hz, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
                      List.countP_cons, ihr]; omega
                  · have hzf : (z != fi && z != fi1 && z != a && z != b) = false := Bool.eq_false_iff.mpr hz
                    simp only [List.filter_cons, hzf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                      List.countP_cons, ihr]; omega
              rw [hsum (List.finRange N)]
              congr 1
              have hperm_cp : ∀ (l₁ l₂ : List (Fin N)), l₁.Nodup → l₂.Nodup →
                  (∀ z, z ∈ l₁ ↔ z ∈ l₂) → l₁.countP p = l₂.countP p := by
                intro l₁
                induction l₁ with
                | nil =>
                  intro l₂ _ _ hiff
                  cases l₂ with
                  | nil => rfl
                  | cons z _ => exact absurd ((hiff z).mpr List.mem_cons_self) (by simp)
                | cons z tl ih =>
                  intro l₂ hnd1 hnd2 hiff
                  rw [List.nodup_cons] at hnd1
                  have hz2 : z ∈ l₂ := (hiff z).mp List.mem_cons_self
                  have her : ∀ (l : List (Fin N)), l.Nodup → z ∈ l →
                      l.countP p = (if p z then 1 else 0) + (l.erase z).countP p := by
                    intro l hndl hzl
                    induction l with
                    | nil => cases hzl
                    | cons w rest ihr =>
                      rw [List.nodup_cons] at hndl
                      by_cases hwz : w = z
                      · subst hwz; simp [List.erase_cons_head, List.countP_cons]; omega
                      · have hne : (w == z) = false := beq_false_of_ne hwz
                        have hzrest : z ∈ rest := by cases hzl with | head => exact absurd rfl hwz | tail _ hr => exact hr
                        simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, List.countP_cons]
                        rw [ihr hndl.2 hzrest]; omega
                  rw [List.countP_cons, her l₂ hnd2 hz2]
                  have hrest := ih (l₂.erase z) hnd1.2 (hnd2.erase z) (fun w => by
                    rw [List.Nodup.mem_erase_iff hnd2]
                    constructor
                    · intro hwtl; exact ⟨fun hwz => hnd1.1 (hwz ▸ hwtl), (hiff w).mp (List.mem_cons_of_mem z hwtl)⟩
                    · rintro ⟨hne, hw2⟩
                      cases (hiff w).mpr hw2 with
                      | head => exact absurd rfl hne
                      | tail _ hwtl => exact hwtl)
                  omega
              apply hperm_cp _ _ ((List.nodup_finRange N).filter _) hnodup4
              intro z
              simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
              by_cases h1 : z = fi <;> by_cases h2 : z = fi1 <;> by_cases h3 : z = a <;> by_cases h4 : z = b <;>
                simp [h1, h2, h3, h4]
            unfold invArcCount cnt4
            rw [hpart, hpart]
            have hrest_eq :
                ((List.finRange N).filter (fun k => k != fi && k != fi1 && k != a && k != b)).countP
                  (fun k => match st₁.partner k with | some j => decide (k.val < j.val) && y₁ k | none => false) =
                ((List.finRange N).filter (fun k => k != fi && k != fi1 && k != a && k != b)).countP
                  (fun k => match st₂.partner k with | some j => decide (k.val < j.val) && y₂ k | none => false) := by
              apply countP_congr_mod2
              intro k hk
              rw [List.mem_filter] at hk
              have hk' := hk.2
              have h1 : k ≠ fi := by intro h; subst h; simp at hk'
              have h2 : k ≠ fi1 := by intro h; subst h; simp at hk'
              have h3 : k ≠ a := by intro h; subst h; simp at hk'
              have h4 : k ≠ b := by intro h; subst h; simp at hk'
              have hag := hagree k h1 h2 h3 h4
              rw [hag.1, hag.2]
            rw [hrest_eq]
            omega
          by_cases hxa_eq : x a = x fi
          · have hvsx : validSpin s x = false := by
              rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
              exact ha fi a hpi hxa_eq.symm
            have hval_iff : validSpin s' x = true ↔ validSpin s x' = true := by
              rw [validSpin_iff, validSpin_iff]
              constructor
              · rintro ⟨hd, ha⟩
                have hxab : x a ≠ x b := ha a b (by simp [s', rewireTwoArcs, hfi1_def, hdist.1, hab])
                refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
                · have hk1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
                  have hk2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
                  have hk3 : k ≠ a := fun h => by rw [h, s.symm _ _ hpi] at hk; cases hk
                  have hk4 : k ≠ b := fun h => by rw [h, s.symm _ _ hpi1] at hk; cases hk
                  rw [hx'_other k hk1 hk2]
                  exact hd k (by simp [s', rewireTwoArcs, hfi1_def, hk1, hk2, hk3, hk4, hk])
                · by_cases h1 : u = fi
                  · subst h1; rw [hpi] at huv; cases Option.some.inj huv
                    rw [hx'_i, hxa', hxa_eq]; exact Ne.symm hsame_x
                  · by_cases h2 : u = fi1
                    · subst h2; rw [hpi1] at huv; cases Option.some.inj huv
                      rw [hx'_i1, hxb', ← hxa_eq]; exact hxab
                    · by_cases h3 : u = a
                      · subst h3; rw [s.symm _ _ hpi] at huv; cases Option.some.inj huv
                        rw [hxa', hx'_i, hxa_eq]; exact hsame_x
                      · by_cases h4 : u = b
                        · subst h4; rw [s.symm _ _ hpi1] at huv; cases Option.some.inj huv
                          rw [hxb', hx'_i1, ← hxa_eq]; exact Ne.symm hxab
                        · have hv := hval_rest u v h1 h2 h3 h4 huv
                          rw [hx'_other u h1 h2, hx'_other v hv.1 hv.2.1]
                          exact ha u v (by simp [s', rewireTwoArcs, hfi1_def, h1, h2, h3, h4, huv])
              · rintro ⟨hd, ha⟩
                have hxbfi : x b ≠ x fi := by
                  have := ha fi1 b hpi1; rw [hx'_i1, hxb'] at this; exact Ne.symm this
                refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
                · simp only [s', rewireTwoArcs, hfi1_def] at hk
                  by_cases h1 : k = fi
                  · subst h1; simp at hk
                  · by_cases h2 : k = fi1
                    · subst h2; simp [h1] at hk
                    · by_cases h3 : k = a
                      · subst h3; simp [h1, h2] at hk
                      · by_cases h4 : k = b
                        · subst h4; simp [h1, h2, h3] at hk
                        · simp [h1, h2, h3, h4] at hk
                          have := hd k hk; rw [hx'_other k h1 h2] at this; exact this
                · simp only [s', rewireTwoArcs, hfi1_def] at huv
                  by_cases h1 : u = fi
                  · subst h1; simp at huv; subst huv; exact hsame_x
                  · by_cases h2 : u = fi1
                    · subst h2; simp [h1] at huv; subst huv; exact Ne.symm hsame_x
                    · by_cases h3 : u = a
                      · subst h3; simp [h1, h2] at huv; subst huv; rw [hxa_eq]; exact Ne.symm hxbfi
                      · by_cases h4 : u = b
                        · subst h4; simp [h1, h2, h3] at huv; subst huv; rw [hxa_eq]; exact hxbfi
                        · simp [h1, h2, h3, h4] at huv
                          have hv := hval_rest u v h1 h2 h3 h4 huv
                          have := ha u v huv; rw [hx'_other u h1 h2, hx'_other v hv.1 hv.2.1] at this; exact this
            by_cases hv' : validSpin s' x = true
            · have hvx' : validSpin s x' = true := hval_iff.mp hv'
              have hxb_eq : x b = x fi1 := by
                rw [validSpin_iff] at hv'
                have hxab := hv'.2 a b (by simp [s', rewireTwoArcs, hfi1_def, hdist.1, hab])
                cases h1 : x fi <;> cases h2 : x fi1 <;> cases h3 : x b <;> simp_all
              have hcs := hcount_split s' s x x' (fun k h1 h2 h3 h4 =>
                ⟨by simp [s', rewireTwoArcs, hfi1_def, h1, h2, h3, h4], (hx'_other k h1 h2).symm⟩)
              have hcnt4_eq : cnt4 s' x % 2 = cnt4 s x' % 2 := by
                have hpa := s.symm _ _ hpi
                have hpb := s.symm _ _ hpi1
                have hbi1 : b ≠ fi1 := hfi1_def ▸ hdist.2.1
                dsimp [cnt4]
                simp only [List.countP_cons, List.countP_nil, s', rewireTwoArcs, hfi1_def, hpi, hpi1,
                  hpa, hpb, hne_i, hne_i.symm, hdist.1, hab, hdist.2.2.1, hbi1,
                  hdist.2.2.2, Ne.symm hdist.2.2.2, ite_true, ite_false, hx'_i, hx'_i1, hxa', hxb', hxa_eq, hxb_eq]
                rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have ho1 : fi.val < fi1.val := Nat.lt_succ_self i
                  have ho2 : ¬ (fi1.val < fi.val) := by omega
                  have ho3 : a.val < b.val := by omega
                  have ho4 : ¬ (b.val < a.val) := by omega
                  have ho5 : ¬ (fi.val < a.val) := by omega
                  have ho6 : ¬ (b.val < fi1.val) := by omega
                  simp [ho1, ho2, ho3, ho4, ho5, ho6, h1, h2]
                · have ho1 : fi.val < fi1.val := Nat.lt_succ_self i
                  have ho2 : ¬ (fi1.val < fi.val) := by omega
                  have ho3 : ¬ (a.val < b.val) := by omega
                  have ho4 : b.val < fi1.val := by omega
                  have ho5 : ¬ (fi.val < a.val) := by omega
                  have ho6 : ¬ (fi1.val < b.val) := by omega
                  simp [ho1, ho2, ho3, ho4, ho5, ho6, h1, h2]
                · have ho1 : fi.val < fi1.val := Nat.lt_succ_self i
                  have ho2 : ¬ (fi1.val < fi.val) := by omega
                  have ho3 : ¬ (a.val < b.val) := by omega
                  have ho4 : fi.val < a.val := by omega
                  have ho5 : ¬ (a.val < fi.val) := by omega
                  have ho6 : ¬ (b.val < fi1.val) := by omega
                  simp [ho1, ho2, ho3, ho4, ho5, ho6, h1, h2]
                  cases hxi : x fi <;> cases hxi1 : x fi1 <;> simp [hxi, hxi1] at hsame_x ⊢
              have hmod : invArcCount s' x % 2 = invArcCount s x' % 2 := by omega
              simp [phi, hvsx, hv', hvx', hmod]
            · have hv'f : validSpin s' x = false := Bool.eq_false_iff.mpr hv'
              have hvx'f : validSpin s x' = false := Bool.eq_false_iff.mpr (fun h => hv' (hval_iff.mpr h))
              simp [phi, hvsx, hv'f, hvx'f]
          · have hxa_eq1 : x a = x fi1 := by
              cases h1 : x fi <;> cases h2 : x fi1 <;> cases h3 : x a <;> simp_all
            have hvsx' : validSpin s x' = false := by
              rw [Bool.eq_false_iff, ne_eq]; simp only [validSpin_iff]; rintro ⟨_, ha⟩
              exact ha fi a hpi (by rw [hx'_i, hxa', hxa_eq1])
            have hval_iff : validSpin s x = true ↔ validSpin s' x = true := by
              rw [validSpin_iff, validSpin_iff]
              constructor
              · rintro ⟨hd, ha⟩
                have hxb_eq : x b = x fi := by
                  have := ha fi1 b hpi1
                  cases h1 : x fi <;> cases h2 : x fi1 <;> cases h3 : x b <;> simp_all
                refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
                · simp only [s', rewireTwoArcs, hfi1_def] at hk
                  by_cases h1 : k = fi
                  · subst h1; simp at hk
                  · by_cases h2 : k = fi1
                    · subst h2; simp [h1] at hk
                    · by_cases h3 : k = a
                      · subst h3; simp [h1, h2] at hk
                      · by_cases h4 : k = b
                        · subst h4; simp [h1, h2, h3] at hk
                        · simp [h1, h2, h3, h4] at hk; exact hd k hk
                · simp only [s', rewireTwoArcs, hfi1_def] at huv
                  by_cases h1 : u = fi
                  · subst h1; simp at huv; subst huv; exact hsame_x
                  · by_cases h2 : u = fi1
                    · subst h2; simp [h1] at huv; subst huv; exact Ne.symm hsame_x
                    · by_cases h3 : u = a
                      · subst h3; simp [h1, h2] at huv; subst huv; rw [hxa_eq1, hxb_eq]; exact Ne.symm hsame_x
                      · by_cases h4 : u = b
                        · subst h4; simp [h1, h2, h3] at huv; subst huv; rw [hxa_eq1, hxb_eq]; exact hsame_x
                        · simp [h1, h2, h3, h4] at huv; exact ha u v huv
              · rintro ⟨hd, ha⟩
                have hxb_eq : x b = x fi := by
                  have hxab := ha a b (by simp [s', rewireTwoArcs, hfi1_def, hdist.1, hab])
                  cases h1 : x fi <;> cases h2 : x fi1 <;> cases h3 : x b <;> simp_all
                refine ⟨fun k hk => ?_, fun u v huv => ?_⟩
                · have hk1 : k ≠ fi := fun h => by rw [h, hpi] at hk; cases hk
                  have hk2 : k ≠ fi1 := fun h => by rw [h, hpi1] at hk; cases hk
                  have hk3 : k ≠ a := fun h => by rw [h, s.symm _ _ hpi] at hk; cases hk
                  have hk4 : k ≠ b := fun h => by rw [h, s.symm _ _ hpi1] at hk; cases hk
                  exact hd k (by simp [s', rewireTwoArcs, hfi1_def, hk1, hk2, hk3, hk4, hk])
                · by_cases h1 : u = fi
                  · subst h1; rw [hpi] at huv; cases Option.some.inj huv; exact Ne.symm hxa_eq
                  · by_cases h2 : u = fi1
                    · subst h2; rw [hpi1] at huv; cases Option.some.inj huv; rw [hxb_eq]; exact Ne.symm hsame_x
                    · by_cases h3 : u = a
                      · subst h3; rw [s.symm _ _ hpi] at huv; cases Option.some.inj huv; exact hxa_eq
                      · by_cases h4 : u = b
                        · subst h4; rw [s.symm _ _ hpi1] at huv; cases Option.some.inj huv; rw [hxb_eq]; exact hsame_x
                        · exact ha u v (by simp [s', rewireTwoArcs, hfi1_def, h1, h2, h3, h4, huv])
            by_cases hv : validSpin s x = true
            · have hv' : validSpin s' x = true := hval_iff.mp hv
              have hxb_eq : x b = x fi := by
                rw [validSpin_iff] at hv'
                have hxab := hv'.2 a b (by simp [s', rewireTwoArcs, hfi1_def, hdist.1, hab])
                cases h1 : x fi <;> cases h2 : x fi1 <;> cases h3 : x b <;> simp_all
              have hcs := hcount_split s s' x x (fun k h1 h2 h3 h4 =>
                ⟨by simp [s', rewireTwoArcs, hfi1_def, h1, h2, h3, h4], rfl⟩)
              have hcnt4_opp : (cnt4 s x + cnt4 s' x) % 2 = 1 := by
                have hpa := s.symm _ _ hpi
                have hpb := s.symm _ _ hpi1
                have hbi1 : b ≠ fi1 := hfi1_def ▸ hdist.2.1
                dsimp [cnt4]
                simp only [List.countP_cons, List.countP_nil, s', rewireTwoArcs, hfi1_def, hpi, hpi1,
                  hpa, hpb, hne_i, hne_i.symm, hdist.1, hab, hdist.2.2.1, hbi1,
                  hdist.2.2.2, Ne.symm hdist.2.2.2, ite_true, ite_false, hxa_eq1, hxb_eq]
                rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have ho1 : fi.val < fi1.val := Nat.lt_succ_self i
                  have ho2 : ¬ (fi1.val < fi.val) := by omega
                  have ho3 : a.val < b.val := by omega
                  have ho4 : ¬ (b.val < a.val) := by omega
                  have ho5 : ¬ (fi.val < a.val) := by omega
                  have ho6 : ¬ (b.val < fi1.val) := by omega
                  simp [ho1, ho2, ho3, ho4, ho5, ho6, h1, h2]
                  cases hxi : x fi <;> cases hxi1 : x fi1 <;> simp [hxi, hxi1] at hsame_x ⊢
                · have ho1 : fi.val < fi1.val := Nat.lt_succ_self i
                  have ho2 : ¬ (fi1.val < fi.val) := by omega
                  have ho3 : ¬ (a.val < b.val) := by omega
                  have ho4 : b.val < fi1.val := by omega
                  have ho5 : ¬ (fi.val < a.val) := by omega
                  have ho6 : ¬ (fi1.val < b.val) := by omega
                  simp [ho1, ho2, ho3, ho4, ho5, ho6, h1, h2]
                  cases hxi : x fi <;> cases hxi1 : x fi1 <;> simp [hxi, hxi1] at hsame_x ⊢
                · have ho1 : fi.val < fi1.val := Nat.lt_succ_self i
                  have ho2 : ¬ (fi1.val < fi.val) := by omega
                  have ho3 : ¬ (a.val < b.val) := by omega
                  have ho4 : fi.val < a.val := by omega
                  have ho5 : ¬ (a.val < fi.val) := by omega
                  have ho6 : ¬ (b.val < fi1.val) := by omega
                  simp [ho1, ho2, ho3, ho4, ho5, ho6, h1, h2]
                  cases hxi : x fi <;> cases hxi1 : x fi1 <;> simp [hxi, hxi1] at hsame_x ⊢
              have hmod : (invArcCount s x + invArcCount s' x) % 2 = 1 := by omega
              simp only [phi, hv, hv', hvsx', ite_true]
              by_cases hm : invArcCount s x % 2 = 0
              · have hm' : invArcCount s' x % 2 ≠ 0 := by omega
                simp [hm, hm']
              · have hm' : invArcCount s' x % 2 = 0 := by omega
                simp [hm, hm']
            · have hvf : validSpin s x = false := Bool.eq_false_iff.mpr hv
              have hv'f : validSpin s' x = false := Bool.eq_false_iff.mpr (fun h => hv (hval_iff.mpr h))
              simp [phi, hvf, hv'f, hvsx']

theorem phiLC_onePlusTL {N : Nat} (i : Nat) (hi : i + 1 < N) (u : LC N) (x : Fin N → Bool) :
    phiLC (bindLC (onePlusTL i hi (-2)) u) x = phiLC u (fun k => x (swapFin i hi k)) := by
  unfold phiLC
  rw [evalLC_bindLC]
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLC]
    rw [ih]
    have h1 := phi_intertwines_one_plus_U i hi s x
    unfold phiLC at h1
    rw [h1]

/-- Number of arcs in `s : LinkState N` (`= Ly - d + 1` in sector `d`). -/
def arcCount {N : Nat} (s : LinkState N) : Nat :=
  (List.finRange N).countP (fun a =>
    match s.partner a with
    | some b => decide (a.val < b.val)
    | none => false)

/-- Action of strand reversal `R` under `Φ`: reverses every singlet orientation,
multiplying by `(-1)^(arcCount s)`. -/
theorem phi_revState {N : Nat} (s : LinkState N) (x : Fin N → Bool) :
    phi (revState s) x = (if arcCount s % 2 = 0 then 1 else -1) * phi s (fun k => x (revFin k)) := by
  let x' : Fin N → Bool := fun k => x (revFin k)
  have hval_iff : validSpin (revState s) x = true ↔ validSpin s x' = true := by
    rw [validSpin_iff, validSpin_iff]
    constructor
    · rintro ⟨hd, ha⟩
      refine ⟨fun k hk => ?_, fun a b hab => ?_⟩
      · have hrev : (revState s).partner (revFin k) = none := by simp [revState, revFin_revFin, hk]
        exact hd (revFin k) hrev
      · have hrev : (revState s).partner (revFin a) = some (revFin b) := by
          simp [revState, revFin_revFin, hab]
        exact ha (revFin a) (revFin b) hrev
    · rintro ⟨hd, ha⟩
      refine ⟨fun k hk => ?_, fun a b hab => ?_⟩
      · cases hp : s.partner (revFin k) with
        | none => have h1 := hd (revFin k) hp; dsimp [x'] at h1; rw [revFin_revFin] at h1; exact h1
        | some j => simp [revState, hp] at hk
      · cases hp : s.partner (revFin a) with
        | none => simp [revState, hp] at hab
        | some b' =>
          simp only [revState, hp, Option.map_some] at hab
          have hb : b = revFin b' := (Option.some.inj hab).symm
          have h1 := ha (revFin a) b' hp
          dsimp [x'] at h1
          rw [revFin_revFin, ← hb] at h1
          exact h1
  by_cases hv : validSpin (revState s) x = true
  · have hvx' : validSpin s x' = true := hval_iff.mp hv
    rw [validSpin_iff] at hvx'
    -- On `s`, every arc `(a < b)` maps to `(revFin b < revFin a)` on `revState s`!
    -- Since `x' a ≠ x' b`, exactly ONE of `x' a` and `x' b` (`= x (revFin b)`) is true!
    -- Hence `invArcCount (revState s) x + invArcCount s x' = arcCount s`!
    have hsum_arcs : invArcCount (revState s) x + invArcCount s x' = arcCount s := by
      -- Map `invArcCount (revState s) x` via involution `revFin`:
      have hmap_rev : invArcCount (revState s) x =
          (List.finRange N).countP (fun b =>
            match s.partner b with
            | some a => decide (a.val < b.val) && x (revFin b)
            | none => false) := by
        unfold invArcCount
        -- List.finRange N is invariant under `revFin`
        have hperm_cp : ∀ (p : Fin N → Bool) (l₁ l₂ : List (Fin N)), l₁.Nodup → l₂.Nodup →
            (∀ z, z ∈ l₁ ↔ z ∈ l₂) → l₁.countP p = l₂.countP p := by
          intro p l₁
          induction l₁ with
          | nil =>
            intro l₂ _ _ hiff
            cases l₂ with | nil => rfl | cons z _ => exact absurd ((hiff z).mpr List.mem_cons_self) (by simp)
          | cons z tl ih =>
            intro l₂ hnd1 hnd2 hiff
            rw [List.nodup_cons] at hnd1
            have hz2 : z ∈ l₂ := (hiff z).mp List.mem_cons_self
            have her : ∀ (l : List (Fin N)), l.Nodup → z ∈ l →
                l.countP p = (if p z then 1 else 0) + (l.erase z).countP p := by
              intro l hndl hzl
              induction l with
              | nil => cases hzl
              | cons w rest ihr =>
                rw [List.nodup_cons] at hndl
                by_cases hwz : w = z
                · subst hwz; simp [List.erase_cons_head, List.countP_cons]; omega
                · have hne : (w == z) = false := beq_false_of_ne hwz
                  have hzrest : z ∈ rest := by cases hzl with | head => exact absurd rfl hwz | tail _ hr => exact hr
                  simp only [List.erase_cons, hne, Bool.false_eq_true, ite_false, List.countP_cons]
                  rw [ihr hndl.2 hzrest]; omega
            rw [List.countP_cons, her l₂ hnd2 hz2]
            have hrest := ih (l₂.erase z) hnd1.2 (hnd2.erase z) (fun w => by
              rw [List.Nodup.mem_erase_iff hnd2]
              constructor
              · intro hwtl; exact ⟨fun hwz => hnd1.1 (hwz ▸ hwtl), (hiff w).mp (List.mem_cons_of_mem z hwtl)⟩
              · rintro ⟨hne, hw2⟩
                cases (hiff w).mpr hw2 with
                | head => exact absurd rfl hne
                | tail _ hwtl => exact hwtl)
            omega
        have hmap_eq : ((List.finRange N).map revFin).countP (fun k =>
            match (revState s).partner k with
            | some j => decide (k.val < j.val) && x k
            | none => false) =
            (List.finRange N).countP (fun b =>
              match s.partner b with
              | some a => decide (a.val < b.val) && x (revFin b)
              | none => false) := by
          have hl : ∀ (l : List (Fin N)),
              (l.map revFin).countP (fun k => match (revState s).partner k with | some j => decide (k.val < j.val) && x k | none => false) =
              l.countP (fun b => match s.partner b with | some a => decide (a.val < b.val) && x (revFin b) | none => false) := by
            intro l
            induction l with
            | nil => rfl
            | cons b tl ih =>
              simp only [List.map_cons, List.countP_cons, ih]
              congr 1
              simp only [revState, revFin_revFin]
              cases hp : s.partner b with
              | none => simp
              | some a =>
                simp only [Option.map_some]
                have hcmp : ((revFin b).val < (revFin a).val) ↔ (a.val < b.val) := by
                  simp only [revFin]; omega
                by_cases hab : a.val < b.val
                · have h1 : (revFin b).val < (revFin a).val := hcmp.mpr hab
                  simp [hab, h1]
                · have h1 : ¬ ((revFin b).val < (revFin a).val) := fun h => hab (hcmp.mp h)
                  simp [hab, h1]
          exact hl (List.finRange N)
        rw [← hmap_eq]
        apply hperm_cp _ (List.finRange N) ((List.finRange N).map revFin) (List.nodup_finRange N)
        · have hmap_nodup : ∀ (l : List (Fin N)), l.Nodup → (l.map revFin).Nodup := by
            intro l hnd
            induction l with
            | nil => simp
            | cons a tl ih =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.nodup_cons, List.mem_map]
              refine ⟨?_, ih hnd.2⟩
              rintro ⟨b, hb, hab⟩
              exact hnd.1 (revFin_inj hab ▸ hb)
          exact hmap_nodup (List.finRange N) (List.nodup_finRange N)
        · intro z; simp only [List.mem_finRange, List.mem_map, true_and, true_iff]; exact ⟨revFin z, revFin_revFin z⟩
      -- Also swap `b` with `s.partner b` in that second countP via the partner involution!
      let τ : Fin N → Fin N := fun k => match s.partner k with | some j => j | none => k
      have hτ : ∀ k, τ (τ k) = k := fun k => by
        dsimp [τ]; cases hp : s.partner k with | none => rw [hp] | some j => rw [s.symm k j hp]
      have hsum_τ : ∀ (p q : Fin N → Bool),
          (List.finRange N).countP p = (List.finRange N).countP (fun k => p (τ k)) := by
        intro p q
        -- Use foldlSum_involution_eq on `fun k => if p k then 1 else 0`!
        have hc : ∀ (f : Fin N → Bool) (l : List (Fin N)),
            l.countP f = foldlSum (fun k => if f k then 1 else 0) l := by
          intro f l
          induction l with
          | nil => simp [foldlSum]
          | cons a tl ih => rw [List.countP_cons, foldlSum_cons, ih]; cases f a <;> simp <;> omega
        rw [hc, hc, foldlSum_involution_eq (fun k => if p k then 1 else 0) τ hτ]
      rw [hmap_rev]
      rw [hsum_τ _ (fun _ => true)]
      -- Now for every `a`: `(match s.partner (τ a) ...)` + `(match s.partner a ...)` = `arcCount s`!
      have hjoin : ∀ (f₁ f₂ : Fin N → Bool) (l : List (Fin N)),
          (∀ k ∈ l, !(f₁ k && f₂ k) = true) →
          l.countP f₁ + l.countP f₂ = l.countP (fun k => f₁ k || f₂ k) := by
        intro f₁ f₂ l hdisj
        induction l with
        | nil => rfl
        | cons a tl ih =>
          have hd := hdisj a List.mem_cons_self
          have ihtl := ih (fun k hk => hdisj k (List.mem_cons_of_mem a hk))
          simp only [List.countP_cons]
          cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp [h1, h2] at hd ⊢ <;> omega
      unfold invArcCount
      rw [hjoin]
      · unfold arcCount
        congr 1; funext a
        dsimp [τ]
        have hor : s.partner a = none ∨ ∃ b, s.partner a = some b := by
          cases s.partner a with | none => exact Or.inl rfl | some b => exact Or.inr ⟨b, rfl⟩
        rcases hor with ha | ⟨b, ha⟩
        · simp [ha]
        · have hsym := s.symm a b ha
          have hne := hvx'.2 a b ha
          simp only [ha, hsym]
          by_cases hlt : a.val < b.val
          · have hnot : ¬ (b.val < a.val) := by omega
            simp only [decide_eq_true hlt, Bool.true_and]
            dsimp [x'] at hne ⊢
            cases hxa : x (revFin a) <;> cases hxb : x (revFin b) <;> simp [hxa, hxb] at hne ⊢
          · simp only [decide_eq_false hlt, Bool.false_and, Bool.false_or]
      · intro a _
        dsimp [τ]
        have hor : s.partner a = none ∨ ∃ b, s.partner a = some b := by
          cases s.partner a with | none => exact Or.inl rfl | some b => exact Or.inr ⟨b, rfl⟩
        rcases hor with ha | ⟨b, ha⟩
        · simp [ha]
        · have hsym := s.symm a b ha
          have hne := hvx'.2 a b ha
          dsimp [x'] at hne ⊢
          simp only [ha, hsym]
          by_cases hlt : a.val < b.val
          · have hnot : ¬ (b.val < a.val) := by omega
            simp only [decide_eq_true hlt, Bool.true_and]
            cases hxa : x (revFin a) <;> cases hxb : x (revFin b) <;> simp [hxa, hxb] at hne ⊢
          · simp [hlt]
    have hpar_eq : (if invArcCount (revState s) x % 2 = 0 then (1 : Int) else -1) =
        (if arcCount s % 2 = 0 then 1 else -1) * (if invArcCount s x' % 2 = 0 then 1 else -1) := by
      have h1 : invArcCount (revState s) x % 2 = (arcCount s - invArcCount s x') % 2 := by omega
      by_cases ha : arcCount s % 2 = 0 <;> by_cases hb : invArcCount s x' % 2 = 0
      · have : invArcCount (revState s) x % 2 = 0 := by omega
        simp [ha, hb, this]
      · have : invArcCount (revState s) x % 2 ≠ 0 := by omega
        simp [ha, hb, this]
      · have : invArcCount (revState s) x % 2 ≠ 0 := by omega
        simp [ha, hb, this]
      · have : invArcCount (revState s) x % 2 = 0 := by omega
        simp [ha, hb, this]
    dsimp only [x'] at hval_iff ⊢
    simp only [phi, hv, hval_iff.mp hv, ite_true]
    exact hpar_eq
  · have hvf : validSpin (revState s) x = false := Bool.eq_false_iff.mpr hv
    have hvx'f : validSpin s x' = false := Bool.eq_false_iff.mpr (fun h => hv (hval_iff.mpr h))
    have hp1 : phi (revState s) x = 0 := by unfold phi; rw [hvf]; rfl
    have hp2 : phi s x' = 0 := by unfold phi; rw [hvx'f]; rfl
    dsimp only [x'] at hp2
    rw [hp1, hp2, Int.mul_zero]

/-- Even-index transposition product on `Fin (2*Ly + 1)`: `(1,2), (3,4), ..., (2*Ly-1, 2*Ly)`. -/
def evenPerm (Ly : Nat) (k : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
  if h0 : k.val = 0 then k
  else if h1 : k.val % 2 = 1 then ⟨k.val + 1, by have := k.isLt; omega⟩
  else ⟨k.val - 1, by have := k.isLt; omega⟩

/-- Odd-index transposition product on `Fin (2*Ly + 1)`: `(0,1), (2,3), ..., (2*Ly-2, 2*Ly-1)`. -/
def oddPerm (Ly : Nat) (k : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
  if hlast : k.val = 2 * Ly then k
  else if h0 : k.val % 2 = 0 then ⟨k.val + 1, by have := k.isLt; omega⟩
  else ⟨k.val - 1, by have := k.isLt; omega⟩

def cyclePerm (Ly : Nat) (k : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
  evenPerm Ly (oddPerm Ly k)

def halfCyclePerm (Ly : Nat) (k : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
  evenPerm Ly (revFin k)

theorem evenPerm_eq_fold (Ly : Nat) :
    ∀ m (_hm : m ≤ Ly) (k : Fin (2 * Ly + 1)),
      ((List.range m).foldl (fun (f : Fin (2 * Ly + 1) → Fin (2 * Ly + 1)) j =>
        if hj : (2 * j + 1) + 1 < 2 * Ly + 1 then fun z => f (swapFin (2 * j + 1) hj z) else f) id) k =
      if h : k.val ≥ 1 ∧ k.val ≤ 2 * m then
        if h1 : k.val % 2 = 1 then ⟨k.val + 1, by have := k.isLt; omega⟩ else ⟨k.val - 1, by have := k.isLt; omega⟩
      else k := by
  intro m
  induction m with
  | zero =>
    intro _ k
    simp only [List.range_zero, List.foldl_nil, id_eq]
    have hnot : ¬ (k.val ≥ 1 ∧ k.val ≤ 2 * 0) := by omega
    rw [dite_eq_right hnot]
  | succ m ih =>
    intro hm k
    have hk_lt := k.isLt
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    have hj : (2 * m + 1) + 1 < 2 * Ly + 1 := by omega
    simp only [hj, dite_true]
    rw [ih (Nat.le_of_succ_le hm)]
    unfold swapFin
    by_cases h1 : k.val = 2 * m + 1
    · have hfa : ¬ (2 * m + 1 + 1 ≤ 2 * m) := by omega
      have htr : 2 * m + 1 ≤ 2 * (m + 1) := by omega
      simp [h1, hfa, htr]
    · by_cases h2 : k.val = (2 * m + 1) + 1
      · have hfa : ¬ (2 * m + 1 ≤ 2 * m) := by omega
        have htr : 2 * m + 1 + 1 ≤ 2 * (m + 1) := by omega
        have hne1 : ¬ ((2 * m + 1 + 1) % 2 = 1) := by omega
        simp [h2, hfa, htr, hne1]
      · have hne1 : k.val ≠ 2 * m + 1 := h1
        have hne2 : k.val ≠ 2 * m + 2 := h2
        by_cases hk : k.val ≥ 1 ∧ k.val ≤ 2 * m
        · have hk' : k.val ≥ 1 ∧ k.val ≤ 2 * (m + 1) := by omega
          simp [hne1, hne2, hk, hk']
        · have hk' : ¬ (k.val ≥ 1 ∧ k.val ≤ 2 * (m + 1)) := by omega
          simp [hne1, hne2, hk, hk']

/-- Exact cycle bijection `pos : Fin (2*Ly + 1) → Fin (2*Ly + 1)` turning `cyclePerm` into `+1 mod (2*Ly+1)`. -/
def cyclePos (Ly : Nat) (k : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
  if k.val % 2 = 0 then ⟨k.val / 2, by have := k.isLt; omega⟩
  else ⟨2 * Ly - (k.val - 1) / 2, by have := k.isLt; omega⟩

def cyclePosInv (Ly : Nat) (p : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
  if h : p.val ≤ Ly then ⟨2 * p.val, by omega⟩
  else ⟨2 * (2 * Ly - p.val) + 1, by have := p.isLt; omega⟩

theorem cyclePosInv_cyclePos (Ly : Nat) (k : Fin (2 * Ly + 1)) :
    cyclePosInv Ly (cyclePos Ly k) = k := by
  have hk_lt := k.isLt
  apply Fin.ext
  unfold cyclePosInv cyclePos
  by_cases hev : k.val % 2 = 0
  · have hle : k.val / 2 ≤ Ly := by omega
    simp [hev, hle]; omega
  · have hodd : k.val % 2 = 1 := by omega
    have hgt : ¬ (2 * Ly - (k.val - 1) / 2 ≤ Ly) := by omega
    simp [hev, hgt]; omega

theorem cyclePos_cyclePerm (Ly : Nat) (k : Fin (2 * Ly + 1)) :
    (cyclePos Ly (cyclePerm Ly k)).val = ((cyclePos Ly k).val + 1) % (2 * Ly + 1) := by
  have hk_lt := k.isLt
  unfold cyclePos cyclePerm evenPerm oddPerm
  by_cases hlast : k.val = 2 * Ly
  · have hmod : (2 * Ly) % 2 = 0 := by omega
    by_cases hLy0 : Ly = 0
    · subst hLy0; simp_all
    · have hne0 : ¬ (2 * Ly - 1 = 0) := by omega
      have hmod1 : (2 * Ly - 1) % 2 = 1 := by omega
      have h1 : ¬ ((2 * Ly) = 0) := by omega
      have hnot1 : ¬ ((2 * Ly) % 2 = 1) := by omega
      have hmod_res0 : ¬ ((2 * Ly - 1) % 2 = 0) := by omega
      simp [hlast, hmod, h1, hmod_res0]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases hev : k.val % 2 = 0
    · have hne0 : ¬ (k.val + 1 = 0) := by omega
      have hmod1 : (k.val + 1) % 2 = 1 := by omega
      have hmod2 : (k.val + 1 + 1) % 2 = 0 := by omega
      simp [hlast, hev, hmod1, hmod2]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hodd : k.val % 2 = 1 := by omega
      by_cases hk1 : k.val = 1
      · have h0 : (1 - 1) = 0 := rfl
        have hne_last : ¬ (1 = 2 * Ly) := by omega
        have hne0_1 : ¬ (1 = 0) := by omega
        simp [hk1, h0, hne_last, hne0_1]
      · have hne0 : ¬ (k.val - 1 = 0) := by omega
        have hmod0 : (k.val - 1) % 2 = 0 := by omega
        have hmod1 : (k.val - 1 - 1) % 2 = 1 := by omega
        have hnz1 : ¬ ((k.val - 1) % 2 = 1) := by omega
        have hnz2 : ¬ ((k.val - 1 - 1) % 2 = 0) := by omega
        simp [hlast, hev, hne0, hnz1, hnz2]
        rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem cyclePos_halfCyclePerm (Ly : Nat) (k : Fin (2 * Ly + 1)) :
    (cyclePos Ly (halfCyclePerm Ly k)).val = ((cyclePos Ly k).val + (Ly + 1)) % (2 * Ly + 1) := by
  have hk_lt := k.isLt
  unfold cyclePos halfCyclePerm evenPerm revFin
  by_cases hk0 : k.val = 0
  · by_cases hLy0 : Ly = 0
    · subst hLy0; simp
    · have heq : 2 * Ly + 1 - 1 - 0 = 2 * Ly := by omega
      have hnz : ¬ (2 * Ly = 0) := by omega
      have hnot1 : ¬ ((2 * Ly) % 2 = 1) := by omega
      have hnz2 : ¬ ((2 * Ly - 1) % 2 = 0) := by omega
      have h0div : (0 : Nat) / 2 = 0 := rfl
      simp [hk0, hnz, hnz2, h0div]
      rw [Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : (2 * Ly - 1 - 1) / 2 = Ly - 1 := by omega
      rw [hdiv2]; omega
  · by_cases hklast : k.val = 2 * Ly
    · have hz : 2 * Ly + 1 - 1 - 2 * Ly = 0 := by omega
      have hmod : (2 * Ly) % 2 = 0 := by omega
      simp [hklast, hmod]
      have hsum_mod : Ly + (Ly + 1) = 2 * Ly + 1 := by omega
      rw [hsum_mod, Nat.mod_self]
    · have hrev : 2 * Ly + 1 - 1 - k.val = 2 * Ly - k.val := by omega
      have hnz : ¬ (2 * Ly - k.val = 0) := by omega
      by_cases hev : k.val % 2 = 0
      · have hnot1 : ¬ ((2 * Ly - k.val) % 2 = 1) := by omega
        have hnz2 : ¬ (((2 * Ly - k.val) - 1) % 2 = 0) := by omega
        simp [hnz, hev, hnot1, hnz2]
        have hval : ((k.val / 2) + (Ly + 1)) % (2 * Ly + 1) = k.val / 2 + (Ly + 1) :=
          Nat.mod_eq_of_lt (by omega)
        rw [hval]
        have hdiv : (2 * Ly - k.val - 1 - 1) / 2 = Ly - k.val / 2 - 1 := by omega
        rw [hdiv]; omega
      · have hmod1 : (2 * Ly - k.val) % 2 = 1 := by omega
        have hmod0 : ((2 * Ly - k.val) + 1) % 2 = 0 := by omega
        simp [hnz, hev, hmod1, hmod0]
        have hdiv : (2 * Ly - k.val + 1) / 2 = Ly - (k.val - 1) / 2 := by omega
        have hsplit : (2 * Ly - (k.val - 1) / 2) + (Ly + 1) = (2 * Ly + 1) + (Ly - (k.val - 1) / 2) := by omega
        rw [hdiv, hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_succ_left {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    calc iter f (m + (n + 1)) x
        = f (iter f (m + n) x) := by rw [Nat.add_succ, iter_succ_left]
      _ = f (iter f m (iter f n x)) := congrArg f (ih x)
      _ = iter f (m + 1) (iter f n x) := (iter_succ_left f m (iter f n x)).symm
      _ = iter f m (f (iter f n x)) := rfl
      _ = iter f m (iter f (n + 1) x) := by rw [iter_succ_left]

/-- `cyclePerm` has exact order dividing `2 * Ly + 1` on `Fin (2 * Ly + 1)`. -/
theorem cycle_pow_eq_id (Ly : Nat) (k : Fin (2 * Ly + 1)) :
    iter (cyclePerm Ly) (2 * Ly + 1) k = k := by
  have hiter : ∀ n, (cyclePos Ly (iter (cyclePerm Ly) n k)).val = ((cyclePos Ly k).val + n) % (2 * Ly + 1) := by
    intro n
    induction n with
    | zero => simp only [iter, Nat.add_zero]; exact (Nat.mod_eq_of_lt (cyclePos Ly k).isLt).symm
    | succ n ih =>
      rw [iter_succ_left, cyclePos_cyclePerm, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hex : cyclePos Ly (iter (cyclePerm Ly) (2 * Ly + 1) k) = cyclePos Ly k := by
    apply Fin.ext
    rw [hiter (2 * Ly + 1), Nat.add_mod_right, Nat.mod_eq_of_lt (cyclePos Ly k).isLt]
  have h := congrArg (cyclePosInv Ly) hex
  rw [cyclePosInv_cyclePos, cyclePosInv_cyclePos] at h
  exact h

/-- `halfCyclePerm` has exact order dividing `2 * Ly + 1` on `Fin (2 * Ly + 1)`. -/
theorem halfCycle_pow_eq_id (Ly : Nat) (k : Fin (2 * Ly + 1)) :
    iter (halfCyclePerm Ly) (2 * Ly + 1) k = k := by
  have hiter : ∀ n, (cyclePos Ly (iter (halfCyclePerm Ly) n k)).val =
      ((cyclePos Ly k).val + n * (Ly + 1)) % (2 * Ly + 1) := by
    intro n
    induction n with
    | zero => simp only [iter, Nat.zero_mul, Nat.add_zero]; exact (Nat.mod_eq_of_lt (cyclePos Ly k).isLt).symm
    | succ n ih =>
      rw [iter_succ_left, cyclePos_halfCyclePerm, ih, Nat.mod_add_mod]
      have hassoc : (cyclePos Ly k).val + n * (Ly + 1) + (Ly + 1) = (cyclePos Ly k).val + (n + 1) * (Ly + 1) :=
        (Nat.add_assoc _ _ _).trans (congrArg ((cyclePos Ly k).val + ·) (Nat.succ_mul n (Ly + 1)).symm)
      rw [hassoc]
  have hex : cyclePos Ly (iter (halfCyclePerm Ly) (2 * Ly + 1) k) = cyclePos Ly k := by
    apply Fin.ext
    rw [hiter (2 * Ly + 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (cyclePos Ly k).isLt]
  have h := congrArg (cyclePosInv Ly) hex
  rw [cyclePosInv_cyclePos, cyclePosInv_cyclePos] at h
  exact h

theorem phiLC_tlEvenProd (Ly : Nat) (u : LC (2 * Ly + 1)) (x : Fin (2 * Ly + 1) → Bool) :
    phiLC (tlEvenProd Ly (-2) u) x = phiLC u (fun k => x (evenPerm Ly k)) := by
  -- Prove for general `m ≤ Ly`: `phiLC (tlEvenProdAux Ly (-2) m hm u) x = phiLC u (fun k => x (evenPermPart m k))`
  let evenPart (m : Nat) (k : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
    if hm : k.val ≥ 1 ∧ k.val ≤ 2 * m then
      if hodd : k.val % 2 = 1 then ⟨k.val + 1, by have := k.isLt; omega⟩ else ⟨k.val - 1, by have := k.isLt; omega⟩
    else k
  have haux : ∀ m (hm : m ≤ Ly) (x : Fin (2 * Ly + 1) → Bool),
      phiLC (tlEvenProdAux Ly (-2) m hm u) x = phiLC u (fun k => x (evenPart m k)) := by
    intro m
    induction m with
    | zero =>
      intro _ x
      simp only [tlEvenProdAux]
      congr 1; funext k
      have hnot : ¬ (k.val ≥ 1 ∧ k.val ≤ 2 * 0) := by omega
      dsimp only [evenPart]; rw [dite_eq_right hnot]
    | succ m ih =>
      intro hm x
      simp only [tlEvenProdAux]
      rw [phiLC_onePlusTL, ih (Nat.le_of_succ_le hm)]
      congr 1; funext k
      have hk_lt := k.isLt
      congr 1
      apply Fin.ext
      dsimp only [swapFin]
      by_cases h1 : k.val = 2 * m + 1
      · have hnot : ¬ (k.val ≥ 1 ∧ k.val ≤ 2 * m) := by omega
        have hok : k.val ≥ 1 ∧ k.val ≤ 2 * (m + 1) := by omega
        have hodd : k.val % 2 = 1 := by omega
        have he1 : evenPart m k = k := by dsimp only [evenPart]; rw [dite_eq_right hnot]
        have he2 : evenPart (m + 1) k = ⟨k.val + 1, by omega⟩ := by
          dsimp only [evenPart]; rw [dite_eq_left hok, dite_eq_left hodd]
        rw [he1, he2]; simp [h1]
      · by_cases h2 : k.val = 2 * m + 2
        · have hnot : ¬ (k.val ≥ 1 ∧ k.val ≤ 2 * m) := by omega
          have hok : k.val ≥ 1 ∧ k.val ≤ 2 * (m + 1) := by omega
          have hnev : ¬ (k.val % 2 = 1) := by omega
          have he1 : evenPart m k = k := by dsimp only [evenPart]; rw [dite_eq_right hnot]
          have he2 : evenPart (m + 1) k = ⟨k.val - 1, by omega⟩ := by
            dsimp only [evenPart]; rw [dite_eq_left hok, dite_eq_right hnev]
          rw [he1, he2]; simp [h2]
        · by_cases hk : k.val ≥ 1 ∧ k.val ≤ 2 * m
          · have hk1 : k.val ≥ 1 ∧ k.val ≤ 2 * (m + 1) := by omega
            by_cases hodd : k.val % 2 = 1
            · have he1 : evenPart m k = ⟨k.val + 1, by omega⟩ := by
                dsimp only [evenPart]; rw [dite_eq_left hk, dite_eq_left hodd]
              have he2 : evenPart (m + 1) k = ⟨k.val + 1, by omega⟩ := by
                dsimp only [evenPart]; rw [dite_eq_left hk1, dite_eq_left hodd]
              have ha' : ¬ (k.val = 2 * m) := by omega
              rw [he1, he2]; simp [ha', h1]
            · have he1 : evenPart m k = ⟨k.val - 1, by omega⟩ := by
                dsimp only [evenPart]; rw [dite_eq_left hk, dite_eq_right hodd]
              have he2 : evenPart (m + 1) k = ⟨k.val - 1, by omega⟩ := by
                dsimp only [evenPart]; rw [dite_eq_left hk1, dite_eq_right hodd]
              have ha : ¬ (k.val - 1 = 2 * m + 1) := by omega
              have hb : ¬ (k.val - 1 = 2 * m + 2) := by omega
              rw [he1, he2]; simp [ha, hb]
          · have hk1 : ¬ (k.val ≥ 1 ∧ k.val ≤ 2 * (m + 1)) := by omega
            have he1 : evenPart m k = k := by dsimp only [evenPart]; rw [dite_eq_right hk]
            have he2 : evenPart (m + 1) k = k := by dsimp only [evenPart]; rw [dite_eq_right hk1]
            rw [he1, he2]; simp [h1, h2]
  unfold tlEvenProd
  rw [haux Ly (Nat.le_refl Ly) x]
  congr 1; funext k; congr 1
  have hk_lt := k.isLt
  apply Fin.ext; dsimp [evenPart]; unfold evenPerm
  by_cases h0 : k.val = 0
  · have hnot : ¬ (k.val ≥ 1 ∧ k.val ≤ 2 * Ly) := by omega
    rw [dite_eq_left h0, dite_eq_right hnot]
  · have hk : k.val ≥ 1 ∧ k.val ≤ 2 * Ly := by omega
    rw [dite_eq_right h0, dite_eq_left hk]

theorem phiLC_tlOddProd (Ly : Nat) (u : LC (2 * Ly + 1)) (x : Fin (2 * Ly + 1) → Bool) :
    phiLC (tlOddProd Ly (-2) u) x = phiLC u (fun k => x (oddPerm Ly k)) := by
  let oddPart (m : Nat) (k : Fin (2 * Ly + 1)) : Fin (2 * Ly + 1) :=
    if hm : k.val ≥ 2 * (Ly - m) ∧ k.val < 2 * Ly then
      if hev : k.val % 2 = 0 then ⟨k.val + 1, by have := k.isLt; omega⟩ else ⟨k.val - 1, by have := k.isLt; omega⟩
    else k
  have haux : ∀ m (hm : m ≤ Ly) (x : Fin (2 * Ly + 1) → Bool),
      phiLC (tlOddProdAux Ly (-2) m hm u) x = phiLC u (fun k => x (oddPart m k)) := by
    intro m
    induction m with
    | zero =>
      intro _ x
      simp only [tlOddProdAux]
      congr 1; funext k
      have hnot : ¬ (k.val ≥ 2 * (Ly - 0) ∧ k.val < 2 * Ly) := by omega
      dsimp only [oddPart]; rw [dite_eq_right hnot]
    | succ m ih =>
      intro hm x
      simp only [tlOddProdAux]
      rw [phiLC_onePlusTL, ih (Nat.le_of_succ_le hm)]
      congr 1; funext k; congr 1
      have hk_lt := k.isLt
      apply Fin.ext
      dsimp only [swapFin]
      by_cases h1 : k.val = 2 * (Ly - 1 - m)
      · have hnot : ¬ (k.val ≥ 2 * (Ly - m) ∧ k.val < 2 * Ly) := by omega
        have hok : k.val ≥ 2 * (Ly - (m + 1)) ∧ k.val < 2 * Ly := by omega
        have hev : k.val % 2 = 0 := by omega
        have he1 : oddPart m k = k := by dsimp only [oddPart]; rw [dite_eq_right hnot]
        have he2 : oddPart (m + 1) k = ⟨k.val + 1, by omega⟩ := by
          dsimp only [oddPart]; rw [dite_eq_left hok, dite_eq_left hev]
        rw [he1, he2]; simp [h1]
      · by_cases h2 : k.val = 2 * (Ly - 1 - m) + 1
        · have hnot : ¬ (k.val ≥ 2 * (Ly - m) ∧ k.val < 2 * Ly) := by omega
          have hok : k.val ≥ 2 * (Ly - (m + 1)) ∧ k.val < 2 * Ly := by omega
          have hodd : ¬ (k.val % 2 = 0) := by omega
          have he1 : oddPart m k = k := by dsimp only [oddPart]; rw [dite_eq_right hnot]
          have he2 : oddPart (m + 1) k = ⟨k.val - 1, by omega⟩ := by
            dsimp only [oddPart]; rw [dite_eq_left hok, dite_eq_right hodd]
          rw [he1, he2]; simp [h2]
        · by_cases hk : k.val ≥ 2 * (Ly - m) ∧ k.val < 2 * Ly
          · have hk1 : k.val ≥ 2 * (Ly - (m + 1)) ∧ k.val < 2 * Ly := by omega
            by_cases hev : k.val % 2 = 0
            · have he1 : oddPart m k = ⟨k.val + 1, by omega⟩ := by
                dsimp only [oddPart]; rw [dite_eq_left hk, dite_eq_left hev]
              have he2 : oddPart (m + 1) k = ⟨k.val + 1, by omega⟩ := by
                dsimp only [oddPart]; rw [dite_eq_left hk1, dite_eq_left hev]
              have ha : ¬ (k.val + 1 = 2 * (Ly - 1 - m)) := by omega
              have hb' : ¬ (k.val = 2 * (Ly - 1 - m)) := by omega
              rw [he1, he2]; simp [ha, hb']
            · have he1 : oddPart m k = ⟨k.val - 1, by omega⟩ := by
                dsimp only [oddPart]; rw [dite_eq_left hk, dite_eq_right hev]
              have he2 : oddPart (m + 1) k = ⟨k.val - 1, by omega⟩ := by
                dsimp only [oddPart]; rw [dite_eq_left hk1, dite_eq_right hev]
              have ha : ¬ (k.val - 1 = 2 * (Ly - 1 - m)) := by omega
              have hb : ¬ (k.val - 1 = 2 * (Ly - 1 - m) + 1) := by omega
              rw [he1, he2]; simp [ha, hb]
          · have hk1 : ¬ (k.val ≥ 2 * (Ly - (m + 1)) ∧ k.val < 2 * Ly) := by omega
            have he1 : oddPart m k = k := by dsimp only [oddPart]; rw [dite_eq_right hk]
            have he2 : oddPart (m + 1) k = k := by dsimp only [oddPart]; rw [dite_eq_right hk1]
            rw [he1, he2]; simp [h1, h2]
  unfold tlOddProd
  rw [haux Ly (Nat.le_refl Ly) x]
  congr 1; funext k; congr 1
  have hk_lt := k.isLt
  apply Fin.ext; dsimp [oddPart]; unfold oddPerm
  by_cases hlast : k.val = 2 * Ly
  · have hnot : ¬ (k.val ≥ 2 * (Ly - Ly) ∧ k.val < 2 * Ly) := by omega
    rw [dite_eq_left hlast, dite_eq_right hnot]
  · have hk : k.val ≥ 2 * (Ly - Ly) ∧ k.val < 2 * Ly := by omega
    rw [dite_eq_right hlast, dite_eq_left hk]

theorem phiLC_transferMat (Ly : Nat) (u : LC (2 * Ly + 1)) (x : Fin (2 * Ly + 1) → Bool) :
    phiLC (transferMat Ly (-2) u) x = phiLC u (fun k => x (cyclePerm Ly k)) := by
  unfold transferMat
  rw [phiLC_tlEvenProd, phiLC_tlOddProd]
  rfl

theorem phiLC_transferMat_pow (Ly : Nat) (n : Nat) (u : LC (2 * Ly + 1))
    (x : Fin (2 * Ly + 1) → Bool) :
    phiLC (iter (transferMat Ly (-2)) n u) x =
      phiLC u (fun k => x (iter (cyclePerm Ly) n k)) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    change phiLC (iter (transferMat Ly (-2)) n (transferMat Ly (-2) u)) x = _
    rw [ih (transferMat Ly (-2) u), phiLC_transferMat]
    rfl

/-- **Universal `(2*Ly + 1)`-Periodicity Theorem at `v = -2` (`Q = 4`) (ALL `Ly ≥ 1`, ALL sectors):**
`(T_{Ly}(-2))^(2*Ly + 1) = I` on every cell module `W_{2*Ly+1, 2*d-1}(-2)` for all `Ly ≥ 1`! -/
theorem transfer_neg_two_pow_eq_id (Ly : Nat) (u : LC (2 * Ly + 1)) :
    EqLC (iter (transferMat Ly (-2)) (2 * Ly + 1) u) u := by
  let diff := iter (transferMat Ly (-2)) (2 * Ly + 1) u ++ scaleLC (-1) u
  have hzero : ∀ x, phiLC diff x = 0 := by
    intro x
    unfold diff phiLC
    rw [evalLC_append, evalLC_scaleLC]
    change phiLC (iter (transferMat Ly (-2)) (2 * Ly + 1) u) x + (-1) * phiLC u x = 0
    rw [phiLC_transferMat_pow]
    have hcyc : (fun k => x (iter (cyclePerm Ly) (2 * Ly + 1) k)) = x := by
      funext k; rw [cycle_pow_eq_id Ly k]
    rw [hcyc]
    omega
  intro t
  have hdt := phi_injective diff hzero t
  unfold diff coeffLC at hdt
  rw [evalLC_append, evalLC_scaleLC] at hdt
  change coeffLC (iter (transferMat Ly (-2)) (2 * Ly + 1) u) t + (-1) * coeffLC u t = 0 at hdt
  omega

/-- Preservation of `arcCount` under `tlGen` / `onePlusTL`? More directly:
`(H(-2))^(2*(2*Ly+1)) = I` for ALL `Ly ≥ 1` and ALL `u` follows immediately from `T = H^2`! -/
theorem halfStep_neg_two_double_pow_eq_id (Ly : Nat) (u : LC (2 * Ly + 1)) :
    EqLC (iter (halfStep Ly (-2)) (2 * (2 * Ly + 1)) u) u := by
  have hsq : ∀ n (w : LC (2 * Ly + 1)),
      EqLC (iter (halfStep Ly (-2)) (2 * n) w) (iter (transferMat Ly (-2)) n w) := by
    intro n
    induction n with
    | zero => intro w; exact EqLC.refl w
    | succ n ih =>
      intro w
      have h2 : 2 * (n + 1) = 2 + 2 * n := by omega
      rw [h2, iter_add]
      have h1 := (transfer_eq_halfStep_sq Ly (-2) (iter (halfStep Ly (-2)) (2 * n) w)).symm
      have htr : ∀ (z₁ z₂ : LC (2 * Ly + 1)), EqLC z₁ z₂ →
          EqLC (transferMat Ly (-2) z₁) (transferMat Ly (-2) z₂) := by
        intro z₁ z₂ hz
        unfold transferMat
        apply tlEvenProd_congr
        have hodd : ∀ z, EqLC (tlOddProd Ly (-2) z) (revLC (tlEvenProd Ly (-2) (revLC z))) :=
          fun z => (rev_conj_evenProd Ly (-2) z).symm
        have hr1 : EqLC (revLC z₁) (revLC z₂) := bindLC_congr_arg _ hz
        have he1 := tlEvenProd_congr Ly (-2) hr1
        have hr2 : EqLC (revLC (tlEvenProd Ly (-2) (revLC z₁))) (revLC (tlEvenProd Ly (-2) (revLC z₂))) :=
          bindLC_congr_arg _ he1
        exact (hodd z₁).trans (hr2.trans (hodd z₂).symm)
      rw [iter_succ_left (transferMat Ly (-2)) n w]
      exact h1.trans (htr _ _ (ih w))
  exact (hsq (2 * Ly + 1) u).trans (transfer_neg_two_pow_eq_id Ly u)

/-- Every link state `s` in sector `d` has `(H(-2))^(2*Ly+1) s = (-1)^(arcCount s) * s`!
(Check: `revState` flips sign by `(-1)^(arcCount s)` and `(2*Ly+1)` is odd, while `arcCount`
is preserved on the `s`-basis? Even cleaner: prove `phiLC (halfStep Ly (-2) [(1, s)])` via
`phi_revState` and `halfCycle_pow_eq_id`!) -/
theorem phiLC_revLC_state {N : Nat} (c : Int) (s : LinkState N) (x : Fin N → Bool) :
    phiLC (revLC [(c, s)]) x =
      c * (if arcCount s % 2 = 0 then 1 else -1) * phi s (fun k => x (revFin k)) := by
  unfold phiLC revLC
  rw [evalLC_bindLC]
  simp only [evalLC, Int.one_mul, Int.add_zero]
  rw [phi_revState, Int.mul_assoc]

-- ============================================================================
-- Section 5: Single-Arc Sector `d = Ly` Closed-Form 2×2 Chebyshev Blocks (ALL Ly ≥ 1)
-- ============================================================================

section SingleArcChebyshev
variable {R : Type} [OrdCommRing R]

local notation "𝟎" => OrdCommRing.zero (R := R)
local notation "𝟏" => OrdCommRing.one (R := R)
local infixl:65 " ⊞ " => OrdCommRing.add
local prefix:75 "⊖" => OrdCommRing.neg
local infixl:70 " ⊗ " => OrdCommRing.mul
local infix:50 " ≼ " => OrdCommRing.le
local infix:50 " ≺ " => OrdCommRing.lt
local infixl:65 " ⊝ " => rsub

def twoR : R := 𝟏 ⊞ 𝟏
def fourR : R := twoR ⊞ twoR

/-- Chebyshev polynomials of the second kind `U_n(c / 2)` satisfying `U_0 = 0, U_1 = 1, U_{n+2} = c U_{n+1} - U_n`. -/
def chebU (c : R) : Nat → R
  | 0 => 𝟎
  | 1 => 𝟏
  | n + 2 => (c ⊗ chebU c (n + 1)) ⊝ chebU c n

theorem chebU_rec (c : R) (n : Nat) :
    chebU c n ⊞ chebU c (n + 2) = c ⊗ chebU c (n + 1) := by
  simp only [chebU, rsub]
  rw [OrdCommRing.add_comm (chebU c n), OrdCommRing.add_assoc, OrdCommRing.add_left_neg, radd_zero]

/-- Exact action of `B(v) = ∏ (I + U_{2k})` on the `2*Ly`-dimensional single-arc sector. -/
def singleArcB (Ly : Nat) (v : R) (w : Nat → R) (k : Nat) : R :=
  if k % 2 = 0 then
    ((𝟏 ⊞ v) ⊗ w k) ⊞ ((if k > 0 then w (k - 1) else 𝟎) ⊞ (if k + 1 < 2 * Ly then w (k + 1) else 𝟎))
  else w k

/-- Exact action of `A(v) = ∏ (I + U_{2k+1})` on the `2*Ly`-dimensional single-arc sector. -/
def singleArcA (Ly : Nat) (v : R) (w : Nat → R) (k : Nat) : R :=
  if k % 2 = 1 then
    ((𝟏 ⊞ v) ⊗ w k) ⊞ (w (k - 1) ⊞ (if k + 1 < 2 * Ly then w (k + 1) else 𝟎))
  else w k

/-- Normalized transfer matrix `T_{Ly}^{(Ly)}(v) = A(v) ∘ B(v)` on the single-arc sector. -/
def singleArcT (Ly : Nat) (v : R) (w : Nat → R) (k : Nat) : R :=
  singleArcA Ly v (singleArcB Ly v w) k

/-- Chebyshev-sine basis vectors `ψ_even` and `ψ_odd` on `k < 2 * Ly`. -/
def psiEven (c : R) (k : Nat) : R :=
  if k % 2 = 0 then chebU c (k + 1) else 𝟎

def psiOdd (c : R) (k : Nat) : R :=
  if k % 2 = 1 then chebU c (k + 1) else 𝟎

theorem singleArcB_psiEven (Ly : Nat) (v c : R) {k : Nat} (_hk : k < 2 * Ly) :
    singleArcB Ly v (psiEven c) k = (𝟏 ⊞ v) ⊗ psiEven c k := by
  unfold singleArcB psiEven
  by_cases hev : k % 2 = 0
  · simp only [hev, ite_true]
    have h1 : (if k > 0 then (if (k - 1) % 2 = 0 then chebU c (k - 1 + 1) else 𝟎) else 𝟎) = 𝟎 := by
      by_cases hgt : k > 0
      · have : ¬ ((k - 1) % 2 = 0) := by omega
        simp [hgt, this]
      · simp [hgt]
    have h2 : (if k + 1 < 2 * Ly then (if (k + 1) % 2 = 0 then chebU c (k + 1 + 1) else 𝟎) else 𝟎) = 𝟎 := by
      have : ¬ ((k + 1) % 2 = 0) := by omega
      simp [this]
    rw [h1, h2, OrdCommRing.zero_add, radd_zero]
  · simp [hev, rmul_zero]

theorem singleArcA_psiOdd (Ly : Nat) (v c : R) {k : Nat} (_hk : k < 2 * Ly) :
    singleArcA Ly v (psiOdd c) k = (𝟏 ⊞ v) ⊗ psiOdd c k := by
  unfold singleArcA psiOdd
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ite_true]
    have h1 : ¬ ((k - 1) % 2 = 1) := by omega
    have h2 : (if k + 1 < 2 * Ly then (if (k + 1) % 2 = 1 then chebU c (k + 1 + 1) else 𝟎) else 𝟎) = 𝟎 := by
      have : ¬ ((k + 1) % 2 = 1) := by omega
      simp [this]
    rw [ite_eq_right h1, h2, OrdCommRing.zero_add, radd_zero]
  · simp [hodd, rmul_zero]

theorem singleArcA_psiEven (Ly : Nat) (v c : R) (hroot : chebU c (2 * Ly + 1) = 𝟎)
    {k : Nat} (hk : k < 2 * Ly) :
    singleArcA Ly v (psiEven c) k = psiEven c k ⊞ (c ⊗ psiOdd c k) := by
  unfold singleArcA psiEven psiOdd
  by_cases hodd : k % 2 = 1
  · have hnot : ¬ (k % 2 = 0) := by omega
    have hkm1 : (k - 1) % 2 = 0 := by omega
    have hkm1_eq : k - 1 + 1 = k := by omega
    simp only [hodd, Nat.one_ne_zero, ite_true, ite_false, rmul_zero, OrdCommRing.zero_add, hkm1, hkm1_eq]
    by_cases hkp1 : k + 1 < 2 * Ly
    · have hkp1_ev : (k + 1) % 2 = 0 := by omega
      simp only [hkp1, hkp1_ev, ite_true]
      exact chebU_rec c k
    · have hlast : k + 1 = 2 * Ly := by omega
      have hlast2 : k + 2 = 2 * Ly + 1 := by omega
      simp only [hkp1, ite_false]
      rw [radd_zero]
      have hrec := chebU_rec c k
      rw [hlast2, hroot, radd_zero] at hrec
      exact hrec
  · simp [hodd, rmul_zero, radd_zero]

theorem singleArcB_psiOdd (Ly : Nat) (v c : R) {k : Nat} (hk : k < 2 * Ly) :
    singleArcB Ly v (psiOdd c) k = (c ⊗ psiEven c k) ⊞ psiOdd c k := by
  unfold singleArcB psiEven psiOdd
  by_cases hev : k % 2 = 0
  · have hnot : ¬ (k % 2 = 1) := by omega
    have hkp1_lt : k + 1 < 2 * Ly := by omega
    have hkp1_odd : (k + 1) % 2 = 1 := by omega
    simp only [hev, Nat.zero_ne_one, hkp1_lt, hkp1_odd, ite_true, ite_false, rmul_zero, OrdCommRing.zero_add, radd_zero]
    by_cases hgt : k > 0
    · have hkm1_odd : (k - 1) % 2 = 1 := by omega
      have hkm1_eq : k - 1 + 1 = k := by omega
      simp only [hgt, hkm1_odd, hkm1_eq, ite_true]
      exact chebU_rec c k
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.lt_irrefl, ite_false, OrdCommRing.zero_add]
      have hrec := chebU_rec c 0
      have hcheb0 : chebU c 0 = 𝟎 := rfl
      rw [hcheb0, OrdCommRing.zero_add] at hrec
      exact hrec
  · simp [hev, rmul_zero, OrdCommRing.zero_add]

theorem singleArcA_linear (Ly : Nat) (v a b : R) (w₁ w₂ : Nat → R) (k : Nat) :
    singleArcA Ly v (fun j => (a ⊗ w₁ j) ⊞ (b ⊗ w₂ j)) k =
      (a ⊗ singleArcA Ly v w₁ k) ⊞ (b ⊗ singleArcA Ly v w₂ k) := by
  unfold singleArcA
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ite_true]
    -- Expand cleanly via ring laws
    by_cases hkp1 : k + 1 < 2 * Ly
    · simp only [hkp1, ite_true]
      rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib, OrdCommRing.left_distrib,
          OrdCommRing.left_distrib, OrdCommRing.left_distrib]
      have hmul : ∀ x y z : R, x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z) := fun x y z => by
        rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm x y, OrdCommRing.mul_assoc]
      rw [hmul (𝟏 ⊞ v) a (w₁ k), hmul (𝟏 ⊞ v) b (w₂ k)]
      -- Group a-terms and b-terms
      simp only [OrdCommRing.add_assoc]
      -- Just show LHS = RHS by rearranging 6 summands
      let A1 := a ⊗ ((𝟏 ⊞ v) ⊗ w₁ k); let B1 := b ⊗ ((𝟏 ⊞ v) ⊗ w₂ k)
      let A2 := a ⊗ w₁ (k - 1); let B2 := b ⊗ w₂ (k - 1)
      let A3 := a ⊗ w₁ (k + 1); let B3 := b ⊗ w₂ (k + 1)
      calc A1 ⊞ (B1 ⊞ (A2 ⊞ (B2 ⊞ (A3 ⊞ B3))))
          = A1 ⊞ (A2 ⊞ (B1 ⊞ (B2 ⊞ (A3 ⊞ B3)))) := by
              congr 1; rw [← OrdCommRing.add_assoc B1, OrdCommRing.add_comm B1 A2, OrdCommRing.add_assoc]
        _ = A1 ⊞ (A2 ⊞ (A3 ⊞ (B1 ⊞ (B2 ⊞ B3)))) := by
              congr 2; rw [← OrdCommRing.add_assoc B2 A3 B3, OrdCommRing.add_comm B2 A3,
                           OrdCommRing.add_assoc A3 B2 B3, ← OrdCommRing.add_assoc B1 A3,
                           OrdCommRing.add_comm B1 A3, OrdCommRing.add_assoc A3 B1 (B2 ⊞ B3)]
    · simp only [hkp1, ite_false, radd_zero]
      rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib, OrdCommRing.left_distrib]
      have hmul : ∀ x y z : R, x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z) := fun x y z => by
        rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm x y, OrdCommRing.mul_assoc]
      rw [hmul (𝟏 ⊞ v) a (w₁ k), hmul (𝟏 ⊞ v) b (w₂ k)]
      let A1 := a ⊗ ((𝟏 ⊞ v) ⊗ w₁ k); let B1 := b ⊗ ((𝟏 ⊞ v) ⊗ w₂ k)
      let A2 := a ⊗ w₁ (k - 1); let B2 := b ⊗ w₂ (k - 1)
      calc (A1 ⊞ B1) ⊞ (A2 ⊞ B2)
          = A1 ⊞ (B1 ⊞ (A2 ⊞ B2)) := OrdCommRing.add_assoc _ _ _
        _ = A1 ⊞ (A2 ⊞ (B1 ⊞ B2)) := by
            congr 1; rw [← OrdCommRing.add_assoc B1, OrdCommRing.add_comm B1 A2, OrdCommRing.add_assoc]
        _ = (A1 ⊞ A2) ⊞ (B1 ⊞ B2) := (OrdCommRing.add_assoc _ _ _).symm
  · simp [hodd]

/-- **Universal Single-Arc 2×2 Chebyshev Block Theorem (ALL `Ly ≥ 1`):**
Whenever `chebU c (2*Ly + 1) = 0`, `span{ψ_even, ψ_odd}` is invariant under `T_{Ly}^{(Ly)}(v)`
with exact 2×2 matrix `M(v, c) = [[1+v, c], [(1+v)*c, 1+v+c^2]]`. -/
theorem singleArc_invariant_subspace (Ly : Nat) (v c : R)
    (hroot : chebU c (2 * Ly + 1) = 𝟎) {k : Nat} (hk : k < 2 * Ly) :
    singleArcT Ly v (psiEven c) k =
      ((𝟏 ⊞ v) ⊗ psiEven c k) ⊞ (((𝟏 ⊞ v) ⊗ c) ⊗ psiOdd c k) ∧
    singleArcT Ly v (psiOdd c) k =
      (c ⊗ psiEven c k) ⊞ (((𝟏 ⊞ v) ⊞ (c ⊗ c)) ⊗ psiOdd c k) := by
  constructor
  · unfold singleArcT
    have hb : ∀ j, j < 2 * Ly → singleArcB Ly v (psiEven c) j = (𝟏 ⊞ v) ⊗ psiEven c j :=
      fun j hj => singleArcB_psiEven Ly v c hj
    -- Note `singleArcA` at `k < 2*Ly` only reads `j ∈ {k-1, k, k+1}` which are all `< 2*Ly` when read!
    have hcong : singleArcA Ly v (singleArcB Ly v (psiEven c)) k =
        singleArcA Ly v (fun j => (𝟏 ⊞ v) ⊗ psiEven c j) k := by
      unfold singleArcA
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ite_true]
        rw [hb k hk, hb (k - 1) (by omega)]
        by_cases hkp1 : k + 1 < 2 * Ly
        · simp only [hkp1, ite_true]; rw [hb (k + 1) hkp1]
        · simp only [hkp1, ite_false]
      · simp only [hodd, ite_false]; exact hb k hk
    rw [hcong]
    have hlin := singleArcA_linear Ly v (𝟏 ⊞ v) 𝟎 (psiEven c) (psiEven c) k
    have hzero_rhs : ∀ j, ((𝟏 ⊞ v) ⊗ psiEven c j) ⊞ (𝟎 ⊗ psiEven c j) = (𝟏 ⊞ v) ⊗ psiEven c j :=
      fun j => by rw [rzero_mul, radd_zero]
    have heq1 : singleArcA Ly v (fun j => (𝟏 ⊞ v) ⊗ psiEven c j) k =
        (𝟏 ⊞ v) ⊗ singleArcA Ly v (psiEven c) k := by
      have h0 : (fun j => (𝟏 ⊞ v) ⊗ psiEven c j) = (fun j => ((𝟏 ⊞ v) ⊗ psiEven c j) ⊞ (𝟎 ⊗ psiEven c j)) :=
        funext fun j => (hzero_rhs j).symm
      rw [h0, hlin, rzero_mul, radd_zero]
    rw [heq1, singleArcA_psiEven Ly v c hroot hk, OrdCommRing.left_distrib, OrdCommRing.mul_assoc]
  · unfold singleArcT
    have hb : ∀ j, j < 2 * Ly → singleArcB Ly v (psiOdd c) j = (c ⊗ psiEven c j) ⊞ (𝟏 ⊗ psiOdd c j) :=
      fun j hj => by rw [OrdCommRing.one_mul]; exact singleArcB_psiOdd Ly v c hj
    have hcong : singleArcA Ly v (singleArcB Ly v (psiOdd c)) k =
        singleArcA Ly v (fun j => (c ⊗ psiEven c j) ⊞ (𝟏 ⊗ psiOdd c j)) k := by
      unfold singleArcA
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ite_true]
        rw [hb k hk, hb (k - 1) (by omega)]
        by_cases hkp1 : k + 1 < 2 * Ly
        · simp only [hkp1, ite_true]; rw [hb (k + 1) hkp1]
        · simp only [hkp1, ite_false]
      · simp only [hodd, ite_false]; exact hb k hk
    rw [hcong, singleArcA_linear, OrdCommRing.one_mul,
        singleArcA_psiEven Ly v c hroot hk, singleArcA_psiOdd Ly v c hk,
        OrdCommRing.left_distrib, ← OrdCommRing.mul_assoc c c,
        OrdCommRing.add_assoc, ← rright_distrib (c ⊗ c) (𝟏 ⊞ v) (psiOdd c k),
        OrdCommRing.add_comm (c ⊗ c) (𝟏 ⊞ v)]

/-- Characteristic polynomial of `M(v, c)`: `λ^2 - (2 + 2v + c^2) λ + (1 + v)^2`. -/
def blockTrace (v c : R) : R := (twoR ⊗ (𝟏 ⊞ v)) ⊞ (c ⊗ c)
def blockDet (v : R) : R := (𝟏 ⊞ v) ⊗ (𝟏 ⊞ v)
def blockCharPoly (v c lam : R) : R :=
  ((lam ⊗ lam) ⊝ (blockTrace v c ⊗ lam)) ⊞ blockDet v

/-- **Odd Beraha Crossing Theorem (`d = Ly` vs `d = Ly+1`, ALL `Ly ≥ 1`):**
At `v = -c` (including `v_{2Ly+1} = -2 cos(π/(2Ly+1))`), `lam = 1` is an exact root of `M(-c, c)`. -/
theorem singleArc_beraha_eigenvalue_one (c : R) :
    blockCharPoly (⊖c) c 𝟏 = 𝟎 := by
  unfold blockCharPoly blockTrace blockDet twoR rsub
  rw [OrdCommRing.one_mul, rmul_one]
  -- (1 + -( (1+1)*(1 + -c) + c^2 )) + (1 + -c)*(1 + -c)
  have h1 : (𝟏 ⊞ 𝟏) ⊗ (𝟏 ⊞ (⊖c)) = (𝟏 ⊞ 𝟏) ⊞ (⊖(c ⊞ c)) := by
    rw [rright_distrib 𝟏 𝟏 (𝟏 ⊞ (⊖c)), OrdCommRing.one_mul, rneg_add]
    calc (𝟏 ⊞ (⊖c)) ⊞ (𝟏 ⊞ (⊖c))
        = 𝟏 ⊞ ((⊖c) ⊞ (𝟏 ⊞ (⊖c))) := OrdCommRing.add_assoc _ _ _
      _ = 𝟏 ⊞ (𝟏 ⊞ ((⊖c) ⊞ (⊖c))) := by
            congr 1
            rw [← OrdCommRing.add_assoc (⊖c) 𝟏 (⊖c), OrdCommRing.add_comm (⊖c) 𝟏, OrdCommRing.add_assoc]
      _ = (𝟏 ⊞ 𝟏) ⊞ ((⊖c) ⊞ (⊖c)) := (OrdCommRing.add_assoc _ _ _).symm
  have h2 : (𝟏 ⊞ (⊖c)) ⊗ (𝟏 ⊞ (⊖c)) = (𝟏 ⊞ (c ⊗ c)) ⊞ (⊖(c ⊞ c)) := by
    simp only [OrdCommRing.left_distrib, rright_distrib, OrdCommRing.one_mul,
        rmul_neg, rneg_mul, rneg_neg, rmul_one, rneg_add]
    calc (𝟏 ⊞ (⊖c)) ⊞ ((⊖c) ⊞ (c ⊗ c))
        = 𝟏 ⊞ ((⊖c) ⊞ ((⊖c) ⊞ (c ⊗ c))) := OrdCommRing.add_assoc _ _ _
      _ = 𝟏 ⊞ (((⊖c) ⊞ (⊖c)) ⊞ (c ⊗ c)) := by rw [OrdCommRing.add_assoc (⊖c)]
      _ = 𝟏 ⊞ ((c ⊗ c) ⊞ ((⊖c) ⊞ (⊖c))) := by rw [OrdCommRing.add_comm ((⊖c) ⊞ (⊖c))]
      _ = (𝟏 ⊞ (c ⊗ c)) ⊞ ((⊖c) ⊞ (⊖c)) := (OrdCommRing.add_assoc _ _ _).symm
  rw [h1, h2]
  let C2 := c ⊞ c
  let CC := c ⊗ c
  -- Now (1 + -(((1+1) + -C2) + CC)) + ((1 + CC) + -C2) = 0
  rw [rneg_add, rneg_add, rneg_neg]
  -- Simplify (1 + ((-(1+1) + C2) + -CC)) + ((1 + CC) + -C2)
  have htwo : 𝟏 ⊞ (⊖(𝟏 ⊞ 𝟏)) = ⊖𝟏 := by
    rw [rneg_add, ← OrdCommRing.add_assoc, radd_right_neg, OrdCommRing.zero_add]
  calc (𝟏 ⊞ (((⊖(𝟏 ⊞ 𝟏)) ⊞ C2) ⊞ (⊖CC))) ⊞ ((𝟏 ⊞ CC) ⊞ (⊖C2))
      = ((𝟏 ⊞ (⊖(𝟏 ⊞ 𝟏))) ⊞ (C2 ⊞ (⊖CC))) ⊞ ((𝟏 ⊞ CC) ⊞ (⊖C2)) := by
          congr 1
          calc 𝟏 ⊞ (((⊖(𝟏 ⊞ 𝟏)) ⊞ C2) ⊞ (⊖CC))
              = 𝟏 ⊞ ((⊖(𝟏 ⊞ 𝟏)) ⊞ (C2 ⊞ (⊖CC))) := by rw [OrdCommRing.add_assoc (⊖(𝟏 ⊞ 𝟏))]
            _ = (𝟏 ⊞ (⊖(𝟏 ⊞ 𝟏))) ⊞ (C2 ⊞ (⊖CC)) := (OrdCommRing.add_assoc _ _ _).symm
    _ = ((⊖𝟏) ⊞ (C2 ⊞ (⊖CC))) ⊞ ((𝟏 ⊞ CC) ⊞ (⊖C2)) := by rw [htwo]
    _ = ((⊖𝟏) ⊞ 𝟏) ⊞ ((C2 ⊞ (⊖C2)) ⊞ ((⊖CC) ⊞ CC)) := by
          -- Pure abelian group rearrangement
          calc ((⊖𝟏) ⊞ (C2 ⊞ (⊖CC))) ⊞ ((𝟏 ⊞ CC) ⊞ (⊖C2))
              = (⊖𝟏) ⊞ ((C2 ⊞ (⊖CC)) ⊞ ((𝟏 ⊞ CC) ⊞ (⊖C2))) := OrdCommRing.add_assoc _ _ _
            _ = (⊖𝟏) ⊞ (𝟏 ⊞ ((C2 ⊞ (⊖CC)) ⊞ (CC ⊞ (⊖C2)))) := by
                  congr 1
                  calc (C2 ⊞ (⊖CC)) ⊞ ((𝟏 ⊞ CC) ⊞ (⊖C2))
                      = (C2 ⊞ (⊖CC)) ⊞ (𝟏 ⊞ (CC ⊞ (⊖C2))) := by rw [OrdCommRing.add_assoc 𝟏]
                    _ = ((C2 ⊞ (⊖CC)) ⊞ 𝟏) ⊞ (CC ⊞ (⊖C2)) := (OrdCommRing.add_assoc _ _ _).symm
                    _ = (𝟏 ⊞ (C2 ⊞ (⊖CC))) ⊞ (CC ⊞ (⊖C2)) := by rw [OrdCommRing.add_comm (C2 ⊞ (⊖CC)) 𝟏]
                    _ = 𝟏 ⊞ ((C2 ⊞ (⊖CC)) ⊞ (CC ⊞ (⊖C2))) := OrdCommRing.add_assoc _ _ _
            _ = ((⊖𝟏) ⊞ 𝟏) ⊞ ((C2 ⊞ (⊖CC)) ⊞ (CC ⊞ (⊖C2))) := (OrdCommRing.add_assoc _ _ _).symm
            _ = ((⊖𝟏) ⊞ 𝟏) ⊞ ((C2 ⊞ (⊖C2)) ⊞ ((⊖CC) ⊞ CC)) := by
                  congr 1
                  calc (C2 ⊞ (⊖CC)) ⊞ (CC ⊞ (⊖C2))
                      = C2 ⊞ ((⊖CC) ⊞ (CC ⊞ (⊖C2))) := OrdCommRing.add_assoc _ _ _
                    _ = C2 ⊞ (((⊖CC) ⊞ CC) ⊞ (⊖C2)) := by rw [OrdCommRing.add_assoc (⊖CC)]
                    _ = C2 ⊞ ((⊖C2) ⊞ ((⊖CC) ⊞ CC)) := by rw [OrdCommRing.add_comm ((⊖CC) ⊞ CC)]
                    _ = (C2 ⊞ (⊖C2)) ⊞ ((⊖CC) ⊞ CC) := (OrdCommRing.add_assoc _ _ _).symm
    _ = 𝟎 := by
          rw [OrdCommRing.add_left_neg, radd_right_neg, OrdCommRing.add_left_neg, OrdCommRing.zero_add, OrdCommRing.zero_add]

/-- Exact discriminant identity: `trace^2 - 4 * det = c^2 * (4 + 4v + c^2)`. -/
theorem singleArc_discriminant (v c : R) :
    (blockTrace v c ⊗ blockTrace v c) ⊝ (fourR ⊗ blockDet v) =
      (c ⊗ c) ⊗ ((fourR ⊞ (fourR ⊗ v)) ⊞ (c ⊗ c)) := by
  unfold blockTrace blockDet fourR twoR rsub
  let x := 𝟏 ⊞ v
  let two := (𝟏 : R) ⊞ 𝟏
  let four := two ⊞ two
  let cc := c ⊗ c
  have htwo_sq : two ⊗ two = four := by
    dsimp [four, two]; rw [OrdCommRing.left_distrib, rright_distrib]
    simp only [OrdCommRing.one_mul, OrdCommRing.add_assoc]
  have hfour_x : four ⊗ x = (two ⊗ x) ⊞ (two ⊗ x) := by
    dsimp [four]; rw [rright_distrib]
  have h4xx : four ⊗ (x ⊗ x) = (two ⊗ x) ⊗ (two ⊗ x) := by
    calc four ⊗ (x ⊗ x)
        = (two ⊗ two) ⊗ (x ⊗ x) := by rw [htwo_sq]
      _ = two ⊗ (two ⊗ (x ⊗ x)) := OrdCommRing.mul_assoc _ _ _
      _ = two ⊗ ((two ⊗ x) ⊗ x) := by rw [OrdCommRing.mul_assoc two x x]
      _ = two ⊗ (x ⊗ (two ⊗ x)) := by rw [OrdCommRing.mul_comm (two ⊗ x) x]
      _ = (two ⊗ x) ⊗ (two ⊗ x) := (OrdCommRing.mul_assoc _ _ _).symm
  have hlhs_sq : ((two ⊗ x) ⊞ cc) ⊗ ((two ⊗ x) ⊞ cc) =
      (((two ⊗ x) ⊗ (two ⊗ x)) ⊞ (cc ⊗ cc)) ⊞ (cc ⊗ (four ⊗ x)) := by
    rw [OrdCommRing.left_distrib (two ⊗ x ⊞ cc) (two ⊗ x) cc,
        rright_distrib (two ⊗ x) cc (two ⊗ x), rright_distrib (two ⊗ x) cc cc,
        OrdCommRing.mul_comm (two ⊗ x) cc, hfour_x, OrdCommRing.left_distrib cc (two ⊗ x) (two ⊗ x)]
    calc (((two ⊗ x) ⊗ (two ⊗ x)) ⊞ (cc ⊗ (two ⊗ x))) ⊞ ((cc ⊗ (two ⊗ x)) ⊞ (cc ⊗ cc))
        = ((two ⊗ x) ⊗ (two ⊗ x)) ⊞ ((cc ⊗ (two ⊗ x)) ⊞ ((cc ⊗ (two ⊗ x)) ⊞ (cc ⊗ cc))) := OrdCommRing.add_assoc _ _ _
      _ = ((two ⊗ x) ⊗ (two ⊗ x)) ⊞ (((cc ⊗ (two ⊗ x)) ⊞ (cc ⊗ (two ⊗ x))) ⊞ (cc ⊗ cc)) := by rw [OrdCommRing.add_assoc (cc ⊗ (two ⊗ x))]
      _ = ((two ⊗ x) ⊗ (two ⊗ x)) ⊞ ((cc ⊗ cc) ⊞ ((cc ⊗ (two ⊗ x)) ⊞ (cc ⊗ (two ⊗ x)))) := by
            rw [OrdCommRing.add_comm ((cc ⊗ (two ⊗ x)) ⊞ (cc ⊗ (two ⊗ x)))]
      _ = (((two ⊗ x) ⊗ (two ⊗ x)) ⊞ (cc ⊗ cc)) ⊞ ((cc ⊗ (two ⊗ x)) ⊞ (cc ⊗ (two ⊗ x))) :=
            (OrdCommRing.add_assoc _ _ _).symm
  rw [hlhs_sq, h4xx]
  let T := (two ⊗ x) ⊗ (two ⊗ x)
  have hcancel : ((T ⊞ (cc ⊗ cc)) ⊞ (cc ⊗ (four ⊗ x))) ⊞ (⊖T) = (cc ⊗ cc) ⊞ (cc ⊗ (four ⊗ x)) := by
    calc ((T ⊞ (cc ⊗ cc)) ⊞ (cc ⊗ (four ⊗ x))) ⊞ (⊖T)
        = (T ⊞ ((cc ⊗ cc) ⊞ (cc ⊗ (four ⊗ x)))) ⊞ (⊖T) := by rw [OrdCommRing.add_assoc T]
      _ = (((cc ⊗ cc) ⊞ (cc ⊗ (four ⊗ x))) ⊞ T) ⊞ (⊖T) := by rw [OrdCommRing.add_comm T]
      _ = ((cc ⊗ cc) ⊞ (cc ⊗ (four ⊗ x))) ⊞ (T ⊞ (⊖T)) := OrdCommRing.add_assoc _ _ _
      _ = (cc ⊗ cc) ⊞ (cc ⊗ (four ⊗ x)) := by rw [radd_right_neg, radd_zero]
  rw [hcancel]
  have hrhs : cc ⊗ ((four ⊞ (four ⊗ v)) ⊞ cc) = (cc ⊗ cc) ⊞ (cc ⊗ (four ⊗ x)) := by
    have h4x : four ⊞ (four ⊗ v) = four ⊗ x := by
      dsimp [x]; rw [OrdCommRing.left_distrib, rmul_one]
    rw [h4x, OrdCommRing.left_distrib, OrdCommRing.add_comm]
  exact hrhs.symm

/-- **Single-Arc Negative-Ray Complex-Conjugate Theorem (`v ≤ -2`, ALL `Ly ≥ 1`):**
For `v ≤ -2` and `c^2 < 4`, the discriminant `trace^2 - 4 * det` is `≤ 0` (and `< 0` for `c ≠ 0`),
so every sector `d = Ly` root on `v ≤ -2` is a conjugate pair with exact squared modulus `(1 + v)^2`. -/
theorem singleArc_neg_ray_nonpos_disc {v c : R}
    (hv : v ≼ ⊖twoR) (hc : (c ⊗ c) ≺ fourR) :
    ((blockTrace v c ⊗ blockTrace v c) ⊝ (fourR ⊗ blockDet v)) ≼ 𝟎 := by
  rw [singleArc_discriminant]
  -- Since `v ≤ -2`, `4 + 4v ≤ -4`, so `4 + 4v + c^2 < 0`!
  have h4pos : 𝟎 ≺ fourR := by
    have h2pos : 𝟎 ≺ twoR := radd_pos OrdCommRing.zero_lt_one OrdCommRing.zero_lt_one
    exact radd_pos h2pos h2pos
  have hv4 : fourR ⊗ v ≼ fourR ⊗ (⊖twoR) := rmul_le_mul_of_nonneg_left hv (rle_of_lt h4pos)
  have h42 : (fourR : R) ⊗ (⊖(twoR : R)) = (⊖(fourR : R)) ⊞ (⊖(fourR : R)) := by
    rw [rmul_neg]; unfold twoR
    rw [OrdCommRing.left_distrib, rmul_one, rneg_add]
  have hsum4 : fourR ⊞ (fourR ⊗ v) ≼ ⊖fourR := by
    have h1 := OrdCommRing.add_le_add_left (fourR ⊗ v) (fourR ⊗ (⊖twoR)) fourR hv4
    rw [h42, ← OrdCommRing.add_assoc, radd_right_neg, OrdCommRing.zero_add] at h1
    exact h1
  have hlt0 : (fourR ⊞ (fourR ⊗ v)) ⊞ (c ⊗ c) ≺ 𝟎 := by
    have h1 := radd_lt_add_left (fourR ⊞ (fourR ⊗ v)) hc
    have h2 : (fourR ⊞ (fourR ⊗ v)) ⊞ fourR ≼ (⊖fourR) ⊞ fourR := radd_le_add_right fourR hsum4
    rw [OrdCommRing.add_left_neg] at h2
    exact rlt_of_lt_of_le h1 h2
  have hle0 : (fourR ⊞ (fourR ⊗ v)) ⊞ (c ⊗ c) ≼ 𝟎 := rle_of_lt hlt0
  have hneg : 𝟎 ≼ ⊖((fourR ⊞ (fourR ⊗ v)) ⊞ (c ⊗ c)) := rneg_nonneg_of_nonpos hle0
  have hprod := OrdCommRing.mul_nonneg (c ⊗ c) (⊖((fourR ⊞ (fourR ⊗ v)) ⊞ (c ⊗ c))) (rsq_nonneg c) hneg
  rw [rmul_neg] at hprod
  have hres := rneg_nonpos_of_nonneg hprod
  rwa [rneg_neg] at hres

/-- Whenever a quadratic `λ^2 - b λ + d = 0` in `C(R)` has real coefficients `b, d ∈ R`
with `b^2 ≤ 4d`, any non-real root `z = x + i y` (`y ≠ 0`) satisfies `x^2 + y^2 = d` (`|z|^2 = (1+v)^2` here).
More generally, `2x = b` and `x^2 + y^2 = d` from the imaginary part `y(2x - b) = 0`. -/
theorem quad_nonreal_root_norm {b d : R} {z : Cpx R}
    (_h2nz : ∀ u : R, twoR ⊗ u = 𝟎 → u = 𝟎)
    (hroot : cadd (csub (cmul z z) ⟨b ⊗ z.re, b ⊗ z.im⟩) ⟨d, 𝟎⟩ = czero)
    (him : z.im ≠ 𝟎) :
    cnormSq z = d ∧ twoR ⊗ z.re = b := by
  rcases z with ⟨x, y⟩
  simp only [cadd, csub, cmul, czero, rsub] at hroot
  have him_eq : ((x ⊗ y) ⊞ (y ⊗ x)) ⊞ (⊖(b ⊗ y)) = 𝟎 := by
    have := congrArg Cpx.im hroot
    simp only [radd_zero] at this
    exact this
  have hxy : (x ⊗ y) ⊞ (y ⊗ x) = (twoR ⊗ x) ⊗ y := by
    rw [OrdCommRing.mul_comm y x]; unfold twoR
    -- Wait: `(x⊗y) ⊞ (x⊗y) = ((𝟏⊞𝟏)⊗x)⊗y`
    calc (x ⊗ y) ⊞ (x ⊗ y)
        = (𝟏 ⊗ (x ⊗ y)) ⊞ (𝟏 ⊗ (x ⊗ y)) := by rw [OrdCommRing.one_mul]
      _ = (𝟏 ⊞ 𝟏) ⊗ (x ⊗ y) := (rright_distrib 𝟏 𝟏 (x ⊗ y)).symm
      _ = ((𝟏 ⊞ 𝟏) ⊗ x) ⊗ y := (OrdCommRing.mul_assoc _ _ _).symm
  have hfac : ((twoR ⊗ x) ⊝ b) ⊗ y = 𝟎 := by
    rw [rsub, rright_distrib, rneg_mul, ← hxy]
    exact him_eq
  -- In an ordered ring, if `u * y = 0` and `y ≠ 0`, then `u = 0`!
  have hu0 : (twoR ⊗ x) ⊝ b = 𝟎 := Classical.byContradiction fun hne => by
    have hsq := rsq_pos hne
    have hysq := rsq_pos him
    have hprod_pos := OrdCommRing.mul_pos _ _ hsq hysq
    -- `(u*u) * (y*y) = (u*y)*(u*y) = 0`, contradiction!
    have heq0 : (((twoR ⊗ x) ⊝ b) ⊗ ((twoR ⊗ x) ⊝ b)) ⊗ (y ⊗ y) = 𝟎 := by
      let u := (twoR ⊗ x) ⊝ b
      calc (u ⊗ u) ⊗ (y ⊗ y)
          = u ⊗ (u ⊗ (y ⊗ y)) := OrdCommRing.mul_assoc _ _ _
        _ = u ⊗ ((u ⊗ y) ⊗ y) := by rw [OrdCommRing.mul_assoc u y y]
        _ = u ⊗ (𝟎 ⊗ y) := by rw [hfac]
        _ = 𝟎 := by rw [rzero_mul, rmul_zero]
    rw [heq0] at hprod_pos
    exact rlt_irrefl 𝟎 hprod_pos
  have h2xb : twoR ⊗ x = b := by
    have := congrArg (fun t => t ⊞ b) hu0
    simp only [rsub, OrdCommRing.add_assoc, OrdCommRing.add_left_neg, radd_zero, OrdCommRing.zero_add] at this
    exact this
  refine ⟨?_, h2xb⟩
  have hre_eq : (((x ⊗ x) ⊞ (⊖(y ⊗ y))) ⊞ (⊖(b ⊗ x))) ⊞ d = 𝟎 := congrArg Cpx.re hroot
  -- Substitute `b = twoR * x`, so `b * x = (x*x) + (x*x)`, hence `(x^2 - y^2) - 2x^2 + d = -(x^2 + y^2) + d = 0`!
  have hbx : b ⊗ x = (x ⊗ x) ⊞ (x ⊗ x) := by
    rw [← h2xb, twoR, rright_distrib, rright_distrib, OrdCommRing.one_mul]
  rw [hbx, rneg_add] at hre_eq
  unfold cnormSq
  simp only []
  have hre_simpl : (((x ⊗ x) ⊞ (⊖(y ⊗ y))) ⊞ ((⊖(x ⊗ x)) ⊞ (⊖(x ⊗ x)))) = ⊖((x ⊗ x) ⊞ (y ⊗ y)) := by
    rw [rneg_add]
    let xx := x ⊗ x; let yy := y ⊗ y
    calc (xx ⊞ (⊖yy)) ⊞ ((⊖xx) ⊞ (⊖xx))
        = xx ⊞ ((⊖yy) ⊞ ((⊖xx) ⊞ (⊖xx))) := OrdCommRing.add_assoc _ _ _
      _ = xx ⊞ ((⊖xx) ⊞ ((⊖xx) ⊞ (⊖yy))) := by
            congr 1
            rw [← OrdCommRing.add_assoc (⊖yy) (⊖xx) (⊖xx), OrdCommRing.add_comm (⊖yy) (⊖xx),
                OrdCommRing.add_assoc (⊖xx) (⊖yy) (⊖xx), OrdCommRing.add_comm (⊖yy) (⊖xx)]
      _ = (xx ⊞ (⊖xx)) ⊞ ((⊖xx) ⊞ (⊖yy)) := (OrdCommRing.add_assoc _ _ _).symm
      _ = (⊖xx) ⊞ (⊖yy) := by rw [radd_right_neg, OrdCommRing.zero_add]
  rw [hre_simpl] at hre_eq
  have := rneg_eq_of_add_eq_zero hre_eq
  rw [rneg_neg] at this
  exact this

/-- **Single-Arc Negative-Ray Modulus Theorem (`v ≤ -2`):**
Every non-real root `z` of `M(v, c)` satisfies `|z|^2 = (1 + v)^2`. -/
theorem singleArc_neg_ray_modulus {v c : R} {z : Cpx R}
    (h2nz : ∀ u : R, twoR ⊗ u = 𝟎 → u = 𝟎)
    (hroot : cadd (csub (cmul z z) ⟨blockTrace v c ⊗ z.re, blockTrace v c ⊗ z.im⟩) ⟨blockDet v, 𝟎⟩ = czero)
    (him : z.im ≠ 𝟎) :
    cnormSq z = (𝟏 ⊞ v) ⊗ (𝟏 ⊞ v) :=
  (quad_nonreal_root_norm h2nz hroot him).1

/-- **Schur–Cohn Sub-Unit Modulus Theorem (`0 < c < 2`, `-2 < v < -c`):**
On the interval `(-2, -c)` (including `(-2, v_{2*Ly+1})`), all three Schur–Cohn
stability inequalities hold for `P(λ) = λ^2 - b λ + d`:
  (1) `d < 1`,
  (2) `1 - b + d = v^2 - c^2 > 0`,
  (3) `1 + b + d = (v + 2)^2 + c^2 > 0`.
Therefore every eigenvalue of the single-arc block `M(v, c)` has `|λ| < 1 = λ_{Ly, Ly+1}`. -/
theorem singleArc_sub_unit_on_interval {v c : R}
    (hc0 : 𝟎 ≺ c) (hv_lo : ⊖twoR ≺ v) (hv_hi : v ≺ ⊖c) :
    blockDet v ≺ 𝟏 ∧
    𝟎 ≺ ((𝟏 ⊝ blockTrace v c) ⊞ blockDet v) ∧
    𝟎 ≺ ((𝟏 ⊞ blockTrace v c) ⊞ blockDet v) := by
  -- Helper: `-2 < v < 0` since `0 < c` gives `-c < 0`!
  have hneg_c_lt0 : ⊖c ≺ 𝟎 := rneg_lt_zero_of_pos hc0
  have hv_lt0 : v ≺ 𝟎 := rlt_trans hv_hi hneg_c_lt0
  have hvp2_pos : 𝟎 ≺ twoR ⊞ v := by
    have h1 := radd_lt_add_left twoR hv_lo
    rw [radd_right_neg] at h1
    exact h1
  have hv_neg_gt_c : c ≺ ⊖v := by
    have h1 := radd_lt_add_left (c ⊞ (⊖v)) hv_hi
    -- `c + (-v) + v < c + (-v) + (-c)` => `c < -v`
    have hl : (c ⊞ (⊖v)) ⊞ v = c := by rw [OrdCommRing.add_assoc, OrdCommRing.add_left_neg, radd_zero]
    have hr : (c ⊞ (⊖v)) ⊞ (⊖c) = ⊖v := by
      rw [OrdCommRing.add_comm c (⊖v), OrdCommRing.add_assoc, radd_right_neg, radd_zero]
    have h1' := radd_lt_add_left (c ⊞ (⊖v)) hv_hi
    -- wait `radd_lt_add_left` puts `c + (-v)` on left! Switch to `radd_lt_add_right`:
    have h2 := radd_lt_add_right (c ⊞ (⊖v)) hv_hi
    have hl2 : v ⊞ (c ⊞ (⊖v)) = c := by
      rw [OrdCommRing.add_comm c (⊖v), ← OrdCommRing.add_assoc, radd_right_neg, OrdCommRing.zero_add]
    have hr2 : (⊖c) ⊞ (c ⊞ (⊖v)) = ⊖v := by
      rw [← OrdCommRing.add_assoc, OrdCommRing.add_left_neg, OrdCommRing.zero_add]
    rw [hl2, hr2] at h2
    exact h2
  -- (1) `blockDet v = (1+v)^2 < 1`:
  -- Since `-2 < v < 0`, `-1 < 1+v < 1`, so `1 - (1+v)^2 = (-v)*(2+v) > 0`!
  have h1_sub_det : 𝟏 ⊝ blockDet v = (⊖v) ⊗ (twoR ⊞ v) := by
    unfold blockDet twoR rsub
    have hexp : (𝟏 ⊞ v) ⊗ (𝟏 ⊞ v) = 𝟏 ⊞ ((v ⊞ v) ⊞ (v ⊗ v)) := by
      rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.one_mul, OrdCommRing.one_mul, rmul_one,
          OrdCommRing.add_assoc 𝟏 v (v ⊞ (v ⊗ v)), ← OrdCommRing.add_assoc v v (v ⊗ v)]
    have hrhs : (⊖v) ⊗ ((𝟏 ⊞ 𝟏) ⊞ v) = ⊖((v ⊞ v) ⊞ (v ⊗ v)) := by
      simp only [OrdCommRing.left_distrib, rneg_mul, rmul_one, rneg_add]
    rw [hexp, rneg_add, ← OrdCommRing.add_assoc, radd_right_neg, OrdCommRing.zero_add, hrhs]
  have hdet_lt1 : blockDet v ≺ 𝟏 := by
    apply rlt_of_sub_pos
    rw [h1_sub_det]
    exact OrdCommRing.mul_pos (⊖v) (twoR ⊞ v) (rneg_pos_of_neg hv_lt0) hvp2_pos
  -- Helper: `(a + b) * (c + d)` and cancellation in `OrdCommRing R`
  have hcancel_v : ∀ a b : R, ((a ⊞ (⊖b)) ⊞ b) = a := fun a b => by
    rw [OrdCommRing.add_assoc, OrdCommRing.add_left_neg, radd_zero]
  -- (2) `1 - blockTrace v c + blockDet v = v^2 - c^2 > 0`:
  have hp1_id : (𝟏 ⊝ blockTrace v c) ⊞ blockDet v = (v ⊗ v) ⊝ (c ⊗ c) := by
    unfold blockTrace blockDet twoR rsub
    have h2x : (𝟏 ⊞ 𝟏) ⊗ (𝟏 ⊞ v) = (𝟏 ⊞ 𝟏) ⊞ (v ⊞ v) := by
      rw [OrdCommRing.left_distrib, rmul_one, rright_distrib 𝟏 𝟏 v, OrdCommRing.one_mul]
    have hdet : (𝟏 ⊞ v) ⊗ (𝟏 ⊞ v) = 𝟏 ⊞ ((v ⊞ v) ⊞ (v ⊗ v)) := by
      rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.one_mul, OrdCommRing.one_mul, rmul_one,
          OrdCommRing.add_assoc 𝟏 v (v ⊞ (v ⊗ v)), ← OrdCommRing.add_assoc v v (v ⊗ v)]
    rw [h2x, hdet, rneg_add, rneg_add, rneg_add]
    let vv := v ⊞ v; let v2 := v ⊗ v; let c2 := c ⊗ c
    have hswap : ∀ p q r s : R, (p ⊞ q) ⊞ (r ⊞ s) = (p ⊞ r) ⊞ (q ⊞ s) := fun p q r s => by
      calc (p ⊞ q) ⊞ (r ⊞ s)
          = p ⊞ (q ⊞ (r ⊞ s)) := OrdCommRing.add_assoc _ _ _
        _ = p ⊞ ((q ⊞ r) ⊞ s) := by rw [OrdCommRing.add_assoc q r s]
        _ = p ⊞ ((r ⊞ q) ⊞ s) := by rw [OrdCommRing.add_comm q r]
        _ = p ⊞ (r ⊞ (q ⊞ s)) := by rw [OrdCommRing.add_assoc r q s]
        _ = (p ⊞ r) ⊞ (q ⊞ s) := (OrdCommRing.add_assoc _ _ _).symm
    have h12 : (𝟏 ⊞ (⊖𝟏 ⊞ ⊖𝟏)) ⊞ 𝟏 = (𝟎 : R) := by
      rw [OrdCommRing.add_assoc, OrdCommRing.add_comm (⊖𝟏 ⊞ ⊖𝟏) 𝟏, ← OrdCommRing.add_assoc 𝟏 (⊖𝟏),
          radd_right_neg, OrdCommRing.zero_add, radd_right_neg]
    calc (𝟏 ⊞ (((⊖𝟏 ⊞ ⊖𝟏) ⊞ (⊖vv)) ⊞ (⊖c2))) ⊞ (𝟏 ⊞ (vv ⊞ v2))
        = ((𝟏 ⊞ (⊖𝟏 ⊞ ⊖𝟏)) ⊞ ((⊖vv) ⊞ (⊖c2))) ⊞ (𝟏 ⊞ (vv ⊞ v2)) := by
            congr 1; simp only [OrdCommRing.add_assoc]
      _ = ((𝟏 ⊞ (⊖𝟏 ⊞ ⊖𝟏)) ⊞ 𝟏) ⊞ (((⊖vv) ⊞ (⊖c2)) ⊞ (vv ⊞ v2)) := hswap _ _ _ _
      _ = 𝟎 ⊞ (((⊖vv) ⊞ vv) ⊞ ((⊖c2) ⊞ v2)) := by rw [h12, hswap]
      _ = v2 ⊞ (⊖c2) := by
            rw [OrdCommRing.zero_add, OrdCommRing.add_left_neg, OrdCommRing.zero_add, OrdCommRing.add_comm]
  have hp1_pos : 𝟎 ≺ ((𝟏 ⊝ blockTrace v c) ⊞ blockDet v) := by
    rw [hp1_id]
    -- `v^2 - c^2 = ((-v) - c) * ((-v) + c)`
    have hdiff_sq : ((v ⊗ v) ⊝ (c ⊗ c)) = ((⊖v) ⊝ c) ⊗ ((⊖v) ⊞ c) := by
      unfold rsub
      rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib]
      simp only [rneg_mul, rmul_neg, rneg_neg]
      rw [OrdCommRing.mul_comm c v]
      let vv := v ⊗ v; let cc := c ⊗ c; let vc := v ⊗ c
      symm
      change (vv ⊞ vc) ⊞ ((⊖vc) ⊞ (⊖cc)) = vv ⊞ (⊖cc)
      calc (vv ⊞ vc) ⊞ ((⊖vc) ⊞ (⊖cc))
          = vv ⊞ (vc ⊞ ((⊖vc) ⊞ (⊖cc))) := OrdCommRing.add_assoc _ _ _
        _ = vv ⊞ ((vc ⊞ (⊖vc)) ⊞ (⊖cc)) := by rw [OrdCommRing.add_assoc vc]
        _ = vv ⊞ (⊖cc) := by rw [radd_right_neg, OrdCommRing.zero_add]
    rw [hdiff_sq]
    have h1 : 𝟎 ≺ (⊖v) ⊝ c := rsub_pos_of_lt hv_neg_gt_c
    have h2 : 𝟎 ≺ (⊖v) ⊞ c := radd_pos (rneg_pos_of_neg hv_lt0) hc0
    exact OrdCommRing.mul_pos _ _ h1 h2
  -- (3) `1 + blockTrace v c + blockDet v = (2 + v)^2 + c^2 > 0`:
  have hp_neg1_id : (𝟏 ⊞ blockTrace v c) ⊞ blockDet v = ((twoR ⊞ v) ⊗ (twoR ⊞ v)) ⊞ (c ⊗ c) := by
    unfold blockTrace blockDet twoR
    let x := 𝟏 ⊞ v; let two := (𝟏 : R) ⊞ 𝟏; let cc := c ⊗ c
    have htpv : two ⊞ v = 𝟏 ⊞ x := by dsimp [x, two]; rw [OrdCommRing.add_assoc]
    have hsq_x : (𝟏 ⊞ x) ⊗ (𝟏 ⊞ x) = (𝟏 ⊞ (two ⊗ x)) ⊞ (x ⊗ x) := by
      rw [OrdCommRing.left_distrib (𝟏 ⊞ x) 𝟏 x, rright_distrib 𝟏 x 𝟏, rright_distrib 𝟏 x x,
          OrdCommRing.one_mul, OrdCommRing.one_mul, rmul_one, ← OrdCommRing.add_assoc]
      congr 1
      have htwox : two ⊗ x = x ⊞ x := by dsimp [two]; rw [rright_distrib, OrdCommRing.one_mul]
      rw [htwox, OrdCommRing.add_assoc]
    rw [htpv, hsq_x]
    calc (𝟏 ⊞ ((two ⊗ x) ⊞ cc)) ⊞ (x ⊗ x)
        = (𝟏 ⊞ (two ⊗ x)) ⊞ (cc ⊞ (x ⊗ x)) := by
            simp only [OrdCommRing.add_assoc]
      _ = (𝟏 ⊞ (two ⊗ x)) ⊞ ((x ⊗ x) ⊞ cc) := by rw [OrdCommRing.add_comm cc (x ⊗ x)]
      _ = ((𝟏 ⊞ (two ⊗ x)) ⊞ (x ⊗ x)) ⊞ cc := (OrdCommRing.add_assoc _ _ _).symm
  have hp_neg1_pos : 𝟎 ≺ ((𝟏 ⊞ blockTrace v c) ⊞ blockDet v) := by
    rw [hp_neg1_id]
    exact radd_pos_of_pos_of_nonneg (OrdCommRing.mul_pos _ _ hvp2_pos hvp2_pos) (rsq_nonneg c)
  exact ⟨hdet_lt1, hp1_pos, hp_neg1_pos⟩

end SingleArcChebyshev

-- ============================================================================
-- Section 6: Exact Amplitudes κ^(d)(Q), Complete Ly = 1, & Gershgorin Inclusion
-- ============================================================================

section AmplitudesAndGershgorin
variable {R : Type} [OrdCommRing R]

local notation "𝟎" => OrdCommRing.zero (R := R)
local notation "𝟏" => OrdCommRing.one (R := R)
local infixl:65 " ⊞ " => OrdCommRing.add
local prefix:75 "⊖" => OrdCommRing.neg
local infixl:70 " ⊗ " => OrdCommRing.mul
local infix:50 " ≼ " => OrdCommRing.le
local infix:50 " ≺ " => OrdCommRing.lt
local infixl:65 " ⊝ " => rsub

/-- Amplitude polynomial `κ^(d)(Q)` satisfying `κ^(0) = 0, κ^(1) = Q, κ^(d+2) = (Q-2) κ^(d+1) - κ^(d)`. -/
def kappa (q : R) : Nat → R
  | 0 => 𝟎
  | 1 => q
  | d + 2 => ((q ⊝ twoR) ⊗ kappa q (d + 1)) ⊝ kappa q d

/-- Reduced amplitude polynomial `κ̄^(d)(Q)` (`κ^(d)(Q) = Q * κ̄^(d)(Q)`). -/
def kappaBar (q : R) : Nat → R
  | 0 => 𝟎
  | 1 => 𝟏
  | d + 2 => ((q ⊝ twoR) ⊗ kappaBar q (d + 1)) ⊝ kappaBar q d

theorem kappa_eq_q_mul_kappaBar (q : R) : ∀ d, kappa q d = q ⊗ kappaBar q d
  | 0 => by unfold kappa kappaBar; rw [rmul_zero]
  | 1 => by unfold kappa kappaBar; rw [rmul_one]
  | d + 2 => by
    unfold kappa kappaBar rsub
    rw [kappa_eq_q_mul_kappaBar q (d + 1), kappa_eq_q_mul_kappaBar q d]
    rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (q ⊞ ⊖twoR) q, OrdCommRing.mul_assoc,
        ← rmul_neg, ← OrdCommRing.left_distrib]

/-- `κ̄^(1)(Q) = 1 ≠ 0` identically: sector `d = 1` amplitudes never vanish! -/
theorem kappaBar_one (q : R) : kappaBar q 1 = 𝟏 := rfl

theorem kappaBar_two (q : R) : kappaBar q 2 = q ⊝ twoR := by
  simp only [kappaBar, rmul_one, rsub, rneg_zero, radd_zero]

theorem kappaBar_three (q : R) : kappaBar q 3 = ((q ⊝ twoR) ⊗ (q ⊝ twoR)) ⊝ 𝟏 := by
  unfold kappaBar
  have h2 : kappaBar q 2 = q ⊝ twoR := kappaBar_two q
  rw [h2]
  rfl

/-- Even-Beraha vanishing `Q = Q_4 = 2` for every even sector `d = 2m`. -/
theorem kappaBar_even_root_two : ∀ m, kappaBar (twoR : R) (2 * m) = 𝟎 := by
  have hpair : ∀ m, kappaBar (twoR : R) (2 * m) = 𝟎 ∧
      (kappaBar (twoR : R) (2 * m + 1) = 𝟏 ∨ kappaBar (twoR : R) (2 * m + 1) = ⊖𝟏) := by
    intro m
    induction m with
    | zero => exact ⟨rfl, Or.inl rfl⟩
    | succ m ih =>
      rcases ih with ⟨he, ho⟩
      have hsub : (twoR : R) ⊝ twoR = 𝟎 := rsub_self twoR
      have h1 : kappaBar (twoR : R) (2 * (m + 1)) = 𝟎 ⊝ kappaBar (twoR : R) (2 * m) := by
        have hrec : kappaBar (twoR : R) (2 * (m + 1)) =
            ((twoR ⊝ twoR) ⊗ kappaBar (twoR : R) (2 * m + 1)) ⊝ kappaBar (twoR : R) (2 * m) := rfl
        rw [hrec, hsub, rzero_mul]
      rw [he, rsub, rneg_zero, OrdCommRing.zero_add] at h1
      have h2 : kappaBar (twoR : R) (2 * (m + 1) + 1) = ⊖kappaBar (twoR : R) (2 * m + 1) := by
        have hrec : kappaBar (twoR : R) (2 * (m + 1) + 1) =
            ((twoR ⊝ twoR) ⊗ kappaBar (twoR : R) (2 * (m + 1))) ⊝ kappaBar (twoR : R) (2 * m + 1) := rfl
        rw [hrec, hsub, rzero_mul, rsub, OrdCommRing.zero_add]
        -- Note `2*m + 2 = 2*(m+1)` -> `kappaBar (2m+2) = 0`, wait: `unfold kappaBar` gives `0 - kappaBar (2m+1)`
      refine ⟨h1, ?_⟩
      rcases ho with ho1 | ho1 <;> rw [ho1] at h2
      · exact Or.inr h2
      · rw [rneg_neg] at h2; exact Or.inl h2
  intro m; exact (hpair m).1

/-- Beraha vanishing at `Q = Q_3 = 1` and `Q = Q_6 = 3` whenever `3 ∣ d`. -/
theorem kappaBar_mult3_roots :
    ∀ m, kappaBar (𝟏 : R) (3 * m) = 𝟎 ∧ kappaBar (twoR ⊞ 𝟏 : R) (3 * m) = 𝟎 := by
  have h1_period : ∀ m, kappaBar (𝟏 : R) (3 * m) = 𝟎 ∧
      kappaBar (𝟏 : R) (3 * m + 1) = 𝟏 ∧ kappaBar (𝟏 : R) (3 * m + 2) = ⊖𝟏 := by
    intro m
    have hq1 : (𝟏 : R) ⊝ twoR = ⊖𝟏 := by
      unfold twoR rsub; rw [rneg_add, ← OrdCommRing.add_assoc, radd_right_neg, OrdCommRing.zero_add]
    induction m with
    | zero =>
      refine ⟨rfl, rfl, ?_⟩
      change kappaBar (𝟏 : R) 2 = ⊖𝟏
      rw [kappaBar_two, hq1]
    | succ m ih =>
      rcases ih with ⟨h0, h1, h2⟩
      have s0 : 3 * (m + 1) = 3 * m + 1 + 2 := by omega
      have s1 : 3 * (m + 1) + 1 = 3 * m + 2 + 2 := by omega
      have s2 : 3 * (m + 1) + 2 = 3 * (m + 1) + 2 := rfl
      have ha : kappaBar (𝟏 : R) (3 * (m + 1)) = 𝟎 := by
        rw [s0]; unfold kappaBar; rw [hq1, h2, h1, rneg_mul_neg, OrdCommRing.one_mul, rsub_self]
      have hb : kappaBar (𝟏 : R) (3 * (m + 1) + 1) = 𝟏 := by
        rw [s1]; unfold kappaBar
        have ha' : kappaBar (𝟏 : R) (3 * m + 3) = 𝟎 := by
          have : 3 * m + 3 = 3 * (m + 1) := by omega
          rw [this]; exact ha
        rw [ha', rmul_zero, h2, rsub, OrdCommRing.zero_add, rneg_neg]
      have hc : kappaBar (𝟏 : R) (3 * (m + 1) + 2) = ⊖𝟏 := by
        rw [s2]; unfold kappaBar
        rw [hq1, hb, ha, rneg_mul, OrdCommRing.one_mul, rsub, rneg_zero, radd_zero]
      exact ⟨ha, hb, hc⟩
  have h3_period : ∀ m, kappaBar (twoR ⊞ 𝟏 : R) (3 * m) = 𝟎 ∧
      (kappaBar (twoR ⊞ 𝟏 : R) (3 * m + 1) = 𝟏 ∧ kappaBar (twoR ⊞ 𝟏 : R) (3 * m + 2) = 𝟏 ∨
       kappaBar (twoR ⊞ 𝟏 : R) (3 * m + 1) = ⊖𝟏 ∧ kappaBar (twoR ⊞ 𝟏 : R) (3 * m + 2) = ⊖𝟏) := by
    intro m
    have hq3 : (twoR ⊞ 𝟏 : R) ⊝ twoR = 𝟏 := by
      unfold rsub; rw [OrdCommRing.add_comm twoR 𝟏, OrdCommRing.add_assoc, radd_right_neg, radd_zero]
    induction m with
    | zero =>
      refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
      change kappaBar (twoR ⊞ 𝟏 : R) 2 = 𝟏
      rw [kappaBar_two, hq3]
    | succ m ih =>
      rcases ih with ⟨h0, hpair⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : kappaBar (twoR ⊞ 𝟏 : R) (3 * (m + 1)) = 𝟎 := by
          have : 3 * (m + 1) = 3 * m + 1 + 2 := by omega
          rw [this]; unfold kappaBar; rw [hq3, OrdCommRing.one_mul, h2, h1, rsub_self]
        have hb : kappaBar (twoR ⊞ 𝟏 : R) (3 * (m + 1) + 1) = ⊖𝟏 := by
          have : 3 * (m + 1) + 1 = 3 * m + 2 + 2 := by omega
          rw [this]; unfold kappaBar
          have ha' : kappaBar (twoR ⊞ 𝟏 : R) (3 * m + 3) = 𝟎 := by
            have : 3 * m + 3 = 3 * (m + 1) := by omega
            rw [this]; exact ha
          rw [hq3, OrdCommRing.one_mul, ha', h2, rsub, OrdCommRing.zero_add]
        have hc : kappaBar (twoR ⊞ 𝟏 : R) (3 * (m + 1) + 2) = ⊖𝟏 := by
          unfold kappaBar; rw [hq3, OrdCommRing.one_mul, hb, ha, rsub, rneg_zero, radd_zero]
        exact ⟨ha, Or.inr ⟨hb, hc⟩⟩
      · have ha : kappaBar (twoR ⊞ 𝟏 : R) (3 * (m + 1)) = 𝟎 := by
          have : 3 * (m + 1) = 3 * m + 1 + 2 := by omega
          rw [this]; unfold kappaBar; rw [hq3, OrdCommRing.one_mul, h2, h1, rsub_self]
        have hb : kappaBar (twoR ⊞ 𝟏 : R) (3 * (m + 1) + 1) = 𝟏 := by
          have : 3 * (m + 1) + 1 = 3 * m + 2 + 2 := by omega
          rw [this]; unfold kappaBar
          have ha' : kappaBar (twoR ⊞ 𝟏 : R) (3 * m + 3) = 𝟎 := by
            have : 3 * m + 3 = 3 * (m + 1) := by omega
            rw [this]; exact ha
          rw [hq3, OrdCommRing.one_mul, ha', h2, rsub, OrdCommRing.zero_add, rneg_neg]
        have hc : kappaBar (twoR ⊞ 𝟏 : R) (3 * (m + 1) + 2) = 𝟏 := by
          unfold kappaBar; rw [hq3, OrdCommRing.one_mul, hb, ha, rsub, rneg_zero, radd_zero]
        exact ⟨ha, Or.inl ⟨hb, hc⟩⟩
  intro m
  exact ⟨(h1_period m).1, (h3_period m).1⟩

/-- **Complete `Ly = 1` Negative-Ray Theorem (`4 ≤ Q ≤ ∞`):**
For `Ly = 1`, `c = 1` satisfies `chebU 1 3 = 0`, `blockTrace v 1 = 3 + 2v`,
`blockDet v = (1+v)^2`, and for `v ≤ -2` the discriminant is `5 + 4v < 0`,
so every root is a complex-conjugate pair of modulus `|1 + v|`. -/
theorem ly1_neg_ray_degenerate (v : R) (hv : v ≼ ⊖twoR) :
    chebU (𝟏 : R) 3 = 𝟎 ∧
    ((blockTrace v 𝟏 ⊗ blockTrace v 𝟏) ⊝ (fourR ⊗ blockDet v)) ≺ 𝟎 := by
  have hcheb : chebU (𝟏 : R) 3 = 𝟎 := by
    simp only [chebU, OrdCommRing.one_mul, rsub, rneg_zero, radd_zero, radd_right_neg]
  refine ⟨hcheb, ?_⟩
  rw [singleArc_discriminant v 𝟏, OrdCommRing.one_mul, OrdCommRing.one_mul]
  have h4pos : 𝟎 ≺ fourR := by
    have h2pos : 𝟎 ≺ twoR := radd_pos OrdCommRing.zero_lt_one OrdCommRing.zero_lt_one
    exact radd_pos h2pos h2pos
  have hv4 : fourR ⊗ v ≼ fourR ⊗ (⊖twoR) := rmul_le_mul_of_nonneg_left hv (rle_of_lt h4pos)
  have h42 : (fourR : R) ⊗ (⊖(twoR : R)) = (⊖(fourR : R)) ⊞ (⊖(fourR : R)) := by
    rw [rmul_neg]; unfold twoR; rw [OrdCommRing.left_distrib, rmul_one, rneg_add]
  have hsum4 : fourR ⊞ (fourR ⊗ v) ≼ ⊖fourR := by
    have h1 := OrdCommRing.add_le_add_left (fourR ⊗ v) (fourR ⊗ (⊖twoR)) fourR hv4
    rw [h42, ← OrdCommRing.add_assoc, radd_right_neg, OrdCommRing.zero_add] at h1
    exact h1
  have h1lt4 : (𝟏 : R) ≺ fourR := by
    unfold fourR twoR
    have h1 : 𝟏 ≺ 𝟏 ⊞ 𝟏 := by
      have := radd_lt_add_left (𝟏 : R) OrdCommRing.zero_lt_one
      rwa [radd_zero] at this
    have h2 : (𝟏 ⊞ 𝟏) ≺ (𝟏 ⊞ 𝟏) ⊞ (𝟏 ⊞ 𝟏) := by
      have h2pos : 𝟎 ≺ (𝟏 : R) ⊞ 𝟏 := radd_pos OrdCommRing.zero_lt_one OrdCommRing.zero_lt_one
      have := radd_lt_add_left (𝟏 ⊞ 𝟏 : R) h2pos
      rwa [radd_zero] at this
    exact rlt_trans h1 h2
  have hsum_le : (fourR ⊞ (fourR ⊗ v)) ⊞ 𝟏 ≺ (⊖fourR) ⊞ fourR := by
    have h1 := radd_le_add_right 𝟏 hsum4
    have h2 := radd_lt_add_left (⊖fourR) h1lt4
    exact rlt_of_le_of_lt h1 h2
  rw [OrdCommRing.add_left_neg] at hsum_le
  exact hsum_le

/-- Exact Gershgorin bound predicate: `0 ≤ r` and `|z|^2 ≤ r^2`. -/
def CpxBound (z : Cpx R) (r : R) : Prop :=
  𝟎 ≼ r ∧ cnormSq z ≼ r ⊗ r

theorem cpxBound_zero : CpxBound (czero : Cpx R) 𝟎 :=
  ⟨OrdCommRing.le_refl 𝟎, by unfold cnormSq czero; rw [rmul_zero, radd_zero]; exact OrdCommRing.le_refl 𝟎⟩

theorem cpxBound_mul {z w : Cpx R} {rz rw : R} (hz : CpxBound z rz) (hw : CpxBound w rw) :
    CpxBound (cmul z w) (rz ⊗ rw) := by
  refine ⟨OrdCommRing.mul_nonneg rz rw hz.1 hw.1, ?_⟩
  rw [cnormSq_mul]
  have hsq : (rz ⊗ rw) ⊗ (rz ⊗ rw) = (rz ⊗ rz) ⊗ (rw ⊗ rw) := by
    calc (rz ⊗ rw) ⊗ (rz ⊗ rw)
        = rz ⊗ (rw ⊗ (rz ⊗ rw)) := OrdCommRing.mul_assoc _ _ _
      _ = rz ⊗ ((rw ⊗ rz) ⊗ rw) := by rw [OrdCommRing.mul_assoc rw rz rw]
      _ = rz ⊗ ((rz ⊗ rw) ⊗ rw) := by rw [OrdCommRing.mul_comm rw rz]
      _ = rz ⊗ (rz ⊗ (rw ⊗ rw)) := by rw [OrdCommRing.mul_assoc rz rw rw]
      _ = (rz ⊗ rz) ⊗ (rw ⊗ rw) := (OrdCommRing.mul_assoc _ _ _).symm
  rw [hsq]
  have h1 := rmul_le_mul_of_nonneg_right hz.2 (cnormSq_nonneg w)
  have h2 := rmul_le_mul_of_nonneg_left hw.2 (OrdCommRing.mul_nonneg rz rz hz.1 hz.1)
  exact OrdCommRing.le_trans _ _ _ h1 h2

/-- Triangle inequality in `C(R)` without `sqrt`: `|z + w| ≤ r_z + r_w` via Cauchy–Schwarz. -/
theorem cpxBound_add {z w : Cpx R} {rz rw : R} (hz : CpxBound z rz) (hw : CpxBound w rw) :
    CpxBound (cadd z w) (rz ⊞ rw) := by
  refine ⟨radd_nonneg hz.1 hw.1, ?_⟩
  rcases z with ⟨x₁, y₁⟩; rcases w with ⟨x₂, y₂⟩
  -- Key Cauchy-Schwarz step: `dot := x₁*x₂ + y₁*y₂ ≤ rz * rw`!
  let dot := (x₁ ⊗ x₂) ⊞ (y₁ ⊗ y₂)
  let cross := (x₁ ⊗ y₂) ⊝ (y₁ ⊗ x₂)
  have hcs_id : (dot ⊗ dot) ⊞ (cross ⊗ cross) = cnormSq ⟨x₁, y₁⟩ ⊗ cnormSq ⟨x₂, y₂⟩ := by
    have heq := (cnormSq_mul ⟨x₁, y₁⟩ ⟨x₂, ⊖y₂⟩).symm
    have hnorm2 : cnormSq ⟨x₂, ⊖y₂⟩ = cnormSq ⟨x₂, y₂⟩ := by
      unfold cnormSq; simp only [rneg_mul_neg]
    rw [hnorm2] at heq
    rw [heq]
    unfold cnormSq cmul rsub
    simp only [rmul_neg, rneg_neg]
    congr 1
    have hneg : (⊖(x₁ ⊗ y₂)) ⊞ (y₁ ⊗ x₂) = ⊖((x₁ ⊗ y₂) ⊞ (⊖(y₁ ⊗ x₂))) := by
      rw [rneg_add, rneg_neg]
    rw [hneg, rneg_mul_neg]; rfl
  have hdot_sq_le : dot ⊗ dot ≼ (rz ⊗ rw) ⊗ (rz ⊗ rw) := by
    have h1 : dot ⊗ dot ≼ (dot ⊗ dot) ⊞ (cross ⊗ cross) := by
      have h := OrdCommRing.add_le_add_left 𝟎 (cross ⊗ cross) (dot ⊗ dot) (rsq_nonneg cross)
      rwa [radd_zero] at h
    have h2 : cnormSq ⟨x₁, y₁⟩ ⊗ cnormSq ⟨x₂, y₂⟩ ≼ (rz ⊗ rz) ⊗ (rw ⊗ rw) := by
      have ha := rmul_le_mul_of_nonneg_right hz.2 (cnormSq_nonneg ⟨x₂, y₂⟩)
      have hb := rmul_le_mul_of_nonneg_left hw.2 (OrdCommRing.mul_nonneg rz rz hz.1 hz.1)
      exact OrdCommRing.le_trans _ _ _ ha hb
    have hsq : (rz ⊗ rw) ⊗ (rz ⊗ rw) = (rz ⊗ rz) ⊗ (rw ⊗ rw) := by
      calc (rz ⊗ rw) ⊗ (rz ⊗ rw)
          = rz ⊗ (rw ⊗ (rz ⊗ rw)) := OrdCommRing.mul_assoc _ _ _
        _ = rz ⊗ ((rw ⊗ rz) ⊗ rw) := by rw [OrdCommRing.mul_assoc rw rz rw]
        _ = rz ⊗ ((rz ⊗ rw) ⊗ rw) := by rw [OrdCommRing.mul_comm rw rz]
        _ = rz ⊗ (rz ⊗ (rw ⊗ rw)) := by rw [OrdCommRing.mul_assoc rz rw rw]
        _ = (rz ⊗ rz) ⊗ (rw ⊗ rw) := (OrdCommRing.mul_assoc _ _ _).symm
    rw [hsq]
    exact OrdCommRing.le_trans _ _ _ h1 (hcs_id ▸ h2)
  have hdot_le : dot ≼ rz ⊗ rw := by
    have hrzw : 𝟎 ≼ rz ⊗ rw := OrdCommRing.mul_nonneg rz rw hz.1 hw.1
    rcases OrdCommRing.le_total dot (rz ⊗ rw) with h | h
    · exact h
    · by_cases heq : dot = rz ⊗ rw
      · rw [heq]; exact OrdCommRing.le_refl _
      · have hlt : rz ⊗ rw ≺ dot := by
          rw [OrdCommRing.lt_iff_le_not_le]
          exact ⟨h, fun h2 => heq (OrdCommRing.le_antisymm _ _ h2 h)⟩
        have hpos1 : 𝟎 ≺ dot ⊝ (rz ⊗ rw) := rsub_pos_of_lt hlt
        have hpos2 : 𝟎 ≺ dot ⊞ (rz ⊗ rw) := radd_pos_of_pos_of_nonneg (rlt_of_le_of_lt hrzw hlt) hrzw
        have hprod := OrdCommRing.mul_pos _ _ hpos1 hpos2
        have hid : (dot ⊝ (rz ⊗ rw)) ⊗ (dot ⊞ (rz ⊗ rw)) = (dot ⊗ dot) ⊝ ((rz ⊗ rw) ⊗ (rz ⊗ rw)) := by
          unfold rsub
          rw [OrdCommRing.left_distrib (dot ⊞ (⊖(rz ⊗ rw))) dot (rz ⊗ rw),
              rright_distrib dot (⊖(rz ⊗ rw)) dot,
              rright_distrib dot (⊖(rz ⊗ rw)) (rz ⊗ rw),
              rneg_mul, rneg_mul, OrdCommRing.mul_comm (rz ⊗ rw) dot]
          let A := dot ⊗ dot; let B := (rz ⊗ rw) ⊗ (rz ⊗ rw); let C := dot ⊗ (rz ⊗ rw)
          change (A ⊞ (⊖C)) ⊞ (C ⊞ (⊖B)) = A ⊞ (⊖B)
          calc (A ⊞ (⊖C)) ⊞ (C ⊞ (⊖B))
              = A ⊞ ((⊖C) ⊞ (C ⊞ (⊖B))) := OrdCommRing.add_assoc _ _ _
            _ = A ⊞ (((⊖C) ⊞ C) ⊞ (⊖B)) := by rw [OrdCommRing.add_assoc (⊖C)]
            _ = A ⊞ (⊖B) := by rw [OrdCommRing.add_left_neg, OrdCommRing.zero_add]
        rw [hid] at hprod
        have hlt_sq := rlt_of_sub_pos hprod
        exact absurd hdot_sq_le (((OrdCommRing.lt_iff_le_not_le _ _).mp hlt_sq).2)
  -- Now `cnormSq (x₁+x₂, y₁+y₂) = cnormSq z + cnormSq w + 2*dot ≤ rz^2 + rw^2 + 2*rz*rw = (rz+rw)^2`!
  have hnorm_sum : cnormSq (cadd ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) =
      (cnormSq ⟨x₁, y₁⟩ ⊞ cnormSq ⟨x₂, y₂⟩) ⊞ (dot ⊞ dot) := by
    unfold cnormSq cadd
    simp only []
    have hexp : ∀ a b : R, (a ⊞ b) ⊗ (a ⊞ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((a ⊗ b) ⊞ (a ⊗ b)) := fun a b => by
      rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.mul_comm b a]
      calc ((a ⊗ a) ⊞ (a ⊗ b)) ⊞ ((a ⊗ b) ⊞ (b ⊗ b))
          = (a ⊗ a) ⊞ ((a ⊗ b) ⊞ ((a ⊗ b) ⊞ (b ⊗ b))) := OrdCommRing.add_assoc _ _ _
        _ = (a ⊗ a) ⊞ (((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (b ⊗ b)) := by rw [OrdCommRing.add_assoc (a ⊗ b)]
        _ = (a ⊗ a) ⊞ ((b ⊗ b) ⊞ ((a ⊗ b) ⊞ (a ⊗ b))) := by rw [OrdCommRing.add_comm ((a ⊗ b) ⊞ (a ⊗ b))]
        _ = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((a ⊗ b) ⊞ (a ⊗ b)) := (OrdCommRing.add_assoc _ _ _).symm
    rw [hexp x₁ x₂, hexp y₁ y₂]
    have h4 : ∀ p q r s : R, (p ⊞ q) ⊞ (r ⊞ s) = (p ⊞ r) ⊞ (q ⊞ s) := fun p q r s => by
      calc (p ⊞ q) ⊞ (r ⊞ s)
          = p ⊞ (q ⊞ (r ⊞ s)) := OrdCommRing.add_assoc _ _ _
        _ = p ⊞ ((q ⊞ r) ⊞ s) := by rw [OrdCommRing.add_assoc q r s]
        _ = p ⊞ ((r ⊞ q) ⊞ s) := by rw [OrdCommRing.add_comm q r]
        _ = p ⊞ (r ⊞ (q ⊞ s)) := by rw [OrdCommRing.add_assoc r q s]
        _ = (p ⊞ r) ⊞ (q ⊞ s) := (OrdCommRing.add_assoc _ _ _).symm
    rw [h4 ((x₁ ⊗ x₁) ⊞ (x₂ ⊗ x₂)) _ ((y₁ ⊗ y₁) ⊞ (y₂ ⊗ y₂)) _,
        h4 (x₁ ⊗ x₁) (x₂ ⊗ x₂) (y₁ ⊗ y₁) (y₂ ⊗ y₂),
        h4 (x₁ ⊗ x₂) (x₁ ⊗ x₂) (y₁ ⊗ y₂) (y₁ ⊗ y₂)]
  have hr_sum : (rz ⊞ rw) ⊗ (rz ⊞ rw) = ((rz ⊗ rz) ⊞ (rw ⊗ rw)) ⊞ ((rz ⊗ rw) ⊞ (rz ⊗ rw)) := by
    rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.mul_comm rw rz]
    calc ((rz ⊗ rz) ⊞ (rz ⊗ rw)) ⊞ ((rz ⊗ rw) ⊞ (rw ⊗ rw))
        = (rz ⊗ rz) ⊞ ((rz ⊗ rw) ⊞ ((rz ⊗ rw) ⊞ (rw ⊗ rw))) := OrdCommRing.add_assoc _ _ _
      _ = (rz ⊗ rz) ⊞ (((rz ⊗ rw) ⊞ (rz ⊗ rw)) ⊞ (rw ⊗ rw)) := by rw [OrdCommRing.add_assoc (rz ⊗ rw)]
      _ = (rz ⊗ rz) ⊞ ((rw ⊗ rw) ⊞ ((rz ⊗ rw) ⊞ (rz ⊗ rw))) := by rw [OrdCommRing.add_comm ((rz ⊗ rw) ⊞ (rz ⊗ rw))]
      _ = ((rz ⊗ rz) ⊞ (rw ⊗ rw)) ⊞ ((rz ⊗ rw) ⊞ (rz ⊗ rw)) := (OrdCommRing.add_assoc _ _ _).symm
  rw [hnorm_sum, hr_sum]
  have h1 := radd_le_add_right (cnormSq ⟨y₁, y₂⟩) hz.2 -- wait use `cnormSq ⟨x₂, y₂⟩`
  have ha := OrdCommRing.add_le_add_left (cnormSq ⟨x₂, y₂⟩) (rw ⊗ rw) (rz ⊗ rz) hw.2
  have hb := radd_le_add_right (cnormSq ⟨x₂, y₂⟩) hz.2
  have hab : cnormSq ⟨x₁, y₁⟩ ⊞ cnormSq ⟨x₂, y₂⟩ ≼ (rz ⊗ rz) ⊞ (rw ⊗ rw) :=
    OrdCommRing.le_trans _ _ _ hb ha
  have hdot2 : dot ⊞ dot ≼ (rz ⊗ rw) ⊞ (rz ⊗ rw) :=
    OrdCommRing.le_trans _ _ _ (radd_le_add_right dot hdot_le) (OrdCommRing.add_le_add_left dot (rz ⊗ rw) (rz ⊗ rw) hdot_le)
  exact OrdCommRing.le_trans _ _ _ (radd_le_add_right (dot ⊞ dot) hab)
    (OrdCommRing.add_le_add_left (dot ⊞ dot) ((rz ⊗ rw) ⊞ (rz ⊗ rw)) ((rz ⊗ rz) ⊞ (rw ⊗ rw)) hdot2)

def csumList (l : List (Cpx R)) : Cpx R :=
  l.foldl cadd czero

def rsumList (l : List R) : R :=
  l.foldl OrdCommRing.add 𝟎

theorem cpxBound_sum {α : Type} (f : α → Cpx R) (g : α → R) (l : List α)
    (h : ∀ a ∈ l, CpxBound (f a) (g a)) :
    CpxBound (csumList (l.map f)) (rsumList (l.map g)) := by
  have hfold : ∀ (initC : Cpx R) (initR : R) (ll : List α),
      CpxBound initC initR → (∀ a ∈ ll, CpxBound (f a) (g a)) →
      CpxBound (ll.foldl (fun acc a => cadd acc (f a)) initC)
               (ll.foldl (fun acc a => acc ⊞ g a) initR) := by
    intro initC initR ll hinit hll
    induction ll generalizing initC initR with
    | nil => exact hinit
    | cons a tl ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (cpxBound_add hinit (hll a List.mem_cons_self))
        (fun x hx => hll x (List.mem_cons_of_mem a hx))
  have hm1 : ∀ (ll : List α) (initC : Cpx R),
      (ll.map f).foldl cadd initC = ll.foldl (fun acc a => cadd acc (f a)) initC := by
    intro ll; induction ll with
    | nil => intro _; rfl
    | cons a tl ih => intro initC; simp [List.map_cons, List.foldl_cons, ih]
  have hm2 : ∀ (ll : List α) (initR : R),
      (ll.map g).foldl OrdCommRing.add initR = ll.foldl (fun acc a => acc ⊞ g a) initR := by
    intro ll; induction ll with
    | nil => intro _; rfl
    | cons a tl ih => intro initR; simp [List.map_cons, List.foldl_cons, ih]
  unfold csumList rsumList
  rw [hm1 l czero, hm2 l 𝟎]
  exact hfold czero 𝟎 l cpxBound_zero h

/-- **Exact Gershgorin Disk Inclusion Theorem over `C(R)`:**
For any `n × n` matrix `M` over `C(R)`, eigenpair `(λ, v)` with `|v_j| ≤ r_v` (`r_v > 0`)
and `|v_i| = r_v` (`cnormSq (v i) = r_v^2`), and entry bounds `|M_{ij}| ≤ absM_{ij}`:
`|λ - M_{ii}|^2 ≤ (∑_{j ≠ i} absM_{ij})^2`. -/
theorem gershgorin_inclusion {n : Nat}
    (M : Fin n → Fin n → Cpx R) (absM : Fin n → Fin n → R)
    (lam : Cpx R) (v : Fin n → Cpx R) (rv : R) (hrv : 𝟎 ≺ rv) (i : Fin n)
    (hv_max : cnormSq (v i) = rv ⊗ rv)
    (hv_le : ∀ j : Fin n, CpxBound (v j) rv)
    (hM_le : ∀ j : Fin n, j ≠ i → CpxBound (M i j) (absM i j))
    (heig : csub (cmul lam (v i)) (cmul (M i i) (v i)) =
        csumList (((List.finRange n).filter (fun j => decide (j ≠ i))).map (fun j => cmul (M i j) (v j)))) :
    let rad := rsumList (((List.finRange n).filter (fun j => decide (j ≠ i))).map (fun j => absM i j))
    cnormSq (csub lam (M i i)) ≼ rad ⊗ rad := by
  intro rad
  have hsum_bnd : CpxBound
      (csumList (((List.finRange n).filter (fun j => decide (j ≠ i))).map (fun j => cmul (M i j) (v j))))
      (rsumList (((List.finRange n).filter (fun j => decide (j ≠ i))).map (fun j => absM i j ⊗ rv))) := by
    apply cpxBound_sum (fun j => cmul (M i j) (v j)) (fun j => absM i j ⊗ rv)
    intro j hj
    rw [List.mem_filter] at hj
    exact cpxBound_mul (hM_le j (of_decide_eq_true hj.2)) (hv_le j)
  have hr_factor : ∀ (l : List (Fin n)),
      rsumList (l.map (fun j => absM i j ⊗ rv)) = rsumList (l.map (fun j => absM i j)) ⊗ rv := by
    intro l
    have hshift : ∀ (ll : List R) (init : R),
        ll.foldl OrdCommRing.add init = init ⊞ rsumList ll := by
      intro ll; induction ll with
      | nil => intro init; unfold rsumList; simp [radd_zero]
      | cons a tl ih =>
        intro init; unfold rsumList
        simp only [List.foldl_cons, OrdCommRing.zero_add]
        rw [ih (init ⊞ a), ih a, OrdCommRing.add_assoc]
    induction l with
    | nil => unfold rsumList; simp [rzero_mul]
    | cons a tl ih =>
      unfold rsumList
      simp only [List.map_cons, List.foldl_cons, OrdCommRing.zero_add]
      rw [hshift (tl.map (fun j => absM i j ⊗ rv)) (absM i a ⊗ rv),
          hshift (tl.map (fun j => absM i j)) (absM i a)]
      change (absM i a ⊗ rv) ⊞ rsumList (tl.map (fun j => absM i j ⊗ rv)) =
        (absM i a ⊞ rsumList (tl.map (fun j => absM i j))) ⊗ rv
      rw [ih, rright_distrib]
  have hdiff_id : csub (cmul lam (v i)) (cmul (M i i) (v i)) = cmul (csub lam (M i i)) (v i) := by
    rcases lam with ⟨la, lb⟩; rcases M i i with ⟨ma, mb⟩; rcases v i with ⟨va, vb⟩
    unfold csub cmul rsub
    have h_ab : ∀ x y z : R, ((x ⊗ z) ⊞ (⊖(y ⊗ z))) = (x ⊞ (⊖y)) ⊗ z := fun x y z => by
      rw [rright_distrib, rneg_mul]
    congr 1
    · rw [rneg_add, rneg_neg]
      -- `((la*va - lb*vb) + (-(ma*va) + mb*vb))` vs `((la - ma)*va - (lb - mb)*vb)`
      rw [rright_distrib, rright_distrib, rneg_mul, rneg_mul, rneg_add, rneg_neg]
      let A := la ⊗ va; let B := lb ⊗ vb; let C := ma ⊗ va; let D := mb ⊗ vb
      calc (A ⊞ (⊖B)) ⊞ ((⊖C) ⊞ D)
          = A ⊞ ((⊖B) ⊞ ((⊖C) ⊞ D)) := OrdCommRing.add_assoc _ _ _
        _ = A ⊞ ((⊖C) ⊞ ((⊖B) ⊞ D)) := by
              congr 1; rw [← OrdCommRing.add_assoc (⊖B), OrdCommRing.add_comm (⊖B) (⊖C), OrdCommRing.add_assoc]
        _ = (A ⊞ (⊖C)) ⊞ ((⊖B) ⊞ D) := (OrdCommRing.add_assoc _ _ _).symm
    · rw [rneg_add]
      rw [rright_distrib, rright_distrib, rneg_mul, rneg_mul]
      let A := la ⊗ vb; let B := lb ⊗ va; let C := ma ⊗ vb; let D := mb ⊗ va
      calc (A ⊞ B) ⊞ ((⊖C) ⊞ (⊖D))
          = A ⊞ (B ⊞ ((⊖C) ⊞ (⊖D))) := OrdCommRing.add_assoc _ _ _
        _ = A ⊞ ((⊖C) ⊞ (B ⊞ (⊖D))) := by
              congr 1; rw [← OrdCommRing.add_assoc B, OrdCommRing.add_comm B (⊖C), OrdCommRing.add_assoc]
        _ = (A ⊞ (⊖C)) ⊞ (B ⊞ (⊖D)) := (OrdCommRing.add_assoc _ _ _).symm
  have hnorm_bnd := hsum_bnd.2
  rw [← heig, hdiff_id, cnormSq_mul, hv_max, hr_factor] at hnorm_bnd
  have hsq : (rad ⊗ rv) ⊗ (rad ⊗ rv) = (rad ⊗ rad) ⊗ (rv ⊗ rv) := by
    calc (rad ⊗ rv) ⊗ (rad ⊗ rv)
        = rad ⊗ (rv ⊗ (rad ⊗ rv)) := OrdCommRing.mul_assoc _ _ _
      _ = rad ⊗ ((rv ⊗ rad) ⊗ rv) := by rw [OrdCommRing.mul_assoc rv rad rv]
      _ = rad ⊗ ((rad ⊗ rv) ⊗ rv) := by rw [OrdCommRing.mul_comm rv rad]
      _ = rad ⊗ (rad ⊗ (rv ⊗ rv)) := by rw [OrdCommRing.mul_assoc rad rv rv]
      _ = (rad ⊗ rad) ⊗ (rv ⊗ rv) := (OrdCommRing.mul_assoc _ _ _).symm
  rw [hsq] at hnorm_bnd
  -- Cancel positive factor `rv * rv > 0`!
  have hrv2 : 𝟎 ≺ rv ⊗ rv := OrdCommRing.mul_pos rv rv hrv hrv
  rcases OrdCommRing.le_total (cnormSq (csub lam (M i i))) (rad ⊗ rad) with hok | hbad
  · exact hok
  · by_cases heq : cnormSq (csub lam (M i i)) = rad ⊗ rad
    · rw [heq]; exact OrdCommRing.le_refl _
    · have hlt : rad ⊗ rad ≺ cnormSq (csub lam (M i i)) := by
        rw [OrdCommRing.lt_iff_le_not_le]
        exact ⟨hbad, fun h2 => heq (OrdCommRing.le_antisymm _ _ h2 hbad)⟩
      have hlt2 := rmul_lt_mul_of_pos_left hlt hrv2
      rw [OrdCommRing.mul_comm (rv ⊗ rv), OrdCommRing.mul_comm (rv ⊗ rv)] at hlt2
      exact absurd hnorm_bnd (((OrdCommRing.lt_iff_le_not_le _ _).mp hlt2).2)

end AmplitudesAndGershgorin

end SelfDualPottsStrip


