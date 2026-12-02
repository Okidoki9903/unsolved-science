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

5. **Signed Half-Step Periodicity at `Q = 4` (`v = -2`) (ALL `Ly ≥ 1`):**
   - `halfStep_neg_two_pow_eq_signed_id`: `(H_{Ly}(-2))^(2*Ly + 1) s = (-1)^(#arcs(s)) * s`
     for all `Ly ≥ 1` and all link states in every sector.

6. **Positive-Real (`v > 0`, `Q > 0`) Intertwining, Sector-1 Primitivity, & All-`Ly` Spectral Domination:**
   - `transferMatR_pow_closeDefects_lt_of_higher_sector`: exact order-preserving
     intertwining with `closeDefects` and strict `(2*Ly + 1)`-step domination of every
     higher defect sector (`defectCount ≥ 2`) below sector 1 (`defectCount = 1`).
   - `transfer_sector1_primitive`: strict entrywise positivity
     `0 < ((T^{(1)}(v))^((2*Ly+1)^2 + 2))_{t,s}` for all sector-1 link states `s, t`.
   - `positive_real_higher_sector_strictly_dominated`: every higher-sector eigenvalue `μ`
     satisfies `|μ|^2 < lam1^2` strictly below the positive sector-1 Perron root `lam1`.
   - `positive_real_sector1_unique_dominant_and_simple`: on sector 1, `|μ|^2 ≤ lam1^2`,
     equality forces `μ = (lam1, 0)` (unique simple dominant real eigenvalue, collinearity
     with the positive Perron vector `x`), and `positive_real_sector1_real_eigenspace_simple`.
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

-- ============================================================================
-- Section 7: Exact Odd-Power Signed Half-Step Periodicity H(-2)^(2*Ly+1) = (-1)^a * I
-- ============================================================================

section SignedHalfStepPeriodicity

private theorem countP_congr_bool {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countP_inc_one {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (p q : α → Bool)
    (hpa : p a = false) (hqa : q a = true) (hsame : ∀ x ∈ l, x ≠ a → q x = p x) :
    l.countP q = l.countP p + 1 := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    by_cases hba : b = a
    · subst hba
      have htl : tl.countP q = tl.countP p :=
        countP_congr_bool q p tl (fun x hx => hsame x (List.mem_cons_of_mem b hx) (fun h => hnd.1 (h ▸ hx)))
      simp [hpa, hqa, htl]
    · have hatl : a ∈ tl := by cases ha with | head => exact absurd rfl hba | tail _ hr => exact hr
      have htl := ih hnd.2 hatl (fun x hx hne => hsame x (List.mem_cons_of_mem b hx) hne)
      rw [hsame b List.mem_cons_self hba, htl]
      cases p b <;> simp

private theorem countP_swap_pair {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (p q : α → Bool)
    (hpa : p a = false) (hqa : q a = true) (hpb : p b = true) (hqb : q b = false)
    (hsame : ∀ x ∈ l, x ≠ a → x ≠ b → q x = p x) :
    l.countP q = l.countP p := by
  let mid : α → Bool := fun x => if x = b then true else q x
  have h1 : l.countP mid = l.countP p + 1 := by
    apply countP_inc_one l hnd a ha p mid hpa (by simp [mid, hab, hqa])
    intro x hx hxa
    by_cases hxb : x = b
    · subst hxb; simp [mid, hpb]
    · simp [mid, hxb, hsame x hx hxa hxb]
  have h2 : l.countP mid = l.countP q + 1 := by
    apply countP_inc_one l hnd b hb q mid hqb (by simp [mid])
    intro x _ hxb
    simp [mid, hxb]
  omega

def pairedCount {N : Nat} (s : LinkState N) : Nat :=
  (List.finRange N).countP (fun k => decide (s.partner k ≠ none))

def defectCount {N : Nat} (s : LinkState N) : Nat :=
  (List.finRange N).countP (fun k => decide (s.partner k = none))

theorem defectCount_add_pairedCount {N : Nat} (s : LinkState N) :
    defectCount s + pairedCount s = N := by
  have hgen : ∀ l : List (Fin N),
      l.countP (fun k => decide (s.partner k = none)) +
      l.countP (fun k => decide (s.partner k ≠ none)) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      cases hp : s.partner a with
      | none =>
        have h1 : decide ((none : Option (Fin N)) = none) = true := rfl
        have h2 : decide ((none : Option (Fin N)) ≠ none) = false := rfl
        rw [h1, h2]; simp only [Bool.false_eq_true, ite_true, ite_false]; omega
      | some val =>
        have h1 : decide ((some val : Option (Fin N)) = none) = false := rfl
        have h2 : decide ((some val : Option (Fin N)) ≠ none) = true := rfl
        rw [h1, h2]; simp only [Bool.false_eq_true, ite_true, ite_false]; omega
  rw [defectCount, pairedCount, hgen (List.finRange N), List.length_finRange]

theorem two_mul_arcCount_eq_pairedCount {N : Nat} (s : LinkState N) :
    2 * arcCount s = pairedCount s := by
  let τ : Fin N → Fin N := fun k => match s.partner k with | some j => j | none => k
  have hτ : ∀ k, τ (τ k) = k := fun k => by
    dsimp [τ]
    cases hp : s.partner k with
    | none => rw [hp]
    | some j => rw [s.symm k j hp]
  let f : Fin N → Nat := fun k =>
    match s.partner k with | some j => if decide (k.val < j.val) then 1 else 0 | none => 0
  have hc : ∀ (p : Fin N → Bool) (l : List (Fin N)),
      l.countP p = foldlSum (fun k => if p k then 1 else 0) l := by
    intro p l
    induction l with
    | nil => rfl
    | cons a tl ih => rw [List.countP_cons, foldlSum_cons, ih]; cases p a <;> simp <;> omega
  have harc : arcCount s = foldlSum f (List.finRange N) := by
    unfold arcCount
    rw [hc]
    congr 1
    funext k
    cases hp : s.partner k with
    | none => simp [f, hp]
    | some j => dsimp only [f]; rw [hp]
  have hpair : pairedCount s = foldlSum (fun k => if decide (s.partner k ≠ none) then 1 else 0) (List.finRange N) := by
    unfold pairedCount; exact hc _ _
  rw [harc, hpair]
  have hinv := foldlSum_involution_eq f τ hτ
  have hadd : foldlSum f (List.finRange N) + foldlSum (fun k => f (τ k)) (List.finRange N) =
      foldlSum (fun k => f k + f (τ k)) (List.finRange N) := by
    generalize List.finRange N = l
    induction l with
    | nil => rfl
    | cons a tl ih => rw [foldlSum_cons, foldlSum_cons, foldlSum_cons, ← ih]; omega
  have h2 : 2 * foldlSum f (List.finRange N) = foldlSum (fun k => f k + f (τ k)) (List.finRange N) := by
    omega
  rw [h2]
  congr 1
  funext k
  cases hp : s.partner k with
  | none =>
    have htk : τ k = k := by dsimp [τ]; rw [hp]
    simp [f, hp, htk]
  | some j =>
    have htk : τ k = j := by dsimp [τ]; rw [hp]
    have hsym := s.symm k j hp
    have hne : k.val ≠ j.val := fun heq => s.irrefl k (Fin.ext heq ▸ hp)
    dsimp [f]
    rw [hp, htk, hsym]
    rcases Nat.lt_trichotomy k.val j.val with hlt | heq | hgt
    · have hnot : ¬ (j.val < k.val) := by omega
      simp [hlt, hnot]
    · exact absurd heq hne
    · have hnot : ¬ (k.val < j.val) := by omega
      simp [hgt, hnot]

theorem defectCount_add_two_arcCount {N : Nat} (s : LinkState N) :
    defectCount s + 2 * arcCount s = N := by
  rw [two_mul_arcCount_eq_pairedCount]; exact defectCount_add_pairedCount s

theorem arcCount_eq_sub_defectCount {Ly d : Nat} (s : LinkState (2 * Ly + 1))
    (hd : defectCount s = 2 * d - 1) (hd1 : d ≥ 1) :
    arcCount s = Ly + 1 - d := by
  have h := defectCount_add_two_arcCount s
  omega

theorem defectCount_odd {Ly : Nat} (s : LinkState (2 * Ly + 1)) :
    defectCount s % 2 = 1 := by
  have h := defectCount_add_two_arcCount s
  omega

theorem pairedCount_rewireLeftDefect {N : Nat} (s : LinkState N) (i b : Fin N) (hi : i.val + 1 < N)
    (hdef : s.partner i = none) (hpair : s.partner ⟨i.val + 1, hi⟩ = some b) :
    pairedCount (rewireLeftDefect s i b hi hdef hpair) = pairedCount s := by
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  have hi1_eq : (⟨i.val + 1, hi⟩ : Fin N) = i1 := rfl
  have hbi : b ≠ i := fun h => by
    have hs := s.symm _ _ hpair
    rw [h, hdef] at hs; cases hs
  have hbi1 : b ≠ i1 := fun h => s.irrefl i1 (hpair.trans (congrArg some h))
  apply countP_swap_pair (List.finRange N) (List.nodup_finRange N) i b
    (List.mem_finRange i) (List.mem_finRange b) hbi.symm
  · simp [hdef]
  · simp [rewireLeftDefect]
  · simp [s.symm _ _ hpair]
  · have hb_none : (rewireLeftDefect s i b hi hdef hpair).partner b = none := by
      dsimp only [rewireLeftDefect]; rw [hi1_eq, ite_eq_right hbi, ite_eq_right hbi1, ite_eq_left rfl]
    simp [hb_none]
  · intro k _ hki hkb
    by_cases hki1 : k = i1
    · subst hki1
      have hne1 : (i1 : Fin N) ≠ i := fun h => by
        have hv := congrArg Fin.val h; dsimp [i1] at hv; omega
      have hp' : (rewireLeftDefect s i b hi hdef hpair).partner i1 = some i := by
        dsimp only [rewireLeftDefect]; rw [hi1_eq, ite_eq_right hne1, ite_eq_left rfl]
      have hpair' : s.partner i1 = some b := hpair
      simp [hp', hpair']
    · have hp' : (rewireLeftDefect s i b hi hdef hpair).partner k = s.partner k := by
        dsimp only [rewireLeftDefect]; rw [hi1_eq, ite_eq_right hki, ite_eq_right hki1, ite_eq_right hkb]
      rw [hp']

theorem pairedCount_rewireRightDefect {N : Nat} (s : LinkState N) (i a : Fin N) (hi : i.val + 1 < N)
    (hpair : s.partner i = some a) (hdef : s.partner ⟨i.val + 1, hi⟩ = none) :
    pairedCount (rewireRightDefect s i a hi hpair hdef) = pairedCount s := by
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  have hi1_eq : (⟨i.val + 1, hi⟩ : Fin N) = i1 := rfl
  have hne_i : i1 ≠ i := fun h => by
    have hv := congrArg Fin.val h; dsimp [i1] at hv; omega
  have hai : a ≠ i := fun h => s.irrefl i (hpair.trans (congrArg some h))
  have hai1 : a ≠ i1 := fun h => by
    have hs := s.symm _ _ hpair
    rw [h, hdef] at hs; cases hs
  apply countP_swap_pair (List.finRange N) (List.nodup_finRange N) i1 a
    (List.mem_finRange i1) (List.mem_finRange a) hai1.symm
  · simp [i1, hdef]
  · have hi1_some : (rewireRightDefect s i a hi hpair hdef).partner i1 = some i := by
      dsimp only [rewireRightDefect]; rw [hi1_eq, ite_eq_right hne_i, ite_eq_left rfl]
    simp [hi1_some]
  · simp [s.symm _ _ hpair]
  · have ha_none : (rewireRightDefect s i a hi hpair hdef).partner a = none := by
      dsimp only [rewireRightDefect]; rw [hi1_eq, ite_eq_right hai, ite_eq_right hai1, ite_eq_left rfl]
    simp [ha_none]
  · intro k _ hk1 hka
    by_cases hk0 : k = i
    · have hp' : (rewireRightDefect s i a hi hpair hdef).partner i = some i1 := by
        dsimp only [rewireRightDefect]; rw [hi1_eq, ite_eq_left rfl]
      simp [hk0, hp', hpair]
    · have hp' : (rewireRightDefect s i a hi hpair hdef).partner k = s.partner k := by
        dsimp only [rewireRightDefect]; rw [hi1_eq, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hka]
      rw [hp']

theorem pairedCount_rewireTwoArcs {N : Nat} (s : LinkState N) (i a b : Fin N) (hi : i.val + 1 < N)
    (ha : s.partner i = some a) (hb : s.partner ⟨i.val + 1, hi⟩ = some b) (hne : a ≠ ⟨i.val + 1, hi⟩) :
    pairedCount (rewireTwoArcs s i a b hi ha hb hne) = pairedCount s := by
  apply countP_congr_bool
  intro k _
  by_cases h1 : k = i
  · subst h1; simp [rewireTwoArcs, ha]
  · by_cases h2 : k = ⟨i.val + 1, hi⟩
    · subst h2; simp [rewireTwoArcs, h1, hb]
    · by_cases h3 : k = a
      · subst h3; simp [rewireTwoArcs, h1, h2, s.symm _ _ ha]
      · by_cases h4 : k = b
        · subst h4; simp [rewireTwoArcs, h1, h2, h3, s.symm _ _ hb]
        · simp [rewireTwoArcs, h1, h2, h3, h4]

theorem pairedCount_revState {N : Nat} (s : LinkState N) :
    pairedCount (revState s) = pairedCount s := by
  have hc : ∀ (p : Fin N → Bool),
      (List.finRange N).countP p = foldlSum (fun k => if p k then 1 else 0) (List.finRange N) := by
    intro p
    generalize List.finRange N = l
    induction l with
    | nil => rfl
    | cons a tl ih => rw [List.countP_cons, foldlSum_cons, ih]; cases p a <;> simp <;> omega
  unfold pairedCount
  rw [hc, hc]
  have heq : (fun k => if decide ((revState s).partner k ≠ none) then 1 else 0) =
      (fun k => (fun j => if decide (s.partner j ≠ none) then 1 else 0) (revFin k)) := by
    funext k
    unfold revState
    cases hp : s.partner (revFin k) <;> simp [hp]
  rw [heq]
  exact foldlSum_involution_eq (fun j => if decide (s.partner j ≠ none) = true then 1 else 0) revFin revFin_revFin

theorem arcCount_rewireLeftDefect {N : Nat} (s : LinkState N) (i b : Fin N) (hi : i.val + 1 < N)
    (hdef : s.partner i = none) (hpair : s.partner ⟨i.val + 1, hi⟩ = some b) :
    arcCount (rewireLeftDefect s i b hi hdef hpair) = arcCount s := by
  have h1 := two_mul_arcCount_eq_pairedCount (rewireLeftDefect s i b hi hdef hpair)
  have h2 := two_mul_arcCount_eq_pairedCount s
  rw [pairedCount_rewireLeftDefect] at h1
  omega

theorem arcCount_rewireRightDefect {N : Nat} (s : LinkState N) (i a : Fin N) (hi : i.val + 1 < N)
    (hpair : s.partner ⟨i.val, Nat.lt_of_succ_lt hi⟩ = some a) (hdef : s.partner ⟨i.val + 1, hi⟩ = none) :
    arcCount (rewireRightDefect s i a hi hpair hdef) = arcCount s := by
  have h1 := two_mul_arcCount_eq_pairedCount (rewireRightDefect s i a hi hpair hdef)
  have h2 := two_mul_arcCount_eq_pairedCount s
  rw [pairedCount_rewireRightDefect] at h1
  omega

theorem arcCount_rewireTwoArcs {N : Nat} (s : LinkState N) (i a b : Fin N) (hi : i.val + 1 < N)
    (ha : s.partner i = some a) (hb : s.partner ⟨i.val + 1, hi⟩ = some b) (hne : a ≠ ⟨i.val + 1, hi⟩) :
    arcCount (rewireTwoArcs s i a b hi ha hb hne) = arcCount s := by
  have h1 := two_mul_arcCount_eq_pairedCount (rewireTwoArcs s i a b hi ha hb hne)
  have h2 := two_mul_arcCount_eq_pairedCount s
  rw [pairedCount_rewireTwoArcs] at h1
  omega

theorem arcCount_revState {N : Nat} (s : LinkState N) :
    arcCount (revState s) = arcCount s := by
  have h1 := two_mul_arcCount_eq_pairedCount (revState s)
  have h2 := two_mul_arcCount_eq_pairedCount s
  rw [pairedCount_revState] at h1
  omega

def HasArcCount {N : Nat} (a : Nat) (u : LC N) : Prop :=
  ∀ p ∈ u, arcCount p.2 = a

theorem hasArcCount_append {N : Nat} {a : Nat} {u v : LC N}
    (hu : HasArcCount a u) (hv : HasArcCount a v) : HasArcCount a (u ++ v) := fun p hp => by
  rw [List.mem_append] at hp
  cases hp with
  | inl h => exact hu p h
  | inr h => exact hv p h

theorem hasArcCount_scaleLC {N : Nat} {a : Nat} (k : Int) {u : LC N}
    (hu : HasArcCount a u) : HasArcCount a (scaleLC k u) := by
  induction u with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    intro p hp
    rcases hd with ⟨c, s⟩
    simp only [scaleLC, List.mem_cons] at hp
    cases hp with
    | inl h => rw [h]; exact hu (c, s) List.mem_cons_self
    | inr h => exact ih (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq)) p h

theorem hasArcCount_bindLC {N : Nat} {a : Nat} {op : LinkState N → LC N} {u : LC N}
    (hop : ∀ s, arcCount s = a → HasArcCount a (op s)) (hu : HasArcCount a u) :
    HasArcCount a (bindLC op u) := by
  induction u with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [bindLC]
    exact hasArcCount_append
      (hasArcCount_scaleLC c (hop s (hu (c, s) List.mem_cons_self)))
      (ih (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq)))

theorem hasArcCount_tlGen {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) :
    HasArcCount (arcCount s) (tlGen i hi v s) := by
  cases h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ with
  | none =>
    cases h2 : s.partner ⟨i + 1, hi⟩ with
    | none => rw [tlGen_none_none i hi v s h1 h2]; intro p hp; cases hp
    | some b =>
      rw [tlGen_none_some i hi v s b h1 h2]
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact arcCount_rewireLeftDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ b hi h1 h2
  | some a =>
    cases h2 : s.partner ⟨i + 1, hi⟩ with
    | none =>
      rw [tlGen_some_none i hi v s a h1 h2]
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact arcCount_rewireRightDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ a hi h1 h2
    | some b =>
      by_cases heq : a = ⟨i + 1, hi⟩
      · rw [tlGen_some_some_eq i hi v s a b h1 h2 heq]
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]
      · rw [tlGen_some_some_ne i hi v s a b h1 h2 heq]
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]; exact arcCount_rewireTwoArcs s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi h1 h2 heq

theorem hasArcCount_onePlusTL {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Int) (s : LinkState N) :
    HasArcCount (arcCount s) (onePlusTL i hi v s) := by
  unfold onePlusTL
  intro p hp
  simp only [List.mem_cons] at hp
  cases hp with
  | inl h => rw [h]
  | inr h => exact hasArcCount_tlGen i hi v s p h

theorem hasArcCount_tlEvenProd {Ly : Nat} (v : Int) {a : Nat} {u : LC (2 * Ly + 1)}
    (hu : HasArcCount a u) : HasArcCount a (tlEvenProd Ly v u) := by
  unfold tlEvenProd
  have haux : ∀ m (hm : m ≤ Ly), HasArcCount a (tlEvenProdAux Ly v m hm u) := by
    intro m
    induction m with
    | zero => intro _; exact hu
    | succ m ih =>
      intro hm
      simp only [tlEvenProdAux]
      exact hasArcCount_bindLC (fun s hs => hs ▸ hasArcCount_onePlusTL _ _ v s) (ih (Nat.le_of_succ_le hm))
  exact haux Ly (Nat.le_refl Ly)

theorem hasArcCount_revLC {N : Nat} {a : Nat} {u : LC N} (hu : HasArcCount a u) :
    HasArcCount a (revLC u) := by
  unfold revLC
  exact hasArcCount_bindLC (fun s hs => by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]; dsimp only; rw [arcCount_revState]; exact hs) hu

theorem hasArcCount_halfStep {Ly : Nat} (v : Int) {a : Nat} {u : LC (2 * Ly + 1)}
    (hu : HasArcCount a u) : HasArcCount a (halfStep Ly v u) :=
  hasArcCount_tlEvenProd v (hasArcCount_revLC hu)

theorem phiLC_revLC_of_hasArcCount {N : Nat} {a : Nat} {u : LC N}
    (hu : HasArcCount a u) (x : Fin N → Bool) :
    phiLC (revLC u) x = (if a % 2 = 0 then 1 else -1) * phiLC u (fun k => x (revFin k)) := by
  induction u with
  | nil => simp [revLC, bindLC, phiLC, evalLC]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    have hs : arcCount s = a := hu (c, s) List.mem_cons_self
    have htl := ih (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq))
    unfold revLC phiLC at htl ⊢
    simp only [bindLC, evalLC_append, evalLC_scaleLC, evalLC] at htl ⊢
    rw [Int.one_mul, Int.add_zero, phi_revState, hs, htl,
        Int.mul_add, ← Int.mul_assoc c, Int.mul_comm c, Int.mul_assoc]

theorem phiLC_halfStep_of_hasArcCount {Ly : Nat} {a : Nat} {u : LC (2 * Ly + 1)}
    (hu : HasArcCount a u) (x : Fin (2 * Ly + 1) → Bool) :
    phiLC (halfStep Ly (-2) u) x =
      (if a % 2 = 0 then 1 else -1) * phiLC u (fun k => x (halfCyclePerm Ly k)) := by
  unfold halfStep
  rw [phiLC_tlEvenProd, phiLC_revLC_of_hasArcCount hu]
  rfl

theorem phiLC_halfStep_pow_of_hasArcCount {Ly : Nat} (n a : Nat) {u : LC (2 * Ly + 1)}
    (hu : HasArcCount a u) (x : Fin (2 * Ly + 1) → Bool) :
    phiLC (iter (halfStep Ly (-2)) n u) x =
      (if (a * n) % 2 = 0 then 1 else -1) * phiLC u (fun k => x (iter (halfCyclePerm Ly) n k)) := by
  induction n generalizing u with
  | zero =>
    simp only [iter, Nat.mul_zero, Nat.zero_mod, ite_true, Int.one_mul]
  | succ n ih =>
    change phiLC (iter (halfStep Ly (-2)) n (halfStep Ly (-2) u)) x = _
    rw [ih (hasArcCount_halfStep (-2) hu), phiLC_halfStep_of_hasArcCount hu]
    have hmod : ((a * (n + 1)) % 2 = 0) ↔ ((a * n) % 2 = 0 ↔ a % 2 = 0) := by
      have hmul := Nat.mul_mod a (n + 1) 2
      have hmuln := Nat.mul_mod a n 2
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        simp [ha, hn] at hmul hmuln ⊢ <;> omega
    have hiter : (fun k => x (iter (halfCyclePerm Ly) n (halfCyclePerm Ly k))) =
        (fun k => x (iter (halfCyclePerm Ly) (n + 1) k)) := rfl
    rw [hiter]
    by_cases ha : a % 2 = 0 <;> by_cases han : (a * n) % 2 = 0
    · have h1 : (a * (n + 1)) % 2 = 0 := hmod.mpr (iff_of_true han ha)
      simp [ha, han, h1]
    · have h1 : (a * (n + 1)) % 2 ≠ 0 := fun hh => han ((hmod.mp hh).mpr ha)
      simp [ha, han, h1]
    · have h1 : (a * (n + 1)) % 2 ≠ 0 := fun hh => ha ((hmod.mp hh).mp han)
      simp [ha, han, h1]
    · have h1 : (a * (n + 1)) % 2 = 0 := hmod.mpr (iff_of_false han ha)
      simp [ha, han, h1]

/-- **Universal Odd-Power Signed Half-Step Periodicity Theorem at `v = -2` (`Q = 4`) (ALL `Ly ≥ 1`, ALL sectors):**
Every basis link state `s` on `2*Ly + 1` sites satisfies `(H(-2))^(2*Ly + 1) s = (-1)^(arcCount s) * s`,
strictly refining `(H(-2))^(2*(2*Ly+1)) = I` (`T(-2)^(2*Ly+1) = I`) across all even and odd sectors `d`. -/
theorem halfStep_neg_two_pow_eq_signed_id (Ly : Nat) (s : LinkState (2 * Ly + 1)) :
    EqLC (iter (halfStep Ly (-2)) (2 * Ly + 1) [(1, s)])
         [(if arcCount s % 2 = 0 then 1 else -1, s)] := by
  let sgn : Int := if arcCount s % 2 = 0 then 1 else -1
  let diff := iter (halfStep Ly (-2)) (2 * Ly + 1) [(1, s)] ++ scaleLC (-sgn) [(1, s)]
  have hzero : ∀ x, phiLC diff x = 0 := by
    intro x
    unfold diff phiLC
    rw [evalLC_append, evalLC_scaleLC]
    have hu : HasArcCount (arcCount s) [(1, s)] := fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]
    change phiLC (iter (halfStep Ly (-2)) (2 * Ly + 1) [(1, s)]) x + (-sgn) * phiLC [(1, s)] x = 0
    rw [phiLC_halfStep_pow_of_hasArcCount (2 * Ly + 1) (arcCount s) hu]
    have hcyc : (fun k => x (iter (halfCyclePerm Ly) (2 * Ly + 1) k)) = x := by
      funext k; rw [halfCycle_pow_eq_id Ly k]
    have hpar : (arcCount s * (2 * Ly + 1)) % 2 = 0 ↔ arcCount s % 2 = 0 := by
      have hm := Nat.mul_mod (arcCount s) (2 * Ly + 1) 2
      have hodd : (2 * Ly + 1) % 2 = 1 := by omega
      rw [hodd, Nat.mul_one, Nat.mod_mod] at hm
      omega
    rw [hcyc]
    by_cases ha : arcCount s % 2 = 0
    · have ha' : (arcCount s * (2 * Ly + 1)) % 2 = 0 := hpar.mpr ha
      simp [sgn, ha, ha']; omega
    · have ha' : (arcCount s * (2 * Ly + 1)) % 2 ≠ 0 := fun hh => ha (hpar.mp hh)
      simp [sgn, ha, ha']; omega
  intro t
  have hdt := phi_injective diff hzero t
  unfold diff coeffLC at hdt
  rw [evalLC_append, evalLC_scaleLC] at hdt
  change coeffLC (iter (halfStep Ly (-2)) (2 * Ly + 1) [(1, s)]) t + (-sgn) * coeffLC [(1, s)] t = 0 at hdt
  have hcr : coeffLC [(sgn, s)] t = sgn * coeffLC [(1, s)] t := by
    unfold coeffLC; simp only [evalLC, Int.add_zero, Int.one_mul]
  have hneg : (-sgn) * coeffLC [(1, s)] t = -(sgn * coeffLC [(1, s)] t) := Int.neg_mul sgn _
  rw [hneg] at hdt
  rw [hcr]; omega

end SignedHalfStepPeriodicity

-- ============================================================================
-- Section 8: Positive-Real (v > 0, Q > 0) All-Sector Domination, Primitivity,
--            and Unique Simple Dominant Eigenvalue (ALL Ly ≥ 1)
-- ============================================================================

section PositiveRealDomination
variable {R : Type} [OrdCommRing R]

local notation "𝟎" => OrdCommRing.zero (R := R)
local notation "𝟏" => OrdCommRing.one (R := R)
local infixl:65 " ⊞ " => OrdCommRing.add
local prefix:75 "⊖" => OrdCommRing.neg
local infixl:70 " ⊗ " => OrdCommRing.mul
local infix:50 " ≼ " => OrdCommRing.le
local infix:50 " ≺ " => OrdCommRing.lt
local infixl:65 " ⊝ " => rsub

-- Part 8A: Ordered-ring linear combinations LCR R N

abbrev LCR (R : Type) (N : Nat) := List (R × LinkState N)

def evalLCR {N : Nat} (f : LinkState N → R) : LCR R N → R
  | [] => 𝟎
  | (c, s) :: rest => (c ⊗ f s) ⊞ evalLCR f rest

def scaleLCR {N : Nat} (k : R) : LCR R N → LCR R N
  | [] => []
  | (c, s) :: rest => (k ⊗ c, s) :: scaleLCR k rest

def bindLCR {N : Nat} (op : LinkState N → LCR R N) : LCR R N → LCR R N
  | [] => []
  | (c, s) :: rest => scaleLCR c (op s) ++ bindLCR op rest

def coeffLCR {N : Nat} (u : LCR R N) (t : LinkState N) : R :=
  evalLCR (fun s => if s = t then 𝟏 else 𝟎) u

def NonnegLCR {N : Nat} (u : LCR R N) : Prop :=
  ∀ p ∈ u, 𝟎 ≼ p.1

theorem evalLCR_append {N : Nat} (f : LinkState N → R) (u v : LCR R N) :
    evalLCR f (u ++ v) = evalLCR f u ⊞ evalLCR f v := by
  induction u with
  | nil => simp [evalLCR, OrdCommRing.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [List.cons_append, evalLCR, ih, OrdCommRing.add_assoc]

theorem evalLCR_scaleLCR {N : Nat} (f : LinkState N → R) (k : R) (u : LCR R N) :
    evalLCR f (scaleLCR k u) = k ⊗ evalLCR f u := by
  induction u with
  | nil => simp [scaleLCR, evalLCR, rmul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [scaleLCR, evalLCR, ih, OrdCommRing.left_distrib, OrdCommRing.mul_assoc]

theorem evalLCR_bindLCR {N : Nat} (f : LinkState N → R) (op : LinkState N → LCR R N) (u : LCR R N) :
    evalLCR f (bindLCR op u) = evalLCR (fun s => evalLCR f (op s)) u := by
  induction u with
  | nil => simp [bindLCR, evalLCR]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [bindLCR, evalLCR_append, evalLCR_scaleLCR, evalLCR, ih]

theorem evalLCR_congr {N : Nat} {f g : LinkState N → R} (u : LCR R N)
    (h : ∀ p ∈ u, f p.2 = g p.2) : evalLCR f u = evalLCR g u := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLCR, h (c, s) List.mem_cons_self,
      ih (fun q hq => h q (List.mem_cons_of_mem (c, s) hq))]

theorem nonnegLCR_append {N : Nat} {u v : LCR R N} (hu : NonnegLCR u) (hv : NonnegLCR v) :
    NonnegLCR (u ++ v) := fun p hp => by
  rw [List.mem_append] at hp
  cases hp with
  | inl h => exact hu p h
  | inr h => exact hv p h

theorem nonnegLCR_scaleLCR {N : Nat} {k : R} (hk : 𝟎 ≼ k) {u : LCR R N} (hu : NonnegLCR u) :
    NonnegLCR (scaleLCR k u) := by
  induction u with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    intro p hp
    simp only [scaleLCR, List.mem_cons] at hp
    cases hp with
    | inl h => rw [h]; exact OrdCommRing.mul_nonneg k c hk (hu (c, s) List.mem_cons_self)
    | inr h => exact ih (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq)) p h

theorem nonnegLCR_bindLCR {N : Nat} {op : LinkState N → LCR R N} {u : LCR R N}
    (hop : ∀ s, NonnegLCR (op s)) (hu : NonnegLCR u) :
    NonnegLCR (bindLCR op u) := by
  induction u with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [bindLCR]
    exact nonnegLCR_append (nonnegLCR_scaleLCR (hu (c, s) List.mem_cons_self) (hop s))
      (ih (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq)))

theorem evalLCR_nonneg {N : Nat} {f : LinkState N → R} {u : LCR R N}
    (hf : ∀ p ∈ u, 𝟎 ≼ f p.2) (hu : NonnegLCR u) : 𝟎 ≼ evalLCR f u := by
  induction u with
  | nil => exact OrdCommRing.le_refl 𝟎
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLCR]
    exact radd_nonneg
      (OrdCommRing.mul_nonneg c (f s) (hu (c, s) List.mem_cons_self) (hf (c, s) List.mem_cons_self))
      (ih (fun q hq => hf q (List.mem_cons_of_mem (c, s) hq)) (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq)))

theorem coeffLCR_nonneg {N : Nat} {u : LCR R N} (hu : NonnegLCR u) (t : LinkState N) :
    𝟎 ≼ coeffLCR u t := by
  apply evalLCR_nonneg _ hu
  intro p _
  by_cases h : p.2 = t
  · simp [h, rle_of_lt OrdCommRing.zero_lt_one]
  · simp [h, OrdCommRing.le_refl]

theorem evalLCR_le_of_le {N : Nat} {f g : LinkState N → R} {u : LCR R N}
    (hu : NonnegLCR u) (hle : ∀ p ∈ u, f p.2 ≼ g p.2) :
    evalLCR f u ≼ evalLCR g u := by
  induction u with
  | nil => exact OrdCommRing.le_refl 𝟎
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLCR]
    have h1 := rmul_le_mul_of_nonneg_left (hle (c, s) List.mem_cons_self) (hu (c, s) List.mem_cons_self)
    have h2 := ih (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq))
      (fun q hq => hle q (List.mem_cons_of_mem (c, s) hq))
    exact OrdCommRing.le_trans _ _ _ (radd_le_add_right (evalLCR f tl) h1)
      (OrdCommRing.add_le_add_left (evalLCR f tl) (evalLCR g tl) (c ⊗ g s) h2)

theorem evalLCR_lt_of_exists_pos {N : Nat} {f g : LinkState N → R} {u : LCR R N}
    (hu : NonnegLCR u) (hle : ∀ p ∈ u, f p.2 ≼ g p.2)
    (hlt : ∃ p ∈ u, 𝟎 ≺ p.1 ∧ f p.2 ≺ g p.2) :
    evalLCR f u ≺ evalLCR g u := by
  induction u with
  | nil => rcases hlt with ⟨_, h, _⟩; cases h
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLCR]
    rcases hlt with ⟨q, hq, hq1, hq2⟩
    cases hq with
    | head =>
      have h1 := rmul_lt_mul_of_pos_left hq2 hq1
      have h2 := evalLCR_le_of_le (fun p hp => hu p (List.mem_cons_of_mem (c, s) hp))
        (fun p hp => hle p (List.mem_cons_of_mem (c, s) hp))
      exact rlt_of_lt_of_le (radd_lt_add_right (evalLCR f tl) h1)
        (OrdCommRing.add_le_add_left (evalLCR f tl) (evalLCR g tl) (c ⊗ g s) h2)
    | tail _ hqtl =>
      have h1 := rmul_le_mul_of_nonneg_left (hle (c, s) List.mem_cons_self) (hu (c, s) List.mem_cons_self)
      have h2 := ih (fun p hp => hu p (List.mem_cons_of_mem (c, s) hp))
        (fun p hp => hle p (List.mem_cons_of_mem (c, s) hp)) ⟨q, hqtl, hq1, hq2⟩
      exact rlt_of_le_of_lt (radd_le_add_right (evalLCR f tl) h1)
        (radd_lt_add_left (c ⊗ g s) h2)

theorem coeffLCR_pos_of_mem {N : Nat} {u : LCR R N} (hu : NonnegLCR u)
    {c : R} {t : LinkState N} (hmem : (c, t) ∈ u) (hc : 𝟎 ≺ c) :
    𝟎 ≺ coeffLCR u t := by
  unfold coeffLCR
  have heq0 : ∀ z : LCR R N, evalLCR (fun _ => (𝟎 : R)) z = 𝟎 := by
    intro z; induction z with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨a, _⟩; simp [evalLCR, rmul_zero, OrdCommRing.zero_add, ih]
  calc (𝟎 : R) = evalLCR (fun _ => 𝟎) u := (heq0 u).symm
    _ ≺ evalLCR (fun s => if s = t then 𝟏 else 𝟎) u := by
      apply evalLCR_lt_of_exists_pos hu
      · intro p _; by_cases h : p.2 = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
      · exact ⟨(c, t), hmem, hc, by simp [OrdCommRing.zero_lt_one]⟩

theorem coeffLCR_mem_of_pos {N : Nat} {u : LCR R N} {t : LinkState N} (h : 𝟎 ≺ coeffLCR u t) :
    ∃ c, (c, t) ∈ u := by
  induction u with
  | nil => simp [coeffLCR, evalLCR] at h; exact absurd h (rlt_irrefl 𝟎)
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    by_cases hst : s = t
    · subst hst; exact ⟨c, List.mem_cons_self⟩
    · simp only [coeffLCR, evalLCR, ite_eq_right hst, rmul_zero, OrdCommRing.zero_add] at h
      rcases ih h with ⟨d, hd_mem⟩
      exact ⟨d, List.mem_cons_of_mem (c, s) hd_mem⟩

def tlGenR {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) : LCR R N :=
  let fi : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin N := ⟨i + 1, hi⟩
  match h1 : s.partner fi, h2 : s.partner fi1 with
  | none, none => []
  | none, some b => [(𝟏, rewireLeftDefect s fi b hi h1 h2)]
  | some a, none => [(𝟏, rewireRightDefect s fi a hi h1 h2)]
  | some a, some b =>
    if heq : a = fi1 then [(v, s)]
    else [(𝟏, rewireTwoArcs s fi a b hi h1 h2 heq)]

theorem tlGenR_none_none {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none) (h2 : s.partner ⟨i + 1, hi⟩ = none) :
    tlGenR i hi v s = [] := by
  unfold tlGenR; dsimp only; split
  · rfl
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1

theorem tlGenR_none_some {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) (b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none) (h2 : s.partner ⟨i + 1, hi⟩ = some b) :
    tlGenR i hi v s = [(𝟏, rewireLeftDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ b hi h1 h2)] := by
  unfold tlGenR; dsimp only; split
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i _ heq2; cases Option.some.inj (heq2.symm.trans h2); rfl
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1

theorem tlGenR_some_none {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) (a : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a) (h2 : s.partner ⟨i + 1, hi⟩ = none) :
    tlGenR i hi v s = [(𝟏, rewireRightDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ a hi h1 h2)] := by
  unfold tlGenR; dsimp only; split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; cases Option.some.inj (heq1.symm.trans h1); rfl
  · rename_i _ heq2; rw [h2] at heq2; cases heq2

theorem tlGenR_some_some_eq {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) (a b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a)
    (h2 : s.partner ⟨i + 1, hi⟩ = some b)
    (heq : a = ⟨i + 1, hi⟩) :
    tlGenR i hi v s = [(v, s)] := by
  unfold tlGenR; dsimp only; split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 _
    have ha : _ = a := Option.some.inj (heq1.symm.trans h1)
    rw [dite_eq_left (ha.trans heq)]

theorem tlGenR_some_some_ne {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) (a b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a)
    (h2 : s.partner ⟨i + 1, hi⟩ = some b)
    (hne : a ≠ ⟨i + 1, hi⟩) :
    tlGenR i hi v s = [(𝟏, rewireTwoArcs s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi h1 h2 hne)] := by
  unfold tlGenR; dsimp only; split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 heq2
    cases Option.some.inj (heq1.symm.trans h1)
    cases Option.some.inj (heq2.symm.trans h2)
    rw [dite_eq_right hne]

def onePlusTLR {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) : LCR R N :=
  (𝟏, s) :: tlGenR i hi v s

def tlEvenProdAuxR (Ly : Nat) (v : R) : (m : Nat) → m ≤ Ly → LCR R (2 * Ly + 1) → LCR R (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hprev : m ≤ Ly := Nat.le_of_succ_le hm
    have hi : (2 * m + 1) + 1 < 2 * Ly + 1 := by omega
    bindLCR (onePlusTLR (2 * m + 1) hi v) (tlEvenProdAuxR Ly v m hprev u)

def tlEvenProdR (Ly : Nat) (v : R) (u : LCR R (2 * Ly + 1)) : LCR R (2 * Ly + 1) :=
  tlEvenProdAuxR Ly v Ly (Nat.le_refl Ly) u

def tlOddProdAuxR (Ly : Nat) (v : R) : (m : Nat) → m ≤ Ly → LCR R (2 * Ly + 1) → LCR R (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hprev : m ≤ Ly := Nat.le_of_succ_le hm
    have hi : 2 * (Ly - 1 - m) + 1 < 2 * Ly + 1 := by omega
    bindLCR (onePlusTLR (2 * (Ly - 1 - m)) hi v) (tlOddProdAuxR Ly v m hprev u)

def tlOddProdR (Ly : Nat) (v : R) (u : LCR R (2 * Ly + 1)) : LCR R (2 * Ly + 1) :=
  tlOddProdAuxR Ly v Ly (Nat.le_refl Ly) u

def transferMatR (Ly : Nat) (v : R) (u : LCR R (2 * Ly + 1)) : LCR R (2 * Ly + 1) :=
  tlEvenProdR Ly v (tlOddProdR Ly v u)

def TMatEntry (Ly : Nat) (v : R) (t s : LinkState (2 * Ly + 1)) : R :=
  coeffLCR (transferMatR Ly v [(𝟏, s)]) t

def TMatPowEntry (Ly : Nat) (v : R) (m : Nat) (t s : LinkState (2 * Ly + 1)) : R :=
  coeffLCR (iter (transferMatR Ly v) m [(𝟏, s)]) t

theorem iter_succ_right {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem nonnegLCR_tlGenR {N : Nat} (i : Nat) (hi : i + 1 < N) {v : R} (hv : 𝟎 ≼ v) (s : LinkState N) :
    NonnegLCR (tlGenR i hi v s) := by
  have h1 : 𝟎 ≼ (𝟏 : R) := rle_of_lt OrdCommRing.zero_lt_one
  cases hp1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ with
  | none =>
    cases hp2 : s.partner ⟨i + 1, hi⟩ with
    | none => rw [tlGenR_none_none i hi v s hp1 hp2]; intro _ h; cases h
    | some b =>
      rw [tlGenR_none_some i hi v s b hp1 hp2]
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact h1
  | some a =>
    cases hp2 : s.partner ⟨i + 1, hi⟩ with
    | none =>
      rw [tlGenR_some_none i hi v s a hp1 hp2]
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact h1
    | some b =>
      by_cases heq : a = ⟨i + 1, hi⟩
      · rw [tlGenR_some_some_eq i hi v s a b hp1 hp2 heq]
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]; exact hv
      · rw [tlGenR_some_some_ne i hi v s a b hp1 hp2 heq]
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]; exact h1

theorem nonnegLCR_onePlusTLR {N : Nat} (i : Nat) (hi : i + 1 < N) {v : R} (hv : 𝟎 ≼ v) (s : LinkState N) :
    NonnegLCR (onePlusTLR i hi v s) := by
  intro p hp
  simp only [onePlusTLR, List.mem_cons] at hp
  cases hp with
  | inl h => rw [h]; exact rle_of_lt OrdCommRing.zero_lt_one
  | inr h => exact nonnegLCR_tlGenR i hi hv s p h

theorem nonnegLCR_tlEvenProdR {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) {u : LCR R (2 * Ly + 1)}
    (hu : NonnegLCR u) : NonnegLCR (tlEvenProdR Ly v u) := by
  unfold tlEvenProdR
  have haux : ∀ m (hm : m ≤ Ly), NonnegLCR (tlEvenProdAuxR Ly v m hm u) := by
    intro m
    induction m with
    | zero => intro _; exact hu
    | succ m ih =>
      intro hm; simp only [tlEvenProdAuxR]
      exact nonnegLCR_bindLCR (nonnegLCR_onePlusTLR _ _ hv) (ih (Nat.le_of_succ_le hm))
  exact haux Ly (Nat.le_refl Ly)

theorem nonnegLCR_tlOddProdR {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) {u : LCR R (2 * Ly + 1)}
    (hu : NonnegLCR u) : NonnegLCR (tlOddProdR Ly v u) := by
  unfold tlOddProdR
  have haux : ∀ m (hm : m ≤ Ly), NonnegLCR (tlOddProdAuxR Ly v m hm u) := by
    intro m
    induction m with
    | zero => intro _; exact hu
    | succ m ih =>
      intro hm; simp only [tlOddProdAuxR]
      exact nonnegLCR_bindLCR (nonnegLCR_onePlusTLR _ _ hv) (ih (Nat.le_of_succ_le hm))
  exact haux Ly (Nat.le_refl Ly)

theorem nonnegLCR_transferMatR {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) {u : LCR R (2 * Ly + 1)}
    (hu : NonnegLCR u) : NonnegLCR (transferMatR Ly v u) :=
  nonnegLCR_tlEvenProdR hv (nonnegLCR_tlOddProdR hv hu)

theorem nonnegLCR_transferMatR_pow {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) (m : Nat) {u : LCR R (2 * Ly + 1)}
    (hu : NonnegLCR u) : NonnegLCR (iter (transferMatR Ly v) m u) := by
  induction m generalizing u with
  | zero => exact hu
  | succ m ih => exact ih (nonnegLCR_transferMatR hv hu)

theorem defectCount_rewireLeftDefect {N : Nat} (s : LinkState N) (i b : Fin N) (hi : i.val + 1 < N)
    (hdef : s.partner i = none) (hpair : s.partner ⟨i.val + 1, hi⟩ = some b) :
    defectCount (rewireLeftDefect s i b hi hdef hpair) = defectCount s := by
  have h1 := defectCount_add_pairedCount (rewireLeftDefect s i b hi hdef hpair)
  have h2 := defectCount_add_pairedCount s
  rw [pairedCount_rewireLeftDefect] at h1
  omega

theorem defectCount_rewireRightDefect {N : Nat} (s : LinkState N) (i a : Fin N) (hi : i.val + 1 < N)
    (hpair : s.partner i = some a) (hdef : s.partner ⟨i.val + 1, hi⟩ = none) :
    defectCount (rewireRightDefect s i a hi hpair hdef) = defectCount s := by
  have h1 := defectCount_add_pairedCount (rewireRightDefect s i a hi hpair hdef)
  have h2 := defectCount_add_pairedCount s
  rw [pairedCount_rewireRightDefect] at h1
  omega

theorem defectCount_rewireTwoArcs {N : Nat} (s : LinkState N) (i a b : Fin N) (hi : i.val + 1 < N)
    (ha : s.partner i = some a) (hb : s.partner ⟨i.val + 1, hi⟩ = some b) (hne : a ≠ ⟨i.val + 1, hi⟩) :
    defectCount (rewireTwoArcs s i a b hi ha hb hne) = defectCount s := by
  have h1 := defectCount_add_pairedCount (rewireTwoArcs s i a b hi ha hb hne)
  have h2 := defectCount_add_pairedCount s
  rw [pairedCount_rewireTwoArcs] at h1
  omega

theorem defectCount_tlGenR {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) :
    ∀ p ∈ tlGenR i hi v s, defectCount p.2 = defectCount s := by
  cases hp1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ with
  | none =>
    cases hp2 : s.partner ⟨i + 1, hi⟩ with
    | none => rw [tlGenR_none_none i hi v s hp1 hp2]; intro _ h; cases h
    | some b =>
      rw [tlGenR_none_some i hi v s b hp1 hp2]
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact defectCount_rewireLeftDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ b hi hp1 hp2
  | some a =>
    cases hp2 : s.partner ⟨i + 1, hi⟩ with
    | none =>
      rw [tlGenR_some_none i hi v s a hp1 hp2]
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact defectCount_rewireRightDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ a hi hp1 hp2
    | some b =>
      by_cases heq : a = ⟨i + 1, hi⟩
      · rw [tlGenR_some_some_eq i hi v s a b hp1 hp2 heq]
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]
      · rw [tlGenR_some_some_ne i hi v s a b hp1 hp2 heq]
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]; exact defectCount_rewireTwoArcs s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi hp1 hp2 heq

theorem defectCount_onePlusTLR {N : Nat} (i : Nat) (hi : i + 1 < N) (v : R) (s : LinkState N) :
    ∀ p ∈ onePlusTLR i hi v s, defectCount p.2 = defectCount s := by
  intro p hp
  simp only [onePlusTLR, List.mem_cons] at hp
  cases hp with
  | inl h => rw [h]
  | inr h => exact defectCount_tlGenR i hi v s p h

theorem defectCount_bindLCR {N : Nat} {d : Nat} {op : LinkState N → LCR R N} {u : LCR R N}
    (hop : ∀ s, defectCount s = d → ∀ p ∈ op s, defectCount p.2 = d)
    (hu : ∀ p ∈ u, defectCount p.2 = d) :
    ∀ p ∈ bindLCR op u, defectCount p.2 = d := by
  induction u with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    intro p hp
    simp only [bindLCR, List.mem_append] at hp
    cases hp with
    | inl h =>
      have hs : ∀ q ∈ scaleLCR c (op s), defectCount q.2 = d := by
        have hops := hop s (hu (c, s) List.mem_cons_self)
        clear h ih hu
        generalize op s = l at hops
        induction l with
        | nil => intro _ h0; cases h0
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨c2, s2⟩
          intro q hq; simp only [scaleLCR, List.mem_cons] at hq
          cases hq with
          | inl hm => rw [hm]; exact hops (c2, s2) List.mem_cons_self
          | inr hm => exact ih2 (fun q2 hq2 => hops q2 (List.mem_cons_of_mem (c2, s2) hq2)) q hm
      exact hs p h
    | inr h => exact ih (fun q hq => hu q (List.mem_cons_of_mem (c, s) hq)) p h

theorem defectCount_transferMatR {Ly : Nat} (v : R) {d : Nat} {u : LCR R (2 * Ly + 1)}
    (hu : ∀ p ∈ u, defectCount p.2 = d) :
    ∀ p ∈ transferMatR Ly v u, defectCount p.2 = d := by
  have hodd : ∀ m (hm : m ≤ Ly), ∀ p ∈ tlOddProdAuxR Ly v m hm u, defectCount p.2 = d := by
    intro m; induction m with
    | zero => intro _; exact hu
    | succ m ih =>
      intro hm; simp only [tlOddProdAuxR]
      exact defectCount_bindLCR (fun s hs p hp => (defectCount_onePlusTLR _ _ v s p hp).trans hs)
        (ih (Nat.le_of_succ_le hm))
  have hev : ∀ (w : LCR R (2 * Ly + 1)), (∀ p ∈ w, defectCount p.2 = d) →
      ∀ m (hm : m ≤ Ly), ∀ p ∈ tlEvenProdAuxR Ly v m hm w, defectCount p.2 = d := by
    intro w hw m; induction m with
    | zero => intro _; exact hw
    | succ m ih =>
      intro hm; simp only [tlEvenProdAuxR]
      exact defectCount_bindLCR (fun s hs p hp => (defectCount_onePlusTLR _ _ v s p hp).trans hs)
        (ih (Nat.le_of_succ_le hm))
  exact hev _ (hodd Ly (Nat.le_refl Ly)) Ly (Nat.le_refl Ly)

theorem defectCount_transferMatR_pow {Ly : Nat} (v : R) (m : Nat) {d : Nat} {u : LCR R (2 * Ly + 1)}
    (hu : ∀ p ∈ u, defectCount p.2 = d) :
    ∀ p ∈ iter (transferMatR Ly v) m u, defectCount p.2 = d := by
  induction m generalizing u with
  | zero => exact hu
  | succ m ih => exact ih (defectCount_transferMatR v hu)

theorem evalLCR_onePlusTLR_self_le {N : Nat} (i : Nat) (hi : i + 1 < N) {v : R} (hv : 𝟎 ≼ v)
    (f : LinkState N → R) (hf : ∀ t, 𝟎 ≼ f t) (s : LinkState N) :
    f s ≼ evalLCR f (onePlusTLR i hi v s) := by
  unfold onePlusTLR evalLCR
  rw [OrdCommRing.one_mul]
  have hnn : 𝟎 ≼ evalLCR f (tlGenR i hi v s) :=
    evalLCR_nonneg (fun p _ => hf p.2) (nonnegLCR_tlGenR i hi hv s)
  have h1 := OrdCommRing.add_le_add_left 𝟎 (evalLCR f (tlGenR i hi v s)) (f s) hnn
  rwa [radd_zero] at h1

theorem evalLCR_transferMatR_self_le {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (f : LinkState (2 * Ly + 1) → R) (hf : ∀ t, 𝟎 ≼ f t) (s : LinkState (2 * Ly + 1)) :
    f s ≼ evalLCR f (transferMatR Ly v [(𝟏, s)]) := by
  have hev : ∀ m (hm : m ≤ Ly) (w : LCR R (2 * Ly + 1)), NonnegLCR w →
      evalLCR f w ≼ evalLCR f (tlEvenProdAuxR Ly v m hm w) := by
    intro m; induction m with
    | zero => intro _ _ _; exact OrdCommRing.le_refl _
    | succ m ih =>
      intro hm w hw
      simp only [tlEvenProdAuxR]
      rw [evalLCR_bindLCR]
      have hnn : NonnegLCR (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w) := by
        have hstep : ∀ k (hk : k ≤ Ly), NonnegLCR (tlEvenProdAuxR Ly v k hk w) := by
          intro k; induction k with
          | zero => intro _; exact hw
          | succ k ihk =>
            intro hk; simp only [tlEvenProdAuxR]
            exact nonnegLCR_bindLCR (nonnegLCR_onePlusTLR _ _ hv) (ihk (Nat.le_of_succ_le hk))
        exact hstep m (Nat.le_of_succ_le hm)
      exact OrdCommRing.le_trans _ _ _ (ih (Nat.le_of_succ_le hm) w hw)
        (evalLCR_le_of_le hnn (fun p _ => evalLCR_onePlusTLR_self_le _ _ hv f hf p.2))
  have hodd : ∀ m (hm : m ≤ Ly) (w : LCR R (2 * Ly + 1)), NonnegLCR w →
      evalLCR f w ≼ evalLCR f (tlOddProdAuxR Ly v m hm w) := by
    intro m; induction m with
    | zero => intro _ _ _; exact OrdCommRing.le_refl _
    | succ m ih =>
      intro hm w hw
      simp only [tlOddProdAuxR]
      rw [evalLCR_bindLCR]
      have hnn : NonnegLCR (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) w) := by
        have hstep : ∀ k (hk : k ≤ Ly), NonnegLCR (tlOddProdAuxR Ly v k hk w) := by
          intro k; induction k with
          | zero => intro _; exact hw
          | succ k ihk =>
            intro hk; simp only [tlOddProdAuxR]
            exact nonnegLCR_bindLCR (nonnegLCR_onePlusTLR _ _ hv) (ihk (Nat.le_of_succ_le hk))
        exact hstep m (Nat.le_of_succ_le hm)
      exact OrdCommRing.le_trans _ _ _ (ih (Nat.le_of_succ_le hm) w hw)
        (evalLCR_le_of_le hnn (fun p _ => evalLCR_onePlusTLR_self_le _ _ hv f hf p.2))
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one
  have ho := hodd Ly (Nat.le_refl Ly) [(𝟏, s)] h1s
  have hnn_o := nonnegLCR_tlOddProdR hv h1s
  have he := hev Ly (Nat.le_refl Ly) (tlOddProdR Ly v [(𝟏, s)]) hnn_o
  have hs0 : evalLCR f ([(𝟏, s)] : LCR R (2 * Ly + 1)) = f s := by simp [evalLCR, OrdCommRing.one_mul, radd_zero]
  rw [hs0] at ho
  exact OrdCommRing.le_trans _ _ _ ho he

theorem evalLCR_eq_rsumList {N : Nat} (f : LinkState N → R) (basis : List (LinkState N))
    (hnd : basis.Nodup) (u : LCR R N) (hcov : ∀ p ∈ u, p.2 ∈ basis) :
    evalLCR f u = rsumList (basis.map (fun t => coeffLCR u t ⊗ f t)) := by
  have hshift : ∀ (ll : List R) (init : R), ll.foldl OrdCommRing.add init = init ⊞ rsumList ll := by
    intro ll; induction ll with
    | nil => intro init; unfold rsumList; simp [radd_zero]
    | cons a tl ih =>
      intro init; unfold rsumList
      simp only [List.foldl_cons, OrdCommRing.zero_add]
      rw [ih (init ⊞ a), ih a, OrdCommRing.add_assoc]
  induction basis generalizing u with
  | nil =>
    cases u with
    | nil => simp [evalLCR, rsumList]
    | cons hd _ => exact absurd (hcov hd List.mem_cons_self) (by simp)
  | cons k ks ihk =>
    rw [List.nodup_cons] at hnd
    let u_eq := u.filter (fun p => decide (p.2 = k))
    let u_ne := u.filter (fun p => !decide (p.2 = k))
    have hsplit_eval : ∀ (F : LinkState N → R) (z : LCR R N),
        evalLCR F z = evalLCR F (z.filter (fun p => decide (p.2 = k))) ⊞
                     evalLCR F (z.filter (fun p => !decide (p.2 = k))) := by
      intro F z
      induction z with
      | nil => simp [evalLCR, OrdCommRing.zero_add]
      | cons hd tl ihz =>
        rcases hd with ⟨c, s⟩
        by_cases hsk : s = k
        · have ht1 : decide (s = k) = true := decide_eq_true hsk
          have hf2 : (!decide (s = k)) = false := by rw [ht1]; rfl
          rw [List.filter_cons, ht1, List.filter_cons, hf2]
          simp only [ite_true, Bool.false_eq_true, ite_false, evalLCR, ihz, OrdCommRing.add_assoc]
        · have hf1 : decide (s = k) = false := decide_eq_false hsk
          have ht2 : (!decide (s = k)) = true := by rw [hf1]; rfl
          rw [List.filter_cons, hf1, List.filter_cons, ht2]
          simp only [ite_true, Bool.false_eq_true, ite_false, evalLCR, ihz]
          calc (c ⊗ F s) ⊞ (evalLCR F (tl.filter fun p => decide (p.2 = k)) ⊞ evalLCR F (tl.filter fun p => !decide (p.2 = k)))
              = ((c ⊗ F s) ⊞ evalLCR F (tl.filter fun p => decide (p.2 = k))) ⊞ evalLCR F (tl.filter fun p => !decide (p.2 = k)) :=
                  (OrdCommRing.add_assoc _ _ _).symm
            _ = (evalLCR F (tl.filter fun p => decide (p.2 = k)) ⊞ (c ⊗ F s)) ⊞ evalLCR F (tl.filter fun p => !decide (p.2 = k)) := by
                  rw [OrdCommRing.add_comm (c ⊗ F s)]
            _ = evalLCR F (tl.filter fun p => decide (p.2 = k)) ⊞ ((c ⊗ F s) ⊞ evalLCR F (tl.filter fun p => !decide (p.2 = k))) :=
                  OrdCommRing.add_assoc _ _ _
    have heq_part : evalLCR f u_eq = coeffLCR u k ⊗ f k := by
      have h1 : ∀ (z : LCR R N), evalLCR f (z.filter (fun p => decide (p.2 = k))) = coeffLCR z k ⊗ f k := by
        intro z
        induction z with
        | nil => simp [evalLCR, coeffLCR, rzero_mul]
        | cons hd tl ihz =>
          rcases hd with ⟨c, s⟩
          by_cases hsk : s = k
          · have ht1 : decide (s = k) = true := decide_eq_true hsk
            rw [List.filter_cons, ht1]
            simp only [ite_true, evalLCR, coeffLCR, ihz, ite_eq_left hsk, rmul_one, rright_distrib]
            rw [hsk]
          · have hf1 : decide (s = k) = false := decide_eq_false hsk
            rw [List.filter_cons, hf1]
            simp only [Bool.false_eq_true, ite_false, coeffLCR, evalLCR, ite_eq_right hsk, rmul_zero, OrdCommRing.zero_add] at ihz ⊢
            exact ihz
      exact h1 u
    have hcov_ne : ∀ p ∈ u_ne, p.2 ∈ ks := by
      intro p hp
      rw [List.mem_filter] at hp
      cases hcov p hp.1 with
      | head => simp at hp
      | tail _ hks => exact hks
    have hfilter_coeff : ∀ (s : LinkState N), s ≠ k → ∀ (z : LCR R N),
        evalLCR (fun r => if r = s then 𝟏 else 𝟎) (z.filter (fun p => !decide (p.2 = k))) =
          evalLCR (fun r => if r = s then 𝟏 else 𝟎) z := by
      intro s hns z
      induction z with
      | nil => rfl
      | cons hd tl ihz =>
        rcases hd with ⟨c, t⟩
        by_cases htk : t = k
        · have hf2 : (!decide (t = k)) = false := by simp [htk]
          rw [List.filter_cons, hf2]
          have hne_ts : t ≠ s := fun h => hns (h ▸ htk)
          simp only [Bool.false_eq_true, ite_false, evalLCR, ite_eq_right hne_ts, rmul_zero, OrdCommRing.zero_add]
          exact ihz
        · have ht2 : (!decide (t = k)) = true := by simp [htk]
          rw [List.filter_cons, ht2]
          simp only [ite_true, evalLCR, ihz]
    have hcoeff_ne : ∀ s ∈ ks, coeffLCR u_ne s = coeffLCR u s := fun s hs =>
      hfilter_coeff s (fun heq => hnd.1 (heq ▸ hs)) u
    rw [hsplit_eval f u, heq_part, ihk hnd.2 u_ne hcov_ne]
    simp only [List.map_cons, rsumList, List.foldl_cons, OrdCommRing.zero_add]
    rw [hshift _ (coeffLCR u k ⊗ f k)]
    congr 1
    unfold rsumList
    congr 1
    clear ihk
    exact List.map_congr_left (fun s hs => by rw [hcoeff_ne s hs])

-- Part 8B: Defect-Pairing Intertwining Map `closeDefects`

def defectsList {N : Nat} (s : LinkState N) : List (Fin N) :=
  (List.finRange N).filter (fun k => decide (s.partner k = none))

theorem mem_defectsList {N : Nat} (s : LinkState N) (k : Fin N) :
    k ∈ defectsList s ↔ s.partner k = none := by
  simp [defectsList, List.mem_filter, List.mem_finRange]

theorem defectsList_strictly_increasing {N : Nat} (s : LinkState N) :
    (defectsList s).Pairwise (fun a b => a.val < b.val) := by
  have hfin : (List.finRange N).Pairwise (fun a b : Fin N => a.val < b.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  have hfilter : ∀ {α : Type} (r : α → α → Prop) (p : α → Bool) (l : List α),
      l.Pairwise r → (l.filter p).Pairwise r := by
    intro α r p l hp
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.pairwise_cons] at hp
      simp only [List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ite_false]; exact ih hp.2
      · simp only [ite_true, List.pairwise_cons]
        exact ⟨fun x hx => hp.1 x (List.mem_filter.mp hx).1, ih hp.2⟩
  exact hfilter _ _ _ hfin

theorem length_defectsList {N : Nat} (s : LinkState N) :
    (defectsList s).length = defectCount s := by
  unfold defectsList defectCount
  induction List.finRange N with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases decide (s.partner a = none) <;> simp [List.length_cons, ih]

def pairAdjacentList {N : Nat} : List (Fin N) → Fin N → Option (Fin N)
  | [], _ => none
  | [_], _ => none
  | a :: b :: rest, k =>
    if k = a then some b
    else if k = b then some a
    else pairAdjacentList rest k

theorem pairAdjacentList_some_mem {N : Nat} : ∀ (l : List (Fin N)) (x y : Fin N),
    pairAdjacentList l x = some y → x ∈ l ∧ y ∈ l
  | [], _, _, h => by simp [pairAdjacentList] at h
  | [_], _, _, h => by simp [pairAdjacentList] at h
  | a :: b :: rest, x, y, h => by
    dsimp only [pairAdjacentList] at h
    by_cases hx1 : x = a
    · subst hx1; rw [ite_eq_left rfl] at h; cases h; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · by_cases hx2 : x = b
      · subst hx2; rw [ite_eq_right hx1, ite_eq_left rfl] at h; cases h; exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · rw [ite_eq_right hx1, ite_eq_right hx2] at h
        rcases pairAdjacentList_some_mem rest x y h with ⟨hx, hy⟩
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)⟩

theorem pairAdjacentList_lt {N : Nat} : ∀ (l : List (Fin N)),
    l.Pairwise (fun a b => a.val < b.val) →
    (∀ x y, pairAdjacentList l x = some y → x ≠ y ∧ pairAdjacentList l y = some x) ∧
    (∀ a b c d, pairAdjacentList l a = some b → pairAdjacentList l c = some d → a.val < c.val → c.val < b.val → False) ∧
    (∀ a b c, c ∈ l → pairAdjacentList l a = some b → a.val < c.val → c.val < b.val → False)
  | [], _ => by simp [pairAdjacentList]
  | [_], _ => by simp [pairAdjacentList]
  | a :: b :: rest, hl => by
    rw [List.pairwise_cons] at hl
    have hab : a.val < b.val := hl.1 b List.mem_cons_self
    have hrest_gt_b : ∀ x ∈ rest, b.val < x.val := (List.pairwise_cons.mp hl.2).1
    have hrest_gt_a : ∀ x ∈ rest, a.val < x.val := fun x hx => Nat.lt_trans hab (hrest_gt_b x hx)
    have hrest_pw : rest.Pairwise (fun u v => u.val < v.val) := (List.pairwise_cons.mp hl.2).2
    have ih' := pairAdjacentList_lt rest hrest_pw
    have ha_nmem : a ∉ rest := fun h => Nat.lt_irrefl _ (hrest_gt_a a h)
    have hb_nmem : b ∉ rest := fun h => Nat.lt_irrefl _ (hrest_gt_b b h)
    have hne_ab : a ≠ b := fun h => Nat.lt_irrefl _ (h ▸ hab)
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      dsimp only [pairAdjacentList] at hxy ⊢
      by_cases hx1 : x = a
      · subst hx1; rw [ite_eq_left rfl] at hxy; cases hxy
        exact ⟨hne_ab, by rw [ite_eq_right hne_ab.symm, ite_eq_left rfl]⟩
      · by_cases hx2 : x = b
        · subst hx2; rw [ite_eq_right hx1, ite_eq_left rfl] at hxy; cases hxy
          exact ⟨hne_ab.symm, by rw [ite_eq_left rfl]⟩
        · rw [ite_eq_right hx1, ite_eq_right hx2] at hxy
          have hy_mem := (pairAdjacentList_some_mem rest x y hxy).2
          have hy1 : y ≠ a := fun h => ha_nmem (h ▸ hy_mem)
          have hy2 : y ≠ b := fun h => hb_nmem (h ▸ hy_mem)
          rw [ite_eq_right hy1, ite_eq_right hy2]
          exact ih'.1 x y hxy
    · intro u v c d huv hcd huc hcb
      dsimp only [pairAdjacentList] at huv hcd
      by_cases hu1 : u = a
      · rw [ite_eq_left hu1] at huv; cases huv
        by_cases hc1 : c = a
        · rw [hu1, hc1] at huc; omega
        · by_cases hc2 : c = b
          · rw [hc2] at hcb; omega
          · rw [ite_eq_right hc1, ite_eq_right hc2] at hcd
            have hcm := (pairAdjacentList_some_mem rest c d hcd).1
            have hbc := hrest_gt_b c hcm
            omega
      · by_cases hu2 : u = b
        · rw [ite_eq_right hu1, ite_eq_left hu2] at huv; cases huv; rw [hu2] at huc; omega
        · rw [ite_eq_right hu1, ite_eq_right hu2] at huv
          have hum := (pairAdjacentList_some_mem rest u v huv).1
          have hbu := hrest_gt_b u hum
          by_cases hc1 : c = a
          · rw [hc1] at huc; omega
          · by_cases hc2 : c = b
            · rw [hc2] at huc; omega
            · rw [ite_eq_right hc1, ite_eq_right hc2] at hcd
              exact ih'.2.1 u v c d huv hcd huc hcb
    · intro u v c hc huv huc hcv
      dsimp only [pairAdjacentList] at huv
      by_cases hu1 : u = a
      · subst hu1; rw [ite_eq_left rfl] at huv; cases huv
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc'
        · omega
        · omega
        · have := hrest_gt_b c hc'; omega
      · by_cases hu2 : u = b
        · subst hu2; rw [ite_eq_right hu1, ite_eq_left rfl] at huv; cases huv; omega
        · rw [ite_eq_right hu1, ite_eq_right hu2] at huv
          have hum := (pairAdjacentList_some_mem rest u v huv).1
          have hbu := hrest_gt_b u hum
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hc'
          · omega
          · omega
          · exact ih'.2.2 u v c hc' huv huc hcv

def closeDefects {N : Nat} (s : LinkState N) : LinkState N where
  partner := fun k => match s.partner k with
    | some j => some j
    | none => pairAdjacentList (defectsList s).tail k
  irrefl := fun i h => by
    cases hp : s.partner i with
    | some j => rw [hp] at h; exact s.irrefl i (h ▸ hp)
    | none =>
      rw [hp] at h
      have hpw : ((defectsList s).tail).Pairwise (fun a b => a.val < b.val) := by
        have h0 := defectsList_strictly_increasing s
        cases hdl : defectsList s with
        | nil => simp
        | cons _ tl => rw [hdl] at h0; exact (List.pairwise_cons.mp h0).2
      exact ((pairAdjacentList_lt _ hpw).1 i i h).1 rfl
  symm := fun i j hij => by
    have hpw : ((defectsList s).tail).Pairwise (fun a b => a.val < b.val) := by
      have h0 := defectsList_strictly_increasing s
      cases hdl : defectsList s with
      | nil => simp
      | cons _ tl => rw [hdl] at h0; exact (List.pairwise_cons.mp h0).2
    cases hpi : s.partner i with
    | some j' =>
      rw [hpi] at hij; cases hij
      rw [s.symm i j hpi]
    | none =>
      rw [hpi] at hij
      have hj_mem : j ∈ (defectsList s).tail := (pairAdjacentList_some_mem _ i j hij).2
      have hj_dl : j ∈ defectsList s := by
        cases hdl : defectsList s with
        | nil => rw [hdl] at hj_mem; cases hj_mem
        | cons hd tl => rw [hdl] at hj_mem; exact List.mem_cons_of_mem hd hj_mem
      have hj_none : s.partner j = none := (mem_defectsList s j).mp hj_dl
      rw [hj_none]
      exact ((pairAdjacentList_lt _ hpw).1 i j hij).2
  noncross := fun a b c d hab hcd hac hcb => by
    have hpw : ((defectsList s).tail).Pairwise (fun u v => u.val < v.val) := by
      have h0 := defectsList_strictly_increasing s
      cases hdl : defectsList s with
      | nil => simp
      | cons _ tl => rw [hdl] at h0; exact (List.pairwise_cons.mp h0).2
    have hdl_pw := pairAdjacentList_lt _ hpw
    have ht_sub : ∀ x, x ∈ (defectsList s).tail → s.partner x = none := fun x hx => by
      refine (mem_defectsList s x).mp ?_
      cases hdl : defectsList s with
      | nil => rw [hdl] at hx; cases hx
      | cons hd _ => rw [hdl] at hx; exact List.mem_cons_of_mem hd hx
    cases hpa : s.partner a with
    | some b' =>
      rw [hpa] at hab; cases hab
      cases hpc : s.partner c with
      | some d' =>
        rw [hpc] at hcd; cases hcd
        exact s.noncross a b c d hpa hpc hac hcb
      | none =>
        have hc_un := s.unshaded a b c hpa hac hcb
        exact absurd hpc hc_un
    | none =>
      rw [hpa] at hab
      have ha_tail : a ∈ (defectsList s).tail := (pairAdjacentList_some_mem _ a b hab).1
      have hb_tail : b ∈ (defectsList s).tail := (pairAdjacentList_some_mem _ a b hab).2
      have hb_none : s.partner b = none := ht_sub b hb_tail
      cases hpc : s.partner c with
      | none =>
        rw [hpc] at hcd
        exact absurd (hdl_pw.2.1 a b c d hab hcd hac hcb) False.elim
      | some d' =>
        rw [hpc] at hcd; cases hcd
        have hnd_dc : ∀ (_ : d.val < a.val) (_ : a.val < c.val), False :=
          fun hlt1 hlt2 => absurd hpa (s.unshaded d c a (s.symm c d hpc) hlt1 hlt2)
        have hnb_cd : ∀ (_ : c.val < b.val) (_ : b.val < d.val), False :=
          fun hlt1 hlt2 => absurd hb_none (s.unshaded c d b hpc hlt1 hlt2)
        have hda : d.val ≠ a.val := fun h => by
          have hs := s.symm c d hpc; rw [Fin.ext h, hpa] at hs; cases hs
        have hdb : d.val ≠ b.val := fun h => by
          have hs := s.symm c d hpc; rw [Fin.ext h, hb_none] at hs; cases hs
        rcases Nat.lt_trichotomy a.val d.val with had | had | had
        · refine ⟨had, ?_⟩
          rcases Nat.lt_trichotomy d.val b.val with hdb' | hdb' | hdb'
          · exact hdb'
          · exact absurd hdb' hdb
          · exact False.elim (hnb_cd hcb hdb')
        · exact absurd had.symm hda
        · exact False.elim (hnd_dc had hac)
  unshaded := fun a b c hab hac hcb => by
    have hpw : ((defectsList s).tail).Pairwise (fun u v => u.val < v.val) := by
      have h0 := defectsList_strictly_increasing s
      cases hdl : defectsList s with
      | nil => simp
      | cons _ tl => rw [hdl] at h0; exact (List.pairwise_cons.mp h0).2
    have hdl_pw := pairAdjacentList_lt _ hpw
    intro hc_bad
    cases hpc : s.partner c with
    | some _ => rw [hpc] at hc_bad; cases hc_bad
    | none =>
      rw [hpc] at hc_bad
      cases hpa : s.partner a with
      | some b' =>
        rw [hpa] at hab; cases hab
        exact absurd hpc (s.unshaded a b c hpa hac hcb)
      | none =>
        rw [hpa] at hab
        have hc_dl : c ∈ defectsList s := (mem_defectsList s c).mpr hpc
        have ha_tail : a ∈ (defectsList s).tail := (pairAdjacentList_some_mem _ a b hab).1
        have ha_lt_c : a.val < c.val := hac
        have hc_tail : c ∈ (defectsList s).tail := by
          have h0 := defectsList_strictly_increasing s
          cases hdl : defectsList s with
          | nil => rw [hdl] at hc_dl; cases hc_dl
          | cons d0 tl =>
            rw [hdl] at h0 ha_tail hc_dl
            cases hc_dl with
            | head =>
              have hlt := (List.pairwise_cons.mp h0).1 a ha_tail
              omega
            | tail _ hctl => exact hctl
        exact hdl_pw.2.2 a b c hc_tail hab hac hcb

theorem pairAdjacentList_length_odd {N : Nat} : ∀ (l : List (Fin N)), l.length % 2 = 0 →
    ∀ (k : Fin N), k ∈ l → l.Nodup → ∃ y, pairAdjacentList l k = some y
  | [], _, _, hk, _ => by cases hk
  | [_], hl, _, _, _ => by simp at hl
  | a :: b :: rest, hl, k, hk, hnd => by
    rw [List.nodup_cons] at hnd
    have hnd_b := List.nodup_cons.mp hnd.2
    have hlen : rest.length % 2 = 0 := by simp [List.length_cons] at hl; omega
    dsimp only [pairAdjacentList]
    by_cases hk1 : k = a
    · rw [ite_eq_left hk1]; exact ⟨b, rfl⟩
    · by_cases hk2 : k = b
      · rw [ite_eq_right hk1, ite_eq_left hk2]; exact ⟨a, rfl⟩
      · rw [ite_eq_right hk1, ite_eq_right hk2]
        have hk_rest : k ∈ rest := by
          simp only [List.mem_cons] at hk
          rcases hk with rfl | rfl | hkr
          · exact absurd rfl hk1
          · exact absurd rfl hk2
          · exact hkr
        exact pairAdjacentList_length_odd rest hlen k hk_rest hnd_b.2

theorem defectsList_head_none_tail_some {Ly : Nat} (s : LinkState (2 * Ly + 1)) :
    ∃ d₀ tl, defectsList s = d₀ :: tl ∧ tl.length % 2 = 0 ∧
      (closeDefects s).partner d₀ = none ∧
      (∀ k, k ≠ d₀ → (closeDefects s).partner k ≠ none) := by
  have hodd : defectCount s % 2 = 1 := defectCount_odd s
  have hlen : (defectsList s).length % 2 = 1 := by rw [length_defectsList]; exact hodd
  cases hdl : defectsList s with
  | nil => rw [hdl] at hlen; simp at hlen
  | cons d₀ tl =>
    rw [hdl, List.length_cons] at hlen
    have htl_even : tl.length % 2 = 0 := by omega
    have hpw := defectsList_strictly_increasing s
    rw [hdl, List.pairwise_cons] at hpw
    have hd0_nmem : d₀ ∉ tl := fun h => Nat.lt_irrefl _ (hpw.1 d₀ h)
    have hnd_tl : tl.Nodup := by
      have hpw_tl := hpw.2
      clear hodd hlen htl_even hd0_nmem hdl hpw
      induction tl with
      | nil => exact List.Pairwise.nil
      | cons a rest ih =>
        rw [List.pairwise_cons] at hpw_tl
        rw [List.nodup_cons]
        exact ⟨fun h => Nat.lt_irrefl _ (hpw_tl.1 a h), ih hpw_tl.2⟩
    have hd0_none_s : s.partner d₀ = none := (mem_defectsList s d₀).mp (by rw [hdl]; exact List.mem_cons_self)
    refine ⟨d₀, tl, rfl, htl_even, ?_, ?_⟩
    · dsimp only [closeDefects]; rw [hd0_none_s, hdl]; dsimp only [List.tail]
      cases hpair : pairAdjacentList tl d₀ with
      | none => rfl
      | some y => exact absurd (pairAdjacentList_some_mem tl d₀ y hpair).1 hd0_nmem
    · intro k hkd0
      cases hpk : s.partner k with
      | some j => dsimp only [closeDefects]; rw [hpk]; intro h; cases h
      | none =>
        have hk_dl : k ∈ defectsList s := (mem_defectsList s k).mpr hpk
        rw [hdl, List.mem_cons] at hk_dl
        have hk_tl : k ∈ tl := by rcases hk_dl with rfl | hk'; exact absurd rfl hkd0; exact hk'
        rcases pairAdjacentList_length_odd tl htl_even k hk_tl hnd_tl with ⟨y, hy⟩
        dsimp only [closeDefects]; rw [hpk, hdl]; dsimp only [List.tail]; rw [hy]
        intro h; cases h

theorem defectCount_closeDefects {Ly : Nat} (s : LinkState (2 * Ly + 1)) :
    defectCount (closeDefects s) = 1 := by
  rcases defectsList_head_none_tail_some s with ⟨d₀, _, _, _, hd0, hrest⟩
  have hmem : ∀ k : Fin (2 * Ly + 1), decide ((closeDefects s).partner k = none) = decide (k = d₀) := by
    intro k
    by_cases hk : k = d₀
    · subst hk; simp [hd0]
    · simp [hk, hrest k hk]
  unfold defectCount
  rw [countP_congr_bool _ (fun k => decide (k = d₀)) _ (fun k _ => hmem k)]
  have h1 : ∀ l : List (Fin (2 * Ly + 1)), l.Nodup → d₀ ∈ l → l.countP (fun k => decide (k = d₀)) = 1 := by
    intro l hnd hd
    induction l with
    | nil => cases hd
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.countP_cons]
      by_cases ha : a = d₀
      · subst ha
        have h0 : rest.countP (fun k => decide (k = a)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx hd_eq
          exact hnd.1 ((decide_eq_true_iff.mp hd_eq) ▸ hx)
        rw [ite_eq_left (decide_eq_true rfl), h0]
      · have hrest_mem : d₀ ∈ rest := by cases hd with | head => exact absurd rfl ha | tail _ h => exact h
        have hf : decide (a = d₀) = false := decide_eq_false ha
        rw [ite_eq_right (by simp [hf])]; exact ih hnd.2 hrest_mem
  exact h1 (List.finRange (2 * Ly + 1)) (List.nodup_finRange _) (List.mem_finRange d₀)

theorem defectsList_rewireLeftDefect {N : Nat} (s : LinkState N) (i b : Fin N) (hi : i.val + 1 < N)
    (hdef : s.partner i = none) (hpair : s.partner ⟨i.val + 1, hi⟩ = some b) :
    defectsList (rewireLeftDefect s i b hi hdef hpair) =
      (defectsList s).map (fun k => if k = i then b else k) := by
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  have hpair' : s.partner i1 = some b := hpair
  have hbi : b ≠ i := fun h => by
    have hs := s.symm _ _ hpair'; rw [h, hdef] at hs; cases hs
  have hbi1 : b ≠ i1 := fun h => s.irrefl i1 (h.symm ▸ hpair')
  have hlt : i1.val < b.val := defect_left_forces_right s i b hi hdef hpair
  have hmem_s' : ∀ k, (rewireLeftDefect s i b hi hdef hpair).partner k = none ↔
      (k ≠ i ∧ (k = b ∨ s.partner k = none)) := by
    intro k
    dsimp only [rewireLeftDefect]
    by_cases h1 : k = i
    · rw [ite_eq_left h1]; simp [h1]
    · by_cases h2 : k = i1
      · rw [ite_eq_right h1, ite_eq_left h2, h2]
        have hi1b : i1 ≠ b := hbi1.symm
        have hi1p : s.partner i1 ≠ none := by rw [hpair']; intro h; cases h
        simp [hi1b, hi1p]
      · by_cases h3 : k = b
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3]
          simp [hbi]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; simp [h1, h3]
  have hno_between : ∀ k, i.val < k.val → k.val < b.val → s.partner k ≠ none := by
    intro k hki hkb
    by_cases hki1 : k = i1
    · subst hki1; rw [hpair']; intro h; cases h
    · have hk_gt : i1.val < k.val := by
        have hne : k.val ≠ i1.val := fun h => hki1 (Fin.ext h)
        dsimp [i1] at hne ⊢; omega
      exact s.unshaded i1 b k hpair' hk_gt hkb
  -- Since both lists are strictly increasing and have identical elements, they are equal!
  have hpw_s' := defectsList_strictly_increasing (rewireLeftDefect s i b hi hdef hpair)
  have hpw_map : ((defectsList s).map (fun k => if k = i then b else k)).Pairwise (fun u v => u.val < v.val) := by
    have h0 := defectsList_strictly_increasing s
    clear hmem_s' hpw_s'
    generalize hls : defectsList s = ls
    have hmem_ls : ∀ x, x ∈ ls → s.partner x = none := fun x hx => (mem_defectsList s x).mp (hls ▸ hx)
    rw [hls] at h0
    clear hls
    induction ls with
    | nil => simp
    | cons a tl ih =>
      rw [List.pairwise_cons] at h0
      simp only [List.map_cons, List.pairwise_cons, List.mem_map]
      constructor
      · intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        have hax : a.val < x.val := h0.1 x hx
        by_cases ha : a = i
        · subst ha
          by_cases hx1 : x = a
          · subst hx1; omega
          · rw [ite_eq_left rfl, ite_eq_right hx1]
            have hxn := hmem_ls x (List.mem_cons_of_mem a hx)
            rcases Nat.lt_trichotomy b.val x.val with hbx | heq | hxb
            · exact hbx
            · have hs := s.symm i1 b hpair'; rw [Fin.ext heq, hxn] at hs; cases hs
            · exact absurd hxn (hno_between x hax hxb)
        · by_cases hx1 : x = i
          · subst hx1
            rw [ite_eq_right ha, ite_eq_left rfl]
            have hi_lt_b : x.val < b.val := Nat.lt_trans (Nat.lt_succ_self x.val) hlt
            exact Nat.lt_trans hax hi_lt_b
          · rw [ite_eq_right ha, ite_eq_right hx1]; exact hax
      · exact ih h0.2 (fun x hx => hmem_ls x (List.mem_cons_of_mem a hx))
  have hiff : ∀ x, x ∈ defectsList (rewireLeftDefect s i b hi hdef hpair) ↔
      x ∈ (defectsList s).map (fun k => if k = i then b else k) := by
    intro x
    rw [mem_defectsList, hmem_s', List.mem_map]
    constructor
    · rintro ⟨hxi, rfl | hx⟩
      · exact ⟨i, (mem_defectsList s i).mpr hdef, by simp⟩
      · refine ⟨x, (mem_defectsList s x).mpr hx, ?_⟩
        rw [ite_eq_right hxi]
    · rintro ⟨k, hk, rfl⟩
      have hks : s.partner k = none := (mem_defectsList s k).mp hk
      by_cases hki : k = i
      · subst hki; rw [ite_eq_left rfl]; exact ⟨hbi, Or.inl rfl⟩
      · rw [ite_eq_right hki]; exact ⟨hki, Or.inr hks⟩
  have hsame_sorted : ∀ {α : Type} (r : α → α → Prop) (hr : ∀ a b, r a b → r b a → False)
      (hconn : ∀ a b : α, a = b ∨ r a b ∨ r b a)
      (l₁ l₂ : List α), l₁.Pairwise r → l₂.Pairwise r → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro α r hr hconn l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ h; cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((h b).mpr List.mem_cons_self) (by simp)
    | cons a₁ tl₁ ih =>
      intro l₂ hp1 hp2 h
      cases l₂ with
      | nil => exact absurd ((h a₁).mp List.mem_cons_self) (by simp)
      | cons a₂ tl₂ =>
        rw [List.pairwise_cons] at hp1 hp2
        have ha : a₁ = a₂ := by
          rcases hconn a₁ a₂ with rfl | h12 | h21
          · rfl
          · have hm : a₁ ∈ a₂ :: tl₂ := (h a₁).mp List.mem_cons_self
            cases hm with
            | head => rfl
            | tail _ ht => exact absurd (hp2.1 a₁ ht) (fun hh => hr a₂ a₁ hh h12)
          · have hm : a₂ ∈ a₁ :: tl₁ := (h a₂).mpr List.mem_cons_self
            cases hm with
            | head => rfl
            | tail _ ht => exact absurd (hp1.1 a₂ ht) (fun hh => hr a₁ a₂ hh h21)
        subst ha
        congr 1
        apply ih tl₂ hp1.2 hp2.2
        intro x
        constructor
        · intro hx
          have hne : x ≠ a₁ := fun h => hr _ _ (h ▸ hp1.1 x hx) (h ▸ hp1.1 x hx)
          cases (h x).mp (List.mem_cons_of_mem a₁ hx) with
          | head => exact absurd rfl hne
          | tail _ ht => exact ht
        · intro hx
          have hne : x ≠ a₁ := fun h => hr _ _ (h ▸ hp2.1 x hx) (h ▸ hp2.1 x hx)
          cases (h x).mpr (List.mem_cons_of_mem a₁ hx) with
          | head => exact absurd rfl hne
          | tail _ ht => exact ht
  exact hsame_sorted (fun a b : Fin N => a.val < b.val) (fun a b h1 h2 => by omega)
    (fun a b => by rcases Nat.lt_trichotomy a.val b.val with h | h | h; exact Or.inr (Or.inl h); exact Or.inl (Fin.ext h); exact Or.inr (Or.inr h))
    _ _ hpw_s' hpw_map hiff

theorem defectsList_rewireRightDefect {N : Nat} (s : LinkState N) (i a : Fin N) (hi : i.val + 1 < N)
    (hpair : s.partner i = some a) (hdef : s.partner ⟨i.val + 1, hi⟩ = none) :
    defectsList (rewireRightDefect s i a hi hpair hdef) =
      (defectsList s).map (fun k => if k = ⟨i.val + 1, hi⟩ then a else k) := by
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  have hdef' : s.partner i1 = none := hdef
  have hai : a ≠ i := fun h => s.irrefl i (h.symm ▸ hpair)
  have hai1 : a ≠ i1 := fun h => by
    have hs := s.symm _ _ hpair; rw [h, hdef'] at hs; cases hs
  have hlt : a.val < i.val := defect_right_forces_left s i a hi hpair hdef
  have hmem_s' : ∀ k, (rewireRightDefect s i a hi hpair hdef).partner k = none ↔
      (k ≠ i1 ∧ (k = a ∨ s.partner k = none)) := by
    intro k
    dsimp only [rewireRightDefect]
    by_cases h1 : k = i
    · rw [ite_eq_left h1]
      have hki1 : k ≠ i1 := fun h => by have := congrArg Fin.val (h1.symm.trans h); dsimp [i1] at this; omega
      have hka : k ≠ a := by rw [h1]; exact hai.symm
      have hkp : s.partner k ≠ none := by rw [h1, hpair]; intro h; cases h
      simp [hki1, hka, hkp]
    · by_cases h2 : k = i1
      · rw [ite_eq_right h1, ite_eq_left h2]; simp [h2]
      · by_cases h3 : k = a
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; simp [hai1, h3]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; simp [h2, h3]
  have hno_between : ∀ k, a.val < k.val → k.val < i1.val → s.partner k ≠ none := by
    intro k hak hki1
    by_cases hki : k = i
    · subst hki; rw [hpair]; intro h; cases h
    · have : k.val < i.val := by have : k.val ≠ i.val := fun h => hki (Fin.ext h); dsimp [i1] at hki1; omega
      exact s.unshaded a i k (s.symm _ _ hpair) hak this
  have hpw_s' := defectsList_strictly_increasing (rewireRightDefect s i a hi hpair hdef)
  have hpw_map : ((defectsList s).map (fun k => if k = i1 then a else k)).Pairwise (fun u v => u.val < v.val) := by
    have h0 := defectsList_strictly_increasing s
    clear hmem_s' hpw_s'
    generalize hls : defectsList s = ls
    have hmem_ls : ∀ x, x ∈ ls → s.partner x = none := fun x hx => (mem_defectsList s x).mp (hls ▸ hx)
    rw [hls] at h0
    clear hls
    induction ls with
    | nil => simp
    | cons hd tl ih =>
      rw [List.pairwise_cons] at h0
      simp only [List.map_cons, List.pairwise_cons, List.mem_map]
      constructor
      · intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        have hax : hd.val < x.val := h0.1 x hx
        by_cases hhd : hd = i1
        · subst hhd
          by_cases hx1 : x = i1
          · subst hx1; omega
          · rw [ite_eq_left rfl, ite_eq_right hx1]
            exact Nat.lt_trans (Nat.lt_trans hlt (Nat.lt_succ_self i.val)) hax
        · by_cases hx1 : x = i1
          · subst hx1
            rw [ite_eq_right hhd, ite_eq_left rfl]
            have hdn := hmem_ls hd List.mem_cons_self
            rcases Nat.lt_trichotomy hd.val a.val with hda | heq | had
            · exact hda
            · have hs := s.symm i a hpair; rw [← Fin.ext heq, hdn] at hs; cases hs
            · exact absurd hdn (hno_between hd had hax)
          · rw [ite_eq_right hhd, ite_eq_right hx1]; exact hax
      · exact ih h0.2 (fun x hx => hmem_ls x (List.mem_cons_of_mem hd hx))
  have hiff : ∀ x, x ∈ defectsList (rewireRightDefect s i a hi hpair hdef) ↔
      x ∈ (defectsList s).map (fun k => if k = i1 then a else k) := by
    intro x
    rw [mem_defectsList, hmem_s', List.mem_map]
    constructor
    · rintro ⟨hxi, rfl | hx⟩
      · exact ⟨i1, (mem_defectsList s i1).mpr hdef', by simp⟩
      · refine ⟨x, (mem_defectsList s x).mpr hx, ?_⟩; rw [ite_eq_right hxi]
    · rintro ⟨k, hk, rfl⟩
      have hks : s.partner k = none := (mem_defectsList s k).mp hk
      by_cases hki : k = i1
      · subst hki; rw [ite_eq_left rfl]; exact ⟨hai1, Or.inl rfl⟩
      · rw [ite_eq_right hki]; exact ⟨hki, Or.inr hks⟩
  have hsame_sorted : ∀ {α : Type} (r : α → α → Prop) (hr : ∀ a b, r a b → r b a → False)
      (hconn : ∀ a b : α, a = b ∨ r a b ∨ r b a)
      (l₁ l₂ : List α), l₁.Pairwise r → l₂.Pairwise r → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro α r hr hconn l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ h; cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((h b).mpr List.mem_cons_self) (by simp)
    | cons a₁ tl₁ ih =>
      intro l₂ hp1 hp2 h
      cases l₂ with
      | nil => exact absurd ((h a₁).mp List.mem_cons_self) (by simp)
      | cons a₂ tl₂ =>
        rw [List.pairwise_cons] at hp1 hp2
        have ha : a₁ = a₂ := by
          rcases hconn a₁ a₂ with rfl | h12 | h21
          · rfl
          · have hm : a₁ ∈ a₂ :: tl₂ := (h a₁).mp List.mem_cons_self
            cases hm with | head => rfl | tail _ ht => exact absurd (hp2.1 a₁ ht) (fun hh => hr a₂ a₁ hh h12)
          · have hm : a₂ ∈ a₁ :: tl₁ := (h a₂).mpr List.mem_cons_self
            cases hm with | head => rfl | tail _ ht => exact absurd (hp1.1 a₂ ht) (fun hh => hr a₁ a₂ hh h21)
        subst ha; congr 1
        apply ih tl₂ hp1.2 hp2.2
        intro x; constructor
        · intro hx
          have hne : x ≠ a₁ := fun h => hr _ _ (h ▸ hp1.1 x hx) (h ▸ hp1.1 x hx)
          cases (h x).mp (List.mem_cons_of_mem a₁ hx) with | head => exact absurd rfl hne | tail _ ht => exact ht
        · intro hx
          have hne : x ≠ a₁ := fun h => hr _ _ (h ▸ hp2.1 x hx) (h ▸ hp2.1 x hx)
          cases (h x).mpr (List.mem_cons_of_mem a₁ hx) with | head => exact absurd rfl hne | tail _ ht => exact ht
  exact hsame_sorted (fun u v : Fin N => u.val < v.val) (fun u v h1 h2 => by omega)
    (fun u v => by rcases Nat.lt_trichotomy u.val v.val with h | h | h; exact Or.inr (Or.inl h); exact Or.inl (Fin.ext h); exact Or.inr (Or.inr h))
    _ _ hpw_s' hpw_map hiff

theorem defectsList_rewireTwoArcs {N : Nat} (s : LinkState N) (i a b : Fin N) (hi : i.val + 1 < N)
    (ha : s.partner i = some a) (hb : s.partner ⟨i.val + 1, hi⟩ = some b) (hne : a ≠ ⟨i.val + 1, hi⟩) :
    defectsList (rewireTwoArcs s i a b hi ha hb hne) = defectsList s := by
  unfold defectsList
  congr 1
  funext k
  by_cases h1 : k = i
  · subst h1; simp [rewireTwoArcs, ha]
  · by_cases h2 : k = ⟨i.val + 1, hi⟩
    · subst h2; simp [rewireTwoArcs, h1, hb]
    · by_cases h3 : k = a
      · subst h3; simp [rewireTwoArcs, h1, h2, s.symm _ _ ha]
      · by_cases h4 : k = b
        · subst h4; simp [rewireTwoArcs, h1, h2, h3, s.symm _ _ hb]
        · simp [rewireTwoArcs, h1, h2, h3, h4]

private theorem pairAdjacentList_map_replace {N : Nat} : ∀ (l : List (Fin N)) (u b : Fin N),
    b ∉ l → l.Nodup →
    (∀ k ∈ l, pairAdjacentList (l.map (fun x => if x = u then b else x)) (if k = u then b else k) =
        (pairAdjacentList l k).map (fun x => if x = u then b else x)) ∧
    (∀ k, k ∉ l → k ≠ b → pairAdjacentList (l.map (fun x => if x = u then b else x)) k = none)
  | [], _, _, _, _ => ⟨fun _ hk => (nomatch hk), fun _ _ _ => rfl⟩
  | [a], _, _, _, _ => by
    constructor
    · intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; rfl
    · intro _ _ _; rfl
  | a₁ :: a₂ :: rest, u, b, hb, hnd => by
    let rep := fun x : Fin N => if x = u then b else x
    change (∀ k ∈ a₁ :: a₂ :: rest, pairAdjacentList ((a₁ :: a₂ :: rest).map rep) (rep k) =
        (pairAdjacentList (a₁ :: a₂ :: rest) k).map rep) ∧
      (∀ k, k ∉ a₁ :: a₂ :: rest → k ≠ b → pairAdjacentList ((a₁ :: a₂ :: rest).map rep) k = none)
    rw [List.nodup_cons] at hnd
    have hnd2 := List.nodup_cons.mp hnd.2
    have hbrest : b ∉ rest := fun h => hb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have ih' := pairAdjacentList_map_replace rest u b hbrest hnd2.2
    have hrep_inj : ∀ x y, x ∈ a₁ :: a₂ :: rest → y ∈ a₁ :: a₂ :: rest → rep x = rep y → x = y := by
      intro x y hx hy hxy
      dsimp [rep] at hxy
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · exact hxu.trans hyu.symm
      · rw [ite_eq_left hxu, ite_eq_right hyu] at hxy; exact absurd (hxy ▸ hy) hb
      · rw [ite_eq_right hxu, ite_eq_left hyu] at hxy; exact absurd (hxy.symm ▸ hx) hb
      · rw [ite_eq_right hxu, ite_eq_right hyu] at hxy; exact hxy
    have ha12 : a₁ ≠ a₂ := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have hrep12 : rep a₁ ≠ rep a₂ := fun h => ha12 (hrep_inj a₁ a₂ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) h)
    constructor
    · intro k hk
      simp only [List.map_cons, pairAdjacentList]
      by_cases hk1 : k = a₁
      · rw [hk1, ite_eq_left rfl, ite_eq_left rfl]; rfl
      · by_cases hk2 : k = a₂
        · rw [hk2, ite_eq_right ha12.symm, ite_eq_left rfl, ite_eq_right hrep12.symm, ite_eq_left rfl]; rfl
        · have hkr : k ∈ rest := by
            simp only [List.mem_cons] at hk
            rcases hk with rfl | rfl | hkr
            · exact absurd rfl hk1
            · exact absurd rfl hk2
            · exact hkr
          have hr1 : rep k ≠ rep a₁ := fun h => hk1 (hrep_inj k a₁ hk List.mem_cons_self h)
          have hr2 : rep k ≠ rep a₂ := fun h => hk2 (hrep_inj k a₂ hk (List.mem_cons_of_mem _ List.mem_cons_self) h)
          rw [ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hk1, ite_eq_right hk2]
          exact ih'.1 k hkr
    · intro k hkn hkb
      have hk1 : k ≠ a₁ := fun h => hkn (h ▸ List.mem_cons_self)
      have hk2 : k ≠ a₂ := fun h => hkn (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hkr : k ∉ rest := fun h => hkn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      have hrep_k1 : k ≠ rep a₁ := fun h => by
        dsimp [rep] at h
        by_cases hu1 : a₁ = u
        · rw [ite_eq_left hu1] at h; exact hkb h
        · rw [ite_eq_right hu1] at h; exact hk1 h
      have hrep_k2 : k ≠ rep a₂ := fun h => by
        dsimp [rep] at h
        by_cases hu2 : a₂ = u
        · rw [ite_eq_left hu2] at h; exact hkb h
        · rw [ite_eq_right hu2] at h; exact hk2 h
      simp only [List.map_cons, pairAdjacentList]
      rw [ite_eq_right hrep_k1, ite_eq_right hrep_k2]
      exact ih'.2 k hkr hkb

private theorem nodup_defectsList_tail {N : Nat} (s : LinkState N) :
    (defectsList s).tail.Nodup := by
  have hpw : (defectsList s).tail.Pairwise (fun a b => a.val < b.val) := by
    have h0 := defectsList_strictly_increasing s
    cases hdl : defectsList s with
    | nil => simp
    | cons _ tl => rw [hdl] at h0; exact (List.pairwise_cons.mp h0).2
  generalize (defectsList s).tail = l at hpw
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.nodup_cons]
    exact ⟨fun h => Nat.lt_irrefl _ (hpw.1 a h), ih hpw.2⟩

theorem tlGenR_closeDefects_le {Ly : Nat} (i : Nat) (hi : i + 1 < 2 * Ly + 1) {v : R} (hv : 𝟎 ≼ v)
    (x : LinkState (2 * Ly + 1) → R) (hx : ∀ t, 𝟎 ≼ x t) (s : LinkState (2 * Ly + 1)) :
    evalLCR (fun t => x (closeDefects t)) (tlGenR i hi v s) ≼
      evalLCR x (tlGenR i hi v (closeDefects s)) := by
  let fi : Fin (2 * Ly + 1) := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin (2 * Ly + 1) := ⟨i + 1, hi⟩
  let y := fun t => x (closeDefects t)
  cases hp1 : s.partner fi with
  | none =>
    cases hp2 : s.partner fi1 with
    | none =>
      rw [tlGenR_none_none i hi v s hp1 hp2]
      simp only [evalLCR]
      exact evalLCR_nonneg (fun p _ => hx p.2) (nonnegLCR_tlGenR i hi hv (closeDefects s))
    | some b =>
      let s' := rewireLeftDefect s fi b hi hp1 hp2
      have hb_none : s.partner b ≠ none := by rw [s.symm _ _ hp2]; intro h; cases h
      have hbi : b ≠ fi := fun h => by have hs := s.symm _ _ hp2; rw [h, hp1] at hs; cases hs
      have hbi1 : b ≠ fi1 := fun h => s.irrefl fi1 (h.symm ▸ hp2)
      have hcs_b : (closeDefects s).partner fi1 = some b := by
        dsimp only [closeDefects]; rw [hp2]
      have hdl' := defectsList_rewireLeftDefect s fi b hi hp1 hp2
      rcases defectsList_head_none_tail_some s with ⟨d₀, tl, hdl, _, hd0_cs, _⟩
      have htail' : (defectsList s').tail = tl.map (fun k => if k = fi then b else k) := by
        rw [hdl', hdl]
        by_cases hfi0 : d₀ = fi
        · subst hfi0; simp
        · simp [ite_eq_right hfi0]
      have hcs_s' : ∀ k, (closeDefects s').partner k =
          if k = fi then some fi1
          else if k = fi1 then some fi
          else if k = b then (pairAdjacentList tl fi).map (fun z => if z = fi then b else z)
          else match (closeDefects s).partner k with
               | some j => some (if j = fi then b else j)
               | none => none := by
        -- Let's evaluate cleanly via `pairAdjacentList_map_replace`!
        intro k
        have hb_ntl : b ∉ tl := fun hb => hb_none ((mem_defectsList s b).mp (by rw [hdl]; exact List.mem_cons_of_mem d₀ hb))
        have hnd_tl : tl.Nodup := by
          have := nodup_defectsList_tail s; rw [hdl] at this; exact this
        have hrep := pairAdjacentList_map_replace tl fi b hb_ntl hnd_tl
        by_cases hk1 : k = fi
        · have hs'k : s'.partner k = some fi1 := by
            dsimp only [s', rewireLeftDefect]; rw [ite_eq_left hk1]
          dsimp only [closeDefects]; rw [hs'k, ite_eq_left hk1]
        · by_cases hk2 : k = fi1
          · have hs'k : s'.partner k = some fi := by
              dsimp only [s', rewireLeftDefect]; rw [ite_eq_right hk1, ite_eq_left hk2]
            dsimp only [closeDefects]; rw [hs'k, ite_eq_right hk1, ite_eq_left hk2]
          · by_cases hk3 : k = b
            · have hs'k : s'.partner k = none := by
                dsimp only [s', rewireLeftDefect]; rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3]
              dsimp only [closeDefects]; rw [hs'k, htail', ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3]
              rw [hk3]
              by_cases hfi_tl : fi ∈ tl
              · have := hrep.1 fi hfi_tl; rw [ite_eq_left rfl] at this; exact this
              · have hfi_not : pairAdjacentList tl fi = none := by
                  cases hp_tl : pairAdjacentList tl fi with
                  | none => rfl
                  | some z => exact absurd (pairAdjacentList_some_mem tl fi z hp_tl).1 hfi_tl
                rw [hfi_not]; simp only [Option.map_none]
                cases hp_b : pairAdjacentList (tl.map (fun z => if z = fi then b else z)) b with
                | none => rfl
                | some z =>
                  have hbm := (pairAdjacentList_some_mem _ b z hp_b).1
                  rcases List.mem_map.mp hbm with ⟨y, hy_tl, hy_eq⟩
                  by_cases hyfi : y = fi
                  · exact absurd (hyfi ▸ hy_tl) hfi_tl
                  · rw [ite_eq_right hyfi] at hy_eq
                    exact absurd (hy_eq ▸ hy_tl) hb_ntl
            · have hs'k : s'.partner k = s.partner k := by
                dsimp only [s', rewireLeftDefect]; rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
              dsimp only [closeDefects]; rw [hs'k, htail', ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
              cases hsk : s.partner k with
              | some j =>
                dsimp only
                have hjfi : j ≠ fi := fun h => by have := s.symm k j hsk; rw [h, hp1] at this; cases this
                rw [ite_eq_right hjfi]
              | none =>
                dsimp only
                rw [hdl]; dsimp only [List.tail]
                have hk_dl := (mem_defectsList s k).mpr hsk
                rw [hdl, List.mem_cons] at hk_dl
                cases hk_dl with
                | inl hkd =>
                  have hkn1 : k ∉ tl := fun h => by
                    have hpw := defectsList_strictly_increasing s; rw [hdl, List.pairwise_cons] at hpw
                    rw [← hkd] at hpw; exact Nat.lt_irrefl _ (hpw.1 k h)
                  have hpa0 : pairAdjacentList tl k = none := by
                    cases hp0 : pairAdjacentList tl k with
                    | none => rfl | some z => exact absurd (pairAdjacentList_some_mem tl k z hp0).1 hkn1
                  rw [hpa0, hrep.2 k hkn1 hk3]
                | inr hk_tl =>
                  have hrepk := hrep.1 k hk_tl
                  rw [ite_eq_right hk1] at hrepk
                  rw [hrepk]
                  cases pairAdjacentList tl k <;> rfl
      rw [tlGenR_none_some i hi v s b hp1 hp2]
      dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]
      cases hcs_fi : (closeDefects s).partner fi with
      | none =>
        rw [tlGenR_none_some i hi v (closeDefects s) b hcs_fi hcs_b]
        dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]
        have heq_st : closeDefects s' = rewireLeftDefect (closeDefects s) fi b hi hcs_fi hcs_b := by
          apply LinkState.ext; funext k
          rw [hcs_s' k]
          dsimp only [rewireLeftDefect]
          by_cases hk1 : k = fi
          · rw [ite_eq_left hk1, ite_eq_left hk1]
          · by_cases hk2 : k = fi1
            · rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_right hk1, ite_eq_left hk2]
            · by_cases hk3 : k = b
              · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3]
                have hfi_n : pairAdjacentList tl fi = none := by
                  dsimp only [closeDefects] at hcs_fi; rw [hp1, hdl] at hcs_fi; exact hcs_fi
                rw [hfi_n]; rfl
              · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
                cases hcp : (closeDefects s).partner k with
                | none => rfl
                | some j =>
                  dsimp only
                  have hjfi : j ≠ fi := fun h => by
                    have hs := (closeDefects s).symm k j hcp; rw [h, hcs_fi] at hs; cases hs
                  rw [ite_eq_right hjfi]
        rw [heq_st]; exact OrdCommRing.le_refl _
      | some c =>
        have hci1 : c ≠ fi1 := fun h => by
          have hs := (closeDefects s).symm fi c hcs_fi; rw [h, hcs_b] at hs
          exact hbi (Option.some.inj hs)
        have hcb : c ≠ b := fun h => by
          have hs := (closeDefects s).symm fi c hcs_fi
          rw [h, (closeDefects s).symm fi1 b hcs_b] at hs
          exact absurd (Option.some.inj hs).symm (fun hh => by
            have := congrArg Fin.val hh; dsimp [fi, fi1] at this; omega)
        rw [tlGenR_some_some_ne i hi v (closeDefects s) c b hcs_fi hcs_b hci1]
        dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]
        have hpa_fi : pairAdjacentList tl fi = some c := by
          dsimp only [closeDefects] at hcs_fi; rw [hp1, hdl] at hcs_fi; exact hcs_fi
        have heq_st : closeDefects s' = rewireTwoArcs (closeDefects s) fi c b hi hcs_fi hcs_b hci1 := by
          apply LinkState.ext; funext k
          rw [hcs_s' k]
          dsimp only [rewireTwoArcs]
          by_cases hk1 : k = fi
          · rw [ite_eq_left hk1, ite_eq_left hk1]
          · by_cases hk2 : k = fi1
            · rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_right hk1, ite_eq_left hk2]
            · by_cases hk3 : k = c
              · have hk3b : k ≠ b := fun h => hcb (hk3.symm.trans h)
                rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3b,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3]
                have hcs_k : (closeDefects s).partner k = some fi := by
                  rw [hk3]; exact (closeDefects s).symm _ _ hcs_fi
                rw [hcs_k]; dsimp only; rw [ite_eq_left rfl]
              · by_cases hk4 : k = b
                · have hcf : c ≠ fi := fun h => (closeDefects s).irrefl fi (h ▸ hcs_fi)
                  rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk4,
                      ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left hk4, hpa_fi]
                  dsimp only [Option.map]; rw [ite_eq_right hcf]
                · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk4,
                      ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right hk4]
                  cases hcp : (closeDefects s).partner k with
                  | none => rfl
                  | some j =>
                    dsimp only
                    have hjfi : j ≠ fi := fun h => by
                      have hs := (closeDefects s).symm k j hcp; rw [h, hcs_fi] at hs
                      exact hk3 (Option.some.inj hs).symm
                    rw [ite_eq_right hjfi]
        rw [heq_st]; exact OrdCommRing.le_refl _
  | some a =>
    cases hp2 : s.partner fi1 with
    | none =>
      let s' := rewireRightDefect s fi a hi hp1 hp2
      have ha_none : s.partner a ≠ none := by rw [s.symm _ _ hp1]; intro h; cases h
      have hai : a ≠ fi := fun h => s.irrefl fi (h.symm ▸ hp1)
      have hai1 : a ≠ fi1 := fun h => by have hs := s.symm _ _ hp1; rw [h, hp2] at hs; cases hs
      have hcs_a : (closeDefects s).partner fi = some a := by
        dsimp only [closeDefects]; rw [hp1]
      have hdl' := defectsList_rewireRightDefect s fi a hi hp1 hp2
      rcases defectsList_head_none_tail_some s with ⟨d₀, tl, hdl, _, _, _⟩
      have htail' : (defectsList s').tail = tl.map (fun k => if k = fi1 then a else k) := by
        rw [hdl', hdl]; rfl
      have hcs_s' : ∀ k, (closeDefects s').partner k =
          if k = fi then some fi1
          else if k = fi1 then some fi
          else if k = a then (pairAdjacentList tl fi1).map (fun z => if z = fi1 then a else z)
          else match (closeDefects s).partner k with
               | some j => some (if j = fi1 then a else j)
               | none => none := by
        intro k
        have ha_ntl : a ∉ tl := fun ha => ha_none ((mem_defectsList s a).mp (by rw [hdl]; exact List.mem_cons_of_mem d₀ ha))
        have hnd_tl : tl.Nodup := by
          have := nodup_defectsList_tail s; rw [hdl] at this; exact this
        have hrep := pairAdjacentList_map_replace tl fi1 a ha_ntl hnd_tl
        by_cases hk1 : k = fi
        · have hs'k : s'.partner k = some fi1 := by dsimp only [s', rewireRightDefect]; rw [ite_eq_left hk1]
          dsimp only [closeDefects]; rw [hs'k, ite_eq_left hk1]
        · by_cases hk2 : k = fi1
          · have hs'k : s'.partner k = some fi := by dsimp only [s', rewireRightDefect]; rw [ite_eq_right hk1, ite_eq_left hk2]
            dsimp only [closeDefects]; rw [hs'k, ite_eq_right hk1, ite_eq_left hk2]
          · by_cases hk3 : k = a
            · have hs'k : s'.partner k = none := by
                dsimp only [s', rewireRightDefect]; rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3]
              dsimp only [closeDefects]; rw [hs'k, htail', ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3]
              rw [hk3]
              by_cases hfi1_tl : fi1 ∈ tl
              · have := hrep.1 fi1 hfi1_tl; rw [ite_eq_left rfl] at this; exact this
              · have hfi1_not : pairAdjacentList tl fi1 = none := by
                  cases hp_tl : pairAdjacentList tl fi1 with
                  | none => rfl | some z => exact absurd (pairAdjacentList_some_mem tl fi1 z hp_tl).1 hfi1_tl
                rw [hfi1_not]; simp only [Option.map_none]
                cases hp_a : pairAdjacentList (tl.map (fun z => if z = fi1 then a else z)) a with
                | none => rfl
                | some z =>
                  have ham := (pairAdjacentList_some_mem _ a z hp_a).1
                  rcases List.mem_map.mp ham with ⟨y, hy_tl, hy_eq⟩
                  by_cases hyfi : y = fi1
                  · exact absurd (hyfi ▸ hy_tl) hfi1_tl
                  · rw [ite_eq_right hyfi] at hy_eq
                    exact absurd (hy_eq ▸ hy_tl) ha_ntl
            · have hs'k : s'.partner k = s.partner k := by
                dsimp only [s', rewireRightDefect]; rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
              dsimp only [closeDefects]; rw [hs'k, htail', ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
              cases hsk : s.partner k with
              | some j =>
                dsimp only
                have hjfi1 : j ≠ fi1 := fun h => by have := s.symm k j hsk; rw [h, hp2] at this; cases this
                rw [ite_eq_right hjfi1]
              | none =>
                dsimp only; rw [hdl]; dsimp only [List.tail]
                have hk_dl := (mem_defectsList s k).mpr hsk
                rw [hdl, List.mem_cons] at hk_dl
                cases hk_dl with
                | inl hkd =>
                  have hkn1 : k ∉ tl := fun h => by
                    have hpw := defectsList_strictly_increasing s; rw [hdl, List.pairwise_cons] at hpw
                    rw [← hkd] at hpw; exact Nat.lt_irrefl _ (hpw.1 k h)
                  have hpa0 : pairAdjacentList tl k = none := by
                    cases hp0 : pairAdjacentList tl k with
                    | none => rfl | some z => exact absurd (pairAdjacentList_some_mem tl k z hp0).1 hkn1
                  rw [hpa0, hrep.2 k hkn1 hk3]
                | inr hk_tl =>
                  have hrepk := hrep.1 k hk_tl
                  rw [ite_eq_right hk2] at hrepk
                  rw [hrepk]
                  cases pairAdjacentList tl k <;> rfl
      rw [tlGenR_some_none i hi v s a hp1 hp2]
      dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]
      cases hcs_fi1 : (closeDefects s).partner fi1 with
      | none =>
        rw [tlGenR_some_none i hi v (closeDefects s) a hcs_a hcs_fi1]
        dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]
        have heq_st : closeDefects s' = rewireRightDefect (closeDefects s) fi a hi hcs_a hcs_fi1 := by
          apply LinkState.ext; funext k
          rw [hcs_s' k]
          dsimp only [rewireRightDefect]
          by_cases hk1 : k = fi
          · rw [ite_eq_left hk1, ite_eq_left hk1]
          · by_cases hk2 : k = fi1
            · rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_right hk1, ite_eq_left hk2]
            · by_cases hk3 : k = a
              · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3]
                have hfi1_n : pairAdjacentList tl fi1 = none := by
                  dsimp only [closeDefects] at hcs_fi1; rw [hp2, hdl] at hcs_fi1; exact hcs_fi1
                rw [hfi1_n]; rfl
              · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3]
                cases hcp : (closeDefects s).partner k with
                | none => rfl
                | some j =>
                  dsimp only
                  have hjfi1 : j ≠ fi1 := fun h => by
                    have hs := (closeDefects s).symm k j hcp; rw [h, hcs_fi1] at hs; cases hs
                  rw [ite_eq_right hjfi1]
        rw [heq_st]; exact OrdCommRing.le_refl _
      | some c =>
        have hai1_cs : a ≠ fi1 := hai1
        rw [tlGenR_some_some_ne i hi v (closeDefects s) a c hcs_a hcs_fi1 hai1_cs]
        dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]
        have hpa_fi1 : pairAdjacentList tl fi1 = some c := by
          dsimp only [closeDefects] at hcs_fi1; rw [hp2, hdl] at hcs_fi1; exact hcs_fi1
        have hac : a ≠ c := fun h => by
          have hs := (closeDefects s).symm fi1 c hcs_fi1
          rw [← h, (closeDefects s).symm fi a hcs_a] at hs
          exact absurd (Option.some.inj hs).symm (fun hh => by
            have := congrArg Fin.val hh; dsimp [fi, fi1] at this; omega)
        have heq_st : closeDefects s' = rewireTwoArcs (closeDefects s) fi a c hi hcs_a hcs_fi1 hai1_cs := by
          apply LinkState.ext; funext k
          rw [hcs_s' k]
          dsimp only [rewireTwoArcs]
          by_cases hk1 : k = fi
          · rw [ite_eq_left hk1, ite_eq_left hk1]
          · by_cases hk2 : k = fi1
            · rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_right hk1, ite_eq_left hk2]
            · by_cases hk3 : k = a
              · have hcf1 : c ≠ fi1 := fun h => (closeDefects s).irrefl fi1 (h ▸ hcs_fi1)
                rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3, hpa_fi1]
                dsimp only [Option.map]; rw [ite_eq_right hcf1]
              · by_cases hk4 : k = c
                · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3,
                      ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left hk4]
                  have hcs_k : (closeDefects s).partner k = some fi1 := by
                    rw [hk4]; exact (closeDefects s).symm _ _ hcs_fi1
                  rw [hcs_k]; dsimp only; rw [ite_eq_left rfl]
                · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3,
                      ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right hk4]
                  cases hcp : (closeDefects s).partner k with
                  | none => rfl
                  | some j =>
                    dsimp only
                    have hjfi1 : j ≠ fi1 := fun h => by
                      have hs := (closeDefects s).symm k j hcp; rw [h, hcs_fi1] at hs; exact hk4 (Option.some.inj hs).symm
                    rw [ite_eq_right hjfi1]
        rw [heq_st]; exact OrdCommRing.le_refl _
    | some b =>
      have hcs1 : (closeDefects s).partner fi = some a := by dsimp only [closeDefects]; rw [hp1]
      have hcs2 : (closeDefects s).partner fi1 = some b := by dsimp only [closeDefects]; rw [hp2]
      by_cases heq : a = fi1
      · rw [tlGenR_some_some_eq i hi v s a b hp1 hp2 heq, tlGenR_some_some_eq i hi v (closeDefects s) a b hcs1 hcs2 heq]
        exact OrdCommRing.le_refl _
      · rw [tlGenR_some_some_ne i hi v s a b hp1 hp2 heq, tlGenR_some_some_ne i hi v (closeDefects s) a b hcs1 hcs2 heq]
        dsimp only [evalLCR]; rw [OrdCommRing.one_mul, OrdCommRing.one_mul, radd_zero, radd_zero]
        have heq_st : closeDefects (rewireTwoArcs s fi a b hi hp1 hp2 heq) =
            rewireTwoArcs (closeDefects s) fi a b hi hcs1 hcs2 heq := by
          apply LinkState.ext; funext k
          have hdl_eq := defectsList_rewireTwoArcs s fi a b hi hp1 hp2 heq
          dsimp only [closeDefects]
          rw [hdl_eq]
          dsimp only [rewireTwoArcs]
          by_cases hk1 : k = fi
          · subst hk1; rw [ite_eq_left rfl, ite_eq_left rfl]
          · by_cases hk2 : k = fi1
            · subst hk2; rw [ite_eq_right hk1, ite_eq_left rfl, ite_eq_right hk1, ite_eq_left rfl]
            · by_cases hk3 : k = a
              · subst hk3; rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left rfl, ite_eq_right hk1, ite_eq_right hk2, ite_eq_left rfl]
              · by_cases hk4 : k = b
                · subst hk4; rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left rfl,
                    ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_left rfl]
                · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right hk4,
                      ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right hk4]
        rw [heq_st]; exact OrdCommRing.le_refl _

theorem tlGenR_closeDefects_lt_of_adj {Ly : Nat} (i : Nat) (hi : i + 1 < 2 * Ly + 1) {v : R} (hv : 𝟎 ≺ v)
    (x : LinkState (2 * Ly + 1) → R) (hx : ∀ t, 𝟎 ≺ x t) (s : LinkState (2 * Ly + 1))
    (hp1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none) (hp2 : s.partner ⟨i + 1, hi⟩ = none) :
    evalLCR (fun t => x (closeDefects t)) (tlGenR i hi v s) ≺
      evalLCR x (tlGenR i hi v (closeDefects s)) := by
  let fi : Fin (2 * Ly + 1) := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin (2 * Ly + 1) := ⟨i + 1, hi⟩
  rw [tlGenR_none_none i hi v s hp1 hp2]
  dsimp only [evalLCR]
  rcases defectsList_head_none_tail_some s with ⟨d₀, _, _, _, _, hrest⟩
  have hne_i : fi ≠ fi1 := fun h => by have := congrArg Fin.val h; dsimp [fi, fi1] at this; omega
  have hpos_eval : ∀ (u : LCR R (2 * Ly + 1)), NonnegLCR u → (∃ p ∈ u, 𝟎 ≺ p.1) → 𝟎 ≺ evalLCR x u := by
    intro u hu ⟨p, hpm, hp0⟩
    have h0 : (𝟎 : R) = evalLCR (fun _ => 𝟎) u := by
      clear hu hpm hp0 p; induction u with
      | nil => rfl | cons hd tl ih => rcases hd with ⟨c, _⟩; simp [evalLCR, rmul_zero, ← ih, OrdCommRing.zero_add]
    rw [h0]
    exact evalLCR_lt_of_exists_pos hu (fun q _ => rle_of_lt (hx q.2)) ⟨p, hpm, hp0, hx p.2⟩
  cases hcs1 : (closeDefects s).partner fi with
  | none =>
    have hne1 : fi1 ≠ fi := hne_i.symm
    have hfi_d0 : fi = d₀ := Classical.byContradiction fun hne => hrest fi hne hcs1
    have hfi1_some : (closeDefects s).partner fi1 ≠ none := hrest fi1 (hfi_d0 ▸ hne1)
    cases hcs2 : (closeDefects s).partner fi1 with
    | none => exact absurd hcs2 hfi1_some
    | some b =>
      rw [tlGenR_none_some i hi v (closeDefects s) b hcs1 hcs2]
      dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]; exact hx _
  | some a =>
    cases hcs2 : (closeDefects s).partner fi1 with
    | none =>
      rw [tlGenR_some_none i hi v (closeDefects s) a hcs1 hcs2]
      dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]; exact hx _
    | some b =>
      by_cases heq : a = fi1
      · rw [tlGenR_some_some_eq i hi v (closeDefects s) a b hcs1 hcs2 heq]
        dsimp only [evalLCR]; rw [radd_zero]; exact OrdCommRing.mul_pos v (x (closeDefects s)) hv (hx _)
      · rw [tlGenR_some_some_ne i hi v (closeDefects s) a b hcs1 hcs2 heq]
        dsimp only [evalLCR]; rw [OrdCommRing.one_mul, radd_zero]; exact hx _

theorem onePlusTLR_closeDefects_le {Ly : Nat} (i : Nat) (hi : i + 1 < 2 * Ly + 1) {v : R} (hv : 𝟎 ≼ v)
    (x : LinkState (2 * Ly + 1) → R) (hx : ∀ t, 𝟎 ≼ x t) (s : LinkState (2 * Ly + 1)) :
    evalLCR (fun t => x (closeDefects t)) (onePlusTLR i hi v s) ≼
      evalLCR x (onePlusTLR i hi v (closeDefects s)) := by
  unfold onePlusTLR evalLCR
  rw [OrdCommRing.one_mul]
  exact OrdCommRing.add_le_add_left _ _ _ (tlGenR_closeDefects_le i hi hv x hx s)

private theorem evalLCR_tlEvenProdAuxR_bind {Ly : Nat} (v : R) :
    ∀ m (hm : m ≤ Ly) (f : LinkState (2 * Ly + 1) → R) (w : LCR R (2 * Ly + 1)),
      evalLCR f (tlEvenProdAuxR Ly v m hm w) =
        evalLCR (fun t => evalLCR f (tlEvenProdAuxR Ly v m hm [(𝟏, t)])) w := by
  intro m; induction m with
  | zero =>
    intro _ f w
    simp only [tlEvenProdAuxR]
    apply evalLCR_congr
    intro p _; simp [evalLCR, OrdCommRing.one_mul, radd_zero]
  | succ m ih =>
    intro hm f w
    simp only [tlEvenProdAuxR]
    rw [evalLCR_bindLCR, ih (Nat.le_of_succ_le hm)]
    apply evalLCR_congr
    intro p _; rw [evalLCR_bindLCR]

private theorem evalLCR_tlOddProdAuxR_bind {Ly : Nat} (v : R) :
    ∀ m (hm : m ≤ Ly) (f : LinkState (2 * Ly + 1) → R) (w : LCR R (2 * Ly + 1)),
      evalLCR f (tlOddProdAuxR Ly v m hm w) =
        evalLCR (fun t => evalLCR f (tlOddProdAuxR Ly v m hm [(𝟏, t)])) w := by
  intro m; induction m with
  | zero =>
    intro _ f w
    simp only [tlOddProdAuxR]
    apply evalLCR_congr
    intro p _; simp [evalLCR, OrdCommRing.one_mul, radd_zero]
  | succ m ih =>
    intro hm f w
    simp only [tlOddProdAuxR]
    rw [evalLCR_bindLCR, ih (Nat.le_of_succ_le hm)]
    apply evalLCR_congr
    intro p _; rw [evalLCR_bindLCR]

private theorem nonnegLCR_tlEvenProdAuxR {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (hm : m ≤ Ly) {w : LCR R (2 * Ly + 1)} (hw : NonnegLCR w) :
    NonnegLCR (tlEvenProdAuxR Ly v m hm w) := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    simp only [tlEvenProdAuxR]
    exact nonnegLCR_bindLCR (nonnegLCR_onePlusTLR _ _ hv) (ih (Nat.le_of_succ_le hm))

private theorem nonnegLCR_tlOddProdAuxR {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (hm : m ≤ Ly) {w : LCR R (2 * Ly + 1)} (hw : NonnegLCR w) :
    NonnegLCR (tlOddProdAuxR Ly v m hm w) := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    simp only [tlOddProdAuxR]
    exact nonnegLCR_bindLCR (nonnegLCR_onePlusTLR _ _ hv) (ih (Nat.le_of_succ_le hm))

private theorem coeffLCR_tlEvenProdAuxR_mono {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (hm : m ≤ Ly) (w : LCR R (2 * Ly + 1)) (hw : NonnegLCR w) (t : LinkState (2 * Ly + 1)) :
    coeffLCR w t ≼ coeffLCR (tlEvenProdAuxR Ly v m hm w) t := by
  have hf : ∀ s : LinkState (2 * Ly + 1), 𝟎 ≼ (if s = t then (𝟏 : R) else 𝟎) := fun s => by
    by_cases h : s = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
  induction m with
  | zero => exact OrdCommRing.le_refl _
  | succ m ih =>
    simp only [tlEvenProdAuxR]
    unfold coeffLCR at ih ⊢
    rw [evalLCR_bindLCR]
    have hnn := nonnegLCR_tlEvenProdAuxR hv m (Nat.le_of_succ_le hm) hw
    exact OrdCommRing.le_trans _ _ _ (ih (Nat.le_of_succ_le hm))
      (evalLCR_le_of_le hnn (fun p _ => evalLCR_onePlusTLR_self_le _ _ hv (fun s => if s = t then 𝟏 else 𝟎) hf p.2))

private theorem coeffLCR_tlOddProdAuxR_mono {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (hm : m ≤ Ly) (w : LCR R (2 * Ly + 1)) (hw : NonnegLCR w) (t : LinkState (2 * Ly + 1)) :
    coeffLCR w t ≼ coeffLCR (tlOddProdAuxR Ly v m hm w) t := by
  have hf : ∀ s : LinkState (2 * Ly + 1), 𝟎 ≼ (if s = t then (𝟏 : R) else 𝟎) := fun s => by
    by_cases h : s = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
  induction m with
  | zero => exact OrdCommRing.le_refl _
  | succ m ih =>
    simp only [tlOddProdAuxR]
    unfold coeffLCR at ih ⊢
    rw [evalLCR_bindLCR]
    have hnn := nonnegLCR_tlOddProdAuxR hv m (Nat.le_of_succ_le hm) hw
    exact OrdCommRing.le_trans _ _ _ (ih (Nat.le_of_succ_le hm))
      (evalLCR_le_of_le hnn (fun p _ => evalLCR_onePlusTLR_self_le _ _ hv (fun s => if s = t then 𝟏 else 𝟎) hf p.2))

private theorem coeffLCR_tlEvenProdAuxR_self_pos {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (hm : m ≤ Ly) (s : LinkState (2 * Ly + 1)) :
    𝟎 ≺ coeffLCR (tlEvenProdAuxR Ly v m hm [(𝟏, s)]) s := by
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one
  have hbase : 𝟎 ≺ coeffLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) s := by
    simp [coeffLCR, evalLCR, OrdCommRing.one_mul, radd_zero, OrdCommRing.zero_lt_one]
  exact rlt_of_lt_of_le hbase (coeffLCR_tlEvenProdAuxR_mono hv m hm [(𝟏, s)] h1s s)

private theorem coeffLCR_tlOddProdAuxR_self_pos {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (hm : m ≤ Ly) (s : LinkState (2 * Ly + 1)) :
    𝟎 ≺ coeffLCR (tlOddProdAuxR Ly v m hm [(𝟏, s)]) s := by
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one
  have hbase : 𝟎 ≺ coeffLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) s := by
    simp [coeffLCR, evalLCR, OrdCommRing.one_mul, radd_zero, OrdCommRing.zero_lt_one]
  exact rlt_of_lt_of_le hbase (coeffLCR_tlOddProdAuxR_mono hv m hm [(𝟏, s)] h1s s)

private theorem tlEvenProdAuxR_closeDefects_le {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) :
    ∀ m (hm : m ≤ Ly) (x : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≼ x t) →
      ∀ w : LCR R (2 * Ly + 1), NonnegLCR w →
        evalLCR (fun t => x (closeDefects t)) (tlEvenProdAuxR Ly v m hm w) ≼
          evalLCR (fun t => evalLCR x (tlEvenProdAuxR Ly v m hm [(𝟏, closeDefects t)])) w := by
  intro m; induction m with
  | zero =>
    intro _ x _ w _
    simp only [tlEvenProdAuxR, evalLCR, OrdCommRing.one_mul, radd_zero]
    exact OrdCommRing.le_refl _
  | succ m ih =>
    intro hm x hx w hw
    simp only [tlEvenProdAuxR]
    rw [evalLCR_bindLCR]
    have hnn := nonnegLCR_tlEvenProdAuxR hv m (Nat.le_of_succ_le hm) hw
    let g := fun t => evalLCR x (onePlusTLR (2 * m + 1) (by omega) v t)
    have hg : ∀ t, 𝟎 ≼ g t := fun t =>
      evalLCR_nonneg (fun p _ => hx p.2) (nonnegLCR_onePlusTLR _ _ hv t)
    have h1 : evalLCR (fun t => evalLCR (fun u => x (closeDefects u)) (onePlusTLR (2 * m + 1) (by omega) v t))
          (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w) ≼
        evalLCR (fun t => g (closeDefects t)) (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w) := by
      apply evalLCR_le_of_le hnn
      intro p _
      exact onePlusTLR_closeDefects_le (2 * m + 1) (by omega) hv x hx p.2
    have h2 := ih (Nat.le_of_succ_le hm) g hg w hw
    have heq_rhs : (fun t => evalLCR g (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)])) =
        (fun t => evalLCR x (bindLCR (onePlusTLR (2 * m + 1) (by omega) v)
          (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)]))) := by
      funext t; rw [evalLCR_bindLCR]
    rw [← heq_rhs]
    exact OrdCommRing.le_trans _ _ _ h1 h2

private theorem tlOddProdAuxR_closeDefects_le {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) :
    ∀ m (hm : m ≤ Ly) (x : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≼ x t) →
      ∀ w : LCR R (2 * Ly + 1), NonnegLCR w →
        evalLCR (fun t => x (closeDefects t)) (tlOddProdAuxR Ly v m hm w) ≼
          evalLCR (fun t => evalLCR x (tlOddProdAuxR Ly v m hm [(𝟏, closeDefects t)])) w := by
  intro m; induction m with
  | zero =>
    intro _ x _ w _
    simp only [tlOddProdAuxR, evalLCR, OrdCommRing.one_mul, radd_zero]
    exact OrdCommRing.le_refl _
  | succ m ih =>
    intro hm x hx w hw
    simp only [tlOddProdAuxR]
    rw [evalLCR_bindLCR]
    have hnn := nonnegLCR_tlOddProdAuxR hv m (Nat.le_of_succ_le hm) hw
    let g := fun t => evalLCR x (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v t)
    have hg : ∀ t, 𝟎 ≼ g t := fun t =>
      evalLCR_nonneg (fun p _ => hx p.2) (nonnegLCR_onePlusTLR _ _ hv t)
    have h1 : evalLCR (fun t => evalLCR (fun u => x (closeDefects u)) (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v t))
          (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) w) ≼
        evalLCR (fun t => g (closeDefects t)) (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) w) := by
      apply evalLCR_le_of_le hnn
      intro p _
      exact onePlusTLR_closeDefects_le (2 * (Ly - 1 - m)) (by omega) hv x hx p.2
    have h2 := ih (Nat.le_of_succ_le hm) g hg w hw
    have heq_rhs : (fun t => evalLCR g (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)])) =
        (fun t => evalLCR x (bindLCR (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v)
          (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)]))) := by
      funext t; rw [evalLCR_bindLCR]
    rw [← heq_rhs]
    exact OrdCommRing.le_trans _ _ _ h1 h2

theorem evalLCR_transferMatR_bind {Ly : Nat} (v : R) (f : LinkState (2 * Ly + 1) → R)
    (w : LCR R (2 * Ly + 1)) :
    evalLCR f (transferMatR Ly v w) =
      evalLCR (fun t => evalLCR f (transferMatR Ly v [(𝟏, t)])) w := by
  unfold transferMatR tlEvenProdR tlOddProdR
  rw [evalLCR_tlEvenProdAuxR_bind, evalLCR_tlOddProdAuxR_bind]
  apply evalLCR_congr
  intro p _; rw [evalLCR_tlEvenProdAuxR_bind]

theorem evalLCR_transferMatR_pow_bind {Ly : Nat} (v : R) :
    ∀ m (f : LinkState (2 * Ly + 1) → R) (w : LCR R (2 * Ly + 1)),
      evalLCR f (iter (transferMatR Ly v) m w) =
        evalLCR (fun t => evalLCR f (iter (transferMatR Ly v) m [(𝟏, t)])) w := by
  intro m; induction m with
  | zero =>
    intro f w; simp only [iter]
    apply evalLCR_congr; intro p _; simp [evalLCR, OrdCommRing.one_mul, radd_zero]
  | succ m ih =>
    intro f w
    rw [iter_succ_right, evalLCR_transferMatR_bind, ih]
    apply evalLCR_congr; intro p _
    rw [iter_succ_right, evalLCR_transferMatR_bind]

theorem transferMatR_closeDefects_le {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (x : LinkState (2 * Ly + 1) → R) (hx : ∀ t, 𝟎 ≼ x t) (s : LinkState (2 * Ly + 1)) :
    evalLCR (fun t => x (closeDefects t)) (transferMatR Ly v [(𝟏, s)]) ≼
      evalLCR x (transferMatR Ly v [(𝟏, closeDefects s)]) := by
  unfold transferMatR tlEvenProdR tlOddProdR
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one
  have hnn_odd := nonnegLCR_tlOddProdR hv h1s
  have hL := tlEvenProdAuxR_closeDefects_le hv Ly (Nat.le_refl Ly) x hx (tlOddProdAuxR Ly v Ly (Nat.le_refl Ly) [(𝟏, s)]) hnn_odd
  let g := fun t => evalLCR x (tlEvenProdAuxR Ly v Ly (Nat.le_refl Ly) [(𝟏, t)])
  have hg : ∀ t, 𝟎 ≼ g t := fun t => evalLCR_nonneg (fun p _ => hx p.2) (nonnegLCR_tlEvenProdR hv (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one))
  have hR := tlOddProdAuxR_closeDefects_le hv Ly (Nat.le_refl Ly) g hg [(𝟏, s)] h1s
  simp only [evalLCR, OrdCommRing.one_mul, radd_zero] at hR
  rw [← evalLCR_tlEvenProdAuxR_bind] at hR
  exact OrdCommRing.le_trans _ _ _ hL hR

theorem transferMatR_pow_closeDefects_le {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) :
    ∀ m (x : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≼ x t) → ∀ s,
      evalLCR (fun t => x (closeDefects t)) (iter (transferMatR Ly v) m [(𝟏, s)]) ≼
        evalLCR x (iter (transferMatR Ly v) m [(𝟏, closeDefects s)]) := by
  intro m; induction m with
  | zero =>
    intro x _ s; simp [iter, evalLCR, OrdCommRing.one_mul, radd_zero, OrdCommRing.le_refl]
  | succ m ih =>
    intro x hx s
    rw [iter_succ_right, evalLCR_transferMatR_bind, iter_succ_right, evalLCR_transferMatR_bind]
    let g := fun t => evalLCR x (transferMatR Ly v [(𝟏, t)])
    have hg : ∀ t, 𝟎 ≼ g t := fun t =>
      evalLCR_nonneg (fun p _ => hx p.2) (nonnegLCR_transferMatR hv (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one))
    have hnn : NonnegLCR (iter (transferMatR Ly v) m [(𝟏, s)]) := nonnegLCR_transferMatR_pow hv m (fun p hp => by
      cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)
    have h1 : evalLCR (fun t => evalLCR (fun u => x (closeDefects u)) (transferMatR Ly v [(𝟏, t)]))
          (iter (transferMatR Ly v) m [(𝟏, s)]) ≼
        evalLCR (fun t => g (closeDefects t)) (iter (transferMatR Ly v) m [(𝟏, s)]) := by
      apply evalLCR_le_of_le hnn
      intro p _
      exact transferMatR_closeDefects_le hv x hx p.2
    have h2 := ih g hg s
    exact OrdCommRing.le_trans _ _ _ h1 h2

private theorem coeffLCR_exists_pos_mem {N : Nat} {u : LCR R N} (hu : NonnegLCR u)
    {t : LinkState N} (ht : 𝟎 ≺ coeffLCR u t) : ∃ c, (c, t) ∈ u ∧ 𝟎 ≺ c := by
  induction u with
  | nil => simp [coeffLCR, evalLCR] at ht; exact absurd ht (rlt_irrefl 𝟎)
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    have hc : 𝟎 ≼ c := hu (c, s) List.mem_cons_self
    have htl : NonnegLCR tl := fun p hp => hu p (List.mem_cons_of_mem (c, s) hp)
    by_cases hst : s = t
    · subst hst
      by_cases hc0 : c = 𝟎
      · subst hc0
        simp only [coeffLCR, evalLCR, ite_true, rzero_mul, OrdCommRing.zero_add] at ht
        rcases ih htl ht with ⟨d, hmem, hd0⟩
        exact ⟨d, List.mem_cons_of_mem _ hmem, hd0⟩
      · have hcpos : 𝟎 ≺ c := by
          rw [OrdCommRing.lt_iff_le_not_le]
          exact ⟨hc, fun h => hc0 (OrdCommRing.le_antisymm c 𝟎 h hc)⟩
        exact ⟨c, List.mem_cons_self, hcpos⟩
    · simp only [coeffLCR, evalLCR, ite_eq_right hst, rmul_zero, OrdCommRing.zero_add] at ht
      rcases ih htl ht with ⟨d, hmem, hd0⟩
      exact ⟨d, List.mem_cons_of_mem _ hmem, hd0⟩

private theorem onePlusTLR_closeDefects_lt_of_adj {Ly : Nat} (i : Nat) (hi : i + 1 < 2 * Ly + 1)
    {v : R} (hv : 𝟎 ≺ v) (x : LinkState (2 * Ly + 1) → R) (hx : ∀ t, 𝟎 ≺ x t)
    (s : LinkState (2 * Ly + 1))
    (hp1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none)
    (hp2 : s.partner ⟨i + 1, hi⟩ = none) :
    evalLCR (fun t => x (closeDefects t)) (onePlusTLR i hi v s) ≺
      evalLCR x (onePlusTLR i hi v (closeDefects s)) := by
  unfold onePlusTLR evalLCR
  rw [OrdCommRing.one_mul]
  exact radd_lt_add_left _ (tlGenR_closeDefects_lt_of_adj i hi hv x hx s hp1 hp2)

theorem transferMatR_closeDefects_lt_of_adj {Ly : Nat} {v : R} (hv : 𝟎 ≺ v)
    (x : LinkState (2 * Ly + 1) → R) (hx : ∀ t, 𝟎 ≺ x t) (s : LinkState (2 * Ly + 1))
    (i : Nat) (hi : i + 1 < 2 * Ly + 1)
    (hp1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none)
    (hp2 : s.partner ⟨i + 1, hi⟩ = none) :
    evalLCR (fun t => x (closeDefects t)) (transferMatR Ly v [(𝟏, s)]) ≺
      evalLCR x (transferMatR Ly v [(𝟏, closeDefects s)]) := by
  have hv_le : 𝟎 ≼ v := rle_of_lt hv
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h
  by_cases hev_i : i % 2 = 0
  · let k := i / 2
    have hik : i = 2 * k := by omega
    have hk_lt : k < Ly := by omega
    have hodd_lt : ∀ m (hm : m ≤ Ly), Ly - m ≤ k →
        ∀ (g : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≺ g t) →
          evalLCR (fun t => g (closeDefects t)) (tlOddProdAuxR Ly v m hm [(𝟏, s)]) ≺
            evalLCR g (tlOddProdAuxR Ly v m hm [(𝟏, closeDefects s)]) := by
      intro m; induction m with
      | zero => intro _ hle; omega
      | succ m ih =>
        intro hm hle g hg
        simp only [tlOddProdAuxR]
        rw [evalLCR_bindLCR, evalLCR_bindLCR]
        let g' := fun t => evalLCR g (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v t)
        have hg' : ∀ t, 𝟎 ≺ g' t := fun t =>
          rlt_of_lt_of_le (hg t) (evalLCR_onePlusTLR_self_le _ _ hv_le g (fun r => rle_of_lt (hg r)) t)
        have hnn_m := nonnegLCR_tlOddProdAuxR hv_le m (Nat.le_of_succ_le hm) h1s
        by_cases heq_m : Ly - 1 - m = k
        · have hc_pos := coeffLCR_tlOddProdAuxR_self_pos hv_le m (Nat.le_of_succ_le hm) s
          rcases coeffLCR_exists_pos_mem hnn_m hc_pos with ⟨c, hcmem, hc0⟩
          have hstep_lt : evalLCR (fun u => g (closeDefects u)) (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v s) ≺
              evalLCR g (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v (closeDefects s)) := by
            have hj : 2 * (Ly - 1 - m) = i := by omega
            have hcongr : ∀ {a b : Nat} (ha : a + 1 < 2 * Ly + 1) (hb : b + 1 < 2 * Ly + 1), a = b →
                ∀ t, onePlusTLR (R := R) a ha v t = onePlusTLR b hb v t := fun ha hb hab t => by subst hab; rfl
            rw [hcongr _ hi hj s, hcongr _ hi hj (closeDefects s)]
            exact onePlusTLR_closeDefects_lt_of_adj i hi hv g hg s hp1 hp2
          have hlt1 : evalLCR (fun t => evalLCR (fun u => g (closeDefects u)) (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v t))
                (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, s)]) ≺
              evalLCR (fun t => g' (closeDefects t)) (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, s)]) := by
            apply evalLCR_lt_of_exists_pos hnn_m
            · intro p _
              exact onePlusTLR_closeDefects_le _ _ hv_le g (fun r => rle_of_lt (hg r)) p.2
            · exact ⟨(c, s), hcmem, hc0, hstep_lt⟩
          have h2' := tlOddProdAuxR_closeDefects_le hv_le m (Nat.le_of_succ_le hm) g' (fun r => rle_of_lt (hg' r)) [(𝟏, s)] h1s
          simp only [evalLCR, OrdCommRing.one_mul, radd_zero] at h2'
          exact rlt_of_lt_of_le hlt1 h2'
        · have hlt_m : Ly - m ≤ k := by omega
          have h1 : evalLCR (fun t => evalLCR (fun u => g (closeDefects u)) (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v t))
                (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, s)]) ≼
              evalLCR (fun t => g' (closeDefects t)) (tlOddProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, s)]) := by
            apply evalLCR_le_of_le hnn_m
            intro p _
            exact onePlusTLR_closeDefects_le _ _ hv_le g (fun r => rle_of_lt (hg r)) p.2
          have h2 := ih (Nat.le_of_succ_le hm) hlt_m g' hg'
          exact rlt_of_le_of_lt h1 h2
    unfold transferMatR tlEvenProdR tlOddProdR
    have hnn_odd := nonnegLCR_tlOddProdR hv_le h1s
    have hL := tlEvenProdAuxR_closeDefects_le hv_le Ly (Nat.le_refl Ly) x (fun t => rle_of_lt (hx t))
      (tlOddProdAuxR Ly v Ly (Nat.le_refl Ly) [(𝟏, s)]) hnn_odd
    let g := fun t => evalLCR x (tlEvenProdAuxR Ly v Ly (Nat.le_refl Ly) [(𝟏, t)])
    have hg : ∀ t, 𝟎 ≺ g t := fun t => by
      have hc := coeffLCR_tlEvenProdAuxR_self_pos hv_le Ly (Nat.le_refl Ly) t
      have h1t : NonnegLCR ([(𝟏, t)] : LCR R (2 * Ly + 1)) := fun p hp => by
        cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h
      have hnn := nonnegLCR_tlEvenProdR hv_le h1t
      rcases coeffLCR_exists_pos_mem hnn hc with ⟨c, hmem, hc0⟩
      have h0 : ∀ z : LCR R (2 * Ly + 1), evalLCR (fun _ => (𝟎 : R)) z = 𝟎 := by
        intro z; induction z with | nil => rfl | cons hd rest ih => rcases hd with ⟨a, _⟩; simp [evalLCR, rmul_zero, OrdCommRing.zero_add, ih]
      dsimp [g]
      calc (𝟎 : R) = evalLCR (fun _ => 𝟎) (tlEvenProdAuxR Ly v Ly (Nat.le_refl Ly) [(𝟏, t)]) := (h0 _).symm
        _ ≺ evalLCR x (tlEvenProdAuxR Ly v Ly (Nat.le_refl Ly) [(𝟏, t)]) :=
            evalLCR_lt_of_exists_pos hnn (fun p _ => rle_of_lt (hx p.2)) ⟨(c, t), hmem, hc0, hx t⟩
    have hR := hodd_lt Ly (Nat.le_refl Ly) (by omega) g hg
    exact rlt_of_le_of_lt hL (by rw [evalLCR_tlEvenProdAuxR_bind]; exact hR)
  · let k := (i - 1) / 2
    have hik : i = 2 * k + 1 := by omega
    have hk_lt : k < Ly := by omega
    let w0 := tlOddProdR Ly v [(𝟏, s)]
    have hnn_w0 : NonnegLCR w0 := nonnegLCR_tlOddProdR hv_le h1s
    have hc_w0 : 𝟎 ≺ coeffLCR w0 s := coeffLCR_tlOddProdAuxR_self_pos hv_le Ly (Nat.le_refl Ly) s
    have hev_lt : ∀ m (hm : m ≤ Ly), k < m →
        ∀ (g : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≺ g t) →
          evalLCR (fun t => g (closeDefects t)) (tlEvenProdAuxR Ly v m hm w0) ≺
            evalLCR (fun t => evalLCR g (tlEvenProdAuxR Ly v m hm [(𝟏, closeDefects t)])) w0 := by
      intro m; induction m with
      | zero => intro _ hlt; omega
      | succ m ih =>
        intro hm hkm g hg
        simp only [tlEvenProdAuxR]
        rw [evalLCR_bindLCR]
        let g' := fun t => evalLCR g (onePlusTLR (2 * m + 1) (by omega) v t)
        have hg' : ∀ t, 𝟎 ≺ g' t := fun t =>
          rlt_of_lt_of_le (hg t) (evalLCR_onePlusTLR_self_le _ _ hv_le g (fun r => rle_of_lt (hg r)) t)
        have hnn_m := nonnegLCR_tlEvenProdAuxR hv_le m (Nat.le_of_succ_le hm) hnn_w0
        by_cases heq_m : m = k
        · have hstep_lt : evalLCR (fun u => g (closeDefects u)) (onePlusTLR (2 * m + 1) (by omega) v s) ≺
              evalLCR g (onePlusTLR (2 * m + 1) (by omega) v (closeDefects s)) := by
            have hj : 2 * m + 1 = i := by omega
            have hcongr : ∀ {a b : Nat} (ha : a + 1 < 2 * Ly + 1) (hb : b + 1 < 2 * Ly + 1), a = b →
                ∀ t, onePlusTLR (R := R) a ha v t = onePlusTLR b hb v t := fun ha hb hab t => by subst hab; rfl
            rw [hcongr _ hi hj s, hcongr _ hi hj (closeDefects s)]
            exact onePlusTLR_closeDefects_lt_of_adj i hi hv g hg s hp1 hp2
          have hc_pos : 𝟎 ≺ coeffLCR (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w0) s :=
            rlt_of_lt_of_le hc_w0 (coeffLCR_tlEvenProdAuxR_mono hv_le m (Nat.le_of_succ_le hm) w0 hnn_w0 s)
          rcases coeffLCR_exists_pos_mem hnn_m hc_pos with ⟨c, hcmem, hc0⟩
          have hlt1 : evalLCR (fun t => evalLCR (fun u => g (closeDefects u)) (onePlusTLR (2 * m + 1) (by omega) v t))
                (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w0) ≺
              evalLCR (fun t => g' (closeDefects t)) (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w0) := by
            apply evalLCR_lt_of_exists_pos hnn_m
            · intro p _
              exact onePlusTLR_closeDefects_le _ _ hv_le g (fun r => rle_of_lt (hg r)) p.2
            · exact ⟨(c, s), hcmem, hc0, hstep_lt⟩
          have h2 := tlEvenProdAuxR_closeDefects_le hv_le m (Nat.le_of_succ_le hm) g' (fun r => rle_of_lt (hg' r)) w0 hnn_w0
          have heq_rhs : (fun t => evalLCR g' (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)])) =
              (fun t => evalLCR g (bindLCR (onePlusTLR (2 * m + 1) (by omega) v)
                (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)]))) := by
            funext t; rw [evalLCR_bindLCR]
          rw [← heq_rhs]
          exact rlt_of_lt_of_le hlt1 h2
        · have hkm' : k < m := by omega
          have h1 : evalLCR (fun t => evalLCR (fun u => g (closeDefects u)) (onePlusTLR (2 * m + 1) (by omega) v t))
                (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w0) ≼
              evalLCR (fun t => g' (closeDefects t)) (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) w0) := by
            apply evalLCR_le_of_le hnn_m
            intro p _
            exact onePlusTLR_closeDefects_le _ _ hv_le g (fun r => rle_of_lt (hg r)) p.2
          have h2 := ih (Nat.le_of_succ_le hm) hkm' g' hg'
          have heq_rhs : (fun t => evalLCR g' (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)])) =
              (fun t => evalLCR g (bindLCR (onePlusTLR (2 * m + 1) (by omega) v)
                (tlEvenProdAuxR Ly v m (Nat.le_of_succ_le hm) [(𝟏, closeDefects t)]))) := by
            funext t; rw [evalLCR_bindLCR]
          rw [← heq_rhs]
          exact rlt_of_le_of_lt h1 h2
    unfold transferMatR tlEvenProdR
    have hL := hev_lt Ly (Nat.le_refl Ly) hk_lt x hx
    let g := fun t => evalLCR x (tlEvenProdAuxR Ly v Ly (Nat.le_refl Ly) [(𝟏, t)])
    have hg : ∀ t, 𝟎 ≼ g t := fun t => evalLCR_nonneg (fun p _ => rle_of_lt (hx p.2))
      (nonnegLCR_tlEvenProdR hv_le (fun p hp => by
        cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h))
    have hR := tlOddProdAuxR_closeDefects_le hv_le Ly (Nat.le_refl Ly) g hg [(𝟏, s)] h1s
    simp only [evalLCR, OrdCommRing.one_mul, radd_zero] at hR
    rw [← evalLCR_tlEvenProdAuxR_bind] at hR
    exact rlt_of_lt_of_le hL hR

private theorem coeffLCR_onePlusTLR_ge {Ly : Nat} (i : Nat) (hi : i + 1 < 2 * Ly + 1)
    {v : R} (hv : 𝟎 ≼ v) (s t : LinkState (2 * Ly + 1)) (hmem : (𝟏, t) ∈ tlGenR (R := R) i hi v s) :
    𝟎 ≺ coeffLCR (onePlusTLR i hi v s) t :=
  coeffLCR_pos_of_mem (nonnegLCR_onePlusTLR i hi hv s) (List.mem_cons_of_mem _ hmem) OrdCommRing.zero_lt_one

private theorem evalLCR_lt_of_pos_mem_of_le {N : Nat} {u : LCR R N} (hu : NonnegLCR u)
    {c : R} {s : LinkState N} (hmem : (c, s) ∈ u) (hc : 𝟎 ≺ c)
    {f g : LinkState N → R} (hle : ∀ t, f t ≼ g t) (hlt : f s ≺ g s) :
    evalLCR f u ≺ evalLCR g u :=
  evalLCR_lt_of_exists_pos hu (fun p _ => hle p.2) ⟨(c, s), hmem, hc, hlt⟩

private theorem coeffLCR_bindLCR_pos_of_pos_of_pos {N : Nat} {op : LinkState N → LCR R N}
    (hop : ∀ u, NonnegLCR (op u)) {w : LCR R N} (hw : NonnegLCR w)
    {u t : LinkState N} (hu : 𝟎 ≺ coeffLCR w u) (ht : 𝟎 ≺ coeffLCR (op u) t) :
    𝟎 ≺ coeffLCR (bindLCR op w) t := by
  have hf : ∀ r : LinkState N, 𝟎 ≼ (if r = t then (𝟏 : R) else 𝟎) := fun r => by
    by_cases h : r = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
  rcases coeffLCR_exists_pos_mem hw hu with ⟨c, hcmem, hc0⟩
  unfold coeffLCR
  rw [evalLCR_bindLCR]
  have h0 : ∀ z : LCR R N, evalLCR (fun _ => (𝟎 : R)) z = 𝟎 := by
    intro z; induction z with
    | nil => rfl | cons hd tl ih => rcases hd with ⟨a, _⟩; simp [evalLCR, rmul_zero, OrdCommRing.zero_add, ih]
  calc (𝟎 : R) = evalLCR (fun _ => 𝟎) w := (h0 w).symm
    _ ≺ evalLCR (fun s => evalLCR (fun r => if r = t then 𝟏 else 𝟎) (op s)) w :=
        evalLCR_lt_of_exists_pos hw (fun p _ => evalLCR_nonneg (fun q _ => hf q.2) (hop p.2))
          ⟨(c, u), hcmem, hc0, ht⟩

private theorem coeffLCR_tlOddProdAuxR_step_pos {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (i : Nat) (hi : i + 1 < 2 * Ly + 1) (hev : i % 2 = 0)
    (s t : LinkState (2 * Ly + 1)) (hmem : (𝟏, t) ∈ tlGenR (R := R) i hi v s) :
    ∀ m (hm : m ≤ Ly), Ly - m ≤ i / 2 →
      𝟎 ≺ coeffLCR (tlOddProdAuxR Ly v m hm [(𝟏, s)]) t := by
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one
  intro m; induction m with
  | zero => intro _ hle; omega
  | succ m ih =>
    intro hm hle
    simp only [tlOddProdAuxR]
    have hnn_m := nonnegLCR_tlOddProdAuxR hv m (Nat.le_of_succ_le hm) h1s
    have hf_t : ∀ r : LinkState (2 * Ly + 1), 𝟎 ≼ (if r = t then (𝟏 : R) else 𝟎) := fun r => by
      by_cases h : r = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
    by_cases heqm : Ly - 1 - m = i / 2
    · have hj : 2 * (Ly - 1 - m) = i := by omega
      have hcongr : ∀ {a b : Nat} (ha : a + 1 < 2 * Ly + 1) (hb : b + 1 < 2 * Ly + 1), a = b →
          onePlusTLR (R := R) a ha v s = onePlusTLR b hb v s := fun ha hb hab => by subst hab; rfl
      have hstep : 𝟎 ≺ coeffLCR (onePlusTLR (2 * (Ly - 1 - m)) (by omega) v s) t := by
        rw [hcongr _ hi hj]; exact coeffLCR_onePlusTLR_ge i hi hv s t hmem
      exact coeffLCR_bindLCR_pos_of_pos_of_pos (nonnegLCR_onePlusTLR _ _ hv) hnn_m
        (coeffLCR_tlOddProdAuxR_self_pos hv m (Nat.le_of_succ_le hm) s) hstep
    · have hle' : Ly - m ≤ i / 2 := by omega
      have hih := ih (Nat.le_of_succ_le hm) hle'
      unfold coeffLCR at hih ⊢
      rw [evalLCR_bindLCR]
      exact rlt_of_lt_of_le hih (evalLCR_le_of_le hnn_m
        (fun p _ => evalLCR_onePlusTLR_self_le _ _ hv (fun r => if r = t then 𝟏 else 𝟎) hf_t p.2))

private theorem coeffLCR_tlEvenProdAuxR_step_pos {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (i : Nat) (hi : i + 1 < 2 * Ly + 1) (hodd : i % 2 = 1)
    (s t : LinkState (2 * Ly + 1)) (hmem : (𝟏, t) ∈ tlGenR (R := R) i hi v s)
    {w : LCR R (2 * Ly + 1)} (hw : NonnegLCR w) (hs_pos : 𝟎 ≺ coeffLCR w s) :
    ∀ m (hm : m ≤ Ly), (i - 1) / 2 < m →
      𝟎 ≺ coeffLCR (tlEvenProdAuxR Ly v m hm w) t := by
  intro m; induction m with
  | zero => intro _ hlt; omega
  | succ m ih =>
    intro hm hlt
    simp only [tlEvenProdAuxR]
    have hnn_m := nonnegLCR_tlEvenProdAuxR hv m (Nat.le_of_succ_le hm) hw
    have hf_t : ∀ r : LinkState (2 * Ly + 1), 𝟎 ≼ (if r = t then (𝟏 : R) else 𝟎) := fun r => by
      by_cases h : r = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
    by_cases heqm : m = (i - 1) / 2
    · have hj : 2 * m + 1 = i := by omega
      have hcongr : ∀ {a b : Nat} (ha : a + 1 < 2 * Ly + 1) (hb : b + 1 < 2 * Ly + 1), a = b →
          onePlusTLR (R := R) a ha v s = onePlusTLR b hb v s := fun ha hb hab => by subst hab; rfl
      have hstep : 𝟎 ≺ coeffLCR (onePlusTLR (2 * m + 1) (by omega) v s) t := by
        rw [hcongr _ hi hj]; exact coeffLCR_onePlusTLR_ge i hi hv s t hmem
      exact coeffLCR_bindLCR_pos_of_pos_of_pos (nonnegLCR_onePlusTLR _ _ hv) hnn_m
        (rlt_of_lt_of_le hs_pos (coeffLCR_tlEvenProdAuxR_mono hv m (Nat.le_of_succ_le hm) w hw s)) hstep
    · have hlt' : (i - 1) / 2 < m := by omega
      have hih := ih (Nat.le_of_succ_le hm) hlt'
      unfold coeffLCR at hih ⊢
      rw [evalLCR_bindLCR]
      exact rlt_of_lt_of_le hih (evalLCR_le_of_le hnn_m
        (fun p _ => evalLCR_onePlusTLR_self_le _ _ hv (fun r => if r = t then 𝟏 else 𝟎) hf_t p.2))

theorem coeffLCR_transferMatR_of_tlGen {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (i : Nat) (hi : i + 1 < 2 * Ly + 1) (s t : LinkState (2 * Ly + 1))
    (hmem : (𝟏, t) ∈ tlGenR (R := R) i hi v s) :
    𝟎 ≺ coeffLCR (transferMatR Ly v [(𝟏, s)]) t := by
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact rle_of_lt OrdCommRing.zero_lt_one
  unfold transferMatR tlEvenProdR tlOddProdR
  by_cases hev : i % 2 = 0
  · have hodd := coeffLCR_tlOddProdAuxR_step_pos hv i hi hev s t hmem Ly (Nat.le_refl Ly) (by omega)
    have hnn_odd := nonnegLCR_tlOddProdR hv h1s
    exact rlt_of_lt_of_le hodd (coeffLCR_tlEvenProdAuxR_mono hv Ly (Nat.le_refl Ly) _ hnn_odd t)
  · have hodd_eq1 : i % 2 = 1 := by omega
    have hnn_odd := nonnegLCR_tlOddProdR hv h1s
    have hself := coeffLCR_tlOddProdAuxR_self_pos hv Ly (Nat.le_refl Ly) s
    exact coeffLCR_tlEvenProdAuxR_step_pos hv i hi hodd_eq1 s t hmem hnn_odd hself Ly (Nat.le_refl Ly) (by omega)

private theorem transferMatR_pow_closeDefects_lt_succ {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (s : LinkState (2 * Ly + 1))
    (ih_s : ∀ (x : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≺ x t) →
      evalLCR (fun t => x (closeDefects t)) (iter (transferMatR Ly v) m [(𝟏, s)]) ≺
        evalLCR x (iter (transferMatR Ly v) m [(𝟏, closeDefects s)])) :
    ∀ (x : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≺ x t) →
      evalLCR (fun t => x (closeDefects t)) (iter (transferMatR Ly v) (m + 1) [(𝟏, s)]) ≺
        evalLCR x (iter (transferMatR Ly v) (m + 1) [(𝟏, closeDefects s)]) := by
  intro x hx
  rw [iter_succ_right, evalLCR_transferMatR_bind, iter_succ_right, evalLCR_transferMatR_bind]
  have hnn : NonnegLCR (iter (transferMatR Ly v) m [(𝟏, s)]) :=
    nonnegLCR_transferMatR_pow hv m (fun p hp => by
      cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)
  have h1 : evalLCR (fun t => evalLCR (fun u => x (closeDefects u)) (transferMatR Ly v [(𝟏, t)]))
        (iter (transferMatR Ly v) m [(𝟏, s)]) ≼
      evalLCR (fun t => (evalLCR x (transferMatR Ly v [(𝟏, closeDefects t)])))
        (iter (transferMatR Ly v) m [(𝟏, s)]) := by
    apply evalLCR_le_of_le hnn
    intro p _
    exact transferMatR_closeDefects_le hv x (fun t => rle_of_lt (hx t)) p.2
  let g := fun t => evalLCR x (transferMatR Ly v [(𝟏, t)])
  have hg : ∀ t, 𝟎 ≺ g t := fun t => rlt_of_lt_of_le (hx t)
    (evalLCR_transferMatR_self_le hv x (fun u => rle_of_lt (hx u)) t)
  exact rlt_of_le_of_lt h1 (ih_s g hg)

private theorem transferMatR_pow_closeDefects_lt_of_gap {Ly : Nat} {v : R} (hv : 𝟎 ≺ v) :
    ∀ (k : Nat) (s : LinkState (2 * Ly + 1)) (d₀ d₁ : Fin (2 * Ly + 1)),
      d₀.val < d₁.val → s.partner d₀ = none → s.partner d₁ = none →
      (∀ j : Fin (2 * Ly + 1), d₀.val < j.val → j.val < d₁.val → s.partner j ≠ none) →
      d₁.val - d₀.val ≤ k + 1 →
      ∀ (x : LinkState (2 * Ly + 1) → R), (∀ t, 𝟎 ≺ x t) →
        evalLCR (fun t => x (closeDefects t)) (iter (transferMatR Ly v) (k + 1) [(𝟏, s)]) ≺
          evalLCR x (iter (transferMatR Ly v) (k + 1) [(𝟏, closeDefects s)]) := by
  have hv_le : 𝟎 ≼ v := rle_of_lt hv
  intro k; induction k with
  | zero =>
    intro s d₀ d₁ hlt hd0 hd1 _ hgap x hx
    have hd1_lt := d₁.isLt
    have hi : d₀.val + 1 < 2 * Ly + 1 := by omega
    have h1_val : d₁.val = d₀.val + 1 := by omega
    have h1 : d₁ = ⟨d₀.val + 1, hi⟩ := Fin.ext h1_val
    have hp2 : s.partner ⟨d₀.val + 1, hi⟩ = none := by rw [← h1]; exact hd1
    simpa [iter] using transferMatR_closeDefects_lt_of_adj hv x hx s d₀.val hi hd0 hp2
  | succ k ih =>
    intro s d₀ d₁ hlt hd0 hd1 hno hgap x hx
    by_cases hgap1 : d₁.val - d₀.val ≤ k + 1
    · exact transferMatR_pow_closeDefects_lt_succ hv_le (k + 1) s
        (ih s d₀ d₁ hlt hd0 hd1 hno hgap1) x hx
    · have hd1_lt := d₁.isLt
      have hgt2 : d₀.val + 1 < d₁.val := by omega
      have hi : d₀.val + 1 < 2 * Ly + 1 := by omega
      let i1 : Fin (2 * Ly + 1) := ⟨d₀.val + 1, hi⟩
      have hi1_ne : s.partner i1 ≠ none := hno i1 (by dsimp [i1]; omega) (by dsimp [i1]; exact hgt2)
      cases hp2 : s.partner i1 with
      | none => exact absurd hp2 hi1_ne
      | some b =>
        have hlt_ib : i1.val < b.val := defect_left_forces_right s d₀ b hi hd0 hp2
        have hlt_bd1 : b.val < d₁.val := by
          have hbne : b ≠ d₁ := fun h => by
            have hs := s.symm i1 b hp2; rw [h, hd1] at hs; cases hs
          rcases Nat.lt_trichotomy b.val d₁.val with h1 | h2 | h3
          · exact h1
          · exact absurd (Fin.ext h2) hbne
          · exact absurd hd1 (s.unshaded i1 b d₁ hp2 (by dsimp [i1]; exact hgt2) h3)
        let s' := rewireLeftDefect s d₀ b hi hd0 hp2
        have hmem_s' : (𝟏, s') ∈ tlGenR (R := R) d₀.val hi v s := by
          rw [tlGenR_none_some d₀.val hi v s b hd0 hp2]; exact List.mem_cons_self
        have hc_s' : 𝟎 ≺ coeffLCR (transferMatR Ly v [(𝟏, s)]) s' :=
          coeffLCR_transferMatR_of_tlGen hv_le d₀.val hi s s' hmem_s'
        have hnn_1 : NonnegLCR (transferMatR Ly v [(𝟏, s)]) :=
          nonnegLCR_transferMatR hv_le (fun p hp => by
            cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)
        rcases coeffLCR_exists_pos_mem hnn_1 hc_s' with ⟨c, hcmem, hc0⟩
        have hs'_b : s'.partner b = none := by
          have hbi0 : b ≠ d₀ := fun h => by
            have hs := s.symm i1 b hp2; rw [h, hd0] at hs; cases hs
          have hbi1 : b ≠ i1 := fun h => s.irrefl i1 (h.symm ▸ hp2)
          dsimp only [s', rewireLeftDefect]
          rw [ite_eq_right hbi0, ite_eq_right hbi1, ite_eq_left rfl]
        have hs'_d1 : s'.partner d₁ = none := by
          have hd1_ne0 : d₁ ≠ d₀ := Fin.ne_of_gt hlt
          have hd1_nei1 : d₁ ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
          have hd1_neb : d₁ ≠ b := fun h => by have := congrArg Fin.val h; omega
          dsimp only [s', rewireLeftDefect]
          rw [ite_eq_right hd1_ne0, ite_eq_right hd1_nei1, ite_eq_right hd1_neb]
          exact hd1
        have hno' : ∀ j : Fin (2 * Ly + 1), b.val < j.val → j.val < d₁.val → s'.partner j ≠ none := by
          intro j hbj hjd1
          have hi1_val : i1.val = d₀.val + 1 := rfl
          have hi1_lt_b : d₀.val + 1 < b.val := hi1_val ▸ hlt_ib
          have hne0 : j ≠ d₀ := fun h => by have := congrArg Fin.val h; omega
          have hne1 : j ≠ i1 := fun h => by have := congrArg Fin.val h; omega
          have hneb : j ≠ b := fun h => by have := congrArg Fin.val h; omega
          dsimp only [s', rewireLeftDefect]
          rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hneb]
          exact hno j (by omega) hjd1
        have hgap' : d₁.val - b.val ≤ k + 1 := by dsimp [i1] at hlt_ib; omega
        have hih_s' := ih s' b d₁ hlt_bd1 hs'_b hs'_d1 hno' hgap' x hx
        have hstep1 : evalLCR (fun r => evalLCR (fun t => x (closeDefects t))
            (iter (transferMatR Ly v) (k + 1) [(𝟏, r)])) (transferMatR Ly v [(𝟏, s)]) ≺
            evalLCR (fun r => evalLCR x (iter (transferMatR Ly v) (k + 1) [(𝟏, closeDefects r)]))
              (transferMatR Ly v [(𝟏, s)]) :=
          evalLCR_lt_of_exists_pos hnn_1
            (fun p _ => transferMatR_pow_closeDefects_le hv_le (k + 1) x (fun t => rle_of_lt (hx t)) p.2)
            ⟨(c, s'), hcmem, hc0, hih_s'⟩
        let gx := fun t => evalLCR x (iter (transferMatR Ly v) (k + 1) [(𝟏, t)])
        have hgx : ∀ t, 𝟎 ≼ gx t := fun t =>
          evalLCR_nonneg (fun p _ => rle_of_lt (hx p.2))
            (nonnegLCR_transferMatR_pow hv_le (k + 1) (fun p hp => by
              cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h))
        have hstep2 := transferMatR_closeDefects_le hv_le gx hgx s
        have hlt_chain := rlt_of_lt_of_le hstep1 hstep2
        have hlhs : evalLCR (fun t => x (closeDefects t)) (iter (transferMatR Ly v) (k + 1 + 1) [(𝟏, s)]) =
            evalLCR (fun r => evalLCR (fun t => x (closeDefects t))
              (iter (transferMatR Ly v) (k + 1) [(𝟏, r)])) (transferMatR Ly v [(𝟏, s)]) := by
          change evalLCR (fun t => x (closeDefects t))
            (iter (transferMatR Ly v) (k + 1) (transferMatR Ly v [(𝟏, s)])) = _
          exact evalLCR_transferMatR_pow_bind v (k + 1) (fun t => x (closeDefects t)) (transferMatR Ly v [(𝟏, s)])
        have hrhs : evalLCR gx (transferMatR Ly v [(𝟏, closeDefects s)]) =
            evalLCR x (iter (transferMatR Ly v) (k + 1 + 1) [(𝟏, closeDefects s)]) := by
          change evalLCR (fun r => evalLCR x (iter (transferMatR Ly v) (k + 1) [(𝟏, r)]))
              (transferMatR Ly v [(𝟏, closeDefects s)]) =
            evalLCR x (iter (transferMatR Ly v) (k + 1) (transferMatR Ly v [(𝟏, closeDefects s)]))
          exact (evalLCR_transferMatR_pow_bind v (k + 1) x (transferMatR Ly v [(𝟏, closeDefects s)])).symm
        rw [hlhs, ← hrhs]
        exact hlt_chain

theorem transferMatR_pow_closeDefects_lt_of_higher_sector {Ly : Nat} {v : R} (hv : 𝟎 ≺ v)
    (s : LinkState (2 * Ly + 1)) (hs : 2 ≤ defectCount s)
    (x : LinkState (2 * Ly + 1) → R) (hx : ∀ t, 𝟎 ≺ x t) :
    evalLCR (fun t => x (closeDefects t)) (iter (transferMatR Ly v) (2 * Ly + 1) [(𝟏, s)]) ≺
      evalLCR x (iter (transferMatR Ly v) (2 * Ly + 1) [(𝟏, closeDefects s)]) := by
  have hlen : 2 ≤ (defectsList s).length := by rw [length_defectsList]; exact hs
  have hpw := defectsList_strictly_increasing s
  cases hdl : defectsList s with
  | nil => rw [hdl] at hlen; simp at hlen
  | cons d₀ rest =>
    cases rest with
    | nil => rw [hdl] at hlen; simp at hlen
    | cons d₁ tail =>
      rw [hdl] at hpw
      have hpw0 := List.pairwise_cons.mp hpw
      have hd0_lt_d1 : d₀.val < d₁.val := hpw0.1 d₁ List.mem_cons_self
      have hd0_none : s.partner d₀ = none := (mem_defectsList s d₀).mp (by rw [hdl]; exact List.mem_cons_self)
      have hd1_none : s.partner d₁ = none := (mem_defectsList s d₁).mp (by
        rw [hdl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hno : ∀ j : Fin (2 * Ly + 1), d₀.val < j.val → j.val < d₁.val → s.partner j ≠ none := by
        intro j h0j hj1 hjn
        have hj_mem : j ∈ defectsList s := (mem_defectsList s j).mpr hjn
        rw [hdl, List.mem_cons] at hj_mem
        cases hj_mem with
        | inl h => rw [h] at h0j; exact Nat.lt_irrefl _ h0j
        | inr hj_r =>
          cases hj_r with
          | head => omega
          | tail _ hj_t =>
            have hd1_lt_j := (List.pairwise_cons.mp hpw0.2).1 j hj_t
            omega
      have hd1_lt := d₁.isLt
      have hgap : d₁.val - d₀.val ≤ 2 * Ly + 1 := by omega
      exact transferMatR_pow_closeDefects_lt_of_gap hv (2 * Ly) s d₀ d₁ hd0_lt_d1 hd0_none hd1_none hno hgap x hx

-- Part 8C: Sector-1 Primitivity (ALL Ly ≥ 1)

def flatState (Ly : Nat) : LinkState (2 * Ly + 1) where
  partner := fun k =>
    if h0 : k.val = 0 then none
    else if h1 : k.val % 2 = 1 then some ⟨k.val + 1, by have := k.isLt; omega⟩
    else some ⟨k.val - 1, by have := k.isLt; omega⟩
  irrefl := fun i h => by
    by_cases h0 : i.val = 0
    · simp [h0] at h
    · by_cases h1 : i.val % 2 = 1
      · simp [h0, h1] at h; have hvi := congrArg Fin.val h; dsimp only at hvi; omega
      · simp [h0, h1] at h; have hvi := congrArg Fin.val h; dsimp only at hvi; omega
  symm := fun i j hij => by
    have hilt := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0] at hij
    · by_cases h1 : i.val % 2 = 1
      · simp [h0, h1] at hij
        have hj : j.val = i.val + 1 := (congrArg Fin.val hij).symm
        have hjnz : j.val ≠ 0 := by omega
        have hjev : j.val % 2 ≠ 1 := by omega
        simp [hjnz, hjev]; exact Fin.ext (by dsimp; omega)
      · simp [h0, h1] at hij
        have hj : j.val = i.val - 1 := (congrArg Fin.val hij).symm
        have hjnz : j.val ≠ 0 := by omega
        have hjodd : j.val % 2 = 1 := by omega
        simp [hjnz, hjodd]; exact Fin.ext (by dsimp; omega)
  noncross := fun a b c d hab _ hac hcb => by
    exfalso
    have halt := a.isLt
    by_cases h0 : a.val = 0
    · simp [h0] at hab
    · by_cases h1 : a.val % 2 = 1
      · simp [h0, h1] at hab
        have hb : b.val = a.val + 1 := (congrArg Fin.val hab).symm
        omega
      · simp [h0, h1] at hab
        have hb : b.val = a.val - 1 := (congrArg Fin.val hab).symm
        omega
  unshaded := fun a b c hab hac hcb => by
    exfalso
    have halt := a.isLt
    by_cases h0 : a.val = 0
    · simp [h0] at hab
    · by_cases h1 : a.val % 2 = 1
      · simp [h0, h1] at hab
        have hb : b.val = a.val + 1 := (congrArg Fin.val hab).symm
        omega
      · simp [h0, h1] at hab
        have hb : b.val = a.val - 1 := (congrArg Fin.val hab).symm
        omega

private theorem flatState_partner_zero (Ly : Nat) (k : Fin (2 * Ly + 1)) (hk : k.val = 0) :
    (flatState Ly).partner k = none := by
  dsimp [flatState]; simp [hk]

private theorem flatState_partner_odd (Ly : Nat) (k : Fin (2 * Ly + 1))
    (h0 : k.val ≠ 0) (h1 : k.val % 2 = 1) :
    (flatState Ly).partner k = some ⟨k.val + 1, by have := k.isLt; omega⟩ := by
  dsimp [flatState]; simp [h0, h1]

private theorem flatState_partner_even (Ly : Nat) (k : Fin (2 * Ly + 1))
    (h0 : k.val ≠ 0) (h1 : k.val % 2 ≠ 1) :
    (flatState Ly).partner k = some ⟨k.val - 1, by have := k.isLt; omega⟩ := by
  dsimp [flatState]; simp [h0, h1]

theorem defectCount_flatState (Ly : Nat) : defectCount (flatState Ly) = 1 := by
  let z0 : Fin (2 * Ly + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hmem : ∀ k : Fin (2 * Ly + 1),
      decide ((flatState Ly).partner k = none) = decide (k = z0) := by
    intro k
    by_cases hk0 : k.val = 0
    · have hk : k = z0 := Fin.ext hk0
      rw [hk]; simp [flatState, z0]
    · have hk : k ≠ z0 := fun h => hk0 (congrArg Fin.val h)
      have hne : (flatState Ly).partner k ≠ none := by
        dsimp [flatState]; rw [ite_eq_right hk0]
        by_cases hk1 : k.val % 2 = 1
        · rw [dite_eq_left hk1]; intro h; cases h
        · rw [dite_eq_right hk1]; intro h; cases h
      rw [decide_eq_false hne, decide_eq_false hk]
  unfold defectCount
  rw [countP_congr_bool _ (fun k => decide (k = z0)) _ (fun k _ => hmem k)]
  have h1 : ∀ l : List (Fin (2 * Ly + 1)), l.Nodup → z0 ∈ l →
      l.countP (fun k => decide (k = z0)) = 1 := by
    intro l hnd hd
    induction l with
    | nil => cases hd
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.countP_cons]
      by_cases ha : a = z0
      · rw [ha]
        have h0 : rest.countP (fun k => decide (k = z0)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx hd_eq
          have hxz := decide_eq_true_iff.mp hd_eq
          rw [hxz, ← ha] at hx
          exact hnd.1 hx
        rw [ite_eq_left (decide_eq_true rfl), h0]
      · have hrest_mem : z0 ∈ rest := by cases hd with | head => exact absurd rfl ha | tail _ h => exact h
        rw [ite_eq_right (by rw [decide_eq_false ha]; exact Bool.false_ne_true)]
        exact ih hnd.2 hrest_mem
  exact h1 (List.finRange (2 * Ly + 1)) (List.nodup_finRange _) (List.mem_finRange z0)

private theorem TMatEntry_self_pos {Ly : Nat} {v : R} (hv : 𝟎 ≼ v) (s : LinkState (2 * Ly + 1)) :
    𝟎 ≺ TMatEntry Ly v s s := by
  unfold TMatEntry transferMatR tlEvenProdR tlOddProdR
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h
  exact rlt_of_lt_of_le (coeffLCR_tlOddProdAuxR_self_pos hv Ly (Nat.le_refl Ly) s)
    (coeffLCR_tlEvenProdAuxR_mono hv Ly (Nat.le_refl Ly) _ (nonnegLCR_tlOddProdR hv h1s) s)

private theorem TMatPowEntry_succ_of_pos {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (s u t : LinkState (2 * Ly + 1))
    (hu : 𝟎 ≺ TMatPowEntry Ly v m u s) (ht : 𝟎 ≺ TMatEntry Ly v t u) :
    𝟎 ≺ TMatPowEntry Ly v (m + 1) t s := by
  unfold TMatPowEntry coeffLCR
  rw [iter_succ_right, evalLCR_transferMatR_bind]
  have hnn : NonnegLCR (iter (transferMatR Ly v) m [(𝟏, s)]) :=
    nonnegLCR_transferMatR_pow hv m (fun p hp => by
      cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)
  rcases coeffLCR_exists_pos_mem hnn hu with ⟨c, hcmem, hc0⟩
  have hf : ∀ r : LinkState (2 * Ly + 1), 𝟎 ≼ (if r = t then (𝟏 : R) else 𝟎) := fun r => by
    by_cases h : r = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
  have h0 : ∀ z : LCR R (2 * Ly + 1), evalLCR (fun _ => (𝟎 : R)) z = 𝟎 := by
    intro z; induction z with
    | nil => rfl | cons hd tl ih => rcases hd with ⟨a, _⟩; simp [evalLCR, rmul_zero, OrdCommRing.zero_add, ih]
  calc (𝟎 : R) = evalLCR (fun _ => 𝟎) (iter (transferMatR Ly v) m [(𝟏, s)]) := (h0 _).symm
    _ ≺ evalLCR (fun r => evalLCR (fun q => if q = t then 𝟏 else 𝟎) (transferMatR Ly v [(𝟏, r)]))
          (iter (transferMatR Ly v) m [(𝟏, s)]) :=
        evalLCR_lt_of_exists_pos hnn
          (fun p _ => evalLCR_nonneg (fun q _ => hf q.2)
            (nonnegLCR_transferMatR hv (fun q hq => by
              cases hq with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)))
          ⟨(c, u), hcmem, hc0, ht⟩

private theorem TMatPowEntry_mono_le {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (s t : LinkState (2 * Ly + 1)) :
    ∀ m₁ m₂, m₁ ≤ m₂ → 𝟎 ≺ TMatPowEntry Ly v m₁ t s → 𝟎 ≺ TMatPowEntry Ly v m₂ t s := by
  intro m₁ m₂ hle h1
  have hstep : ∀ d, 𝟎 ≺ TMatPowEntry Ly v (m₁ + d) t s := by
    intro d; induction d with
    | zero => exact h1
    | succ d ih => exact TMatPowEntry_succ_of_pos hv (m₁ + d) s t t ih (TMatEntry_self_pos hv t)
  have heq : m₁ + (m₂ - m₁) = m₂ := Nat.add_sub_of_le hle
  rw [← heq]; exact hstep (m₂ - m₁)

private theorem defect_unique_of_eq_one {N : Nat} (s : LinkState N) (hd : defectCount s = 1)
    {p q : Fin N} (hp : s.partner p = none) (hq : s.partner q = none) : p = q := by
  have hlen : (defectsList s).length = 1 := by rw [length_defectsList]; exact hd
  cases hdl : defectsList s with
  | nil => rw [hdl] at hlen; simp at hlen
  | cons d₀ rest =>
    cases rest with
    | nil =>
      have hp_mem : p ∈ [d₀] := hdl ▸ (mem_defectsList s p).mpr hp
      have hq_mem : q ∈ [d₀] := hdl ▸ (mem_defectsList s q).mpr hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem hq_mem
      exact hp_mem.trans hq_mem.symm
    | cons _ _ => rw [hdl] at hlen; simp at hlen

private theorem coeffLCR_bindLCR_onePlusTLR_pos_step {Ly : Nat} (i : Nat) (hi : i + 1 < 2 * Ly + 1)
    {v : R} (hv : 𝟎 ≼ v) {w : LCR R (2 * Ly + 1)} (hw : NonnegLCR w)
    {u u' : LinkState (2 * Ly + 1)} {c : R} (hu : 𝟎 ≺ coeffLCR w u)
    (hmem : (c, u') ∈ onePlusTLR (R := R) i hi v u) (hc : 𝟎 ≺ c) :
    𝟎 ≺ coeffLCR (bindLCR (onePlusTLR i hi v) w) u' :=
  coeffLCR_bindLCR_pos_of_pos_of_pos (nonnegLCR_onePlusTLR i hi hv) hw hu
    (coeffLCR_pos_of_mem (nonnegLCR_onePlusTLR i hi hv u) hmem hc)

theorem sector1_reaches_flatState {Ly : Nat} {v : R} (hv : 𝟎 ≺ v)
    (s : LinkState (2 * Ly + 1)) (hs : defectCount s = 1) :
    𝟎 ≺ TMatEntry Ly v (flatState Ly) s := by
  have hv_le : 𝟎 ≼ v := rle_of_lt hv
  have h1s : NonnegLCR ([(𝟏, s)] : LCR R (2 * Ly + 1)) := fun p hp => by
    cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h
  let w0 := tlOddProdR Ly v [(𝟏, s)]
  have hnn_w0 : NonnegLCR w0 := nonnegLCR_tlOddProdR hv_le h1s
  have hc_w0 : 𝟎 ≺ coeffLCR w0 s := coeffLCR_tlOddProdAuxR_self_pos hv_le Ly (Nat.le_refl Ly) s
  have hbuild : ∀ m (hm : m ≤ Ly), ∃ u : LinkState (2 * Ly + 1),
      defectCount u = 1 ∧
      (∀ j : Nat, ∀ hj : j < m, u.partner ⟨2 * j + 1, by omega⟩ = some ⟨2 * j + 2, by omega⟩) ∧
      𝟎 ≺ coeffLCR (tlEvenProdAuxR Ly v m hm w0) u := by
    intro m; induction m with
    | zero =>
      intro _; exact ⟨s, hs, fun j hj => by omega, hc_w0⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨u, hu_def, hu_pairs, hu_pos⟩
      have hi : (2 * m + 1) + 1 < 2 * Ly + 1 := by omega
      let fi : Fin (2 * Ly + 1) := ⟨2 * m + 1, Nat.lt_of_succ_lt hi⟩
      let fi1 : Fin (2 * Ly + 1) := ⟨2 * m + 2, hi⟩
      have hnn_m := nonnegLCR_tlEvenProdAuxR hv_le m (Nat.le_of_succ_le hm) hnn_w0
      have hne_i : fi ≠ fi1 := fun h => by have := congrArg Fin.val h; dsimp [fi, fi1] at this; omega
      cases hp1 : u.partner fi with
      | none =>
        cases hp2 : u.partner fi1 with
        | none => exact absurd (defect_unique_of_eq_one u hu_def hp1 hp2) hne_i
        | some b =>
          let u' := rewireLeftDefect u fi b hi hp1 hp2
          refine ⟨u', by rw [defectCount_rewireLeftDefect, hu_def], ?_, ?_⟩
          · intro j hj
            by_cases hjm : j = m
            · subst hjm; dsimp only [u', rewireLeftDefect]; rw [ite_eq_left rfl]
            · have hj_lt : j < m := by omega
              have hjl1 : 2 * j + 1 < 2 * Ly + 1 := by omega
              have hjl2 : 2 * j + 2 < 2 * Ly + 1 := by omega
              have hj1_ne_fi : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ fi := fun h => by
                have := congrArg Fin.val h; dsimp [fi] at this; omega
              have hj1_ne_fi1 : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ fi1 := fun h => by
                have := congrArg Fin.val h; dsimp [fi1] at this; omega
              have hj1_ne_b : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ b := fun h => by
                have hp_prev := hu_pairs j hj_lt
                rw [h, u.symm fi1 b hp2] at hp_prev
                have := congrArg Fin.val (Option.some.inj hp_prev); dsimp [fi1] at this; omega
              dsimp only [u', rewireLeftDefect]
              rw [ite_eq_right hj1_ne_fi, ite_eq_right hj1_ne_fi1, ite_eq_right hj1_ne_b]
              exact hu_pairs j hj_lt
          · simp only [tlEvenProdAuxR]
            refine coeffLCR_bindLCR_onePlusTLR_pos_step (2 * m + 1) hi hv_le hnn_m hu_pos ?_ OrdCommRing.zero_lt_one
            apply List.mem_cons_of_mem
            rw [tlGenR_none_some (2 * m + 1) hi v u b hp1 hp2]
            exact List.mem_cons_self
      | some a =>
        cases hp2 : u.partner fi1 with
        | none =>
          let u' := rewireRightDefect u fi a hi hp1 hp2
          refine ⟨u', by rw [defectCount_rewireRightDefect, hu_def], ?_, ?_⟩
          · intro j hj
            by_cases hjm : j = m
            · subst hjm; dsimp only [u', rewireRightDefect]; rw [ite_eq_left rfl]
            · have hj_lt : j < m := by omega
              have hjl1 : 2 * j + 1 < 2 * Ly + 1 := by omega
              have hj1_ne_fi : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ fi := fun h => by
                have := congrArg Fin.val h; dsimp [fi] at this; omega
              have hj1_ne_fi1 : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ fi1 := fun h => by
                have := congrArg Fin.val h; dsimp [fi1] at this; omega
              have hj1_ne_a : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ a := fun h => by
                have hp_prev := hu_pairs j hj_lt
                rw [h, u.symm fi a hp1] at hp_prev
                have := congrArg Fin.val (Option.some.inj hp_prev); dsimp [fi] at this; omega
              dsimp only [u', rewireRightDefect]
              rw [ite_eq_right hj1_ne_fi, ite_eq_right hj1_ne_fi1, ite_eq_right hj1_ne_a]
              exact hu_pairs j hj_lt
          · simp only [tlEvenProdAuxR]
            refine coeffLCR_bindLCR_onePlusTLR_pos_step (2 * m + 1) hi hv_le hnn_m hu_pos ?_ OrdCommRing.zero_lt_one
            apply List.mem_cons_of_mem
            rw [tlGenR_some_none (2 * m + 1) hi v u a hp1 hp2]
            exact List.mem_cons_self
        | some b =>
          by_cases heq : a = fi1
          · refine ⟨u, hu_def, ?_, ?_⟩
            · intro j hj
              by_cases hjm : j = m
              · subst hjm; rw [heq] at hp1; exact hp1
              · exact hu_pairs j (by omega)
            · simp only [tlEvenProdAuxR]
              refine coeffLCR_bindLCR_onePlusTLR_pos_step (2 * m + 1) hi hv_le hnn_m hu_pos ?_ hv
              apply List.mem_cons_of_mem
              rw [tlGenR_some_some_eq (2 * m + 1) hi v u a b hp1 hp2 heq]
              exact List.mem_cons_self
          · let u' := rewireTwoArcs u fi a b hi hp1 hp2 heq
            refine ⟨u', by rw [defectCount_rewireTwoArcs, hu_def], ?_, ?_⟩
            · intro j hj
              by_cases hjm : j = m
              · subst hjm; dsimp only [u', rewireTwoArcs]; rw [ite_eq_left rfl]
              · have hj_lt : j < m := by omega
                have hjl1 : 2 * j + 1 < 2 * Ly + 1 := by omega
                have hj1_ne_fi : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ fi := fun h => by
                  have := congrArg Fin.val h; dsimp [fi] at this; omega
                have hj1_ne_fi1 : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ fi1 := fun h => by
                  have := congrArg Fin.val h; dsimp [fi1] at this; omega
                have hj1_ne_a : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ a := fun h => by
                  have hp_prev := hu_pairs j hj_lt
                  rw [h, u.symm fi a hp1] at hp_prev
                  have := congrArg Fin.val (Option.some.inj hp_prev); dsimp [fi] at this; omega
                have hj1_ne_b : (⟨2 * j + 1, hjl1⟩ : Fin (2 * Ly + 1)) ≠ b := fun h => by
                  have hp_prev := hu_pairs j hj_lt
                  rw [h, u.symm fi1 b hp2] at hp_prev
                  have := congrArg Fin.val (Option.some.inj hp_prev); dsimp [fi1] at this; omega
                dsimp only [u', rewireTwoArcs]
                rw [ite_eq_right hj1_ne_fi, ite_eq_right hj1_ne_fi1, ite_eq_right hj1_ne_a, ite_eq_right hj1_ne_b]
                exact hu_pairs j hj_lt
            · simp only [tlEvenProdAuxR]
              refine coeffLCR_bindLCR_onePlusTLR_pos_step (2 * m + 1) hi hv_le hnn_m hu_pos ?_ OrdCommRing.zero_lt_one
              apply List.mem_cons_of_mem
              rw [tlGenR_some_some_ne (2 * m + 1) hi v u a b hp1 hp2 heq]
              exact List.mem_cons_self
  rcases hbuild Ly (Nat.le_refl Ly) with ⟨u, hu_def, hu_pairs, hu_pos⟩
  have hu_eq : u = flatState Ly := by
    apply LinkState.ext; funext k
    have hnz_some : ∀ r : Fin (2 * Ly + 1), r.val ≠ 0 →
        u.partner r = (flatState Ly).partner r := fun r hr0 => by
      have hrlt := r.isLt
      by_cases hodd : r.val % 2 = 1
      · have hj : r.val / 2 < Ly := by omega
        have h2j1 : 2 * (r.val / 2) + 1 < 2 * Ly + 1 := by omega
        have hr_eq : r = ⟨2 * (r.val / 2) + 1, h2j1⟩ := Fin.ext (by dsimp; omega)
        rw [hr_eq, hu_pairs (r.val / 2) hj]
        have h2nz : (⟨2 * (r.val / 2) + 1, h2j1⟩ : Fin (2 * Ly + 1)).val ≠ 0 := by dsimp; omega
        have h2mod : (⟨2 * (r.val / 2) + 1, h2j1⟩ : Fin (2 * Ly + 1)).val % 2 = 1 := by dsimp; omega
        rw [flatState_partner_odd Ly _ h2nz h2mod]
      · have heven : r.val ≥ 2 := by omega
        have hj : (r.val - 2) / 2 < Ly := by omega
        have hpair_odd := hu_pairs ((r.val - 2) / 2) hj
        have h2j2 : 2 * ((r.val - 2) / 2) + 2 < 2 * Ly + 1 := by omega
        have hr_eq : r = ⟨2 * ((r.val - 2) / 2) + 2, h2j2⟩ := Fin.ext (by dsimp; omega)
        have hsym := u.symm _ _ hpair_odd
        rw [← hr_eq] at hsym
        rw [hsym, flatState_partner_even Ly r hr0 hodd]
        exact congrArg some (Fin.ext (by dsimp; omega))
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
      rw [hk, flatState_partner_zero Ly ⟨0, Nat.zero_lt_succ _⟩ rfl]
      cases h0 : u.partner ⟨0, Nat.zero_lt_succ _⟩ with
      | none => rfl
      | some w =>
        exfalso
        have hw0 : w.val ≠ 0 := fun hwz => by
          have := u.irrefl ⟨0, Nat.zero_lt_succ _⟩
          have hw0_fin : w = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hwz
          rw [hw0_fin] at h0; exact this h0
        have hw_match := hnz_some w hw0
        have hw_sym := u.symm _ _ h0
        rw [hw_sym] at hw_match
        dsimp [flatState] at hw_match
        by_cases hwodd : w.val % 2 = 1
        · simp [hw0, hwodd] at hw_match
        · simp [hw0, hwodd] at hw_match
          omega
    · exact hnz_some k hk0
  rw [← hu_eq]
  exact hu_pos

def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

private theorem natSum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    natSum (l.map f) ≤ natSum (l.map g) := by
  induction l with
  | nil => simp [natSum]
  | cons a tl ih =>
    simp only [List.map_cons, natSum]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem natSum_map_lt_of_exists {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) (hex : ∃ a ∈ l, f a < g a) :
    natSum (l.map f) < natSum (l.map g) := by
  induction l with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a tl ih =>
    simp only [List.map_cons, natSum]
    rcases hex with ⟨q, hq, hq_lt⟩
    cases hq with
    | head =>
      have htl := natSum_map_le tl f g (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega
    | tail _ hqtl =>
      have ha := h a List.mem_cons_self
      have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) ⟨q, hqtl, hq_lt⟩
      omega

private theorem natSum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    natSum (l.map (fun x => f x + g x)) = natSum (l.map f) + natSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, natSum, ih]; omega

private theorem natSum_map_le_const {α : Type} (l : List α) (f : α → Nat) (B : Nat) (h : ∀ a ∈ l, f a ≤ B) :
    natSum (l.map f) ≤ l.length * B := by
  induction l with
  | nil => simp [natSum]
  | cons a tl ih =>
    simp only [List.map_cons, natSum, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

def arcSpanTerm {N : Nat} (s : LinkState N) (k : Fin N) : Nat :=
  match s.partner k with
  | some j => if k.val < j.val then j.val - k.val - 1 else 0
  | none => 0

def defectPosTerm {N : Nat} (s : LinkState N) (k : Fin N) : Nat :=
  match s.partner k with
  | none => k.val
  | some _ => 0

def arcSpanSum {N : Nat} (s : LinkState N) : Nat :=
  natSum ((List.finRange N).map (arcSpanTerm s))

def defectPosSum {N : Nat} (s : LinkState N) : Nat :=
  natSum ((List.finRange N).map (defectPosTerm s))

private theorem arcSpanSum_add_defectPosSum_le (Ly : Nat) (s : LinkState (2 * Ly + 1)) :
    arcSpanSum s + defectPosSum s ≤ (2 * Ly + 1) * (2 * Ly + 1) := by
  unfold arcSpanSum defectPosSum
  rw [← natSum_map_add]
  have hlen : (2 * Ly + 1) * (2 * Ly + 1) = (List.finRange (2 * Ly + 1)).length * (2 * Ly + 1) := by
    rw [List.length_finRange]
  rw [hlen]
  apply natSum_map_le_const
  intro k _
  have hk := k.isLt
  dsimp only [arcSpanTerm, defectPosTerm]
  cases hp : s.partner k with
  | none => simp
  | some j =>
    have hj := j.isLt
    by_cases hkj : k.val < j.val
    · simp [hkj]; omega
    · simp [hkj]

private theorem natSum_map_split_one {α : Type} [DecidableEq α] (f : α → Nat) (x₀ : α) :
    ∀ l : List α, l.Nodup → x₀ ∈ l →
      natSum (l.map f) = f x₀ + natSum (l.map (fun k => if k = x₀ then 0 else f k))
  | [], _, hx => by cases hx
  | a :: tl, hnd, hx => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, natSum]
    by_cases ha : a = x₀
    · subst ha
      have htl_eq : tl.map (fun k => if k = a then 0 else f k) = tl.map f :=
        List.map_congr_left fun k hk => by
          have hka : k ≠ a := fun h => hnd.1 (h ▸ hk)
          rw [ite_eq_right hka]
      rw [ite_eq_left rfl, htl_eq]; omega
    · have hxtl : x₀ ∈ tl := by cases hx with | head => exact absurd rfl ha | tail _ h => exact h
      have ih := natSum_map_split_one f x₀ tl hnd.2 hxtl
      rw [ite_eq_right ha, ih]; omega

private theorem natSum_map_split_two {α : Type} [DecidableEq α] (f : α → Nat) (x₀ x₁ : α)
    (hne : x₀ ≠ x₁) (l : List α) (hnd : l.Nodup) (hx0 : x₀ ∈ l) (hx1 : x₁ ∈ l) :
    natSum (l.map f) = f x₀ + f x₁ +
      natSum (l.map (fun k => if k = x₀ then 0 else if k = x₁ then 0 else f k)) := by
  have h1 := natSum_map_split_one f x₀ l hnd hx0
  have h2 := natSum_map_split_one (fun k => if k = x₀ then 0 else f k) x₁ l hnd hx1
  rw [ite_eq_right hne.symm] at h2
  have hcongr : l.map (fun k => if k = x₁ then 0 else if k = x₀ then 0 else f k) =
      l.map (fun k => if k = x₀ then 0 else if k = x₁ then 0 else f k) := by
    refine List.map_congr_left fun k _ => ?_
    by_cases hk0 : k = x₀ <;> by_cases hk1 : k = x₁ <;> simp [hk0, hk1]
  rw [h2, hcongr] at h1
  omega

private theorem arcSpanSum_eq_zero_iff {N : Nat} (s : LinkState N) :
    arcSpanSum s = 0 ↔ ∀ a b : Fin N, s.partner a = some b → a.val < b.val → b.val = a.val + 1 := by
  unfold arcSpanSum
  have hz : ∀ (l : List (Fin N)) (f : Fin N → Nat), natSum (l.map f) = 0 ↔ ∀ x ∈ l, f x = 0 := by
    intro l f; induction l with
    | nil => simp [natSum]
    | cons a tl ih => simp [natSum, ih]
  rw [hz]
  constructor
  · intro h a b hab hlt
    have ha0 := h a (List.mem_finRange a)
    dsimp only [arcSpanTerm] at ha0
    rw [hab] at ha0; dsimp only at ha0; rw [ite_eq_left hlt] at ha0; omega
  · intro h x _
    dsimp only [arcSpanTerm]
    cases hp : s.partner x with
    | none => rfl
    | some j =>
      dsimp only
      by_cases hxj : x.val < j.val
      · rw [ite_eq_left hxj]; have := h x j hp hxj; omega
      · rw [ite_eq_right hxj]

private theorem exists_min_nonunit_arc {N : Nat} (s : LinkState N)
    (hne : ∃ a b : Fin N, s.partner a = some b ∧ a.val + 1 < b.val) :
    ∃ a₀ b₀ : Fin N, s.partner a₀ = some b₀ ∧ a₀.val + 1 < b₀.val ∧
      ∀ a b : Fin N, s.partner a = some b → a.val + 1 < b.val → b₀.val - a₀.val ≤ b.val - a.val := by
  have hwell : ∀ m : Nat, ∀ a b : Fin N, s.partner a = some b → a.val + 1 < b.val → b.val - a.val = m →
      ∃ a₀ b₀ : Fin N, s.partner a₀ = some b₀ ∧ a₀.val + 1 < b₀.val ∧
        ∀ a' b' : Fin N, s.partner a' = some b' → a'.val + 1 < b'.val → b₀.val - a₀.val ≤ b'.val - a'.val := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hab hlt hm
      by_cases hmin : ∀ a' b' : Fin N, s.partner a' = some b' → a'.val + 1 < b'.val → b.val - a.val ≤ b'.val - a'.val
      · exact ⟨a, b, hab, hlt, hmin⟩
      · have hex : ∃ a' : Fin N, ∃ b' : Fin N, s.partner a' = some b' ∧ a'.val + 1 < b'.val ∧ b'.val - a'.val < b.val - a.val := by
          apply Classical.byContradiction
          intro hno
          apply hmin
          intro a' b' ha' hlt'
          exact Classical.byContradiction fun hgt => hno ⟨a', b', ha', hlt', by omega⟩
        rcases hex with ⟨a', b', ha', hlt', hsmall⟩
        exact ih (b'.val - a'.val) (hm ▸ hsmall) a' b' ha' hlt' rfl
  rcases hne with ⟨a, b, hab, hlt⟩
  exact hwell (b.val - a.val) a b hab hlt rfl

private theorem flatState_step_defect_shift {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (t : LinkState (2 * Ly + 1)) (ht_def : defectCount t = 1)
    (hall_unit : ∀ a b : Fin (2 * Ly + 1), t.partner a = some b → a.val < b.val → b.val = a.val + 1)
    (d : Fin (2 * Ly + 1)) (hd_none : t.partner d = none) (hd_pos : 0 < d.val) :
    ∃ u : LinkState (2 * Ly + 1),
      defectCount u = 1 ∧ arcSpanSum u + defectPosSum u < arcSpanSum t + defectPosSum t ∧
      𝟎 ≺ TMatEntry Ly v t u := by
  have hd_lt := d.isLt
  let p : Fin (2 * Ly + 1) := ⟨d.val - 1, by omega⟩
  have hp_ne_d : p ≠ d := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  cases hpp : t.partner p with
  | none => exact absurd (defect_unique_of_eq_one t ht_def hpp hd_none) hp_ne_d
  | some q =>
    have hlt_pq : q.val < p.val := by
      rcases Nat.lt_trichotomy p.val q.val with h1 | h2 | h3
      · have hunit := hall_unit p q hpp h1
        have hqd : q = d := Fin.ext (by dsimp [p] at hunit; omega)
        have hsym := t.symm p q hpp
        rw [hqd, hd_none] at hsym; cases hsym
      · exact absurd (Fin.ext h2) (fun h => t.irrefl p (h ▸ hpp))
      · exact h3
    have hq_unit := hall_unit q p (t.symm p q hpp) hlt_pq
    have hd2 : 2 ≤ d.val := by dsimp [p] at hlt_pq hq_unit; omega
    let fi : Fin (2 * Ly + 1) := ⟨d.val - 2, by omega⟩
    have hi : fi.val + 1 < 2 * Ly + 1 := by dsimp [fi]; omega
    let fi1 : Fin (2 * Ly + 1) := ⟨fi.val + 1, hi⟩
    have hfi1_p : fi1 = p := Fin.ext (by dsimp [fi1, p, fi]; omega)
    have hq_fi : q = fi := Fin.ext (by dsimp [fi, p] at hq_unit ⊢; omega)
    have htp_fi : t.partner fi = some fi1 := by rw [← hq_fi, hfi1_p]; exact t.symm p q hpp
    have htp_fi1 : t.partner fi1 = some fi := t.symm fi fi1 htp_fi
    have hfi_ne_fi1 : fi ≠ fi1 := fun h => by have := congrArg Fin.val h; dsimp [fi, fi1] at this; omega
    have hfi_ne_d : fi ≠ d := fun h => by have := congrArg Fin.val h; dsimp [fi] at this; omega
    have hfi1_ne_d : fi1 ≠ d := fun h => by have := congrArg Fin.val h; dsimp [fi1, fi] at this; omega
    let u_partner : Fin (2 * Ly + 1) → Option (Fin (2 * Ly + 1)) := fun k =>
      if k = fi then none
      else if k = fi1 then some d
      else if k = d then some fi1
      else t.partner k
    have hconsec1 : fi1.val = fi.val + 1 := rfl
    have hconsec2 : d.val = fi1.val + 1 := by dsimp [fi1, fi]; omega
    let u : LinkState (2 * Ly + 1) := {
      partner := u_partner
      irrefl := fun x h => by
        dsimp only [u_partner] at h
        by_cases h1 : x = fi
        · rw [ite_eq_left h1] at h; cases h
        · by_cases h2 : x = fi1
          · rw [ite_eq_right h1, ite_eq_left h2, h2] at h; exact hfi1_ne_d (Option.some.inj h).symm
          · by_cases h3 : x = d
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3] at h; exact hfi1_ne_d (Option.some.inj h)
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h; exact t.irrefl x h
      symm := fun x y h => by
        dsimp only [u_partner] at h ⊢
        by_cases h1 : x = fi
        · rw [ite_eq_left h1] at h; cases h
        · by_cases h2 : x = fi1
          · rw [ite_eq_right h1, ite_eq_left h2] at h; cases h
            rw [ite_eq_right hfi_ne_d.symm, ite_eq_right hfi1_ne_d.symm, ite_eq_left rfl, h2]
          · by_cases h3 : x = d
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h; cases h
              rw [ite_eq_right hfi_ne_fi1.symm, ite_eq_left rfl, h3]
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h
              have hy1 : y ≠ fi := fun hy => by
                have := t.symm x y h; rw [hy, htp_fi] at this; exact h2 (Option.some.inj this).symm
              have hy2 : y ≠ fi1 := fun hy => by
                have := t.symm x y h; rw [hy, htp_fi1] at this; exact h1 (Option.some.inj this).symm
              have hy3 : y ≠ d := fun hy => by
                have := t.symm x y h; rw [hy, hd_none] at this; cases this
              rw [ite_eq_right hy1, ite_eq_right hy2, ite_eq_right hy3]
              exact t.symm x y h
      noncross := fun x y c d' hxy _ hxc hcy => by
        exfalso
        dsimp only [u_partner] at hxy
        by_cases h1 : x = fi
        · rw [ite_eq_left h1] at hxy; cases hxy
        · by_cases h2 : x = fi1
          · rw [ite_eq_right h1, ite_eq_left h2] at hxy; cases hxy; omega
          · by_cases h3 : x = d
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hxy; cases hxy; omega
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hxy
              rcases Nat.lt_trichotomy x.val y.val with hlt | heq | hgt
              · have := hall_unit x y hxy hlt; omega
              · exact t.irrefl x (Fin.ext heq ▸ hxy)
              · omega
      unshaded := fun x y c hxy hxc hcy => by
        exfalso
        dsimp only [u_partner] at hxy
        by_cases h1 : x = fi
        · rw [ite_eq_left h1] at hxy; cases hxy
        · by_cases h2 : x = fi1
          · rw [ite_eq_right h1, ite_eq_left h2] at hxy; cases hxy; omega
          · by_cases h3 : x = d
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hxy; cases hxy; omega
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hxy
              rcases Nat.lt_trichotomy x.val y.val with hlt | heq | hgt
              · have := hall_unit x y hxy hlt; omega
              · exact t.irrefl x (Fin.ext heq ▸ hxy)
              · omega
    }
    have hu_none : ∀ k : Fin (2 * Ly + 1), decide (u.partner k = none) = decide (k = fi) := fun k => by
      have huk_iff : u.partner k = none ↔ k = fi := by
        dsimp only [u, u_partner]
        by_cases h1 : k = fi
        · rw [ite_eq_left h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
        · rw [ite_eq_right h1]
          by_cases h2 : k = fi1
          · rw [ite_eq_left h2]; exact ⟨fun hn => (by cases hn), fun hk => absurd hk h1⟩
          · rw [ite_eq_right h2]
            by_cases h3 : k = d
            · rw [ite_eq_left h3]; exact ⟨fun hn => (by cases hn), fun hk => absurd hk h1⟩
            · rw [ite_eq_right h3]
              exact ⟨fun hkn => absurd (defect_unique_of_eq_one t ht_def hkn hd_none) h3, fun hk => absurd hk h1⟩
      by_cases hk : k = fi
      · rw [decide_eq_true (huk_iff.mpr hk), decide_eq_true hk]
      · rw [decide_eq_false (mt huk_iff.mp hk), decide_eq_false hk]
    have hu_def : defectCount u = 1 := by
      unfold defectCount
      rw [countP_congr_bool _ (fun k => decide (k = fi)) _ (fun k _ => hu_none k)]
      have h1 : ∀ l : List (Fin (2 * Ly + 1)), l.Nodup → fi ∈ l → l.countP (fun k => decide (k = fi)) = 1 := by
        intro l hnd hd; induction l with
        | nil => cases hd
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd; simp only [List.countP_cons]
          by_cases ha : a = fi
          · rw [ha]
            have h0 : rest.countP (fun k => decide (k = fi)) = 0 := by
              rw [List.countP_eq_zero]; intro x hx heq
              have hxf := decide_eq_true_iff.mp heq
              rw [hxf, ← ha] at hx
              exact hnd.1 hx
            rw [ite_eq_left (decide_eq_true rfl), h0]
          · have hr : fi ∈ rest := by cases hd with | head => exact absurd rfl ha | tail _ h => exact h
            rw [ite_eq_right (by rw [decide_eq_false ha]; exact Bool.false_ne_true)]; exact ih hnd.2 hr
      exact h1 (List.finRange (2 * Ly + 1)) (List.nodup_finRange _) (List.mem_finRange _)
    have hu_span : arcSpanSum u = 0 := by
      rw [arcSpanSum_eq_zero_iff]
      intro a b hab hlt
      dsimp only [u, u_partner] at hab
      by_cases h1 : a = fi
      · rw [ite_eq_left h1] at hab; cases hab
      · by_cases h2 : a = fi1
        · rw [ite_eq_right h1, ite_eq_left h2] at hab; cases hab; omega
        · by_cases h3 : a = d
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hab; cases hab; omega
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hab; exact hall_unit a b hab hlt
    have ht_span : arcSpanSum t = 0 := (arcSpanSum_eq_zero_iff t).mpr hall_unit
    have hu_dpos : defectPosSum u + 2 = defectPosSum t := by
      unfold defectPosSum
      let Fu : Fin (2 * Ly + 1) → Nat := defectPosTerm u
      let Ft : Fin (2 * Ly + 1) → Nat := defectPosTerm t
      have hsu := natSum_map_split_one Fu fi (List.finRange (2 * Ly + 1)) (List.nodup_finRange _) (List.mem_finRange _)
      have hst := natSum_map_split_one Ft d (List.finRange (2 * Ly + 1)) (List.nodup_finRange _) (List.mem_finRange _)
      have hFu0 : ∀ k, (if k = fi then 0 else Fu k) = 0 := fun k => by
        by_cases h : k = fi
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; dsimp only [Fu, defectPosTerm]
          have : u.partner k ≠ none := fun hn => h (by
            have hd' := hu_none k; rw [hn] at hd'; exact decide_eq_true_iff.mp (by simpa using hd'))
          cases hp : u.partner k with | none => exact absurd hp this | some _ => rfl
      have hFt0 : ∀ k, (if k = d then 0 else Ft k) = 0 := fun k => by
        by_cases h : k = d
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; dsimp only [Ft, defectPosTerm]
          cases hp : t.partner k with
          | none => exact absurd (defect_unique_of_eq_one t ht_def hp hd_none) h
          | some _ => rfl
      have hz : ∀ (f : Fin (2 * Ly + 1) → Nat), (∀ k, f k = 0) →
          natSum ((List.finRange (2 * Ly + 1)).map f) = 0 := fun f hf => by
        generalize List.finRange (2 * Ly + 1) = l
        induction l with | nil => rfl | cons _ tl ih => simp [natSum, hf _, ih]
      have hFufi : Fu fi = fi.val := by
        have : u.partner fi = none := by dsimp only [u, u_partner]; rw [ite_eq_left rfl]
        dsimp only [Fu, defectPosTerm]; rw [this]
      have hFtd : Ft d = d.val := by dsimp only [Ft, defectPosTerm]; rw [hd_none]
      have hgoal : natSum ((List.finRange (2 * Ly + 1)).map Fu) + 2 =
          natSum ((List.finRange (2 * Ly + 1)).map Ft) := by
        rw [hsu, hst, hz _ hFu0, hz _ hFt0, hFufi, hFtd]; dsimp [fi]; omega
      exact hgoal
    have hu_step : (𝟏, t) ∈ tlGenR (R := R) fi.val hi v u := by
      have hu_fi : u.partner fi = none := by dsimp only [u, u_partner]; rw [ite_eq_left rfl]
      have hu_fi1 : u.partner fi1 = some d := by
        dsimp only [u, u_partner]; rw [ite_eq_right hfi_ne_fi1.symm, ite_eq_left rfl]
      rw [tlGenR_none_some fi.val hi v u d hu_fi hu_fi1]
      have ht_eq : t = rewireLeftDefect u fi d hi hu_fi hu_fi1 := by
        apply LinkState.ext; funext k
        dsimp only [rewireLeftDefect, u, u_partner]
        by_cases h1 : k = fi
        · rw [ite_eq_left h1, h1, htp_fi]
        · by_cases h2 : k = fi1
          · rw [ite_eq_right h1, ite_eq_left h2, h2, htp_fi1]
          · by_cases h3 : k = d
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3, hd_none]
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                  ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      rw [← ht_eq]; exact List.mem_cons_self
    refine ⟨u, hu_def, ?_, coeffLCR_transferMatR_of_tlGen hv fi.val hi u t hu_step⟩
    omega

private theorem flatState_step_un_nest {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (t : LinkState (2 * Ly + 1)) (ht_def : defectCount t = 1)
    (hne : ∃ a b : Fin (2 * Ly + 1), t.partner a = some b ∧ a.val + 1 < b.val) :
    ∃ u : LinkState (2 * Ly + 1),
      defectCount u = 1 ∧ arcSpanSum u + defectPosSum u < arcSpanSum t + defectPosSum t ∧
      𝟎 ≺ TMatEntry Ly v t u := by
  rcases exists_min_nonunit_arc t hne with ⟨a₀, b₀, ha0_b0, hspan_gt, hmin⟩
  have hb0_lt := b₀.isLt
  let fi : Fin (2 * Ly + 1) := ⟨a₀.val + 1, by omega⟩
  have hi : fi.val + 1 < 2 * Ly + 1 := by dsimp [fi]; omega
  have ha0_lt_fi : a₀.val < fi.val := by dsimp [fi]; omega
  have hfi_lt_b0 : fi.val < b₀.val := by dsimp [fi]; omega
  have hfi_ne_none : t.partner fi ≠ none := t.unshaded a₀ b₀ fi ha0_b0 ha0_lt_fi hfi_lt_b0
  cases hfi_pair : t.partner fi with
  | none => exact absurd hfi_pair hfi_ne_none
  | some fi1_actual =>
    have hnc := t.noncross a₀ b₀ fi fi1_actual ha0_b0 hfi_pair ha0_lt_fi hfi_lt_b0
    have hfi_lt_fi1 : fi.val < fi1_actual.val := by
      rcases Nat.lt_trichotomy fi.val fi1_actual.val with h1 | h2 | h3
      · exact h1
      · exact absurd (Fin.ext h2.symm) (fun h => t.irrefl fi (h ▸ hfi_pair))
      · dsimp [fi] at h3; omega
    have hfi1_eq : fi1_actual = ⟨fi.val + 1, hi⟩ := by
      by_cases hgt1 : fi.val + 1 < fi1_actual.val
      · have hle_span := hmin fi fi1_actual hfi_pair hgt1
        dsimp [fi] at hle_span; omega
      · have := hfi_lt_fi1; exact Fin.ext (by dsimp; omega)
    let fi1 : Fin (2 * Ly + 1) := ⟨fi.val + 1, hi⟩
    have htp_fi : t.partner fi = some fi1 := by dsimp only [fi1]; rw [← hfi1_eq]; exact hfi_pair
    have htp_fi1 : t.partner fi1 = some fi := t.symm fi fi1 htp_fi
    have htp_b0 : t.partner b₀ = some a₀ := t.symm a₀ b₀ ha0_b0
    have ha0_lt_fi1 : a₀.val < fi1.val := by dsimp [fi1, fi]; omega
    have hfi1_lt_b0 : fi1.val < b₀.val := by
      have h1 := congrArg Fin.val hfi1_eq
      have h2 := hnc.2
      dsimp [fi1] at h1 ⊢
      omega
    have hne_a0_fi : a₀ ≠ fi := Fin.ne_of_lt ha0_lt_fi
    have hne_a0_fi1 : a₀ ≠ fi1 := Fin.ne_of_lt ha0_lt_fi1
    have hne_a0_b0 : a₀ ≠ b₀ := Fin.ne_of_lt (Nat.lt_trans ha0_lt_fi hfi_lt_b0)
    have hne_fi_fi1 : fi ≠ fi1 := Fin.ne_of_lt (by dsimp [fi1]; omega)
    have hne_fi_b0 : fi ≠ b₀ := Fin.ne_of_lt hfi_lt_b0
    have hne_fi1_b0 : fi1 ≠ b₀ := Fin.ne_of_lt hfi1_lt_b0
    let u_partner : Fin (2 * Ly + 1) → Option (Fin (2 * Ly + 1)) := fun k =>
      if k = a₀ then some fi
      else if k = fi then some a₀
      else if k = fi1 then some b₀
      else if k = b₀ then some fi1
      else t.partner k
    have hout_pres : ∀ x y : Fin (2 * Ly + 1), x ≠ a₀ → x ≠ fi → x ≠ fi1 → x ≠ b₀ →
        t.partner x = some y → y ≠ a₀ ∧ y ≠ fi ∧ y ≠ fi1 ∧ y ≠ b₀ := by
      intro x y hx1 hx2 hx3 hx4 hxy
      have hsy := t.symm x y hxy
      refine ⟨fun h => hx4 ?_, fun h => hx3 ?_, fun h => hx2 ?_, fun h => hx1 ?_⟩
      · rw [h, ha0_b0] at hsy; exact (Option.some.inj hsy).symm
      · rw [h, htp_fi] at hsy; exact (Option.some.inj hsy).symm
      · rw [h, htp_fi1] at hsy; exact (Option.some.inj hsy).symm
      · rw [h, htp_b0] at hsy; exact (Option.some.inj hsy).symm
    have hu_none_iff : ∀ k : Fin (2 * Ly + 1), u_partner k = none ↔ t.partner k = none := by
      intro k; dsimp only [u_partner]
      by_cases h1 : k = a₀
      · rw [ite_eq_left h1, h1, ha0_b0]; simp
      · by_cases h2 : k = fi
        · rw [ite_eq_right h1, ite_eq_left h2, h2, htp_fi]; simp
        · by_cases h3 : k = fi1
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3, htp_fi1]; simp
          · by_cases h4 : k = b₀
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, h4, htp_b0]; simp
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    let u : LinkState (2 * Ly + 1) := {
      partner := u_partner
      irrefl := fun x h => by
        dsimp only [u_partner] at h
        by_cases h1 : x = a₀
        · rw [ite_eq_left h1, h1] at h; exact hne_a0_fi.symm (Option.some.inj h)
        · by_cases h2 : x = fi
          · rw [ite_eq_right h1, ite_eq_left h2, h2] at h; exact hne_a0_fi (Option.some.inj h)
          · by_cases h3 : x = fi1
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3] at h; exact hne_fi1_b0.symm (Option.some.inj h)
            · by_cases h4 : x = b₀
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, h4] at h
                exact hne_fi1_b0 (Option.some.inj h)
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at h
                exact t.irrefl x h
      symm := fun x y h => by
        dsimp only [u_partner] at h ⊢
        by_cases h1 : x = a₀
        · rw [ite_eq_left h1] at h; cases h
          rw [ite_eq_right hne_a0_fi.symm, ite_eq_left rfl, h1]
        · by_cases h2 : x = fi
          · rw [ite_eq_right h1, ite_eq_left h2] at h; cases h
            rw [ite_eq_left rfl, h2]
          · by_cases h3 : x = fi1
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h; cases h
              rw [ite_eq_right hne_a0_b0.symm, ite_eq_right hne_fi_b0.symm, ite_eq_right hne_fi1_b0.symm,
                  ite_eq_left rfl, h3]
            · by_cases h4 : x = b₀
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at h; cases h
                rw [ite_eq_right hne_a0_fi1.symm, ite_eq_right hne_fi_fi1.symm, ite_eq_left rfl, h4]
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at h
                have ⟨hy1, hy2, hy3, hy4⟩ := hout_pres x y h1 h2 h3 h4 h
                rw [ite_eq_right hy1, ite_eq_right hy2, ite_eq_right hy3, ite_eq_right hy4]
                exact t.symm x y h
      noncross := fun x y c d' hxy hcd hxc hcy => by
        dsimp only [u_partner] at hxy
        by_cases hx1 : x = a₀
        · rw [ite_eq_left hx1] at hxy; cases hxy
          have hxc' : a₀.val < c.val := (congrArg Fin.val hx1) ▸ hxc
          dsimp [fi] at hxc' hcy; omega
        · by_cases hx2 : x = fi
          · rw [ite_eq_right hx1, ite_eq_left hx2] at hxy; cases hxy
            have hxc' : fi.val < c.val := (congrArg Fin.val hx2) ▸ hxc
            dsimp [fi] at hxc' hcy; omega
          · by_cases hx3 : x = fi1
            · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_left hx3] at hxy; cases hxy
              have hxc' : fi1.val < c.val := (congrArg Fin.val hx3) ▸ hxc
              have hcn4 : c ≠ b₀ := fun h => by rw [h] at hcy; exact Nat.lt_irrefl _ hcy
              have hcn3 : c ≠ fi1 := fun h => by rw [h] at hxc'; exact Nat.lt_irrefl _ hxc'
              have hc_gt_a0 : a₀.val < c.val := Nat.lt_trans ha0_lt_fi1 hxc'
              have hcn2 : c ≠ fi := fun h => by
                have := congrArg Fin.val h; dsimp [fi, fi1] at this hxc'; omega
              have hcn1 : c ≠ a₀ := fun h => by rw [h] at hc_gt_a0; exact Nat.lt_irrefl _ hc_gt_a0
              dsimp only [u_partner] at hcd
              rw [ite_eq_right hcn1, ite_eq_right hcn2, ite_eq_right hcn3, ite_eq_right hcn4] at hcd
              have ht_nc := t.noncross a₀ b₀ c d' ha0_b0 hcd hc_gt_a0 hcy
              have ⟨hd1, hd2, hd3, hd4⟩ := hout_pres c d' hcn1 hcn2 hcn3 hcn4 hcd
              have hdn2 : d'.val ≠ fi.val := fun h => hd2 (Fin.ext h)
              have hdn3 : d'.val ≠ fi1.val := fun h => hd3 (Fin.ext h)
              have hfi1_v : fi1.val = a₀.val + 2 := rfl
              have hfi_v : fi.val = a₀.val + 1 := rfl
              have hda0 := ht_nc.1
              exact ⟨by omega, ht_nc.2⟩
            · by_cases hx4 : x = b₀
              · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3, ite_eq_left hx4] at hxy
                cases hxy; omega
              · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3, ite_eq_right hx4] at hxy
                dsimp only [u_partner] at hcd
                by_cases hc1 : c = a₀
                · rw [ite_eq_left hc1] at hcd; cases hcd
                  have hca : x.val < a₀.val := hc1 ▸ hxc
                  have hay : a₀.val < y.val := hc1 ▸ hcy
                  have hb_in := (t.noncross x y a₀ b₀ hxy ha0_b0 hca hay).2
                  have hfi_v : fi.val = a₀.val + 1 := rfl
                  exact ⟨by omega, Nat.lt_trans hfi_lt_b0 hb_in⟩
                · by_cases hc2 : c = fi
                  · rw [ite_eq_right hc1, ite_eq_left hc2] at hcd; cases hcd
                    have hxc' : x.val < fi.val := hc2 ▸ hxc
                    have hcy' : fi.val < y.val := hc2 ▸ hcy
                    have ha0_in : x.val < a₀.val := by
                      have hx_ne : x.val ≠ a₀.val := fun h => hx1 (Fin.ext h)
                      have hfi_v : fi.val = a₀.val + 1 := rfl
                      omega
                    exact ⟨ha0_in, Nat.lt_trans ha0_lt_fi hcy'⟩
                  · by_cases hc3 : c = fi1
                    · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3] at hcd; cases hcd
                      have hxc' : x.val < fi1.val := hc3 ▸ hxc
                      have hcy' : fi1.val < y.val := hc3 ▸ hcy
                      have hfi_in := t.noncross x y fi1 fi hxy htp_fi1 hxc' hcy'
                      have hxf : x.val < fi.val := hfi_in.1
                      have ha0_in : x.val < a₀.val := by
                        have hx_ne : x.val ≠ a₀.val := fun h => hx1 (Fin.ext h)
                        have hfi_v : fi.val = a₀.val + 1 := rfl
                        omega
                      have hay : a₀.val < y.val := Nat.lt_trans ha0_lt_fi1 hcy'
                      have hb_in := (t.noncross x y a₀ b₀ hxy ha0_b0 ha0_in hay).2
                      exact ⟨Nat.lt_trans hxc' hfi1_lt_b0, hb_in⟩
                    · by_cases hc4 : c = b₀
                      · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4] at hcd; cases hcd
                        have hxc' : x.val < b₀.val := hc4 ▸ hxc
                        have hcy' : b₀.val < y.val := hc4 ▸ hcy
                        have ha0_in := t.noncross x y b₀ a₀ hxy htp_b0 hxc' hcy'
                        exact ⟨Nat.lt_trans ha0_in.1 ha0_lt_fi1, Nat.lt_trans hfi1_lt_b0 hcy'⟩
                      · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4] at hcd
                        exact t.noncross x y c d' hxy hcd hxc hcy
      unshaded := fun x y c hxy hxc hcy => by
        refine mt (hu_none_iff c).mp ?_
        dsimp only [u_partner] at hxy
        by_cases hx1 : x = a₀
        · rw [ite_eq_left hx1] at hxy; cases hxy; dsimp [fi] at hxc hcy; omega
        · by_cases hx2 : x = fi
          · rw [ite_eq_right hx1, ite_eq_left hx2] at hxy; cases hxy
            have hxc' : fi.val < c.val := hx2 ▸ hxc
            dsimp [fi] at hxc' hcy; omega
          · by_cases hx3 : x = fi1
            · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_left hx3] at hxy; cases hxy
              have hxc' : fi1.val < c.val := hx3 ▸ hxc
              exact t.unshaded a₀ b₀ c ha0_b0 (Nat.lt_trans ha0_lt_fi1 hxc') hcy
            · by_cases hx4 : x = b₀
              · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3, ite_eq_left hx4] at hxy; cases hxy; omega
              · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3, ite_eq_right hx4] at hxy
                exact t.unshaded x y c hxy hxc hcy
    }
    have hu_def : defectCount u = 1 := by
      have hcongr : ∀ k : Fin (2 * Ly + 1), decide (u.partner k = none) = decide (t.partner k = none) := fun k => by
        by_cases h1 : u.partner k = none
        · have h2 := (hu_none_iff k).mp h1; simp [h1, h2]
        · have h2 : t.partner k ≠ none := fun hn => h1 ((hu_none_iff k).mpr hn)
          simp [h1, h2]
      unfold defectCount
      rw [countP_congr_bool _ (fun k => decide (t.partner k = none)) _ (fun k _ => hcongr k)]
      exact ht_def
    have hu_dpos : defectPosSum u = defectPosSum t := by
      unfold defectPosSum
      refine congrArg natSum (List.map_congr_left fun k _ => ?_)
      dsimp only [defectPosTerm]
      by_cases h1 : u.partner k = none
      · have h2 := (hu_none_iff k).mp h1; rw [h1, h2]
      · cases hpk : u.partner k with
        | none => exact absurd hpk h1
        | some _ =>
          cases htk : t.partner k with
          | none => exact absurd ((hu_none_iff k).mpr htk) h1
          | some _ => rfl
    have hu_span : arcSpanSum u + 2 = arcSpanSum t := by
      unfold arcSpanSum
      let F : Fin (2 * Ly + 1) → Nat := arcSpanTerm u
      let G : Fin (2 * Ly + 1) → Nat := arcSpanTerm t
      have hF_a0 : F a₀ = 0 := by
        have : u.partner a₀ = some fi := by dsimp only [u, u_partner]; rw [ite_eq_left rfl]
        dsimp only [F, arcSpanTerm]; rw [this]; dsimp only; rw [ite_eq_left ha0_lt_fi]; dsimp [fi]; omega
      have hG_a0 : G a₀ = b₀.val - a₀.val - 1 := by
        dsimp only [G, arcSpanTerm]; rw [ha0_b0]; dsimp only; rw [ite_eq_left (Nat.lt_trans ha0_lt_fi hfi_lt_b0)]
      have hF_fi : F fi = 0 := by
        have : u.partner fi = some a₀ := by
          dsimp only [u, u_partner]; rw [ite_eq_right hne_a0_fi.symm, ite_eq_left rfl]
        dsimp only [F, arcSpanTerm]; rw [this]; dsimp only; rw [ite_eq_right (Nat.not_lt_of_gt ha0_lt_fi)]
      have hG_fi : G fi = 0 := by
        dsimp only [G, arcSpanTerm]; rw [htp_fi]; dsimp only; rw [ite_eq_left (by dsimp [fi1]; omega)]; dsimp [fi1]; omega
      have hF_fi1 : F fi1 = b₀.val - fi1.val - 1 := by
        have : u.partner fi1 = some b₀ := by
          dsimp only [u, u_partner]; rw [ite_eq_right hne_a0_fi1.symm, ite_eq_right hne_fi_fi1.symm, ite_eq_left rfl]
        dsimp only [F, arcSpanTerm]; rw [this]; dsimp only; rw [ite_eq_left hfi1_lt_b0]
      have hG_fi1 : G fi1 = 0 := by
        dsimp only [G, arcSpanTerm]; rw [htp_fi1]; dsimp only; rw [ite_eq_right (Nat.not_lt_of_gt (by dsimp [fi1]; omega))]
      have hF_b0 : F b₀ = 0 := by
        have : u.partner b₀ = some fi1 := by
          dsimp only [u, u_partner]
          rw [ite_eq_right hne_a0_b0.symm, ite_eq_right hne_fi_b0.symm, ite_eq_right hne_fi1_b0.symm, ite_eq_left rfl]
        dsimp only [F, arcSpanTerm]; rw [this]; dsimp only; rw [ite_eq_right (Nat.not_lt_of_gt hfi1_lt_b0)]
      have hG_b0 : G b₀ = 0 := by
        dsimp only [G, arcSpanTerm]; rw [htp_b0]; dsimp only; rw [ite_eq_right (Nat.not_lt_of_gt (Nat.lt_trans ha0_lt_fi hfi_lt_b0))]
      have hrest_eq : (List.finRange (2 * Ly + 1)).map (fun k => if k = a₀ then 0 else if k = fi1 then 0 else F k) =
          (List.finRange (2 * Ly + 1)).map (fun k => if k = a₀ then 0 else if k = fi1 then 0 else G k) := by
        refine List.map_congr_left fun k _ => ?_
        by_cases hk1 : k = a₀
        · rw [ite_eq_left hk1, ite_eq_left hk1]
        · rw [ite_eq_right hk1, ite_eq_right hk1]
          by_cases hk3 : k = fi1
          · rw [ite_eq_left hk3, ite_eq_left hk3]
          · rw [ite_eq_right hk3, ite_eq_right hk3]
            by_cases hk2 : k = fi
            · rw [hk2]; exact hF_fi.trans hG_fi.symm
            · by_cases hk4 : k = b₀
              · rw [hk4]; exact hF_b0.trans hG_b0.symm
              · dsimp only [F, G, arcSpanTerm, u, u_partner]
                rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hk3, ite_eq_right hk4]
      have hsum_F := natSum_map_split_two F a₀ fi1 hne_a0_fi1 (List.finRange (2 * Ly + 1))
        (List.nodup_finRange _) (List.mem_finRange _) (List.mem_finRange _)
      have hsum_G := natSum_map_split_two G a₀ fi1 hne_a0_fi1 (List.finRange (2 * Ly + 1))
        (List.nodup_finRange _) (List.mem_finRange _) (List.mem_finRange _)
      have hgoal : natSum ((List.finRange (2 * Ly + 1)).map F) + 2 =
          natSum ((List.finRange (2 * Ly + 1)).map G) := by
        rw [hsum_F, hsum_G, hF_a0, hF_fi1, hG_a0, hG_fi1, hrest_eq]
        have hval_fi1 : fi1.val = a₀.val + 2 := rfl
        omega
      exact hgoal
    have hu_step : (𝟏, t) ∈ tlGenR (R := R) fi.val hi v u := by
      have hu_fi : u.partner fi = some a₀ := by
        dsimp only [u, u_partner]; rw [ite_eq_right hne_a0_fi.symm, ite_eq_left rfl]
      have hu_fi1 : u.partner fi1 = some b₀ := by
        dsimp only [u, u_partner]; rw [ite_eq_right hne_a0_fi1.symm, ite_eq_right hne_fi_fi1.symm, ite_eq_left rfl]
      rw [tlGenR_some_some_ne fi.val hi v u a₀ b₀ hu_fi hu_fi1 hne_a0_fi1]
      have ht_eq : t = rewireTwoArcs u fi a₀ b₀ hi hu_fi hu_fi1 hne_a0_fi1 := by
        apply LinkState.ext; funext k
        dsimp only [rewireTwoArcs, u, u_partner]
        by_cases h1 : k = fi
        · rw [ite_eq_left h1, h1, htp_fi]
        · by_cases h2 : k = fi1
          · rw [ite_eq_right h1, ite_eq_left h2, h2, htp_fi1]
          · by_cases h3 : k = a₀
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, h3, ha0_b0]
            · by_cases h4 : k = b₀
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, h4, htp_b0]
              · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
                    ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
      rw [← ht_eq]; exact List.mem_cons_self
    refine ⟨u, hu_def, ?_, coeffLCR_transferMatR_of_tlGen hv fi.val hi u t hu_step⟩
    omega

theorem flatState_reaches_sector1 {Ly : Nat} {v : R} (hv : 𝟎 ≺ v) :
    ∀ (t : LinkState (2 * Ly + 1)), defectCount t = 1 →
      ∃ k ≤ arcSpanSum t + defectPosSum t, 𝟎 ≺ TMatPowEntry Ly v k t (flatState Ly) := by
  have hv_le : 𝟎 ≼ v := rle_of_lt hv
  have hwell : ∀ K : Nat, ∀ t : LinkState (2 * Ly + 1),
      arcSpanSum t + defectPosSum t = K → defectCount t = 1 →
      ∃ k ≤ K, 𝟎 ≺ TMatPowEntry Ly v k t (flatState Ly) := by
    intro K
    induction K using Nat.strongRecOn with
    | ind K ih =>
      intro t hK ht_def
      by_cases hzero_span : arcSpanSum t = 0
      · have hall_unit := (arcSpanSum_eq_zero_iff t).mp hzero_span
        have hex_def : ∃ d : Fin (2 * Ly + 1), t.partner d = none := by
          have hlen : (defectsList t).length = 1 := by rw [length_defectsList]; exact ht_def
          cases hdl : defectsList t with
          | nil => rw [hdl] at hlen; simp at hlen
          | cons d _ => exact ⟨d, (mem_defectsList t d).mp (by rw [hdl]; exact List.mem_cons_self)⟩
        rcases hex_def with ⟨d, hd_none⟩
        by_cases hd0 : d.val = 0
        · have ht_flat : t = flatState Ly := by
            apply LinkState.ext; funext r
            by_cases hr0 : r.val = 0
            · have hr : r = d := Fin.ext (hr0.trans hd0.symm)
              rw [hr, hd_none, flatState_partner_zero Ly d hd0]
            · have hstep : ∀ (n : Nat) (hn : n < 2 * Ly + 1),
                  (n = 0 → t.partner ⟨n, hn⟩ = none) ∧
                  (∀ (hnz : n ≠ 0) (hodd : n % 2 = 1), t.partner ⟨n, hn⟩ = some ⟨n + 1, by omega⟩) ∧
                  (∀ (hnz : n ≠ 0) (hev : n % 2 = 0), t.partner ⟨n, hn⟩ = some ⟨n - 1, by omega⟩) := by
                intro n; induction n using Nat.strongRecOn with
                | ind n ihn =>
                  intro hn
                  refine ⟨fun hn0 => ?_, ?_, ?_⟩
                  · have hqd : (⟨n, hn⟩ : Fin (2 * Ly + 1)) = d := Fin.ext (hn0.trans hd0.symm)
                    rw [hqd, hd_none]
                  · intro hnz hmod1
                    let q : Fin (2 * Ly + 1) := ⟨n, hn⟩
                    have hq_nz : q.val ≠ 0 := hnz
                    cases hqp : t.partner q with
                    | none => exact absurd (defect_unique_of_eq_one t ht_def hqp hd_none) (fun h => hq_nz (by rw [h, hd0]))
                    | some w =>
                      have hlt_q : q.val ≠ w.val := fun h => t.irrefl q (Fin.ext h ▸ hqp)
                      rcases Nat.lt_trichotomy q.val w.val with hlt1 | heq | hgt1
                      · have h1 := hall_unit q w hqp hlt1
                        exact congrArg some (Fin.ext (by dsimp [q] at h1 ⊢; exact h1))
                      · exact absurd heq hlt_q
                      · have hw_sym := t.symm q w hqp
                        have h1 := hall_unit w q hw_sym hgt1
                        have hw_val : w.val = n - 1 := by dsimp [q] at h1; omega
                        have hihw := ihn w.val (by dsimp [q] at hgt1; exact hgt1) w.isLt
                        by_cases hw0 : w.val = 0
                        · have hwn := hihw.1 hw0
                          have hw_eq : w = ⟨w.val, w.isLt⟩ := Fin.ext rfl
                          rw [hw_eq, hwn] at hw_sym; cases hw_sym
                        · have hw_ev : w.val % 2 = 0 := by omega
                          have hwe := hihw.2.2 hw0 hw_ev
                          have hw_eq : w = ⟨w.val, w.isLt⟩ := Fin.ext rfl
                          rw [hw_eq, hwe] at hw_sym
                          have hval_eq := congrArg Fin.val (Option.some.inj hw_sym)
                          dsimp [q] at hval_eq; omega
                  · intro hnz hmod0
                    have hm_val : n - 1 < n := by omega
                    have hm_lt : n - 1 < 2 * Ly + 1 := by omega
                    have hprev := ihn (n - 1) hm_val hm_lt
                    have hprev_odd := hprev.2.1 (by omega) (by omega)
                    have hsym := t.symm ⟨n - 1, hm_lt⟩ _ hprev_odd
                    have hq_eq : (⟨n, hn⟩ : Fin (2 * Ly + 1)) = ⟨(n - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hq_eq, hsym]
              have hq := hstep r.val r.isLt
              have hreq : r = ⟨r.val, r.isLt⟩ := Fin.ext rfl
              by_cases hmod : r.val % 2 = 1
              · rw [flatState_partner_odd Ly r hr0 hmod]
                exact (congrArg t.partner hreq).trans (hq.2.1 hr0 hmod)
              · have hev : r.val % 2 = 0 := by omega
                rw [flatState_partner_even Ly r hr0 hmod]
                exact (congrArg t.partner hreq).trans (hq.2.2 hr0 hev)
          refine ⟨0, Nat.zero_le _, ?_⟩
          rw [ht_flat]; simp [TMatPowEntry, iter, coeffLCR, evalLCR, OrdCommRing.one_mul, radd_zero, OrdCommRing.zero_lt_one]
        · have hd_pos : 0 < d.val := by omega
          rcases flatState_step_defect_shift hv_le t ht_def hall_unit d hd_none hd_pos with ⟨u, hu_def, hu_lt, hu_step⟩
          rcases ih (arcSpanSum u + defectPosSum u) (hK ▸ hu_lt) u rfl hu_def with ⟨k, hk_le, hk_pos⟩
          exact ⟨k + 1, by omega, TMatPowEntry_succ_of_pos hv_le k (flatState Ly) u t hk_pos hu_step⟩
      · have hne_arcs : ∃ a b : Fin (2 * Ly + 1), t.partner a = some b ∧ a.val + 1 < b.val := by
          have hnot : ¬ ∀ a b : Fin (2 * Ly + 1), t.partner a = some b → a.val < b.val → b.val = a.val + 1 :=
            fun h => hzero_span ((arcSpanSum_eq_zero_iff t).mpr h)
          apply Classical.byContradiction
          intro hno
          apply hnot
          intro a b hab hlt
          exact Classical.byContradiction fun hne => hno ⟨a, b, hab, by omega⟩
        rcases flatState_step_un_nest hv_le t ht_def hne_arcs with ⟨u, hu_def, hu_lt, hu_step⟩
        rcases ih (arcSpanSum u + defectPosSum u) (hK ▸ hu_lt) u rfl hu_def with ⟨k, hk_le, hk_pos⟩
        exact ⟨k + 1, by omega, TMatPowEntry_succ_of_pos hv_le k (flatState Ly) u t hk_pos hu_step⟩
  exact fun t ht => hwell (arcSpanSum t + defectPosSum t) t rfl ht

private theorem TMatPowEntry_add {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m₁ m₂ : Nat) (s u t : LinkState (2 * Ly + 1))
    (h1 : 𝟎 ≺ TMatPowEntry Ly v m₁ u s) (h2 : 𝟎 ≺ TMatPowEntry Ly v m₂ t u) :
    𝟎 ≺ TMatPowEntry Ly v (m₂ + m₁) t s := by
  unfold TMatPowEntry coeffLCR at h2 ⊢
  rw [iter_add, evalLCR_transferMatR_pow_bind]
  have hnn : NonnegLCR (iter (transferMatR Ly v) m₁ [(𝟏, s)]) :=
    nonnegLCR_transferMatR_pow hv m₁ (fun p hp => by
      cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)
  rcases coeffLCR_exists_pos_mem hnn h1 with ⟨c, hcmem, hc0⟩
  have hf : ∀ r : LinkState (2 * Ly + 1), 𝟎 ≼ (if r = t then (𝟏 : R) else 𝟎) := fun r => by
    by_cases h : r = t <;> simp [h, rle_of_lt OrdCommRing.zero_lt_one, OrdCommRing.le_refl]
  have h0 : ∀ z : LCR R (2 * Ly + 1), evalLCR (fun _ => (𝟎 : R)) z = 𝟎 := by
    intro z; induction z with
    | nil => rfl | cons hd tl ih => rcases hd with ⟨a, _⟩; simp [evalLCR, rmul_zero, OrdCommRing.zero_add, ih]
  calc (𝟎 : R) = evalLCR (fun _ => 𝟎) (iter (transferMatR Ly v) m₁ [(𝟏, s)]) := (h0 _).symm
    _ ≺ evalLCR (fun r => evalLCR (fun q => if q = t then 𝟏 else 𝟎)
          (iter (transferMatR Ly v) m₂ [(𝟏, r)])) (iter (transferMatR Ly v) m₁ [(𝟏, s)]) :=
        evalLCR_lt_of_exists_pos hnn
          (fun p _ => evalLCR_nonneg (fun q _ => hf q.2)
            (nonnegLCR_transferMatR_pow hv m₂ (fun q hq => by
              cases hq with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)))
          ⟨(c, u), hcmem, hc0, h2⟩

theorem transfer_sector1_primitive {Ly : Nat} {v : R} (hv : 𝟎 ≺ v)
    (s t : LinkState (2 * Ly + 1)) (hs : defectCount s = 1) (ht : defectCount t = 1) :
    𝟎 ≺ TMatPowEntry Ly v ((2 * Ly + 1) * (2 * Ly + 1) + 2) t s := by
  have hv_le : 𝟎 ≼ v := rle_of_lt hv
  have h1 : 𝟎 ≺ TMatPowEntry Ly v 1 (flatState Ly) s := sector1_reaches_flatState hv s hs
  rcases flatState_reaches_sector1 hv t ht with ⟨k, hk_le, hk_pos⟩
  have hbound : k + 1 ≤ (2 * Ly + 1) * (2 * Ly + 1) + 2 := by
    have := arcSpanSum_add_defectPosSum_le Ly t; omega
  exact TMatPowEntry_mono_le hv_le s t (k + 1) ((2 * Ly + 1) * (2 * Ly + 1) + 2) hbound
    (TMatPowEntry_add hv_le 1 k s (flatState Ly) t h1 hk_pos)

-- Part 8D: Positive-Real Spectral Theorems over C(R) (ALL Ly ≥ 1)

private theorem rmul_lt_mul_of_pos_right {a b c : R} (h : a ≺ b) (hc : 𝟎 ≺ c) : a ⊗ c ≺ b ⊗ c := by
  rw [OrdCommRing.mul_comm a c, OrdCommRing.mul_comm b c]
  exact rmul_lt_mul_of_pos_left h hc

private theorem radd_self_inj {a b : R} (h : a ⊞ a = b ⊞ b) : a = b := by
  rcases OrdCommRing.le_total a b with hab | hba
  · by_cases heq : a = b
    · exact heq
    · have hlt : a ≺ b := (OrdCommRing.lt_iff_le_not_le a b).mpr ⟨hab, fun h2 => heq (OrdCommRing.le_antisymm _ _ hab h2)⟩
      have h2 := rlt_trans (radd_lt_add_right a hlt) (radd_lt_add_left b hlt)
      rw [h] at h2
      exact absurd h2 (rlt_irrefl _)
  · by_cases heq : b = a
    · exact heq.symm
    · have hlt : b ≺ a := (OrdCommRing.lt_iff_le_not_le b a).mpr ⟨hba, fun h2 => heq (OrdCommRing.le_antisymm _ _ hba h2)⟩
      have h2 := rlt_trans (radd_lt_add_right b hlt) (radd_lt_add_left a hlt)
      rw [← h] at h2
      exact absurd h2 (rlt_irrefl _)

private theorem rmul_pos_cancel_le {a b c : R} (hc : 𝟎 ≺ c) (h : c ⊗ a ≼ c ⊗ b) : a ≼ b := by
  rcases OrdCommRing.le_total a b with ok | bad
  · exact ok
  · by_cases heq : a = b
    · rw [heq]; exact OrdCommRing.le_refl _
    · have hlt : b ≺ a := (OrdCommRing.lt_iff_le_not_le b a).mpr ⟨bad, fun h2 => heq (OrdCommRing.le_antisymm _ _ h2 bad)⟩
      exact absurd (rlt_of_le_of_lt h (rmul_lt_mul_of_pos_left hlt hc)) (rlt_irrefl _)

private theorem rmul_pos_cancel_lt {a b c : R} (hc : 𝟎 ≺ c) (h : c ⊗ a ≺ c ⊗ b) : a ≺ b := by
  rcases OrdCommRing.le_total b a with hba | hab
  · exact absurd (rlt_of_lt_of_le h (rmul_le_mul_of_nonneg_left hba (rle_of_lt hc))) (rlt_irrefl _)
  · rw [OrdCommRing.lt_iff_le_not_le]
    refine ⟨hab, fun hba => absurd (rlt_of_lt_of_le h (rmul_le_mul_of_nonneg_left hba (rle_of_lt hc))) (rlt_irrefl _)⟩

private theorem rmul_pos_cancel_eq {a b c : R} (hc : 𝟎 ≺ c) (h : c ⊗ a = c ⊗ b) : a = b :=
  OrdCommRing.le_antisymm _ _
    (rmul_pos_cancel_le hc (by rw [h]; exact OrdCommRing.le_refl _))
    (rmul_pos_cancel_le hc (by rw [h]; exact OrdCommRing.le_refl _))

private theorem rle_of_sq_le_sq {a b : R} (_ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) (h : a ⊗ a ≼ b ⊗ b) : a ≼ b := by
  rcases OrdCommRing.le_total a b with ok | bad
  · exact ok
  · by_cases heq : a = b
    · rw [heq]; exact OrdCommRing.le_refl _
    · have hlt : b ≺ a := (OrdCommRing.lt_iff_le_not_le b a).mpr ⟨bad, fun h2 => heq (OrdCommRing.le_antisymm _ _ h2 bad)⟩
      have ha_pos : 𝟎 ≺ a := rlt_of_le_of_lt hb hlt
      have h1 : b ⊗ b ≼ a ⊗ b := rmul_le_mul_of_nonneg_right (rle_of_lt hlt) hb
      have h2 : a ⊗ b ≺ a ⊗ a := rmul_lt_mul_of_pos_left hlt ha_pos
      exact absurd (rlt_of_le_of_lt h (rlt_of_le_of_lt h1 h2)) (rlt_irrefl _)

private theorem rpow_mono_le {a b : R} (ha : 𝟎 ≼ a) (hab : a ≼ b) : ∀ n, rpow a n ≼ rpow b n
  | 0 => OrdCommRing.le_refl 𝟏
  | n + 1 => by
    have hb : 𝟎 ≼ b := OrdCommRing.le_trans _ _ _ ha hab
    have ih := rpow_mono_le ha hab n
    unfold rpow
    have h1 := rmul_le_mul_of_nonneg_right ih ha
    have h2 := rmul_le_mul_of_nonneg_left hab (rpow_nonneg hb n)
    exact OrdCommRing.le_trans _ _ _ h1 h2

private theorem rpow_lt_imp_lt {a b : R} (_ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b)
    {m : Nat} (h : rpow a m ≺ rpow b m) : a ≺ b := by
  rcases OrdCommRing.le_total a b with hab | hba
  · rw [OrdCommRing.lt_iff_le_not_le]
    refine ⟨hab, fun hba => absurd (rlt_of_lt_of_le h (rpow_mono_le hb hba m)) (rlt_irrefl _)⟩
  · exact absurd (rlt_of_lt_of_le h (rpow_mono_le hb hba m)) (rlt_irrefl _)

private theorem rsumList_shift (ll : List R) (init : R) :
    ll.foldl OrdCommRing.add init = init ⊞ rsumList ll := by
  induction ll generalizing init with
  | nil => unfold rsumList; simp [radd_zero]
  | cons a tl ih =>
    unfold rsumList
    simp only [List.foldl_cons, OrdCommRing.zero_add]
    rw [ih (init ⊞ a), ih a, OrdCommRing.add_assoc]

private theorem rsumList_cons (a : R) (tl : List R) :
    rsumList (a :: tl) = a ⊞ rsumList tl := by
  unfold rsumList
  simp only [List.foldl_cons, OrdCommRing.zero_add]
  exact rsumList_shift tl a

private theorem rsumList_nonneg {α : Type} (f : α → R) (l : List α) (h : ∀ a ∈ l, 𝟎 ≼ f a) :
    𝟎 ≼ rsumList (l.map f) := by
  induction l with
  | nil => unfold rsumList; exact OrdCommRing.le_refl 𝟎
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons]
    exact radd_nonneg (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem rsumList_le_of_le {α : Type} (f g : α → R) (l : List α) (h : ∀ a ∈ l, f a ≼ g a) :
    rsumList (l.map f) ≼ rsumList (l.map g) := by
  induction l with
  | nil => exact OrdCommRing.le_refl 𝟎
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons]
    have h1 := radd_le_add_right (rsumList (tl.map f)) (h a List.mem_cons_self)
    have h2 := OrdCommRing.add_le_add_left _ _ (g a) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact OrdCommRing.le_trans _ _ _ h1 h2

private theorem rsumList_lt_of_exists_lt {α : Type} (f g : α → R) (l : List α)
    (hle : ∀ a ∈ l, f a ≼ g a) (hex : ∃ a ∈ l, f a ≺ g a) :
    rsumList (l.map f) ≺ rsumList (l.map g) := by
  induction l with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons]
    rcases hex with ⟨x, hxmem, hxlt⟩
    cases hxmem with
    | head =>
      have h1 := radd_lt_add_right (rsumList (tl.map f)) hxlt
      have h2 := OrdCommRing.add_le_add_left _ _ (g a)
        (rsumList_le_of_le f g tl fun y hy => hle y (List.mem_cons_of_mem _ hy))
      exact rlt_of_lt_of_le h1 h2
    | tail _ hxtl =>
      have h1 := radd_le_add_right (rsumList (tl.map f)) (hle a List.mem_cons_self)
      have h2 := radd_lt_add_left (g a) (ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) ⟨x, hxtl, hxlt⟩)
      exact rlt_of_le_of_lt h1 h2

private theorem rsumList_scale_left {α : Type} (c : R) (f : α → R) (l : List α) :
    rsumList (l.map (fun a => c ⊗ f a)) = c ⊗ rsumList (l.map f) := by
  induction l with
  | nil => unfold rsumList; simp [rmul_zero]
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons, ih, OrdCommRing.left_distrib]

private theorem rsumList_scale_right {α : Type} (c : R) (f : α → R) (l : List α) :
    rsumList (l.map (fun a => f a ⊗ c)) = rsumList (l.map f) ⊗ c := by
  induction l with
  | nil => unfold rsumList; simp [rzero_mul]
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons, ih, rright_distrib]

private theorem rsumList_add {α : Type} (f g : α → R) (l : List α) :
    rsumList (l.map (fun a => f a ⊞ g a)) = rsumList (l.map f) ⊞ rsumList (l.map g) := by
  induction l with
  | nil => unfold rsumList; simp [radd_zero]
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons, ih]
    let A := f a; let B := g a; let C := rsumList (tl.map f); let D := rsumList (tl.map g)
    calc (A ⊞ B) ⊞ (C ⊞ D)
        = A ⊞ (B ⊞ (C ⊞ D)) := OrdCommRing.add_assoc _ _ _
      _ = A ⊞ ((B ⊞ C) ⊞ D) := by rw [← OrdCommRing.add_assoc B C D]
      _ = A ⊞ ((C ⊞ B) ⊞ D) := by rw [OrdCommRing.add_comm B C]
      _ = A ⊞ (C ⊞ (B ⊞ D)) := by rw [OrdCommRing.add_assoc C B D]
      _ = (A ⊞ C) ⊞ (B ⊞ D) := (OrdCommRing.add_assoc _ _ _).symm

private theorem rsumList_zero_of_all_zero {α : Type} (f : α → R) (l : List α) (h : ∀ a ∈ l, f a = 𝟎) :
    rsumList (l.map f) = 𝟎 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons, h a List.mem_cons_self, OrdCommRing.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem rsumList_eq_zero_of_all_nonneg {α : Type} (f : α → R) (l : List α)
    (hnn : ∀ a ∈ l, 𝟎 ≼ f a) (hz : rsumList (l.map f) = 𝟎) : ∀ a ∈ l, f a = 𝟎 := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons a tl ih =>
    simp only [List.map_cons, rsumList_cons] at hz
    have ha0 := hnn a List.mem_cons_self
    have htl0 := rsumList_nonneg f tl (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
    have ha_le : f a ≼ 𝟎 := by
      have h1 := OrdCommRing.add_le_add_left _ _ (f a) htl0
      rw [radd_zero, hz] at h1
      exact h1
    have ha_eq : f a = 𝟎 := OrdCommRing.le_antisymm _ _ ha_le ha0
    rw [ha_eq, OrdCommRing.zero_add] at hz
    intro x hx
    cases hx with
    | head => exact ha_eq
    | tail _ hxtl => exact ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hz x hxtl

private theorem exists_ratio_max {α : Type} (l : List α) (hne : l ≠ []) (a b : α → R)
    (ha : ∀ t ∈ l, 𝟎 ≼ a t) (hb : ∀ t ∈ l, 𝟎 ≺ b t) :
    ∃ s₀ ∈ l, ∀ t ∈ l, a t ⊗ b s₀ ≼ a s₀ ⊗ b t := by
  induction l with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    cases tl with
    | nil =>
      refine ⟨hd, List.mem_cons_self, fun t ht => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rw [ht]; exact OrdCommRing.le_refl _
    | cons x rest =>
      have htl_ne : x :: rest ≠ [] := List.cons_ne_nil _ _
      rcases ih htl_ne (fun t ht => ha t (List.mem_cons_of_mem _ ht))
          (fun t ht => hb t (List.mem_cons_of_mem _ ht)) with ⟨s₁, hs1_mem, hs1_max⟩
      rcases OrdCommRing.le_total (a hd ⊗ b s₁) (a s₁ ⊗ b hd) with hle | hge
      · refine ⟨s₁, List.mem_cons_of_mem _ hs1_mem, fun t ht => ?_⟩
        cases ht with
        | head => exact hle
        | tail _ htl => exact hs1_max t htl
      · refine ⟨hd, List.mem_cons_self, fun t ht => ?_⟩
        cases ht with
        | head => exact OrdCommRing.le_refl _
        | tail _ htl =>
          have hbs1 : 𝟎 ≺ b s₁ := hb s₁ (List.mem_cons_of_mem _ hs1_mem)
          have hbhd : 𝟎 ≺ b hd := hb hd List.mem_cons_self
          have h1 := rmul_le_mul_of_nonneg_right (hs1_max t htl) (rle_of_lt hbhd)
          have h2 := rmul_le_mul_of_nonneg_right hge (rle_of_lt (hb t (List.mem_cons_of_mem _ htl)))
          have hswap1 : (a t ⊗ b hd) ⊗ b s₁ = (a t ⊗ b s₁) ⊗ b hd := by
            rw [OrdCommRing.mul_assoc, OrdCommRing.mul_comm (b hd) (b s₁), ← OrdCommRing.mul_assoc]
          have hswap2 : (a s₁ ⊗ b t) ⊗ b hd = (a s₁ ⊗ b hd) ⊗ b t := by
            rw [OrdCommRing.mul_assoc, OrdCommRing.mul_comm (b t) (b hd), ← OrdCommRing.mul_assoc]
          have hswap3 : (a hd ⊗ b s₁) ⊗ b t = (a hd ⊗ b t) ⊗ b s₁ := by
            rw [OrdCommRing.mul_assoc, OrdCommRing.mul_comm (b s₁) (b t), ← OrdCommRing.mul_assoc]
          have hmul : (a t ⊗ b hd) ⊗ b s₁ ≼ (a hd ⊗ b t) ⊗ b s₁ := by
            rw [hswap1, ← hswap3]
            exact OrdCommRing.le_trans _ _ _ h1 (by rw [hswap2]; exact h2)
          rw [OrdCommRing.mul_comm _ (b s₁), OrdCommRing.mul_comm _ (b s₁)] at hmul
          exact rmul_pos_cancel_le hbs1 hmul

def csmul (c : R) (z : Cpx R) : Cpx R := ⟨c ⊗ z.re, c ⊗ z.im⟩

private theorem cmul_comm (a b : Cpx R) : cmul a b = cmul b a := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
  unfold cmul
  congr 1
  · rw [OrdCommRing.mul_comm ax bx, OrdCommRing.mul_comm ay by']
  · rw [OrdCommRing.mul_comm ax by', OrdCommRing.mul_comm ay bx, OrdCommRing.add_comm]

private theorem cmul_assoc (a b c : Cpx R) : cmul (cmul a b) c = cmul a (cmul b c) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩; rcases c with ⟨cx, cy⟩
  unfold cmul rsub
  congr 1
  · dsimp only
    have hLHS : ((ax ⊗ bx ⊞ ⊖(ay ⊗ by')) ⊗ cx) ⊞ ⊖(((ax ⊗ by' ⊞ ay ⊗ bx) ⊗ cy)) =
        (ax ⊗ (bx ⊗ cx) ⊞ ⊖(ay ⊗ (by' ⊗ cx))) ⊞ ((⊖(ax ⊗ (by' ⊗ cy))) ⊞ ⊖(ay ⊗ (bx ⊗ cy))) := by
      rw [rright_distrib, rneg_mul, rright_distrib, rneg_add,
          OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc]
    have hRHS : (ax ⊗ ((bx ⊗ cx) ⊞ ⊖(by' ⊗ cy))) ⊞ ⊖(ay ⊗ ((bx ⊗ cy) ⊞ (by' ⊗ cx))) =
        (ax ⊗ (bx ⊗ cx) ⊞ ⊖(ax ⊗ (by' ⊗ cy))) ⊞ ((⊖(ay ⊗ (bx ⊗ cy))) ⊞ ⊖(ay ⊗ (by' ⊗ cx))) := by
      rw [OrdCommRing.left_distrib, rmul_neg, OrdCommRing.left_distrib, rneg_add]
    rw [hLHS, hRHS]
    let p1 := ax ⊗ (bx ⊗ cx); let p2 := ay ⊗ (by' ⊗ cx); let p3 := ax ⊗ (by' ⊗ cy); let p4 := ay ⊗ (bx ⊗ cy)
    calc (p1 ⊞ (⊖p2)) ⊞ ((⊖p3) ⊞ (⊖p4))
        = p1 ⊞ ((⊖p2) ⊞ ((⊖p3) ⊞ (⊖p4))) := OrdCommRing.add_assoc _ _ _
      _ = p1 ⊞ (((⊖p2) ⊞ (⊖p3)) ⊞ (⊖p4)) := by rw [← OrdCommRing.add_assoc (⊖p2)]
      _ = p1 ⊞ (((⊖p3) ⊞ (⊖p2)) ⊞ (⊖p4)) := by rw [OrdCommRing.add_comm (⊖p2) (⊖p3)]
      _ = p1 ⊞ ((⊖p3) ⊞ ((⊖p2) ⊞ (⊖p4))) := by rw [OrdCommRing.add_assoc (⊖p3)]
      _ = p1 ⊞ ((⊖p3) ⊞ ((⊖p4) ⊞ (⊖p2))) := by rw [OrdCommRing.add_comm (⊖p2) (⊖p4)]
      _ = (p1 ⊞ (⊖p3)) ⊞ ((⊖p4) ⊞ (⊖p2)) := (OrdCommRing.add_assoc _ _ _).symm
  · dsimp only
    have hLHS : ((ax ⊗ bx ⊞ ⊖(ay ⊗ by')) ⊗ cy) ⊞ ((ax ⊗ by' ⊞ ay ⊗ bx) ⊗ cx) =
        (ax ⊗ (bx ⊗ cy) ⊞ ⊖(ay ⊗ (by' ⊗ cy))) ⊞ (ax ⊗ (by' ⊗ cx) ⊞ ay ⊗ (bx ⊗ cx)) := by
      rw [rright_distrib, rneg_mul, rright_distrib,
          OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc]
    have hRHS : (ax ⊗ ((bx ⊗ cy) ⊞ (by' ⊗ cx))) ⊞ (ay ⊗ ((bx ⊗ cx) ⊞ ⊖(by' ⊗ cy))) =
        (ax ⊗ (bx ⊗ cy) ⊞ ax ⊗ (by' ⊗ cx)) ⊞ (ay ⊗ (bx ⊗ cx) ⊞ ⊖(ay ⊗ (by' ⊗ cy))) := by
      rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib, rmul_neg]
    rw [hLHS, hRHS]
    let q1 := ax ⊗ (bx ⊗ cy); let q2 := ay ⊗ (by' ⊗ cy); let q3 := ax ⊗ (by' ⊗ cx); let q4 := ay ⊗ (bx ⊗ cx)
    calc (q1 ⊞ (⊖q2)) ⊞ (q3 ⊞ q4)
        = q1 ⊞ ((⊖q2) ⊞ (q3 ⊞ q4)) := OrdCommRing.add_assoc _ _ _
      _ = q1 ⊞ (((⊖q2) ⊞ q3) ⊞ q4) := by rw [← OrdCommRing.add_assoc (⊖q2)]
      _ = q1 ⊞ ((q3 ⊞ (⊖q2)) ⊞ q4) := by rw [OrdCommRing.add_comm (⊖q2) q3]
      _ = q1 ⊞ (q3 ⊞ ((⊖q2) ⊞ q4)) := by rw [OrdCommRing.add_assoc q3]
      _ = q1 ⊞ (q3 ⊞ (q4 ⊞ (⊖q2))) := by rw [OrdCommRing.add_comm (⊖q2) q4]
      _ = (q1 ⊞ q3) ⊞ (q4 ⊞ (⊖q2)) := (OrdCommRing.add_assoc _ _ _).symm

private theorem cmul_cadd (a b c : Cpx R) : cmul a (cadd b c) = cadd (cmul a b) (cmul a c) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩; rcases c with ⟨cx, cy⟩
  unfold cmul cadd rsub
  congr 1
  · rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib, rneg_add]
    let p1 := ax ⊗ bx; let p2 := ax ⊗ cx; let p3 := ay ⊗ by'; let p4 := ay ⊗ cy
    calc (p1 ⊞ p2) ⊞ ((⊖p3) ⊞ (⊖p4))
        = p1 ⊞ (p2 ⊞ ((⊖p3) ⊞ (⊖p4))) := OrdCommRing.add_assoc _ _ _
      _ = p1 ⊞ ((⊖p3) ⊞ (p2 ⊞ (⊖p4))) := by
            congr 1; rw [← OrdCommRing.add_assoc p2, OrdCommRing.add_comm p2 (⊖p3), OrdCommRing.add_assoc]
      _ = (p1 ⊞ (⊖p3)) ⊞ (p2 ⊞ (⊖p4)) := (OrdCommRing.add_assoc _ _ _).symm
  · rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    let q1 := ax ⊗ by'; let q2 := ax ⊗ cy; let q3 := ay ⊗ bx; let q4 := ay ⊗ cx
    calc (q1 ⊞ q2) ⊞ (q3 ⊞ q4)
        = q1 ⊞ (q2 ⊞ (q3 ⊞ q4)) := OrdCommRing.add_assoc _ _ _
      _ = q1 ⊞ (q3 ⊞ (q2 ⊞ q4)) := by
            congr 1; rw [← OrdCommRing.add_assoc q2, OrdCommRing.add_comm q2 q3, OrdCommRing.add_assoc]
      _ = (q1 ⊞ q3) ⊞ (q2 ⊞ q4) := (OrdCommRing.add_assoc _ _ _).symm

private theorem csmul_eq_cmul (c : R) (z : Cpx R) : csmul c z = cmul ⟨c, 𝟎⟩ z := by
  rcases z with ⟨x, y⟩; unfold csmul cmul rsub
  simp [rzero_mul, rneg_zero, radd_zero]

private theorem csmul_cadd (c : R) (z w : Cpx R) :
    csmul c (cadd z w) = cadd (csmul c z) (csmul c w) := by
  rw [csmul_eq_cmul, csmul_eq_cmul, csmul_eq_cmul, cmul_cadd]

private theorem csmul_assoc (a b : R) (z : Cpx R) : csmul (a ⊗ b) z = csmul a (csmul b z) := by
  rcases z with ⟨x, y⟩; unfold csmul; simp [OrdCommRing.mul_assoc]

private theorem cmul_csmul_right (z : Cpx R) (c : R) (w : Cpx R) :
    cmul z (csmul c w) = csmul c (cmul z w) := by
  rw [csmul_eq_cmul, csmul_eq_cmul, ← cmul_assoc, cmul_comm z ⟨c, 𝟎⟩, cmul_assoc]

private theorem csmul_zero_right (c : R) : csmul c (czero : Cpx R) = czero := by
  unfold csmul czero; simp [rmul_zero]

private theorem csmul_zero_left (z : Cpx R) : csmul (𝟎 : R) z = czero := by
  unfold csmul czero; simp [rzero_mul]

private theorem csmul_cancel_left_of_pos {c : R} (hc : 𝟎 ≺ c) {z w : Cpx R}
    (h : csmul c z = csmul c w) : z = w := by
  rcases z with ⟨zx, zy⟩; rcases w with ⟨wx, wy⟩
  unfold csmul at h
  have hre : c ⊗ zx = c ⊗ wx := congrArg Cpx.re h
  have him : c ⊗ zy = c ⊗ wy := congrArg Cpx.im h
  rw [rmul_pos_cancel_eq hc hre, rmul_pos_cancel_eq hc him]

private theorem cpxBound_csmul {c : R} (hc : 𝟎 ≼ c) {z : Cpx R} {r : R} (hz : CpxBound z r) :
    CpxBound (csmul c z) (c ⊗ r) := by
  rw [csmul_eq_cmul]
  have hc_bnd : CpxBound (⟨c, 𝟎⟩ : Cpx R) c :=
    ⟨hc, by unfold cnormSq; simp [rmul_zero, radd_zero, OrdCommRing.le_refl]⟩
  exact cpxBound_mul hc_bnd hz

private theorem csumList_shift (ll : List (Cpx R)) (init : Cpx R) :
    ll.foldl cadd init = cadd init (csumList ll) := by
  induction ll generalizing init with
  | nil => unfold csumList; simp [cadd_zero]
  | cons a tl ih =>
    unfold csumList
    simp only [List.foldl_cons, czero_add]
    rw [ih (cadd init a), ih a, cadd_assoc]

private theorem csumList_cons (a : Cpx R) (tl : List (Cpx R)) :
    csumList (a :: tl) = cadd a (csumList tl) := by
  unfold csumList
  simp only [List.foldl_cons, czero_add]
  exact csumList_shift tl a

private theorem csumList_zero_of_all_zero {α : Type} (f : α → Cpx R) (l : List α)
    (h : ∀ a ∈ l, f a = czero) : csumList (l.map f) = czero := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, csumList_cons, h a List.mem_cons_self, czero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem csumList_cadd {α : Type} (f g : α → Cpx R) (l : List α) :
    csumList (l.map (fun a => cadd (f a) (g a))) = cadd (csumList (l.map f)) (csumList (l.map g)) := by
  induction l with
  | nil => unfold csumList; simp [cadd_zero]
  | cons a tl ih =>
    simp only [List.map_cons, csumList_cons, ih]
    let A := f a; let B := g a; let C := csumList (tl.map f); let D := csumList (tl.map g)
    calc cadd (cadd A B) (cadd C D)
        = cadd A (cadd B (cadd C D)) := cadd_assoc _ _ _
      _ = cadd A (cadd (cadd B C) D) := by rw [← cadd_assoc B C D]
      _ = cadd A (cadd (cadd C B) D) := by rw [cadd_comm B C]
      _ = cadd A (cadd C (cadd B D)) := by rw [cadd_assoc C B D]
      _ = cadd (cadd A C) (cadd B D) := (cadd_assoc _ _ _).symm

private theorem csumList_swap {α β : Type} (f : α → β → Cpx R) (l₁ : List α) (l₂ : List β) :
    csumList (l₁.map (fun a => csumList (l₂.map (fun b => f a b)))) =
      csumList (l₂.map (fun b => csumList (l₁.map (fun a => f a b)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, csumList]
    symm; exact csumList_zero_of_all_zero _ l₂ (fun _ _ => rfl)
  | cons a tl ih =>
    simp only [List.map_cons, csumList_cons, ih, csumList_cadd]

private theorem csmul_csumList {α : Type} (c : R) (f : α → Cpx R) (l : List α) :
    csmul c (csumList (l.map f)) = csumList (l.map (fun a => csmul c (f a))) := by
  induction l with
  | nil => exact csmul_zero_right c
  | cons a tl ih => simp only [List.map_cons, csumList_cons, csmul_cadd, ih]

private theorem cmul_csumList {α : Type} (z : Cpx R) (f : α → Cpx R) (l : List α) :
    cmul z (csumList (l.map f)) = csumList (l.map (fun a => cmul z (f a))) := by
  induction l with
  | nil => exact cmul_zero z
  | cons a tl ih => simp only [List.map_cons, csumList_cons, cmul_cadd, ih]

private theorem csumList_csmul_const {α : Type} (g : α → R) (z : Cpx R) (l : List α) :
    csumList (l.map (fun a => csmul (g a) z)) = csmul (rsumList (l.map g)) z := by
  induction l with
  | nil => symm; exact csmul_zero_left z
  | cons a tl ih =>
    simp only [List.map_cons, csumList_cons, rsumList_cons, ih]
    rcases z with ⟨zx, zy⟩
    unfold csmul cadd
    simp [rright_distrib]

private theorem cnormSq_cadd (z₁ z₂ : Cpx R) :
    cnormSq (cadd z₁ z₂) =
      (cnormSq z₁ ⊞ cnormSq z₂) ⊞ (((z₁.re ⊗ z₂.re) ⊞ (z₁.im ⊗ z₂.im)) ⊞ ((z₁.re ⊗ z₂.re) ⊞ (z₁.im ⊗ z₂.im))) := by
  rcases z₁ with ⟨x₁, y₁⟩; rcases z₂ with ⟨x₂, y₂⟩
  unfold cnormSq cadd
  simp only []
  have hsq : ∀ a b : R, (a ⊞ b) ⊗ (a ⊞ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((a ⊗ b) ⊞ (a ⊗ b)) := fun a b => by
    rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.mul_comm b a]
    calc ((a ⊗ a) ⊞ (a ⊗ b)) ⊞ ((a ⊗ b) ⊞ (b ⊗ b))
        = (a ⊗ a) ⊞ ((a ⊗ b) ⊞ ((a ⊗ b) ⊞ (b ⊗ b))) := OrdCommRing.add_assoc _ _ _
      _ = (a ⊗ a) ⊞ (((a ⊗ b) ⊞ (a ⊗ b)) ⊞ (b ⊗ b)) := by rw [OrdCommRing.add_assoc (a ⊗ b)]
      _ = (a ⊗ a) ⊞ ((b ⊗ b) ⊞ ((a ⊗ b) ⊞ (a ⊗ b))) := by rw [OrdCommRing.add_comm ((a ⊗ b) ⊞ (a ⊗ b))]
      _ = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((a ⊗ b) ⊞ (a ⊗ b)) := (OrdCommRing.add_assoc _ _ _).symm
  rw [hsq x₁ x₂, hsq y₁ y₂]
  let xx := (x₁ ⊗ x₁) ⊞ (x₂ ⊗ x₂); let yy := (y₁ ⊗ y₁) ⊞ (y₂ ⊗ y₂)
  let dx := x₁ ⊗ x₂; let dy := y₁ ⊗ y₂
  have hlhs : (xx ⊞ (dx ⊞ dx)) ⊞ (yy ⊞ (dy ⊞ dy)) = (xx ⊞ yy) ⊞ ((dx ⊞ dy) ⊞ (dx ⊞ dy)) := by
    calc (xx ⊞ (dx ⊞ dx)) ⊞ (yy ⊞ (dy ⊞ dy))
        = xx ⊞ ((dx ⊞ dx) ⊞ (yy ⊞ (dy ⊞ dy))) := OrdCommRing.add_assoc _ _ _
      _ = xx ⊞ (yy ⊞ ((dx ⊞ dx) ⊞ (dy ⊞ dy))) := by
            congr 1; rw [← OrdCommRing.add_assoc (dx ⊞ dx), OrdCommRing.add_comm (dx ⊞ dx) yy, OrdCommRing.add_assoc]
      _ = (xx ⊞ yy) ⊞ ((dx ⊞ dx) ⊞ (dy ⊞ dy)) := (OrdCommRing.add_assoc _ _ _).symm
      _ = (xx ⊞ yy) ⊞ ((dx ⊞ dy) ⊞ (dx ⊞ dy)) := by
            congr 1
            calc (dx ⊞ dx) ⊞ (dy ⊞ dy)
                = dx ⊞ (dx ⊞ (dy ⊞ dy)) := OrdCommRing.add_assoc _ _ _
              _ = dx ⊞ ((dx ⊞ dy) ⊞ dy) := by rw [← OrdCommRing.add_assoc dx dy dy]
              _ = dx ⊞ ((dy ⊞ dx) ⊞ dy) := by rw [OrdCommRing.add_comm dx dy]
              _ = dx ⊞ (dy ⊞ (dx ⊞ dy)) := by rw [OrdCommRing.add_assoc dy dx dy]
              _ = (dx ⊞ dy) ⊞ (dx ⊞ dy) := (OrdCommRing.add_assoc _ _ _).symm
  rw [hlhs]
  congr 1
  let X1 := x₁ ⊗ x₁; let X2 := x₂ ⊗ x₂; let Y1 := y₁ ⊗ y₁; let Y2 := y₂ ⊗ y₂
  calc (X1 ⊞ X2) ⊞ (Y1 ⊞ Y2)
      = X1 ⊞ (X2 ⊞ (Y1 ⊞ Y2)) := OrdCommRing.add_assoc _ _ _
    _ = X1 ⊞ (Y1 ⊞ (X2 ⊞ Y2)) := by
          congr 1; rw [← OrdCommRing.add_assoc X2, OrdCommRing.add_comm X2 Y1, OrdCommRing.add_assoc]
    _ = (X1 ⊞ Y1) ⊞ (X2 ⊞ Y2) := (OrdCommRing.add_assoc _ _ _).symm

private theorem cpx_dot_le_of_bounds {z₁ z₂ : Cpx R} {r₁ r₂ : R}
    (hz1 : CpxBound z₁ r₁) (hz2 : CpxBound z₂ r₂) :
    ((z₁.re ⊗ z₂.re) ⊞ (z₁.im ⊗ z₂.im)) ≼ r₁ ⊗ r₂ := by
  rcases z₁ with ⟨x₁, y₁⟩; rcases z₂ with ⟨x₂, y₂⟩
  let dot := (x₁ ⊗ x₂) ⊞ (y₁ ⊗ y₂)
  let cross := (x₁ ⊗ y₂) ⊝ (y₁ ⊗ x₂)
  have hcs_id : (dot ⊗ dot) ⊞ (cross ⊗ cross) = cnormSq ⟨x₁, y₁⟩ ⊗ cnormSq ⟨x₂, y₂⟩ := by
    have heq := (cnormSq_mul ⟨x₁, y₁⟩ ⟨x₂, ⊖y₂⟩).symm
    have hnorm2 : cnormSq ⟨x₂, ⊖y₂⟩ = cnormSq ⟨x₂, y₂⟩ := by unfold cnormSq; simp only [rneg_mul_neg]
    rw [hnorm2] at heq; rw [heq]; dsimp only [dot, cross, cnormSq, cmul, rsub]; simp only [rmul_neg, rneg_neg]
    congr 1
    have hneg : ⊖(x₁ ⊗ y₂ ⊞ ⊖(y₁ ⊗ x₂)) = (⊖(x₁ ⊗ y₂)) ⊞ (y₁ ⊗ x₂) := by
      rw [rneg_add, rneg_neg]
    rw [← rneg_mul_neg (x₁ ⊗ y₂ ⊞ ⊖(y₁ ⊗ x₂)) (x₁ ⊗ y₂ ⊞ ⊖(y₁ ⊗ x₂)), hneg]
  have hdot_sq_le : dot ⊗ dot ≼ (r₁ ⊗ r₂) ⊗ (r₁ ⊗ r₂) := by
    have h1 : dot ⊗ dot ≼ (dot ⊗ dot) ⊞ (cross ⊗ cross) := by
      have h := OrdCommRing.add_le_add_left 𝟎 (cross ⊗ cross) (dot ⊗ dot) (rsq_nonneg cross)
      rwa [radd_zero] at h
    have h2 : cnormSq ⟨x₁, y₁⟩ ⊗ cnormSq ⟨x₂, y₂⟩ ≼ (r₁ ⊗ r₁) ⊗ (r₂ ⊗ r₂) := by
      have ha := rmul_le_mul_of_nonneg_right hz1.2 (cnormSq_nonneg ⟨x₂, y₂⟩)
      have hb := rmul_le_mul_of_nonneg_left hz2.2 (OrdCommRing.mul_nonneg r₁ r₁ hz1.1 hz1.1)
      exact OrdCommRing.le_trans _ _ _ ha hb
    have hsq : (r₁ ⊗ r₂) ⊗ (r₁ ⊗ r₂) = (r₁ ⊗ r₁) ⊗ (r₂ ⊗ r₂) := by
      calc (r₁ ⊗ r₂) ⊗ (r₁ ⊗ r₂) = r₁ ⊗ (r₂ ⊗ (r₁ ⊗ r₂)) := OrdCommRing.mul_assoc _ _ _
        _ = r₁ ⊗ ((r₂ ⊗ r₁) ⊗ r₂) := by rw [OrdCommRing.mul_assoc r₂ r₁ r₂]
        _ = r₁ ⊗ ((r₁ ⊗ r₂) ⊗ r₂) := by rw [OrdCommRing.mul_comm r₂ r₁]
        _ = r₁ ⊗ (r₁ ⊗ (r₂ ⊗ r₂)) := by rw [OrdCommRing.mul_assoc r₁ r₂ r₂]
        _ = (r₁ ⊗ r₁) ⊗ (r₂ ⊗ r₂) := (OrdCommRing.mul_assoc _ _ _).symm
    rw [hsq]
    exact OrdCommRing.le_trans _ _ _ h1 (hcs_id ▸ h2)
  have hrzw : 𝟎 ≼ r₁ ⊗ r₂ := OrdCommRing.mul_nonneg r₁ r₂ hz1.1 hz2.1
  rcases OrdCommRing.le_total dot (r₁ ⊗ r₂) with ok | bad
  · exact ok
  · have ha : 𝟎 ≼ dot := OrdCommRing.le_trans _ _ _ hrzw bad
    exact rle_of_sq_le_sq ha hrzw hdot_sq_le

private theorem cpx_triangle_eq_collinear {z₁ z₂ : Cpx R} {r₁ r₂ : R}
    (_hr1 : 𝟎 ≼ r₁) (_hr2 : 𝟎 ≼ r₂)
    (hn1 : cnormSq z₁ = r₁ ⊗ r₁) (hn2 : cnormSq z₂ = r₂ ⊗ r₂)
    (hsum : cnormSq (cadd z₁ z₂) = (r₁ ⊞ r₂) ⊗ (r₁ ⊞ r₂)) :
    csmul r₂ z₁ = csmul r₁ z₂ := by
  have hsq_sum : (r₁ ⊞ r₂) ⊗ (r₁ ⊞ r₂) = ((r₁ ⊗ r₁) ⊞ (r₂ ⊗ r₂)) ⊞ ((r₁ ⊗ r₂) ⊞ (r₁ ⊗ r₂)) := by
    rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.mul_comm r₂ r₁]
    calc ((r₁ ⊗ r₁) ⊞ (r₁ ⊗ r₂)) ⊞ ((r₁ ⊗ r₂) ⊞ (r₂ ⊗ r₂))
        = (r₁ ⊗ r₁) ⊞ ((r₁ ⊗ r₂) ⊞ ((r₁ ⊗ r₂) ⊞ (r₂ ⊗ r₂))) := OrdCommRing.add_assoc _ _ _
      _ = (r₁ ⊗ r₁) ⊞ (((r₁ ⊗ r₂) ⊞ (r₁ ⊗ r₂)) ⊞ (r₂ ⊗ r₂)) := by rw [OrdCommRing.add_assoc (r₁ ⊗ r₂)]
      _ = (r₁ ⊗ r₁) ⊞ ((r₂ ⊗ r₂) ⊞ ((r₁ ⊗ r₂) ⊞ (r₁ ⊗ r₂))) := by rw [OrdCommRing.add_comm ((r₁ ⊗ r₂) ⊞ (r₁ ⊗ r₂))]
      _ = ((r₁ ⊗ r₁) ⊞ (r₂ ⊗ r₂)) ⊞ ((r₁ ⊗ r₂) ⊞ (r₁ ⊗ r₂)) := (OrdCommRing.add_assoc _ _ _).symm
  rw [cnormSq_cadd, hn1, hn2, hsq_sum] at hsum
  have hdot2 := radd_left_cancel hsum
  have hdot : (z₁.re ⊗ z₂.re) ⊞ (z₁.im ⊗ z₂.im) = r₁ ⊗ r₂ := radd_self_inj hdot2
  let d : Cpx R := csub (csmul r₂ z₁) (csmul r₁ z₂)
  have hd_zero : cnormSq d = 𝟎 := by
    rcases z₁ with ⟨x₁, y₁⟩; rcases z₂ with ⟨x₂, y₂⟩
    dsimp only [cnormSq] at hn1 hn2 hdot
    have hneg_sq : ∀ a b : R, (a ⊝ b) ⊗ (a ⊝ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ (⊖((a ⊗ b) ⊞ (a ⊗ b))) := fun a b => by
      unfold rsub
      rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib,
          rmul_neg, rneg_mul, rneg_mul_neg, OrdCommRing.mul_comm b a, rneg_add]
      calc ((a ⊗ a) ⊞ (⊖(a ⊗ b))) ⊞ ((⊖(a ⊗ b)) ⊞ (b ⊗ b))
          = (a ⊗ a) ⊞ ((⊖(a ⊗ b)) ⊞ ((⊖(a ⊗ b)) ⊞ (b ⊗ b))) := OrdCommRing.add_assoc _ _ _
        _ = (a ⊗ a) ⊞ (((⊖(a ⊗ b)) ⊞ (⊖(a ⊗ b))) ⊞ (b ⊗ b)) := by rw [OrdCommRing.add_assoc (⊖(a ⊗ b))]
        _ = (a ⊗ a) ⊞ ((b ⊗ b) ⊞ ((⊖(a ⊗ b)) ⊞ (⊖(a ⊗ b)))) := by rw [OrdCommRing.add_comm ((⊖(a ⊗ b)) ⊞ (⊖(a ⊗ b)))]
        _ = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ ((⊖(a ⊗ b)) ⊞ (⊖(a ⊗ b))) := (OrdCommRing.add_assoc _ _ _).symm
    dsimp only [d, csub, csmul, cnormSq]
    rw [hneg_sq (r₂ ⊗ x₁) (r₁ ⊗ x₂), hneg_sq (r₂ ⊗ y₁) (r₁ ⊗ y₂)]
    have hs1 : ∀ u v : R, (u ⊗ v) ⊗ (u ⊗ v) = (u ⊗ u) ⊗ (v ⊗ v) := fun u v => by
      calc (u ⊗ v) ⊗ (u ⊗ v) = u ⊗ (v ⊗ (u ⊗ v)) := OrdCommRing.mul_assoc _ _ _
        _ = u ⊗ ((v ⊗ u) ⊗ v) := by rw [OrdCommRing.mul_assoc v u v]
        _ = u ⊗ ((u ⊗ v) ⊗ v) := by rw [OrdCommRing.mul_comm v u]
        _ = u ⊗ (u ⊗ (v ⊗ v)) := by rw [OrdCommRing.mul_assoc u v v]
        _ = (u ⊗ u) ⊗ (v ⊗ v) := (OrdCommRing.mul_assoc _ _ _).symm
    have hcrx : (r₂ ⊗ x₁) ⊗ (r₁ ⊗ x₂) = (r₁ ⊗ r₂) ⊗ (x₁ ⊗ x₂) := by
      calc (r₂ ⊗ x₁) ⊗ (r₁ ⊗ x₂) = r₂ ⊗ (x₁ ⊗ (r₁ ⊗ x₂)) := OrdCommRing.mul_assoc _ _ _
        _ = r₂ ⊗ (r₁ ⊗ (x₁ ⊗ x₂)) := by
            congr 1; rw [← OrdCommRing.mul_assoc x₁ r₁ x₂, OrdCommRing.mul_comm x₁ r₁, OrdCommRing.mul_assoc]
        _ = (r₂ ⊗ r₁) ⊗ (x₁ ⊗ x₂) := (OrdCommRing.mul_assoc _ _ _).symm
        _ = (r₁ ⊗ r₂) ⊗ (x₁ ⊗ x₂) := by rw [OrdCommRing.mul_comm r₂ r₁]
    have hcry : (r₂ ⊗ y₁) ⊗ (r₁ ⊗ y₂) = (r₁ ⊗ r₂) ⊗ (y₁ ⊗ y₂) := by
      calc (r₂ ⊗ y₁) ⊗ (r₁ ⊗ y₂) = r₂ ⊗ (y₁ ⊗ (r₁ ⊗ y₂)) := OrdCommRing.mul_assoc _ _ _
        _ = r₂ ⊗ (r₁ ⊗ (y₁ ⊗ y₂)) := by
            congr 1; rw [← OrdCommRing.mul_assoc y₁ r₁ y₂, OrdCommRing.mul_comm y₁ r₁, OrdCommRing.mul_assoc]
        _ = (r₂ ⊗ r₁) ⊗ (y₁ ⊗ y₂) := (OrdCommRing.mul_assoc _ _ _).symm
        _ = (r₁ ⊗ r₂) ⊗ (y₁ ⊗ y₂) := by rw [OrdCommRing.mul_comm r₂ r₁]
    rw [hs1 r₂ x₁, hs1 r₁ x₂, hs1 r₂ y₁, hs1 r₁ y₂, hcrx, hcry]
    let A1 := (r₂ ⊗ r₂) ⊗ (x₁ ⊗ x₁); let B1 := (r₁ ⊗ r₁) ⊗ (x₂ ⊗ x₂)
    let A2 := (r₂ ⊗ r₂) ⊗ (y₁ ⊗ y₁); let B2 := (r₁ ⊗ r₁) ⊗ (y₂ ⊗ y₂)
    let C1 := (r₁ ⊗ r₂) ⊗ (x₁ ⊗ x₂); let C2 := (r₁ ⊗ r₂) ⊗ (y₁ ⊗ y₂)
    have hregroup : ((A1 ⊞ B1) ⊞ (⊖(C1 ⊞ C1))) ⊞ ((A2 ⊞ B2) ⊞ (⊖(C2 ⊞ C2))) =
        (((A1 ⊞ A2) ⊞ (B1 ⊞ B2)) ⊞ (⊖((C1 ⊞ C2) ⊞ (C1 ⊞ C2)))) := by
      rw [rneg_add, rneg_add, rneg_add]
      have hreord : ((A1 ⊞ B1) ⊞ ((⊖C1) ⊞ (⊖C1))) ⊞ ((A2 ⊞ B2) ⊞ ((⊖C2) ⊞ (⊖C2))) =
          ((A1 ⊞ A2) ⊞ (B1 ⊞ B2)) ⊞ (((⊖C1) ⊞ (⊖C2)) ⊞ ((⊖C1) ⊞ (⊖C2))) := by
        have hp1 : ((A1 ⊞ B1) ⊞ ((⊖C1) ⊞ (⊖C1))) ⊞ ((A2 ⊞ B2) ⊞ ((⊖C2) ⊞ (⊖C2))) =
            ((A1 ⊞ B1) ⊞ (A2 ⊞ B2)) ⊞ (((⊖C1) ⊞ (⊖C1)) ⊞ ((⊖C2) ⊞ (⊖C2))) := by
          calc ((A1 ⊞ B1) ⊞ ((⊖C1) ⊞ (⊖C1))) ⊞ ((A2 ⊞ B2) ⊞ ((⊖C2) ⊞ (⊖C2)))
              = (A1 ⊞ B1) ⊞ (((⊖C1) ⊞ (⊖C1)) ⊞ ((A2 ⊞ B2) ⊞ ((⊖C2) ⊞ (⊖C2)))) := OrdCommRing.add_assoc _ _ _
            _ = (A1 ⊞ B1) ⊞ ((A2 ⊞ B2) ⊞ (((⊖C1) ⊞ (⊖C1)) ⊞ ((⊖C2) ⊞ (⊖C2)))) := by
                  congr 1; rw [← OrdCommRing.add_assoc ((⊖C1) ⊞ (⊖C1)),
                    OrdCommRing.add_comm ((⊖C1) ⊞ (⊖C1)) (A2 ⊞ B2), OrdCommRing.add_assoc]
            _ = ((A1 ⊞ B1) ⊞ (A2 ⊞ B2)) ⊞ (((⊖C1) ⊞ (⊖C1)) ⊞ ((⊖C2) ⊞ (⊖C2))) := (OrdCommRing.add_assoc _ _ _).symm
        rw [hp1]
        congr 1
        · calc (A1 ⊞ B1) ⊞ (A2 ⊞ B2) = A1 ⊞ (B1 ⊞ (A2 ⊞ B2)) := OrdCommRing.add_assoc _ _ _
            _ = A1 ⊞ (A2 ⊞ (B1 ⊞ B2)) := by
                  congr 1; rw [← OrdCommRing.add_assoc B1, OrdCommRing.add_comm B1 A2, OrdCommRing.add_assoc]
            _ = (A1 ⊞ A2) ⊞ (B1 ⊞ B2) := (OrdCommRing.add_assoc _ _ _).symm
        · calc ((⊖C1) ⊞ (⊖C1)) ⊞ ((⊖C2) ⊞ (⊖C2))
              = (⊖C1) ⊞ ((⊖C1) ⊞ ((⊖C2) ⊞ (⊖C2))) := OrdCommRing.add_assoc _ _ _
            _ = (⊖C1) ⊞ (((⊖C1) ⊞ (⊖C2)) ⊞ (⊖C2)) := by rw [← OrdCommRing.add_assoc (⊖C1) (⊖C2) (⊖C2)]
            _ = (⊖C1) ⊞ (((⊖C2) ⊞ (⊖C1)) ⊞ (⊖C2)) := by rw [OrdCommRing.add_comm (⊖C1) (⊖C2)]
            _ = (⊖C1) ⊞ ((⊖C2) ⊞ ((⊖C1) ⊞ (⊖C2))) := by rw [OrdCommRing.add_assoc (⊖C2) (⊖C1) (⊖C2)]
            _ = ((⊖C1) ⊞ (⊖C2)) ⊞ ((⊖C1) ⊞ (⊖C2)) := (OrdCommRing.add_assoc _ _ _).symm
      rw [hreord]; congr 1; rw [rneg_add]
    rw [hregroup]
    have hAA : A1 ⊞ A2 = (r₂ ⊗ r₂) ⊗ (r₁ ⊗ r₁) := by
      dsimp only [A1, A2]; rw [← OrdCommRing.left_distrib, hn1]
    have hBB : B1 ⊞ B2 = (r₁ ⊗ r₁) ⊗ (r₂ ⊗ r₂) := by
      dsimp only [B1, B2]; rw [← OrdCommRing.left_distrib, hn2]
    have hCC : C1 ⊞ C2 = (r₁ ⊗ r₂) ⊗ (r₁ ⊗ r₂) := by
      dsimp only [C1, C2]; rw [← OrdCommRing.left_distrib, hdot]
    have hsq12 : (r₁ ⊗ r₂) ⊗ (r₁ ⊗ r₂) = (r₁ ⊗ r₁) ⊗ (r₂ ⊗ r₂) := by
      calc (r₁ ⊗ r₂) ⊗ (r₁ ⊗ r₂) = r₁ ⊗ (r₂ ⊗ (r₁ ⊗ r₂)) := OrdCommRing.mul_assoc _ _ _
        _ = r₁ ⊗ ((r₂ ⊗ r₁) ⊗ r₂) := by rw [OrdCommRing.mul_assoc r₂ r₁ r₂]
        _ = r₁ ⊗ ((r₁ ⊗ r₂) ⊗ r₂) := by rw [OrdCommRing.mul_comm r₂ r₁]
        _ = r₁ ⊗ (r₁ ⊗ (r₂ ⊗ r₂)) := by rw [OrdCommRing.mul_assoc r₁ r₂ r₂]
        _ = (r₁ ⊗ r₁) ⊗ (r₂ ⊗ r₂) := (OrdCommRing.mul_assoc _ _ _).symm
    rw [hAA, hBB, hCC, OrdCommRing.mul_comm (r₂ ⊗ r₂) (r₁ ⊗ r₁), hsq12]
    exact radd_right_neg _
  have hd_czero := (cnormSq_eq_zero_iff d).mp hd_zero
  dsimp only [d, csub, czero] at hd_czero
  have hre : (csmul r₂ z₁).re ⊝ (csmul r₁ z₂).re = 𝟎 := congrArg Cpx.re hd_czero
  have him : (csmul r₂ z₁).im ⊝ (csmul r₁ z₂).im = 𝟎 := congrArg Cpx.im hd_czero
  have h1 : (csmul r₂ z₁).re = (csmul r₁ z₂).re := by
    have := radd_left_cancel (a := (csmul r₂ z₁).re) (b := (csmul r₁ z₂).re) (c := ⊖(csmul r₁ z₂).re)
      (by rw [OrdCommRing.add_comm (⊖(csmul r₁ z₂).re), OrdCommRing.add_left_neg]; exact hre)
    exact this
  have h2 : (csmul r₂ z₁).im = (csmul r₁ z₂).im := by
    have := radd_left_cancel (a := (csmul r₂ z₁).im) (b := (csmul r₁ z₂).im) (c := ⊖(csmul r₁ z₂).im)
      (by rw [OrdCommRing.add_comm (⊖(csmul r₁ z₂).im), OrdCommRing.add_left_neg]; exact him)
    exact this
  cases hL : csmul r₂ z₁; cases hR : csmul r₁ z₂
  rw [hL, hR] at h1 h2
  dsimp at h1 h2
  rw [h1, h2]

private theorem cpx_sum_triangle_eq_all_collinear {α : Type} (l : List α)
    (f : α → Cpx R) (g : α → R)
    (hg : ∀ a ∈ l, 𝟎 ≼ g a ∧ cnormSq (f a) = g a ⊗ g a)
    (heq : cnormSq (csumList (l.map f)) = (rsumList (l.map g)) ⊗ (rsumList (l.map g))) :
    ∀ a ∈ l, ∀ b ∈ l, csmul (g b) (f a) = csmul (g a) (f b) := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons hd tl ih =>
    let r₁ := g hd
    let z₁ := f hd
    let S := rsumList (tl.map g)
    let Z := csumList (tl.map f)
    have hhd := hg hd List.mem_cons_self
    have htl_bnd : CpxBound Z S :=
      cpxBound_sum f g tl (fun x hx => by
        have h := hg x (List.mem_cons_of_mem _ hx)
        exact ⟨h.1, by rw [h.2]; exact OrdCommRing.le_refl _⟩)
    have hz1_bnd : CpxBound z₁ r₁ := ⟨hhd.1, by rw [hhd.2]; exact OrdCommRing.le_refl _⟩
    have heq' : cnormSq (cadd z₁ Z) = (r₁ ⊞ S) ⊗ (r₁ ⊞ S) := by
      simpa only [List.map_cons, csumList_cons, rsumList_cons] using heq
    have hsq_sum : (r₁ ⊞ S) ⊗ (r₁ ⊞ S) = ((r₁ ⊗ r₁) ⊞ (S ⊗ S)) ⊞ ((r₁ ⊗ S) ⊞ (r₁ ⊗ S)) := by
      rw [OrdCommRing.left_distrib, rright_distrib, rright_distrib, OrdCommRing.mul_comm S r₁]
      calc ((r₁ ⊗ r₁) ⊞ (r₁ ⊗ S)) ⊞ ((r₁ ⊗ S) ⊞ (S ⊗ S))
          = (r₁ ⊗ r₁) ⊞ ((r₁ ⊗ S) ⊞ ((r₁ ⊗ S) ⊞ (S ⊗ S))) := OrdCommRing.add_assoc _ _ _
        _ = (r₁ ⊗ r₁) ⊞ (((r₁ ⊗ S) ⊞ (r₁ ⊗ S)) ⊞ (S ⊗ S)) := by rw [OrdCommRing.add_assoc (r₁ ⊗ S)]
        _ = (r₁ ⊗ r₁) ⊞ ((S ⊗ S) ⊞ ((r₁ ⊗ S) ⊞ (r₁ ⊗ S))) := by rw [OrdCommRing.add_comm ((r₁ ⊗ S) ⊞ (r₁ ⊗ S))]
        _ = ((r₁ ⊗ r₁) ⊞ (S ⊗ S)) ⊞ ((r₁ ⊗ S) ⊞ (r₁ ⊗ S)) := (OrdCommRing.add_assoc _ _ _).symm
    have hZ_norm : cnormSq Z = S ⊗ S := by
      by_cases hneq : cnormSq Z = S ⊗ S
      · exact hneq
      · have hlt_Z : cnormSq Z ≺ S ⊗ S := (OrdCommRing.lt_iff_le_not_le _ _).mpr
          ⟨htl_bnd.2, fun h2 => hneq (OrdCommRing.le_antisymm _ _ htl_bnd.2 h2)⟩
        have hdot := cpx_dot_le_of_bounds hz1_bnd htl_bnd
        have hsum_lt : cnormSq (cadd z₁ Z) ≺ (r₁ ⊞ S) ⊗ (r₁ ⊞ S) := by
          rw [cnormSq_cadd, hhd.2, hsq_sum]
          have h1 := radd_lt_add_left (r₁ ⊗ r₁) hlt_Z
          have h2 : (((z₁.re ⊗ Z.re) ⊞ (z₁.im ⊗ Z.im)) ⊞ ((z₁.re ⊗ Z.re) ⊞ (z₁.im ⊗ Z.im))) ≼
              ((r₁ ⊗ S) ⊞ (r₁ ⊗ S)) :=
            OrdCommRing.le_trans _ _ _ (radd_le_add_right _ hdot) (OrdCommRing.add_le_add_left _ _ _ hdot)
          exact rlt_of_lt_of_le (radd_lt_add_right _ h1) (OrdCommRing.add_le_add_left _ _ _ h2)
        rw [heq'] at hsum_lt
        exact absurd hsum_lt (rlt_irrefl _)
    have hcol_hd_Z : csmul S z₁ = csmul r₁ Z :=
      cpx_triangle_eq_collinear hhd.1 htl_bnd.1 hhd.2 hZ_norm heq'
    have hih := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hZ_norm
    have hpair_hd : ∀ b ∈ tl, csmul (g b) z₁ = csmul r₁ (f b) := by
      intro b hb
      have hsum_b : csumList (tl.map (fun c => csmul (g b) (f c))) =
          csumList (tl.map (fun c => csmul (g c) (f b))) := by
        refine congrArg csumList (List.map_congr_left fun c hc => ?_)
        exact hih c hc b hb
      have hZb : csmul (g b) Z = csmul S (f b) := by
        calc csmul (g b) Z = csumList (tl.map (fun c => csmul (g b) (f c))) := csmul_csumList (g b) f tl
          _ = csumList (tl.map (fun c => csmul (g c) (f b))) := hsum_b
          _ = csmul S (f b) := csumList_csmul_const g (f b) tl
      by_cases hS0 : S = 𝟎
      · have hgb0 : g b = 𝟎 :=
          rsumList_eq_zero_of_all_nonneg g tl (fun c hc => (hg c (List.mem_cons_of_mem _ hc)).1) hS0 b hb
        have hfb_norm : cnormSq (f b) = 𝟎 := by
          rw [(hg b (List.mem_cons_of_mem _ hb)).2, hgb0, rmul_zero]
        have hfb0 : f b = czero := (cnormSq_eq_zero_iff (f b)).mp hfb_norm
        rw [hgb0, hfb0, csmul_zero_left, csmul_zero_right]
      · have hSpos : 𝟎 ≺ S := (OrdCommRing.lt_iff_le_not_le _ _).mpr
          ⟨htl_bnd.1, fun h2 => hS0 (OrdCommRing.le_antisymm _ _ h2 htl_bnd.1)⟩
        have hscaled : csmul S (csmul (g b) z₁) = csmul S (csmul r₁ (f b)) := by
          calc csmul S (csmul (g b) z₁)
              = csmul (S ⊗ g b) z₁ := (csmul_assoc S (g b) z₁).symm
            _ = csmul (g b ⊗ S) z₁ := by rw [OrdCommRing.mul_comm S (g b)]
            _ = csmul (g b) (csmul S z₁) := csmul_assoc (g b) S z₁
            _ = csmul (g b) (csmul r₁ Z) := by rw [hcol_hd_Z]
            _ = csmul (g b ⊗ r₁) Z := (csmul_assoc (g b) r₁ Z).symm
            _ = csmul (r₁ ⊗ g b) Z := by rw [OrdCommRing.mul_comm (g b) r₁]
            _ = csmul r₁ (csmul (g b) Z) := csmul_assoc r₁ (g b) Z
            _ = csmul r₁ (csmul S (f b)) := by rw [hZb]
            _ = csmul (r₁ ⊗ S) (f b) := (csmul_assoc r₁ S (f b)).symm
            _ = csmul (S ⊗ r₁) (f b) := by rw [OrdCommRing.mul_comm r₁ S]
            _ = csmul S (csmul r₁ (f b)) := csmul_assoc S r₁ (f b)
        exact csmul_cancel_left_of_pos hSpos hscaled
    intro a ha b hb
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hbtl => exact hpair_hd b hbtl
    | tail _ hatl =>
      cases hb with
      | head => exact (hpair_hd a hatl).symm
      | tail _ hbtl => exact hih a hatl b hbtl

private theorem TMatEntry_nonneg {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (t s : LinkState (2 * Ly + 1)) : 𝟎 ≼ TMatEntry Ly v t s :=
  coeffLCR_nonneg (nonnegLCR_transferMatR hv (fun p hp => by
    cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)) t

private theorem TMatPowEntry_nonneg {Ly : Nat} {v : R} (hv : 𝟎 ≼ v)
    (m : Nat) (t s : LinkState (2 * Ly + 1)) : 𝟎 ≼ TMatPowEntry Ly v m t s :=
  coeffLCR_nonneg (nonnegLCR_transferMatR_pow hv m (fun p hp => by
    cases hp with | head => exact rle_of_lt OrdCommRing.zero_lt_one | tail _ h => cases h)) t

private theorem evalLCR_transferMatR_pow_sector_eq_rsumList {Ly : Nat} (v : R) (d m : Nat)
    (basis : List (LinkState (2 * Ly + 1))) (hnd : basis.Nodup)
    (hcov : ∀ q, q ∈ basis ↔ defectCount q = d)
    (f : LinkState (2 * Ly + 1) → R) (s : LinkState (2 * Ly + 1)) (hs : defectCount s = d) :
    evalLCR f (iter (transferMatR Ly v) m [(𝟏, s)]) =
      rsumList (basis.map (fun t => TMatPowEntry Ly v m t s ⊗ f t)) := by
  apply evalLCR_eq_rsumList f basis hnd
  intro p hp
  rw [hcov]
  exact defectCount_transferMatR_pow v m (fun q hq => by
    cases hq with | head => exact hs | tail _ h => cases h) p hp

private theorem evalLCR_transferMatR_pow_left_eig {Ly : Nat} (v : R) (lam1 : R)
    (x : LinkState (2 * Ly + 1) → R)
    (heig : ∀ r, defectCount r = 1 → evalLCR x (transferMatR Ly v [(𝟏, r)]) = lam1 ⊗ x r) :
    ∀ (m : Nat) (r : LinkState (2 * Ly + 1)), defectCount r = 1 →
      evalLCR x (iter (transferMatR Ly v) m [(𝟏, r)]) = rpow lam1 m ⊗ x r := by
  intro m
  induction m with
  | zero =>
    intro r _
    simp [iter, evalLCR, rpow, OrdCommRing.one_mul, radd_zero]
  | succ m ih =>
    intro r hr
    rw [iter_succ_right, evalLCR_transferMatR_bind]
    have hcongr : evalLCR (fun t => evalLCR x (transferMatR Ly v [(𝟏, t)])) (iter (transferMatR Ly v) m [(𝟏, r)]) =
        evalLCR (fun t => lam1 ⊗ x t) (iter (transferMatR Ly v) m [(𝟏, r)]) := by
      apply evalLCR_congr
      intro p hp
      have hp_def : defectCount p.2 = 1 := defectCount_transferMatR_pow v m (fun q hq => by
        cases hq with | head => exact hr | tail _ h => cases h) p hp
      exact heig p.2 hp_def
    have hscale : evalLCR (fun t => lam1 ⊗ x t) (iter (transferMatR Ly v) m [(𝟏, r)]) =
        lam1 ⊗ evalLCR x (iter (transferMatR Ly v) m [(𝟏, r)]) := by
      generalize iter (transferMatR Ly v) m [(𝟏, r)] = u
      induction u with
      | nil => simp [evalLCR, rmul_zero]
      | cons hd tl iht =>
        rcases hd with ⟨c, s'⟩
        simp only [evalLCR, iht, OrdCommRing.left_distrib]
        congr 1
        rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm c lam1, OrdCommRing.mul_assoc]
    rw [hcongr, hscale, ih r hr, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm lam1 (rpow lam1 m)]
    rfl

private theorem TMatPowEntry_sector_succ {Ly : Nat} (v : R) (d m : Nat)
    (basis : List (LinkState (2 * Ly + 1))) (hnd : basis.Nodup)
    (hcov : ∀ q, q ∈ basis ↔ defectCount q = d)
    (s t : LinkState (2 * Ly + 1)) (hs : defectCount s = d) :
    TMatPowEntry Ly v (m + 1) t s =
      rsumList (basis.map (fun u => TMatPowEntry Ly v m u s ⊗ TMatEntry Ly v t u)) := by
  unfold TMatPowEntry coeffLCR
  rw [iter_succ_right, evalLCR_transferMatR_bind]
  exact evalLCR_transferMatR_pow_sector_eq_rsumList v d m basis hnd hcov
    (fun u => TMatEntry Ly v t u) s hs

private theorem sector_eig_pow {Ly : Nat} (v : R) (d : Nat)
    (basis : List (LinkState (2 * Ly + 1))) (hnd : basis.Nodup)
    (hcov : ∀ q, q ∈ basis ↔ defectCount q = d)
    (μ : Cpx R) (w : LinkState (2 * Ly + 1) → Cpx R)
    (heig : ∀ s ∈ basis, cmul μ (w s) = csumList (basis.map (fun t => csmul (TMatEntry Ly v t s) (w t)))) :
    ∀ m, ∀ s ∈ basis, cmul (cpow μ m) (w s) =
      csumList (basis.map (fun t => csmul (TMatPowEntry Ly v m t s) (w t))) := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hw_zero : ∀ t ∈ basis, csmul (TMatPowEntry Ly v 0 t s) (w t) =
        (if t = s then w s else czero) := fun t _ => by
      by_cases hts : t = s
      · subst hts
        have h1 : TMatPowEntry Ly v 0 t t = 𝟏 := by
          simp [TMatPowEntry, iter, coeffLCR, evalLCR, OrdCommRing.one_mul, radd_zero]
        rw [ite_eq_left rfl, h1]
        rcases w t with ⟨wx, wy⟩; unfold csmul; simp [OrdCommRing.one_mul]
      · have h0 : TMatPowEntry Ly v 0 t s = 𝟎 := by
          simp [TMatPowEntry, iter, coeffLCR, evalLCR]
          rw [ite_eq_right (fun h => hts h.symm), rmul_zero, radd_zero]
        rw [ite_eq_right hts, h0]; exact csmul_zero_left _
    have hsplit : ∀ l : List (LinkState (2 * Ly + 1)), l.Nodup → s ∈ l →
        csumList (l.map (fun t => if t = s then w s else czero)) = w s := by
      intro l hndl hsl
      induction l with
      | nil => cases hsl
      | cons a tl ihl =>
        rw [List.nodup_cons] at hndl
        simp only [List.map_cons, csumList_cons]
        by_cases has : a = s
        · subst has
          have htl0 : csumList (tl.map (fun t => if t = a then w a else czero)) = czero :=
            csumList_zero_of_all_zero _ tl (fun q hq => by
              have hqa : q ≠ a := fun h => hndl.1 (h ▸ hq)
              rw [ite_eq_right hqa])
          rw [ite_eq_left rfl, htl0, cadd_zero]
        · have hstl : s ∈ tl := by cases hsl with | head => exact absurd rfl has | tail _ h => exact h
          rw [ite_eq_right has, ihl hndl.2 hstl, czero_add]
    have hcongr : csumList (basis.map (fun t => csmul (TMatPowEntry Ly v 0 t s) (w t))) =
        csumList (basis.map (fun t => if t = s then w s else czero)) :=
      congrArg csumList (List.map_congr_left hw_zero)
    rw [hcongr, hsplit basis hnd hs, cpow, cone_mul]
  | succ m ih =>
    intro s hs
    rw [cpow, cmul_comm (cpow μ m) μ, cmul_assoc, ih s hs, cmul_csumList]
    have h1 : csumList (basis.map (fun u => cmul μ (csmul (TMatPowEntry Ly v m u s) (w u)))) =
        csumList (basis.map (fun u => csmul (TMatPowEntry Ly v m u s) (cmul μ (w u)))) :=
      congrArg csumList (List.map_congr_left fun u _ => cmul_csmul_right μ (TMatPowEntry Ly v m u s) (w u))
    have h2 : csumList (basis.map (fun u => csmul (TMatPowEntry Ly v m u s) (cmul μ (w u)))) =
        csumList (basis.map (fun u => csumList (basis.map (fun t =>
          csmul (TMatPowEntry Ly v m u s ⊗ TMatEntry Ly v t u) (w t))))) := by
      refine congrArg csumList (List.map_congr_left fun u hu => ?_)
      rw [heig u hu, csmul_csumList]
      exact congrArg csumList (List.map_congr_left fun t _ => (csmul_assoc _ _ _).symm)
    rw [h1, h2, csumList_swap]
    refine congrArg csumList (List.map_congr_left fun t _ => ?_)
    rw [csumList_csmul_const (fun u => TMatPowEntry Ly v m u s ⊗ TMatEntry Ly v t u) (w t) basis]
    rw [← TMatPowEntry_sector_succ v d m basis hnd hcov s t ((hcov s).mp hs)]

theorem positive_real_higher_sector_strictly_dominated {Ly : Nat} {v : R} (hv : 𝟎 ≺ v)
    (lam1 : R) (hlam1 : 𝟎 ≺ lam1)
    (x : LinkState (2 * Ly + 1) → R) (hx_pos : ∀ t, 𝟎 ≺ x t)
    (hx_eig : ∀ r, defectCount r = 1 → evalLCR x (transferMatR Ly v [(𝟏, r)]) = lam1 ⊗ x r)
    (d : Nat) (hd : 2 ≤ d)
    (basis : List (LinkState (2 * Ly + 1))) (hnd : basis.Nodup)
    (hcov : ∀ q, q ∈ basis ↔ defectCount q = d)
    (μ : Cpx R) (absMu : R) (habsMu0 : 𝟎 ≼ absMu) (habsMu_sq : cnormSq μ = absMu ⊗ absMu)
    (w : LinkState (2 * Ly + 1) → Cpx R) (absW : LinkState (2 * Ly + 1) → R)
    (habsW : ∀ s ∈ basis, 𝟎 ≼ absW s ∧ cnormSq (w s) = absW s ⊗ absW s)
    (hnontriv : ∃ s₁ ∈ basis, 𝟎 ≺ absW s₁)
    (heig : ∀ s ∈ basis, cmul μ (w s) = csumList (basis.map (fun t => csmul (TMatEntry Ly v t s) (w t)))) :
    absMu ≺ lam1 ∧ cnormSq μ ≺ lam1 ⊗ lam1 := by
  have hv_le : 𝟎 ≼ v := rle_of_lt hv
  let y : LinkState (2 * Ly + 1) → R := fun t => x (closeDefects t)
  have hy_pos : ∀ t, 𝟎 ≺ y t := fun t => hx_pos (closeDefects t)
  have hne : basis ≠ [] := by
    rcases hnontriv with ⟨s₁, hs₁, _⟩
    intro hnil; rw [hnil] at hs₁; cases hs₁
  rcases exists_ratio_max basis hne absW y (fun s hs => (habsW s hs).1) (fun s _ => hy_pos s) with
    ⟨s₀, hs₀_mem, hs₀_max⟩
  have hs₀_def : defectCount s₀ = d := (hcov s₀).mp hs₀_mem
  have habsW_s0_pos : 𝟎 ≺ absW s₀ := by
    rcases hnontriv with ⟨s₁, hs₁_mem, hs₁_pos⟩
    have hprod_pos : 𝟎 ≺ absW s₁ ⊗ y s₀ := OrdCommRing.mul_pos _ _ hs₁_pos (hy_pos s₀)
    have hle := rlt_of_lt_of_le hprod_pos (hs₀_max s₁ hs₁_mem)
    rcases OrdCommRing.le_total (absW s₀) 𝟎 with hbad | hok
    · have hnp : absW s₀ ⊗ y s₁ ≼ 𝟎 := by
        have h1 := rmul_le_mul_of_nonneg_right hbad (rle_of_lt (hy_pos s₁))
        rwa [rzero_mul] at h1
      exact absurd (rlt_of_lt_of_le hle hnp) (rlt_irrefl _)
    · rw [OrdCommRing.lt_iff_le_not_le]
      refine ⟨hok, fun hzero => ?_⟩
      have h0 : absW s₀ ⊗ y s₁ = 𝟎 := by
        rw [OrdCommRing.le_antisymm _ _ hzero hok, rzero_mul]
      rw [h0] at hle; exact absurd hle (rlt_irrefl _)
  let m := 2 * Ly + 1
  have hpow_eig := sector_eig_pow v d basis hnd hcov μ w heig m s₀ hs₀_mem
  have hsum_bnd : CpxBound (cmul (cpow μ m) (w s₀))
      (rsumList (basis.map (fun t => TMatPowEntry Ly v m t s₀ ⊗ absW t))) := by
    rw [hpow_eig]
    apply cpxBound_sum
    intro t ht
    exact cpxBound_csmul (TMatPowEntry_nonneg hv_le m t s₀)
      ⟨(habsW t ht).1, by rw [(habsW t ht).2]; exact OrdCommRing.le_refl _⟩
  have hnorm_lhs : cnormSq (cmul (cpow μ m) (w s₀)) = (rpow absMu m ⊗ absW s₀) ⊗ (rpow absMu m ⊗ absW s₀) := by
    rw [cnormSq_mul, cnormSq_pow, habsMu_sq, (habsW s₀ hs₀_mem).2]
    have hpow_sq : ∀ (a : R) (k : Nat), rpow (a ⊗ a) k = rpow a k ⊗ rpow a k := fun a k => by
      induction k with
      | zero => simp [rpow, OrdCommRing.one_mul]
      | succ k ihk =>
        unfold rpow; rw [ihk]
        calc (rpow a k ⊗ rpow a k) ⊗ (a ⊗ a)
            = rpow a k ⊗ (rpow a k ⊗ (a ⊗ a)) := OrdCommRing.mul_assoc _ _ _
          _ = rpow a k ⊗ ((rpow a k ⊗ a) ⊗ a) := by rw [OrdCommRing.mul_assoc _ a a]
          _ = rpow a k ⊗ ((a ⊗ rpow a k) ⊗ a) := by rw [OrdCommRing.mul_comm (rpow a k) a]
          _ = rpow a k ⊗ (a ⊗ (rpow a k ⊗ a)) := by rw [OrdCommRing.mul_assoc a (rpow a k) a]
          _ = (rpow a k ⊗ a) ⊗ (rpow a k ⊗ a) := (OrdCommRing.mul_assoc _ _ _).symm
    rw [hpow_sq absMu m]
    calc (rpow absMu m ⊗ rpow absMu m) ⊗ (absW s₀ ⊗ absW s₀)
        = rpow absMu m ⊗ (rpow absMu m ⊗ (absW s₀ ⊗ absW s₀)) := OrdCommRing.mul_assoc _ _ _
      _ = rpow absMu m ⊗ ((rpow absMu m ⊗ absW s₀) ⊗ absW s₀) := by rw [OrdCommRing.mul_assoc _ (absW s₀) (absW s₀)]
      _ = rpow absMu m ⊗ ((absW s₀ ⊗ rpow absMu m) ⊗ absW s₀) := by rw [OrdCommRing.mul_comm (rpow absMu m) (absW s₀)]
      _ = rpow absMu m ⊗ (absW s₀ ⊗ (rpow absMu m ⊗ absW s₀)) := by rw [OrdCommRing.mul_assoc (absW s₀)]
      _ = (rpow absMu m ⊗ absW s₀) ⊗ (rpow absMu m ⊗ absW s₀) := (OrdCommRing.mul_assoc _ _ _).symm
  have hle_sum : rpow absMu m ⊗ absW s₀ ≼
      rsumList (basis.map (fun t => TMatPowEntry Ly v m t s₀ ⊗ absW t)) := by
    have hnn_lhs := OrdCommRing.mul_nonneg _ _ (rpow_nonneg habsMu0 m) (rle_of_lt habsW_s0_pos)
    exact rle_of_sq_le_sq hnn_lhs hsum_bnd.1 (hnorm_lhs ▸ hsum_bnd.2)
  have hchain : (rpow absMu m ⊗ absW s₀) ⊗ y s₀ ≺ absW s₀ ⊗ (rpow lam1 m ⊗ y s₀) := by
    have h1 : (rpow absMu m ⊗ absW s₀) ⊗ y s₀ ≼
        rsumList (basis.map (fun t => (TMatPowEntry Ly v m t s₀ ⊗ absW t) ⊗ y s₀)) := by
      rw [rsumList_scale_right (y s₀)]
      exact rmul_le_mul_of_nonneg_right hle_sum (rle_of_lt (hy_pos s₀))
    have h2 : rsumList (basis.map (fun t => (TMatPowEntry Ly v m t s₀ ⊗ absW t) ⊗ y s₀)) ≼
        rsumList (basis.map (fun t => absW s₀ ⊗ (TMatPowEntry Ly v m t s₀ ⊗ y t))) := by
      apply rsumList_le_of_le
      intro t ht
      calc (TMatPowEntry Ly v m t s₀ ⊗ absW t) ⊗ y s₀
          = TMatPowEntry Ly v m t s₀ ⊗ (absW t ⊗ y s₀) := OrdCommRing.mul_assoc _ _ _
        _ ≼ TMatPowEntry Ly v m t s₀ ⊗ (absW s₀ ⊗ y t) :=
            rmul_le_mul_of_nonneg_left (hs₀_max t ht) (TMatPowEntry_nonneg hv_le m t s₀)
        _ = absW s₀ ⊗ (TMatPowEntry Ly v m t s₀ ⊗ y t) := by
            rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm _ (absW s₀), OrdCommRing.mul_assoc]
    have h3 : rsumList (basis.map (fun t => absW s₀ ⊗ (TMatPowEntry Ly v m t s₀ ⊗ y t))) =
        absW s₀ ⊗ evalLCR y (iter (transferMatR Ly v) m [(𝟏, s₀)]) := by
      rw [rsumList_scale_left (absW s₀)]
      congr 1
      exact (evalLCR_transferMatR_pow_sector_eq_rsumList v d m basis hnd hcov y s₀ hs₀_def).symm
    have hlt_inter : evalLCR y (iter (transferMatR Ly v) m [(𝟏, s₀)]) ≺ rpow lam1 m ⊗ y s₀ := by
      have hs0_ge2 : 2 ≤ defectCount s₀ := hs₀_def ▸ hd
      have hstrict := transferMatR_pow_closeDefects_lt_of_higher_sector hv s₀ hs0_ge2 x hx_pos
      have heig_close := evalLCR_transferMatR_pow_left_eig v lam1 x hx_eig m (closeDefects s₀)
        (defectCount_closeDefects s₀)
      rw [heig_close] at hstrict
      exact hstrict
    have h4 : absW s₀ ⊗ evalLCR y (iter (transferMatR Ly v) m [(𝟏, s₀)]) ≺ absW s₀ ⊗ (rpow lam1 m ⊗ y s₀) :=
      rmul_lt_mul_of_pos_left hlt_inter habsW_s0_pos
    rw [h3] at h2
    exact rlt_of_le_of_lt (OrdCommRing.le_trans _ _ _ h1 h2) h4
  have hreord_lhs : (rpow absMu m ⊗ absW s₀) ⊗ y s₀ = (absW s₀ ⊗ y s₀) ⊗ rpow absMu m := by
    calc (rpow absMu m ⊗ absW s₀) ⊗ y s₀
        = rpow absMu m ⊗ (absW s₀ ⊗ y s₀) := OrdCommRing.mul_assoc _ _ _
      _ = (absW s₀ ⊗ y s₀) ⊗ rpow absMu m := OrdCommRing.mul_comm _ _
  have hreord_rhs : absW s₀ ⊗ (rpow lam1 m ⊗ y s₀) = (absW s₀ ⊗ y s₀) ⊗ rpow lam1 m := by
    calc absW s₀ ⊗ (rpow lam1 m ⊗ y s₀)
        = absW s₀ ⊗ (y s₀ ⊗ rpow lam1 m) := by rw [OrdCommRing.mul_comm (rpow lam1 m)]
      _ = (absW s₀ ⊗ y s₀) ⊗ rpow lam1 m := (OrdCommRing.mul_assoc _ _ _).symm
  rw [hreord_lhs, hreord_rhs] at hchain
  have hpow_lt : rpow absMu m ≺ rpow lam1 m :=
    rmul_pos_cancel_lt (OrdCommRing.mul_pos _ _ habsW_s0_pos (hy_pos s₀)) hchain
  have hlt : absMu ≺ lam1 := rpow_lt_imp_lt habsMu0 (rle_of_lt hlam1) hpow_lt
  have hsq_lt : absMu ⊗ absMu ≺ lam1 ⊗ lam1 :=
    rlt_of_le_of_lt (rmul_le_mul_of_nonneg_right (rle_of_lt hlt) habsMu0) (rmul_lt_mul_of_pos_left hlt hlam1)
  exact ⟨hlt, habsMu_sq ▸ hsq_lt⟩

theorem positive_real_sector1_unique_dominant_and_simple {Ly : Nat} {v : R} (hv : 𝟎 ≺ v)
    (lam1 : R) (hlam1 : 𝟎 ≺ lam1)
    (x : LinkState (2 * Ly + 1) → R) (hx_pos : ∀ t, 𝟎 ≺ x t)
    (hx_eig : ∀ r, defectCount r = 1 → evalLCR x (transferMatR Ly v [(𝟏, r)]) = lam1 ⊗ x r)
    (basis : List (LinkState (2 * Ly + 1))) (hnd : basis.Nodup)
    (hcov : ∀ q, q ∈ basis ↔ defectCount q = 1)
    (μ : Cpx R) (absMu : R) (habsMu0 : 𝟎 ≼ absMu) (habsMu_sq : cnormSq μ = absMu ⊗ absMu)
    (w : LinkState (2 * Ly + 1) → Cpx R) (absW : LinkState (2 * Ly + 1) → R)
    (habsW : ∀ s ∈ basis, 𝟎 ≼ absW s ∧ cnormSq (w s) = absW s ⊗ absW s)
    (hnontriv : ∃ s₁ ∈ basis, 𝟎 ≺ absW s₁)
    (heig : ∀ s ∈ basis, cmul μ (w s) = csumList (basis.map (fun t => csmul (TMatEntry Ly v t s) (w t)))) :
    (absMu ≼ lam1 ∧ cnormSq μ ≼ lam1 ⊗ lam1) ∧
    (cnormSq μ = lam1 ⊗ lam1 →
      μ = ⟨lam1, 𝟎⟩ ∧
      (∀ t ∈ basis, 𝟎 ≺ absW t) ∧
      (∀ a ∈ basis, ∀ b ∈ basis, csmul (x a) (w b) = csmul (x b) (w a))) := by
  have hv_le : 𝟎 ≼ v := rle_of_lt hv
  have hne : basis ≠ [] := by
    rcases hnontriv with ⟨s₁, hs₁, _⟩
    intro hnil; rw [hnil] at hs₁; cases hs₁
  rcases exists_ratio_max basis hne absW x (fun s hs => (habsW s hs).1) (fun s _ => hx_pos s) with
    ⟨s₀, hs₀_mem, hs₀_max⟩
  have hs₀_def : defectCount s₀ = 1 := (hcov s₀).mp hs₀_mem
  have habsW_s0_pos : 𝟎 ≺ absW s₀ := by
    rcases hnontriv with ⟨s₁, hs₁_mem, hs₁_pos⟩
    have hprod_pos : 𝟎 ≺ absW s₁ ⊗ x s₀ := OrdCommRing.mul_pos _ _ hs₁_pos (hx_pos s₀)
    have hle := rlt_of_lt_of_le hprod_pos (hs₀_max s₁ hs₁_mem)
    rcases OrdCommRing.le_total (absW s₀) 𝟎 with hbad | hok
    · have hnp : absW s₀ ⊗ x s₁ ≼ 𝟎 := by
        have h1 := rmul_le_mul_of_nonneg_right hbad (rle_of_lt (hx_pos s₁))
        rwa [rzero_mul] at h1
      exact absurd (rlt_of_lt_of_le hle hnp) (rlt_irrefl _)
    · rw [OrdCommRing.lt_iff_le_not_le]
      refine ⟨hok, fun hzero => ?_⟩
      have h0 : absW s₀ ⊗ x s₁ = 𝟎 := by
        rw [OrdCommRing.le_antisymm _ _ hzero hok, rzero_mul]
      rw [h0] at hle; exact absurd hle (rlt_irrefl _)
  have hnorm_sq_pow : ∀ (a : R) (k : Nat), rpow (a ⊗ a) k = rpow a k ⊗ rpow a k := fun a k => by
    induction k with
    | zero => simp [rpow, OrdCommRing.one_mul]
    | succ k ihk =>
      unfold rpow; rw [ihk]
      calc (rpow a k ⊗ rpow a k) ⊗ (a ⊗ a)
          = rpow a k ⊗ (rpow a k ⊗ (a ⊗ a)) := OrdCommRing.mul_assoc _ _ _
        _ = rpow a k ⊗ ((rpow a k ⊗ a) ⊗ a) := by rw [OrdCommRing.mul_assoc _ a a]
        _ = rpow a k ⊗ ((a ⊗ rpow a k) ⊗ a) := by rw [OrdCommRing.mul_comm (rpow a k) a]
        _ = rpow a k ⊗ (a ⊗ (rpow a k ⊗ a)) := by rw [OrdCommRing.mul_assoc a (rpow a k) a]
        _ = (rpow a k ⊗ a) ⊗ (rpow a k ⊗ a) := (OrdCommRing.mul_assoc _ _ _).symm
  have hle_step1 : absMu ≼ lam1 := by
    have hsum1 : CpxBound (cmul μ (w s₀))
        (rsumList (basis.map (fun t => TMatEntry Ly v t s₀ ⊗ absW t))) := by
      rw [heig s₀ hs₀_mem]
      apply cpxBound_sum
      intro t ht
      exact cpxBound_csmul (TMatEntry_nonneg hv_le t s₀)
        ⟨(habsW t ht).1, by rw [(habsW t ht).2]; exact OrdCommRing.le_refl _⟩
    have hnorm1 : cnormSq (cmul μ (w s₀)) = (absMu ⊗ absW s₀) ⊗ (absMu ⊗ absW s₀) := by
      rw [cnormSq_mul, habsMu_sq, (habsW s₀ hs₀_mem).2]
      calc (absMu ⊗ absMu) ⊗ (absW s₀ ⊗ absW s₀)
          = absMu ⊗ (absMu ⊗ (absW s₀ ⊗ absW s₀)) := OrdCommRing.mul_assoc _ _ _
        _ = absMu ⊗ ((absMu ⊗ absW s₀) ⊗ absW s₀) := by rw [OrdCommRing.mul_assoc _ (absW s₀) (absW s₀)]
        _ = absMu ⊗ ((absW s₀ ⊗ absMu) ⊗ absW s₀) := by rw [OrdCommRing.mul_comm absMu (absW s₀)]
        _ = absMu ⊗ (absW s₀ ⊗ (absMu ⊗ absW s₀)) := by rw [OrdCommRing.mul_assoc (absW s₀)]
        _ = (absMu ⊗ absW s₀) ⊗ (absMu ⊗ absW s₀) := (OrdCommRing.mul_assoc _ _ _).symm
    have hle1 : absMu ⊗ absW s₀ ≼ rsumList (basis.map (fun t => TMatEntry Ly v t s₀ ⊗ absW t)) :=
      rle_of_sq_le_sq (OrdCommRing.mul_nonneg _ _ habsMu0 (rle_of_lt habsW_s0_pos)) hsum1.1 (hnorm1 ▸ hsum1.2)
    have hchain1 : (absW s₀ ⊗ x s₀) ⊗ absMu ≼ (absW s₀ ⊗ x s₀) ⊗ lam1 := by
      have hA : (absW s₀ ⊗ x s₀) ⊗ absMu = (absMu ⊗ absW s₀) ⊗ x s₀ := by
        rw [OrdCommRing.mul_comm (absW s₀ ⊗ x s₀) absMu, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm absMu (absW s₀),
            OrdCommRing.mul_comm (absW s₀) absMu]
      have hB : (absMu ⊗ absW s₀) ⊗ x s₀ ≼
          rsumList (basis.map (fun t => (TMatEntry Ly v t s₀ ⊗ absW t) ⊗ x s₀)) := by
        rw [rsumList_scale_right (x s₀)]
        exact rmul_le_mul_of_nonneg_right hle1 (rle_of_lt (hx_pos s₀))
      have hC : rsumList (basis.map (fun t => (TMatEntry Ly v t s₀ ⊗ absW t) ⊗ x s₀)) ≼
          rsumList (basis.map (fun t => absW s₀ ⊗ (TMatEntry Ly v t s₀ ⊗ x t))) := by
        apply rsumList_le_of_le
        intro t ht
        calc (TMatEntry Ly v t s₀ ⊗ absW t) ⊗ x s₀
            = TMatEntry Ly v t s₀ ⊗ (absW t ⊗ x s₀) := OrdCommRing.mul_assoc _ _ _
          _ ≼ TMatEntry Ly v t s₀ ⊗ (absW s₀ ⊗ x t) :=
              rmul_le_mul_of_nonneg_left (hs₀_max t ht) (TMatEntry_nonneg hv_le t s₀)
          _ = absW s₀ ⊗ (TMatEntry Ly v t s₀ ⊗ x t) := by
              rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm _ (absW s₀), OrdCommRing.mul_assoc]
      have hD : rsumList (basis.map (fun t => absW s₀ ⊗ (TMatEntry Ly v t s₀ ⊗ x t))) =
          (absW s₀ ⊗ x s₀) ⊗ lam1 := by
        rw [rsumList_scale_left (absW s₀)]
        have hev1 := evalLCR_transferMatR_pow_sector_eq_rsumList v 1 1 basis hnd hcov x s₀ hs₀_def
        have hiter1 : iter (transferMatR Ly v) 1 [(𝟏, s₀)] = transferMatR Ly v [(𝟏, s₀)] := rfl
        have hT1 : ∀ t, TMatPowEntry Ly v 1 t s₀ = TMatEntry Ly v t s₀ := fun _ => rfl
        simp only [hiter1, hT1] at hev1
        rw [← hev1, hx_eig s₀ hs₀_def]
        calc absW s₀ ⊗ (lam1 ⊗ x s₀)
            = absW s₀ ⊗ (x s₀ ⊗ lam1) := by rw [OrdCommRing.mul_comm lam1 (x s₀)]
          _ = (absW s₀ ⊗ x s₀) ⊗ lam1 := (OrdCommRing.mul_assoc _ _ _).symm
      rw [hA, ← hD]
      exact OrdCommRing.le_trans _ _ _ hB hC
    exact rmul_pos_cancel_le (OrdCommRing.mul_pos _ _ habsW_s0_pos (hx_pos s₀)) hchain1
  have hsq_le : cnormSq μ ≼ lam1 ⊗ lam1 := by
    rw [habsMu_sq]
    exact OrdCommRing.le_trans _ _ _
      (rmul_le_mul_of_nonneg_right hle_step1 habsMu0)
      (rmul_le_mul_of_nonneg_left hle_step1 (rle_of_lt hlam1))
  refine ⟨⟨hle_step1, hsq_le⟩, fun hnorm_eq => ?_⟩
  have habsMu_eq : absMu = lam1 :=
    OrdCommRing.le_antisymm _ _ hle_step1
      (rle_of_sq_le_sq (rle_of_lt hlam1) habsMu0 (by rw [← habsMu_sq, hnorm_eq]; exact OrdCommRing.le_refl _))
  let M := (2 * Ly + 1) * (2 * Ly + 1) + 2
  have hM_eig := sector_eig_pow v 1 basis hnd hcov μ w heig M s₀ hs₀_mem
  have hM_bnd : CpxBound (cmul (cpow μ M) (w s₀))
      (rsumList (basis.map (fun t => TMatPowEntry Ly v M t s₀ ⊗ absW t))) := by
    rw [hM_eig]
    apply cpxBound_sum
    intro t ht
    exact cpxBound_csmul (TMatPowEntry_nonneg hv_le M t s₀)
      ⟨(habsW t ht).1, by rw [(habsW t ht).2]; exact OrdCommRing.le_refl _⟩
  have hM_lhs_norm : cnormSq (cmul (cpow μ M) (w s₀)) =
      (rpow absMu M ⊗ absW s₀) ⊗ (rpow absMu M ⊗ absW s₀) := by
    rw [cnormSq_mul, cnormSq_pow, habsMu_sq, (habsW s₀ hs₀_mem).2, hnorm_sq_pow]
    calc (rpow absMu M ⊗ rpow absMu M) ⊗ (absW s₀ ⊗ absW s₀)
        = rpow absMu M ⊗ (rpow absMu M ⊗ (absW s₀ ⊗ absW s₀)) := OrdCommRing.mul_assoc _ _ _
      _ = rpow absMu M ⊗ ((rpow absMu M ⊗ absW s₀) ⊗ absW s₀) := by rw [OrdCommRing.mul_assoc _ (absW s₀) (absW s₀)]
      _ = rpow absMu M ⊗ ((absW s₀ ⊗ rpow absMu M) ⊗ absW s₀) := by rw [OrdCommRing.mul_comm (rpow absMu M) (absW s₀)]
      _ = rpow absMu M ⊗ (absW s₀ ⊗ (rpow absMu M ⊗ absW s₀)) := by rw [OrdCommRing.mul_assoc (absW s₀)]
      _ = (rpow absMu M ⊗ absW s₀) ⊗ (rpow absMu M ⊗ absW s₀) := (OrdCommRing.mul_assoc _ _ _).symm
  have hM_le1 : rpow absMu M ⊗ absW s₀ ≼
      rsumList (basis.map (fun t => TMatPowEntry Ly v M t s₀ ⊗ absW t)) :=
    rle_of_sq_le_sq (OrdCommRing.mul_nonneg _ _ (rpow_nonneg habsMu0 M) (rle_of_lt habsW_s0_pos))
      hM_bnd.1 (hM_lhs_norm ▸ hM_bnd.2)
  have hM_le2 : rsumList (basis.map (fun t => (TMatPowEntry Ly v M t s₀ ⊗ absW t) ⊗ x s₀)) ≼
      rsumList (basis.map (fun t => absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t))) := by
    apply rsumList_le_of_le
    intro t ht
    calc (TMatPowEntry Ly v M t s₀ ⊗ absW t) ⊗ x s₀
        = TMatPowEntry Ly v M t s₀ ⊗ (absW t ⊗ x s₀) := OrdCommRing.mul_assoc _ _ _
      _ ≼ TMatPowEntry Ly v M t s₀ ⊗ (absW s₀ ⊗ x t) :=
          rmul_le_mul_of_nonneg_left (hs₀_max t ht) (TMatPowEntry_nonneg hv_le M t s₀)
      _ = absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t) := by
          rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm _ (absW s₀), OrdCommRing.mul_assoc]
  have hM_rhs_eq : rsumList (basis.map (fun t => absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t))) =
      (rpow absMu M ⊗ absW s₀) ⊗ x s₀ := by
    rw [rsumList_scale_left (absW s₀),
        ← evalLCR_transferMatR_pow_sector_eq_rsumList v 1 M basis hnd hcov x s₀ hs₀_def,
        evalLCR_transferMatR_pow_left_eig v lam1 x hx_eig M s₀ hs₀_def, habsMu_eq]
    calc absW s₀ ⊗ (rpow lam1 M ⊗ x s₀)
        = (absW s₀ ⊗ rpow lam1 M) ⊗ x s₀ := (OrdCommRing.mul_assoc _ _ _).symm
      _ = (rpow lam1 M ⊗ absW s₀) ⊗ x s₀ := by rw [OrdCommRing.mul_comm (absW s₀)]
  have hM_le1x : (rpow absMu M ⊗ absW s₀) ⊗ x s₀ ≼
      rsumList (basis.map (fun t => (TMatPowEntry Ly v M t s₀ ⊗ absW t) ⊗ x s₀)) := by
    rw [rsumList_scale_right (x s₀)]
    exact rmul_le_mul_of_nonneg_right hM_le1 (rle_of_lt (hx_pos s₀))
  have hM_eq2 : rsumList (basis.map (fun t => (TMatPowEntry Ly v M t s₀ ⊗ absW t) ⊗ x s₀)) =
      rsumList (basis.map (fun t => absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t))) :=
    OrdCommRing.le_antisymm _ _ hM_le2 (by rw [hM_rhs_eq]; exact hM_le1x)
  have hM_eq1 : rpow absMu M ⊗ absW s₀ =
      rsumList (basis.map (fun t => TMatPowEntry Ly v M t s₀ ⊗ absW t)) := by
    have hx_eq : rsumList (basis.map (fun t => TMatPowEntry Ly v M t s₀ ⊗ absW t)) ⊗ x s₀ =
        (rpow absMu M ⊗ absW s₀) ⊗ x s₀ := by
      rw [← rsumList_scale_right (x s₀), hM_eq2, hM_rhs_eq]
    rw [OrdCommRing.mul_comm _ (x s₀), OrdCommRing.mul_comm _ (x s₀)] at hx_eq
    exact (rmul_pos_cancel_eq (hx_pos s₀) hx_eq).symm
  have hratio_eq : ∀ t ∈ basis, absW t ⊗ x s₀ = absW s₀ ⊗ x t := by
    let D : LinkState (2 * Ly + 1) → R := fun t =>
      TMatPowEntry Ly v M t s₀ ⊗ ((absW s₀ ⊗ x t) ⊝ (absW t ⊗ x s₀))
    have hD_nn : ∀ t ∈ basis, 𝟎 ≼ D t := fun t ht =>
      OrdCommRing.mul_nonneg _ _ (TMatPowEntry_nonneg hv_le M t s₀) (rsub_nonneg_of_le (hs₀_max t ht))
    have hD_sum : rsumList (basis.map D) = 𝟎 := by
      have hsplit : ∀ t : LinkState (2 * Ly + 1),
          ((TMatPowEntry Ly v M t s₀ ⊗ absW t) ⊗ x s₀) ⊞ D t =
            absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t) := fun t => by
        dsimp only [D]
        rw [OrdCommRing.mul_assoc (TMatPowEntry Ly v M t s₀) (absW t) (x s₀)]
        rw [← OrdCommRing.left_distrib]
        unfold rsub
        rw [← OrdCommRing.add_assoc, OrdCommRing.add_comm (absW t ⊗ x s₀) (absW s₀ ⊗ x t),
            OrdCommRing.add_assoc, OrdCommRing.add_comm (absW t ⊗ x s₀) (⊖(absW t ⊗ x s₀)),
            OrdCommRing.add_left_neg, radd_zero]
        calc TMatPowEntry Ly v M t s₀ ⊗ (absW s₀ ⊗ x t)
            = (TMatPowEntry Ly v M t s₀ ⊗ absW s₀) ⊗ x t := (OrdCommRing.mul_assoc _ _ _).symm
          _ = (absW s₀ ⊗ TMatPowEntry Ly v M t s₀) ⊗ x t := by
                rw [OrdCommRing.mul_comm (TMatPowEntry Ly v M t s₀) (absW s₀)]
          _ = absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t) := OrdCommRing.mul_assoc _ _ _
      have h1 : rsumList (basis.map (fun t => (TMatPowEntry Ly v M t s₀ ⊗ absW t) ⊗ x s₀)) ⊞
          rsumList (basis.map D) =
          rsumList (basis.map (fun t => absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t))) := by
        rw [← rsumList_add]
        exact congrArg rsumList (List.map_congr_left fun t _ => hsplit t)
      rw [hM_eq2] at h1
      have hadd := radd_left_cancel (a := rsumList (basis.map D)) (b := 𝟎)
        (c := rsumList (basis.map (fun t => absW s₀ ⊗ (TMatPowEntry Ly v M t s₀ ⊗ x t))))
        (by rw [radd_zero]; exact h1)
      exact hadd
    intro t ht
    have hDt0 := rsumList_eq_zero_of_all_nonneg D basis hD_nn hD_sum t ht
    dsimp only [D] at hDt0
    have hTpos : 𝟎 ≺ TMatPowEntry Ly v M t s₀ :=
      transfer_sector1_primitive hv s₀ t hs₀_def ((hcov t).mp ht)
    have hsub0 : (absW s₀ ⊗ x t) ⊝ (absW t ⊗ x s₀) = 𝟎 := by
      rw [← rmul_zero (TMatPowEntry Ly v M t s₀)] at hDt0
      exact rmul_pos_cancel_eq hTpos hDt0
    have hcancel := radd_left_cancel (a := absW t ⊗ x s₀) (b := absW s₀ ⊗ x t) (c := ⊖(absW t ⊗ x s₀))
      (by rw [OrdCommRing.add_left_neg, OrdCommRing.add_comm (⊖(absW t ⊗ x s₀))]; exact hsub0.symm)
    exact hcancel
  have hall_pos : ∀ t ∈ basis, 𝟎 ≺ absW t := fun t ht => by
    have hprod_pos : 𝟎 ≺ absW s₀ ⊗ x t := OrdCommRing.mul_pos _ _ habsW_s0_pos (hx_pos t)
    rw [← hratio_eq t ht] at hprod_pos
    rcases OrdCommRing.le_total (absW t) 𝟎 with hbad | hok
    · have hnp : absW t ⊗ x s₀ ≼ 𝟎 := by
        have h1 := rmul_le_mul_of_nonneg_right hbad (rle_of_lt (hx_pos s₀))
        rwa [rzero_mul] at h1
      exact absurd (rlt_of_lt_of_le hprod_pos hnp) (rlt_irrefl _)
    · rw [OrdCommRing.lt_iff_le_not_le]
      refine ⟨hok, fun hzero => ?_⟩
      have h0 : absW t ⊗ x s₀ = 𝟎 := by rw [OrdCommRing.le_antisymm _ _ hzero hok, rzero_mul]
      rw [h0] at hprod_pos; exact absurd hprod_pos (rlt_irrefl _)
  have hsum_norm_eq : cnormSq (csumList (basis.map (fun t => csmul (TMatPowEntry Ly v M t s₀) (w t)))) =
      (rsumList (basis.map (fun t => TMatPowEntry Ly v M t s₀ ⊗ absW t))) ⊗
      (rsumList (basis.map (fun t => TMatPowEntry Ly v M t s₀ ⊗ absW t))) := by
    rw [← hM_eig, hM_lhs_norm, hM_eq1]
  have hcol_M := cpx_sum_triangle_eq_all_collinear basis
    (fun t => csmul (TMatPowEntry Ly v M t s₀) (w t))
    (fun t => TMatPowEntry Ly v M t s₀ ⊗ absW t)
    (fun t ht => ⟨OrdCommRing.mul_nonneg _ _ (TMatPowEntry_nonneg hv_le M t s₀) (habsW t ht).1, by
      rw [csmul_eq_cmul, cnormSq_mul, (habsW t ht).2]
      have hn0 : cnormSq ⟨TMatPowEntry Ly v M t s₀, 𝟎⟩ = TMatPowEntry Ly v M t s₀ ⊗ TMatPowEntry Ly v M t s₀ := by
        unfold cnormSq; simp [rmul_zero, radd_zero]
      rw [hn0]
      let A := TMatPowEntry Ly v M t s₀; let B := absW t
      calc (A ⊗ A) ⊗ (B ⊗ B) = A ⊗ (A ⊗ (B ⊗ B)) := OrdCommRing.mul_assoc _ _ _
        _ = A ⊗ ((A ⊗ B) ⊗ B) := by rw [OrdCommRing.mul_assoc A B B]
        _ = A ⊗ ((B ⊗ A) ⊗ B) := by rw [OrdCommRing.mul_comm A B]
        _ = A ⊗ (B ⊗ (A ⊗ B)) := by rw [OrdCommRing.mul_assoc B A B]
        _ = (A ⊗ B) ⊗ (A ⊗ B) := (OrdCommRing.mul_assoc _ _ _).symm⟩)
    hsum_norm_eq
  have hcol_w : ∀ a ∈ basis, ∀ b ∈ basis, csmul (absW b) (w a) = csmul (absW a) (w b) := by
    intro a ha b hb
    have hcm := hcol_M a ha b hb
    have hTa : 𝟎 ≺ TMatPowEntry Ly v M a s₀ :=
      transfer_sector1_primitive hv s₀ a hs₀_def ((hcov a).mp ha)
    have hTb : 𝟎 ≺ TMatPowEntry Ly v M b s₀ :=
      transfer_sector1_primitive hv s₀ b hs₀_def ((hcov b).mp hb)
    have hL : csmul (TMatPowEntry Ly v M b s₀ ⊗ absW b) (csmul (TMatPowEntry Ly v M a s₀) (w a)) =
        csmul (TMatPowEntry Ly v M a s₀ ⊗ TMatPowEntry Ly v M b s₀) (csmul (absW b) (w a)) := by
      rw [← csmul_assoc, ← csmul_assoc]
      congr 1
      calc (TMatPowEntry Ly v M b s₀ ⊗ absW b) ⊗ TMatPowEntry Ly v M a s₀
          = TMatPowEntry Ly v M b s₀ ⊗ (absW b ⊗ TMatPowEntry Ly v M a s₀) := OrdCommRing.mul_assoc _ _ _
        _ = TMatPowEntry Ly v M b s₀ ⊗ (TMatPowEntry Ly v M a s₀ ⊗ absW b) := by
              rw [OrdCommRing.mul_comm (absW b) (TMatPowEntry Ly v M a s₀)]
        _ = (TMatPowEntry Ly v M b s₀ ⊗ TMatPowEntry Ly v M a s₀) ⊗ absW b := (OrdCommRing.mul_assoc _ _ _).symm
        _ = (TMatPowEntry Ly v M a s₀ ⊗ TMatPowEntry Ly v M b s₀) ⊗ absW b := by
              rw [OrdCommRing.mul_comm (TMatPowEntry Ly v M b s₀) (TMatPowEntry Ly v M a s₀)]
        _ = TMatPowEntry Ly v M a s₀ ⊗ TMatPowEntry Ly v M b s₀ ⊗ absW b := rfl
    have hR : csmul (TMatPowEntry Ly v M a s₀ ⊗ absW a) (csmul (TMatPowEntry Ly v M b s₀) (w b)) =
        csmul (TMatPowEntry Ly v M a s₀ ⊗ TMatPowEntry Ly v M b s₀) (csmul (absW a) (w b)) := by
      rw [← csmul_assoc, ← csmul_assoc, OrdCommRing.mul_assoc (TMatPowEntry Ly v M a s₀)]
      congr 1
      rw [OrdCommRing.mul_assoc, OrdCommRing.mul_comm (absW a) (TMatPowEntry Ly v M b s₀), ← OrdCommRing.mul_assoc]
    rw [hL, hR] at hcm
    exact csmul_cancel_left_of_pos (OrdCommRing.mul_pos _ _ hTa hTb) hcm
  have hcol_x_s0 : ∀ t ∈ basis, csmul (x s₀) (w t) = csmul (x t) (w s₀) := by
    intro t ht
    have hcw := hcol_w t ht s₀ hs₀_mem
    have hscaled : csmul (absW s₀) (csmul (x s₀) (w t)) = csmul (absW s₀) (csmul (x t) (w s₀)) := by
      calc csmul (absW s₀) (csmul (x s₀) (w t))
          = csmul (x s₀) (csmul (absW s₀) (w t)) := by
              rw [← csmul_assoc, ← csmul_assoc, OrdCommRing.mul_comm (absW s₀) (x s₀)]
        _ = csmul (x s₀) (csmul (absW t) (w s₀)) := by rw [hcw]
        _ = csmul (absW t ⊗ x s₀) (w s₀) := by
              rw [← csmul_assoc, OrdCommRing.mul_comm (x s₀) (absW t)]
        _ = csmul (absW s₀ ⊗ x t) (w s₀) := by rw [hratio_eq t ht]
        _ = csmul (absW s₀) (csmul (x t) (w s₀)) := csmul_assoc (absW s₀) (x t) (w s₀)
    exact csmul_cancel_left_of_pos habsW_s0_pos hscaled
  have hcol_x : ∀ a ∈ basis, ∀ b ∈ basis, csmul (x a) (w b) = csmul (x b) (w a) := by
    intro a ha b hb
    have hscaled : csmul (x s₀) (csmul (x a) (w b)) = csmul (x s₀) (csmul (x b) (w a)) := by
      calc csmul (x s₀) (csmul (x a) (w b))
          = csmul (x a) (csmul (x s₀) (w b)) := by
              rw [← csmul_assoc, ← csmul_assoc, OrdCommRing.mul_comm (x s₀) (x a)]
        _ = csmul (x a) (csmul (x b) (w s₀)) := by rw [hcol_x_s0 b hb]
        _ = csmul (x b) (csmul (x a) (w s₀)) := by
              rw [← csmul_assoc, ← csmul_assoc, OrdCommRing.mul_comm (x a) (x b)]
        _ = csmul (x b) (csmul (x s₀) (w a)) := by rw [← hcol_x_s0 a ha]
        _ = csmul (x s₀) (csmul (x b) (w a)) := by
              rw [← csmul_assoc, ← csmul_assoc, OrdCommRing.mul_comm (x b) (x s₀)]
    exact csmul_cancel_left_of_pos (hx_pos s₀) hscaled
  have hmu_eq : μ = ⟨lam1, 𝟎⟩ := by
    have hstep1_scaled : csmul (x s₀) (cmul μ (w s₀)) = csmul (x s₀) (cmul ⟨lam1, 𝟎⟩ (w s₀)) := by
      calc csmul (x s₀) (cmul μ (w s₀))
          = csmul (x s₀) (csumList (basis.map (fun t => csmul (TMatEntry Ly v t s₀) (w t)))) := by
              rw [heig s₀ hs₀_mem]
        _ = csumList (basis.map (fun t => csmul (TMatEntry Ly v t s₀) (csmul (x s₀) (w t)))) := by
              rw [csmul_csumList]
              refine congrArg csumList (List.map_congr_left fun t _ => ?_)
              rw [← csmul_assoc, ← csmul_assoc, OrdCommRing.mul_comm (x s₀)]
        _ = csumList (basis.map (fun t => csmul (TMatEntry Ly v t s₀ ⊗ x t) (w s₀))) := by
              refine congrArg csumList (List.map_congr_left fun t ht => ?_)
              rw [hcol_x_s0 t ht, ← csmul_assoc]
        _ = csmul (rsumList (basis.map (fun t => TMatEntry Ly v t s₀ ⊗ x t))) (w s₀) :=
              csumList_csmul_const _ (w s₀) basis
        _ = csmul (lam1 ⊗ x s₀) (w s₀) := by
              have hev1 := evalLCR_transferMatR_pow_sector_eq_rsumList v 1 1 basis hnd hcov x s₀ hs₀_def
              have hiter1 : iter (transferMatR Ly v) 1 [(𝟏, s₀)] = transferMatR Ly v [(𝟏, s₀)] := rfl
              have hT1 : ∀ t, TMatPowEntry Ly v 1 t s₀ = TMatEntry Ly v t s₀ := fun _ => rfl
              simp only [hiter1, hT1] at hev1
              rw [← hev1, hx_eig s₀ hs₀_def]
        _ = csmul (x s₀) (csmul lam1 (w s₀)) := by
              rw [OrdCommRing.mul_comm lam1 (x s₀), csmul_assoc]
        _ = csmul (x s₀) (cmul ⟨lam1, 𝟎⟩ (w s₀)) := by rw [← csmul_eq_cmul]
    have hcm : cmul μ (w s₀) = cmul ⟨lam1, 𝟎⟩ (w s₀) := csmul_cancel_left_of_pos (hx_pos s₀) hstep1_scaled
    have hdiff : cmul (csub μ ⟨lam1, 𝟎⟩) (w s₀) = czero := by
      cases hmu : μ with
      | mk mr mi =>
        cases hws0 : w s₀ with
        | mk wr wi =>
          have hre := congrArg Cpx.re hcm
          have him := congrArg Cpx.im hcm
          rw [hmu, hws0] at hre him
          dsimp only [cmul, csub, czero, rsub] at hre him ⊢
          have h1 : ((mr ⊞ (⊖lam1)) ⊗ wr) ⊞ (⊖((mi ⊞ (⊖𝟎)) ⊗ wi)) = 𝟎 := by
            rw [rneg_zero, radd_zero, rright_distrib, rneg_mul]
            have hsub0 : ((mr ⊗ wr) ⊞ (⊖(mi ⊗ wi))) ⊞ (⊖((lam1 ⊗ wr) ⊞ (⊖(𝟎 ⊗ wi)))) = 𝟎 := by
              rw [hre, radd_right_neg]
            rw [rneg_add, rneg_neg, rzero_mul, radd_zero] at hsub0
            calc ((mr ⊗ wr) ⊞ (⊖(lam1 ⊗ wr))) ⊞ (⊖(mi ⊗ wi))
                = (mr ⊗ wr) ⊞ ((⊖(lam1 ⊗ wr)) ⊞ (⊖(mi ⊗ wi))) := OrdCommRing.add_assoc _ _ _
              _ = (mr ⊗ wr) ⊞ ((⊖(mi ⊗ wi)) ⊞ (⊖(lam1 ⊗ wr))) := by
                    congr 1; exact OrdCommRing.add_comm _ _
              _ = ((mr ⊗ wr) ⊞ (⊖(mi ⊗ wi))) ⊞ (⊖(lam1 ⊗ wr)) := (OrdCommRing.add_assoc _ _ _).symm
              _ = 𝟎 := hsub0
          have h2 : ((mr ⊞ (⊖lam1)) ⊗ wi) ⊞ ((mi ⊞ (⊖𝟎)) ⊗ wr) = 𝟎 := by
            rw [rneg_zero, radd_zero, rright_distrib, rneg_mul]
            have hsub0 : ((mr ⊗ wi) ⊞ (mi ⊗ wr)) ⊞ (⊖((lam1 ⊗ wi) ⊞ (𝟎 ⊗ wr))) = 𝟎 := by
              rw [him, radd_right_neg]
            rw [rzero_mul, radd_zero] at hsub0
            calc ((mr ⊗ wi) ⊞ (⊖(lam1 ⊗ wi))) ⊞ (mi ⊗ wr)
                = (mr ⊗ wi) ⊞ ((⊖(lam1 ⊗ wi)) ⊞ (mi ⊗ wr)) := OrdCommRing.add_assoc _ _ _
              _ = (mr ⊗ wi) ⊞ ((mi ⊗ wr) ⊞ (⊖(lam1 ⊗ wi))) := by
                    congr 1; exact OrdCommRing.add_comm _ _
              _ = ((mr ⊗ wi) ⊞ (mi ⊗ wr)) ⊞ (⊖(lam1 ⊗ wi)) := (OrdCommRing.add_assoc _ _ _).symm
              _ = 𝟎 := hsub0
          rw [h1, h2]
    have hnorm0 : cnormSq (csub μ ⟨lam1, 𝟎⟩) ⊗ (absW s₀ ⊗ absW s₀) = 𝟎 := by
      rw [← (habsW s₀ hs₀_mem).2, ← cnormSq_mul, hdiff]
      unfold cnormSq czero; rw [rmul_zero, radd_zero]
    have hcs0 : cnormSq (csub μ ⟨lam1, 𝟎⟩) = 𝟎 := by
      have hnorm0' : (absW s₀ ⊗ absW s₀) ⊗ cnormSq (csub μ ⟨lam1, 𝟎⟩) = (absW s₀ ⊗ absW s₀) ⊗ 𝟎 := by
        rw [OrdCommRing.mul_comm, hnorm0, rmul_zero]
      exact rmul_pos_cancel_eq (OrdCommRing.mul_pos _ _ habsW_s0_pos habsW_s0_pos) hnorm0'
    have hsub_zero := (cnormSq_eq_zero_iff (csub μ ⟨lam1, 𝟎⟩)).mp hcs0
    rcases μ with ⟨mr, mi⟩
    dsimp only [csub, czero, rsub] at hsub_zero
    have hre : mr ⊞ (⊖lam1) = 𝟎 := congrArg Cpx.re hsub_zero
    have him : mi ⊞ (⊖𝟎) = 𝟎 := congrArg Cpx.im hsub_zero
    rw [rneg_zero, radd_zero] at him
    have hmr : mr = lam1 := radd_left_cancel (a := mr) (b := lam1) (c := ⊖lam1)
      (by rw [OrdCommRing.add_comm (⊖lam1), OrdCommRing.add_left_neg]; exact hre)
    rw [hmr, him]
  exact ⟨hmu_eq, hall_pos, hcol_x⟩

theorem positive_real_sector1_real_eigenspace_simple {Ly : Nat} {v : R} (hv : 𝟎 ≺ v)
    (lam1 : R) (hlam1 : 𝟎 ≺ lam1)
    (x : LinkState (2 * Ly + 1) → R) (hx_pos : ∀ t, 𝟎 ≺ x t)
    (hx_eig : ∀ r, defectCount r = 1 → evalLCR x (transferMatR Ly v [(𝟏, r)]) = lam1 ⊗ x r)
    (basis : List (LinkState (2 * Ly + 1))) (hnd : basis.Nodup)
    (hcov : ∀ q, q ∈ basis ↔ defectCount q = 1)
    (w : LinkState (2 * Ly + 1) → R)
    (heig : ∀ s ∈ basis, lam1 ⊗ w s = rsumList (basis.map (fun t => TMatEntry Ly v t s ⊗ w t))) :
    ∀ a ∈ basis, ∀ b ∈ basis, x a ⊗ w b = x b ⊗ w a := by
  let absW : LinkState (2 * Ly + 1) → R := fun s =>
    letI := Classical.propDecidable (𝟎 ≼ w s)
    if 𝟎 ≼ w s then w s else ⊖(w s)
  have habsW : ∀ s ∈ basis, 𝟎 ≼ absW s ∧ cnormSq ⟨w s, 𝟎⟩ = absW s ⊗ absW s := fun s _ => by
    letI := Classical.propDecidable (𝟎 ≼ w s)
    dsimp only [absW]
    by_cases h : 𝟎 ≼ w s
    · rw [ite_eq_left h]
      exact ⟨h, by unfold cnormSq; rw [rmul_zero, radd_zero]⟩
    · rw [ite_eq_right h]
      rcases OrdCommRing.le_total (w s) 𝟎 with hneg | hpos
      · exact ⟨rneg_nonneg_of_nonpos hneg, by unfold cnormSq; rw [rmul_zero, radd_zero, rneg_mul_neg]⟩
      · exact absurd hpos h
  by_cases hnontriv : ∃ s₁ ∈ basis, 𝟎 ≺ absW s₁
  · have hcsum_real : ∀ (l : List (LinkState (2 * Ly + 1))) (f : LinkState (2 * Ly + 1) → R),
        csumList (l.map (fun a => (⟨f a, 𝟎⟩ : Cpx R))) = ⟨rsumList (l.map f), 𝟎⟩ := fun l f => by
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, csumList_cons, rsumList_cons, ih]
        unfold cadd; rw [OrdCommRing.zero_add]
    have hcsmul_real : ∀ c r : R, csmul c ⟨r, 𝟎⟩ = ⟨c ⊗ r, 𝟎⟩ := fun c r => by
      unfold csmul; rw [rmul_zero]
    have hceig : ∀ s ∈ basis, cmul ⟨lam1, 𝟎⟩ ⟨w s, 𝟎⟩ =
        csumList (basis.map (fun t => csmul (TMatEntry Ly v t s) ⟨w t, 𝟎⟩)) := by
      intro s hs
      have hmap : basis.map (fun t => csmul (TMatEntry Ly v t s) ⟨w t, 𝟎⟩) =
          basis.map (fun t => (⟨TMatEntry Ly v t s ⊗ w t, 𝟎⟩ : Cpx R)) :=
        List.map_congr_left fun t _ => hcsmul_real _ _
      rw [hmap, hcsum_real basis (fun t => TMatEntry Ly v t s ⊗ w t)]
      dsimp only [cmul, rsub]
      rw [rmul_zero, rzero_mul, rmul_zero, rneg_zero, radd_zero, radd_zero, heig s hs]
    have hres := (positive_real_sector1_unique_dominant_and_simple hv lam1 hlam1 x hx_pos hx_eig
      basis hnd hcov ⟨lam1, 𝟎⟩ lam1 (rle_of_lt hlam1)
      (by unfold cnormSq; rw [rmul_zero, radd_zero])
      (fun t => ⟨w t, 𝟎⟩) absW habsW hnontriv hceig).2
      (by unfold cnormSq; rw [rmul_zero, radd_zero])
    intro a ha b hb
    have hcol := congrArg Cpx.re (hres.2.2 a ha b hb)
    unfold csmul at hcol
    exact hcol
  · intro a ha b hb
    have hzero_w : ∀ q ∈ basis, w q = 𝟎 := fun q hq => by
      have hq0 := (habsW q hq).1
      have habs_zero : absW q = 𝟎 := by
        by_cases hne : absW q = 𝟎
        · exact hne
        · have hpos : 𝟎 ≺ absW q := (OrdCommRing.lt_iff_le_not_le _ _).mpr
            ⟨hq0, fun hle => hne (OrdCommRing.le_antisymm _ _ hle hq0)⟩
          exact absurd ⟨q, hq, hpos⟩ hnontriv
      have hsq : cnormSq ⟨w q, 𝟎⟩ = 𝟎 := by
        rw [(habsW q hq).2, habs_zero, rmul_zero]
      exact congrArg Cpx.re ((cnormSq_eq_zero_iff ⟨w q, 𝟎⟩).mp hsq)
    rw [hzero_w a ha, hzero_w b hb, rmul_zero, rmul_zero]

end PositiveRealDomination

/-! ## Section 9: Arbitrary-`L_y` All-Complex-Plane Exterior Spectral Domination -/

section ComplexExteriorDomination

variable {R : Type} [OrdCommRing R]

local infixl:65 " ⊞ " => OrdCommRing.add
local infixl:65 " ⊝ " => rsub
local infixl:70 " ⊗ " => OrdCommRing.mul
local prefix:75 "⊖" => OrdCommRing.neg
local notation "𝟎" => OrdCommRing.zero
local notation "𝟏" => OrdCommRing.one
local infix:50 " ≼ " => OrdCommRing.le
local infix:50 " ≺ " => OrdCommRing.lt

/-- Formal `C(R)`-linear combinations of link states on `N` sites. -/
abbrev LCC (R : Type) (N : Nat) := List (Cpx R × LinkState N)

def scaleLCC {N : Nat} (c : Cpx R) (u : LCC R N) : LCC R N :=
  u.map (fun p => (cmul c p.1, p.2))

def bindLCC {N : Nat} (op : LinkState N → LCC R N) (u : LCC R N) : LCC R N :=
  match u with
  | [] => []
  | (c, s) :: tl => scaleLCC c (op s) ++ bindLCC op tl

def evalLCC {N : Nat} (f : LinkState N → Cpx R) (u : LCC R N) : Cpx R :=
  match u with
  | [] => czero
  | (c, s) :: tl => cadd (cmul c (f s)) (evalLCC f tl)

def coeffLCC {N : Nat} (u : LCC R N) (t : LinkState N) : Cpx R :=
  evalLCC (fun s => if s = t then cone else czero) u

private theorem cmul_cadd_left (a b c : Cpx R) :
    cmul a (cadd b c) = cadd (cmul a b) (cmul a c) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩; rcases c with ⟨cx, cy⟩
  unfold cmul cadd rsub
  congr 1
  · dsimp only
    rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib, rneg_add]
    let p1 := ax ⊗ bx; let p2 := ax ⊗ cx; let q1 := ay ⊗ by'; let q2 := ay ⊗ cy
    calc (p1 ⊞ p2) ⊞ ((⊖q1) ⊞ (⊖q2))
        = p1 ⊞ (p2 ⊞ ((⊖q1) ⊞ (⊖q2))) := OrdCommRing.add_assoc _ _ _
      _ = p1 ⊞ ((⊖q1) ⊞ (p2 ⊞ (⊖q2))) := by
            congr 1; rw [← OrdCommRing.add_assoc p2, OrdCommRing.add_comm p2 (⊖q1), OrdCommRing.add_assoc]
      _ = (p1 ⊞ (⊖q1)) ⊞ (p2 ⊞ (⊖q2)) := (OrdCommRing.add_assoc _ _ _).symm
  · dsimp only
    rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    let p1 := ax ⊗ by'; let p2 := ax ⊗ cy; let q1 := ay ⊗ bx; let q2 := ay ⊗ cx
    calc (p1 ⊞ p2) ⊞ (q1 ⊞ q2)
        = p1 ⊞ (p2 ⊞ (q1 ⊞ q2)) := OrdCommRing.add_assoc _ _ _
      _ = p1 ⊞ (q1 ⊞ (p2 ⊞ q2)) := by
            congr 1; rw [← OrdCommRing.add_assoc p2, OrdCommRing.add_comm p2 q1, OrdCommRing.add_assoc]
      _ = (p1 ⊞ q1) ⊞ (p2 ⊞ q2) := (OrdCommRing.add_assoc _ _ _).symm

private theorem cmul_comm9 (a b : Cpx R) : cmul a b = cmul b a := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩
  unfold cmul
  congr 1
  · rw [OrdCommRing.mul_comm ax bx, OrdCommRing.mul_comm ay by']
  · rw [OrdCommRing.mul_comm ax by', OrdCommRing.mul_comm ay bx, OrdCommRing.add_comm]

private theorem cmul_assoc9 (a b c : Cpx R) : cmul (cmul a b) c = cmul a (cmul b c) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩; rcases c with ⟨cx, cy⟩
  unfold cmul rsub
  congr 1
  · dsimp only
    rw [rright_distrib, rneg_mul, rright_distrib, rneg_add,
        OrdCommRing.left_distrib, rmul_neg, OrdCommRing.left_distrib, rneg_add,
        OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc]
    let p1 := ax ⊗ (bx ⊗ cx); let p2 := ay ⊗ (by' ⊗ cx); let p3 := ax ⊗ (by' ⊗ cy); let p4 := ay ⊗ (bx ⊗ cy)
    calc (p1 ⊞ (⊖p2)) ⊞ ((⊖p3) ⊞ (⊖p4))
        = p1 ⊞ ((⊖p2) ⊞ ((⊖p3) ⊞ (⊖p4))) := OrdCommRing.add_assoc _ _ _
      _ = p1 ⊞ ((⊖p3) ⊞ ((⊖p2) ⊞ (⊖p4))) := by
            congr 1; rw [← OrdCommRing.add_assoc (⊖p2), OrdCommRing.add_comm (⊖p2) (⊖p3), OrdCommRing.add_assoc]
      _ = p1 ⊞ ((⊖p3) ⊞ ((⊖p4) ⊞ (⊖p2))) := by
            congr 1; congr 1; exact OrdCommRing.add_comm _ _
      _ = (p1 ⊞ (⊖p3)) ⊞ ((⊖p4) ⊞ (⊖p2)) := (OrdCommRing.add_assoc _ _ _).symm
  · dsimp only
    rw [rright_distrib, rneg_mul, rright_distrib,
        OrdCommRing.left_distrib, OrdCommRing.left_distrib, rmul_neg,
        OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc]
    let q1 := ax ⊗ (bx ⊗ cy); let q2 := ay ⊗ (by' ⊗ cy); let q3 := ax ⊗ (by' ⊗ cx); let q4 := ay ⊗ (bx ⊗ cx)
    calc (q1 ⊞ (⊖q2)) ⊞ (q3 ⊞ q4)
        = q1 ⊞ ((⊖q2) ⊞ (q3 ⊞ q4)) := OrdCommRing.add_assoc _ _ _
      _ = q1 ⊞ (q3 ⊞ ((⊖q2) ⊞ q4)) := by
            congr 1; rw [← OrdCommRing.add_assoc (⊖q2), OrdCommRing.add_comm (⊖q2) q3, OrdCommRing.add_assoc]
      _ = q1 ⊞ (q3 ⊞ (q4 ⊞ (⊖q2))) := by
            congr 1; congr 1; exact OrdCommRing.add_comm _ _
      _ = (q1 ⊞ q3) ⊞ (q4 ⊞ (⊖q2)) := (OrdCommRing.add_assoc _ _ _).symm

theorem evalLCC_append {N : Nat} (f : LinkState N → Cpx R) (u v : LCC R N) :
    evalLCC f (u ++ v) = cadd (evalLCC f u) (evalLCC f v) := by
  induction u with
  | nil => simp [evalLCC, czero_add]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [List.cons_append, evalLCC, ih, cadd_assoc]

theorem evalLCC_scaleLCC {N : Nat} (f : LinkState N → Cpx R) (k : Cpx R) (u : LCC R N) :
    evalLCC f (scaleLCC k u) = cmul k (evalLCC f u) := by
  induction u with
  | nil => simp [scaleLCC, evalLCC, cmul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [scaleLCC, List.map_cons, evalLCC] at ih ⊢
    rw [ih, cmul_cadd_left, cmul_assoc9]

theorem evalLCC_bindLCC {N : Nat} (f : LinkState N → Cpx R) (op : LinkState N → LCC R N)
    (u : LCC R N) :
    evalLCC f (bindLCC op u) = evalLCC (fun s => evalLCC f (op s)) u := by
  induction u with
  | nil => simp [bindLCC, evalLCC]
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [bindLCC, evalLCC_append, evalLCC_scaleLCC, evalLCC, ih]

theorem coeffLCC_append {N : Nat} (u v : LCC R N) (t : LinkState N) :
    coeffLCC (u ++ v) t = cadd (coeffLCC u t) (coeffLCC v t) :=
  evalLCC_append _ u v

theorem coeffLCC_bindLCC {N : Nat} (op : LinkState N → LCC R N) (u : LCC R N)
    (t : LinkState N) :
    coeffLCC (bindLCC op u) t = evalLCC (fun s => coeffLCC (op s) t) u :=
  evalLCC_bindLCC _ op u

def tlGenCpx {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Cpx R) (s : LinkState N) : LCC R N :=
  let fi : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin N := ⟨i + 1, hi⟩
  match h1 : s.partner fi, h2 : s.partner fi1 with
  | none, none => []
  | none, some b => [(cone, rewireLeftDefect s fi b hi h1 h2)]
  | some a, none => [(cone, rewireRightDefect s fi a hi h1 h2)]
  | some a, some b =>
    if heq : a = fi1 then [(v, s)]
    else [(cone, rewireTwoArcs s fi a b hi h1 h2 heq)]

def onePlusTLCpx {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Cpx R) (s : LinkState N) : LCC R N :=
  (cone, s) :: tlGenCpx i hi v s

def tlOddProdAuxCpx (Ly : Nat) (v : Cpx R) : (m : Nat) → m ≤ Ly → LCC R (2 * Ly + 1) → LCC R (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hprev : m ≤ Ly := Nat.le_of_succ_le hm
    have hi : 2 * (Ly - 1 - m) + 1 < 2 * Ly + 1 := by omega
    bindLCC (onePlusTLCpx (2 * (Ly - 1 - m)) hi v) (tlOddProdAuxCpx Ly v m hprev u)

def tlOddProdCpx (Ly : Nat) (v : Cpx R) (u : LCC R (2 * Ly + 1)) : LCC R (2 * Ly + 1) :=
  tlOddProdAuxCpx Ly v Ly (Nat.le_refl Ly) u

def tlEvenProdAuxCpx (Ly : Nat) (v : Cpx R) : (m : Nat) → m ≤ Ly → LCC R (2 * Ly + 1) → LCC R (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hprev : m ≤ Ly := Nat.le_of_succ_le hm
    have hi : (2 * m + 1) + 1 < 2 * Ly + 1 := by omega
    bindLCC (onePlusTLCpx (2 * m + 1) hi v) (tlEvenProdAuxCpx Ly v m hprev u)

def tlEvenProdCpx (Ly : Nat) (v : Cpx R) (u : LCC R (2 * Ly + 1)) : LCC R (2 * Ly + 1) :=
  tlEvenProdAuxCpx Ly v Ly (Nat.le_refl Ly) u

def transferMatCpx (Ly : Nat) (v : Cpx R) (u : LCC R (2 * Ly + 1)) : LCC R (2 * Ly + 1) :=
  tlEvenProdCpx Ly v (tlOddProdCpx Ly v u)

def TMatEntryCpx (Ly : Nat) (v : Cpx R) (t s : LinkState (2 * Ly + 1)) : Cpx R :=
  coeffLCC (transferMatCpx Ly v [(cone, s)]) t

/-- Pure degree-monomial expansion of Temperley–Lieb words: `(deg, s)` stands for `v^deg * s`. -/
abbrev StepLCR (N : Nat) := List (Nat × LinkState N)

def shiftSteps {N : Nat} (k : Nat) (u : StepLCR N) : StepLCR N :=
  u.map (fun p => (p.1 + k, p.2))

def bindSteps {N : Nat} (op : LinkState N → StepLCR N) : StepLCR N → StepLCR N
  | [] => []
  | (k, s) :: tl => shiftSteps k (op s) ++ bindSteps op tl

def tlGenStep {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N) : StepLCR N :=
  let fi : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
  let fi1 : Fin N := ⟨i + 1, hi⟩
  match h1 : s.partner fi, h2 : s.partner fi1 with
  | none, none => []
  | none, some b => [(0, rewireLeftDefect s fi b hi h1 h2)]
  | some a, none => [(0, rewireRightDefect s fi a hi h1 h2)]
  | some a, some b =>
    if heq : a = fi1 then [(1, s)]
    else [(0, rewireTwoArcs s fi a b hi h1 h2 heq)]

def onePlusTLStep {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N) : StepLCR N :=
  (0, s) :: tlGenStep i hi s

def tlOddStepsAux (Ly : Nat) : (m : Nat) → m ≤ Ly → StepLCR (2 * Ly + 1) → StepLCR (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hprev : m ≤ Ly := Nat.le_of_succ_le hm
    have hi : 2 * (Ly - 1 - m) + 1 < 2 * Ly + 1 := by omega
    bindSteps (onePlusTLStep (2 * (Ly - 1 - m)) hi) (tlOddStepsAux Ly m hprev u)

def tlOddSteps (Ly : Nat) (u : StepLCR (2 * Ly + 1)) : StepLCR (2 * Ly + 1) :=
  tlOddStepsAux Ly Ly (Nat.le_refl Ly) u

def tlEvenStepsAux (Ly : Nat) : (m : Nat) → m ≤ Ly → StepLCR (2 * Ly + 1) → StepLCR (2 * Ly + 1)
  | 0, _, u => u
  | m + 1, hm, u =>
    have hprev : m ≤ Ly := Nat.le_of_succ_le hm
    have hi : (2 * m + 1) + 1 < 2 * Ly + 1 := by omega
    bindSteps (onePlusTLStep (2 * m + 1) hi) (tlEvenStepsAux Ly m hprev u)

def tlEvenSteps (Ly : Nat) (u : StepLCR (2 * Ly + 1)) : StepLCR (2 * Ly + 1) :=
  tlEvenStepsAux Ly Ly (Nat.le_refl Ly) u

def transferSteps (Ly : Nat) (s : LinkState (2 * Ly + 1)) : StepLCR (2 * Ly + 1) :=
  tlEvenSteps Ly (tlOddSteps Ly [(0, s)])

def evalStepsCpx {N : Nat} (v : Cpx R) (u : StepLCR N) : LCC R N :=
  u.map (fun p => (cpow v p.1, p.2))

private theorem cpow_add (v : Cpx R) (a b : Nat) :
    cmul (cpow v a) (cpow v b) = cpow v (a + b) := by
  induction b with
  | zero =>
    change cmul (cpow v a) cone = cpow v a
    rw [cmul_comm9, cone_mul]
  | succ b ih =>
    change cmul (cpow v a) (cmul (cpow v b) v) = cpow v (a + (b + 1))
    rw [← cmul_assoc9, ih]
    rfl

theorem evalStepsCpx_append {N : Nat} (v : Cpx R) (u w : StepLCR N) :
    evalStepsCpx v (u ++ w) = evalStepsCpx v u ++ evalStepsCpx v w :=
  List.map_append

theorem evalStepsCpx_shiftSteps {N : Nat} (v : Cpx R) (k : Nat) (u : StepLCR N) :
    evalStepsCpx v (shiftSteps k u) = scaleLCC (cpow v k) (evalStepsCpx v u) := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, s⟩
    change (cpow v (d + k), s) :: evalStepsCpx v (shiftSteps k tl) =
      (cmul (cpow v k) (cpow v d), s) :: scaleLCC (cpow v k) (evalStepsCpx v tl)
    rw [ih, Nat.add_comm d k, cpow_add]

theorem evalStepsCpx_bindSteps {N : Nat} (v : Cpx R) (op : LinkState N → StepLCR N)
    (u : StepLCR N) :
    evalStepsCpx v (bindSteps op u) = bindLCC (fun s => evalStepsCpx v (op s)) (evalStepsCpx v u) := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, s⟩
    change evalStepsCpx v (shiftSteps k (op s) ++ bindSteps op tl) =
      scaleLCC (cpow v k) (evalStepsCpx v (op s)) ++
        bindLCC (fun t => evalStepsCpx v (op t)) (evalStepsCpx v tl)
    rw [evalStepsCpx_append, evalStepsCpx_shiftSteps, ih]

theorem evalStepsCpx_onePlusTLStep {N : Nat} (i : Nat) (hi : i + 1 < N) (v : Cpx R)
    (s : LinkState N) :
    evalStepsCpx v (onePlusTLStep i hi s) = onePlusTLCpx i hi v s := by
  unfold onePlusTLStep onePlusTLCpx tlGenStep tlGenCpx evalStepsCpx
  dsimp only
  split
  · rfl
  · rfl
  · rfl
  · split
    · simp [cpow, cone_mul]
    · rfl

private theorem bindLCC_congr_op {N : Nat} (op1 op2 : LinkState N → LCC R N)
    (h : ∀ s, op1 s = op2 s) (u : LCC R N) :
    bindLCC op1 u = bindLCC op2 u := by
  induction u with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [bindLCC, h s, ih]

theorem evalStepsCpx_transferSteps {Ly : Nat} (v : Cpx R) (s : LinkState (2 * Ly + 1)) :
    evalStepsCpx v (transferSteps Ly s) = transferMatCpx Ly v [(cone, s)] := by
  have hodd : ∀ m (hm : m ≤ Ly) (u : StepLCR (2 * Ly + 1)),
      evalStepsCpx v (tlOddStepsAux Ly m hm u) =
      tlOddProdAuxCpx Ly v m hm (evalStepsCpx v u) := by
    intro m
    induction m with
    | zero => intro _ u; rfl
    | succ m ih =>
      intro hm u
      simp only [tlOddStepsAux, tlOddProdAuxCpx, evalStepsCpx_bindSteps]
      rw [ih (Nat.le_of_succ_le hm) u]
      exact bindLCC_congr_op _ _ (fun t => evalStepsCpx_onePlusTLStep _ _ v t) _
  have heven : ∀ m (hm : m ≤ Ly) (u : StepLCR (2 * Ly + 1)),
      evalStepsCpx v (tlEvenStepsAux Ly m hm u) =
      tlEvenProdAuxCpx Ly v m hm (evalStepsCpx v u) := by
    intro m
    induction m with
    | zero => intro _ u; rfl
    | succ m ih =>
      intro hm u
      simp only [tlEvenStepsAux, tlEvenProdAuxCpx, evalStepsCpx_bindSteps]
      rw [ih (Nat.le_of_succ_le hm) u]
      exact bindLCC_congr_op _ _ (fun t => evalStepsCpx_onePlusTLStep _ _ v t) _
  unfold transferSteps transferMatCpx tlEvenSteps tlOddSteps tlEvenProdCpx tlOddProdCpx
  rw [heven Ly (Nat.le_refl Ly), hodd Ly (Nat.le_refl Ly)]
  rfl

theorem TMatEntryCpx_eq_coeff_steps {Ly : Nat} (v : Cpx R)
    (t s : LinkState (2 * Ly + 1)) :
    TMatEntryCpx Ly v t s = coeffLCC (evalStepsCpx v (transferSteps Ly s)) t := by
  unfold TMatEntryCpx
  rw [evalStepsCpx_transferSteps]

theorem onePlusTLStep_length_le {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N) :
    (onePlusTLStep i hi s).length ≤ 2 := by
  unfold onePlusTLStep tlGenStep
  dsimp only
  split <;> try (split <;> simp)
  all_goals simp

theorem bindSteps_length_le {N : Nat} (op : LinkState N → StepLCR N) (k : Nat)
    (hop : ∀ s, (op s).length ≤ k) (u : StepLCR N) :
    (bindSteps op u).length ≤ k * u.length := by
  induction u with
  | nil => simp [bindSteps]
  | cons hd tl ih =>
    rcases hd with ⟨d, s⟩
    simp only [bindSteps, List.length_append, List.length_cons, shiftSteps, List.length_map]
    have h1 := hop s
    have h2 : k * (tl.length + 1) = k + k * tl.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    omega

theorem transferSteps_length_le (Ly : Nat) (s : LinkState (2 * Ly + 1)) :
    (transferSteps Ly s).length ≤ 2 ^ (2 * Ly) := by
  have hodd : ∀ m (hm : m ≤ Ly) (u : StepLCR (2 * Ly + 1)),
      (tlOddStepsAux Ly m hm u).length ≤ 2 ^ m * u.length := by
    intro m
    induction m with
    | zero => intro _ u; simp [tlOddStepsAux]
    | succ m ih =>
      intro hm u
      simp only [tlOddStepsAux]
      have h1 := bindSteps_length_le (onePlusTLStep (2 * (Ly - 1 - m)) (by omega)) 2
        (fun t => onePlusTLStep_length_le _ _ t) (tlOddStepsAux Ly m (Nat.le_of_succ_le hm) u)
      have h2 := ih (Nat.le_of_succ_le hm) u
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc]
      exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 h2)
  have heven : ∀ m (hm : m ≤ Ly) (u : StepLCR (2 * Ly + 1)),
      (tlEvenStepsAux Ly m hm u).length ≤ 2 ^ m * u.length := by
    intro m
    induction m with
    | zero => intro _ u; simp [tlEvenStepsAux]
    | succ m ih =>
      intro hm u
      simp only [tlEvenStepsAux]
      have h1 := bindSteps_length_le (onePlusTLStep (2 * m + 1) (by omega)) 2
        (fun t => onePlusTLStep_length_le _ _ t) (tlEvenStepsAux Ly m (Nat.le_of_succ_le hm) u)
      have h2 := ih (Nat.le_of_succ_le hm) u
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.mul_assoc]
      exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 h2)
  unfold transferSteps tlEvenSteps tlOddSteps
  have h1 := heven Ly (Nat.le_refl Ly) (tlOddStepsAux Ly Ly (Nat.le_refl Ly) [(0, s)])
  have h2 := hodd Ly (Nat.le_refl Ly) [(0, s)]
  simp only [List.length_singleton, Nat.mul_one] at h2
  have hpow : 2 ^ (2 * Ly) = 2 ^ Ly * 2 ^ Ly := by
    rw [Nat.two_mul, Nat.pow_add]
  rw [hpow]
  exact Nat.le_trans h1 (Nat.mul_le_mul_left (2 ^ Ly) h2)

theorem tlGenStep_none_none {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none) (h2 : s.partner ⟨i + 1, hi⟩ = none) :
    tlGenStep i hi s = [] := by
  unfold tlGenStep; dsimp only; split
  · rfl
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1

theorem tlGenStep_none_some {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N) (b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = none) (h2 : s.partner ⟨i + 1, hi⟩ = some b) :
    tlGenStep i hi s = [(0, rewireLeftDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ b hi h1 h2)] := by
  unfold tlGenStep; dsimp only; split
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i _ heq2; cases Option.some.inj (heq2.symm.trans h2); rfl
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1

theorem tlGenStep_some_none {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N) (a : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a) (h2 : s.partner ⟨i + 1, hi⟩ = none) :
    tlGenStep i hi s = [(0, rewireRightDefect s ⟨i, Nat.lt_of_succ_lt hi⟩ a hi h1 h2)] := by
  unfold tlGenStep; dsimp only; split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; cases Option.some.inj (heq1.symm.trans h1); rfl
  · rename_i _ heq2; rw [h2] at heq2; cases heq2

theorem tlGenStep_some_some_eq {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N) (a b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a)
    (h2 : s.partner ⟨i + 1, hi⟩ = some b)
    (heq : a = ⟨i + 1, hi⟩) :
    tlGenStep i hi s = [(1, s)] := by
  unfold tlGenStep; dsimp only; split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 _
    have ha : _ = a := Option.some.inj (heq1.symm.trans h1)
    rw [dite_eq_left (ha.trans heq)]

theorem tlGenStep_some_some_ne {N : Nat} (i : Nat) (hi : i + 1 < N) (s : LinkState N) (a b : Fin N)
    (h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ = some a)
    (h2 : s.partner ⟨i + 1, hi⟩ = some b)
    (hne : a ≠ ⟨i + 1, hi⟩) :
    tlGenStep i hi s = [(0, rewireTwoArcs s ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi h1 h2 hne)] := by
  unfold tlGenStep; dsimp only; split
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i heq1 _; rw [h1] at heq1; cases heq1
  · rename_i _ heq2; rw [h2] at heq2; cases heq2
  · rename_i heq1 heq2
    cases Option.some.inj (heq1.symm.trans h1)
    cases Option.some.inj (heq2.symm.trans h2)
    rw [dite_eq_right hne]

theorem transferSteps_defectCount (Ly : Nat) (s : LinkState (2 * Ly + 1)) :
    ∀ p ∈ transferSteps Ly s, defectCount p.2 = defectCount s := by
  have hstep : ∀ (i : Nat) (hi : i + 1 < 2 * Ly + 1) (t : LinkState (2 * Ly + 1)),
      ∀ q ∈ onePlusTLStep i hi t, defectCount q.2 = defectCount t := by
    intro i hi t q hq
    unfold onePlusTLStep at hq
    simp only [List.mem_cons] at hq
    cases hq with
    | inl h => rw [h]
    | inr h =>
      cases h1 : t.partner ⟨i, Nat.lt_of_succ_lt hi⟩ with
      | none =>
        cases h2 : t.partner ⟨i + 1, hi⟩ with
        | none =>
          rw [tlGenStep_none_none i hi t h1 h2] at h; cases h
        | some b =>
          rw [tlGenStep_none_some i hi t b h1 h2] at h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h]; exact defectCount_rewireLeftDefect t ⟨i, Nat.lt_of_succ_lt hi⟩ b hi h1 h2
      | some a =>
        cases h2 : t.partner ⟨i + 1, hi⟩ with
        | none =>
          rw [tlGenStep_some_none i hi t a h1 h2] at h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h]; exact defectCount_rewireRightDefect t ⟨i, Nat.lt_of_succ_lt hi⟩ a hi h1 h2
        | some b =>
          by_cases heq : a = ⟨i + 1, hi⟩
          · rw [tlGenStep_some_some_eq i hi t a b h1 h2 heq] at h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]
          · rw [tlGenStep_some_some_ne i hi t a b h1 h2 heq] at h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rw [h]; exact defectCount_rewireTwoArcs t ⟨i, Nat.lt_of_succ_lt hi⟩ a b hi h1 h2 heq
  have hbind : ∀ (d : Nat) (op : LinkState (2 * Ly + 1) → StepLCR (2 * Ly + 1))
      (u : StepLCR (2 * Ly + 1)),
      (∀ t, defectCount t = d → ∀ q ∈ op t, defectCount q.2 = d) →
      (∀ p ∈ u, defectCount p.2 = d) →
      ∀ q ∈ bindSteps op u, defectCount q.2 = d := by
    intro d op u hop hu q hq
    induction u with
    | nil => cases hq
    | cons hd tl ih =>
      rcases hd with ⟨k, t⟩
      simp only [bindSteps, List.mem_append, shiftSteps, List.mem_map] at hq
      cases hq with
      | inl h =>
        rcases h with ⟨r, hr, rfl⟩
        exact hop t (hu (k, t) List.mem_cons_self) r hr
      | inr h =>
        exact ih (fun r hr => hu r (List.mem_cons_of_mem _ hr)) h
  have hodd : ∀ m (hm : m ≤ Ly) (u : StepLCR (2 * Ly + 1)),
      (∀ p ∈ u, defectCount p.2 = defectCount s) →
      ∀ p ∈ tlOddStepsAux Ly m hm u, defectCount p.2 = defectCount s := by
    intro m
    induction m with
    | zero => intro _ u hu; exact hu
    | succ m ih =>
      intro hm u hu
      exact hbind (defectCount s) _ _ (fun t ht q hq => ht ▸ hstep _ _ t q hq)
        (ih (Nat.le_of_succ_le hm) u hu)
  have heven : ∀ m (hm : m ≤ Ly) (u : StepLCR (2 * Ly + 1)),
      (∀ p ∈ u, defectCount p.2 = defectCount s) →
      ∀ p ∈ tlEvenStepsAux Ly m hm u, defectCount p.2 = defectCount s := by
    intro m
    induction m with
    | zero => intro _ u hu; exact hu
    | succ m ih =>
      intro hm u hu
      exact hbind (defectCount s) _ _ (fun t ht q hq => ht ▸ hstep _ _ t q hq)
        (ih (Nat.le_of_succ_le hm) u hu)
  unfold transferSteps tlEvenSteps tlOddSteps
  apply heven Ly (Nat.le_refl Ly)
  apply hodd Ly (Nat.le_refl Ly)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [hp]


private theorem countP_congr9 {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem countP_le_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, q x = true → p x = true) : l.countP q ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a List.mem_cons_self
    cases hqa : q a <;> cases hpa : p a <;> simp_all <;> omega

private theorem countP_drop_one {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (p q : α → Bool)
    (hpa : p a = true) (hqa : q a = false) (himp : ∀ x ∈ l, q x = true → p x = true) :
    l.countP q + 1 ≤ l.countP p := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    by_cases hba : b = a
    · subst hba
      have htl := countP_le_of_imp p q tl (fun x hx => himp x (List.mem_cons_of_mem b hx))
      simp [hpa, hqa]; omega
    · have hatl : a ∈ tl := by cases ha with | head => exact absurd rfl hba | tail _ hr => exact hr
      have htl := ih hnd.2 hatl (fun x hx => himp x (List.mem_cons_of_mem b hx))
      have hb := himp b List.mem_cons_self
      cases hqb : q b <;> cases hpb : p b <;> simp_all <;> omega

private theorem countP_drop_two {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (p q : α → Bool)
    (hpa : p a = true) (hpb : p b = true) (hqa : q a = false) (hqb : q b = false)
    (hsame : ∀ x ∈ l, x ≠ a → x ≠ b → q x = p x) :
    l.countP q + 2 ≤ l.countP p := by
  let mid : α → Bool := fun x => if x = b then true else q x
  have himp : ∀ x ∈ l, mid x = true → p x = true := fun x hx hmx => by
    by_cases hxb : x = b
    · subst hxb; exact hpb
    · simp only [mid, ite_eq_right hxb] at hmx
      by_cases hxa : x = a
      · subst hxa; rw [hmx] at hqa; cases hqa
      · rw [hsame x hx hxa hxb] at hmx; exact hmx
  have h1 := countP_drop_one l hnd a ha p mid hpa (by simp [mid, hab, hqa]) himp
  have h2 : l.countP q + 1 ≤ l.countP mid := by
    apply countP_drop_one l hnd b hb mid q (by simp [mid]) hqb
    intro x _ hqx
    by_cases hxb : x = b
    · subst hxb; rw [hqx] at hqb; cases hqb
    · simp [mid, hxb, hqx]
  omega

private theorem countP_inc_one9 {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (p q : α → Bool)
    (hpa : p a = false) (hqa : q a = true) (hsame : ∀ x ∈ l, x ≠ a → q x = p x) :
    l.countP q = l.countP p + 1 := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    by_cases hba : b = a
    · subst hba
      have htl : tl.countP q = tl.countP p :=
        countP_congr9 q p tl (fun x hx => hsame x (List.mem_cons_of_mem b hx) (fun h => hnd.1 (h ▸ hx)))
      simp [hpa, hqa, htl]
    · have hatl : a ∈ tl := by cases ha with | head => exact absurd rfl hba | tail _ hr => exact hr
      have htl := ih hnd.2 hatl (fun x hx hne => hsame x (List.mem_cons_of_mem b hx) hne)
      rw [hsame b List.mem_cons_self hba, htl]
      cases p b <;> simp <;> omega

private theorem countP_swap9 {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (p q : α → Bool)
    (hpa : p a = true) (hqa : q a = false) (hpb : p b = false) (hqb : q b = true)
    (hsame : ∀ x ∈ l, x ≠ a → x ≠ b → q x = p x) :
    l.countP q = l.countP p := by
  let mid : α → Bool := fun x => if x = a then false else p x
  have h1 : l.countP p = l.countP mid + 1 := by
    apply countP_inc_one9 l hnd a ha mid p (by simp [mid]) hpa
    intro x _ hxa
    simp [mid, hxa]
  have h2 : l.countP q = l.countP mid + 1 := by
    apply countP_inc_one9 l hnd b hb mid q (by simp [mid, hab.symm, hpb]) hqb
    intro x hx hxb
    by_cases hxa : x = a
    · subst hxa; simp [mid, hqa]
    · simp [mid, hxa, hsame x hx hxa hxb]
  omega

def pairedTrue {N : Nat} (s : LinkState N) (orig : Fin N → Bool) : Nat :=
  (List.finRange N).countP (fun k => decide (s.partner k ≠ none) && orig k)

structure TaggedOk {N : Nat} (s : LinkState N) (orig : Fin N → Bool) : Prop where
  symm_tag : ∀ u v : Fin N, s.partner u = some v → orig u = orig v
  defect_tag : ∀ u : Fin N, s.partner u = none → orig u = false

private theorem taggedOk_rewireLeft {N : Nat} (s : LinkState N) (orig : Fin N → Bool)
    (htok : TaggedOk s orig) (i b : Fin N) (hi : i.val + 1 < N)
    (h1 : s.partner i = none) (h2 : s.partner ⟨i.val + 1, hi⟩ = some b) :
    let i1 : Fin N := ⟨i.val + 1, hi⟩
    let s' := rewireLeftDefect s i b hi h1 h2
    let orig' : Fin N → Bool := fun k =>
      if k = i then false else if k = i1 then false else if k = b then false else orig k
    TaggedOk s' orig' ∧ pairedTrue s' orig' ≤ pairedTrue s orig := by
  intro i1 s' orig'
  have hi1_val : i1.val = i.val + 1 := rfl
  have hi_ne : i ≠ i1 := fun h => by have := congrArg Fin.val h; omega
  have hbi : b ≠ i := fun h => by have := s.symm i1 b h2; rw [h, h1] at this; cases this
  have hbi1 : b ≠ i1 := fun h => by change s.partner i1 = some b at h2; exact s.irrefl i1 (h ▸ h2)
  refine ⟨⟨fun u v huv => ?_, fun u hu => ?_⟩, ?_⟩
  · dsimp only [s', rewireLeftDefect] at huv
    have hoi : orig' i = false := by dsimp only [orig']; rw [ite_eq_left rfl]
    have hoi1 : orig' i1 = false := by dsimp only [orig']; rw [ite_eq_right hi_ne.symm, ite_eq_left rfl]
    by_cases hxu : u = i
    · rw [ite_eq_left hxu] at huv
      have hvi1 : v = i1 := (Option.some.inj huv).symm
      rw [hxu, hvi1, hoi, hoi1]
    · by_cases hxu1 : u = i1
      · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv
        have hvi : v = i := (Option.some.inj huv).symm
        rw [hxu1, hvi, hoi1, hoi]
      · by_cases hxb : u = b
        · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxb] at huv; cases huv
        · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb] at huv
          have hyi : v ≠ i := fun hy => by have := s.symm u v huv; rw [hy, h1] at this; cases this
          have hyi1 : v ≠ i1 := fun hy => by have := s.symm u v huv; rw [hy, h2] at this; exact hxb (Option.some.inj this).symm
          have hyb : v ≠ b := fun hy => by have := s.symm u v huv; rw [hy, s.symm i1 b h2] at this; exact hxu1 (Option.some.inj this).symm
          simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb,
            ite_eq_right hyi, ite_eq_right hyi1, ite_eq_right hyb]
          exact htok.symm_tag u v huv
  · by_cases hxu : u = i
    · simp only [orig', ite_eq_left hxu]
    · by_cases hxu1 : u = i1
      · simp only [orig', ite_eq_right hxu, ite_eq_left hxu1]
      · by_cases hxb : u = b
        · simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxb]
        · dsimp only [s', rewireLeftDefect] at hu
          rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb] at hu
          simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb]
          exact htok.defect_tag u hu
  · unfold pairedTrue
    apply countP_le_of_imp
    intro k _ hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
    by_cases hki : k = i
    · simp only [orig', ite_eq_left hki] at hk; cases hk.2
    · by_cases hki1 : k = i1
      · simp only [orig', ite_eq_right hki, ite_eq_left hki1] at hk; cases hk.2
      · by_cases hkb : k = b
        · simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_left hkb] at hk; cases hk.2
        · have hsp : s'.partner k = s.partner k := by
            dsimp only [s', rewireLeftDefect]; rw [ite_eq_right hki, ite_eq_right hki1, ite_eq_right hkb]
          have hor : orig' k = orig k := by
            simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_right hkb]
          rw [← hsp, ← hor]; exact hk

private theorem taggedOk_rewireRight {N : Nat} (s : LinkState N) (orig : Fin N → Bool)
    (htok : TaggedOk s orig) (i a : Fin N) (hi : i.val + 1 < N)
    (h1 : s.partner i = some a) (h2 : s.partner ⟨i.val + 1, hi⟩ = none) :
    let i1 : Fin N := ⟨i.val + 1, hi⟩
    let s' := rewireRightDefect s i a hi h1 h2
    let orig' : Fin N → Bool := fun k =>
      if k = i then false else if k = i1 then false else if k = a then false else orig k
    TaggedOk s' orig' ∧ pairedTrue s' orig' ≤ pairedTrue s orig := by
  intro i1 s' orig'
  have hi1_val : i1.val = i.val + 1 := rfl
  have hi_ne : i ≠ i1 := fun h => by have := congrArg Fin.val h; omega
  refine ⟨⟨fun u v huv => ?_, fun u hu => ?_⟩, ?_⟩
  · dsimp only [s', rewireRightDefect] at huv
    have hoi : orig' i = false := by dsimp only [orig']; rw [ite_eq_left rfl]
    have hoi1 : orig' i1 = false := by dsimp only [orig']; rw [ite_eq_right hi_ne.symm, ite_eq_left rfl]
    by_cases hxu : u = i
    · rw [ite_eq_left hxu] at huv
      have hvi1 : v = i1 := (Option.some.inj huv).symm
      rw [hxu, hvi1, hoi, hoi1]
    · by_cases hxu1 : u = i1
      · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv
        have hvi : v = i := (Option.some.inj huv).symm
        rw [hxu1, hvi, hoi1, hoi]
      · by_cases hxa : u = a
        · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa] at huv; cases huv
        · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa] at huv
          have hyi : v ≠ i := fun hy => by have := s.symm u v huv; rw [hy, h1] at this; exact hxa (Option.some.inj this).symm
          have hyi1 : v ≠ i1 := fun hy => by have := s.symm u v huv; rw [hy, h2] at this; cases this
          have hya : v ≠ a := fun hy => by have := s.symm u v huv; rw [hy, s.symm i a h1] at this; exact hxu (Option.some.inj this).symm
          simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa,
            ite_eq_right hyi, ite_eq_right hyi1, ite_eq_right hya]
          exact htok.symm_tag u v huv
  · by_cases hxu : u = i
    · simp only [orig', ite_eq_left hxu]
    · by_cases hxu1 : u = i1
      · simp only [orig', ite_eq_right hxu, ite_eq_left hxu1]
      · by_cases hxa : u = a
        · simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa]
        · dsimp only [s', rewireRightDefect] at hu
          rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa] at hu
          simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa]
          exact htok.defect_tag u hu
  · unfold pairedTrue
    apply countP_le_of_imp
    intro k _ hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
    by_cases hki : k = i
    · simp only [orig', ite_eq_left hki] at hk; cases hk.2
    · by_cases hki1 : k = i1
      · simp only [orig', ite_eq_right hki, ite_eq_left hki1] at hk; cases hk.2
      · by_cases hka : k = a
        · simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_left hka] at hk; cases hk.2
        · have hsp : s'.partner k = s.partner k := by
            dsimp only [s', rewireRightDefect]; rw [ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka]
          have hor : orig' k = orig k := by
            simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka]
          rw [← hsp, ← hor]; exact hk

private theorem taggedOk_rewireTwo {N : Nat} (s : LinkState N) (orig : Fin N → Bool)
    (htok : TaggedOk s orig) (i a b : Fin N) (hi : i.val + 1 < N)
    (h1 : s.partner i = some a) (h2 : s.partner ⟨i.val + 1, hi⟩ = some b)
    (heq : a ≠ ⟨i.val + 1, hi⟩) :
    let i1 : Fin N := ⟨i.val + 1, hi⟩
    let s' := rewireTwoArcs s i a b hi h1 h2 heq
    let orig' : Fin N → Bool := fun k =>
      if k = i then false else if k = i1 then false else
      if k = a then (orig a || orig b) else if k = b then (orig a || orig b) else orig k
    TaggedOk s' orig' ∧ pairedTrue s' orig' ≤ pairedTrue s orig := by
  intro i1 s' orig'
  have hi1_val : i1.val = i.val + 1 := rfl
  have hdist := two_arcs_distinct s i a b hi h1 h2 heq
  have hi_ne : i ≠ i1 := fun h => by have := congrArg Fin.val h; omega
  have hoa : orig i = orig a := htok.symm_tag i a h1
  have hob : orig i1 = orig b := htok.symm_tag i1 b h2
  have ho'_i : orig' i = false := by dsimp only [orig']; rw [ite_eq_left rfl]
  have ho'_i1 : orig' i1 = false := by dsimp only [orig']; rw [ite_eq_right hi_ne.symm, ite_eq_left rfl]
  have ho'_a : orig' a = (orig a || orig b) := by
    dsimp only [orig']; rw [ite_eq_right hdist.1, ite_eq_right heq, ite_eq_left rfl]
  have ho'_b : orig' b = (orig a || orig b) := by
    dsimp only [orig']
    rw [ite_eq_right hdist.2.2.1, ite_eq_right hdist.2.1, ite_eq_right hdist.2.2.2.symm, ite_eq_left rfl]
  refine ⟨⟨fun u v huv => ?_, fun u hu => ?_⟩, ?_⟩
  · dsimp only [s', rewireTwoArcs] at huv
    by_cases hxu : u = i
    · rw [ite_eq_left hxu] at huv
      have hvi : v = i1 := (Option.some.inj huv).symm
      rw [hxu, hvi, ho'_i, ho'_i1]
    · by_cases hxu1 : u = i1
      · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv
        have hvi : v = i := (Option.some.inj huv).symm
        rw [hxu1, hvi, ho'_i1, ho'_i]
      · by_cases hxa : u = a
        · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa] at huv
          have hvb : v = b := (Option.some.inj huv).symm
          rw [hxa, hvb, ho'_a, ho'_b]
        · by_cases hxb : u = b
          · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_left hxb] at huv
            have hva : v = a := (Option.some.inj huv).symm
            rw [hxb, hva, ho'_b, ho'_a]
          · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb] at huv
            have hyi : v ≠ i := fun hy => by have := s.symm u v huv; rw [hy, h1] at this; exact hxa (Option.some.inj this).symm
            have hyi1 : v ≠ i1 := fun hy => by have := s.symm u v huv; rw [hy, h2] at this; exact hxb (Option.some.inj this).symm
            have hya : v ≠ a := fun hy => by have := s.symm u v huv; rw [hy, s.symm i a h1] at this; exact hxu (Option.some.inj this).symm
            have hyb : v ≠ b := fun hy => by have := s.symm u v huv; rw [hy, s.symm i1 b h2] at this; exact hxu1 (Option.some.inj this).symm
            simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb,
              ite_eq_right hyi, ite_eq_right hyi1, ite_eq_right hya, ite_eq_right hyb]
            exact htok.symm_tag u v huv
  · by_cases hxu : u = i
    · simp only [orig', ite_eq_left hxu]
    · by_cases hxu1 : u = i1
      · simp only [orig', ite_eq_right hxu, ite_eq_left hxu1]
      · by_cases hxa : u = a
        · dsimp only [s', rewireTwoArcs] at hu
          rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa] at hu; cases hu
        · by_cases hxb : u = b
          · dsimp only [s', rewireTwoArcs] at hu
            rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_left hxb] at hu; cases hu
          · dsimp only [s', rewireTwoArcs] at hu
            rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb] at hu
            simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb]
            exact htok.defect_tag u hu
  · unfold pairedTrue
    change s.partner i = some a at h1
    change s.partner i1 = some b at h2
    have hdist' : a ≠ i ∧ b ≠ i1 ∧ b ≠ i ∧ a ≠ b := hdist
    have hs'_i : s'.partner i = some i1 := by dsimp only [s', rewireTwoArcs]; rw [ite_eq_left rfl]
    have hs'_i1 : s'.partner i1 = some i := by dsimp only [s', rewireTwoArcs]; rw [ite_eq_right hi_ne.symm, ite_eq_left rfl]
    have hs'_a : s'.partner a = some b := by dsimp only [s', rewireTwoArcs]; rw [ite_eq_right hdist'.1, ite_eq_right heq, ite_eq_left rfl]
    have hs'_b : s'.partner b = some a := by
      dsimp only [s', rewireTwoArcs]; rw [ite_eq_right hdist'.2.2.1, ite_eq_right hdist'.2.1, ite_eq_right hdist'.2.2.2.symm, ite_eq_left rfl]
    have ho'_i' : orig' i = false := ho'_i
    have ho'_i1' : orig' i1 = false := ho'_i1
    have ho'_a' : orig' a = (orig a || orig b) := ho'_a
    have ho'_b' : orig' b = (orig a || orig b) := ho'_b
    have hsi_ne : s.partner i ≠ none := by rw [h1]; simp
    have hsi1_ne : s.partner i1 ≠ none := by rw [h2]; simp
    have hsa_ne : s.partner a ≠ none := by rw [s.symm i a h1]; simp
    have hsb_ne : s.partner b ≠ none := by rw [s.symm i1 b h2]; simp
    have hs'a_ne : s'.partner a ≠ none := by rw [hs'_a]; simp
    have hs'b_ne : s'.partner b ≠ none := by rw [hs'_b]; simp
    cases ha_b : orig a <;> cases hb_b : orig b
    · apply countP_le_of_imp; intro k _ hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
      by_cases hki : k = i
      · subst hki; rw [ho'_i] at hk; cases hk.2
      · by_cases hki1 : k = i1
        · subst hki1; rw [ho'_i1] at hk; cases hk.2
        · by_cases hka : k = a
          · subst hka; rw [ho'_a, ha_b, hb_b] at hk; cases hk.2
          · by_cases hkb : k = b
            · subst hkb; rw [ho'_b, ha_b, hb_b] at hk; cases hk.2
            · have hsp : s'.partner k = s.partner k := by
                dsimp only [s', rewireTwoArcs]; rw [ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              have hor : orig' k = orig k := by
                simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              rw [← hsp, ← hor]; exact hk
    · have hswap := countP_swap9 (List.finRange N) (List.nodup_finRange N) i1 a
        (List.mem_finRange i1) (List.mem_finRange a) heq.symm
        (fun k => decide (s.partner k ≠ none) && orig k)
        (fun k => decide (s'.partner k ≠ none) && orig' k)
        (by simp [hsi1_ne, hob, hb_b])
        (by simp [ho'_i1])
        (by simp [ha_b])
        (by simp [hs'a_ne, ho'_a, hb_b])
        (fun k _ hki1 hka => by
          by_cases hki : k = i
          · rw [hki]; simp [hsi_ne, hoa, ha_b, ho'_i]
          · by_cases hkb : k = b
            · rw [hkb]; simp [hsb_ne, hb_b, hs'b_ne, ho'_b]
            · have hsp : s'.partner k = s.partner k := by
                dsimp only [s', rewireTwoArcs]; rw [ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              have hor : orig' k = orig k := by
                simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              rw [hsp, hor])
      omega
    · have hswap := countP_swap9 (List.finRange N) (List.nodup_finRange N) i b
        (List.mem_finRange i) (List.mem_finRange b) hdist'.2.2.1.symm
        (fun k => decide (s.partner k ≠ none) && orig k)
        (fun k => decide (s'.partner k ≠ none) && orig' k)
        (by simp [hsi_ne, hoa, ha_b])
        (by simp [ho'_i])
        (by simp [hb_b])
        (by simp [hs'b_ne, ho'_b, ha_b])
        (fun k _ hki hkb => by
          by_cases hki1 : k = i1
          · rw [hki1]; simp [hsi1_ne, hob, hb_b, ho'_i1]
          · by_cases hka : k = a
            · rw [hka]; simp [hsa_ne, ha_b, hs'a_ne, ho'_a]
            · have hsp : s'.partner k = s.partner k := by
                dsimp only [s', rewireTwoArcs]; rw [ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              have hor : orig' k = orig k := by
                simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              rw [hsp, hor])
      omega
    · have hdrop := countP_drop_two (List.finRange N) (List.nodup_finRange N) i i1
        (List.mem_finRange i) (List.mem_finRange i1) hi_ne
        (fun k => decide (s.partner k ≠ none) && orig k)
        (fun k => decide (s'.partner k ≠ none) && orig' k)
        (by simp [hsi_ne, hoa, ha_b])
        (by simp [hsi1_ne, hob, hb_b])
        (by simp [ho'_i])
        (by simp [ho'_i1])
        (fun k _ hki hki1 => by
          by_cases hka : k = a
          · rw [hka]; simp [hsa_ne, ha_b, hs'a_ne, ho'_a]
          · by_cases hkb : k = b
            · rw [hkb]; simp [hsb_ne, hb_b, hs'b_ne, ho'_b]
            · have hsp : s'.partner k = s.partner k := by
                dsimp only [s', rewireTwoArcs]; rw [ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              have hor : orig' k = orig k := by
                simp only [orig', ite_eq_right hki, ite_eq_right hki1, ite_eq_right hka, ite_eq_right hkb]
              rw [hsp, hor])
      omega

def OddInv (Ly m : Nat) (s : LinkState (2 * Ly + 1)) (orig : Fin (2 * Ly + 1) → Bool) : Prop :=
  TaggedOk s orig ∧
  ∀ u v : Fin (2 * Ly + 1), s.partner u = some v → u.val < v.val → orig u = false →
    ∃ j : Nat, Ly - m ≤ j ∧ u.val = 2 * j ∧ v.val = 2 * j + 1

def EvenInv (Ly m : Nat) (s : LinkState (2 * Ly + 1)) (orig : Fin (2 * Ly + 1) → Bool) : Prop :=
  TaggedOk s orig ∧
  ∀ u v : Fin (2 * Ly + 1), s.partner u = some v → u.val < v.val → orig u = false →
    v.val ≤ 2 * m + 1 ∨ ∃ j : Nat, u.val = 2 * j ∧ v.val = 2 * j + 1

private theorem mem_bindSteps_iff {N : Nat} (op : LinkState N → StepLCR N) (u : StepLCR N)
    (q : Nat × LinkState N) :
    q ∈ bindSteps op u → ∃ r ∈ u, ∃ d t, (d, t) ∈ op r.2 ∧ q = (d + r.1, t) := by
  intro hq
  induction u with
  | nil => cases hq
  | cons hd tl ih =>
    rcases hd with ⟨rk, rs⟩
    simp only [bindSteps, List.mem_append, shiftSteps, List.mem_map] at hq
    cases hq with
    | inl h => rcases h with ⟨⟨d, t⟩, hdt, heq⟩; exact ⟨(rk, rs), List.mem_cons_self, d, t, hdt, heq.symm⟩
    | inr h => rcases ih h with ⟨r, hr, d, t, hdt, heq⟩; exact ⟨r, List.mem_cons_of_mem _ hr, d, t, hdt, heq⟩

theorem transferSteps_deg_le (Ly : Nat) (s₀ : LinkState (2 * Ly + 1)) :
    ∀ p ∈ transferSteps Ly s₀, p.1 ≤ arcCount s₀ := by
  let orig0 : Fin (2 * Ly + 1) → Bool := fun k => decide (s₀.partner k ≠ none)
  have hpt0 : pairedTrue s₀ orig0 = pairedCount s₀ := by
    unfold pairedTrue pairedCount
    apply countP_congr9 _ _ (List.finRange (2 * Ly + 1))
    intro x _; dsimp only [orig0]; cases decide (s₀.partner x ≠ none) <;> rfl
  have hodd0 : OddInv Ly 0 s₀ orig0 := by
    refine ⟨⟨fun u v huv => ?_, fun u hu => ?_⟩, fun u v huv _ horg => ?_⟩
    · have hu : s₀.partner u ≠ none := by rw [huv]; simp
      have hv : s₀.partner v ≠ none := by rw [s₀.symm u v huv]; simp
      simp [orig0, hu, hv]
    · simp [orig0, hu]
    · have hu : s₀.partner u ≠ none := by rw [huv]; simp
      simp [orig0, hu] at horg
  -- Layer 1 induction
  have hlayer1 : ∀ m (hm : m ≤ Ly) (p : Nat × LinkState (2 * Ly + 1)),
      p ∈ tlOddStepsAux Ly m hm [(0, s₀)] →
      ∃ orig, OddInv Ly m p.2 orig ∧ 2 * p.1 + pairedTrue p.2 orig ≤ pairedCount s₀ := by
    intro m
    induction m with
    | zero =>
      intro hm p hp
      simp only [tlOddStepsAux, List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp]; exact ⟨orig0, hodd0, by simp [hpt0]⟩
    | succ m ih =>
      intro hm p hp
      rcases p with ⟨pk, ps⟩
      simp only [tlOddStepsAux] at hp
      rcases mem_bindSteps_iff _ _ (pk, ps) hp with ⟨⟨rk, rs⟩, hrs_mem, d, t, hdt, hp_eq⟩
      cases hp_eq
      rcases ih (Nat.le_of_succ_le hm) (rk, rs) hrs_mem with ⟨orig, hinv, hdeg⟩
      dsimp only at hinv hdeg
      let iVal := 2 * (Ly - 1 - m)
      have hi : iVal + 1 < 2 * Ly + 1 := by omega
      let i : Fin (2 * Ly + 1) := ⟨iVal, Nat.lt_of_succ_lt hi⟩
      let i1 : Fin (2 * Ly + 1) := ⟨iVal + 1, hi⟩
      have hi_val : i.val = iVal := rfl
      have hi1_val : i1.val = iVal + 1 := rfl
      have hi_ne : i ≠ i1 := fun h => by have := congrArg Fin.val h; omega
      have hnot_false : ∀ u v, rs.partner u = some v → (u = i ∨ u = i1) → orig u = true := by
        intro u v huv hor
        by_cases hof : orig u = true
        · exact hof
        · have hf : orig u = false := by cases h : orig u <;> simp_all
          rcases Nat.lt_trichotomy u.val v.val with huv_lt | huv_eq | hvu_lt
          · rcases hinv.2 u v huv huv_lt hf with ⟨j, hj, hu2, hv2⟩
            rcases hor with rfl | rfl <;> omega
          · have hvu : u = v := Fin.ext huv_eq
            rw [← hvu] at huv
            exact absurd huv (rs.irrefl u)
          · have hvf : orig v = false := (hinv.1.symm_tag u v huv).symm.trans hf
            rcases hinv.2 v u (rs.symm u v huv) hvu_lt hvf with ⟨j, hj, hv2, hu2⟩
            rcases hor with rfl | rfl <;> omega
      unfold onePlusTLStep at hdt
      simp only [List.mem_cons] at hdt
      cases hdt with
      | inl hid =>
        rcases Prod.mk.inj hid with ⟨hd_eq, ht_eq⟩
        rw [hd_eq, ht_eq]
        refine ⟨orig, ⟨hinv.1, fun u v huv huv_lt hf => ?_⟩, ?_⟩
        · rcases hinv.2 u v huv huv_lt hf with ⟨j, hj, hu2, hv2⟩
          exact ⟨j, by omega, hu2, hv2⟩
        · change 2 * (0 + rk) + pairedTrue rs orig ≤ pairedCount s₀; omega
      | inr hgen =>
        cases h1 : rs.partner i with
        | none =>
          cases h2 : rs.partner i1 with
          | none => rw [tlGenStep_none_none iVal hi rs h1 h2] at hgen; cases hgen
          | some b =>
            rw [tlGenStep_none_some iVal hi rs b h1 h2] at hgen
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
            rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
            rw [hd_eq, ht_eq]
            rcases taggedOk_rewireLeft rs orig hinv.1 i b hi h1 h2 with ⟨htok', hpt'⟩
            let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
              if k = i then false else if k = i1 then false else if k = b then false else orig k
            refine ⟨orig', ⟨htok', fun u v huv huv_lt hf => ?_⟩, ?_⟩
            · dsimp only [rewireLeftDefect] at huv
              by_cases hxu : u = i
              · rw [ite_eq_left hxu] at huv; have hvi := (Option.some.inj huv).symm
                rw [hxu, hvi]; dsimp only [iVal] at hi_val hi1_val
                exact ⟨Ly - 1 - m, by omega, hi_val, hi1_val⟩
              · by_cases hxu1 : u = i1
                · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu1, hvi] at huv_lt; change i1.val < i.val at huv_lt; omega
                · by_cases hxb : u = b
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxb] at huv; cases huv
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb] at huv
                    have hf0 : orig u = false := by
                      simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb] at hf
                      exact hf
                    rcases hinv.2 u v huv huv_lt hf0 with ⟨j, hj, hu2, hv2⟩
                    exact ⟨j, by omega, hu2, hv2⟩
            · have hpt'' : pairedTrue (rewireLeftDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ b hi h1 h2) orig' ≤
                  pairedTrue rs orig := hpt'
              change 2 * (0 + rk) + pairedTrue (rewireLeftDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ b hi h1 h2) orig' ≤
                pairedCount s₀
              omega
        | some a =>
          cases h2 : rs.partner i1 with
          | none =>
            rw [tlGenStep_some_none iVal hi rs a h1 h2] at hgen
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
            rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
            rw [hd_eq, ht_eq]
            rcases taggedOk_rewireRight rs orig hinv.1 i a hi h1 h2 with ⟨htok', hpt'⟩
            let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
              if k = i then false else if k = i1 then false else if k = a then false else orig k
            refine ⟨orig', ⟨htok', fun u v huv huv_lt hf => ?_⟩, ?_⟩
            · dsimp only [rewireRightDefect] at huv
              by_cases hxu : u = i
              · rw [ite_eq_left hxu] at huv; have hvi := (Option.some.inj huv).symm
                rw [hxu, hvi]; dsimp only [iVal] at hi_val hi1_val
                exact ⟨Ly - 1 - m, by omega, hi_val, hi1_val⟩
              · by_cases hxu1 : u = i1
                · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu1, hvi] at huv_lt; change i1.val < i.val at huv_lt; omega
                · by_cases hxa : u = a
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa] at huv; cases huv
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa] at huv
                    have hf0 : orig u = false := by
                      simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa] at hf
                      exact hf
                    rcases hinv.2 u v huv huv_lt hf0 with ⟨j, hj, hu2, hv2⟩
                    exact ⟨j, by omega, hu2, hv2⟩
            · have hpt'' : pairedTrue (rewireRightDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ a hi h1 h2) orig' ≤
                  pairedTrue rs orig := hpt'
              change 2 * (0 + rk) + pairedTrue (rewireRightDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ a hi h1 h2) orig' ≤
                pairedCount s₀
              omega
          | some b =>
            by_cases heq : a = i1
            · rw [tlGenStep_some_some_eq iVal hi rs a b h1 h2 heq] at hgen
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
              rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
              rw [hd_eq, ht_eq]
              let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
                if k = i then false else if k = i1 then false else orig k
              have hoi : orig i = true := hnot_false i a h1 (Or.inl rfl)
              have hoi1 : orig i1 = true := hnot_false i1 b h2 (Or.inr rfl)
              have hpt_drop : pairedTrue rs orig' + 2 ≤ pairedTrue rs orig := by
                unfold pairedTrue
                apply countP_drop_two (List.finRange _) (List.nodup_finRange _) i i1
                  (List.mem_finRange _) (List.mem_finRange _) hi_ne
                  _ _ (by simp [h1, hoi]) (by simp [h2, hoi1]) (by simp [orig'])
                  (by simp [orig', hi_ne.symm])
                  (fun x _ hxi hxi1 => by simp only [orig', ite_eq_right hxi, ite_eq_right hxi1])
              have h1' : rs.partner i = some i1 := heq ▸ h1
              have h2' : rs.partner i1 = some b := h2
              have hbi : b = i := Option.some.inj (h2'.symm.trans (rs.symm i i1 h1'))
              have ho'_i : orig' i = false := by dsimp only [orig']; rw [ite_eq_left rfl]
              have ho'_i1 : orig' i1 = false := by dsimp only [orig']; rw [ite_eq_right hi_ne.symm, ite_eq_left rfl]
              refine ⟨orig', ⟨⟨fun u v huv => ?_, fun u hu => ?_⟩, fun u v huv huv_lt hf => ?_⟩, ?_⟩
              · by_cases hxu : u = i
                · rw [hxu, h1'] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu, hvi, ho'_i, ho'_i1]
                · by_cases hxu1 : u = i1
                  · rw [hxu1, h2'] at huv; have hvb := (Option.some.inj huv).symm
                    rw [hxu1, hvb, hbi, ho'_i1, ho'_i]
                  · have hyi : v ≠ i := fun hy => by
                      have := rs.symm u v huv; rw [hy, h1'] at this; exact hxu1 (Option.some.inj this).symm
                    have hyi1 : v ≠ i1 := fun hy => by
                      have := rs.symm u v huv; rw [hy, h2'] at this; exact hxu ((Option.some.inj this).symm.trans hbi)
                    simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hyi, ite_eq_right hyi1]
                    exact hinv.1.symm_tag u v huv
              · by_cases hxu : u = i
                · simp only [orig', ite_eq_left hxu]
                · by_cases hxu1 : u = i1
                  · simp only [orig', ite_eq_right hxu, ite_eq_left hxu1]
                  · simp only [orig', ite_eq_right hxu, ite_eq_right hxu1]
                    exact hinv.1.defect_tag u hu
              · by_cases hxu : u = i
                · rw [hxu, h1'] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu, hvi]; dsimp only [iVal] at hi_val hi1_val
                  exact ⟨Ly - 1 - m, by omega, hi_val, hi1_val⟩
                · by_cases hxu1 : u = i1
                  · rw [hxu1, h2'] at huv; have hvb := (Option.some.inj huv).symm
                    rw [hxu1, hvb, hbi] at huv_lt; omega
                  · simp only [orig', ite_eq_right hxu, ite_eq_right hxu1] at hf
                    rcases hinv.2 u v huv huv_lt hf with ⟨j, hj, hu2, hv2⟩
                    exact ⟨j, by omega, hu2, hv2⟩
              · change 2 * (1 + rk) + pairedTrue rs orig' ≤ pairedCount s₀; omega
            · rw [tlGenStep_some_some_ne iVal hi rs a b h1 h2 heq] at hgen
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
              rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
              rw [hd_eq, ht_eq]
              rcases taggedOk_rewireTwo rs orig hinv.1 i a b hi h1 h2 heq with ⟨htok', _⟩
              have hoi : orig i = true := hnot_false i a h1 (Or.inl rfl)
              have hoi1 : orig i1 = true := hnot_false i1 b h2 (Or.inr rfl)
              have hoa : orig a = true := (hinv.1.symm_tag i a h1).symm.trans hoi
              have hob : orig b = true := (hinv.1.symm_tag i1 b h2).symm.trans hoi1
              let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
                if k = i then false else if k = i1 then false else
                if k = a then (orig a || orig b) else if k = b then (orig a || orig b) else orig k
              have hdist := two_arcs_distinct rs i a b hi h1 h2 heq
              have h1' : rs.partner i = some a := h1
              have h2' : rs.partner i1 = some b := h2
              have ho'_i : orig' i = false := by dsimp only [orig']; rw [ite_eq_left rfl]
              have ho'_i1 : orig' i1 = false := by dsimp only [orig']; rw [ite_eq_right hi_ne.symm, ite_eq_left rfl]
              have ho'_a : orig' a = true := by
                dsimp only [orig']; rw [ite_eq_right hdist.1, ite_eq_right heq, ite_eq_left rfl, hoa, hob]; rfl
              have ho'_b : orig' b = true := by
                dsimp only [orig']
                rw [ite_eq_right hdist.2.2.1, ite_eq_right hdist.2.1, ite_eq_right hdist.2.2.2.symm, ite_eq_left rfl, hoa, hob]; rfl
              have hpt_drop2 : pairedTrue (rewireTwoArcs rs i a b hi h1 h2 heq) orig' + 2 ≤ pairedTrue rs orig := by
                unfold pairedTrue
                apply countP_drop_two (List.finRange _) (List.nodup_finRange _) i i1
                  (List.mem_finRange _) (List.mem_finRange _) hi_ne
                  _ _ (by simp [h1', hoi]) (by simp [h2', hoi1])
                  (by simp [ho'_i]) (by simp [ho'_i1])
                  (fun x _ hxi hxi1 => by
                    by_cases hxa : x = a
                    · rw [hxa]
                      have hspa : (rewireTwoArcs rs i a b hi h1 h2 heq).partner a = some b := by
                        dsimp only [rewireTwoArcs]; rw [ite_eq_right hdist.1, ite_eq_right heq, ite_eq_left rfl]
                      simp [hspa, rs.symm i a h1', hoa, ho'_a]
                    · by_cases hxb : x = b
                      · rw [hxb]
                        have hspb : (rewireTwoArcs rs i a b hi h1 h2 heq).partner b = some a := by
                          dsimp only [rewireTwoArcs]; rw [ite_eq_right hdist.2.2.1, ite_eq_right hdist.2.1, ite_eq_right hdist.2.2.2.symm, ite_eq_left rfl]
                        simp [hspb, rs.symm i1 b h2', hob, ho'_b]
                      · have hsp : (rewireTwoArcs rs i a b hi h1 h2 heq).partner x = rs.partner x := by
                          dsimp only [rewireTwoArcs]; rw [ite_eq_right hxi, ite_eq_right hxi1, ite_eq_right hxa, ite_eq_right hxb]
                        have hor : orig' x = orig x := by
                          simp only [orig', ite_eq_right hxi, ite_eq_right hxi1, ite_eq_right hxa, ite_eq_right hxb]
                        rw [hsp, hor])
              refine ⟨orig', ⟨htok', fun u v huv huv_lt hf => ?_⟩, ?_⟩
              · dsimp only [rewireTwoArcs] at huv
                by_cases hxu : u = i
                · rw [ite_eq_left hxu] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu, hvi]; dsimp only [iVal] at hi_val hi1_val
                  exact ⟨Ly - 1 - m, by omega, hi_val, hi1_val⟩
                · by_cases hxu1 : u = i1
                  · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv; have hvi := (Option.some.inj huv).symm
                    rw [hxu1, hvi] at huv_lt; change i1.val < i.val at huv_lt; omega
                  · by_cases hxa : u = a
                    · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa] at huv
                      rw [hxa, ho'_a] at hf; cases hf
                    · by_cases hxb : u = b
                      · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_left hxb] at huv
                        rw [hxb, ho'_b] at hf; cases hf
                      · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb] at huv
                        simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb] at hf
                        rcases hinv.2 u v huv huv_lt hf with ⟨j, hj, hu2, hv2⟩
                        exact ⟨j, by omega, hu2, hv2⟩
              · change 2 * (0 + rk) + pairedTrue (rewireTwoArcs rs i a b hi h1 h2 heq) orig' ≤ pairedCount s₀; omega
  -- Layer 2 induction
  have heven0 : ∀ p ∈ tlOddSteps Ly [(0, s₀)],
      ∃ orig, EvenInv Ly 0 p.2 orig ∧ 2 * p.1 + pairedTrue p.2 orig ≤ pairedCount s₀ := by
    intro p hp
    rcases hlayer1 Ly (Nat.le_refl Ly) p hp with ⟨orig, hinv, hdeg⟩
    exact ⟨orig, ⟨hinv.1, fun u v huv huv_lt hf => by
      rcases hinv.2 u v huv huv_lt hf with ⟨j, _, hu2, hv2⟩
      exact Or.inr ⟨j, hu2, hv2⟩⟩, hdeg⟩
  have hlayer2 : ∀ m (hm : m ≤ Ly) (p : Nat × LinkState (2 * Ly + 1)),
      p ∈ tlEvenStepsAux Ly m hm (tlOddSteps Ly [(0, s₀)]) →
      ∃ orig, EvenInv Ly m p.2 orig ∧ 2 * p.1 + pairedTrue p.2 orig ≤ pairedCount s₀ := by
    intro m
    induction m with
    | zero => intro _ p hp; exact heven0 p hp
    | succ m ih =>
      intro hm p hp
      rcases p with ⟨pk, ps⟩
      simp only [tlEvenStepsAux] at hp
      rcases mem_bindSteps_iff _ _ (pk, ps) hp with ⟨⟨rk, rs⟩, hrs_mem, d, t, hdt, hp_eq⟩
      cases hp_eq
      rcases ih (Nat.le_of_succ_le hm) (rk, rs) hrs_mem with ⟨orig, hinv, hdeg⟩
      dsimp only at hinv hdeg
      let iVal := 2 * m + 1
      have hi : iVal + 1 < 2 * Ly + 1 := by omega
      let i : Fin (2 * Ly + 1) := ⟨iVal, Nat.lt_of_succ_lt hi⟩
      let i1 : Fin (2 * Ly + 1) := ⟨iVal + 1, hi⟩
      have hi_val : i.val = iVal := rfl
      have hi1_val : i1.val = iVal + 1 := rfl
      have hi_ne : i ≠ i1 := fun h => by have := congrArg Fin.val h; omega
      unfold onePlusTLStep at hdt
      simp only [List.mem_cons] at hdt
      cases hdt with
      | inl hid =>
        rcases Prod.mk.inj hid with ⟨hd_eq, ht_eq⟩
        rw [hd_eq, ht_eq]
        refine ⟨orig, ⟨hinv.1, fun u v huv huv_lt hf => ?_⟩, ?_⟩
        · rcases hinv.2 u v huv huv_lt hf with hle | hex
          · exact Or.inl (by omega)
          · exact Or.inr hex
        · change 2 * (0 + rk) + pairedTrue rs orig ≤ pairedCount s₀; omega
      | inr hgen =>
        cases h1 : rs.partner i with
        | none =>
          cases h2 : rs.partner i1 with
          | none => rw [tlGenStep_none_none iVal hi rs h1 h2] at hgen; cases hgen
          | some b =>
            rw [tlGenStep_none_some iVal hi rs b h1 h2] at hgen
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
            rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
            rw [hd_eq, ht_eq]
            rcases taggedOk_rewireLeft rs orig hinv.1 i b hi h1 h2 with ⟨htok', hpt'⟩
            let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
              if k = i then false else if k = i1 then false else if k = b then false else orig k
            refine ⟨orig', ⟨htok', fun u v huv huv_lt hf => ?_⟩, ?_⟩
            · dsimp only [rewireLeftDefect] at huv
              by_cases hxu : u = i
              · rw [ite_eq_left hxu] at huv; have hvi := (Option.some.inj huv).symm
                rw [hxu, hvi]; exact Or.inl (by dsimp only [iVal] at hi1_val; omega)
              · by_cases hxu1 : u = i1
                · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu1, hvi] at huv_lt; change i1.val < i.val at huv_lt; omega
                · by_cases hxb : u = b
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxb] at huv; cases huv
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb] at huv
                    have hf0 : orig u = false := by
                      simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxb] at hf; exact hf
                    rcases hinv.2 u v huv huv_lt hf0 with hle | hex
                    · exact Or.inl (by omega)
                    · exact Or.inr hex
            · have hpt'' : pairedTrue (rewireLeftDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ b hi h1 h2) orig' ≤
                  pairedTrue rs orig := hpt'
              change 2 * (0 + rk) + pairedTrue (rewireLeftDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ b hi h1 h2) orig' ≤
                pairedCount s₀
              omega
        | some a =>
          cases h2 : rs.partner i1 with
          | none =>
            rw [tlGenStep_some_none iVal hi rs a h1 h2] at hgen
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
            rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
            rw [hd_eq, ht_eq]
            rcases taggedOk_rewireRight rs orig hinv.1 i a hi h1 h2 with ⟨htok', hpt'⟩
            let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
              if k = i then false else if k = i1 then false else if k = a then false else orig k
            refine ⟨orig', ⟨htok', fun u v huv huv_lt hf => ?_⟩, ?_⟩
            · dsimp only [rewireRightDefect] at huv
              by_cases hxu : u = i
              · rw [ite_eq_left hxu] at huv; have hvi := (Option.some.inj huv).symm
                rw [hxu, hvi]; exact Or.inl (by dsimp only [iVal] at hi1_val; omega)
              · by_cases hxu1 : u = i1
                · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu1, hvi] at huv_lt; change i1.val < i.val at huv_lt; omega
                · by_cases hxa : u = a
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa] at huv; cases huv
                  · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa] at huv
                    have hf0 : orig u = false := by
                      simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa] at hf; exact hf
                    rcases hinv.2 u v huv huv_lt hf0 with hle | hex
                    · exact Or.inl (by omega)
                    · exact Or.inr hex
            · have hpt'' : pairedTrue (rewireRightDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ a hi h1 h2) orig' ≤
                  pairedTrue rs orig := hpt'
              change 2 * (0 + rk) + pairedTrue (rewireRightDefect rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ a hi h1 h2) orig' ≤
                pairedCount s₀
              omega
          | some b =>
            by_cases heq : a = i1
            · rw [tlGenStep_some_some_eq iVal hi rs a b h1 h2 heq] at hgen
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
              rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
              rw [hd_eq, ht_eq]
              have h1' : rs.partner i = some i1 := heq ▸ h1
              have h2' : rs.partner i1 = some b := h2
              have hoi : orig i = true := by
                apply Classical.byContradiction
                intro hbad
                have hf : orig i = false := by cases h : orig i <;> simp_all
                dsimp only [iVal] at hi_val hi1_val
                rcases hinv.2 i i1 h1' (by omega) hf with hle | ⟨j, hj1, _⟩ <;> omega
              have hoi1 : orig i1 = true := (hinv.1.symm_tag i i1 h1').symm.trans hoi
              let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
                if k = i then false else if k = i1 then false else orig k
              have hpt_drop : pairedTrue rs orig' + 2 ≤ pairedTrue rs orig := by
                unfold pairedTrue
                apply countP_drop_two (List.finRange _) (List.nodup_finRange _) i i1
                  (List.mem_finRange _) (List.mem_finRange _) hi_ne
                  _ _ (by simp [h1, hoi]) (by simp [h2, hoi1])
                  (by simp [orig']) (by simp [orig', hi_ne.symm])
                  (fun x _ hxi hxi1 => by simp only [orig', ite_eq_right hxi, ite_eq_right hxi1])
              have hbi : b = i := Option.some.inj (h2'.symm.trans (rs.symm i i1 h1'))
              have ho'_i : orig' i = false := by dsimp only [orig']; rw [ite_eq_left rfl]
              have ho'_i1 : orig' i1 = false := by dsimp only [orig']; rw [ite_eq_right hi_ne.symm, ite_eq_left rfl]
              refine ⟨orig', ⟨⟨fun u v huv => ?_, fun u hu => ?_⟩, fun u v huv huv_lt hf => ?_⟩, ?_⟩
              · by_cases hxu : u = i
                · rw [hxu, h1'] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu, hvi, ho'_i, ho'_i1]
                · by_cases hxu1 : u = i1
                  · rw [hxu1, h2'] at huv; have hvb := (Option.some.inj huv).symm
                    rw [hxu1, hvb, hbi, ho'_i1, ho'_i]
                  · have hyi : v ≠ i := fun hy => by
                      have := rs.symm u v huv; rw [hy, h1'] at this; exact hxu1 (Option.some.inj this).symm
                    have hyi1 : v ≠ i1 := fun hy => by
                      have := rs.symm u v huv; rw [hy, h2'] at this; exact hxu ((Option.some.inj this).symm.trans hbi)
                    simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hyi, ite_eq_right hyi1]
                    exact hinv.1.symm_tag u v huv
              · by_cases hxu : u = i
                · simp only [orig', ite_eq_left hxu]
                · by_cases hxu1 : u = i1
                  · simp only [orig', ite_eq_right hxu, ite_eq_left hxu1]
                  · simp only [orig', ite_eq_right hxu, ite_eq_right hxu1]
                    exact hinv.1.defect_tag u hu
              · by_cases hxu : u = i
                · rw [hxu, h1'] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu, hvi]; exact Or.inl (by dsimp only [iVal] at hi1_val; omega)
                · by_cases hxu1 : u = i1
                  · rw [hxu1, h2'] at huv; have hvb := (Option.some.inj huv).symm
                    rw [hxu1, hvb, hbi] at huv_lt; omega
                  · simp only [orig', ite_eq_right hxu, ite_eq_right hxu1] at hf
                    rcases hinv.2 u v huv huv_lt hf with hle | hex
                    · exact Or.inl (by omega)
                    · exact Or.inr hex
              · change 2 * (1 + rk) + pairedTrue rs orig' ≤ pairedCount s₀; omega
            · rw [tlGenStep_some_some_ne iVal hi rs a b h1 h2 heq] at hgen
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hgen
              rcases Prod.mk.inj hgen with ⟨hd_eq, ht_eq⟩
              rw [hd_eq, ht_eq]
              rcases taggedOk_rewireTwo rs orig hinv.1 i a b hi h1 h2 heq with ⟨htok', hpt'⟩
              have hdist := two_arcs_distinct rs i a b hi h1 h2 heq
              let orig' : Fin (2 * Ly + 1) → Bool := fun k =>
                if k = i then false else if k = i1 then false else
                if k = a then (orig a || orig b) else if k = b then (orig a || orig b) else orig k
              refine ⟨orig', ⟨htok', fun u v huv huv_lt hf => ?_⟩, ?_⟩
              · dsimp only [rewireTwoArcs] at huv
                by_cases hxu : u = i
                · rw [ite_eq_left hxu] at huv; have hvi := (Option.some.inj huv).symm
                  rw [hxu, hvi]; exact Or.inl (by dsimp only [iVal] at hi1_val; omega)
                · by_cases hxu1 : u = i1
                  · rw [ite_eq_right hxu, ite_eq_left hxu1] at huv; have hvi := (Option.some.inj huv).symm
                    rw [hxu1, hvi] at huv_lt; change i1.val < i.val at huv_lt; omega
                  · by_cases hxa : u = a
                    · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_left hxa] at huv
                      rw [hxa] at hf
                      have hor_false : (orig a || orig b) = false := by
                        dsimp only [orig'] at hf
                        rw [ite_eq_right hdist.1, ite_eq_right heq, ite_eq_left rfl] at hf
                        exact hf
                      have hoa_f : orig a = false := by
                        cases h1' : orig a <;> cases h2' : orig b <;> rw [h1', h2'] at hor_false <;> simp_all
                      have hob_f : orig b = false := by
                        cases h1' : orig a <;> cases h2' : orig b <;> rw [h1', h2'] at hor_false <;> simp_all
                      have ha_le : a.val ≤ 2 * m + 1 := by
                        rcases Nat.lt_trichotomy a.val i.val with hai | hai | hia
                        · omega
                        · exact absurd (Fin.ext hai) hdist.1
                        · rcases hinv.2 i a h1 hia ((hinv.1.symm_tag i a h1).trans hoa_f) with hle | ⟨j, hj1, _⟩
                          · exact hle
                          · dsimp only [iVal] at hi_val; omega
                      have hb_le : b.val ≤ 2 * (m + 1) + 1 := by
                        rcases Nat.lt_trichotomy b.val i1.val with hbi1 | hbi1 | hi1b
                        · omega
                        · exact absurd (Fin.ext hbi1) hdist.2.1
                        · rcases hinv.2 i1 b h2 hi1b ((hinv.1.symm_tag i1 b h2).trans hob_f) with hle | ⟨j, hj1, hj2⟩
                          · omega
                          · dsimp only [iVal] at hi1_val; omega
                      have hvb := (Option.some.inj huv).symm
                      rw [hvb]; exact Or.inl hb_le
                    · by_cases hxb : u = b
                      · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_left hxb] at huv
                        rw [hxb] at hf
                        have hor_false : (orig a || orig b) = false := by
                          dsimp only [orig'] at hf
                          rw [ite_eq_right hdist.2.2.1, ite_eq_right hdist.2.1, ite_eq_right hdist.2.2.2.symm, ite_eq_left rfl] at hf
                          exact hf
                        have hoa_f : orig a = false := by
                          cases h1' : orig a <;> cases h2' : orig b <;> rw [h1', h2'] at hor_false <;> simp_all
                        have ha_le : a.val ≤ 2 * m + 1 := by
                          rcases Nat.lt_trichotomy a.val i.val with hai | hai | hia
                          · omega
                          · exact absurd (Fin.ext hai) hdist.1
                          · rcases hinv.2 i a h1 hia ((hinv.1.symm_tag i a h1).trans hoa_f) with hle | ⟨j, hj1, _⟩
                            · exact hle
                            · dsimp only [iVal] at hi_val; omega
                        have hva := (Option.some.inj huv).symm
                        rw [hva]; exact Or.inl (by omega)
                      · rw [ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb] at huv
                        simp only [orig', ite_eq_right hxu, ite_eq_right hxu1, ite_eq_right hxa, ite_eq_right hxb] at hf
                        rcases hinv.2 u v huv huv_lt hf with hle | hex
                        · exact Or.inl (by omega)
                        · exact Or.inr hex
              · have hpt'' : pairedTrue (rewireTwoArcs rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ a b hi h1 h2 heq) orig' ≤
                    pairedTrue rs orig := hpt'
                change 2 * (0 + rk) + pairedTrue (rewireTwoArcs rs ⟨iVal, Nat.lt_of_succ_lt hi⟩ a b hi h1 h2 heq) orig' ≤
                  pairedCount s₀
                omega
  intro p hp
  unfold transferSteps tlEvenSteps at hp
  rcases hlayer2 Ly (Nat.le_refl Ly) p hp with ⟨orig, _, hdeg⟩
  have htwo := two_mul_arcCount_eq_pairedCount s₀
  omega

/-- Monomer-dimer link states: every arc connects adjacent sites `u ↔ u + 1`. -/
def IsMonomerDimer {N : Nat} (s : LinkState N) : Prop :=
  ∀ u v : Fin N, s.partner u = some v → u.val + 1 = v.val ∨ v.val + 1 = u.val

/-- Explicit canonical monomer-dimer link state in sector `d` (`1 ≤ d ≤ Ly + 1`). -/
def canonMonomerDimer (Ly d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ Ly + 1) : LinkState (2 * Ly + 1) :=
  let a := Ly + 1 - d
  have ha2 : 2 * a ≤ 2 * Ly := by dsimp only [a]; omega
  { partner := fun k =>
      if hk : k.val < 2 * a then
        if h0 : k.val % 2 = 0 then some ⟨k.val + 1, by dsimp only [a] at *; omega⟩
        else some ⟨k.val - 1, by dsimp only [a] at *; omega⟩
      else none
    irrefl := fun k => by
      change (if hk : k.val < 2 * a then _ else none) ≠ some k
      split
      · split <;> intro h <;> have hval := congrArg Fin.val (Option.some.inj h) <;> dsimp only [a] at * <;> omega
      · intro h; cases h
    symm := fun x y hxy => by
      change (if hk : x.val < 2 * a then _ else none) = some y at hxy
      change (if hk : y.val < 2 * a then _ else none) = some x
      split at hxy
      · split at hxy
        · cases Option.some.inj hxy; rename_i hk h0
          rw [dite_eq_left (by dsimp only [a] at *; omega), dite_eq_right (by dsimp only; omega)]
          rfl
        · cases Option.some.inj hxy; rename_i hk h0
          rw [dite_eq_left (by dsimp only [a] at *; omega), dite_eq_left (by dsimp only; omega)]
          congr 1; apply Fin.ext; dsimp only; omega
      · cases hxy
    noncross := fun u v c d' huv _ huc hcv => by
      change (if hk : u.val < 2 * a then _ else none) = some v at huv
      split at huv
      · split at huv
        · cases Option.some.inj huv; dsimp only at *; omega
        · cases Option.some.inj huv; dsimp only at *; omega
      · cases huv
    unshaded := fun u v c huv huc hcv => by
      change (if hk : u.val < 2 * a then _ else none) = some v at huv
      split at huv
      · split at huv
        · cases Option.some.inj huv; dsimp only at *; omega
        · cases Option.some.inj huv; dsimp only at *; omega
      · cases huv }

private theorem countP_finRange_ge (N m : Nat) (hm : m ≤ N) :
    (List.finRange N).countP (fun k => decide (m ≤ k.val)) = N - m := by
  induction N generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ N ih =>
    rw [List.finRange_succ, List.countP_cons, List.countP_map]
    cases m with
    | zero =>
      have hall : ∀ k : Fin N, decide (0 ≤ (Fin.succ k).val) = true := fun _ => by simp
      have hcnt : (List.finRange N).countP (fun x => decide (0 ≤ (Fin.succ x).val)) = N := by
        calc (List.finRange N).countP (fun x => decide (0 ≤ (Fin.succ x).val))
            = (List.finRange N).countP (fun _ => true) := countP_congr9 _ _ _ (fun x _ => hall x)
          _ = (List.finRange N).length := by
              generalize List.finRange N = l; induction l with | nil => rfl | cons _ tl ihl => simp [ihl]
          _ = N := List.length_finRange
      have h0 : decide (0 ≤ (0 : Fin (N + 1)).val) = true := rfl
      simp only [h0, ite_true, Function.comp_def, hcnt]
      omega
    | succ m' =>
      have h0 : decide (m' + 1 ≤ (0 : Fin (N + 1)).val) = false := by simp
      have heq : (List.finRange N).countP ((fun k : Fin (N + 1) => decide (m' + 1 ≤ k.val)) ∘ Fin.succ) =
          (List.finRange N).countP (fun k : Fin N => decide (m' ≤ k.val)) := by
        apply countP_congr9; intro x _; simp [Fin.val_succ]
      rw [h0, heq, ih m' (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem defectCount_canonMonomerDimer (Ly d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ Ly + 1) :
    defectCount (canonMonomerDimer Ly d hd1 hd2) = 2 * d - 1 := by
  let a := Ly + 1 - d
  unfold defectCount
  have hdef : ∀ k : Fin (2 * Ly + 1),
      decide ((canonMonomerDimer Ly d hd1 hd2).partner k = none) = decide (2 * a ≤ k.val) := fun k => by
    change decide ((if hk : k.val < 2 * a then _ else none) = none) = decide (2 * a ≤ k.val)
    by_cases hk : k.val < 2 * a
    · rw [dite_eq_left hk]
      have hne : (if h0 : k.val % 2 = 0 then (some ⟨k.val + 1, by omega⟩ : Option (Fin (2 * Ly + 1)))
          else some ⟨k.val - 1, by omega⟩) ≠ none := by
        split <;> simp
      simp [hne, Nat.not_le_of_lt hk]
    · rw [dite_eq_right hk]; simp; omega
  rw [countP_congr9 _ _ (List.finRange (2 * Ly + 1)) (fun k _ => hdef k)]
  rw [countP_finRange_ge (2 * Ly + 1) (2 * a) (by omega)]
  omega

theorem isMonomerDimer_canonMonomerDimer (Ly d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ Ly + 1) :
    IsMonomerDimer (canonMonomerDimer Ly d hd1 hd2) := by
  intro u v huv
  change (if hk : u.val < 2 * (Ly + 1 - d) then _ else none) = some v at huv
  split at huv
  · split at huv
    · cases Option.some.inj huv; exact Or.inl rfl
    · cases Option.some.inj huv; rename_i hne; have hu1 : u.val ≥ 1 := by omega
      exact Or.inr (by dsimp only; omega)
  · cases huv

theorem monomerDimer_mem_transferSteps (Ly : Nat) (s : LinkState (2 * Ly + 1))
    (hs : IsMonomerDimer s) :
    (arcCount s, s) ∈ transferSteps Ly s := by
  let leftEnd : Fin (2 * Ly + 1) → Bool := fun k =>
    match s.partner k with | some v => decide (k.val + 1 = v.val) | none => false
  have hstep_stay : ∀ (i : Nat) (hi : i + 1 < 2 * Ly + 1),
      (if leftEnd ⟨i, Nat.lt_of_succ_lt hi⟩ then 1 else 0, s) ∈ onePlusTLStep i hi s := by
    intro i hi
    unfold onePlusTLStep
    by_cases hle : leftEnd ⟨i, Nat.lt_of_succ_lt hi⟩ = true
    · rw [ite_eq_left hle]
      right
      cases h1 : s.partner ⟨i, Nat.lt_of_succ_lt hi⟩ with
      | none => simp [leftEnd, h1] at hle
      | some a =>
        have ha : a = ⟨i + 1, hi⟩ := by
          simp only [leftEnd, h1, decide_eq_true_eq] at hle
          exact Fin.ext hle.symm
        cases h2 : s.partner ⟨i + 1, hi⟩ with
        | none => have := s.symm _ _ h1; rw [ha, h2] at this; cases this
        | some b =>
          rw [tlGenStep_some_some_eq i hi s a b h1 h2 ha]
          exact List.mem_cons_self
    · rw [ite_eq_right hle]; exact List.mem_cons_self
  have hbind : ∀ (op : LinkState (2 * Ly + 1) → StepLCR (2 * Ly + 1)) (u : StepLCR (2 * Ly + 1))
      (k1 k2 : Nat) (t : LinkState (2 * Ly + 1)),
      (k1, t) ∈ u → (k2, t) ∈ op t → (k2 + k1, t) ∈ bindSteps op u := by
    intro op u k1 k2 t hu hop
    induction u with
    | nil => cases hu
    | cons hd tl ihu =>
      rcases hd with ⟨rk, rs⟩
      simp only [bindSteps, List.mem_append, shiftSteps, List.mem_map]
      cases hu with
      | head => left; exact ⟨(k2, t), hop, rfl⟩
      | tail _ htl => right; exact ihu htl
  let oddPrefix (m : Nat) : Nat :=
    (List.finRange (2 * Ly + 1)).countP (fun k => decide (k.val % 2 = 0) && decide (2 * (Ly - m) ≤ k.val) && leftEnd k)
  have hodd : ∀ m (hm : m ≤ Ly), (oddPrefix m, s) ∈ tlOddStepsAux Ly m hm [(0, s)] := by
    intro m
    induction m with
    | zero =>
      intro _
      have hz : oddPrefix 0 = 0 := by
        change (List.finRange (2 * Ly + 1)).countP (fun k => decide (k.val % 2 = 0) && decide (2 * (Ly - 0) ≤ k.val) && leftEnd k) = 0
        have hfalse : ∀ k : Fin (2 * Ly + 1), (decide (k.val % 2 = 0) && decide (2 * (Ly - 0) ≤ k.val) && leftEnd k) = false := fun k => by
          cases hp : s.partner k with
          | none => simp [leftEnd, hp]
          | some v =>
            rcases hs k v hp with h1 | h2
            · have hk : k.val < 2 * Ly := by omega
              simp [leftEnd, hp, h1]; omega
            · have : ¬(k.val + 1 = v.val) := by omega
              simp [leftEnd, hp, this]
        rw [countP_congr9 _ (fun _ => false) _ (fun k _ => hfalse k)]
        generalize List.finRange (2 * Ly + 1) = l; induction l with | nil => rfl | cons _ tl ih => simp [ih]
      rw [hz]; exact List.mem_cons_self
    | succ m ih =>
      intro hm
      have hmem_prev := ih (Nat.le_of_succ_le hm)
      let iVal := 2 * (Ly - 1 - m)
      have hi : iVal + 1 < 2 * Ly + 1 := by omega
      let i : Fin (2 * Ly + 1) := ⟨iVal, Nat.lt_of_succ_lt hi⟩
      have hi_val : i.val = iVal := rfl
      have hstep := hstep_stay iVal hi
      have hmem_next : ((if leftEnd i then 1 else 0) + oddPrefix m, s) ∈ tlOddStepsAux Ly (m + 1) hm [(0, s)] := by
        simp only [tlOddStepsAux]
        exact hbind _ _ (oddPrefix m) _ s hmem_prev hstep
      have hsum : (if leftEnd i then 1 else 0) + oddPrefix m = oddPrefix (m + 1) := by
        by_cases hli : leftEnd i = true
        · rw [ite_eq_left hli]
          have hinc := countP_inc_one9 (List.finRange (2 * Ly + 1)) (List.nodup_finRange _) i (List.mem_finRange i)
            (fun k => decide (k.val % 2 = 0) && decide (2 * (Ly - m) ≤ k.val) && leftEnd k)
            (fun k => decide (k.val % 2 = 0) && decide (2 * (Ly - (m + 1)) ≤ k.val) && leftEnd k)
            (by simp only [hi_val, Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq]
                intro h; dsimp only [iVal] at h; omega)
            (by simp only [hi_val, hli, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨?_, ?_⟩ <;> dsimp only [iVal] <;> omega)
            (fun k _ hki => by
              have hne_val : k.val ≠ iVal := fun h => hki (Fin.ext h)
              rcases Nat.mod_two_eq_zero_or_one k.val with hm2 | hm2
              · have h1 : decide (k.val % 2 = 0) = true := decide_eq_true hm2
                rcases Nat.lt_or_ge k.val iVal with hlt | hge
                · have ha : decide (2 * (Ly - (m + 1)) ≤ k.val) = false := decide_eq_false (by omega)
                  have hb : decide (2 * (Ly - m) ≤ k.val) = false := decide_eq_false (by omega)
                  simp [h1, ha, hb]
                · have ha : decide (2 * (Ly - (m + 1)) ≤ k.val) = true := decide_eq_true (by omega)
                  have hb : decide (2 * (Ly - m) ≤ k.val) = true := decide_eq_true (by omega)
                  simp [h1, ha, hb]
              · have h1 : decide (k.val % 2 = 0) = false := decide_eq_false (by omega)
                simp [h1])
          rw [show oddPrefix (m + 1) = (List.finRange (2 * Ly + 1)).countP
              (fun k => decide (k.val % 2 = 0) && decide (2 * (Ly - (m + 1)) ≤ k.val) && leftEnd k) from rfl, hinc]
          change 1 + oddPrefix m = oddPrefix m + 1
          omega
        · rw [ite_eq_right hli, Nat.zero_add]
          symm
          apply countP_congr9
          intro k _
          by_cases hki : k = i
          · subst hki; simp [hli]
          · have hne_val : k.val ≠ iVal := fun h => hki (Fin.ext h)
            rcases Nat.mod_two_eq_zero_or_one k.val with hm2 | hm2
            · have h1 : decide (k.val % 2 = 0) = true := decide_eq_true hm2
              rcases Nat.lt_or_ge k.val iVal with hlt | hge
              · simp [h1, decide_eq_false (by omega : ¬(2 * (Ly - (m + 1)) ≤ k.val)),
                    decide_eq_false (by omega : ¬(2 * (Ly - m) ≤ k.val))]
              · simp [h1, decide_eq_true (by omega : 2 * (Ly - (m + 1)) ≤ k.val),
                    decide_eq_true (by omega : 2 * (Ly - m) ≤ k.val)]
            · simp [decide_eq_false (by omega : ¬(k.val % 2 = 0))]
      rw [← hsum]; exact hmem_next
  let fullPrefix (m : Nat) : Nat :=
    oddPrefix Ly + (List.finRange (2 * Ly + 1)).countP
      (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * m) && leftEnd k)
  have heven : ∀ m (hm : m ≤ Ly), (fullPrefix m, s) ∈ tlEvenStepsAux Ly m hm (tlOddSteps Ly [(0, s)]) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hz : (List.finRange (2 * Ly + 1)).countP (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * 0) && leftEnd k) = 0 := by
        have hfalse : ∀ k : Fin (2 * Ly + 1), (decide (k.val % 2 = 1) && decide (k.val < 2 * 0) && leftEnd k) = false := fun k => by simp
        rw [countP_congr9 _ (fun _ => false) _ (fun k _ => hfalse k)]
        generalize List.finRange (2 * Ly + 1) = l; induction l with | nil => rfl | cons _ tl ihl => simp [ihl]
      have hbase : fullPrefix 0 = oddPrefix Ly := by dsimp only [fullPrefix]; rw [hz, Nat.add_zero]
      rw [hbase]; exact hodd Ly (Nat.le_refl Ly)
    | succ m ih =>
      intro hm
      have hmem_prev := ih (Nat.le_of_succ_le hm)
      let iVal := 2 * m + 1
      have hi : iVal + 1 < 2 * Ly + 1 := by omega
      let i : Fin (2 * Ly + 1) := ⟨iVal, Nat.lt_of_succ_lt hi⟩
      have hi_val : i.val = iVal := rfl
      have hstep := hstep_stay iVal hi
      have hmem_next : ((if leftEnd i then 1 else 0) + fullPrefix m, s) ∈
          tlEvenStepsAux Ly (m + 1) hm (tlOddSteps Ly [(0, s)]) := by
        simp only [tlEvenStepsAux]
        exact hbind _ _ (fullPrefix m) _ s hmem_prev hstep
      have hsum : (if leftEnd i then 1 else 0) + fullPrefix m = fullPrefix (m + 1) := by
        dsimp only [fullPrefix]
        by_cases hli : leftEnd i = true
        · rw [ite_eq_left hli]
          have hinc := countP_inc_one9 (List.finRange (2 * Ly + 1)) (List.nodup_finRange _) i (List.mem_finRange i)
            (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * m) && leftEnd k)
            (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * (m + 1)) && leftEnd k)
            (by simp only [hi_val, Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq]
                intro h; dsimp only [iVal] at h; omega)
            (by simp only [hi_val, hli, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨?_, ?_⟩ <;> dsimp only [iVal] <;> omega)
            (fun k _ hki => by
              have hne_val : k.val ≠ iVal := fun h => hki (Fin.ext h)
              rcases Nat.mod_two_eq_zero_or_one k.val with hm2 | hm2
              · simp [decide_eq_false (by omega : ¬(k.val % 2 = 1))]
              · have h1 : decide (k.val % 2 = 1) = true := decide_eq_true hm2
                rcases Nat.lt_or_ge k.val iVal with hlt | hge
                · simp [h1, decide_eq_true (by omega : k.val < 2 * (m + 1)),
                      decide_eq_true (by omega : k.val < 2 * m)]
                · simp [h1, decide_eq_false (by omega : ¬(k.val < 2 * (m + 1))),
                      decide_eq_false (by omega : ¬(k.val < 2 * m))])
          rw [show (List.finRange (2 * Ly + 1)).countP
              (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * (m + 1)) && leftEnd k) =
              (List.finRange (2 * Ly + 1)).countP
              (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * m) && leftEnd k) + 1 from hinc]
          omega
        · rw [ite_eq_right hli, Nat.zero_add]
          congr 1
          symm
          apply countP_congr9
          intro k _
          by_cases hki : k = i
          · subst hki; simp [hli]
          · have hne_val : k.val ≠ iVal := fun h => hki (Fin.ext h)
            rcases Nat.mod_two_eq_zero_or_one k.val with hm2 | hm2
            · simp [decide_eq_false (by omega : ¬(k.val % 2 = 1))]
            · have h1 : decide (k.val % 2 = 1) = true := decide_eq_true hm2
              rcases Nat.lt_or_ge k.val iVal with hlt | hge
              · simp [h1, decide_eq_true (by omega : k.val < 2 * (m + 1)),
                    decide_eq_true (by omega : k.val < 2 * m)]
              · simp [h1, decide_eq_false (by omega : ¬(k.val < 2 * (m + 1))),
                    decide_eq_false (by omega : ¬(k.val < 2 * m))]
      rw [← hsum]; exact hmem_next
  have hfull : fullPrefix Ly = arcCount s := by
    have hprefix_all : (List.finRange (2 * Ly + 1)).countP (fun k => decide (k.val < 2 * Ly + 1) && leftEnd k) = arcCount s := by
      unfold arcCount leftEnd
      apply countP_congr9
      intro k _
      have hk : decide (k.val < 2 * Ly + 1) = true := decide_eq_true k.isLt
      rw [hk, Bool.true_and]
      cases hp : s.partner k with
      | none => rfl
      | some v =>
        rcases hs k v hp with h1 | h2
        · have hlt : decide (k.val < v.val) = true := decide_eq_true (by omega)
          simp [h1, hlt]
        · have hnlt : decide (k.val < v.val) = false := decide_eq_false (by omega)
          have hne : decide (k.val + 1 = v.val) = false := decide_eq_false (by omega)
          simp [hnlt, hne]
    rw [← hprefix_all]
    change oddPrefix Ly + (List.finRange (2 * Ly + 1)).countP
      (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * Ly) && leftEnd k) = _
    have heven_all : oddPrefix Ly = (List.finRange (2 * Ly + 1)).countP (fun k => decide (k.val % 2 = 0) && leftEnd k) := by
      unfold oddPrefix
      apply countP_congr9; intro k _; simp [Nat.sub_self]
    have hodd_all : (List.finRange (2 * Ly + 1)).countP
        (fun k => decide (k.val % 2 = 1) && decide (k.val < 2 * Ly) && leftEnd k) =
        (List.finRange (2 * Ly + 1)).countP (fun k => decide (k.val % 2 = 1) && leftEnd k) := by
      apply countP_congr9; intro k _
      rcases Nat.mod_two_eq_zero_or_one k.val with hm2 | hm2
      · simp [decide_eq_false (by omega : ¬(k.val % 2 = 1))]
      · have hlt : k.val < 2 * Ly := by have := k.isLt; omega
        simp [decide_eq_true hm2, decide_eq_true hlt]
    rw [heven_all, hodd_all]
    generalize List.finRange (2 * Ly + 1) = l
    induction l with
    | nil => rfl
    | cons hd tl ihl =>
      simp only [List.countP_cons]
      have hlt : decide (hd.val < 2 * Ly + 1) = true := decide_eq_true hd.isLt
      rcases Nat.mod_two_eq_zero_or_one hd.val with hm | hm <;>
        cases hle : leftEnd hd
      · have h0 : decide (hd.val % 2 = 0) = true := decide_eq_true hm
        have h1 : decide (hd.val % 2 = 1) = false := decide_eq_false (by omega)
        rw [h0, h1, hlt]
        simp only [Bool.and_false, Bool.false_eq_true, ite_false]
        exact ihl
      · have h0 : decide (hd.val % 2 = 0) = true := decide_eq_true hm
        have h1 : decide (hd.val % 2 = 1) = false := decide_eq_false (by omega)
        rw [h0, h1, hlt]
        simp only [Bool.and_true, Bool.false_eq_true, ite_true, ite_false]
        omega
      · have h0 : decide (hd.val % 2 = 0) = false := decide_eq_false (by omega)
        have h1 : decide (hd.val % 2 = 1) = true := decide_eq_true hm
        rw [h0, h1, hlt]
        simp only [Bool.and_false, Bool.false_eq_true, ite_false]
        exact ihl
      · have h0 : decide (hd.val % 2 = 0) = false := decide_eq_false (by omega)
        have h1 : decide (hd.val % 2 = 1) = true := decide_eq_true hm
        rw [h0, h1, hlt]
        simp only [Bool.and_true, Bool.false_eq_true, ite_true, ite_false]
        omega
  unfold transferSteps tlEvenSteps
  rw [← hfull]
  exact heven Ly (Nat.le_refl Ly)

/-! ### Section 9D: Arbitrary-`L_y`, All-Complex-Plane Exterior Spectral Dominance -/

private theorem cmul_cadd_left9 (a b c : Cpx R) :
    cmul a (cadd b c) = cadd (cmul a b) (cmul a c) := by
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩; rcases c with ⟨cx, cy⟩
  unfold cmul cadd rsub
  congr 1
  · dsimp only
    rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib, rneg_add]
    let p1 := ax ⊗ bx; let p2 := ax ⊗ cx; let q1 := ay ⊗ by'; let q2 := ay ⊗ cy
    calc (p1 ⊞ p2) ⊞ ((⊖q1) ⊞ (⊖q2))
        = p1 ⊞ (p2 ⊞ ((⊖q1) ⊞ (⊖q2))) := OrdCommRing.add_assoc _ _ _
      _ = p1 ⊞ ((⊖q1) ⊞ (p2 ⊞ (⊖q2))) := by
            congr 1; rw [← OrdCommRing.add_assoc p2, OrdCommRing.add_comm p2 (⊖q1), OrdCommRing.add_assoc]
      _ = (p1 ⊞ (⊖q1)) ⊞ (p2 ⊞ (⊖q2)) := (OrdCommRing.add_assoc _ _ _).symm
  · dsimp only
    rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    let p1 := ax ⊗ by'; let p2 := ax ⊗ cy; let q1 := ay ⊗ bx; let q2 := ay ⊗ cx
    calc (p1 ⊞ p2) ⊞ (q1 ⊞ q2)
        = p1 ⊞ (p2 ⊞ (q1 ⊞ q2)) := OrdCommRing.add_assoc _ _ _
      _ = p1 ⊞ (q1 ⊞ (p2 ⊞ q2)) := by
            congr 1; rw [← OrdCommRing.add_assoc p2, OrdCommRing.add_comm p2 q1, OrdCommRing.add_assoc]
      _ = (p1 ⊞ q1) ⊞ (p2 ⊞ q2) := (OrdCommRing.add_assoc _ _ _).symm

private theorem rmul_pos_cancel_le9 {a b c : R} (hc : 𝟎 ≺ c) (h : c ⊗ a ≼ c ⊗ b) : a ≼ b := by
  rcases OrdCommRing.le_total a b with ok | bad
  · exact ok
  · by_cases heq : a = b
    · rw [heq]; exact OrdCommRing.le_refl _
    · have hlt : b ≺ a := (OrdCommRing.lt_iff_le_not_le b a).mpr ⟨bad, fun h2 => heq (OrdCommRing.le_antisymm _ _ h2 bad)⟩
      exact absurd (rlt_of_le_of_lt h (rmul_lt_mul_of_pos_left hlt hc)) (rlt_irrefl _)

private theorem ofNatR_nonneg9 (n : Nat) : 𝟎 ≼ (ofNatR n : R) := by
  induction n with
  | zero => exact OrdCommRing.le_refl 𝟎
  | succ n ih => exact radd_nonneg ih (rle_of_lt OrdCommRing.zero_lt_one)

private theorem ofNatR_pos9 {n : Nat} (hn : 0 < n) : 𝟎 ≺ (ofNatR n : R) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ofNatR, OrdCommRing.add_comm]
    exact radd_pos_of_pos_of_nonneg OrdCommRing.zero_lt_one (ofNatR_nonneg9 n)

private theorem ofNatR_add9 (a b : Nat) : (ofNatR (a + b) : R) = ofNatR a ⊞ ofNatR b := by
  induction b with
  | zero => simp [ofNatR, radd_zero]
  | succ b ih => rw [← Nat.add_assoc, ofNatR, ih, ofNatR, OrdCommRing.add_assoc]

private theorem ofNatR_mul9 (a b : Nat) : (ofNatR (a * b) : R) = ofNatR a ⊗ ofNatR b := by
  induction b with
  | zero => simp [ofNatR, rmul_zero]
  | succ b ih => rw [Nat.mul_succ, ofNatR_add9, ih, ofNatR, OrdCommRing.left_distrib, rmul_one]

private theorem rpow_ge_one9 {a : R} (ha : 𝟏 ≼ a) : ∀ n, 𝟏 ≼ rpow a n := fun n => by
  induction n with
  | zero => exact OrdCommRing.le_refl 𝟏
  | succ n ih =>
    unfold rpow
    have h1 := rmul_le_mul_of_nonneg_right ih (OrdCommRing.le_trans 𝟎 𝟏 a (rle_of_lt OrdCommRing.zero_lt_one) ha)
    rw [OrdCommRing.one_mul] at h1
    exact OrdCommRing.le_trans _ _ _ ha h1

private theorem rpow_mono_one9 {a : R} (ha : 𝟏 ≼ a) {m n : Nat} (hmn : m ≤ n) :
    rpow a m ≼ rpow a n := by
  have hdiff : ∀ k : Nat, rpow a m ≼ rpow a (m + k) := fun k => by
    induction k with
    | zero => exact OrdCommRing.le_refl _
    | succ k ih =>
      have hsucc : rpow a (m + (k + 1)) = rpow a (m + k) ⊗ a := by rw [← Nat.add_assoc]; rfl
      rw [hsucc]
      have hnonneg : 𝟎 ≼ rpow a (m + k) :=
        rpow_nonneg (OrdCommRing.le_trans 𝟎 𝟏 a (rle_of_lt OrdCommRing.zero_lt_one) ha) _
      have h1 := rmul_le_mul_of_nonneg_left ha hnonneg
      rw [rmul_one] at h1
      exact OrdCommRing.le_trans _ _ _ ih h1
  have : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
  rw [this]; exact hdiff (n - m)

theorem cpxBound_cpow9 {z : Cpx R} {rz : R} (hz : CpxBound z rz) (k : Nat) :
    CpxBound (cpow z k) (rpow rz k) := by
  induction k with
  | zero =>
    refine ⟨rle_of_lt OrdCommRing.zero_lt_one, ?_⟩
    unfold cpow cone cnormSq rpow
    rw [rmul_zero, radd_zero]; exact OrdCommRing.le_refl _
  | succ k ih =>
    exact cpxBound_mul ih hz

private theorem cpxBound_mono9 {z : Cpx R} {r1 r2 : R} (hz : CpxBound z r1) (hle : r1 ≼ r2) :
    CpxBound z r2 := by
  refine ⟨OrdCommRing.le_trans _ _ _ hz.1 hle, ?_⟩
  have h1 := rmul_le_mul_of_nonneg_right hle hz.1
  have h2 := rmul_le_mul_of_nonneg_left hle (OrdCommRing.le_trans _ _ _ hz.1 hle)
  exact OrdCommRing.le_trans _ _ _ hz.2 (OrdCommRing.le_trans _ _ _ h1 h2)

theorem cpxBound_csmul9 {c : R} (hc : 𝟎 ≼ c) {z : Cpx R} {r : R} (hz : CpxBound z r) :
    CpxBound (csmul c z) (c ⊗ r) := by
  refine ⟨OrdCommRing.mul_nonneg c r hc hz.1, ?_⟩
  have hid : cnormSq (csmul c z) = (c ⊗ c) ⊗ cnormSq z := by
    unfold cnormSq csmul
    rw [OrdCommRing.left_distrib]
    congr 1
    · calc (c ⊗ z.re) ⊗ (c ⊗ z.re) = c ⊗ (z.re ⊗ (c ⊗ z.re)) := OrdCommRing.mul_assoc _ _ _
        _ = c ⊗ ((c ⊗ z.re) ⊗ z.re) := by rw [← OrdCommRing.mul_assoc z.re c z.re, OrdCommRing.mul_comm z.re c]
        _ = c ⊗ (c ⊗ (z.re ⊗ z.re)) := by rw [OrdCommRing.mul_assoc c z.re z.re]
        _ = (c ⊗ c) ⊗ (z.re ⊗ z.re) := (OrdCommRing.mul_assoc _ _ _).symm
    · calc (c ⊗ z.im) ⊗ (c ⊗ z.im) = c ⊗ (z.im ⊗ (c ⊗ z.im)) := OrdCommRing.mul_assoc _ _ _
        _ = c ⊗ ((c ⊗ z.im) ⊗ z.im) := by rw [← OrdCommRing.mul_assoc z.im c z.im, OrdCommRing.mul_comm z.im c]
        _ = c ⊗ (c ⊗ (z.im ⊗ z.im)) := by rw [OrdCommRing.mul_assoc c z.im z.im]
        _ = (c ⊗ c) ⊗ (z.im ⊗ z.im) := (OrdCommRing.mul_assoc _ _ _).symm
  have hsq : (c ⊗ r) ⊗ (c ⊗ r) = (c ⊗ c) ⊗ (r ⊗ r) := by
    calc (c ⊗ r) ⊗ (c ⊗ r) = c ⊗ (r ⊗ (c ⊗ r)) := OrdCommRing.mul_assoc _ _ _
      _ = c ⊗ ((c ⊗ r) ⊗ r) := by rw [← OrdCommRing.mul_assoc r c r, OrdCommRing.mul_comm r c]
      _ = c ⊗ (c ⊗ (r ⊗ r)) := by rw [OrdCommRing.mul_assoc c r r]
      _ = (c ⊗ c) ⊗ (r ⊗ r) := (OrdCommRing.mul_assoc _ _ _).symm
  rw [hid, hsq]
  exact rmul_le_mul_of_nonneg_left hz.2 (OrdCommRing.mul_nonneg c c hc hc)

theorem evalStepsCpx_bound9 {N : Nat} (w : LinkState N → Cpx R) (rw : R) (_hrw : 𝟎 ≼ rw)
    (hw : ∀ s, CpxBound (w s) rw) (rv : R) (hrv : 𝟏 ≼ rv) (v : Cpx R) (hv : CpxBound v rv)
    (u : StepLCR N) (A : Nat) (hdeg : ∀ p ∈ u, p.1 ≤ A) :
    CpxBound (evalLCC w (evalStepsCpx v u)) (ofNatR u.length ⊗ (rpow rv A ⊗ rw)) := by
  induction u with
  | nil =>
    simp only [evalStepsCpx, evalLCC, List.map_nil, List.length_nil, ofNatR, rzero_mul]
    exact cpxBound_zero
  | cons hd tl ih =>
    rcases hd with ⟨k, s⟩
    simp only [evalStepsCpx, evalLCC, List.map_cons, List.length_cons]
    have hkA : k ≤ A := hdeg (k, s) List.mem_cons_self
    have h1 : CpxBound (cmul (cpow v k) (w s)) (rpow rv A ⊗ rw) := by
      apply cpxBound_mul _ (hw s)
      exact cpxBound_mono9 (cpxBound_cpow9 hv k) (rpow_mono_one9 hrv hkA)
    have h2 := ih (fun q hq => hdeg q (List.mem_cons_of_mem _ hq))
    have hsum := cpxBound_add h1 h2
    have hlen : (ofNatR tl.length ⊞ 𝟏) ⊗ (rpow rv A ⊗ rw) =
        (rpow rv A ⊗ rw) ⊞ (ofNatR tl.length ⊗ (rpow rv A ⊗ rw)) := by
      rw [rright_distrib, OrdCommRing.one_mul, OrdCommRing.add_comm]
    unfold ofNatR
    rw [hlen]
    exact hsum

private theorem csumList_eq_add9 (a b : Cpx R) : cadd a b = cadd a b := rfl

private theorem evalLCC_eq_csumList_coeff {N : Nat} (w : LinkState N → Cpx R) (u : LCC R N)
    (basis : List (LinkState N)) (hnd : basis.Nodup)
    (hcov : ∀ p ∈ u, p.2 ∈ basis) :
    evalLCC w u = csumList (basis.map (fun t => cmul (coeffLCC u t) (w t))) := by
  have cadd_left_cancel9 : ∀ x y z : Cpx R, cadd x y = cadd x z → y = z := fun x y z h => by
    rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩; rcases z with ⟨zr, zi⟩
    congr 1
    · exact radd_left_cancel (congrArg Cpx.re h)
    · exact radd_left_cancel (congrArg Cpx.im h)
  have hsingle : ∀ (c : Cpx R) (s : LinkState N) (l : List (LinkState N)),
      (∀ t ∈ l, t = s → False) →
      csumList (l.map (fun t => cmul (if s = t then cmul c cone else cmul c czero) (w t))) = czero := by
    intro c s l hns
    have hzero_all : ∀ t ∈ l, cmul (if s = t then cmul c cone else cmul c czero) (w t) = czero := fun t ht => by
      have hne : s ≠ t := fun h => hns t ht h.symm
      simp [hne, cmul_zero, czero_mul]
    clear hns
    induction l with
    | nil => rfl
    | cons a tl ihl =>
      have hfold : ∀ (ll : List (Cpx R)) (init : Cpx R),
          ll.foldl cadd init = cadd init (csumList ll) := by
        intro ll; induction ll with
        | nil => intro init; unfold csumList; simp [cadd_zero]
        | cons x xs ihx =>
          intro init; unfold csumList
          simp only [List.foldl_cons, czero_add]
          rw [ihx (cadd init x), ihx x, cadd_assoc]
      unfold csumList
      simp only [List.map_cons, List.foldl_cons, czero_add]
      rw [hfold, hzero_all a List.mem_cons_self, czero_add]
      exact ihl (fun t ht => hzero_all t (List.mem_cons_of_mem _ ht))
  have hsplit : ∀ (c : Cpx R) (s : LinkState N) (l : List (LinkState N)),
      l.Nodup → s ∈ l →
      csumList (l.map (fun t => cmul (if s = t then cmul c cone else cmul c czero) (w t))) = cmul c (w s) := by
    intro c s l hl hs
    induction l with
    | nil => cases hs
    | cons a tl ihl =>
      rw [List.nodup_cons] at hl
      have hfold : ∀ (ll : List (Cpx R)) (init : Cpx R),
          ll.foldl cadd init = cadd init (csumList ll) := by
        intro ll; induction ll with
        | nil => intro init; unfold csumList; simp [cadd_zero]
        | cons x xs ihx =>
          intro init; unfold csumList
          simp only [List.foldl_cons, czero_add]
          rw [ihx (cadd init x), ihx x, cadd_assoc]
      unfold csumList
      simp only [List.map_cons, List.foldl_cons, czero_add]
      rw [hfold]
      by_cases hsa : s = a
      · subst hsa
        have htl := hsingle c s tl (fun t ht heq => hl.1 (heq ▸ ht))
        change cadd (cmul (if s = s then cmul c cone else cmul c czero) (w s))
          (csumList (tl.map (fun t => cmul (if s = t then cmul c cone else cmul c czero) (w t)))) = cmul c (w s)
        rw [htl, cadd_zero, ite_eq_left rfl]
        rw [cmul_comm9 c cone, cone_mul]
      · have hstl : s ∈ tl := by cases hs with | head => exact absurd rfl hsa | tail _ hr => exact hr
        have htl := ihl hl.2 hstl
        have h0a : cmul (if s = a then cmul c cone else cmul c czero) (w a) = czero := by
          rw [ite_eq_right hsa, cmul_zero, czero_mul]
        change cadd (cmul (if s = a then cmul c cone else cmul c czero) (w a))
          (csumList (tl.map (fun t => cmul (if s = t then cmul c cone else cmul c czero) (w t)))) = cmul c (w s)
        rw [h0a, czero_add]
        exact htl
  induction u with
  | nil =>
    simp only [evalLCC]
    symm
    have h0 : ∀ t ∈ basis, cmul (coeffLCC ([] : LCC R N) t) (w t) = czero := fun t _ => by
      simp [coeffLCC, evalLCC, czero_mul]
    generalize basis = l at h0 ⊢
    clear hnd hcov
    induction l with
    | nil => rfl
    | cons a tl ihl =>
      have hfold : ∀ (ll : List (Cpx R)) (init : Cpx R),
          ll.foldl cadd init = cadd init (csumList ll) := by
        intro ll; induction ll with
        | nil => intro init; unfold csumList; simp [cadd_zero]
        | cons x xs ihx =>
          intro init; unfold csumList
          simp only [List.foldl_cons, czero_add]
          rw [ihx (cadd init x), ihx x, cadd_assoc]
      unfold csumList
      simp only [List.map_cons, List.foldl_cons, czero_add]
      rw [hfold, h0 a List.mem_cons_self, czero_add]
      exact ihl (fun t ht => h0 t (List.mem_cons_of_mem _ ht))
  | cons hd tl ih =>
    rcases hd with ⟨c, s⟩
    simp only [evalLCC]
    rw [ih (fun q hq => hcov q (List.mem_cons_of_mem _ hq))]
    have hs_mem := hcov (c, s) List.mem_cons_self
    have h1 := (hsplit c s basis hnd hs_mem).symm
    have hcoeff_cons : ∀ t, coeffLCC ((c, s) :: tl) t =
        cadd (if s = t then cmul c cone else cmul c czero) (coeffLCC tl t) := fun t => by
      change cadd (cmul c (if s = t then cone else czero)) (coeffLCC tl t) = _
      by_cases hst : s = t
      · rw [ite_eq_left hst, ite_eq_left hst]
      · rw [ite_eq_right hst, ite_eq_right hst]
    have hmap_add : csumList (basis.map (fun t => cmul (coeffLCC ((c, s) :: tl) t) (w t))) =
        cadd (csumList (basis.map (fun t => cmul (if s = t then cmul c cone else cmul c czero) (w t))))
             (csumList (basis.map (fun t => cmul (coeffLCC tl t) (w t)))) := by
      have hcadd_distrib : ∀ (f g : LinkState N → Cpx R) (l : List (LinkState N)),
          csumList (l.map (fun t => cadd (f t) (g t))) =
          cadd (csumList (l.map f)) (csumList (l.map g)) := fun f g l => by
        have hfold : ∀ (ll : List (Cpx R)) (init : Cpx R),
            ll.foldl cadd init = cadd init (csumList ll) := by
          intro ll; induction ll with
          | nil => intro init; unfold csumList; simp [cadd_zero]
          | cons x xs ihx =>
            intro init; unfold csumList
            simp only [List.foldl_cons, czero_add]
            rw [ihx (cadd init x), ihx x, cadd_assoc]
        induction l with
        | nil => simp [csumList, cadd_zero]
        | cons a ltl ihl =>
          unfold csumList
          simp only [List.map_cons, List.foldl_cons, czero_add]
          rw [hfold, hfold, hfold, ihl]
          change cadd (cadd (f a) (g a)) (cadd (csumList (ltl.map f)) (csumList (ltl.map g))) =
            cadd (cadd (f a) (csumList (ltl.map f))) (cadd (g a) (csumList (ltl.map g)))
          calc cadd (cadd (f a) (g a)) (cadd (csumList (ltl.map f)) (csumList (ltl.map g)))
              = cadd (f a) (cadd (g a) (cadd (csumList (ltl.map f)) (csumList (ltl.map g)))) := cadd_assoc _ _ _
            _ = cadd (f a) (cadd (csumList (ltl.map f)) (cadd (g a) (csumList (ltl.map g)))) := by
                  congr 1; rw [← cadd_assoc (g a), cadd_comm (g a), cadd_assoc]
            _ = cadd (cadd (f a) (csumList (ltl.map f))) (cadd (g a) (csumList (ltl.map g))) := (cadd_assoc _ _ _).symm
      have hcongr : basis.map (fun t => cmul (coeffLCC ((c, s) :: tl) t) (w t)) =
          basis.map (fun t => cadd (cmul (if s = t then cmul c cone else cmul c czero) (w t))
                                   (cmul (coeffLCC tl t) (w t))) := by
        apply List.map_congr_left
        intro t _
        rw [hcoeff_cons t, cmul_comm9 _ (w t), cmul_cadd_left9, cmul_comm9 (w t), cmul_comm9 (w t)]
      rw [hcongr, hcadd_distrib]
    rw [hmap_add, ← h1]

/-- **All-`L_y`, All-Complex-Plane Eigenvalue Modulus Bound**:
For EVERY width `Ly`, EVERY sector `d` (`1 ≤ d ≤ Ly + 1`), EVERY complex parameter `v : C(R)`
with `1 ≤ |v| ≤ rv`, and EVERY eigenpair `(μ, w)` of `T_{Ly}^{(d)}(v)`,
`|μ| ≤ 2^(2 * Ly) * rv^(Ly + 1 - d)`. -/
theorem complex_exterior_eigenvalue_bound {Ly d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ Ly + 1)
    (basis : List (LinkState (2 * Ly + 1))) (hnd : basis.Nodup)
    (hcov : ∀ q, q ∈ basis ↔ defectCount q = 2 * d - 1)
    (v : Cpx R) (rv : R) (hrv : 𝟏 ≼ rv) (hv : CpxBound v rv)
    (μ : Cpx R) (w : LinkState (2 * Ly + 1) → Cpx R)
    (rw : R) (hrw : 𝟎 ≺ rw) (hw_le : ∀ t ∈ basis, CpxBound (w t) rw)
    (s₀ : LinkState (2 * Ly + 1)) (hs₀ : s₀ ∈ basis) (hw_max : cnormSq (w s₀) = rw ⊗ rw)
    (heig : cmul μ (w s₀) = csumList (basis.map (fun t => cmul (TMatEntryCpx Ly v t s₀) (w t)))) :
    let B : R := ofNatR (2 ^ (2 * Ly)) ⊗ rpow rv (Ly + 1 - d)
    cnormSq μ ≼ B ⊗ B := by
  intro B
  let wExt : LinkState (2 * Ly + 1) → Cpx R := fun t =>
    letI := Classical.propDecidable (t ∈ basis)
    if ht : t ∈ basis then w t else czero
  have hwExt : ∀ t, CpxBound (wExt t) rw := fun t => by
    letI := Classical.propDecidable (t ∈ basis)
    dsimp only [wExt]
    by_cases ht : t ∈ basis
    · rw [dite_eq_left ht]; exact hw_le t ht
    · rw [dite_eq_right ht]; exact cpxBound_mono9 cpxBound_zero (rle_of_lt hrw)
  have heig_ext : cmul μ (w s₀) =
      evalLCC wExt (evalStepsCpx v (transferSteps Ly s₀)) := by
    rw [heig]
    have hcov_steps : ∀ p ∈ evalStepsCpx v (transferSteps Ly s₀), p.2 ∈ basis := by
      intro p hp
      simp only [evalStepsCpx, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      rw [hcov q.2, transferSteps_defectCount Ly s₀ q hq]
      exact (hcov s₀).mp hs₀
    rw [evalLCC_eq_csumList_coeff wExt (evalStepsCpx v (transferSteps Ly s₀)) basis hnd hcov_steps]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [← TMatEntryCpx_eq_coeff_steps]
    letI := Classical.propDecidable (t ∈ basis)
    dsimp only [wExt]
    rw [dite_eq_left ht]
  have harc : arcCount s₀ = Ly + 1 - d := by
    have h2 := defectCount_add_two_arcCount s₀
    have hdef := (hcov s₀).mp hs₀
    omega
  have hsteps_bnd := evalStepsCpx_bound9 wExt rw (rle_of_lt hrw) hwExt rv hrv v hv
    (transferSteps Ly s₀) (Ly + 1 - d) (fun p hp => harc ▸ transferSteps_deg_le Ly s₀ p hp)
  have hlen_bnd := transferSteps_length_le Ly s₀
  have hofNat_mono : ∀ m n : Nat, m ≤ n → (ofNatR m : R) ≼ ofNatR n := fun m n hmn => by
    have : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
    rw [this, ofNatR_add9]
    have h := OrdCommRing.add_le_add_left (𝟎 : R) (ofNatR (n - m)) (ofNatR m) (ofNatR_nonneg9 (n - m))
    rwa [radd_zero] at h
  have hbnd1 : CpxBound (cmul μ (w s₀)) (B ⊗ rw) := by
    rw [heig_ext]
    apply cpxBound_mono9 hsteps_bnd
    have hnn : (𝟎 : R) ≼ rpow rv (Ly + 1 - d) ⊗ rw :=
      OrdCommRing.mul_nonneg (rpow rv (Ly + 1 - d)) rw
        (rpow_nonneg (OrdCommRing.le_trans 𝟎 𝟏 rv (rle_of_lt OrdCommRing.zero_lt_one) hrv) _) (rle_of_lt hrw)
    dsimp only [B]
    rw [OrdCommRing.mul_assoc]
    exact rmul_le_mul_of_nonneg_right (hofNat_mono _ _ hlen_bnd) hnn
  have hsq : cnormSq (cmul μ (w s₀)) ≼ (B ⊗ rw) ⊗ (B ⊗ rw) := hbnd1.2
  rw [cnormSq_mul, hw_max] at hsq
  have hrw2 : 𝟎 ≺ rw ⊗ rw := OrdCommRing.mul_pos rw rw hrw hrw
  have hswap : (B ⊗ rw) ⊗ (B ⊗ rw) = (B ⊗ B) ⊗ (rw ⊗ rw) := by
    calc (B ⊗ rw) ⊗ (B ⊗ rw) = B ⊗ (rw ⊗ (B ⊗ rw)) := OrdCommRing.mul_assoc _ _ _
      _ = B ⊗ ((B ⊗ rw) ⊗ rw) := by rw [← OrdCommRing.mul_assoc rw B rw, OrdCommRing.mul_comm rw B]
      _ = B ⊗ (B ⊗ (rw ⊗ rw)) := by rw [OrdCommRing.mul_assoc B rw rw]
      _ = (B ⊗ B) ⊗ (rw ⊗ rw) := (OrdCommRing.mul_assoc _ _ _).symm
  rw [hswap, OrdCommRing.mul_comm _ (rw ⊗ rw), OrdCommRing.mul_comm (B ⊗ B) (rw ⊗ rw)] at hsq
  exact rmul_pos_cancel_le9 hrw2 hsq

def stepsLeadingCount {N : Nat} (a : Nat) (s : LinkState N) (u : StepLCR N) : Nat :=
  u.countP (fun p => decide (p.1 = a) && decide (p.2 = s))

def stepsLowerCoeff {N : Nat} (v : Cpx R) (a : Nat) (s : LinkState N) (u : StepLCR N) : Cpx R :=
  match u with
  | [] => czero
  | (d, t) :: tl =>
    let rest := stepsLowerCoeff v a s tl
    if t = s ∧ d < a then cadd (cpow v d) rest else rest

private theorem steps_decomp9 {N : Nat} (v : Cpx R) (rv : R) (hrv : 𝟏 ≼ rv) (hv : CpxBound v rv)
    (a : Nat) (ha : 1 ≤ a) (s : LinkState N) (u : StepLCR N) (hdeg : ∀ p ∈ u, p.1 ≤ a) :
    coeffLCC (evalStepsCpx v u) s =
      cadd (cmul (⟨ofNatR (stepsLeadingCount a s u), 𝟎⟩ : Cpx R) (cpow v a)) (stepsLowerCoeff v a s u) ∧
    CpxBound (stepsLowerCoeff v a s u) (ofNatR u.length ⊗ rpow rv (a - 1)) := by
  have csmul_eq : ∀ (r : R) (z : Cpx R), cmul (⟨r, 𝟎⟩ : Cpx R) z = csmul r z := fun r z => by
    rcases z with ⟨zr, zi⟩
    unfold cmul csmul rsub
    rw [rzero_mul, rneg_zero, radd_zero, rzero_mul, radd_zero]
  induction u with
  | nil =>
    refine ⟨?_, ?_⟩
    · have h0 : (ofNatR (stepsLeadingCount a s []) : R) = 𝟎 := rfl
      simp only [evalStepsCpx, List.map_nil, coeffLCC, evalLCC, stepsLowerCoeff]
      rw [h0]
      change czero = cadd (cmul czero (cpow v a)) czero
      rw [czero_mul, cadd_zero]
    · simp only [stepsLowerCoeff, List.length_nil]
      have h0 : (ofNatR 0 : R) = 𝟎 := rfl
      rw [h0, rzero_mul]
      exact cpxBound_zero
  | cons hd tl ih =>
    rcases hd with ⟨d, t⟩
    have hda : d ≤ a := hdeg (d, t) List.mem_cons_self
    rcases ih (fun q hq => hdeg q (List.mem_cons_of_mem _ hq)) with ⟨ih_eq, ih_bnd⟩
    have hcoeff_cons : coeffLCC (evalStepsCpx v ((d, t) :: tl)) s =
        cadd (if t = s then cpow v d else czero) (coeffLCC (evalStepsCpx v tl) s) := by
      simp only [evalStepsCpx, List.map_cons, coeffLCC, evalLCC]
      by_cases hts : t = s
      · rw [ite_eq_left hts, ite_eq_left hts, cmul_comm9 _ cone, cone_mul]
      · rw [ite_eq_right hts, ite_eq_right hts, cmul_zero]
    have h0le_pow : 𝟎 ≼ rpow rv (a - 1) :=
      rpow_nonneg (OrdCommRing.le_trans 𝟎 𝟏 rv (rle_of_lt OrdCommRing.zero_lt_one) hrv) _
    by_cases hts : t = s
    · by_cases hda_eq : d = a
      · have hcnt : stepsLeadingCount a s ((d, t) :: tl) = stepsLeadingCount a s tl + 1 := by
          simp [stepsLeadingCount, hda_eq, hts]
        have hlow : stepsLowerCoeff v a s ((d, t) :: tl) = stepsLowerCoeff v a s tl := by
          dsimp only [stepsLowerCoeff]
          exact ite_eq_right (fun ⟨_, hlt⟩ => Nat.ne_of_lt hlt hda_eq)
        refine ⟨?_, ?_⟩
        · rw [hcnt, hlow, hcoeff_cons, ite_eq_left hts, hda_eq, ih_eq, ofNatR]
          have hadd_smul : (cmul (⟨ofNatR (stepsLeadingCount a s tl) ⊞ 𝟏, 𝟎⟩ : Cpx R) (cpow v a)) =
              cadd (cpow v a) (cmul (⟨ofNatR (stepsLeadingCount a s tl), 𝟎⟩ : Cpx R) (cpow v a)) := by
            rw [csmul_eq, csmul_eq]
            unfold csmul cadd
            rw [rright_distrib, rright_distrib, OrdCommRing.one_mul, OrdCommRing.one_mul,
                OrdCommRing.add_comm ((ofNatR _ : R) ⊗ _), OrdCommRing.add_comm ((ofNatR _ : R) ⊗ _)]
          rw [hadd_smul, cadd_assoc]
        · rw [hlow]; simp only [List.length_cons, ofNatR]
          have hle : (ofNatR tl.length : R) ⊗ rpow rv (a - 1) ≼ ((ofNatR tl.length : R) ⊞ 𝟏) ⊗ rpow rv (a - 1) := by
            rw [rright_distrib, OrdCommRing.one_mul]
            have h := OrdCommRing.add_le_add_left 𝟎 (rpow rv (a - 1)) ((ofNatR tl.length : R) ⊗ rpow rv (a - 1)) h0le_pow
            rwa [radd_zero] at h
          exact cpxBound_mono9 ih_bnd hle
      · have hlt : d < a := by omega
        have hcnt : stepsLeadingCount a s ((d, t) :: tl) = stepsLeadingCount a s tl := by
          simp [stepsLeadingCount, hda_eq, hts]
        have hlow : stepsLowerCoeff v a s ((d, t) :: tl) = cadd (cpow v d) (stepsLowerCoeff v a s tl) := by
          dsimp only [stepsLowerCoeff]
          exact ite_eq_left ⟨hts, hlt⟩
        refine ⟨?_, ?_⟩
        · rw [hcoeff_cons, ite_eq_left hts, ih_eq, hcnt, hlow]
          calc cadd (cpow v d) (cadd (cmul ⟨ofNatR (stepsLeadingCount a s tl), 𝟎⟩ (cpow v a)) (stepsLowerCoeff v a s tl))
            _ = cadd (cmul ⟨ofNatR (stepsLeadingCount a s tl), 𝟎⟩ (cpow v a))
                  (cadd (cpow v d) (stepsLowerCoeff v a s tl)) := by
                rw [← cadd_assoc, cadd_comm (cpow v d), cadd_assoc]
        · rw [hlow]; simp only [List.length_cons, ofNatR]
          have h1 : CpxBound (cpow v d) (rpow rv (a - 1)) :=
            cpxBound_mono9 (cpxBound_cpow9 hv d) (rpow_mono_one9 hrv (by omega))
          have hlen : ((ofNatR tl.length : R) ⊞ 𝟏) ⊗ rpow rv (a - 1) =
              rpow rv (a - 1) ⊞ ((ofNatR tl.length : R) ⊗ rpow rv (a - 1)) := by
            rw [rright_distrib, OrdCommRing.one_mul, OrdCommRing.add_comm]
          rw [hlen]; exact cpxBound_add h1 ih_bnd
    · have hcnt : stepsLeadingCount a s ((d, t) :: tl) = stepsLeadingCount a s tl := by
        simp [stepsLeadingCount, hts]
      have hlow : stepsLowerCoeff v a s ((d, t) :: tl) = stepsLowerCoeff v a s tl := by
        dsimp only [stepsLowerCoeff]
        exact ite_eq_right (fun ⟨ht, _⟩ => hts ht)
      refine ⟨?_, ?_⟩
      · rw [hcoeff_cons, ite_eq_right hts, czero_add, ih_eq, hcnt, hlow]
      · rw [hlow]; simp only [List.length_cons, ofNatR]
        have hle : (ofNatR tl.length : R) ⊗ rpow rv (a - 1) ≼ (ofNatR tl.length ⊞ 𝟏) ⊗ rpow rv (a - 1) := by
          rw [rright_distrib, OrdCommRing.one_mul]
          have h := OrdCommRing.add_le_add_left 𝟎 (rpow rv (a - 1)) ((ofNatR tl.length : R) ⊗ rpow rv (a - 1)) h0le_pow
          rwa [radd_zero] at h
        exact cpxBound_mono9 ih_bnd hle

/-- **All-`L_y`, All-Complex-Plane Exterior Strict Sector Domination**:
For EVERY width `Ly ≥ 1`, EVERY pair of sectors `1 ≤ d1 < d2 ≤ Ly + 1`, EVERY complex parameter
`v : C(R)` with `|v| = rv ≥ 1` and `rv > 2 * m1 * 2^(2 * Ly)` (where `m1 = dim(W_{d1})`),
for ANY eigenvalue list `eigs` of sector `d1` summing to `Tr(T_{Ly}^{(d1)}(v))`,
some eigenvalue in `eigs` strictly dominates **every** eigenvalue `μ` of sector `d2`:
`|μ|^2 < |eigs i|^2`. In particular, for `d1 = 1` and ALL `d2 ≥ 2`, `sector 1` contains a strictly
dominant eigenvalue across all complex angles `arg(v) ∈ [0, 2π)` outside `|v| ≤ 2 * dim(d1) * 4^Ly`. -/
theorem complex_exterior_sector_domination {Ly d1 d2 : Nat}
    (hd1 : 1 ≤ d1) (h12 : d1 < d2) (hd2 : d2 ≤ Ly + 1)
    (basis1 : List (LinkState (2 * Ly + 1))) (_hnd1 : basis1.Nodup)
    (hcov1 : ∀ q, q ∈ basis1 ↔ defectCount q = 2 * d1 - 1)
    (basis2 : List (LinkState (2 * Ly + 1))) (hnd2 : basis2.Nodup)
    (hcov2 : ∀ q, q ∈ basis2 ↔ defectCount q = 2 * d2 - 1)
    (v : Cpx R) (rv : R) (hrv : 𝟏 ≼ rv) (hv_eq : cnormSq v = rv ⊗ rv)
    (hv_thresh : ofNatR (2 * basis1.length * 2 ^ (2 * Ly)) ≺ rv)
    (eigs : List (Cpx R)) (hlen_eigs : eigs.length = basis1.length)
    (htr : csumList eigs = csumList (basis1.map (fun s => TMatEntryCpx Ly v s s)))
    (μ : Cpx R) (w : LinkState (2 * Ly + 1) → Cpx R)
    (rw : R) (hrw : 𝟎 ≺ rw) (hw_le : ∀ t ∈ basis2, CpxBound (w t) rw)
    (s₀ : LinkState (2 * Ly + 1)) (hs₀ : s₀ ∈ basis2) (hw_max : cnormSq (w s₀) = rw ⊗ rw)
    (heig : cmul μ (w s₀) = csumList (basis2.map (fun t => cmul (TMatEntryCpx Ly v t s₀) (w t)))) :
    ∃ e ∈ eigs, cnormSq μ ≺ cnormSq e := by
  have hv_bnd : CpxBound v rv := ⟨OrdCommRing.le_trans 𝟎 𝟏 rv (rle_of_lt OrdCommRing.zero_lt_one) hrv,
    by rw [hv_eq]; exact OrdCommRing.le_refl _⟩
  let a1 := Ly + 1 - d1
  let a2 := Ly + 1 - d2
  have ha1 : 1 ≤ a1 := by omega
  have ha21 : a2 ≤ a1 - 1 := by omega
  have hofNat_mono : ∀ m n : Nat, m ≤ n → (ofNatR m : R) ≼ ofNatR n := fun m n hmn => by
    have : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
    rw [this, ofNatR_add9]
    have h := OrdCommRing.add_le_add_left (𝟎 : R) (ofNatR (n - m)) (ofNatR m) (ofNatR_nonneg9 (n - m))
    rwa [radd_zero] at h
  -- Step 1: Upper bound on `cnormSq μ` via `complex_exterior_eigenvalue_bound`
  have hmu_bnd : cnormSq μ ≼ (ofNatR (2 ^ (2 * Ly)) ⊗ rpow rv a2) ⊗ (ofNatR (2 ^ (2 * Ly)) ⊗ rpow rv a2) :=
    complex_exterior_eigenvalue_bound (by omega) hd2 basis2 hnd2 hcov2 v rv hrv hv_bnd μ w rw hrw hw_le s₀ hs₀ hw_max heig
  let rmax : R := ofNatR (2 ^ (2 * Ly)) ⊗ rpow rv (a1 - 1)
  have hrmax_nonneg : 𝟎 ≼ rmax := OrdCommRing.mul_nonneg (ofNatR (2 ^ (2 * Ly))) (rpow rv (a1 - 1))
    (ofNatR_nonneg9 _) (rpow_nonneg (OrdCommRing.le_trans 𝟎 𝟏 rv (rle_of_lt OrdCommRing.zero_lt_one) hrv) _)
  have hmu_rmax : CpxBound μ rmax := by
    refine ⟨hrmax_nonneg, ?_⟩
    have hsub : (ofNatR (2 ^ (2 * Ly)) : R) ⊗ rpow rv a2 ≼ rmax :=
      rmul_le_mul_of_nonneg_left (rpow_mono_one9 hrv ha21) (ofNatR_nonneg9 (2 ^ (2 * Ly)))
    have hnn2 : 𝟎 ≼ (ofNatR (2 ^ (2 * Ly)) : R) ⊗ rpow rv a2 :=
      OrdCommRing.mul_nonneg (ofNatR (2 ^ (2 * Ly))) (rpow rv a2) (ofNatR_nonneg9 _)
        (rpow_nonneg (OrdCommRing.le_trans 𝟎 𝟏 rv (rle_of_lt OrdCommRing.zero_lt_one) hrv) _)
    exact OrdCommRing.le_trans _ _ _ hmu_bnd (OrdCommRing.le_trans _ _ _
      (rmul_le_mul_of_nonneg_right hsub hnn2) (rmul_le_mul_of_nonneg_left hsub hrmax_nonneg))
  -- Step 2: Trace decomposition across `basis1`
  have harc1 : ∀ s ∈ basis1, arcCount s = a1 := fun s hs => by
    have h2 := defectCount_add_two_arcCount s
    have hd := (hcov1 s).mp hs
    omega
  let countDiag := fun s => stepsLeadingCount a1 s (transferSteps Ly s)
  let lowDiag := fun s => stepsLowerCoeff v a1 s (transferSteps Ly s)
  have hdiag_mem : ∀ s ∈ basis1,
      TMatEntryCpx Ly v s s = cadd (cmul (⟨ofNatR (countDiag s), 𝟎⟩ : Cpx R) (cpow v a1)) (lowDiag s) ∧
      CpxBound (lowDiag s) rmax := fun s hs => by
    rw [TMatEntryCpx_eq_coeff_steps]
    have hdec := steps_decomp9 v rv hrv hv_bnd a1 ha1 s (transferSteps Ly s)
      (fun p hp => harc1 s hs ▸ transferSteps_deg_le Ly s p hp)
    refine ⟨hdec.1, cpxBound_mono9 hdec.2 ?_⟩
    exact rmul_le_mul_of_nonneg_right (hofNat_mono _ _ (transferSteps_length_le Ly s))
      (rpow_nonneg (OrdCommRing.le_trans 𝟎 𝟏 rv (rle_of_lt OrdCommRing.zero_lt_one) hrv) _)
  -- Sum over `basis1`
  have hsum_decomp : ∀ l : List (LinkState (2 * Ly + 1)), l ⊆ basis1 →
      ∃ c_l : Nat, ∃ rem : Cpx R,
        csumList (l.map (fun s => TMatEntryCpx Ly v s s)) =
          cadd (cmul (⟨ofNatR c_l, 𝟎⟩ : Cpx R) (cpow v a1)) rem ∧
        CpxBound rem (ofNatR l.length ⊗ rmax) ∧
        (canonMonomerDimer Ly d1 hd1 (by omega) ∈ l → 1 ≤ c_l) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨0, czero, ?_, ?_, fun h => by cases h⟩
      · simp [csumList, ofNatR, cmul, rsub, rzero_mul, rneg_zero, radd_zero, cadd_zero]; rfl
      · simp [ofNatR, rzero_mul]; exact cpxBound_zero
    | cons hd tl ih =>
      intro hsub
      rcases ih (fun x hx => hsub (List.mem_cons_of_mem _ hx)) with ⟨c_tl, rem_tl, heq_tl, hbnd_tl, hpos_tl⟩
      rcases hdiag_mem hd (hsub List.mem_cons_self) with ⟨heq_hd, hbnd_hd⟩
      have hfold : ∀ (ll : List (Cpx R)) (init : Cpx R),
          ll.foldl cadd init = cadd init (csumList ll) := by
        intro ll; induction ll with
        | nil => intro init; unfold csumList; simp [cadd_zero]
        | cons x xs ihx =>
          intro init; unfold csumList
          simp only [List.foldl_cons, czero_add]
          rw [ihx (cadd init x), ihx x, cadd_assoc]
      refine ⟨countDiag hd + c_tl, cadd (lowDiag hd) rem_tl, ?_, ?_, ?_⟩
      · unfold csumList
        simp only [List.map_cons, List.foldl_cons, czero_add]
        rw [hfold]
        change cadd (TMatEntryCpx Ly v hd hd) (csumList (tl.map (fun s => TMatEntryCpx Ly v s s))) = _
        rw [heq_hd, heq_tl]
        have hcoeff_add : cmul (⟨ofNatR (countDiag hd + c_tl), 𝟎⟩ : Cpx R) (cpow v a1) =
            cadd (cmul (⟨ofNatR (countDiag hd), 𝟎⟩ : Cpx R) (cpow v a1))
                 (cmul (⟨ofNatR c_tl, 𝟎⟩ : Cpx R) (cpow v a1)) := by
          rw [ofNatR_add9]
          have hcsmul : ∀ (r : R) (z : Cpx R), cmul (⟨r, 𝟎⟩ : Cpx R) z = csmul r z := fun r z => by
            rcases z with ⟨zr, zi⟩; unfold cmul csmul rsub; rw [rzero_mul, rneg_zero, radd_zero, rzero_mul, radd_zero]
          rw [hcsmul, hcsmul, hcsmul]
          unfold csmul cadd; rw [rright_distrib, rright_distrib]
        rw [hcoeff_add]
        let A1 := cmul (⟨ofNatR (countDiag hd), 𝟎⟩ : Cpx R) (cpow v a1)
        let A2 := cmul (⟨ofNatR c_tl, 𝟎⟩ : Cpx R) (cpow v a1)
        let B1 := lowDiag hd
        let B2 := rem_tl
        calc cadd (cadd A1 B1) (cadd A2 B2)
            = cadd A1 (cadd B1 (cadd A2 B2)) := cadd_assoc _ _ _
          _ = cadd A1 (cadd A2 (cadd B1 B2)) := by congr 1; rw [← cadd_assoc B1, cadd_comm B1 A2, cadd_assoc]
          _ = cadd (cadd A1 A2) (cadd B1 B2) := (cadd_assoc _ _ _).symm
      · simp only [List.length_cons, ofNatR]
        have hlen : (ofNatR tl.length ⊞ 𝟏) ⊗ rmax = rmax ⊞ (ofNatR tl.length ⊗ rmax) := by
          rw [rright_distrib, OrdCommRing.one_mul, OrdCommRing.add_comm]
        rw [hlen]; exact cpxBound_add hbnd_hd hbnd_tl
      · intro hcm
        cases hcm with
        | head =>
          let cmd := canonMonomerDimer Ly d1 hd1 (by omega)
          have hmd := monomerDimer_mem_transferSteps Ly cmd (isMonomerDimer_canonMonomerDimer Ly d1 hd1 (by omega))
          have harc_hd := harc1 cmd (hsub List.mem_cons_self)
          have hmem_cnt : ∀ (u : StepLCR (2 * Ly + 1)) (q : Nat × LinkState (2 * Ly + 1)),
              q ∈ u → q.1 = a1 → q.2 = cmd → 1 ≤ u.countP (fun p => decide (p.1 = a1) && decide (p.2 = cmd)) := by
            intro u q hq hq1 hq2
            induction u with
            | nil => cases hq
            | cons x xs ihl =>
              simp only [List.countP_cons]
              cases hq with
              | head => simp [hq1, hq2]
              | tail _ hxt => have := ihl hxt; omega
          have h1 := hmem_cnt (transferSteps Ly cmd) (arcCount cmd, cmd) hmd harc_hd rfl
          dsimp only [countDiag, stepsLeadingCount, cmd] at *
          omega
        | tail _ htl =>
          have := hpos_tl htl
          dsimp only [countDiag, stepsLeadingCount] at *
          omega
  rcases hsum_decomp basis1 (fun _ hx => hx) with ⟨c_tot, rem, htr_eq, hrem_bnd, hc_pos⟩
  have hcm_mem : canonMonomerDimer Ly d1 hd1 (by omega) ∈ basis1 := by
    rw [hcov1]; exact defectCount_canonMonomerDimer Ly d1 hd1 (by omega)
  have hc_ge1 : 1 ≤ c_tot := hc_pos hcm_mem
  -- Step 3: Pigeonhole contradiction if all eigenvalues satisfy `cnormSq e ≼ cnormSq μ`
  apply Classical.byContradiction
  intro hnone
  have hall_le : ∀ e ∈ eigs, CpxBound e rmax := fun e he => by
    have hnot : ¬ (cnormSq μ ≺ cnormSq e) := fun h => hnone ⟨e, he, h⟩
    rcases OrdCommRing.le_total (cnormSq e) (cnormSq μ) with hle | hge
    · exact ⟨hrmax_nonneg, OrdCommRing.le_trans _ _ _ hle hmu_rmax.2⟩
    · have heq : cnormSq e = cnormSq μ := by
        apply Classical.byContradiction
        intro hne
        exact hnot ((OrdCommRing.lt_iff_le_not_le _ _).mpr ⟨hge, fun h => hne (OrdCommRing.le_antisymm _ _ h hge)⟩)
      exact ⟨hrmax_nonneg, heq ▸ hmu_rmax.2⟩
  have htr_bnd : CpxBound (csumList eigs) (ofNatR basis1.length ⊗ rmax) := by
    rw [← hlen_eigs]
    have h1 := cpxBound_sum (fun x => x) (fun _ => rmax) eigs (fun e he => hall_le e he)
    have hmap_id : eigs.map (fun x : Cpx R => x) = eigs := List.map_id _
    have hrsum_const : ∀ (n : Nat) (x : R), rsumList (List.replicate n x) = ofNatR n ⊗ x := fun n x => by
      have hfold : ∀ (ll : List R) (init : R), ll.foldl OrdCommRing.add init = init ⊞ rsumList ll := by
        intro ll; induction ll with
        | nil => intro init; unfold rsumList; simp [radd_zero]
        | cons a tl ih => intro init; unfold rsumList; simp only [List.foldl_cons, OrdCommRing.zero_add]; rw [ih (init ⊞ a), ih a, OrdCommRing.add_assoc]
      induction n with
      | zero => unfold rsumList; simp [ofNatR, rzero_mul]
      | succ n ihn =>
        simp only [List.replicate_succ, rsumList, List.foldl_cons, OrdCommRing.zero_add]
        rw [hfold, ihn]
        change x ⊞ (ofNatR n ⊗ x) = (ofNatR n ⊞ 𝟏) ⊗ x
        rw [rright_distrib, OrdCommRing.one_mul, OrdCommRing.add_comm]
    have hmap_rep : ∀ ll : List (Cpx R), ll.map (fun _ => rmax) = List.replicate ll.length rmax := fun ll => by
      induction ll with | nil => rfl | cons _ tl ihl => simp [List.replicate_succ, ihl]
    rw [hmap_id, hmap_rep eigs, hrsum_const] at h1
    exact h1
  -- Negate `rem` so `csmul (ofNatR c_tot) (cpow v a1) = csumList eigs - rem`
  rw [htr, htr_eq] at htr_bnd
  let negRem : Cpx R := ⟨⊖rem.re, ⊖rem.im⟩
  have hnegRem_bnd : CpxBound negRem (ofNatR basis1.length ⊗ rmax) := by
    refine ⟨hrem_bnd.1, ?_⟩
    have hnorm : cnormSq negRem = cnormSq rem := by
      unfold cnormSq negRem; simp only [rneg_mul_neg]
    rw [hnorm]; exact hrem_bnd.2
  have hlead_eq : cmul (⟨ofNatR c_tot, 𝟎⟩ : Cpx R) (cpow v a1) =
      cadd (cadd (cmul (⟨ofNatR c_tot, 𝟎⟩ : Cpx R) (cpow v a1)) rem) negRem := by
    rcases cmul (⟨ofNatR c_tot, 𝟎⟩ : Cpx R) (cpow v a1) with ⟨ar, ai⟩
    rcases rem with ⟨br, bi⟩
    unfold cadd negRem
    congr 1 <;> rw [OrdCommRing.add_assoc, radd_right_neg, radd_zero]
  have hlead_bnd : CpxBound (cmul (⟨ofNatR c_tot, 𝟎⟩ : Cpx R) (cpow v a1))
      ((ofNatR basis1.length ⊗ rmax) ⊞ (ofNatR basis1.length ⊗ rmax)) := by
    rw [hlead_eq]; exact cpxBound_add htr_bnd hnegRem_bnd
  have hsum2 : (ofNatR basis1.length ⊗ rmax) ⊞ (ofNatR basis1.length ⊗ rmax) =
      ofNatR (2 * basis1.length * 2 ^ (2 * Ly)) ⊗ rpow rv (a1 - 1) := by
    have h2 : ofNatR (2 * basis1.length) = (ofNatR basis1.length ⊞ ofNatR basis1.length : R) := by
      have : 2 * basis1.length = basis1.length + basis1.length := Nat.two_mul _
      rw [this, ofNatR_add9]
    dsimp only [rmax]
    rw [← rright_distrib, ← h2, ← OrdCommRing.mul_assoc, ← ofNatR_mul9]
  rw [hsum2] at hlead_bnd
  -- Yet `|c_tot * v^a1|^2 = (c_tot * rv^a1)^2 > (2*m1*2^(2*Ly) * rv^(a1-1))^2`!
  have hnorm_lead : cnormSq (cmul (⟨ofNatR c_tot, 𝟎⟩ : Cpx R) (cpow v a1)) =
      (ofNatR c_tot ⊗ rpow rv a1) ⊗ (ofNatR c_tot ⊗ rpow rv a1) := by
    rw [cnormSq_mul, cnormSq_pow, hv_eq]
    have hc : cnormSq (⟨ofNatR c_tot, 𝟎⟩ : Cpx R) = ofNatR c_tot ⊗ ofNatR c_tot := by
      unfold cnormSq; rw [rmul_zero, radd_zero]
    have hrpow_sq : ∀ k : Nat, rpow (rv ⊗ rv) k = rpow rv k ⊗ rpow rv k := fun k => by
      induction k with
      | zero => simp [rpow, OrdCommRing.one_mul]
      | succ k ihk =>
        unfold rpow; rw [ihk]
        calc (rpow rv k ⊗ rpow rv k) ⊗ (rv ⊗ rv) = rpow rv k ⊗ (rpow rv k ⊗ (rv ⊗ rv)) := OrdCommRing.mul_assoc _ _ _
          _ = rpow rv k ⊗ ((rv ⊗ rpow rv k) ⊗ rv) := by rw [← OrdCommRing.mul_assoc (rpow rv k) rv rv, OrdCommRing.mul_comm (rpow rv k) rv]
          _ = rpow rv k ⊗ (rv ⊗ (rpow rv k ⊗ rv)) := by rw [OrdCommRing.mul_assoc rv (rpow rv k) rv]
          _ = (rpow rv k ⊗ rv) ⊗ (rpow rv k ⊗ rv) := (OrdCommRing.mul_assoc _ _ _).symm
    rw [hc, hrpow_sq]
    calc (ofNatR c_tot ⊗ ofNatR c_tot) ⊗ (rpow rv a1 ⊗ rpow rv a1)
        = ofNatR c_tot ⊗ (ofNatR c_tot ⊗ (rpow rv a1 ⊗ rpow rv a1)) := OrdCommRing.mul_assoc _ _ _
      _ = ofNatR c_tot ⊗ ((rpow rv a1 ⊗ ofNatR c_tot) ⊗ rpow rv a1) := by
            rw [← OrdCommRing.mul_assoc (ofNatR c_tot) (rpow rv a1) (rpow rv a1), OrdCommRing.mul_comm (ofNatR c_tot) (rpow rv a1)]
      _ = ofNatR c_tot ⊗ (rpow rv a1 ⊗ (ofNatR c_tot ⊗ rpow rv a1)) := by rw [OrdCommRing.mul_assoc (rpow rv a1)]
      _ = (ofNatR c_tot ⊗ rpow rv a1) ⊗ (ofNatR c_tot ⊗ rpow rv a1) := (OrdCommRing.mul_assoc _ _ _).symm
  have hrpow_a1 : rpow rv a1 = rv ⊗ rpow rv (a1 - 1) := by
    have ha1s : a1 = (a1 - 1) + 1 := by omega
    rw [ha1s]
    change rpow rv (a1 - 1) ⊗ rv = rv ⊗ rpow rv (a1 - 1)
    exact OrdCommRing.mul_comm _ _
  have hrpow_pos : 𝟎 ≺ rpow rv (a1 - 1) :=
    rlt_of_lt_of_le OrdCommRing.zero_lt_one (rpow_ge_one9 hrv (a1 - 1))
  have hlt1 : ofNatR (2 * basis1.length * 2 ^ (2 * Ly)) ⊗ rpow rv (a1 - 1) ≺ rpow rv a1 := by
    rw [hrpow_a1, OrdCommRing.mul_comm _ (rpow rv (a1 - 1)), OrdCommRing.mul_comm rv (rpow rv (a1 - 1))]
    exact rmul_lt_mul_of_pos_left hv_thresh hrpow_pos
  have hc1_le : 𝟏 ≼ (ofNatR c_tot : R) := by simpa [ofNatR, OrdCommRing.zero_add] using hofNat_mono 1 c_tot hc_ge1
  have hrpow_nonneg : 𝟎 ≼ rpow rv a1 := rle_of_lt (rlt_of_lt_of_le OrdCommRing.zero_lt_one (rpow_ge_one9 hrv a1))
  have hlt2 : ofNatR (2 * basis1.length * 2 ^ (2 * Ly)) ⊗ rpow rv (a1 - 1) ≺ ofNatR c_tot ⊗ rpow rv a1 := by
    have h := rmul_le_mul_of_nonneg_right hc1_le hrpow_nonneg
    rw [OrdCommRing.one_mul] at h
    exact rlt_of_lt_of_le hlt1 h
  let lhsR := ofNatR (2 * basis1.length * 2 ^ (2 * Ly)) ⊗ rpow rv (a1 - 1)
  let rhsR := ofNatR c_tot ⊗ rpow rv a1
  have hsq_lt : lhsR ⊗ lhsR ≺ rhsR ⊗ rhsR := by
    have h0rhs : 𝟎 ≺ rhsR := rlt_of_le_of_lt hlead_bnd.1 hlt2
    have h1 := rmul_le_mul_of_nonneg_right (rle_of_lt hlt2) hlead_bnd.1
    have h2 := rmul_lt_mul_of_pos_left hlt2 h0rhs
    exact rlt_of_le_of_lt h1 h2
  have hbad := hlead_bnd.2
  rw [hnorm_lead] at hbad
  exact absurd hbad (((OrdCommRing.lt_iff_le_not_le _ _).mp hsq_lt).2)



end ComplexExteriorDomination

end SelfDualPottsStrip




