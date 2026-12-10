/-!
# Maximal Angle of the Cone Sum `PSD_n + N_n` and `COP_4`

Self-contained, `Init`-only Lean 4 (`v4.36.0`) formalization resolving open questions from
Section 3.3 of:
  A. Berman, M. Dür, and N. Shaked-Monderer,
  "Open problems in the theory of completely positive and copositive matrices",
  Electronic Journal of Linear Algebra 29 (2015), pp. 46–58.

Main results formalized with zero external imports and zero custom axioms:
1. `cone_sum_maximal_angle_bilinear` & `cone_sum_maximal_angle_sq`:
   For any two acute convex cones `P, N` in a real inner product space and any `γ ∈ (0, 1]`,
   the maximal angle of `P + N` equals the maximal cross-angle between `P` and `N`.
2. `psd_acute`: Constructive proof (via symmetric Gaussian elimination / `LDL^T`
   decomposition by induction on `n`) that the cone `PSD_n` of `n × n` positive
   semidefinite matrices over any linearly ordered field is acute under the Frobenius
   trace inner product `⟨A, B⟩ = Tr(AB)`.
3. `spn_maximal_angle_eq_cross`: Concrete instantiation on `n × n` symmetric matrices
   for all `n : Nat`, proving that `θ_max(PSD_n + N_n) = θ_max(PSD_n, N_n)` for all `n`
   (so `θ_max(PSD_n + N_n)` is always attained at a pair `(P, N) ∈ PSD_n × N_n`).
4. `four_eigenvalue_bound`: Elementary algebraic proof that for any 4 eigenvalues
   `l₁, l₂, l₃, l₄` with `l₁ ≥ |lᵢ|` and `l₁ + l₂ + l₃ + l₄ ≥ 0`,
   `2 * ∑_{lᵢ < 0} lᵢ² ≤ ∑ lᵢ²`, which yields `ψ₄ = 3π/4` and hence
   `θ_max(COP_4) = θ_max(PSD_4 + N_4) = 3π/4`.
5. `spn4_attains_3pi4`: Explicit witness `(P₄, N₄) ∈ PSD_4 × N_4` attaining
   `⟨P₄, N₄⟩ < 0` and `2 ⟨P₄, N₄⟩² = ‖P₄‖_F² ‖N₄‖_F²`.
-/

namespace MaximalAngleSPN

/-! ## Part 1: Linearly Ordered Field Typeclass and Basic Lemmas -/

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_neg : ∀ a : F, add a (neg a) = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a : F, le a a
  le_trans : ∀ {a b c : F}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : F}, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : F, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b : F}, le a b → ∀ c : F, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : F}, le zero a → le zero b → le zero (mul a b)

section FieldOps

variable {F : Type} [OrderedField F]

local notation "fzero" => OrderedField.zero
local notation "fone" => OrderedField.one
local notation "ftwo" => OrderedField.add OrderedField.one OrderedField.one
local notation "fneg" => OrderedField.neg
local notation "finv" => OrderedField.inv
local notation "fadd" => OrderedField.add
local notation "fmul" => OrderedField.mul
local notation "fle" => OrderedField.le
local notation "flt" => OrderedField.lt
local infixl:65 " +ᶠ " => OrderedField.add
local notation:65 a:65 " -ᶠ " b:66 => OrderedField.add a (OrderedField.neg b)
local infixl:70 " *ᶠ " => OrderedField.mul
local infix:50 " ≤ᶠ " => OrderedField.le
local infix:50 " <ᶠ " => OrderedField.lt

theorem add_zero' (a : F) : a +ᶠ fzero = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem neg_add' (a : F) : fneg a +ᶠ a = fzero := by
  rw [OrderedField.add_comm, OrderedField.add_neg]

theorem mul_one' (a : F) : a *ᶠ fone = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib' (a b c : F) : (a +ᶠ b) *ᶠ c = (a *ᶠ c) +ᶠ (b *ᶠ c) := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel' {a b c : F} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 : fneg a +ᶠ (a +ᶠ b) = fneg a +ᶠ (a +ᶠ c) := congrArg (fadd (fneg a)) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, neg_add', OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem mul_zero' (a : F) : a *ᶠ fzero = fzero := by
  have h : (a *ᶠ fzero) +ᶠ (a *ᶠ fzero) = (a *ᶠ fzero) +ᶠ fzero := by
    rw [← OrderedField.left_distrib, OrderedField.zero_add, add_zero']
  exact add_left_cancel' h

theorem zero_mul' (a : F) : fzero *ᶠ a = fzero := by
  rw [OrderedField.mul_comm, mul_zero']

theorem neg_eq_of_add_eq_zero {a b : F} (h : a +ᶠ b = fzero) : b = fneg a := by
  have h1 : a +ᶠ b = a +ᶠ fneg a := by rw [h, OrderedField.add_neg]
  exact add_left_cancel' h1

theorem neg_neg' (a : F) : fneg (fneg a) = a := by
  symm; exact neg_eq_of_add_eq_zero (neg_add' a)

theorem neg_zero' : fneg (fzero : F) = fzero := by
  symm; exact neg_eq_of_add_eq_zero (OrderedField.zero_add fzero)

theorem neg_add_distrib (a b : F) : fneg (a +ᶠ b) = fneg a +ᶠ fneg b := by
  symm; apply neg_eq_of_add_eq_zero
  calc (a +ᶠ b) +ᶠ (fneg a +ᶠ fneg b)
      = (a +ᶠ fneg a) +ᶠ (b +ᶠ fneg b) := by
          rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (fneg a) (fneg b),
              OrderedField.add_comm b (fneg a), OrderedField.add_assoc (fneg a) b (fneg b),
              ← OrderedField.add_assoc]
    _ = fzero +ᶠ fzero := by rw [OrderedField.add_neg, OrderedField.add_neg]
    _ = fzero := OrderedField.zero_add fzero

theorem mul_neg' (a b : F) : a *ᶠ fneg b = fneg (a *ᶠ b) := by
  apply neg_eq_of_add_eq_zero
  rw [← OrderedField.left_distrib, OrderedField.add_neg, mul_zero']

theorem neg_mul' (a b : F) : fneg a *ᶠ b = fneg (a *ᶠ b) := by
  rw [OrderedField.mul_comm, mul_neg', OrderedField.mul_comm]

theorem neg_mul_neg' (a b : F) : fneg a *ᶠ fneg b = a *ᶠ b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem sub_self' (a : F) : a -ᶠ a = fzero := OrderedField.add_neg a

theorem add_le_add_right' {a b : F} (h : a ≤ᶠ b) (c : F) : a +ᶠ c ≤ᶠ b +ᶠ c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left h c

theorem add_le_add' {a b c d : F} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : a +ᶠ c ≤ᶠ b +ᶠ d :=
  OrderedField.le_trans (add_le_add_right' h1 c) (OrderedField.add_le_add_left h2 b)

theorem add_nonneg' {a b : F} (ha : fzero ≤ᶠ a) (hb : fzero ≤ᶠ b) : fzero ≤ᶠ a +ᶠ b := by
  have h := add_le_add' ha hb
  rw [OrderedField.zero_add] at h
  exact h

theorem le_of_sub_nonneg {a b : F} (h : fzero ≤ᶠ b -ᶠ a) : a ≤ᶠ b := by
  have h1 := add_le_add_right' h a
  rw [OrderedField.zero_add, OrderedField.add_assoc, neg_add', add_zero'] at h1
  exact h1

theorem sub_nonneg_of_le {a b : F} (h : a ≤ᶠ b) : fzero ≤ᶠ b -ᶠ a := by
  have h1 := add_le_add_right' h (fneg a)
  rw [OrderedField.add_neg] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ᶠ fzero) : fzero ≤ᶠ fneg a := by
  have h1 := sub_nonneg_of_le h
  rw [OrderedField.zero_add] at h1
  exact h1

theorem neg_le_neg' {a b : F} (h : a ≤ᶠ b) : fneg b ≤ᶠ fneg a := by
  apply le_of_sub_nonneg
  rw [neg_neg', OrderedField.add_comm]
  exact sub_nonneg_of_le h

theorem le_of_lt' {a b : F} (h : a <ᶠ b) : a ≤ᶠ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt' {a b : F} (h : a <ᶠ b) : ¬ (b ≤ᶠ a) :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).2

theorem ne_of_lt' {a b : F} (h : a <ᶠ b) : a ≠ b := by
  intro heq
  subst heq
  exact not_le_of_lt' h (OrderedField.le_refl a)

theorem lt_of_le_of_lt' {a b c : F} (h1 : a ≤ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c := by
  rw [OrderedField.lt_iff_le_not_le]
  exact ⟨OrderedField.le_trans h1 (le_of_lt' h2),
    fun hca => not_le_of_lt' h2 (OrderedField.le_trans hca h1)⟩

theorem lt_of_lt_of_le' {a b c : F} (h1 : a <ᶠ b) (h2 : b ≤ᶠ c) : a <ᶠ c := by
  rw [OrderedField.lt_iff_le_not_le]
  exact ⟨OrderedField.le_trans (le_of_lt' h1) h2,
    fun hca => not_le_of_lt' h1 (OrderedField.le_trans h2 hca)⟩

theorem sq_nonneg' (a : F) : fzero ≤ᶠ a *ᶠ a := by
  cases OrderedField.le_total fzero a with
  | inl h => exact OrderedField.mul_nonneg h h
  | inr h =>
    have hn : fzero ≤ᶠ fneg a := neg_nonneg_of_nonpos h
    have hsq := OrderedField.mul_nonneg hn hn
    rw [neg_mul_neg'] at hsq
    exact hsq

theorem zero_le_one' : (fzero : F) ≤ᶠ fone := by
  have h := sq_nonneg' (fone : F)
  rw [OrderedField.one_mul] at h
  exact h

theorem zero_lt_one' : (fzero : F) <ᶠ fone := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨zero_le_one', fun h => ?_⟩
  exact OrderedField.zero_ne_one (OrderedField.le_antisymm zero_le_one' h)

theorem zero_lt_two' : (fzero : F) <ᶠ ftwo := by
  have h1 : (fone : F) ≤ᶠ ftwo := by
    have h := OrderedField.add_le_add_left zero_le_one' (fone : F)
    rw [add_zero'] at h
    exact h
  exact lt_of_lt_of_le' zero_lt_one' h1

theorem mul_le_mul_of_nonneg_left' {a b c : F} (h : a ≤ᶠ b) (hc : fzero ≤ᶠ c) :
    c *ᶠ a ≤ᶠ c *ᶠ b := by
  apply le_of_sub_nonneg
  have hsub := sub_nonneg_of_le h
  have hm := OrderedField.mul_nonneg hc hsub
  rw [OrderedField.left_distrib, mul_neg'] at hm
  exact hm

theorem mul_le_mul_of_nonneg_right' {a b c : F} (h : a ≤ᶠ b) (hc : fzero ≤ᶠ c) :
    a *ᶠ c ≤ᶠ b *ᶠ c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left' h hc

theorem mul_pos' {a b : F} (ha : fzero <ᶠ a) (hb : fzero <ᶠ b) : fzero <ᶠ a *ᶠ b := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.mul_nonneg (le_of_lt' ha) (le_of_lt' hb), fun hle => ?_⟩
  have heq : a *ᶠ b = fzero := OrderedField.le_antisymm hle (OrderedField.mul_nonneg (le_of_lt' ha) (le_of_lt' hb))
  have ha0 : a ≠ fzero := fun h => ne_of_lt' ha h.symm
  have hb0 : b ≠ fzero := fun h => ne_of_lt' hb h.symm
  have h1 : finv a *ᶠ (a *ᶠ b) = finv a *ᶠ fzero := congrArg (fmul (finv a)) heq
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm (finv a) a,
      OrderedField.mul_inv_cancel a ha0, OrderedField.one_mul, mul_zero'] at h1
  exact hb0 h1

theorem inv_pos' {a : F} (ha : fzero <ᶠ a) : fzero <ᶠ finv a := by
  cases OrderedField.le_total fzero (finv a) with
  | inl h =>
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨h, fun hle => ?_⟩
    have heq : finv a = fzero := OrderedField.le_antisymm hle h
    have ha0 : a ≠ fzero := fun h0 => ne_of_lt' ha h0.symm
    have h1 := OrderedField.mul_inv_cancel a ha0
    rw [heq, mul_zero'] at h1
    exact OrderedField.zero_ne_one h1
  | inr h =>
    exfalso
    have hn : fzero ≤ᶠ fneg (finv a) := neg_nonneg_of_nonpos h
    have hm := OrderedField.mul_nonneg (le_of_lt' ha) hn
    rw [mul_neg', OrderedField.mul_inv_cancel a (fun h0 => ne_of_lt' ha h0.symm)] at hm
    have h1 := add_le_add_right' hm fone
    rw [OrderedField.zero_add, neg_add'] at h1
    exact not_le_of_lt' zero_lt_one' h1

theorem nonneg_of_mul_pos_nonneg {a b : F} (ha : fzero <ᶠ a) (hab : fzero ≤ᶠ a *ᶠ b) :
    fzero ≤ᶠ b := by
  have hinv := le_of_lt' (inv_pos' ha)
  have h := OrderedField.mul_nonneg hinv hab
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm (finv a) a,
      OrderedField.mul_inv_cancel a (fun h0 => ne_of_lt' ha h0.symm), OrderedField.one_mul] at h
  exact h

theorem two_mul_eq_add_self (a : F) : ftwo *ᶠ a = a +ᶠ a := by
  rw [right_distrib', OrderedField.one_mul]

/-- AM-GM in squared form: `2 a b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : F) : ftwo *ᶠ (a *ᶠ b) ≤ᶠ (a *ᶠ a) +ᶠ (b *ᶠ b) := by
  apply le_of_sub_nonneg
  have h : ((a *ᶠ a) +ᶠ (b *ᶠ b)) -ᶠ (ftwo *ᶠ (a *ᶠ b)) = (a -ᶠ b) *ᶠ (a -ᶠ b) := by
    rw [left_distrib_sub_helper]
  rw [h]
  exact sq_nonneg' (a -ᶠ b)
where
  left_distrib_sub_helper (x y : F) :
      ((x *ᶠ x) +ᶠ (y *ᶠ y)) -ᶠ (ftwo *ᶠ (x *ᶠ y)) = (x -ᶠ y) *ᶠ (x -ᶠ y) := by
    rw [OrderedField.left_distrib (x -ᶠ y) x (fneg y), right_distrib' x (fneg y) x,
        right_distrib' x (fneg y) (fneg y),
        mul_neg', neg_mul', neg_mul_neg', two_mul_eq_add_self, neg_add_distrib,
        OrderedField.mul_comm y x]
    calc ((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ (fneg (x *ᶠ y) +ᶠ fneg (x *ᶠ y))
        = (x *ᶠ x) +ᶠ ((y *ᶠ y) +ᶠ (fneg (x *ᶠ y) +ᶠ fneg (x *ᶠ y))) := OrderedField.add_assoc _ _ _
      _ = (x *ᶠ x) +ᶠ ((fneg (x *ᶠ y) +ᶠ fneg (x *ᶠ y)) +ᶠ (y *ᶠ y)) := by rw [OrderedField.add_comm (y *ᶠ y)]
      _ = (x *ᶠ x) +ᶠ (fneg (x *ᶠ y) +ᶠ (fneg (x *ᶠ y) +ᶠ (y *ᶠ y))) := by rw [OrderedField.add_assoc]
      _ = ((x *ᶠ x) +ᶠ fneg (x *ᶠ y)) +ᶠ (fneg (x *ᶠ y) +ᶠ (y *ᶠ y)) := by rw [← OrderedField.add_assoc]

/-! ## Part 2: Abstract Inner Product Space & Cone-Sum Maximal Angle Theorem -/

/-- A real inner product space over an ordered field `F`. -/
structure InnerProdSpace (F : Type) [OrderedField F] where
  V : Type
  vzero : V
  vadd : V → V → V
  vsmul : F → V → V
  ip : V → V → F
  ip_symm : ∀ u v, ip u v = ip v u
  ip_add_left : ∀ u v w, ip (vadd u v) w = fadd (ip u w) (ip v w)
  ip_smul_left : ∀ c u v, ip (vsmul c u) v = fmul c (ip u v)
  ip_self_nonneg : ∀ u, fle fzero (ip u u)

section ConeSumTheorem

variable (S : InnerProdSpace F)

def IsConvexCone (C : S.V → Prop) : Prop :=
  (∀ u v, C u → C v → C (S.vadd u v)) ∧
  (∀ c u, fle fzero c → C u → C (S.vsmul c u))

def IsAcute (C : S.V → Prop) : Prop :=
  ∀ u v, C u → C v → fle fzero (S.ip u v)

def InConeSum (P N : S.V → Prop) (a : S.V) : Prop :=
  ∃ p n, P p ∧ N n ∧ a = S.vadd p n

theorem ip_add_right (u v w : S.V) : S.ip u (S.vadd v w) = fadd (S.ip u v) (S.ip u w) := by
  rw [S.ip_symm, S.ip_add_left, S.ip_symm v u, S.ip_symm w u]

theorem ip_smul_right (c : F) (u v : S.V) : S.ip u (S.vsmul c v) = fmul c (S.ip u v) := by
  rw [S.ip_symm, S.ip_smul_left, S.ip_symm v u]

theorem norm_sq_add (u v : S.V) :
    S.ip (S.vadd u v) (S.vadd u v) = (S.ip u u +ᶠ S.ip v v) +ᶠ (ftwo *ᶠ S.ip u v) := by
  rw [S.ip_add_left, ip_add_right, ip_add_right, S.ip_symm v u, two_mul_eq_add_self]
  calc (S.ip u u +ᶠ S.ip u v) +ᶠ (S.ip u v +ᶠ S.ip v v)
      = S.ip u u +ᶠ (S.ip u v +ᶠ (S.ip u v +ᶠ S.ip v v)) := OrderedField.add_assoc _ _ _
    _ = S.ip u u +ᶠ ((S.ip u v +ᶠ S.ip u v) +ᶠ S.ip v v) := by rw [OrderedField.add_assoc (S.ip u v)]
    _ = S.ip u u +ᶠ (S.ip v v +ᶠ (S.ip u v +ᶠ S.ip u v)) := by rw [OrderedField.add_comm (S.ip u v +ᶠ S.ip u v)]
    _ = (S.ip u u +ᶠ S.ip v v) +ᶠ (S.ip u v +ᶠ S.ip u v) := by rw [← OrderedField.add_assoc]

/-- **Theorem 1 (Bilinear Form):**
For any two acute convex cones `P, N` in an inner product space and any `γ ∈ [0, 1]`,
if `2⟨p, n⟩ + γ(‖p‖² + ‖n‖²) ≥ 0` for all `p ∈ P, n ∈ N`, then the exact same inequality
holds for all `a, b ∈ P + N`. -/
theorem cone_sum_maximal_angle_bilinear
    {P N : S.V → Prop} {γ : F}
    (hP_cone : IsConvexCone S P) (hN_cone : IsConvexCone S N)
    (hP_acute : IsAcute S P) (hN_acute : IsAcute S N)
    (hγ0 : fle fzero γ) (hγ1 : fle γ fone)
    (hcross : ∀ p n, P p → N n → fle fzero (fadd (fmul ftwo (S.ip p n)) (fmul γ (fadd (S.ip p p) (S.ip n n))))) :
    ∀ a b, InConeSum S P N a → InConeSum S P N b →
      fle fzero (fadd (fmul ftwo (S.ip a b)) (fmul γ (fadd (S.ip a a) (S.ip b b)))) := by
  intro a b ⟨p1, n1, hp1, hn1, ha⟩ ⟨p2, n2, hp2, hn2, hb⟩
  subst ha; subst hb
  -- Define x, q, r, s as in the 6-line proof
  let x := (S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ (S.ip n1 n1 +ᶠ S.ip n2 n2)
  let q := (ftwo *ᶠ S.ip p1 p2) +ᶠ (ftwo *ᶠ S.ip n1 n2)
  let r := (ftwo *ᶠ S.ip p1 n1) +ᶠ (ftwo *ᶠ S.ip p2 n2)
  let s := (ftwo *ᶠ S.ip p1 n2) +ᶠ (ftwo *ᶠ S.ip p2 n1)
  have hq : fzero ≤ᶠ q := by
    apply add_nonneg'
    · exact OrderedField.mul_nonneg (le_of_lt' zero_lt_two') (hP_acute p1 p2 hp1 hp2)
    · exact OrderedField.mul_nonneg (le_of_lt' zero_lt_two') (hN_acute n1 n2 hn1 hn2)
  -- Express target in terms of x, q, r, s
  have htarget :
      (ftwo *ᶠ S.ip (S.vadd p1 n1) (S.vadd p2 n2)) +ᶠ
        (γ *ᶠ (S.ip (S.vadd p1 n1) (S.vadd p1 n1) +ᶠ S.ip (S.vadd p2 n2) (S.vadd p2 n2)))
      = (q +ᶠ s) +ᶠ (γ *ᶠ (x +ᶠ r)) := by
    have h1 : ftwo *ᶠ S.ip (S.vadd p1 n1) (S.vadd p2 n2) = q +ᶠ s := by
      rw [S.ip_add_left, ip_add_right, ip_add_right, S.ip_symm n1 p2]
      rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
      -- Rearrange 4 terms: (p1p2 + p1n2) + (p2n1 + n1n2) = (p1p2 + n1n2) + (p1n2 + p2n1)
      have swap4 : ∀ u1 u2 u3 u4 : F, (u1 +ᶠ u2) +ᶠ (u3 +ᶠ u4) = (u1 +ᶠ u4) +ᶠ (u2 +ᶠ u3) := by
        intro u1 u2 u3 u4
        calc (u1 +ᶠ u2) +ᶠ (u3 +ᶠ u4)
            = u1 +ᶠ (u2 +ᶠ (u3 +ᶠ u4)) := OrderedField.add_assoc _ _ _
          _ = u1 +ᶠ ((u2 +ᶠ u3) +ᶠ u4) := by rw [OrderedField.add_assoc u2 u3 u4]
          _ = u1 +ᶠ (u4 +ᶠ (u2 +ᶠ u3)) := by rw [OrderedField.add_comm (u2 +ᶠ u3) u4]
          _ = (u1 +ᶠ u4) +ᶠ (u2 +ᶠ u3) := by rw [← OrderedField.add_assoc]
      exact swap4 _ _ _ _
    have h2 : S.ip (S.vadd p1 n1) (S.vadd p1 n1) +ᶠ S.ip (S.vadd p2 n2) (S.vadd p2 n2) = x +ᶠ r := by
      rw [norm_sq_add, norm_sq_add]
      have swap4' : ∀ u1 u2 u3 u4 v1 v2 : F,
          ((u1 +ᶠ u3) +ᶠ v1) +ᶠ ((u2 +ᶠ u4) +ᶠ v2) = ((u1 +ᶠ u2) +ᶠ (u3 +ᶠ u4)) +ᶠ (v1 +ᶠ v2) := by
        intro u1 u2 u3 u4 v1 v2
        have hmid : (u1 +ᶠ u3) +ᶠ (u2 +ᶠ u4) = (u1 +ᶠ u2) +ᶠ (u3 +ᶠ u4) := by
          calc (u1 +ᶠ u3) +ᶠ (u2 +ᶠ u4)
              = u1 +ᶠ (u3 +ᶠ (u2 +ᶠ u4)) := OrderedField.add_assoc _ _ _
            _ = u1 +ᶠ ((u3 +ᶠ u2) +ᶠ u4) := by rw [OrderedField.add_assoc u3 u2 u4]
            _ = u1 +ᶠ ((u2 +ᶠ u3) +ᶠ u4) := by rw [OrderedField.add_comm u3 u2]
            _ = u1 +ᶠ (u2 +ᶠ (u3 +ᶠ u4)) := by rw [OrderedField.add_assoc u2 u3 u4]
            _ = (u1 +ᶠ u2) +ᶠ (u3 +ᶠ u4) := by rw [← OrderedField.add_assoc]
        calc ((u1 +ᶠ u3) +ᶠ v1) +ᶠ ((u2 +ᶠ u4) +ᶠ v2)
            = (u1 +ᶠ u3) +ᶠ (v1 +ᶠ ((u2 +ᶠ u4) +ᶠ v2)) := OrderedField.add_assoc _ _ _
          _ = (u1 +ᶠ u3) +ᶠ ((v1 +ᶠ (u2 +ᶠ u4)) +ᶠ v2) := by rw [OrderedField.add_assoc v1]
          _ = (u1 +ᶠ u3) +ᶠ (((u2 +ᶠ u4) +ᶠ v1) +ᶠ v2) := by rw [OrderedField.add_comm v1 (u2 +ᶠ u4)]
          _ = (u1 +ᶠ u3) +ᶠ ((u2 +ᶠ u4) +ᶠ (v1 +ᶠ v2)) := by rw [OrderedField.add_assoc (u2 +ᶠ u4)]
          _ = ((u1 +ᶠ u3) +ᶠ (u2 +ᶠ u4)) +ᶠ (v1 +ᶠ v2) := by rw [← OrderedField.add_assoc]
          _ = ((u1 +ᶠ u2) +ᶠ (u3 +ᶠ u4)) +ᶠ (v1 +ᶠ v2) := by rw [hmid]
      exact swap4' _ _ _ _ _ _
    rw [h1, h2]
  rw [htarget]
  -- Case split on r ≥ 0 vs r ≤ 0
  cases OrderedField.le_total fzero r with
  | inl hr =>
    -- Case 1: r ≥ 0. Use hcross on (p1, n2) and (p2, n1).
    have h12 := hcross p1 n2 hp1 hn2
    have h21 := hcross p2 n1 hp2 hn1
    have hsum := add_nonneg' h12 h21
    have hsx : s +ᶠ (γ *ᶠ x) =
        ((ftwo *ᶠ S.ip p1 n2) +ᶠ (γ *ᶠ (S.ip p1 p1 +ᶠ S.ip n2 n2))) +ᶠ
        ((ftwo *ᶠ S.ip p2 n1) +ᶠ (γ *ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1))) := by
      have hx_rearr : x = (S.ip p1 p1 +ᶠ S.ip n2 n2) +ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1) := by
        calc (S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ (S.ip n1 n1 +ᶠ S.ip n2 n2)
            = S.ip p1 p1 +ᶠ (S.ip p2 p2 +ᶠ (S.ip n1 n1 +ᶠ S.ip n2 n2)) := OrderedField.add_assoc _ _ _
          _ = S.ip p1 p1 +ᶠ ((S.ip p2 p2 +ᶠ S.ip n1 n1) +ᶠ S.ip n2 n2) := by rw [OrderedField.add_assoc (S.ip p2 p2)]
          _ = S.ip p1 p1 +ᶠ (S.ip n2 n2 +ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1)) := by rw [OrderedField.add_comm (S.ip p2 p2 +ᶠ S.ip n1 n1)]
          _ = (S.ip p1 p1 +ᶠ S.ip n2 n2) +ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1) := by rw [← OrderedField.add_assoc]
      rw [hx_rearr, OrderedField.left_distrib]
      calc ((ftwo *ᶠ S.ip p1 n2) +ᶠ (ftwo *ᶠ S.ip p2 n1)) +ᶠ
              ((γ *ᶠ (S.ip p1 p1 +ᶠ S.ip n2 n2)) +ᶠ (γ *ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1)))
          = (ftwo *ᶠ S.ip p1 n2) +ᶠ ((ftwo *ᶠ S.ip p2 n1) +ᶠ
              ((γ *ᶠ (S.ip p1 p1 +ᶠ S.ip n2 n2)) +ᶠ (γ *ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1)))) := OrderedField.add_assoc _ _ _
        _ = (ftwo *ᶠ S.ip p1 n2) +ᶠ (((ftwo *ᶠ S.ip p2 n1) +ᶠ
              (γ *ᶠ (S.ip p1 p1 +ᶠ S.ip n2 n2))) +ᶠ (γ *ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1))) := by rw [OrderedField.add_assoc (ftwo *ᶠ S.ip p2 n1)]
        _ = (ftwo *ᶠ S.ip p1 n2) +ᶠ (((γ *ᶠ (S.ip p1 p1 +ᶠ S.ip n2 n2)) +ᶠ
              (ftwo *ᶠ S.ip p2 n1)) +ᶠ (γ *ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1))) := by rw [OrderedField.add_comm (ftwo *ᶠ S.ip p2 n1)]
        _ = (ftwo *ᶠ S.ip p1 n2) +ᶠ ((γ *ᶠ (S.ip p1 p1 +ᶠ S.ip n2 n2)) +ᶠ
              ((ftwo *ᶠ S.ip p2 n1) +ᶠ (γ *ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1)))) := by rw [OrderedField.add_assoc (γ *ᶠ _)]
        _ = ((ftwo *ᶠ S.ip p1 n2) +ᶠ (γ *ᶠ (S.ip p1 p1 +ᶠ S.ip n2 n2))) +ᶠ
              ((ftwo *ᶠ S.ip p2 n1) +ᶠ (γ *ᶠ (S.ip p2 p2 +ᶠ S.ip n1 n1))) := by rw [← OrderedField.add_assoc]
    have hsx_nn : fzero ≤ᶠ s +ᶠ (γ *ᶠ x) := by rw [hsx]; exact hsum
    have hgr_nn : fzero ≤ᶠ γ *ᶠ r := OrderedField.mul_nonneg hγ0 hr
    have htot := add_nonneg' (add_nonneg' hq hsx_nn) hgr_nn
    have hrearr : (q +ᶠ s) +ᶠ (γ *ᶠ (x +ᶠ r)) = (q +ᶠ (s +ᶠ (γ *ᶠ x))) +ᶠ (γ *ᶠ r) := by
      rw [OrderedField.left_distrib]
      calc (q +ᶠ s) +ᶠ ((γ *ᶠ x) +ᶠ (γ *ᶠ r))
          = ((q +ᶠ s) +ᶠ (γ *ᶠ x)) +ᶠ (γ *ᶠ r) := by rw [← OrderedField.add_assoc]
        _ = (q +ᶠ (s +ᶠ (γ *ᶠ x))) +ᶠ (γ *ᶠ r) := by rw [OrderedField.add_assoc q s]
    rw [hrearr]
    exact htot
  | inr hr =>
    -- Case 2: r ≤ 0. Apply hcross to P = p1 + p2 ∈ P and N = n1 + n2 ∈ N!
    have hPsum : P (S.vadd p1 p2) := hP_cone.1 p1 p2 hp1 hp2
    have hNsum : N (S.vadd n1 n2) := hN_cone.1 n1 n2 hn1 hn2
    have hPN := hcross (S.vadd p1 p2) (S.vadd n1 n2) hPsum hNsum
    -- Simplify hPN into (r + s) + γ * (x + q) ≥ 0
    have hPN_eq :
        (ftwo *ᶠ S.ip (S.vadd p1 p2) (S.vadd n1 n2)) +ᶠ
          (γ *ᶠ (S.ip (S.vadd p1 p2) (S.vadd p1 p2) +ᶠ S.ip (S.vadd n1 n2) (S.vadd n1 n2)))
        = (r +ᶠ s) +ᶠ (γ *ᶠ (x +ᶠ q)) := by
      have h1 : ftwo *ᶠ S.ip (S.vadd p1 p2) (S.vadd n1 n2) = r +ᶠ s := by
        rw [S.ip_add_left, ip_add_right, ip_add_right]
        rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
        calc ((ftwo *ᶠ S.ip p1 n1) +ᶠ (ftwo *ᶠ S.ip p1 n2)) +ᶠ ((ftwo *ᶠ S.ip p2 n1) +ᶠ (ftwo *ᶠ S.ip p2 n2))
            = (ftwo *ᶠ S.ip p1 n1) +ᶠ ((ftwo *ᶠ S.ip p1 n2) +ᶠ ((ftwo *ᶠ S.ip p2 n1) +ᶠ (ftwo *ᶠ S.ip p2 n2))) := OrderedField.add_assoc _ _ _
          _ = (ftwo *ᶠ S.ip p1 n1) +ᶠ (((ftwo *ᶠ S.ip p1 n2) +ᶠ (ftwo *ᶠ S.ip p2 n1)) +ᶠ (ftwo *ᶠ S.ip p2 n2)) := by rw [OrderedField.add_assoc (ftwo *ᶠ S.ip p1 n2)]
          _ = (ftwo *ᶠ S.ip p1 n1) +ᶠ ((ftwo *ᶠ S.ip p2 n2) +ᶠ ((ftwo *ᶠ S.ip p1 n2) +ᶠ (ftwo *ᶠ S.ip p2 n1))) := by rw [OrderedField.add_comm ((ftwo *ᶠ S.ip p1 n2) +ᶠ _)]
          _ = ((ftwo *ᶠ S.ip p1 n1) +ᶠ (ftwo *ᶠ S.ip p2 n2)) +ᶠ ((ftwo *ᶠ S.ip p1 n2) +ᶠ (ftwo *ᶠ S.ip p2 n1)) := by rw [← OrderedField.add_assoc]
      have h2 : S.ip (S.vadd p1 p2) (S.vadd p1 p2) +ᶠ S.ip (S.vadd n1 n2) (S.vadd n1 n2) = x +ᶠ q := by
        rw [norm_sq_add, norm_sq_add]
        calc ((S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ (ftwo *ᶠ S.ip p1 p2)) +ᶠ
                ((S.ip n1 n1 +ᶠ S.ip n2 n2) +ᶠ (ftwo *ᶠ S.ip n1 n2))
            = (S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ ((ftwo *ᶠ S.ip p1 p2) +ᶠ
                ((S.ip n1 n1 +ᶠ S.ip n2 n2) +ᶠ (ftwo *ᶠ S.ip n1 n2))) := OrderedField.add_assoc _ _ _
          _ = (S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ (((ftwo *ᶠ S.ip p1 p2) +ᶠ
                (S.ip n1 n1 +ᶠ S.ip n2 n2)) +ᶠ (ftwo *ᶠ S.ip n1 n2)) := by rw [OrderedField.add_assoc (ftwo *ᶠ S.ip p1 p2)]
          _ = (S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ (((S.ip n1 n1 +ᶠ S.ip n2 n2) +ᶠ
                (ftwo *ᶠ S.ip p1 p2)) +ᶠ (ftwo *ᶠ S.ip n1 n2)) := by rw [OrderedField.add_comm (ftwo *ᶠ S.ip p1 p2)]
          _ = (S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ ((S.ip n1 n1 +ᶠ S.ip n2 n2) +ᶠ
                ((ftwo *ᶠ S.ip p1 p2) +ᶠ (ftwo *ᶠ S.ip n1 n2))) := by rw [OrderedField.add_assoc (S.ip n1 n1 +ᶠ S.ip n2 n2)]
          _ = ((S.ip p1 p1 +ᶠ S.ip p2 p2) +ᶠ (S.ip n1 n1 +ᶠ S.ip n2 n2)) +ᶠ
                ((ftwo *ᶠ S.ip p1 p2) +ᶠ (ftwo *ᶠ S.ip n1 n2)) := by rw [← OrderedField.add_assoc]
      rw [h1, h2]
    rw [hPN_eq] at hPN
    -- Key identity: (q + s) + γ(x + r) = ((r + s) + γ(x + q)) + (1 - γ)(q - r)
    have h1mγ : fzero ≤ᶠ fone -ᶠ γ := sub_nonneg_of_le hγ1
    have hqmr : fzero ≤ᶠ q -ᶠ r := add_nonneg' hq (neg_nonneg_of_nonpos hr)
    have hrem : fzero ≤ᶠ (fone -ᶠ γ) *ᶠ (q -ᶠ r) := OrderedField.mul_nonneg h1mγ hqmr
    have hid : (q +ᶠ s) +ᶠ (γ *ᶠ (x +ᶠ r)) = ((r +ᶠ s) +ᶠ (γ *ᶠ (x +ᶠ q))) +ᶠ ((fone -ᶠ γ) *ᶠ (q -ᶠ r)) := by
      -- Expand right side and cancel r, -r, γq, -γq
      have hdist : (fone -ᶠ γ) *ᶠ (q -ᶠ r) = (q +ᶠ fneg r) +ᶠ (fneg (γ *ᶠ q) +ᶠ (γ *ᶠ r)) := by
        rw [right_distrib' fone (fneg γ) (q -ᶠ r), OrderedField.one_mul, neg_mul',
            OrderedField.left_distrib γ q (fneg r),
            mul_neg', neg_add_distrib (γ *ᶠ q) (fneg (γ *ᶠ r)), neg_neg']
      rw [hdist, OrderedField.left_distrib γ x r, OrderedField.left_distrib γ x q]
      have hcancel : ∀ a b c d e f : F,
          ((a +ᶠ b) +ᶠ (c +ᶠ d)) +ᶠ ((e +ᶠ fneg a) +ᶠ (fneg d +ᶠ f)) = (e +ᶠ b) +ᶠ (c +ᶠ f) := by
        intro a b c d e f
        calc ((a +ᶠ b) +ᶠ (c +ᶠ d)) +ᶠ ((e +ᶠ fneg a) +ᶠ (fneg d +ᶠ f))
            = ((a +ᶠ b) +ᶠ (c +ᶠ d)) +ᶠ ((fneg a +ᶠ e) +ᶠ (fneg d +ᶠ f)) := by rw [OrderedField.add_comm e (fneg a)]
          _ = ((a +ᶠ fneg a) +ᶠ (b +ᶠ e)) +ᶠ ((c +ᶠ f) +ᶠ (d +ᶠ fneg d)) := by
                have h4 : ∀ w1 w2 w3 w4 w5 w6 w7 w8 : F,
                    ((w1 +ᶠ w2) +ᶠ (w3 +ᶠ w4)) +ᶠ ((w5 +ᶠ w6) +ᶠ (w7 +ᶠ w8)) =
                    ((w1 +ᶠ w5) +ᶠ (w2 +ᶠ w6)) +ᶠ ((w3 +ᶠ w8) +ᶠ (w4 +ᶠ w7)) := by
                  intro w1 w2 w3 w4 w5 w6 w7 w8
                  have p2 : ∀ u1 u2 v1 v2 : F, (u1 +ᶠ u2) +ᶠ (v1 +ᶠ v2) = (u1 +ᶠ v1) +ᶠ (u2 +ᶠ v2) := by
                    intro u1 u2 v1 v2
                    calc (u1 +ᶠ u2) +ᶠ (v1 +ᶠ v2)
                        = u1 +ᶠ (u2 +ᶠ (v1 +ᶠ v2)) := OrderedField.add_assoc _ _ _
                      _ = u1 +ᶠ ((u2 +ᶠ v1) +ᶠ v2) := by rw [OrderedField.add_assoc u2]
                      _ = u1 +ᶠ ((v1 +ᶠ u2) +ᶠ v2) := by rw [OrderedField.add_comm u2 v1]
                      _ = u1 +ᶠ (v1 +ᶠ (u2 +ᶠ v2)) := by rw [OrderedField.add_assoc v1]
                      _ = (u1 +ᶠ v1) +ᶠ (u2 +ᶠ v2) := by rw [← OrderedField.add_assoc]
                  rw [p2 (w1 +ᶠ w2) (w3 +ᶠ w4) (w5 +ᶠ w6) (w7 +ᶠ w8),
                      p2 w1 w2 w5 w6, OrderedField.add_comm w7 w8, p2 w3 w4 w8 w7]
                exact h4 a b c d (fneg a) e (fneg d) f
          _ = (fzero +ᶠ (b +ᶠ e)) +ᶠ ((c +ᶠ f) +ᶠ fzero) := by rw [OrderedField.add_neg, OrderedField.add_neg]
          _ = (b +ᶠ e) +ᶠ (c +ᶠ f) := by rw [OrderedField.zero_add, add_zero']
          _ = (e +ᶠ b) +ᶠ (c +ᶠ f) := by rw [OrderedField.add_comm b e]
      exact (hcancel r s (γ *ᶠ x) (γ *ᶠ q) q (γ *ᶠ r)).symm
    rw [hid]
    exact add_nonneg' hPN hrem

/-- Equivalence of bilinear form `2⟨u, v⟩ + γ(‖u‖² + ‖v‖²) ≥ 0` on cones with
squared Cauchy-Schwarz form `⟨u, v⟩ < 0 → ⟨u, v⟩² ≤ γ² ‖u‖² ‖v‖²`. -/
theorem bilinear_of_sq_bound
    {P N : S.V → Prop} {γ : F}
    (hγ0 : fle fzero γ)
    (hsq : ∀ u v, P u → N v → flt (S.ip u v) fzero →
      fle (fmul (S.ip u v) (S.ip u v)) (fmul (fmul γ γ) (fmul (S.ip u u) (S.ip v v)))) :
    ∀ u v, P u → N v → fle fzero (fadd (fmul ftwo (S.ip u v)) (fmul γ (fadd (S.ip u u) (S.ip v v)))) := by
  intro u v hu hv
  have hnu := S.ip_self_nonneg u
  have hnv := S.ip_self_nonneg v
  cases OrderedField.le_total fzero (S.ip u v) with
  | inl hge =>
    apply add_nonneg'
    · exact OrderedField.mul_nonneg (le_of_lt' zero_lt_two') hge
    · exact OrderedField.mul_nonneg hγ0 (add_nonneg' hnu hnv)
  | inr hle =>
      by_cases heq : S.ip u v = fzero
      · rw [heq, mul_zero', OrderedField.zero_add]
        exact OrderedField.mul_nonneg hγ0 (add_nonneg' hnu hnv)
      · have hlt : S.ip u v <ᶠ fzero := by
          rw [OrderedField.lt_iff_le_not_le]
          exact ⟨hle, fun hge => heq (OrderedField.le_antisymm hle hge)⟩
        have hb := hsq u v hu hv hlt
        -- We have (-ip u v)^2 ≤ γ^2 * nu * nv, and 4 * nu * nv ≤ (nu + nv)^2.
        -- So (2 * (-ip u v))^2 ≤ (γ * (nu + nv))^2, and both sides are ≥ 0, hence 2*(-ip) ≤ γ*(nu+nv)!
        have h4 : (ftwo *ᶠ S.ip u v) *ᶠ (ftwo *ᶠ S.ip u v) ≤ᶠ
            (γ *ᶠ (S.ip u u +ᶠ S.ip v v)) *ᶠ (γ *ᶠ (S.ip u u +ᶠ S.ip v v)) := by
          have hl : (ftwo *ᶠ S.ip u v) *ᶠ (ftwo *ᶠ S.ip u v) = (ftwo *ᶠ ftwo) *ᶠ (S.ip u v *ᶠ S.ip u v) := by
            rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (S.ip u v) ftwo (S.ip u v),
                OrderedField.mul_comm (S.ip u v) ftwo, OrderedField.mul_assoc ftwo (S.ip u v) (S.ip u v),
                ← OrderedField.mul_assoc]
          have hr : (γ *ᶠ (S.ip u u +ᶠ S.ip v v)) *ᶠ (γ *ᶠ (S.ip u u +ᶠ S.ip v v)) =
              (γ *ᶠ γ) *ᶠ ((S.ip u u +ᶠ S.ip v v) *ᶠ (S.ip u u +ᶠ S.ip v v)) := by
            rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (S.ip u u +ᶠ S.ip v v) γ,
                OrderedField.mul_comm (S.ip u u +ᶠ S.ip v v) γ, OrderedField.mul_assoc γ,
                ← OrderedField.mul_assoc]
          have hamgm : (ftwo *ᶠ ftwo) *ᶠ (S.ip u u *ᶠ S.ip v v) ≤ᶠ
              (S.ip u u +ᶠ S.ip v v) *ᶠ (S.ip u u +ᶠ S.ip v v) := by
            apply le_of_sub_nonneg
            have hdiff : ((S.ip u u +ᶠ S.ip v v) *ᶠ (S.ip u u +ᶠ S.ip v v)) -ᶠ
                ((ftwo *ᶠ ftwo) *ᶠ (S.ip u u *ᶠ S.ip v v)) =
                (S.ip u u -ᶠ S.ip v v) *ᶠ (S.ip u u -ᶠ S.ip v v) := by
              -- (a+b)^2 - 4ab = (a-b)^2
              let a := S.ip u u; let b := S.ip v v
              have h1 : (a +ᶠ b) *ᶠ (a +ᶠ b) = ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ (ftwo *ᶠ (a *ᶠ b)) := by
                rw [right_distrib', OrderedField.left_distrib, OrderedField.left_distrib,
                    OrderedField.mul_comm b a, two_mul_eq_add_self]
                calc ((a *ᶠ a) +ᶠ (a *ᶠ b)) +ᶠ ((a *ᶠ b) +ᶠ (b *ᶠ b))
                    = (a *ᶠ a) +ᶠ ((a *ᶠ b) +ᶠ ((a *ᶠ b) +ᶠ (b *ᶠ b))) := OrderedField.add_assoc _ _ _
                  _ = (a *ᶠ a) +ᶠ (((a *ᶠ b) +ᶠ (a *ᶠ b)) +ᶠ (b *ᶠ b)) := by rw [OrderedField.add_assoc (a *ᶠ b)]
                  _ = (a *ᶠ a) +ᶠ ((b *ᶠ b) +ᶠ ((a *ᶠ b) +ᶠ (a *ᶠ b))) := by rw [OrderedField.add_comm ((a *ᶠ b) +ᶠ (a *ᶠ b))]
                  _ = ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ ((a *ᶠ b) +ᶠ (a *ᶠ b)) := by rw [← OrderedField.add_assoc]
              have h2 : (a -ᶠ b) *ᶠ (a -ᶠ b) = ((a *ᶠ a) +ᶠ (b *ᶠ b)) -ᶠ (ftwo *ᶠ (a *ᶠ b)) := by
                rw [right_distrib', OrderedField.left_distrib, OrderedField.left_distrib,
                    mul_neg', neg_mul', neg_mul_neg', OrderedField.mul_comm b a,
                    two_mul_eq_add_self, neg_add_distrib]
                calc ((a *ᶠ a) +ᶠ fneg (a *ᶠ b)) +ᶠ (fneg (a *ᶠ b) +ᶠ (b *ᶠ b))
                    = (a *ᶠ a) +ᶠ (fneg (a *ᶠ b) +ᶠ (fneg (a *ᶠ b) +ᶠ (b *ᶠ b))) := OrderedField.add_assoc _ _ _
                  _ = (a *ᶠ a) +ᶠ ((fneg (a *ᶠ b) +ᶠ fneg (a *ᶠ b)) +ᶠ (b *ᶠ b)) := by rw [OrderedField.add_assoc (fneg (a *ᶠ b))]
                  _ = (a *ᶠ a) +ᶠ ((b *ᶠ b) +ᶠ (fneg (a *ᶠ b) +ᶠ fneg (a *ᶠ b))) := by rw [OrderedField.add_comm (fneg (a *ᶠ b) +ᶠ fneg (a *ᶠ b))]
                  _ = ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ (fneg (a *ᶠ b) +ᶠ fneg (a *ᶠ b)) := by rw [← OrderedField.add_assoc]
              have h4ab : (ftwo *ᶠ ftwo) *ᶠ (a *ᶠ b) = (ftwo *ᶠ (a *ᶠ b)) +ᶠ (ftwo *ᶠ (a *ᶠ b)) := by
                rw [two_mul_eq_add_self ftwo, right_distrib']
              rw [h1, h2, h4ab, neg_add_distrib]
              calc (((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ (ftwo *ᶠ (a *ᶠ b))) +ᶠ
                      (fneg (ftwo *ᶠ (a *ᶠ b)) +ᶠ fneg (ftwo *ᶠ (a *ᶠ b)))
                  = ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ ((ftwo *ᶠ (a *ᶠ b)) +ᶠ
                      (fneg (ftwo *ᶠ (a *ᶠ b)) +ᶠ fneg (ftwo *ᶠ (a *ᶠ b)))) := OrderedField.add_assoc _ _ _
                _ = ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ (((ftwo *ᶠ (a *ᶠ b)) +ᶠ
                      fneg (ftwo *ᶠ (a *ᶠ b))) +ᶠ fneg (ftwo *ᶠ (a *ᶠ b))) := by rw [OrderedField.add_assoc (ftwo *ᶠ (a *ᶠ b))]
                _ = ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ (fzero +ᶠ fneg (ftwo *ᶠ (a *ᶠ b))) := by rw [OrderedField.add_neg]
                _ = ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ fneg (ftwo *ᶠ (a *ᶠ b)) := by rw [OrderedField.zero_add]
            rw [hdiff]
            exact sq_nonneg' _
          rw [hl, hr]
          have h1 := mul_le_mul_of_nonneg_left' hb (OrderedField.mul_nonneg (le_of_lt' zero_lt_two') (le_of_lt' zero_lt_two'))
          have h2 := mul_le_mul_of_nonneg_left' hamgm (OrderedField.mul_nonneg hγ0 hγ0)
          have hmid : (ftwo *ᶠ ftwo) *ᶠ ((γ *ᶠ γ) *ᶠ (S.ip u u *ᶠ S.ip v v)) =
              (γ *ᶠ γ) *ᶠ ((ftwo *ᶠ ftwo) *ᶠ (S.ip u u *ᶠ S.ip v v)) := by
            rw [← OrderedField.mul_assoc, OrderedField.mul_comm (ftwo *ᶠ ftwo) (γ *ᶠ γ), OrderedField.mul_assoc]
          rw [hmid] at h1
          exact OrderedField.le_trans h1 h2
        -- Now deduce 0 ≤ 2*ip u v + γ*(nu + nv) from (2*ip u v)^2 ≤ (γ*(nu+nv))^2
        -- since γ*(nu+nv) - (-2*ip u v) = 2*ip u v + γ*(nu+nv) and γ*(nu+nv) + (-2*ip u v) > 0!
        let A := γ *ᶠ (S.ip u u +ᶠ S.ip v v)
        let B := fneg (ftwo *ᶠ S.ip u v)
        have hA_nn : fzero ≤ᶠ A := OrderedField.mul_nonneg hγ0 (add_nonneg' hnu hnv)
        have hB_pos : fzero <ᶠ B := by
          change fzero <ᶠ fneg (ftwo *ᶠ S.ip u v)
          rw [← mul_neg']
          have hnip : fzero <ᶠ fneg (S.ip u v) := by
            rw [OrderedField.lt_iff_le_not_le]
            refine ⟨neg_nonneg_of_nonpos hle, fun h => ?_⟩
            have h0 := OrderedField.le_antisymm h (neg_nonneg_of_nonpos hle)
            have h1 : S.ip u v = fzero := by rw [← neg_neg' (S.ip u v), h0, neg_zero']
            exact heq h1
          exact mul_pos' zero_lt_two' hnip
        have hAB_pos : fzero <ᶠ A +ᶠ B := by
          have hle1 : B ≤ᶠ A +ᶠ B := by
            have h := add_le_add_right' hA_nn B
            rw [OrderedField.zero_add] at h
            exact h
          exact lt_of_lt_of_le' hB_pos hle1
        have hdiff_nn : fzero ≤ᶠ (A +ᶠ B) *ᶠ (A -ᶠ B) := by
          have hprod : (A +ᶠ B) *ᶠ (A -ᶠ B) = (A *ᶠ A) -ᶠ (B *ᶠ B) := by
            rw [OrderedField.left_distrib (A +ᶠ B) A (fneg B), right_distrib' A B A,
                right_distrib' A B (fneg B),
                mul_neg' A B, mul_neg' B B, OrderedField.mul_comm B A]
            calc ((A *ᶠ A) +ᶠ (A *ᶠ B)) +ᶠ (fneg (A *ᶠ B) +ᶠ fneg (B *ᶠ B))
                = (A *ᶠ A) +ᶠ ((A *ᶠ B) +ᶠ (fneg (A *ᶠ B) +ᶠ fneg (B *ᶠ B))) := OrderedField.add_assoc _ _ _
              _ = (A *ᶠ A) +ᶠ (((A *ᶠ B) +ᶠ fneg (A *ᶠ B)) +ᶠ fneg (B *ᶠ B)) := by rw [OrderedField.add_assoc (A *ᶠ B)]
              _ = (A *ᶠ A) +ᶠ (fzero +ᶠ fneg (B *ᶠ B)) := by rw [OrderedField.add_neg]
              _ = (A *ᶠ A) +ᶠ fneg (B *ᶠ B) := by rw [OrderedField.zero_add]
          rw [hprod]
          have hBsq : B *ᶠ B = (ftwo *ᶠ S.ip u v) *ᶠ (ftwo *ᶠ S.ip u v) := neg_mul_neg' _ _
          rw [hBsq]
          exact sub_nonneg_of_le h4
        have hAmB := nonneg_of_mul_pos_nonneg hAB_pos hdiff_nn
        have hAmB_eq : A -ᶠ B = (ftwo *ᶠ S.ip u v) +ᶠ A := by
          change A +ᶠ fneg (fneg (ftwo *ᶠ S.ip u v)) = (ftwo *ᶠ S.ip u v) +ᶠ A
          rw [neg_neg', OrderedField.add_comm]
        rw [hAmB_eq] at hAmB
        exact hAmB

/-- Converse direction: from the bilinear bound on cones, deduce the squared
Cauchy-Schwarz bound `⟨u, v⟩ < 0 → ⟨u, v⟩² ≤ γ² ‖u‖² ‖v‖²`. -/
theorem sq_bound_of_bilinear
    {C1 C2 : S.V → Prop} {γ : F}
    (hC1_smul : ∀ c u, fle fzero c → C1 u → C1 (S.vsmul c u))
    (hγpos : flt fzero γ)
    (hbil : ∀ u v, C1 u → C2 v → fle fzero (fadd (fmul ftwo (S.ip u v)) (fmul γ (fadd (S.ip u u) (S.ip v v))))) :
    ∀ u v, C1 u → C2 v → flt (S.ip u v) fzero →
      fle (fmul (S.ip u v) (S.ip u v)) (fmul (fmul γ γ) (fmul (S.ip u u) (S.ip v v))) := by
  intro u v hu hv hlt
  have hnu := S.ip_self_nonneg u
  have hnv := S.ip_self_nonneg v
  -- If ‖u‖² = 0, then scaling u by any large t > 0 gives 2 t ⟨u,v⟩ + γ ‖v‖² ≥ 0, impossible!
  by_cases hnu0 : S.ip u u = fzero
  · exfalso
    -- Pick t = (γ * ‖v‖² + 1) / (-2 * ⟨u, v⟩) > 0
    have hnip : fzero <ᶠ fneg (S.ip u v) := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨neg_nonneg_of_nonpos (le_of_lt' hlt), fun h => ?_⟩
      have h0 := OrderedField.le_antisymm h (neg_nonneg_of_nonpos (le_of_lt' hlt))
      exact ne_of_lt' hlt (by rw [← neg_neg' (S.ip u v), h0, neg_zero'])
    have hdenom_pos : fzero <ᶠ ftwo *ᶠ fneg (S.ip u v) := mul_pos' zero_lt_two' hnip
    have hnum_pos : fzero <ᶠ (γ *ᶠ S.ip v v) +ᶠ fone :=
      lt_of_lt_of_le' zero_lt_one' (by
        have h := add_le_add_right' (OrderedField.mul_nonneg (le_of_lt' hγpos) hnv) fone
        rw [OrderedField.zero_add] at h; exact h)
    let t := ((γ *ᶠ S.ip v v) +ᶠ fone) *ᶠ finv (ftwo *ᶠ fneg (S.ip u v))
    have ht_pos : fzero <ᶠ t := mul_pos' hnum_pos (inv_pos' hdenom_pos)
    have htu := hbil (S.vsmul t u) v (hC1_smul t u (le_of_lt' ht_pos) hu) hv
    rw [S.ip_smul_left, S.ip_smul_left, ip_smul_right, hnu0, mul_zero', mul_zero', OrderedField.zero_add] at htu
    have hcalc : ftwo *ᶠ (t *ᶠ S.ip u v) = fneg ((γ *ᶠ S.ip v v) +ᶠ fone) := by
      have hd0 : ftwo *ᶠ fneg (S.ip u v) ≠ fzero := fun h => ne_of_lt' hdenom_pos h.symm
      calc ftwo *ᶠ (t *ᶠ S.ip u v)
          = fneg (ftwo *ᶠ (t *ᶠ fneg (S.ip u v))) := by rw [mul_neg', mul_neg', neg_neg']
        _ = fneg (((γ *ᶠ S.ip v v) +ᶠ fone) *ᶠ ((ftwo *ᶠ fneg (S.ip u v)) *ᶠ finv (ftwo *ᶠ fneg (S.ip u v)))) := by
            congr 1
            change ftwo *ᶠ ((((γ *ᶠ S.ip v v) +ᶠ fone) *ᶠ finv (ftwo *ᶠ fneg (S.ip u v))) *ᶠ fneg (S.ip u v)) = _
            rw [OrderedField.mul_comm ftwo, OrderedField.mul_assoc,
                OrderedField.mul_assoc ((γ *ᶠ S.ip v v) +ᶠ fone),
                OrderedField.mul_comm (finv _),
                OrderedField.mul_comm (fneg (S.ip u v)) ftwo]
        _ = fneg ((γ *ᶠ S.ip v v) +ᶠ fone) := by
            rw [OrderedField.mul_inv_cancel _ hd0, mul_one']
    rw [hcalc, neg_add_distrib] at htu
    have hsimp : (fneg (γ *ᶠ S.ip v v) +ᶠ fneg fone) +ᶠ (γ *ᶠ S.ip v v) = fneg fone := by
      rw [OrderedField.add_comm (fneg (γ *ᶠ S.ip v v)) (fneg fone), OrderedField.add_assoc,
          neg_add', add_zero']
    rw [hsimp] at htu
    have h1 := add_le_add_right' htu fone
    rw [OrderedField.zero_add, neg_add'] at h1
    exact not_le_of_lt' zero_lt_one' h1
  · -- ‖u‖² > 0: plug in t = (-ip u v) / (γ * ‖u‖²) > 0!
    have hnu_pos : fzero <ᶠ S.ip u u := by
      rw [OrderedField.lt_iff_le_not_le]
      exact ⟨hnu, fun h => hnu0 (OrderedField.le_antisymm h hnu)⟩
    have hnip : fzero <ᶠ fneg (S.ip u v) := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨neg_nonneg_of_nonpos (le_of_lt' hlt), fun h => ?_⟩
      have h0 := OrderedField.le_antisymm h (neg_nonneg_of_nonpos (le_of_lt' hlt))
      exact ne_of_lt' hlt (by rw [← neg_neg' (S.ip u v), h0, neg_zero'])
    have hden_pos : fzero <ᶠ γ *ᶠ S.ip u u := mul_pos' hγpos hnu_pos
    have hden0 : γ *ᶠ S.ip u u ≠ fzero := fun h => ne_of_lt' hden_pos h.symm
    let t := fneg (S.ip u v) *ᶠ finv (γ *ᶠ S.ip u u)
    have ht_pos : fzero <ᶠ t := mul_pos' hnip (inv_pos' hden_pos)
    have htu := hbil (S.vsmul t u) v (hC1_smul t u (le_of_lt' ht_pos) hu) hv
    rw [S.ip_smul_left, S.ip_smul_left, ip_smul_right] at htu
    -- Multiply htu by (γ * ‖u‖²) > 0!
    have hmul := OrderedField.mul_nonneg (le_of_lt' hden_pos) htu
    have hcalc : (γ *ᶠ S.ip u u) *ᶠ ((ftwo *ᶠ (t *ᶠ S.ip u v)) +ᶠ (γ *ᶠ ((t *ᶠ (t *ᶠ S.ip u u)) +ᶠ S.ip v v)))
        = ((γ *ᶠ γ) *ᶠ (S.ip u u *ᶠ S.ip v v)) -ᶠ (S.ip u v *ᶠ S.ip u v) := by
      have ht_mul : (γ *ᶠ S.ip u u) *ᶠ t = fneg (S.ip u v) := by
        change (γ *ᶠ S.ip u u) *ᶠ (fneg (S.ip u v) *ᶠ finv (γ *ᶠ S.ip u u)) = fneg (S.ip u v)
        rw [OrderedField.mul_comm (fneg (S.ip u v)), ← OrderedField.mul_assoc,
            OrderedField.mul_inv_cancel _ hden0, OrderedField.one_mul]
      have hterm1 : (γ *ᶠ S.ip u u) *ᶠ (ftwo *ᶠ (t *ᶠ S.ip u v)) = fneg (ftwo *ᶠ (S.ip u v *ᶠ S.ip u v)) := by
        rw [OrderedField.mul_comm ftwo (t *ᶠ S.ip u v), ← OrderedField.mul_assoc,
            ← OrderedField.mul_assoc, ht_mul, neg_mul', neg_mul', OrderedField.mul_comm _ ftwo]
      have hterm2a : (γ *ᶠ S.ip u u) *ᶠ (γ *ᶠ (t *ᶠ (t *ᶠ S.ip u u))) = S.ip u v *ᶠ S.ip u v := by
        have hstep : (γ *ᶠ S.ip u u) *ᶠ (γ *ᶠ (t *ᶠ (t *ᶠ S.ip u u))) =
            ((γ *ᶠ S.ip u u) *ᶠ t) *ᶠ ((γ *ᶠ S.ip u u) *ᶠ t) := by
          -- Both sides equal γ * γ * nu * nu * t * t
          have assoc4 : ∀ a b c d : F, a *ᶠ (b *ᶠ (c *ᶠ d)) = (a *ᶠ c) *ᶠ (b *ᶠ d) := by
            intro a b c d
            rw [← OrderedField.mul_assoc b c d, OrderedField.mul_comm b c,
                OrderedField.mul_assoc c b d, ← OrderedField.mul_assoc a c (b *ᶠ d)]
          rw [assoc4 (γ *ᶠ S.ip u u) γ t (t *ᶠ S.ip u u)]
          congr 1
          rw [OrderedField.mul_comm t (S.ip u u), ← OrderedField.mul_assoc]
        rw [hstep, ht_mul, neg_mul_neg']
      have hterm2b : (γ *ᶠ S.ip u u) *ᶠ (γ *ᶠ S.ip v v) = (γ *ᶠ γ) *ᶠ (S.ip u u *ᶠ S.ip v v) := by
        rw [← OrderedField.mul_assoc, OrderedField.mul_assoc γ (S.ip u u) γ,
            OrderedField.mul_comm (S.ip u u) γ, ← OrderedField.mul_assoc γ γ (S.ip u u),
            OrderedField.mul_assoc (γ *ᶠ γ)]
      rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
          hterm1, hterm2a, hterm2b, two_mul_eq_add_self, neg_add_distrib]
      let p := S.ip u v *ᶠ S.ip u v
      let q := (γ *ᶠ γ) *ᶠ (S.ip u u *ᶠ S.ip v v)
      calc (fneg p +ᶠ fneg p) +ᶠ (p +ᶠ q)
          = fneg p +ᶠ (fneg p +ᶠ (p +ᶠ q)) := OrderedField.add_assoc _ _ _
        _ = fneg p +ᶠ ((fneg p +ᶠ p) +ᶠ q) := by rw [OrderedField.add_assoc (fneg p)]
        _ = fneg p +ᶠ (fzero +ᶠ q) := by rw [neg_add']
        _ = fneg p +ᶠ q := by rw [OrderedField.zero_add]
        _ = q +ᶠ fneg p := OrderedField.add_comm _ _
    rw [hcalc] at hmul
    exact le_of_sub_nonneg hmul

/-- **Main Abstract Theorem (Squared Form):**
For any two acute convex cones `P, N` in a real inner product space and any `γ ∈ (0, 1]`,
the maximal angle of `P + N` is bounded by `arccos(-γ)` if and only if the maximal
cross-angle between `P` and `N` is bounded by `arccos(-γ)`. -/
theorem cone_sum_maximal_angle_sq
    {P N : S.V → Prop} {γ : F}
    (hP_cone : IsConvexCone S P) (hN_cone : IsConvexCone S N)
    (hP_acute : IsAcute S P) (hN_acute : IsAcute S N)
    (hP0 : P S.vzero) (hN0 : N S.vzero)
    (hadd0_l : ∀ v, S.vadd S.vzero v = v) (hadd0_r : ∀ v, S.vadd v S.vzero = v)
    (hsmul_add : ∀ c u v, S.vsmul c (S.vadd u v) = S.vadd (S.vsmul c u) (S.vsmul c v))
    (hγpos : flt fzero γ) (hγ1 : fle γ fone) :
    (∀ p n, P p → N n → flt (S.ip p n) fzero →
      fle (fmul (S.ip p n) (S.ip p n)) (fmul (fmul γ γ) (fmul (S.ip p p) (S.ip n n)))) ↔
    (∀ a b, InConeSum S P N a → InConeSum S P N b → flt (S.ip a b) fzero →
      fle (fmul (S.ip a b) (S.ip a b)) (fmul (fmul γ γ) (fmul (S.ip a a) (S.ip b b)))) := by
  constructor
  · intro hcross
    have hbil_cross := bilinear_of_sq_bound S (le_of_lt' hγpos) hcross
    have hbil_sum := cone_sum_maximal_angle_bilinear S hP_cone hN_cone hP_acute hN_acute
      (le_of_lt' hγpos) hγ1 hbil_cross
    have hsum_smul : ∀ c a, fle fzero c → InConeSum S P N a → InConeSum S P N (S.vsmul c a) := by
      intro c a hc ⟨p, n, hp, hn, ha⟩
      refine ⟨S.vsmul c p, S.vsmul c n, hP_cone.2 c p hc hp, hN_cone.2 c n hc hn, ?_⟩
      rw [ha, hsmul_add]
    exact sq_bound_of_bilinear S hsum_smul hγpos hbil_sum
  · intro hsum p n hp hn hlt
    have hp_in : InConeSum S P N p := ⟨p, S.vzero, hp, hN0, (hadd0_r p).symm⟩
    have hn_in : InConeSum S P N n := ⟨S.vzero, n, hP0, hn, (hadd0_l n).symm⟩
    exact hsum p n hp_in hn_in hlt

end ConeSumTheorem

/-! ## Part 3: Concrete `n × n` Symmetric Matrices, `PSD_n`, `N_n`, and Acuteness of `PSD_n` -/

/-- Finite sum `∑_{i : Fin n} f i` over an ordered field `F`. -/
def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => fzero
  | n + 1, f => fadd (f ⟨0, Nat.zero_lt_succ n⟩) (finSum (fun i : Fin n => f i.succ))

theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (fzero : F)) = fzero
  | 0 => rfl
  | n + 1 => by simp only [finSum]; rw [finSum_zero, OrderedField.zero_add]

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → F),
    finSum (fun i => f i +ᶠ g i) = finSum f +ᶠ finSum g
  | 0, _, _ => (OrderedField.zero_add fzero).symm
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add]
    calc (f ⟨0, Nat.zero_lt_succ n⟩ +ᶠ g ⟨0, Nat.zero_lt_succ n⟩) +ᶠ
            (finSum (fun i : Fin n => f i.succ) +ᶠ finSum (fun i : Fin n => g i.succ))
        = f ⟨0, Nat.zero_lt_succ n⟩ +ᶠ (g ⟨0, Nat.zero_lt_succ n⟩ +ᶠ
            (finSum (fun i : Fin n => f i.succ) +ᶠ finSum (fun i : Fin n => g i.succ))) := OrderedField.add_assoc _ _ _
      _ = f ⟨0, Nat.zero_lt_succ n⟩ +ᶠ ((g ⟨0, Nat.zero_lt_succ n⟩ +ᶠ
            finSum (fun i : Fin n => f i.succ)) +ᶠ finSum (fun i : Fin n => g i.succ)) := by rw [OrderedField.add_assoc (g _)]
      _ = f ⟨0, Nat.zero_lt_succ n⟩ +ᶠ ((finSum (fun i : Fin n => f i.succ) +ᶠ
            g ⟨0, Nat.zero_lt_succ n⟩) +ᶠ finSum (fun i : Fin n => g i.succ)) := by rw [OrderedField.add_comm (g _)]
      _ = f ⟨0, Nat.zero_lt_succ n⟩ +ᶠ (finSum (fun i : Fin n => f i.succ) +ᶠ
            (g ⟨0, Nat.zero_lt_succ n⟩ +ᶠ finSum (fun i : Fin n => g i.succ))) := by rw [OrderedField.add_assoc (finSum _)]
      _ = (f ⟨0, Nat.zero_lt_succ n⟩ +ᶠ finSum (fun i : Fin n => f i.succ)) +ᶠ
            (g ⟨0, Nat.zero_lt_succ n⟩ +ᶠ finSum (fun i : Fin n => g i.succ)) := by rw [← OrderedField.add_assoc]

theorem finSum_smul : ∀ {n : Nat} (c : F) (f : Fin n → F),
    finSum (fun i => c *ᶠ f i) = c *ᶠ finSum f
  | 0, c, _ => (mul_zero' c).symm
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_smul, OrderedField.left_distrib]

theorem finSum_smul_right : ∀ {n : Nat} (f : Fin n → F) (c : F),
    finSum (fun i => f i *ᶠ c) = finSum f *ᶠ c := by
  intro n f c
  have h : (fun i => f i *ᶠ c) = (fun i => c *ᶠ f i) := funext (fun i => OrderedField.mul_comm (f i) c)
  rw [h, finSum_smul, OrderedField.mul_comm]

theorem finSum_nonneg : ∀ {n : Nat} {f : Fin n → F}, (∀ i, fzero ≤ᶠ f i) → fzero ≤ᶠ finSum f
  | 0, _, _ => OrderedField.le_refl fzero
  | n + 1, f, hf => by
    simp only [finSum]
    exact add_nonneg' (hf ⟨0, Nat.zero_lt_succ n⟩) (finSum_nonneg (fun i => hf i.succ))

theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → F}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, finSum_congr (fun i => h i.succ)]

theorem finSum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → F),
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, n, _ => by
    simp only [finSum]
    symm
    exact finSum_zero
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm (fun i : Fin m => fun j : Fin n => f i.succ j)]
    rw [← finSum_add]

theorem finSum_single : ∀ {n : Nat} (k : Fin n) (f : Fin n → F),
    (∀ i, i ≠ k → f i = fzero) → finSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, f, hf => by
    simp only [finSum]
    have hrest : finSum (fun i : Fin n => f i.succ) = fzero := by
      rw [finSum_congr (fun i => hf i.succ (by intro h; cases h))]
      exact finSum_zero
    rw [hrest, add_zero']
  | n + 1, ⟨k + 1, hk⟩, f, hf => by
    simp only [finSum]
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = fzero := hf ⟨0, Nat.zero_lt_succ n⟩ (by intro h; cases h)
    rw [h0, OrderedField.zero_add]
    exact finSum_single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ)
      (fun i hi => hf i.succ (fun h => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))

/-- Symmetric `n × n` matrices over `F`. -/
structure SymMat (F : Type) [OrderedField F] (n : Nat) where
  val : Fin n → Fin n → F
  sym : ∀ i j, val i j = val j i

namespace SymMat

def zero (n : Nat) : SymMat F n :=
  ⟨fun _ _ => fzero, fun _ _ => rfl⟩

def add {n : Nat} (A B : SymMat F n) : SymMat F n :=
  ⟨fun i j => A.val i j +ᶠ B.val i j, fun i j => by rw [A.sym, B.sym]⟩

def smul {n : Nat} (c : F) (A : SymMat F n) : SymMat F n :=
  ⟨fun i j => c *ᶠ A.val i j, fun i j => by rw [A.sym]⟩

def sub {n : Nat} (A B : SymMat F n) : SymMat F n :=
  ⟨fun i j => A.val i j -ᶠ B.val i j, fun i j => by rw [A.sym, B.sym]⟩

/-- Frobenius trace inner product `⟨A, B⟩ = Tr(AB) = ∑_{i,j} A_{ij} B_{ij}`. -/
def frobIP {n : Nat} (A B : SymMat F n) : F :=
  finSum (fun i => finSum (fun j => A.val i j *ᶠ B.val i j))

/-- Quadratic form `xᵀ A x = ∑_{i,j} x_i A_{ij} x_j`. -/
def quadForm {n : Nat} (A : SymMat F n) (x : Fin n → F) : F :=
  finSum (fun i => finSum (fun j => x i *ᶠ (A.val i j *ᶠ x j)))

/-- Entrywise nonnegative cone `N_n`. -/
def IsNonneg {n : Nat} (A : SymMat F n) : Prop :=
  ∀ i j, fzero ≤ᶠ A.val i j

/-- Positive semidefinite cone `PSD_n`. -/
def IsPSD {n : Nat} (A : SymMat F n) : Prop :=
  ∀ x : Fin n → F, fzero ≤ᶠ quadForm A x

/-- The cone sum `SPN_n = PSD_n + N_n`. -/
def IsSPN {n : Nat} (A : SymMat F n) : Prop :=
  ∃ P N : SymMat F n, IsPSD P ∧ IsNonneg N ∧ A = add P N

theorem ext {n : Nat} {A B : SymMat F n} (h : ∀ i j, A.val i j = B.val i j) : A = B := by
  cases A; cases B; simp only [mk.injEq]
  exact funext (fun i => funext (fun j => h i j))

theorem add_zero_left {n : Nat} (A : SymMat F n) : add (zero n) A = A :=
  ext (fun i j => OrderedField.zero_add (A.val i j))

theorem add_zero_right {n : Nat} (A : SymMat F n) : add A (zero n) = A :=
  ext (fun i j => add_zero' (A.val i j))

theorem smul_add {n : Nat} (c : F) (A B : SymMat F n) :
    smul c (add A B) = add (smul c A) (smul c B) :=
  ext (fun i j => OrderedField.left_distrib c (A.val i j) (B.val i j))

theorem frobIP_symm {n : Nat} (A B : SymMat F n) : frobIP A B = frobIP B A := by
  unfold frobIP
  exact finSum_congr (fun i => finSum_congr (fun j => OrderedField.mul_comm _ _))

theorem frobIP_add_left {n : Nat} (A B C : SymMat F n) :
    frobIP (add A B) C = frobIP A C +ᶠ frobIP B C := by
  unfold frobIP add
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  exact right_distrib' _ _ _

theorem frobIP_smul_left {n : Nat} (c : F) (A B : SymMat F n) :
    frobIP (smul c A) B = c *ᶠ frobIP A B := by
  unfold frobIP smul
  rw [← finSum_smul]
  apply finSum_congr; intro i
  rw [← finSum_smul]
  apply finSum_congr; intro j
  exact OrderedField.mul_assoc c (A.val i j) (B.val i j)

theorem frobIP_self_nonneg {n : Nat} (A : SymMat F n) : fzero ≤ᶠ frobIP A A :=
  finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg' (A.val i j)))

def innerProdSpace (n : Nat) : InnerProdSpace F where
  V := SymMat F n
  vzero := zero n
  vadd := add
  vsmul := smul
  ip := frobIP
  ip_symm := frobIP_symm
  ip_add_left := frobIP_add_left
  ip_smul_left := frobIP_smul_left
  ip_self_nonneg := frobIP_self_nonneg

theorem nonneg_zero (n : Nat) : IsNonneg (zero n : SymMat F n) :=
  fun _ _ => OrderedField.le_refl fzero

theorem nonneg_cone (n : Nat) : IsConvexCone (innerProdSpace (F := F) n) IsNonneg := by
  constructor
  · intro A B hA hB i j
    exact add_nonneg' (hA i j) (hB i j)
  · intro c A hc hA i j
    exact OrderedField.mul_nonneg hc (hA i j)

theorem nonneg_acute (n : Nat) : IsAcute (innerProdSpace (F := F) n) IsNonneg := by
  intro A B hA hB
  exact finSum_nonneg (fun i => finSum_nonneg (fun j => OrderedField.mul_nonneg (hA i j) (hB i j)))

theorem quadForm_zero {n : Nat} (x : Fin n → F) : quadForm (zero n) x = fzero := by
  unfold quadForm zero
  rw [finSum_congr (fun i => by
    rw [finSum_congr (fun j => by rw [zero_mul', mul_zero']), finSum_zero])]
  exact finSum_zero

theorem quadForm_add {n : Nat} (A B : SymMat F n) (x : Fin n → F) :
    quadForm (add A B) x = quadForm A x +ᶠ quadForm B x := by
  unfold quadForm add
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  rw [right_distrib', OrderedField.left_distrib]

theorem quadForm_smul {n : Nat} (c : F) (A : SymMat F n) (x : Fin n → F) :
    quadForm (smul c A) x = c *ᶠ quadForm A x := by
  unfold quadForm smul
  rw [← finSum_smul]
  apply finSum_congr; intro i
  rw [← finSum_smul]
  apply finSum_congr; intro j
  rw [OrderedField.mul_assoc c (A.val i j) (x j), OrderedField.mul_comm c (A.val i j *ᶠ x j),
      ← OrderedField.mul_assoc (x i), OrderedField.mul_comm _ c]

theorem psd_zero (n : Nat) : IsPSD (zero n : SymMat F n) := by
  intro x; rw [quadForm_zero]; exact OrderedField.le_refl fzero

theorem psd_cone (n : Nat) : IsConvexCone (innerProdSpace (F := F) n) IsPSD := by
  constructor
  · intro A B hA hB x
    show fzero ≤ᶠ quadForm (add A B) x
    rw [quadForm_add A B x]
    exact add_nonneg' (hA x) (hB x)
  · intro c A hc hA x
    show fzero ≤ᶠ quadForm (smul c A) x
    rw [quadForm_smul c A x]
    exact OrderedField.mul_nonneg hc (hA x)

/-! ### Constructive Proof of Acuteness of `PSD_n` via Symmetric Gaussian Elimination (`LDL^T`) -/

/-- Standard basis vector `e_k : Fin n → F`. -/
def basisVec {n : Nat} (k : Fin n) : Fin n → F :=
  fun i => if i = k then fone else fzero

theorem quadForm_basisVec {n : Nat} (A : SymMat F n) (k : Fin n) :
    quadForm A (basisVec k) = A.val k k := by
  unfold quadForm
  rw [finSum_single k]
  · simp only [basisVec, ite_true, OrderedField.one_mul]
    rw [finSum_single k]
    · simp only [basisVec, ite_true, mul_one']
    · intro j hj
      simp only [basisVec, if_neg hj, mul_zero']
  · intro i hi
    rw [finSum_congr (g := fun _ => fzero) (fun j => by dsimp only [basisVec]; rw [if_neg hi, zero_mul']), finSum_zero]

theorem psd_diag_nonneg {n : Nat} {P : SymMat F n} (hP : IsPSD P) (k : Fin n) :
    fzero ≤ᶠ P.val k k := by
  have h := hP (basisVec k)
  rw [quadForm_basisVec] at h
  exact h

/-- If `P` is PSD and `P_{kk} = 0`, then the entire `k`-th row (and column) is zero. -/
theorem psd_zero_diag_row_zero {n : Nat} {P : SymMat F n} (hP : IsPSD P)
    {k : Fin n} (hkk : P.val k k = fzero) : ∀ j : Fin n, P.val k j = fzero := by
  intro j
  by_cases hjk : j = k
  · subst hjk; exact hkk
  · -- Evaluate xᵀ P x at x = t e_k + e_j: equals 2 t P_{kj} + P_{jj} ≥ 0 for all t ∈ F
    have hlin : ∀ t : F, fzero ≤ᶠ (ftwo *ᶠ (t *ᶠ P.val k j)) +ᶠ P.val j j := by
      intro t
      let x : Fin n → F := fun i => if i = k then t else if i = j then fone else fzero
      have hqx := hP x
      have hx_eval : quadForm P x = (ftwo *ᶠ (t *ᶠ P.val k j)) +ᶠ P.val j j := by
        unfold quadForm
        -- Expand outer sum: only i = k and i = j contribute
        have houter : ∀ i : Fin n,
            finSum (fun l => x i *ᶠ (P.val i l *ᶠ x l)) =
              (if i = k then t *ᶠ (P.val k j *ᶠ fone) else fzero) +ᶠ
              (if i = j then fone *ᶠ ((P.val j k *ᶠ t) +ᶠ (P.val j j *ᶠ fone)) else fzero) := by
          intro i
          by_cases hik : i = k
          · subst hik
            have hkj : ¬ (i = j) := fun h => hjk h.symm
            simp only [ite_true, if_neg hkj, add_zero']
            rw [finSum_single j]
            · simp only [x, ite_true, if_neg hjk]
            · intro l hl
              by_cases hlk : l = i
              · subst hlk; simp only [x, ite_true, hkk, zero_mul', mul_zero']
              · simp only [x, if_neg hlk, if_neg hl, mul_zero']
          · by_cases hij : i = j
            · subst hij
              simp only [if_neg hik, ite_true, OrderedField.zero_add]
              -- Inner sum over l: only l = k and l = i contribute
              have hinner : ∀ l : Fin n,
                  x i *ᶠ (P.val i l *ᶠ x l) =
                    (if l = k then fone *ᶠ (P.val i k *ᶠ t) else fzero) +ᶠ
                    (if l = i then fone *ᶠ (P.val i i *ᶠ fone) else fzero) := by
                intro l
                by_cases hlk : l = k
                · subst hlk
                  have hli' : ¬ (l = i) := fun h => hik h.symm
                  simp only [x, if_neg hik, ite_true, if_neg hli', add_zero']
                · by_cases hli : l = i
                  · subst hli
                    simp only [x, if_neg hik, if_neg hlk, ite_true, OrderedField.zero_add]
                  · simp only [x, if_neg hik, if_neg hlk, if_neg hli, mul_zero', OrderedField.zero_add]
              rw [finSum_congr hinner, finSum_add,
                  finSum_single k _ (fun l hl => by simp [hl]),
                  finSum_single i _ (fun l hl => by simp [hl])]
              simp only [ite_true, OrderedField.left_distrib]
            · simp only [if_neg hik, if_neg hij, OrderedField.zero_add]
              rw [finSum_congr (g := fun _ => fzero) (fun l => by dsimp only [x]; rw [if_neg hik, if_neg hij, zero_mul']), finSum_zero]
        rw [finSum_congr houter, finSum_add,
            finSum_single k _ (fun i hi => by simp [hi]),
            finSum_single j _ (fun i hi => by simp [hi])]
        simp only [ite_true, mul_one', OrderedField.one_mul, P.sym j k, OrderedField.mul_comm (P.val k j) t]
        rw [← OrderedField.add_assoc, ← two_mul_eq_add_self]
      rw [hx_eval] at hqx
      exact hqx
    -- If P_{kj} ≠ 0, choose t = -(P_{jj} + 1) / (2 * P_{kj}) to get -1 ≥ 0, contradiction!
    by_cases hp : P.val k j = fzero
    · exact hp
    · exfalso
      have h2p0 : ftwo *ᶠ P.val k j ≠ fzero := by
        intro h
        have h20 : ftwo ≠ (fzero : F) := fun h0 => ne_of_lt' zero_lt_two' h0.symm
        have h1 : finv ftwo *ᶠ (ftwo *ᶠ P.val k j) = finv ftwo *ᶠ fzero := congrArg (fmul (finv ftwo)) h
        rw [← OrderedField.mul_assoc, OrderedField.mul_comm (finv ftwo) ftwo,
            OrderedField.mul_inv_cancel ftwo h20, OrderedField.one_mul, mul_zero'] at h1
        exact hp h1
      let t := fneg (P.val j j +ᶠ fone) *ᶠ finv (ftwo *ᶠ P.val k j)
      have hcontra := hlin t
      have hterm : ftwo *ᶠ (t *ᶠ P.val k j) = fneg (P.val j j +ᶠ fone) := by
        calc ftwo *ᶠ (t *ᶠ P.val k j)
            = fneg (P.val j j +ᶠ fone) *ᶠ ((ftwo *ᶠ P.val k j) *ᶠ finv (ftwo *ᶠ P.val k j)) := by
                change ftwo *ᶠ ((fneg (P.val j j +ᶠ fone) *ᶠ finv (ftwo *ᶠ P.val k j)) *ᶠ P.val k j) = _
                rw [OrderedField.mul_comm ftwo, OrderedField.mul_assoc,
                    OrderedField.mul_assoc (fneg (P.val j j +ᶠ fone)),
                    OrderedField.mul_comm (finv _),
                    OrderedField.mul_comm (P.val k j) ftwo]
          _ = fneg (P.val j j +ᶠ fone) := by
                rw [OrderedField.mul_inv_cancel _ h2p0, mul_one']
      rw [hterm, neg_add_distrib] at hcontra
      have hsimp : (fneg (P.val j j) +ᶠ fneg fone) +ᶠ P.val j j = fneg fone := by
        rw [OrderedField.add_comm (fneg (P.val j j)) (fneg fone), OrderedField.add_assoc,
            neg_add', add_zero']
      rw [hsimp] at hcontra
      have h1 := add_le_add_right' hcontra fone
      rw [OrderedField.zero_add, neg_add'] at h1
      exact not_le_of_lt' zero_lt_one' h1

/-- Rank-1 symmetric matrix `d * v vᵀ`. -/
def rank1 {n : Nat} (d : F) (v : Fin n → F) : SymMat F n :=
  ⟨fun i j => d *ᶠ (v i *ᶠ v j), fun i j => by rw [OrderedField.mul_comm (v i) (v j)]⟩

theorem frobIP_rank1 {n : Nat} (d : F) (v : Fin n → F) (Q : SymMat F n) :
    frobIP (rank1 d v) Q = d *ᶠ quadForm Q v := by
  unfold frobIP rank1 quadForm
  rw [← finSum_smul]
  apply finSum_congr; intro i
  rw [← finSum_smul]
  apply finSum_congr; intro j
  -- (d * (v i * v j)) * Q i j = d * (v i * (Q i j * v j))
  rw [OrderedField.mul_assoc d, OrderedField.mul_assoc (v i) (v j) (Q.val i j),
      OrderedField.mul_comm (v j) (Q.val i j)]

/-- Principal submatrix dropping index `0`. -/
def tailMat {n : Nat} (A : SymMat F (n + 1)) : SymMat F n :=
  ⟨fun i j => A.val i.succ j.succ, fun i j => A.sym i.succ j.succ⟩

theorem quadForm_tailMat {n : Nat} (A : SymMat F (n + 1)) (x : Fin n → F) :
    quadForm (tailMat A) x = quadForm A (fun i => i.cases fzero x) := by
  unfold quadForm tailMat
  conv => rhs; rw [finSum]
  have hrow0 : finSum (fun j : Fin (n + 1) =>
      (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).cases fzero x *ᶠ (A.val ⟨0, Nat.zero_lt_succ n⟩ j *ᶠ j.cases fzero x)) = fzero := by
    rw [finSum_congr (g := fun _ => fzero) (fun j => by
      change fzero *ᶠ _ = fzero
      exact zero_mul' _), finSum_zero]
  rw [hrow0, OrderedField.zero_add]
  apply finSum_congr; intro i
  conv => rhs; rw [finSum]
  have hcol0 : i.succ.cases fzero x *ᶠ (A.val i.succ ⟨0, Nat.zero_lt_succ n⟩ *ᶠ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).cases fzero x) = fzero := by
    change x i *ᶠ (A.val i.succ ⟨0, Nat.zero_lt_succ n⟩ *ᶠ fzero) = fzero
    rw [mul_zero', mul_zero']
  rw [hcol0, OrderedField.zero_add]
  apply finSum_congr; intro j
  rfl

theorem psd_tailMat {n : Nat} {A : SymMat F (n + 1)} (hA : IsPSD A) : IsPSD (tailMat A) := by
  intro x
  rw [quadForm_tailMat]
  exact hA _

theorem frobIP_zero_row0 {n : Nat} (A B : SymMat F (n + 1))
    (h0 : ∀ j, A.val ⟨0, Nat.zero_lt_succ n⟩ j = fzero) :
    frobIP A B = frobIP (tailMat A) (tailMat B) := by
  unfold frobIP tailMat
  conv => lhs; rw [finSum]
  have hrow0 : finSum (fun j : Fin (n + 1) => A.val ⟨0, Nat.zero_lt_succ n⟩ j *ᶠ B.val ⟨0, Nat.zero_lt_succ n⟩ j) = fzero := by
    rw [finSum_congr (g := fun _ => fzero) (fun j => by rw [h0 j, zero_mul']), finSum_zero]
  rw [hrow0, OrderedField.zero_add]
  apply finSum_congr; intro i
  conv => lhs; rw [finSum]
  have hcol0 : A.val i.succ ⟨0, Nat.zero_lt_succ n⟩ = fzero := by
    rw [A.sym]; exact h0 i.succ
  rw [hcol0, zero_mul', OrderedField.zero_add]

/-- Schur complement step: if `P` is PSD and `P_{00} > 0`, then
`P' = P - (1/P_{00}) * col0 * col0ᵀ` is PSD and has row 0 equal to 0. -/
theorem psd_schur_step {n : Nat} {P : SymMat F (n + 1)} (hP : IsPSD P)
    (hp00 : fzero <ᶠ P.val ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩) :
    let p00 := P.val ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩
    let v : Fin (n + 1) → F := fun i => P.val i ⟨0, Nat.zero_lt_succ n⟩
    let P' := sub P (rank1 (finv p00) v)
    IsPSD P' ∧ (∀ j, P'.val ⟨0, Nat.zero_lt_succ n⟩ j = fzero) := by
  intro p00 v P'
  have hp00_ne : p00 ≠ fzero := fun h => ne_of_lt' hp00 h.symm
  constructor
  · -- Show xᵀ P' x = yᵀ P y ≥ 0 where y = x - ((vᵀ x)/p00) e_0
    intro x
    let c := finSum (fun j => v j *ᶠ x j)
    let alpha := c *ᶠ finv p00
    let y : Fin (n + 1) → F := fun i => if i = ⟨0, Nat.zero_lt_succ n⟩ then x i -ᶠ alpha else x i
    have hqy := hP y
    -- Show quadForm P' x = quadForm P y
    have hqeq : quadForm P' x = quadForm P y := by
      -- First: quadForm P' x = quadForm P x - (1/p00) * c^2
      have h1 : quadForm P' x = quadForm P x -ᶠ (finv p00 *ᶠ (c *ᶠ c)) := by
        unfold quadForm P' sub rank1
        have hsub : ∀ i j : Fin (n + 1),
            x i *ᶠ ((P.val i j -ᶠ (finv p00 *ᶠ (v i *ᶠ v j))) *ᶠ x j) =
              (x i *ᶠ (P.val i j *ᶠ x j)) +ᶠ fneg (finv p00 *ᶠ ((v i *ᶠ x i) *ᶠ (v j *ᶠ x j))) := by
          intro i j
          rw [right_distrib', OrderedField.left_distrib, neg_mul', mul_neg']
          congr 1; congr 1
          -- x i * ((finv p00 * (v i * v j)) * x j) = finv p00 * ((v i * x i) * (v j * x j))
          rw [OrderedField.mul_assoc (finv p00), OrderedField.mul_comm (x i),
              OrderedField.mul_assoc (finv p00)]
          congr 1
          rw [OrderedField.mul_assoc (v i) (v j) (x j), OrderedField.mul_comm (v i *ᶠ (v j *ᶠ x j)) (x i),
              ← OrderedField.mul_assoc (x i) (v i) (v j *ᶠ x j), OrderedField.mul_comm (x i) (v i)]
        rw [finSum_congr (fun i => finSum_congr (fun j => hsub i j))]
        rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
        congr 1
        -- Show ∑_i ∑_j -(finv p00 * ((v i * x i) * (v j * x j))) = -(finv p00 * (c * c))
        have hneg_sum : ∀ {m : Nat} (g : Fin m → F), finSum (fun i => fneg (g i)) = fneg (finSum g) := by
          intro m
          induction m with
          | zero => intro _; exact neg_zero'.symm
          | succ m ih =>
            intro g
            simp only [finSum]
            rw [ih, neg_add_distrib]
        rw [finSum_congr (fun i => hneg_sum _), hneg_sum]
        congr 1
        rw [finSum_congr (fun i => by rw [finSum_smul, finSum_smul]), finSum_smul, finSum_smul_right]
      -- Second: quadForm P y = quadForm P x - (1/p00) * c^2
      have h2 : quadForm P y = quadForm P x -ᶠ (finv p00 *ᶠ (c *ᶠ c)) := by
        -- Expand y = x - alpha * e_0
        have hy : ∀ i, y i = x i +ᶠ (if i = ⟨0, Nat.zero_lt_succ n⟩ then fneg alpha else fzero) := by
          intro i
          by_cases hi : i = ⟨0, Nat.zero_lt_succ n⟩
          · simp only [y, hi, ite_true]
          · simp only [y, hi, ite_false, add_zero']
        let d : Fin (n + 1) → F := fun i => if i = ⟨0, Nat.zero_lt_succ n⟩ then fneg alpha else fzero
        have hbil_y : quadForm P y =
            quadForm P x +ᶠ
            ((ftwo *ᶠ finSum (fun i => finSum (fun j => d i *ᶠ (P.val i j *ᶠ x j)))) +ᶠ
             quadForm P d) := by
          unfold quadForm
          have hexp : ∀ i j,
              y i *ᶠ (P.val i j *ᶠ y j) =
                (x i *ᶠ (P.val i j *ᶠ x j)) +ᶠ
                (((d i *ᶠ (P.val i j *ᶠ x j)) +ᶠ (x i *ᶠ (P.val i j *ᶠ d j))) +ᶠ
                 (d i *ᶠ (P.val i j *ᶠ d j))) := by
            intro i j
            rw [hy i, hy j, OrderedField.left_distrib (P.val i j) (x j) (d j),
                OrderedField.left_distrib (x i +ᶠ d i),
                right_distrib' (x i) (d i), right_distrib' (x i) (d i)]
            calc ((x i *ᶠ (P.val i j *ᶠ x j)) +ᶠ (d i *ᶠ (P.val i j *ᶠ x j))) +ᶠ
                    ((x i *ᶠ (P.val i j *ᶠ d j)) +ᶠ (d i *ᶠ (P.val i j *ᶠ d j)))
                = (x i *ᶠ (P.val i j *ᶠ x j)) +ᶠ ((d i *ᶠ (P.val i j *ᶠ x j)) +ᶠ
                    ((x i *ᶠ (P.val i j *ᶠ d j)) +ᶠ (d i *ᶠ (P.val i j *ᶠ d j)))) := OrderedField.add_assoc _ _ _
              _ = (x i *ᶠ (P.val i j *ᶠ x j)) +ᶠ (((d i *ᶠ (P.val i j *ᶠ x j)) +ᶠ
                    (x i *ᶠ (P.val i j *ᶠ d j))) +ᶠ (d i *ᶠ (P.val i j *ᶠ d j))) := by rw [OrderedField.add_assoc (d i *ᶠ _)]
          rw [finSum_congr (fun i => finSum_congr (fun j => hexp i j))]
          rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
          congr 1
          rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
          congr 1
          rw [finSum_congr (fun i => finSum_add _ _), finSum_add, two_mul_eq_add_self]
          congr 1
          -- Symmetry: ∑_i ∑_j x i * (P i j * d j) = ∑_i ∑_j d i * (P i j * x j)
          rw [finSum_comm]
          apply finSum_congr; intro i
          apply finSum_congr; intro j
          rw [P.sym j i, OrderedField.mul_comm (P.val i j) (d i),
              ← OrderedField.mul_assoc (x j) (d i) (P.val i j),
              OrderedField.mul_comm (x j) (d i),
              OrderedField.mul_assoc (d i) (x j) (P.val i j),
              OrderedField.mul_comm (x j) (P.val i j)]
        -- Compute the two d-terms
        have hd_cross : finSum (fun i => finSum (fun j => d i *ᶠ (P.val i j *ᶠ x j))) = fneg (alpha *ᶠ c) := by
          rw [finSum_single ⟨0, Nat.zero_lt_succ n⟩]
          · simp only [d, ite_true]
            rw [finSum_smul, neg_mul']
            congr 1; congr 1
            apply finSum_congr; intro j
            rw [P.sym ⟨0, Nat.zero_lt_succ n⟩ j]
          · intro i hi
            rw [finSum_congr (g := fun _ => fzero) (fun j => by dsimp only [d]; rw [if_neg hi, zero_mul']), finSum_zero]
        have hd_sq : quadForm P d = alpha *ᶠ (p00 *ᶠ alpha) := by
          unfold quadForm
          rw [finSum_single ⟨0, Nat.zero_lt_succ n⟩]
          · simp only [d, ite_true]
            rw [finSum_single ⟨0, Nat.zero_lt_succ n⟩]
            · simp only [ite_true, mul_neg', neg_mul', neg_neg']; rfl
            · intro j hj; rw [if_neg hj, mul_zero', mul_zero']
          · intro i hi
            rw [finSum_congr (g := fun _ => fzero) (fun j => by dsimp only [d]; rw [if_neg hi, zero_mul']), finSum_zero]
        have hpa : alpha *ᶠ (p00 *ᶠ alpha) = alpha *ᶠ c := by
          congr 1
          change p00 *ᶠ (c *ᶠ finv p00) = c
          rw [OrderedField.mul_comm c (finv p00), ← OrderedField.mul_assoc,
              OrderedField.mul_inv_cancel p00 hp00_ne, OrderedField.one_mul]
        have hac : alpha *ᶠ c = finv p00 *ᶠ (c *ᶠ c) := by
          change (c *ᶠ finv p00) *ᶠ c = finv p00 *ᶠ (c *ᶠ c)
          rw [OrderedField.mul_comm c (finv p00), OrderedField.mul_assoc]
        rw [hbil_y, hd_cross, hd_sq, hpa, hac, mul_neg', two_mul_eq_add_self, neg_add_distrib]
        let z := finv p00 *ᶠ (c *ᶠ c)
        congr 1
        calc (fneg z +ᶠ fneg z) +ᶠ z
            = fneg z +ᶠ (fneg z +ᶠ z) := OrderedField.add_assoc _ _ _
          _ = fneg z +ᶠ fzero := by rw [neg_add']
          _ = fneg z := add_zero' _
      rw [h1, ← h2]
    rw [hqeq]
    exact hqy
  · -- Show row 0 of P' is 0
    intro j
    change P.val ⟨0, Nat.zero_lt_succ n⟩ j -ᶠ (finv p00 *ᶠ (p00 *ᶠ P.val j ⟨0, Nat.zero_lt_succ n⟩)) = fzero
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (finv p00) p00,
        OrderedField.mul_inv_cancel p00 hp00_ne, OrderedField.one_mul, P.sym j ⟨0, Nat.zero_lt_succ n⟩]
    exact sub_self' _

/-- **Constructive Theorem (`psd_acute`):**
For every `n : Nat` and any two `n × n` positive semidefinite matrices `P, Q` over any
linearly ordered field `F`, their Frobenius inner product `Tr(PQ)` is nonnegative. -/
theorem psd_acute : ∀ (n : Nat) (P Q : SymMat F n), IsPSD P → IsPSD Q → fzero ≤ᶠ frobIP P Q
  | 0, _, _, _, _ => OrderedField.le_refl fzero
  | n + 1, P, Q, hP, hQ => by
    let p00 := P.val ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩
    have hp00_nn : fzero ≤ᶠ p00 := psd_diag_nonneg hP ⟨0, Nat.zero_lt_succ n⟩
    by_cases hp00_zero : p00 = fzero
    · -- Row 0 and column 0 of P are zero; recurse on tailMat
      have hrow0 : ∀ j, P.val ⟨0, Nat.zero_lt_succ n⟩ j = fzero :=
        psd_zero_diag_row_zero hP hp00_zero
      rw [frobIP_zero_row0 P Q hrow0]
      exact psd_acute n (tailMat P) (tailMat Q) (psd_tailMat hP) (psd_tailMat hQ)
    · -- p00 > 0: peel off rank-1 matrix (1/p00) * v * vᵀ and recurse on Schur complement P'
      have hp00_pos : fzero <ᶠ p00 := by
        rw [OrderedField.lt_iff_le_not_le]
        exact ⟨hp00_nn, fun h => hp00_zero (OrderedField.le_antisymm h hp00_nn)⟩
      let v : Fin (n + 1) → F := fun i => P.val i ⟨0, Nat.zero_lt_succ n⟩
      let R := rank1 (finv p00) v
      let P' := sub P R
      have hschur := psd_schur_step hP hp00_pos
      have hP_eq : P = add P' R := by
        apply ext; intro i j
        change P.val i j = (P.val i j -ᶠ R.val i j) +ᶠ R.val i j
        rw [OrderedField.add_assoc, neg_add', add_zero']
      rw [hP_eq, frobIP_add_left, frobIP_rank1, frobIP_zero_row0 P' Q hschur.2]
      apply add_nonneg'
      · exact psd_acute n (tailMat P') (tailMat Q) (psd_tailMat hschur.1) (psd_tailMat hQ)
      · exact OrderedField.mul_nonneg (le_of_lt' (inv_pos' hp00_pos)) (hQ v)

/-- **MAIN CONCRETE THEOREM (`spn_maximal_angle_eq_cross`):**
For EVERY dimension `n : Nat` and EVERY `γ ∈ (0, 1]` in any linearly ordered field `F`,
the maximal angle of `SPN_n = PSD_n + N_n` is at most `arccos(-γ)` if and only if the
maximal cross-angle between `PSD_n` and `N_n` is at most `arccos(-γ)`.
In particular, `θ_max(PSD_n + N_n) = θ_max(PSD_n, N_n)` for ALL `n`. -/
theorem spn_maximal_angle_eq_cross (n : Nat) {γ : F} (hγpos : flt fzero γ) (hγ1 : fle γ fone) :
    (∀ P N : SymMat F n, IsPSD P → IsNonneg N → flt (frobIP P N) fzero →
      fle (fmul (frobIP P N) (frobIP P N)) (fmul (fmul γ γ) (fmul (frobIP P P) (frobIP N N)))) ↔
    (∀ A B : SymMat F n, IsSPN A → IsSPN B → flt (frobIP A B) fzero →
      fle (fmul (frobIP A B) (frobIP A B)) (fmul (fmul γ γ) (fmul (frobIP A A) (frobIP B B)))) := by
  exact cone_sum_maximal_angle_sq (innerProdSpace (F := F) n)
    (psd_cone n) (nonneg_cone n)
    (psd_acute n) (nonneg_acute n)
    (psd_zero n) (nonneg_zero n)
    add_zero_left add_zero_right smul_add hγpos hγ1

end SymMat

/-! ## Part 4: Elementary 4-Eigenvalue Inequality (Yielding `ψ₄ = 3π/4` and `θ_max(COP_4) = 3π/4`) -/

open Classical in
/-- Negative-part square: `x²` if `x < 0`, else `0`. -/
noncomputable def negSq (x : F) : F :=
  if flt x fzero then fmul x x else fzero

open Classical in
/-- Positive-part square: `x²` if `0 ≤ x`, else `0`. -/
noncomputable def posSq (x : F) : F :=
  if fle fzero x then fmul x x else fzero

theorem negSq_add_posSq (x : F) : negSq x +ᶠ posSq x = x *ᶠ x := by
  unfold negSq posSq
  cases OrderedField.le_total fzero x with
  | inl h =>
    have hnotlt : ¬ (x <ᶠ fzero) := fun hlt => not_le_of_lt' hlt h
    simp only [if_neg hnotlt, if_pos h, OrderedField.zero_add]
  | inr h =>
    by_cases h0 : x = fzero
    · subst h0
      have hnotlt : ¬ (fzero <ᶠ (fzero : F)) := fun hlt => not_le_of_lt' hlt (OrderedField.le_refl fzero)
      simp only [if_neg hnotlt, if_pos (OrderedField.le_refl fzero), OrderedField.zero_add]
    · have hlt : x <ᶠ fzero := by
        rw [OrderedField.lt_iff_le_not_le]
        exact ⟨h, fun hge => h0 (OrderedField.le_antisymm h hge)⟩
      have hnotge : ¬ (fzero ≤ᶠ x) := not_le_of_lt' hlt
      simp only [if_pos hlt, if_neg hnotge, add_zero']

/-- Helper: if `a ≥ c ≥ d ≥ 0`, `b ≥ 0`, and `a + b ≥ c + d`, then `c² + d² ≤ a² + b²`. -/
theorem sq_pair_bound {a b c d : F}
    (hac : c ≤ᶠ a) (hcd : d ≤ᶠ c) (hd0 : fzero ≤ᶠ d) (hb0 : fzero ≤ᶠ b)
    (hsum : c +ᶠ d ≤ᶠ a +ᶠ b) :
    (c *ᶠ c) +ᶠ (d *ᶠ d) ≤ᶠ (a *ᶠ a) +ᶠ (b *ᶠ b) := by
  have hc0 : fzero ≤ᶠ c := OrderedField.le_trans hd0 hcd
  have ha0 : fzero ≤ᶠ a := OrderedField.le_trans hc0 hac
  cases OrderedField.le_total d b with
  | inl hdb =>
    -- b ≥ d ≥ 0 and a ≥ c ≥ 0
    have h1 : c *ᶠ c ≤ᶠ a *ᶠ a :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_left' hac hc0) (mul_le_mul_of_nonneg_right' hac ha0)
    have h2 : d *ᶠ d ≤ᶠ b *ᶠ b :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_left' hdb hd0) (mul_le_mul_of_nonneg_right' hdb hb0)
    exact add_le_add' h1 h2
  | inr hbd =>
    -- a ≥ c ≥ d ≥ b ≥ 0 and a - c ≥ d - b ≥ 0, and a + c ≥ d + b ≥ 0
    have hdiff_le : d -ᶠ b ≤ᶠ a -ᶠ c := by
      apply le_of_sub_nonneg
      have heq : (a -ᶠ c) -ᶠ (d -ᶠ b) = (a +ᶠ b) -ᶠ (c +ᶠ d) := by
        rw [neg_add_distrib, neg_add_distrib, neg_neg']
        calc (a +ᶠ fneg c) +ᶠ (fneg d +ᶠ b)
            = a +ᶠ (fneg c +ᶠ (fneg d +ᶠ b)) := OrderedField.add_assoc _ _ _
          _ = a +ᶠ ((fneg c +ᶠ fneg d) +ᶠ b) := by rw [OrderedField.add_assoc (fneg c)]
          _ = a +ᶠ (b +ᶠ (fneg c +ᶠ fneg d)) := by rw [OrderedField.add_comm (fneg c +ᶠ fneg d) b]
          _ = (a +ᶠ b) +ᶠ (fneg c +ᶠ fneg d) := by rw [← OrderedField.add_assoc]
      rw [heq]
      exact sub_nonneg_of_le hsum
    have hsum_le : d +ᶠ b ≤ᶠ a +ᶠ c :=
      add_le_add' (OrderedField.le_trans hcd hac) (OrderedField.le_trans hbd hcd)
    have hdb_nn : fzero ≤ᶠ d -ᶠ b := sub_nonneg_of_le hbd
    have hdb_sum_nn : fzero ≤ᶠ d +ᶠ b := add_nonneg' hd0 hb0
    have hac_diff_nn : fzero ≤ᶠ a -ᶠ c := sub_nonneg_of_le hac
    have hprod : (d -ᶠ b) *ᶠ (d +ᶠ b) ≤ᶠ (a -ᶠ c) *ᶠ (a +ᶠ c) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right' hdiff_le hdb_sum_nn)
        (mul_le_mul_of_nonneg_left' hsum_le hac_diff_nn)
    have hdiff_sq : ∀ x y : F, (x -ᶠ y) *ᶠ (x +ᶠ y) = (x *ᶠ x) -ᶠ (y *ᶠ y) := by
      intro x y
      rw [right_distrib', OrderedField.left_distrib, OrderedField.left_distrib,
          neg_mul', neg_mul', OrderedField.mul_comm y x]
      calc ((x *ᶠ x) +ᶠ (x *ᶠ y)) +ᶠ (fneg (x *ᶠ y) +ᶠ fneg (y *ᶠ y))
          = (x *ᶠ x) +ᶠ ((x *ᶠ y) +ᶠ (fneg (x *ᶠ y) +ᶠ fneg (y *ᶠ y))) := OrderedField.add_assoc _ _ _
        _ = (x *ᶠ x) +ᶠ (((x *ᶠ y) +ᶠ fneg (x *ᶠ y)) +ᶠ fneg (y *ᶠ y)) := by rw [OrderedField.add_assoc (x *ᶠ y)]
        _ = (x *ᶠ x) +ᶠ (fzero +ᶠ fneg (y *ᶠ y)) := by rw [OrderedField.add_neg]
        _ = (x *ᶠ x) +ᶠ fneg (y *ᶠ y) := by rw [OrderedField.zero_add]
    rw [hdiff_sq d b, hdiff_sq a c] at hprod
    -- d^2 - b^2 ≤ a^2 - c^2  ==>  c^2 + d^2 ≤ a^2 + b^2
    apply le_of_sub_nonneg
    have hrearr : ((a *ᶠ a) +ᶠ (b *ᶠ b)) -ᶠ ((c *ᶠ c) +ᶠ (d *ᶠ d)) =
        ((a *ᶠ a) -ᶠ (c *ᶠ c)) -ᶠ ((d *ᶠ d) -ᶠ (b *ᶠ b)) := by
      rw [neg_add_distrib, neg_add_distrib, neg_neg']
      calc ((a *ᶠ a) +ᶠ (b *ᶠ b)) +ᶠ (fneg (c *ᶠ c) +ᶠ fneg (d *ᶠ d))
          = (a *ᶠ a) +ᶠ ((b *ᶠ b) +ᶠ (fneg (c *ᶠ c) +ᶠ fneg (d *ᶠ d))) := OrderedField.add_assoc _ _ _
        _ = (a *ᶠ a) +ᶠ (((b *ᶠ b) +ᶠ fneg (c *ᶠ c)) +ᶠ fneg (d *ᶠ d)) := by rw [OrderedField.add_assoc (b *ᶠ b)]
        _ = (a *ᶠ a) +ᶠ ((fneg (c *ᶠ c) +ᶠ (b *ᶠ b)) +ᶠ fneg (d *ᶠ d)) := by rw [OrderedField.add_comm (b *ᶠ b)]
        _ = (a *ᶠ a) +ᶠ (fneg (c *ᶠ c) +ᶠ ((b *ᶠ b) +ᶠ fneg (d *ᶠ d))) := by rw [OrderedField.add_assoc (fneg (c *ᶠ c))]
        _ = ((a *ᶠ a) +ᶠ fneg (c *ᶠ c)) +ᶠ (fneg (d *ᶠ d) +ᶠ (b *ᶠ b)) := by rw [← OrderedField.add_assoc, OrderedField.add_comm (b *ᶠ b)]
    rw [hrearr]
    exact sub_nonneg_of_le hprod

/-- Helper: if `x, y, z ≥ 0` and `x + y + z ≤ a`, then `x² + y² + z² ≤ a²`. -/
theorem sq_triple_le_sq_sum {a x y z : F}
    (hx : fzero ≤ᶠ x) (hy : fzero ≤ᶠ y) (hz : fzero ≤ᶠ z)
    (hsum : (x +ᶠ y) +ᶠ z ≤ᶠ a) :
    ((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ (z *ᶠ z) ≤ᶠ a *ᶠ a := by
  have ha : fzero ≤ᶠ a := OrderedField.le_trans (add_nonneg' (add_nonneg' hx hy) hz) hsum
  have h1 : ((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ (z *ᶠ z) ≤ᶠ ((x +ᶠ y) +ᶠ z) *ᶠ ((x +ᶠ y) +ᶠ z) := by
    apply le_of_sub_nonneg
    have hexp : (((x +ᶠ y) +ᶠ z) *ᶠ ((x +ᶠ y) +ᶠ z)) -ᶠ (((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ (z *ᶠ z)) =
        (ftwo *ᶠ (x *ᶠ y)) +ᶠ ((ftwo *ᶠ (x *ᶠ z)) +ᶠ (ftwo *ᶠ (y *ᶠ z))) := by
      have hsq2 : ∀ u v : F, (u +ᶠ v) *ᶠ (u +ᶠ v) = ((u *ᶠ u) +ᶠ (v *ᶠ v)) +ᶠ (ftwo *ᶠ (u *ᶠ v)) := by
        intro u v
        rw [right_distrib', OrderedField.left_distrib, OrderedField.left_distrib,
            OrderedField.mul_comm v u, two_mul_eq_add_self]
        calc ((u *ᶠ u) +ᶠ (u *ᶠ v)) +ᶠ ((u *ᶠ v) +ᶠ (v *ᶠ v))
            = (u *ᶠ u) +ᶠ ((u *ᶠ v) +ᶠ ((u *ᶠ v) +ᶠ (v *ᶠ v))) := OrderedField.add_assoc _ _ _
          _ = (u *ᶠ u) +ᶠ (((u *ᶠ v) +ᶠ (u *ᶠ v)) +ᶠ (v *ᶠ v)) := by rw [OrderedField.add_assoc (u *ᶠ v)]
          _ = (u *ᶠ u) +ᶠ ((v *ᶠ v) +ᶠ ((u *ᶠ v) +ᶠ (u *ᶠ v))) := by rw [OrderedField.add_comm ((u *ᶠ v) +ᶠ (u *ᶠ v))]
          _ = ((u *ᶠ u) +ᶠ (v *ᶠ v)) +ᶠ ((u *ᶠ v) +ᶠ (u *ᶠ v)) := by rw [← OrderedField.add_assoc]
      rw [hsq2 (x +ᶠ y) z, hsq2 x y, right_distrib' x y z, OrderedField.left_distrib]
      let S := ((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ (z *ᶠ z)
      let T := (ftwo *ᶠ (x *ᶠ y)) +ᶠ ((ftwo *ᶠ (x *ᶠ z)) +ᶠ (ftwo *ᶠ (y *ᶠ z)))
      have hre : ((((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ (ftwo *ᶠ (x *ᶠ y))) +ᶠ (z *ᶠ z)) +ᶠ
          ((ftwo *ᶠ (x *ᶠ z)) +ᶠ (ftwo *ᶠ (y *ᶠ z))) = S +ᶠ T := by
        calc ((((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ (ftwo *ᶠ (x *ᶠ y))) +ᶠ (z *ᶠ z)) +ᶠ
                ((ftwo *ᶠ (x *ᶠ z)) +ᶠ (ftwo *ᶠ (y *ᶠ z)))
            = (((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ ((ftwo *ᶠ (x *ᶠ y)) +ᶠ (z *ᶠ z))) +ᶠ
                ((ftwo *ᶠ (x *ᶠ z)) +ᶠ (ftwo *ᶠ (y *ᶠ z))) := by rw [OrderedField.add_assoc ((x *ᶠ x) +ᶠ (y *ᶠ y))]
          _ = (((x *ᶠ x) +ᶠ (y *ᶠ y)) +ᶠ ((z *ᶠ z) +ᶠ (ftwo *ᶠ (x *ᶠ y)))) +ᶠ
                ((ftwo *ᶠ (x *ᶠ z)) +ᶠ (ftwo *ᶠ (y *ᶠ z))) := by rw [OrderedField.add_comm (ftwo *ᶠ (x *ᶠ y)) (z *ᶠ z)]
          _ = (S +ᶠ (ftwo *ᶠ (x *ᶠ y))) +ᶠ ((ftwo *ᶠ (x *ᶠ z)) +ᶠ (ftwo *ᶠ (y *ᶠ z))) := by rw [← OrderedField.add_assoc ((x *ᶠ x) +ᶠ (y *ᶠ y))]
          _ = S +ᶠ T := OrderedField.add_assoc _ _ _
      rw [hre, OrderedField.add_comm S T, OrderedField.add_assoc, OrderedField.add_neg, add_zero']
    rw [hexp]
    exact add_nonneg' (OrderedField.mul_nonneg (le_of_lt' zero_lt_two') (OrderedField.mul_nonneg hx hy))
      (add_nonneg' (OrderedField.mul_nonneg (le_of_lt' zero_lt_two') (OrderedField.mul_nonneg hx hz))
                   (OrderedField.mul_nonneg (le_of_lt' zero_lt_two') (OrderedField.mul_nonneg hy hz)))
  have h2 : ((x +ᶠ y) +ᶠ z) *ᶠ ((x +ᶠ y) +ᶠ z) ≤ᶠ a *ᶠ a :=
    OrderedField.le_trans
      (mul_le_mul_of_nonneg_left' hsum (add_nonneg' (add_nonneg' hx hy) hz))
      (mul_le_mul_of_nonneg_right' hsum ha)
  exact OrderedField.le_trans h1 h2

/-- **4-Eigenvalue Inequality (`four_eigenvalue_bound`):**
If `l₁ ≥ l₂ ≥ l₃ ≥ l₄`, `l₁ ≥ 0`, `l₁ + l₄ ≥ 0` (Perron-Frobenius spectral radius bound),
and `l₁ + l₂ + l₃ + l₄ ≥ 0` (nonnegative trace), then
`∑_{lᵢ < 0} lᵢ² ≤ ∑_{lᵢ ≥ 0} lᵢ²`, i.e., `2 ∑_{lᵢ < 0} lᵢ² ≤ ∑ lᵢ²`. -/
theorem four_eigenvalue_bound {l1 l2 l3 l4 : F}
    (h12 : l2 ≤ᶠ l1) (h23 : l3 ≤ᶠ l2) (h34 : l4 ≤ᶠ l3)
    (h1_nn : fzero ≤ᶠ l1) (hpf : fzero ≤ᶠ l1 +ᶠ l4)
    (htr : fzero ≤ᶠ (l1 +ᶠ l2) +ᶠ (l3 +ᶠ l4)) :
    (negSq l1 +ᶠ negSq l2) +ᶠ (negSq l3 +ᶠ negSq l4) ≤ᶠ
    (posSq l1 +ᶠ posSq l2) +ᶠ (posSq l3 +ᶠ posSq l4) := by
  have hnotlt1 : ¬ (l1 <ᶠ fzero) := fun h => not_le_of_lt' h h1_nn
  have hneg1 : negSq l1 = fzero := by simp only [negSq, if_neg hnotlt1]
  have hpos1 : posSq l1 = l1 *ᶠ l1 := by simp only [posSq, if_pos h1_nn]
  -- Case split on sign of l4, l3, l2
  cases OrderedField.le_total fzero l4 with
  | inl h4 =>
    -- 0 negative eigenvalues
    have h3 : fzero ≤ᶠ l3 := OrderedField.le_trans h4 h34
    have h2 : fzero ≤ᶠ l2 := OrderedField.le_trans h3 h23
    have hn2 : negSq l2 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h2)]
    have hn3 : negSq l3 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h3)]
    have hn4 : negSq l4 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h4)]
    rw [hneg1, hn2, hn3, hn4, OrderedField.zero_add, OrderedField.zero_add]
    have hp2 : fzero ≤ᶠ posSq l2 := by simp only [posSq, if_pos h2]; exact sq_nonneg' l2
    have hp3 : fzero ≤ᶠ posSq l3 := by simp only [posSq, if_pos h3]; exact sq_nonneg' l3
    have hp4 : fzero ≤ᶠ posSq l4 := by simp only [posSq, if_pos h4]; exact sq_nonneg' l4
    rw [hpos1]
    exact add_nonneg' (add_nonneg' (sq_nonneg' l1) hp2) (add_nonneg' hp3 hp4)
  | inr h4le =>
    by_cases h40 : l4 = fzero
    · -- l4 = 0, same as 0 negative eigenvalues
      have h4 : fzero ≤ᶠ l4 := by rw [h40]; exact OrderedField.le_refl fzero
      have h3 : fzero ≤ᶠ l3 := OrderedField.le_trans h4 h34
      have h2 : fzero ≤ᶠ l2 := OrderedField.le_trans h3 h23
      have hn2 : negSq l2 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h2)]
      have hn3 : negSq l3 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h3)]
      have hn4 : negSq l4 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h4)]
      rw [hneg1, hn2, hn3, hn4, OrderedField.zero_add, OrderedField.zero_add]
      have hp2 : fzero ≤ᶠ posSq l2 := by simp only [posSq, if_pos h2]; exact sq_nonneg' l2
      have hp3 : fzero ≤ᶠ posSq l3 := by simp only [posSq, if_pos h3]; exact sq_nonneg' l3
      have hp4 : fzero ≤ᶠ posSq l4 := by simp only [posSq, if_pos h4]; exact sq_nonneg' l4
      rw [hpos1]
      exact add_nonneg' (add_nonneg' (sq_nonneg' l1) hp2) (add_nonneg' hp3 hp4)
    · have h4lt : l4 <ᶠ fzero := (OrderedField.lt_iff_le_not_le l4 fzero).mpr ⟨h4le, fun h => h40 (OrderedField.le_antisymm h4le h)⟩
      have hn4 : negSq l4 = l4 *ᶠ l4 := by simp only [negSq, if_pos h4lt]
      have hp4 : posSq l4 = fzero := by simp only [posSq, if_neg (not_le_of_lt' h4lt)]
      cases OrderedField.le_total fzero l3 with
      | inl h3 =>
        -- 1 negative eigenvalue (l4 < 0 ≤ l3 ≤ l2 ≤ l1): l4² ≤ l1²
        have h2 : fzero ≤ᶠ l2 := OrderedField.le_trans h3 h23
        have hn2 : negSq l2 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h2)]
        have hn3 : negSq l3 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h3)]
        rw [hneg1, hn2, hn3, hn4, hpos1, hp4, OrderedField.zero_add, OrderedField.zero_add, OrderedField.zero_add, add_zero']
        have hnl4_le : fneg l4 ≤ᶠ l1 := by
          apply le_of_sub_nonneg
          have h : l1 -ᶠ fneg l4 = l1 +ᶠ l4 := by change l1 +ᶠ fneg (fneg l4) = l1 +ᶠ l4; rw [neg_neg']
          rw [h]; exact hpf
        have hnl4_nn : fzero ≤ᶠ fneg l4 := neg_nonneg_of_nonpos h4le
        have hsq : l4 *ᶠ l4 ≤ᶠ l1 *ᶠ l1 := by
          rw [← neg_mul_neg' l4 l4]
          exact OrderedField.le_trans (mul_le_mul_of_nonneg_left' hnl4_le hnl4_nn)
            (mul_le_mul_of_nonneg_right' hnl4_le h1_nn)
        have hrest : fzero ≤ᶠ posSq l2 +ᶠ posSq l3 := by
          simp only [posSq, if_pos h2, if_pos h3]
          exact add_nonneg' (sq_nonneg' l2) (sq_nonneg' l3)
        have htot := add_le_add' hsq hrest
        rw [add_zero'] at htot
        rw [OrderedField.add_assoc]
        exact htot
      | inr h3le =>
        by_cases h30 : l3 = fzero
        · -- l3 = 0: still 1 negative eigenvalue (l4)
          have h3 : fzero ≤ᶠ l3 := by rw [h30]; exact OrderedField.le_refl fzero
          have h2 : fzero ≤ᶠ l2 := OrderedField.le_trans h3 h23
          have hn2 : negSq l2 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h2)]
          have hn3 : negSq l3 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h3)]
          rw [hneg1, hn2, hn3, hn4, hpos1, hp4, OrderedField.zero_add, OrderedField.zero_add, OrderedField.zero_add, add_zero']
          have hnl4_le : fneg l4 ≤ᶠ l1 := by
            apply le_of_sub_nonneg
            have h : l1 -ᶠ fneg l4 = l1 +ᶠ l4 := by change l1 +ᶠ fneg (fneg l4) = l1 +ᶠ l4; rw [neg_neg']
            rw [h]; exact hpf
          have hnl4_nn : fzero ≤ᶠ fneg l4 := neg_nonneg_of_nonpos h4le
          have hsq : l4 *ᶠ l4 ≤ᶠ l1 *ᶠ l1 := by
            rw [← neg_mul_neg' l4 l4]
            exact OrderedField.le_trans (mul_le_mul_of_nonneg_left' hnl4_le hnl4_nn)
              (mul_le_mul_of_nonneg_right' hnl4_le h1_nn)
          have hrest : fzero ≤ᶠ posSq l2 +ᶠ posSq l3 := by
            simp only [posSq, if_pos h2, if_pos h3]
            exact add_nonneg' (sq_nonneg' l2) (sq_nonneg' l3)
          have htot := add_le_add' hsq hrest
          rw [add_zero'] at htot
          rw [OrderedField.add_assoc]
          exact htot
        · have h3lt : l3 <ᶠ fzero := (OrderedField.lt_iff_le_not_le l3 fzero).mpr ⟨h3le, fun h => h30 (OrderedField.le_antisymm h3le h)⟩
          have hn3 : negSq l3 = l3 *ᶠ l3 := by simp only [negSq, if_pos h3lt]
          have hp3 : posSq l3 = fzero := by simp only [posSq, if_neg (not_le_of_lt' h3lt)]
          cases OrderedField.le_total fzero l2 with
          | inl h2 =>
            -- 2 negative eigenvalues (l4 ≤ l3 < 0 ≤ l2 ≤ l1): use sq_pair_bound!
            have hn2 : negSq l2 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h2)]
            have hp2 : posSq l2 = l2 *ᶠ l2 := by simp only [posSq, if_pos h2]
            rw [hneg1, hn2, hn3, hn4, hpos1, hp2, hp3, hp4,
                OrderedField.zero_add, OrderedField.zero_add, add_zero']
            have hnl4_le : fneg l4 ≤ᶠ l1 := by
              apply le_of_sub_nonneg
              have h : l1 -ᶠ fneg l4 = l1 +ᶠ l4 := by change l1 +ᶠ fneg (fneg l4) = l1 +ᶠ l4; rw [neg_neg']
              rw [h]; exact hpf
            have hcd : fneg l3 ≤ᶠ fneg l4 := neg_le_neg' h34
            have hd0 : fzero ≤ᶠ fneg l3 := neg_nonneg_of_nonpos h3le
            have hsum : fneg l4 +ᶠ fneg l3 ≤ᶠ l1 +ᶠ l2 := by
              apply le_of_sub_nonneg
              have h : (l1 +ᶠ l2) -ᶠ (fneg l4 +ᶠ fneg l3) = (l1 +ᶠ l2) +ᶠ (l3 +ᶠ l4) := by
                rw [neg_add_distrib, neg_neg', neg_neg', OrderedField.add_comm l4 l3]
              rw [h]; exact htr
            have hpb := sq_pair_bound hnl4_le hcd hd0 h2 hsum
            rw [neg_mul_neg', neg_mul_neg', OrderedField.add_comm (l4 *ᶠ l4) (l3 *ᶠ l3)] at hpb
            exact hpb
          | inr h2le =>
            by_cases h20 : l2 = fzero
            · -- l2 = 0: 2 negative eigenvalues with l2 = 0
              have h2 : fzero ≤ᶠ l2 := by rw [h20]; exact OrderedField.le_refl fzero
              have hn2 : negSq l2 = fzero := by simp only [negSq, if_neg (fun h => not_le_of_lt' h h2)]
              have hp2 : posSq l2 = l2 *ᶠ l2 := by simp only [posSq, if_pos h2]
              rw [hneg1, hn2, hn3, hn4, hpos1, hp2, hp3, hp4,
                  OrderedField.zero_add, OrderedField.zero_add, add_zero']
              have hnl4_le : fneg l4 ≤ᶠ l1 := by
                apply le_of_sub_nonneg
                have h : l1 -ᶠ fneg l4 = l1 +ᶠ l4 := by change l1 +ᶠ fneg (fneg l4) = l1 +ᶠ l4; rw [neg_neg']
                rw [h]; exact hpf
              have hcd : fneg l3 ≤ᶠ fneg l4 := neg_le_neg' h34
              have hd0 : fzero ≤ᶠ fneg l3 := neg_nonneg_of_nonpos h3le
              have hsum : fneg l4 +ᶠ fneg l3 ≤ᶠ l1 +ᶠ l2 := by
                apply le_of_sub_nonneg
                have h : (l1 +ᶠ l2) -ᶠ (fneg l4 +ᶠ fneg l3) = (l1 +ᶠ l2) +ᶠ (l3 +ᶠ l4) := by
                  rw [neg_add_distrib, neg_neg', neg_neg', OrderedField.add_comm l4 l3]
                rw [h]; exact htr
              have hpb := sq_pair_bound hnl4_le hcd hd0 h2 hsum
              rw [neg_mul_neg', neg_mul_neg', OrderedField.add_comm (l4 *ᶠ l4) (l3 *ᶠ l3)] at hpb
              exact hpb
            · -- 3 negative eigenvalues (l4 ≤ l3 ≤ l2 < 0 ≤ l1): use sq_triple_le_sq_sum!
              have h2lt : l2 <ᶠ fzero := (OrderedField.lt_iff_le_not_le l2 fzero).mpr ⟨h2le, fun h => h20 (OrderedField.le_antisymm h2le h)⟩
              have hn2 : negSq l2 = l2 *ᶠ l2 := by simp only [negSq, if_pos h2lt]
              have hp2 : posSq l2 = fzero := by simp only [posSq, if_neg (not_le_of_lt' h2lt)]
              rw [hneg1, hn2, hn3, hn4, hpos1, hp2, hp3, hp4,
                  OrderedField.zero_add, add_zero', OrderedField.zero_add, add_zero']
              have hsum : (fneg l2 +ᶠ fneg l3) +ᶠ fneg l4 ≤ᶠ l1 := by
                apply le_of_sub_nonneg
                have h : l1 -ᶠ ((fneg l2 +ᶠ fneg l3) +ᶠ fneg l4) = (l1 +ᶠ l2) +ᶠ (l3 +ᶠ l4) := by
                  rw [neg_add_distrib, neg_add_distrib, neg_neg', neg_neg', neg_neg',
                      OrderedField.add_assoc l1 l2, OrderedField.add_assoc l2 l3 l4,
                      ← OrderedField.add_assoc l1 l2 (l3 +ᶠ l4)]
                rw [h]; exact htr
              have htrp := sq_triple_le_sq_sum
                (neg_nonneg_of_nonpos h2le) (neg_nonneg_of_nonpos h3le) (neg_nonneg_of_nonpos h4le) hsum
              rw [neg_mul_neg', neg_mul_neg', neg_mul_neg', OrderedField.add_assoc] at htrp
              exact htrp

/-! ## Part 5: Explicit Attainment Witness for `n = 4` (`θ = 3π/4`) -/

/-- Explicit `4 × 4` rank-1 PSD matrix `P₄ = (1, -1, 0, 0)ᵀ (1, -1, 0, 0)`. -/
def v4 : Fin 4 → F := fun i =>
  match i.val with
  | 0 => fone
  | 1 => fneg fone
  | _ => fzero

def P4 : SymMat F 4 := SymMat.rank1 fone v4

/-- Explicit `4 × 4` nonnegative matrix `N₄ = E_{01} + E_{10}`. -/
def N4 : SymMat F 4 :=
  ⟨fun i j =>
    match i.val, j.val with
    | 0, 1 => fone
    | 1, 0 => fone
    | _, _ => fzero,
   fun i j => by
     cases i with | mk iv hi =>
     cases j with | mk jv hj =>
     match iv, jv with
     | 0, 0 => rfl
     | 0, 1 => rfl
     | 0, _ + 2 => rfl
     | 1, 0 => rfl
     | 1, 1 => rfl
     | 1, _ + 2 => rfl
     | _ + 2, 0 => rfl
     | _ + 2, 1 => rfl
     | _ + 2, _ + 2 => rfl⟩

theorem finSum_4 (f : Fin 4 → F) :
    finSum f = f ⟨0, by decide⟩ +ᶠ (f ⟨1, by decide⟩ +ᶠ (f ⟨2, by decide⟩ +ᶠ f ⟨3, by decide⟩)) := by
  change f ⟨0, by decide⟩ +ᶠ (f ⟨1, by decide⟩ +ᶠ (f ⟨2, by decide⟩ +ᶠ (f ⟨3, by decide⟩ +ᶠ fzero))) = _
  rw [add_zero']

theorem P4_isPSD : SymMat.IsPSD (P4 (F := F)) := by
  intro x
  unfold SymMat.quadForm P4 SymMat.rank1
  have h : finSum (fun i : Fin 4 => finSum (fun j : Fin 4 => x i *ᶠ ((fone *ᶠ (v4 i *ᶠ v4 j)) *ᶠ x j))) =
      (x ⟨0, by decide⟩ -ᶠ x ⟨1, by decide⟩) *ᶠ (x ⟨0, by decide⟩ -ᶠ x ⟨1, by decide⟩) := by
    rw [finSum_4]
    simp only [finSum_4, v4, OrderedField.one_mul, mul_one', mul_neg', neg_mul', neg_mul_neg',
               neg_neg', neg_zero', zero_mul', mul_zero', OrderedField.zero_add, add_zero']
    rw [OrderedField.left_distrib (x ⟨0, by decide⟩ -ᶠ x ⟨1, by decide⟩),
        right_distrib' (x ⟨0, by decide⟩) (fneg (x ⟨1, by decide⟩)),
        right_distrib' (x ⟨0, by decide⟩) (fneg (x ⟨1, by decide⟩)),
        mul_neg', neg_mul', neg_mul_neg',
        OrderedField.mul_comm (x ⟨1, by decide⟩) (x ⟨0, by decide⟩)]
  rw [h]
  exact sq_nonneg' _

theorem N4_isNonneg : SymMat.IsNonneg (N4 (F := F)) := by
  intro i j
  cases i with | mk iv hi =>
  cases j with | mk jv hj =>
  match iv, jv with
  | 0, 1 => exact zero_le_one'
  | 1, 0 => exact zero_le_one'
  | 0, 0 => exact OrderedField.le_refl fzero
  | 0, _ + 2 => exact OrderedField.le_refl fzero
  | 1, 1 => exact OrderedField.le_refl fzero
  | 1, _ + 2 => exact OrderedField.le_refl fzero
  | _ + 2, _ => exact OrderedField.le_refl fzero

/-- Exact attainment of `3π/4` in `PSD_4 × N_4 ⊆ SPN_4 × SPN_4`:
`⟨P₄, N₄⟩ = -2 < 0` and `2 ⟨P₄, N₄⟩² = ‖P₄‖_F² ‖N₄‖_F²` (both equal `8`). -/
theorem spn4_attains_3pi4 :
    SymMat.IsPSD (P4 (F := F)) ∧
    SymMat.IsNonneg (N4 (F := F)) ∧
    flt (SymMat.frobIP (P4 (F := F)) (N4 (F := F))) fzero ∧
    fmul ftwo (fmul (SymMat.frobIP (P4 (F := F)) (N4 (F := F))) (SymMat.frobIP (P4 (F := F)) (N4 (F := F)))) =
      fmul (SymMat.frobIP (P4 (F := F)) (P4 (F := F))) (SymMat.frobIP (N4 (F := F)) (N4 (F := F))) := by
  have hip : SymMat.frobIP (P4 (F := F)) (N4 (F := F)) = fneg ftwo := by
    unfold SymMat.frobIP P4 N4 SymMat.rank1
    rw [finSum_4]
    simp only [finSum_4, v4, OrderedField.one_mul, mul_one', mul_neg', neg_mul', neg_mul_neg',
               neg_neg', neg_zero', zero_mul', mul_zero', OrderedField.zero_add, add_zero']
    exact (neg_add_distrib (fone : F) fone).symm
  have hpp : SymMat.frobIP (P4 (F := F)) (P4 (F := F)) = ftwo +ᶠ ftwo := by
    unfold SymMat.frobIP P4 SymMat.rank1
    rw [finSum_4]
    simp only [finSum_4, v4, OrderedField.one_mul, mul_one', mul_neg', neg_mul', neg_mul_neg',
               neg_neg', neg_zero', zero_mul', mul_zero', OrderedField.zero_add, add_zero']
  have hnn : SymMat.frobIP (N4 (F := F)) (N4 (F := F)) = ftwo := by
    unfold SymMat.frobIP N4
    rw [finSum_4]
    simp only [finSum_4, OrderedField.one_mul, mul_one', zero_mul', mul_zero',
               OrderedField.zero_add, add_zero']
  refine ⟨P4_isPSD, N4_isNonneg, ?_, ?_⟩
  · rw [hip]
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨?_, fun h => ?_⟩
    · have h1 := neg_le_neg' (le_of_lt' (zero_lt_two' (F := F)))
      rw [neg_zero'] at h1
      exact h1
    · have h1 := add_le_add_right' h ftwo
      rw [OrderedField.zero_add, neg_add'] at h1
      exact not_le_of_lt' zero_lt_two' h1
  · rw [hip, hpp, hnn, neg_mul_neg', two_mul_eq_add_self ftwo, OrderedField.mul_comm ftwo (ftwo +ᶠ ftwo)]

end FieldOps

end MaximalAngleSPN

#print axioms MaximalAngleSPN.cone_sum_maximal_angle_bilinear
#print axioms MaximalAngleSPN.cone_sum_maximal_angle_sq
#print axioms MaximalAngleSPN.SymMat.psd_acute
#print axioms MaximalAngleSPN.SymMat.spn_maximal_angle_eq_cross
#print axioms MaximalAngleSPN.four_eigenvalue_bound
#print axioms MaximalAngleSPN.spn4_attains_3pi4
