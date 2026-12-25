/-
  Resolution of Problem 1 from P. Erdos and A. Sarkozy,
  "Some solved and unsolved problems in combinatorial number theory, II",
  Colloquium Mathematicum, Vol. LXV (1993), Fasc. 2, pp. 201-211.

  Problem 1 asks:
    1. Does there exist eps > 0 and an infinite sequence of points P_1, P_2, ...
       in the plane such that ||A(P_i, P_j, P_k)|| > eps for all 1 <= i < j < k,
       where A(P, Q, R) is the area of triangle PQR and ||x|| = min(x - floor(x), floor(x) + 1 - x)?
    2. For eps > 0 and N -> infinity, estimate the maximal number t = t(eps, N)
       of points P_1, ..., P_t in a circle of radius N with ||A(P_i, P_j, P_k)|| > eps
       for all 1 <= i < j < k <= t.

  Main results formalized completely from scratch (Init-only, zero external imports):
    * Affirmative resolution of Part 1 for EVERY eps < 1/2 (sharp, since ||x|| <= 1/2 always):
      For any odd integer M >= 3, the explicit rational hyperbola sequence
      P_k = (M^k, M^{-(k+1)}) satisfies
        ||A(P_i, P_j, P_k)|| >= 1/2 - (2M - 1) / (2 M^3) > 1/2 - 1 / M^2
      for all i < j < k.
    * Sharpness: ||x|| <= 1/2 for all x, so no triple satisfies ||A(P, Q, R)|| > 1/2.
    * Quantitative lower bound on t(eps, N):
      For any odd M >= 3 and r >= 1, the 2r + 1 points {(0, 0)} union {(M^{k-r}, M^{r-k-1}) : 0 <= k < 2r}
      lie inside the circle of radius M^r and satisfy ||A(P_i, P_j, P_k)|| >= 1/2 - (2M - 1)/(2 M^3)
      for all i < j < k.
    * Quantitative upper bound on t(eps, N):
      For any N >= 0, eps > 0, t >= 3, and any t points in the circle of radius N with
      ||A(P_i, P_j, P_k)|| > eps for all i < j < k, we have (t - 2) * eps < 4 * N^2.
-/

namespace ErdosSarkozyProblem1

/-! ## 1. Exact Rational Arithmetic -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by omega⟩

def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1
def half : RatQ := ⟨1, 2, by omega⟩

def add (p q : RatQ) : RatQ :=
  ⟨p.num * (q.den : Int) + q.num * (p.den : Int), p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def neg (p : RatQ) : RatQ :=
  ⟨-p.num, p.den, p.den_pos⟩

def sub (p q : RatQ) : RatQ :=
  add p (neg q)

def mul (p q : RatQ) : RatQ :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def absQ (p : RatQ) : RatQ :=
  ⟨(p.num.natAbs : Int), p.den, p.den_pos⟩

def le (p q : RatQ) : Prop :=
  p.num * (q.den : Int) ≤ q.num * (p.den : Int)

def lt (p q : RatQ) : Prop :=
  p.num * (q.den : Int) < q.num * (p.den : Int)

def eqv (p q : RatQ) : Prop :=
  p.num * (q.den : Int) = q.num * (p.den : Int)

def minQ (p q : RatQ) : RatQ :=
  if p.num * (q.den : Int) ≤ q.num * (p.den : Int) then p else q

def floorQ (q : RatQ) : Int :=
  Int.fdiv q.num (q.den : Int)

def distToInt (q : RatQ) : RatQ :=
  minQ (sub q (ofInt (floorQ q))) (sub (ofInt (floorQ q + 1)) q)

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

theorem den_int_pos (q : RatQ) : (0 : Int) < (q.den : Int) :=
  Int.natCast_pos.mpr q.den_pos

theorem le_refl (p : RatQ) : p ≤ p := Int.le_refl _

theorem le_trans {p q r : RatQ} (hpq : p ≤ q) (hqr : q ≤ r) : p ≤ r := by
  have h1 : p.num * (q.den : Int) * (r.den : Int) ≤ q.num * (p.den : Int) * (r.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hpq (Int.le_of_lt (den_int_pos r))
  have h2 : q.num * (r.den : Int) * (p.den : Int) ≤ r.num * (q.den : Int) * (p.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hqr (Int.le_of_lt (den_int_pos p))
  have h4 : p.num * (r.den : Int) * (q.den : Int) ≤ r.num * (p.den : Int) * (q.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right h4 (den_int_pos q)

theorem lt_of_le_of_lt {p q r : RatQ} (hpq : p ≤ q) (hqr : q < r) : p < r := by
  have h1 : p.num * (q.den : Int) * (r.den : Int) ≤ q.num * (p.den : Int) * (r.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hpq (Int.le_of_lt (den_int_pos r))
  have h2 : q.num * (r.den : Int) * (p.den : Int) < r.num * (q.den : Int) * (p.den : Int) :=
    Int.mul_lt_mul_of_pos_right hqr (den_int_pos p)
  have h4 : p.num * (r.den : Int) * (q.den : Int) < r.num * (p.den : Int) * (q.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt (den_int_pos q))

theorem lt_of_lt_of_le {p q r : RatQ} (hpq : p < q) (hqr : q ≤ r) : p < r := by
  have h1 : p.num * (q.den : Int) * (r.den : Int) < q.num * (p.den : Int) * (r.den : Int) :=
    Int.mul_lt_mul_of_pos_right hpq (den_int_pos r)
  have h2 : q.num * (r.den : Int) * (p.den : Int) ≤ r.num * (q.den : Int) * (p.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hqr (Int.le_of_lt (den_int_pos p))
  have h4 : p.num * (r.den : Int) * (q.den : Int) < r.num * (p.den : Int) * (q.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h4 (Int.le_of_lt (den_int_pos q))

theorem le_of_lt {p q : RatQ} (h : p < q) : p ≤ q := Int.le_of_lt h
theorem le_of_eqv {p q : RatQ} (h : eqv p q) : p ≤ q := Int.le_of_eq h
theorem eqv_symm {p q : RatQ} (h : eqv p q) : eqv q p := h.symm

theorem eqv_trans {p q r : RatQ} (hpq : eqv p q) (hqr : eqv q r) : eqv p r :=
  Int.le_antisymm (le_trans (le_of_eqv hpq) (le_of_eqv hqr))
                  (le_trans (le_of_eqv hqr.symm) (le_of_eqv hpq.symm))

theorem eqv_absQ_neg (p : RatQ) : eqv (absQ (-p)) (absQ p) := by
  show ((-p.num).natAbs : Int) * (p.den : Int) = (p.num.natAbs : Int) * (p.den : Int)
  rw [Int.natAbs_neg]

theorem eqv_absQ_of_eqv {p q : RatQ} (h : eqv p q) : eqv (absQ p) (absQ q) := by
  show (p.num.natAbs : Int) * (q.den : Int) = (q.num.natAbs : Int) * (p.den : Int)
  have h1 : (p.num * (q.den : Int)).natAbs = (q.num * (p.den : Int)).natAbs := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  exact Int.ofNat.injEq _ _ |>.mpr h1

theorem eqv_mul_right {p q r : RatQ} (h : eqv p q) : eqv (p * r) (q * r) := by
  unfold eqv at h
  show (p.num * r.num) * ((q.den * r.den : Nat) : Int) = (q.num * r.num) * ((p.den * r.den : Nat) : Int)
  simp only [Int.natCast_mul]
  grind

theorem floorQ_le (q : RatQ) : ofInt (floorQ q) ≤ q := by
  show floorQ q * (q.den : Int) ≤ q.num * 1
  rw [Int.mul_one]
  unfold floorQ
  have hmod : 0 ≤ Int.fmod q.num (q.den : Int) := Int.fmod_nonneg_of_pos q.num (den_int_pos q)
  have hdiv : (q.den : Int) * Int.fdiv q.num (q.den : Int) + Int.fmod q.num (q.den : Int) = q.num :=
    Int.mul_fdiv_add_fmod q.num (q.den : Int)
  grind

theorem lt_floorQ_add_one (q : RatQ) : q < ofInt (floorQ q + 1) := by
  show q.num * 1 < (floorQ q + 1) * (q.den : Int)
  rw [Int.mul_one]
  unfold floorQ
  have hmod : Int.fmod q.num (q.den : Int) < (q.den : Int) := Int.fmod_lt_of_pos q.num (den_int_pos q)
  have hdiv : (q.den : Int) * Int.fdiv q.num (q.den : Int) + Int.fmod q.num (q.den : Int) = q.num :=
    Int.mul_fdiv_add_fmod q.num (q.den : Int)
  grind

theorem floorQ_eq_of_bounds (q : RatQ) (m : Int) (hlo : ofInt m ≤ q) (hhi : q < ofInt (m + 1)) :
    floorQ q = m := by
  have h1 : ofInt (floorQ q) < ofInt (m + 1) := lt_of_le_of_lt (floorQ_le q) hhi
  have h2 : ofInt m < ofInt (floorQ q + 1) := lt_of_le_of_lt hlo (lt_floorQ_add_one q)
  change floorQ q * 1 < (m + 1) * 1 at h1
  change m * 1 < (floorQ q + 1) * 1 at h2
  omega

theorem eqv_distToInt_of_eqv {p q : RatQ} (h : eqv p q) : eqv (distToInt p) (distToInt q) := by
  have hfl : floorQ p = floorQ q := by
    have h1 : ofInt (floorQ p) < ofInt (floorQ q + 1) :=
      lt_of_le_of_lt (le_trans (floorQ_le p) (le_of_eqv h)) (lt_floorQ_add_one q)
    have h2 : ofInt (floorQ q) < ofInt (floorQ p + 1) :=
      lt_of_le_of_lt (le_trans (floorQ_le q) (le_of_eqv h.symm)) (lt_floorQ_add_one p)
    change floorQ p * 1 < (floorQ q + 1) * 1 at h1
    change floorQ q * 1 < (floorQ p + 1) * 1 at h2
    omega
  have hsub1 : eqv (sub p (ofInt (floorQ p))) (sub q (ofInt (floorQ q))) := by
    rw [hfl]
    show (p.num * 1 + -floorQ q * (p.den : Int)) * ((q.den * 1 : Nat) : Int) =
         (q.num * 1 + -floorQ q * (q.den : Int)) * ((p.den * 1 : Nat) : Int)
    simp only [Nat.mul_one]
    change p.num * (q.den : Int) = q.num * (p.den : Int) at h
    grind
  have hsub2 : eqv (sub (ofInt (floorQ p + 1)) p) (sub (ofInt (floorQ q + 1)) q) := by
    rw [hfl]
    show ((floorQ q + 1) * (p.den : Int) + -p.num * 1) * ((1 * q.den : Nat) : Int) =
         ((floorQ q + 1) * (q.den : Int) + -q.num * 1) * ((1 * p.den : Nat) : Int)
    simp only [Nat.one_mul]
    change p.num * (q.den : Int) = q.num * (p.den : Int) at h
    grind
  unfold distToInt minQ
  split <;> split
  · exact hsub1
  · rename_i h1 h2
    have h2' : sub (ofInt (floorQ q + 1)) q ≤ sub q (ofInt (floorQ q)) :=
      Int.le_of_lt (Int.lt_of_not_ge h2)
    exact Int.le_antisymm (le_trans h1 (le_of_eqv hsub2)) (le_trans h2' (le_of_eqv hsub1.symm))
  · rename_i h1 h2
    have h1' : sub (ofInt (floorQ p + 1)) p ≤ sub p (ofInt (floorQ p)) :=
      Int.le_of_lt (Int.lt_of_not_ge h1)
    exact Int.le_antisymm (le_trans h1' (le_of_eqv hsub1)) (le_trans h2 (le_of_eqv hsub2.symm))
  · exact hsub2

theorem le_minQ_iff (a b c : RatQ) : a ≤ minQ b c ↔ a ≤ b ∧ a ≤ c := by
  unfold minQ
  split
  · rename_i hbc
    exact ⟨fun hab => ⟨hab, le_trans hab hbc⟩, fun ⟨hab, _⟩ => hab⟩
  · rename_i hbc
    have hcb : c ≤ b := Int.le_of_lt (Int.lt_of_not_ge hbc)
    exact ⟨fun hac => ⟨le_trans hac hcb, hac⟩, fun ⟨_, hac⟩ => hac⟩

theorem minQ_le_left (a b : RatQ) : minQ a b ≤ a := by
  unfold minQ
  split
  · exact le_refl a
  · rename_i h; exact Int.le_of_lt (Int.lt_of_not_ge h)

theorem minQ_le_right (a b : RatQ) : minQ a b ≤ b := by
  unfold minQ
  split
  · rename_i h; exact h
  · exact le_refl b

/-- Sharpness: for every rational q, ||q|| <= 1/2. -/
theorem distToInt_le_half (q : RatQ) : distToInt q ≤ half := by
  unfold distToInt
  let m := floorQ q
  have h1 : (sub q (ofInt m)).num * 2 ≤ 1 * ((sub q (ofInt m)).den : Int) ∨
            (sub (ofInt (m + 1)) q).num * 2 ≤ 1 * ((sub (ofInt (m + 1)) q).den : Int) := by
    simp only [sub, add, neg, ofInt, Nat.mul_one, Nat.one_mul]
    grind
  cases h1 with
  | inl hl => exact le_trans (minQ_le_left _ _) hl
  | inr hr => exact le_trans (minQ_le_right _ _) hr

theorem distToInt_le_self_of_nonneg (q : RatQ) (hq : zero ≤ q) : distToInt q ≤ q := by
  have hf_nonneg : 0 ≤ floorQ q := by
    have h2 : ofInt 0 < ofInt (floorQ q + 1) := lt_of_le_of_lt hq (lt_floorQ_add_one q)
    change 0 * 1 < (floorQ q + 1) * 1 at h2; omega
  have hsub : sub q (ofInt (floorQ q)) ≤ q := by
    show (q.num * 1 + -floorQ q * (q.den : Int)) * (q.den : Int) ≤ q.num * ((q.den * 1 : Nat) : Int)
    simp only [Int.mul_one, Nat.mul_one, Int.neg_mul]
    have hmul : 0 ≤ floorQ q * (q.den : Int) := Int.mul_nonneg hf_nonneg (Int.le_of_lt (den_int_pos q))
    have hle : q.num + -(floorQ q * (q.den : Int)) ≤ q.num := by omega
    exact Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (den_int_pos q))
  exact le_trans (minQ_le_left _ _) hsub

/-- Key criterion for bounding ||q|| from below:
    if m + delta <= q <= m + 1 - delta with 0 < delta, then delta <= ||q||. -/
theorem distToInt_ge_of_sandwich (q d : RatQ) (m : Int)
    (hd : zero < d)
    (hlo : ofInt m + d ≤ q)
    (hhi : q ≤ ofInt (m + 1) - d) :
    d ≤ distToInt q := by
  have hd_num : 0 < d.num := by
    change 0 * (d.den : Int) < d.num * 1 at hd; omega
  have hlo_m : ofInt m ≤ q := by
    have hm : ofInt m ≤ ofInt m + d := by
      show m * ((1 * d.den : Nat) : Int) ≤ (m * (d.den : Int) + d.num * 1) * 1
      simp only [Nat.one_mul, Int.mul_one]; omega
    exact le_trans hm hlo
  have hhi_m : q < ofInt (m + 1) := by
    have hm : ofInt (m + 1) - d < ofInt (m + 1) := by
      show ((m + 1) * (d.den : Int) + -d.num * 1) * 1 < (m + 1) * ((1 * d.den : Nat) : Int)
      simp only [Nat.one_mul, Int.mul_one]; omega
    exact lt_of_le_of_lt hhi hm
  have hfl : floorQ q = m := floorQ_eq_of_bounds q m hlo_m hhi_m
  rw [distToInt, hfl, le_minQ_iff]
  change (m * (d.den : Int) + d.num * 1) * (q.den : Int) ≤ q.num * ((1 * d.den : Nat) : Int) at hlo
  change q.num * ((1 * d.den : Nat) : Int) ≤ ((m + 1) * (d.den : Int) + -d.num * 1) * (q.den : Int) at hhi
  simp only [Nat.one_mul] at hlo hhi
  constructor
  · show d.num * ((q.den * 1 : Nat) : Int) ≤ (q.num * 1 + -m * (q.den : Int)) * (d.den : Int)
    simp only [Nat.mul_one]; grind
  · show d.num * ((1 * q.den : Nat) : Int) ≤ ((m + 1) * (q.den : Int) + -q.num * 1) * (d.den : Int)
    simp only [Nat.one_mul]; grind

theorem mul_le_mul_of_nonneg_right {p q r : RatQ} (hpq : p ≤ q) (hr : zero ≤ r) : p * r ≤ q * r := by
  have hrnum : 0 ≤ r.num := by change 0 * (r.den : Int) ≤ r.num * 1 at hr; omega
  show (p.num * r.num) * ((q.den * r.den : Nat) : Int) ≤ (q.num * r.num) * ((p.den * r.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h := Int.mul_le_mul_of_nonneg_right hpq (Int.mul_nonneg hrnum (Int.natCast_nonneg r.den))
  grind

theorem mul_lt_mul_of_pos_left {p q r : RatQ} (hpq : p < q) (hr : zero < r) : r * p < r * q := by
  have hrnum : 0 < r.num := by change 0 * (r.den : Int) < r.num * 1 at hr; omega
  show (r.num * p.num) * ((r.den * q.den : Nat) : Int) < (r.num * q.num) * ((r.den * p.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h := Int.mul_lt_mul_of_pos_right hpq (Int.mul_pos hrnum (den_int_pos r))
  grind

theorem mul_le_mul_of_nonneg_left {p q r : RatQ} (hpq : p ≤ q) (hr : zero ≤ r) : r * p ≤ r * q := by
  have hrnum : 0 ≤ r.num := by change 0 * (r.den : Int) ≤ r.num * 1 at hr; omega
  show (r.num * p.num) * ((r.den * q.den : Nat) : Int) ≤ (r.num * q.num) * ((r.den * p.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h := Int.mul_le_mul_of_nonneg_right hpq (Int.mul_nonneg hrnum (Int.natCast_nonneg r.den))
  grind

theorem add_le_add {a b c d : RatQ} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (Int.natCast_nonneg c.den) (Int.natCast_nonneg d.den))
  have h2 := Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg b.den))
  grind

theorem add_lt_add {a b c d : RatQ} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) <
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h1 := Int.mul_lt_mul_of_pos_right hab (Int.mul_pos (den_int_pos c) (den_int_pos d))
  have h2 := Int.mul_lt_mul_of_pos_right hcd (Int.mul_pos (den_int_pos a) (den_int_pos b))
  grind

end RatQ

/-! ## 2. Planar Points and Triangle Areas -/

abbrev Point := RatQ × RatQ

def signedArea2 (P Q R : Point) : RatQ :=
  (Q.1 - P.1) * (R.2 - P.2) - (R.1 - P.1) * (Q.2 - P.2)

def triangleArea (P Q R : Point) : RatQ :=
  RatQ.absQ (signedArea2 P Q R) * RatQ.half

def inDisk (N : RatQ) (P : Point) : Prop :=
  P.1 * P.1 + P.2 * P.2 ≤ N * N

theorem triangleArea_nonneg (P Q R : Point) : RatQ.zero ≤ triangleArea P Q R := by
  show 0 * (((signedArea2 P Q R).den * 2 : Nat) : Int) ≤ (((signedArea2 P Q R).num.natAbs : Int) * 1) * 1
  simp only [Int.zero_mul, Int.mul_one]
  exact Int.natCast_nonneg _

/-- Sharpness of Problem 1: for eps >= 1/2, no three points satisfy ||A(P, Q, R)|| > eps. -/
theorem problem1_sharpness (eps : RatQ) (heps : RatQ.half ≤ eps) (P Q R : Point) :
    ¬ (eps < RatQ.distToInt (triangleArea P Q R)) := by
  intro hlt
  have h1 : RatQ.half < RatQ.distToInt (triangleArea P Q R) := RatQ.lt_of_le_of_lt heps hlt
  have h2 : RatQ.distToInt (triangleArea P Q R) ≤ RatQ.half := RatQ.distToInt_le_half _
  exact Int.lt_irrefl _ (RatQ.lt_of_lt_of_le h1 h2)

/-! ## 3. Algebraic Lemmas for Powers of Odd Integers M >= 3 -/

theorem odd_pow (M : Nat) (hodd : M % 2 = 1) (n : Nat) : M ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hodd]

theorem pow_pos_of_ge3 (M : Nat) (hM : 3 ≤ M) (n : Nat) : 0 < M ^ n :=
  Nat.pow_pos (by omega)

theorem err_upper_nat (M A B : Nat) (hM : 3 ≤ M) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    M * A + M * B - 1 ≤ (2 * M - 1) * (A * B) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
  have h_lhs : (m + 3) * (a + 1) + (m + 3) * (b + 1) - 1 =
      (m + 3) * a + (m + 3) * b + 2 * m + 5 := by grind
  have h_rhs : (2 * (m + 3) - 1) * ((a + 1) * (b + 1)) =
      (2 * m + 5) * (a * b) + (2 * m + 5) * a + (2 * m + 5) * b + (2 * m + 5) := by grind
  have ha : (m + 3) * a ≤ (2 * m + 5) * a := Nat.mul_le_mul_right a (by omega)
  have hb : (m + 3) * b ≤ (2 * m + 5) * b := Nat.mul_le_mul_right b (by omega)
  omega

theorem hyperbola_det_int (M A B : Int) :
    (M * A - 1) * (1 - M * M * A * B) - (M * M * A * B - 1) * (M * B - M * M * A * B) =
    (M * A * B - A - B) * (M * M * M * A * B) + (M * A + M * B - 1) := by
  grind

/-- Scaled hyperbola points P_k = (M^k / S, S / M^(k+1)). -/
def scaledHyperbolaPoint (M S k : Nat) (hM : 0 < M) (hS : 0 < S) : Point :=
  (⟨((M ^ k : Nat) : Int), S, hS⟩, ⟨(S : Int), M ^ (k + 1), Nat.pow_pos hM⟩)

def marginBound (M : Nat) (hM : 0 < M) : RatQ :=
  ⟨((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1, 2 * M ^ 3, Nat.mul_pos (by omega) (Nat.pow_pos hM)⟩

theorem marginBound_pos (M : Nat) (hM : 3 ≤ M) : RatQ.zero < marginBound M (by omega) := by
  show 0 * ((2 * M ^ 3 : Nat) : Int) < (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1) * 1
  have h1 : 9 ≤ M * M := Nat.mul_le_mul hM hM
  have h2 : M ^ 3 = M * (M * M) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have h3 : 9 * M ≤ M ^ 3 := by
    rw [h2, Nat.mul_comm 9 M]
    exact Nat.mul_le_mul_left M h1
  omega

theorem scaledHyperbola_signedArea2_eq (M S i j k : Nat) (hM : 3 ≤ M) (hS : 0 < S)
    (hij : i < j) (hjk : j < k) :
    let u := j - i
    let v := k - j
    let A : Int := ((M ^ (u - 1) : Nat) : Int)
    let B : Int := ((M ^ (v - 1) : Nat) : Int)
    let K : Int := (M : Int) * A * B - A - B
    let E : Int := (M : Int) * A + (M : Int) * B - 1
    let D : Nat := M ^ (u + v + 1)
    RatQ.eqv
      (signedArea2 (scaledHyperbolaPoint M S i (by omega) hS)
                   (scaledHyperbolaPoint M S j (by omega) hS)
                   (scaledHyperbolaPoint M S k (by omega) hS))
      ⟨K * (D : Int) + E, D, Nat.pow_pos (by omega)⟩ := by
  intro u v A B K E D
  have hj : j = i + u := by omega
  have hk : k = i + u + v := by omega
  let Mi : Int := ((M ^ i : Nat) : Int)
  let Mi1 : Int := ((M ^ (i + 1) : Nat) : Int)
  have hMi1 : Mi1 = (M : Int) * Mi := by
    have h : M ^ (i + 1) = M * M ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    have h' : ((M ^ (i + 1) : Nat) : Int) = ((M * M ^ i : Nat) : Int) := congrArg Nat.cast h
    rw [Int.natCast_mul] at h'; exact h'
  have hMu : ((M ^ u : Nat) : Int) = (M : Int) * A := by
    have h : M ^ u = M * M ^ (u - 1) := by
      have hu : u = (u - 1) + 1 := by omega
      conv => lhs; rw [hu, Nat.pow_succ, Nat.mul_comm]
    have h' : ((M ^ u : Nat) : Int) = ((M * M ^ (u - 1) : Nat) : Int) := congrArg Nat.cast h
    rw [Int.natCast_mul] at h'; exact h'
  have hMv : ((M ^ v : Nat) : Int) = (M : Int) * B := by
    have h : M ^ v = M * M ^ (v - 1) := by
      have hv : v = (v - 1) + 1 := by omega
      conv => lhs; rw [hv, Nat.pow_succ, Nat.mul_comm]
    have h' : ((M ^ v : Nat) : Int) = ((M * M ^ (v - 1) : Nat) : Int) := congrArg Nat.cast h
    rw [Int.natCast_mul] at h'; exact h'
  have hMuv : ((M ^ (u + v) : Nat) : Int) = (M : Int) * (M : Int) * A * B := by
    rw [Nat.pow_add, Int.natCast_mul, hMu, hMv]; grind
  have hD : (D : Int) = (M : Int) * (M : Int) * (M : Int) * A * B := by
    have : D = M * M ^ (u + v) := by dsimp [D]; rw [Nat.pow_succ, Nat.mul_comm]
    rw [this, Int.natCast_mul, hMuv]; grind
  have hMj : ((M ^ j : Nat) : Int) = Mi * ((M : Int) * A) := by
    rw [hj, Nat.pow_add, Int.natCast_mul, hMu]
  have hMk : ((M ^ k : Nat) : Int) = Mi * ((M : Int) * (M : Int) * A * B) := by
    rw [hk, Nat.add_assoc, Nat.pow_add, Int.natCast_mul, hMuv]
  have hMj1 : ((M ^ (j + 1) : Nat) : Int) = Mi1 * ((M : Int) * A) := by
    have : j + 1 = (i + 1) + u := by omega
    rw [this, Nat.pow_add, Int.natCast_mul, hMu]
  have hMk1 : ((M ^ (k + 1) : Nat) : Int) = Mi1 * ((M : Int) * (M : Int) * A * B) := by
    have : k + 1 = (i + 1) + (u + v) := by omega
    rw [this, Nat.pow_add, Int.natCast_mul, hMuv]
  unfold RatQ.eqv signedArea2 scaledHyperbolaPoint
  simp only [HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, RatQ.sub, RatQ.add, RatQ.neg, RatQ.mul]
  simp only [hMj, hMk, hMj1, hMk1, hD]
  have hdet := hyperbola_det_int (M : Int) A B
  grind

/-- Every triangle in the scaled hyperbola satisfies ||A(P_i, P_j, P_k)|| >= 1/2 - (2M-1)/(2M^3). -/
theorem scaledHyperbola_dist_ge (M S i j k : Nat) (hM : 3 ≤ M) (hodd : M % 2 = 1) (hS : 0 < S)
    (hij : i < j) (hjk : j < k) :
    marginBound M (by omega) ≤
      RatQ.distToInt (triangleArea (scaledHyperbolaPoint M S i (by omega) hS)
                                   (scaledHyperbolaPoint M S j (by omega) hS)
                                   (scaledHyperbolaPoint M S k (by omega) hS)) := by
  have heqv := scaledHyperbola_signedArea2_eq M S i j k hM hS hij hjk
  let u := j - i
  let v := k - j
  let A_nat := M ^ (u - 1)
  let B_nat := M ^ (v - 1)
  let A : Int := (A_nat : Int)
  let B : Int := (B_nat : Int)
  let K : Int := (M : Int) * A * B - A - B
  let E : Int := (M : Int) * A + (M : Int) * B - 1
  let D : Nat := M ^ (u + v + 1)
  have hA_pos : 1 ≤ A_nat := pow_pos_of_ge3 M hM (u - 1)
  have hB_pos : 1 ≤ B_nat := pow_pos_of_ge3 M hM (v - 1)
  have hAB_ge_A : A_nat ≤ A_nat * B_nat := Nat.le_mul_of_pos_right A_nat hB_pos
  have hAB_ge_B : B_nat ≤ A_nat * B_nat := Nat.le_mul_of_pos_left B_nat hA_pos
  have hAB_pos : 1 ≤ A_nat * B_nat := Nat.mul_le_mul hA_pos hB_pos
  have hK_pos : 1 ≤ K := by
    have h3 : 3 * (A_nat * B_nat) ≤ M * (A_nat * B_nat) := Nat.mul_le_mul_right _ hM
    have h4 : (M : Int) * A * B = ((M * (A_nat * B_nat) : Nat) : Int) := by
      simp only [A, B, Int.natCast_mul, Int.mul_assoc]
    omega
  have hE_pos : 1 ≤ E := by
    have h1 : 3 ≤ M * A_nat := by have := Nat.mul_le_mul hM hA_pos; omega
    have h2 : (M : Int) * A = ((M * A_nat : Nat) : Int) := by rw [Int.natCast_mul]
    have h3 : (M : Int) * B = ((M * B_nat : Nat) : Int) := by rw [Int.natCast_mul]
    omega
  have hD_pos : 0 < D := pow_pos_of_ge3 M hM (u + v + 1)
  have hK_odd : K % 2 = 1 := by
    have hA_odd : A_nat % 2 = 1 := odd_pow M hodd (u - 1)
    have hB_odd : B_nat % 2 = 1 := odd_pow M hodd (v - 1)
    have hAB_odd : (A_nat * B_nat) % 2 = 1 := by rw [Nat.mul_mod, hA_odd, hB_odd]
    have hMAB_odd : (M * (A_nat * B_nat)) % 2 = 1 := by rw [Nat.mul_mod, hodd, hAB_odd]
    have hMAB_eq : (M : Int) * A * B = ((M * (A_nat * B_nat) : Nat) : Int) := by
      simp only [A, B, Int.natCast_mul, Int.mul_assoc]
    omega
  let m : Int := (K - 1) / 2
  have hKm : K = 2 * m + 1 := by omega
  let s := signedArea2 (scaledHyperbolaPoint M S i (by omega) hS)
                       (scaledHyperbolaPoint M S j (by omega) hS)
                       (scaledHyperbolaPoint M S k (by omega) hS)
  have heqv' : s.num * (D : Int) = (K * (D : Int) + E) * (s.den : Int) := heqv
  have hnum_pos : 0 < K * (D : Int) + E := by
    have : 0 < K * (D : Int) := Int.mul_pos (by omega) (Int.natCast_pos.mpr hD_pos)
    omega
  have hs_nonneg : 0 ≤ s.num := by
    have h2 : 0 < (K * (D : Int) + E) * (s.den : Int) := Int.mul_pos hnum_pos (RatQ.den_int_pos s)
    have h3 : 0 < s.num * (D : Int) := heqv' ▸ h2
    exact Classical.byContradiction fun hlt => by
      have hle : s.num ≤ 0 := by omega
      have : s.num * (D : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg D)
      omega
  have habs_eq : (s.num.natAbs : Int) = s.num := Int.natAbs_of_nonneg hs_nonneg
  have hD_nat : D = M ^ 3 * (A_nat * B_nat) := by
    have hexp : u + v + 1 = 3 + ((u - 1) + (v - 1)) := by omega
    show M ^ (u + v + 1) = M ^ 3 * (M ^ (u - 1) * M ^ (v - 1))
    rw [hexp, Nat.pow_add, Nat.pow_add]
  have hE_upper : E * ((M ^ 3 : Nat) : Int) ≤ (2 * (M : Int) - 1) * (D : Int) := by
    have hnat := err_upper_nat M A_nat B_nat hM hA_pos hB_pos
    have hmul := Nat.mul_le_mul_left (M ^ 3) hnat
    have hE_nat : E = ((M * A_nat + M * B_nat - 1 : Nat) : Int) := by
      have h1 : 1 ≤ M * A_nat + M * B_nat := by have := Nat.mul_le_mul hM hA_pos; omega
      have h2 : (M : Int) * A = ((M * A_nat : Nat) : Int) := by rw [Int.natCast_mul]
      have h3 : (M : Int) * B = ((M * B_nat : Nat) : Int) := by rw [Int.natCast_mul]
      omega
    have h2M_nat : 2 * (M : Int) - 1 = ((2 * M - 1 : Nat) : Int) := by omega
    rw [hE_nat, h2M_nat, hD_nat]
    have hcomm : M ^ 3 * ((2 * M - 1) * (A_nat * B_nat)) = (2 * M - 1) * (M ^ 3 * (A_nat * B_nat)) := by
      rw [Nat.mul_left_comm]
    rw [hcomm] at hmul
    have hcast := Int.ofNat_le.mpr hmul
    simp only [Int.natCast_mul] at hcast
    grind
  apply RatQ.distToInt_ge_of_sandwich _ (marginBound M (by omega)) m (marginBound_pos M hM)
  · show (m * ((2 * M ^ 3 : Nat) : Int) + (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1) * 1) * ((s.den * 2 : Nat) : Int) ≤
         ((s.num.natAbs : Int) * 1) * ((1 * (2 * M ^ 3) : Nat) : Int)
    rw [habs_eq]
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul]
    suffices h : (m * (2 * ((M ^ 3 : Nat) : Int)) + (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D : Int) ≤
        s.num * (2 * ((M ^ 3 : Nat) : Int)) * (D : Int) from
      Int.le_of_mul_le_mul_right h (Int.natCast_pos.mpr hD_pos)
    have hpos1 : 0 ≤ (2 * (M : Int) - 1) * (D : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg D)
    have hpos2 : 0 ≤ E * ((M ^ 3 : Nat) : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg (M ^ 3))
    have hpos3 : 0 ≤ 2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D : Int) + E * ((M ^ 3 : Nat) : Int)) :=
      Int.mul_nonneg (by have := RatQ.den_int_pos s; omega) (by omega)
    have hdiff :
        s.num * (2 * ((M ^ 3 : Nat) : Int)) * (D : Int) -
        (m * (2 * ((M ^ 3 : Nat) : Int)) + (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D : Int) =
        2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D : Int) + E * ((M ^ 3 : Nat) : Int)) := by
      have hsubst : s.num * (2 * ((M ^ 3 : Nat) : Int)) * (D : Int) =
          ((2 * m + 1) * (D : Int) + E) * (s.den : Int) * (2 * ((M ^ 3 : Nat) : Int)) := by
        rw [← hKm, ← heqv']; grind
      rw [hsubst]; grind
    omega
  · show ((s.num.natAbs : Int) * 1) * ((1 * (2 * M ^ 3) : Nat) : Int) ≤
         ((m + 1) * ((2 * M ^ 3 : Nat) : Int) + -(((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1) * 1) * ((s.den * 2 : Nat) : Int)
    rw [habs_eq]
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul]
    suffices h : s.num * (2 * ((M ^ 3 : Nat) : Int)) * (D : Int) ≤
        ((m + 1) * (2 * ((M ^ 3 : Nat) : Int)) + -(((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D : Int) from
      Int.le_of_mul_le_mul_right h (Int.natCast_pos.mpr hD_pos)
    have hnonneg : 0 ≤ 2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D : Int) - E * ((M ^ 3 : Nat) : Int)) :=
      Int.mul_nonneg (by have := RatQ.den_int_pos s; omega) (by omega)
    have hdiff :
        ((m + 1) * (2 * ((M ^ 3 : Nat) : Int)) + -(((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D : Int) -
        s.num * (2 * ((M ^ 3 : Nat) : Int)) * (D : Int) =
        2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D : Int) - E * ((M ^ 3 : Nat) : Int)) := by
      have hsubst : s.num * (2 * ((M ^ 3 : Nat) : Int)) * (D : Int) =
          ((2 * m + 1) * (D : Int) + E) * (s.den : Int) * (2 * ((M ^ 3 : Nat) : Int)) := by
        rw [← hKm, ← heqv']; grind
      rw [hsubst]; grind
    omega

/-! ## 4. Main Theorem 1: Complete Affirmative Resolution of Problem 1 (Part 1) -/

/-- For EVERY rational eps < 1/2, there exists an infinite sequence of points
    P : Nat -> Point in the plane such that ||A(P i, P j, P k)|| > eps for all i < j < k. -/
theorem problem1_infinite_sequence_exists (eps : RatQ) (heps : eps < RatQ.half) :
    ∃ P : Nat → Point, ∀ i j k : Nat, i < j → j < k →
      eps < RatQ.distToInt (triangleArea (P i) (P j) (P k)) := by
  let M : Nat := 2 * eps.den + 3
  have hM3 : 3 ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hModd : M % 2 = 1 := by omega
  refine ⟨fun k => scaledHyperbolaPoint M 1 k hMpos (by omega), ?_⟩
  intro i j k hij hjk
  have hge := scaledHyperbola_dist_ge M 1 i j k hM3 hModd (by omega) hij hjk
  have hlt : eps < marginBound M hMpos := by
    show eps.num * ((2 * M ^ 3 : Nat) : Int) < (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1) * (eps.den : Int)
    have hgap : 1 ≤ (eps.den : Int) - 2 * eps.num := by
      change eps.num * 2 < 1 * (eps.den : Int) at heps; omega
    have h1 : (2 * M - 1) * eps.den < M ^ 3 := by
      have h_eps : eps.den < M := by omega
      have h_2M : 2 * M - 1 < M * M := by
        have hM5 : 5 ≤ M := by have := eps.den_pos; omega
        have : 5 * M ≤ M * M := Nat.mul_le_mul_right M hM5
        omega
      have hmul : (2 * M - 1) * eps.den < (M * M) * M :=
        Nat.mul_lt_mul_of_lt_of_lt h_2M h_eps
      have hpow : (M * M) * M = M ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    have h2 : (2 * (M : Int) - 1) * (eps.den : Int) < ((M ^ 3 : Nat) : Int) := by
      have hcast := Int.ofNat_lt.mpr h1
      rw [Int.natCast_mul] at hcast
      have hsub : ((2 * M - 1 : Nat) : Int) = 2 * (M : Int) - 1 := by omega
      rw [hsub] at hcast
      exact hcast
    have h3 : ((M ^ 3 : Nat) : Int) ≤ ((M ^ 3 : Nat) : Int) * ((eps.den : Int) - 2 * eps.num) := by
      have := Int.mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg (M ^ 3))
      rw [Int.mul_one] at this; exact this
    simp only [Int.natCast_mul]
    grind
  exact RatQ.lt_of_lt_of_le hlt hge

/-! ## 5. Main Theorem 2: Quantitative Lower Bound on t(eps, N) -/

/-- 2r + 1 points in the circle of radius M^r:
    index 0 is (0, 0), index k + 1 (0 <= k < 2r) is (M^k / M^r, M^r / M^(k+1)). -/
def diskPoint (M r : Nat) (hM : 0 < M) (idx : Fin (2 * r + 1)) : Point :=
  match idx.val with
  | 0 => (RatQ.zero, RatQ.zero)
  | k + 1 => scaledHyperbolaPoint M (M ^ r) k hM (Nat.pow_pos hM)

/-- Every point of diskPoint lies inside the circle of radius M^r (for M >= 3). -/
theorem diskPoint_inDisk (M r : Nat) (hM : 3 ≤ M) (idx : Fin (2 * r + 1)) :
    inDisk (RatQ.ofNat (M ^ r)) (diskPoint M r (by omega) idx) := by
  have hMpos : 0 < M := by omega
  unfold inDisk diskPoint
  cases hval : idx.val with
  | zero =>
    show (0 * 1 * (1 * 1) + 0 * 1 * (1 * 1)) * (1 * 1) ≤ ((M ^ r : Int) * (M ^ r : Int)) * ((1 * 1) * (1 * 1))
    have : 0 ≤ (M ^ r : Int) * (M ^ r : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  | succ k =>
    have hk : k < 2 * r := by have := idx.isLt; omega
    unfold scaledHyperbolaPoint
    show (((M ^ k : Nat) : Int) * ((M ^ k : Nat) : Int) * ((M ^ (k + 1) * M ^ (k + 1) : Nat) : Int) +
          ((M ^ r : Nat) : Int) * ((M ^ r : Nat) : Int) * ((M ^ r * M ^ r : Nat) : Int)) * ((1 * 1 : Nat) : Int) ≤
         (((M ^ r : Nat) : Int) * ((M ^ r : Nat) : Int)) * (((M ^ r * M ^ r) * (M ^ (k + 1) * M ^ (k + 1)) : Nat) : Int)
    simp only [Nat.mul_one, Int.natCast_one, Int.mul_one]
    have hx_nat : M ^ k * M ^ k * M ^ 2 ≤ M ^ (2 * r) * M ^ (2 * r) := by
      have hexp : k + k + 2 ≤ 4 * r := by omega
      have h1 : M ^ k * M ^ k * M ^ 2 = M ^ (k + k + 2) := by rw [← Nat.pow_add, ← Nat.pow_add]
      have h2 : M ^ (2 * r) * M ^ (2 * r) = M ^ (4 * r) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, h2]
      exact Nat.pow_le_pow_right hMpos hexp
    have hy_nat : M ^ r * M ^ r * M ^ 2 ≤ M ^ (2 * r) * (M ^ (k + 1) * M ^ (k + 1)) := by
      have hexp : 2 * r + 2 ≤ 2 * r + ((k + 1) + (k + 1)) := by omega
      have h1 : M ^ r * M ^ r * M ^ 2 = M ^ (2 * r + 2) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h2 : M ^ (2 * r) * (M ^ (k + 1) * M ^ (k + 1)) = M ^ (2 * r + ((k + 1) + (k + 1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      rw [h1, h2]
      exact Nat.pow_le_pow_right hMpos hexp
    have hM2 : 2 ≤ M ^ 2 := by
      have : M ^ 2 = M * M := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have : 9 ≤ M * M := Nat.mul_le_mul hM hM
      omega
    let A1 := M ^ k * M ^ k
    let A2 := M ^ (k + 1) * M ^ (k + 1)
    let B1 := M ^ r * M ^ r
    have hB1 : B1 = M ^ (2 * r) := by dsimp [B1]; rw [← Nat.pow_add]; congr 1; omega
    have hterm1 : A1 * A2 * M ^ 2 ≤ B1 * (B1 * A2) := by
      have hmul := Nat.mul_le_mul_right A2 hx_nat
      have hcomm : A1 * M ^ 2 * A2 = A1 * A2 * M ^ 2 := by dsimp [A1]; rw [Nat.mul_right_comm]
      have hcomm2 : M ^ (2 * r) * M ^ (2 * r) * A2 = B1 * (B1 * A2) := by rw [hB1, Nat.mul_assoc]
      change M ^ k * M ^ k * M ^ 2 * A2 ≤ M ^ (2 * r) * M ^ (2 * r) * A2 at hmul
      change A1 * M ^ 2 * A2 ≤ M ^ (2 * r) * M ^ (2 * r) * A2 at hmul
      rw [hcomm, hcomm2] at hmul; exact hmul
    have hterm2 : B1 * B1 * M ^ 2 ≤ B1 * (B1 * A2) := by
      have hmul := Nat.mul_le_mul_left B1 hy_nat
      have hcomm : B1 * (M ^ r * M ^ r * M ^ 2) = B1 * B1 * M ^ 2 := by dsimp [B1]; grind
      have hcomm2 : B1 * (M ^ (2 * r) * A2) = B1 * (B1 * A2) := by rw [hB1]
      rw [hcomm, hcomm2] at hmul; exact hmul
    have hsum : (A1 * A2 + B1 * B1) * M ^ 2 ≤ 2 * (B1 * (B1 * A2)) := by rw [Nat.add_mul]; omega
    have h2le : 2 * (B1 * (B1 * A2)) ≤ M ^ 2 * (B1 * (B1 * A2)) := Nat.mul_le_mul_right _ hM2
    have hfinal : A1 * A2 + B1 * B1 ≤ B1 * (B1 * A2) := by
      have hle : (A1 * A2 + B1 * B1) * M ^ 2 ≤ (B1 * (B1 * A2)) * M ^ 2 := by
        rw [Nat.mul_comm (B1 * (B1 * A2)) (M ^ 2)]
        exact Nat.le_trans hsum h2le
      exact Nat.le_of_mul_le_mul_right hle (Nat.pow_pos hMpos)
    have hcast := Int.ofNat_le.mpr hfinal
    simp only [A1, A2, B1, Int.natCast_add, Int.natCast_mul] at hcast ⊢
    exact hcast

/-- Origin triangle (0, 0), P_b, P_c also satisfies ||A|| >= marginBound M. -/
theorem origin_scaledHyperbola_dist_ge (M S b c : Nat) (hM : 3 ≤ M) (hodd : M % 2 = 1) (hS : 0 < S)
    (hbc : b < c) :
    marginBound M (by omega) ≤
      RatQ.distToInt (triangleArea (RatQ.zero, RatQ.zero)
                                   (scaledHyperbolaPoint M S b (by omega) hS)
                                   (scaledHyperbolaPoint M S c (by omega) hS)) := by
  have hMpos : 0 < M := by omega
  let d := c - b
  have hd : 1 ≤ d := by omega
  have hc : c = b + d := by omega
  let K_nat := M ^ (d - 1)
  let D_nat := M ^ (d + 1)
  have hK_pos : 1 ≤ K_nat := pow_pos_of_ge3 M hM (d - 1)
  have hK_odd : K_nat % 2 = 1 := odd_pow M hodd (d - 1)
  have hD_pos : 0 < D_nat := pow_pos_of_ge3 M hM (d + 1)
  let s := signedArea2 (RatQ.zero, RatQ.zero)
                       (scaledHyperbolaPoint M S b hMpos hS)
                       (scaledHyperbolaPoint M S c hMpos hS)
  have heqv : s.num * (D_nat : Int) = (1 - (K_nat : Int) * (D_nat : Int)) * (s.den : Int) := by
    unfold s signedArea2 scaledHyperbolaPoint RatQ.zero RatQ.ofInt
    simp only [HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, RatQ.sub, RatQ.add, RatQ.neg, RatQ.mul]
    have hMc : ((M ^ c : Nat) : Int) = ((M ^ b : Nat) : Int) * ((M ^ d : Nat) : Int) := by
      rw [hc, Nat.pow_add, Int.natCast_mul]
    have hMc1 : ((M ^ (c + 1) : Nat) : Int) = ((M ^ (b + 1) : Nat) : Int) * ((M ^ d : Nat) : Int) := by
      have : c + 1 = (b + 1) + d := by omega
      rw [this, Nat.pow_add, Int.natCast_mul]
    have hMb1 : ((M ^ (b + 1) : Nat) : Int) = ((M ^ b : Nat) : Int) * (M : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul]
    have hKD : (K_nat : Int) * (D_nat : Int) = ((M ^ d : Nat) : Int) * ((M ^ d : Nat) : Int) := by
      have : K_nat * D_nat = M ^ d * M ^ d := by
        dsimp [K_nat, D_nat]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [← Int.natCast_mul, this, Int.natCast_mul]
    have hD_eq : (D_nat : Int) = (M : Int) * ((M ^ d : Nat) : Int) := by
      have h : D_nat = M * M ^ d := by dsimp [D_nat]; rw [Nat.pow_succ, Nat.mul_comm]
      have h' : ((D_nat : Nat) : Int) = ((M * M ^ d : Nat) : Int) := congrArg Nat.cast h
      rw [Int.natCast_mul] at h'; exact h'
    grind
  have hKD_ge : 2 ≤ K_nat * D_nat := by
    have hD2 : 9 ≤ D_nat := by
      have : M ^ 2 ≤ M ^ (d + 1) := Nat.pow_le_pow_right hMpos (by omega)
      have : M ^ 2 = M * M := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have : 9 ≤ M * M := Nat.mul_le_mul hM hM
      omega
    have := Nat.mul_le_mul hK_pos hD2; omega
  have hs_nonpos : s.num ≤ 0 := Classical.byContradiction fun hpos => by
    have h1 : 0 < s.num * (D_nat : Int) := Int.mul_pos (by omega) (Int.natCast_pos.mpr hD_pos)
    have h2 : (1 - (K_nat : Int) * (D_nat : Int)) * (s.den : Int) < 0 := by
      have hneg : 1 - (K_nat : Int) * (D_nat : Int) < 0 := by
        have hle := Int.ofNat_le.mpr hKD_ge
        rw [Int.natCast_mul] at hle; omega
      exact Int.mul_neg_of_neg_of_pos hneg (RatQ.den_int_pos s)
    omega
  have habs_eq : (s.num.natAbs : Int) = -s.num := by
    have := Int.natAbs_of_nonneg (Int.neg_nonneg_of_nonpos hs_nonpos)
    rw [Int.natAbs_neg] at this; exact this
  have habs_mul : (s.num.natAbs : Int) * (D_nat : Int) = ((K_nat : Int) * (D_nat : Int) - 1) * (s.den : Int) := by
    rw [habs_eq, Int.neg_mul, heqv]; grind
  let m : Int := ((K_nat : Int) - 1) / 2
  have hKm : (K_nat : Int) = 2 * m + 1 := by omega
  have hM3_le : M ^ 3 ≤ (2 * M - 1) * D_nat := by
    have hD_ge : M ^ 2 ≤ D_nat := Nat.pow_le_pow_right hMpos (by omega)
    have h1 : M ^ 3 = M * M ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1]
    exact Nat.mul_le_mul (by omega) hD_ge
  have hM3_int : ((M ^ 3 : Nat) : Int) ≤ (2 * (M : Int) - 1) * (D_nat : Int) := by
    have hle := Int.ofNat_le.mpr hM3_le
    rw [Int.natCast_mul] at hle
    have hsub : ((2 * M - 1 : Nat) : Int) = 2 * (M : Int) - 1 := by omega
    rw [hsub] at hle; exact hle
  apply RatQ.distToInt_ge_of_sandwich _ (marginBound M hMpos) m (marginBound_pos M hM)
  · show (m * ((2 * M ^ 3 : Nat) : Int) + (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1) * 1) * ((s.den * 2 : Nat) : Int) ≤
         ((s.num.natAbs : Int) * 1) * ((1 * (2 * M ^ 3) : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul]
    suffices h : (m * (2 * ((M ^ 3 : Nat) : Int)) + (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D_nat : Int) ≤
        (s.num.natAbs : Int) * (2 * ((M ^ 3 : Nat) : Int)) * (D_nat : Int) from
      Int.le_of_mul_le_mul_right h (Int.natCast_pos.mpr hD_pos)
    have hnonneg : 0 ≤ 2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D_nat : Int) - ((M ^ 3 : Nat) : Int)) :=
      Int.mul_nonneg (by have := RatQ.den_int_pos s; omega) (by omega)
    have hdiff :
        (s.num.natAbs : Int) * (2 * ((M ^ 3 : Nat) : Int)) * (D_nat : Int) -
        (m * (2 * ((M ^ 3 : Nat) : Int)) + (((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D_nat : Int) =
        2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D_nat : Int) - ((M ^ 3 : Nat) : Int)) := by
      have hsubst : (s.num.natAbs : Int) * (2 * ((M ^ 3 : Nat) : Int)) * (D_nat : Int) =
          ((2 * m + 1) * (D_nat : Int) - 1) * (s.den : Int) * (2 * ((M ^ 3 : Nat) : Int)) := by
        rw [← hKm, ← habs_mul]; grind
      rw [hsubst]; grind
    omega
  · show ((s.num.natAbs : Int) * 1) * ((1 * (2 * M ^ 3) : Nat) : Int) ≤
         ((m + 1) * ((2 * M ^ 3 : Nat) : Int) + -(((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1) * 1) * ((s.den * 2 : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_one, Int.natCast_mul]
    suffices h : (s.num.natAbs : Int) * (2 * ((M ^ 3 : Nat) : Int)) * (D_nat : Int) ≤
        ((m + 1) * (2 * ((M ^ 3 : Nat) : Int)) + -(((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D_nat : Int) from
      Int.le_of_mul_le_mul_right h (Int.natCast_pos.mpr hD_pos)
    have hnonneg : 0 ≤ 2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D_nat : Int) + ((M ^ 3 : Nat) : Int)) :=
      Int.mul_nonneg (by have := RatQ.den_int_pos s; omega)
        (Int.add_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg D_nat)) (Int.natCast_nonneg (M ^ 3)))
    have hdiff :
        ((m + 1) * (2 * ((M ^ 3 : Nat) : Int)) + -(((M ^ 3 : Nat) : Int) - 2 * (M : Int) + 1)) * ((s.den : Int) * 2) * (D_nat : Int) -
        (s.num.natAbs : Int) * (2 * ((M ^ 3 : Nat) : Int)) * (D_nat : Int) =
        2 * (s.den : Int) * ((2 * (M : Int) - 1) * (D_nat : Int) + ((M ^ 3 : Nat) : Int)) := by
      have hsubst : (s.num.natAbs : Int) * (2 * ((M ^ 3 : Nat) : Int)) * (D_nat : Int) =
          ((2 * m + 1) * (D_nat : Int) - 1) * (s.den : Int) * (2 * ((M ^ 3 : Nat) : Int)) := by
        rw [← hKm, ← habs_mul]; grind
      rw [hsubst]; grind
    omega

/-- Complete quantitative lower bound:
    For any odd M >= 3 and any r : Nat, there exist 2r + 1 points in the circle of radius M^r
    such that every triangle satisfies ||A(P_i, P_j, P_k)|| >= 1/2 - (2M - 1)/(2 M^3). -/
theorem problem1_disk_lower_bound (M r : Nat) (hM : 3 ≤ M) (hodd : M % 2 = 1) :
    ∃ P : Fin (2 * r + 1) → Point,
      (∀ i, inDisk (RatQ.ofNat (M ^ r)) (P i)) ∧
      (∀ i j k : Fin (2 * r + 1), i < j → j < k →
        marginBound M (by omega) ≤ RatQ.distToInt (triangleArea (P i) (P j) (P k))) := by
  have hMpos : 0 < M := by omega
  refine ⟨diskPoint M r hMpos, fun i => diskPoint_inDisk M r hM i, ?_⟩
  intro i j k hij hjk
  unfold diskPoint
  cases hi : i.val with
  | zero =>
    cases hj : j.val with
    | zero => omega
    | succ b =>
      cases hk : k.val with
      | zero => omega
      | succ c => exact origin_scaledHyperbola_dist_ge M (M ^ r) b c hM hodd (Nat.pow_pos hMpos) (by omega)
  | succ a =>
    cases hj : j.val with
    | zero => omega
    | succ b =>
      cases hk : k.val with
      | zero => omega
      | succ c => exact scaledHyperbola_dist_ge M (M ^ r) a b c hM hodd (Nat.pow_pos hMpos) (by omega) (by omega)

/-! ## 6. Main Theorem 3: Quantitative Upper Bound on t(eps, N) -/

def insertIdx {t : Nat} (f : Fin t → RatQ) (x : Fin t) : List (Fin t) → List (Fin t)
  | [] => [x]
  | y :: ys =>
    if (f x).num * ((f y).den : Int) ≤ (f y).num * ((f x).den : Int) then
      x :: y :: ys
    else
      y :: insertIdx f x ys

theorem insertIdx_length {t : Nat} (f : Fin t → RatQ) (x : Fin t) (L : List (Fin t)) :
    (insertIdx f x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons y ys ih => unfold insertIdx; split <;> simp [ih]

theorem mem_insertIdx {t : Nat} (f : Fin t → RatQ) (x z : Fin t) (L : List (Fin t)) :
    z ∈ insertIdx f x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertIdx]
  | cons y ys ih =>
    unfold insertIdx
    split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩

def isSortedBy {t : Nat} (f : Fin t → RatQ) : List (Fin t) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => f x ≤ f y ∧ isSortedBy f (y :: rest)

theorem isSortedBy_insertIdx {t : Nat} (f : Fin t → RatQ) (x : Fin t) (L : List (Fin t))
    (hL : isSortedBy f L) : isSortedBy f (insertIdx f x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    unfold insertIdx
    split
    · rename_i hxy; exact ⟨hxy, hL⟩
    · rename_i hnot
      have hyx : f y ≤ f x := Int.le_of_lt (Int.lt_of_not_ge hnot)
      cases ys with
      | nil => exact ⟨hyx, trivial⟩
      | cons z zs =>
        have ⟨hyz, hzs⟩ := hL
        have hrec := ih hzs
        unfold insertIdx at hrec ⊢
        split
        · rename_i hxz
          simp only [hxz, ↓reduceIte] at hrec
          exact ⟨hyx, hrec⟩
        · rename_i hnxz
          simp only [hnxz, ↓reduceIte] at hrec
          exact ⟨hyz, hrec⟩

def isNodup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ isNodup xs

theorem isNodup_insertIdx {t : Nat} (f : Fin t → RatQ) (x : Fin t) (L : List (Fin t))
    (hL : isNodup L) (hx : x ∉ L) : isNodup (insertIdx f x L) := by
  induction L with
  | nil => exact ⟨by simp, trivial⟩
  | cons y ys ih =>
    have ⟨hy_not, hys⟩ := hL
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hx_ys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    unfold insertIdx
    split
    · exact ⟨hx, hy_not, hys⟩
    · refine ⟨?_, ih hys hx_ys⟩
      rw [mem_insertIdx]
      intro h; rcases h with rfl | h
      · exact hxy rfl
      · exact hy_not h

def sortFinList {t : Nat} (f : Fin t → RatQ) : List (Fin t) → List (Fin t)
  | [] => []
  | x :: xs => insertIdx f x (sortFinList f xs)

theorem sortFinList_length {t : Nat} (f : Fin t → RatQ) (L : List (Fin t)) :
    (sortFinList f L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [sortFinList, insertIdx_length, ih]; rfl

theorem sortFinList_sorted {t : Nat} (f : Fin t → RatQ) (L : List (Fin t)) :
    isSortedBy f (sortFinList f L) := by
  induction L with
  | nil => trivial
  | cons x xs ih => exact isSortedBy_insertIdx f x _ ih

theorem mem_sortFinList {t : Nat} (f : Fin t → RatQ) (z : Fin t) (L : List (Fin t)) :
    z ∈ sortFinList f L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortFinList]
  | cons x xs ih => rw [sortFinList, mem_insertIdx, ih, List.mem_cons]

theorem sortFinList_nodup {t : Nat} (f : Fin t → RatQ) (L : List (Fin t)) (hL : isNodup L) :
    isNodup (sortFinList f L) := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := hL
    apply isNodup_insertIdx f x _ (ih hxs)
    rw [mem_sortFinList]; exact hx

def allFin : (t : Nat) → List (Fin t)
  | 0 => []
  | t + 1 => ⟨0, Nat.zero_lt_succ t⟩ :: (allFin t).map Fin.succ

theorem allFin_length (t : Nat) : (allFin t).length = t := by
  induction t with
  | zero => rfl
  | succ k ih => simp [allFin, ih]

theorem isNodup_map_inj {α β : Type} (g : α → β) (hg : ∀ a b, g a = g b → a = b)
    (L : List α) (hL : isNodup L) : isNodup (L.map g) := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := hL
    refine ⟨?_, ih hxs⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, heq⟩ := hmem
    exact hx (hg y x heq ▸ hy)

theorem allFin_nodup (t : Nat) : isNodup (allFin t) := by
  induction t with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_, isNodup_map_inj Fin.succ (fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) _ ih⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, _, heq⟩ := hmem
    have : y.val + 1 = 0 := congrArg Fin.val heq
    omega

theorem isNodup_ne_of_lt {α : Type} (L : List α) (hL : isNodup L)
    (i j : Nat) (hij : i < j) (hj : j < L.length) :
    L[i]'(Nat.lt_trans hij hj) ≠ L[j]'hj := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := hL
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq; exact hx (heq ▸ List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hxs i' j' (by omega) (by simpa using hj)

theorem isSortedBy_le_succ {t : Nat} (f : Fin t → RatQ) (L : List (Fin t)) (hL : isSortedBy f L)
    (i : Nat) (hi : i + 1 < L.length) :
    f (L[i]'(by omega)) ≤ f (L[i + 1]'hi) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases xs with
    | nil => simp at hi
    | cons y ys =>
      have ⟨hxy, hys⟩ := hL
      cases i with
      | zero => exact hxy
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact ih hys i' (by simpa using hi)

/-- From x^2 + y^2 <= N^2 with N >= 0, we have -N <= x <= N and -N <= y <= N. -/
theorem coord_bounds_of_inDisk (N : RatQ) (hN : RatQ.zero ≤ N) (P : Point) (hP : inDisk N P) :
    (-N ≤ P.1 ∧ P.1 ≤ N) ∧ (-N ≤ P.2 ∧ P.2 ≤ N) := by
  have hNnum : 0 ≤ N.num := by change 0 * (N.den : Int) ≤ N.num * 1 at hN; omega
  have hsq : P.1.num * P.1.num * (P.2.den : Int) * (P.2.den : Int) * (N.den : Int) * (N.den : Int) +
             P.2.num * P.2.num * (P.1.den : Int) * (P.1.den : Int) * (N.den : Int) * (N.den : Int) ≤
             N.num * N.num * (P.1.den : Int) * (P.1.den : Int) * (P.2.den : Int) * (P.2.den : Int) := by
    unfold inDisk at hP
    change (P.1.num * P.1.num * ((P.2.den * P.2.den : Nat) : Int) +
            P.2.num * P.2.num * ((P.1.den * P.1.den : Nat) : Int)) * ((N.den * N.den : Nat) : Int) ≤
           N.num * N.num * (((P.1.den * P.1.den) * (P.2.den * P.2.den) : Nat) : Int) at hP
    simp only [Int.natCast_mul] at hP
    grind
  have int_sq_nonneg : ∀ a : Int, 0 ≤ a * a := fun a =>
    match Int.le_total 0 a with
    | Or.inl h => Int.mul_nonneg h h
    | Or.inr h => Int.mul_nonneg_of_nonpos_of_nonpos h h
  have hterm1_nonneg : 0 ≤ P.1.num * P.1.num * (P.2.den : Int) * (P.2.den : Int) * (N.den : Int) * (N.den : Int) := by
    have h1 := int_sq_nonneg P.1.num
    have h2 : 0 ≤ (P.2.den : Int) := Int.natCast_nonneg _
    have h3 : 0 ≤ (N.den : Int) := Int.natCast_nonneg _
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 h2) h2) h3) h3
  have hterm2_nonneg : 0 ≤ P.2.num * P.2.num * (P.1.den : Int) * (P.1.den : Int) * (N.den : Int) * (N.den : Int) := by
    have h1 := int_sq_nonneg P.2.num
    have h2 : 0 ≤ (P.1.den : Int) := Int.natCast_nonneg _
    have h3 : 0 ≤ (N.den : Int) := Int.natCast_nonneg _
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 h2) h2) h3) h3
  have hx_sq : (P.1.num * (N.den : Int)) * (P.1.num * (N.den : Int)) ≤
               (N.num * (P.1.den : Int)) * (N.num * (P.1.den : Int)) := by
    have hpos : 0 < (P.2.den : Int) * (P.2.den : Int) :=
      Int.mul_pos (RatQ.den_int_pos P.2) (RatQ.den_int_pos P.2)
    have hmul : (P.1.num * (N.den : Int)) * (P.1.num * (N.den : Int)) * ((P.2.den : Int) * (P.2.den : Int)) ≤
                (N.num * (P.1.den : Int)) * (N.num * (P.1.den : Int)) * ((P.2.den : Int) * (P.2.den : Int)) := by grind
    exact Int.le_of_mul_le_mul_right hmul hpos
  have hy_sq : (P.2.num * (N.den : Int)) * (P.2.num * (N.den : Int)) ≤
               (N.num * (P.2.den : Int)) * (N.num * (P.2.den : Int)) := by
    have hpos : 0 < (P.1.den : Int) * (P.1.den : Int) :=
      Int.mul_pos (RatQ.den_int_pos P.1) (RatQ.den_int_pos P.1)
    have hmul : (P.2.num * (N.den : Int)) * (P.2.num * (N.den : Int)) * ((P.1.den : Int) * (P.1.den : Int)) ≤
                (N.num * (P.2.den : Int)) * (N.num * (P.2.den : Int)) * ((P.1.den : Int) * (P.1.den : Int)) := by grind
    exact Int.le_of_mul_le_mul_right hmul hpos
  have sq_bound : ∀ a b : Int, 0 ≤ b → a * a ≤ b * b → -b ≤ a ∧ a ≤ b := by
    intro a b hb hab
    constructor
    · exact Classical.byContradiction fun h => by
        have h1 : b < -a := by omega
        have h2 : b * b < (-a) * (-a) :=
          Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h1) hb)
            (Int.mul_lt_mul_of_pos_right h1 (by omega))
        have h3 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
        omega
    · exact Classical.byContradiction fun h => by
        have h1 : b < a := by omega
        have h2 : b * b < a * a :=
          Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h1) hb)
            (Int.mul_lt_mul_of_pos_right h1 (by omega))
        omega
  have hx := sq_bound (P.1.num * (N.den : Int)) (N.num * (P.1.den : Int))
    (Int.mul_nonneg hNnum (Int.natCast_nonneg _)) hx_sq
  have hy := sq_bound (P.2.num * (N.den : Int)) (N.num * (P.2.den : Int))
    (Int.mul_nonneg hNnum (Int.natCast_nonneg _)) hy_sq
  refine ⟨⟨?_, hx.2⟩, ⟨?_, hy.2⟩⟩
  · show (-N.num) * (P.1.den : Int) ≤ P.1.num * (N.den : Int); rw [Int.neg_mul]; exact hx.1
  · show (-N.num) * (P.2.den : Int) ≤ P.2.num * (N.den : Int); rw [Int.neg_mul]; exact hy.1

/-- Clear denominators of signedArea2 P Q R. -/
theorem signedArea2_common_den (P Q R : Point) :
    let dx := (P.1.den : Int) * (Q.1.den : Int) * (R.1.den : Int)
    let dy := (P.2.den : Int) * (Q.2.den : Int) * (R.2.den : Int)
    let xP := P.1.num * (Q.1.den : Int) * (R.1.den : Int)
    let xQ := Q.1.num * (P.1.den : Int) * (R.1.den : Int)
    let xR := R.1.num * (P.1.den : Int) * (Q.1.den : Int)
    let yP := P.2.num * (Q.2.den : Int) * (R.2.den : Int)
    let yQ := Q.2.num * (P.2.den : Int) * (R.2.den : Int)
    let yR := R.2.num * (P.2.den : Int) * (Q.2.den : Int)
    (signedArea2 P Q R).num * (dx * dy) =
      ((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)) * ((signedArea2 P Q R).den : Int) := by
  intro dx dy xP xQ xR yP yQ yR
  unfold signedArea2
  simp only [HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, RatQ.sub, RatQ.add, RatQ.neg, RatQ.mul]
  grind

/-- Triangle area is invariant under swapping vertices 1 and 2. -/
theorem triangleArea_symm_12 (P Q R : Point) :
    RatQ.eqv (triangleArea P Q R) (triangleArea Q P R) := by
  have hneg : RatQ.eqv (signedArea2 P Q R) (-(signedArea2 Q P R)) := by
    have h1 := signedArea2_common_den P Q R
    have h2 := signedArea2_common_den Q P R
    let dx := (P.1.den : Int) * (Q.1.den : Int) * (R.1.den : Int)
    let dy := (P.2.den : Int) * (Q.2.den : Int) * (R.2.den : Int)
    have hD_pos : 0 < dx * dy :=
      Int.mul_pos
        (Int.mul_pos (Int.mul_pos (RatQ.den_int_pos P.1) (RatQ.den_int_pos Q.1)) (RatQ.den_int_pos R.1))
        (Int.mul_pos (Int.mul_pos (RatQ.den_int_pos P.2) (RatQ.den_int_pos Q.2)) (RatQ.den_int_pos R.2))
    show (signedArea2 P Q R).num * ((signedArea2 Q P R).den : Int) =
         -(signedArea2 Q P R).num * ((signedArea2 P Q R).den : Int)
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD_pos)
    grind
  exact RatQ.eqv_mul_right (RatQ.eqv_trans (RatQ.eqv_absQ_of_eqv hneg) (RatQ.eqv_absQ_neg _))

/-- Triangle area is invariant under swapping vertices 2 and 3. -/
theorem triangleArea_symm_23 (P Q R : Point) :
    RatQ.eqv (triangleArea P Q R) (triangleArea P R Q) := by
  have hneg : RatQ.eqv (signedArea2 P Q R) (-(signedArea2 P R Q)) := by
    have h1 := signedArea2_common_den P Q R
    have h2 := signedArea2_common_den P R Q
    let dx := (P.1.den : Int) * (Q.1.den : Int) * (R.1.den : Int)
    let dy := (P.2.den : Int) * (Q.2.den : Int) * (R.2.den : Int)
    have hD_pos : 0 < dx * dy :=
      Int.mul_pos
        (Int.mul_pos (Int.mul_pos (RatQ.den_int_pos P.1) (RatQ.den_int_pos Q.1)) (RatQ.den_int_pos R.1))
        (Int.mul_pos (Int.mul_pos (RatQ.den_int_pos P.2) (RatQ.den_int_pos Q.2)) (RatQ.den_int_pos R.2))
    show (signedArea2 P Q R).num * ((signedArea2 P R Q).den : Int) =
         -(signedArea2 P R Q).num * ((signedArea2 P Q R).den : Int)
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD_pos)
    grind
  exact RatQ.eqv_mul_right (RatQ.eqv_trans (RatQ.eqv_absQ_of_eqv hneg) (RatQ.eqv_absQ_neg _))

/-- Triangle-in-rectangle bound: if P.1 <= Q.1 <= R.1 and P.2, Q.2, R.2 in [-N, N],
    then A(P, Q, R) <= (R.1 - P.1) * N. -/
theorem triangleArea_le_width_mul_N (N : RatQ) (P Q R : Point)
    (hx1 : P.1 ≤ Q.1) (hx2 : Q.1 ≤ R.1)
    (hyP : -N ≤ P.2 ∧ P.2 ≤ N) (hyQ : -N ≤ Q.2 ∧ Q.2 ≤ N) (hyR : -N ≤ R.2 ∧ R.2 ≤ N) :
    triangleArea P Q R ≤ (R.1 - P.1) * N := by
  have hden := signedArea2_common_den P Q R
  let dx := (P.1.den : Int) * (Q.1.den : Int) * (R.1.den : Int)
  let dy := (P.2.den : Int) * (Q.2.den : Int) * (R.2.den : Int)
  let xP := P.1.num * (Q.1.den : Int) * (R.1.den : Int)
  let xQ := Q.1.num * (P.1.den : Int) * (R.1.den : Int)
  let xR := R.1.num * (P.1.den : Int) * (Q.1.den : Int)
  let yP := P.2.num * (Q.2.den : Int) * (R.2.den : Int)
  let yQ := Q.2.num * (P.2.den : Int) * (R.2.den : Int)
  let yR := R.2.num * (P.2.den : Int) * (Q.2.den : Int)
  have hD_pos : 0 < dx * dy :=
    Int.mul_pos
      (Int.mul_pos (Int.mul_pos (RatQ.den_int_pos P.1) (RatQ.den_int_pos Q.1)) (RatQ.den_int_pos R.1))
      (Int.mul_pos (Int.mul_pos (RatQ.den_int_pos P.2) (RatQ.den_int_pos Q.2)) (RatQ.den_int_pos R.2))
  have hx1' : xP ≤ xQ := Int.mul_le_mul_of_nonneg_right hx1 (Int.natCast_nonneg _)
  have hx2' : xQ ≤ xR := by
    have := Int.mul_le_mul_of_nonneg_right hx2 (Int.natCast_nonneg P.1.den)
    grind
  have hy_bound : ∀ y : RatQ, (-N ≤ y ∧ y ≤ N) →
      -(N.num * (y.den : Int)) ≤ y.num * (N.den : Int) ∧ y.num * (N.den : Int) ≤ N.num * (y.den : Int) := by
    intro y ⟨h1, h2⟩
    change (-N.num) * (y.den : Int) ≤ y.num * (N.den : Int) at h1
    rw [Int.neg_mul] at h1
    exact ⟨h1, h2⟩
  have hbP := hy_bound P.2 hyP
  have hbQ := hy_bound Q.2 hyQ
  have hbR := hy_bound R.2 hyR
  have hyP_sc : -(N.num * dy) ≤ yP * (N.den : Int) ∧ yP * (N.den : Int) ≤ N.num * dy := by
    have hpos : 0 ≤ (Q.2.den : Int) * (R.2.den : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h1 := Int.mul_le_mul_of_nonneg_right hbP.1 hpos
    have h2 := Int.mul_le_mul_of_nonneg_right hbP.2 hpos
    grind
  have hyQ_sc : -(N.num * dy) ≤ yQ * (N.den : Int) ∧ yQ * (N.den : Int) ≤ N.num * dy := by
    have hpos : 0 ≤ (P.2.den : Int) * (R.2.den : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h1 := Int.mul_le_mul_of_nonneg_right hbQ.1 hpos
    have h2 := Int.mul_le_mul_of_nonneg_right hbQ.2 hpos
    grind
  have hyR_sc : -(N.num * dy) ≤ yR * (N.den : Int) ∧ yR * (N.den : Int) ≤ N.num * dy := by
    have hpos : 0 ≤ (P.2.den : Int) * (Q.2.den : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h1 := Int.mul_le_mul_of_nonneg_right hbR.1 hpos
    have h2 := Int.mul_le_mul_of_nonneg_right hbR.2 hpos
    grind
  have hdet_bound :
      -(((xR - xP) * (2 * N.num * dy))) ≤ ((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)) * (N.den : Int) ∧
      ((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)) * (N.den : Int) ≤ (xR - xP) * (2 * N.num * dy) := by
    have h1_lo := Int.mul_le_mul_of_nonneg_left (by grind : -(2 * N.num * dy) ≤ (yR - yQ) * (N.den : Int)) (by omega : 0 ≤ xQ - xP)
    have h1_hi := Int.mul_le_mul_of_nonneg_left (by grind : (yR - yQ) * (N.den : Int) ≤ 2 * N.num * dy) (by omega : 0 ≤ xQ - xP)
    have h2_lo := Int.mul_le_mul_of_nonneg_left (by grind : -(2 * N.num * dy) ≤ (yQ - yP) * (N.den : Int)) (by omega : 0 ≤ xR - xQ)
    have h2_hi := Int.mul_le_mul_of_nonneg_left (by grind : (yQ - yP) * (N.den : Int) ≤ 2 * N.num * dy) (by omega : 0 ≤ xR - xQ)
    grind
  let s := signedArea2 P Q R
  show ((s.num.natAbs : Int) * 1) * (((R.1.den * P.1.den) * N.den : Nat) : Int) ≤
       ((R.1.num * (P.1.den : Int) + -P.1.num * (R.1.den : Int)) * N.num) * ((s.den * 2 : Nat) : Int)
  simp only [Int.mul_one, Int.natCast_mul]
  suffices h : (s.num.natAbs : Int) * ((R.1.den : Int) * (P.1.den : Int) * (N.den : Int)) * (dx * dy) ≤
               (R.1.num * (P.1.den : Int) + -P.1.num * (R.1.den : Int)) * N.num * ((s.den : Int) * 2) * (dx * dy) from
    Int.le_of_mul_le_mul_right h hD_pos
  have hmul_abs : (s.num.natAbs : Int) * (dx * dy) =
      (((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)).natAbs : Int) * (s.den : Int) := by
    have h1 : (s.num * (dx * dy)).natAbs =
              (((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)) * (s.den : Int)).natAbs := congrArg Int.natAbs hden
    rw [Int.natAbs_mul s.num (dx * dy), Int.natAbs_mul ((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)) (s.den : Int)] at h1
    have h3 : ((dx * dy).natAbs : Int) = dx * dy := Int.natAbs_of_nonneg (Int.le_of_lt hD_pos)
    have h4 : (((s.den : Int).natAbs : Nat) : Int) = (s.den : Int) := by rw [Int.natAbs_natCast]
    have h5 : (((s.num.natAbs * (dx * dy).natAbs : Nat) : Int)) =
              ((((((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)).natAbs * (s.den : Int).natAbs) : Nat) : Int)) :=
      congrArg Int.ofNat h1
    rw [Int.natCast_mul, Int.natCast_mul, h3, h4] at h5
    exact h5
  have habs_det : (((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)).natAbs : Int) * (N.den : Int) ≤
                  (xR - xP) * (2 * N.num * dy) := by
    let det := (xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)
    by_cases h : 0 ≤ det
    · rw [Int.natAbs_of_nonneg h]; exact hdet_bound.2
    · have hle : det ≤ 0 := by omega
      have hneg : (det.natAbs : Int) = -det := by
        have := Int.natAbs_of_nonneg (Int.neg_nonneg_of_nonpos hle)
        rw [Int.natAbs_neg] at this; exact this
      rw [hneg, Int.neg_mul]; have h1 := hdet_bound.1; dsimp [det] at *; omega
  have hpos_f : 0 ≤ (R.1.den : Int) * (P.1.den : Int) * (s.den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have hmul_f := Int.mul_le_mul_of_nonneg_right habs_det hpos_f
  have hL_eq : (s.num.natAbs : Int) * ((R.1.den : Int) * (P.1.den : Int) * (N.den : Int)) * (dx * dy) =
      (((xQ - xP) * (yR - yP) - (xR - xP) * (yQ - yP)).natAbs : Int) * (N.den : Int) *
        ((R.1.den : Int) * (P.1.den : Int) * (s.den : Int)) := by
    have hcomm : (s.num.natAbs : Int) * ((R.1.den : Int) * (P.1.den : Int) * (N.den : Int)) * (dx * dy) =
        ((s.num.natAbs : Int) * (dx * dy)) * ((R.1.den : Int) * (P.1.den : Int) * (N.den : Int)) := by grind
    rw [hcomm, hmul_abs]; grind
  have hR_eq : (R.1.num * (P.1.den : Int) + -P.1.num * (R.1.den : Int)) * N.num * ((s.den : Int) * 2) * (dx * dy) =
      (xR - xP) * (2 * N.num * dy) * ((R.1.den : Int) * (P.1.den : Int) * (s.den : Int)) := by
    have hxRP : (R.1.num * (P.1.den : Int) + -P.1.num * (R.1.den : Int)) * (Q.1.den : Int) = xR - xP := by
      dsimp [xR, xP]; grind
    have hdx_def : dx = (P.1.den : Int) * (Q.1.den : Int) * (R.1.den : Int) := rfl
    rw [← hxRP, hdx_def]; grind
  rw [hL_eq, hR_eq]
  exact hmul_f

/-- Pigeonhole on a sequence of t >= 3 values in [-N, N]:
    there exists i <= t - 3 such that (t - 2) * (x(i+2) - x(i)) <= 4 * N. -/
theorem pigeonhole_width {t : Nat} (ht : 3 ≤ t) (N : RatQ)
    (x : Nat → RatQ) (hbd : ∀ i, i < t → -N ≤ x i ∧ x i ≤ N) :
    ∃ i, i + 2 < t ∧ RatQ.ofNat (t - 2) * (x (i + 2) - x i) ≤ RatQ.ofNat 4 * N := by
  exact Classical.byContradiction fun hno => by
    have hstep : ∀ i, i + 2 < t → RatQ.ofNat 4 * N < RatQ.ofNat (t - 2) * (x (i + 2) - x i) := by
      intro i hi
      exact Int.lt_of_not_ge (fun hle => hno ⟨i, hi, hle⟩)
    have hsum : ∀ k, k ≤ t - 2 → 1 ≤ k →
        RatQ.ofNat k * (RatQ.ofNat 4 * N) <
        RatQ.ofNat (t - 2) * ((x (k + 1) + x k) - (x 1 + x 0)) := by
      intro k hk hk1
      induction k with
      | zero => omega
      | succ k' ih =>
        cases k' with
        | zero =>
          have h0 := hstep 0 (by omega)
          have heq1 : RatQ.eqv (RatQ.ofNat 1 * (RatQ.ofNat 4 * N)) (RatQ.ofNat 4 * N) := by
            show (1 * (4 * N.num)) * ((1 * N.den : Nat) : Int) = (4 * N.num) * ((1 * (1 * N.den) : Nat) : Int)
            simp only [Nat.one_mul, Int.one_mul]
          have heq2 : RatQ.eqv ((x 2 + x 1) - (x 1 + x 0)) (x 2 - x 0) := by
            show (((x 2).num * ((x 1).den : Int) + (x 1).num * ((x 2).den : Int)) * (((x 1).den * (x 0).den : Nat) : Int) +
                  -((x 1).num * ((x 0).den : Int) + (x 0).num * ((x 1).den : Int)) * (((x 2).den * (x 1).den : Nat) : Int)) *
                    (((x 2).den * (x 0).den : Nat) : Int) =
                 ((x 2).num * ((x 0).den : Int) + -(x 0).num * ((x 2).den : Int)) *
                    ((((x 2).den * (x 1).den) * ((x 1).den * (x 0).den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          have heq3 : RatQ.eqv (RatQ.ofNat (t - 2) * ((x 2 + x 1) - (x 1 + x 0)))
                               (RatQ.ofNat (t - 2) * (x 2 - x 0)) := by
            show (((t - 2 : Nat) : Int) * ((x 2 + x 1) - (x 1 + x 0)).num) * ((1 * (x 2 - x 0).den : Nat) : Int) =
                 (((t - 2 : Nat) : Int) * (x 2 - x 0).num) * ((1 * ((x 2 + x 1) - (x 1 + x 0)).den : Nat) : Int)
            simp only [Nat.one_mul, Int.mul_assoc]; congr 1
          exact RatQ.lt_of_le_of_lt (RatQ.le_of_eqv heq1) (RatQ.lt_of_lt_of_le h0 (RatQ.le_of_eqv heq3.symm))
        | succ k'' =>
          let m := k'' + 1
          have hprev := ih (by omega) (by omega)
          have hcur := hstep m (by omega)
          have hcomb := RatQ.add_lt_add hprev hcur
          have hLHS_eq : RatQ.eqv (RatQ.ofNat (m + 1) * (RatQ.ofNat 4 * N))
                                  (RatQ.ofNat m * (RatQ.ofNat 4 * N) + RatQ.ofNat 4 * N) := by
            show ((m + 1 : Nat) : Int) * (4 * N.num) * (((1 * (1 * N.den)) * (1 * N.den) : Nat) : Int) =
                 ((m : Int) * (4 * N.num) * ((1 * N.den : Nat) : Int) + 4 * N.num * ((1 * (1 * N.den) : Nat) : Int)) *
                   ((1 * (1 * N.den) : Nat) : Int)
            simp only [Nat.one_mul, Int.natCast_mul, Int.natCast_add]; grind
          have hRHS_eq : RatQ.eqv
              (RatQ.ofNat (t - 2) * ((x (m + 1) + x m) - (x 1 + x 0)) + RatQ.ofNat (t - 2) * (x (m + 2) - x m))
              (RatQ.ofNat (t - 2) * ((x (m + 2) + x (m + 1)) - (x 1 + x 0))) := by
            let A := (x (m + 1) + x m) - (x 1 + x 0)
            let B := x (m + 2) - x m
            let C := (x (m + 2) + x (m + 1)) - (x 1 + x 0)
            have hABC : RatQ.eqv (A + B) C := by
              let d0 : Int := ((x 0).den : Int)
              let d1 : Int := ((x 1).den : Int)
              let dm : Int := ((x m).den : Int)
              let dm1 : Int := ((x (m + 1)).den : Int)
              let dm2 : Int := ((x (m + 2)).den : Int)
              let D := d0 * d1 * dm * dm1 * dm2
              have hD_pos : 0 < D :=
                Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (RatQ.den_int_pos _) (RatQ.den_int_pos _))
                  (RatQ.den_int_pos _)) (RatQ.den_int_pos _)) (RatQ.den_int_pos _)
              let v0 := (x 0).num * d1 * dm * dm1 * dm2
              let v1 := (x 1).num * d0 * dm * dm1 * dm2
              let vm := (x m).num * d0 * d1 * dm1 * dm2
              let vm1 := (x (m + 1)).num * d0 * d1 * dm * dm2
              let vm2 := (x (m + 2)).num * d0 * d1 * dm * dm1
              have eval_add : ∀ (p q : RatQ) (vp vq : Int),
                  p.num * D = vp * (p.den : Int) → q.num * D = vq * (q.den : Int) →
                  (p + q).num * D = (vp + vq) * ((p + q).den : Int) := by
                intro p q vp vq hp hq
                show (p.num * (q.den : Int) + q.num * (p.den : Int)) * D = (vp + vq) * ((p.den * q.den : Nat) : Int)
                rw [Int.natCast_mul]; grind
              have eval_sub : ∀ (p q : RatQ) (vp vq : Int),
                  p.num * D = vp * (p.den : Int) → q.num * D = vq * (q.den : Int) →
                  (p - q).num * D = (vp - vq) * ((p - q).den : Int) := by
                intro p q vp vq hp hq
                show (p.num * (q.den : Int) + -q.num * (p.den : Int)) * D = (vp - vq) * ((p.den * q.den : Nat) : Int)
                rw [Int.natCast_mul]; grind
              have hv0 : (x 0).num * D = v0 * d0 := by grind
              have hv1 : (x 1).num * D = v1 * d1 := by grind
              have hvm : (x m).num * D = vm * dm := by grind
              have hvm1 : (x (m + 1)).num * D = vm1 * dm1 := by grind
              have hvm2 : (x (m + 2)).num * D = vm2 * dm2 := by grind
              have hAB := eval_add _ _ _ _
                (eval_sub _ _ _ _ (eval_add _ _ _ _ hvm1 hvm) (eval_add _ _ _ _ hv1 hv0))
                (eval_sub _ _ _ _ hvm2 hvm)
              have hC := eval_sub _ _ _ _ (eval_add _ _ _ _ hvm2 hvm1) (eval_add _ _ _ _ hv1 hv0)
              show (A + B).num * (C.den : Int) = C.num * ((A + B).den : Int)
              apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD_pos)
              grind
            have hdist : RatQ.eqv (RatQ.ofNat (t - 2) * A + RatQ.ofNat (t - 2) * B) (RatQ.ofNat (t - 2) * (A + B)) := by
              show ((((t - 2 : Nat) : Int) * A.num) * ((1 * B.den : Nat) : Int) +
                    (((t - 2 : Nat) : Int) * B.num) * ((1 * A.den : Nat) : Int)) * ((1 * (A.den * B.den) : Nat) : Int) =
                   (((t - 2 : Nat) : Int) * (A.num * (B.den : Int) + B.num * (A.den : Int))) * (((1 * A.den) * (1 * B.den) : Nat) : Int)
              simp only [Nat.one_mul, Int.natCast_mul]; grind
            have hmulC : RatQ.eqv (RatQ.ofNat (t - 2) * (A + B)) (RatQ.ofNat (t - 2) * C) := by
              show (((t - 2 : Nat) : Int) * (A + B).num) * ((1 * C.den : Nat) : Int) =
                   (((t - 2 : Nat) : Int) * C.num) * ((1 * (A + B).den : Nat) : Int)
              simp only [Nat.one_mul, Int.mul_assoc]; congr 1
            exact RatQ.eqv_trans hdist hmulC
          exact RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hLHS_eq) (RatQ.lt_of_lt_of_le hcomb (RatQ.le_of_eqv hRHS_eq))
    have hfinal := hsum (t - 2) (Nat.le_refl _) (by omega)
    have htop : (x ((t - 2) + 1) + x (t - 2)) - (x 1 + x 0) ≤ RatQ.ofNat 4 * N := by
      have h0 := hbd 0 (by omega)
      have h1 := hbd 1 (by omega)
      have h2 := hbd (t - 2) (by omega)
      have h3 := hbd ((t - 2) + 1) (by omega)
      have hhi : x ((t - 2) + 1) + x (t - 2) ≤ N + N := RatQ.add_le_add h3.2 h2.2
      have hlo : (-N) + (-N) ≤ x 1 + x 0 := RatQ.add_le_add h1.1 h0.1
      have hneg_lo : -(x 1 + x 0) ≤ N + N := by
        show -((x 1).num * ((x 0).den : Int) + (x 0).num * ((x 1).den : Int)) * ((N.den * N.den : Nat) : Int) ≤
             (N.num * (N.den : Int) + N.num * (N.den : Int)) * (((x 1).den * (x 0).den : Nat) : Int)
        change ((-N.num) * (N.den : Int) + (-N.num) * (N.den : Int)) * (((x 1).den * (x 0).den : Nat) : Int) ≤
               ((x 1).num * ((x 0).den : Int) + (x 0).num * ((x 1).den : Int)) * ((N.den * N.den : Nat) : Int) at hlo
        grind
      have h4N : RatQ.eqv ((N + N) + (N + N)) (RatQ.ofNat 4 * N) := by
        show ((N.num * (N.den : Int) + N.num * (N.den : Int)) * ((N.den * N.den : Nat) : Int) +
              (N.num * (N.den : Int) + N.num * (N.den : Int)) * ((N.den * N.den : Nat) : Int)) * ((1 * N.den : Nat) : Int) =
             (4 * N.num) * (((N.den * N.den) * (N.den * N.den) : Nat) : Int)
        simp only [Nat.one_mul, Int.natCast_mul]; grind
      exact RatQ.le_trans (RatQ.add_le_add hhi hneg_lo) (RatQ.le_of_eqv h4N)
    have hmul_top : RatQ.ofNat (t - 2) * ((x ((t - 2) + 1) + x (t - 2)) - (x 1 + x 0)) ≤
                    RatQ.ofNat (t - 2) * (RatQ.ofNat 4 * N) :=
      RatQ.mul_le_mul_of_nonneg_left htop (by show 0 * 1 ≤ ((t - 2 : Nat) : Int) * 1; omega)
    exact Int.lt_irrefl _ (RatQ.lt_of_lt_of_le hfinal hmul_top)

/-- Complete quantitative upper bound on t(eps, N):
    For any N >= 0, eps, t >= 3, and any t points in the circle of radius N
    with ||A(P_i, P_j, P_k)|| > eps for all i < j < k, we have (t - 2) * eps < 4 * N^2. -/
theorem problem1_disk_upper_bound (N eps : RatQ) (hN : RatQ.zero ≤ N)
    (t : Nat) (ht : 3 ≤ t) (P : Fin t → Point)
    (hDisk : ∀ i, inDisk N (P i))
    (hArea : ∀ i j k : Fin t, i < j → j < k → eps < RatQ.distToInt (triangleArea (P i) (P j) (P k))) :
    RatQ.ofNat (t - 2) * eps < RatQ.ofNat 4 * (N * N) := by
  let L := sortFinList (fun i => (P i).1) (allFin t)
  have hL_len : L.length = t := by dsimp [L]; rw [sortFinList_length, allFin_length]
  have hL_sorted : isSortedBy (fun i => (P i).1) L := sortFinList_sorted _ _
  have hL_nodup : isNodup L := sortFinList_nodup _ _ (allFin_nodup t)
  let x : Nat → RatQ := fun i =>
    if h : i < L.length then (P (L[i]'h)).1 else RatQ.zero
  have hx_bd : ∀ i, i < t → -N ≤ x i ∧ x i ≤ N := by
    intro i hi
    have hiL : i < L.length := by omega
    dsimp [x]; rw [dite_eq_left hiL]
    exact (coord_bounds_of_inDisk N hN (P (L[i]'hiL)) (hDisk (L[i]'hiL))).1
  obtain ⟨i, hi, hwidth⟩ := pigeonhole_width ht N x hx_bd
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hi2 : i + 2 < L.length := by omega
  let a := L[i]'hi0
  let b := L[i + 1]'hi1
  let c := L[i + 2]'hi2
  have hab : a ≠ b := isNodup_ne_of_lt L hL_nodup i (i + 1) (by omega) hi1
  have hbc : b ≠ c := isNodup_ne_of_lt L hL_nodup (i + 1) (i + 2) (by omega) hi2
  have hac : a ≠ c := isNodup_ne_of_lt L hL_nodup i (i + 2) (by omega) hi2
  have hxab : (P a).1 ≤ (P b).1 := isSortedBy_le_succ (fun idx => (P idx).1) L hL_sorted i hi1
  have hxbc : (P b).1 ≤ (P c).1 := isSortedBy_le_succ (fun idx => (P idx).1) L hL_sorted (i + 1) hi2
  have hyA := (coord_bounds_of_inDisk N hN (P a) (hDisk a)).2
  have hyB := (coord_bounds_of_inDisk N hN (P b) (hDisk b)).2
  have hyC := (coord_bounds_of_inDisk N hN (P c) (hDisk c)).2
  have htri : triangleArea (P a) (P b) (P c) ≤ ((P c).1 - (P a).1) * N :=
    triangleArea_le_width_mul_N N (P a) (P b) (P c) hxab hxbc hyA hyB hyC
  have heps_abc : eps < RatQ.distToInt (triangleArea (P a) (P b) (P c)) := by
    have hperm : ∀ u v w : Fin t, u ≠ v → v ≠ w → u ≠ w →
        eps < RatQ.distToInt (triangleArea (P u) (P v) (P w)) := by
      intro u v w huv hvw huw
      have huv_ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hvw_ne : v.val ≠ w.val := fun h => hvw (Fin.ext h)
      have huw_ne : u.val ≠ w.val := fun h => huw (Fin.ext h)
      by_cases h1 : u < v
      · by_cases h2 : v < w
        · exact hArea u v w h1 h2
        · have hwv : w < v := by show w.val < v.val; change u.val < v.val at h1; omega
          by_cases h3 : u < w
          · have heqv := RatQ.eqv_distToInt_of_eqv (triangleArea_symm_23 (P u) (P v) (P w))
            exact RatQ.lt_of_lt_of_le (hArea u w v h3 hwv) (RatQ.le_of_eqv heqv.symm)
          · have hwu : w < u := by show w.val < u.val; omega
            have heqv := RatQ.eqv_distToInt_of_eqv
              (RatQ.eqv_trans (triangleArea_symm_23 (P u) (P v) (P w)) (triangleArea_symm_12 (P u) (P w) (P v)))
            exact RatQ.lt_of_lt_of_le (hArea w u v hwu h1) (RatQ.le_of_eqv heqv.symm)
      · have hvu : v < u := by show v.val < u.val; omega
        by_cases h2 : u < w
        · have heqv := RatQ.eqv_distToInt_of_eqv (triangleArea_symm_12 (P u) (P v) (P w))
          exact RatQ.lt_of_lt_of_le (hArea v u w hvu h2) (RatQ.le_of_eqv heqv.symm)
        · have hwu : w < u := by show w.val < u.val; omega
          by_cases h3 : v < w
          · have heqv := RatQ.eqv_distToInt_of_eqv
              (RatQ.eqv_trans (triangleArea_symm_12 (P u) (P v) (P w)) (triangleArea_symm_23 (P v) (P u) (P w)))
            exact RatQ.lt_of_lt_of_le (hArea v w u h3 hwu) (RatQ.le_of_eqv heqv.symm)
          · have hwv : w < v := by show w.val < v.val; omega
            have heqv := RatQ.eqv_distToInt_of_eqv
              (RatQ.eqv_trans (RatQ.eqv_trans (triangleArea_symm_12 (P u) (P v) (P w))
                (triangleArea_symm_23 (P v) (P u) (P w))) (triangleArea_symm_12 (P v) (P w) (P u)))
            exact RatQ.lt_of_lt_of_le (hArea w v u hwv hvu) (RatQ.le_of_eqv heqv.symm)
    exact hperm a b c hab hbc hac
  have heps_rect : eps < ((P c).1 - (P a).1) * N :=
    RatQ.lt_of_lt_of_le
      (RatQ.lt_of_lt_of_le heps_abc (RatQ.distToInt_le_self_of_nonneg _ (triangleArea_nonneg _ _ _)))
      htri
  have ht2_pos : RatQ.zero < RatQ.ofNat (t - 2) := by
    show 0 * 1 < ((t - 2 : Nat) : Int) * 1; omega
  have h1 : RatQ.ofNat (t - 2) * eps < RatQ.ofNat (t - 2) * (((P c).1 - (P a).1) * N) :=
    RatQ.mul_lt_mul_of_pos_left heps_rect ht2_pos
  have hx_eq : x (i + 2) - x i = (P c).1 - (P a).1 := by
    dsimp [x, a, c]; rw [dite_eq_left hi2, dite_eq_left hi0]
  rw [hx_eq] at hwidth
  have h2 : (RatQ.ofNat (t - 2) * ((P c).1 - (P a).1)) * N ≤ (RatQ.ofNat 4 * N) * N :=
    RatQ.mul_le_mul_of_nonneg_right hwidth hN
  have hassoc1 : RatQ.eqv (RatQ.ofNat (t - 2) * (((P c).1 - (P a).1) * N))
                          ((RatQ.ofNat (t - 2) * ((P c).1 - (P a).1)) * N) := by
    show (((t - 2 : Nat) : Int) * (((P c).1 - (P a).1).num * N.num)) * (((1 * ((P c).1 - (P a).1).den) * N.den : Nat) : Int) =
         ((((t - 2 : Nat) : Int) * ((P c).1 - (P a).1).num) * N.num) * ((1 * (((P c).1 - (P a).1).den * N.den) : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_assoc]
  have hassoc2 : RatQ.eqv ((RatQ.ofNat 4 * N) * N) (RatQ.ofNat 4 * (N * N)) := by
    show ((4 * N.num) * N.num) * ((1 * (N.den * N.den) : Nat) : Int) =
         (4 * (N.num * N.num)) * (((1 * N.den) * N.den : Nat) : Int)
    simp only [Nat.one_mul, Int.mul_assoc]
  exact RatQ.lt_of_lt_of_le h1 (RatQ.le_trans (RatQ.le_of_eqv hassoc1) (RatQ.le_trans h2 (RatQ.le_of_eqv hassoc2)))

end ErdosSarkozyProblem1

#print axioms ErdosSarkozyProblem1.problem1_infinite_sequence_exists
#print axioms ErdosSarkozyProblem1.problem1_sharpness
#print axioms ErdosSarkozyProblem1.problem1_disk_lower_bound
#print axioms ErdosSarkozyProblem1.problem1_disk_upper_bound
